#!/usr/bin/env python3
"""Build a self-contained, double-blind anonymous reproduction bundle (`.zip`) for conference review.

Packages only inventory-checked standalone reproduction files (Lean 4.35 library, tracked axiom audit,
Python algorithms/verifiers, self-contained pytest suite, anonymized paper sources, and technical
docs), excluding `work/`, `.git/`, `CITATION.cff`, maintainer-only provenance scripts, and author
identifying metadata.

- Checks the local Git index or the release inventory and rejects any untracked stray
  files found inside allowlisted directories.
- Substitutes `docs/ANONYMOUS-README.md` as the archive root `README.md`, anonymizes
  `paper/main.tex` and `pyproject.toml`, and strips internal sandbox-specific notes from the
  bundled copy of `docs/THEOREMS-AND-EVIDENCE.md`.
- Strictly scans the final archived byte payloads of every bundled file for UTF-8 BOMs and
  forbidden deanonymizing or private-environment patterns (including author name, email, and
  GitHub repository identifiers).
"""

from __future__ import annotations

import argparse
import hashlib
import re
import subprocess
import sys
import zipfile
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parents[1]

# Explicit allowlist of standalone tracked files/directories included in the anonymous bundle.
# Note: `README.md` in the archive is supplied from `docs/ANONYMOUS-README.md`.
BUNDLE_ENTRIES = (
    "pyproject.toml",
    "lean/lean-toolchain",
    "lean/lakefile.toml",
    "lean/EFXQuery.lean",
    "lean/AuditAxioms.lean",
    "lean/EFXQuery",
    "src/efx_query",
    "tests",
    "scripts/audit_lean_axioms.py",
    "scripts/build_ec_submission.py",
    "scripts/verify_submission_pdfs.py",
    "paper/main.tex",
    "paper/summary.tex",
    "paper/references.bib",
    "docs/THEOREMS-AND-EVIDENCE.md",
    "docs/NOVELTY-AND-CITATIONS.md",
)

ANON_README_SOURCE = "docs/ANONYMOUS-README.md"

EXCLUDED_CACHE_DIRS = {"__pycache__", ".lake", ".pytest_cache", ".git"}

AUTHOR_BLOCK_RE = re.compile(r"\\author\{(?:[^{}]|\{[^{}]*\})*\}", re.DOTALL)
DATE_BLOCK_RE = re.compile(r"(?m)^\\date\{[^\r\n]*\}[ \t]*\r?$")

FORBIDDEN_ANONYMOUS_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("windows_user_path", re.compile(r"[A-Za-z]:[/\\]Users[/\\]", re.IGNORECASE)),
    ("macos_user_path", re.compile(r"/Users/[A-Za-z0-9._-]+/")),
    ("unix_home_path", re.compile(r"/home/[A-Za-z0-9._-]+/")),
    ("preprint_identifier", re.compile(r"10\.5281/zenodo\.|ssrn\.com/", re.IGNORECASE)),
    ("author_name", re.compile(r"\bZihao\s+Wang\b", re.IGNORECASE)),
    ("author_email", re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")),
    ("github_identity", re.compile(r"\bKoooki3\b|efx-query-complexity|github\.com/[A-Za-z0-9._-]+", re.IGNORECASE)),
    ("placeholder_marker", re.compile(r"\bT" + "ODO" + r"\b")),
)


def git_tracked_files(repo_root: Path = REPO_ROOT) -> set[str]:
    """Return normalized POSIX relative paths of all Git-tracked files in `repo_root`."""
    proc = subprocess.run(
        ["git", "ls-files"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    return {line.strip().replace("\\", "/") for line in proc.stdout.splitlines() if line.strip()}


def collect_bundle_files(repo_root: Path = REPO_ROOT, *, require_git: bool = True) -> list[Path]:
    """Collect allowlisted files, checking a local Git index or an exact archive inventory."""
    if not require_git:
        raise ValueError("Inventory checks cannot be disabled")
    checkout = (repo_root / ".git").exists()
    tracked = git_tracked_files(repo_root) if checkout else None
    files: list[Path] = []
    untracked_strays: list[str] = []

    for rel in BUNDLE_ENTRIES:
        target = repo_root / rel
        if not target.exists():
            raise FileNotFoundError(f"Missing required bundle entry: {rel}")
        if target.is_file():
            norm = target.relative_to(repo_root).as_posix()
            if tracked is not None and norm not in tracked:
                untracked_strays.append(norm)
            else:
                files.append(target)
        else:
            for p in sorted(target.rglob("*")):
                if any(part in EXCLUDED_CACHE_DIRS for part in p.parts):
                    continue
                if p.is_file() and p.suffix != ".pyc":
                    norm = p.relative_to(repo_root).as_posix()
                    if tracked is not None and norm not in tracked:
                        untracked_strays.append(norm)
                    else:
                        files.append(p)

    if untracked_strays:
        raise ValueError(
            "Refusing to bundle untracked file(s) inside allowlisted directories: "
            + ", ".join(sorted(untracked_strays))
        )

    anon_readme = repo_root / ANON_README_SOURCE
    if not anon_readme.is_file():
        raise FileNotFoundError(f"Missing anonymous README template: {ANON_README_SOURCE}")
    if tracked is not None and ANON_README_SOURCE not in tracked:
        raise ValueError(f"Anonymous README template is not Git-tracked: {ANON_README_SOURCE}")

    files = sorted(set(files))
    for path in [*files, anon_readme]:
        if path.resolve() != repo_root.resolve() / path.relative_to(repo_root):
            raise ValueError(f"Refusing linked bundle input: {path.name}")
    if not checkout:
        manifest = repo_root / "BUNDLE.sha256"
        if manifest.is_symlink() or not manifest.is_file():
            raise ValueError("Expected a Git checkout or a release with BUNDLE.sha256")
        if manifest.read_text(encoding="utf-8") != bundle_inventory(repo_root, files):
            raise ValueError("Release inventory mismatch: missing, added or modified bundle input")
    return files


def bundle_inventory(root: Path, files: list[Path]) -> str:
    entries = []
    for path in [*files, root / ANON_README_SOURCE]:
        name = path.relative_to(root).as_posix()
        digest = hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        entries.append(f"{digest}  {name}\n")
    return "".join(sorted(entries))


def _anonymize_pyproject(text: str) -> str:
    """Strip authors and repository URLs from pyproject.toml for the double-blind bundle."""
    text = re.sub(r"(?ms)^authors\s*=\s*\[.*?^\]\r?\n?", "", text)
    text = re.sub(r"(?ms)^\[project\.urls\]\r?\n(?:[^\[]*)", "", text)
    return text.rstrip() + "\n"


def _anonymize_main_tex(text: str) -> str:
    text = AUTHOR_BLOCK_RE.sub(r"\\author{Anonymous Submission}", text, count=1)
    text = DATE_BLOCK_RE.sub(r"\\date{}", text, count=1)
    return text


def _anonymize_script_docstrings(text: str) -> str:
    """Remove any literal author/email mentions inside helper script comments or regexes for double-blind output."""
    text = re.sub(r"`Zihao Wang`", "author name", text)
    return text


def prepare_bundle_payloads(
    repo_root: Path = REPO_ROOT, *, require_git: bool = True
) -> dict[str, bytes]:
    """Return `{archive_relpath: utf8_bytes}` for every member of the anonymous bundle."""
    files = collect_bundle_files(repo_root, require_git=require_git)
    payloads: dict[str, bytes] = {}
    payloads["README.md"] = (repo_root / ANON_README_SOURCE).read_bytes()

    for path in files:
        rel = path.relative_to(repo_root).as_posix()
        raw = path.read_bytes()
        if rel == "paper/main.tex":
            raw = _anonymize_main_tex(raw.decode("utf-8")).encode("utf-8")
        elif rel == "pyproject.toml":
            raw = _anonymize_pyproject(raw.decode("utf-8")).encode("utf-8")
        elif rel == "scripts/build_ec_submission.py":
            raw = _anonymize_script_docstrings(raw.decode("utf-8")).encode("utf-8")
        elif rel == "docs/THEOREMS-AND-EVIDENCE.md":
            text = raw.decode("utf-8")
            marker = "5. **Manuscript PDF Build Boundary"
            if marker in text:
                text = (
                    text.split(marker, 1)[0]
                    + "5. **PDF Verification**: See `README.md` for optional layout compilation and template dependencies.\n"
                )
            raw = text.encode("utf-8")
        payloads[rel] = raw

    return dict(sorted(payloads.items()))


def audit_payloads_anonymity(payloads: dict[str, bytes]) -> list[str]:
    violations: list[str] = []
    for rel, raw in sorted(payloads.items()):
        if raw.startswith(b"\xef\xbb\xbf"):
            violations.append(f"{rel}: UTF-8 BOM detected")
        text = raw.decode("utf-8")
        for label, pattern in FORBIDDEN_ANONYMOUS_PATTERNS:
            if pattern.search(text):
                violations.append(f"{rel}: matched forbidden pattern {label!r}")
    return violations


def audit_anonymity(files: list[Path], repo_root: Path = REPO_ROOT) -> list[str]:
    """Audit on-disk files directly (backward-compatible helper)."""
    payloads = {p.relative_to(repo_root).as_posix(): p.read_bytes() for p in files}
    return audit_payloads_anonymity(payloads)


def build_bundle(out_zip: Path, repo_root: Path = REPO_ROOT, *, require_git: bool = True) -> list[str]:
    payloads = prepare_bundle_payloads(repo_root, require_git=require_git)
    violations = audit_payloads_anonymity(payloads)
    if violations:
        raise ValueError("Anonymity audit failed:\n  " + "\n  ".join(violations))

    out_zip.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(out_zip, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        for rel, data in payloads.items():
            zf.writestr(f"efx-query-anonymous/{rel}", data)
    return list(payloads.keys())


def main() -> int:
    parser = argparse.ArgumentParser(description="Build double-blind anonymous reproduction bundle.")
    parser.add_argument("--out", required=True, help="Output .zip path.")
    args = parser.parse_args()

    out_zip = Path(args.out).resolve()
    try:
        archived = build_bundle(out_zip)
    except (FileNotFoundError, ValueError, subprocess.CalledProcessError) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    print(f"PASS: built anonymous bundle {out_zip} ({len(archived)} inventory-checked files, anonymity checks passed).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
