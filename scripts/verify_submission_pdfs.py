#!/usr/bin/env python3
"""Compiled PDF regression checker for anonymized conference submission, two-page summary, and preprint PDFs.

Verifies compiled PDFs + mandatory TeX build logs + BibTeX logs against layout and hygiene rules:
  - Standalone cover page (`Introduction` absent from page 1 and present on page 2) for EC
  - Page limits (EC <= 18 body pages, Summary == 2 total pages)
  - Zero unresolved `??` markers in extracted PDF text
  - Mandatory TeX build logs (`<stem>-build.txt` or `<stem>.log`); never silently passes if missing
  - Zero `Overfull`, `undefined`, or `multiply defined` lines in build logs
  - Zero `Warning` lines in BibTeX `.blg` logs
  - Double-blind anonymity check on EC submission and summary PDFs

Optionally compiles `.tex` files first when `--tectonic` is supplied; otherwise inspects already
compiled artifacts in `--dir`.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path


ANONYMITY_PDF_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("preprint_identifier", re.compile(r"10\.5281/zenodo\.|ssrn\.com/", re.IGNORECASE)),
    ("email_address", re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")),
    ("github_repo_url", re.compile(r"github\.com/[A-Za-z0-9._-]+", re.IGNORECASE)),
    ("independent_researcher", re.compile(r"\bIndependent\s+Researcher\b", re.IGNORECASE)),
)


def _find_refs_page(page_texts: list[str]) -> int:
    for idx, text in enumerate(page_texts, 1):
        if "References" in text:
            return idx
    raise AssertionError("Could not locate 'References' heading in PDF text")


def check_pdf_artifact(
    directory: Path,
    stem: str,
    *,
    kind: str,
    max_body_pages: int | None = None,
    exact_total_pages: int | None = None,
    require_blg: bool = True,
    enforce_anonymous: bool = False,
) -> dict[str, int | str]:
    import pymupdf  # Lazy import so module can be inspected without PyMuPDF

    pdf_path = directory / f"{stem}.pdf"
    if not pdf_path.is_file():
        raise FileNotFoundError(f"Missing compiled PDF: {pdf_path}")

    doc = pymupdf.open(pdf_path)
    page_texts = [page.get_text() for page in doc]
    total_pages = len(page_texts)

    if enforce_anonymous:
        metadata = str(doc.metadata) + str(doc.get_toc()) + str([p.get_links() for p in doc])
        if doc.embfile_count() or any(pat.search(metadata) for _, pat in ANONYMITY_PDF_PATTERNS):
            raise AssertionError(f"{pdf_path.name}: deanonymizing metadata, links or attachments")
    for p_idx, text in enumerate(page_texts, 1):
        if "??" in text:
            raise AssertionError(f"{pdf_path.name} page {p_idx} contains unresolved '??'")
        if enforce_anonymous:
            for label, pat in ANONYMITY_PDF_PATTERNS:
                if pat.search(text):
                    raise AssertionError(
                        f"{pdf_path.name} page {p_idx} leaked deanonymizing pattern {label!r}"
                    )

    # Require TeX build log (`<stem>-build.txt` or `<stem>.log`); never silently skip missing logs.
    build_log_path = directory / f"{stem}-build.txt"
    if not build_log_path.is_file():
        build_log_path = directory / f"{stem}.log"
    if not build_log_path.is_file():
        raise FileNotFoundError(
            f"Missing TeX build log for {pdf_path.name} (expected {stem}-build.txt or {stem}.log)"
        )
    log_text = build_log_path.read_text(encoding="utf-8", errors="replace")
    for bad in ("Overfull", "undefined", "multiply defined"):
        if bad in log_text:
            raise AssertionError(f"{build_log_path.name} contains forbidden diagnostic {bad!r}")

    if require_blg:
        blg_path = directory / f"{stem}.blg"
        if not blg_path.is_file():
            raise FileNotFoundError(f"Missing BibTeX log: {blg_path}")
        blg_text = blg_path.read_text(encoding="utf-8", errors="replace")
        if "Warning" in blg_text:
            raise AssertionError(f"{blg_path.name} contains BibTeX warning(s):\n{blg_text}")

    info: dict[str, int | str] = {"stem": stem, "kind": kind, "total_pages": total_pages}

    if exact_total_pages is not None:
        if total_pages != exact_total_pages:
            raise AssertionError(
                f"{pdf_path.name}: expected exactly {exact_total_pages} pages, got {total_pages}"
            )
    elif kind == "ec":
        if total_pages < 2:
            raise AssertionError(f"{pdf_path.name}: expected standalone cover + body (>= 2 pages)")
        if "Introduction" in page_texts[0]:
            raise AssertionError(f"{pdf_path.name}: Introduction bled onto cover page 1")
        if "Introduction" not in page_texts[1]:
            raise AssertionError(f"{pdf_path.name}: Introduction missing from page 2")
        refs_page = _find_refs_page(page_texts)
        body_pages = refs_page - 1
        info["refs_page"] = refs_page
        info["body_pages"] = body_pages
        if max_body_pages is not None and body_pages > max_body_pages:
            raise AssertionError(
                f"{pdf_path.name}: body_pages={body_pages} exceeds EC limit {max_body_pages} "
                f"(refs on page {refs_page})"
            )

    return info


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify compiled conference, summary, and preprint PDFs.")
    parser.add_argument("--dir", required=True, help="Directory containing compiled PDFs and logs.")
    parser.add_argument("--ec-stem", default="ec", help="Filename stem for anonymized EC PDF (default: ec).")
    parser.add_argument(
        "--summary-stem",
        default="summary",
        help="Filename stem for two-page summary PDF (default: summary).",
    )
    parser.add_argument(
        "--preprint-stem",
        default=None,
        help="Optional filename stem for standalone general preprint PDF (e.g. main).",
    )
    parser.add_argument(
        "--tectonic",
        default=None,
        help="Optional path to `tectonic` binary to compile `.tex` files before verification.",
    )
    args = parser.parse_args()

    target_dir = Path(args.dir).resolve()
    stems_to_compile = [args.ec_stem, args.summary_stem]
    if args.preprint_stem:
        stems_to_compile.append(args.preprint_stem)

    if args.tectonic:
        for stem in stems_to_compile:
            tex_file = target_dir / f"{stem}.tex"
            if not tex_file.is_file():
                print(f"FAIL: missing {tex_file}", file=sys.stderr)
                return 2
            proc = subprocess.run(
                [args.tectonic, "--only-cached", "--keep-logs", str(tex_file.name)],
                cwd=str(target_dir),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            (target_dir / f"{stem}-build.txt").write_text(
                proc.stdout + ("\n" + proc.stderr if proc.stderr else ""),
                encoding="utf-8",
            )
            if proc.returncode != 0:
                print(f"FAIL: tectonic failed on {tex_file.name} (exit {proc.returncode})", file=sys.stderr)
                return 1

    results = [
        check_pdf_artifact(
            target_dir,
            args.ec_stem,
            kind="ec",
            max_body_pages=18,
            require_blg=True,
            enforce_anonymous=True,
        ),
        check_pdf_artifact(
            target_dir,
            args.summary_stem,
            kind="summary",
            exact_total_pages=2,
            require_blg=False,
            enforce_anonymous=True,
        ),
    ]
    if args.preprint_stem:
        results.append(
            check_pdf_artifact(
                target_dir,
                args.preprint_stem,
                kind="preprint",
                require_blg=True,
                enforce_anonymous=False,
            )
        )
    for res in results:
        print(f"PASS: {res}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
