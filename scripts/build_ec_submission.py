#!/usr/bin/env python3
"""Generate anonymized ACM conference (`acmart`) submission sources from `paper/main.tex`.

Writes derived `ec.tex`, `summary.tex`, and `references.bib` into an output directory
without mutating `paper/main.tex`.

Notes:
- Strips author identity (name, affiliation, email) from `paper/main.tex` to enforce
  double-blind reviewing (`\\author{Submission XXX}` by default).
- Emits `\\maketitle\\clearpage` so the Introduction begins on physical page 2 (standalone
  cover page) and keeps body layout within the 18-page conference body cap.
- Pass `--ec-style <style-package>` to select the target conference style file (defaults to
  `acm-ec-26` for local layout verification).
"""

from __future__ import annotations

import argparse
import re
import shutil
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parents[1]
MAIN_TEX = REPO_ROOT / "paper" / "main.tex"
SUMMARY_TEX = REPO_ROOT / "paper" / "summary.tex"
REFS_BIB = REPO_ROOT / "paper" / "references.bib"
VISUAL_STY = REPO_ROOT / "paper" / "ai4math_visual.sty"
FIGURES_DIR = REPO_ROOT / "paper" / "figures"

ALLOWED_FIGURE_REL_RE = re.compile(r"^figures/[A-Za-z0-9._-]+\.pdf$")
PDF_ANON_FORBIDDEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("windows_user_path", re.compile(r"[A-Za-z]:[/\\]Users[/\\]", re.IGNORECASE)),
    ("macos_user_path", re.compile(r"/Users/[A-Za-z0-9._-]+/")),
    ("unix_home_path", re.compile(r"/home/[A-Za-z0-9._-]+/")),
    ("preprint_identifier", re.compile(r"10\.5281/zenodo\.|ssrn\.com/", re.IGNORECASE)),
    ("author_email", re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")),
    ("github_repo_url", re.compile(r"github\.com/[A-Za-z0-9._-]+", re.IGNORECASE)),
    ("independent_researcher", re.compile(r"\bIndependent\s+Researcher\b", re.IGNORECASE)),
)


def discover_figure_pdfs(figures_dir: Path = FIGURES_DIR) -> dict[str, bytes]:
    """Discover single-level external vector PDFs matching `^figures/[A-Za-z0-9._-]+\\.pdf$`."""
    found: dict[str, bytes] = {}
    if not figures_dir.is_dir():
        return found
    for item in sorted(figures_dir.rglob("*")):
        if item.is_dir():
            continue
        rel = f"figures/{item.relative_to(figures_dir).as_posix()}"
        if (
            "\\" in rel
            or ".." in rel
            or item.name.startswith(".")
            or not ALLOWED_FIGURE_REL_RE.fullmatch(rel)
        ):
            raise ValueError(f"Disallowed or unsafe figure path in paper/figures: {rel!r}")
        found[rel] = item.read_bytes()
    return found


def audit_figure_pdf_bytes(pdf_bytes: bytes, member_name: str) -> list[str]:
    """Audit binary figure PDF via PyMuPDF text/metadata/link anonymity scan and zero Type-3 font check."""
    import pymupdf  # type: ignore[import-not-found]

    violations: list[str] = []
    try:
        doc = pymupdf.open(stream=pdf_bytes, filetype="pdf")
    except Exception as exc:
        return [f"{member_name}: unreadable PDF ({exc})"]
    try:
        if len(doc) == 0:
            return [f"{member_name}: empty PDF document"]
        if doc.embfile_count() > 0:
            violations.append(f"{member_name}: embedded file attachments are forbidden")
        meta_blob = "\n".join(f"{k}={v or ''}" for k, v in (doc.metadata or {}).items())
        toc_blob = str(doc.get_toc())
        text_chunks: list[str] = []
        link_chunks: list[str] = []
        type3_fonts: list[str] = []
        for idx in range(len(doc)):
            page = doc[idx]
            text_chunks.append(page.get_text("text"))
            link_chunks.append(str(page.get_links()))
            for font in page.get_fonts(full=True):
                if len(font) > 3 and "type3" in str(font[2]).lower():
                    type3_fonts.append(str(font[3]))
        if type3_fonts:
            violations.append(f"{member_name}: Type-3 bitmap fonts detected: {sorted(set(type3_fonts))}")
        blob = "\n".join(text_chunks + link_chunks + [meta_blob, toc_blob])
        for label, pat in PDF_ANON_FORBIDDEN_PATTERNS:
            if pat.search(blob):
                violations.append(f"{member_name}: matched forbidden anonymous PDF pattern {label!r}")
    finally:
        doc.close()
    return violations

AUTHOR_BLOCK_RE = re.compile(r"\\author\{(?:[^{}]|\{[^{}]*\})*\}", re.DOTALL)
DATE_BLOCK_RE = re.compile(r"(?m)^\\date\{[^\r\n]*\}[ \t]*\r?$")


def anonymize_preprint_tex(main_text: str) -> str:
    """Return an anonymized standalone `article` copy of `paper/main.tex` for double-blind artifacts."""
    out = AUTHOR_BLOCK_RE.sub(r"\\author{Anonymous Submission}", main_text, count=1)
    out = DATE_BLOCK_RE.sub(r"\\date{}", out, count=1)
    return out


def build_ec_tex(
    main_text: str,
    *,
    submission_id: str = "XXX",
    ec_style: str = "acm-ec-26",
) -> str:
    """Derive an anonymized ACM conference (`acmart`) submission wrapper with standalone cover page."""
    body_start = main_text.index(r"\newcommand{\N}")
    body = main_text[body_start:]
    body = AUTHOR_BLOCK_RE.sub(
        lambda _m: f"\\author{{Submission {submission_id}}}",
        body,
        count=1,
    )
    body = DATE_BLOCK_RE.sub(r"\\date{}", body, count=1)
    body = (
        body.replace(r"\maketitle", "", 1)
        .replace(r"\end{abstract}", "\\end{abstract}\n\\maketitle\\clearpage", 1)
        .replace(r"\title{", r"\title[Three Witnesses Suffice for the MMS Guarantee of EFX]{", 1)
        .replace(
            "\\bibliographystyle{plainnat}\n\\bibliography{references}\n",
            "",
        )
        .replace(
            "\\bibliographystyle{plain}\n\\bibliography{references}\n",
            "",
        )
        .replace(
            r"\appendix",
            "\\bibliographystyle{ACM-Reference-Format}\n\\bibliography{references}\n\\clearpage\n\\appendix",
            1,
        )
    )
    if ec_style == "acm-ec-26":
        # The local preview should not claim submission to the previous conference.
        body = body.replace(
            r"\maketitle\clearpage",
            r"\fancypagestyle{firstpagestyle}{\fancyhf{}\renewcommand{\headrulewidth}{0pt}}" "\n"
            r"\maketitle\clearpage",
            1,
        )
    preamble = (
        f"% Anonymized ACM conference submission wrapper (`{ec_style}`).\n"
        + "\\documentclass[format=acmsmall,review=false]{acmart}\n"
        + f"\\usepackage{{{ec_style}}}\n"
        + "\\usepackage{booktabs}\n"
        + "\\usepackage{graphicx}\n"
        + "\\usepackage[ruled,vlined,linesnumbered]{algorithm2e}\n"
        + "\\usepackage[theme=tcs]{ai4math_visual}\n"
        + "\\aiAlgoSetup\n"
        + "\\setcitestyle{authoryear}\n"
        + "\\theoremstyle{remark}\n"
        + "\\AtBeginDocument{\\theoremstyle{remark}\\newtheorem{remark}[theorem]{Remark}}\n"
    )
    return preamble + body


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Generate anonymized ACM conference (`acmart`) and two-page summary LaTeX files from `paper/`."
    )
    parser.add_argument(
        "--out-dir",
        required=True,
        help="Destination directory for generated ec.tex, summary.tex, and references.bib.",
    )
    parser.add_argument(
        "--submission-id",
        default="XXX",
        help="Submission number to embed in `\\author{Submission <id>}` (default: XXX).",
    )
    parser.add_argument(
        "--ec-style",
        default="acm-ec-26",
        help="Conference LaTeX style package name (default: acm-ec-26).",
    )
    args = parser.parse_args()

    out_dir = Path(args.out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    main_text = MAIN_TEX.read_text(encoding="utf-8")
    (out_dir / "ec.tex").write_text(
        build_ec_tex(main_text, submission_id=args.submission_id, ec_style=args.ec_style),
        encoding="utf-8",
        newline="\n",
    )
    if SUMMARY_TEX.is_file():
        shutil.copy2(SUMMARY_TEX, out_dir / "summary.tex")
    shutil.copy2(REFS_BIB, out_dir / "references.bib")
    if VISUAL_STY.is_file():
        shutil.copy2(VISUAL_STY, out_dir / "ai4math_visual.sty")
    figure_pdfs = discover_figure_pdfs(FIGURES_DIR)
    for rel, raw in sorted(figure_pdfs.items()):
        violations = audit_figure_pdf_bytes(raw, rel)
        if violations:
            raise ValueError("Figure PDF audit failed:\n  " + "\n  ".join(violations))
        dest = out_dir / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
    print(
        f"Generated anonymized EC ({args.ec_style}) and summary submission sources in {out_dir} "
        f"({len(figure_pdfs)} external vector figures copied and audited)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
