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
        + "\\usepackage{tikz}\n"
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
    print(f"Generated anonymized EC ({args.ec_style}) and summary submission sources in {out_dir}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
