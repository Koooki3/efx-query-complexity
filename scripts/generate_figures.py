#!/usr/bin/env python3
"""Deterministic analytical-geometry & TikZ-standalone figure generator for `efx-query`.

Generates external ACM-TAPS-compliant vector PDFs in `paper/figures/`:
1. `fig1_w36_weight.pdf`: Exact four-piece homogeneous weight `W_36(c, x)` computed from
   `efx_query.w36_weight` (matching `EFXQuery/WelfareMMS.lean`), contrasting upper envelope
   `min(30x, 18c)`, lower bound `24x` on `[0, 7/10]`, the four concavity-obstruction test
   points (`(1/5, 6c)`, `(1/2, 12c)` strictly below concave chord `(1/5, 6c)--(7/10, 18c)` at
   `13.2c`, `(7/10, 18c)`, `(1, 18c)`), and the three-witness discount gap.
2. `fig2_bracket.pdf`: Offline `TikZ standalone` contracting active bracket `[lo, hi] -> [lo', hi']`
   for Lock-and-Evict (compiled from `paper/figures_src/fig2_bracket.tex`).

Domain palette: `tcs_econcs` (#1F5A96, #C44E1C, #1F2933, #64748B).
Zero bare runtime `assert` statements; fails closed under Python `-O` / `PYTHONOPTIMIZE`.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path
from typing import Any

PLOT_SCRIPT_MODE = "analytical_geometry"

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))


def require_no_optimize() -> None:
    env_opt = os.environ.get("PYTHONOPTIMIZE", "").strip()
    if (not __debug__) or (env_opt not in ("", "0")):
        raise RuntimeError("FIGURE_GEN_FAILURE: refusing to run under Python -O / PYTHONOPTIMIZE.")


require_no_optimize()

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from efx_query import w36_weight

TCS_BLUE = "#1F5A96"
TCS_VERMILION = "#C44E1C"
TCS_INK = "#1F2933"
TCS_SLATE = "#64748B"
TCS_GRID = "#D9E2EC"
TCS_TINT = "#EEF4FA"
TCS_WARN_TINT = "#FBF2EC"

SOURCE_DATE_EPOCH_LOCK = "1704067200"

def _save_dual_figure_impl(
    fig: Any,
    pdf_out: Path,
    png_out: Path | None = None,
    *,
    tight: bool = False,
    png_dpi: int = 180,
    audit_width_pt: float = 396.0,
    fail_pt: float = 6.5,
    warn_pt: float = 7.5,
    source_date_epoch: str = SOURCE_DATE_EPOCH_LOCK,
) -> dict[str, Any]:
    try:
        from mri.visual_kit.style import save_dual_figure  # type: ignore[import-not-found]
        return save_dual_figure(
            fig, pdf_out, png_out=png_out, tight=tight, png_dpi=png_dpi,
            audit_width_pt=audit_width_pt, fail_pt=fail_pt, warn_pt=warn_pt,
            source_date_epoch=source_date_epoch,
        )
    except ImportError:
        os.environ["SOURCE_DATE_EPOCH"] = source_date_epoch
        pdf_out.parent.mkdir(parents=True, exist_ok=True)
        bbox = "tight" if tight else None
        fig.savefig(
            pdf_out, format="pdf", bbox_inches=bbox,
            metadata={"Creator": "", "Producer": "", "Title": "", "CreationDate": None},
        )
        if png_out is not None:
            png_out.parent.mkdir(parents=True, exist_ok=True)
            fig.savefig(png_out, format="png", dpi=png_dpi, bbox_inches=bbox)
        return {"pdf": str(pdf_out), "mode": "standalone_matplotlib"}


def _compile_tikz_standalone_impl(
    tex_src: Path,
    pdf_out: Path,
    *,
    png_out: Path | None = None,
    png_dpi: int = 180,
    target_width_pt: float = 396.0,
) -> dict[str, Any]:
    try:
        from mri.visual_kit.style import compile_tikz_standalone  # type: ignore[import-not-found]
        return compile_tikz_standalone(
            tex_src, pdf_out, png_out=png_out, png_dpi=png_dpi, target_width_pt=target_width_pt
        )
    except ImportError:
        import shutil as _shutil, subprocess as _sp, tempfile as _tf
        if _shutil.which("pdflatex") is None:
            raise RuntimeError("pdflatex is required to recompile standalone TikZ figures.")
        src_text = tex_src.read_text(encoding="utf-8")
        det_hdr = "\\pdfinfoomitdate=1\\pdfsuppressptexinfo=-1\\pdftrailerid{}\n"
        if "\\documentclass" in src_text:
            full_tex = src_text if "\\pdfinfoomitdate" in src_text else (det_hdr + src_text)
        else:
            full_tex = (
                det_hdr
                + "\\documentclass[tikz,border=2pt]{standalone}\n"
                + "\\usepackage{amsmath,amssymb,tikz}\n"
                + "\\usetikzlibrary{arrows.meta,positioning,calc,fit,backgrounds,shapes.geometric}\n"
                + "\\usepackage{ai4math_visual}\n\\begin{document}\n"
                + src_text.rstrip()
                + "\n\\end{document}\n"
            )
        with _tf.TemporaryDirectory() as td:
            tdp = Path(td)
            sty_src = REPO_ROOT / "paper" / "ai4math_visual.sty"
            if sty_src.is_file():
                _shutil.copy2(sty_src, tdp / "ai4math_visual.sty")
            work_tex = tdp / tex_src.name
            work_tex.write_text(full_tex, encoding="utf-8", newline="\n")
            env = dict(os.environ)
            env["SOURCE_DATE_EPOCH"] = SOURCE_DATE_EPOCH_LOCK
            _sp.run(
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", work_tex.name],
                cwd=str(tdp), env=env, check=True, capture_output=True, text=True,
            )
            pdf_out.parent.mkdir(parents=True, exist_ok=True)
            _shutil.copy2(tdp / f"{tex_src.stem}.pdf", pdf_out)
        return {"pdf": str(pdf_out), "mode": "standalone_pdflatex"}


def evaluate_w36_exact_series(c_scale: int = 1000) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Evaluate exact integer `w36_weight(c_scale, x_int) / c_scale` on `[0, c_scale]`."""
    xs_int = np.arange(0, c_scale + 1, dtype=int)
    u = xs_int / float(c_scale)
    w = np.array([w36_weight(c_scale, int(xi)) / float(c_scale) for xi in xs_int], dtype=float)
    upper_30 = 30.0 * u
    lower_24 = 24.0 * u
    return u, w, upper_30, lower_24


def generate_fig1_w36_weight(pdf_out: Path, png_out: Path | None = None) -> dict[str, Any]:
    """Render exact `W_36(c, x)` curve with four concavity-obstruction points and discount callout."""
    c_scale = 1000
    u, w, upper_30, lower_24 = evaluate_w36_exact_series(c_scale)

    # Exact four concavity-obstruction points from Section 2.1 (evaluated via w36_weight)
    obs_x_int = [200, 500, 700, 1000]
    obs_u = np.array([xi / float(c_scale) for xi in obs_x_int], dtype=float)
    obs_w = np.array([w36_weight(c_scale, xi) / float(c_scale) for xi in obs_x_int], dtype=float)
    # Concave chord from (1/5, 6c) to (7/10, 18c) at x/c = 1/2 gives (2/5)*6c + (3/5)*18c = 13.2c
    chord_u = np.array([obs_u[0], obs_u[2]], dtype=float)
    chord_w = np.array([obs_w[0], obs_w[2]], dtype=float)
    chord_mid_y = (2.0 / 5.0) * obs_w[0] + (3.0 / 5.0) * obs_w[2]

    rc = {
        "text.usetex": False,
        "font.family": "serif",
        "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
        "mathtext.fontset": "cm",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "font.size": 9.8,
        "axes.titlesize": 10.0,
        "axes.labelsize": 10.0,
        "xtick.labelsize": 9.6,
        "ytick.labelsize": 9.6,
        "axes.edgecolor": TCS_INK,
        "axes.linewidth": 0.8,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "savefig.dpi": 300,
    }

    with plt.rc_context(rc):
        # 5.50 in = 396.0pt -> aspect 0.313 (>= 0.22); at 0.84\textwidth:
        # article 468pt -> 393pt x 123pt (scale=0.99, min_eff>=9.4pt);
        # acmsmall 396pt -> 333pt x 104pt (scale=0.84, min_eff>=8.05pt, Delta height <= 0).
        fig, ax = plt.subplots(figsize=(5.50, 1.72))
        fig.subplots_adjust(left=0.095, right=0.985, top=0.945, bottom=0.245)

        # Shaded three-witness discount region 30x - W_36(c, x) on [1/5, 1]
        mask_disc = u >= obs_u[0]
        ax.fill_between(u[mask_disc], w[mask_disc], upper_30[mask_disc], color=TCS_TINT, alpha=0.95, zorder=1)

        # Knot vertical guides
        for ku, kw in zip(obs_u, obs_w):
            ax.plot([ku, ku], [0.0, kw], color=TCS_GRID, linewidth=0.75, zorder=1)

        # Reference lines: 30x, 18c cap, 24x lower bound on [0, 7/10]
        ax.plot(u, upper_30, color=TCS_SLATE, linestyle="--", linewidth=0.95, zorder=2)
        ax.plot([0.0, 1.0], [18.0, 18.0], color=TCS_SLATE, linestyle="--", linewidth=0.85, zorder=2)
        mask_24 = u <= obs_u[2] + 1e-9
        ax.plot(u[mask_24], lower_24[mask_24], color=TCS_INK, linestyle=":", linewidth=1.25, zorder=3)

        # Concave chord (1/5, 6c) -- (7/10, 18c) exposing upward bend at x/c = 1/2
        ax.plot(chord_u, chord_w, color=TCS_VERMILION, linestyle="--", linewidth=1.15, zorder=4)
        ax.plot([0.5, 0.5], [obs_w[1], chord_mid_y], color=TCS_VERMILION, linewidth=1.15, zorder=4)

        # Main W_36(c, x) four-piece curve
        ax.plot(u, w, color=TCS_BLUE, linewidth=2.15, zorder=5)

        # Highlight the four concavity-obstruction test points (Section 2.1)
        ax.scatter(
            obs_u[[0, 2, 3]],
            obs_w[[0, 2, 3]],
            s=30,
            color=TCS_BLUE,
            edgecolors="white",
            linewidths=0.6,
            zorder=6,
        )
        ax.scatter(
            [obs_u[1]],
            [obs_w[1]],
            s=38,
            marker="s",
            color=TCS_VERMILION,
            edgecolors="white",
            linewidths=0.6,
            zorder=7,
        )
        ax.scatter(
            [0.5],
            [chord_mid_y],
            s=28,
            marker="o",
            facecolors="white",
            edgecolors=TCS_VERMILION,
            linewidths=1.25,
            zorder=7,
        )

        # Witness discount double arrow at x/c = 0.88 (W_36 = 18c, 30x = 26.4c)
        x_arrow = 0.88
        ax.annotate(
            "",
            xy=(x_arrow, 30.0 * x_arrow - 0.25),
            xytext=(x_arrow, 18.0 + 0.25),
            arrowprops={"arrowstyle": "<->", "color": TCS_VERMILION, "lw": 1.35, "shrinkA": 0, "shrinkB": 0},
            zorder=6,
        )

        # Direct curve labels (all horizontal, zero overlap, >= 9.6pt native -> >= 8.06pt at 0.84*396pt)
        ax.text(0.845, 27.6, r"$30x$", color=TCS_SLATE, fontsize=9.6, ha="right", va="center", zorder=6)
        ax.text(0.89, 15.8, r"$W_{36}(c, x)$", color=TCS_BLUE, fontsize=9.8, fontweight="bold", ha="center", va="top", zorder=6)
        ax.annotate(
            r"$24x$ ($x \leq 7c/10$)",
            xy=(0.38, 24.0 * 0.38),
            xytext=(0.34, 3.4),
            fontsize=9.6,
            color=TCS_INK,
            ha="center",
            va="center",
            arrowprops={"arrowstyle": "->", "color": TCS_INK, "lw": 0.8, "shrinkA": 2, "shrinkB": 2},
            zorder=6,
        )

        # Concavity obstruction callout pointing cleanly to (0.5, 13.2c) vs (0.5, 12c)
        ax.annotate(
            "Non-concavity at $x = c/2$:\nchord $13.2c > 12c$ ($11/30 > 1/3$)",
            xy=(0.505, 0.5 * (obs_w[1] + chord_mid_y)),
            xytext=(0.76, 6.2),
            fontsize=9.6,
            color=TCS_VERMILION,
            ha="center",
            va="center",
            bbox={"boxstyle": "round,pad=0.20", "fc": TCS_WARN_TINT, "ec": TCS_VERMILION, "lw": 0.75},
            arrowprops={"arrowstyle": "->", "color": TCS_VERMILION, "lw": 0.95, "shrinkA": 2, "shrinkB": 3},
            zorder=7,
        )

        # Witness discount callout box cleanly placed in open upper-left space
        ax.annotate(
            "Three-witness discount ($x \\geq d,\\ 2d \\leq c$):\n$\\Delta(x) := 30x - W_{36}(c, x)$\n$\\Delta(x) \\geq 10d - 2c$",
            xy=(x_arrow - 0.015, 22.8),
            xytext=(0.03, 24.8),
            fontsize=9.6,
            color=TCS_INK,
            ha="left",
            va="center",
            bbox={"boxstyle": "round,pad=0.21", "fc": "white", "ec": TCS_GRID, "lw": 0.85},
            arrowprops={"arrowstyle": "->", "color": TCS_VERMILION, "lw": 0.95, "shrinkA": 3, "shrinkB": 2},
            zorder=7,
        )

        ax.set_xlim(0.0, 1.03)
        ax.set_ylim(0.0, 31.2)
        ax.set_xticks([0.0, 0.2, 0.5, 0.7, 1.0])
        ax.set_xticklabels(["0", "1/5", "1/2", "7/10", "1"])
        ax.set_yticks([0.0, 6.0, 12.0, 18.0, 30.0])
        ax.set_yticklabels(["0", "6", "12", "18", "30"])
        ax.set_xlabel(r"Normalized good value $x / c$", labelpad=2)
        ax.set_ylabel(r"Weight $W_{36} / c$", labelpad=3)

        res = _save_dual_figure_impl(
            fig,
            pdf_out,
            png_out=png_out,
            tight=False,
            png_dpi=180,
            audit_width_pt=396.0,
            fail_pt=6.5,
            warn_pt=7.5,
            source_date_epoch=SOURCE_DATE_EPOCH_LOCK,
        )
        plt.close(fig)
        return res


def main(argv: list[str] | None = None) -> int:
    require_no_optimize()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fig-dir", type=Path, default=REPO_ROOT / "paper" / "figures")
    parser.add_argument("--src-dir", type=Path, default=REPO_ROOT / "paper" / "figures_src")
    parser.add_argument("--png-dir", type=Path, default=REPO_ROOT / "work" / "fig_previews")
    args = parser.parse_args(argv)

    args.fig_dir.mkdir(parents=True, exist_ok=True)
    args.png_dir.mkdir(parents=True, exist_ok=True)

    r1 = generate_fig1_w36_weight(
        args.fig_dir / "fig1_w36_weight.pdf",
        args.png_dir / "fig1_w36_weight.png",
    )
    r2 = _compile_tikz_standalone_impl(
        args.src_dir / "fig2_bracket.tex",
        args.fig_dir / "fig2_bracket.pdf",
        png_out=args.png_dir / "fig2_bracket.png",
        png_dpi=180,
        target_width_pt=396.0,
    )
    print(json.dumps({"fig1_w36": r1, "fig2_bracket": r2}, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
