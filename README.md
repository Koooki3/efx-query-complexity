# Three Witnesses Suffice for the MMS Guarantee of EFX
## Query Complexity under Identical Additive Valuations

[![Lean 4.35](https://img.shields.io/badge/Lean-v4.35.0--rc2%20(48%20audited%2C%200%20sorry)-2b7a78)](lean/AuditAxioms.lean)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B%20(pytest)-3776ab)](pyproject.toml)
[![License: MIT / CC BY 4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC%20BY%204.0-blue)](LICENSE)

**Author**: Zihao Wang (Independent Researcher, `koooki3ovo@gmail.com`, ORCID: [0009-0005-2314-5629](https://orcid.org/0009-0005-2314-5629))
**Artifact Contents**: Standalone preprint LaTeX source (`paper/main.tex`), two-page technical summary (`paper/summary.tex`), verified bibliography (`paper/references.bib`, 25 entries), zero-dependency Lean 4.35 formalization (12 modules, 48 axiom-audited non-asymptotic declarations), valuation-isolated Python reference implementations and exhaustive verifiers, and double-blind review tooling.

---

## Overview & Main Results

We study the welfare guarantee and deterministic binary subset-comparison query complexity of **$k$-witness $\mathrm{EF1}$**: every bundle $B$ must contain $\min(k, |B|)$ distinct goods whose individual removal eliminates envy toward $B$ (placed at the tail of $B$ in the *certified* model, or merely existing in the *existential* model).

1. **Tight $\frac{10}{17}\text{-}\mathrm{MMS}$ from Three Witnesses (General Heterogeneous Additive Valuations)**: Every $3$-witness $\mathrm{EF1}$ allocation guarantees each agent at least $\frac{10}{17}$ of her maximin share ($\mathrm{MMS}_i$)—matching the exact uniform $\mathrm{MMS}$ guarantee of $\mathrm{EFX}$ and $\mathrm{PMMS}$ (Qin, 2026) and the $3$-witness upper-bound construction of Yamagata & Sumita (2026, Example 7.2) with only three witnesses. Unlike $\mathrm{EFX}$/$\mathrm{PMMS}$ (where Qin's three-piece weight leverages $v(g) \ge d$ on every positive good), $3$-witness $\mathrm{EF1}$ permits arbitrarily many small zero-discount non-witness goods and only $2d \le c$, which we handle with a four-piece non-concave weight $W_{36}$.
2. **Resolving the Yamagata & Sumita (2026, §7.1) Open Problem & Logarithmic $\frac{10}{17}\text{-}\mathrm{MMS}$ Partitions**: Under identical nonnegative additive valuations with unknown item order and arbitrary history-dependent (non-consistent) adversarial tie-breaking, Lock-and-Evict computes certified $k$-witness $\mathrm{EF1}$ in $O(k n^2 \log n\,(1 + \operatorname{lg}_+ m))$ comparisons—giving $\Theta(\log m)$ comparisons for constant $n$ and $k = 2$, and simultaneously delivering certified $3$-witness $\mathrm{EF1}$ and an $\mathrm{EFX}$-optimal $\frac{10}{17}\text{-}\mathrm{MMS}$ partition in $O(n^2 \log n\,(1 + \operatorname{lg}_+ m))$ comparisons at $k = 3$.
3. **Matching Certified & Existential Complexity Across Parameter Regimes (and Tie Models)**: All upper bounds resist stateful adversarial ties, while all matching lower bounds already hold under stateless standard $\le$ ties. Certification and tie-robustness incur zero asymptotic overhead across every regime we close (fixed-$n$ sublinear $k$, sparse $n < m < 2n$, and polynomial $n = \lfloor m^\alpha \rfloor$). We also establish the exact $\mathrm{EFX}_0$ witness threshold $k_* = m - n + 1$, a query symmetric-difference size lower bound ($\sum |X_\ell \triangle Y_\ell| \ge m - n$), an explicit $1/9$ unified joint lower bound for $m \ge 2n$, and exact unsorted ($S(m, n)$) and pre-sorted ($\sum_{s=1}^n S(m - n, s)$) universal $\mathrm{EFX}_0$ menu sizes (advice complexity).
4. **Zero-Dependency Lean 4.35 Verification**: 48 non-asymptotic algorithmic, welfare, structural, and decision-tree declarations (universally quantified over all $n, m, k \in \mathbb{N}$) across 12 modules—including general Sort+LPT—compile offline with zero external dependencies, zero `sorryAx`, and standard Lean axioms only.

Version 1.0.1 added a four-bundle obstruction to concave weights within the local certificate framework, traced the method to Chen et al. (2013) via Qin, and distinguished exact ties from comparison errors. Version 1.0.2 refreshes the manuscript presentation with precompiled deterministic vector figures (`paper/figures/`, `scripts/generate_figures.py`, `paper/ai4math_visual.sty`), an explicit rational-to-real transfer bridge in `paper/summary.tex`, and strengthened PDF/anonymity auditing in `scripts/build_anonymous_bundle.py`. All main guarantees and the 48 axiom-audited Lean 4.35 declarations are unchanged. The archived Zenodo DOI identifies v1.0.0 only.

The Lean audit covers the weak per-partition welfare inequality. The concavity obstruction, strictness, tightness, transfer to real values, the general pre-sorted upper bound, the coverage barrier and asymptotic deductions use paper proofs. The Python implementation is tested separately.

All non-asymptotic bounds use $\operatorname{lg}_+(x) := \lceil \log_2 \max(1, x) \rceil$ ($0$ queries suffice for $m \le n$).

| Setting / Parameter Regime ($m \ge n + 1$, $t := \min(nk, m)$) | Guarantee or Query Bound | Paper Reference | Lean 4.35 Module |
|---|---|---|---|
| General heterogeneous additive, $k = 3$ | $\frac{10}{17}\text{-}\mathrm{MMS}_i$ for every agent $i$ (tight) | Thm. 3.1 | `EFXQuery.WelfareMMS` |
| Single additive agent, certified $3$-witness $\mathrm{EF1}$ + $\frac{10}{17}\text{-}\mathrm{MMS}_i$ | $O\bigl(n^2 \log n\,(1 + \operatorname{lg}_+ m)\bigr)$ comparisons | Cor. 3.2 | `WelfareMMS` + `TheoremESorted` |
| Exact $\mathrm{EFX}_0$ witness threshold & query-size LB | $k_* = m - n + 1$; $\sum |X_\ell \triangle Y_\ell| \ge m - n$ | Props. 2.3, 5.2 | `EFXQuery.WelfareMMS` |
| Fixed $n \ge 2$, constant $k \ge 1$ | $\Theta(\log m)$ | Thms. 4.3, 4.5, 5.1 | `TheoremD`, `TheoremE`, `TheoremESorted`, `LowerBoundsF1F3` |
| Fixed $n \ge 2$, $1 \le k \le m^{1-\varepsilon}$ (fixed $\varepsilon \in (0,1)$) | $\Theta_{n,\varepsilon}(k \log m)$ | Thms. 4.3, 5.8; Cor. 5.11; App. B | `TheoremESorted`, `LowerBoundsJoint`, `LowerBoundsF1F3` |
| Sparse $n < m < 2n$, $3 \le k \le m$ | $\Theta\bigl(n + (m - n)\log n\bigr)$ | Thms. 5.12, 5.14, 5.16; Cor. 5.17 | `SparseRegime`, `SparseUpperBound` |
| Dense $n \ge 2, m \ge 2n, 3 \le k \le m$ | $d \ge \frac{1}{9}\,t \log_2(nm/t)$ (LB only) | Thms. 5.6, 5.8, 5.10 | `EFXQuery.LowerBoundsJoint` |
| Polynomial $n = \lfloor m^\alpha \rfloor$ ($0 < \alpha < 1$), $k \ge \lceil m/n \rceil$ | $\Theta_\alpha(m \log m)$ | Thm. 5.10, Prop. 4.6; Cor. 5.11 | `LowerBoundsJoint`, `SortLPT` |
| Pre-sorted strict positive ranking ($m \ge n + 1$) | Exact menu $\sum_{s=1}^n S(m - n, s)$; $\Theta((m-n)\log\min(n, m-n))$ ($t \ge 2$), exact $m - 3$ ($n = 2$) | Thm. 6.1 | `EFXQuery.TheoremC` (menu & $n=2$ bounds) |
| Fixed $n \ge 2$, $k = \Theta(m)$ (incl.\ $k = m$) | $\Omega_n(m)$ to $O(m \log m)$ (open gap) | Thm. 5.4, Prop. 4.6, Prop. 6.2 | `LowerBoundsF2`, `SortLPT` + paper barrier |

See [docs/THEOREMS-AND-EVIDENCE.md](docs/THEOREMS-AND-EVIDENCE.md) for the full symbol-by-symbol matrix and explicit formalization boundaries (including why the general-$n$ pre-sorted upper bound, the fixed-output coverage barrier, and asymptotic corollaries remain paper proofs, and how finite-trace rational `QVal` verification transfers to $\mathbb{R}_{\ge 0}$).

---

## Repository Structure

```text
├── paper/
│   ├── main.tex                  # Standalone general preprint (arXiv-compatible, single-column)
│   ├── summary.tex               # Two-page anonymous technical summary
│   ├── references.bib            # Verified BibTeX bibliography (25 entries, 0 warnings)
│   ├── ai4math_visual.sty        # Pure-ASCII vector styling package
│   ├── figures/                  # Precompiled deterministic vector PDFs (Fig. 1 & Fig. 2)
│   └── figures_src/              # Standalone TikZ source for Fig. 2
├── lean/
│   ├── lean-toolchain            # Pinned Lean v4.35.0-rc2 (zero Mathlib / network dependencies)
│   ├── lakefile.toml             # Lake package manifest (`EFXQuery`)
│   ├── EFXQuery.lean             # Root library import
│   ├── AuditAxioms.lean          # Tracked `#print axioms` audit for all 48 locked declarations
│   └── EFXQuery/                 # 12 modular formalization files
├── src/efx_query/
│   ├── oracle.py                 # Valuation-isolated stateful adversarial comparison oracle
│   ├── algorithms.py             # Lock-and-Evict (Linear/Sorted), n=2, Sort+LPT, BFPRT+LPT
│   └── lower_bounds.py           # Exact combinatorial, MMS, and sharpness verifiers
├── tests/                        # Self-contained pytest verification & manuscript hygiene suite
├── scripts/
│   ├── audit_lean_axioms.py      # Reproducible Lean axiom & symbol-set checker
│   ├── build_ec_submission.py    # Derives anonymized ACM `acmart` wrapper from `paper/main.tex`
│   ├── build_anonymous_bundle.py # Builds anonymity-checked `.zip` artifact for double-blind review
│   ├── verify_submission_pdfs.py # Compiled PDF page-cap, log, BibTeX, and anonymity verifier
│   └── generate_figures.py       # Standalone deterministic vector figure generator
├── docs/
│   ├── THEOREMS-AND-EVIDENCE.md  # Theorem-to-Lean-to-test matrix and formalization boundaries
│   ├── NOVELTY-AND-CITATIONS.md  # Theorem-level comparison against prior work
│   └── ANONYMOUS-README.md       # Standalone README embedded inside double-blind review zips
├── .github/workflows/ci.yml      # GitHub Actions CI (Python tests + Lean 4.35 build & audit)
├── CITATION.cff                  # GitHub & Zenodo native citation metadata
└── LICENSE                       # Dual license: MIT (code/Lean) + CC BY 4.0 (paper/docs)
```

---

## Quickstart & Reproduction

### 1. Lean 4.35 Cold Build & 48-Declaration Axiom Audit

Requires [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0-rc2` from `lean/lean-toolchain`; zero external Lean packages required):

```bash
cd lean
lake build
cd ..
python scripts/audit_lean_axioms.py
```

### 2. Python Reference Algorithms, Exhaustive Verification & Manuscript Hygiene

Clone the tag or extract the complete source ZIP into its own directory. For the release ZIP, first verify its SHA-256 against the release checksums. Run the commands from the root. The anonymous builder checks the Git index in a checkout and the bundled SHA-256 inventory in an archive. Changes to covered files invalidate the archive inventory. Use a checkout for development. Git is required for the test that creates an isolated checkout.

Requires Python 3.10+ and `pytest` (optional `pymupdf` enables the compiled PDF negative-control test):

```bash
PYTHONPATH=src python -m pytest -v
```

### 3. Building the Standalone Preprint or Anonymized Review Package

```bash
# Compile standalone general preprint (from paper/)
(cd paper && pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex)

# Derive anonymized ACM conference wrapper (strips author identity; configure `--ec-style` as needed)
python scripts/build_ec_submission.py --out-dir build/review --submission-id XXX

# Build self-contained, anonymity-checked review bundle (.zip)
python scripts/build_anonymous_bundle.py --out build/efx-query-anonymous.zip
```

---

## Release verification

The PDF and source ZIP use separate licenses. Verify SHA256SUMS.txt against the downloaded assets. The release workflow signs their verified digests using GitHub Actions. This attests to release checksums, not to the author’s personal identity or a reproducible TeX build. For each asset, run the following from the download directory, substituting the ZIP filename to verify the archive.

~~~bash
gh attestation verify main.pdf --repo Koooki3/efx-query-complexity --predicate-type https://github.com/Koooki3/efx-query-complexity/release-checksums/v1
~~~

BUNDLE.sha256 covers only the anonymous builder inputs, normalizing CRLF to LF. The archive checksum above protects the entire ZIP, including that inventory.

## Citation

Cite the [revised paper](https://github.com/Koooki3/efx-query-complexity/releases/download/v1.0.2/main.pdf) for the paper and the [v1.0.2 release](https://github.com/Koooki3/efx-query-complexity/releases/tag/v1.0.2) for the software. The earlier [v1.0.0 preprint](https://doi.org/10.5281/zenodo.25496009) remains available. See [`CITATION.cff`](CITATION.cff), or use the BibTeX entry below:

```bibtex
@misc{wang2026threewitnesses,
  author       = {Wang, Zihao},
  title        = {{Three Witnesses Suffice for the MMS Guarantee of EFX: Query Complexity under Identical Additive Valuations}},
  year         = {2026},
  url          = {https://github.com/Koooki3/efx-query-complexity/releases/tag/v1.0.2},
  howpublished = {GitHub revision, version 1.0.2}
}
```

---

## Transparency Statement on AI Assistance

The author directed the research and takes responsibility for the results. OpenAI Codex and Google Gemini assisted with mathematical exploration, proof construction, manuscript drafting and revision, Python implementation, testing, and Lean formalization. Google AI Mode also supplied simulated reviewer feedback. AI-generated reviews suggested additional results and proof strategies. These reviews were internal checks and did not constitute independent peer review.

---

## License & Contact

- **Code, Lean 4 proofs, scripts, and tests**: [MIT License](LICENSE)
- **Manuscript sources (`paper/`) and documentation (`docs/`, `README.md`)**: [CC BY 4.0](LICENSE)
- **Contact**: Zihao Wang (`koooki3ovo@gmail.com`)
