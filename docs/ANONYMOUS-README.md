# Witness-Certified Fair Allocation — Anonymous Reproduction Artifact

This anonymous artifact accompanies the manuscript *Three Witnesses Suffice for the MMS Guarantee of EFX: Query Complexity under Identical Additive Valuations*.

## Quick Reproduction

Run the following commands from the extracted artifact root with Python 3.10+ (`pytest`) and the Lean toolchain specified in `lean/lean-toolchain` (the Lean library has zero external / Mathlib dependencies):

```bash
cd lean
lake build
cd ..
python scripts/audit_lean_axioms.py
PYTHONPATH=src python -m pytest -v
python scripts/build_ec_submission.py --out-dir out
```

## Notes on Verification Scope

- **Lean 4.35 audit**: `scripts/audit_lean_axioms.py` verifies all 48 locked non-asymptotic declarations across 12 modules (zero `sorryAx`, standard axioms only, universally quantified over all $n, m, k \in \mathbb{N}$). See `docs/THEOREMS-AND-EVIDENCE.md` for the exact mapping to paper Proposition 2.3 through Theorem 6.1 and Appendix B, paper-only proofs (concavity obstruction, strictness for positive own value, asymptotic tightness, general-$n$ pre-sorted upper bound, fixed-output coverage barrier, asymptotic corollaries), and the finite-trace rational-to-real transfer.
- **Test suite**: All algorithmic, welfare, lower-bound, manuscript-structure, and citation tests execute without external dependencies. One maintainer-only test (`test_anonymous_bundle_collect_and_anonymity_audit`) is explicitly skipped in this distributed archive because the bundle-builder script is intentionally omitted.
- **Optional PDF layout check**: `scripts/build_ec_submission.py` derives anonymized `ec.tex`, `summary.tex`, and `references.bib` into `out/`. To compile and verify PDFs locally, supply the public `acmart` conference style files in `out/`, install PyMuPDF, and run with a cached Tectonic installation:

```bash
python scripts/verify_submission_pdfs.py --dir out --ec-stem ec --summary-stem summary --tectonic tectonic
```
