#!/usr/bin/env python3
"""Tracked reproducible Lean axiom audit for EFX Query Complexity.

Runs `lake env lean AuditAxioms.lean` against the compiled 12-module `EFXQuery`
library and strictly asserts:
  1. Every locked declaration in `EXPECTED_ALLOWED_AXIOMS` (48 declarations)
     appears in Lean's `#print axioms` output (no missing/renamed symbol).
  2. No unexpected declaration is emitted.
  3. Each declaration's actual axiom set is a subset of its locked allowed
     axiom set (zero `sorryAx`, zero custom axioms, and constructive/pure
     declarations remain free of `Classical.choice`).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

PURE_STANDARD = frozenset({"propext", "Quot.sound"})
CLASSICAL_STANDARD = frozenset({"propext", "Classical.choice", "Quot.sound"})

# Exact locked symbol inventory and maximum allowed axiom set per declaration.
EXPECTED_ALLOWED_AXIOMS: dict[str, frozenset[str]] = {
    # Theorem C
    "EFXM1TheoremC.theoremC_universal_menu_minimality_and_uniqueness": CLASSICAL_STANDARD,
    "EFXM1TheoremC.comp_tree_depth_n2_lower": CLASSICAL_STANDARD,
    "EFXM1TheoremC.comp_tree_depth_n2_upper": CLASSICAL_STANDARD,
    # Theorem D
    "EFXQuery.theoremD_identical_correct": PURE_STANDARD,
    "EFXQuery.theoremD_het2_cut_and_choose": PURE_STANDARD,
    # Theorem E & Meta-E0
    "EFXQuery.theoremE_linear_valuation_independent": PURE_STANDARD,
    "EFXQuery.theoremE_linear_correct": CLASSICAL_STANDARD,
    "EFXQuery.metaTheoremE0_valuation_independent": PURE_STANDARD,
    "EFXQuery.metaTheoremE0_lock_evict": PURE_STANDARD,
    # Theorem E-Sorted
    "EFXQuery.theoremE_sorted_valuation_independent": CLASSICAL_STANDARD,
    "EFXQuery.theoremE_sorted_correct": CLASSICAL_STANDARD,
    # Lower Bounds F1, F2, F3, F4
    "EFXQuery.f1_binary_depth_bound": CLASSICAL_STANDARD,
    "EFXQuery.f2_stirling_joint_lower_bound": CLASSICAL_STANDARD,
    "EFXQuery.f2_explicit_pow_lower_bound": CLASSICAL_STANDARD,
    "EFXQuery.f3_certified_kwitness_lower_bound": CLASSICAL_STANDARD,
    "EFXQuery.f3_power_corollary": CLASSICAL_STANDARD,
    "EFXQuery.binary_existential_to_certified": CLASSICAL_STANDARD,
    "EFXQuery.f4_existential_binomial_bound": CLASSICAL_STANDARD,
    "EFXQuery.f4_existential_power": CLASSICAL_STANDARD,
    # Joint Lower Bounds F5, F6, and Unified Bound
    "EFXQuery.fact_sq_ge_pow": PURE_STANDARD,
    "EFXQuery.f5_unique_projection": CLASSICAL_STANDARD,
    "EFXQuery.f5_layered_permutation_bound": CLASSICAL_STANDARD,
    "EFXQuery.f5_explicit_pow_bound": CLASSICAL_STANDARD,
    "EFXQuery.f6_certified_binomial_bound": CLASSICAL_STANDARD,
    "EFXQuery.f6_certified_power_bound": CLASSICAL_STANDARD,
    "EFXQuery.f6_binary_existential_to_certified": CLASSICAL_STANDARD,
    "EFXQuery.f6_existential_binomial_bound": CLASSICAL_STANDARD,
    "EFXQuery.f6_existential_power_bound": CLASSICAL_STANDARD,
    "EFXQuery.f5_f6_joint_explicit_bound": CLASSICAL_STANDARD,
    "EFXQuery.f6_existential_no_n_factor_binom": CLASSICAL_STANDARD,
    "EFXQuery.f6_existential_no_n_factor_pow": CLASSICAL_STANDARD,
    "EFXQuery.f5_f6_joint_explicit_bound_nine": CLASSICAL_STANDARD,
    # Sparse Regime Lower & Upper Bounds F7a, F7b, and Selection+LPT
    "EFXQuery.f7a_sparse_linear_lower_bound": CLASSICAL_STANDARD,
    "EFXQuery.fallingFact_sq_ge_pow": PURE_STANDARD,
    "EFXQuery.f7b_unique_projection": CLASSICAL_STANDARD,
    "EFXQuery.f7b_sparse_permutation_bound": CLASSICAL_STANDARD,
    "EFXQuery.f7b_sparse_pow_bound": CLASSICAL_STANDARD,
    "EFXQuery.runSparseSelectionLPT": CLASSICAL_STANDARD,
    "EFXQuery.sparse_selection_lpt_correct": CLASSICAL_STANDARD,
    "EFXQuery.sparse_selection_lpt_valuation_independent": CLASSICAL_STANDARD,
    # General Adversarial-Tie-Safe Sort + LPT
    "EFXQuery.runSortLPTEFX0": CLASSICAL_STANDARD,
    "EFXQuery.sort_lpt_efx0_correct": CLASSICAL_STANDARD,
    "EFXQuery.sort_lpt_efx0_valuation_independent": CLASSICAL_STANDARD,
    # Welfare (3-Witness 10/17-MMS), Exact EFX0 Threshold, and Query Size Bounds
    "EFXQuery.three_witness_implies_10_17_mms": CLASSICAL_STANDARD,
    "EFXQuery.efx0_threshold_sufficient": CLASSICAL_STANDARD,
    "EFXQuery.efx0_threshold_necessary": CLASSICAL_STANDARD,
    "EFXQuery.query_symmdiff_size_lower_bound": CLASSICAL_STANDARD,
    "EFXQuery.bounded_bundle_query_lower_bound": CLASSICAL_STANDARD,
}

AXIOM_LIST_RE = re.compile(
    r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
    re.MULTILINE | re.DOTALL,
)
NO_AXIOM_RE = re.compile(
    r"'([^']+)'\s+does not depend on any axioms",
    re.MULTILINE,
)


def resolve_lake(explicit: str | None) -> str:
    if explicit:
        return explicit
    env_lake = os.environ.get("LAKE_BIN")
    if env_lake:
        return env_lake
    found = shutil.which("lake")
    if found:
        return found
    raise FileNotFoundError(
        "Could not locate `lake` executable. Pass --lake <path> or set LAKE_BIN."
    )


def parse_axiom_output(text: str) -> dict[str, set[str]]:
    parsed: dict[str, set[str]] = {}
    for m in AXIOM_LIST_RE.finditer(text):
        sym = m.group(1).strip()
        raw = m.group(2).strip()
        axioms = {tok.strip() for tok in raw.split(",") if tok.strip()} if raw else set()
        parsed[sym] = axioms
    for m in NO_AXIOM_RE.finditer(text):
        sym = m.group(1).strip()
        parsed[sym] = set()
    return parsed


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify locked Lean axiom inventory.")
    parser.add_argument("--lake", default=None, help="Path to `lake` executable.")
    parser.add_argument(
        "--lean-dir",
        default=str(Path(__file__).resolve().parent.parent / "lean"),
        help="Path to the project's `lean/` directory.",
    )
    parser.add_argument(
        "--json-out",
        default=None,
        help="Optional path to write structured JSON audit results.",
    )
    args = parser.parse_args()

    lean_dir = Path(args.lean_dir).resolve()
    audit_file = lean_dir / "AuditAxioms.lean"
    if not audit_file.is_file():
        print(f"FAIL: missing tracked audit file {audit_file}", file=sys.stderr)
        return 2

    try:
        lake_bin = resolve_lake(args.lake)
    except FileNotFoundError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 2

    proc = subprocess.run(
        [lake_bin, "env", "lean", str(audit_file)],
        cwd=str(lean_dir),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    combined = proc.stdout + ("\n" + proc.stderr if proc.stderr else "")
    if proc.returncode != 0:
        print(f"FAIL: `lake env lean AuditAxioms.lean` exited with {proc.returncode}", file=sys.stderr)
        print(combined, file=sys.stderr)
        return 1

    observed = parse_axiom_output(combined)
    errors: list[str] = []

    expected_keys = set(EXPECTED_ALLOWED_AXIOMS.keys())
    observed_keys = set(observed.keys())

    missing = sorted(expected_keys - observed_keys)
    extra = sorted(observed_keys - expected_keys)
    if missing:
        errors.append(f"Missing declarations in axiom output: {missing}")
    if extra:
        errors.append(f"Unexpected declarations in axiom output: {extra}")

    for sym, allowed in EXPECTED_ALLOWED_AXIOMS.items():
        if sym not in observed:
            continue
        actual = observed[sym]
        forbidden = sorted(actual - allowed)
        if forbidden:
            errors.append(
                f"{sym}: disallowed axioms {forbidden} (observed={sorted(actual)}, allowed={sorted(allowed)})"
            )

    summary = {
        "total_locked": len(EXPECTED_ALLOWED_AXIOMS),
        "total_observed": len(observed),
        "status": "PASS" if not errors else "FAIL",
        "declarations": {
            sym: sorted(observed.get(sym, set()))
            for sym in EXPECTED_ALLOWED_AXIOMS
        },
        "errors": errors,
    }

    if args.json_out:
        Path(args.json_out).write_text(
            json.dumps(summary, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )

    if errors:
        for err in errors:
            print(f"FAIL: {err}", file=sys.stderr)
        return 1

    print(
        f"PASS: all {len(EXPECTED_ALLOWED_AXIOMS)} locked Lean declarations verified "
        f"(zero sorryAx, zero disallowed axioms)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
