/-
  Tracked Reproducible Axiom Audit Entrypoint (`lean/AuditAxioms.lean`).

  Run via `scripts/audit_lean_axioms.py` (which invokes `lake env lean AuditAxioms.lean`
  after `lake build` and asserts exact symbol coverage and allowed axiom sets).
-/

import EFXQuery

-- Theorem C (3 declarations)
#print axioms EFXM1TheoremC.theoremC_universal_menu_minimality_and_uniqueness
#print axioms EFXM1TheoremC.comp_tree_depth_n2_lower
#print axioms EFXM1TheoremC.comp_tree_depth_n2_upper

-- Theorem D (2 declarations)
#print axioms EFXQuery.theoremD_identical_correct
#print axioms EFXQuery.theoremD_het2_cut_and_choose

-- Theorem E & Meta-E0 (4 declarations)
#print axioms EFXQuery.theoremE_linear_valuation_independent
#print axioms EFXQuery.theoremE_linear_correct
#print axioms EFXQuery.metaTheoremE0_valuation_independent
#print axioms EFXQuery.metaTheoremE0_lock_evict

-- Theorem E-Sorted (2 declarations)
#print axioms EFXQuery.theoremE_sorted_valuation_independent
#print axioms EFXQuery.theoremE_sorted_correct

-- Lower Bounds F1, F2, F3, F4 (8 declarations)
#print axioms EFXQuery.f1_binary_depth_bound
#print axioms EFXQuery.f2_stirling_joint_lower_bound
#print axioms EFXQuery.f2_explicit_pow_lower_bound
#print axioms EFXQuery.f3_certified_kwitness_lower_bound
#print axioms EFXQuery.f3_power_corollary
#print axioms EFXQuery.binary_existential_to_certified
#print axioms EFXQuery.f4_existential_binomial_bound
#print axioms EFXQuery.f4_existential_power

-- Joint Lower Bounds F5, F6, and Unified Bound (13 declarations)
#print axioms EFXQuery.fact_sq_ge_pow
#print axioms EFXQuery.f5_unique_projection
#print axioms EFXQuery.f5_layered_permutation_bound
#print axioms EFXQuery.f5_explicit_pow_bound
#print axioms EFXQuery.f6_certified_binomial_bound
#print axioms EFXQuery.f6_certified_power_bound
#print axioms EFXQuery.f6_binary_existential_to_certified
#print axioms EFXQuery.f6_existential_binomial_bound
#print axioms EFXQuery.f6_existential_power_bound
#print axioms EFXQuery.f5_f6_joint_explicit_bound
#print axioms EFXQuery.f6_existential_no_n_factor_binom
#print axioms EFXQuery.f6_existential_no_n_factor_pow
#print axioms EFXQuery.f5_f6_joint_explicit_bound_nine

-- Sparse Regime Lower & Upper Bounds F7a, F7b, and Selection+LPT (8 declarations)
#print axioms EFXQuery.f7a_sparse_linear_lower_bound
#print axioms EFXQuery.fallingFact_sq_ge_pow
#print axioms EFXQuery.f7b_unique_projection
#print axioms EFXQuery.f7b_sparse_permutation_bound
#print axioms EFXQuery.f7b_sparse_pow_bound
#print axioms EFXQuery.runSparseSelectionLPT
#print axioms EFXQuery.sparse_selection_lpt_correct
#print axioms EFXQuery.sparse_selection_lpt_valuation_independent

-- General Adversarial-Tie-Safe Sort + LPT (3 declarations)
#print axioms EFXQuery.runSortLPTEFX0
#print axioms EFXQuery.sort_lpt_efx0_correct
#print axioms EFXQuery.sort_lpt_efx0_valuation_independent

-- Welfare (3-Witness 10/17-MMS), Exact EFX₀ Threshold, and Query Size Bounds (5 declarations)
#print axioms EFXQuery.three_witness_implies_10_17_mms
#print axioms EFXQuery.efx0_threshold_sufficient
#print axioms EFXQuery.efx0_threshold_necessary
#print axioms EFXQuery.query_symmdiff_size_lower_bound
#print axioms EFXQuery.bounded_bundle_query_lower_bound
