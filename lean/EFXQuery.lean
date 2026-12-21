import EFXQuery.Common
import EFXQuery.TheoremC
import EFXQuery.TheoremD
import EFXQuery.TheoremE
import EFXQuery.TheoremESorted
import EFXQuery.LowerBoundsF1F3
import EFXQuery.LowerBoundsF2
import EFXQuery.LowerBoundsJoint
import EFXQuery.SparseRegime
import EFXQuery.SparseUpperBound
import EFXQuery.SortLPT
import EFXQuery.WelfareMMS

/-!
# EFX Query Complexity — Root Verification Entrypoint

Imports all 12 standalone Lean 4.35 modules for the project *Three Witnesses Suffice for the MMS Guarantee of EFX*:
- `EFXQuery.Common`: `OrderedAddVal α` (`Int` and exact `QVal` $\mathbb{Q}$ instances),
  valuation-free `RawOracle`, `replayOracle`, `OracleSound`, `IsCertifiedKWitnessEF1Alloc`.
- `EFXQuery.TheoremC`: Self-contained pre-sorted universal EFX₀ menu minimality, uniqueness,
  Stirling counting bijection (`M(n, m) = sum_{s=1}^n S(m-n, s)` for `m ≥ n + 1`), and exact
  `n = 2` comparison depth `m - 3` over `OrderedRingVal α`.
- `EFXQuery.TheoremD`: Computable valuation-free 2-agent simplified `k`-witness EF1
  (`(2k-1) ceilLog2 m + 4k - 3`) and 2-agent heterogeneous Cut-and-Choose (`+1`).
- `EFXQuery.TheoremE`: Computable valuation-free general `(n, m, k)` `runTheoremELinear`
  (`O(k n^3 log m)`), `theoremE_linear_valuation_independent`, and the executable valuation-free
  sufficient Lock-and-Evict interface `RawBalancer` / `runLockAndEvict`
  (`metaTheoremE0_lock_evict` and `metaTheoremE0_valuation_independent`).
- `EFXQuery.TheoremESorted`: Computable valuation-free `runTheoremESorted` (`O(k n^2 log n log m)`),
  instantiating both `RawBalancerSound` and `RawBalancerReplayDet`, with exact answer-history
  replay bisimulation `theoremE_sorted_valuation_independent`.
- `EFXQuery.LowerBoundsF1F3`: Binary-valuation lower bounds F1 (`m ≤ n * 2^d`), F3
  (`binom m r ≤ n * binom (n*(r-1)+1) r * 2^d` and power corollary for certified `k`-witness EF1),
  and F4 (`binary_existential_to_certified`, `f4_existential_binomial_bound`, `f4_existential_power`
  for uncertified existential `k`-witness EF1, closing both models to `Θ(k log m)` for `1 ≤ k ≤ m^{1-ε}`).
- `EFXQuery.LowerBoundsF2`: Stirling joint lower bound F2 (`S(s, n) * 2^r ≤ 2^d`) via direct base-3
  unique EFX forcing on positive support, plus explicit power corollary `n^(s-n) * 2^r ≤ 2^d`.
- `EFXQuery.LowerBoundsJoint`: Joint `(n, m, k)` lower bounds F5 (layered permutations,
  `(fact n)^(a-1) ≤ 2^d` and `n^(n*(a-1)) ≤ 2^(2*d)`), F6 (all-heavy-bundles capacity for both
  certified `1 ≤ r ≤ k` and existential `1 ≤ r < k`), and the unified explicit bound
  `f5_f6_joint_explicit_bound` (`(n * m)^t ≤ t^t * 2^(12 * d)` for `t = min(n * k, m)` under
  `n ≥ 2`, `m ≥ 2n`, `3 ≤ k ≤ m`).
- `EFXQuery.SparseRegime`: Sparse-regime (`m = n + r`, `1 ≤ r < n`) lower bounds F7a
  (`m - 1 ≤ d` for existential `k ≥ 2` via complete bipartite connectivity and zero-Mathlib
  pure-integer collision with `B = (2m)^d`) and F7b (`sparseFallingFact n r ≤ 2^d` and
  `n^r ≤ 2^(2*d)` for existential `3 ≤ k ≤ m` via layered base-3 unique EFX forcing).
- `EFXQuery.SparseUpperBound`: Computable valuation-free adversarial-tie-safe 5-tuple BFPRT
  linear selection + localized LPT (`runSparseSelectionLPT`), proving complete `EFX₀` in
  `≤ 45*(n+r) + 45*n + 3*r*ceilLog2 r` comparison queries over any `OrderedAddVal α`
  (`sparse_selection_lpt_correct`) plus exact replay bisimulation
  (`sparse_selection_lpt_valuation_independent`).
- `EFXQuery.SortLPT`: Computable valuation-free adversarial-tie-safe general Sort + LPT
  (`runSortLPTEFX0`), proving complete `EFX₀` over any `OrderedAddVal α` in `0` queries (`m ≤ n`)
  and `≤ ∑_{i=1}^{m-1} ceilLog2 (i+1) + m * ceilLog2 n` queries (`m > n`)
  (`sort_lpt_efx0_correct`) plus pure `[propext, Quot.sound]` replay bisimulation
  (`sort_lpt_efx0_valuation_independent`).
- `EFXQuery.WelfareMMS`: General heterogeneous `3`-witness `EF1 ⇒ 10/17-MMS`
  (`three_witness_implies_10_17_mms`), exact `EFX₀` threshold `k_* = m - n + 1`,
  and query symmetric-difference lower bounds.
-/
