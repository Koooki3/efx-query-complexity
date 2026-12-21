"""Exhaustive verification of F1/F2/F3/F4 lower bounds, base-3 unique forcing, and real negative controls."""

from __future__ import annotations

from itertools import combinations, permutations, product

import pytest

from efx_query import (
    ComparisonOracle,
    base3_forcing_valuation,
    best_growing_k_lower_bound,
    best_joint_lower_bound,
    binom,
    check_certified_kwitness_ef1,
    check_existential_kwitness_ef1,
    dfs_all_tie_paths,
    enumerate_efx0_partitions,
    exact_mms,
    f1_lower_bound,
    f2_lower_bound,
    f3_lower_bound,
    f3_verify_leaf_capacity,
    f4_lower_bound,
    f5_f6_joint_explicit_bound,
    f5_f6_joint_explicit_bound_nine,
    f5_layered_valuation,
    f5_lower_bound,
    f6_lower_bound,
    f6_verify_leaf_capacity,
    f7a_sparse_linear_bound,
    f7b_sparse_lower_bound,
    f7b_sparse_valuation,
    falling_factorial,
    solve_sort_lpt_efx0,
    solve_sparse_selection_lpt,
    sort_lpt_efx0_upper_bound,
    sparse_selection_lpt_upper_bound,
    stirling2,
    w36_weight,
    yamagata_sumita_example72,
)
from efx_query.lower_bounds import _all_unlabeled_partitions


@pytest.mark.parametrize("s,n,m", [
    (4, 2, 4),
    (5, 2, 6),
    (6, 2, 7),
    (5, 3, 6),
    (6, 3, 7),
    (5, 4, 6),
])
def test_f2_base3_uniquely_forces_every_stirling_partition(s: int, n: int, m: int) -> None:
    """Every one of the S(s, n) unlabeled n-partitions of support P (padded with m-s zeros) is uniquely forced."""
    support = list(range(s))
    parts = _all_unlabeled_partitions(support, n)
    assert len(parts) == stirling2(s, n)
    k_needed = s - n + 1
    for part in parts:
        v = base3_forcing_valuation(m, part)
        # Positive support strictly matches `support`
        assert [g for g, val in enumerate(v) if val > 0] == support
        # Even under existential (uncertified) k-witness EF1, ONLY `part` is valid on support!
        valid_parts = enumerate_efx0_partitions(v, n, k=k_needed)
        assert valid_parts == [part], f"Expected unique {part}, got {valid_parts}"


def test_f3_leaf_capacity_exhaustive_verification() -> None:
    """Exhaustively verify Theorem F3's leaf capacity `valid_P <= n * binom(m - r, s - r)`."""
    cases = [
        # (m, n, r, k, ordered_alloc, expected_valid)
        (7, 2, 2, 2, [[0, 1, 2, 3], [4, 5, 6]], 7),
        (7, 2, 2, 2, [[0, 1], [2, 3, 4, 5, 6]], 7),
        (7, 2, 2, 2, [[0], [1, 2, 3, 4, 5, 6]], 1),
        (8, 2, 3, 3, [[0, 1, 2, 3], [4, 5, 6, 7]], 12),
        (8, 2, 3, 3, [[0, 1], [2, 3, 4, 5, 6, 7]], 1),
        (8, 2, 3, 3, [[0], [1, 2, 3, 4, 5, 6, 7]], 0),
        (9, 3, 2, 2, [[0, 1, 2], [3, 4, 5], [6, 7, 8]], 27),
        (9, 3, 2, 2, [[0], [1], [2, 3, 4, 5, 6, 7, 8]], 1),
        (10, 2, 3, 3, [[0, 1, 2, 3, 4], [5, 6, 7, 8, 9]], 20),
    ]
    for m, n, r, k, alloc, expected_valid in cases:
        valid, upper = f3_verify_leaf_capacity(m, n, r, k, alloc)
        assert valid == expected_valid, f"Unexpected valid count for {(m, n, r, k, alloc)}: {valid}"
        assert valid <= upper


def test_f3_strictly_improves_f2_in_growing_k_regime() -> None:
    """Verify F3 closes the growing-k gap between F2's Omega(k + log m) and Theta(k log m) for k <= m^(1-eps)."""
    # Fixed n=2, m=1024, k=sqrt(m)=32:
    # F1 gives 9; F2 gives floor(log2(1024/33)) + ceil(log2(S(33, 2))) = 4 + 32 = 36;
    # F3 gives >= 32 * log2(1024/63) - 1 > 120!
    n, m, k = 2, 1024, 32
    b1 = f1_lower_bound(n, m)
    b2 = f2_lower_bound(n, m, k)
    b3 = f3_lower_bound(n, m, k)
    assert b1 == 9
    assert b2 == 36
    assert b3 > 120
    assert b3 > 3 * b2

    # At k = m (full EFX), F2 gives Omega(m log n) while F3 plateaus at r ~ m/n (so both are complementary!)
    b2_efx = f2_lower_bound(4, 40, 40)
    b3_efx = f3_lower_bound(4, 40, 40)
    assert b2_efx > b3_efx
    best_val, best_src = best_growing_k_lower_bound(4, 40, 40)
    assert best_val == b2_efx
    assert best_src.startswith("F2")


def test_negative_controls_oracle_and_witness_separation() -> None:
    """Real negative controls: invalid queries rejected, unfair allocations rejected, existential != certified."""
    orc = ComparisonOracle([1, 2, 3, 4])
    with pytest.raises(ValueError, match="Duplicate"):
        orc.leq([0, 0], [1])
    with pytest.raises(ValueError, match="Invalid item index"):
        orc.leq([4], [0])
    with pytest.raises(ValueError, match="Invalid item index"):
        orc.leq([-1], [0])

    # Unfair allocation rejected by both certified and existential checkers
    assert not check_certified_kwitness_ef1([10, 10, 1], [[0, 1], [2]], k=1)
    assert not check_existential_kwitness_ef1([10, 10, 1], [[0, 1], [2]], k=1)

    # Sharp separation between existential (uncertified) and certified positional 2-witness EF1:
    # v = [1, 1, 1, 0, 0], n = 2, k = 2:
    # Bundle 0 = [0, 1, 3] (val 2, last 2 items are [1, 3] with values [1, 0]);
    # Bundle 1 = [2, 4] (val 1).
    # Removing good 3 (value 0) leaves value 2 > 1, so certified positional 2-witness EF1 FAILS,
    # even though Bundle 0 has TWO valid witnesses {0, 1} so existential 2-witness EF1 PASSES!
    v_sep = [1, 1, 1, 0, 0]
    alloc_bad_order = [[0, 1, 3], [2, 4]]
    alloc_good_order = [[3, 0, 1], [4, 2]]
    assert check_existential_kwitness_ef1(v_sep, alloc_bad_order, k=2) is True
    assert check_certified_kwitness_ef1(v_sep, alloc_bad_order, k=2) is False
    assert check_certified_kwitness_ef1(v_sep, alloc_good_order, k=2) is True


def test_f4_existential_to_certified_exhaustive_and_r_eq_k_counterexample() -> None:
    """Independently verify Theorem F4 across all 85,651 (n, m, owner, r, supp, k) combinations
    (both ascending and reversed within-bundle orders) plus the sharp r = k negative control.
    """
    checked = 0
    valid = 0
    for n in (2, 3):
        for m in range(n, 7):
            for owner in product(range(n), repeat=m):
                bs_asc = [[i for i, a in enumerate(owner) if a == j] for j in range(n)]
                bs_rev = [list(reversed(b)) for b in bs_asc]
                for r in range(1, (m - 1) // n + 2):
                    s = n * (r - 1) + 1
                    for supp in combinations(range(m), s):
                        v = [1 if i in supp else 0 for i in range(m)]
                        for k in range(r + 1, m + 1):
                            ex = check_existential_kwitness_ef1(v, bs_asc, k)
                            cert_asc = check_certified_kwitness_ef1(v, bs_asc, k)
                            cert_rev = check_certified_kwitness_ef1(v, bs_rev, k)
                            assert ex == cert_asc == cert_rev
                            checked += 1
                            if ex:
                                valid += 1
    assert checked == 85651
    assert valid == 15246

    # Sharp r = k negative control: strict r < k is essential for the local implication
    v_rk = [1, 1, 0, 1]
    alloc_rk = [[0, 1, 2], [3]]
    assert check_existential_kwitness_ef1(v_rk, alloc_rk, k=2) is True
    assert check_certified_kwitness_ef1(v_rk, alloc_rk, k=2) is False

    # F4 closes uncertified growing-k to Omega(k log m) for k <= m^(1-eps)
    b4 = f4_lower_bound(2, 1024, 32)
    assert b4 > 115
    assert b4 > 3 * f2_lower_bound(2, 1024, 32)


def test_f2_stirling_power_bound_and_linear_k_not_efx() -> None:
    """Verify elementary Stirling bound S(s, n) >= n^(s-n) and linear-k certified k-witness EF1 != EFX."""
    for n in range(1, 7):
        for s in range(n, 10):
            assert stirling2(s, n) >= n ** (s - n)

    # Linear-k family (REVIEW-M3 §3.2): m = k + 2 goods, bundle 0 has 1 good of value 1
    # followed by k goods of value 3, bundle 1 has 1 good of value 3k - 2.
    # Certified k-witness EF1 holds (removing any of the last k goods leaves 3k - 2 <= 3k - 2),
    # while EFX FAILS (removing the value-1 good leaves 3k > 3k - 2).
    for k in (2, 3, 4, 5, 8):
        v = [1] + [3] * k + [3 * k - 2]
        alloc = [list(range(k + 1)), [k + 1]]
        assert check_certified_kwitness_ef1(v, alloc, k=k) is True
        assert check_certified_kwitness_ef1(v, alloc, k=len(v)) is False


def test_f5_layered_permutations_unique_forcing_zero_padding_and_sharp_boundary() -> None:
    """Independently verify F5 across all (n!)^(a-1) layer permutations (including zero padding m > n*a),
    confirming both unique support projection and injectivity of distinct layer-permutation tuples,
    plus the sharp a = k boundary counterexample.
    """
    grids = [
        # (n, a, m, k) — includes zero-value padding m > n*a!
        (2, 2, 4, 3),
        (2, 2, 5, 3),
        (2, 3, 6, 4),
        (2, 3, 7, 4),
        (3, 2, 6, 3),
        (3, 2, 7, 3),
        (3, 3, 9, 4),
    ]
    total_instances = 0
    for n, a, m, k in grids:
        all_perms = list(permutations(range(n)))
        seen_targets: set[tuple[tuple[int, ...], ...]] = set()
        for layer_perms in product(all_perms, repeat=a - 1):
            v = f5_layered_valuation(n, a, m, layer_perms)
            # Positive support is strictly 0 .. n*a - 1; remaining m - n*a goods are zero-padded.
            assert [g for g, val in enumerate(v) if val > 0] == list(range(n * a))
            assert all(v[g] == 0 for g in range(n * a, m))
            # Build target unlabeled partition of positive support
            blocks = [[i] for i in range(n)]
            for layer_idx, perm in enumerate(layer_perms):
                for pos, anchor in enumerate(perm):
                    blocks[anchor].append(n + layer_idx * n + pos)
            target = tuple(sorted(tuple(sorted(b)) for b in blocks))
            seen_targets.add(target)
            # Every existential k-witness EF1 allocation must match `target` on positive support!
            valid_parts = enumerate_efx0_partitions(v, n, k=k)
            assert valid_parts == [target], f"F5 failed for {(n, a, m, k, layer_perms)}: {valid_parts}"
            total_instances += 1
        # Injectivity: distinct layer-permutation tuples yield distinct unlabeled target partitions!
        assert len(seen_targets) == len(all_perms) ** (a - 1)
    assert total_instances == 2 + 2 + 4 + 4 + 6 + 6 + 36  # 60 instances (including n=3, a=3, m=9)

    # Sharp a = k boundary counterexample (n=2, a=k=2, m=4):
    # v = [80, 78, 1, 3], target = {0, 2} | {1, 3}.
    # Misplaced ordered output [[0], [2, 1, 3]] satisfies BOTH existential AND certified 2-witness EF1!
    v_edge = f5_layered_valuation(2, 2, 4, [(0, 1)])
    assert v_edge == [80, 78, 1, 3]
    misplaced = [[0], [2, 1, 3]]
    assert check_existential_kwitness_ef1(v_edge, misplaced, k=2) is True
    assert check_certified_kwitness_ef1(v_edge, misplaced, k=2) is True


def _all_ordered_allocations(n: int, m: int) -> list[list[list[int]]]:
    """Enumerate ALL ordered n-bundle allocations of `0..m-1` (including empty bundles and within-bundle orders).

    Total count is `m! * comb(m + n - 1, n - 1)`.
    """
    out: list[list[list[int]]] = []
    # Split each permutation of 0..m-1 into n contiguous slices via n-1 cut positions (stars & bars).
    for perm in permutations(range(m)):
        for cuts in combinations(range(m + n - 1), n - 1):
            alloc: list[list[int]] = []
            prev = -1
            for c in cuts:
                size = c - prev - 1
                start = prev - len(alloc) + 1
                alloc.append(list(perm[start : start + size]))
                prev = c
            start = prev - len(alloc) + 1
            alloc.append(list(perm[start:]))
            out.append(alloc)
    return out


@pytest.mark.parametrize(
    "n,r,m",
    [
        (2, 1, 3),  # k=r=1, s=1, b=1, 24 ordered outputs (includes empty light bundle!)
        (2, 1, 4),  # k=r=1, s=1, b=1, 120 ordered outputs
        (2, 2, 4),  # k=r=2, s=3, b=2, 120 ordered outputs
        (2, 2, 5),  # k=r=2, s=3, b=2, 720 ordered outputs
        (3, 1, 4),  # k=r=1, s=2, b=2, 360 ordered outputs (empty light bundle!)
        (3, 1, 5),  # k=r=1, s=2, b=2, 2520 ordered outputs
    ],
)
def test_f6_certified_r_eq_k_exhaustive_all_ordered_outputs(n: int, r: int, m: int) -> None:
    """Exhaustively enumerate ALL ordered allocations (including within-bundle permutations and empty
    bundles) at the certified boundary `k = r` (explicitly required by REVIEW-M4), verifying that every
    ordered leaf satisfies `valid <= n * comb(m - b, s - b)` where `s = n*r - 1` and `b = (n-1)*r`.
    """
    k = r
    s = n * r - 1
    b = (n - 1) * r
    upper = n * binom(m - b, s - b)
    all_ordered = _all_ordered_allocations(n, m)
    assert len(all_ordered) == factorial_int(m) * binom(m + n - 1, n - 1)

    max_valid = 0
    for alloc in all_ordered:
        valid, bound = f6_verify_leaf_capacity(m, n, r, k, alloc, certified=True)
        assert bound == upper
        assert valid <= upper, f"Certified F6 violated at r=k={r}, alloc={alloc}: {valid} > {upper}"
        if valid > max_valid:
            max_valid = valid
    assert max_valid > 0


def factorial_int(x: int) -> int:
    res = 1
    for i in range(2, x + 1):
        res *= i
    return res


def test_f6_existential_exhaustive_and_r_eq_k_counterexample() -> None:
    """Independently verify existential F6 leaf capacity across all unlabeled allocations (including
    empty light bundles at r=1) and confirm the sharp r = k existential counterexample.
    """
    # Grids matching REVIEW-M4 (existential model requires strict r < k, including empty light bundle at r=1):
    # (n, r, m, k, expected_max_valid, expected_upper)
    grids = [
        (2, 2, 6, 3, 4, 8),
        (3, 1, 5, 2, 1, 3),
        (3, 2, 7, 3, 3, 9),
        (3, 3, 9, 4, 9, 9),
        (4, 2, 8, 3, 8, 8),
    ]
    for n, r, m, k, exp_max, exp_upper in grids:
        s = n * r - 1
        b = (n - 1) * r
        assert n * binom(m - b, s - b) == exp_upper
        # Enumerate all unlabeled n-partitions (including 1 empty bundle when r=1)
        items = list(range(m))
        candidate_parts = list(_all_unlabeled_partitions(items, n)) + [
            part + ((),) for part in _all_unlabeled_partitions(items, n - 1)
        ]
        max_valid = 0
        for part in candidate_parts:
            alloc = [list(blk) for blk in part]
            valid, upper = f6_verify_leaf_capacity(m, n, r, k, alloc, certified=False)
            assert upper == exp_upper
            assert valid <= upper
            if valid > max_valid:
                max_valid = valid
        assert max_valid == exp_max

    # Sharp r = k counterexample for existential F6:
    # n=2, r=k=1, m=3, s=1: alloc [[0, 1], [2]] has bundle 0 of size 2 > r=1.
    # It satisfies existential 1-witness EF1 for ALL 3 singletons ({0}, {1}, {2}) — 3 valid > upper=2!
    # (Under certified k=1, only {1} and {2} pass, giving 2 <= upper=2.)
    alloc_ce = [[0, 1], [2]]
    valid_ex = sum(
        1
        for subset in combinations(range(3), 1)
        if check_existential_kwitness_ef1([1 if i in subset else 0 for i in range(3)], alloc_ce, k=1)
    )
    valid_cert, upper_cert = f6_verify_leaf_capacity(3, 2, 1, 1, alloc_ce, certified=True)
    assert valid_ex == 3 > upper_cert
    assert valid_cert == 2 == upper_cert


def test_f5_f6_joint_explicit_bound_and_f2_variable_n_counterexample() -> None:
    """Verify the unified explicit bound `(n*m)^t <= t^t * 2^(12*d)` against max(F5, F6) across
    parameter regimes, and verify REVIEW-M4's linear-query counterexample at `m = n + 1, k = m`
    refuting universal `Omega(k log n)` for variable `n`.
    """
    # 1. Unified explicit bound <= max(F5, F6) across wide grid (consistent with Lean theorem!)
    for n in (2, 3, 4, 8, 16):
        for m in (2 * n, 3 * n, 4 * n, 10 * n):
            for k in (3, 4, min(m, max(3, m // n)), m):
                d_joint = f5_f6_joint_explicit_bound(n, m, k)
                d_f5 = f5_lower_bound(n, m, k)
                d_f6_ex = f6_lower_bound(n, m, k, certified=False)
                assert d_joint <= max(d_f5, d_f6_ex) + 1
                t = min(n * k, m)
                assert (n * m) ** t <= (t ** t) * (2 ** (12 * max(d_f5, d_f6_ex)))

    # 2. Polynomial-n regime (`n = floor(m^0.5)`, `k = ceil(m / n)`): joint bound grows as Omega(m log m)!
    m_poly = 256
    n_poly = 16
    k_poly = 16
    best_val, best_src = best_joint_lower_bound(n_poly, m_poly, k_poly, certified=False)
    assert best_src.startswith("F5")
    assert best_val >= 600  # F5(a=15) gives 14 * log2(16!) ~ 620 queries!

    # 3. F2 variable-n counterexample (`m = n + 1, k = m`):
    # Finding the two smallest items via two linear scans takes <= (m - 1) + (m - 2) = 2m - 3 queries,
    # pairing them into one bundle and giving each remaining item alone achieves COMPLETE EFX0!
    for n in (3, 5, 10, 20):
        m = n + 1
        for v in (
            list(range(1, m + 1)),
            list(range(m, 0, -1)),
            [0] * m,
            [100] * (m - 2) + [1, 2],
        ):
            orc = ComparisonOracle(v)
            # Find minimum item idx1
            idx1 = 0
            for j in range(1, m):
                if orc.leq([j], [idx1]):
                    idx1 = j
            # Find second minimum item idx2
            rem = [j for j in range(m) if j != idx1]
            idx2 = rem[0]
            for j in rem[1:]:
                if orc.leq([j], [idx2]):
                    idx2 = j
            alloc = [[idx1, idx2]] + [[j] for j in range(m) if j not in (idx1, idx2)]
            assert len(alloc) == n
            assert orc.calls == 2 * m - 3
            assert check_certified_kwitness_ef1(v, alloc, k=m) is True


def test_sort_lpt_efx0_adversarial_ties_and_axiom_audit_negative_control() -> None:
    """Exhaustively test Sort + LPT under ALL reachable adversarial tie paths on small instances
    (zero path truncation) and test the tracked Lean axiom audit parser's negative controls.
    """
    # 1. Complete (zero-truncation) adversarial tie-path DFS on Sort + LPT
    complete_cases = [
        (2, 4, [0, 0, 0, 0]),
        (3, 4, [0, 0, 0, 0]),
        (3, 5, [2, 2, 1, 1, 0]),
        (4, 5, [3, 3, 2, 1, 0]),
        (4, 6, [5, 5, 2, 2, 1, 1]),
    ]
    for n, m, v in complete_cases:
        res = dfs_all_tie_paths(
            lambda orc, _n=n, _m=m: solve_sort_lpt_efx0(_n, _m, orc),
            v,
            n=n,
            k=m,
            max_paths=None,
            verify_replay=True,
        )
        assert res.complete
        assert res.paths_checked >= 1
        assert res.max_queries <= sort_lpt_efx0_upper_bound(n, m)

    # Larger all-zero tie stress check (explicitly bounded sample, not full exhaustion)
    res_zero = dfs_all_tie_paths(
        lambda orc: solve_sort_lpt_efx0(3, 5, orc),
        [0, 0, 0, 0, 0],
        n=3,
        k=5,
        max_paths=500,
        verify_replay=True,
    )
    assert res_zero.paths_checked == 500
    assert res_zero.max_queries <= sort_lpt_efx0_upper_bound(3, 5)

    # 2. Negative control on tracked axiom-audit script parser & validator
    import importlib.util
    from pathlib import Path

    script_path = Path(__file__).resolve().parent.parent / "scripts" / "audit_lean_axioms.py"
    spec = importlib.util.spec_from_file_location("audit_lean_axioms", script_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    # Inject sorryAx -> must be detected as disallowed!
    fake_sorry = "'EFXQuery.f5_f6_joint_explicit_bound' depends on axioms: [propext, sorryAx, Quot.sound]\n"
    parsed_sorry = mod.parse_axiom_output(fake_sorry)
    allowed = mod.EXPECTED_ALLOWED_AXIOMS["EFXQuery.f5_f6_joint_explicit_bound"]
    assert "sorryAx" in (parsed_sorry["EFXQuery.f5_f6_joint_explicit_bound"] - allowed)

    # Inject Classical.choice into a pure constructive declaration -> must be rejected!
    fake_choice = "'EFXQuery.theoremD_identical_correct' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    parsed_choice = mod.parse_axiom_output(fake_choice)
    allowed_pure = mod.EXPECTED_ALLOWED_AXIOMS["EFXQuery.theoremD_identical_correct"]
    assert "Classical.choice" in (parsed_choice["EFXQuery.theoremD_identical_correct"] - allowed_pure)


def test_f7a_all_ones_size_1_2_and_bipartite_connectivity_including_empty_bundles() -> None:
    """Independently verify Theorem F7a across all unlabeled n-partitions (explicitly INCLUDING
    empty bundles) on all-ones valuations for `m = n + r`, `1 <= r < n`, `k = 2`:
    every valid existential 2-witness EF1 allocation has zero empty bundles, exact sizes `{1, 2}`,
    and connected complete bipartite graph K_{2r, n-r} over its pair-items vs singleton-items.
    """
    grids = [
        (2, 1),
        (3, 1),
        (3, 2),
        (4, 1),
        (4, 2),
        (4, 3),
        (5, 1),
        (5, 2),
    ]
    total_valid = 0
    for n, r in grids:
        m = n + r
        v = [1] * m
        valid_parts = enumerate_efx0_partitions(v, n, k=2)
        assert len(valid_parts) > 0
        for part in valid_parts:
            sizes = sorted(len(b) for b in part)
            # Zero empty bundles; exactly n - r singletons and r pairs!
            assert sizes == [1] * (n - r) + [2] * r
            pair_items = [g for b in part if len(b) == 2 for g in b]
            sing_items = [g for b in part if len(b) == 1 for g in b]
            assert len(pair_items) == 2 * r and len(sing_items) == n - r
            # Complete bipartite graph K_{2r, n-r} with both sides nonempty is connected (rank m - 1).
            assert len(pair_items) >= 2 and len(sing_items) >= 1
            total_valid += 1
        # Exact combinatorial count of unlabeled size-{1, 2} partitions is m! / (2^r * r! * (n - r)!)
        expected_count = factorial_int(m) // ((2 ** r) * factorial_int(r) * factorial_int(n - r))
        assert len(valid_parts) == expected_count
        assert f7a_sparse_linear_bound(n, m, 2) == m - 1
    assert total_valid == 304


def test_f7b_sparse_unique_forcing_falling_factorial_and_k2_counterexample() -> None:
    """Independently verify Theorem F7b across all `(n)_r` injections (including empty-bundle checks
    in `enumerate_efx0_partitions`), algebraic bounds `n^r <= ((n)_r)^2` and
    `n + r log2(r+1) <= n + r log2(n) <= 3*(n + r log2(r+1))`, and the sharp `k = 2` counterexample.
    """
    import math

    grids = [
        (2, 1),
        (3, 1),
        (3, 2),
        (4, 1),
        (4, 2),
        (4, 3),
        (5, 1),
        (5, 2),
    ]
    total_checked = 0
    for n, r in grids:
        m = n + r
        seen_targets: set[tuple[tuple[int, ...], ...]] = set()
        injs = list(permutations(range(n), r))
        assert len(injs) == falling_factorial(n, r)
        for inj in injs:
            v = f7b_sparse_valuation(n, r, inj)
            blocks = [[i] for i in range(n)]
            for q, anchor in enumerate(inj):
                blocks[anchor].append(n + q)
            target = tuple(sorted(tuple(sorted(b)) for b in blocks))
            seen_targets.add(target)
            # Even existential 3-witness EF1 uniquely forces `target` (over ALL partitions including empty)!
            valid_parts = enumerate_efx0_partitions(v, n, k=3)
            assert valid_parts == [target], f"F7b failed for {(n, r, inj)}: {valid_parts}"
            total_checked += 1
        assert len(seen_targets) == falling_factorial(n, r)
        assert f7b_sparse_lower_bound(n, m, 3) == (falling_factorial(n, r) - 1).bit_length()
    assert total_checked == 2 + 3 + 6 + 4 + 12 + 24 + 5 + 20  # 76 exact instances

    # Sharp k = 2 counterexample for F7b (n=3, r=2, m=5, k=2, inj=(0, 1)):
    # v = [242, 240, 243, 1, 3]; target is {0,3}|{1,4}|{2}.
    # Misplaced output [[0], [3, 1, 4], [2]] satisfies BOTH existential AND certified 2-witness EF1,
    # while failing 3-witness EF1 (confirming k >= 3 is tight!).
    v_ce = f7b_sparse_valuation(3, 2, (0, 1))
    assert v_ce == [242, 240, 243, 1, 3]
    misplaced = [[0], [3, 1, 4], [2]]
    assert check_existential_kwitness_ef1(v_ce, misplaced, k=2) is True
    assert check_certified_kwitness_ef1(v_ce, misplaced, k=2) is True
    assert check_existential_kwitness_ef1(v_ce, misplaced, k=3) is False
    assert check_certified_kwitness_ef1(v_ce, misplaced, k=3) is False
    assert f7b_sparse_lower_bound(3, 5, 2) == 0

    # Algebraic identities: `n^r <= ((n)_r)^2` and `n + r log2(r+1) <= n + r log2(n) <= 3*(n + r log2(r+1))`
    for n in range(2, 41):
        for r in range(1, n):
            ff = falling_factorial(n, r)
            assert n ** r <= ff * ff
            lhs = n + r * math.log2(r + 1)
            mid = n + r * math.log2(n)
            assert lhs <= mid + 1e-12
            assert mid <= 3.0 * lhs + 1e-12


def test_three_witness_10_17_mms_invariants_sharpness_and_heterogeneous_checks() -> None:
    """Verify the tight 3-witness EF1 => 10/17-MMS theorem:
    1. Exact DP lower bound on w36_weight over grid c=100 (70 -> 1800, 170 -> 3600).
    2. Yamagata-Sumita Example 7.2 sharpness for h = 1..15 (focal 3-witness holds,
       4-witness fails, ratio (30h+7)/(51h+7) -> 10/17, and exact MMS partition achieves 51h+7).
    3. Adversarial heterogeneous focal 3-witness EF1 instances checked against exact MMS.
    """
    import random

    # 1. Exact DP on grid c = 100
    c = 100
    inf = 10**9
    dp = [inf] * 171
    dp[0] = 0
    for x in range(1, 101):
        wx = w36_weight(c, x)
        for s in range(x, 171):
            if dp[s - x] + wx < dp[s]:
                dp[s] = dp[s - x] + wx
    assert dp[70] == 1800
    assert dp[170] == 3600
    assert min(dp[70:101]) >= 1800

    # 2. Yamagata-Sumita Example 7.2 exact sharpness for h = 1..15
    for h in range(1, 16):
        v, alloc, mms_part, n, mms_target = yamagata_sumita_example72(h)
        assert len(alloc) == n == 6 * h + 1
        assert len(mms_part) == n
        assert sorted(g for b in alloc for g in b) == list(range(len(v)))
        assert sorted(g for b in mms_part for g in b) == list(range(len(v)))
        c0 = sum(v[g] for g in alloc[0])
        assert c0 == 30 * h + 7
        # Certified positional 3-witness EF1 passes globally; 4-witness EF1 fails!
        assert check_certified_kwitness_ef1(v, alloc, k=3) is True
        assert check_existential_kwitness_ef1(v, alloc, k=4) is False
        # Every part in mms_part has EXACT value 51h + 7 = sum(v) / n, so MMS == 51h + 7!
        assert all(sum(v[g] for g in part) == mms_target for part in mms_part)
        assert sum(v) == n * mms_target
        # Ratio (30h + 7) / (51h + 7) > 10/17 and converges to 10/17 from above
        assert 10 * mms_target < 17 * c0
        assert (c0 / mms_target) - (10.0 / 17.0) == pytest.approx(49.0 / (17.0 * (51 * h + 7)))

    # 3. Adversarial heterogeneous focal 3-witness EF1 instances checked against exact_mms
    rng = random.Random(20261221)
    checked_het = 0
    for _ in range(150):
        n = rng.randint(2, 4)
        m = rng.randint(n + 1, 10)
        v = [rng.choice([0, 1, 2, 3, 5, 7, 10, 13, 17, 20]) for _ in range(m)]
        # Build random allocation and check if agent 0 satisfies focal 3-witness EF1
        alloc = [[] for _ in range(n)]
        for g in range(m):
            alloc[rng.randrange(n)].append(g)
        c0 = sum(v[g] for g in alloc[0])
        ok = True
        for b in alloc[1:]:
            b_val = sum(v[g] for g in b)
            wits = sum(1 for g in b if b_val - v[g] <= c0)
            if wits < min(3, len(b)):
                ok = False
                break
        if ok:
            mms_v = exact_mms(v, n)
            assert 10 * mms_v <= 17 * c0
            checked_het += 1
    assert checked_het >= 10


def test_efx0_exact_threshold_sufficiency_and_necessity() -> None:
    """Verify Remark 2.3 exact threshold `k_* = m - n + 1` (for `m > n >= 2`):
    - Sufficiency: existential `(m - n + 1)`-witness EF1 <=> exact EFX0 (including empty bundles & zeros).
    - Necessity: for every `1 <= k <= m - n`, explicit counterexample satisfies certified k-witness EF1
      while violating EFX0.
    """
    # 1. Sufficiency exhaustive check across (n, m) with empty bundles and zeros
    for n, m in [(2, 3), (2, 4), (3, 4), (3, 5)]:
        k_star = m - n + 1
        vals = [
            [0] * m,
            [1] * m,
            [0, 1] + [2] * (m - 2),
            list(range(m)),
            [1] + [3] * (m - 2) + [5],
        ]
        for v in vals:
            for owner in product(range(n), repeat=m):
                alloc = [[g for g in range(m) if owner[g] == i] for i in range(n)]
                ex_k = check_existential_kwitness_ef1(v, alloc, k=k_star)
                efx0 = check_existential_kwitness_ef1(v, alloc, k=m)
                assert ex_k == efx0

    # 2. Necessity construction for ALL 2 <= n < m <= 10 and 1 <= k <= m - n
    tested = 0
    for m in range(3, 11):
        for n in range(2, m):
            for k in range(1, m - n + 1):
                v = [1] + [0] * (m - n - k) + [3] * k + [3 * k - 2] * (n - 1)
                alloc = [list(range(m - n + 1))] + [[g] for g in range(m - n + 1, m)]
                assert len(v) == m and len(alloc) == n
                assert check_certified_kwitness_ef1(v, alloc, k=k) is True
                assert check_existential_kwitness_ef1(v, alloc, k=m) is False
                tested += 1
    assert tested == 120


def test_f6_existential_no_n_factor_and_global_constant_one_ninth() -> None:
    """Verify tightened existential F6 leaf capacity `binom(m - b, s - b)` (no factor n when m > nr)
    and tightened unified joint bound `(n * m)^t <= t^t * 2^(9 * d)`.
    """
    # 1. Exhaustive existential leaf capacity without factor n when m > n * r
    grids = [
        (2, 1, 3, 2),
        (2, 1, 4, 2),
        (2, 2, 5, 3),
        (3, 1, 4, 2),
        (3, 1, 5, 2),
    ]
    for n, r, m, k in grids:
        assert n * r < m and r < k
        s = n * r - 1
        b = (n - 1) * r
        tight_cap = binom(m - b, s - b)
        for owner in product(range(n), repeat=m):
            alloc = [[g for g in range(m) if owner[g] == i] for i in range(n)]
            valid = sum(
                1
                for subset in combinations(range(m), s)
                if check_existential_kwitness_ef1([1 if i in subset else 0 for i in range(m)], alloc, k=k)
            )
            assert valid <= tight_cap

    # 2. Verify tightened global constant 1/9 vs F5 + tightened F6 across parameter grid
    for n in (2, 3, 4, 8, 16):
        for m in (2 * n, 3 * n, 4 * n, 10 * n):
            for k in (3, 4, min(m, max(3, m // n)), m):
                d_nine = f5_f6_joint_explicit_bound_nine(n, m, k)
                d_twelve = f5_f6_joint_explicit_bound(n, m, k)
                assert d_nine >= d_twelve
                d_f5 = f5_lower_bound(n, m, k)
                # Tightened existential F6 bound when n * (k - 1) < m
                r = k - 1
                if n * r < m:
                    s = n * r - 1
                    b = (n - 1) * r
                    num = binom(m, b)
                    den = binom(s, b)
                    d_f6_tight = ((num + den - 1) // den - 1).bit_length()
                else:
                    d_f6_tight = 0
                t = min(n * k, m)
                assert (n * m) ** t <= (t ** t) * (2 ** (9 * max(d_f5, d_f6_tight)))




def test_four_bundle_obstruction_to_concave_weight_certificates() -> None:
    """Exact local constraints after scaling values by ten and weights by 36c."""
    from fractions import Fraction

    c = 10
    cap = 36 * c
    weights = {x: Fraction(w36_weight(c, x), cap) for x in (2, 5, 7, 10)}
    for bundle in ((10, 10), (5, 5, 5)):
        assert all(sum(bundle) - x <= c for x in bundle)
        assert sum(weights[x] for x in bundle) == 1
    for bundle in ((10, 7), (10, 5, 2)):
        assert sum(bundle) == 17
        assert sum(weights[x] for x in bundle) == 1
    # The first two constraints bound w(1), w(1/2) from above.
    one_upper, half_upper = Fraction(1, 2), Fraction(1, 3)
    fifth_lower = 1 - one_upper - half_upper
    seven_tenths_lower = 1 - one_upper
    assert 2 * 2 + 3 * 7 == 5 * 5
    chord = (2 * fifth_lower + 3 * seven_tenths_lower) / 5
    assert chord == Fraction(11, 30) > half_upper
