"""Independent verification of Theorem D, E-Linear, E-Sorted, explicit DFS completeness, and paired efficiency."""

from __future__ import annotations

from fractions import Fraction
from itertools import product
import random

import pytest

from efx_query import (
    ComparisonOracle,
    ReplayOracle,
    check_certified_kwitness_ef1,
    dfs_all_tie_paths,
    solve_sparse_selection_lpt,
    solve_theorem_d,
    solve_theorem_e_linear,
    solve_theorem_e_sorted,
    sparse_selection_lpt_upper_bound,
    theorem_d_upper_bound,
    theorem_e_linear_upper_bound,
    theorem_e_sorted_upper_bound,
)


def test_theorem_d_m8_all_zero_complete_dfs() -> None:
    """Fix for M1 +6 counterexample: simplified Theorem D achieves max 14 <= 3*ceilLog2(8)+5 = 14 on ALL tie paths."""
    v = [0] * 8
    res = dfs_all_tie_paths(
        lambda o: solve_theorem_d(8, 2, o),
        v=v,
        n=2,
        k=2,
        max_paths=None,
        verify_replay=True,
    )
    assert res.complete is True
    assert res.pending_remaining == 0
    assert res.paths_checked > 0
    assert res.max_queries == 14
    assert res.max_queries <= theorem_d_upper_bound(8, 2)


def test_theorem_d_exhaustive_small_complete_dfs() -> None:
    """Complete (zero-truncation) DFS over m in 1..4, v in {0,1,2}^m, k in 1..m."""
    total_paths = 0
    for m in range(1, 5):
        for v in product(range(3), repeat=m):
            for k in range(1, m + 1):
                res = dfs_all_tie_paths(
                    lambda o, m=m, k=k: solve_theorem_d(m, k, o),
                    v=v,
                    n=2,
                    k=k,
                    max_paths=None,
                    verify_replay=True,
                )
                assert res.complete is True
                assert res.pending_remaining == 0
                assert res.max_queries <= theorem_d_upper_bound(m, k)
                total_paths += res.paths_checked
    assert total_paths > 500


def test_dfs_truncation_is_explicitly_reported() -> None:
    """Negative control for M2 truncation reporting: setting max_paths must report complete=False & pending>0."""
    res = dfs_all_tie_paths(
        lambda o: solve_theorem_d(8, 2, o),
        v=[0] * 8,
        n=2,
        k=2,
        max_paths=5,
    )
    assert res.paths_checked == 5
    assert res.complete is False
    assert res.pending_remaining > 0


@pytest.mark.parametrize("solver,bound_fn", [
    (solve_theorem_e_linear, theorem_e_linear_upper_bound),
    (solve_theorem_e_sorted, theorem_e_sorted_upper_bound),
])
def test_theorem_e_complete_dfs_small(solver, bound_fn) -> None:
    """Explicitly complete (zero-truncation) tie-branching DFS for small (n, m, k) on both E-Linear and E-Sorted."""
    # Instances whose full reachable tie-tree terminates cleanly (verified complete=True, pending_remaining=0)
    complete_instances = [
        (2, 0, 1, []),
        (2, 1, 1, [0]),
        (2, 2, 1, [0, 0]),
        (2, 2, 2, [0, 0]),
        (2, 3, 1, [1, 2, 4]),
        (2, 4, 2, [0, 1, 2, 4]),
        (2, 4, 2, [1, 2, 4, 8]),
        (3, 2, 1, [1, 2]),
        (3, 4, 2, [1, 2, 4, 8]),
        (3, 5, 2, [0, 1, 2, 4, 8]),
        (4, 5, 2, [1, 2, 4, 8, 16]),
    ]
    for n, m, k, v in complete_instances:
        res = dfs_all_tie_paths(
            lambda o, n=n, m=m, k=k: solver(n, m, k, o),
            v=v,
            n=n,
            k=k,
            max_paths=None,
            verify_replay=True,
        )
        assert res.complete is True, f"Unexpected truncation on {(n, m, k, v)}"
        assert res.pending_remaining == 0
        assert res.max_queries <= bound_fn(n, m, k)

    # Larger all-tie instances have exponential reachable tie trees (e.g. > 2^15 branches):
    # run bounded DFS and explicitly verify honesty of completeness/truncation metadata!
    bounded_all_tie = [
        (2, 4, 2, [0, 0, 0, 0]),
        (3, 4, 2, [1, 1, 1, 1]),
        (4, 4, 1, [0, 0, 0, 0]),
    ]
    for n, m, k, v in bounded_all_tie:
        res = dfs_all_tie_paths(
            lambda o, n=n, m=m, k=k: solver(n, m, k, o),
            v=v,
            n=n,
            k=k,
            max_paths=64,
            verify_replay=True,
        )
        assert res.paths_checked > 0
        assert res.max_queries <= bound_fn(n, m, k)
        if res.paths_checked == 64 and res.pending_remaining > 0:
            assert res.complete is False


def test_exact_rational_valuations_and_replay() -> None:
    """Verify exact Fraction (Q) arithmetic and valuation-free replay equivalence on E-Linear and E-Sorted."""
    v_q = [Fraction(1, 3), Fraction(1, 7), Fraction(5, 6), Fraction(11, 14), Fraction(2, 5), Fraction(0, 1), Fraction(7, 10)]
    for solver, bound_fn in [
        (solve_theorem_e_linear, theorem_e_linear_upper_bound),
        (solve_theorem_e_sorted, theorem_e_sorted_upper_bound),
    ]:
        for tie_mode in ("always_true", "always_false", "alternating"):
            orc = ComparisonOracle(v_q, tie_mode=tie_mode)
            out = solver(3, len(v_q), 2, orc)
            assert check_certified_kwitness_ef1(v_q, out, 2)
            assert orc.calls == len(orc.trace)
            assert orc.calls <= bound_fn(3, len(v_q), 2)
            # Valuation-free replay reproduces identical output, calls, and trace
            rep = ReplayOracle(len(v_q), orc.answer_history())
            out_rep = solver(3, len(v_q), 2, rep)
            assert out_rep == out
            assert rep.calls == orc.calls
            assert rep.trace == orc.trace


def test_paired_e_linear_vs_e_sorted_small_and_large() -> None:
    """Paired verification of E-Linear vs E-Sorted: confirms worst-case bound vs non-dominance."""
    # 1. Small paired grid
    paired_count = 0
    for n in (2, 3, 4):
        for m in range(0, 7):
            for k in (1, 2, 3):
                for v in ([0] * m, [1] * m, list(range(1, m + 1))):
                    for tie_mode in ("always_true", "always_false", "alternating"):
                        o_lin = ComparisonOracle(v, tie_mode=tie_mode)
                        out_lin = solve_theorem_e_linear(n, m, k, o_lin)
                        assert check_certified_kwitness_ef1(v, out_lin, k)
                        assert o_lin.calls <= theorem_e_linear_upper_bound(n, m, k)

                        o_srt = ComparisonOracle(v, tie_mode=tie_mode)
                        out_srt = solve_theorem_e_sorted(n, m, k, o_srt)
                        assert check_certified_kwitness_ef1(v, out_srt, k)
                        assert o_srt.calls <= theorem_e_sorted_upper_bound(n, m, k)
                        paired_count += 1
    assert paired_count == 3 * 7 * 3 * 3 * 3

    # 2. Large paired suite including the all-zero always_false non-dominance witness
    rng = random.Random(20261221)
    n, m, k = 16, 2048, 2
    large_cases = [
        ("all_zero", [0] * m),
        ("all_one", [1] * m),
        ("random_1000", [rng.randint(0, 1000) for _ in range(m)]),
        ("heavy_spike", [100000] * 3 + [1] * (m - 3)),
    ]
    lin_wins = 0
    srt_wins = 0
    for name, v in large_cases:
        for tie_mode in ("always_true", "always_false", "alternating"):
            o_lin = ComparisonOracle(v, tie_mode=tie_mode)
            out_lin = solve_theorem_e_linear(n, m, k, o_lin)
            assert check_certified_kwitness_ef1(v, out_lin, k)
            assert o_lin.calls <= theorem_e_linear_upper_bound(n, m, k)

            o_srt = ComparisonOracle(v, tie_mode=tie_mode)
            out_srt = solve_theorem_e_sorted(n, m, k, o_srt)
            assert check_certified_kwitness_ef1(v, out_srt, k)
            assert o_srt.calls <= theorem_e_sorted_upper_bound(n, m, k)

            if o_srt.calls < o_lin.calls:
                srt_wins += 1
            elif o_lin.calls < o_srt.calls:
                lin_wins += 1

            # Explicitly confirm the honest M2 finding: on all-zero + always_false, E-Linear uses far fewer queries
            if name == "all_zero" and tie_mode == "always_false":
                assert o_lin.calls < o_srt.calls
    assert srt_wins > 0
    assert lin_wins > 0
    # Confirm asymptotic worst-case bound improvement at n=16, m=2048, k=2
    assert theorem_e_sorted_upper_bound(n, m, k) < theorem_e_linear_upper_bound(n, m, k)


def test_sparse_selection_lpt_complete_dfs_and_bfprt_recursion_stress() -> None:
    """Independently verify `solve_sparse_selection_lpt` (BFPRT linear selection + localized LPT):
    1. Complete (zero-truncation) adversarial-tie DFS on small sparse instances.
    2. Real 5-tuple BFPRT recursion stress tests (`m >= 25`) under all-zero, equal, monotone,
       spike, random, and exact Fraction valuations across all tie-breaking strategies, confirming
       complete EFX0, exact query accounting, Lean bound `45*m + 45*n + 3*r*ceilLog2(r)`, and
       valuation-free `ReplayOracle` bisimulation.
    """
    # 1. Complete (zero-truncation) adversarial-tie DFS on small sparse instances
    complete_cases = [
        (2, 3, [0, 0, 0]),
        (2, 3, [5, 2, 5]),
        (3, 4, [0, 0, 0, 0]),
        (3, 4, [4, 2, 2, 1]),
        (3, 5, [3, 3, 2, 1, 1]),
        (4, 5, [10, 5, 5, 2, 1]),
        (4, 6, [7, 7, 4, 3, 2, 1]),
    ]
    for n, m, v in complete_cases:
        res = dfs_all_tie_paths(
            lambda orc, _n=n, _m=m: solve_sparse_selection_lpt(_n, _m, orc),
            v=v,
            n=n,
            k=m,
            max_paths=None,
            verify_replay=True,
        )
        assert res.complete is True
        assert res.pending_remaining == 0
        assert res.paths_checked >= 1
        assert res.max_queries <= sparse_selection_lpt_upper_bound(n, m)

    # 2. Real BFPRT 5-tuple recursion stress tests (`m >= 25`, triggering multi-level 5-tuple selection)
    rng = random.Random(20261221)
    bfprt_grids = [
        (20, 10),  # m = 30
        (25, 1),   # m = 26, r = 1
        (25, 12),  # m = 37
        (30, 5),   # m = 35
        (30, 20),  # m = 50
        (50, 15),  # m = 65
        (60, 40),  # m = 100
        (80, 2),   # m = 82 (extreme linear-in-n regime)
    ]
    total_runs = 0
    for n, r in bfprt_grids:
        m = n + r
        bound = sparse_selection_lpt_upper_bound(n, m)
        valuations = [
            [0] * m,
            [1] * m,
            list(range(m)),
            list(range(m, 0, -1)),
            [100000] * 3 + [5] * (m - 6) + [1, 1, 0],
            [rng.randint(0, 50) for _ in range(m)],
            [Fraction(rng.randint(0, 40), rng.randint(1, 7)) for _ in range(m)],
        ]
        for v in valuations:
            for tie_mode in ("always_true", "always_false", "alternating"):
                orc = ComparisonOracle(v, tie_mode=tie_mode)
                alloc = solve_sparse_selection_lpt(n, m, orc)
                assert len(alloc) == n
                assert check_certified_kwitness_ef1(v, alloc, k=m) is True
                assert orc.calls == len(orc.trace)
                assert orc.calls <= bound
                # Verify exact valuation-free replay bisimulation
                rep = ReplayOracle(m, orc.answer_history())
                alloc_rep = solve_sparse_selection_lpt(n, m, rep)
                assert alloc_rep == alloc
                assert rep.calls == orc.calls
                assert rep.trace == orc.trace
                total_runs += 1
    assert total_runs == len(bfprt_grids) * 7 * 3


def test_sparse_selection_lpt_large_scale_150_scripted_stress() -> None:
    """Large-scale deterministic stress suite (150 instances, n up to 625, m up to 1,249)
    with scripted non-consistent tie sequences, directly checking partition validity,
    every per-item EFX0 removal inequality, and exact Lean query bound `45*(n+m) + 3*r*ceilLog2(r)`.
    """
    rng = random.Random(601)
    count = 0
    max_m = 0
    for n in (13, 24, 25, 26, 61, 124, 125, 126, 251, 625):
        for r in (1, n // 2, n - 1):
            m = n + r
            max_m = max(max_m, m)
            bound = sparse_selection_lpt_upper_bound(n, m)
            valuations = (
                [0] * m,
                [1] * m,
                [rng.randrange(5) for _ in range(m)],
                list(range(m)),
                [1 << (i % 31) for i in range(m)],
            )
            for v in valuations:
                script = "".join(rng.choices("01", k=113))
                orc = ComparisonOracle(v, "scripted", script)
                alloc = solve_sparse_selection_lpt(n, m, orc)
                assert len(alloc) == n
                assert sorted(x for b in alloc for x in b) == list(range(m))
                loads = [sum(v[i] for i in b) for b in alloc]
                min_load = min(loads)
                assert all(loads[j] - v[x] <= min_load for j, b in enumerate(alloc) for x in b)
                assert orc.calls == len(orc.trace)
                assert orc.calls <= bound
                count += 1
    assert count == 150
    assert max_m == 1249


def test_non_maximum_locking_three_agent_counterexample_on_subroutine_b() -> None:
    """Verify the Section 4.2 3-agent counterexample proving locking on a non-maximum bundle fails.

    State A0=[10], A1=[10,1], A2=[5,2,3,10] (lo=10, hi=20) is a fixed point of Subroutine B
    (both linear and sorted) satisfying TailInv(i, 10, 1) and Definition 4.1(b). Prematurely
    locking trailing item 1 on non-maximum A1 (alongside 10 on max A2) causes Round 2 of
    Subroutine B to output A0=[10,2] (12), A1=[10,3,1] (14), A2=[5,10] (15), expiring lock 1.
    """
    from efx_query.algorithms import _BundleState, _subdiv_all_linear, _subdiv_all_sorted

    vals = [10, 10, 1, 5, 2, 3, 10]
    m = len(vals)
    for fn in (_subdiv_all_linear, _subdiv_all_sorted):
        bs1 = [
            _BundleState(free=[0], locked=[], tail=1),
            _BundleState(free=[1, 2], locked=[], tail=2),
            _BundleState(free=[3, 4, 5, 6], locked=[], tail=4),
        ]
        o1 = ComparisonOracle(vals, tie_mode="always_true")
        fn([0, 1, 2], bs1, m, o1)
        assert [b.free for b in bs1] == [[0], [1, 2], [3, 4, 5, 6]]
        assert [b.tail for b in bs1] == [1, 1, 1]

        bs2 = [
            _BundleState(free=[0], locked=[], tail=0),
            _BundleState(free=[1], locked=[2], tail=0),
            _BundleState(free=[3, 4, 5], locked=[6], tail=0),
        ]
        o2 = ComparisonOracle(vals, tie_mode="always_true")
        fn([0, 1, 2], bs2, m, o2)
        assert [b.free for b in bs2] == [[0, 4], [1, 5], [3]]
        assert [b.locked for b in bs2] == [[], [2], [6]]
        loads = [sum(vals[g] for g in b.bundle()) for b in bs2]
        assert loads == [12, 14, 15]
        assert loads[1] - vals[2] == 13 > loads[0]
