"""Valuation-isolated comparison-query algorithms (Theorem D, E-Linear, E-Sorted)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Protocol, Sequence


class QueryOracle(Protocol):
    def leq(self, x_bundle: Sequence[int], y_bundle: Sequence[int]) -> bool: ...


def ceil_log2(x: int) -> int:
    """Exact integer ceil(log2(max(1, x))) matching Lean `EFXQuery.ceilLog2`."""
    if x <= 1:
        return 0
    return (x - 1).bit_length()


def theorem_d_upper_bound(m: int, k: int) -> int:
    return (2 * k - 1) * ceil_log2(m) + 4 * k - 3


def theorem_e_linear_upper_bound(n: int, m: int, k: int) -> int:
    return (n * k + n) * (2 * (n - 1) + n * n * (1 + ceil_log2(m)))


def theorem_e_sorted_upper_bound(n: int, m: int, k: int) -> int:
    cln = ceil_log2(n)
    clm = ceil_log2(m)
    return (n * k + n) * (2 * (n - 1) + n * cln + n * (1 + 2 * cln) * (1 + clm))


def solve_theorem_d(m: int, k: int, oracle: QueryOracle) -> list[list[int]]:
    """Simplified 2-agent unsorted k-witness EF1 algorithm (`(2k-1) ceilLog2 m + 4k - 3`)."""
    if k < 1:
        raise ValueError("k must be >= 1")
    r_pool = list(range(m))
    v_lock: list[int] = []
    l_free: list[int] = []
    w_lock: list[int] = []
    while len(v_lock) < k and r_pool:
        l_all = l_free + w_lock
        if v_lock and not oracle.leq(v_lock, l_all + r_pool):
            l_free = l_free + r_pool
            r_pool = []
            break
        lo, hi = 0, len(r_pool)
        while hi - lo > 1:
            t = (lo + hi) // 2
            if oracle.leq(l_all + r_pool[:t], v_lock + r_pool[t:]):
                lo = t
            else:
                hi = t
        x = r_pool[lo]
        pref = r_pool[:lo]
        suff = r_pool[lo + 1 :]
        if oracle.leq(v_lock + suff, l_all + pref):
            r_pool = suff
            v_lock = v_lock + [x]
            l_free = l_free + pref
        else:
            r_pool = l_free + pref
            new_v = w_lock + [x]
            l_free = suff
            w_lock = v_lock
            v_lock = new_v
    return [r_pool + v_lock, l_free + w_lock]


@dataclass
class _BundleState:
    free: list[int]
    locked: list[int]
    tail: int

    def bundle(self) -> list[int]:
        return self.free + self.locked


def _find_extreme(
    active: list[int],
    bs: list[_BundleState],
    oracle: QueryOracle,
    find_min: bool,
) -> int:
    best = active[0]
    for x in active[1:]:
        if find_min:
            if oracle.leq(bs[x].bundle(), bs[best].bundle()):
                best = x
        else:
            if oracle.leq(bs[best].bundle(), bs[x].bundle()):
                best = x
    return best


def _subdiv_all_linear(
    active: list[int],
    bs: list[_BundleState],
    m: int,
    oracle: QueryOracle,
) -> None:
    for i in active:
        bs[i].tail = len(bs[i].free)
    rounds = [True] + [False] * ceil_log2(m)
    for level0 in rounds:
        pending = {i: True for i in active}
        for i in active:
            if not pending[i] or bs[i].tail == 0:
                pending[i] = False
                continue
            j = _find_extreme(active, bs, oracle, find_min=True)
            t = bs[i].tail if level0 else (bs[i].tail + 1) // 2
            if i == j:
                bs[i].tail = t
                pending[i] = False
                continue
            cut = len(bs[i].free) - t
            keep = bs[i].free[:cut]
            tail_slice = bs[i].free[cut:]
            if oracle.leq(bs[i].locked + keep, bs[j].bundle()):
                bs[i].tail = t
                pending[i] = False
            else:
                bs[i].free = keep
                bs[i].tail = bs[i].tail - t
                bs[j].free = bs[j].free + tail_slice
                bs[j].tail = t
                pending[i] = False
                pending[j] = False


def _bin_insert(
    order: list[int],
    u: int,
    bs: list[_BundleState],
    oracle: QueryOracle,
) -> list[int]:
    if not order:
        return [u]
    mid = len(order) // 2
    piv = order[mid]
    if oracle.leq(bs[u].bundle(), bs[piv].bundle()):
        return _bin_insert(order[:mid], u, bs, oracle) + order[mid:]
    return order[: mid + 1] + _bin_insert(order[mid + 1 :], u, bs, oracle)


def _subdiv_all_sorted(
    active: list[int],
    bs: list[_BundleState],
    m: int,
    oracle: QueryOracle,
) -> None:
    for i in active:
        bs[i].tail = len(bs[i].free)
    order: list[int] = []
    for u in reversed(active):
        order = _bin_insert(order, u, bs, oracle)
    rounds = [True] + [False] * ceil_log2(m)
    for level0 in rounds:
        pending = {i: True for i in active}
        for i in active:
            if not pending[i] or bs[i].tail == 0:
                pending[i] = False
                continue
            j = order[0]
            t = bs[i].tail if level0 else (bs[i].tail + 1) // 2
            if i == j:
                bs[i].tail = t
                pending[i] = False
                continue
            cut = len(bs[i].free) - t
            keep = bs[i].free[:cut]
            tail_slice = bs[i].free[cut:]
            if oracle.leq(bs[i].locked + keep, bs[j].bundle()):
                bs[i].tail = t
                pending[i] = False
            else:
                bs[i].free = keep
                bs[i].tail = bs[i].tail - t
                bs[j].free = bs[j].free + tail_slice
                bs[j].tail = t
                pending[i] = False
                pending[j] = False
                rem = [x for x in order[1:] if x != i]
                rem = _bin_insert(rem, i, bs, oracle)
                order = _bin_insert(rem, j, bs, oracle)


def _solve_theorem_e_core(
    n: int,
    m: int,
    k: int,
    oracle: QueryOracle,
    use_sorted: bool,
) -> list[list[int]]:
    if n < 2 or k < 1:
        raise ValueError("Require n >= 2 and k >= 1")
    active = list(range(n))
    finished: list[list[int]] = []
    bs = [
        _BundleState(free=list(range(m)), locked=[], tail=m)
        if i == 0
        else _BundleState(free=[], locked=[], tail=0)
        for i in range(n)
    ]
    while active:
        h = _find_extreme(active, bs, oracle, find_min=False)
        if len(bs[h].locked) == k or not bs[h].free:
            finished.append(bs[h].bundle())
            active.remove(h)
            continue
        if use_sorted:
            _subdiv_all_sorted(active, bs, m, oracle)
        else:
            _subdiv_all_linear(active, bs, m, oracle)
        h2 = _find_extreme(active, bs, oracle, find_min=False)
        if bs[h2].free and len(bs[h2].locked) < k:
            last = bs[h2].free.pop()
            bs[h2].locked.append(last)
            bs[h2].tail = 0
        else:
            finished.append(bs[h2].bundle())
            active.remove(h2)
    return finished


def solve_theorem_e_linear(n: int, m: int, k: int, oracle: QueryOracle) -> list[list[int]]:
    """General (n, m, k) Lock-and-Evict with linear min-scan (`O(k n^3 log m)`)."""
    return _solve_theorem_e_core(n, m, k, oracle, use_sorted=False)


def solve_theorem_e_sorted(n: int, m: int, k: int, oracle: QueryOracle) -> list[list[int]]:
    """General (n, m, k) Lock-and-Evict with binary-insertion sorted order (`O(k n^2 log n log m)`)."""
    return _solve_theorem_e_core(n, m, k, oracle, use_sorted=True)


def sort_lpt_efx0_upper_bound(n: int, m: int) -> int:
    """Exact worst-case query bound for adversarial-tie-safe Sort + LPT EFX0."""
    if n <= 1 or m <= n:
        return 0
    return sum(ceil_log2(i + 1) for i in range(1, m)) + m * ceil_log2(n)


def solve_sort_lpt_efx0(n: int, m: int, oracle: QueryOracle) -> list[list[int]]:
    """Adversarial-tie-safe Sort + LPT achieving complete EFX0 in O(m log m) queries.

    Uses binary-insertion sort to obtain a true non-increasing order `v(g_0) >= ... >= v(g_{m-1})`
    (valid under arbitrary stateful non-consistent ties because the underlying valuation `v` is
    transitive) followed by binary-insertion LPT maintaining a true non-decreasing order of the `n`
    bundle loads. When `m <= n`, assigns at most one item per agent with 0 queries.
    """
    if n <= 0:
        raise ValueError("n must be >= 1")
    if n == 1:
        return [list(range(m))]
    if m <= n:
        return [[i] if i < m else [] for i in range(n)]

    # Step 1: binary-insertion sort goods into non-increasing value order.
    sorted_goods: list[int] = [0]
    for g in range(1, m):
        lo, hi = 0, len(sorted_goods)
        while lo < hi:
            mid = (lo + hi) // 2
            if oracle.leq([sorted_goods[mid]], [g]):
                # v(sorted_goods[mid]) <= v(g) -> place g at or before mid
                hi = mid
            else:
                # v(g) <= v(sorted_goods[mid]) -> place g after mid
                lo = mid + 1
        sorted_goods.insert(lo, g)

    # Step 2: LPT with binary-insertion maintenance of non-decreasing bundle loads.
    bundles: list[list[int]] = [[] for _ in range(n)]
    order: list[int] = list(range(n))
    for g in sorted_goods:
        min_idx = order.pop(0)
        bundles[min_idx].append(g)
        # Re-insert min_idx into the remaining n-1 bundles in non-decreasing load order.
        lo, hi = 0, len(order)
        while lo < hi:
            mid = (lo + hi) // 2
            if oracle.leq(bundles[min_idx], bundles[order[mid]]):
                hi = mid
            else:
                lo = mid + 1
        order.insert(lo, min_idx)
    return bundles


def sparse_selection_lpt_upper_bound(n: int, m: int) -> int:
    """Exact worst-case query bound matching Lean `EFXQuery.sparse_selection_lpt_correct`:
    `45 * m + 45 * n + 3 * r * ceil_log2(r)` for `m = n + r`, `1 <= r < n` (`0` when `m <= n`).
    """
    if n <= 1 or m <= n:
        return 0
    r = m - n
    if r >= n:
        raise ValueError(f"Sparse regime requires n < m < 2n, got n={n}, m={m}")
    return 45 * m + 45 * n + 3 * r * ceil_log2(r)


def _bin_insert_key(
    sorted_items: list,
    item,
    key_fn,
    asc: bool,
    oracle: QueryOracle,
) -> list:
    lo, hi = 0, len(sorted_items)
    while lo < hi:
        mid = (lo + hi) // 2
        if asc:
            go_left = oracle.leq([key_fn(item)], [key_fn(sorted_items[mid])])
        else:
            go_left = oracle.leq([key_fn(sorted_items[mid])], [key_fn(item)])
        if go_left:
            hi = mid
        else:
            lo = mid + 1
    return sorted_items[:lo] + [item] + sorted_items[lo:]


def _bin_sort_key(items: list, key_fn, asc: bool, oracle: QueryOracle) -> list:
    acc: list = []
    for x in items:
        acc = _bin_insert_key(acc, x, key_fn, asc, oracle)
    return acc


def _select_split_bfprt(
    items: list,
    idx: int,
    key_fn,
    oracle: QueryOracle,
) -> tuple[list, object, list]:
    """Valuation-free, adversarial-tie-safe 5-tuple BFPRT returning 3-way partition `(L, piv, R)`.

    Matches Lean `EFXQuery.selectSplitKeyFuel`:
    - `len(L) == idx`, exact multiset preservation, `v(L) <= v(piv) <= v(R)`.
    - Always uses `<= 45 * len(items)` single-item comparison queries even under all-equal
      stateful non-consistent tie-breaking, because 3 elements of each `less_g` group go directly
      to `L` and 3 elements of each `greater_g` group go directly to `R` with 0 extra queries.
    """
    if not (0 <= idx < len(items)):
        raise ValueError(f"Index {idx} out of range for length {len(items)}")
    if len(items) < 25:
        s = _bin_sort_key(items, key_fn, asc=True, oracle=oracle)
        return s[:idx], s[idx], s[idx + 1 :]

    # Form sorted 5-tuples (`<= 8` comparisons per group via binary insertion)
    groups: list[tuple] = []
    pos = 0
    while pos + 5 <= len(items):
        g = _bin_sort_key(items[pos : pos + 5], key_fn, asc=True, oracle=oracle)
        groups.append(tuple(g))
        pos += 5
    rem = items[pos:]

    mid_idx = (len(groups) - 1) // 2
    less_g, piv_g, greater_g = _select_split_bfprt(
        groups,
        mid_idx,
        key_fn=lambda grp: key_fn(grp[2]),
        oracle=oracle,
    )
    piv = piv_g[2]

    # Guaranteed placements without extra queries:
    left_fixed: list = [piv_g[0], piv_g[1]]
    for grp in less_g:
        left_fixed.extend((grp[0], grp[1], grp[2]))
    right_fixed: list = [piv_g[3], piv_g[4]]
    for grp in greater_g:
        right_fixed.extend((grp[2], grp[3], grp[4]))

    # Partition remaining `2*(G-1) + len(rem)` unknown items against `piv`
    unknown: list = []
    for grp in less_g:
        unknown.extend((grp[3], grp[4]))
    for grp in greater_g:
        unknown.extend((grp[0], grp[1]))
    unknown.extend(rem)

    u_left: list = []
    u_right: list = []
    for x in unknown:
        if oracle.leq([key_fn(x)], [key_fn(piv)]):
            u_left.append(x)
        else:
            u_right.append(x)

    left_all = left_fixed + u_left
    right_all = right_fixed + u_right

    if idx < len(left_all):
        l1, p1, r1 = _select_split_bfprt(left_all, idx, key_fn, oracle)
        return l1, p1, r1 + [piv] + right_all
    if idx == len(left_all):
        return left_all, piv, right_all
    l2, p2, r2 = _select_split_bfprt(right_all, idx - len(left_all) - 1, key_fn, oracle)
    return left_all + [piv] + l2, p2, r2


def solve_sparse_selection_lpt(n: int, m: int, oracle: QueryOracle) -> list[list[int]]:
    """Adversarial-tie-safe BFPRT Selection + Localized LPT achieving complete EFX0 in
    `O(n + r log(r + 1)) = O(n + r log n)` queries for `m = n + r`, `1 <= r < n`.

    Faithful Python mirror of Lean `EFXQuery.runSparseSelectionLPT`.
    """
    if n <= 0:
        raise ValueError("n must be >= 1")
    if m <= n:
        return [[i] if i < m else [] for i in range(n)]
    r = m - n
    if r >= n:
        raise ValueError(f"Sparse regime requires n < m < 2n, got n={n}, m={m}")

    all_goods = list(range(m))
    # 1. Split all m goods into r lightest (tail) and n heaviest (anchors)
    tail, a0, a_rest = _select_split_bfprt(all_goods, r, key_fn=lambda x: x, oracle=oracle)
    anchors = [a0] + a_rest
    # 2. Split n anchors into r lightest (light_a) and n - r heaviest (heavy_a)
    light_a, h0, h_rest = _select_split_bfprt(anchors, r, key_fn=lambda x: x, oracle=oracle)
    heavy_a = [h0] + h_rest
    # 3. Sort tail descending and light_a ascending via binary-insertion sort
    tail_desc = _bin_sort_key(tail, key_fn=lambda x: x, asc=False, oracle=oracle)
    light_asc = _bin_sort_key(light_a, key_fn=lambda x: x, asc=True, oracle=oracle)
    # 4. Localized r-step LPT over light_asc, keeping heavy_a untouched as singletons
    ord_bundles: list[list[int]] = [[a] for a in light_asc]
    for t in tail_desc:
        b_min = ord_bundles.pop(0)
        b_new = [t] + b_min
        lo, hi = 0, len(ord_bundles)
        while lo < hi:
            mid = (lo + hi) // 2
            if oracle.leq(b_new, ord_bundles[mid]):
                hi = mid
            else:
                lo = mid + 1
        ord_bundles.insert(lo, b_new)
    return ord_bundles + [[h] for h in heavy_a]
