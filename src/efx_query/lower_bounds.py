"""Exact combinatorics and computational verifiers for lower bounds F1--F7b."""

from __future__ import annotations

from itertools import combinations
from math import comb, factorial
from typing import Sequence

from .algorithms import ceil_log2
from .oracle import check_certified_kwitness_ef1, check_existential_kwitness_ef1


def binom(n: int, r: int) -> int:
    if r < 0 or r > n:
        return 0
    return comb(n, r)


def stirling2(s: int, n: int) -> int:
    """Exact Stirling number of the second kind S(s, n)."""
    if s == 0 and n == 0:
        return 1
    if s <= 0 or n <= 0 or n > s:
        return 0
    dp = [[0] * (n + 1) for _ in range(s + 1)]
    dp[0][0] = 1
    for i in range(1, s + 1):
        for j in range(1, min(i, n) + 1):
            dp[i][j] = j * dp[i - 1][j] + dp[i - 1][j - 1]
    return dp[s][n]


def f1_lower_bound(n: int, m: int) -> int:
    """F1 exact depth bound: d >= ceil(log2(m / n)) from m <= n * 2^d."""
    if m <= n:
        return 0
    return ceil_log2((m + n - 1) // n)


def f2_lower_bound(n: int, m: int, k: int, s: int | None = None) -> int:
    """F2 exact depth bound from S(s, n) * 2^r <= 2^d where r = floor(log2(m/s))."""
    if s is None:
        s = min(m, n + k - 1)
    if s < n or s > min(m, n + k - 1):
        return 0
    st = stirling2(s, n)
    r = (m // s).bit_length() - 1
    return ceil_log2(st) + max(0, r)


def f3_lower_bound(n: int, m: int, k: int, r: int | None = None) -> int:
    """F3 exact depth bound from binom(m, r) <= n * binom(n*(r-1)+1, r) * 2^d."""
    if r is None:
        r = min(k, (m - 1) // n + 1) if m >= 1 else 0
    if r < 1 or r > k:
        return 0
    s = n * (r - 1) + 1
    if s > m:
        return 0
    num = binom(m, r)
    den = n * binom(s, r)
    ratio_ceil = (num + den - 1) // den
    return ceil_log2(ratio_ceil)


def f4_lower_bound(n: int, m: int, k: int, r: int | None = None) -> int:
    """F4 exact depth bound for existential (uncertified) k-witness EF1:
    requires strict 1 <= r < k and s = n*(r-1)+1 <= m, yielding
    binom(m, r) <= n * binom(s, r) * 2^d.
    """
    if k <= 1:
        return 0
    if r is None:
        r = min(k - 1, (m - 1) // n + 1) if m >= 1 else 0
    if r < 1 or r >= k:
        return 0
    s = n * (r - 1) + 1
    if s > m:
        return 0
    num = binom(m, r)
    den = n * binom(s, r)
    ratio_ceil = (num + den - 1) // den
    return ceil_log2(ratio_ceil)


def best_growing_k_lower_bound(n: int, m: int, k: int) -> tuple[int, str]:
    """Return the sharpest exact lower bound among F1, F2 (best s), and F3 (best r)."""
    best_val = f1_lower_bound(n, m)
    best_src = "F1"
    for s in range(n, min(m, n + k - 1) + 1):
        val = f2_lower_bound(n, m, k, s)
        if val > best_val:
            best_val = val
            best_src = f"F2(s={s})"
    max_r = min(k, (m - 1) // n + 1) if m >= 1 else 0
    for r in range(1, max_r + 1):
        val = f3_lower_bound(n, m, k, r)
        if val > best_val:
            best_val = val
            best_src = f"F3(r={r})"
    return best_val, best_src


def base3_forcing_valuation(m: int, blocks: Sequence[Sequence[int]]) -> list[int]:
    r"""Direct base-3 unique EFX forcing valuation on an n-block partition of support P ⊆ [m].

    Matches `EFXQuery/LowerBoundsF2.lean`:
    - Let `s = sum |B_j|` and `P = union B_j` (sorted as `p_0 < ... < p_{s-1}`).
    - Each block `B_j` has minimum element as anchor `a_j = min(B_j)`.
    - Non-anchor `p_q` in `B_j` gets weight `3^q`.
    - Anchor `a_j` gets weight `3^(s+1) - sum_{p_q in B_j \ {a_j}} 3^q`.
    - Items outside `P` get weight `0`.
    """
    support = sorted(g for blk in blocks for g in blk)
    if len(set(support)) != len(support):
        raise ValueError("Blocks must be pairwise disjoint")
    s = len(support)
    rank = {g: q for q, g in enumerate(support)}
    c_val = 3 ** (s + 1)
    v = [0] * m
    for blk in blocks:
        if not blk:
            raise ValueError("Blocks must be nonempty")
        anchor = min(blk)
        non_anchors = [g for g in blk if g != anchor]
        non_sum = 0
        for g in non_anchors:
            w = 3 ** rank[g]
            v[g] = w
            non_sum += w
        v[anchor] = c_val - non_sum
    return v


def _all_unlabeled_partitions(items: list[int], n: int) -> list[tuple[tuple[int, ...], ...]]:
    """Enumerate all S(|items|, n) unlabeled n-block partitions of `items`."""
    if n == 1:
        return [(tuple(sorted(items)),)] if items else []
    if len(items) < n:
        return []
    first = items[0]
    rest = items[1:]
    out: list[tuple[tuple[int, ...], ...]] = []
    # Case 1: first forms a singleton block
    for sub in _all_unlabeled_partitions(rest, n - 1):
        out.append(((first,),) + sub)
    # Case 2: first joins one of the n blocks of a partition of rest
    for sub in _all_unlabeled_partitions(rest, n):
        for idx in range(n):
            new_sub = list(sub)
            new_sub[idx] = tuple(sorted((first,) + new_sub[idx]))
            out.append(tuple(sorted(new_sub)))
    return sorted(set(out))


def enumerate_efx0_partitions(
    v: Sequence[int],
    n: int,
    k: int | None = None,
) -> list[tuple[tuple[int, ...], ...]]:
    """Enumerate all unlabeled n-partitions of support(v) satisfying existential k-witness EF1 (or EFX0)."""
    support = [g for g, val in enumerate(v) if val > 0]
    m = len(v)
    zeros = [g for g, val in enumerate(v) if val == 0]
    res: list[tuple[tuple[int, ...], ...]] = []
    # Also consider partitions with empty blocks (when |support| < n) if any; here check all S(|support|, n)
    # plus all assignments of support items to n unlabeled bins (allowing empty bins).
    def _gen_bins(idx: int, bins: list[list[int]]) -> None:
        if idx == len(support):
            alloc = [list(b) for b in bins]
            while len(alloc) < n:
                alloc.append([])
            # Append all zero-value goods to bin 0 (zero goods do not affect values or witness checks on positive support)
            full_alloc = [alloc[0] + zeros] + alloc[1:]
            eff_k = m if k is None else k
            if check_existential_kwitness_ef1(v, full_alloc, eff_k):
                canon = tuple(sorted(tuple(sorted(b)) for b in alloc))
                res.append(canon)
            return
        g = support[idx]
        for b_idx in range(len(bins)):
            bins[b_idx].append(g)
            _gen_bins(idx + 1, bins)
            bins[b_idx].pop()
        if len(bins) < n:
            bins.append([g])
            _gen_bins(idx + 1, bins)
            bins.pop()

    _gen_bins(0, [])
    return sorted(set(res))


def f3_verify_leaf_capacity(
    m: int,
    n: int,
    r: int,
    k: int,
    ordered_alloc: Sequence[Sequence[int]],
) -> tuple[int, int]:
    """Exhaustively count binary s-subset instances (s = n*(r-1)+1) satisfied by `ordered_alloc`.

    Returns `(valid_count, theoretical_upper_bound = n * binom(m - r, s - r))`.
    """
    s = n * (r - 1) + 1
    assert s <= m and 1 <= r <= k
    valid = 0
    for subset in combinations(range(m), s):
        v = [0] * m
        for g in subset:
            v[g] = 1
        if check_certified_kwitness_ef1(v, ordered_alloc, k):
            valid += 1
    return valid, n * binom(m - r, s - r)


def f5_layered_valuation(
    n: int,
    a: int,
    m: int,
    layer_perms: Sequence[Sequence[int]],
) -> list[int]:
    """Construct the exact F5 layered-permutation forcing valuation on `m >= n * a` goods.

    Matches `EFXQuery/LowerBoundsJoint.lean::f5Val`:
    - `layer_perms` has length `a - 1`, each element a permutation of `0..n-1`.
    - Non-anchor `n + q` (`0 <= q < n*(a-1)`) gets weight `3^q` and targets anchor `layer_perms[q // n][q % n]`.
    - Anchor `i` (`0 <= i < n`) gets weight `3^(n*a) - sum_{q: target(q)=i} 3^q`.
    - Goods `n*a .. m-1` get weight `0` (zero padding).
    """
    if n < 2 or a < 1 or n * a > m:
        raise ValueError(f"Invalid F5 parameters: n={n}, a={a}, m={m}")
    if len(layer_perms) != a - 1:
        raise ValueError(f"Expected {a - 1} layer permutations, got {len(layer_perms)}")
    v = [0] * m
    big_v = 3 ** (n * a)
    deduct = [0] * n
    for layer_idx, perm in enumerate(layer_perms):
        if sorted(perm) != list(range(n)):
            raise ValueError(f"Layer {layer_idx} is not a permutation of 0..{n - 1}: {perm}")
        for pos, anchor in enumerate(perm):
            q = layer_idx * n + pos
            w = 3 ** q
            v[n + q] = w
            deduct[anchor] += w
    for i in range(n):
        v[i] = big_v - deduct[i]
    return v


def f5_lower_bound(n: int, m: int, k: int, a: int | None = None) -> int:
    """F5 exact depth bound: d >= ceil(log2((n!)^(a-1))) for 1 <= a < k and n*a <= m."""
    if n < 2 or k <= 2 or m < 2 * n:
        return 0
    if a is None:
        a = min(k - 1, m // n)
    if a < 1 or a >= k or n * a > m:
        return 0
    return ceil_log2(factorial(n) ** (a - 1))


def f6_lower_bound(
    n: int,
    m: int,
    k: int,
    r: int | None = None,
    *,
    certified: bool = True,
) -> int:
    """F6 exact depth bound from binom(m, b) <= n * binom(s, b) * 2^d.

    Here `s = n * r - 1 <= m` and `b = (n - 1) * r`.
    Certified model allows `1 <= r <= k`; existential model requires strict `1 <= r < k`.
    """
    if n < 2 or m < n:
        return 0
    r_cap = k if certified else k - 1
    if r is None:
        r = min(r_cap, (m + 1) // n)
    if r < 1 or r > r_cap:
        return 0
    s = n * r - 1
    if s > m:
        return 0
    b = (n - 1) * r
    num = binom(m, b)
    den = n * binom(s, b)
    ratio_ceil = (num + den - 1) // den
    return ceil_log2(ratio_ceil)


def f5_f6_joint_explicit_bound(n: int, m: int, k: int) -> int:
    """Exact minimum integer `d` satisfying Lean's unified explicit inequality
    `(n * m)^t <= t^t * 2^(12 * d)` where `t = min(n * k, m)` (`n >= 2, m >= 2n, 3 <= k <= m`).
    """
    if n < 2 or m < 2 * n or k < 3 or k > m:
        return 0
    t = min(n * k, m)
    lhs = (n * m) ** t
    rhs_base = t ** t
    ratio_ceil = (lhs + rhs_base - 1) // rhs_base
    bits = ceil_log2(ratio_ceil)
    return (bits + 11) // 12


def f5_f6_joint_explicit_bound_nine(n: int, m: int, k: int) -> int:
    """Exact minimum integer `d` satisfying Lean's tightened unified inequality
    `(n * m)^t <= t^t * 2^(9 * d)` where `t = min(n * k, m)` (`n >= 2, m >= 2n, 3 <= k <= m`).
    """
    if n < 2 or m < 2 * n or k < 3 or k > m:
        return 0
    t = min(n * k, m)
    lhs = (n * m) ** t
    rhs_base = t ** t
    ratio_ceil = (lhs + rhs_base - 1) // rhs_base
    bits = ceil_log2(ratio_ceil)
    return (bits + 8) // 9


def w36_weight(c: int, x: int) -> int:
    """Exact integer-scaled piecewise-linear weight `w36(c, x)` matching `EFXQuery/WelfareMMS.lean`."""
    if 5 * x <= c:
        return 30 * x
    if 2 * x <= c:
        return 20 * x + 2 * c
    if 10 * x <= 7 * c:
        return 30 * x - 3 * c
    return 18 * c


def yamagata_sumita_example72(h: int) -> tuple[list[int], list[list[int]], list[list[int]], int, int]:
    """Sharp 3-witness EF1 family approaching 10/17-MMS (Yamagata & Sumita, arXiv:2608.16109, Ex. 7.2).

    Scaled by `30h` to exact integers (`eps = 7`, `1 + eps = 30h + 7`, `0.5 = 15h`, `0.2 = 6h`).
    Returns `(v, alloc, mms_partition, n_agents, exact_mms_val)` for parameter `h >= 1`:
    - `n = 6h + 1` agents, `m = 21h + 1` goods
    - `alloc[0] = [big]` (value `30h + 7`)
    - `h` bundles of `[eps, 6h, 6h, 6h, 6h, 6h, 6h]`
    - `2h` bundles of `[eps, 15h, 15h, 15h]`
    - `3h` bundles of `[big, big]`
    - `mms_partition` gives EVERY one of the `6h + 1` parts exact value `51h + 7`
    - ratio `v(A_0) / MMS = (30h + 7) / (51h + 7) -> 10/17`.
    """
    if h < 1:
        raise ValueError("Parameter h must be >= 1")
    n = 6 * h + 1
    big = 30 * h + 7
    half = 15 * h
    fifth = 6 * h
    eps = 7

    v: list[int] = [big]
    alloc: list[list[int]] = [[0]]
    big_ids: list[int] = [0]
    half_ids: list[int] = []
    fifth_ids: list[int] = []
    eps_ids: list[int] = []
    idx = 1

    # h bundles: [eps, 0.2, 0.2, 0.2, 0.2, 0.2, 0.2]
    for _ in range(h):
        b = list(range(idx, idx + 7))
        alloc.append(b)
        v.extend([eps] + [fifth] * 6)
        eps_ids.append(idx)
        fifth_ids.extend(range(idx + 1, idx + 7))
        idx += 7

    # 2h bundles: [eps, 0.5, 0.5, 0.5]
    for _ in range(2 * h):
        b = list(range(idx, idx + 4))
        alloc.append(b)
        v.extend([eps, half, half, half])
        eps_ids.append(idx)
        half_ids.extend(range(idx + 1, idx + 4))
        idx += 4

    # 3h bundles: [1 + eps, 1 + eps]
    for _ in range(3 * h):
        b = [idx, idx + 1]
        alloc.append(b)
        v.extend([big, big])
        big_ids.extend(b)
        idx += 2

    # Exact MMS partition: B_0 = [big_0] + all 3h epsilons; B_r = [big_r, half_{r-1}, fifth_{r-1}]
    mms_partition: list[list[int]] = [[big_ids[0]] + eps_ids]
    for r in range(6 * h):
        mms_partition.append([big_ids[r + 1], half_ids[r], fifth_ids[r]])

    mms_val = 51 * h + 7
    return v, alloc, mms_partition, n, mms_val


def exact_mms(v: Sequence[int], n: int) -> int:
    """Exact maximin share `max_P min_j v(P_j)` via pruned branch-and-bound for small `(n, m)`."""
    if n <= 0:
        raise ValueError("n must be >= 1")
    if len(v) < n:
        return 0
    items = sorted(v, reverse=True)
    total = sum(items)
    best = 0
    loads = [0] * n

    def _dfs(idx: int, rem_sum: int) -> None:
        nonlocal best
        if idx == len(items):
            cur = min(loads)
            if cur > best:
                best = cur
            return
        # Upper bound: even distributing rem_sum optimally cannot exceed (sum(loads) + rem_sum) // n
        if (total // n) <= best:
            return
        # Also each bin below best+1 needs at least (best + 1 - load)
        need = sum(max(0, best + 1 - ld) for ld in loads)
        if need > rem_sum:
            return
        x = items[idx]
        seen_loads: set[int] = set()
        for j in range(n):
            ld = loads[j]
            if ld in seen_loads:
                continue
            seen_loads.add(ld)
            loads[j] = ld + x
            _dfs(idx + 1, rem_sum - x)
            loads[j] = ld

    _dfs(0, total)
    return best


def f6_verify_leaf_capacity(
    m: int,
    n: int,
    r: int,
    k: int,
    ordered_alloc: Sequence[Sequence[int]],
    *,
    certified: bool = True,
) -> tuple[int, int]:
    """Exhaustively count binary s-subset instances (s = n*r - 1) satisfied by `ordered_alloc`.

    Returns `(valid_count, theoretical_upper_bound = n * binom(m - b, s - b))` where `b = (n - 1) * r`.
    """
    s = n * r - 1
    b = (n - 1) * r
    assert s <= m and r >= 1
    if certified:
        assert r <= k
    else:
        assert r < k
    checker = check_certified_kwitness_ef1 if certified else check_existential_kwitness_ef1
    valid = 0
    for subset in combinations(range(m), s):
        v = [0] * m
        for g in subset:
            v[g] = 1
        if checker(v, ordered_alloc, k):
            valid += 1
    return valid, n * binom(m - b, s - b)


def best_joint_lower_bound(
    n: int,
    m: int,
    k: int,
    *,
    certified: bool = True,
) -> tuple[int, str]:
    """Return the sharpest exact lower bound across F1, F2, F3/F4, F5, and F6."""
    best_val = f1_lower_bound(n, m)
    best_src = "F1"
    for s in range(n, min(m, n + k - 1) + 1):
        val = f2_lower_bound(n, m, k, s)
        if val > best_val:
            best_val = val
            best_src = f"F2(s={s})"
    if certified:
        max_r3 = min(k, (m - 1) // n + 1) if m >= 1 else 0
        for r in range(1, max_r3 + 1):
            val = f3_lower_bound(n, m, k, r)
            if val > best_val:
                best_val = val
                best_src = f"F3(r={r})"
    else:
        max_r4 = min(k - 1, (m - 1) // n + 1) if m >= 1 and k >= 2 else 0
        for r in range(1, max_r4 + 1):
            val = f4_lower_bound(n, m, k, r)
            if val > best_val:
                best_val = val
                best_src = f"F4(r={r})"
    max_a = min(k - 1, m // n) if n >= 2 else 0
    for a in range(2, max_a + 1):
        val = f5_lower_bound(n, m, k, a)
        if val > best_val:
            best_val = val
            best_src = f"F5(a={a})"
    r6_cap = min(k if certified else k - 1, (m + 1) // n) if n >= 2 else 0
    for r in range(1, r6_cap + 1):
        val = f6_lower_bound(n, m, k, r, certified=certified)
        if val > best_val:
            best_val = val
            best_src = f"F6(r={r})"
    val_7a = f7a_sparse_linear_bound(n, m, k)
    if val_7a > best_val:
        best_val = val_7a
        best_src = "F7a"
    val_7b = f7b_sparse_lower_bound(n, m, k)
    if val_7b > best_val:
        best_val = val_7b
        best_src = "F7b"
    return best_val, best_src


def falling_factorial(n: int, r: int) -> int:
    """Exact falling factorial `(n)_r = n * (n - 1) * ... * (n - r + 1)`."""
    if r < 0 or r > n:
        return 0
    res = 1
    for i in range(r):
        res *= n - i
    return res


def f7a_sparse_linear_bound(n: int, m: int, k: int) -> int:
    """F7a exact sparse linear lower bound: `d >= m - 1` for `n >= 2`, `n < m < 2n`, `k >= 2`."""
    if n < 2 or m <= n or m >= 2 * n or k < 2:
        return 0
    return m - 1


def f7b_sparse_valuation(n: int, r: int, injection: Sequence[int]) -> list[int]:
    """Construct the exact F7b sparse layered-permutation forcing valuation on `m = n + r` goods.

    Matches `EFXQuery/SparseRegime.lean::f7bVal`:
    - `injection` has length `r` with distinct values in `0..n-1`.
    - Tail good `n + q` (`0 <= q < r`) gets weight `3^q` and targets anchor `injection[q]`.
    - Anchor `i` (`0 <= i < n`) gets weight `3^(n + r) - sum_{q: injection[q] == i} 3^q`.
    """
    if n < 2 or r < 1 or r >= n:
        raise ValueError(f"Invalid F7b parameters: n={n}, r={r}")
    if len(injection) != r or len(set(injection)) != r or any(not (0 <= a < n) for a in injection):
        raise ValueError(f"Expected injective length-{r} sequence in 0..{n - 1}, got {injection}")
    m = n + r
    big_v = 3 ** m
    v = [0] * m
    deduct = [0] * n
    for q, anchor in enumerate(injection):
        w = 3 ** q
        v[n + q] = w
        deduct[anchor] += w
    for i in range(n):
        v[i] = big_v - deduct[i]
    return v


def f7b_sparse_lower_bound(n: int, m: int, k: int) -> int:
    """F7b exact sparse depth bound: `d >= ceil(log2((n)_r))` for `m = n + r`, `1 <= r < n`, `3 <= k <= m`."""
    if n < 2 or m <= n or m >= 2 * n or k < 3 or k > m:
        return 0
    r = m - n
    return ceil_log2(falling_factorial(n, r))
