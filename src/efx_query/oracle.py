"""Strict comparison-query oracle, replay harness, fairness checkers, and explicit-truncation DFS."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Sequence, Union

Number = Union[int, Fraction]


class BranchNeeded(Exception):
    """Raised by `ComparisonOracle` in branching tie mode when a tie bit is needed."""


def _validate_bundle(bundle: Sequence[int], m: int) -> tuple[int, ...]:
    items = tuple(bundle)
    if len(set(items)) != len(items):
        raise ValueError(f"Duplicate item in queried bundle: {items}")
    for g in items:
        if not isinstance(g, int) or isinstance(g, bool) or not (0 <= g < m):
            raise ValueError(f"Invalid item index {g!r} for m={m}")
    return items


class ComparisonOracle:
    """Strict binary subset comparison oracle returning True iff v(X) <= v(Y) (with adversarial ties)."""

    def __init__(
        self,
        v: Sequence[Number],
        tie_mode: str = "always_true",
        tie_bits: str | None = None,
    ) -> None:
        self._v = tuple(v)
        self.m = len(self._v)
        self.tie_mode = tie_mode
        self._tie_bits = tie_bits
        self._tie_pos = 0
        self.calls = 0
        self.trace: list[tuple[tuple[int, ...], tuple[int, ...], bool]] = []

    def leq(self, x_bundle: Sequence[int], y_bundle: Sequence[int]) -> bool:
        """Return True iff v(X) <= v(Y); strictly validates bundle well-formedness and logs trace."""
        xb = _validate_bundle(x_bundle, self.m)
        yb = _validate_bundle(y_bundle, self.m)
        self.calls += 1
        vx = sum((self._v[g] for g in xb), 0)
        vy = sum((self._v[g] for g in yb), 0)
        if vx < vy:
            ans = True
        elif vx > vy:
            ans = False
        else:
            if self.tie_mode == "branch":
                assert self._tie_bits is not None
                if self._tie_pos >= len(self._tie_bits):
                    raise BranchNeeded
                ans = self._tie_bits[self._tie_pos] == "1"
                self._tie_pos += 1
            elif self.tie_mode == "always_true":
                ans = True
            elif self.tie_mode == "always_false":
                ans = False
            elif self.tie_mode == "alternating":
                ans = (self.calls % 2) == 1
            elif self.tie_mode == "scripted":
                assert self._tie_bits is not None
                ans = self._tie_bits[self._tie_pos % len(self._tie_bits)] == "1"
                self._tie_pos += 1
            else:
                raise ValueError(f"Unknown tie_mode: {self.tie_mode!r}")
        self.trace.append((xb, yb, ans))
        return ans

    def answer_history(self) -> list[bool]:
        return [ans for _, _, ans in self.trace]


class ReplayOracle:
    """Valuation-FREE replay oracle driven strictly by a recorded boolean answer list."""

    def __init__(self, m: int, answers: Sequence[bool]) -> None:
        self.m = m
        self._answers = list(answers)
        self._pos = 0
        self.calls = 0
        self.trace: list[tuple[tuple[int, ...], tuple[int, ...], bool]] = []

    def leq(self, x_bundle: Sequence[int], y_bundle: Sequence[int]) -> bool:
        xb = _validate_bundle(x_bundle, self.m)
        yb = _validate_bundle(y_bundle, self.m)
        self.calls += 1
        if self._pos >= len(self._answers):
            raise RuntimeError("ReplayOracle ran out of recorded answers")
        ans = self._answers[self._pos]
        self._pos += 1
        self.trace.append((xb, yb, ans))
        return ans


def check_partition(m: int, n: int, bundles: Sequence[Sequence[int]]) -> None:
    if len(bundles) != n:
        raise AssertionError(f"Expected {n} bundles, got {len(bundles)}")
    seen: list[int] = []
    for b in bundles:
        for g in b:
            if not (0 <= g < m):
                raise AssertionError(f"Good {g} out of range [0, {m})")
            seen.append(g)
    if sorted(seen) != list(range(m)):
        raise AssertionError(f"Allocation is not a complete partition of [0,{m}): {bundles}")


def check_certified_kwitness_ef1(
    v: Sequence[Number],
    bundles: Sequence[Sequence[int]],
    k: int,
) -> bool:
    """Check positional k-witness EF1 (`last_{k'}(A_j)` from arXiv:2608.16109 §7)."""
    m = len(v)
    n = len(bundles)
    check_partition(m, n, bundles)
    vals = [sum((v[g] for g in b), 0) for b in bundles]
    for j, bj in enumerate(bundles):
        k_eff = min(k, len(bj))
        witnesses = bj[len(bj) - k_eff :]
        for i in range(n):
            for g in witnesses:
                if vals[j] - v[g] > vals[i]:
                    return False
    return True


def check_existential_kwitness_ef1(
    v: Sequence[Number],
    bundles: Sequence[Sequence[int]],
    k: int,
) -> bool:
    """Check existential (uncertified) k-witness EF1: each bundle has >= min(k, |B|) valid witnesses."""
    m = len(v)
    n = len(bundles)
    check_partition(m, n, bundles)
    vals = [sum((v[g] for g in b), 0) for b in bundles]
    min_val = min(vals)
    for j, bj in enumerate(bundles):
        need = min(k, len(bj))
        valid = sum(1 for g in bj if vals[j] - v[g] <= min_val)
        if valid < need:
            return False
    return True


@dataclass(frozen=True)
class DFSResult:
    """Explicit result of tie-branching DFS; NEVER hides truncation."""

    paths_checked: int
    max_queries: int
    min_queries: int
    complete: bool
    pending_remaining: int
    max_witness_bits: str


def dfs_all_tie_paths(
    solver: Callable[[ComparisonOracle], Sequence[Sequence[int]]],
    v: Sequence[Number],
    n: int,
    k: int,
    max_paths: int | None = None,
    verify_replay: bool = False,
) -> DFSResult:
    """Explore tie-breaking branches of `solver` and explicitly report completeness vs truncation."""
    stack: list[str] = [""]
    paths = 0
    max_q = -1
    min_q = 10**18
    max_bits = ""
    while stack:
        if max_paths is not None and paths >= max_paths:
            break
        bits = stack.pop()
        orc = ComparisonOracle(v, tie_mode="branch", tie_bits=bits)
        try:
            out = solver(orc)
        except BranchNeeded:
            stack.append(bits + "0")
            stack.append(bits + "1")
            continue
        assert len(out) == n, f"Expected {n} bundles, got {len(out)}"
        assert orc.calls == len(orc.trace), "Uncounted query detected"
        assert check_certified_kwitness_ef1(v, out, k), (
            f"Certified k-witness EF1 failed for v={v}, k={k}, bits={bits!r}, out={out}"
        )
        if verify_replay:
            rep = ReplayOracle(len(v), orc.answer_history())
            out_rep = solver(rep)
            assert [list(b) for b in out_rep] == [list(b) for b in out]
            assert rep.calls == orc.calls
            assert rep.trace == orc.trace
        paths += 1
        if orc.calls > max_q:
            max_q = orc.calls
            max_bits = bits
        if orc.calls < min_q:
            min_q = orc.calls
    return DFSResult(
        paths_checked=paths,
        max_queries=max_q,
        min_queries=min_q if paths > 0 else 0,
        complete=(len(stack) == 0),
        pending_remaining=len(stack),
        max_witness_bits=max_bits,
    )
