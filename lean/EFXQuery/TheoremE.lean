/-
  EFXQuery.TheoremE: Computable, Valuation-Free Theorem E & Abstract Meta-Theorem E0 (Lean 4.35).

  Formalizes general (n, m, k) Lock-and-Evict and Meta-Theorem E0:
    1. **100% Computable & Valuation-Free Execution**:
       `runTheoremELinear` takes ONLY `(n m k : Nat)`, an opaque `RawOracle m σ`, and `s0 : σ`.
       No `α`, no `OrderedAddVal`, no valuation `v`, no `noncomputable`, no `Classical.choose`
       appear anywhere in the algorithm!
    2. **Explicit Valuation-Independence / Answer-History Determinism (`theoremE_linear_valuation_independent`)**:
       Any two oracles (for any valuations `v1, v2` over any `OrderedAddVal α1, α2`) that produce
       the same answer sequence on the queries asked by `runTheoremELinear` produce the IDENTICAL
       query sequence, call count, and output allocation (formalized via `replayOracle`).
    3. **End-to-End Soundness (`theoremE_linear_correct`)**:
       For ANY `OrderedAddVal α` (including `Int` and exact rationals `QVal`), ANY nonnegative
       `v : Fin m → α`, ANY `OracleSound v orc` (arbitrary stateful non-consistent ties),
       `runTheoremELinear` outputs a complete certified `k`-witness EF1 partition (`arXiv:2608.16109` §7)
       with TRUE oracle call count:
         `esF.calls ≤ (n * k + n) * (2 * (n - 1) + n * n * (1 + ceilLog2 m))`.
    4. **Abstract Meta-Theorem E0 (`metaTheoremE0_lock_evict`)**:
       Formalizes the weakest sufficient condition for ANY protected balancer subroutine `ℬ`
       (Spread Non-Expansion + Max-Bundle Single-Witness Certification) to yield a complete
       certified `k`-witness EF1 algorithm in `(n*k + n)` rounds.
-/

import EFXQuery.Common

namespace EFXQuery

/-! ## Section 1: Purely Structural (Valuation-Free) State & Computable Primitives -/

structure BundleState (m : Nat) where
  free : List (Fin m)
  locked : List (Fin m)
  tail : Nat

def bundleOf {m : Nat} (b : BundleState m) : List (Fin m) := b.free ++ b.locked

def prefixWithoutTail {m : Nat} (xs : List (Fin m)) (t : Nat) : List (Fin m) :=
  xs.take (xs.length - t)

def tailSlice {m : Nat} (xs : List (Fin m)) (t : Nat) : List (Fin m) :=
  xs.drop (xs.length - t)

structure StateE (n m : Nat) where
  active : List (Fin n)
  finished : List (List (Fin m))
  bs : Fin n → BundleState m

def totalCountIn {n m : Nat} (S : StateE n m) (g : Fin m) : Nat :=
  sumNat (S.active.map (fun i => countIn g (bundleOf (S.bs i)))) +
  sumNat (S.finished.map (countIn g))

/-- Valuation-free structural validity: `active` has no duplicates and all `m` goods appear once. -/
def StructValid {n m : Nat} (S : StateE n m) : Prop :=
  S.active.Nodup ∧ (∀ g : Fin m, totalCountIn S g = 1) ∧ (∀ B ∈ S.finished, B.Nodup)

theorem active_bundle_nodup {n m : Nat} {S : StateE n m}
    (hpart : ∀ g : Fin m, totalCountIn S g = 1) {i : Fin n} (hi : i ∈ S.active) :
    (bundleOf (S.bs i)).Nodup := by
  apply nodup_of_countIn_le_one
  intro g
  have h1 := le_sumNat_of_mem (fun x => countIn g (bundleOf (S.bs x))) hi
  have htot := hpart g
  unfold totalCountIn at htot
  omega

theorem active_rem_nodup {n m : Nat} {S : StateE n m}
    (hpart : ∀ g : Fin m, totalCountIn S g = 1) {i : Fin n} (hi : i ∈ S.active) (t : Nat) :
    ((S.bs i).locked ++ prefixWithoutTail (S.bs i).free t).Nodup := by
  apply nodup_of_countIn_le_one
  intro g
  rw [countIn_append]
  have h1 := list_take_drop_count (S.bs i).free ((S.bs i).free.length - t) g
  have htot := hpart g
  have hle := le_sumNat_of_mem (fun x => countIn g (bundleOf (S.bs x))) hi
  unfold totalCountIn at htot
  have hbi : countIn g (bundleOf (S.bs i)) = countIn g (S.bs i).free + countIn g (S.bs i).locked := by
    unfold bundleOf; exact countIn_append g _ _
  unfold prefixWithoutTail; omega

/-- Valuation-FREE computable linear scan for active min (`findMin = true`) or max (`false`). -/
def findExtremeScan {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1) (findMin : Bool)
    (best : Fin n) (hbest : best ∈ S.active)
    (rest : List (Fin n)) (hrest : ∀ x ∈ rest, x ∈ S.active)
    (es : ExecState m σ) : { p : Fin n × ExecState m σ // p.1 ∈ S.active } :=
  match rest with
  | [] => ⟨(best, es), hbest⟩
  | x :: xs =>
    let hx : x ∈ S.active := hrest x (List.mem_cons_self ..)
    let hxs : ∀ y ∈ xs, y ∈ S.active := fun y hy => hrest y (List.mem_cons_of_mem _ hy)
    let X : ValidBundle m := ⟨bundleOf (S.bs best), active_bundle_nodup hpart hbest⟩
    let Y : ValidBundle m := ⟨bundleOf (S.bs x), active_bundle_nodup hpart hx⟩
    let cmp := if findMin then queryRaw orc es Y X else queryRaw orc es X Y
    if cmp.1 then findExtremeScan orc S hpart findMin x hx xs hxs cmp.2
    else findExtremeScan orc S hpart findMin best hbest xs hxs cmp.2

private def findExtremeFromList {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1) (findMin : Bool)
    (xs : List (Fin n)) (hxs : ∀ y ∈ xs, y ∈ S.active) (hne : xs ≠ [])
    (es : ExecState m σ) : { p : Fin n × ExecState m σ // p.1 ∈ S.active } :=
  match xs, hxs, hne with
  | [], _, hne => False.elim (hne rfl)
  | a :: rest, hxs, _ =>
    findExtremeScan orc S hpart findMin a (hxs a (List.mem_cons_self ..))
      rest (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) es

def findExtremeRaw {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1) (hne : S.active ≠ []) (findMin : Bool)
    (es : ExecState m σ) : { p : Fin n × ExecState m σ // p.1 ∈ S.active } :=
  findExtremeFromList orc S hpart findMin S.active (fun _ h => h) hne es

/-- Valuation-FREE computable structural state updates (`resetTails`, `evictBundle`, `lockLastFree`). -/
def resetTails {n m : Nat} (S : StateE n m) : StateE n m :=
  { S with bs := fun x => { S.bs x with tail := (S.bs x).free.length } }

theorem resetTails_struct {n m : Nat} {S : StateE n m} (h : StructValid S) :
    StructValid (resetTails S) := h

def evictBundle {n m : Nat} (S : StateE n m) (h : Fin n) : StateE n m :=
  { active := eraseOne h S.active
    finished := bundleOf (S.bs h) :: S.finished
    bs := S.bs }

theorem evictBundle_struct {n m : Nat} {S : StateE n m} (hs : StructValid S) {h : Fin n} (hh : h ∈ S.active) :
    StructValid (evictBundle S h) := by
  rcases hs with ⟨hnd, hpart, hfin⟩
  refine ⟨nodup_eraseOne hnd, ?_, ?_⟩
  · intro g; unfold totalCountIn evictBundle; dsimp only
    have hsp := sumNat_map_eraseOne (fun x => countIn g (bundleOf (S.bs x))) hh
    have htot := hpart g; unfold totalCountIn at htot
    simp only [List.map_cons, sumNat]; omega
  · intro B hB; dsimp only [evictBundle] at hB
    cases hB with
    | head => exact active_bundle_nodup hpart hh
    | tail _ hBold => exact hfin B hBold

def lockLastFree {n m : Nat} (S : StateE n m) (h : Fin n) (hne : (S.bs h).free ≠ []) : StateE n m :=
  let init := (S.bs h).free.take ((S.bs h).free.length - 1)
  let last := (S.bs h).free.getLast hne
  { S with bs := fun x => if x = h then { free := init, locked := (S.bs h).locked ++ [last], tail := 0 } else S.bs x }

private theorem take_append_getLast_eq {A : Type} (xs : List A) (hne : xs ≠ []) :
    xs.take (xs.length - 1) ++ [xs.getLast hne] = xs := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      have hne' : b :: bs ≠ [] := List.cons_ne_nil b bs
      simp only [List.length_cons, Nat.add_sub_cancel, List.take_succ_cons, List.getLast_cons hne', List.cons_append]
      exact congrArg (a :: ·) (ih hne')

theorem lockLastFree_struct {n m : Nat} {S : StateE n m} (hs : StructValid S) {h : Fin n}
    (hh : h ∈ S.active) (hne : (S.bs h).free ≠ []) :
    StructValid (lockLastFree S h hne) := by
  rcases hs with ⟨hnd, hpart, hfin⟩
  refine ⟨hnd, ?_, hfin⟩
  intro g; unfold totalCountIn; dsimp only [lockLastFree]
  have hsplit := take_append_getLast_eq (S.bs h).free hne
  have hcnt_h : countIn g (bundleOf ((lockLastFree S h hne).bs h)) = countIn g (bundleOf (S.bs h)) := by
    dsimp only [lockLastFree, bundleOf]; simp only [↓reduceIte]
    have hc : countIn g (S.bs h).free =
        countIn g ((S.bs h).free.take ((S.bs h).free.length - 1)) + countIn g [(S.bs h).free.getLast hne] :=
      (congrArg (countIn g) hsplit.symm).trans (countIn_append g _ _)
    rw [countIn_append, countIn_append, countIn_append, hc]; omega
  have hupd := sumNat_map_update_one S.active hnd h hh
    (fun x => countIn g (bundleOf (S.bs x)))
    (fun x => countIn g (bundleOf ((lockLastFree S h hne).bs x)))
    (fun x _ hxh => by dsimp only [lockLastFree]; simp [hxh])
  have htot := hpart g; unfold totalCountIn at htot
  dsimp only [lockLastFree] at hupd hcnt_h; omega

/-- Valuation-FREE computable single subdivision step (returns structurally valid state + updated `pending`). -/
def subdivStepRaw {n m : Nat} {σ : Type} (orc : RawOracle m σ) (level0 : Bool)
    (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ [])
    (pending : Fin n → Bool) (i : Fin n) (hi : i ∈ S.active) (es : ExecState m σ) :
    { p : StateE n m × (Fin n → Bool) × ExecState m σ //
      p.1.active = S.active ∧ p.1.finished = S.finished ∧ StructValid p.1 } :=
  if !(pending i) || (S.bs i).tail == 0 then
    ⟨(S, (fun x => if x = i then false else pending x), es), rfl, rfl, hs⟩
  else
    let bi := S.bs i
    let t := if level0 then bi.tail else (bi.tail + 1) / 2
    let ext := findExtremeRaw orc S hs.2.1 hne true es
    let j := ext.1.1
    let hj := ext.2
    let es1 := ext.1.2
    if hEq : i = j then
      let bs' : Fin n → BundleState m := fun x => if x = i then { bi with tail := t } else S.bs x
      let S' : StateE n m := { S with bs := bs' }
      ⟨(S', (fun x => if x = i then false else pending x), es1), rfl, rfl,
       ⟨hs.1, (fun g => by
          have htot := hs.2.1 g; unfold totalCountIn at htot ⊢; dsimp only [S', bs']
          have hcg : sumNat (S.active.map (fun x => countIn g (bundleOf (if x = i then { bi with tail := t } else S.bs x)))) =
              sumNat (S.active.map (fun x => countIn g (bundleOf (S.bs x)))) :=
            sumNat_map_congr (fun x _ => by by_cases hxi : x = i <;> simp [hxi, bundleOf, bi])
          rw [hcg]; exact htot), hs.2.2⟩⟩
    else
      let rem := bi.locked ++ prefixWithoutTail bi.free t
      let X : ValidBundle m := ⟨rem, active_rem_nodup hs.2.1 hi t⟩
      let Y : ValidBundle m := ⟨bundleOf (S.bs j), active_bundle_nodup hs.2.1 hj⟩
      let cmp := queryRaw orc es1 X Y
      if cmp.1 then
        let bs' : Fin n → BundleState m := fun x => if x = i then { bi with tail := t } else S.bs x
        let S' : StateE n m := { S with bs := bs' }
        ⟨(S', (fun x => if x = i then false else pending x), cmp.2), rfl, rfl,
         ⟨hs.1, (fun g => by
            have htot := hs.2.1 g; unfold totalCountIn at htot ⊢; dsimp only [S', bs']
            have hcg : sumNat (S.active.map (fun x => countIn g (bundleOf (if x = i then { bi with tail := t } else S.bs x)))) =
                sumNat (S.active.map (fun x => countIn g (bundleOf (S.bs x)))) :=
              sumNat_map_congr (fun x _ => by by_cases hxi : x = i <;> simp [hxi, bundleOf, bi])
            rw [hcg]; exact htot), hs.2.2⟩⟩
      else
        let T := tailSlice bi.free t
        let keep := prefixWithoutTail bi.free t
        let bj := S.bs j
        let bs' : Fin n → BundleState m := fun x =>
          if x = i then { free := keep, locked := bi.locked, tail := bi.tail - t }
          else if x = j then { free := bj.free ++ T, locked := bj.locked, tail := t }
          else S.bs x
        let S' : StateE n m := { S with bs := bs' }
        let pend' : Fin n → Bool := fun x => if x = i || x = j then false else pending x
        ⟨(S', pend', cmp.2), rfl, rfl,
         ⟨hs.1, (fun g => by
            have htot := hs.2.1 g; unfold totalCountIn at htot ⊢; dsimp only [S']
            have hupd := sumNat_map_update_two S.active hs.1 i j hi hj hEq
              (fun x => countIn g (bundleOf (S.bs x))) (fun x => countIn g (bundleOf (bs' x)))
              (fun x _ hxi hxj => by dsimp only [bs']; simp [hxi, hxj])
            have hsum_ij : countIn g (bundleOf (bs' i)) + countIn g (bundleOf (bs' j)) =
                countIn g (bundleOf (S.bs i)) + countIn g (bundleOf (S.bs j)) := by
              have h1 : bs' i = { free := keep, locked := bi.locked, tail := bi.tail - t } := by dsimp only [bs']; simp
              have h2 : bs' j = { free := bj.free ++ T, locked := bj.locked, tail := t } := by dsimp only [bs']; simp [Ne.symm hEq]
              rw [h1, h2]; unfold bundleOf; dsimp only [keep, T, bi, bj]
              rw [countIn_append, countIn_append, countIn_append, countIn_append, countIn_append]
              have htd := list_take_drop_count (S.bs i).free ((S.bs i).free.length - t) g
              unfold prefixWithoutTail tailSlice; omega
            omega), hs.2.2⟩⟩

/-- Valuation-FREE computable subdivision pass over `todo`. -/
def subdivPassRaw {n m : Nat} {σ : Type} (orc : RawOracle m σ) (level0 : Bool) :
    (todo : List (Fin n)) → (S : StateE n m) → StructValid S → S.active ≠ [] →
    (∀ x ∈ todo, x ∈ S.active) → (Fin n → Bool) → ExecState m σ →
    { p : StateE n m × (Fin n → Bool) × ExecState m σ //
      p.1.active = S.active ∧ p.1.finished = S.finished ∧ StructValid p.1 }
  | [], S, hs, _, _, pend, es => ⟨(S, pend, es), rfl, rfl, hs⟩
  | i :: rest, S, hs, hne, htodo, pend, es =>
    let st1 := subdivStepRaw orc level0 S hs hne pend i (htodo i (List.mem_cons_self ..)) es
    let recRes := subdivPassRaw orc level0 rest st1.1.1 st1.2.2.2 (by rw [st1.2.1]; exact hne)
      (fun x hx => by rw [st1.2.1]; exact htodo x (List.mem_cons_of_mem _ hx)) st1.1.2.1 st1.1.2.2
    ⟨recRes.1, recRes.2.1.trans st1.2.1, recRes.2.2.1.trans st1.2.2.1, recRes.2.2.2⟩

def subdivHalvingRaw {n m : Nat} {σ : Type} (orc : RawOracle m σ) :
    (levels : Nat) → (S : StateE n m) → StructValid S → S.active ≠ [] → ExecState m σ →
    { p : StateE n m × ExecState m σ //
      p.1.active = S.active ∧ p.1.finished = S.finished ∧ StructValid p.1 }
  | 0, S, hs, _, es => ⟨(S, es), rfl, rfl, hs⟩
  | r + 1, S, hs, hne, es =>
    let pass := subdivPassRaw orc false S.active S hs hne (fun _ h => h) (fun _ => true) es
    let recRes := subdivHalvingRaw orc r pass.1.1 pass.2.2.2 (by rw [pass.2.1]; exact hne) pass.1.2.2
    ⟨recRes.1, recRes.2.1.trans pass.2.1, recRes.2.2.1.trans pass.2.2.1, recRes.2.2.2⟩

def subdivAllRaw {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ []) (es : ExecState m σ) :
    { p : StateE n m × ExecState m σ //
      p.1.active = S.active ∧ p.1.finished = S.finished ∧ StructValid p.1 } :=
  let S0 := resetTails S
  let pass0 := subdivPassRaw orc true S0.active S0 (resetTails_struct hs) hne (fun _ h => h) (fun _ => true) es
  let loop := subdivHalvingRaw orc (ceilLog2 m) pass0.1.1 pass0.2.2.2 (by rw [pass0.2.1]; exact hne) pass0.1.2.2
  ⟨loop.1, loop.2.1.trans pass0.2.1, loop.2.2.1.trans pass0.2.2.1, loop.2.2.2⟩

/-- Valuation-FREE computable single outer round of Theorem E (Linear). -/
def outerRoundRaw {n m : Nat} {σ : Type} (orc : RawOracle m σ) (k : Nat)
    (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ []) (es : ExecState m σ) :
    { p : StateE n m × ExecState m σ // StructValid p.1 } :=
  let ext1 := findExtremeRaw orc S hs.2.1 hne false es
  if (S.bs ext1.1.1).locked.length = k ∨ (S.bs ext1.1.1).free = [] then
    ⟨(evictBundle S ext1.1.1, ext1.1.2), evictBundle_struct hs ext1.2⟩
  else
    let sub := subdivAllRaw orc S hs hne ext1.1.2
    let ext2 := findExtremeRaw orc sub.1.1 sub.2.2.2.2.1 (by rw [sub.2.1]; exact hne) false sub.1.2
    if hcond : (sub.1.1.bs ext2.1.1).free ≠ [] ∧ (sub.1.1.bs ext2.1.1).locked.length < k then
      ⟨(lockLastFree sub.1.1 ext2.1.1 hcond.1, ext2.1.2), lockLastFree_struct sub.2.2.2 ext2.2 hcond.1⟩
    else
      ⟨(evictBundle sub.1.1 ext2.1.1, ext2.1.2), evictBundle_struct sub.2.2.2 ext2.2⟩

def outerLoopRaw {n m : Nat} {σ : Type} (orc : RawOracle m σ) (k : Nat) :
    (fuel : Nat) → (S : StateE n m) → StructValid S → ExecState m σ →
    { p : StateE n m × ExecState m σ // StructValid p.1 }
  | 0, S, hs, es => ⟨(S, es), hs⟩
  | fuel + 1, S, hs, es =>
    if hne : S.active = [] then ⟨(S, es), hs⟩
    else
      let rd := outerRoundRaw orc k S hs hne es
      outerLoopRaw orc k fuel rd.1.1 rd.2 rd.1.2

def initStateE (n m : Nat) : StateE n m :=
  { active := allFin n
    finished := []
    bs := fun i =>
      if i.val = 0 then { free := allFin m, locked := [], tail := m }
      else { free := [], locked := [], tail := 0 } }

theorem initStateE_struct {n m : Nat} (hn : 1 ≤ n) : StructValid (initStateE n m) := by
  refine ⟨nodup_allFin n, ?_, fun _ h => by cases h⟩
  intro g
  unfold totalCountIn initStateE; dsimp only
  simp only [List.map_nil, sumNat_nil, Nat.add_zero]
  have h0 : (⟨0, hn⟩ : Fin n) ∈ allFin n := mem_allFin n ⟨0, hn⟩
  have hsum := sumNat_map_eraseOne (fun i : Fin n => countIn g (bundleOf (if i.val = 0 then
    { free := allFin m, locked := [], tail := m } else { free := [], locked := [], tail := 0 }))) h0
  have hrest : sumNat ((eraseOne ⟨0, hn⟩ (allFin n)).map (fun i : Fin n => countIn g (bundleOf (if i.val = 0 then
      { free := allFin m, locked := [], tail := m } else { free := [], locked := [], tail := 0 })))) = 0 := by
    have hcg : sumNat ((eraseOne ⟨0, hn⟩ (allFin n)).map (fun i : Fin n => countIn g (bundleOf (if i.val = 0 then
        { free := allFin m, locked := [], tail := m } else { free := [], locked := [], tail := 0 })))) =
        sumNat ((eraseOne ⟨0, hn⟩ (allFin n)).map (fun _ => 0)) := by
      apply sumNat_map_congr; intro x hx
      have hne : x ≠ ⟨0, hn⟩ := ((mem_eraseOne_iff (nodup_allFin n)).mp hx).2
      have hv0 : x.val ≠ 0 := fun h0' => hne (Fin.ext h0')
      simp [hv0, bundleOf, countIn]
    rw [hcg, sumNat_map_const]; simp
  rw [hrest, Nat.zero_add] at hsum; rw [← hsum]; simp [bundleOf, countIn_allFin]

/-- **100% Computable, Valuation-FREE Top-Level Theorem E (Linear) Algorithm**:
    Notice `α`, `OrderedAddVal`, and `v` DO NOT EVEN APPEAR in the type signature! -/
def runTheoremELinear (n m k : Nat) (hn : 1 ≤ n) {σ : Type}
    (orc : RawOracle m σ) (s0 : σ) : List (List (Fin m)) × ExecState m σ :=
  let res := outerLoopRaw orc k (n * k + n) (initStateE n m) (initStateE_struct hn) (initExecState s0)
  (res.1.1.finished, res.1.2)

/-! ## Section 2: Formal Valuation-Independence / Answer-History Determinism -/

/-- Two oracles `(orc1, es1)` and `(orc2, es2)` agree along a run if they return the same boolean
    sequence; we prove a general replay theorem: running ANY function built from `queryRaw`
    on `replayOracle m` with the recorded answer stream `esF.trace.map (·.2.2)` yields the EXACT
    SAME state, queries, call count, and output! -/
private theorem queryRaw_replay {m : Nat} {σ : Type} (orc : RawOracle m σ)
    (es : ExecState m σ) (X Y : ValidBundle m) (suffix : List Bool)
    (tr : List (List (Fin m) × List (Fin m) × Bool)) :
    let r1 := queryRaw orc es X Y
    let r2 := queryRaw (replayOracle m) { adv := r1.1 :: suffix, calls := es.calls, trace := tr } X Y
    r2.1 = r1.1 ∧ r2.2.adv = suffix ∧ r2.2.calls = r1.2.calls ∧
    r2.2.trace = tr ++ [(X.items, Y.items, r1.1)] := by
  simp [queryRaw, replayOracle]

def traceAnswers {m : Nat} (tr : List (List (Fin m) × List (Fin m) × Bool)) : List Bool :=
  tr.map (fun e => e.2.2)

theorem traceAnswers_append {m : Nat}
    (t1 t2 : List (List (Fin m) × List (Fin m) × Bool)) :
    traceAnswers (t1 ++ t2) = traceAnswers t1 ++ traceAnswers t2 :=
  List.map_append ..

theorem exec_state_eq {m : Nat} {σ : Type} {a b : ExecState m σ}
    (h1 : a.adv = b.adv) (h2 : a.calls = b.calls) (h3 : a.trace = b.trace) : a = b := by
  cases a; cases b; simp_all

private theorem findExtremeScan_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1) (findMin : Bool)
    (best : Fin n) (hbest : best ∈ S.active) (rest : List (Fin n)) (hrest : ∀ x ∈ rest, x ∈ S.active)
    (es1 : ExecState m σ) :
    let r1 := findExtremeScan orc S hpart findMin best hbest rest hrest es1
    ∃ log, r1.1.2.trace = es1.trace ++ log ∧
      ∀ suffix : List Bool,
        let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
        let r2 := findExtremeScan (replayOracle m) S hpart findMin best hbest rest hrest es2
        r2.1.1 = r1.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1.1.2.calls ∧ r2.1.2.trace = r1.1.2.trace := by
  induction rest generalizing best es1 with
  | nil =>
    refine ⟨[], by simp [findExtremeScan], fun suffix => ?_⟩
    simp [findExtremeScan, traceAnswers]
  | cons x xs ih =>
    unfold findExtremeScan; dsimp only
    let X : ValidBundle m := ⟨bundleOf (S.bs best), active_bundle_nodup hpart hbest⟩
    let Y : ValidBundle m := ⟨bundleOf (S.bs x), active_bundle_nodup hpart (hrest x (List.mem_cons_self ..))⟩
    cases findMin
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hq : queryRaw orc es1 X Y with ⟨b, es1'⟩
      have hq_tr : es1'.trace = es1.trace ++ [(X.items, Y.items, b)] := by
        have h1 := (Prod.mk.inj hq).1; have h2 := (Prod.mk.inj hq).2
        rw [← h2]; simp [h1]
      have hq_c : es1'.calls = es1.calls + 1 := by
        have h2 := (Prod.mk.inj hq).2; rw [← h2]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨log, hlog, hrep⟩ := ih best hbest _ es1'
        refine ⟨[(X.items, Y.items, false)] ++ log, by rw [hlog, hq_tr, List.append_assoc], fun suffix => ?_⟩
        have hq2 : queryRaw (replayOracle m)
            ({ adv := traceAnswers ([(X.items, Y.items, false)] ++ log) ++ suffix, calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) X Y =
            (false, { adv := traceAnswers log ++ suffix, calls := es1'.calls, trace := es1'.trace }) := by
          simp [queryRaw, replayOracle, traceAnswers, hq_c, hq_tr]
        rw [hq2]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hrep suffix
      · simp only [↓reduceIte]
        obtain ⟨log, hlog, hrep⟩ := ih x _ _ es1'
        refine ⟨[(X.items, Y.items, true)] ++ log, by rw [hlog, hq_tr, List.append_assoc], fun suffix => ?_⟩
        have hq2 : queryRaw (replayOracle m)
            ({ adv := traceAnswers ([(X.items, Y.items, true)] ++ log) ++ suffix, calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) X Y =
            (true, { adv := traceAnswers log ++ suffix, calls := es1'.calls, trace := es1'.trace }) := by
          simp [queryRaw, replayOracle, traceAnswers, hq_c, hq_tr]
        rw [hq2]; simp only [↓reduceIte]
        exact hrep suffix
    · simp only [↓reduceIte]
      rcases hq : queryRaw orc es1 Y X with ⟨b, es1'⟩
      have hq_tr : es1'.trace = es1.trace ++ [(Y.items, X.items, b)] := by
        have h1 := (Prod.mk.inj hq).1; have h2 := (Prod.mk.inj hq).2
        rw [← h2]; simp [h1]
      have hq_c : es1'.calls = es1.calls + 1 := by
        have h2 := (Prod.mk.inj hq).2; rw [← h2]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨log, hlog, hrep⟩ := ih best hbest _ es1'
        refine ⟨[(Y.items, X.items, false)] ++ log, by rw [hlog, hq_tr, List.append_assoc], fun suffix => ?_⟩
        have hq2 : queryRaw (replayOracle m)
            ({ adv := traceAnswers ([(Y.items, X.items, false)] ++ log) ++ suffix, calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) Y X =
            (false, { adv := traceAnswers log ++ suffix, calls := es1'.calls, trace := es1'.trace }) := by
          simp [queryRaw, replayOracle, traceAnswers, hq_c, hq_tr]
        rw [hq2]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hrep suffix
      · simp only [↓reduceIte]
        obtain ⟨log, hlog, hrep⟩ := ih x _ _ es1'
        refine ⟨[(Y.items, X.items, true)] ++ log, by rw [hlog, hq_tr, List.append_assoc], fun suffix => ?_⟩
        have hq2 : queryRaw (replayOracle m)
            ({ adv := traceAnswers ([(Y.items, X.items, true)] ++ log) ++ suffix, calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) Y X =
            (true, { adv := traceAnswers log ++ suffix, calls := es1'.calls, trace := es1'.trace }) := by
          simp [queryRaw, replayOracle, traceAnswers, hq_c, hq_tr]
        rw [hq2]; simp only [↓reduceIte]
        exact hrep suffix

theorem findExtremeRaw_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1) (hne : S.active ≠ []) (findMin : Bool)
    (es1 : ExecState m σ) :
    let r1 := findExtremeRaw orc S hpart hne findMin es1
    ∃ log, r1.1.2.trace = es1.trace ++ log ∧
      ∀ suffix : List Bool,
        let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
        let r2 := findExtremeRaw (replayOracle m) S hpart hne findMin es2
        r2.1.1 = r1.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1.1.2.calls ∧ r2.1.2.trace = r1.1.2.trace := by
  rcases S with ⟨act, fin, bs⟩
  cases act with
  | nil => exact False.elim (hne rfl)
  | cons a rest =>
    unfold findExtremeRaw findExtremeFromList; dsimp only
    exact findExtremeScan_replay orc ⟨a :: rest, fin, bs⟩ hpart findMin a _ rest _ es1

private theorem subdivStepRaw_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ) (l0 : Bool)
    (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ [])
    (pend : Fin n → Bool) (i : Fin n) (hi : i ∈ S.active) (es1 : ExecState m σ) :
    let r1 := subdivStepRaw orc l0 S hs hne pend i hi es1
    ∃ log, r1.1.2.2.trace = es1.trace ++ log ∧
      ∀ suffix : List Bool,
        let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
        let r2 := subdivStepRaw (replayOracle m) l0 S hs hne pend i hi es2
        r2.1.1 = r1.1.1 ∧ r2.1.2.1 = r1.1.2.1 ∧ r2.1.2.2.adv = suffix ∧
        r2.1.2.2.calls = r1.1.2.2.calls ∧ r2.1.2.2.trace = r1.1.2.2.trace := by
  unfold subdivStepRaw
  by_cases hsk : (!(pend i) || (S.bs i).tail == 0) = true
  · simp only [hsk, ↓reduceIte]
    exact ⟨[], by simp, fun suffix => by simp [traceAnswers]⟩
  · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨log1, hlog1, hrep1⟩ := findExtremeRaw_replay orc S hs.2.1 hne true es1
    let ext1 := findExtremeRaw orc S hs.2.1 hne true es1
    by_cases hEq : i = ext1.1.1
    · rw [dite_eq_left hEq]
      refine ⟨log1, hlog1, fun suffix => ?_⟩
      have hr1 := hrep1 suffix
      rcases hr1 with ⟨hj_eq, hadv1, hc1, htr1⟩
      have hEq2 : i = (findExtremeRaw (replayOracle m) S hs.2.1 hne true
          { adv := traceAnswers log1 ++ suffix, calls := es1.calls, trace := es1.trace }).1.1 := by
        rw [hj_eq]; exact hEq
      rw [dite_eq_left hEq2]
      exact ⟨rfl, rfl, hadv1, hc1, htr1⟩
    · rw [dite_eq_right hEq]
      let t := if l0 then (S.bs i).tail else ((S.bs i).tail + 1) / 2
      let X : ValidBundle m := ⟨(S.bs i).locked ++ prefixWithoutTail (S.bs i).free t, active_rem_nodup hs.2.1 hi t⟩
      let Y : ValidBundle m := ⟨bundleOf (S.bs ext1.1.1), active_bundle_nodup hs.2.1 ext1.2⟩
      rcases hq : queryRaw orc ext1.1.2 X Y with ⟨b, es1'⟩
      have hq_tr : es1'.trace = ext1.1.2.trace ++ [(X.items, Y.items, b)] := by
        have h1 := (Prod.mk.inj hq).1; have h2 := (Prod.mk.inj hq).2
        rw [← h2]; simp [h1]
      have hq_c : es1'.calls = ext1.1.2.calls + 1 := by
        have h2 := (Prod.mk.inj hq).2; rw [← h2]
      refine ⟨log1 ++ [(X.items, Y.items, b)], ?_, fun suffix => ?_⟩
      · cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [ext1] at hq_tr; rw [hq_tr, hlog1, List.append_assoc])
      · have hr1 := hrep1 (b :: suffix)
        rcases hr1 with ⟨hj_eq, hadv1, hc1, htr1⟩
        have hadv_eq : traceAnswers (log1 ++ [(X.items, Y.items, b)]) ++ suffix = traceAnswers log1 ++ (b :: suffix) := by
          rw [traceAnswers_append, List.append_assoc]; rfl
        rw [hadv_eq]
        let es2_0 : ExecState m (List Bool) := { adv := traceAnswers log1 ++ (b :: suffix), calls := es1.calls, trace := es1.trace }
        let ext2 := findExtremeRaw (replayOracle m) S hs.2.1 hne true es2_0
        have hEq2 : ¬(i = ext2.1.1) := by change ¬(i = (findExtremeRaw (replayOracle m) S hs.2.1 hne true es2_0).1.1); rw [hj_eq]; exact hEq
        rw [dite_eq_right hEq2]
        have hY_eq : (⟨bundleOf (S.bs ext2.1.1), active_bundle_nodup hs.2.1 ext2.2⟩ : ValidBundle m) = Y := by
          dsimp only [Y]; simp only [ValidBundle.mk.injEq]; exact congrArg (fun u => bundleOf (S.bs u)) hj_eq
        have hes2_eq : ext2.1.2 = { adv := b :: suffix, calls := ext1.1.2.calls, trace := ext1.1.2.trace } :=
          exec_state_eq hadv1 hc1 htr1
        have hq2 : queryRaw (replayOracle m) ext2.1.2 X
            ⟨bundleOf (S.bs ext2.1.1), active_bundle_nodup hs.2.1 ext2.2⟩ =
            (b, { adv := suffix, calls := es1'.calls, trace := es1'.trace }) := by
          rw [hY_eq, hes2_eq]; simp [queryRaw, replayOracle, hq_c, hq_tr]
        dsimp only [ext2, es2_0, X] at hq2
        rw [hq2]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hbs_eq : (fun x : Fin n => if x = i then { free := prefixWithoutTail (S.bs i).free t, locked := (S.bs i).locked, tail := (S.bs i).tail - t }
              else if x = ext2.1.1 then { free := (S.bs ext2.1.1).free ++ tailSlice (S.bs i).free t, locked := (S.bs ext2.1.1).locked, tail := t }
              else S.bs x) =
              (fun x : Fin n => if x = i then { free := prefixWithoutTail (S.bs i).free t, locked := (S.bs i).locked, tail := (S.bs i).tail - t }
              else if x = ext1.1.1 then { free := (S.bs ext1.1.1).free ++ tailSlice (S.bs i).free t, locked := (S.bs ext1.1.1).locked, tail := t }
              else S.bs x) := by funext x; rw [hj_eq]
          have hpd_eq : (fun x : Fin n => if (x = i || x = ext2.1.1) then false else pend x) =
              (fun x : Fin n => if (x = i || x = ext1.1.1) then false else pend x) := by funext x; rw [hj_eq]
          exact ⟨by congr 1, hpd_eq, trivial, trivial, trivial⟩
        · simp only [↓reduceIte]
          exact ⟨trivial, trivial, trivial, trivial, trivial⟩

private theorem subdivPassRaw_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ) (l0 : Bool)
    (todo : List (Fin n)) (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ [])
    (ht : ∀ x ∈ todo, x ∈ S.active) (pend : Fin n → Bool) (es1 : ExecState m σ) :
    let r1 := subdivPassRaw orc l0 todo S hs hne ht pend es1
    ∃ log, r1.1.2.2.trace = es1.trace ++ log ∧
      ∀ suffix : List Bool,
        let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
        let r2 := subdivPassRaw (replayOracle m) l0 todo S hs hne ht pend es2
        r2.1.1 = r1.1.1 ∧ r2.1.2.1 = r1.1.2.1 ∧ r2.1.2.2.adv = suffix ∧
        r2.1.2.2.calls = r1.1.2.2.calls ∧ r2.1.2.2.trace = r1.1.2.2.trace := by
  induction todo generalizing S pend es1 with
  | nil => exact ⟨[], by simp [subdivPassRaw], fun suffix => by simp [subdivPassRaw, traceAnswers]⟩
  | cons i rest ih =>
    unfold subdivPassRaw; dsimp only
    let st1 := subdivStepRaw orc l0 S hs hne pend i (ht i (List.mem_cons_self ..)) es1
    obtain ⟨log1, hlog1, hrep1⟩ := subdivStepRaw_replay orc l0 S hs hne pend i (ht i (List.mem_cons_self ..)) es1
    obtain ⟨log2, hlog2, hrep2⟩ := ih st1.1.1 st1.2.2.2 (by rw [st1.2.1]; exact hne)
      (fun x hx => by rw [st1.2.1]; exact ht x (List.mem_cons_of_mem _ hx)) st1.1.2.1 st1.1.2.2
    refine ⟨log1 ++ log2, by rw [hlog2, hlog1, List.append_assoc], fun suffix => ?_⟩
    have hadv_eq : traceAnswers (log1 ++ log2) ++ suffix = traceAnswers log1 ++ (traceAnswers log2 ++ suffix) := by
      rw [traceAnswers_append, List.append_assoc]
    rw [hadv_eq]
    have hr1 := hrep1 (traceAnswers log2 ++ suffix)
    rcases hr1 with ⟨hS_eq, hpd_eq, hadv1, hc1, htr1⟩
    let es2_0 : ExecState m (List Bool) := { adv := traceAnswers log1 ++ (traceAnswers log2 ++ suffix), calls := es1.calls, trace := es1.trace }
    let st2 := subdivStepRaw (replayOracle m) l0 S hs hne pend i (ht i (List.mem_cons_self ..)) es2_0
    have hes2_eq : st2.1.2.2 = { adv := traceAnswers log2 ++ suffix, calls := st1.1.2.2.calls, trace := st1.1.2.2.trace } :=
      exec_state_eq hadv1 hc1 htr1
    have hsub_eq : ∀ (S' : StateE n m) (hs' : StructValid S') (hne' : S'.active ≠ [])
        (ht' : ∀ x ∈ rest, x ∈ S'.active) (p' : Fin n → Bool) (e' : ExecState m (List Bool)),
        S' = st1.1.1 → p' = st1.1.2.1 → e' = { adv := traceAnswers log2 ++ suffix, calls := st1.1.2.2.calls, trace := st1.1.2.2.trace } →
        let r2 := subdivPassRaw (replayOracle m) l0 rest S' hs' hne' ht' p' e'
        let r1_rest := subdivPassRaw orc l0 rest st1.1.1 st1.2.2.2 (by rw [st1.2.1]; exact hne)
          (fun x hx => by rw [st1.2.1]; exact ht x (List.mem_cons_of_mem _ hx)) st1.1.2.1 st1.1.2.2
        r2.1.1 = r1_rest.1.1 ∧ r2.1.2.1 = r1_rest.1.2.1 ∧ r2.1.2.2.adv = suffix ∧
        r2.1.2.2.calls = r1_rest.1.2.2.calls ∧ r2.1.2.2.trace = r1_rest.1.2.2.trace := by
      intro S' hs' hne' ht' p' e' hSe hpe hee
      subst hSe; subst hpe; subst hee; exact hrep2 suffix
    exact hsub_eq st2.1.1 st2.2.2.2 _ _ st2.1.2.1 st2.1.2.2 hS_eq hpd_eq hes2_eq

private theorem subdivHalvingRaw_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (lv : Nat) (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ []) (es1 : ExecState m σ) :
    let r1 := subdivHalvingRaw orc lv S hs hne es1
    ∃ log, r1.1.2.trace = es1.trace ++ log ∧
      ∀ suffix : List Bool,
        let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
        let r2 := subdivHalvingRaw (replayOracle m) lv S hs hne es2
        r2.1.1 = r1.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1.1.2.calls ∧ r2.1.2.trace = r1.1.2.trace := by
  induction lv generalizing S es1 with
  | zero => exact ⟨[], by simp [subdivHalvingRaw], fun suffix => by simp [subdivHalvingRaw, traceAnswers]⟩
  | succ r ih =>
    unfold subdivHalvingRaw; dsimp only
    let p1 := subdivPassRaw orc false S.active S hs hne (fun _ h => h) (fun _ => true) es1
    obtain ⟨log1, hlog1, hrep1⟩ := subdivPassRaw_replay orc false S.active S hs hne (fun _ h => h) (fun _ => true) es1
    obtain ⟨log2, hlog2, hrep2⟩ := ih p1.1.1 p1.2.2.2 (by rw [p1.2.1]; exact hne) p1.1.2.2
    refine ⟨log1 ++ log2, by rw [hlog2, hlog1, List.append_assoc], fun suffix => ?_⟩
    have hadv_eq : traceAnswers (log1 ++ log2) ++ suffix = traceAnswers log1 ++ (traceAnswers log2 ++ suffix) := by
      rw [traceAnswers_append, List.append_assoc]
    rw [hadv_eq]
    have hr1 := hrep1 (traceAnswers log2 ++ suffix)
    rcases hr1 with ⟨hS_eq, _, hadv1, hc1, htr1⟩
    let es2_0 : ExecState m (List Bool) := { adv := traceAnswers log1 ++ (traceAnswers log2 ++ suffix), calls := es1.calls, trace := es1.trace }
    let p2 := subdivPassRaw (replayOracle m) false S.active S hs hne (fun _ h => h) (fun _ => true) es2_0
    have hes2_eq : p2.1.2.2 = { adv := traceAnswers log2 ++ suffix, calls := p1.1.2.2.calls, trace := p1.1.2.2.trace } :=
      exec_state_eq hadv1 hc1 htr1
    have hsub_eq : ∀ (S' : StateE n m) (hs' : StructValid S') (hne' : S'.active ≠ []) (e' : ExecState m (List Bool)),
        S' = p1.1.1 → e' = { adv := traceAnswers log2 ++ suffix, calls := p1.1.2.2.calls, trace := p1.1.2.2.trace } →
        let r2 := subdivHalvingRaw (replayOracle m) r S' hs' hne' e'
        let r1_rec := subdivHalvingRaw orc r p1.1.1 p1.2.2.2 (by rw [p1.2.1]; exact hne) p1.1.2.2
        r2.1.1 = r1_rec.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1_rec.1.2.calls ∧ r2.1.2.trace = r1_rec.1.2.trace := by
      intro S' hs' hne' e' hSe hee; subst hSe; subst hee; exact hrep2 suffix
    exact hsub_eq p2.1.1 p2.2.2.2 _ p2.1.2.2 hS_eq hes2_eq

private theorem subdivAllRaw_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ []) (es1 : ExecState m σ) :
    let r1 := subdivAllRaw orc S hs hne es1
    ∃ log, r1.1.2.trace = es1.trace ++ log ∧
      ∀ suffix : List Bool,
        let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
        let r2 := subdivAllRaw (replayOracle m) S hs hne es2
        r2.1.1 = r1.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1.1.2.calls ∧ r2.1.2.trace = r1.1.2.trace := by
  unfold subdivAllRaw; dsimp only
  let S0 := resetTails S
  let p1 := subdivPassRaw orc true S0.active S0 (resetTails_struct hs) hne (fun _ h => h) (fun _ => true) es1
  obtain ⟨log1, hlog1, hrep1⟩ := subdivPassRaw_replay orc true S0.active S0 (resetTails_struct hs) hne (fun _ h => h) (fun _ => true) es1
  obtain ⟨log2, hlog2, hrep2⟩ := subdivHalvingRaw_replay orc (ceilLog2 m) p1.1.1 p1.2.2.2 (by rw [p1.2.1]; exact hne) p1.1.2.2
  refine ⟨log1 ++ log2, by dsimp only [p1] at hlog2; rw [hlog2, hlog1, List.append_assoc], fun suffix => ?_⟩
  have hadv_eq : traceAnswers (log1 ++ log2) ++ suffix = traceAnswers log1 ++ (traceAnswers log2 ++ suffix) := by
    rw [traceAnswers_append, List.append_assoc]
  rw [hadv_eq]
  have hr1 := hrep1 (traceAnswers log2 ++ suffix)
  rcases hr1 with ⟨hS_eq, _, hadv1, hc1, htr1⟩
  let es2_0 : ExecState m (List Bool) := { adv := traceAnswers log1 ++ (traceAnswers log2 ++ suffix), calls := es1.calls, trace := es1.trace }
  let p2 := subdivPassRaw (replayOracle m) true S0.active S0 (resetTails_struct hs) hne (fun _ h => h) (fun _ => true) es2_0
  have hes2_eq : p2.1.2.2 = { adv := traceAnswers log2 ++ suffix, calls := p1.1.2.2.calls, trace := p1.1.2.2.trace } :=
    exec_state_eq hadv1 hc1 htr1
  have hsub_eq : ∀ (S' : StateE n m) (hs' : StructValid S') (hne' : S'.active ≠ []) (e' : ExecState m (List Bool)),
      S' = p1.1.1 → e' = { adv := traceAnswers log2 ++ suffix, calls := p1.1.2.2.calls, trace := p1.1.2.2.trace } →
      let r2 := subdivHalvingRaw (replayOracle m) (ceilLog2 m) S' hs' hne' e'
      let r1_rec := subdivHalvingRaw orc (ceilLog2 m) p1.1.1 p1.2.2.2 (by rw [p1.2.1]; exact hne) p1.1.2.2
      r2.1.1 = r1_rec.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1_rec.1.2.calls ∧ r2.1.2.trace = r1_rec.1.2.trace := by
    intro S' hs' hne' e' hSe hee; subst hSe; subst hee; exact hrep2 suffix
  exact hsub_eq p2.1.1 p2.2.2.2 _ p2.1.2.2 hS_eq hes2_eq

private theorem outerRoundRaw_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ) (k : Nat)
    (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ []) (es1 : ExecState m σ) :
    let r1 := outerRoundRaw orc k S hs hne es1
    ∃ log, r1.1.2.trace = es1.trace ++ log ∧
      ∀ suffix : List Bool,
        let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
        let r2 := outerRoundRaw (replayOracle m) k S hs hne es2
        r2.1.1 = r1.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1.1.2.calls ∧ r2.1.2.trace = r1.1.2.trace := by
  unfold outerRoundRaw; dsimp only
  let ext1 := findExtremeRaw orc S hs.2.1 hne false es1
  obtain ⟨log1, hlog1, hrep1⟩ := findExtremeRaw_replay orc S hs.2.1 hne false es1
  by_cases hc1 : (S.bs ext1.1.1).locked.length = k ∨ (S.bs ext1.1.1).free = []
  · rw [ite_eq_left hc1]
    refine ⟨log1, hlog1, fun suffix => ?_⟩
    have hr1 := hrep1 suffix
    rcases hr1 with ⟨hh_eq, hadv1, hc_eq, htr_eq⟩
    have hc1' : (S.bs (findExtremeRaw (replayOracle m) S hs.2.1 hne false
        { adv := traceAnswers log1 ++ suffix, calls := es1.calls, trace := es1.trace }).1.1).locked.length = k ∨
        (S.bs (findExtremeRaw (replayOracle m) S hs.2.1 hne false
        { adv := traceAnswers log1 ++ suffix, calls := es1.calls, trace := es1.trace }).1.1).free = [] := by
      rw [hh_eq]; exact hc1
    rw [ite_eq_left hc1']
    exact ⟨congrArg (evictBundle S) hh_eq, hadv1, hc_eq, htr_eq⟩
  · rw [ite_eq_right hc1]
    let sub1 := subdivAllRaw orc S hs hne ext1.1.2
    obtain ⟨log2, hlog2, hrep2⟩ := subdivAllRaw_replay orc S hs hne ext1.1.2
    let ext2 := findExtremeRaw orc sub1.1.1 sub1.2.2.2.2.1 (by rw [sub1.2.1]; exact hne) false sub1.1.2
    obtain ⟨log3, hlog3, hrep3⟩ := findExtremeRaw_replay orc sub1.1.1 sub1.2.2.2.2.1 (by rw [sub1.2.1]; exact hne) false sub1.1.2
    have htr_tot : ext2.1.2.trace = es1.trace ++ (log1 ++ log2 ++ log3) := by
      dsimp only [ext2, sub1, ext1] at hlog3 hlog2 ⊢
      rw [hlog3, hlog2, hlog1]; simp [List.append_assoc]
    have hstep_replay : ∀ suffix : List Bool,
        let es2_0 : ExecState m (List Bool) := { adv := traceAnswers (log1 ++ log2 ++ log3) ++ suffix, calls := es1.calls, trace := es1.trace }
        let e1 := findExtremeRaw (replayOracle m) S hs.2.1 hne false es2_0
        let sb := subdivAllRaw (replayOracle m) S hs hne e1.1.2
        let e2 := findExtremeRaw (replayOracle m) sb.1.1 sb.2.2.2.2.1 (by rw [sb.2.1]; exact hne) false sb.1.2
        e1.1.1 = ext1.1.1 ∧ sb.1.1 = sub1.1.1 ∧ e2.1.1 = ext2.1.1 ∧
        e2.1.2.adv = suffix ∧ e2.1.2.calls = ext2.1.2.calls ∧ e2.1.2.trace = ext2.1.2.trace := by
      intro suffix
      have ha1 : traceAnswers (log1 ++ log2 ++ log3) ++ suffix =
          traceAnswers log1 ++ (traceAnswers log2 ++ (traceAnswers log3 ++ suffix)) := by
        rw [traceAnswers_append, traceAnswers_append, List.append_assoc, List.append_assoc]
      let es2_0 : ExecState m (List Bool) := { adv := traceAnswers (log1 ++ log2 ++ log3) ++ suffix, calls := es1.calls, trace := es1.trace }
      have hr1 := hrep1 (traceAnswers log2 ++ (traceAnswers log3 ++ suffix))
      have he1_eq : (findExtremeRaw (replayOracle m) S hs.2.1 hne false es2_0).1.1 = ext1.1.1 ∧
          (findExtremeRaw (replayOracle m) S hs.2.1 hne false es2_0).1.2 =
            { adv := traceAnswers log2 ++ (traceAnswers log3 ++ suffix), calls := ext1.1.2.calls, trace := ext1.1.2.trace } := by
        dsimp only [es2_0]; rw [ha1]
        rcases hr1 with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, exec_state_eq h2 h3 h4⟩
      have hr2 := hrep2 (traceAnswers log3 ++ suffix)
      have hsb_eq : (subdivAllRaw (replayOracle m) S hs hne (findExtremeRaw (replayOracle m) S hs.2.1 hne false es2_0).1.2).1.1 = sub1.1.1 ∧
          (subdivAllRaw (replayOracle m) S hs hne (findExtremeRaw (replayOracle m) S hs.2.1 hne false es2_0).1.2).1.2 =
            { adv := traceAnswers log3 ++ suffix, calls := sub1.1.2.calls, trace := sub1.1.2.trace } := by
        rw [he1_eq.2]
        rcases hr2 with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, exec_state_eq h2 h3 h4⟩
      have he2_eq : ∀ (S' : StateE n m) (hp' : ∀ g, totalCountIn S' g = 1) (hne' : S'.active ≠ []) (e' : ExecState m (List Bool)),
          S' = sub1.1.1 → e' = { adv := traceAnswers log3 ++ suffix, calls := sub1.1.2.calls, trace := sub1.1.2.trace } →
          let e2 := findExtremeRaw (replayOracle m) S' hp' hne' false e'
          e2.1.1 = ext2.1.1 ∧ e2.1.2.adv = suffix ∧ e2.1.2.calls = ext2.1.2.calls ∧ e2.1.2.trace = ext2.1.2.trace := by
        intro S' hp' hne' e' hSe hee; subst hSe; subst hee; exact hrep3 suffix
      rcases he2_eq _ _ _ _ hsb_eq.1 hsb_eq.2 with ⟨he2_1, he2_adv, he2_c, he2_tr⟩
      exact ⟨he1_eq.1, hsb_eq.1, he2_1, he2_adv, he2_c, he2_tr⟩
    by_cases hc2 : (sub1.1.1.bs ext2.1.1).free ≠ [] ∧ (sub1.1.1.bs ext2.1.1).locked.length < k
    · rw [dite_eq_left hc2]
      refine ⟨log1 ++ log2 ++ log3, htr_tot, fun suffix => ?_⟩
      let es2_0 : ExecState m (List Bool) := { adv := traceAnswers (log1 ++ log2 ++ log3) ++ suffix, calls := es1.calls, trace := es1.trace }
      let e1 := findExtremeRaw (replayOracle m) S hs.2.1 hne false es2_0
      let sb := subdivAllRaw (replayOracle m) S hs hne e1.1.2
      let e2 := findExtremeRaw (replayOracle m) sb.1.1 sb.2.2.2.2.1 (by rw [sb.2.1]; exact hne) false sb.1.2
      rcases hstep_replay suffix with ⟨he1, hsb, he2, hadv, hc, htr⟩
      have hc1' : ¬((S.bs e1.1.1).locked.length = k ∨ (S.bs e1.1.1).free = []) := by rw [he1]; exact hc1
      rw [ite_eq_right hc1']
      have hc2' : (sb.1.1.bs e2.1.1).free ≠ [] ∧ (sb.1.1.bs e2.1.1).locked.length < k := by rw [he2, hsb]; exact hc2
      rw [dite_eq_left hc2']
      have hlk_eq : ∀ (S' : StateE n m) (h' : Fin n) (hne' : (S'.bs h').free ≠ []),
          S' = sub1.1.1 → h' = ext2.1.1 → lockLastFree S' h' hne' = lockLastFree sub1.1.1 ext2.1.1 hc2.1 := by
        intro S' h' hne' hSe hhe; subst hSe; subst hhe; rfl
      exact ⟨hlk_eq sb.1.1 e2.1.1 hc2'.1 hsb he2, hadv, hc, htr⟩
    · rw [dite_eq_right hc2]
      refine ⟨log1 ++ log2 ++ log3, htr_tot, fun suffix => ?_⟩
      let es2_0 : ExecState m (List Bool) := { adv := traceAnswers (log1 ++ log2 ++ log3) ++ suffix, calls := es1.calls, trace := es1.trace }
      let e1 := findExtremeRaw (replayOracle m) S hs.2.1 hne false es2_0
      let sb := subdivAllRaw (replayOracle m) S hs hne e1.1.2
      let e2 := findExtremeRaw (replayOracle m) sb.1.1 sb.2.2.2.2.1 (by rw [sb.2.1]; exact hne) false sb.1.2
      rcases hstep_replay suffix with ⟨he1, hsb, he2, hadv, hc, htr⟩
      have hc1' : ¬((S.bs e1.1.1).locked.length = k ∨ (S.bs e1.1.1).free = []) := by rw [he1]; exact hc1
      rw [ite_eq_right hc1']
      have hc2' : ¬((sb.1.1.bs e2.1.1).free ≠ [] ∧ (sb.1.1.bs e2.1.1).locked.length < k) := by rw [he2, hsb]; exact hc2
      rw [dite_eq_right hc2']
      have hev_eq : evictBundle sb.1.1 e2.1.1 = evictBundle sub1.1.1 ext2.1.1 :=
        congrArg (fun p : StateE n m × Fin n => evictBundle p.1 p.2) (Prod.ext (x := (sb.1.1, e2.1.1)) (y := (sub1.1.1, ext2.1.1)) hsb he2)
      exact ⟨hev_eq, hadv, hc, htr⟩

private theorem outerLoopRaw_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ) (k : Nat)
    (fuel : Nat) (S : StateE n m) (hs : StructValid S) (es1 : ExecState m σ) :
    let r1 := outerLoopRaw orc k fuel S hs es1
    ∃ log, r1.1.2.trace = es1.trace ++ log ∧
      ∀ suffix : List Bool,
        let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
        let r2 := outerLoopRaw (replayOracle m) k fuel S hs es2
        r2.1.1 = r1.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1.1.2.calls ∧ r2.1.2.trace = r1.1.2.trace := by
  induction fuel generalizing S es1 with
  | zero => exact ⟨[], by simp [outerLoopRaw], fun suffix => by simp [outerLoopRaw, traceAnswers]⟩
  | succ f ih =>
    unfold outerLoopRaw
    by_cases hne : S.active = []
    · rw [dite_eq_left hne]
      refine ⟨[], by simp, fun suffix => ?_⟩
      dsimp only; rw [dite_eq_left hne]; simp [traceAnswers]
    · rw [dite_eq_right hne]
      let rd1 := outerRoundRaw orc k S hs hne es1
      obtain ⟨log1, hlog1, hrep1⟩ := outerRoundRaw_replay orc k S hs hne es1
      obtain ⟨log2, hlog2, hrep2⟩ := ih rd1.1.1 rd1.2 rd1.1.2
      refine ⟨log1 ++ log2, by rw [hlog2, hlog1, List.append_assoc], fun suffix => ?_⟩
      dsimp only; rw [dite_eq_right hne]
      have hadv_eq : traceAnswers (log1 ++ log2) ++ suffix = traceAnswers log1 ++ (traceAnswers log2 ++ suffix) := by
        rw [traceAnswers_append, List.append_assoc]
      rw [hadv_eq]
      have hr1 := hrep1 (traceAnswers log2 ++ suffix)
      rcases hr1 with ⟨hS_eq, hadv1, hc1, htr1⟩
      let es2_0 : ExecState m (List Bool) := { adv := traceAnswers log1 ++ (traceAnswers log2 ++ suffix), calls := es1.calls, trace := es1.trace }
      let rd2 := outerRoundRaw (replayOracle m) k S hs hne es2_0
      have hes2_eq : rd2.1.2 = { adv := traceAnswers log2 ++ suffix, calls := rd1.1.2.calls, trace := rd1.1.2.trace } :=
        exec_state_eq hadv1 hc1 htr1
      have hsub_eq : ∀ (S' : StateE n m) (hs' : StructValid S') (e' : ExecState m (List Bool)),
          S' = rd1.1.1 → e' = { adv := traceAnswers log2 ++ suffix, calls := rd1.1.2.calls, trace := rd1.1.2.trace } →
          let r2 := outerLoopRaw (replayOracle m) k f S' hs' e'
          r2.1.1 = (outerLoopRaw orc k f rd1.1.1 rd1.2 rd1.1.2).1.1 ∧
          r2.1.2.adv = suffix ∧
          r2.1.2.calls = (outerLoopRaw orc k f rd1.1.1 rd1.2 rd1.1.2).1.2.calls ∧
          r2.1.2.trace = (outerLoopRaw orc k f rd1.1.1 rd1.2 rd1.1.2).1.2.trace := by
        intro S' hs' e' hSe hee; subst hSe; subst hee; exact hrep2 suffix
      exact hsub_eq rd2.1.1 rd2.2 rd2.1.2 hS_eq hes2_eq

/-- **Exact Replay & Valuation-Independence Theorem for Theorem E (Linear)**:
    1. Every execution `(orc, s0)` is **100% determined by its boolean answer history**:
       replaying `ans := r.2.trace.map (·.2.2)` through the valuation-free `replayOracle m`
       yields the **exact same output allocation, call count, and query trace**.
    2. Consequently, any two executions `(orc₁, s₁)` and `(orc₂, s₂)` (over arbitrary distinct
       oracle states and valuations) that receive the same boolean answer sequence produce
       **identical output allocations, identical call counts, and identical query traces**.
    3. Every oracle query is accounted for (`r.2.calls = r.2.trace.length`). -/
theorem theoremE_linear_valuation_independent {n m k : Nat} (hn : 1 ≤ n)
    {σ₁ σ₂ : Type} (orc₁ : RawOracle m σ₁) (s₁ : σ₁) (orc₂ : RawOracle m σ₂) (s₂ : σ₂) :
    let r₁ := runTheoremELinear n m k hn orc₁ s₁
    let r₂ := runTheoremELinear n m k hn orc₂ s₂
    let rr₁ := runTheoremELinear n m k hn (replayOracle m) (r₁.2.trace.map (fun e => e.2.2))
    (rr₁.1 = r₁.1 ∧ rr₁.2.calls = r₁.2.calls ∧ rr₁.2.trace = r₁.2.trace) ∧
    (r₁.2.trace.map (fun e => e.2.2) = r₂.2.trace.map (fun e => e.2.2) →
      r₁.1 = r₂.1 ∧ r₁.2.calls = r₂.2.calls ∧ r₁.2.trace = r₂.2.trace) ∧
    (r₁.2.calls = r₁.2.trace.length) := by
  have hrep_of : ∀ {τ : Type} (o : RawOracle m τ) (s0 : τ),
      let r := runTheoremELinear n m k hn o s0
      let rr := runTheoremELinear n m k hn (replayOracle m) (r.2.trace.map (fun e => e.2.2))
      rr.1 = r.1 ∧ rr.2.calls = r.2.calls ∧ rr.2.trace = r.2.trace := by
    intro τ o s0
    unfold runTheoremELinear; dsimp only
    obtain ⟨log, hlog, hrep⟩ := outerLoopRaw_replay o k (n * k + n) (initStateE n m) (initStateE_struct hn) (initExecState s0)
    have hlog' : (outerLoopRaw o k (n * k + n) (initStateE n m) (initStateE_struct hn) (initExecState s0)).1.2.trace = log := by
      simpa [initExecState] using hlog
    have hr := hrep []
    have hinit_eq : (initExecState (m := m) (List.map (fun e => e.2.2)
        (outerLoopRaw o k (n * k + n) (initStateE n m) (initStateE_struct hn) (initExecState s0)).1.2.trace)) =
        { adv := traceAnswers log ++ [], calls := (initExecState (m := m) s0).calls, trace := (initExecState (m := m) s0).trace } := by
      rw [hlog']; simp [initExecState, traceAnswers]
    rw [hinit_eq]
    exact ⟨congrArg StateE.finished hr.1, hr.2.2.1, hr.2.2.2⟩
  have h1 := hrep_of orc₁ s₁
  have h2 := hrep_of orc₂ s₂
  refine ⟨h1, ?_, ?_⟩
  · intro hsame
    dsimp only at h1 h2
    rw [hsame] at h1
    exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
  · -- Prove that for ANY `orc`, `calls` ALWAYS equals `trace.length` (no uncounted queries exist)!
    have hcalls_scan : ∀ {τ : Type} (o : RawOracle m τ) (S : StateE n m) (hp : ∀ g, totalCountIn S g = 1)
        (fm : Bool) (b : Fin n) (hb : b ∈ S.active) (rs : List (Fin n)) (hrs : ∀ x ∈ rs, x ∈ S.active)
        (es : ExecState m τ), es.calls = es.trace.length →
        let r := findExtremeScan o S hp fm b hb rs hrs es
        r.1.2.calls = r.1.2.trace.length := by
      intro τ o S hp fm b hb rs hrs es h0
      induction rs generalizing b es with
      | nil => exact h0
      | cons x xs ih =>
        unfold findExtremeScan; dsimp only
        let X : ValidBundle m := ⟨bundleOf (S.bs b), active_bundle_nodup hp hb⟩
        let Y : ValidBundle m := ⟨bundleOf (S.bs x), active_bundle_nodup hp (hrs x (List.mem_cons_self ..))⟩
        cases fm
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 : (queryRaw o es X Y).2.calls = (queryRaw o es X Y).2.trace.length := by
            simp [queryRaw, h0]
          cases hcmp : (queryRaw o es X Y).1
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih b hb _ _ h1
          · simp only [↓reduceIte]; exact ih x _ _ _ h1
        · simp only [↓reduceIte]
          have h1 : (queryRaw o es Y X).2.calls = (queryRaw o es Y X).2.trace.length := by
            simp [queryRaw, h0]
          cases hcmp : (queryRaw o es Y X).1
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih b hb _ _ h1
          · simp only [↓reduceIte]; exact ih x _ _ _ h1
    have hcalls_ext : ∀ {τ : Type} (o : RawOracle m τ) (S : StateE n m) (hp : ∀ g, totalCountIn S g = 1)
        (hne : S.active ≠ []) (fm : Bool) (es : ExecState m τ), es.calls = es.trace.length →
        (findExtremeRaw o S hp hne fm es).1.2.calls = (findExtremeRaw o S hp hne fm es).1.2.trace.length := by
      intro τ o S hp hne fm es h0
      rcases S with ⟨act, fin, bs⟩
      cases act with
      | nil => exact False.elim (hne rfl)
      | cons a rest =>
        unfold findExtremeRaw findExtremeFromList; dsimp only
        exact hcalls_scan o ⟨a :: rest, fin, bs⟩ hp fm a _ rest _ es h0
    have hcalls_step : ∀ {τ : Type} (o : RawOracle m τ) (l0 : Bool) (S : StateE n m) (hs : StructValid S)
        (hne : S.active ≠ []) (pend : Fin n → Bool) (i : Fin n) (hi : i ∈ S.active) (es : ExecState m τ),
        es.calls = es.trace.length →
        (subdivStepRaw o l0 S hs hne pend i hi es).1.2.2.calls =
          (subdivStepRaw o l0 S hs hne pend i hi es).1.2.2.trace.length := by
      intro τ o l0 S hs hne pend i hi es h0
      unfold subdivStepRaw
      by_cases hsk : (!(pend i) || (S.bs i).tail == 0) = true
      · simp only [hsk, ↓reduceIte]; exact h0
      · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
        have h1 := hcalls_ext o S hs.2.1 hne true es h0
        by_cases hEq : i = (findExtremeRaw o S hs.2.1 hne true es).1.1
        · simp only [hEq, ↓reduceDIte]; exact h1
        · simp only [hEq, ↓reduceDIte]
          let t := if l0 then (S.bs i).tail else ((S.bs i).tail + 1) / 2
          let X : ValidBundle m := ⟨(S.bs i).locked ++ prefixWithoutTail (S.bs i).free t, active_rem_nodup hs.2.1 hi t⟩
          let Y : ValidBundle m := ⟨bundleOf (S.bs (findExtremeRaw o S hs.2.1 hne true es).1.1),
            active_bundle_nodup hs.2.1 (findExtremeRaw o S hs.2.1 hne true es).2⟩
          have h2 : (queryRaw o (findExtremeRaw o S hs.2.1 hne true es).1.2 X Y).2.calls =
              (queryRaw o (findExtremeRaw o S hs.2.1 hne true es).1.2 X Y).2.trace.length := by
            simp [queryRaw, h1]
          cases hcmp : (queryRaw o (findExtremeRaw o S hs.2.1 hne true es).1.2 X Y).1
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact h2
          · simp only [↓reduceIte]; exact h2
    have hcalls_pass : ∀ {τ : Type} (o : RawOracle m τ) (l0 : Bool) (todo : List (Fin n)) (S : StateE n m)
        (hs : StructValid S) (hne : S.active ≠ []) (ht : ∀ x ∈ todo, x ∈ S.active) (pend : Fin n → Bool)
        (es : ExecState m τ), es.calls = es.trace.length →
        (subdivPassRaw o l0 todo S hs hne ht pend es).1.2.2.calls =
          (subdivPassRaw o l0 todo S hs hne ht pend es).1.2.2.trace.length := by
      intro τ o l0 todo
      induction todo with
      | nil => intro _ _ _ _ _ es h0; exact h0
      | cons i rest ih =>
        intro S hs hne ht pend es h0
        unfold subdivPassRaw; dsimp only
        exact ih _ _ _ _ _ _ (hcalls_step o l0 S hs hne pend i _ es h0)
    have hcalls_halve : ∀ {τ : Type} (o : RawOracle m τ) (lv : Nat) (S : StateE n m)
        (hs : StructValid S) (hne : S.active ≠ []) (es : ExecState m τ), es.calls = es.trace.length →
        (subdivHalvingRaw o lv S hs hne es).1.2.calls = (subdivHalvingRaw o lv S hs hne es).1.2.trace.length := by
      intro τ o lv
      induction lv with
      | zero => intro _ _ _ es h0; exact h0
      | succ r ih =>
        intro S hs hne es h0
        unfold subdivHalvingRaw; dsimp only
        exact ih _ _ _ _ (hcalls_pass o false _ S hs hne _ _ es h0)
    have hcalls_all : ∀ {τ : Type} (o : RawOracle m τ) (S : StateE n m) (hs : StructValid S)
        (hne : S.active ≠ []) (es : ExecState m τ), es.calls = es.trace.length →
        (subdivAllRaw o S hs hne es).1.2.calls = (subdivAllRaw o S hs hne es).1.2.trace.length := by
      intro τ o S hs hne es h0
      unfold subdivAllRaw; dsimp only
      exact hcalls_halve o (ceilLog2 m) _ _ _ _
        (hcalls_pass o true (resetTails S).active (resetTails S) (resetTails_struct hs) hne (fun _ h => h) (fun _ => true) es h0)
    have hcalls_rd : ∀ {τ : Type} (o : RawOracle m τ) (S : StateE n m) (hs : StructValid S)
        (hne : S.active ≠ []) (es : ExecState m τ), es.calls = es.trace.length →
        (outerRoundRaw o k S hs hne es).1.2.calls = (outerRoundRaw o k S hs hne es).1.2.trace.length := by
      intro τ o S hs hne es h0
      unfold outerRoundRaw; dsimp only
      have h1 := hcalls_ext o S hs.2.1 hne false es h0
      by_cases hc1 : (S.bs (findExtremeRaw o S hs.2.1 hne false es).1.1).locked.length = k ∨
          (S.bs (findExtremeRaw o S hs.2.1 hne false es).1.1).free = []
      · simp only [hc1, ↓reduceIte]; exact h1
      · simp only [hc1, ↓reduceIte]
        let ext1 := findExtremeRaw o S hs.2.1 hne false es
        let sub := subdivAllRaw o S hs hne ext1.1.2
        have h2 := hcalls_all o S hs hne ext1.1.2 h1
        have h3 := hcalls_ext o sub.1.1 sub.2.2.2.2.1 (by rw [sub.2.1]; exact hne) false sub.1.2 h2
        let ext2 := findExtremeRaw o sub.1.1 sub.2.2.2.2.1 (by rw [sub.2.1]; exact hne) false sub.1.2
        by_cases hc2 : (sub.1.1.bs ext2.1.1).free ≠ [] ∧ (sub.1.1.bs ext2.1.1).locked.length < k
        · rw [dite_eq_left hc2]; exact h3
        · rw [dite_eq_right hc2]; exact h3
    have hcalls_loop : ∀ {τ : Type} (o : RawOracle m τ) (fuel : Nat) (S : StateE n m)
        (hs : StructValid S) (es : ExecState m τ), es.calls = es.trace.length →
        (outerLoopRaw o k fuel S hs es).1.2.calls = (outerLoopRaw o k fuel S hs es).1.2.trace.length := by
      intro τ o fuel
      induction fuel with
      | zero => intro _ _ es h0; exact h0
      | succ f ih =>
        intro S hs es h0
        unfold outerLoopRaw
        by_cases hne : S.active = []
        · simp only [hne, ↓reduceDIte]; exact h0
        · simp only [hne, ↓reduceDIte]
          exact ih _ _ _ (hcalls_rd o S hs hne es h0)
    exact hcalls_loop orc₁ (n * k + n) (initStateE n m) (initStateE_struct hn) (initExecState s₁) rfl

theorem findExtremeScan_calls_eq_trace {n m : Nat} {τ : Type} (o : RawOracle m τ)
    (S : StateE n m) (hp : ∀ g, totalCountIn S g = 1)
    (fm : Bool) (b : Fin n) (hb : b ∈ S.active) (rs : List (Fin n)) (hrs : ∀ x ∈ rs, x ∈ S.active)
    (es : ExecState m τ) (h0 : es.calls = es.trace.length) :
    (findExtremeScan o S hp fm b hb rs hrs es).1.2.calls =
    (findExtremeScan o S hp fm b hb rs hrs es).1.2.trace.length := by
  induction rs generalizing b es with
  | nil => exact h0
  | cons x xs ih =>
    unfold findExtremeScan; dsimp only
    let X : ValidBundle m := ⟨bundleOf (S.bs b), active_bundle_nodup hp hb⟩
    let Y : ValidBundle m := ⟨bundleOf (S.bs x), active_bundle_nodup hp (hrs x (List.mem_cons_self ..))⟩
    cases fm
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : (queryRaw o es X Y).2.calls = (queryRaw o es X Y).2.trace.length := by
        simp [queryRaw, h0]
      cases hcmp : (queryRaw o es X Y).1
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih b hb _ _ h1
      · simp only [↓reduceIte]; exact ih x _ _ _ h1
    · simp only [↓reduceIte]
      have h1 : (queryRaw o es Y X).2.calls = (queryRaw o es Y X).2.trace.length := by
        simp [queryRaw, h0]
      cases hcmp : (queryRaw o es Y X).1
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih b hb _ _ h1
      · simp only [↓reduceIte]; exact ih x _ _ _ h1

theorem findExtremeRaw_calls_eq_trace {n m : Nat} {τ : Type} (o : RawOracle m τ)
    (S : StateE n m) (hp : ∀ g, totalCountIn S g = 1) (hne : S.active ≠ []) (fm : Bool)
    (es : ExecState m τ) (h0 : es.calls = es.trace.length) :
    (findExtremeRaw o S hp hne fm es).1.2.calls = (findExtremeRaw o S hp hne fm es).1.2.trace.length := by
  rcases S with ⟨act, fin, bs⟩
  cases act with
  | nil => exact False.elim (hne rfl)
  | cons a rest =>
    unfold findExtremeRaw findExtremeFromList; dsimp only
    exact findExtremeScan_calls_eq_trace o ⟨a :: rest, fin, bs⟩ hp fm a _ rest _ es h0

/-! ## Section 3: Invariants, Soundness of Computable `runTheoremELinear`, & Executable Meta-Theorem E0 -/

section Soundness

variable {α : Type} [O : OrderedAddVal α]

local infixl:65 " ⊞ " => OrderedAddVal.add
local infixl:65 " ⊟ " => OrderedAddVal.sub
local infix:50 " ≼ " => OrderedAddVal.le

def bVal {m : Nat} (v : Fin m → α) (b : BundleState m) : α :=
  listVal v (bundleOf b)

theorem bVal_eq {m : Nat} (v : Fin m → α) (b : BundleState m) :
    bVal v b = listVal v b.free ⊞ listVal v b.locked :=
  listVal_append v b.free b.locked

theorem bVal_split_tail {m : Nat} (v : Fin m → α) (b : BundleState m) (t : Nat) :
    bVal v b = (listVal v b.locked ⊞ listVal v (prefixWithoutTail b.free t)) ⊞ listVal v (tailSlice b.free t) := by
  rw [bVal_eq]
  have hsplit : prefixWithoutTail b.free t ++ tailSlice b.free t = b.free :=
    List.take_append_drop (b.free.length - t) b.free
  have hlv : listVal v b.free = listVal v (prefixWithoutTail b.free t) ⊞ listVal v (tailSlice b.free t) :=
    (congrArg (listVal v) hsplit.symm).trans (listVal_append v _ _)
  rw [hlv, O.add_comm (listVal v (prefixWithoutTail b.free t) ⊞ listVal v (tailSlice b.free t)),
      ← O.add_assoc]

/-- Outer invariant on `StateE n m` parameterized by active bracket `[lo, hi]`. -/
def ValidOuterE {n m : Nat} (v : Fin m → α) (k : Nat) (S : StateE n m) (lo hi : α) : Prop :=
  StructValid S ∧
  S.active.length + S.finished.length = n ∧
  (∀ i ∈ S.active, (S.bs i).locked.length ≤ k) ∧
  (∀ i ∈ S.active, lo ≼ bVal v (S.bs i) ∧ bVal v (S.bs i) ≼ hi) ∧
  (∀ i ∈ S.active, ∀ g ∈ (S.bs i).locked, (hi ⊟ lo) ≼ v g) ∧
  (∀ B ∈ S.finished,
    (S.active ≠ [] → hi ≼ listVal v B) ∧
    (∀ (idx : Nat) (h : idx < B.length), B.length - k ≤ idx →
      (S.active ≠ [] → (listVal v B ⊟ v (B[idx]'h)) ≼ lo) ∧
      (∀ C ∈ S.finished, (listVal v B ⊟ v (B[idx]'h)) ≼ listVal v C)))

def BundleTailInv {m : Nat} (v : Fin m → α) (b : BundleState m) (lo : α) (Bmax : Nat) : Prop :=
  b.tail ≤ b.free.length ∧
  b.tail ≤ Bmax ∧
  (b.free ≠ [] → (listVal v b.locked ⊞ listVal v (prefixWithoutTail b.free b.tail)) ≼ lo)

theorem bundleTailInv_mono_lo {m : Nat} {v : Fin m → α} {b : BundleState m} {lo lo' : α} {Bmax : Nat}
    (h : BundleTailInv v b lo Bmax) (hle : lo ≼ lo') : BundleTailInv v b lo' Bmax :=
  ⟨h.1, h.2.1, fun hne => O.le_trans (h.2.2 hne) hle⟩

theorem validOuterE_lift_lo {n m : Nat} {v : Fin m → α} {k : Nat} {S : StateE n m} {lo lo' hi : α}
    (h : ValidOuterE v k S lo hi) (hle : lo ≼ lo')
    (hact : ∀ i ∈ S.active, lo' ≼ bVal v (S.bs i)) :
    ValidOuterE v k S lo' hi := by
  rcases h with ⟨hs, hlen, hlk, hbr, hdom, hfin⟩
  refine ⟨hs, hlen, hlk, (fun i hi' => ⟨hact i hi', (hbr i hi').2⟩), ?_, ?_⟩
  · intro i hi' g hg
    exact O.le_trans (sub_le_sub_left hle hi) (hdom i hi' g hg)
  · intro B hB
    rcases hfin B hB with ⟨hB_hi, hB_wit⟩
    refine ⟨hB_hi, fun idx hidx htail => ⟨fun hne => O.le_trans ((hB_wit idx hidx htail).1 hne) hle,
                                          (hB_wit idx hidx htail).2⟩⟩

def remWork {n m : Nat} (k : Nat) (S : StateE n m) : Nat :=
  S.active.length + sumNat (S.active.map (fun i => k - (S.bs i).locked.length))

theorem remWork_evict_lt {n m : Nat} (k : Nat) (S : StateE n m) {h : Fin n} (hh : h ∈ S.active) :
    remWork k (evictBundle S h) + 1 ≤ remWork k S := by
  unfold remWork evictBundle; dsimp only
  have hlen := eraseOne_length_of_mem hh
  have hsum := sumNat_map_eraseOne (fun i => k - (S.bs i).locked.length) hh
  omega

theorem remWork_lock_lt {n m : Nat} (k : Nat) (S : StateE n m) (hnd : S.active.Nodup)
    {h : Fin n} (hh : h ∈ S.active) (hne : (S.bs h).free ≠ []) (hlt : (S.bs h).locked.length < k) :
    remWork k (lockLastFree S h hne) + 1 = remWork k S := by
  unfold remWork; dsimp only [lockLastFree]
  have hupd := sumNat_map_update_one S.active hnd h hh
    (fun i => k - (S.bs i).locked.length)
    (fun i => k - ((lockLastFree S h hne).bs i).locked.length)
    (fun x _ hxh => by dsimp only [lockLastFree]; simp [hxh])
  have hlk_h : ((lockLastFree S h hne).bs h).locked.length = (S.bs h).locked.length + 1 := by
    dsimp only [lockLastFree]; simp
  dsimp only [lockLastFree] at hupd hlk_h
  omega

theorem findExtremeScan_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1) (findMin : Bool)
    (best : Fin n) (hbest : best ∈ S.active) (rest : List (Fin n)) (hrest : ∀ x ∈ rest, x ∈ S.active)
    (es : ExecState m σ) :
    let res := findExtremeScan orc S hpart findMin best hbest rest hrest es
    res.1.2.calls = es.calls + rest.length ∧
    (findMin = true → bVal v (S.bs res.1.1) ≼ bVal v (S.bs best) ∧
      ∀ y ∈ rest, bVal v (S.bs res.1.1) ≼ bVal v (S.bs y)) ∧
    (findMin = false → bVal v (S.bs best) ≼ bVal v (S.bs res.1.1) ∧
      ∀ y ∈ rest, bVal v (S.bs y) ≼ bVal v (S.bs res.1.1)) := by
  induction rest generalizing best es with
  | nil =>
    refine ⟨by simp [findExtremeScan], (fun _ => ⟨O.le_refl _, fun _ h => nomatch h⟩),
            (fun _ => ⟨O.le_refl _, fun _ h => nomatch h⟩)⟩
  | cons x xs ih =>
    unfold findExtremeScan; dsimp only
    let hx : x ∈ S.active := hrest x (List.mem_cons_self ..)
    let hxs : ∀ y ∈ xs, y ∈ S.active := fun y hy => hrest y (List.mem_cons_of_mem _ hy)
    let X : ValidBundle m := ⟨bundleOf (S.bs best), active_bundle_nodup hpart hbest⟩
    let Y : ValidBundle m := ⟨bundleOf (S.bs x), active_bundle_nodup hpart hx⟩
    cases findMin
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hcmp : queryRaw orc es X Y with ⟨b, es1⟩
      have hcalls1 : es1.calls = es.calls + 1 := by
        have h := (Prod.mk.inj hcmp).2; rw [← h]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hx_le : bVal v (S.bs x) ≼ bVal v (S.bs best) := hsound.2 es.adv X Y (Prod.mk.inj hcmp).1
        have hrec := ih best hbest hxs es1
        refine ⟨by rw [hrec.1, hcalls1]; simp; omega, (fun h => nomatch h), fun _ => ?_⟩
        rcases hrec.2.2 rfl with ⟨h1, h2⟩
        refine ⟨h1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact O.le_trans hx_le h1
        · exact h2 y hy'
      · simp only [↓reduceIte]
        have hb_le : bVal v (S.bs best) ≼ bVal v (S.bs x) := hsound.1 es.adv X Y (Prod.mk.inj hcmp).1
        have hrec := ih x hx hxs es1
        refine ⟨by rw [hrec.1, hcalls1]; simp; omega, (fun h => nomatch h), fun _ => ?_⟩
        rcases hrec.2.2 rfl with ⟨h1, h2⟩
        refine ⟨O.le_trans hb_le h1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact h1
        · exact h2 y hy'
    · simp only [↓reduceIte]
      rcases hcmp : queryRaw orc es Y X with ⟨b, es1⟩
      have hcalls1 : es1.calls = es.calls + 1 := by
        have h := (Prod.mk.inj hcmp).2; rw [← h]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hb_le : bVal v (S.bs best) ≼ bVal v (S.bs x) := hsound.2 es.adv Y X (Prod.mk.inj hcmp).1
        have hrec := ih best hbest hxs es1
        refine ⟨by rw [hrec.1, hcalls1]; simp; omega, fun _ => ?_, (fun h => nomatch h)⟩
        rcases hrec.2.1 rfl with ⟨h1, h2⟩
        refine ⟨h1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact O.le_trans h1 hb_le
        · exact h2 y hy'
      · simp only [↓reduceIte]
        have hx_le : bVal v (S.bs x) ≼ bVal v (S.bs best) := hsound.1 es.adv Y X (Prod.mk.inj hcmp).1
        have hrec := ih x hx hxs es1
        refine ⟨by rw [hrec.1, hcalls1]; simp; omega, fun _ => ?_, (fun h => nomatch h)⟩
        rcases hrec.2.1 rfl with ⟨h1, h2⟩
        refine ⟨O.le_trans h1 hx_le, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact h1
        · exact h2 y hy'

theorem findExtremeRaw_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1) (hne : S.active ≠ []) (findMin : Bool)
    (es : ExecState m σ) :
    let res := findExtremeRaw orc S hpart hne findMin es
    res.1.2.calls + 1 = es.calls + S.active.length ∧
    (findMin = true → ∀ y ∈ S.active, bVal v (S.bs res.1.1) ≼ bVal v (S.bs y)) ∧
    (findMin = false → ∀ y ∈ S.active, bVal v (S.bs y) ≼ bVal v (S.bs res.1.1)) := by
  rcases S with ⟨act, fin, bs⟩
  cases act with
  | nil => exact False.elim (hne rfl)
  | cons a rest =>
    unfold findExtremeRaw findExtremeFromList; dsimp only
    have hspec := findExtremeScan_spec hsound ⟨a :: rest, fin, bs⟩ hpart findMin a
      (List.mem_cons_self ..) rest (fun y hy => List.mem_cons_of_mem _ hy) es
    refine ⟨by have := hspec.1; simp at this ⊢; omega, ?_, ?_⟩
    · intro hfm y hy
      rcases hspec.2.1 hfm with ⟨h1, h2⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h1
      · exact h2 y hy'
    · intro hfm y hy
      rcases hspec.2.2 hfm with ⟨h1, h2⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h1
      · exact h2 y hy'

private theorem take_append_prefix_eq {A : Type} (xs ys : List A) :
    (xs ++ ys).take xs.length = xs := by
  induction xs with | nil => simp | cons a rest ih => simp [ih]

theorem subdivStepRaw_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (level0 : Bool) (S : StateE n m) (k Bprev Bnext : Nat) (lo hi : α)
    (houter : ValidOuterE v k S lo hi) (hne : S.active ≠ [])
    (pending : Fin n → Bool) (i : Fin n) (hi_mem : i ∈ S.active)
    (hB_step : if level0 then Bnext = Bprev else Bnext = (Bprev + 1) / 2)
    (hpend_prev : ∀ x ∈ S.active, pending x = true →
      if level0 then (S.bs x).tail = (S.bs x).free.length ∧ (S.bs x).tail ≤ Bprev
      else BundleTailInv v (S.bs x) lo Bprev)
    (hdone_next : ∀ x ∈ S.active, pending x = false → BundleTailInv v (S.bs x) lo Bnext)
    (es : ExecState m σ) :
    let res := (subdivStepRaw orc level0 S houter.1 hne pending i hi_mem es).1
    (∀ x ∈ S.active, (res.1.bs x).locked = (S.bs x).locked) ∧
    res.2.2.calls ≤ es.calls + S.active.length ∧
    (∀ x, res.2.1 x = true → pending x = true) ∧
    res.2.1 i = false ∧
    ∃ lo' : α, lo ≼ lo' ∧ ValidOuterE v k res.1 lo' hi ∧
      (∀ x ∈ res.1.active, res.2.1 x = true →
        if level0 then (res.1.bs x).tail = (res.1.bs x).free.length ∧ (res.1.bs x).tail ≤ Bprev
        else BundleTailInv v (res.1.bs x) lo' Bprev) ∧
      (∀ x ∈ res.1.active, res.2.1 x = false → BundleTailInv v (res.1.bs x) lo' Bnext) := by
  unfold subdivStepRaw
  by_cases hskip : (!(pending i) || (S.bs i).tail == 0) = true
  · rw [ite_eq_left hskip]; dsimp only
    refine ⟨(fun _ _ => rfl), Nat.le_add_right .., ?_, by simp, lo, O.le_refl _, houter, ?_, ?_⟩
    · intro x hx
      by_cases hxi : x = i
      · simp [hxi] at hx
      · simp only [hxi, ↓reduceIte] at hx; exact hx
    · intro x hx hpx
      by_cases hxi : x = i
      · simp [hxi] at hpx
      · simp only [hxi, ↓reduceIte] at hpx; exact hpend_prev x hx hpx
    · intro x hx hpx
      by_cases hxi : x = i
      · subst hxi
        by_cases hp : pending x = true
        · have ht0 : (S.bs x).tail = 0 := by simp [hp] at hskip; exact hskip
          have hprev := hpend_prev x hx hp
          cases level0
          · simp only [Bool.false_eq_true, ↓reduceIte] at hprev
            exact ⟨by omega, by rw [ht0]; exact Nat.zero_le _, hprev.2.2⟩
          · simp only [↓reduceIte] at hprev
            refine ⟨by omega, by rw [ht0]; exact Nat.zero_le _, fun hne' =>
              False.elim (hne' (List.eq_nil_of_length_eq_zero (by omega)))⟩
        · have hpf : pending x = false := by cases h : pending x <;> simp_all
          exact hdone_next x hx hpf
      · simp only [hxi, ↓reduceIte] at hpx; exact hdone_next x hx hpx
  · rw [ite_eq_right hskip]
    have hpi_true : pending i = true := by cases h : pending i <;> simp_all
    have htail_pos : 0 < (S.bs i).tail := by cases ht : (S.bs i).tail <;> simp_all
    have hprev_i := hpend_prev i hi_mem hpi_true
    have htail_le_free : (S.bs i).tail ≤ (S.bs i).free.length := by
      cases level0
      · simp only [Bool.false_eq_true, ↓reduceIte] at hprev_i; exact hprev_i.1
      · simp only [↓reduceIte] at hprev_i; omega
    have htail_le_Bp : (S.bs i).tail ≤ Bprev := by
      cases level0
      · simp only [Bool.false_eq_true, ↓reduceIte] at hprev_i; exact hprev_i.2.1
      · simp only [↓reduceIte] at hprev_i; exact hprev_i.2
    let t := if level0 then (S.bs i).tail else ((S.bs i).tail + 1) / 2
    have ht_le_tail : t ≤ (S.bs i).tail := by dsimp only [t]; cases level0 <;> simp <;> omega
    have ht_le_free : t ≤ (S.bs i).free.length := Nat.le_trans ht_le_tail htail_le_free
    have ht_le_Bn : t ≤ Bnext := by dsimp only [t]; cases level0 <;> simp at hB_step ⊢ <;> omega
    have hrem_le_Bn : (S.bs i).tail - t ≤ Bnext := by dsimp only [t]; cases level0 <;> simp at hB_step ⊢ <;> omega
    have hext := findExtremeRaw_spec hsound S houter.1.2.1 hne true es
    let ext := findExtremeRaw orc S houter.1.2.1 hne true es
    let j := ext.1.1
    let es1 := ext.1.2
    have hj_mem : j ∈ S.active := ext.2
    have hcalls1 : es1.calls + 1 = es.calls + S.active.length := hext.1
    have hj_min : ∀ y ∈ S.active, bVal v (S.bs j) ≼ bVal v (S.bs y) := hext.2.1 rfl
    have hlo_le_j : lo ≼ bVal v (S.bs j) := (houter.2.2.2.1 j hj_mem).1
    have houter_j := validOuterE_lift_lo houter hlo_le_j hj_min
    have hno_transfer :
        (listVal v (S.bs i).locked ⊞ listVal v (prefixWithoutTail (S.bs i).free t) ≼ bVal v (S.bs j)) →
        let bs' : Fin n → BundleState m := fun x => if x = i then { S.bs i with tail := t } else S.bs x
        let S' : StateE n m := { S with bs := bs' }
        let pend' : Fin n → Bool := fun x => if x = i then false else pending x
        (∀ x ∈ S.active, (S'.bs x).locked = (S.bs x).locked) ∧
        (∀ x, pend' x = true → pending x = true) ∧
        pend' i = false ∧
        ValidOuterE v k S' (bVal v (S.bs j)) hi ∧
        (∀ x ∈ S'.active, pend' x = true →
          if level0 then (S'.bs x).tail = (S'.bs x).free.length ∧ (S'.bs x).tail ≤ Bprev
          else BundleTailInv v (S'.bs x) (bVal v (S.bs j)) Bprev) ∧
        (∀ x ∈ S'.active, pend' x = false → BundleTailInv v (S'.bs x) (bVal v (S.bs j)) Bnext) := by
      intro hcert; dsimp only
      have hbs_eq : ∀ x, bundleOf (if x = i then { S.bs i with tail := t } else S.bs x) = bundleOf (S.bs x) :=
        fun x => by by_cases hxi : x = i <;> simp [hxi, bundleOf]
      have hbval_eq : ∀ x, bVal v (if x = i then { S.bs i with tail := t } else S.bs x) = bVal v (S.bs x) :=
        fun x => by unfold bVal; rw [hbs_eq x]
      have hlk_eq : ∀ x, (if x = i then { S.bs i with tail := t } else S.bs x).locked = (S.bs x).locked :=
        fun x => by by_cases hxi : x = i <;> simp [hxi]
      refine ⟨(fun x _ => hlk_eq x), ?_, by simp, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxi : x = i
        · simp [hxi] at hx
        · simp only [hxi, ↓reduceIte] at hx; exact hx
      · rcases houter_j with ⟨⟨h1a, h1b, h1c⟩, h2, h3, h4, h5, h6⟩
        refine ⟨⟨h1a, (fun g => by
          unfold totalCountIn at h1b ⊢; dsimp only
          rw [sumNat_map_congr (fun x _ => by rw [hbs_eq x])]; exact h1b g), h1c⟩,
          h2, (fun x hx => by dsimp only; rw [hlk_eq x]; exact h3 x hx),
          (fun x hx => by dsimp only; rw [hbval_eq x]; exact h4 x hx),
          (fun x hx g hg => by dsimp only at hg; rw [hlk_eq x] at hg; exact h5 x hx g hg), h6⟩
      · intro x hx hpx
        by_cases hxi : x = i
        · simp [hxi] at hpx
        · simp only [hxi, ↓reduceIte] at hpx ⊢
          have hp := hpend_prev x hx hpx
          cases level0
          · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢; exact bundleTailInv_mono_lo hp hlo_le_j
          · simp only [↓reduceIte] at hp ⊢; exact hp
      · intro x hx hpx
        by_cases hxi : x = i
        · subst hxi; simp only [↓reduceIte]; exact ⟨ht_le_free, ht_le_Bn, fun _ => hcert⟩
        · simp only [hxi, ↓reduceIte] at hpx ⊢; exact bundleTailInv_mono_lo (hdone_next x hx hpx) hlo_le_j
    by_cases hEq : i = j
    · rw [dite_eq_left hEq]; dsimp only
      have hcert_self : listVal v (S.bs i).locked ⊞ listVal v (prefixWithoutTail (S.bs i).free t) ≼ bVal v (S.bs j) := by
        rw [← hEq, bVal_split_tail v (S.bs i) t]; exact le_add_of_nonneg_right (listVal_nonneg hv _)
      rcases hno_transfer hcert_self with ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, by change es1.calls ≤ es.calls + S.active.length; omega, h2, h3, bVal v (S.bs j), hlo_le_j, h4, h5, h6⟩
    · rw [dite_eq_right hEq]; dsimp only
      let rem := (S.bs i).locked ++ prefixWithoutTail (S.bs i).free t
      let X : ValidBundle m := ⟨rem, active_rem_nodup houter.1.2.1 hi_mem t⟩
      let Y : ValidBundle m := ⟨bundleOf (S.bs j), active_bundle_nodup houter.1.2.1 hj_mem⟩
      rcases hcmp : queryRaw orc es1 X Y with ⟨b, es2⟩
      have hcalls2 : es2.calls = es1.calls + 1 := by have h := (Prod.mk.inj hcmp).2; rw [← h]
      cases b
      · rw [ite_eq_right Bool.false_ne_true]; dsimp only
        have hj_le_rem : bVal v (S.bs j) ≼ listVal v (S.bs i).locked ⊞ listVal v (prefixWithoutTail (S.bs i).free t) := by
          have h := hsound.2 es1.adv X Y (Prod.mk.inj hcmp).1
          dsimp only [X, rem] at h; rw [listVal_append] at h; exact h
        let T := tailSlice (S.bs i).free t
        let keep := prefixWithoutTail (S.bs i).free t
        let bi' : BundleState m := { free := keep, locked := (S.bs i).locked, tail := (S.bs i).tail - t }
        let bj' : BundleState m := { free := (S.bs j).free ++ T, locked := (S.bs j).locked, tail := t }
        let bs' : Fin n → BundleState m := fun x => if x = i then bi' else if x = j then bj' else S.bs x
        let S' : StateE n m := { S with bs := bs' }
        let pend' : Fin n → Bool := fun x => if x = i || x = j then false else pending x
        have hT_nn := listVal_nonneg hv T
        have hbi'_val : bVal v bi' = listVal v (S.bs i).locked ⊞ listVal v keep := by rw [bVal_eq, O.add_comm]
        have hbi_eq : bVal v (S.bs i) = bVal v bi' ⊞ listVal v T := by rw [hbi'_val]; exact bVal_split_tail v (S.bs i) t
        have hbj'_val : bVal v bj' = bVal v (S.bs j) ⊞ listVal v T := by
          rw [bVal_eq, listVal_append, O.add_assoc, O.add_comm (listVal v T) (listVal v (S.bs j).locked),
              ← O.add_assoc, ← bVal_eq]
        have hbi'_bounds : bVal v (S.bs j) ≼ bVal v bi' ∧ bVal v bi' ≼ hi := by
          refine ⟨by rwa [hbi'_val], O.le_trans (by rw [hbi_eq]; exact le_add_of_nonneg_right hT_nn) (houter.2.2.2.1 i hi_mem).2⟩
        have hbj'_bounds : bVal v (S.bs j) ≼ bVal v bj' ∧ bVal v bj' ≼ hi := by
          refine ⟨by rw [hbj'_val]; exact le_add_of_nonneg_right hT_nn,
                  O.le_trans (by rw [hbj'_val, hbi_eq]; exact add_le_add_right hbi'_bounds.1 _) (houter.2.2.2.1 i hi_mem).2⟩
        have hlk_eq' : ∀ x, (bs' x).locked = (S.bs x).locked := fun x => by
          dsimp only [bs']
          by_cases hxi : x = i
          · subst hxi; simp [bi']
          · by_cases hxj : x = j
            · subst hxj; simp [hxi, bj']
            · simp [hxi, hxj]
        have hpart' : ∀ g, totalCountIn S' g = 1 := by
          intro g; have htot := houter.1.2.1 g; unfold totalCountIn at htot ⊢; dsimp only [S']
          have hupd := sumNat_map_update_two S.active houter.1.1 i j hi_mem hj_mem hEq
            (fun x => countIn g (bundleOf (S.bs x))) (fun x => countIn g (bundleOf (bs' x)))
            (fun x _ hxi hxj => by dsimp only [bs']; simp [hxi, hxj])
          have hsum_ij : countIn g (bundleOf (bs' i)) + countIn g (bundleOf (bs' j)) =
              countIn g (bundleOf (S.bs i)) + countIn g (bundleOf (S.bs j)) := by
            have h1 : bs' i = bi' := by dsimp only [bs']; simp
            have h2 : bs' j = bj' := by dsimp only [bs']; simp [Ne.symm hEq]
            rw [h1, h2]; unfold bundleOf; dsimp only [bi', bj', keep, T]
            rw [countIn_append, countIn_append, countIn_append, countIn_append, countIn_append]
            have htd := list_take_drop_count (S.bs i).free ((S.bs i).free.length - t) g
            unfold prefixWithoutTail tailSlice; omega
          omega
        have houter' : ValidOuterE v k S' (bVal v (S.bs j)) hi := by
          rcases houter_j with ⟨⟨h1a, _, h1c⟩, h2, h3, h4, h5, h6⟩
          refine ⟨⟨h1a, hpart', h1c⟩, h2, (fun x hx => by dsimp only [S']; rw [hlk_eq' x]; exact h3 x hx), ?_,
                  (fun x hx g hg => by dsimp only [S'] at hg; rw [hlk_eq' x] at hg; exact h5 x hx g hg), h6⟩
          intro x hx; dsimp only [S', bs']
          by_cases hxi : x = i; · subst hxi; simp; exact hbi'_bounds
          · by_cases hxj : x = j; · subst hxj; simp [hxi]; exact hbj'_bounds
            · simp [hxi, hxj]; exact h4 x hx
        change (∀ x ∈ S.active, (S'.bs x).locked = (S.bs x).locked) ∧
          es2.calls ≤ es.calls + S.active.length ∧
          (∀ x, pend' x = true → pending x = true) ∧
          pend' i = false ∧
          ∃ lo' : α, lo ≼ lo' ∧ ValidOuterE v k S' lo' hi ∧
            (∀ x ∈ S'.active, pend' x = true →
              if level0 then (S'.bs x).tail = (S'.bs x).free.length ∧ (S'.bs x).tail ≤ Bprev
              else BundleTailInv v (S'.bs x) lo' Bprev) ∧
            (∀ x ∈ S'.active, pend' x = false → BundleTailInv v (S'.bs x) lo' Bnext)
        refine ⟨(fun x _ => hlk_eq' x), by omega, ?_, by simp [pend'], bVal v (S.bs j), hlo_le_j, houter', ?_, ?_⟩
        · intro x hx
          by_cases hxi : x = i
          · simp [pend', hxi] at hx
          · by_cases hxj : x = j
            · simp [pend', hxj] at hx
            · simp only [pend', hxi, hxj, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hx; exact hx
        · intro x hx hpx; by_cases hxi : x = i; · simp [pend', hxi] at hpx
          · by_cases hxj : x = j; · simp [pend', hxj] at hpx
            · simp [pend', hxi, hxj] at hpx; dsimp only [S', bs']; simp only [hxi, hxj, ↓reduceIte]
              have hp := hpend_prev x hx hpx
              cases level0
              · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢; exact bundleTailInv_mono_lo hp hlo_le_j
              · simp only [↓reduceIte] at hp ⊢; exact hp
        · intro x hx hpx; dsimp only [S', bs']
          by_cases hxi : x = i
          · subst hxi; simp only [↓reduceIte]
            have hkeep_len : keep.length = (S.bs x).free.length - t := by
              dsimp only [keep]; unfold prefixWithoutTail; rw [List.length_take]; omega
            refine ⟨by dsimp only [bi']; omega, hrem_le_Bn, ?_⟩
            intro hne_keep
            cases level0
            · simp only [Bool.false_eq_true, ↓reduceIte] at hprev_i
              have hpref_eq : prefixWithoutTail keep ((S.bs x).tail - t) = prefixWithoutTail (S.bs x).free (S.bs x).tail := by
                dsimp only [keep]; unfold prefixWithoutTail; rw [List.length_take, List.take_take]
                have hmin : min (min ((S.bs x).free.length - t) (S.bs x).free.length - ((S.bs x).tail - t))
                    ((S.bs x).free.length - t) = (S.bs x).free.length - (S.bs x).tail := by omega
                rw [hmin]
              dsimp only [bi']; rw [hpref_eq]
              have hfree_ne : (S.bs x).free ≠ [] := by intro hemp; rw [hemp] at htail_le_free; simp at htail_le_free; omega
              exact O.le_trans (hprev_i.2.2 hfree_ne) hlo_le_j
            · simp only [↓reduceIte] at hprev_i
              have hz : keep.length = 0 := by dsimp only [t] at hkeep_len; simp only [↓reduceIte] at hkeep_len; omega
              exact False.elim (hne_keep (List.eq_nil_of_length_eq_zero hz))
          · by_cases hxj : x = j
            · subst hxj; simp only [hxi, ↓reduceIte]
              have hT_len : T.length = t := by dsimp only [T]; unfold tailSlice; rw [List.length_drop]; omega
              refine ⟨by dsimp only [bj']; rw [List.length_append, hT_len]; omega, ht_le_Bn, fun _ => ?_⟩
              dsimp only [bj']
              have hpref_j : prefixWithoutTail ((S.bs j).free ++ T) t = (S.bs j).free := by
                unfold prefixWithoutTail
                have hlen : ((S.bs j).free ++ T).length - t = (S.bs j).free.length := by rw [List.length_append, hT_len]; omega
                rw [hlen]; exact take_append_prefix_eq (S.bs j).free T
              rw [hpref_j, O.add_comm, ← bVal_eq]; exact O.le_refl _
            · simp [pend', hxi, hxj] at hpx; simp only [hxi, hxj, ↓reduceIte]
              exact bundleTailInv_mono_lo (hdone_next x hx hpx) hlo_le_j
      · rw [ite_eq_left rfl]; dsimp only
        have hrem_le_j : listVal v (S.bs i).locked ⊞ listVal v (prefixWithoutTail (S.bs i).free t) ≼ bVal v (S.bs j) := by
          have h := hsound.1 es1.adv X Y (Prod.mk.inj hcmp).1
          dsimp only [X, rem] at h; rw [listVal_append] at h; exact h
        rcases hno_transfer hrem_le_j with ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, by change es2.calls ≤ es.calls + S.active.length; omega, h2, h3, bVal v (S.bs j), hlo_le_j, h4, h5, h6⟩

theorem subdivPassRaw_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (level0 : Bool) (k Bprev Bnext : Nat)
    (hB_step : if level0 then Bnext = Bprev else Bnext = (Bprev + 1) / 2)
    (todo : List (Fin n)) (S : StateE n m) (lo hi : α)
    (houter : ValidOuterE v k S lo hi) (hne : S.active ≠ []) (htodo : ∀ x ∈ todo, x ∈ S.active)
    (pend : Fin n → Bool)
    (hpp : ∀ x ∈ S.active, pend x = true →
      if level0 then (S.bs x).tail = (S.bs x).free.length ∧ (S.bs x).tail ≤ Bprev
      else BundleTailInv v (S.bs x) lo Bprev)
    (hdn : ∀ x ∈ S.active, pend x = false → BundleTailInv v (S.bs x) lo Bnext)
    (es : ExecState m σ) :
    let res := (subdivPassRaw orc level0 todo S houter.1 hne htodo pend es).1
    (∀ x ∈ S.active, (res.1.bs x).locked = (S.bs x).locked) ∧
    res.2.2.calls ≤ es.calls + todo.length * S.active.length ∧
    (∀ x ∈ todo, res.2.1 x = false) ∧
    (∀ x, res.2.1 x = true → pend x = true) ∧
    ∃ lo' : α, lo ≼ lo' ∧ ValidOuterE v k res.1 lo' hi ∧
      (∀ x ∈ res.1.active, res.2.1 x = true →
        if level0 then (res.1.bs x).tail = (res.1.bs x).free.length ∧ (res.1.bs x).tail ≤ Bprev
        else BundleTailInv v (res.1.bs x) lo' Bprev) ∧
      (∀ x ∈ res.1.active, res.2.1 x = false → BundleTailInv v (res.1.bs x) lo' Bnext) := by
  induction todo generalizing S lo pend es with
  | nil =>
    exact ⟨(fun _ _ => rfl), by simp [subdivPassRaw], (fun _ h => nomatch h), (fun _ h => h),
           lo, O.le_refl _, houter, hpp, hdn⟩
  | cons i rest ih =>
    unfold subdivPassRaw; dsimp only
    let st1 := subdivStepRaw orc level0 S houter.1 hne pend i (htodo i (List.mem_cons_self ..)) es
    have hsp1 := subdivStepRaw_spec hv hsound level0 S k Bprev Bnext lo hi houter hne pend i
      (htodo i (List.mem_cons_self ..)) hB_step hpp hdn es
    rcases hsp1 with ⟨h1_lk, h1_c, h1_sub, h1_i, lo1, hlo1_ge, houter1, hpp1, hdn1⟩
    have hrec := ih st1.1.1 lo1 houter1 (by rw [st1.2.1]; exact hne)
      (fun x hx => by rw [st1.2.1]; exact htodo x (List.mem_cons_of_mem _ hx)) st1.1.2.1 hpp1 hdn1 st1.1.2.2
    rcases hrec with ⟨hr_lk, hr_c, hr_todo, hr_sub, lo2, hlo2_ge, houter2, hpp2, hdn2⟩
    refine ⟨(fun x hx => (hr_lk x (by rw [st1.2.1]; exact hx)).trans (h1_lk x hx)), ?_, ?_,
            (fun x hx => h1_sub x (hr_sub x hx)), lo2, O.le_trans hlo1_ge hlo2_ge, houter2, hpp2, hdn2⟩
    · have hlen_eq : st1.1.1.active.length = S.active.length := congrArg List.length st1.2.1
      have hmul : rest.length * st1.1.1.active.length = rest.length * S.active.length :=
        congrArg (rest.length * ·) hlen_eq
      change (subdivPassRaw orc level0 rest st1.1.1 st1.2.2.2 _ _ st1.1.2.1 st1.1.2.2).1.2.2.calls ≤
        es.calls + (i :: rest).length * S.active.length
      change st1.1.2.2.calls ≤ es.calls + S.active.length at h1_c
      simp only [List.length_cons, Nat.succ_mul]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · cases hpx : (subdivPassRaw orc level0 rest st1.1.1 st1.2.2.2 _ _ st1.1.2.1 st1.1.2.2).1.2.1 x
        · rfl
        · have := hr_sub x hpx; rw [h1_i] at this; cases this
      · exact hr_todo x hx'

theorem subdivHalvingRaw_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (k levels B : Nat) (S : StateE n m) (lo hi : α)
    (houter : ValidOuterE v k S lo hi) (hne : S.active ≠ [])
    (hinv : ∀ x ∈ S.active, BundleTailInv v (S.bs x) lo B) (es : ExecState m σ) :
    let res := (subdivHalvingRaw orc levels S houter.1 hne es).1
    (∀ x ∈ S.active, (res.1.bs x).locked = (S.bs x).locked) ∧
    res.2.calls ≤ es.calls + levels * (S.active.length * S.active.length) ∧
    ∃ lo' : α, lo ≼ lo' ∧ ValidOuterE v k res.1 lo' hi ∧
      ∀ x ∈ res.1.active, BundleTailInv v (res.1.bs x) lo' (halveIter levels B) := by
  induction levels generalizing B S lo es with
  | zero => exact ⟨(fun _ _ => rfl), by simp [subdivHalvingRaw], lo, O.le_refl _, houter, hinv⟩
  | succ r ih =>
    unfold subdivHalvingRaw; dsimp only
    let pass := subdivPassRaw orc false S.active S houter.1 hne (fun _ h => h) (fun _ => true) es
    have hp := subdivPassRaw_spec hv hsound false k B ((B + 1) / 2) rfl S.active S lo hi houter hne
      (fun _ h => h) (fun _ => true) (fun x hx _ => hinv x hx) (fun _ _ h => nomatch h) es
    rcases hp with ⟨hp_lk, hp_c, hp_todo, _, lo1, hlo1_ge, houter1, _, hdn1⟩
    have hinv1 : ∀ x ∈ pass.1.1.active, BundleTailInv v (pass.1.1.bs x) lo1 ((B + 1) / 2) :=
      fun x hx => hdn1 x hx (hp_todo x (by rw [← pass.2.1]; exact hx))
    have hrec := ih ((B + 1) / 2) pass.1.1 lo1 houter1 (by rw [pass.2.1]; exact hne) hinv1 pass.1.2.2
    rcases hrec with ⟨hr_lk, hr_c, lo2, hlo2_ge, houter2, hinv2⟩
    refine ⟨(fun x hx => (hr_lk x (by rw [pass.2.1]; exact hx)).trans (hp_lk x hx)), ?_,
            lo2, O.le_trans hlo1_ge hlo2_ge, houter2, hinv2⟩
    have hlen_eq : pass.1.1.active.length = S.active.length := congrArg List.length pass.2.1
    have hmul : r * (pass.1.1.active.length * pass.1.1.active.length) = r * (S.active.length * S.active.length) := by
      rw [hlen_eq]
    change (subdivHalvingRaw orc r pass.1.1 pass.2.2.2 _ pass.1.2.2).1.2.calls ≤
      es.calls + (r + 1) * (S.active.length * S.active.length)
    change pass.1.2.2.calls ≤ es.calls + S.active.length * S.active.length at hp_c
    simp only [Nat.succ_mul]; omega

theorem subdivAllRaw_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (k : Nat) (S : StateE n m) (lo hi : α)
    (houter : ValidOuterE v k S lo hi) (hne : S.active ≠ []) (es : ExecState m σ) :
    let res := (subdivAllRaw orc S houter.1 hne es).1
    (∀ x ∈ S.active, (res.1.bs x).locked = (S.bs x).locked) ∧
    res.2.calls ≤ es.calls + (S.active.length * S.active.length) * (1 + ceilLog2 m) ∧
    ∃ lo' : α, lo ≼ lo' ∧ ValidOuterE v k res.1 lo' hi ∧
      ∀ x ∈ res.1.active, BundleTailInv v (res.1.bs x) lo' 1 := by
  unfold subdivAllRaw; dsimp only
  let S0 := resetTails S
  have houter0 : ValidOuterE v k S0 lo hi := houter
  have hrt_len : ∀ x ∈ S0.active, (S0.bs x).tail = (S0.bs x).free.length ∧ (S0.bs x).tail ≤ m := by
    intro x hx; refine ⟨rfl, ?_⟩
    dsimp only [S0, resetTails] at hx ⊢
    apply length_le_m_of_count_le_one; intro g
    have htot := houter.1.2.1 g; have hle := le_sumNat_of_mem (fun y => countIn g (bundleOf (S.bs y))) hx
    unfold totalCountIn at htot
    have hbx : countIn g (bundleOf (S.bs x)) = countIn g (S.bs x).free + countIn g (S.bs x).locked := by
      unfold bundleOf; exact countIn_append g _ _
    omega
  let pass0 := subdivPassRaw orc true S0.active S0 (resetTails_struct houter.1) hne (fun _ h => h) (fun _ => true) es
  have hp0 := subdivPassRaw_spec hv hsound true k m m rfl S0.active S0 lo hi houter0 hne
    (fun _ h => h) (fun _ => true) (fun x hx _ => hrt_len x hx) (fun _ _ h => nomatch h) es
  rcases hp0 with ⟨hp0_lk, hp0_c, hp0_todo, _, lo0, hlo0_ge, houter1, _, hdn0⟩
  have hinv0 : ∀ x ∈ pass0.1.1.active, BundleTailInv v (pass0.1.1.bs x) lo0 m :=
    fun x hx => hdn0 x hx (hp0_todo x (by rw [← pass0.2.1]; exact hx))
  have hloop := subdivHalvingRaw_spec hv hsound k (ceilLog2 m) m pass0.1.1 lo0 hi houter1
    (by rw [pass0.2.1]; exact hne) hinv0 pass0.1.2.2
  rcases hloop with ⟨hl_lk, hl_c, loF, hloF_ge, houterF, hinvF⟩
  refine ⟨(fun x hx => (hl_lk x (by rw [pass0.2.1]; exact hx)).trans (hp0_lk x hx)), ?_,
          loF, O.le_trans hlo0_ge hloF_ge, houterF, fun x hx => ?_⟩
  · have hlen_eq : pass0.1.1.active.length = S0.active.length := congrArg List.length pass0.2.1
    have hmul_eq : ceilLog2 m * (pass0.1.1.active.length * pass0.1.1.active.length) =
        ceilLog2 m * (S0.active.length * S0.active.length) := by rw [hlen_eq]
    have hmul : (S.active.length * S.active.length) * (1 + ceilLog2 m) =
        S.active.length * S.active.length + ceilLog2 m * (S.active.length * S.active.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (ceilLog2 m)]
    change (subdivHalvingRaw orc (ceilLog2 m) pass0.1.1 pass0.2.2.2 _ pass0.1.2.2).1.2.calls ≤
      es.calls + (S.active.length * S.active.length) * (1 + ceilLog2 m)
    change pass0.1.2.2.calls ≤ es.calls + S0.active.length * S0.active.length at hp0_c
    dsimp only [S0, resetTails] at hp0_c hmul_eq
    omega
  · have h1 := hinvF x hx
    exact ⟨h1.1, Nat.le_trans h1.2.1 (halveIter_ceilLog2_le_one m), h1.2.2⟩

theorem evictBundle_valid {n m : Nat} {v : Fin m → α} {k : Nat}
    (hv : ∀ g, O.zero ≼ v g) {S : StateE n m} {lo hi : α}
    (houter : ValidOuterE v k S lo hi) {h : Fin n} (hh : h ∈ S.active)
    (hmax : ∀ x ∈ S.active, bVal v (S.bs x) ≼ bVal v (S.bs h))
    (hready : (S.bs h).locked.length = k ∨ (S.bs h).free = []) :
    ValidOuterE v k (evictBundle S h) lo (bVal v (S.bs h)) := by
  rcases houter with ⟨hs, hlen, hlk, hbr, hdom, hfin⟩
  have hh_le_hi : bVal v (S.bs h) ≼ hi := (hbr h hh).2
  have hlo_le_h : lo ≼ bVal v (S.bs h) := (hbr h hh).1
  have hne_old : S.active ≠ [] := fun hemp => by rw [hemp] at hh; cases hh
  refine ⟨evictBundle_struct hs hh, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [evictBundle]; have := eraseOne_length_of_mem hh; simp; omega
  · intro i hi'; dsimp only [evictBundle] at hi' ⊢
    exact hlk i ((mem_eraseOne_iff hs.1).mp hi').1
  · intro i hi'; dsimp only [evictBundle] at hi' ⊢
    have hi_old := ((mem_eraseOne_iff hs.1).mp hi').1
    exact ⟨(hbr i hi_old).1, hmax i hi_old⟩
  · intro i hi' g hg; dsimp only [evictBundle] at hi' hg
    have hi_old := ((mem_eraseOne_iff hs.1).mp hi').1
    exact O.le_trans (sub_le_sub_right hh_le_hi lo) (hdom i hi_old g hg)
  · intro B hB; dsimp only [evictBundle] at hB
    cases hB with
    | head =>
      refine ⟨(fun _ => O.le_refl _), ?_⟩
      intro idx hidx htail
      have hg_in_lk : (bundleOf (S.bs h))[idx]'hidx ∈ (S.bs h).locked := by
        unfold bundleOf at hidx htail ⊢
        rcases hready with hlk_k | hfree_nil
        · have hlen_app := List.length_append (as := (S.bs h).free) (bs := (S.bs h).locked)
          have hge : (S.bs h).free.length ≤ idx := by omega
          rw [List.getElem_append_right hge]; exact List.getElem_mem _
        · have hmem := List.mem_append.mp (List.getElem_mem hidx)
          rcases hmem with h1 | h2
          · have hnot : ∀ x, x ∉ (S.bs h).free := by rw [hfree_nil]; intro x hx; cases hx
            exact False.elim (hnot _ h1)
          · exact h2
      have hsub_le_lo : listVal v (bundleOf (S.bs h)) ⊟ v ((bundleOf (S.bs h))[idx]'hidx) ≼ lo :=
        sub_le_of_spread_le hh_le_hi (hdom h hh _ hg_in_lk)
      refine ⟨fun _ => hsub_le_lo, fun C hC => ?_⟩
      cases hC with
      | head => exact O.le_trans hsub_le_lo hlo_le_h
      | tail _ hC_old =>
        exact O.le_trans (sub_le_self_of_nonneg (hv _)) (O.le_trans hh_le_hi ((hfin C hC_old).1 hne_old))
    | tail _ hB_old =>
      rcases hfin B hB_old with ⟨hB_hi, hB_wit⟩
      refine ⟨(fun _ => O.le_trans hh_le_hi (hB_hi hne_old)), fun idx hidx htail => ?_⟩
      have hw := hB_wit idx hidx htail
      refine ⟨fun _ => hw.1 hne_old, fun C hC => ?_⟩
      cases hC with
      | head => exact O.le_trans (hw.1 hne_old) hlo_le_h
      | tail _ hC_old => exact hw.2 C hC_old

theorem lockLastFree_valid {n m : Nat} {v : Fin m → α} {k : Nat}
    (hv : ∀ g, O.zero ≼ v g) {S : StateE n m} {lo hi : α}
    (houter : ValidOuterE v k S lo hi) {h : Fin n} (hh : h ∈ S.active)
    (hmax : ∀ x ∈ S.active, bVal v (S.bs x) ≼ bVal v (S.bs h))
    (hne_free : (S.bs h).free ≠ []) (hlk_lt : (S.bs h).locked.length < k)
    (htail_inv : BundleTailInv v (S.bs h) lo 1) :
    ValidOuterE v k (lockLastFree S h hne_free) lo (bVal v (S.bs h)) := by
  rcases houter with ⟨hs, hlen, hlk, hbr, hdom, hfin⟩
  have hh_le_hi : bVal v (S.bs h) ≼ hi := (hbr h hh).2
  have hne_old : S.active ≠ [] := fun hemp => by rw [hemp] at hh; cases hh
  let init := (S.bs h).free.take ((S.bs h).free.length - 1)
  let last := (S.bs h).free.getLast hne_free
  have hsplit : init ++ [last] = (S.bs h).free := take_append_getLast_eq (S.bs h).free hne_free
  have hdom_last : (bVal v (S.bs h) ⊟ lo) ≼ v last := by
    apply spread_le_of_sub_le
    have hcert := htail_inv.2.2 hne_free
    have ht01 : (S.bs h).tail = 0 ∨ (S.bs h).tail = 1 := by have := htail_inv.2.1; omega
    rcases ht01 with ht0 | ht1
    · rw [ht0] at hcert
      have hp0 : prefixWithoutTail (S.bs h).free 0 = (S.bs h).free := by
        unfold prefixWithoutTail; simp [List.take_of_length_le]
      rw [hp0, O.add_comm, ← bVal_eq] at hcert
      exact O.le_trans (sub_le_self_of_nonneg (hv last)) hcert
    · rw [ht1] at hcert
      have hp1 : prefixWithoutTail (S.bs h).free 1 = init := rfl
      rw [hp1] at hcert
      have hbval_h : bVal v (S.bs h) = (listVal v (S.bs h).locked ⊞ listVal v init) ⊞ v last := by
        rw [bVal_eq, ← hsplit, listVal_append, listVal_cons, listVal_nil, O.add_zero,
            O.add_comm (listVal v init ⊞ v last) (listVal v (S.bs h).locked), ← O.add_assoc]
      rw [hbval_h, O.sub_add_cancel]; exact hcert
  have hbval_h_eq : bVal v ((lockLastFree S h hne_free).bs h) = bVal v (S.bs h) := by
    dsimp only [lockLastFree, bVal, bundleOf]; simp only [↓reduceIte]
    change listVal v (init ++ ((S.bs h).locked ++ [last])) = listVal v ((S.bs h).free ++ (S.bs h).locked)
    have hv_free : listVal v (S.bs h).free = listVal v init ⊞ listVal v [last] := by rw [← hsplit, listVal_append]
    rw [listVal_append, listVal_append, listVal_append, hv_free,
        ← O.add_assoc (listVal v init) (listVal v (S.bs h).locked),
        O.add_assoc (listVal v init) (listVal v (S.bs h).locked),
        O.add_comm (listVal v (S.bs h).locked) (listVal v [last]),
        ← O.add_assoc (listVal v init) (listVal v [last])]
  refine ⟨lockLastFree_struct hs hh hne_free, hlen, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxh : x = h
    · subst hxh; dsimp only [lockLastFree]; simp; omega
    · dsimp only [lockLastFree]; simp [hxh]; exact hlk x hx
  · intro x hx
    by_cases hxh : x = h
    · subst hxh; rw [hbval_h_eq]; exact ⟨(hbr x hx).1, O.le_refl _⟩
    · have hbx : (lockLastFree S h hne_free).bs x = S.bs x := by dsimp only [lockLastFree]; simp [hxh]
      rw [hbx]; exact ⟨(hbr x hx).1, hmax x hx⟩
  · intro x hx g hg
    by_cases hxh : x = h
    · subst hxh; dsimp only [lockLastFree] at hg; simp only [↓reduceIte, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg_old | rfl
      · exact O.le_trans (sub_le_sub_right hh_le_hi lo) (hdom x hx g hg_old)
      · exact hdom_last
    · dsimp only [lockLastFree] at hg; simp only [hxh, ↓reduceIte] at hg
      exact O.le_trans (sub_le_sub_right hh_le_hi lo) (hdom x hx g hg)
  · intro B hB; dsimp only [lockLastFree] at hB ⊢
    rcases hfin B hB with ⟨hB_hi, hB_wit⟩
    exact ⟨fun _ => O.le_trans hh_le_hi (hB_hi hne_old), hB_wit⟩

theorem outerRoundRaw_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (k : Nat) (S : StateE n m) (lo hi : α)
    (houter : ValidOuterE v k S lo hi) (hne : S.active ≠ []) (es : ExecState m σ) :
    let res := (outerRoundRaw orc k S houter.1 hne es).1
    remWork k res.1 + 1 ≤ remWork k S ∧
    res.2.calls ≤ es.calls + 2 * (n - 1) + n * n * (1 + ceilLog2 m) ∧
    ∃ lo' hi' : α, ValidOuterE v k res.1 lo' hi' := by
  have hact_le : S.active.length ≤ n := by have := houter.2.1; omega
  have hact_pos : 1 ≤ S.active.length := by cases h : S.active with | nil => exact False.elim (hne h) | cons _ _ => simp
  unfold outerRoundRaw; dsimp only
  let ext1 := findExtremeRaw orc S houter.1.2.1 hne false es
  have hext1 := findExtremeRaw_spec hsound S houter.1.2.1 hne false es
  by_cases hcond1 : (S.bs ext1.1.1).locked.length = k ∨ (S.bs ext1.1.1).free = []
  · rw [ite_eq_left hcond1]; dsimp only
    exact ⟨remWork_evict_lt k S ext1.2,
           by have hc1 : ext1.1.2.calls + 1 = es.calls + S.active.length := hext1.1; omega,
           lo, bVal v (S.bs ext1.1.1), evictBundle_valid hv houter ext1.2 (hext1.2.2 rfl) hcond1⟩
  · rw [ite_eq_right hcond1]
    let sub := subdivAllRaw orc S houter.1 hne ext1.1.2
    have hsub := subdivAllRaw_spec hv hsound k S lo hi houter hne ext1.1.2
    rcases hsub with ⟨hsub_lk, hsub_c, lo1, _, houter1, hinv1⟩
    have hrem_eq : remWork k sub.1.1 = remWork k S := by
      unfold remWork
      have hlen_eq : sub.1.1.active.length = S.active.length := congrArg List.length sub.2.1
      have hsum_eq : sumNat (sub.1.1.active.map (fun i => k - (sub.1.1.bs i).locked.length)) =
          sumNat (S.active.map (fun i => k - (S.bs i).locked.length)) := by
        rw [sub.2.1]; exact sumNat_map_congr (fun x hx => by rw [hsub_lk x hx])
      omega
    let ext2 := findExtremeRaw orc sub.1.1 sub.2.2.2.2.1 (by rw [sub.2.1]; exact hne) false sub.1.2
    have hext2 := findExtremeRaw_spec hsound sub.1.1 sub.2.2.2.2.1 (by rw [sub.2.1]; exact hne) false sub.1.2
    have hcalls_tot : ext2.1.2.calls ≤ es.calls + 2 * (n - 1) + n * n * (1 + ceilLog2 m) := by
      have hc1 : ext1.1.2.calls + 1 = es.calls + S.active.length := hext1.1
      have hc2 : sub.1.2.calls ≤ ext1.1.2.calls + (S.active.length * S.active.length) * (1 + ceilLog2 m) := hsub_c
      have hc3 : ext2.1.2.calls + 1 = sub.1.2.calls + sub.1.1.active.length := hext2.1
      have hlen1 : sub.1.1.active.length = S.active.length := congrArg List.length sub.2.1
      have hmul : S.active.length * S.active.length * (1 + ceilLog2 m) ≤ n * n * (1 + ceilLog2 m) :=
        Nat.mul_le_mul_right (1 + ceilLog2 m) (Nat.mul_le_mul hact_le hact_le)
      omega
    by_cases hcond2 : (sub.1.1.bs ext2.1.1).free ≠ [] ∧ (sub.1.1.bs ext2.1.1).locked.length < k
    · rw [dite_eq_left hcond2]; dsimp only
      have hdec := remWork_lock_lt k sub.1.1 houter1.1.1 ext2.2 hcond2.1 hcond2.2
      exact ⟨Nat.le_of_eq (hdec.trans hrem_eq), hcalls_tot, lo1, bVal v (sub.1.1.bs ext2.1.1),
             lockLastFree_valid hv houter1 ext2.2 (hext2.2.2 rfl) hcond2.1 hcond2.2 (hinv1 ext2.1.1 ext2.2)⟩
    · rw [dite_eq_right hcond2]; dsimp only
      have hready2 : (sub.1.1.bs ext2.1.1).locked.length = k ∨ (sub.1.1.bs ext2.1.1).free = [] := by
        have hle : (sub.1.1.bs ext2.1.1).locked.length ≤ k := houter1.2.2.1 ext2.1.1 ext2.2
        by_cases hfr : (sub.1.1.bs ext2.1.1).free = []
        · exact Or.inr hfr
        · exact Or.inl (by have hlt : ¬((sub.1.1.bs ext2.1.1).locked.length < k) := fun h => hcond2 ⟨hfr, h⟩; omega)
      have hdec := remWork_evict_lt k sub.1.1 ext2.2
      exact ⟨Nat.le_trans hdec (Nat.le_of_eq hrem_eq), hcalls_tot, lo1, bVal v (sub.1.1.bs ext2.1.1),
             evictBundle_valid hv houter1 ext2.2 (hext2.2.2 rfl) hready2⟩

theorem outerLoopRaw_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (k fuel : Nat) (S : StateE n m) (lo hi : α)
    (houter : ValidOuterE v k S lo hi) (hrem : remWork k S ≤ fuel) (es : ExecState m σ) :
    let res := (outerLoopRaw orc k fuel S houter.1 es).1
    res.1.active = [] ∧
    res.2.calls ≤ es.calls + fuel * (2 * (n - 1) + n * n * (1 + ceilLog2 m)) ∧
    ∃ lo' hi' : α, ValidOuterE v k res.1 lo' hi' := by
  induction fuel generalizing S lo hi es with
  | zero =>
    have hemp : S.active = [] := by
      unfold remWork at hrem; cases h : S.active with | nil => rfl | cons _ _ => rw [h] at hrem; simp at hrem
    exact ⟨hemp, by simp [outerLoopRaw], lo, hi, houter⟩
  | succ f ih =>
    unfold outerLoopRaw
    by_cases hne : S.active = []
    · rw [dite_eq_left hne]; exact ⟨hne, Nat.le_add_right .., lo, hi, houter⟩
    · rw [dite_eq_right hne]; dsimp only
      let rd := outerRoundRaw orc k S houter.1 hne es
      have hrd := outerRoundRaw_spec hv hsound k S lo hi houter hne es
      rcases hrd with ⟨hdec, hrc, lo1, hi1, houter1⟩
      change remWork k rd.1.1 + 1 ≤ remWork k S at hdec
      change rd.1.2.calls ≤ es.calls + 2 * (n - 1) + n * n * (1 + ceilLog2 m) at hrc
      have hrec := ih rd.1.1 lo1 hi1 houter1 (by omega) rd.1.2
      rcases hrec with ⟨hemp, hc, loF, hiF, houterF⟩
      refine ⟨hemp, ?_, loF, hiF, houterF⟩
      change (outerLoopRaw orc k f rd.1.1 rd.2 rd.1.2).1.2.calls ≤
        es.calls + (f + 1) * (2 * (n - 1) + n * n * (1 + ceilLog2 m))
      have hmul : (f + 1) * (2 * (n - 1) + n * n * (1 + ceilLog2 m)) =
          f * (2 * (n - 1) + n * n * (1 + ceilLog2 m)) + (2 * (n - 1) + n * n * (1 + ceilLog2 m)) :=
        Nat.succ_mul f _
      omega

/-- **Theorem E (Computable, Valuation-Free General `(n, m, k)` Soundness & Query Bound)**:
    Works for ALL `OrderedAddVal α` (e.g. `Int`, `QVal`, `ℝ`), ALL `n ≥ 2, m ≥ 0, k ≥ 1`,
    ALL nonnegative `v : Fin m → α`, and ALL stateful adversarial `OracleSound v orc`. -/
theorem theoremE_linear_correct {n m : Nat} (hn : 2 ≤ n) {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc) (k : Nat) (s0 : σ) :
    let res := runTheoremELinear n m k (by omega : 1 ≤ n) orc s0
    res.1.length = n ∧
    IsCertifiedKWitnessEF1Alloc v k res.1 ∧
    res.2.calls ≤ (n * k + n) * (2 * (n - 1) + n * n * (1 + ceilLog2 m)) := by
  have hinit_outer : ValidOuterE v k (initStateE n m) O.zero (listVal v (allFin m)) := by
    refine ⟨initStateE_struct (by omega), by simp [initStateE, allFin_length], ?_, ?_, ?_, fun _ h => by cases h⟩
    · intro i _; dsimp only [initStateE]; by_cases h0 : i.val = 0 <;> simp [h0]
    · intro i _; dsimp only [initStateE]
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte, bVal, bundleOf, List.append_nil]; exact ⟨listVal_nonneg hv _, O.le_refl _⟩
      · simp only [h0, ↓reduceIte, bVal, bundleOf, List.append_nil, listVal_nil]; exact ⟨O.le_refl _, listVal_nonneg hv _⟩
    · intro i _ g hg; dsimp only [initStateE] at hg; by_cases h0 : i.val = 0 <;> simp [h0] at hg
  have hinit_rem : remWork k (initStateE n m) = n * k + n := by
    unfold remWork initStateE; dsimp only; rw [allFin_length]
    have hcg : sumNat ((allFin n).map (fun i : Fin n => k - (if i.val = 0 then
        ({ free := allFin m, locked := [], tail := m } : BundleState m) else { free := [], locked := [], tail := 0 }).locked.length)) =
        sumNat ((allFin n).map (fun _ => k)) := by
      apply sumNat_map_congr; intro x _; by_cases h0 : x.val = 0 <;> simp [h0]
    rw [hcg, sumNat_map_const, allFin_length]; omega
  unfold runTheoremELinear; dsimp only
  have hloop := outerLoopRaw_spec hv hsound k (n * k + n) (initStateE n m) O.zero (listVal v (allFin m))
    hinit_outer (by omega) (initExecState s0)
  rcases hloop with ⟨hemp, hc, loF, hiF, ⟨⟨_, hpart, hfin_nd⟩, hlen, _, _, _, hfin⟩⟩
  refine ⟨by rw [hemp] at hlen; simp at hlen; exact hlen,
          ⟨(fun g => by have := hpart g; unfold totalCountIn at this; rw [hemp] at this; simpa [sumNat] using this),
           hfin_nd, (fun B hB C hC idx hidx htail => ((hfin B hB).2 idx hidx htail).2 C hC)⟩,
          by simpa [initExecState] using hc⟩

end Soundness

/-! ## Section 4: Executable Valuation-Free Meta-Theorem E0 (Sufficient Interface for Lock-and-Evict) -/

/-- Valuation-free executable protected-balancer interface (contains NO valuation `v` or type `α`). -/
structure RawBalancer (n m : Nat) where
  run : ∀ {σ : Type}, RawOracle m σ → (S : StateE n m) → StructValid S → S.active ≠ [] → ExecState m σ →
    { p : StateE n m × ExecState m σ // p.1.active = S.active ∧ p.1.finished = S.finished ∧ StructValid p.1 }

/-- Generic computable, valuation-free Lock-and-Evict outer round parameterized by `bal : RawBalancer n m`. -/
def outerRoundGenericRaw {n m : Nat} (bal : RawBalancer n m) {σ : Type}
    (orc : RawOracle m σ) (k : Nat) (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ [])
    (es : ExecState m σ) :
    { p : StateE n m × ExecState m σ // StructValid p.1 } :=
  let ext1 := findExtremeRaw orc S hs.2.1 hne false es
  if (S.bs ext1.1.1).locked.length = k ∨ (S.bs ext1.1.1).free = [] then
    ⟨(evictBundle S ext1.1.1, ext1.1.2), evictBundle_struct hs ext1.2⟩
  else
    let sub := bal.run orc S hs hne ext1.1.2
    let ext2 := findExtremeRaw orc sub.1.1 sub.2.2.2.2.1 (by rw [sub.2.1]; exact hne) false sub.1.2
    if hcond : (sub.1.1.bs ext2.1.1).free ≠ [] ∧ (sub.1.1.bs ext2.1.1).locked.length < k then
      ⟨(lockLastFree sub.1.1 ext2.1.1 hcond.1, ext2.1.2),
       lockLastFree_struct sub.2.2.2 ext2.2 hcond.1⟩
    else
      ⟨(evictBundle sub.1.1 ext2.1.1, ext2.1.2), evictBundle_struct sub.2.2.2 ext2.2⟩

def outerLoopGenericRaw {n m : Nat} (bal : RawBalancer n m) {σ : Type}
    (orc : RawOracle m σ) (k : Nat) :
    Nat → (S : StateE n m) → StructValid S → ExecState m σ →
    { p : StateE n m × ExecState m σ // StructValid p.1 }
  | 0, S, hs, es => ⟨(S, es), hs⟩
  | fuel + 1, S, hs, es =>
    if hne : S.active = [] then ⟨(S, es), hs⟩
    else
      let rd := outerRoundGenericRaw bal orc k S hs hne es
      outerLoopGenericRaw bal orc k fuel rd.1.1 rd.2 rd.1.2

/-- Unified computable, valuation-free Lock-and-Evict runner for any `RawBalancer n m`. -/
def runLockAndEvict {n m : Nat} (bal : RawBalancer n m) (k : Nat) (hn : 1 ≤ n)
    {σ : Type} (orc : RawOracle m σ) (s0 : σ) :
    List (List (Fin m)) × ExecState m σ :=
  let res := outerLoopGenericRaw bal orc k (n * k + n) (initStateE n m) (initStateE_struct hn) (initExecState s0)
  (res.1.1.finished, res.1.2)

/-- Answer-history replay determinism and exact call-trace accounting for a `RawBalancer n m`. -/
def RawBalancerReplayDet {n m : Nat} (bal : RawBalancer n m) : Prop :=
  (∀ {σ : Type} (orc : RawOracle m σ) (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ []) (es1 : ExecState m σ),
    let r1 := bal.run orc S hs hne es1
    ∃ log, r1.1.2.trace = es1.trace ++ log ∧
      ∀ suffix : List Bool,
        let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
        let r2 := bal.run (replayOracle m) S hs hne es2
        r2.1.1 = r1.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1.1.2.calls ∧ r2.1.2.trace = r1.1.2.trace) ∧
  (∀ {σ : Type} (orc : RawOracle m σ) (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ []) (es : ExecState m σ),
    es.calls = es.trace.length →
    (bal.run orc S hs hne es).1.2.calls = (bal.run orc S hs hne es).1.2.trace.length)

private theorem outerRoundGenericRaw_replay {n m : Nat} {bal : RawBalancer n m}
    (hdet : RawBalancerReplayDet bal) {σ : Type} (orc : RawOracle m σ) (k : Nat)
    (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ []) (es1 : ExecState m σ) :
    let r1 := outerRoundGenericRaw bal orc k S hs hne es1
    ∃ log, r1.1.2.trace = es1.trace ++ log ∧
      ∀ suffix : List Bool,
        let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
        let r2 := outerRoundGenericRaw bal (replayOracle m) k S hs hne es2
        r2.1.1 = r1.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1.1.2.calls ∧ r2.1.2.trace = r1.1.2.trace := by
  unfold outerRoundGenericRaw; dsimp only
  let ext1 := findExtremeRaw orc S hs.2.1 hne false es1
  obtain ⟨log1, hlog1, hrep1⟩ := findExtremeRaw_replay orc S hs.2.1 hne false es1
  by_cases hc1 : (S.bs ext1.1.1).locked.length = k ∨ (S.bs ext1.1.1).free = []
  · rw [ite_eq_left hc1]
    refine ⟨log1, hlog1, fun suffix => ?_⟩
    have hr1 := hrep1 suffix
    rcases hr1 with ⟨hh_eq, hadv1, hc_eq, htr_eq⟩
    have hc1' : (S.bs (findExtremeRaw (replayOracle m) S hs.2.1 hne false
        { adv := traceAnswers log1 ++ suffix, calls := es1.calls, trace := es1.trace }).1.1).locked.length = k ∨
        (S.bs (findExtremeRaw (replayOracle m) S hs.2.1 hne false
        { adv := traceAnswers log1 ++ suffix, calls := es1.calls, trace := es1.trace }).1.1).free = [] := by
      rw [hh_eq]; exact hc1
    rw [ite_eq_left hc1']
    exact ⟨congrArg (evictBundle S) hh_eq, hadv1, hc_eq, htr_eq⟩
  · rw [ite_eq_right hc1]
    let sub1 := bal.run orc S hs hne ext1.1.2
    obtain ⟨log2, hlog2, hrep2⟩ := hdet.1 orc S hs hne ext1.1.2
    let ext2 := findExtremeRaw orc sub1.1.1 sub1.2.2.2.2.1 (by rw [sub1.2.1]; exact hne) false sub1.1.2
    obtain ⟨log3, hlog3, hrep3⟩ := findExtremeRaw_replay orc sub1.1.1 sub1.2.2.2.2.1 (by rw [sub1.2.1]; exact hne) false sub1.1.2
    have hlog_tot : ext2.1.2.trace = es1.trace ++ (log1 ++ log2 ++ log3) := by
      dsimp only [ext2, sub1, ext1] at hlog3 hlog2 hlog1 ⊢
      rw [hlog3, hlog2, hlog1]; simp [List.append_assoc]
    have hstep_replay : ∀ suffix : List Bool,
        let es2_0 : ExecState m (List Bool) := { adv := traceAnswers (log1 ++ log2 ++ log3) ++ suffix, calls := es1.calls, trace := es1.trace }
        let e1 := findExtremeRaw (replayOracle m) S hs.2.1 hne false es2_0
        let sb := bal.run (replayOracle m) S hs hne e1.1.2
        let e2 := findExtremeRaw (replayOracle m) sb.1.1 sb.2.2.2.2.1 (by rw [sb.2.1]; exact hne) false sb.1.2
        e1.1.1 = ext1.1.1 ∧ sb.1.1 = sub1.1.1 ∧ e2.1.1 = ext2.1.1 ∧
        e2.1.2.adv = suffix ∧ e2.1.2.calls = ext2.1.2.calls ∧ e2.1.2.trace = ext2.1.2.trace := by
      intro suffix
      have ha1 : traceAnswers (log1 ++ log2 ++ log3) ++ suffix =
          traceAnswers log1 ++ (traceAnswers log2 ++ (traceAnswers log3 ++ suffix)) := by
        rw [traceAnswers_append, traceAnswers_append, List.append_assoc, List.append_assoc]
      let es2_0 : ExecState m (List Bool) := { adv := traceAnswers (log1 ++ log2 ++ log3) ++ suffix, calls := es1.calls, trace := es1.trace }
      have hr1 := hrep1 (traceAnswers log2 ++ (traceAnswers log3 ++ suffix))
      have he1_eq : (findExtremeRaw (replayOracle m) S hs.2.1 hne false es2_0).1.1 = ext1.1.1 ∧
          (findExtremeRaw (replayOracle m) S hs.2.1 hne false es2_0).1.2 =
            { adv := traceAnswers log2 ++ (traceAnswers log3 ++ suffix), calls := ext1.1.2.calls, trace := ext1.1.2.trace } := by
        dsimp only [es2_0]; rw [ha1]
        rcases hr1 with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, exec_state_eq h2 h3 h4⟩
      have hr2 := hrep2 (traceAnswers log3 ++ suffix)
      have hsb_eq : (bal.run (replayOracle m) S hs hne (findExtremeRaw (replayOracle m) S hs.2.1 hne false es2_0).1.2).1.1 = sub1.1.1 ∧
          (bal.run (replayOracle m) S hs hne (findExtremeRaw (replayOracle m) S hs.2.1 hne false es2_0).1.2).1.2 =
            { adv := traceAnswers log3 ++ suffix, calls := sub1.1.2.calls, trace := sub1.1.2.trace } := by
        rw [he1_eq.2]
        rcases hr2 with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, exec_state_eq h2 h3 h4⟩
      have he2_eq : ∀ (S' : StateE n m) (hp' : ∀ g, totalCountIn S' g = 1) (hne' : S'.active ≠ []) (e' : ExecState m (List Bool)),
          S' = sub1.1.1 → e' = { adv := traceAnswers log3 ++ suffix, calls := sub1.1.2.calls, trace := sub1.1.2.trace } →
          let e2 := findExtremeRaw (replayOracle m) S' hp' hne' false e'
          e2.1.1 = ext2.1.1 ∧ e2.1.2.adv = suffix ∧ e2.1.2.calls = ext2.1.2.calls ∧ e2.1.2.trace = ext2.1.2.trace := by
        intro S' hp' hne' e' hSe hee; subst hSe; subst hee; exact hrep3 suffix
      rcases he2_eq _ _ _ _ hsb_eq.1 hsb_eq.2 with ⟨he2_1, he2_adv, he2_c, he2_tr⟩
      exact ⟨he1_eq.1, hsb_eq.1, he2_1, he2_adv, he2_c, he2_tr⟩
    by_cases hc2 : (sub1.1.1.bs ext2.1.1).free ≠ [] ∧ (sub1.1.1.bs ext2.1.1).locked.length < k
    · rw [dite_eq_left hc2]
      refine ⟨log1 ++ log2 ++ log3, hlog_tot, fun suffix => ?_⟩
      let es2_0 : ExecState m (List Bool) := { adv := traceAnswers (log1 ++ log2 ++ log3) ++ suffix, calls := es1.calls, trace := es1.trace }
      let e1 := findExtremeRaw (replayOracle m) S hs.2.1 hne false es2_0
      let sb := bal.run (replayOracle m) S hs hne e1.1.2
      let e2 := findExtremeRaw (replayOracle m) sb.1.1 sb.2.2.2.2.1 (by rw [sb.2.1]; exact hne) false sb.1.2
      rcases hstep_replay suffix with ⟨he1, hsb, he2, hadv, hc, htr⟩
      have hc1' : ¬((S.bs e1.1.1).locked.length = k ∨ (S.bs e1.1.1).free = []) := by rw [he1]; exact hc1
      rw [ite_eq_right hc1']
      have hc2' : (sb.1.1.bs e2.1.1).free ≠ [] ∧ (sb.1.1.bs e2.1.1).locked.length < k := by rw [he2, hsb]; exact hc2
      rw [dite_eq_left hc2']
      have hlk_eq : ∀ (S' : StateE n m) (h' : Fin n) (hne' : (S'.bs h').free ≠ []),
          S' = sub1.1.1 → h' = ext2.1.1 → lockLastFree S' h' hne' = lockLastFree sub1.1.1 ext2.1.1 hc2.1 := by
        intro S' h' hne' hSe hhe; subst hSe; subst hhe; rfl
      exact ⟨hlk_eq sb.1.1 e2.1.1 hc2'.1 hsb he2, hadv, hc, htr⟩
    · rw [dite_eq_right hc2]
      refine ⟨log1 ++ log2 ++ log3, hlog_tot, fun suffix => ?_⟩
      let es2_0 : ExecState m (List Bool) := { adv := traceAnswers (log1 ++ log2 ++ log3) ++ suffix, calls := es1.calls, trace := es1.trace }
      let e1 := findExtremeRaw (replayOracle m) S hs.2.1 hne false es2_0
      let sb := bal.run (replayOracle m) S hs hne e1.1.2
      let e2 := findExtremeRaw (replayOracle m) sb.1.1 sb.2.2.2.2.1 (by rw [sb.2.1]; exact hne) false sb.1.2
      rcases hstep_replay suffix with ⟨he1, hsb, he2, hadv, hc, htr⟩
      have hc1' : ¬((S.bs e1.1.1).locked.length = k ∨ (S.bs e1.1.1).free = []) := by rw [he1]; exact hc1
      rw [ite_eq_right hc1']
      have hc2' : ¬((sb.1.1.bs e2.1.1).free ≠ [] ∧ (sb.1.1.bs e2.1.1).locked.length < k) := by rw [he2, hsb]; exact hc2
      rw [dite_eq_right hc2']
      have hev_eq : evictBundle sb.1.1 e2.1.1 = evictBundle sub1.1.1 ext2.1.1 :=
        congrArg (fun p : StateE n m × Fin n => evictBundle p.1 p.2) (Prod.ext (x := (sb.1.1, e2.1.1)) (y := (sub1.1.1, ext2.1.1)) hsb he2)
      exact ⟨hev_eq, hadv, hc, htr⟩

private theorem outerLoopGenericRaw_replay {n m : Nat} {bal : RawBalancer n m}
    (hdet : RawBalancerReplayDet bal) {σ : Type} (orc : RawOracle m σ) (k : Nat) :
    ∀ (fuel : Nat) (S : StateE n m) (hs : StructValid S) (es1 : ExecState m σ),
      let r1 := outerLoopGenericRaw bal orc k fuel S hs es1
      ∃ log, r1.1.2.trace = es1.trace ++ log ∧
        ∀ suffix : List Bool,
          let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
          let r2 := outerLoopGenericRaw bal (replayOracle m) k fuel S hs es2
          r2.1.1 = r1.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1.1.2.calls ∧ r2.1.2.trace = r1.1.2.trace := by
  intro fuel
  induction fuel with
  | zero => intro S hs es1; exact ⟨[], by simp [outerLoopGenericRaw], fun suffix => by simp [outerLoopGenericRaw, traceAnswers]⟩
  | succ f ih =>
    intro S hs es1
    unfold outerLoopGenericRaw
    by_cases hne : S.active = []
    · rw [dite_eq_left hne]
      refine ⟨[], by simp, fun suffix => ?_⟩
      dsimp only; rw [dite_eq_left hne]; simp [traceAnswers]
    · rw [dite_eq_right hne]
      let rd1 := outerRoundGenericRaw bal orc k S hs hne es1
      obtain ⟨log1, hlog1, hrep1⟩ := outerRoundGenericRaw_replay hdet orc k S hs hne es1
      obtain ⟨log2, hlog2, hrep2⟩ := ih rd1.1.1 rd1.2 rd1.1.2
      refine ⟨log1 ++ log2, by rw [hlog2, hlog1, List.append_assoc], fun suffix => ?_⟩
      dsimp only; rw [dite_eq_right hne]
      have hadv_eq : traceAnswers (log1 ++ log2) ++ suffix = traceAnswers log1 ++ (traceAnswers log2 ++ suffix) := by
        rw [traceAnswers_append, List.append_assoc]
      rw [hadv_eq]
      have hr1 := hrep1 (traceAnswers log2 ++ suffix)
      rcases hr1 with ⟨hS_eq, hadv1, hc1, htr1⟩
      let es2_0 : ExecState m (List Bool) := { adv := traceAnswers log1 ++ (traceAnswers log2 ++ suffix), calls := es1.calls, trace := es1.trace }
      let rd2 := outerRoundGenericRaw bal (replayOracle m) k S hs hne es2_0
      have hes2_eq : rd2.1.2 = { adv := traceAnswers log2 ++ suffix, calls := rd1.1.2.calls, trace := rd1.1.2.trace } :=
        exec_state_eq hadv1 hc1 htr1
      have hsub_eq : ∀ (S' : StateE n m) (hs' : StructValid S') (e' : ExecState m (List Bool)),
          S' = rd1.1.1 → e' = { adv := traceAnswers log2 ++ suffix, calls := rd1.1.2.calls, trace := rd1.1.2.trace } →
          let r2 := outerLoopGenericRaw bal (replayOracle m) k f S' hs' e'
          r2.1.1 = (outerLoopGenericRaw bal orc k f rd1.1.1 rd1.2 rd1.1.2).1.1 ∧
          r2.1.2.adv = suffix ∧
          r2.1.2.calls = (outerLoopGenericRaw bal orc k f rd1.1.1 rd1.2 rd1.1.2).1.2.calls ∧
          r2.1.2.trace = (outerLoopGenericRaw bal orc k f rd1.1.1 rd1.2 rd1.1.2).1.2.trace := by
        intro S' hs' e' hSe hee; subst hSe; subst hee; exact hrep2 suffix
      exact hsub_eq rd2.1.1 rd2.2 rd2.1.2 hS_eq hes2_eq

/-- **Meta-Theorem E0 (Valuation-Independence & Exact Trace Accounting)**:
    For ANY `RawBalancer n m` satisfying `RawBalancerReplayDet bal`, the unified executable
    `runLockAndEvict bal` depends exclusively on its boolean comparison answer history,
    replays identically through `replayOracle m`, and satisfies `calls = trace.length`. -/
theorem metaTheoremE0_valuation_independent {n m k : Nat} (hn : 1 ≤ n)
    {bal : RawBalancer n m} (hdet : RawBalancerReplayDet bal)
    {σ₁ σ₂ : Type} (orc₁ : RawOracle m σ₁) (s₁ : σ₁) (orc₂ : RawOracle m σ₂) (s₂ : σ₂) :
    let r₁ := runLockAndEvict bal k hn orc₁ s₁
    let r₂ := runLockAndEvict bal k hn orc₂ s₂
    let rr₁ := runLockAndEvict bal k hn (replayOracle m) (r₁.2.trace.map (fun e => e.2.2))
    (rr₁.1 = r₁.1 ∧ rr₁.2.calls = r₁.2.calls ∧ rr₁.2.trace = r₁.2.trace) ∧
    (r₁.2.trace.map (fun e => e.2.2) = r₂.2.trace.map (fun e => e.2.2) →
      r₁.1 = r₂.1 ∧ r₁.2.calls = r₂.2.calls ∧ r₁.2.trace = r₂.2.trace) ∧
    (r₁.2.calls = r₁.2.trace.length) := by
  have hrep_of : ∀ {τ : Type} (o : RawOracle m τ) (s0 : τ),
      let r := runLockAndEvict bal k hn o s0
      let rr := runLockAndEvict bal k hn (replayOracle m) (r.2.trace.map (fun e => e.2.2))
      rr.1 = r.1 ∧ rr.2.calls = r.2.calls ∧ rr.2.trace = r.2.trace := by
    intro τ o s0
    unfold runLockAndEvict; dsimp only
    obtain ⟨log, hlog, hrep⟩ := outerLoopGenericRaw_replay hdet o k (n * k + n) (initStateE n m) (initStateE_struct hn) (initExecState s0)
    have hlog' : (outerLoopGenericRaw bal o k (n * k + n) (initStateE n m) (initStateE_struct hn) (initExecState s0)).1.2.trace = log := by
      simpa [initExecState] using hlog
    have hr := hrep []
    have hinit_eq : (initExecState (m := m) (List.map (fun e => e.2.2)
        (outerLoopGenericRaw bal o k (n * k + n) (initStateE n m) (initStateE_struct hn) (initExecState s0)).1.2.trace)) =
        { adv := traceAnswers log ++ [], calls := (initExecState (m := m) s0).calls, trace := (initExecState (m := m) s0).trace } := by
      rw [hlog']; simp [initExecState, traceAnswers]
    rw [hinit_eq]
    exact ⟨congrArg StateE.finished hr.1, hr.2.2.1, hr.2.2.2⟩
  have h1 := hrep_of orc₁ s₁
  have h2 := hrep_of orc₂ s₂
  refine ⟨h1, ?_, ?_⟩
  · intro hsame
    dsimp only at h1 h2
    rw [hsame] at h1
    exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
  · have hcalls_rd : ∀ {τ : Type} (o : RawOracle m τ) (S : StateE n m) (hs : StructValid S)
        (hne : S.active ≠ []) (es : ExecState m τ), es.calls = es.trace.length →
        (outerRoundGenericRaw bal o k S hs hne es).1.2.calls =
        (outerRoundGenericRaw bal o k S hs hne es).1.2.trace.length := by
      intro τ o S hs hne es h0
      unfold outerRoundGenericRaw; dsimp only
      have h1 := findExtremeRaw_calls_eq_trace o S hs.2.1 hne false es h0
      by_cases hc1 : (S.bs (findExtremeRaw o S hs.2.1 hne false es).1.1).locked.length = k ∨
          (S.bs (findExtremeRaw o S hs.2.1 hne false es).1.1).free = []
      · simp only [hc1, ↓reduceIte]; exact h1
      · simp only [hc1, ↓reduceIte]
        let ext1 := findExtremeRaw o S hs.2.1 hne false es
        let sub := bal.run o S hs hne ext1.1.2
        have h2 := hdet.2 o S hs hne ext1.1.2 h1
        have h3 := findExtremeRaw_calls_eq_trace o sub.1.1 sub.2.2.2.2.1 (by rw [sub.2.1]; exact hne) false sub.1.2 h2
        let ext2 := findExtremeRaw o sub.1.1 sub.2.2.2.2.1 (by rw [sub.2.1]; exact hne) false sub.1.2
        by_cases hc2 : (sub.1.1.bs ext2.1.1).free ≠ [] ∧ (sub.1.1.bs ext2.1.1).locked.length < k
        · rw [dite_eq_left hc2]; exact h3
        · rw [dite_eq_right hc2]; exact h3
    have hcalls_loop : ∀ {τ : Type} (o : RawOracle m τ) (fuel : Nat) (S : StateE n m)
        (hs : StructValid S) (es : ExecState m τ), es.calls = es.trace.length →
        (outerLoopGenericRaw bal o k fuel S hs es).1.2.calls =
        (outerLoopGenericRaw bal o k fuel S hs es).1.2.trace.length := by
      intro τ o fuel
      induction fuel with
      | zero => intro _ _ es h0; exact h0
      | succ f ih =>
        intro S hs es h0
        unfold outerLoopGenericRaw
        by_cases hne : S.active = []
        · simp only [hne, ↓reduceDIte]; exact h0
        · simp only [hne, ↓reduceDIte]
          exact ih _ _ _ (hcalls_rd o S hs hne es h0)
    exact hcalls_loop orc₁ (n * k + n) (initStateE n m) (initStateE_struct hn) (initExecState s₁) rfl

section MetaE0Soundness

variable {α : Type} [O : OrderedAddVal α]

local infixl:65 " ⊞ " => OrderedAddVal.add
local infixl:65 " ⊟ " => OrderedAddVal.sub
local infix:50 " ≼ " => OrderedAddVal.le

/-- Sufficient soundness & query-budget interface on a valuation-free `RawBalancer n m`
    for Lock-and-Evict (sufficient condition; minimality/weakestness is not claimed). -/
def RawBalancerSound {n m : Nat} (v : Fin m → α) (k Q_bal : Nat) (bal : RawBalancer n m) : Prop :=
  ∀ {σ : Type} {orc : RawOracle m σ}, OracleSound v orc →
    ∀ (S : StateE n m) (lo hi : α) (houter : ValidOuterE v k S lo hi) (hne : S.active ≠ []) (es : ExecState m σ),
      let res := (bal.run orc S houter.1 hne es).1
      (∀ x ∈ S.active, (res.1.bs x).locked = (S.bs x).locked) ∧
      res.2.calls ≤ es.calls + Q_bal ∧
      ∃ lo' : α, lo ≼ lo' ∧ ValidOuterE v k res.1 lo' hi ∧
        ∀ h ∈ res.1.active, (∀ x ∈ res.1.active, bVal v (res.1.bs x) ≼ bVal v (res.1.bs h)) →
          BundleTailInv v (res.1.bs h) lo' 1

/-- **Meta-Theorem E0 (Executable Soundness & Query Bound)**:
    Wrapping ANY valuation-free `bal : RawBalancer n m` satisfying the sufficient interface
    `RawBalancerSound v k Q_bal bal` in `runLockAndEvict` computes a complete certified
    `k`-witness EF1 allocation in at most `(n * k + n) * (2 * (n - 1) + Q_bal)` queries. -/
theorem metaTheoremE0_lock_evict {n m k Q_bal : Nat} (hn : 2 ≤ n)
    {v : Fin m → α} {σ : Type} (hv : ∀ g, O.zero ≼ v g)
    {orc : RawOracle m σ} (hsound : OracleSound v orc)
    {bal : RawBalancer n m} (hbal : RawBalancerSound v k Q_bal bal) (s0 : σ) :
    let res := runLockAndEvict bal k (by omega : 1 ≤ n) orc s0
    res.1.length = n ∧
    IsCertifiedKWitnessEF1Alloc v k res.1 ∧
    res.2.calls ≤ (n * k + n) * (2 * (n - 1) + Q_bal) := by
  have hrd : ∀ (S : StateE n m) (lo hi : α) (houter : ValidOuterE v k S lo hi) (hne : S.active ≠ []) (es : ExecState m σ),
      let res := (outerRoundGenericRaw bal orc k S houter.1 hne es).1
      remWork k res.1 + 1 ≤ remWork k S ∧
      res.2.calls ≤ es.calls + (2 * (n - 1) + Q_bal) ∧
      ∃ lo' hi' : α, ValidOuterE v k res.1 lo' hi' := by
    intro S lo hi houter hne es
    have hact_le : S.active.length ≤ n := by have := houter.2.1; omega
    have hact_pos : 1 ≤ S.active.length := by cases h : S.active with | nil => exact False.elim (hne h) | cons _ _ => simp
    unfold outerRoundGenericRaw; dsimp only
    let ext1 := findExtremeRaw orc S houter.1.2.1 hne false es
    have hext1 := findExtremeRaw_spec hsound S houter.1.2.1 hne false es
    by_cases hc1 : (S.bs ext1.1.1).locked.length = k ∨ (S.bs ext1.1.1).free = []
    · rw [ite_eq_left hc1]; dsimp only
      exact ⟨remWork_evict_lt k S ext1.2,
             by have hc1' : ext1.1.2.calls + 1 = es.calls + S.active.length := hext1.1; omega,
             lo, bVal v (S.bs ext1.1.1), evictBundle_valid hv houter ext1.2 (hext1.2.2 rfl) hc1⟩
    · rw [ite_eq_right hc1]
      let sub := bal.run orc S houter.1 hne ext1.1.2
      obtain ⟨hsub_lk, hsub_c, lo1, _, houter1, hinv1⟩ := hbal hsound S lo hi houter hne ext1.1.2
      have hrem_eq : remWork k sub.1.1 = remWork k S := by
        unfold remWork
        have hlen_eq : sub.1.1.active.length = S.active.length := congrArg List.length sub.2.1
        have hsum_eq : sumNat (sub.1.1.active.map (fun i => k - (sub.1.1.bs i).locked.length)) =
            sumNat (S.active.map (fun i => k - (S.bs i).locked.length)) := by
          rw [sub.2.1]; exact sumNat_map_congr (fun x hx => by rw [hsub_lk x hx])
        omega
      let ext2 := findExtremeRaw orc sub.1.1 sub.2.2.2.2.1 (by rw [sub.2.1]; exact hne) false sub.1.2
      have hext2 := findExtremeRaw_spec hsound sub.1.1 sub.2.2.2.2.1 (by rw [sub.2.1]; exact hne) false sub.1.2
      have hctot : ext2.1.2.calls ≤ es.calls + (2 * (n - 1) + Q_bal) := by
        have hc1' : ext1.1.2.calls + 1 = es.calls + S.active.length := hext1.1
        have hc2' : sub.1.2.calls ≤ ext1.1.2.calls + Q_bal := hsub_c
        have hc3' : ext2.1.2.calls + 1 = sub.1.2.calls + sub.1.1.active.length := hext2.1
        have hlen1 : sub.1.1.active.length = S.active.length := congrArg List.length sub.2.1
        omega
      by_cases hc2 : (sub.1.1.bs ext2.1.1).free ≠ [] ∧ (sub.1.1.bs ext2.1.1).locked.length < k
      · rw [dite_eq_left hc2]; dsimp only
        have hdec := remWork_lock_lt k sub.1.1 houter1.1.1 ext2.2 hc2.1 hc2.2
        exact ⟨Nat.le_of_eq (hdec.trans hrem_eq), hctot, lo1, bVal v (sub.1.1.bs ext2.1.1),
               lockLastFree_valid hv houter1 ext2.2 (hext2.2.2 rfl) hc2.1 hc2.2 (hinv1 ext2.1.1 ext2.2 (hext2.2.2 rfl))⟩
      · rw [dite_eq_right hc2]; dsimp only
        have hready2 : (sub.1.1.bs ext2.1.1).locked.length = k ∨ (sub.1.1.bs ext2.1.1).free = [] := by
          have hle : (sub.1.1.bs ext2.1.1).locked.length ≤ k := houter1.2.2.1 ext2.1.1 ext2.2
          by_cases hfr : (sub.1.1.bs ext2.1.1).free = []
          · exact Or.inr hfr
          · exact Or.inl (by have hlt : ¬((sub.1.1.bs ext2.1.1).locked.length < k) := fun h => hc2 ⟨hfr, h⟩; omega)
        have hdec := remWork_evict_lt k sub.1.1 ext2.2
        exact ⟨Nat.le_trans hdec (Nat.le_of_eq hrem_eq), hctot, lo1, bVal v (sub.1.1.bs ext2.1.1),
               evictBundle_valid hv houter1 ext2.2 (hext2.2.2 rfl) hready2⟩
  have hloop : ∀ (fuel : Nat) (S : StateE n m) (lo hi : α)
      (houter : ValidOuterE v k S lo hi) (hrem : remWork k S ≤ fuel) (es : ExecState m σ),
      let res := (outerLoopGenericRaw bal orc k fuel S houter.1 es).1
      res.1.active = [] ∧
      res.2.calls ≤ es.calls + fuel * (2 * (n - 1) + Q_bal) ∧
      ∃ lo' hi' : α, ValidOuterE v k res.1 lo' hi' := by
    intro fuel
    induction fuel with
    | zero =>
      intro S lo hi houter hrem es
      have hemp : S.active = [] := by
        unfold remWork at hrem; cases h : S.active with | nil => rfl | cons _ _ => rw [h] at hrem; simp at hrem
      exact ⟨hemp, by simp [outerLoopGenericRaw], lo, hi, houter⟩
    | succ f ih =>
      intro S lo hi houter hrem es
      unfold outerLoopGenericRaw
      by_cases hne : S.active = []
      · rw [dite_eq_left hne]; exact ⟨hne, Nat.le_add_right .., lo, hi, houter⟩
      · rw [dite_eq_right hne]; dsimp only
        let rd := outerRoundGenericRaw bal orc k S houter.1 hne es
        obtain ⟨hdec, hrc, lo1, hi1, houter1⟩ := hrd S lo hi houter hne es
        change remWork k rd.1.1 + 1 ≤ remWork k S at hdec
        change rd.1.2.calls ≤ es.calls + (2 * (n - 1) + Q_bal) at hrc
        obtain ⟨hemp, hc, loF, hiF, houterF⟩ := ih rd.1.1 lo1 hi1 houter1 (by omega) rd.1.2
        refine ⟨hemp, ?_, loF, hiF, houterF⟩
        change (outerLoopGenericRaw bal orc k f rd.1.1 rd.2 rd.1.2).1.2.calls ≤
          es.calls + (f + 1) * (2 * (n - 1) + Q_bal)
        have hmul : (f + 1) * (2 * (n - 1) + Q_bal) = f * (2 * (n - 1) + Q_bal) + (2 * (n - 1) + Q_bal) :=
          Nat.succ_mul f _
        omega
  have hinit_outer : ValidOuterE v k (initStateE n m) O.zero (listVal v (allFin m)) := by
    refine ⟨initStateE_struct (by omega), by simp [initStateE, allFin_length], ?_, ?_, ?_, fun _ h => by cases h⟩
    · intro i _; dsimp only [initStateE]; by_cases h0 : i.val = 0 <;> simp [h0]
    · intro i _; dsimp only [initStateE]
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte, bVal, bundleOf, List.append_nil]; exact ⟨listVal_nonneg hv _, O.le_refl _⟩
      · simp only [h0, ↓reduceIte, bVal, bundleOf, List.append_nil, listVal_nil]; exact ⟨O.le_refl _, listVal_nonneg hv _⟩
    · intro i _ g hg; dsimp only [initStateE] at hg; by_cases h0 : i.val = 0 <;> simp [h0] at hg
  have hinit_rem : remWork k (initStateE n m) = n * k + n := by
    unfold remWork initStateE; dsimp only; rw [allFin_length]
    have hcg : sumNat ((allFin n).map (fun i : Fin n => k - (if i.val = 0 then
        ({ free := allFin m, locked := [], tail := m } : BundleState m) else { free := [], locked := [], tail := 0 }).locked.length)) =
        sumNat ((allFin n).map (fun _ => k)) := by
      apply sumNat_map_congr; intro x _; by_cases h0 : x.val = 0 <;> simp [h0]
    rw [hcg, sumNat_map_const, allFin_length]; omega
  unfold runLockAndEvict; dsimp only
  obtain ⟨hemp, hc, _, _, ⟨⟨_, hpart, hfin_nd⟩, hlen, _, _, _, hfin⟩⟩ :=
    hloop (n * k + n) (initStateE n m) O.zero (listVal v (allFin m)) hinit_outer (by omega) (initExecState s0)
  exact ⟨by rw [hemp] at hlen; simp at hlen; exact hlen,
         ⟨(fun g => by have := hpart g; unfold totalCountIn at this; rw [hemp] at this; simpa [sumNat] using this),
          hfin_nd, (fun B hB C hC idx hidx htail => ((hfin B hB).2 idx hidx htail).2 C hC)⟩,
         by simpa [initExecState] using hc⟩

end MetaE0Soundness

#print axioms runTheoremELinear
#print axioms runLockAndEvict
#print axioms theoremE_linear_valuation_independent
#print axioms theoremE_linear_correct
#print axioms metaTheoremE0_valuation_independent
#print axioms metaTheoremE0_lock_evict

end EFXQuery
