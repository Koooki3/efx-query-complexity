/-
  EFXQuery.SparseUpperBound: Computable, Valuation-Free, Adversarial-Tie-Safe
  BFPRT Linear Selection + Localized LPT for the Sparse Regime `m = n + r`, `1 ≤ r < n`
  (Lean 4.35.0-rc2, zero external dependencies, zero `sorry`).

  Proves:
    1. `selectSplitKeyFuel`: deterministic, valuation-free 5-tuple Median-of-Medians (BFPRT)
       returning a 3-way partition `(L, piv, R)` so that `|L|, |R| ≥ 3*floor((G-1)/2) + 2`
       deterministically even under all-equal non-consistent stateful adversarial ties,
       with exact linear query bound `≤ 45 * xs.length`.
    2. `runSparseSelectionLPT`: two linear selections (`m = n + r` and `n`) + binary-insertion
       sorting of the `r` tail items and `r` lightest anchors + `r`-step localized LPT via
       binary insertion over the `r` active bundles, achieving complete EFX₀ in at most
       `45 * (n + r) + 45 * n + 3 * r * ceilLog2 r` comparison queries (`O(n + r log(r + 1))`).
    3. `sparse_selection_lpt_correct` (over any `OrderedAddVal α`, incl. `Int` and exact `QVal`)
       and `sparse_selection_lpt_valuation_independent` (pure `[propext, Quot.sound]` replay
       determinism and `calls = trace.length`).
-/

import EFXQuery.TheoremESorted

namespace EFXQuery

/-! ## Section 1: Valuation-Free Single-Item & Bundle Comparisons and Multiset Helpers -/

/-- Query `v(x) ≤ v(y)` via the valuation-free `RawOracle` on singleton bundles. -/
def querySingle {m : Nat} {σ : Type} (orc : RawOracle m σ) (st : ExecState m σ)
    (x y : Fin m) : Bool × ExecState m σ :=
  queryRaw orc st ⟨[x], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
                  ⟨[y], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩

private theorem querySingle_sound {α : Type} [O : OrderedAddVal α] {m : Nat} {σ : Type}
    {v : Fin m → α} {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (st : ExecState m σ) (x y : Fin m) :
    let r := querySingle orc st x y
    r.2.calls = st.calls + 1 ∧
    (r.1 = true → O.le (v x) (v y)) ∧
    (r.1 = false → O.le (v y) (v x)) := by
  unfold querySingle queryRaw
  refine ⟨rfl, fun ht => ?_, fun hf => ?_⟩
  · have h := hsound.1 st.adv _ _ ht
    simpa [listVal, O.add_zero] using h
  · have h := hsound.2 st.adv _ _ hf
    simpa [listVal, O.add_zero] using h

/-- Count occurrences of `a` in a list of arbitrary `DecidableEq` type (for multiset conservation). -/
def countEq {A : Type} [DecidableEq A] (a : A) : List A → Nat
  | [] => 0
  | x :: rest => (if x = a then 1 else 0) + countEq a rest

private theorem countEq_append {A : Type} [DecidableEq A] (a : A) (xs ys : List A) :
    countEq a (xs ++ ys) = countEq a xs + countEq a ys := by
  induction xs with
  | nil => simp [countEq]
  | cons x rest ih => simp only [List.cons_append, countEq, ih]; omega

private theorem mem_iff_countEq_pos {A : Type} [DecidableEq A] {a : A} {xs : List A} :
    a ∈ xs ↔ 0 < countEq a xs := by
  induction xs with
  | nil => simp [countEq]
  | cons x rest ih =>
    simp only [List.mem_cons, countEq]
    by_cases h : x = a
    · subst h; simp; omega
    · simp [h, Ne.symm h, ih]

private theorem countEq_map_eq {A : Type} [DecidableEq A] {m : Nat} (keyOf : A → Fin m)
    (xs : List A) (g : Fin m) :
    countIn g (xs.map keyOf) = sumNat (xs.map (fun a => if keyOf a = g then 1 else 0)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, countIn, sumNat, ih]

private theorem countIn_of_countEq_perm {A : Type} [DecidableEq A] {m : Nat} (keyOf : A → Fin m)
    {xs ys : List A} (hperm : ∀ a, countEq a xs = countEq a ys) :
    ∀ g, countIn g (xs.map keyOf) = countIn g (ys.map keyOf) := by
  have haux : ∀ (U V : List A), (∀ a, countEq a U = countEq a V) →
      ∀ g, countIn g (U.map keyOf) = countIn g (V.map keyOf) := by
    intro U
    induction U with
    | nil =>
      intro V hp g
      cases V with
      | nil => rfl
      | cons b _ => have := hp b; simp [countEq] at this; omega
    | cons x rest ih =>
      intro V hp g
      have hxV : x ∈ V := mem_iff_countEq_pos.mpr (by have := hp x; simp [countEq] at this; omega)
      have her_cnt : ∀ a, countEq a (eraseOne x V) + (if x = a then 1 else 0) = countEq a V := by
        intro a
        clear ih hp
        induction V with
        | nil => cases hxV
        | cons b bs ihb =>
          unfold eraseOne
          by_cases hbx : b = x
          · subst hbx; simp only [↓reduceIte, countEq]; omega
          · have hxr : x ∈ bs := by cases hxV with | head => exact False.elim (hbx rfl) | tail _ h => exact h
            simp only [hbx, ↓reduceIte, countEq]
            have := ihb hxr; omega
      have hrest_perm : ∀ a, countEq a rest = countEq a (eraseOne x V) := fun a => by
        have h1 := hp a; have h2 := her_cnt a; simp only [countEq] at h1; omega
      have hsub := ih (eraseOne x V) hrest_perm g
      have hkey_er : countIn g ((eraseOne x V).map keyOf) + (if keyOf x = g then 1 else 0) = countIn g (V.map keyOf) := by
        clear ih hp hrest_perm hsub her_cnt
        induction V with
        | nil => cases hxV
        | cons b bs ihb =>
          unfold eraseOne
          by_cases hbx : b = x
          · subst hbx; simp only [↓reduceIte, List.map_cons, countIn]
            by_cases hkg : keyOf b = g <;> simp [hkg] <;> omega
          · have hxr : x ∈ bs := by cases hxV with | head => exact False.elim (hbx rfl) | tail _ h => exact h
            simp only [hbx, ↓reduceIte, List.map_cons, countIn]
            have := ihb hxr; omega
      simp only [List.map_cons, countIn]
      by_cases hkg : keyOf x = g <;> simp [hkg] at hkey_er ⊢ <;> omega
  exact haux xs ys hperm

/-- Pairwise weak-order invariant (ascending if `asc = true`, descending if `asc = false`). -/
def PairwiseOrd {α : Type} [O : OrderedAddVal α] {A : Type} (valOf : A → α) (asc : Bool) : List A → Prop
  | [] => True
  | x :: rest =>
    (∀ y ∈ rest, if asc then O.le (valOf x) (valOf y) else O.le (valOf y) (valOf x)) ∧
    PairwiseOrd valOf asc rest

private theorem pairwiseOrd_getElem {α : Type} [O : OrderedAddVal α] {A : Type}
    {valOf : A → α} {asc : Bool} {L : List A} (hord : PairwiseOrd valOf asc L)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j) :
    if asc then O.le (valOf (L[i]'hi)) (valOf (L[j]'hj))
    else O.le (valOf (L[j]'hj)) (valOf (L[i]'hi)) := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => cases asc <;> exact O.le_refl _
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hord.1 _ (List.getElem_mem (by simp at hj; omega))
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hord.2 (by simp at hi; omega) (by simp at hj; omega) (by omega)

private theorem pairwiseOrd_take_drop_insert {α : Type} [O : OrderedAddVal α] {A : Type}
    {valOf : A → α} {asc : Bool} {L : List A} (hord : PairwiseOrd valOf asc L)
    {x : A} {pos : Nat} (hpos : pos ≤ L.length)
    (hleft : ∀ j (hj : j < L.length), j < pos →
      if asc then O.le (valOf (L[j]'hj)) (valOf x) else O.le (valOf x) (valOf (L[j]'hj)))
    (hright : ∀ j (hj : j < L.length), pos ≤ j →
      if asc then O.le (valOf x) (valOf (L[j]'hj)) else O.le (valOf (L[j]'hj)) (valOf x)) :
    PairwiseOrd valOf asc (L.take pos ++ x :: L.drop pos) := by
  induction L generalizing pos with
  | nil =>
    have hp0 : pos = 0 := by simp at hpos; omega
    subst hp0; exact ⟨(fun _ h => by cases h), trivial⟩
  | cons a rest ih =>
    cases pos with
    | zero =>
      simp only [List.take_zero, List.nil_append, List.drop_zero]
      refine ⟨fun y hy => ?_, hord⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact hright j hj (Nat.zero_le j)
    | succ p' =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      refine ⟨fun y hy => ?_, ih hord.2 (by simp at hpos; omega)
        (fun j hj hjp => hleft (j + 1) (by simp; omega) (by omega))
        (fun j hj hjp => hright (j + 1) (by simp; omega) (by omega))⟩
      rcases List.mem_append.mp hy with hy1 | hy2
      · exact hord.1 y (List.mem_of_mem_take hy1)
      · rcases List.mem_cons.mp hy2 with rfl | hy3
        · exact hleft 0 (by simp) (Nat.zero_lt_succ p')
        · exact hord.1 y (List.mem_of_mem_drop hy3)

/-! ## Section 2: Adversarial-Tie-Safe Binary Insertion & Sorting for Arbitrary Keyed Items -/

/-- Valuation-free binary insertion of `x : A` (key `keyOf x : Fin m`) into `L : List A`.
    Maintains `PairwiseOrd (v ∘ keyOf) asc` under arbitrary non-consistent adversarial ties. -/
def binInsertKeyFuel {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m) (asc : Bool)
    (orc : RawOracle m σ) :
    Nat → ExecState m σ → List A → A → Nat → Nat → (List A × ExecState m σ)
  | 0, st, L, x, lo, _ => (L.take lo ++ x :: L.drop lo, st)
  | fuel + 1, st, L, x, lo, hi =>
    if _h : lo < hi then
      let mid := (lo + hi) / 2
      if hmid : mid < L.length then
        let (ans, st1) :=
          if asc then querySingle orc st (keyOf x) (keyOf (L[mid]'hmid))
          else querySingle orc st (keyOf (L[mid]'hmid)) (keyOf x)
        if ans then binInsertKeyFuel keyOf asc orc fuel st1 L x lo mid
        else binInsertKeyFuel keyOf asc orc fuel st1 L x (mid + 1) hi
      else (L.take lo ++ x :: L.drop lo, st)
    else (L.take lo ++ x :: L.drop lo, st)

def binInsertKeyRaw {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m) (asc : Bool)
    (orc : RawOracle m σ) (st : ExecState m σ) (L : List A) (x : A) : List A × ExecState m σ :=
  binInsertKeyFuel keyOf asc orc (ceilLog2 (L.length + 1)) st L x 0 L.length

private theorem countEq_take_drop_insert {A : Type} [DecidableEq A] (L : List A) (x : A) (pos : Nat) :
    ∀ a, countEq a (L.take pos ++ x :: L.drop pos) = countEq a (x :: L) := by
  intro a
  rw [countEq_append, countEq]
  have hsp : L.take pos ++ L.drop pos = L := List.take_append_drop pos L
  have hcnt : countEq a (L.take pos) + countEq a (L.drop pos) = countEq a L := by
    rw [← countEq_append, hsp]
  simp only [countEq]; omega

private theorem binInsertKeyFuel_spec {α : Type} [O : OrderedAddVal α] {A : Type} [DecidableEq A]
    {m : Nat} {σ : Type} {v : Fin m → α} {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (keyOf : A → Fin m) (asc : Bool) (L : List A) (x : A) (hord : PairwiseOrd (fun a => v (keyOf a)) asc L) :
    ∀ (fuel : Nat) (st : ExecState m σ) (lo hi : Nat),
      lo ≤ hi → hi ≤ L.length → hi - lo < 2 ^ fuel →
      (∀ j (hj : j < L.length), j < lo →
        if asc then O.le (v (keyOf (L[j]'hj))) (v (keyOf x)) else O.le (v (keyOf x)) (v (keyOf (L[j]'hj)))) →
      (∀ j (hj : j < L.length), hi ≤ j →
        if asc then O.le (v (keyOf x)) (v (keyOf (L[j]'hj))) else O.le (v (keyOf (L[j]'hj))) (v (keyOf x))) →
      let res := binInsertKeyFuel keyOf asc orc fuel st L x lo hi
      res.1.length = L.length + 1 ∧
      (∀ a, countEq a res.1 = countEq a (x :: L)) ∧
      PairwiseOrd (fun a => v (keyOf a)) asc res.1 ∧
      res.2.calls ≤ st.calls + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro st lo hi hlo hhi hpow hleft hright
    have heq : lo = hi := by simp at hpow; omega
    subst heq
    unfold binInsertKeyFuel
    refine ⟨by simp; omega, countEq_take_drop_insert L x lo,
            pairwiseOrd_take_drop_insert hord hhi hleft hright, Nat.le_refl _⟩
  | succ f ih =>
    intro st lo hi hlo hhi hpow hleft hright
    unfold binInsertKeyFuel
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      have hmid : (lo + hi) / 2 < L.length := by omega
      simp only [hmid, ↓reduceDIte]
      have hspanL : (lo + hi) / 2 - lo < 2 ^ f := by rw [Nat.pow_succ] at hpow; omega
      have hspanR : hi - ((lo + hi) / 2 + 1) < 2 ^ f := by rw [Nat.pow_succ] at hpow; omega
      cases asc with
      | true =>
        simp only [↓reduceIte]
        have hq := querySingle_sound hsound st (keyOf x) (keyOf (L[(lo + hi) / 2]'hmid))
        generalize hr : querySingle orc st (keyOf x) (keyOf (L[(lo + hi) / 2]'hmid)) = r at hq ⊢
        rcases r with ⟨ans, st1⟩; dsimp only at hq ⊢
        cases ans with
        | true =>
          simp only [↓reduceIte]
          have hxm : O.le (v (keyOf x)) (v (keyOf (L[(lo + hi) / 2]'hmid))) := hq.2.1 rfl
          have hsub := ih st1 lo ((lo + hi) / 2) (by omega) (by omega) hspanL hleft
            (fun j hj hjm => O.le_trans hxm (pairwiseOrd_getElem hord hmid hj hjm))
          exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hmx : O.le (v (keyOf (L[(lo + hi) / 2]'hmid))) (v (keyOf x)) := hq.2.2 rfl
          have hsub := ih st1 ((lo + hi) / 2 + 1) hi (by omega) hhi hspanR
            (fun j hj hjm => O.le_trans (pairwiseOrd_getElem hord hj hmid (by omega)) hmx) hright
          exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hq := querySingle_sound hsound st (keyOf (L[(lo + hi) / 2]'hmid)) (keyOf x)
        generalize hr : querySingle orc st (keyOf (L[(lo + hi) / 2]'hmid)) (keyOf x) = r at hq ⊢
        rcases r with ⟨ans, st1⟩; dsimp only at hq ⊢
        cases ans with
        | true =>
          simp only [↓reduceIte]
          have hmx : O.le (v (keyOf (L[(lo + hi) / 2]'hmid))) (v (keyOf x)) := hq.2.1 rfl
          have hsub := ih st1 lo ((lo + hi) / 2) (by omega) (by omega) hspanL hleft
            (fun j hj hjm => O.le_trans (pairwiseOrd_getElem hord hmid hj hjm) hmx)
          exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hxm : O.le (v (keyOf x)) (v (keyOf (L[(lo + hi) / 2]'hmid))) := hq.2.2 rfl
          have hsub := ih st1 ((lo + hi) / 2 + 1) hi (by omega) hhi hspanR
            (fun j hj hjm => O.le_trans hxm (pairwiseOrd_getElem hord hj hmid (by omega))) hright
          exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, by omega⟩
    · simp only [hlt, ↓reduceDIte]
      have heq : lo = hi := by omega
      subst heq
      refine ⟨by simp; omega, countEq_take_drop_insert L x lo,
              pairwiseOrd_take_drop_insert hord hhi hleft hright, by omega⟩

theorem binInsertKeyRaw_spec {α : Type} [O : OrderedAddVal α] {A : Type} [DecidableEq A]
    {m : Nat} {σ : Type} {v : Fin m → α} {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (keyOf : A → Fin m) (asc : Bool) (st : ExecState m σ) (L : List A) (x : A)
    (hord : PairwiseOrd (fun a => v (keyOf a)) asc L) :
    let res := binInsertKeyRaw keyOf asc orc st L x
    res.1.length = L.length + 1 ∧
    (∀ a, countEq a res.1 = countEq a (x :: L)) ∧
    PairwiseOrd (fun a => v (keyOf a)) asc res.1 ∧
    res.2.calls ≤ st.calls + ceilLog2 (L.length + 1) := by
  unfold binInsertKeyRaw
  exact binInsertKeyFuel_spec hsound keyOf asc L x hord (ceilLog2 (L.length + 1)) st 0 L.length
    (Nat.zero_le _) (Nat.le_refl _)
    (by have := le_two_pow_ceilLog2 (L.length + 1); omega)
    (fun _ _ h => by omega) (fun _ hj h => by omega)

/-- Binary-insertion sort of `xs : List A` by `keyOf`. -/
def binSortKeyAux {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m) (asc : Bool)
    (orc : RawOracle m σ) (st : ExecState m σ) (acc : List A) : List A → (List A × ExecState m σ)
  | [] => (acc, st)
  | x :: rest =>
    let (acc1, st1) := binInsertKeyRaw keyOf asc orc st acc x
    binSortKeyAux keyOf asc orc st1 acc1 rest

def binSortKeyRaw {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m) (asc : Bool)
    (orc : RawOracle m σ) (st : ExecState m σ) (xs : List A) : List A × ExecState m σ :=
  binSortKeyAux keyOf asc orc st [] xs

private theorem binSortKeyAux_spec {α : Type} [O : OrderedAddVal α] {A : Type} [DecidableEq A]
    {m : Nat} {σ : Type} {v : Fin m → α} {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (keyOf : A → Fin m) (asc : Bool) :
    ∀ (xs acc : List A) (st : ExecState m σ),
      PairwiseOrd (fun a => v (keyOf a)) asc acc →
      let res := binSortKeyAux keyOf asc orc st acc xs
      res.1.length = acc.length + xs.length ∧
      (∀ a, countEq a res.1 = countEq a acc + countEq a xs) ∧
      PairwiseOrd (fun a => v (keyOf a)) asc res.1 ∧
      res.2.calls ≤ st.calls + xs.length * ceilLog2 (acc.length + xs.length) := by
  intro xs
  induction xs with
  | nil =>
    intro acc st hord
    exact ⟨by simp [binSortKeyAux], fun a => by simp [binSortKeyAux, countEq], hord, by simp [binSortKeyAux]⟩
  | cons x rest ih =>
    intro acc st hord
    unfold binSortKeyAux
    have hins := binInsertKeyRaw_spec hsound keyOf asc st acc x hord
    generalize hr : binInsertKeyRaw keyOf asc orc st acc x = r at hins ⊢
    rcases r with ⟨acc1, st1⟩; dsimp only at hins ⊢
    have hsub := ih acc1 st1 hins.2.2.1
    refine ⟨by simp [hsub.1, hins.1]; omega, fun a => ?_, hsub.2.2.1, ?_⟩
    · rw [hsub.2.1 a, hins.2.1 a]; simp only [countEq]; omega
    · have hlen_eq : acc1.length + rest.length = acc.length + (x :: rest).length := by simp [hins.1]; omega
      have hmono : ceilLog2 (acc.length + 1) ≤ ceilLog2 (acc.length + (x :: rest).length) :=
        ceilLog2_mono (by simp)
      rw [hlen_eq] at hsub
      have hlen_c : (x :: rest).length = rest.length + 1 := rfl
      rw [hlen_c] at hmono hsub ⊢
      rw [Nat.succ_mul]
      have := hins.2.2.2; have := hsub.2.2.2; omega

private theorem binSortKeyRaw_spec {α : Type} [O : OrderedAddVal α] {A : Type} [DecidableEq A]
    {m : Nat} {σ : Type} {v : Fin m → α} {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (keyOf : A → Fin m) (asc : Bool) (st : ExecState m σ) (xs : List A) :
    let res := binSortKeyRaw keyOf asc orc st xs
    res.1.length = xs.length ∧
    (∀ a, countEq a res.1 = countEq a xs) ∧
    PairwiseOrd (fun a => v (keyOf a)) asc res.1 ∧
    res.2.calls ≤ st.calls + xs.length * ceilLog2 xs.length := by
  unfold binSortKeyRaw
  have h := binSortKeyAux_spec hsound keyOf asc xs [] st trivial
  simpa [countEq] using h

/-! ## Section 3: Valuation-Free 5-Tuple BFPRT Linear Selection Returning 3-Way Partition -/

/-- A sorted 5-tuple of items of type `A` with median `m2`. -/
structure Group5 (A : Type) where
  g0 : A
  g1 : A
  g2 : A
  g3 : A
  g4 : A
  deriving DecidableEq

/-- Sort a 5-tuple of elements into ascending order via `binSortKeyRaw` (`≤ 15` queries; in fact `≤ 8`). -/
def sortGroup5Raw {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m)
    (orc : RawOracle m σ) (st : ExecState m σ) (a b c d e : A) : Group5 A × ExecState m σ :=
  let (s1, st1) := binInsertKeyRaw keyOf true orc st [a] b
  let (s2, st2) := binInsertKeyRaw keyOf true orc st1 s1 c
  let (s3, st3) := binInsertKeyRaw keyOf true orc st2 s2 d
  let (s4, st4) := binInsertKeyRaw keyOf true orc st3 s3 e
  match s4 with
  | [x0, x1, x2, x3, x4] => (⟨x0, x1, x2, x3, x4⟩, st4)
  | _ => (⟨a, b, c, d, e⟩, st4)

private theorem sortGroup5Raw_spec {α : Type} [O : OrderedAddVal α] {A : Type} [DecidableEq A]
    {m : Nat} {σ : Type} {v : Fin m → α} {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (keyOf : A → Fin m) (st : ExecState m σ) (a b c d e : A) :
    let res := sortGroup5Raw keyOf orc st a b c d e
    let g := res.1
    (∀ x, countEq x [g.g0, g.g1, g.g2, g.g3, g.g4] = countEq x [a, b, c, d, e]) ∧
    O.le (v (keyOf g.g0)) (v (keyOf g.g2)) ∧
    O.le (v (keyOf g.g1)) (v (keyOf g.g2)) ∧
    O.le (v (keyOf g.g2)) (v (keyOf g.g3)) ∧
    O.le (v (keyOf g.g2)) (v (keyOf g.g4)) ∧
    res.2.calls ≤ st.calls + 8 := by
  unfold sortGroup5Raw
  have h0 : PairwiseOrd (fun x => v (keyOf x)) true [a] := ⟨(fun _ h => by cases h), trivial⟩
  have h1 := binInsertKeyRaw_spec hsound keyOf true st [a] b h0
  generalize hr1 : binInsertKeyRaw keyOf true orc st [a] b = r1 at h1 ⊢
  rcases r1 with ⟨s1, st1⟩; dsimp only at h1 ⊢
  have h2 := binInsertKeyRaw_spec hsound keyOf true st1 s1 c h1.2.2.1
  generalize hr2 : binInsertKeyRaw keyOf true orc st1 s1 c = r2 at h2 ⊢
  rcases r2 with ⟨s2, st2⟩; dsimp only at h2 ⊢
  have h3 := binInsertKeyRaw_spec hsound keyOf true st2 s2 d h2.2.2.1
  generalize hr3 : binInsertKeyRaw keyOf true orc st2 s2 d = r3 at h3 ⊢
  rcases r3 with ⟨s3, st3⟩; dsimp only at h3 ⊢
  have h4 := binInsertKeyRaw_spec hsound keyOf true st3 s3 e h3.2.2.1
  generalize hr4 : binInsertKeyRaw keyOf true orc st3 s3 e = r4 at h4 ⊢
  rcases r4 with ⟨s4, st4⟩; dsimp only at h4 ⊢
  have hlen1 : s1.length = 2 := by simpa using h1.1
  have hlen2 : s2.length = 3 := by simpa [hlen1] using h2.1
  have hlen3 : s3.length = 4 := by simpa [hlen2] using h3.1
  have hlen4 : s4.length = 5 := by simpa [hlen3] using h4.1
  have hc1 : ceilLog2 (([a] : List A).length + 1) = 1 := by simp [ceilLog2, ceilLog2Aux]
  have hc2 : ceilLog2 (s1.length + 1) = 2 := by rw [hlen1]; rfl
  have hc3 : ceilLog2 (s2.length + 1) = 2 := by rw [hlen2]; rfl
  have hc4 : ceilLog2 (s3.length + 1) = 3 := by rw [hlen3]; rfl
  cases s4 with
  | nil => simp at hlen4
  | cons x0 t1 => cases t1 with
    | nil => simp at hlen4
    | cons x1 t2 => cases t2 with
      | nil => simp at hlen4
      | cons x2 t3 => cases t3 with
        | nil => simp at hlen4
        | cons x3 t4 => cases t4 with
          | nil => simp at hlen4
          | cons x4 t5 => cases t5 with
            | cons _ _ => simp at hlen4
            | nil =>
              have hord := h4.2.2.1
              refine ⟨fun x => ?_, ?_, ?_, ?_, ?_, ?_⟩
              · have e4 := h4.2.1 x; have e3 := h3.2.1 x; have e2 := h2.2.1 x; have e1 := h1.2.1 x
                simp only [countEq] at e4 e3 e2 e1 ⊢; omega
              · exact hord.1 x2 (by simp)
              · exact hord.2.1 x2 (by simp)
              · exact hord.2.2.1 x3 (by simp)
              · exact hord.2.2.1 x4 (by simp)
              · dsimp only
                have c1 := h1.2.2.2; rw [hc1] at c1
                have c2 := h2.2.2.2; rw [hc2] at c2
                have c3 := h3.2.2.2; rw [hc3] at c3
                have c4 := h4.2.2.2; rw [hc4] at c4
                omega

/-- Partition `xs` into sorted 5-tuples plus a remainder of length `≤ 4`. -/
def makeSortedGroups5 {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m)
    (orc : RawOracle m σ) (st : ExecState m σ) : List A → (List (Group5 A) × List A × ExecState m σ)
  | a :: b :: c :: d :: e :: rest =>
    let (g, st1) := sortGroup5Raw keyOf orc st a b c d e
    let (gs, rem, st2) := makeSortedGroups5 keyOf orc st1 rest
    (g :: gs, rem, st2)
  | rem => ([], rem, st)

def flattenGroups5 {A : Type} : List (Group5 A) → List A
  | [] => []
  | g :: rest => g.g0 :: g.g1 :: g.g2 :: g.g3 :: g.g4 :: flattenGroups5 rest

private theorem makeSortedGroups5_spec {α : Type} [O : OrderedAddVal α] {A : Type} [DecidableEq A]
    {m : Nat} {σ : Type} {v : Fin m → α} {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (keyOf : A → Fin m) :
    ∀ (xs : List A) (st : ExecState m σ),
      let res := makeSortedGroups5 keyOf orc st xs
      let gs := res.1
      let rem := res.2.1
      let st' := res.2.2
      5 * gs.length + rem.length = xs.length ∧
      rem.length ≤ 4 ∧
      (∀ x, countEq x (flattenGroups5 gs) + countEq x rem = countEq x xs) ∧
      (∀ g ∈ gs, O.le (v (keyOf g.g0)) (v (keyOf g.g2)) ∧
                 O.le (v (keyOf g.g1)) (v (keyOf g.g2)) ∧
                 O.le (v (keyOf g.g2)) (v (keyOf g.g3)) ∧
                 O.le (v (keyOf g.g2)) (v (keyOf g.g4))) ∧
      st'.calls ≤ st.calls + 8 * gs.length := by
  intro xs
  -- Strong induction on `xs.length`
  have haux : ∀ (N : Nat) (xs : List A) (st : ExecState m σ), xs.length ≤ N →
      let res := makeSortedGroups5 keyOf orc st xs
      let gs := res.1
      let rem := res.2.1
      let st' := res.2.2
      5 * gs.length + rem.length = xs.length ∧
      rem.length ≤ 4 ∧
      (∀ x, countEq x (flattenGroups5 gs) + countEq x rem = countEq x xs) ∧
      (∀ g ∈ gs, O.le (v (keyOf g.g0)) (v (keyOf g.g2)) ∧
                 O.le (v (keyOf g.g1)) (v (keyOf g.g2)) ∧
                 O.le (v (keyOf g.g2)) (v (keyOf g.g3)) ∧
                 O.le (v (keyOf g.g2)) (v (keyOf g.g4))) ∧
      st'.calls ≤ st.calls + 8 * gs.length := by
    intro N
    induction N with
    | zero =>
      intro xs st hle
      cases xs with
      | nil => exact ⟨by simp [makeSortedGroups5], by simp [makeSortedGroups5],
                      (fun _ => by simp [makeSortedGroups5, flattenGroups5, countEq]),
                      (fun _ h => by cases h), by simp [makeSortedGroups5]⟩
      | cons _ _ => simp at hle
    | succ N ih =>
      intro xs st hle
      match xs with
      | a :: b :: c :: d :: e :: rest =>
        unfold makeSortedGroups5
        have hs5 := sortGroup5Raw_spec hsound keyOf st a b c d e
        generalize hr1 : sortGroup5Raw keyOf orc st a b c d e = r1 at hs5 ⊢
        rcases r1 with ⟨g, st1⟩; dsimp only at hs5 ⊢
        have hsub := ih rest st1 (by simp at hle; omega)
        generalize hr2 : makeSortedGroups5 keyOf orc st1 rest = r2 at hsub ⊢
        rcases r2 with ⟨gs, rem, st2⟩; dsimp only at hsub ⊢
        refine ⟨by simp at hsub ⊢; omega, hsub.2.1, fun x => ?_, fun g' hg' => ?_, ?_⟩
        · have h1 := hs5.1 x; have h2 := hsub.2.2.1 x
          simp only [flattenGroups5, countEq] at h1 h2 ⊢; omega
        · rcases List.mem_cons.mp hg' with rfl | hg''
          · exact ⟨hs5.2.1, hs5.2.2.1, hs5.2.2.2.1, hs5.2.2.2.2.1⟩
          · exact hsub.2.2.2.1 g' hg''
        · simp only [List.length_cons]
          have := hs5.2.2.2.2.2; have := hsub.2.2.2.2; omega
      | [] => exact ⟨by simp [makeSortedGroups5], by simp [makeSortedGroups5],
                     (fun _ => by simp [makeSortedGroups5, flattenGroups5, countEq]),
                     (fun _ h => by cases h), by simp [makeSortedGroups5]⟩
      | [a] => exact ⟨by simp [makeSortedGroups5], by simp [makeSortedGroups5],
                      (fun _ => by simp [makeSortedGroups5, flattenGroups5, countEq]),
                      (fun _ h => by cases h), by simp [makeSortedGroups5]⟩
      | [a, b] => exact ⟨by simp [makeSortedGroups5], by simp [makeSortedGroups5],
                         (fun _ => by simp [makeSortedGroups5, flattenGroups5, countEq]),
                         (fun _ h => by cases h), by simp [makeSortedGroups5]⟩
      | [a, b, c] => exact ⟨by simp [makeSortedGroups5], by simp [makeSortedGroups5],
                            (fun _ => by simp [makeSortedGroups5, flattenGroups5, countEq]),
                            (fun _ h => by cases h), by simp [makeSortedGroups5]⟩
      | [a, b, c, d] => exact ⟨by simp [makeSortedGroups5], by simp [makeSortedGroups5],
                               (fun _ => by simp [makeSortedGroups5, flattenGroups5, countEq]),
                               (fun _ h => by cases h), by simp [makeSortedGroups5]⟩
  exact fun st => haux xs.length xs st (Nat.le_refl _)

/-- Partition a list of elements against `piv` using 1 comparison each. -/
def partitionAgainstRaw {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m)
    (orc : RawOracle m σ) (st : ExecState m σ) (piv : A) : List A → (List A × List A × ExecState m σ)
  | [] => ([], [], st)
  | x :: rest =>
    let (ans, st1) := querySingle orc st (keyOf x) (keyOf piv)
    let (L, R, st2) := partitionAgainstRaw keyOf orc st1 piv rest
    if ans then (x :: L, R, st2) else (L, x :: R, st2)

private theorem partitionAgainstRaw_spec {α : Type} [O : OrderedAddVal α] {A : Type} [DecidableEq A]
    {m : Nat} {σ : Type} {v : Fin m → α} {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (keyOf : A → Fin m) (piv : A) :
    ∀ (xs : List A) (st : ExecState m σ),
      let res := partitionAgainstRaw keyOf orc st piv xs
      res.1.length + res.2.1.length = xs.length ∧
      (∀ a, countEq a res.1 + countEq a res.2.1 = countEq a xs) ∧
      (∀ x ∈ res.1, O.le (v (keyOf x)) (v (keyOf piv))) ∧
      (∀ y ∈ res.2.1, O.le (v (keyOf piv)) (v (keyOf y))) ∧
      res.2.2.calls = st.calls + xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro st; exact ⟨rfl, (fun _ => rfl), (fun _ h => by cases h), (fun _ h => by cases h), rfl⟩
  | cons x rest ih =>
    intro st
    unfold partitionAgainstRaw
    have hq := querySingle_sound hsound st (keyOf x) (keyOf piv)
    generalize hr1 : querySingle orc st (keyOf x) (keyOf piv) = r1 at hq ⊢
    rcases r1 with ⟨ans, st1⟩; dsimp only at hq ⊢
    have hsub := ih st1
    generalize hr2 : partitionAgainstRaw keyOf orc st1 piv rest = r2 at hsub ⊢
    rcases r2 with ⟨L, R, st2⟩; dsimp only at hsub ⊢
    cases ans with
    | true =>
      simp only [↓reduceIte]
      refine ⟨by simp; omega, (fun a => by simp only [countEq]; have := hsub.2.1 a; omega),
              fun u hu => ?_, hsub.2.2.2.1, by simp; omega⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hq.2.1 rfl
      · exact hsub.2.2.1 u hu'
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp; omega, (fun a => by simp only [countEq]; have := hsub.2.1 a; omega),
              hsub.2.2.1, fun u hu => ?_, by simp; omega⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hq.2.2 rfl
      · exact hsub.2.2.2.1 u hu'

/-- Given `lessGroups`, `pivGroup`, `greaterGroups`, and `rem`, build the guaranteed-balanced
    3-way partition `(L, pivGroup.g2, R)` using ONLY `2 * (lessGroups.length + greaterGroups.length) + rem.length` queries! -/
def partitionGroups5Raw {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m)
    (orc : RawOracle m σ) (st : ExecState m σ)
    (lessGroups : List (Group5 A)) (pivGroup : Group5 A) (greaterGroups : List (Group5 A))
    (rem : List A) : List A × List A × ExecState m σ :=
  let piv := pivGroup.g2
  let guaranteedL := pivGroup.g0 :: pivGroup.g1 :: lessGroups.flatMap (fun g => [g.g0, g.g1, g.g2])
  let guaranteedR := pivGroup.g3 :: pivGroup.g4 :: greaterGroups.flatMap (fun g => [g.g2, g.g3, g.g4])
  let unknown := lessGroups.flatMap (fun g => [g.g3, g.g4]) ++ greaterGroups.flatMap (fun g => [g.g0, g.g1]) ++ rem
  let (uL, uR, st1) := partitionAgainstRaw keyOf orc st piv unknown
  (guaranteedL ++ uL, guaranteedR ++ uR, st1)

private theorem countEq_flatMap_split32 {A : Type} [DecidableEq A] (gs : List (Group5 A)) (a : A) :
    countEq a (gs.flatMap (fun g => [g.g0, g.g1, g.g2])) +
    countEq a (gs.flatMap (fun g => [g.g3, g.g4])) = countEq a (flattenGroups5 gs) := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, flattenGroups5, countEq]
    omega

private theorem countEq_flatMap_split23 {A : Type} [DecidableEq A] (gs : List (Group5 A)) (a : A) :
    countEq a (gs.flatMap (fun g => [g.g2, g.g3, g.g4])) +
    countEq a (gs.flatMap (fun g => [g.g0, g.g1])) = countEq a (flattenGroups5 gs) := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, flattenGroups5, countEq]
    omega

private theorem flatMap_len_3 {A : Type} (gs : List (Group5 A)) (f : Group5 A → List A)
    (hf : ∀ g, (f g).length = 3) : (gs.flatMap f).length = 3 * gs.length := by
  induction gs with
  | nil => simp
  | cons g rest ih => simp [List.flatMap_cons, hf g, ih]; omega

private theorem flatMap_len_2 {A : Type} (gs : List (Group5 A)) (f : Group5 A → List A)
    (hf : ∀ g, (f g).length = 2) : (gs.flatMap f).length = 2 * gs.length := by
  induction gs with
  | nil => simp
  | cons g rest ih => simp [List.flatMap_cons, hf g, ih]; omega

private theorem partitionGroups5Raw_spec {α : Type} [O : OrderedAddVal α] {A : Type} [DecidableEq A]
    {m : Nat} {σ : Type} {v : Fin m → α} {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (keyOf : A → Fin m) (st : ExecState m σ)
    (lessGroups : List (Group5 A)) (pivGroup : Group5 A) (greaterGroups : List (Group5 A)) (rem : List A)
    (hordL : ∀ g ∈ lessGroups, O.le (v (keyOf g.g0)) (v (keyOf g.g2)) ∧ O.le (v (keyOf g.g1)) (v (keyOf g.g2)) ∧
                               O.le (v (keyOf g.g2)) (v (keyOf pivGroup.g2)))
    (hordP : O.le (v (keyOf pivGroup.g0)) (v (keyOf pivGroup.g2)) ∧ O.le (v (keyOf pivGroup.g1)) (v (keyOf pivGroup.g2)) ∧
             O.le (v (keyOf pivGroup.g2)) (v (keyOf pivGroup.g3)) ∧ O.le (v (keyOf pivGroup.g2)) (v (keyOf pivGroup.g4)))
    (hordR : ∀ g ∈ greaterGroups, O.le (v (keyOf pivGroup.g2)) (v (keyOf g.g2)) ∧
                                  O.le (v (keyOf g.g2)) (v (keyOf g.g3)) ∧ O.le (v (keyOf g.g2)) (v (keyOf g.g4))) :
    let res := partitionGroups5Raw keyOf orc st lessGroups pivGroup greaterGroups rem
    let L := res.1
    let R := res.2.1
    let st' := res.2.2
    3 * lessGroups.length + 2 ≤ L.length ∧
    3 * greaterGroups.length + 2 ≤ R.length ∧
    (∀ a, countEq a L + (if pivGroup.g2 = a then 1 else 0) + countEq a R =
          countEq a (flattenGroups5 lessGroups) + countEq a (flattenGroups5 [pivGroup]) +
          countEq a (flattenGroups5 greaterGroups) + countEq a rem) ∧
    (∀ x ∈ L, O.le (v (keyOf x)) (v (keyOf pivGroup.g2))) ∧
    (∀ y ∈ R, O.le (v (keyOf pivGroup.g2)) (v (keyOf y))) ∧
    st'.calls = st.calls + 2 * (lessGroups.length + greaterGroups.length) + rem.length := by
  unfold partitionGroups5Raw; dsimp only
  have hp := partitionAgainstRaw_spec hsound keyOf pivGroup.g2
    (lessGroups.flatMap (fun g => [g.g3, g.g4]) ++ greaterGroups.flatMap (fun g => [g.g0, g.g1]) ++ rem) st
  generalize hr : partitionAgainstRaw keyOf orc st pivGroup.g2
    (lessGroups.flatMap (fun g => [g.g3, g.g4]) ++ greaterGroups.flatMap (fun g => [g.g0, g.g1]) ++ rem) = r at hp ⊢
  rcases r with ⟨uL, uR, st1⟩; dsimp only at hp ⊢
  have hlen3L := flatMap_len_3 lessGroups (fun g => [g.g0, g.g1, g.g2]) (fun _ => rfl)
  have hlen3R := flatMap_len_3 greaterGroups (fun g => [g.g2, g.g3, g.g4]) (fun _ => rfl)
  have hlen2L := flatMap_len_2 lessGroups (fun g => [g.g3, g.g4]) (fun _ => rfl)
  have hlen2R := flatMap_len_2 greaterGroups (fun g => [g.g0, g.g1]) (fun _ => rfl)
  have hunk_len : (lessGroups.flatMap (fun g => [g.g3, g.g4]) ++ greaterGroups.flatMap (fun g => [g.g0, g.g1]) ++ rem).length =
      2 * (lessGroups.length + greaterGroups.length) + rem.length := by
    rw [List.length_append, List.length_append, hlen2L, hlen2R]; omega
  refine ⟨by simp [hlen3L], by simp [hlen3R], fun a => ?_, fun x hx => ?_, fun y hy => ?_, by have := hp.2.2.2.2; omega⟩
  · have hcu := hp.2.1 a
    have h1 := countEq_flatMap_split32 lessGroups a
    have h2 := countEq_flatMap_split23 greaterGroups a
    simp only [countEq_append, flattenGroups5, countEq] at h1 h2 hcu ⊢
    omega
  · rcases List.mem_append.mp hx with hx1 | hx2
    · rcases List.mem_cons.mp hx1 with rfl | hx1'
      · exact hordP.1
      · rcases List.mem_cons.mp hx1' with rfl | hx1''
        · exact hordP.2.1
        · obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hx1''
          have hgl := hordL g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxg
          rcases hxg with rfl | rfl | rfl
          · exact O.le_trans hgl.1 hgl.2.2
          · exact O.le_trans hgl.2.1 hgl.2.2
          · exact hgl.2.2
    · exact hp.2.2.1 x hx2
  · rcases List.mem_append.mp hy with hy1 | hy2
    · rcases List.mem_cons.mp hy1 with rfl | hy1'
      · exact hordP.2.2.1
      · rcases List.mem_cons.mp hy1' with rfl | hy1''
        · exact hordP.2.2.2
        · obtain ⟨g, hg, hyg⟩ := List.mem_flatMap.mp hy1''
          have hgr := hordR g hg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hyg
          rcases hyg with rfl | rfl | rfl
          · exact hgr.1
          · exact O.le_trans hgr.1 hgr.2.1
          · exact O.le_trans hgr.1 hgr.2.2
    · exact hp.2.2.2.1 y hy2

/-- **Valuation-Free, Adversarial-Tie-Safe BFPRT Linear Selection Returning 3-Way Partition**:
    Given `xs : List A` with `idx < xs.length` and `fuel ≥ xs.length`, returns `((L, piv, R), st')`
    with `L.length = idx`, exact multiset preservation, `∀ x ∈ L, v x ≤ v piv`, `∀ y ∈ R, v piv ≤ v y`,
    and total comparison queries `≤ 45 * xs.length`. -/
def selectSplitKeyFuel {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m) (dflt : A)
    (orc : RawOracle m σ) :
    Nat → ExecState m σ → List A → Nat → (List A × A × List A) × ExecState m σ
  | 0, st, xs, idx =>
    let (S, st1) := binSortKeyRaw keyOf true orc st xs
    match S.drop idx with
    | piv :: R => ((S.take idx, piv, R), st1)
    | [] => (([], dflt, []), st1)
  | fuel + 1, st, xs, idx =>
    if xs.length < 25 then
      let (S, st1) := binSortKeyRaw keyOf true orc st xs
      match S.drop idx with
      | piv :: R => ((S.take idx, piv, R), st1)
      | [] => (([], dflt, []), st1)
    else
      let (gs, rem, st1) := makeSortedGroups5 keyOf orc st xs
      let midIdx := (gs.length - 1) / 2
      let dfltG : Group5 A := ⟨dflt, dflt, dflt, dflt, dflt⟩
      let ((lessG, pivG, greaterG), st2) :=
        selectSplitKeyFuel (fun g : Group5 A => keyOf g.g2) dfltG orc fuel st1 gs midIdx
      let (L, R, st3) := partitionGroups5Raw keyOf orc st2 lessG pivG greaterG rem
      if idx < L.length then
        let ((L1, p1, R1), st4) := selectSplitKeyFuel keyOf dflt orc fuel st3 L idx
        ((L1, p1, R1 ++ pivG.g2 :: R), st4)
      else if idx = L.length then
        ((L, pivG.g2, R), st3)
      else
        let ((L2, p2, R2), st4) := selectSplitKeyFuel keyOf dflt orc fuel st3 R (idx - L.length - 1)
        ((L ++ pivG.g2 :: L2, p2, R2), st4)

private theorem countEq_sum_eq_length {A : Type} [DecidableEq A] {xs ys : List A}
    (hperm : ∀ a, countEq a xs = countEq a ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b _ => have := hperm b; simp [countEq] at this; omega
  | cons x rest ih =>
    have hxY : x ∈ ys := mem_iff_countEq_pos.mpr (by have := hperm x; simp [countEq] at this; omega)
    have her_cnt : ∀ a, countEq a (eraseOne x ys) + (if x = a then 1 else 0) = countEq a ys := by
      intro a
      clear ih hperm
      induction ys with
      | nil => cases hxY
      | cons b bs ihb =>
        unfold eraseOne
        by_cases hbx : b = x
        · subst hbx; simp only [↓reduceIte, countEq]; omega
        · have hxr : x ∈ bs := by cases hxY with | head => exact False.elim (hbx rfl) | tail _ h => exact h
          simp only [hbx, ↓reduceIte, countEq]; have := ihb hxr; omega
    have hrest : ∀ a, countEq a rest = countEq a (eraseOne x ys) := fun a => by
      have h1 := hperm a; have h2 := her_cnt a; simp only [countEq] at h1; omega
    have hlen_sub := ih hrest
    have hlen_er := eraseOne_length_of_mem hxY
    simp only [List.length_cons]; omega

private theorem flattenGroups5_perm {A : Type} [DecidableEq A] {gs1 gs2 : List (Group5 A)}
    (hperm : ∀ g, countEq g gs1 = countEq g gs2) :
    ∀ a, countEq a (flattenGroups5 gs1) = countEq a (flattenGroups5 gs2) := by
  induction gs1 generalizing gs2 with
  | nil =>
    cases gs2 with
    | nil => intro _; rfl
    | cons g _ => have := hperm g; simp [countEq] at this; omega
  | cons g rest ih =>
    intro a
    have hg2 : g ∈ gs2 := mem_iff_countEq_pos.mpr (by have := hperm g; simp [countEq] at this; omega)
    have her_cnt : ∀ x, countEq x (eraseOne g gs2) + (if g = x then 1 else 0) = countEq x gs2 := by
      intro x
      clear ih hperm
      induction gs2 with
      | nil => cases hg2
      | cons b bs ihb =>
        unfold eraseOne
        by_cases hbg : b = g
        · subst hbg; simp only [↓reduceIte, countEq]; omega
        · have hgr : g ∈ bs := by cases hg2 with | head => exact False.elim (hbg rfl) | tail _ h => exact h
          simp only [hbg, ↓reduceIte, countEq]; have := ihb hgr; omega
    have hflat_er : countEq a (flattenGroups5 (eraseOne g gs2)) + countEq a (flattenGroups5 [g]) =
        countEq a (flattenGroups5 gs2) := by
      clear ih hperm her_cnt
      induction gs2 with
      | nil => cases hg2
      | cons b bs ihb =>
        unfold eraseOne
        by_cases hbg : b = g
        · subst hbg; simp only [↓reduceIte, flattenGroups5, countEq]; omega
        · have hgr : g ∈ bs := by cases hg2 with | head => exact False.elim (hbg rfl) | tail _ h => exact h
          have hih := ihb hgr
          simp only [hbg, ↓reduceIte, flattenGroups5, countEq] at hih ⊢; omega
    have hsub := ih (gs2 := eraseOne g gs2) (fun x => by
      have h1 := hperm x; have h2 := her_cnt x
      by_cases hgx : g = x
      · subst hgx; simp only [↓reduceIte, countEq] at h1 h2 ⊢; omega
      · simp only [hgx, ↓reduceIte, countEq] at h1 h2 ⊢; omega) a
    rw [← hflat_er, ← hsub]
    simp only [flattenGroups5, countEq]; omega

private theorem binSort_split_spec {α : Type} [O : OrderedAddVal α] {A : Type} [DecidableEq A]
    {m : Nat} {σ : Type} {v : Fin m → α} {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (keyOf : A → Fin m) (dflt : A) (st : ExecState m σ) (xs : List A) (idx : Nat)
    (hidx : idx < xs.length) (hsmall : xs.length < 25) :
    let (S, st1) := binSortKeyRaw keyOf true orc st xs
    let res := match S.drop idx with | piv :: R => ((S.take idx, piv, R), st1) | [] => (([], dflt, []), st1)
    let L := res.1.1; let piv := res.1.2.1; let R := res.1.2.2
    L.length = idx ∧
    (∀ a, countEq a (L ++ piv :: R) = countEq a xs) ∧
    (∀ x ∈ L, O.le (v (keyOf x)) (v (keyOf piv))) ∧
    (∀ y ∈ R, O.le (v (keyOf piv)) (v (keyOf y))) ∧
    res.2.calls ≤ st.calls + 45 * xs.length := by
  have hs := binSortKeyRaw_spec hsound keyOf true st xs
  generalize hr : binSortKeyRaw keyOf true orc st xs = r at hs ⊢
  rcases r with ⟨S, st1⟩; dsimp only at hs ⊢
  have hSlen : S.length = xs.length := hs.1
  have hdrop_len : 0 < (S.drop idx).length := by rw [List.length_drop]; omega
  cases hdrop : S.drop idx with
  | nil => rw [hdrop] at hdrop_len; simp at hdrop_len
  | cons piv R =>
    dsimp only
    have hsp : S.take idx ++ piv :: R = S := by rw [← hdrop]; exact List.take_append_drop idx S
    have htake_len : (S.take idx).length = idx := by rw [List.length_take]; omega
    have hRlen : R.length + 1 = S.length - idx := by
      have hlen := congrArg List.length hdrop
      rw [List.length_drop] at hlen; simp only [List.length_cons] at hlen; omega
    have hpiv_get : S[idx]'(by omega) = piv := by
      have h0 : (S.drop idx)[0]'(by rw [hdrop]; simp) = S[idx + 0]'(by omega) := List.getElem_drop ..
      have h0' : (S.drop idx)[0]'(by rw [hdrop]; simp) = piv := by
        simp [hdrop]
      rw [← h0', h0]; simp
    refine ⟨htake_len, fun a => by rw [hsp]; exact hs.2.1 a, fun x hx => ?_, fun y hy => ?_, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hjlt : j < idx := by rw [htake_len] at hj; exact hj
      have hget : (S.take idx)[j]'hj = S[j]'(by omega) := List.getElem_take ..
      rw [hget, ← hpiv_get]
      exact pairwiseOrd_getElem hs.2.2.1 (by omega) (by omega) (by omega)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      have hget : R[j]'hj = S[idx + 1 + j]'(by omega) := by
        have h1 : (S.drop idx)[j + 1]'(by rw [hdrop]; simp; omega) = S[idx + (j + 1)]'(by omega) :=
          List.getElem_drop ..
        have h1' : (S.drop idx)[j + 1]'(by rw [hdrop]; simp; omega) = R[j]'hj := by
          simp [hdrop]
        rw [← h1', h1]; congr 1; omega
      rw [hget, ← hpiv_get]
      exact pairwiseOrd_getElem hs.2.2.1 (by omega) (by omega) (by omega)
    · have hc5 : ceilLog2 xs.length ≤ 5 := by
        have hmono := ceilLog2_mono (show xs.length ≤ 24 by omega)
        have h24 : ceilLog2 24 = 5 := rfl
        omega
      have hmul : xs.length * ceilLog2 xs.length ≤ xs.length * 5 := Nat.mul_le_mul_left xs.length hc5
      have hsc := hs.2.2.2
      omega

private theorem selectSplitKeyFuel_spec {α : Type} [O : OrderedAddVal α]
    {m : Nat} {σ : Type} {v : Fin m → α} {orc : RawOracle m σ} (hsound : OracleSound v orc) :
    ∀ (fuel : Nat) {A : Type} [DecidableEq A] (keyOf : A → Fin m) (dflt : A)
      (st : ExecState m σ) (xs : List A) (idx : Nat),
      xs.length ≤ fuel → idx < xs.length →
      let res := selectSplitKeyFuel keyOf dflt orc fuel st xs idx
      let L := res.1.1; let piv := res.1.2.1; let R := res.1.2.2
      L.length = idx ∧
      (∀ a, countEq a (L ++ piv :: R) = countEq a xs) ∧
      (∀ x ∈ L, O.le (v (keyOf x)) (v (keyOf piv))) ∧
      (∀ y ∈ R, O.le (v (keyOf piv)) (v (keyOf y))) ∧
      res.2.calls ≤ st.calls + 45 * xs.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro A _ keyOf dflt st xs idx hlen hidx; omega
  | succ f ih =>
    intro A _ keyOf dflt st xs idx hlen hidx
    unfold selectSplitKeyFuel
    by_cases hsmall : xs.length < 25
    · simp only [hsmall, ↓reduceIte]
      exact binSort_split_spec hsound keyOf dflt st xs idx hidx hsmall
    · simp only [hsmall, ↓reduceIte]
      have hge25 : 25 ≤ xs.length := by omega
      have hmk := makeSortedGroups5_spec hsound keyOf xs st
      generalize hr1 : makeSortedGroups5 keyOf orc st xs = r1 at hmk ⊢
      rcases r1 with ⟨gs, rem, st1⟩; dsimp only at hmk ⊢
      have hG5 : 5 ≤ gs.length := by omega
      have hG_lt : gs.length < xs.length := by omega
      let midIdx := (gs.length - 1) / 2
      have hmid_lt : midIdx < gs.length := by dsimp only [midIdx]; omega
      let dfltG : Group5 A := ⟨dflt, dflt, dflt, dflt, dflt⟩
      have hselG := ih (fun g : Group5 A => keyOf g.g2) dfltG st1 gs midIdx (by omega) hmid_lt
      generalize hr2 : selectSplitKeyFuel (fun g : Group5 A => keyOf g.g2) dfltG orc f st1 gs midIdx = r2 at hselG ⊢
      rcases r2 with ⟨⟨lessG, pivG, greaterG⟩, st2⟩; dsimp only at hselG ⊢
      -- Group membership transfer from `gs`
      have hmem_gs : ∀ g, g ∈ lessG ++ pivG :: greaterG → g ∈ gs := fun g hg =>
        mem_iff_countEq_pos.mpr (by rw [← hselG.2.1 g]; exact mem_iff_countEq_pos.mp hg)
      have hordL : ∀ g ∈ lessG, O.le (v (keyOf g.g0)) (v (keyOf g.g2)) ∧ O.le (v (keyOf g.g1)) (v (keyOf g.g2)) ∧
                                O.le (v (keyOf g.g2)) (v (keyOf pivG.g2)) := fun g hg => by
        have h1 := hmk.2.2.2.1 g (hmem_gs g (List.mem_append_left _ hg))
        exact ⟨h1.1, h1.2.1, hselG.2.2.1 g hg⟩
      have hordP := hmk.2.2.2.1 pivG (hmem_gs pivG (List.mem_append_right _ (List.mem_cons_self ..)))
      have hordR : ∀ g ∈ greaterG, O.le (v (keyOf pivG.g2)) (v (keyOf g.g2)) ∧
                                   O.le (v (keyOf g.g2)) (v (keyOf g.g3)) ∧ O.le (v (keyOf g.g2)) (v (keyOf g.g4)) := fun g hg => by
        have h1 := hmk.2.2.2.1 g (hmem_gs g (List.mem_append_right _ (List.mem_cons_of_mem _ hg)))
        exact ⟨hselG.2.2.2.1 g hg, h1.2.2.1, h1.2.2.2⟩
      have hpart := partitionGroups5Raw_spec hsound keyOf st2 lessG pivG greaterG rem hordL hordP hordR
      generalize hr3 : partitionGroups5Raw keyOf orc st2 lessG pivG greaterG rem = r3 at hpart ⊢
      rcases r3 with ⟨L, R, st3⟩; dsimp only at hpart ⊢
      -- Total multiset preservation for `(L, pivG.g2, R)`
      have hperm_LR : ∀ a, countEq a (L ++ pivG.g2 :: R) = countEq a xs := by
        intro a
        have hfl_eq := flattenGroups5_perm hselG.2.1 a
        have hfl_split : countEq a (flattenGroups5 (lessG ++ pivG :: greaterG)) =
            countEq a (flattenGroups5 lessG) + countEq a (flattenGroups5 [pivG]) + countEq a (flattenGroups5 greaterG) := by
          have hfl_app : ∀ (U V : List (Group5 A)), countEq a (flattenGroups5 (U ++ V)) =
              countEq a (flattenGroups5 U) + countEq a (flattenGroups5 V) := by
            intro U V
            induction U with
            | nil => simp [flattenGroups5, countEq]
            | cons u rest ihu => simp only [List.cons_append, flattenGroups5, countEq]; omega
          rw [hfl_app, show pivG :: greaterG = [pivG] ++ greaterG from rfl, hfl_app]; omega
        rw [countEq_append, countEq]
        have hp3 := hpart.2.2.1 a
        have hmk3 := hmk.2.2.1 a
        omega
      have hlen_LR : L.length + 1 + R.length = xs.length := by
        have := countEq_sum_eq_length hperm_LR
        simp only [List.length_append, List.length_cons] at this; omega
      have hgs_len : lessG.length + 1 + greaterG.length = gs.length := by
        have := countEq_sum_eq_length hselG.2.1
        simp only [List.length_append, List.length_cons] at this; omega
      have hL_le : L.length ≤ xs.length - 3 * ((gs.length - 1) / 2) - 3 := by
        have h1 := hpart.2.1; have h2 := hselG.1; dsimp only [midIdx] at h2; omega
      have hR_le : R.length ≤ xs.length - 3 * ((gs.length - 1) / 2) - 3 := by
        have h1 := hpart.1; have h2 := hselG.1; dsimp only [midIdx] at h2; omega
      have hcalls3 : st3.calls ≤ st.calls + 55 * gs.length + 4 := by
        have := hmk.2.2.2.2; have := hselG.2.2.2.2; have := hpart.2.2.2.2.2; omega
      by_cases hltL : idx < L.length
      · simp only [hltL, ↓reduceIte]
        have hsub := ih keyOf dflt st3 L idx (by omega) hltL
        generalize hr4 : selectSplitKeyFuel keyOf dflt orc f st3 L idx = r4 at hsub ⊢
        rcases r4 with ⟨⟨L1, p1, R1⟩, st4⟩; dsimp only at hsub ⊢
        refine ⟨hsub.1, fun a => ?_, hsub.2.2.1, fun y hy => ?_, ?_⟩
        · have h1 := hsub.2.1 a; have h2 := hperm_LR a
          simp only [countEq_append, countEq] at h1 h2 ⊢; omega
        · rcases List.mem_append.mp hy with hy1 | hy2
          · exact hsub.2.2.2.1 y hy1
          · have hp1_in_L : p1 ∈ L := mem_iff_countEq_pos.mpr (by
              rw [← hsub.2.1 p1, countEq_append]; simp [countEq]; omega)
            have hp1_le : O.le (v (keyOf p1)) (v (keyOf pivG.g2)) := hpart.2.2.2.1 p1 hp1_in_L
            rcases List.mem_cons.mp hy2 with rfl | hy3
            · exact hp1_le
            · exact O.le_trans hp1_le (hpart.2.2.2.2.1 y hy3)
        · have := hsub.2.2.2.2; omega
      · by_cases heqL : idx = L.length
        · simp only [hltL, ↓reduceIte]; simp only [heqL, ↓reduceIte]
          exact ⟨trivial, hperm_LR, hpart.2.2.2.1, hpart.2.2.2.2.1, by have := hmk.1; have := hmk.2.1; omega⟩
        · simp only [hltL, ↓reduceIte]; simp only [heqL, ↓reduceIte]
          have hidxR : idx - L.length - 1 < R.length := by omega
          have hsub := ih keyOf dflt st3 R (idx - L.length - 1) (by omega) hidxR
          generalize hr4 : selectSplitKeyFuel keyOf dflt orc f st3 R (idx - L.length - 1) = r4 at hsub ⊢
          rcases r4 with ⟨⟨L2, p2, R2⟩, st4⟩; dsimp only at hsub ⊢
          refine ⟨by simp [hsub.1]; omega, fun a => ?_, fun x hx => ?_, hsub.2.2.2.1, ?_⟩
          · have h1 := hsub.2.1 a; have h2 := hperm_LR a
            simp only [countEq_append, countEq] at h1 h2 ⊢; omega
          · rcases List.mem_append.mp hx with hx1 | hx2
            · have hp2_in_R : p2 ∈ R := mem_iff_countEq_pos.mpr (by
                rw [← hsub.2.1 p2, countEq_append]; simp [countEq]; omega)
              exact O.le_trans (hpart.2.2.2.1 x hx1) (hpart.2.2.2.2.1 p2 hp2_in_R)
            · rcases List.mem_cons.mp hx2 with rfl | hx3
              · have hp2_in_R : p2 ∈ R := mem_iff_countEq_pos.mpr (by
                  rw [← hsub.2.1 p2, countEq_append]; simp [countEq]; omega)
                exact hpart.2.2.2.2.1 p2 hp2_in_R
              · exact hsub.2.2.1 x hx3
          · have := hsub.2.2.2.2; omega

/-! ## Section 4: Localized LPT Over the `r` Lightest Anchors & Complete EFX₀ Proof -/

/-- Valuation-free binary insertion of a `ValidBundle m` into a non-decreasing list of `ValidBundle m`. -/
def binInsertBundleFuel {m : Nat} {σ : Type} (orc : RawOracle m σ) :
    Nat → ExecState m σ → List (ValidBundle m) → ValidBundle m → Nat → Nat →
    (List (ValidBundle m) × ExecState m σ)
  | 0, st, L, B, lo, _ => (L.take lo ++ B :: L.drop lo, st)
  | fuel + 1, st, L, B, lo, hi =>
    if _h : lo < hi then
      let mid := (lo + hi) / 2
      if hmid : mid < L.length then
        let (ans, st1) := queryRaw orc st B (L[mid]'hmid)
        if ans then binInsertBundleFuel orc fuel st1 L B lo mid
        else binInsertBundleFuel orc fuel st1 L B (mid + 1) hi
      else (L.take lo ++ B :: L.drop lo, st)
    else (L.take lo ++ B :: L.drop lo, st)

def binInsertBundleRaw {m : Nat} {σ : Type} (orc : RawOracle m σ) (st : ExecState m σ)
    (L : List (ValidBundle m)) (B : ValidBundle m) : List (ValidBundle m) × ExecState m σ :=
  binInsertBundleFuel orc (ceilLog2 (L.length + 1)) st L B 0 L.length

private theorem binInsertBundleFuel_spec {α : Type} [O : OrderedAddVal α] {m : Nat} {σ : Type}
    {v : Fin m → α} {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (L : List (ValidBundle m)) (B : ValidBundle m)
    (hord : PairwiseOrd (fun X : ValidBundle m => listVal v X.items) true L) :
    ∀ (fuel : Nat) (st : ExecState m σ) (lo hi : Nat),
      lo ≤ hi → hi ≤ L.length → hi - lo < 2 ^ fuel →
      (∀ j (hj : j < L.length), j < lo → O.le (listVal v (L[j]'hj).items) (listVal v B.items)) →
      (∀ j (hj : j < L.length), hi ≤ j → O.le (listVal v B.items) (listVal v (L[j]'hj).items)) →
      let res := binInsertBundleFuel orc fuel st L B lo hi
      res.1.length = L.length + 1 ∧
      (∀ X, X ∈ res.1 ↔ X = B ∨ X ∈ L) ∧
      (∀ g : Fin m, sumNat (res.1.map (fun X => countIn g X.items)) = countIn g B.items + sumNat (L.map (fun X => countIn g X.items))) ∧
      (res.1.filter (fun X => decide (X.items.length = 1))).length =
        (if B.items.length = 1 then 1 else 0) + (L.filter (fun X => decide (X.items.length = 1))).length ∧
      PairwiseOrd (fun X : ValidBundle m => listVal v X.items) true res.1 ∧
      res.2.calls ≤ st.calls + fuel := by
  have hret : ∀ (pos : Nat) (hpos : pos ≤ L.length)
      (hl : ∀ j (hj : j < L.length), j < pos → O.le (listVal v (L[j]'hj).items) (listVal v B.items))
      (hr : ∀ j (hj : j < L.length), pos ≤ j → O.le (listVal v B.items) (listVal v (L[j]'hj).items)),
      let out := L.take pos ++ B :: L.drop pos
      out.length = L.length + 1 ∧
      (∀ X, X ∈ out ↔ X = B ∨ X ∈ L) ∧
      (∀ g : Fin m, sumNat (out.map (fun X => countIn g X.items)) = countIn g B.items + sumNat (L.map (fun X => countIn g X.items))) ∧
      (out.filter (fun X => decide (X.items.length = 1))).length =
        (if B.items.length = 1 then 1 else 0) + (L.filter (fun X => decide (X.items.length = 1))).length ∧
      PairwiseOrd (fun X : ValidBundle m => listVal v X.items) true out := by
    intro pos hpos hl hr
    have hsp := List.take_append_drop pos L
    refine ⟨by simp; omega, fun X => ?_, fun g => ?_, ?_, pairwiseOrd_take_drop_insert hord hpos hl hr⟩
    · simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (h1 | rfl | h2)
        · exact Or.inr (List.mem_of_mem_take h1)
        · exact Or.inl rfl
        · exact Or.inr (List.mem_of_mem_drop h2)
      · rintro (rfl | hL)
        · exact Or.inr (Or.inl rfl)
        · rw [← hsp, List.mem_append] at hL
          rcases hL with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
    · rw [List.map_append, sumNat_append, List.map_cons, sumNat_cons]
      have htot : sumNat ((L.take pos).map (fun X => countIn g X.items)) +
          sumNat ((L.drop pos).map (fun X => countIn g X.items)) = sumNat (L.map (fun X => countIn g X.items)) := by
        rw [← sumNat_append, ← List.map_append, hsp]
      omega
    · rw [List.filter_append, List.length_append, List.filter_cons]
      have htot : ((L.take pos).filter (fun X => decide (X.items.length = 1))).length +
          ((L.drop pos).filter (fun X => decide (X.items.length = 1))).length =
          (L.filter (fun X => decide (X.items.length = 1))).length := by
        rw [← List.length_append, ← List.filter_append, hsp]
      by_cases hb1 : B.items.length = 1 <;> simp [hb1] <;> omega
  intro fuel
  induction fuel with
  | zero =>
    intro st lo hi hlo hhi hpow hleft hright
    have heq : lo = hi := by simp at hpow; omega
    subst heq; unfold binInsertBundleFuel
    have h := hret lo hhi hleft hright
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, Nat.le_refl _⟩
  | succ f ih =>
    intro st lo hi hlo hhi hpow hleft hright
    unfold binInsertBundleFuel
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      have hmid : (lo + hi) / 2 < L.length := by omega
      simp only [hmid, ↓reduceDIte]
      have hspanL : (lo + hi) / 2 - lo < 2 ^ f := by rw [Nat.pow_succ] at hpow; omega
      have hspanR : hi - ((lo + hi) / 2 + 1) < 2 ^ f := by rw [Nat.pow_succ] at hpow; omega
      have hq1 := hsound.1 st.adv B (L[(lo + hi) / 2]'hmid)
      have hq2 := hsound.2 st.adv B (L[(lo + hi) / 2]'hmid)
      unfold queryRaw
      generalize hr : orc.raw st.adv B (L[(lo + hi) / 2]'hmid) = r at hq1 hq2 ⊢
      rcases r with ⟨ans, adv1⟩; dsimp only at hq1 hq2 ⊢
      cases ans with
      | true =>
        simp only [↓reduceIte]
        have hBm : O.le (listVal v B.items) (listVal v (L[(lo + hi) / 2]'hmid).items) := hq1 rfl
        have hsub := ih { adv := adv1, calls := st.calls + 1, trace := st.trace ++ [(B.items, (L[(lo + hi) / 2]'hmid).items, true)] }
          lo ((lo + hi) / 2) (by omega) (by omega) hspanL hleft
          (fun j hj hjm => O.le_trans hBm (pairwiseOrd_getElem hord hmid hj hjm))
        exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1, by dsimp at hsub; omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmB : O.le (listVal v (L[(lo + hi) / 2]'hmid).items) (listVal v B.items) := hq2 rfl
        have hsub := ih { adv := adv1, calls := st.calls + 1, trace := st.trace ++ [(B.items, (L[(lo + hi) / 2]'hmid).items, false)] }
          ((lo + hi) / 2 + 1) hi (by omega) hhi hspanR
          (fun j hj hjm => O.le_trans (pairwiseOrd_getElem hord hj hmid (by omega)) hmB) hright
        exact ⟨hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1, by dsimp at hsub; omega⟩
    · simp only [hlt, ↓reduceDIte]
      have heq : lo = hi := by omega
      subst heq
      have h := hret lo hhi hleft hright
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, by omega⟩

theorem binInsertBundleRaw_spec {α : Type} [O : OrderedAddVal α] {m : Nat} {σ : Type}
    {v : Fin m → α} {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (st : ExecState m σ) (L : List (ValidBundle m)) (B : ValidBundle m)
    (hord : PairwiseOrd (fun X : ValidBundle m => listVal v X.items) true L) :
    let res := binInsertBundleRaw orc st L B
    res.1.length = L.length + 1 ∧
    (∀ X, X ∈ res.1 ↔ X = B ∨ X ∈ L) ∧
    (∀ g : Fin m, sumNat (res.1.map (fun X => countIn g X.items)) = countIn g B.items + sumNat (L.map (fun X => countIn g X.items))) ∧
    (res.1.filter (fun X => decide (X.items.length = 1))).length =
      (if B.items.length = 1 then 1 else 0) + (L.filter (fun X => decide (X.items.length = 1))).length ∧
    PairwiseOrd (fun X : ValidBundle m => listVal v X.items) true res.1 ∧
    res.2.calls ≤ st.calls + ceilLog2 (L.length + 1) := by
  unfold binInsertBundleRaw
  exact binInsertBundleFuel_spec hsound L B hord (ceilLog2 (L.length + 1)) st 0 L.length
    (Nat.zero_le _) (Nat.le_refl _)
    (by have := le_two_pow_ceilLog2 (L.length + 1); omega)
    (fun _ _ h => by omega) (fun _ hj h => by omega)

/-- Append `t` to the minimum active bundle (front of `ord`) and re-insert into `ord.tail`. -/
def localLPTLoop {m : Nat} {σ : Type} (orc : RawOracle m σ) (st : ExecState m σ)
    (ord : List (ValidBundle m)) : List (Fin m) → (List (ValidBundle m) × ExecState m σ)
  | [] => (ord, st)
  | t :: rest =>
    match ord with
    | [] => ([], st)
    | B :: ordRest =>
      let B' : ValidBundle m :=
        if h : t ∈ B.items then B
        else ⟨t :: B.items, List.nodup_cons.mpr ⟨h, B.nodup⟩⟩
      let (ord1, st1) := binInsertBundleRaw orc st ordRest B'
      localLPTLoop orc st1 ord1 rest

private def sparseDflt {n r : Nat} (hr1 : 1 ≤ r) : Fin (n + r) := ⟨0, by omega⟩

/-- **Computable, Valuation-Free Sparse Selection + Localized LPT Algorithm** (`m = n + r`, `1 ≤ r < n`):
    1. Linear selection splits all `m` goods into `r` smallest (`tail`) and `n` largest (`anchors`).
    2. Linear selection splits `anchors` into `r` lightest (`lightA`) and `n - r` heaviest (`heavyA`).
    3. Binary-insertion sort puts `tail` in descending order and `lightA` in ascending order.
    4. `r`-step localized LPT inserts `tail` into `lightA` via binary insertion; `heavyA` remain singletons. -/
def runSparseSelectionLPT {n r : Nat} {σ : Type} (hr1 : 1 ≤ r) (_hrn : r < n)
    (orc : RawOracle (n + r) σ) (s0 : σ) : List (List (Fin (n + r))) × ExecState (n + r) σ :=
  let ((tail, a0, aRest), st1) :=
    selectSplitKeyFuel id (sparseDflt hr1) orc (n + r) (initExecState (m := n + r) s0) (allFin (n + r)) r
  let ((lightA, h0, hRest), st2) :=
    selectSplitKeyFuel id (sparseDflt hr1) orc n st1 (a0 :: aRest) r
  let (tailDesc, st3) := binSortKeyRaw id false orc st2 tail
  let (lightAsc, st4) := binSortKeyRaw id true orc st3 lightA
  let (finalOrd, st5) := localLPTLoop orc st4
    (lightAsc.map (fun a => ⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)) tailDesc
  (finalOrd.map ValidBundle.items ++ (h0 :: hRest).map (fun h => [h]), st5)

private theorem localLPTLoop_spec {α : Type} [O : OrderedAddVal α] {m : Nat} {σ : Type}
    {v : Fin m → α} (hv_nn : ∀ g, O.le O.zero (v g))
    {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (heavyA : List (Fin m)) (lightSet : List (Fin m))
    (hlight_le_heavy : ∀ a ∈ lightSet, ∀ h ∈ heavyA, O.le (v a) (v h)) :
    ∀ (ts : List (Fin m)) (ord : List (ValidBundle m)) (st : ExecState m σ),
      PairwiseOrd v false ts →
      PairwiseOrd (fun X : ValidBundle m => listVal v X.items) true ord →
      (∀ B ∈ ord, 1 ≤ B.items.length) →
      (∀ B ∈ ord, B.items.length = 1 → ∀ a ∈ B.items, a ∈ lightSet) →
      ts.length ≤ (ord.filter (fun X => decide (X.items.length = 1))).length →
      (∀ t ∈ ts, ∀ B ∈ ord, ∀ x ∈ B.items, O.le (v t) (v x)) →
      (∀ t ∈ ts, ∀ B ∈ ord, t ∉ B.items) →
      ts.Nodup →
      -- Every current bundle in `ord` is EFX0 against all bundles in `ord` and all `h ∈ heavyA`
      (∀ B ∈ ord, ∀ x ∈ B.items,
        (∀ C ∈ ord, O.le (O.sub (listVal v B.items) (v x)) (listVal v C.items)) ∧
        (∀ h ∈ heavyA, O.le (O.sub (listVal v B.items) (v x)) (v h))) →
      let res := localLPTLoop orc st ord ts
      res.1.length = ord.length ∧
      (∀ g : Fin m, sumNat (res.1.map (fun X => countIn g X.items)) = countIn g ts + sumNat (ord.map (fun X => countIn g X.items))) ∧
      (∀ B ∈ res.1, ∀ x ∈ B.items,
        (∀ C ∈ res.1, O.le (O.sub (listVal v B.items) (v x)) (listVal v C.items)) ∧
        (∀ h ∈ heavyA, O.le (O.sub (listVal v B.items) (v x)) (v h))) ∧
      res.2.calls ≤ st.calls + ts.length * ceilLog2 ord.length := by
  intro ts
  induction ts with
  | nil =>
    intro ord st _ _ _ _ _ _ _ _ hefx
    exact ⟨rfl, fun _ => by simp [localLPTLoop, countIn], hefx, by simp [localLPTLoop]⟩
  | cons t rest ih =>
    intro ord st hts_ord hord hnonempty hsing hcnt_ge ht_min ht_fresh hts_nd hefx
    rw [List.nodup_cons] at hts_nd
    cases ord with
    | nil => simp at hcnt_ge
    | cons B ordRest =>
      unfold localLPTLoop
      have ht_notB : t ∉ B.items := ht_fresh t (List.mem_cons_self ..) B (List.mem_cons_self ..)
      simp only [ht_notB, ↓reduceDIte]
      let B' : ValidBundle m := ⟨t :: B.items, List.nodup_cons.mpr ⟨ht_notB, B.nodup⟩⟩
      -- `B` is globally minimum among `B :: ordRest` AND against all `h ∈ heavyA`!
      have hB_le_ord : ∀ C ∈ (B :: ordRest), O.le (listVal v B.items) (listVal v C.items) := by
        intro C hC
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact O.le_refl _
        · exact hord.1 C hC'
      have hB_le_heavy : ∀ h ∈ heavyA, O.le (listVal v B.items) (v h) := by
        -- Since `ts.length ≥ 1`, there is some singleton bundle `S ∈ B :: ordRest`!
        have hpos : 0 < ((B :: ordRest).filter (fun X => decide (X.items.length = 1))).length := by simp at hcnt_ge; omega
        cases hfl : (B :: ordRest).filter (fun X => decide (X.items.length = 1)) with
        | nil => rw [hfl] at hpos; simp at hpos
        | cons S _ =>
          have hSm : S ∈ (B :: ordRest).filter (fun X => decide (X.items.length = 1)) := by rw [hfl]; exact List.mem_cons_self ..
          have hS_in := (List.mem_filter.mp hSm).1
          have hS_len1 : S.items.length = 1 := of_decide_eq_true (List.mem_filter.mp hSm).2
          cases hSi : S.items with
          | nil => rw [hSi] at hS_len1; simp at hS_len1
          | cons a tailS =>
            cases tailS with
            | cons _ _ => rw [hSi] at hS_len1; simp at hS_len1
            | nil =>
              have ha_light : a ∈ lightSet := hsing S hS_in hS_len1 a (by rw [hSi]; exact List.mem_cons_self ..)
              intro h hh
              have hBS := hB_le_ord S hS_in
              rw [hSi] at hBS; simp only [listVal, O.add_zero] at hBS
              exact O.le_trans hBS (hlight_le_heavy a ha_light h hh)
      -- Insert `B'` into `ordRest`
      have hins := binInsertBundleRaw_spec hsound st ordRest B' hord.2
      generalize hr : binInsertBundleRaw orc st ordRest B' = r at hins ⊢
      rcases r with ⟨ord1, st1⟩; dsimp only at hins ⊢
      -- Value of `B'` is `v t + listVal v B.items ≥ listVal v B.items`
      have hB'_val : listVal v B'.items = O.add (v t) (listVal v B.items) := rfl
      have hB_le_B' : O.le (listVal v B.items) (listVal v B'.items) := by
        rw [hB'_val, O.add_comm (v t)]
        have h1 := O.add_le_add_left (hv_nn t) (listVal v B.items)
        rwa [O.add_zero] at h1
      -- Helper: for any `x ∈ B'.items`, `v B' - v x ≤ v B`!
      have hB'_efx_B : ∀ x ∈ B'.items, O.le (O.sub (listVal v B'.items) (v x)) (listVal v B.items) := by
        intro x hx
        have htx : O.le (v t) (v x) := by
          rcases List.mem_cons.mp hx with rfl | hxB
          · exact O.le_refl _
          · exact ht_min t (List.mem_cons_self ..) B (List.mem_cons_self ..) x hxB
        -- `v B' - v x ≤ v B' - v t = v B` via `O.le_of_add_le_add_left`:
        -- `v t + (v B' - v x) ≤ v x + (v B' - v x) = v B' = v t + v B`!
        apply O.le_of_add_le_add_left (c := v t)
        have h1 : O.le (O.add (O.sub (listVal v B'.items) (v x)) (v t))
                       (O.add (O.sub (listVal v B'.items) (v x)) (v x)) :=
          O.add_le_add_left htx (O.sub (listVal v B'.items) (v x))
        rw [O.add_sub_cancel, O.add_comm] at h1
        rwa [← hB'_val]
      -- Verify all inductive hypotheses for `rest` and `ord1`!
      have hnonempty1 : ∀ X ∈ ord1, 1 ≤ X.items.length := by
        intro X hX
        rcases (hins.2.1 X).mp hX with rfl | hXrest
        · simp [B']
        · exact hnonempty X (List.mem_cons_of_mem _ hXrest)
      have hsing1 : ∀ X ∈ ord1, X.items.length = 1 → ∀ a ∈ X.items, a ∈ lightSet := by
        intro X hX hX1 a ha
        rcases (hins.2.1 X).mp hX with rfl | hXrest
        · have hBne := hnonempty B (List.mem_cons_self ..)
          dsimp only [B'] at hX1; simp only [List.length_cons] at hX1; omega
        · exact hsing X (List.mem_cons_of_mem _ hXrest) hX1 a ha
      -- Check `rest.length ≤ (ord1.filter (·.items.length == 1)).length`
      have hcnt1 : rest.length ≤ (ord1.filter (fun X => decide (X.items.length = 1))).length := by
        have h1 := hins.2.2.2.1
        simp only [List.filter_cons, List.length_cons] at hcnt_ge
        by_cases hB1 : B.items.length = 1
        · simp [hB1] at hcnt_ge; omega
        · simp [hB1] at hcnt_ge; omega
      have ht_min1 : ∀ u ∈ rest, ∀ X ∈ ord1, ∀ x ∈ X.items, O.le (v u) (v x) := by
        intro u hu X hX x hx
        rcases (hins.2.1 X).mp hX with rfl | hXrest
        · rcases List.mem_cons.mp hx with rfl | hxB
          · exact hts_ord.1 u hu
          · exact ht_min u (List.mem_cons_of_mem _ hu) B (List.mem_cons_self ..) x hxB
        · exact ht_min u (List.mem_cons_of_mem _ hu) X (List.mem_cons_of_mem _ hXrest) x hx
      have ht_fresh1 : ∀ u ∈ rest, ∀ X ∈ ord1, u ∉ X.items := by
        intro u hu X hX huX
        rcases (hins.2.1 X).mp hX with rfl | hXrest
        · rcases List.mem_cons.mp huX with rfl | huB
          · exact hts_nd.1 hu
          · exact ht_fresh u (List.mem_cons_of_mem _ hu) B (List.mem_cons_self ..) huB
        · exact ht_fresh u (List.mem_cons_of_mem _ hu) X (List.mem_cons_of_mem _ hXrest) huX
      have hefx1 : ∀ X ∈ ord1, ∀ x ∈ X.items,
          (∀ C ∈ ord1, O.le (O.sub (listVal v X.items) (v x)) (listVal v C.items)) ∧
          (∀ h ∈ heavyA, O.le (O.sub (listVal v X.items) (v x)) (v h)) := by
        intro X hX x hx
        rcases (hins.2.1 X).mp hX with rfl | hXrest
        · refine ⟨fun C hC => ?_, fun h hh => O.le_trans (hB'_efx_B x hx) (hB_le_heavy h hh)⟩
          rcases (hins.2.1 C).mp hC with rfl | hCrest
          · exact O.le_trans (hB'_efx_B x hx) hB_le_B'
          · exact O.le_trans (hB'_efx_B x hx) (hB_le_ord C (List.mem_cons_of_mem _ hCrest))
        · have hprev := hefx X (List.mem_cons_of_mem _ hXrest) x hx
          refine ⟨fun C hC => ?_, hprev.2⟩
          rcases (hins.2.1 C).mp hC with rfl | hCrest
          · exact O.le_trans (hprev.1 B (List.mem_cons_self ..)) hB_le_B'
          · exact hprev.1 C (List.mem_cons_of_mem _ hCrest)
      have hsub := ih ord1 st1 hts_ord.2 hins.2.2.2.2.1 hnonempty1 hsing1 hcnt1 ht_min1 ht_fresh1 hts_nd.2 hefx1
      refine ⟨by rw [hsub.1, hins.1]; simp, fun g => ?_, hsub.2.2.1, ?_⟩
      · rw [hsub.2.1 g, hins.2.2.1 g]
        simp only [B', List.map_cons, sumNat, countIn]; omega
      · have hlen_eq : ord1.length = (B :: ordRest).length := by rw [hins.1]; simp
        have hlen_r : ordRest.length + 1 = (B :: ordRest).length := by simp
        rw [hlen_eq] at hsub; rw [hlen_r] at hins
        have hlen_t : (t :: rest).length = rest.length + 1 := rfl
        rw [hlen_t, Nat.succ_mul]
        have := hins.2.2.2.2.2; have := hsub.2.2.2; omega

theorem listVal_nonneg_s {α : Type} [O : OrderedAddVal α] {m : Nat}
    {v : Fin m → α} (hv_nn : ∀ g, O.le O.zero (v g)) (B : List (Fin m)) :
    O.le O.zero (listVal v B) := by
  induction B with
  | nil => exact O.le_refl _
  | cons a rest ih =>
    simp only [listVal]
    have h1 := O.add_le_add_left (hv_nn a) (listVal v rest)
    rw [O.add_zero, O.add_comm] at h1
    exact O.le_trans ih h1

theorem sub_self_eq_zero_s {α : Type} [O : OrderedAddVal α] (x : α) : O.sub x x = O.zero := by
  have h1 : O.add (O.sub x x) x = O.add O.zero x := by
    rw [O.add_sub_cancel, O.add_comm O.zero, O.add_zero]
  have h2 := congrArg (fun z => O.sub z x) h1
  rwa [O.sub_add_cancel, O.sub_add_cancel] at h2

theorem countEq_eq_countIn_fin {m : Nat} (g : Fin m) (L : List (Fin m)) :
    countEq g L = countIn g L := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [countEq, countIn, ih]

theorem sparse_selection_lpt_correct {α : Type} [O : OrderedAddVal α] {n r : Nat} {σ : Type}
    (hr1 : 1 ≤ r) (hrn : r < n)
    (v : Fin (n + r) → α) (hv_nn : ∀ g, O.le O.zero (v g))
    (orc : RawOracle (n + r) σ) (hsound : OracleSound v orc) (s0 : σ) :
    let res := runSparseSelectionLPT hr1 hrn orc s0
    res.1.length = n ∧
    IsCertifiedKWitnessEF1Alloc v (n + r) res.1 ∧
    res.2.calls ≤ 45 * (n + r) + 45 * n + 3 * r * ceilLog2 r := by
  unfold runSparseSelectionLPT
  have hsel1 := selectSplitKeyFuel_spec hsound (n + r) id (sparseDflt hr1) (initExecState (m := n + r) s0) (allFin (n + r)) r
    (by rw [allFin_length]; exact Nat.le_refl _) (by rw [allFin_length]; omega)
  generalize hr_sel1 : selectSplitKeyFuel id (sparseDflt hr1) orc (n + r) (initExecState (m := n + r) s0) (allFin (n + r)) r = r1 at hsel1 ⊢
  rcases r1 with ⟨⟨tail, a0, aRest⟩, st1⟩; dsimp only at hsel1 ⊢
  have hlen_anc : (a0 :: aRest).length = n := by
    have h1 := countEq_sum_eq_length hsel1.2.1
    rw [allFin_length, List.length_append] at h1
    simp only [List.length_cons] at h1 ⊢; omega
  have hsel2 := selectSplitKeyFuel_spec hsound n id (sparseDflt hr1) st1 (a0 :: aRest) r (by omega) (by omega)
  generalize hr_sel2 : selectSplitKeyFuel id (sparseDflt hr1) orc n st1 (a0 :: aRest) r = r2 at hsel2 ⊢
  rcases r2 with ⟨⟨lightA, h0, hRest⟩, st2⟩; dsimp only at hsel2 ⊢
  have hlen_heavy : (h0 :: hRest).length = n - r := by
    have h1 := countEq_sum_eq_length hsel2.2.1
    rw [List.length_append] at h1
    have h2 := hsel2.1
    simp only [List.length_cons] at h1 hlen_anc ⊢; omega
  have hsortT := binSortKeyRaw_spec hsound id false st2 tail
  generalize hr_st : binSortKeyRaw id false orc st2 tail = r3 at hsortT ⊢
  rcases r3 with ⟨tailDesc, st3⟩; dsimp only at hsortT ⊢
  have hsortL := binSortKeyRaw_spec hsound id true st3 lightA
  generalize hr_sl : binSortKeyRaw id true orc st3 lightA = r4 at hsortL ⊢
  rcases r4 with ⟨lightAsc, st4⟩; dsimp only at hsortL ⊢
  -- Global count conservation across `tailDesc`, `lightAsc`, and `h0 :: hRest`:
  have htot_cnt : ∀ g : Fin (n + r), countIn g tailDesc + countIn g lightAsc + countIn g (h0 :: hRest) = 1 := by
    intro g
    have h1 := hsel1.2.1 g; have h2 := hsel2.2.1 g
    have h3 := hsortT.2.1 g; have h4 := hsortL.2.1 g
    rw [countEq_append] at h1 h2
    rw [countEq_eq_countIn_fin] at h1 h2 h3 h4
    rw [countEq_eq_countIn_fin, countEq_eq_countIn_fin] at h1 h2
    rw [countEq_eq_countIn_fin] at h3 h4
    have hall := countIn_allFin (n + r) g
    omega
  have htail_nd : tailDesc.Nodup := nodup_of_countIn_le_one (fun g => by have := htot_cnt g; omega)
  -- Order relations: `tailDesc ≤ a0 :: aRest` and `lightAsc ≤ h0 :: hRest`
  have htail_le_anc : ∀ t ∈ tailDesc, ∀ a ∈ (a0 :: aRest), O.le (v t) (v a) := by
    intro t ht a ha
    have ht1 : t ∈ tail := mem_iff_countEq_pos.mpr (by rw [← hsortT.2.1 t]; exact mem_iff_countEq_pos.mp ht)
    have ht_le := hsel1.2.2.1 t ht1
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ht_le
    · exact O.le_trans ht_le (hsel1.2.2.2.1 a ha')
  have hlight_le_heavy : ∀ a ∈ lightAsc, ∀ h ∈ (h0 :: hRest), O.le (v a) (v h) := by
    intro a ha h hh
    have ha1 : a ∈ lightA := mem_iff_countEq_pos.mpr (by rw [← hsortL.2.1 a]; exact mem_iff_countEq_pos.mp ha)
    have ha_le := hsel2.2.2.1 a ha1
    rcases List.mem_cons.mp hh with rfl | hh'
    · exact ha_le
    · exact O.le_trans ha_le (hsel2.2.2.2.1 h hh')
  have hinit_ord : PairwiseOrd (fun X : ValidBundle (n + r) => listVal v X.items) true
      (lightAsc.map (fun a => ⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)) := by
    have haux : ∀ (L : List (Fin (n + r))), PairwiseOrd v true L →
        PairwiseOrd (fun X : ValidBundle (n + r) => listVal v X.items) true
          (L.map (fun a => ⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)) := by
      intro L hL
      induction L with
      | nil => trivial
      | cons a rest ih =>
        refine ⟨fun Y hY => ?_, ih hL.2⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hY
        simpa [listVal, O.add_zero] using hL.1 b hb
    exact haux lightAsc hsortL.2.2.1
  have hinit_ne : ∀ B ∈ (lightAsc.map (fun a => (⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩ : ValidBundle (n + r)))), 1 ≤ B.items.length := by
    intro B hB; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hB; simp
  have hinit_sing : ∀ B ∈ (lightAsc.map (fun a => (⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩ : ValidBundle (n + r)))), B.items.length = 1 → ∀ a ∈ B.items, a ∈ lightAsc := by
    intro B hB _ a ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hB
    rw [List.mem_singleton] at ha; subst ha; exact hx
  have hinit_flt : ((lightAsc.map (fun a => (⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩ : ValidBundle (n + r)))).filter (fun X => decide (X.items.length = 1))).length = r := by
    have hall : ∀ (L : List (Fin (n + r))),
        (L.map (fun a => (⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩ : ValidBundle (n + r)))).filter
          (fun X => decide (X.items.length = 1)) =
        L.map (fun a => ⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩) := by
      intro L; induction L with | nil => rfl | cons a rest ih => simp [ih]
    rw [hall lightAsc]; simp [hsortL.1, hsel2.1]
  have hinit_tmin : ∀ t ∈ tailDesc, ∀ B ∈ (lightAsc.map (fun a => (⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩ : ValidBundle (n + r)))), ∀ x ∈ B.items, O.le (v t) (v x) := by
    intro t ht B hB x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hB
    rw [List.mem_singleton] at hx; subst hx
    have hx_anc : x ∈ (a0 :: aRest) := mem_iff_countEq_pos.mpr (by
      rw [← hsel2.2.1 x, countEq_append]
      have hx1 : x ∈ lightA := mem_iff_countEq_pos.mpr (by rw [← hsortL.2.1 x]; exact mem_iff_countEq_pos.mp ha)
      have := mem_iff_countEq_pos.mp hx1; omega)
    exact htail_le_anc t ht x hx_anc
  have hinit_fresh : ∀ t ∈ tailDesc, ∀ B ∈ (lightAsc.map (fun a => (⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩ : ValidBundle (n + r)))), t ∉ B.items := by
    intro t ht B hB htB
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hB
    rw [List.mem_singleton] at htB; subst htB
    have h1 := mem_iff_countIn_pos.mp ht
    have h2 := mem_iff_countIn_pos.mp ha
    have h3 := htot_cnt t; omega
  have hinit_efx : ∀ B ∈ (lightAsc.map (fun a => (⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩ : ValidBundle (n + r)))), ∀ x ∈ B.items,
      (∀ C ∈ (lightAsc.map (fun a => (⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩ : ValidBundle (n + r)))), O.le (O.sub (listVal v B.items) (v x)) (listVal v C.items)) ∧
      (∀ h ∈ (h0 :: hRest), O.le (O.sub (listVal v B.items) (v x)) (v h)) := by
    intro B hB x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hB
    rw [List.mem_singleton] at hx; subst hx
    have h0 : O.sub (listVal v [x]) (v x) = O.zero := by
      simp only [listVal, O.add_zero]; exact sub_self_eq_zero_s (v x)
    rw [h0]
    exact ⟨fun C _ => listVal_nonneg_s hv_nn C.items, fun h _ => hv_nn h⟩
  have hlpt := localLPTLoop_spec hv_nn hsound (h0 :: hRest) lightAsc hlight_le_heavy
    tailDesc (lightAsc.map (fun a => ⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)) st4
    hsortT.2.2.1 hinit_ord hinit_ne hinit_sing
    (by rw [hinit_flt, hsortT.1, hsel1.1]; exact Nat.le_refl r)
    hinit_tmin hinit_fresh htail_nd hinit_efx
  generalize hr_lpt : localLPTLoop orc st4 (lightAsc.map (fun a => ⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)) tailDesc = r5 at hlpt ⊢
  rcases r5 with ⟨finalOrd, st5⟩; dsimp only at hlpt ⊢
  have hinit_len : (lightAsc.map (fun a => (⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩ : ValidBundle (n + r)))).length = r := by
    simp [hsortL.1, hsel2.1]
  have hfinal_len : finalOrd.length = r := by rw [hlpt.1, hinit_len]
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [List.length_append, List.length_map, List.length_map, hfinal_len, hlen_heavy]; omega
  · intro g
    rw [List.map_append, sumNat_append, List.map_map, List.map_map]
    have h1 : sumNat (finalOrd.map (fun X => countIn g X.items)) =
        countIn g tailDesc + sumNat ((lightAsc.map (fun a => (⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩ : ValidBundle (n + r)))).map (fun X => countIn g X.items)) := hlpt.2.1 g
    have h2 : sumNat ((lightAsc.map (fun a => (⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩ : ValidBundle (n + r)))).map (fun X => countIn g X.items)) = countIn g lightAsc := by
      have haux : ∀ (L : List (Fin (n + r))),
          sumNat ((L.map (fun a => (⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩ : ValidBundle (n + r)))).map
            (fun X => countIn g X.items)) = countIn g L := by
        intro L; induction L with | nil => rfl | cons a rest ih =>
          simp only [List.map_cons, sumNat, countIn, ih]; omega
      exact haux lightAsc
    have h3 : sumNat ((h0 :: hRest).map (fun h => countIn g [h])) = countIn g (h0 :: hRest) := by
      have haux : ∀ (L : List (Fin (n + r))), sumNat (L.map (fun h => countIn g [h])) = countIn g L := by
        intro L; induction L with | nil => rfl | cons a rest ih =>
          simp only [List.map_cons, sumNat]; rw [ih]; simp only [countIn]; omega
      exact haux (h0 :: hRest)
    change sumNat (finalOrd.map (fun X => countIn g X.items)) + sumNat ((h0 :: hRest).map (fun h => countIn g [h])) = 1
    have htot := htot_cnt g; omega
  · intro B hB
    rcases List.mem_append.mp hB with hB1 | hB2
    · obtain ⟨X, _, rfl⟩ := List.mem_map.mp hB1; exact X.nodup
    · obtain ⟨h, _, rfl⟩ := List.mem_map.mp hB2; exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  · intro B hB C hC idx hidx _
    rcases List.mem_append.mp hB with hB1 | hB2
    · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hB1
      have hmem : X.items[idx]'hidx ∈ X.items := List.getElem_mem hidx
      have hefx := hlpt.2.2.1 X hX (X.items[idx]'hidx) hmem
      rcases List.mem_append.mp hC with hC1 | hC2
      · obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hC1; exact hefx.1 Y hY
      · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hC2
        simpa [listVal, O.add_zero] using hefx.2 h hh
    · obtain ⟨h, _, rfl⟩ := List.mem_map.mp hB2
      have hidx0 : idx = 0 := by simp at hidx; omega
      subst hidx0
      have h0 : O.sub (listVal v [h]) (v h) = O.zero := by
        simp only [listVal, O.add_zero]; exact sub_self_eq_zero_s (v h)
      simp only [List.getElem_cons_zero, h0]
      exact listVal_nonneg_s hv_nn C
  · -- Total query count: `≤ 45 * (n + r) + 45 * n + 3 * r * ceilLog2 r`
    have hc1 := hsel1.2.2.2.2; rw [allFin_length] at hc1
    have hc2 := hsel2.2.2.2.2; rw [hlen_anc] at hc2
    have hc3 := hsortT.2.2.2; rw [hsel1.1] at hc3
    have hc4 := hsortL.2.2.2; rw [hsel2.1] at hc4
    have hc5 := hlpt.2.2.2; rw [hsortT.1, hsel1.1, hinit_len] at hc5
    have hst0 : (initExecState (m := n + r) s0).calls = 0 := rfl
    have hmul3 : 3 * r * ceilLog2 r = r * ceilLog2 r + r * ceilLog2 r + r * ceilLog2 r := by
      rw [Nat.mul_assoc]; omega
    omega

/-! ## Section 5: Valuation-Independence & Exact Call Accounting (`[propext, Quot.sound]`) -/

private theorem querySingle_replay {m : Nat} {σ : Type} (orc : RawOracle m σ) (st : ExecState m σ)
    (x y : Fin m) :
    let r := querySingle orc st x y
    let ans := r.1
    r.2.calls = st.calls + 1 ∧
    r.2.trace.length = st.trace.length + 1 ∧
    (∀ suff, querySingle (replayOracle m) { adv := ans :: suff, calls := st.calls, trace := st.trace } x y =
             (ans, { adv := suff, calls := r.2.calls, trace := r.2.trace })) := by
  unfold querySingle queryRaw replayOracle
  refine ⟨rfl, by simp, fun suff => rfl⟩

/-- Every subroutine above calls ONLY `queryRaw` (via `querySingle` or `queryRaw`), so `calls = trace.length`
    and executing on `replayOracle` with the recorded answer stream reproduces the exact output, call count,
    and query trace independently of any hidden valuation `v`. -/
private theorem binInsertKeyFuel_replay {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m) (asc : Bool)
    (orc : RawOracle m σ) :
    ∀ (fuel : Nat) (st : ExecState m σ) (L : List A) (x : A) (lo hi : Nat),
      let r := binInsertKeyFuel keyOf asc orc fuel st L x lo hi
      ∃ newAns : List Bool,
        r.2.calls = st.calls + newAns.length ∧
        r.2.trace.length = st.trace.length + newAns.length ∧
        ∀ suff, binInsertKeyFuel keyOf asc (replayOracle m) fuel
                  { adv := newAns ++ suff, calls := st.calls, trace := st.trace } L x lo hi =
                (r.1, { adv := suff, calls := r.2.calls, trace := r.2.trace }) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st L x lo hi
    exact ⟨[], by simp [binInsertKeyFuel], by simp [binInsertKeyFuel], fun _ => rfl⟩
  | succ f ih =>
    intro st L x lo hi
    unfold binInsertKeyFuel
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      by_cases hmid : (lo + hi) / 2 < L.length
      · simp only [hmid, ↓reduceDIte]
        cases asc with
        | true =>
          simp only [↓reduceIte]
          have hq := querySingle_replay orc st (keyOf x) (keyOf (L[(lo + hi) / 2]'hmid))
          generalize hr : querySingle orc st (keyOf x) (keyOf (L[(lo + hi) / 2]'hmid)) = rq at hq ⊢
          rcases rq with ⟨ans, st1⟩; dsimp only at hq ⊢
          cases ans with
          | true =>
            simp only [↓reduceIte]
            obtain ⟨rest, hc, ht, hrep⟩ := ih st1 L x lo ((lo + hi) / 2)
            refine ⟨true :: rest, by simp [hc, hq.1]; omega, by simp [ht, hq.2.1]; omega, fun suff => ?_⟩
            simp only [List.cons_append]
            rw [hq.2.2 (rest ++ suff)]; exact hrep suff
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨rest, hc, ht, hrep⟩ := ih st1 L x ((lo + hi) / 2 + 1) hi
            refine ⟨false :: rest, by simp [hc, hq.1]; omega, by simp [ht, hq.2.1]; omega, fun suff => ?_⟩
            simp only [List.cons_append]
            rw [hq.2.2 (rest ++ suff)]; exact hrep suff
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hq := querySingle_replay orc st (keyOf (L[(lo + hi) / 2]'hmid)) (keyOf x)
          generalize hr : querySingle orc st (keyOf (L[(lo + hi) / 2]'hmid)) (keyOf x) = rq at hq ⊢
          rcases rq with ⟨ans, st1⟩; dsimp only at hq ⊢
          cases ans with
          | true =>
            simp only [↓reduceIte]
            obtain ⟨rest, hc, ht, hrep⟩ := ih st1 L x lo ((lo + hi) / 2)
            refine ⟨true :: rest, by simp [hc, hq.1]; omega, by simp [ht, hq.2.1]; omega, fun suff => ?_⟩
            simp only [List.cons_append]
            rw [hq.2.2 (rest ++ suff)]; exact hrep suff
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨rest, hc, ht, hrep⟩ := ih st1 L x ((lo + hi) / 2 + 1) hi
            refine ⟨false :: rest, by simp [hc, hq.1]; omega, by simp [ht, hq.2.1]; omega, fun suff => ?_⟩
            simp only [List.cons_append]
            rw [hq.2.2 (rest ++ suff)]; exact hrep suff
      · simp only [hmid, ↓reduceDIte]
        exact ⟨[], by simp, by simp, fun _ => rfl⟩
    · simp only [hlt, ↓reduceDIte]
      exact ⟨[], by simp, by simp, fun _ => rfl⟩

theorem binSortKeyAux_replay {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m) (asc : Bool)
    (orc : RawOracle m σ) :
    ∀ (xs acc : List A) (st : ExecState m σ),
      let r := binSortKeyAux keyOf asc orc st acc xs
      ∃ newAns : List Bool,
        r.2.calls = st.calls + newAns.length ∧
        r.2.trace.length = st.trace.length + newAns.length ∧
        ∀ suff, binSortKeyAux keyOf asc (replayOracle m)
                  { adv := newAns ++ suff, calls := st.calls, trace := st.trace } acc xs =
                (r.1, { adv := suff, calls := r.2.calls, trace := r.2.trace }) := by
  intro xs
  induction xs with
  | nil => intro acc st; exact ⟨[], by simp [binSortKeyAux], by simp [binSortKeyAux], fun _ => rfl⟩
  | cons x rest ih =>
    intro acc st
    unfold binSortKeyAux
    obtain ⟨a1, hc1, ht1, hr1⟩ := binInsertKeyFuel_replay keyOf asc orc (ceilLog2 (acc.length + 1)) st acc x 0 acc.length
    change ∃ newAns, _
    generalize h1 : binInsertKeyRaw keyOf asc orc st acc x = r1
    have h1' : binInsertKeyFuel keyOf asc orc (ceilLog2 (acc.length + 1)) st acc x 0 acc.length = r1 := h1
    rw [h1'] at hc1 ht1 hr1
    rcases r1 with ⟨acc1, st1⟩; dsimp only at hc1 ht1 hr1 ⊢
    obtain ⟨a2, hc2, ht2, hr2⟩ := ih acc1 st1
    refine ⟨a1 ++ a2, by simp [hc1, hc2]; omega, by simp [ht1, ht2]; omega, fun suff => ?_⟩
    rw [List.append_assoc]
    show (let (a, s) := binInsertKeyFuel keyOf asc (replayOracle m) (ceilLog2 (acc.length + 1))
                          { adv := a1 ++ (a2 ++ suff), calls := st.calls, trace := st.trace } acc x 0 acc.length
          binSortKeyAux keyOf asc (replayOracle m) s a rest) = _
    rw [hr1 (a2 ++ suff)]; exact hr2 suff

private theorem sortGroup5Raw_replay {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m)
    (orc : RawOracle m σ) (st : ExecState m σ) (a b c d e : A) :
    let r := sortGroup5Raw keyOf orc st a b c d e
    ∃ newAns : List Bool,
      r.2.calls = st.calls + newAns.length ∧
      r.2.trace.length = st.trace.length + newAns.length ∧
      ∀ suff, sortGroup5Raw keyOf (replayOracle m)
                { adv := newAns ++ suff, calls := st.calls, trace := st.trace } a b c d e =
              (r.1, { adv := suff, calls := r.2.calls, trace := r.2.trace }) := by
  unfold sortGroup5Raw
  obtain ⟨a1, hc1, ht1, hr1⟩ := binInsertKeyFuel_replay keyOf true orc (ceilLog2 (([a] : List A).length + 1)) st [a] b 0 ([a] : List A).length
  generalize h1 : binInsertKeyRaw keyOf true orc st [a] b = r1
  have h1' : binInsertKeyFuel keyOf true orc (ceilLog2 (([a] : List A).length + 1)) st [a] b 0 ([a] : List A).length = r1 := h1
  rw [h1'] at hc1 ht1 hr1; rcases r1 with ⟨s1, st1⟩; dsimp only at hc1 ht1 hr1 ⊢
  obtain ⟨a2, hc2, ht2, hr2⟩ := binInsertKeyFuel_replay keyOf true orc (ceilLog2 (s1.length + 1)) st1 s1 c 0 s1.length
  generalize h2 : binInsertKeyRaw keyOf true orc st1 s1 c = r2
  have h2' : binInsertKeyFuel keyOf true orc (ceilLog2 (s1.length + 1)) st1 s1 c 0 s1.length = r2 := h2
  rw [h2'] at hc2 ht2 hr2; rcases r2 with ⟨s2, st2⟩; dsimp only at hc2 ht2 hr2 ⊢
  obtain ⟨a3, hc3, ht3, hr3⟩ := binInsertKeyFuel_replay keyOf true orc (ceilLog2 (s2.length + 1)) st2 s2 d 0 s2.length
  generalize h3 : binInsertKeyRaw keyOf true orc st2 s2 d = r3
  have h3' : binInsertKeyFuel keyOf true orc (ceilLog2 (s2.length + 1)) st2 s2 d 0 s2.length = r3 := h3
  rw [h3'] at hc3 ht3 hr3; rcases r3 with ⟨s3, st3⟩; dsimp only at hc3 ht3 hr3 ⊢
  obtain ⟨a4, hc4, ht4, hr4⟩ := binInsertKeyFuel_replay keyOf true orc (ceilLog2 (s3.length + 1)) st3 s3 e 0 s3.length
  generalize h4 : binInsertKeyRaw keyOf true orc st3 s3 e = r4
  have h4' : binInsertKeyFuel keyOf true orc (ceilLog2 (s3.length + 1)) st3 s3 e 0 s3.length = r4 := h4
  rw [h4'] at hc4 ht4 hr4; rcases r4 with ⟨s4, st4⟩; dsimp only at hc4 ht4 hr4 ⊢
  refine ⟨a1 ++ a2 ++ a3 ++ a4, ?_, ?_, fun suff => ?_⟩
  · cases s4 with
    | nil => simp [hc1, hc2, hc3, hc4]; omega
    | cons _ t1 => cases t1 with
      | nil => simp [hc1, hc2, hc3, hc4]; omega
      | cons _ t2 => cases t2 with
        | nil => simp [hc1, hc2, hc3, hc4]; omega
        | cons _ t3 => cases t3 with
          | nil => simp [hc1, hc2, hc3, hc4]; omega
          | cons _ t4 => cases t4 with
            | nil => simp [hc1, hc2, hc3, hc4]; omega
            | cons _ t5 => cases t5 <;> (simp [hc1, hc2, hc3, hc4]; omega)
  · cases s4 with
    | nil => simp [ht1, ht2, ht3, ht4]; omega
    | cons _ t1 => cases t1 with
      | nil => simp [ht1, ht2, ht3, ht4]; omega
      | cons _ t2 => cases t2 with
        | nil => simp [ht1, ht2, ht3, ht4]; omega
        | cons _ t3 => cases t3 with
          | nil => simp [ht1, ht2, ht3, ht4]; omega
          | cons _ t4 => cases t4 with
            | nil => simp [ht1, ht2, ht3, ht4]; omega
            | cons _ t5 => cases t5 <;> (simp [ht1, ht2, ht3, ht4]; omega)
  · simp only [List.append_assoc]
    have step1 : binInsertKeyRaw keyOf true (replayOracle m) { adv := a1 ++ (a2 ++ (a3 ++ (a4 ++ suff))), calls := st.calls, trace := st.trace } [a] b =
                 (s1, { adv := a2 ++ (a3 ++ (a4 ++ suff)), calls := st1.calls, trace := st1.trace }) := hr1 _
    have step2 : binInsertKeyRaw keyOf true (replayOracle m) { adv := a2 ++ (a3 ++ (a4 ++ suff)), calls := st1.calls, trace := st1.trace } s1 c =
                 (s2, { adv := a3 ++ (a4 ++ suff), calls := st2.calls, trace := st2.trace }) := hr2 _
    have step3 : binInsertKeyRaw keyOf true (replayOracle m) { adv := a3 ++ (a4 ++ suff), calls := st2.calls, trace := st2.trace } s2 d =
                 (s3, { adv := a4 ++ suff, calls := st3.calls, trace := st3.trace }) := hr3 _
    have step4 : binInsertKeyRaw keyOf true (replayOracle m) { adv := a4 ++ suff, calls := st3.calls, trace := st3.trace } s3 e =
                 (s4, { adv := suff, calls := st4.calls, trace := st4.trace }) := hr4 _
    rw [step1, step2, step3, step4]
    cases s4 with
    | nil => rfl
    | cons _ t1 => cases t1 with
      | nil => rfl
      | cons _ t2 => cases t2 with
        | nil => rfl
        | cons _ t3 => cases t3 with
          | nil => rfl
          | cons _ t4 => cases t4 with
            | nil => rfl
            | cons _ t5 => cases t5 <;> rfl

private theorem makeSortedGroups5_replay {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m)
    (orc : RawOracle m σ) :
    ∀ (xs : List A) (st : ExecState m σ),
      let r := makeSortedGroups5 keyOf orc st xs
      ∃ newAns : List Bool,
        r.2.2.calls = st.calls + newAns.length ∧
        r.2.2.trace.length = st.trace.length + newAns.length ∧
        ∀ suff, makeSortedGroups5 keyOf (replayOracle m)
                  { adv := newAns ++ suff, calls := st.calls, trace := st.trace } xs =
                (r.1, r.2.1, { adv := suff, calls := r.2.2.calls, trace := r.2.2.trace }) := by
  have haux : ∀ (N : Nat) (xs : List A) (st : ExecState m σ), xs.length ≤ N →
      let r := makeSortedGroups5 keyOf orc st xs
      ∃ newAns : List Bool,
        r.2.2.calls = st.calls + newAns.length ∧
        r.2.2.trace.length = st.trace.length + newAns.length ∧
        ∀ suff, makeSortedGroups5 keyOf (replayOracle m)
                  { adv := newAns ++ suff, calls := st.calls, trace := st.trace } xs =
                (r.1, r.2.1, { adv := suff, calls := r.2.2.calls, trace := r.2.2.trace }) := by
    intro N
    induction N with
    | zero =>
      intro xs st hle
      cases xs with
      | nil => exact ⟨[], by simp [makeSortedGroups5], by simp [makeSortedGroups5], fun _ => rfl⟩
      | cons _ _ => simp at hle
    | succ N ih =>
      intro xs st hle
      match xs with
      | a :: b :: c :: d :: e :: rest =>
        unfold makeSortedGroups5
        obtain ⟨a1, hc1, ht1, hr1⟩ := sortGroup5Raw_replay keyOf orc st a b c d e
        generalize h1 : sortGroup5Raw keyOf orc st a b c d e = r1 at hc1 ht1 hr1 ⊢
        rcases r1 with ⟨g, st1⟩; dsimp only at hc1 ht1 hr1 ⊢
        obtain ⟨a2, hc2, ht2, hr2⟩ := ih rest st1 (by simp at hle; omega)
        generalize h2 : makeSortedGroups5 keyOf orc st1 rest = r2 at hc2 ht2 hr2 ⊢
        rcases r2 with ⟨gs, rem, st2⟩; dsimp only at hc2 ht2 hr2 ⊢
        refine ⟨a1 ++ a2, by simp [hc1, hc2]; omega, by simp [ht1, ht2]; omega, fun suff => ?_⟩
        rw [List.append_assoc, hr1 (a2 ++ suff), hr2 suff]
      | [] => exact ⟨[], by simp [makeSortedGroups5], by simp [makeSortedGroups5], fun _ => rfl⟩
      | [a] => exact ⟨[], by simp [makeSortedGroups5], by simp [makeSortedGroups5], fun _ => rfl⟩
      | [a, b] => exact ⟨[], by simp [makeSortedGroups5], by simp [makeSortedGroups5], fun _ => rfl⟩
      | [a, b, c] => exact ⟨[], by simp [makeSortedGroups5], by simp [makeSortedGroups5], fun _ => rfl⟩
      | [a, b, c, d] => exact ⟨[], by simp [makeSortedGroups5], by simp [makeSortedGroups5], fun _ => rfl⟩
  exact fun xs st => haux xs.length xs st (Nat.le_refl _)

private theorem partitionAgainstRaw_replay {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m)
    (orc : RawOracle m σ) (piv : A) :
    ∀ (xs : List A) (st : ExecState m σ),
      let r := partitionAgainstRaw keyOf orc st piv xs
      ∃ newAns : List Bool,
        r.2.2.calls = st.calls + newAns.length ∧
        r.2.2.trace.length = st.trace.length + newAns.length ∧
        ∀ suff, partitionAgainstRaw keyOf (replayOracle m)
                  { adv := newAns ++ suff, calls := st.calls, trace := st.trace } piv xs =
                (r.1, r.2.1, { adv := suff, calls := r.2.2.calls, trace := r.2.2.trace }) := by
  intro xs
  induction xs with
  | nil => intro st; exact ⟨[], by simp [partitionAgainstRaw], by simp [partitionAgainstRaw], fun _ => rfl⟩
  | cons x rest ih =>
    intro st
    unfold partitionAgainstRaw
    have hq := querySingle_replay orc st (keyOf x) (keyOf piv)
    generalize h1 : querySingle orc st (keyOf x) (keyOf piv) = r1 at hq ⊢
    rcases r1 with ⟨ans, st1⟩; dsimp only at hq ⊢
    obtain ⟨a2, hc2, ht2, hr2⟩ := ih st1
    generalize h2 : partitionAgainstRaw keyOf orc st1 piv rest = r2 at hc2 ht2 hr2 ⊢
    rcases r2 with ⟨L, R, st2⟩; dsimp only at hc2 ht2 hr2 ⊢
    refine ⟨ans :: a2, ?_, ?_, fun suff => ?_⟩
    · cases ans <;> (simp [hc2, hq.1]; omega)
    · cases ans <;> (simp [ht2, hq.2.1]; omega)
    · simp only [List.cons_append]
      rw [hq.2.2 (a2 ++ suff), hr2 suff]
      cases ans <;> rfl

private theorem partitionGroups5Raw_replay {A : Type} {m : Nat} {σ : Type} (keyOf : A → Fin m)
    (orc : RawOracle m σ) (lessG : List (Group5 A)) (pivG : Group5 A) (greaterG : List (Group5 A))
    (rem : List A) (st : ExecState m σ) :
    let r := partitionGroups5Raw keyOf orc st lessG pivG greaterG rem
    ∃ newAns : List Bool,
      r.2.2.calls = st.calls + newAns.length ∧
      r.2.2.trace.length = st.trace.length + newAns.length ∧
      ∀ suff, partitionGroups5Raw keyOf (replayOracle m)
                { adv := newAns ++ suff, calls := st.calls, trace := st.trace } lessG pivG greaterG rem =
              (r.1, r.2.1, { adv := suff, calls := r.2.2.calls, trace := r.2.2.trace }) := by
  unfold partitionGroups5Raw; dsimp only
  have hp := partitionAgainstRaw_replay keyOf orc pivG.g2
    (lessG.flatMap (fun g => [g.g3, g.g4]) ++ greaterG.flatMap (fun g => [g.g0, g.g1]) ++ rem) st
  generalize h1 : partitionAgainstRaw keyOf orc st pivG.g2
    (lessG.flatMap (fun g => [g.g3, g.g4]) ++ greaterG.flatMap (fun g => [g.g0, g.g1]) ++ rem) = r1 at hp ⊢
  rcases r1 with ⟨uL, uR, st1⟩; dsimp only at hp ⊢
  obtain ⟨a, hc, ht, hr⟩ := hp
  refine ⟨a, hc, ht, fun suff => ?_⟩
  rw [hr suff]

private theorem selectSplitKeyFuel_replay {m : Nat} {σ : Type} (orc : RawOracle m σ) :
    ∀ (fuel : Nat) {A : Type} (keyOf : A → Fin m) (dflt : A) (st : ExecState m σ) (xs : List A) (idx : Nat),
      let r := selectSplitKeyFuel keyOf dflt orc fuel st xs idx
      ∃ newAns : List Bool,
        r.2.calls = st.calls + newAns.length ∧
        r.2.trace.length = st.trace.length + newAns.length ∧
        ∀ suff, selectSplitKeyFuel keyOf dflt (replayOracle m) fuel
                  { adv := newAns ++ suff, calls := st.calls, trace := st.trace } xs idx =
                (r.1, { adv := suff, calls := r.2.calls, trace := r.2.trace }) := by
  intro fuel
  induction fuel with
  | zero =>
    intro A keyOf dflt st xs idx
    unfold selectSplitKeyFuel
    obtain ⟨a1, hc1, ht1, hr1⟩ := binSortKeyAux_replay keyOf true orc xs [] st
    generalize h1 : binSortKeyRaw keyOf true orc st xs = r1
    have h1' : binSortKeyAux keyOf true orc st [] xs = r1 := h1
    rw [h1'] at hc1 ht1 hr1; rcases r1 with ⟨S, st1⟩; dsimp only at hc1 ht1 hr1 ⊢
    refine ⟨a1, ?_, ?_, fun suff => ?_⟩
    · cases S.drop idx <;> exact hc1
    · cases S.drop idx <;> exact ht1
    · have step : binSortKeyRaw keyOf true (replayOracle m) { adv := a1 ++ suff, calls := st.calls, trace := st.trace } xs =
                  (S, { adv := suff, calls := st1.calls, trace := st1.trace }) := hr1 suff
      rw [step]
      cases S.drop idx <;> rfl
  | succ f ih =>
    intro A keyOf dflt st xs idx
    unfold selectSplitKeyFuel
    by_cases hsmall : xs.length < 25
    · simp only [hsmall, ↓reduceIte]
      obtain ⟨a1, hc1, ht1, hr1⟩ := binSortKeyAux_replay keyOf true orc xs [] st
      generalize h1 : binSortKeyRaw keyOf true orc st xs = r1
      have h1' : binSortKeyAux keyOf true orc st [] xs = r1 := h1
      rw [h1'] at hc1 ht1 hr1; rcases r1 with ⟨S, st1⟩; dsimp only at hc1 ht1 hr1 ⊢
      refine ⟨a1, ?_, ?_, fun suff => ?_⟩
      · cases S.drop idx <;> exact hc1
      · cases S.drop idx <;> exact ht1
      · have step : binSortKeyRaw keyOf true (replayOracle m) { adv := a1 ++ suff, calls := st.calls, trace := st.trace } xs =
                    (S, { adv := suff, calls := st1.calls, trace := st1.trace }) := hr1 suff
        rw [step]
        cases S.drop idx <;> rfl
    · simp only [hsmall, ↓reduceIte]
      obtain ⟨a1, hc1, ht1, hr1⟩ := makeSortedGroups5_replay keyOf orc xs st
      generalize h1 : makeSortedGroups5 keyOf orc st xs = r1 at hc1 ht1 hr1 ⊢
      rcases r1 with ⟨gs, rem, st1⟩; dsimp only at hc1 ht1 hr1 ⊢
      let dfltG : Group5 A := ⟨dflt, dflt, dflt, dflt, dflt⟩
      obtain ⟨a2, hc2, ht2, hr2⟩ := ih (fun g : Group5 A => keyOf g.g2) dfltG st1 gs ((gs.length - 1) / 2)
      generalize h2 : selectSplitKeyFuel (fun g : Group5 A => keyOf g.g2) dfltG orc f st1 gs ((gs.length - 1) / 2) = r2 at hc2 ht2 hr2 ⊢
      rcases r2 with ⟨⟨lessG, pivG, greaterG⟩, st2⟩; dsimp only at hc2 ht2 hr2 ⊢
      have hpart := partitionGroups5Raw_replay keyOf orc lessG pivG greaterG rem st2
      generalize h3 : partitionGroups5Raw keyOf orc st2 lessG pivG greaterG rem = r3 at hpart ⊢
      rcases r3 with ⟨L, R, st3⟩; dsimp only at hpart ⊢
      obtain ⟨a3, hc3, ht3, hr3⟩ := hpart
      by_cases hltL : idx < L.length
      · simp only [hltL, ↓reduceIte]
        have hsub4 := ih keyOf dflt st3 L idx
        generalize h4 : selectSplitKeyFuel keyOf dflt orc f st3 L idx = r4 at hsub4 ⊢
        rcases r4 with ⟨⟨L1, p1, R1⟩, st4⟩; dsimp only at hsub4 ⊢
        obtain ⟨a4, hc4, ht4, hr4⟩ := hsub4
        refine ⟨a1 ++ a2 ++ a3 ++ a4, by simp [hc1, hc2, hc3, hc4]; omega, by simp [ht1, ht2, ht3, ht4]; omega, fun suff => ?_⟩
        simp only [List.append_assoc]
        rw [hr1 _, hr2 _, hr3 _]; dsimp only
        simp only [hltL, ↓reduceIte]; exact congrArg (fun p => ((p.1.1, p.1.2.1, p.1.2.2 ++ pivG.g2 :: R), p.2)) (hr4 suff)
      · by_cases heqL : idx = L.length
        · simp only [hltL, ↓reduceIte]; simp only [heqL, ↓reduceIte]
          refine ⟨a1 ++ a2 ++ a3, by simp [hc1, hc2, hc3]; omega, by simp [ht1, ht2, ht3]; omega, fun suff => ?_⟩
          simp only [List.append_assoc]
          rw [hr1 _, hr2 _, hr3 suff]; simp [Nat.lt_irrefl]
        · simp only [hltL, ↓reduceIte]; simp only [heqL, ↓reduceIte]
          have hsub4 := ih keyOf dflt st3 R (idx - L.length - 1)
          generalize h4 : selectSplitKeyFuel keyOf dflt orc f st3 R (idx - L.length - 1) = r4 at hsub4 ⊢
          rcases r4 with ⟨⟨L2, p2, R2⟩, st4⟩; dsimp only at hsub4 ⊢
          obtain ⟨a4, hc4, ht4, hr4⟩ := hsub4
          refine ⟨a1 ++ a2 ++ a3 ++ a4, by simp [hc1, hc2, hc3, hc4]; omega, by simp [ht1, ht2, ht3, ht4]; omega, fun suff => ?_⟩
          simp only [List.append_assoc]
          rw [hr1 _, hr2 _, hr3 _]; dsimp only
          simp only [hltL, ↓reduceIte]; simp only [heqL, ↓reduceIte]
          exact congrArg (fun p => ((L ++ pivG.g2 :: p.1.1, p.1.2.1, p.1.2.2), p.2)) (hr4 suff)

private theorem binInsertBundleFuel_replay {m : Nat} {σ : Type} (orc : RawOracle m σ) :
    ∀ (fuel : Nat) (st : ExecState m σ) (L : List (ValidBundle m)) (B : ValidBundle m) (lo hi : Nat),
      let r := binInsertBundleFuel orc fuel st L B lo hi
      ∃ newAns : List Bool,
        r.2.calls = st.calls + newAns.length ∧
        r.2.trace.length = st.trace.length + newAns.length ∧
        ∀ suff, binInsertBundleFuel (replayOracle m) fuel
                  { adv := newAns ++ suff, calls := st.calls, trace := st.trace } L B lo hi =
                (r.1, { adv := suff, calls := r.2.calls, trace := r.2.trace }) := by
  intro fuel
  induction fuel with
  | zero => intro st L B lo hi; exact ⟨[], by simp [binInsertBundleFuel], by simp [binInsertBundleFuel], fun _ => rfl⟩
  | succ f ih =>
    intro st L B lo hi
    unfold binInsertBundleFuel
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      by_cases hmid : (lo + hi) / 2 < L.length
      · simp only [hmid, ↓reduceDIte]
        unfold queryRaw
        generalize hq : orc.raw st.adv B (L[(lo + hi) / 2]'hmid) = rq
        rcases rq with ⟨ans, adv1⟩
        let st1 : ExecState m σ := { adv := adv1, calls := st.calls + 1, trace := st.trace ++ [(B.items, (L[(lo + hi) / 2]'hmid).items, ans)] }
        cases ans with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨rest, hc, ht, hrep⟩ := ih st1 L B lo ((lo + hi) / 2)
          refine ⟨true :: rest, by simp [hc, st1]; omega, by simp [ht, st1]; omega, fun suff => ?_⟩
          simp only [List.cons_append, replayOracle]; exact hrep suff
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨rest, hc, ht, hrep⟩ := ih st1 L B ((lo + hi) / 2 + 1) hi
          refine ⟨false :: rest, by simp [hc, st1]; omega, by simp [ht, st1]; omega, fun suff => ?_⟩
          simp only [List.cons_append, replayOracle]; exact hrep suff
      · simp only [hmid, ↓reduceDIte]
        exact ⟨[], by simp, by simp, fun _ => rfl⟩
    · simp only [hlt, ↓reduceDIte]
      exact ⟨[], by simp, by simp, fun _ => rfl⟩

theorem localLPTLoop_replay {m : Nat} {σ : Type} (orc : RawOracle m σ) :
    ∀ (ts : List (Fin m)) (ord : List (ValidBundle m)) (st : ExecState m σ),
      let r := localLPTLoop orc st ord ts
      ∃ newAns : List Bool,
        r.2.calls = st.calls + newAns.length ∧
        r.2.trace.length = st.trace.length + newAns.length ∧
        ∀ suff, localLPTLoop (replayOracle m)
                  { adv := newAns ++ suff, calls := st.calls, trace := st.trace } ord ts =
                (r.1, { adv := suff, calls := r.2.calls, trace := r.2.trace }) := by
  intro ts
  induction ts with
  | nil => intro ord st; exact ⟨[], by simp [localLPTLoop], by simp [localLPTLoop], fun _ => rfl⟩
  | cons t rest ih =>
    intro ord st
    unfold localLPTLoop
    cases ord with
    | nil => exact ⟨[], by simp, by simp, fun _ => rfl⟩
    | cons B ordRest =>
      dsimp only
      obtain ⟨a1, hc1, ht1, hr1⟩ := binInsertBundleFuel_replay orc (ceilLog2 (ordRest.length + 1)) st ordRest
        (if h : t ∈ B.items then B else ⟨t :: B.items, List.nodup_cons.mpr ⟨h, B.nodup⟩⟩) 0 ordRest.length
      generalize h1 : binInsertBundleRaw orc st ordRest
        (if h : t ∈ B.items then B else ⟨t :: B.items, List.nodup_cons.mpr ⟨h, B.nodup⟩⟩) = r1 at ⊢
      have h1' : binInsertBundleFuel orc (ceilLog2 (ordRest.length + 1)) st ordRest
        (if h : t ∈ B.items then B else ⟨t :: B.items, List.nodup_cons.mpr ⟨h, B.nodup⟩⟩) 0 ordRest.length = r1 := h1
      rw [h1'] at hc1 ht1 hr1; rcases r1 with ⟨ord1, st1⟩; dsimp only at hc1 ht1 hr1 ⊢
      obtain ⟨a2, hc2, ht2, hr2⟩ := ih ord1 st1
      refine ⟨a1 ++ a2, by simp [hc1, hc2]; omega, by simp [ht1, ht2]; omega, fun suff => ?_⟩
      rw [List.append_assoc]
      have step : binInsertBundleRaw (replayOracle m) { adv := a1 ++ (a2 ++ suff), calls := st.calls, trace := st.trace } ordRest
        (if h : t ∈ B.items then B else ⟨t :: B.items, List.nodup_cons.mpr ⟨h, B.nodup⟩⟩) =
        (ord1, { adv := a2 ++ suff, calls := st1.calls, trace := st1.trace }) := hr1 (a2 ++ suff)
      rw [step]; exact hr2 suff

/-- **Valuation-Independence & Exact Call Accounting (`sparse_selection_lpt_valuation_independent`)**:
    Standard-axiom proof that `runSparseSelectionLPT` depends strictly on the boolean
    answer stream and satisfies `calls = trace.length` on every execution. -/
theorem sparse_selection_lpt_valuation_independent {n r : Nat} {σ : Type}
    (hr1 : 1 ≤ r) (hrn : r < n) (orc : RawOracle (n + r) σ) (s0 : σ) :
    let res := runSparseSelectionLPT hr1 hrn orc s0
    ∃ ans : List Bool,
      res.2.calls = ans.length ∧
      res.2.trace.length = ans.length ∧
      runSparseSelectionLPT hr1 hrn (replayOracle (n + r)) ans =
        (res.1, { adv := [], calls := res.2.calls, trace := res.2.trace }) := by
  unfold runSparseSelectionLPT
  obtain ⟨a1, hc1, ht1, hr1'⟩ := selectSplitKeyFuel_replay orc (n + r) id (sparseDflt hr1) (initExecState (m := n + r) s0) (allFin (n + r)) r
  generalize h1 : selectSplitKeyFuel id (sparseDflt hr1) orc (n + r) (initExecState (m := n + r) s0) (allFin (n + r)) r = r1 at hc1 ht1 hr1' ⊢
  rcases r1 with ⟨⟨tail, a0, aRest⟩, st1⟩; dsimp only at hc1 ht1 hr1' ⊢
  obtain ⟨a2, hc2, ht2, hr2'⟩ := selectSplitKeyFuel_replay orc n id (sparseDflt hr1) st1 (a0 :: aRest) r
  generalize h2 : selectSplitKeyFuel id (sparseDflt hr1) orc n st1 (a0 :: aRest) r = r2 at hc2 ht2 hr2' ⊢
  rcases r2 with ⟨⟨lightA, h0, hRest⟩, st2⟩; dsimp only at hc2 ht2 hr2' ⊢
  obtain ⟨a3, hc3, ht3, hr3'⟩ := binSortKeyAux_replay id false orc tail [] st2
  generalize h3 : binSortKeyRaw id false orc st2 tail = r3
  have h3' : binSortKeyAux id false orc st2 [] tail = r3 := h3
  rw [h3'] at hc3 ht3 hr3'; rcases r3 with ⟨tailDesc, st3⟩; dsimp only at hc3 ht3 hr3' ⊢
  obtain ⟨a4, hc4, ht4, hr4'⟩ := binSortKeyAux_replay id true orc lightA [] st3
  generalize h4 : binSortKeyRaw id true orc st3 lightA = r4
  have h4' : binSortKeyAux id true orc st3 [] lightA = r4 := h4
  rw [h4'] at hc4 ht4 hr4'; rcases r4 with ⟨lightAsc, st4⟩; dsimp only at hc4 ht4 hr4' ⊢
  obtain ⟨a5, hc5, ht5, hr5'⟩ := localLPTLoop_replay orc tailDesc
    (lightAsc.map (fun a => ⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)) st4
  generalize h5 : localLPTLoop orc st4
    (lightAsc.map (fun a => ⟨[a], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩)) tailDesc = r5 at hc5 ht5 hr5' ⊢
  rcases r5 with ⟨finalOrd, st5⟩; dsimp only at hc5 ht5 hr5' ⊢
  refine ⟨a1 ++ a2 ++ a3 ++ a4 ++ a5, ?_, ?_, ?_⟩
  · have h0c : (initExecState (m := n + r) s0).calls = 0 := rfl; simp [hc1, hc2, hc3, hc4, hc5, h0c]; omega
  · have h0t : (initExecState (m := n + r) s0).trace.length = 0 := rfl; simp [ht1, ht2, ht3, ht4, ht5, h0t]; omega
  · have hinit : initExecState (m := n + r) (a1 ++ a2 ++ a3 ++ a4 ++ a5) =
        { adv := a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ [])))),
          calls := (initExecState (m := n + r) s0).calls,
          trace := (initExecState (m := n + r) s0).trace } := by
      simp [initExecState, List.append_assoc]
    rw [hinit, hr1' _, hr2' _]
    have s3 : binSortKeyRaw id false (replayOracle (n + r))
        { adv := a3 ++ (a4 ++ (a5 ++ [])), calls := st2.calls, trace := st2.trace } tail =
        (tailDesc, { adv := a4 ++ (a5 ++ []), calls := st3.calls, trace := st3.trace }) := hr3' _
    have s4 : binSortKeyRaw id true (replayOracle (n + r))
        { adv := a4 ++ (a5 ++ []), calls := st3.calls, trace := st3.trace } lightA =
        (lightAsc, { adv := a5 ++ [], calls := st4.calls, trace := st4.trace }) := hr4' _
    rw [s3, s4, hr5' []]

#print axioms runSparseSelectionLPT
#print axioms sparse_selection_lpt_correct
#print axioms sparse_selection_lpt_valuation_independent

end EFXQuery


