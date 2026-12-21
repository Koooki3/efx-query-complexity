/-
  EFXQuery.WelfareMMS: Formalized welfare, threshold, and query-size theorems (Lean 4.35.0-rc2).

  Proves (zero `sorry`, zero warnings, standard axioms only, zero external dependencies):
    1. **Tight 3-Witness MMS Guarantee (`three_witness_implies_10_17_mms`)**:
       Polymorphic over ANY `OrderedAddVal α` (including `Int` and exact rationals `QVal` ℚ),
       for ANY nonnegative additive focal valuation `v : Fin m → α` (general heterogeneous agents):
       if a complete `n`-bundle allocation `A` gives focal agent `i` bundle `A[i]` and every
       foreign bundle `A[j]` (`j ≠ i`) admits `min 3 |A[j]|` distinct EF1 witnesses for agent `i`,
       then for EVERY complete `n`-partition `P` of `[m]`, there exists a part `B ∈ P` satisfying
         `10 • v(B) ≼ 17 • v(A[i])`,
       i.e., `v(A[i]) ≥ (10 / 17) * MMS_i(v_i, n, M)` (matching the tight EFX/PMMS guarantee
       of Qin 2026 via only 3 witnesses).
    2. **Exact EFX₀ Witness Threshold (`efx0_threshold_sufficient`, `efx0_threshold_necessary`)**:
       For `n ≥ 2` and `m > n` under identical nonnegative additive valuations:
       - Sufficiency (polymorphic over `OrderedAddVal α`): `k ≥ m - n + 1` implies existential
         `k`-witness EF1 is equivalent to exact `EFX₀` (even with empty bundles and zero goods).
       - Necessity (`1 ≤ k ≤ m - n`): explicit nonnegative integer construction satisfying
         certified positional `k`-witness EF1 while violating `EFX₀`.
    3. **Query Symmetric-Difference Size Lower Bound (`query_symmdiff_size_lower_bound`,
       `bounded_bundle_query_lower_bound`)**:
       Any deterministic comparison decision tree solving existential `1`-witness EF1 on binary
       two-ones valuations satisfies
         `m ≤ n + ∑_{(X, Y) ∈ zeroPath(T)} |X △ Y|`,
       hence `m ≤ n + 2 * b * depth(T)` whenever every query side has cardinality `≤ b`.
-/

import EFXQuery.Common
import EFXQuery.LowerBoundsF1F3

namespace EFXQuery

/-! ## Section 1: Natural Scalar Multiplication & Partition Valuations over `OrderedAddVal α` -/

section NatScalar

variable {α : Type} [O : OrderedAddVal α]

local infixl:65 " ⊞ " => OrderedAddVal.add
local infixl:65 " ⊟ " => OrderedAddVal.sub
local infix:50 " ≼ " => OrderedAddVal.le

/-- Natural-number scalar multiplication on any `OrderedAddVal α`. -/
def nsmul : Nat → α → α
  | 0, _ => O.zero
  | k + 1, x => nsmul k x ⊞ x

private theorem nsmul_zero (x : α) : nsmul 0 x = O.zero := rfl

private theorem nsmul_one (x : α) : nsmul 1 x = x := by
  simp [nsmul, zero_add]

private theorem nsmul_succ (k : Nat) (x : α) : nsmul (k + 1) x = nsmul k x ⊞ x := rfl

private theorem nsmul_add (a b : Nat) (x : α) : nsmul (a + b) x = nsmul a x ⊞ nsmul b x := by
  induction b with
  | zero => simp [nsmul, O.add_zero]
  | succ b ih =>
    rw [Nat.add_succ, nsmul_succ, ih, nsmul_succ, O.add_assoc]

private theorem nsmul_mul (a b : Nat) (x : α) : nsmul (a * b) x = nsmul a (nsmul b x) := by
  induction a with
  | zero => simp [nsmul]
  | succ a ih =>
    rw [Nat.succ_mul, nsmul_add, ih, nsmul_succ]

private theorem nsmul_zero_val (k : Nat) : nsmul k (O.zero : α) = O.zero := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nsmul_succ, ih, O.add_zero]

private theorem nsmul_add_right (k : Nat) (x y : α) :
    nsmul k (x ⊞ y) = nsmul k x ⊞ nsmul k y := by
  induction k with
  | zero => simp [nsmul, O.add_zero]
  | succ k ih =>
    rw [nsmul_succ, ih, nsmul_succ, nsmul_succ]
    calc (nsmul k x ⊞ nsmul k y) ⊞ (x ⊞ y)
      _ = ((nsmul k x ⊞ nsmul k y) ⊞ x) ⊞ y := (O.add_assoc (nsmul k x ⊞ nsmul k y) x y).symm
      _ = (nsmul k x ⊞ (nsmul k y ⊞ x)) ⊞ y := by rw [O.add_assoc (nsmul k x) (nsmul k y) x]
      _ = (nsmul k x ⊞ (x ⊞ nsmul k y)) ⊞ y := by rw [O.add_comm (nsmul k y) x]
      _ = ((nsmul k x ⊞ x) ⊞ nsmul k y) ⊞ y := by rw [← O.add_assoc (nsmul k x) x (nsmul k y)]
      _ = (nsmul k x ⊞ x) ⊞ (nsmul k y ⊞ y) := O.add_assoc (nsmul k x ⊞ x) (nsmul k y) y

private theorem nsmul_sub_right (k : Nat) (x y : α) :
    nsmul k (x ⊟ y) = nsmul k x ⊟ nsmul k y := by
  have h : (nsmul k (x ⊟ y) ⊞ nsmul k y) = nsmul k x := by
    rw [← nsmul_add_right, O.add_sub_cancel]
  rw [← h, O.sub_add_cancel]

private theorem nsmul_le_nsmul_left (k : Nat) {x y : α} (h : x ≼ y) :
    nsmul k x ≼ nsmul k y := by
  induction k with
  | zero => exact O.le_refl O.zero
  | succ k ih => exact add_le_add ih h

private theorem nsmul_nonneg (k : Nat) {x : α} (hx : O.zero ≼ x) :
    O.zero ≼ nsmul k x := by
  have h := nsmul_le_nsmul_left k hx
  rwa [nsmul_zero_val] at h

private theorem nsmul_le_nsmul_right {a b : Nat} {x : α} (hx : O.zero ≼ x) (hab : a ≤ b) :
    nsmul a x ≼ nsmul b x := by
  have hsp : b = a + (b - a) := by omega
  rw [hsp, nsmul_add]
  exact le_add_of_nonneg_right (nsmul_nonneg (b - a) hx)

private theorem lt_of_not_le {x y : α} (h : ¬(y ≼ x)) : x ≼ y ∧ x ≠ y := by
  rcases O.le_total x y with hxy | hyx
  · exact ⟨hxy, fun heq => h (heq ▸ O.le_refl x)⟩
  · exact False.elim (h hyx)

private theorem nsmul_ne_of_lt {k : Nat} (hk : 0 < k) {x y : α} (hxy : x ≼ y) (hne : x ≠ y) :
    nsmul k x ≠ nsmul k y := by
  intro heq
  cases k with
  | zero => omega
  | succ r =>
    have h1 : nsmul r x ≼ nsmul r y := nsmul_le_nsmul_left r hxy
    have h2 : (nsmul r x ⊞ y) ≼ (nsmul r y ⊞ y) := add_le_add_right h1 y
    rw [← nsmul_succ, ← heq, nsmul_succ] at h2
    have hyx : y ≼ x := O.le_of_add_le_add_left h2
    exact hne (O.le_antisymm hxy hyx)

private theorem le_of_nsmul_le_nsmul {k : Nat} (hk : 0 < k) {x y : α}
    (h : nsmul k x ≼ nsmul k y) : x ≼ y := by
  rcases O.le_total x y with hxy | hyx
  · exact hxy
  · by_cases heq : x = y
    · exact heq ▸ O.le_refl x
    · have hlt := nsmul_le_nsmul_left k hyx
      have hne := nsmul_ne_of_lt hk hyx (Ne.symm heq)
      exact False.elim (hne (O.le_antisymm hlt h))

private theorem listVal_eraseOne {m : Nat} (v : Fin m → α) {g : Fin m} {xs : List (Fin m)} (hg : g ∈ xs) :
    listVal v (eraseOne g xs) ⊞ v g = listVal v xs := by
  induction xs with
  | nil => cases hg
  | cons a rest ih =>
    unfold eraseOne
    by_cases hag : a = g
    · subst hag; simp only [↓reduceIte, listVal, O.add_comm]
    · have hm : g ∈ rest := by cases hg with | head => exact False.elim (hag rfl) | tail _ h => exact h
      simp only [hag, ↓reduceIte, listVal]
      rw [O.add_assoc, ih hm]

private theorem mem_val_le_listVal {m : Nat} {v : Fin m → α} (hv : ∀ g, O.zero ≼ v g)
    {g : Fin m} {xs : List (Fin m)} (hg : g ∈ xs) : v g ≼ listVal v xs := by
  rw [← listVal_eraseOne v hg, O.add_comm]
  exact le_add_of_nonneg_right (listVal_nonneg hv (eraseOne g xs))

private theorem two_mem_val_le_listVal {m : Nat} {v : Fin m → α} (hv : ∀ g, O.zero ≼ v g)
    {xs : List (Fin m)} (hnd : xs.Nodup) {a b : Fin m} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    v a ⊞ v b ≼ listVal v xs := by
  have hb' : b ∈ eraseOne a xs := (mem_eraseOne_iff hnd).mpr ⟨hb, Ne.symm hne⟩
  have h1 := listVal_eraseOne v ha
  have h2 := mem_val_le_listVal hv hb'
  rw [← h1, O.add_comm (v a) (v b)]
  exact add_le_add_right h2 (v a)

private theorem three_mem_val_le_listVal {m : Nat} {v : Fin m → α} (hv : ∀ g, O.zero ≼ v g)
    {xs : List (Fin m)} (hnd : xs.Nodup) {a b c : Fin m}
    (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (v a ⊞ v b) ⊞ v c ≼ listVal v xs := by
  have hb' : b ∈ eraseOne a xs := (mem_eraseOne_iff hnd).mpr ⟨hb, Ne.symm hab⟩
  have hc' : c ∈ eraseOne a xs := (mem_eraseOne_iff hnd).mpr ⟨hc, Ne.symm hac⟩
  have h2 := two_mem_val_le_listVal hv (nodup_eraseOne hnd) hb' hc' hbc
  have h1 := listVal_eraseOne v ha
  calc (v a ⊞ v b) ⊞ v c
    _ = v a ⊞ (v b ⊞ v c) := O.add_assoc ..
    _ = (v b ⊞ v c) ⊞ v a := O.add_comm ..
    _ ≼ listVal v (eraseOne a xs) ⊞ v a := add_le_add_right h2 (v a)
    _ = listVal v xs := h1

private theorem listVal_le_of_pointwise {m : Nat} (f g : Fin m → α) (xs : List (Fin m))
    (h : ∀ x ∈ xs, f x ≼ g x) : listVal f xs ≼ listVal g xs := by
  induction xs with
  | nil => exact O.le_refl O.zero
  | cons a rest ih =>
    exact add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem listVal_le_const {m : Nat} (f : Fin m → α) (xs : List (Fin m)) (c : α)
    (h : ∀ x ∈ xs, f x ≼ c) : listVal f xs ≼ nsmul xs.length c := by
  induction xs with
  | nil => exact O.le_refl O.zero
  | cons a rest ih =>
    simp only [List.length_cons, nsmul_succ, listVal]
    rw [O.add_comm (nsmul rest.length c) c]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem const_le_listVal {m : Nat} (f : Fin m → α) (xs : List (Fin m)) (c : α)
    (h : ∀ x ∈ xs, c ≼ f x) : nsmul xs.length c ≼ listVal f xs := by
  induction xs with
  | nil => exact O.le_refl O.zero
  | cons a rest ih =>
    simp only [List.length_cons, nsmul_succ, listVal]
    rw [O.add_comm (nsmul rest.length c) c]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem listVal_nsmul {m : Nat} (k : Nat) (v : Fin m → α) (xs : List (Fin m)) :
    listVal (fun g => nsmul k (v g)) xs = nsmul k (listVal v xs) := by
  induction xs with
  | nil => simp [listVal, nsmul_zero_val]
  | cons a rest ih => simp only [listVal, ih, nsmul_add_right]

private theorem listVal_filter_split {m : Nat} (f : Fin m → α) (p : Fin m → Bool) (xs : List (Fin m)) :
    listVal f (xs.filter p) ⊞ listVal f (xs.filter (fun g => !p g)) = listVal f xs := by
  induction xs with
  | nil => simp [listVal, O.add_zero]
  | cons a rest ih =>
    simp only [List.filter_cons, listVal]
    cases hp : p a
    · simp only [Bool.not_false, ↓reduceIte, listVal]
      calc listVal f (rest.filter p) ⊞ (f a ⊞ listVal f (rest.filter (fun g => !p g)))
        _ = (listVal f (rest.filter p) ⊞ f a) ⊞ listVal f (rest.filter (fun g => !p g)) := by rw [← O.add_assoc]
        _ = (f a ⊞ listVal f (rest.filter p)) ⊞ listVal f (rest.filter (fun g => !p g)) := by rw [O.add_comm _ (f a)]
        _ = f a ⊞ (listVal f (rest.filter p) ⊞ listVal f (rest.filter (fun g => !p g))) := by rw [O.add_assoc]
        _ = f a ⊞ listVal f rest := by rw [ih]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, listVal]
      rw [O.add_assoc, ih]

private theorem listVal_eq_of_count_eq {m : Nat} (f : Fin m → α) {xs ys : List (Fin m)}
    (hcnt : ∀ g, countIn g xs = countIn g ys) : listVal f xs = listVal f ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b rest =>
      have hb := hcnt b
      simp [countIn] at hb; omega
  | cons a rest ih =>
    have ha_mem : a ∈ ys := by
      apply mem_iff_countIn_pos.mpr
      have := hcnt a; simp [countIn] at this; omega
    have hcnt' : ∀ g, countIn g rest = countIn g (eraseOne a ys) := by
      intro g
      have h1 := hcnt g
      have h2 := countIn_eraseOne a g ys ha_mem
      rw [countIn_cons] at h1; omega
    rw [listVal, ih hcnt', O.add_comm, listVal_eraseOne f ha_mem]

private def sumBundleVals {m : Nat} (f : Fin m → α) : List (List (Fin m)) → α
  | [] => O.zero
  | B :: rest => listVal f B ⊞ sumBundleVals f rest

private theorem sumBundleVals_eq_flatten {m : Nat} (f : Fin m → α) (L : List (List (Fin m))) :
    sumBundleVals f L = listVal f L.flatten := by
  induction L with
  | nil => rfl
  | cons B rest ih => simp only [sumBundleVals, List.flatten_cons, listVal_append, ih]

private theorem countIn_flatten_eq {m : Nat} (g : Fin m) (L : List (List (Fin m))) :
    countIn g L.flatten = sumNat (L.map (countIn g)) := by
  induction L with
  | nil => rfl
  | cons B rest ih => simp only [List.flatten_cons, countIn_append, List.map_cons, sumNat, ih]

private theorem sumBundleVals_partition_eq {m : Nat} (f : Fin m → α)
    {U : List (Fin m)} {L : List (List (Fin m))}
    (hpart : ∀ g : Fin m, sumNat (L.map (countIn g)) = countIn g U) :
    sumBundleVals f L = listVal f U := by
  rw [sumBundleVals_eq_flatten]
  apply listVal_eq_of_count_eq
  intro g; rw [countIn_flatten_eq]; exact hpart g

private theorem sumBundleVals_le_const {m : Nat} (f : Fin m → α) (L : List (List (Fin m))) (c : α)
    (h : ∀ B ∈ L, listVal f B ≼ c) : sumBundleVals f L ≼ nsmul L.length c := by
  induction L with
  | nil => exact O.le_refl O.zero
  | cons B rest ih =>
    simp only [List.length_cons, nsmul_succ, sumBundleVals]
    rw [O.add_comm (nsmul rest.length c) c]
    exact add_le_add (h B (List.mem_cons_self ..)) (ih (fun X hX => h X (List.mem_cons_of_mem _ hX)))

private theorem const_le_sumBundleVals {m : Nat} (f : Fin m → α) (L : List (List (Fin m))) (c : α)
    (h : ∀ B ∈ L, c ≼ listVal f B) : nsmul L.length c ≼ sumBundleVals f L := by
  induction L with
  | nil => exact O.le_refl O.zero
  | cons B rest ih =>
    simp only [List.length_cons, nsmul_succ, sumBundleVals]
    rw [O.add_comm (nsmul rest.length c) c]
    exact add_le_add (h B (List.mem_cons_self ..)) (ih (fun X hX => h X (List.mem_cons_of_mem _ hX)))

private theorem listVal_zero_of_all_zero {m : Nat} (v : Fin m → α) (xs : List (Fin m))
    (h : ∀ g ∈ xs, v g = O.zero) : listVal v xs = O.zero := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [listVal, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), O.add_zero]

end NatScalar

/-! ## Section 2: Homogeneous Weight Function `w36` and Tight 3-Witness 10/17-MMS Proof -/

section WelfareMMSProof

variable {α : Type} [O : OrderedAddVal α]

local infixl:65 " ⊞ " => OrderedAddVal.add
local infixl:65 " ⊟ " => OrderedAddVal.sub
local infix:50 " ≼ " => OrderedAddVal.le

local instance : Trans (OrderedAddVal.le (α := α)) (OrderedAddVal.le (α := α)) (OrderedAddVal.le (α := α)) where
  trans h1 h2 := O.le_trans h1 h2

/-- Homogeneous integer-scaled piecewise-linear weight function `w36(c, x)` for `0 ≼ x ≼ c`.
    Represents `36 * w(x / c)` from the normalized proof with zero divisions. -/
noncomputable def w36 (c x : α) : α :=
  @ite _ (nsmul 5 x ≼ c) (Classical.propDecidable _)
    (nsmul 30 x)
    (@ite _ (nsmul 2 x ≼ c) (Classical.propDecidable _)
      (nsmul 20 x ⊞ nsmul 2 c)
      (@ite _ (nsmul 10 x ≼ nsmul 7 c) (Classical.propDecidable _)
        (nsmul 30 x ⊟ nsmul 3 c)
        (nsmul 18 c)))

private theorem w36_nonneg {c x : α} (hc : O.zero ≼ c) (hx : O.zero ≼ x) : O.zero ≼ w36 c x := by
  unfold w36
  by_cases h1 : nsmul 5 x ≼ c
  · rw [ite_eq_left h1]; exact nsmul_nonneg 30 hx
  · rw [ite_eq_right h1]
    by_cases h2 : nsmul 2 x ≼ c
    · rw [ite_eq_left h2]
      have h := add_le_add (nsmul_nonneg 20 hx) (nsmul_nonneg 2 hc)
      rwa [O.add_zero] at h
    · rw [ite_eq_right h2]
      have h2lt := (lt_of_not_le h2).1
      by_cases h3 : nsmul 10 x ≼ nsmul 7 c
      · rw [ite_eq_left h3]
        rw [le_sub_iff, zero_add]
        have h15 : nsmul 15 c ≼ nsmul 30 x := by
          have := nsmul_le_nsmul_left 15 h2lt
          rwa [← nsmul_mul] at this
        exact O.le_trans (nsmul_le_nsmul_right hc (by omega : 3 ≤ 15)) h15
      · rw [ite_eq_right h3]; exact nsmul_nonneg 18 hc

private theorem w36_le_30x {c x : α} (hc : O.zero ≼ c) : w36 c x ≼ nsmul 30 x := by
  unfold w36
  by_cases h1 : nsmul 5 x ≼ c
  · rw [ite_eq_left h1]; exact O.le_refl _
  · rw [ite_eq_right h1]
    have h1lt := (lt_of_not_le h1).1
    by_cases h2 : nsmul 2 x ≼ c
    · rw [ite_eq_left h2]
      have h10 : nsmul 2 c ≼ nsmul 10 x := by
        have := nsmul_le_nsmul_left 2 h1lt
        rwa [← nsmul_mul] at this
      have hadd := O.add_le_add_left h10 (nsmul 20 x)
      rwa [← nsmul_add] at hadd
    · rw [ite_eq_right h2]
      by_cases h3 : nsmul 10 x ≼ nsmul 7 c
      · rw [ite_eq_left h3]
        exact sub_le_self_of_nonneg (nsmul_nonneg 3 hc)
      · rw [ite_eq_right h3]
        have h3lt := (lt_of_not_le h3).1
        have h21 : nsmul 21 c ≼ nsmul 30 x := by
          have := nsmul_le_nsmul_left 3 h3lt
          rw [← nsmul_mul, ← nsmul_mul] at this; exact this
        exact O.le_trans (nsmul_le_nsmul_right hc (by omega : 18 ≤ 21)) h21

private theorem w36_le_18c {c x : α} (hc : O.zero ≼ c) : w36 c x ≼ nsmul 18 c := by
  unfold w36
  by_cases h1 : nsmul 5 x ≼ c
  · rw [ite_eq_left h1]
    have h6 : nsmul 30 x ≼ nsmul 6 c := by
      have := nsmul_le_nsmul_left 6 h1
      rwa [← nsmul_mul] at this
    exact O.le_trans h6 (nsmul_le_nsmul_right hc (by omega : 6 ≤ 18))
  · rw [ite_eq_right h1]
    by_cases h2 : nsmul 2 x ≼ c
    · rw [ite_eq_left h2]
      have h10 : nsmul 20 x ≼ nsmul 10 c := by
        have := nsmul_le_nsmul_left 10 h2
        rwa [← nsmul_mul] at this
      have h12 : nsmul 20 x ⊞ nsmul 2 c ≼ nsmul 12 c := by
        have := add_le_add_right h10 (nsmul 2 c)
        rwa [← nsmul_add] at this
      exact O.le_trans h12 (nsmul_le_nsmul_right hc (by omega : 12 ≤ 18))
    · rw [ite_eq_right h2]
      by_cases h3 : nsmul 10 x ≼ nsmul 7 c
      · rw [ite_eq_left h3]
        rw [sub_le_iff, ← nsmul_add]
        have := nsmul_le_nsmul_left 3 h3
        rw [← nsmul_mul, ← nsmul_mul] at this; exact this
      · rw [ite_eq_right h3]; exact O.le_refl _

/-- Key 3-witness discount inequality: for any `x ≽ d` where `c ≼ 5d` and `2d ≼ c`,
    `w36 c x ⊞ 10d ≼ 30x ⊞ 2c`. Summing over 3 witnesses cancels `30d`! -/
private theorem w36_discount_le {c d x : α}
    (_h5d : c ≼ nsmul 5 d) (h2d : nsmul 2 d ≼ c) (hdx : d ≼ x) :
    w36 c x ⊞ nsmul 10 d ≼ nsmul 30 x ⊞ nsmul 2 c := by
  unfold w36
  by_cases h1 : nsmul 5 x ≼ c
  · rw [ite_eq_left h1]
    have h5dx : nsmul 5 d ≼ nsmul 5 x := nsmul_le_nsmul_left 5 hdx
    have h5d_le_c : nsmul 5 d ≼ c := O.le_trans h5dx h1
    have h10 : nsmul 10 d ≼ nsmul 2 c := by
      have := nsmul_le_nsmul_left 2 h5d_le_c
      rwa [← nsmul_mul] at this
    exact O.add_le_add_left h10 (nsmul 30 x)
  · rw [ite_eq_right h1]
    by_cases h2 : nsmul 2 x ≼ c
    · rw [ite_eq_left h2]
      have h10 : nsmul 10 d ≼ nsmul 10 x := nsmul_le_nsmul_left 10 hdx
      calc (nsmul 20 x ⊞ nsmul 2 c) ⊞ nsmul 10 d
        _ = (nsmul 20 x ⊞ nsmul 10 d) ⊞ nsmul 2 c := by
              rw [O.add_assoc, O.add_comm (nsmul 2 c), ← O.add_assoc]
        _ ≼ (nsmul 20 x ⊞ nsmul 10 x) ⊞ nsmul 2 c :=
              add_le_add_right (O.add_le_add_left h10 (nsmul 20 x)) (nsmul 2 c)
        _ = nsmul 30 x ⊞ nsmul 2 c := by rw [← nsmul_add]
    · rw [ite_eq_right h2]
      by_cases h3 : nsmul 10 x ≼ nsmul 7 c
      · rw [ite_eq_left h3]
        have h10 : nsmul 10 d ≼ nsmul 5 c := by
          have := nsmul_le_nsmul_left 5 h2d
          rwa [← nsmul_mul] at this
        have hstep : (nsmul 30 x ⊟ nsmul 3 c) ⊞ nsmul 10 d ≼ (nsmul 30 x ⊟ nsmul 3 c) ⊞ nsmul 5 c :=
          O.add_le_add_left h10 _
        have hrhs : (nsmul 30 x ⊟ nsmul 3 c) ⊞ nsmul 5 c = nsmul 30 x ⊞ nsmul 2 c := by
          have h5 : nsmul 5 c = nsmul 3 c ⊞ nsmul 2 c := nsmul_add 3 2 c
          rw [h5, ← O.add_assoc, O.add_sub_cancel]
        rwa [hrhs] at hstep
      · rw [ite_eq_right h3]
        have h3lt := (lt_of_not_le h3).1
        have h21 : nsmul 21 c ≼ nsmul 30 x := by
          have := nsmul_le_nsmul_left 3 h3lt
          rw [← nsmul_mul, ← nsmul_mul] at this; exact this
        have h10 : nsmul 10 d ≼ nsmul 5 c := by
          have := nsmul_le_nsmul_left 5 h2d
          rwa [← nsmul_mul] at this
        calc nsmul 18 c ⊞ nsmul 10 d
          _ ≼ nsmul 18 c ⊞ nsmul 5 c := O.add_le_add_left h10 _
          _ = nsmul 21 c ⊞ nsmul 2 c := by rw [← nsmul_add, ← nsmul_add]
          _ ≼ nsmul 30 x ⊞ nsmul 2 c := add_le_add_right h21 _

private theorem w36_ge_24x_of_le_7_10 {c x : α} (hx : O.zero ≼ x) (h7 : nsmul 10 x ≼ nsmul 7 c) :
    nsmul 24 x ≼ w36 c x := by
  unfold w36
  by_cases h1 : nsmul 5 x ≼ c
  · rw [ite_eq_left h1]
    exact nsmul_le_nsmul_right hx (by omega : 24 ≤ 30)
  · rw [ite_eq_right h1]
    by_cases h2 : nsmul 2 x ≼ c
    · rw [ite_eq_left h2]
      have h4 : nsmul 4 x ≼ nsmul 2 c := by
        have := nsmul_le_nsmul_left 2 h2
        rwa [← nsmul_mul] at this
      have hadd := O.add_le_add_left h4 (nsmul 20 x)
      rwa [← nsmul_add] at hadd
    · rw [ite_eq_right h2, ite_eq_left h7]
      have h2lt := (lt_of_not_le h2).1
      rw [le_sub_iff]
      have h3 : nsmul 3 c ≼ nsmul 6 x := by
        have := nsmul_le_nsmul_left 3 h2lt
        rwa [← nsmul_mul] at this
      have hadd := O.add_le_add_left h3 (nsmul 24 x)
      rwa [← nsmul_add] at hadd

private theorem w36_eq_18c_of_gt_7_10 {c x : α} (hc : O.zero ≼ c) (hgt : ¬(nsmul 10 x ≼ nsmul 7 c)) :
    w36 c x = nsmul 18 c := by
  have h1 : ¬(nsmul 5 x ≼ c) := fun h => by
    have h2 : nsmul 10 x ≼ nsmul 2 c := by
      have := nsmul_le_nsmul_left 2 h; rwa [← nsmul_mul] at this
    exact hgt (O.le_trans h2 (nsmul_le_nsmul_right hc (by omega : 2 ≤ 7)))
  have h2 : ¬(nsmul 2 x ≼ c) := fun h => by
    have h5 : nsmul 10 x ≼ nsmul 5 c := by
      have := nsmul_le_nsmul_left 5 h; rwa [← nsmul_mul] at this
    exact hgt (O.le_trans h5 (nsmul_le_nsmul_right hc (by omega : 5 ≤ 7)))
  unfold w36
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hgt]

private theorem w36_eq_30x_sub_3c_of_ge_half {c x : α} (hc : O.zero ≼ c) (hc_ne : c ≠ O.zero)
    (hge : c ≼ nsmul 2 x) (h7 : nsmul 10 x ≼ nsmul 7 c) :
    w36 c x = nsmul 30 x ⊟ nsmul 3 c := by
  have hnot1 : ¬(nsmul 5 x ≼ c) := by
    intro h5
    have h10a : nsmul 5 c ≼ nsmul 10 x := by
      have := nsmul_le_nsmul_left 5 hge; rwa [← nsmul_mul] at this
    have h10b : nsmul 10 x ≼ nsmul 2 c := by
      have := nsmul_le_nsmul_left 2 h5; rwa [← nsmul_mul] at this
    have h52 : nsmul 5 c ≼ nsmul 2 c := O.le_trans h10a h10b
    have h3 : nsmul 3 c ≼ O.zero := by
      have hsp : nsmul 5 c = nsmul 2 c ⊞ nsmul 3 c := nsmul_add 2 3 c
      rw [hsp] at h52
      have h' : nsmul 2 c ⊞ nsmul 3 c ≼ nsmul 2 c ⊞ O.zero := by rwa [O.add_zero]
      exact O.le_of_add_le_add_left h'
    exact nsmul_ne_of_lt (by omega : 0 < 3) hc (Ne.symm hc_ne)
      (by rw [nsmul_zero_val]; exact O.le_antisymm (nsmul_nonneg 3 hc) h3)
  unfold w36
  rw [ite_eq_right hnot1]
  by_cases h2 : nsmul 2 x ≼ c
  · rw [ite_eq_left h2]
    have heq : nsmul 2 x = c := O.le_antisymm h2 hge
    have h20 : nsmul 20 x = nsmul 10 c := by
      calc nsmul 20 x = nsmul 10 (nsmul 2 x) := nsmul_mul 10 2 x
        _ = nsmul 10 c := by rw [heq]
    have h30 : nsmul 30 x = nsmul 15 c := by
      calc nsmul 30 x = nsmul 15 (nsmul 2 x) := nsmul_mul 15 2 x
        _ = nsmul 15 c := by rw [heq]
    rw [h20, h30, ← nsmul_add]
    have h15 : nsmul 15 c = nsmul 12 c ⊞ nsmul 3 c := nsmul_add 12 3 c
    rw [h15, O.sub_add_cancel]
  · rw [ite_eq_right h2, ite_eq_left h7]

private theorem w36_ge_6c_of_ge_fifth {c x : α} (hc : O.zero ≼ c) (hge : c ≼ nsmul 5 x) :
    nsmul 6 c ≼ w36 c x := by
  unfold w36
  by_cases h1 : nsmul 5 x ≼ c
  · rw [ite_eq_left h1]
    have := nsmul_le_nsmul_left 6 hge
    rwa [← nsmul_mul] at this
  · rw [ite_eq_right h1]
    by_cases h2 : nsmul 2 x ≼ c
    · rw [ite_eq_left h2]
      have h4 : nsmul 4 c ≼ nsmul 20 x := by
        have := nsmul_le_nsmul_left 4 hge; rwa [← nsmul_mul] at this
      have h6 := add_le_add_right h4 (nsmul 2 c)
      rwa [← nsmul_add] at h6
    · rw [ite_eq_right h2]
      have h2lt := (lt_of_not_le h2).1
      by_cases h3 : nsmul 10 x ≼ nsmul 7 c
      · rw [ite_eq_left h3]
        rw [le_sub_iff, ← nsmul_add]
        have h15 : nsmul 15 c ≼ nsmul 30 x := by
          have := nsmul_le_nsmul_left 15 h2lt; rwa [← nsmul_mul] at this
        exact O.le_trans (nsmul_le_nsmul_right hc (by omega : 9 ≤ 15)) h15
      · rw [ite_eq_right h3]
        exact nsmul_le_nsmul_right hc (by omega : 6 ≤ 18)

/-- **Allocated-Bundle Upper Bound**: any foreign bundle `B` having `min 3 B.length` distinct
    EF1 witnesses for threshold `c` satisfies `listVal (w36 c ∘ v) B ≼ 36 • c`. -/
private theorem allocated_bundle_w36_le_36c {m : Nat} {v : Fin m → α} (hv : ∀ g, O.zero ≼ v g)
    {c : α} (hc : O.zero ≼ c)
    {B : List (Fin m)} (hBnd : B.Nodup)
    (hwit : ∃ W : List (Fin m), W.Nodup ∧ (∀ g ∈ W, g ∈ B) ∧ W.length = min 3 B.length ∧
      ∀ g ∈ W, listVal v B ⊟ v g ≼ c) :
    listVal (fun g => w36 c (v g)) B ≼ nsmul 36 c := by
  by_cases hlen : B.length ≤ 2
  · have h1 := listVal_le_const (fun g => w36 c (v g)) B (nsmul 18 c) (fun g _ => w36_le_18c hc)
    rw [← nsmul_mul] at h1
    exact O.le_trans h1 (nsmul_le_nsmul_right hc (by omega))
  · by_cases hval : nsmul 5 (listVal v B) ≼ nsmul 6 c
    · have h1 := listVal_le_of_pointwise (fun g => w36 c (v g)) (fun g => nsmul 30 (v g)) B
        (fun g _ => w36_le_30x hc)
      rw [listVal_nsmul] at h1
      have h2 := nsmul_le_nsmul_left 6 hval
      rw [← nsmul_mul, ← nsmul_mul] at h2
      exact O.le_trans h1 h2
    · obtain ⟨W, hWnd, hWsub, hWlen, hWef1⟩ := hwit
      have hW3 : W.length = 3 := by omega
      cases hW : W with
      | nil => rw [hW] at hW3; simp at hW3
      | cons g1 r1 =>
        cases r1 with
        | nil => rw [hW] at hW3; simp at hW3
        | cons g2 r2 =>
          cases r2 with
          | nil => rw [hW] at hW3; simp at hW3
          | cons g3 r3 =>
            cases r3 with
            | cons _ _ => rw [hW] at hW3; simp at hW3
            | nil =>
              rw [hW, List.nodup_cons, List.nodup_cons] at hWnd
              have hg12 : g1 ≠ g2 := fun h => hWnd.1 (h ▸ List.mem_cons_self ..)
              have hg13 : g1 ≠ g3 := fun h => hWnd.1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hg23 : g2 ≠ g3 := fun h => hWnd.2.1 (h ▸ List.mem_cons_self ..)
              have hm1 : g1 ∈ B := hWsub g1 (by rw [hW]; exact List.mem_cons_self ..)
              have hm2 : g2 ∈ B := hWsub g2 (by rw [hW]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hm3 : g3 ∈ B := hWsub g3 (by rw [hW]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
              let d := listVal v B ⊟ c
              have h5d : c ≼ nsmul 5 d := by
                have hgt := (lt_of_not_le hval).1
                have h5 : nsmul 5 (listVal v B) = nsmul 5 d ⊞ nsmul 5 c := by
                  rw [← nsmul_add_right, O.add_sub_cancel]
                rw [h5] at hgt
                have h6 : nsmul 6 c = nsmul 5 c ⊞ c := nsmul_succ 5 c
                rw [h6, O.add_comm (nsmul 5 d)] at hgt
                exact O.le_of_add_le_add_left hgt
              have hd1 : d ≼ v g1 :=
                spread_le_of_sub_le (hWef1 g1 (by rw [hW]; exact List.mem_cons_self ..))
              have hd2 : d ≼ v g2 :=
                spread_le_of_sub_le (hWef1 g2 (by rw [hW]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
              have hd3 : d ≼ v g3 :=
                spread_le_of_sub_le (hWef1 g3 (by rw [hW]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
              have h2d : nsmul 2 d ≼ c := by
                have h3 : nsmul 3 d ≼ listVal v B := by
                  have hsum := three_mem_val_le_listVal hv hBnd hm1 hm2 hm3 hg12 hg13 hg23
                  have h3d : nsmul 3 d = (d ⊞ d) ⊞ d := by simp [nsmul, zero_add]
                  rw [h3d]
                  exact O.le_trans (add_le_add (add_le_add hd1 hd2) hd3) hsum
                have hcd : listVal v B = d ⊞ c := (O.add_sub_cancel (listVal v B) c).symm
                rw [hcd] at h3
                have hsp : nsmul 3 d = d ⊞ nsmul 2 d := by
                  rw [O.add_comm]; exact nsmul_succ 2 d
                rw [hsp] at h3
                exact O.le_of_add_le_add_left h3
              -- Split `B` into `W` (`[g1, g2, g3]`) and `rest := B.filter (!decide (· ∈ W))`
              let pW : Fin m → Bool := fun g => decide (g = g1 ∨ g = g2 ∨ g = g3)
              have hpW_in : ∀ g, g ∈ B.filter pW ↔ g = g1 ∨ g = g2 ∨ g = g3 := by
                intro g; simp only [List.mem_filter, pW, decide_eq_true_eq]
                constructor
                · exact fun h => h.2
                · rintro (rfl | rfl | rfl)
                  · exact ⟨hm1, Or.inl rfl⟩
                  · exact ⟨hm2, Or.inr (Or.inl rfl)⟩
                  · exact ⟨hm3, Or.inr (Or.inr rfl)⟩
              have hcntW : ∀ g, countIn g (B.filter pW) = countIn g [g1, g2, g3] := by
                intro g
                have hnd1 : (B.filter pW).Nodup := nodup_filter _ hBnd
                have hnd2 : ([g1, g2, g3] : List (Fin m)).Nodup := by
                  simp [List.nodup_cons, hg12, hg13, hg23]
                have hle1 := countIn_le_one_of_nodup hnd1 g
                have hle2 := countIn_le_one_of_nodup hnd2 g
                by_cases hm : g = g1 ∨ g = g2 ∨ g = g3
                · have p1 : 0 < countIn g (B.filter pW) := mem_iff_countIn_pos.mp ((hpW_in g).mpr hm)
                  have p2 : 0 < countIn g [g1, g2, g3] := mem_iff_countIn_pos.mp (by simpa using hm)
                  omega
                · have p1 : ¬(0 < countIn g (B.filter pW)) := fun h => hm ((hpW_in g).mp (mem_iff_countIn_pos.mpr h))
                  have p2 : ¬(0 < countIn g [g1, g2, g3]) := fun h => hm (by simpa using mem_iff_countIn_pos.mpr h)
                  omega
              have hwW_eq : listVal (fun g => w36 c (v g)) (B.filter pW) =
                  w36 c (v g1) ⊞ (w36 c (v g2) ⊞ w36 c (v g3)) := by
                rw [listVal_eq_of_count_eq _ hcntW]; simp [listVal, O.add_zero]
              have hvW_eq : listVal v (B.filter pW) = v g1 ⊞ (v g2 ⊞ v g3) := by
                rw [listVal_eq_of_count_eq _ hcntW]; simp [listVal, O.add_zero]
              have hdisc1 := w36_discount_le h5d h2d hd1
              have hdisc2 := w36_discount_le h5d h2d hd2
              have hdisc3 := w36_discount_le h5d h2d hd3
              have hsumW : listVal (fun g => w36 c (v g)) (B.filter pW) ⊞ nsmul 30 d ≼
                  nsmul 30 (listVal v (B.filter pW)) ⊞ nsmul 6 c := by
                rw [hwW_eq, hvW_eq, nsmul_add_right, nsmul_add_right]
                have hadd := add_le_add hdisc1 (add_le_add hdisc2 hdisc3)
                have hlhs : (w36 c (v g1) ⊞ nsmul 10 d) ⊞ ((w36 c (v g2) ⊞ nsmul 10 d) ⊞ (w36 c (v g3) ⊞ nsmul 10 d)) =
                    (w36 c (v g1) ⊞ (w36 c (v g2) ⊞ w36 c (v g3))) ⊞ nsmul 30 d := by
                  have h30 : nsmul 30 d = nsmul 10 d ⊞ (nsmul 10 d ⊞ nsmul 10 d) := by
                    rw [← nsmul_add, ← nsmul_add]
                  rw [h30]
                  have swap4 : ∀ a b e f : α, (a ⊞ b) ⊞ (e ⊞ f) = (a ⊞ e) ⊞ (b ⊞ f) := fun a b e f => by
                    calc (a ⊞ b) ⊞ (e ⊞ f)
                      _ = a ⊞ (b ⊞ (e ⊞ f)) := O.add_assoc ..
                      _ = a ⊞ ((b ⊞ e) ⊞ f) := by rw [O.add_assoc b e f]
                      _ = a ⊞ ((e ⊞ b) ⊞ f) := by rw [O.add_comm b e]
                      _ = a ⊞ (e ⊞ (b ⊞ f)) := by rw [O.add_assoc e b f]
                      _ = (a ⊞ e) ⊞ (b ⊞ f) := (O.add_assoc ..).symm
                  rw [swap4 (w36 c (v g2)), swap4 (w36 c (v g1))]
                have hrhs : (nsmul 30 (v g1) ⊞ nsmul 2 c) ⊞ ((nsmul 30 (v g2) ⊞ nsmul 2 c) ⊞ (nsmul 30 (v g3) ⊞ nsmul 2 c)) =
                    (nsmul 30 (v g1) ⊞ (nsmul 30 (v g2) ⊞ nsmul 30 (v g3))) ⊞ nsmul 6 c := by
                  have h6 : nsmul 6 c = nsmul 2 c ⊞ (nsmul 2 c ⊞ nsmul 2 c) := by
                    rw [← nsmul_add, ← nsmul_add]
                  rw [h6]
                  have swap4 : ∀ a b e f : α, (a ⊞ b) ⊞ (e ⊞ f) = (a ⊞ e) ⊞ (b ⊞ f) := fun a b e f => by
                    calc (a ⊞ b) ⊞ (e ⊞ f)
                      _ = a ⊞ (b ⊞ (e ⊞ f)) := O.add_assoc ..
                      _ = a ⊞ ((b ⊞ e) ⊞ f) := by rw [O.add_assoc b e f]
                      _ = a ⊞ ((e ⊞ b) ⊞ f) := by rw [O.add_comm b e]
                      _ = a ⊞ (e ⊞ (b ⊞ f)) := by rw [O.add_assoc e b f]
                      _ = (a ⊞ e) ⊞ (b ⊞ f) := (O.add_assoc ..).symm
                  rw [swap4 (nsmul 30 (v g2)), swap4 (nsmul 30 (v g1))]
                rwa [hlhs, hrhs] at hadd
              have hsumRest : listVal (fun g => w36 c (v g)) (B.filter (fun g => !pW g)) ≼
                  nsmul 30 (listVal v (B.filter (fun g => !pW g))) := by
                rw [← listVal_nsmul]
                exact listVal_le_of_pointwise _ _ _ (fun g _ => w36_le_30x hc)
              have hcomb := add_le_add hsumW hsumRest
              have htotL : (listVal (fun g => w36 c (v g)) (B.filter pW) ⊞ nsmul 30 d) ⊞
                  listVal (fun g => w36 c (v g)) (B.filter (fun g => !pW g)) =
                  listVal (fun g => w36 c (v g)) B ⊞ nsmul 30 d := by
                rw [O.add_assoc, O.add_comm (nsmul 30 d), ← O.add_assoc,
                    listVal_filter_split (fun g => w36 c (v g)) pW B]
              have htotR : (nsmul 30 (listVal v (B.filter pW)) ⊞ nsmul 6 c) ⊞
                  nsmul 30 (listVal v (B.filter (fun g => !pW g))) =
                  nsmul 36 c ⊞ nsmul 30 d := by
                rw [O.add_assoc, O.add_comm (nsmul 6 c), ← O.add_assoc, ← nsmul_add_right,
                    listVal_filter_split v pW B]
                have hcd : listVal v B = c ⊞ d := by rw [O.add_comm, O.add_sub_cancel]
                rw [hcd, nsmul_add_right, O.add_assoc, O.add_comm (nsmul 30 d), ← O.add_assoc, ← nsmul_add]
              rw [htotL, htotR, O.add_comm _ (nsmul 30 d), O.add_comm (nsmul 36 c) (nsmul 30 d)] at hcomb
              exact O.le_of_add_le_add_left hcomb

/-- **Benchmark-Bundle Lower Bound**: any subset `P` with all items `0 ≼ v g ≼ c` and
    `17 • c ≼ 10 • v(P)` satisfies `36 • c ≼ listVal (w36 c ∘ v) P`. -/
private theorem benchmark_bundle_w36_ge_36c {m : Nat} {v : Fin m → α} (hv : ∀ g, O.zero ≼ v g)
    {c : α} (hc : O.zero ≼ c) (hc_ne : c ≠ O.zero)
    {P : List (Fin m)} (hPnd : P.Nodup) (hPcap : ∀ g ∈ P, v g ≼ c)
    (h17 : nsmul 17 c ≼ nsmul 10 (listVal v P)) :
    nsmul 36 c ≼ listVal (fun g => w36 c (v g)) P := by
  let isBig : Fin m → Bool := fun g => @decide (¬(nsmul 10 (v g) ≼ nsmul 7 c)) (Classical.propDecidable _)
  let bigs := P.filter isBig
  let smalls := P.filter (fun g => !isBig g)
  have hsplitW := listVal_filter_split (fun g => w36 c (v g)) isBig P
  have hsplitV := listVal_filter_split v isBig P
  have hbig_val : ∀ g ∈ bigs, w36 c (v g) = nsmul 18 c := fun g hg =>
    w36_eq_18c_of_gt_7_10 hc (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hg).2)
  have hsmall_le7 : ∀ g ∈ smalls, nsmul 10 (v g) ≼ nsmul 7 c := fun g hg => by
    have hnot : isBig g = false := by
      have := (List.mem_filter.mp hg).2; cases hb : isBig g <;> simp [hb] at this ⊢
    apply Classical.byContradiction; intro hgt
    have ht : isBig g = true := @decide_eq_true _ (Classical.propDecidable _) hgt
    rw [ht] at hnot; exact Bool.noConfusion hnot
  cases hB : bigs with
  | nil =>
    -- Case 0: zero items above 7c/10
    have hall7 : ∀ g ∈ P, nsmul 10 (v g) ≼ nsmul 7 c := fun g hg =>
      hsmall_le7 g (List.mem_filter.mpr ⟨hg, by
        cases hb : isBig g with
        | false => rfl
        | true =>
          have hm : g ∈ bigs := List.mem_filter.mpr ⟨hg, hb⟩
          rw [hB] at hm; cases hm⟩)
    have h24 : nsmul 24 (listVal v P) ≼ listVal (fun g => w36 c (v g)) P := by
      rw [← listVal_nsmul]
      exact listVal_le_of_pointwise _ _ P (fun g hg => w36_ge_24x_of_le_7_10 (hv g) (hall7 g hg))
    have hmul10 : nsmul 10 (nsmul 36 c) ≼ nsmul 10 (listVal (fun g => w36 c (v g)) P) := by
      have h1 : nsmul 24 (nsmul 17 c) ≼ nsmul 24 (nsmul 10 (listVal v P)) := nsmul_le_nsmul_left 24 h17
      have h2 : nsmul 10 (nsmul 24 (listVal v P)) ≼ nsmul 10 (listVal (fun g => w36 c (v g)) P) :=
        nsmul_le_nsmul_left 10 h24
      rw [← nsmul_mul, ← nsmul_mul] at h1
      rw [← nsmul_mul] at h2 ⊢
      exact O.le_trans (nsmul_le_nsmul_right hc (by omega : 360 ≤ 408)) (O.le_trans h1 h2)
    exact le_of_nsmul_le_nsmul (by omega : 0 < 10) hmul10
  | cons g0 restB =>
    cases restB with
    | cons g1 restB2 =>
      -- Case ≥ 2: at least two items above 7c/10, each contributing 18c
      have hge18 : nsmul bigs.length (nsmul 18 c) ≼ listVal (fun g => w36 c (v g)) bigs :=
        const_le_listVal _ bigs _ (fun g hg => by rw [hbig_val g hg]; exact O.le_refl _)
      rw [← nsmul_mul] at hge18
      have hlen2 : 2 ≤ bigs.length := by rw [hB]; simp
      have h36 : nsmul 36 c ≼ listVal (fun g => w36 c (v g)) bigs :=
        O.le_trans (nsmul_le_nsmul_right hc (by omega : 36 ≤ bigs.length * 18)) hge18
      rw [← hsplitW]
      exact O.le_trans h36 (le_add_of_nonneg_right (listVal_nonneg (fun g => w36_nonneg hc (hv g)) smalls))
    | nil =>
      -- Case 1: exactly one item `g0` above 7c/10; prove `18c ≼ listVal w36 smalls`
      have hg0_mem : g0 ∈ bigs := by rw [hB]; exact List.mem_cons_self ..
      have hg0_P : g0 ∈ P := (List.mem_filter.mp hg0_mem).1
      have hg0_w : listVal (fun g => w36 c (v g)) bigs = nsmul 18 c := by
        rw [hB, listVal, listVal, O.add_zero]; exact hbig_val g0 hg0_mem
      have hg0_v : listVal v bigs = v g0 := by rw [hB, listVal, listVal, O.add_zero]
      have h7_small : nsmul 7 c ≼ nsmul 10 (listVal v smalls) := by
        rw [← hsplitV, hg0_v, nsmul_add_right] at h17
        have h10c : nsmul 10 (v g0) ≼ nsmul 10 c := nsmul_le_nsmul_left 10 (hPcap g0 hg0_P)
        have htr := O.le_trans h17 (add_le_add_right h10c _)
        have hsp : nsmul 17 c = nsmul 10 c ⊞ nsmul 7 c := nsmul_add 10 7 c
        rw [hsp] at htr
        exact O.le_of_add_le_add_left htr
      have hsmall_nd : smalls.Nodup := nodup_filter _ hPnd
      have h18_small : nsmul 18 c ≼ listVal (fun g => w36 c (v g)) smalls := by
        by_cases hmed : ∃ q ∈ smalls, c ≼ nsmul 2 (v q)
        · -- Subcase C1: some `q ∈ smalls` has `2 v(q) ≽ c`
          obtain ⟨q, hq_mem, hq_ge⟩ := hmed
          have hq_eq : w36 c (v q) = nsmul 30 (v q) ⊟ nsmul 3 c :=
            w36_eq_30x_sub_3c_of_ge_half hc hc_ne hq_ge (hsmall_le7 q hq_mem)
          have hq_ge12 : nsmul 12 c ≼ w36 c (v q) := by
            rw [hq_eq, le_sub_iff, ← nsmul_add]
            have := nsmul_le_nsmul_left 15 hq_ge; rwa [← nsmul_mul] at this
          let Q' := eraseOne q smalls
          have hQ'_splitW := listVal_eraseOne (fun g => w36 c (v g)) hq_mem
          have hQ'_splitV := listVal_eraseOne v hq_mem
          by_cases hsec : ∃ y ∈ Q', c ≼ nsmul 5 (v y)
          · obtain ⟨y, hy_mem, hy_ge⟩ := hsec
            have hy_ge6 : nsmul 6 c ≼ w36 c (v y) := w36_ge_6c_of_ge_fifth hc hy_ge
            have hy_inQ : w36 c (v y) ≼ listVal (fun g => w36 c (v g)) Q' :=
              mem_val_le_listVal (fun g => w36_nonneg hc (hv g)) hy_mem
            rw [← hQ'_splitW]
            have hsum := add_le_add (O.le_trans hy_ge6 hy_inQ) hq_ge12
            rwa [← nsmul_add] at hsum
          · have hQ'_lo : ∀ y ∈ Q', nsmul 5 (v y) ≼ c := fun y hy =>
              (lt_of_not_le (fun h => hsec ⟨y, hy, h⟩)).1
            have hQ'_w : listVal (fun g => w36 c (v g)) Q' = nsmul 30 (listVal v Q') := by
              rw [← listVal_nsmul]
              have hpt : ∀ y ∈ Q', w36 c (v y) = nsmul 30 (v y) := fun y hy => by
                unfold w36; rw [ite_eq_left (hQ'_lo y hy)]
              have heq_l : ∀ (L : List (Fin m)), (∀ y ∈ L, w36 c (v y) = nsmul 30 (v y)) →
                  listVal (fun g => w36 c (v g)) L = listVal (fun g => nsmul 30 (v g)) L := by
                intro L hL
                induction L with
                | nil => rfl
                | cons a r ih => rw [listVal, listVal, hL a (List.mem_cons_self ..), ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
              exact heq_l Q' hpt
            rw [← hQ'_splitW, hQ'_w, hq_eq]
            have hrhs : nsmul 30 (listVal v Q') ⊞ (nsmul 30 (v q) ⊟ nsmul 3 c) =
                nsmul 30 (listVal v smalls) ⊟ nsmul 3 c := by
              have h1 : (nsmul 30 (listVal v Q') ⊞ (nsmul 30 (v q) ⊟ nsmul 3 c)) ⊞ nsmul 3 c =
                  nsmul 30 (listVal v smalls) := by
                rw [O.add_assoc, O.add_sub_cancel, ← nsmul_add_right, hQ'_splitV]
              rw [← h1, O.sub_add_cancel]
            rw [hrhs, le_sub_iff, ← nsmul_add]
            have h21 := nsmul_le_nsmul_left 3 h7_small
            rw [← nsmul_mul, ← nsmul_mul] at h21; exact h21
        · -- Subcase C2: every `g ∈ smalls` satisfies `2 v(g) ≺ c`
          have hall_lt2 : ∀ g ∈ smalls, nsmul 2 (v g) ≼ c := fun g hg =>
            (lt_of_not_le (fun h => hmed ⟨g, hg, h⟩)).1
          let isHi : Fin m → Bool := fun g => @decide (¬(nsmul 5 (v g) ≼ c)) (Classical.propDecidable _)
          let Qhi := smalls.filter isHi
          let Qlo := smalls.filter (fun g => !isHi g)
          have hspW : listVal (fun g => w36 c (v g)) Qhi ⊞ listVal (fun g => w36 c (v g)) Qlo =
              listVal (fun g => w36 c (v g)) smalls :=
            listVal_filter_split (fun g => w36 c (v g)) isHi smalls
          have hspV : listVal v Qhi ⊞ listVal v Qlo = listVal v smalls :=
            listVal_filter_split v isHi smalls
          have hQlo_w : listVal (fun g => w36 c (v g)) Qlo = nsmul 30 (listVal v Qlo) := by
            rw [← listVal_nsmul]
            have hlo : ∀ g ∈ Qlo, w36 c (v g) = nsmul 30 (v g) := fun g hg => by
              have h5 : nsmul 5 (v g) ≼ c := by
                apply Classical.byContradiction; intro hnot
                have ht : isHi g = true := @decide_eq_true _ (Classical.propDecidable _) hnot
                have hf := (List.mem_filter.mp hg).2
                rw [ht] at hf; exact Bool.noConfusion hf
              unfold w36; rw [ite_eq_left h5]
            have heq_l : ∀ (L : List (Fin m)), (∀ y ∈ L, w36 c (v y) = nsmul 30 (v y)) →
                listVal (fun g => w36 c (v g)) L = listVal (fun g => nsmul 30 (v g)) L := by
              intro L hL
              induction L with
              | nil => rfl
              | cons a r ih => rw [listVal, listVal, hL a (List.mem_cons_self ..), ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
            exact heq_l Qlo hlo
          have hQhi_eq : ∀ g ∈ Qhi, w36 c (v g) = nsmul 20 (v g) ⊞ nsmul 2 c := fun g hg => by
            have hnot5 : ¬(nsmul 5 (v g) ≼ c) :=
              @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hg).2
            have hle2 : nsmul 2 (v g) ≼ c := hall_lt2 g (List.mem_filter.mp hg).1
            unfold w36; rw [ite_eq_right hnot5, ite_eq_left hle2]
          have hQhi_ge6 : ∀ g ∈ Qhi, nsmul 6 c ≼ w36 c (v g) := fun g hg => by
            have hnot5 : ¬(nsmul 5 (v g) ≼ c) :=
              @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hg).2
            exact w36_ge_6c_of_ge_fifth hc (lt_of_not_le hnot5).1
          cases hQh : Qhi with
          | nil =>
            rw [← hspW, hQh, listVal, zero_add, hQlo_w]
            have hVeq : listVal v Qlo = listVal v smalls := by
              rw [← hspV, hQh, listVal, zero_add]
            rw [hVeq]
            have h21 := nsmul_le_nsmul_left 3 h7_small
            rw [← nsmul_mul, ← nsmul_mul] at h21
            exact O.le_trans (nsmul_le_nsmul_right hc (by omega : 18 ≤ 21)) h21
          | cons g1 r1 =>
            cases r1 with
            | nil =>
              have hg1_hi : g1 ∈ Qhi := by rw [hQh]; exact List.mem_cons_self ..
              have hg1_sm : g1 ∈ smalls := (List.mem_filter.mp hg1_hi).1
              have h10g1 : nsmul 10 (v g1) ≼ nsmul 5 c := by
                have := nsmul_le_nsmul_left 5 (hall_lt2 g1 hg1_sm)
                rwa [← nsmul_mul] at this
              have h21 := nsmul_le_nsmul_left 3 h7_small
              rw [← nsmul_mul, ← nsmul_mul] at h21
              rw [← hspV, hQh, listVal, listVal, O.add_zero, nsmul_add_right] at h21
              have hgoal : nsmul 18 c ⊞ nsmul 10 (v g1) ≼
                  listVal (fun g => w36 c (v g)) smalls ⊞ nsmul 10 (v g1) := by
                rw [← hspW, hQh, listVal, listVal, O.add_zero, hQhi_eq g1 hg1_hi, hQlo_w]
                have hrhs : ((nsmul 20 (v g1) ⊞ nsmul 2 c) ⊞ nsmul 30 (listVal v Qlo)) ⊞ nsmul 10 (v g1) =
                    (nsmul 30 (v g1) ⊞ nsmul 30 (listVal v Qlo)) ⊞ nsmul 2 c := by
                  calc ((nsmul 20 (v g1) ⊞ nsmul 2 c) ⊞ nsmul 30 (listVal v Qlo)) ⊞ nsmul 10 (v g1)
                    _ = ((nsmul 20 (v g1) ⊞ nsmul 30 (listVal v Qlo)) ⊞ nsmul 2 c) ⊞ nsmul 10 (v g1) := by
                          rw [O.add_assoc (nsmul 20 (v g1)), O.add_comm (nsmul 2 c), ← O.add_assoc]
                    _ = (nsmul 20 (v g1) ⊞ nsmul 30 (listVal v Qlo)) ⊞ (nsmul 10 (v g1) ⊞ nsmul 2 c) := by
                          rw [O.add_assoc, O.add_comm (nsmul 2 c)]
                    _ = ((nsmul 20 (v g1) ⊞ nsmul 30 (listVal v Qlo)) ⊞ nsmul 10 (v g1)) ⊞ nsmul 2 c := by
                          rw [← O.add_assoc]
                    _ = ((nsmul 20 (v g1) ⊞ nsmul 10 (v g1)) ⊞ nsmul 30 (listVal v Qlo)) ⊞ nsmul 2 c := by
                          rw [O.add_assoc (nsmul 20 (v g1)), O.add_comm (nsmul 30 (listVal v Qlo)), ← O.add_assoc]
                    _ = (nsmul 30 (v g1) ⊞ nsmul 30 (listVal v Qlo)) ⊞ nsmul 2 c := by rw [← nsmul_add]
                rw [hrhs]
                calc nsmul 18 c ⊞ nsmul 10 (v g1)
                  _ ≼ nsmul 18 c ⊞ nsmul 5 c := O.add_le_add_left h10g1 _
                  _ = nsmul 21 c ⊞ nsmul 2 c := by rw [← nsmul_add, ← nsmul_add]
                  _ ≼ (nsmul 30 (v g1) ⊞ nsmul 30 (listVal v Qlo)) ⊞ nsmul 2 c := add_le_add_right h21 _
              rw [O.add_comm _ (nsmul 10 (v g1)), O.add_comm (listVal _ smalls) (nsmul 10 (v g1))] at hgoal
              exact O.le_of_add_le_add_left hgoal
            | cons g2 r2 =>
              cases r2 with
              | nil =>
                have hg1_hi : g1 ∈ Qhi := by rw [hQh]; exact List.mem_cons_self ..
                have hg2_hi : g2 ∈ Qhi := by rw [hQh]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                rw [← hspW, hQh, listVal, listVal, listVal, O.add_zero,
                    hQhi_eq g1 hg1_hi, hQhi_eq g2 hg2_hi, hQlo_w]
                have h20lo : nsmul 20 (listVal v Qlo) ≼ nsmul 30 (listVal v Qlo) :=
                  nsmul_le_nsmul_right (listVal_nonneg hv Qlo) (by omega : 20 ≤ 30)
                have h14 := nsmul_le_nsmul_left 2 h7_small
                rw [← nsmul_mul, ← nsmul_mul, ← hspV, hQh, listVal, listVal, listVal, O.add_zero,
                    nsmul_add_right, nsmul_add_right] at h14
                have hrearr : ((nsmul 20 (v g1) ⊞ nsmul 2 c) ⊞ (nsmul 20 (v g2) ⊞ nsmul 2 c)) ⊞ nsmul 20 (listVal v Qlo) =
                    ((nsmul 20 (v g1) ⊞ nsmul 20 (v g2)) ⊞ nsmul 20 (listVal v Qlo)) ⊞ nsmul 4 c := by
                  have h4 : nsmul 4 c = nsmul 2 c ⊞ nsmul 2 c := nsmul_add 2 2 c
                  rw [h4]
                  have swap4 : ∀ a b e f : α, (a ⊞ b) ⊞ (e ⊞ f) = (a ⊞ e) ⊞ (b ⊞ f) := fun a b e f => by
                    calc (a ⊞ b) ⊞ (e ⊞ f)
                      _ = a ⊞ (b ⊞ (e ⊞ f)) := O.add_assoc ..
                      _ = a ⊞ ((b ⊞ e) ⊞ f) := by rw [O.add_assoc b e f]
                      _ = a ⊞ ((e ⊞ b) ⊞ f) := by rw [O.add_comm b e]
                      _ = a ⊞ (e ⊞ (b ⊞ f)) := by rw [O.add_assoc e b f]
                      _ = (a ⊞ e) ⊞ (b ⊞ f) := (O.add_assoc ..).symm
                  rw [swap4 (nsmul 20 (v g1)), O.add_assoc, O.add_comm (nsmul 2 c ⊞ nsmul 2 c), ← O.add_assoc]
                calc nsmul 18 c
                  _ = nsmul 14 c ⊞ nsmul 4 c := nsmul_add 14 4 c
                  _ ≼ ((nsmul 20 (v g1) ⊞ nsmul 20 (v g2)) ⊞ nsmul 20 (listVal v Qlo)) ⊞ nsmul 4 c :=
                        add_le_add_right h14 _
                  _ = ((nsmul 20 (v g1) ⊞ nsmul 2 c) ⊞ (nsmul 20 (v g2) ⊞ nsmul 2 c)) ⊞ nsmul 20 (listVal v Qlo) :=
                        hrearr.symm
                  _ ≼ ((nsmul 20 (v g1) ⊞ nsmul 2 c) ⊞ (nsmul 20 (v g2) ⊞ nsmul 2 c)) ⊞ nsmul 30 (listVal v Qlo) :=
                        O.add_le_add_left h20lo _
              | cons g3 r3 =>
                -- `|Qhi| ≥ 3`: each contributes ≥ 6c
                have hge6 := const_le_listVal (fun g => w36 c (v g)) Qhi (nsmul 6 c) hQhi_ge6
                rw [← nsmul_mul] at hge6
                have hlen3 : 3 ≤ Qhi.length := by rw [hQh]; simp
                have h18 : nsmul 18 c ≼ listVal (fun g => w36 c (v g)) Qhi :=
                  O.le_trans (nsmul_le_nsmul_right hc (by omega : 18 ≤ Qhi.length * 6)) hge6
                rw [← hspW]
                exact O.le_trans h18 (le_add_of_nonneg_right (listVal_nonneg (fun g => w36_nonneg hc (hv g)) Qlo))
      rw [← hsplitW, hg0_w]
      have h36 : nsmul 36 c = nsmul 18 c ⊞ nsmul 18 c := nsmul_add 18 18 c
      rw [h36]
      exact O.add_le_add_left h18_small (nsmul 18 c)

/-- Helper: remove one occurrence of a bundle at a known index from a list of bundles. -/
private def removeAt {A : Type} : Nat → List A → List A
  | _, [] => []
  | 0, _ :: rest => rest
  | k + 1, a :: rest => a :: removeAt k rest

private theorem removeAt_length {A : Type} (idx : Nat) (L : List A) (h : idx < L.length) :
    (removeAt idx L).length + 1 = L.length := by
  induction L generalizing idx with
  | nil => simp at h
  | cons a rest ih =>
    cases idx with
    | zero => simp [removeAt]
    | succ k => simp [removeAt]; have := ih k (by simp at h; omega); omega

private theorem mem_of_mem_removeAt {A : Type} {idx : Nat} {x : A} {L : List A}
    (h : x ∈ removeAt idx L) : x ∈ L := by
  induction L generalizing idx with
  | nil => simp [removeAt] at h
  | cons a rest ih =>
    cases idx with
    | zero => exact List.mem_cons_of_mem _ h
    | succ k =>
      rcases List.mem_cons.mp h with rfl | hr
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hr)

private theorem sumNat_map_removeAt {A : Type} (f : A → Nat) (idx : Nat) (L : List A) (h : idx < L.length) :
    sumNat ((removeAt idx L).map f) + f (L[idx]'h) = sumNat (L.map f) := by
  induction L generalizing idx with
  | nil => simp at h
  | cons a rest ih =>
    cases idx with
    | zero => simp [removeAt, sumNat]; omega
    | succ k =>
      simp only [removeAt, List.map_cons, sumNat, List.getElem_cons_succ]
      have := ih k (by simp at h; omega); omega

private theorem exists_bundle_with_mem {m : Nat} {g : Fin m} {L : List (List (Fin m))}
    (hpos : 0 < sumNat (L.map (countIn g))) : ∃ idx, ∃ (h : idx < L.length), g ∈ L[idx]'h := by
  induction L with
  | nil => simp [sumNat] at hpos
  | cons B rest ih =>
    simp only [List.map_cons, sumNat] at hpos
    by_cases hB : 0 < countIn g B
    · exact ⟨0, by simp, mem_iff_countIn_pos.mpr hB⟩
    · obtain ⟨k, hk, hmem⟩ := ih (by omega)
      exact ⟨k + 1, by simp; omega, hmem⟩

/-- Core inductive theorem over any duplicate-free active set `U` of goods, separating focal
    bundle `Ai` from the `foreigns` list so duplicate empty bundles never collide. -/
private theorem three_witness_mms_subset {m : Nat} {v : Fin m → α} (hv : ∀ g, O.zero ≼ v g) :
    ∀ (fLen : Nat) (U Ai : List (Fin m)) (foreigns P : List (List (Fin m))),
      foreigns.length = fLen →
      U.Nodup →
      Ai.Nodup →
      (∀ B ∈ foreigns, B.Nodup) →
      (∀ g : Fin m, countIn g Ai + sumNat (foreigns.map (countIn g)) = countIn g U) →
      (∀ B ∈ foreigns, ∃ W : List (Fin m), W.Nodup ∧ (∀ g ∈ W, g ∈ B) ∧ W.length = min 3 B.length ∧
        ∀ g ∈ W, listVal v B ⊟ v g ≼ listVal v Ai) →
      P.length = foreigns.length + 1 →
      (∀ B ∈ P, B.Nodup) →
      (∀ g : Fin m, sumNat (P.map (countIn g)) = countIn g U) →
      ∃ B ∈ P, nsmul 10 (listVal v B) ≼ nsmul 17 (listVal v Ai) := by
  intro fLen
  induction fLen with
  | zero =>
    intro U Ai foreigns P hfLen _ _ _ hpartA _ hPlen _ hpartP
    cases foreigns with
    | cons _ _ => simp at hfLen
    | nil =>
      cases P with
      | nil => simp at hPlen
      | cons B rest =>
        cases rest with
        | cons _ _ => simp at hPlen
        | nil =>
          refine ⟨B, List.mem_cons_self .., ?_⟩
          have heq : listVal v B = listVal v Ai := by
            apply listVal_eq_of_count_eq
            intro g
            have h1 := hpartA g; have h2 := hpartP g
            simp [sumNat] at h1 h2; omega
          rw [heq]
          exact nsmul_le_nsmul_right (listVal_nonneg hv Ai) (by omega : 10 ≤ 17)
  | succ fPrev ih =>
    intro U Ai foreigns P hfLen hUnd hAind hFnd hpartA hwit hPlen hPnd hpartP
    let c := listVal v Ai
    have hc : O.zero ≼ c := listVal_nonneg hv Ai
    -- Case 0: `c = 0` — handled directly by pigeonhole on positive goods
    by_cases hc0 : c = O.zero
    · have hpos_in_sing : ∀ g ∈ U, v g ≠ O.zero → ∃ idx, ∃ (h : idx < foreigns.length), foreigns[idx]'h = [g] := by
        intro g hgU hgv
        have hcntU : countIn g U = 1 := by
          have hle := countIn_le_one_of_nodup hUnd g
          have hpos := mem_iff_countIn_pos.mp hgU; omega
        have hsum := hpartA g
        rw [hcntU] at hsum
        by_cases hgAi : g ∈ Ai
        · have hle : v g ≼ c := mem_val_le_listVal hv hgAi
          rw [hc0] at hle
          exact False.elim (hgv (O.le_antisymm hle (hv g)))
        · have hAi0 : countIn g Ai = 0 := by
            apply Classical.byContradiction; intro hne
            exact hgAi (mem_iff_countIn_pos.mpr (by omega))
          obtain ⟨idx, hidx, hgB⟩ := exists_bundle_with_mem (by omega : 0 < sumNat (foreigns.map (countIn g)))
          let B := foreigns[idx]'hidx
          have hBmem : B ∈ foreigns := List.getElem_mem hidx
          have hBnd := hFnd B hBmem
          by_cases hBlen : B.length = 1
          · cases hBeq : B with
            | nil => rw [hBeq] at hBlen; simp at hBlen
            | cons x rest =>
              cases rest with
              | cons _ _ => rw [hBeq] at hBlen; simp at hBlen
              | nil =>
                have hgx : g = x := by
                  have : g ∈ [x] := hBeq ▸ hgB; simpa using this
                subst hgx
                exact ⟨idx, hidx, hBeq⟩
          · have hBge2 : 2 ≤ B.length := by
              have hgB' : g ∈ B := hgB
              cases hBeq : B with
              | nil => rw [hBeq] at hgB'; cases hgB'
              | cons _ rest =>
                cases rest with
                | nil => rw [hBeq] at hBlen; simp at hBlen
                | cons _ _ => simp
            obtain ⟨W, hWnd, hWsub, hWlen, hWef1⟩ := hwit B hBmem
            have hWge2 : 2 ≤ W.length := by omega
            cases hWeq : W with
            | nil => rw [hWeq] at hWge2; simp at hWge2
            | cons w1 rw1 =>
              cases rw1 with
              | nil => rw [hWeq] at hWge2; simp at hWge2
              | cons w2 _ =>
                rw [hWeq, List.nodup_cons] at hWnd
                have hw12 : w1 ≠ w2 := fun h => hWnd.1 (h ▸ List.mem_cons_self ..)
                have hex_other : ∃ h ∈ W, h ≠ g := by
                  by_cases h1 : w1 = g
                  · exact ⟨w2, by rw [hWeq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..),
                           fun h => hw12 (h1.trans h.symm)⟩
                  · exact ⟨w1, by rw [hWeq]; exact List.mem_cons_self .., h1⟩
                obtain ⟨h, hhW, hhg⟩ := hex_other
                have htwo := two_mem_val_le_listVal hv hBnd hgB (hWsub h hhW) (Ne.symm hhg)
                have hef : listVal v B ⊟ v h ≼ c := hWef1 h hhW
                rw [hc0] at hef
                have hvg0 : v g ≼ O.zero := O.le_trans (le_sub_iff.mpr htwo) hef
                exact False.elim (hgv (O.le_antisymm hvg0 (hv g)))
      -- Count positive goods in `U`: at most `foreigns.length`, whereas `P.length = foreigns.length + 1`
      let posGoods := U.filter (fun g => @decide (v g ≠ O.zero) (Classical.propDecidable _))
      have hpos_nd : posGoods.Nodup := nodup_filter _ hUnd
      have hpos_le : posGoods.length ≤ foreigns.length := by
        let fIdx : Fin m → Nat := fun g =>
          @dite _ (g ∈ U ∧ v g ≠ O.zero) (Classical.propDecidable _)
            (fun h => Classical.choose (hpos_in_sing g h.1 h.2)) (fun _ => 0)
        have hmem_rng : ∀ g ∈ posGoods, fIdx g ∈ List.range foreigns.length := by
          intro g hg
          have hgU := (List.mem_filter.mp hg).1
          have hgv : v g ≠ O.zero := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hg).2
          dsimp only [fIdx]
          rw [dite_eq_left (⟨hgU, hgv⟩ : g ∈ U ∧ v g ≠ O.zero)]
          exact List.mem_range.mpr (Classical.choose (Classical.choose_spec (hpos_in_sing g hgU hgv)))
        have hinj : ∀ a ∈ posGoods, ∀ b ∈ posGoods, fIdx a = fIdx b → a = b := by
          intro a ha b hb heq
          have haU := (List.mem_filter.mp ha).1
          have hav : v a ≠ O.zero := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp ha).2
          have hbU := (List.mem_filter.mp hb).1
          have hbv : v b ≠ O.zero := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hb).2
          dsimp only [fIdx] at heq
          rw [dite_eq_left (⟨haU, hav⟩ : a ∈ U ∧ v a ≠ O.zero), dite_eq_left (⟨hbU, hbv⟩ : b ∈ U ∧ v b ≠ O.zero)] at heq
          have hsa := Classical.choose_spec (Classical.choose_spec (hpos_in_sing a haU hav))
          have hsb := Classical.choose_spec (Classical.choose_spec (hpos_in_sing b hbU hbv))
          have hlist : [a] = [b] := by
            rw [← hsa, ← hsb]; congr 1
          injection hlist
        have hle := nodup_length_le_of_inj_map posGoods (List.range foreigns.length) fIdx hpos_nd hmem_rng hinj
        rwa [List.length_range] at hle
      -- Every bundle in `P` with a positive good consumes ≥ 1 positive good; since `|posGoods| < P.length`, some bundle has 0!
      have hsum_pos : sumNat (P.map (fun B => (B.filter (fun g => @decide (v g ≠ O.zero) (Classical.propDecidable _))).length)) = posGoods.length := by
        have hcnt_f : ∀ B ∈ P, (B.filter (fun g => @decide (v g ≠ O.zero) (Classical.propDecidable _))).length =
            sumNat (posGoods.map (countIn · B)) := by
          intro B hB
          have h1 : ∀ (L : List (Fin m)), L.Nodup → (∀ g ∈ L, g ∈ posGoods ↔ v g ≠ O.zero) →
              (L.filter (fun g => @decide (v g ≠ O.zero) (Classical.propDecidable _))).length =
              sumNat (posGoods.map (countIn · L)) := by
            intro L hL hiff
            have hf_nd : (L.filter (fun g => @decide (v g ≠ O.zero) (Classical.propDecidable _))).Nodup := nodup_filter _ hL
            have hsum_eq : sumNat (posGoods.map (countIn · L)) =
                (posGoods.filter (fun g => decide (g ∈ L))).length := by
              clear hf_nd hiff
              induction posGoods with
              | nil => simp [sumNat]
              | cons x xs ihp =>
                simp only [List.map_cons, sumNat, List.filter_cons]
                by_cases hxL : x ∈ L
                · have hc1 : countIn x L = 1 := by
                    have := countIn_le_one_of_nodup hL x
                    have := mem_iff_countIn_pos.mp hxL; omega
                  simp [hxL, hc1, ihp]; omega
                · have hc0 : countIn x L = 0 := by
                    apply Classical.byContradiction; intro hne
                    exact hxL (mem_iff_countIn_pos.mpr (by omega))
                  simp [hxL, hc0, ihp]
            rw [hsum_eq]
            have hle1 := nodup_length_le_of_inj_map
              (L.filter (fun g => @decide (v g ≠ O.zero) (Classical.propDecidable _)))
              (posGoods.filter (fun g => decide (g ∈ L))) id hf_nd
              (fun g hg => by
                have hgL := (List.mem_filter.mp hg).1
                have hgv : v g ≠ O.zero := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hg).2
                exact List.mem_filter.mpr ⟨(hiff g hgL).mpr hgv, decide_eq_true hgL⟩)
              (fun _ _ _ _ h => h)
            have hle2 := nodup_length_le_of_inj_map
              (posGoods.filter (fun g => decide (g ∈ L)))
              (L.filter (fun g => @decide (v g ≠ O.zero) (Classical.propDecidable _))) id
              (nodup_filter _ hpos_nd)
              (fun g hg => by
                have hgp := (List.mem_filter.mp hg).1
                have hgL : g ∈ L := of_decide_eq_true (List.mem_filter.mp hg).2
                exact List.mem_filter.mpr ⟨hgL, @decide_eq_true _ (Classical.propDecidable _) ((hiff g hgL).mp hgp)⟩)
              (fun _ _ _ _ h => h)
            omega
          apply h1 B (hPnd B hB)
          intro g hgB
          have hgU : g ∈ U := by
            apply mem_iff_countIn_pos.mpr
            rw [← hpartP g]
            have hle := le_sumNat_of_mem (countIn g) hB
            have hpos := mem_iff_countIn_pos.mp hgB; omega
          simp only [posGoods, List.mem_filter, hgU, true_and]
          constructor
          · exact @of_decide_eq_true _ (Classical.propDecidable _)
          · exact @decide_eq_true _ (Classical.propDecidable _)
        rw [sumNat_map_congr hcnt_f]
        have hswap : ∀ (G : List (Fin m)) (L : List (List (Fin m))),
            sumNat (L.map (fun B => sumNat (G.map (countIn · B)))) =
            sumNat (G.map (fun g => sumNat (L.map (countIn g)))) := by
          intro G L
          induction L with
          | nil =>
            simp only [List.map_nil, sumNat, sumNat_map_const, Nat.mul_zero]
          | cons B rest ihL =>
            simp only [List.map_cons, sumNat, ihL]
            have hadd : ∀ (X : List (Fin m)) (f1 f2 : Fin m → Nat),
                sumNat (X.map f1) + sumNat (X.map f2) = sumNat (X.map (fun g => f1 g + f2 g)) := by
              intro X f1 f2
              induction X with
              | nil => rfl
              | cons a r ihx => simp only [List.map_cons, sumNat]; omega
            exact hadd G (fun g => countIn g B) (fun g => sumNat (rest.map (countIn g)))
        rw [hswap posGoods P]
        have h1 : ∀ g ∈ posGoods, sumNat (P.map (countIn g)) = 1 := fun g hg => by
          rw [hpartP g]
          have hgU := (List.mem_filter.mp hg).1
          have hle := countIn_le_one_of_nodup hUnd g
          have hpos := mem_iff_countIn_pos.mp hgU; omega
        rw [sumNat_map_congr h1, sumNat_map_const]; omega
      have hex_zero : ∃ B ∈ P, (B.filter (fun g => @decide (v g ≠ O.zero) (Classical.propDecidable _))).length = 0 := by
        apply Classical.byContradiction; intro hno
        have hall1 : ∀ B ∈ P, 1 ≤ (B.filter (fun g => @decide (v g ≠ O.zero) (Classical.propDecidable _))).length := by
          intro B hB
          have hne : (B.filter (fun g => @decide (v g ≠ O.zero) (Classical.propDecidable _))).length ≠ 0 :=
            fun h => hno ⟨B, hB, h⟩
          omega
        have hge : P.length ≤ sumNat (P.map (fun B => (B.filter (fun g => @decide (v g ≠ O.zero) (Classical.propDecidable _))).length)) := by
          have haux : ∀ (L : List (List (Fin m))) (f : List (Fin m) → Nat), (∀ B ∈ L, 1 ≤ f B) → L.length ≤ sumNat (L.map f) := by
            intro L f h1
            induction L with
            | nil => exact Nat.le_refl 0
            | cons B r ihl =>
              have hb := h1 B (List.mem_cons_self ..)
              have hr := ihl (fun X hX => h1 X (List.mem_cons_of_mem _ hX))
              simp [sumNat]; omega
          exact haux P _ hall1
        omega
      obtain ⟨B, hBP, hB0⟩ := hex_zero
      refine ⟨B, hBP, ?_⟩
      have hallz : ∀ g ∈ B, v g = O.zero := fun g hg => by
        apply Classical.byContradiction; intro hne
        have hm : g ∈ B.filter (fun x => @decide (v x ≠ O.zero) (Classical.propDecidable _)) :=
          List.mem_filter.mpr ⟨hg, @decide_eq_true _ (Classical.propDecidable _) hne⟩
        cases hf : B.filter (fun x => @decide (v x ≠ O.zero) (Classical.propDecidable _)) with
        | nil => rw [hf] at hm; cases hm
        | cons _ _ => rw [hf] at hB0; simp at hB0
      change nsmul 10 (listVal v B) ≼ nsmul 17 c
      rw [listVal_zero_of_all_zero v B hallz, hc0, nsmul_zero_val, nsmul_zero_val]
      exact O.le_refl O.zero
    -- Case `c ≠ 0`: check whether any foreign bundle is a singleton
    · by_cases hsing : ∃ idx, ∃ (h : idx < foreigns.length), (foreigns[idx]'h).length = 1
      · -- Drop foreign singleton `[g*]` and apply induction hypothesis on `fPrev`!
        obtain ⟨sIdx, hsIdx, hsLen⟩ := hsing
        cases hSeq : foreigns[sIdx]'hsIdx with
        | nil => rw [hSeq] at hsLen; simp at hsLen
        | cons gStar restS =>
          cases restS with
          | cons _ _ => rw [hSeq] at hsLen; simp at hsLen
          | nil =>
            have hgStar_U : gStar ∈ U := by
              apply mem_iff_countIn_pos.mpr
              rw [← hpartA gStar]
              have hle := le_sumNat_of_mem (countIn gStar) (List.getElem_mem hsIdx)
              rw [hSeq] at hle; simp [countIn] at hle; omega
            let U' := eraseOne gStar U
            let foreigns' := removeAt sIdx foreigns
            have hF'_len : foreigns'.length = fPrev := by
              have := removeAt_length sIdx foreigns hsIdx
              dsimp only [foreigns']; omega
            have hpartA' : ∀ g : Fin m, countIn g Ai + sumNat (foreigns'.map (countIn g)) = countIn g U' := by
              intro g
              have h1 := hpartA g
              have h2 := sumNat_map_removeAt (countIn g) sIdx foreigns hsIdx
              have h3 := countIn_eraseOne gStar g U hgStar_U
              rw [hSeq] at h2; simp only [countIn, Nat.add_zero] at h2
              dsimp only [foreigns', U']
              by_cases he : gStar = g
              · subst he; simp only [↓reduceIte] at h2 h3; omega
              · simp only [he, ↓reduceIte] at h2 h3; omega
            -- Locate `gStar` in `P`, remove its bundle `P0`, and merge `eraseOne gStar P0` into a surviving bundle
            have hposP : 0 < sumNat (P.map (countIn gStar)) := by
              rw [hpartP gStar]; exact mem_iff_countIn_pos.mp hgStar_U
            obtain ⟨pIdx, hpIdx, hgStar_P⟩ := exists_bundle_with_mem hposP
            let P0 := P[pIdx]'hpIdx
            let Prest := removeAt pIdx P
            have hPrest_len : Prest.length = fPrev + 1 := by
              have := removeAt_length pIdx P hpIdx
              dsimp only [Prest]; omega
            cases hPr : Prest with
            | nil => rw [hPr] at hPrest_len; simp at hPrest_len
            | cons P1 Ptail =>
              let P0rem := eraseOne gStar P0
              let P' := (P1 ++ P0rem) :: Ptail
              have hP'_len : P'.length = foreigns'.length + 1 := by
                simp only [P', List.length_cons]
                rw [hPr] at hPrest_len; simp only [List.length_cons] at hPrest_len
                omega
              have hpartP' : ∀ g : Fin m, sumNat (P'.map (countIn g)) = countIn g U' := by
                intro g
                have h1 := hpartP g
                have h2 := sumNat_map_removeAt (countIn g) pIdx P hpIdx
                have h3 := countIn_eraseOne gStar g U hgStar_U
                have h4 := countIn_eraseOne gStar g P0 hgStar_P
                have h5 : sumNat ((removeAt pIdx P).map (countIn g)) = countIn g P1 + sumNat (Ptail.map (countIn g)) := by
                  change sumNat (Prest.map (countIn g)) = _
                  rw [hPr]; rfl
                simp only [P', List.map_cons, sumNat, countIn_append]
                dsimp only [P0rem, P0, U'] at h4 ⊢
                omega
              have hP'_nd : ∀ B ∈ P', B.Nodup := by
                intro B hB
                rcases List.mem_cons.mp hB with rfl | hBtail
                · apply nodup_of_countIn_le_one
                  intro g
                  have h1 := hpartP' g
                  simp only [P', List.map_cons, sumNat] at h1
                  have h2 := countIn_le_one_of_nodup (nodup_eraseOne (a := gStar) hUnd) g
                  dsimp only [U'] at h1
                  omega
                · exact hPnd B (mem_of_mem_removeAt (idx := pIdx) (by change B ∈ Prest; rw [hPr]; exact List.mem_cons_of_mem _ hBtail))
              obtain ⟨B', hB'P', hB'le⟩ := ih U' Ai foreigns' P' hF'_len
                (nodup_eraseOne hUnd) hAind (fun B hB => hFnd B (mem_of_mem_removeAt hB))
                hpartA' (fun B hB => hwit B (mem_of_mem_removeAt hB))
                hP'_len hP'_nd hpartP'
              rcases List.mem_cons.mp hB'P' with rfl | hB'tail
              · refine ⟨P1, mem_of_mem_removeAt (idx := pIdx) (by change P1 ∈ Prest; rw [hPr]; exact List.mem_cons_self ..), ?_⟩
                have hle : listVal v P1 ≼ listVal v (P1 ++ P0rem) := by
                  rw [listVal_append]; exact le_add_of_nonneg_right (listVal_nonneg hv P0rem)
                exact O.le_trans (nsmul_le_nsmul_left 10 hle) hB'le
              · exact ⟨B', mem_of_mem_removeAt (idx := pIdx) (by change B' ∈ Prest; rw [hPr]; exact List.mem_cons_of_mem _ hB'tail), hB'le⟩
      · -- No foreign singletons: every `g ∈ U` satisfies `v g ≼ c`, apply `w36` accounting!
        have hall_cap : ∀ g ∈ U, v g ≼ c := by
          intro g hgU
          by_cases hgAi : g ∈ Ai
          · exact mem_val_le_listVal hv hgAi
          · have hAi0 : countIn g Ai = 0 := by
              apply Classical.byContradiction; intro hne
              exact hgAi (mem_iff_countIn_pos.mpr (by omega))
            have hposF : 0 < sumNat (foreigns.map (countIn g)) := by
              have h1 := hpartA g; have h2 := mem_iff_countIn_pos.mp hgU; omega
            obtain ⟨idx, hidx, hgB⟩ := exists_bundle_with_mem hposF
            let B := foreigns[idx]'hidx
            have hBmem : B ∈ foreigns := List.getElem_mem hidx
            have hBlen_ne1 : B.length ≠ 1 := fun h => hsing ⟨idx, hidx, h⟩
            have hBge2 : 2 ≤ B.length := by
              have hgB' : g ∈ B := hgB
              cases hBeq : B with
              | nil => rw [hBeq] at hgB'; cases hgB'
              | cons _ rest =>
                cases rest with
                | nil => rw [hBeq] at hBlen_ne1; simp at hBlen_ne1
                | cons _ _ => simp
            obtain ⟨W, hWnd, hWsub, hWlen, hWef1⟩ := hwit B hBmem
            have hWge2 : 2 ≤ W.length := by omega
            cases hWeq : W with
            | nil => rw [hWeq] at hWge2; simp at hWge2
            | cons w1 rw1 =>
              cases rw1 with
              | nil => rw [hWeq] at hWge2; simp at hWge2
              | cons w2 _ =>
                rw [hWeq, List.nodup_cons] at hWnd
                have hw12 : w1 ≠ w2 := fun h => hWnd.1 (h ▸ List.mem_cons_self ..)
                have hex_other : ∃ h ∈ W, h ≠ g := by
                  by_cases h1 : w1 = g
                  · exact ⟨w2, by rw [hWeq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..),
                           fun h => hw12 (h1.trans h.symm)⟩
                  · exact ⟨w1, by rw [hWeq]; exact List.mem_cons_self .., h1⟩
                obtain ⟨h, hhW, hhg⟩ := hex_other
                have htwo := two_mem_val_le_listVal hv (hFnd B hBmem) hgB (hWsub h hhW) (Ne.symm hhg)
                exact O.le_trans (le_sub_iff.mpr htwo) (hWef1 h hhW)
        apply Classical.byContradiction; intro hno
        have hall_gt : ∀ B ∈ P, nsmul 17 c ≼ nsmul 10 (listVal v B) := fun B hB =>
          (lt_of_not_le (fun h => hno ⟨B, hB, h⟩)).1
        -- Lower bound from `P`: `P.length • (36 • c) ≼ sumBundleVals w P = listVal w U`
        have hP_lb : nsmul P.length (nsmul 36 c) ≼ listVal (fun g => w36 c (v g)) U := by
          rw [← sumBundleVals_partition_eq (fun g => w36 c (v g)) hpartP]
          apply const_le_sumBundleVals
          intro B hB
          have hBcap : ∀ g ∈ B, v g ≼ c := fun g hg => by
            apply hall_cap g
            apply mem_iff_countIn_pos.mpr
            rw [← hpartP g]
            have hle := le_sumNat_of_mem (countIn g) hB
            have hp := mem_iff_countIn_pos.mp hg; omega
          exact benchmark_bundle_w36_ge_36c hv hc hc0 (hPnd B hB) hBcap (hall_gt B hB)
        -- Upper bound from `Ai :: foreigns`: `listVal w U ≼ 30 • c ⊞ foreigns.length • (36 • c)`
        have hpartAll : ∀ g : Fin m, sumNat ((Ai :: foreigns).map (countIn g)) = countIn g U := fun g => by
          simp only [List.map_cons, sumNat]; exact hpartA g
        have hA_ub : listVal (fun g => w36 c (v g)) U ≼ nsmul 30 c ⊞ nsmul foreigns.length (nsmul 36 c) := by
          rw [← sumBundleVals_partition_eq (fun g => w36 c (v g)) hpartAll]
          simp only [sumBundleVals]
          have hAi_le : listVal (fun g => w36 c (v g)) Ai ≼ nsmul 30 c := by
            have h1 := listVal_le_of_pointwise (fun g => w36 c (v g)) (fun g => nsmul 30 (v g)) Ai
              (fun g _ => w36_le_30x hc)
            rwa [listVal_nsmul] at h1
          have hF_le : sumBundleVals (fun g => w36 c (v g)) foreigns ≼ nsmul foreigns.length (nsmul 36 c) :=
            sumBundleVals_le_const _ foreigns _ (fun B hB => allocated_bundle_w36_le_36c hv hc (hFnd B hB) (hwit B hB))
          exact add_le_add hAi_le hF_le
        -- Combine: `(foreigns.length + 1) • (36 • c) ≼ 30 • c ⊞ foreigns.length • (36 • c)` -> `6 • c ≼ 0`!
        have htr := O.le_trans hP_lb hA_ub
        rw [hPlen, nsmul_succ, O.add_comm (nsmul 30 c)] at htr
        have h36_30 : nsmul 36 c ≼ nsmul 30 c := O.le_of_add_le_add_left htr
        have h6_le0 : nsmul 6 c ≼ O.zero := by
          have hsp : nsmul 36 c = nsmul 30 c ⊞ nsmul 6 c := nsmul_add 30 6 c
          rw [hsp] at h36_30
          have h' : nsmul 30 c ⊞ nsmul 6 c ≼ nsmul 30 c ⊞ O.zero := by rwa [O.add_zero]
          exact O.le_of_add_le_add_left h'
        exact nsmul_ne_of_lt (by omega : 0 < 6) hc (Ne.symm hc0)
          (by rw [nsmul_zero_val]; exact O.le_antisymm (nsmul_nonneg 6 hc) h6_le0)

/-- **Main Tight Welfare Theorem (`3-witness EF1 ⇒ 10/17-MMS`, General Heterogeneous Valuations)**:
    Over ANY `OrderedAddVal α` (`Int`, exact `QVal` ℚ, or any ordered additive group), for ANY
    `n ≥ 1`, ANY nonnegative additive focal valuation `v : Fin m → α`, and ANY complete `n`-bundle
    allocation `A` where focal agent `i < A.length` has at least `min 3 |A[j]|` distinct EF1
    witnesses in every foreign bundle `A[j]` (`j ≠ i`):
    for EVERY complete `n`-partition `P` of `Fin m`, there exists a part `B ∈ P` with
      `10 • v(B) ≼ 17 • v(A[i])`,
    equivalently `v(A[i]) ≥ (10 / 17) * MMS_i(v, n, M)`. -/
theorem three_witness_implies_10_17_mms {α : Type} [O : OrderedAddVal α]
    {n m : Nat} (v : Fin m → α) (hv : ∀ g, O.le O.zero (v g))
    (A : List (List (Fin m))) (i : Nat) (hi : i < A.length)
    (hAlen : A.length = n)
    (hApart : ∀ g : Fin m, sumNat (A.map (countIn g)) = 1)
    (hAnd : ∀ B ∈ A, B.Nodup)
    (h3wit : ∀ (j : Nat) (hj : j < A.length), j ≠ i →
      ∃ W : List (Fin m), W.Nodup ∧ (∀ g ∈ W, g ∈ A[j]'hj) ∧ W.length = min 3 (A[j]'hj).length ∧
        ∀ g ∈ W, O.le (O.sub (listVal v (A[j]'hj)) (v g)) (listVal v (A[i]'hi)))
    (P : List (List (Fin m)))
    (hPlen : P.length = n)
    (hPpart : ∀ g : Fin m, sumNat (P.map (countIn g)) = 1)
    (hPnd : ∀ B ∈ P, B.Nodup) :
    ∃ B ∈ P, O.le (nsmul 10 (listVal v B)) (nsmul 17 (listVal v (A[i]'hi))) := by
  let foreigns := removeAt i A
  have hF_len : foreigns.length + 1 = n := by
    have := removeAt_length i A hi
    dsimp only [foreigns]; omega
  have hpartA : ∀ g : Fin m, countIn g (A[i]'hi) + sumNat (foreigns.map (countIn g)) = countIn g (allFin m) := by
    intro g
    rw [countIn_allFin]
    have h1 := sumNat_map_removeAt (countIn g) i A hi
    have h2 := hApart g
    dsimp only [foreigns]; omega
  have hpartP : ∀ g : Fin m, sumNat (P.map (countIn g)) = countIn g (allFin m) := fun g => by
    rw [countIn_allFin]; exact hPpart g
  have hwit : ∀ B ∈ foreigns, ∃ W : List (Fin m), W.Nodup ∧ (∀ g ∈ W, g ∈ B) ∧ W.length = min 3 B.length ∧
      ∀ g ∈ W, O.le (O.sub (listVal v B) (v g)) (listVal v (A[i]'hi)) := by
    intro B hB
    -- Find index `j ≠ i` in `A` equal to `B`
    have hex_j : ∀ (idx : Nat) (L : List (List (Fin m))), B ∈ removeAt idx L →
        ∃ (j : Nat) (hj : j < L.length), j ≠ idx ∧ L[j]'hj = B := by
      intro idx L
      induction L generalizing idx with
      | nil => intro h; simp [removeAt] at h
      | cons x xs ih =>
        intro h
        cases idx with
        | zero =>
          have h' : B ∈ xs := h
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h'
          exact ⟨k + 1, by simp; omega, by omega, rfl⟩
        | succ k =>
          rcases List.mem_cons.mp h with rfl | hr
          · exact ⟨0, by simp, by omega, rfl⟩
          · obtain ⟨j, hj, hjk, rfl⟩ := ih k hr
            exact ⟨j + 1, by simp; omega, by omega, rfl⟩
    obtain ⟨j, hj, hji, rfl⟩ := hex_j i A hB
    exact h3wit j hj hji
  exact three_witness_mms_subset hv foreigns.length (allFin m) (A[i]'hi) foreigns P
    rfl (nodup_allFin m) (hAnd (A[i]'hi) (List.getElem_mem hi))
    (fun B hB => hAnd B (mem_of_mem_removeAt hB))
    hpartA hwit (by omega) hPnd hpartP

end WelfareMMSProof

/-! ## Section 3: Exact `EFX₀` Witness Threshold `k_* = m - n + 1` -/

section EFX0Threshold

/-- Existential `k`-witness EF1 over arbitrary `OrderedAddVal α`. -/
def IsExistentialKWitnessEF1Alloc {α : Type} [O : OrderedAddVal α] {m : Nat}
    (v : Fin m → α) (n k : Nat) (out : List (List (Fin m))) : Prop :=
  out.length = n ∧
  (∀ g : Fin m, sumNat (out.map (countIn g)) = 1) ∧
  (∀ B ∈ out, B.Nodup) ∧
  (∀ B ∈ out, ∃ W : List (Fin m), W.Nodup ∧ (∀ g ∈ W, g ∈ B) ∧ W.length = min k B.length ∧
    ∀ g ∈ W, ∀ C ∈ out, O.le (O.sub (listVal v B) (v g)) (listVal v C))

/-- Exact `EFX₀` allocation over arbitrary `OrderedAddVal α`. -/
def IsEFX0Alloc {α : Type} [O : OrderedAddVal α] {m : Nat}
    (v : Fin m → α) (n : Nat) (out : List (List (Fin m))) : Prop :=
  out.length = n ∧
  (∀ g : Fin m, sumNat (out.map (countIn g)) = 1) ∧
  (∀ B ∈ out, B.Nodup) ∧
  (∀ B ∈ out, ∀ g ∈ B, ∀ C ∈ out, O.le (O.sub (listVal v B) (v g)) (listVal v C))

private theorem sum_bundle_lengths_eq_m {m : Nat} {out : List (List (Fin m))}
    (hpart : ∀ g : Fin m, sumNat (out.map (countIn g)) = 1) :
    sumNat (out.map List.length) = m := by
  have h1 : ∀ (L : List (List (Fin m))), sumNat (L.map List.length) = L.flatten.length := by
    intro L; induction L with
    | nil => rfl
    | cons B r ih => simp [sumNat, ih]
  rw [h1]
  have hcnt : ∀ g : Fin m, countIn g out.flatten = countIn g (allFin m) := fun g => by
    rw [countIn_flatten_eq, hpart g, countIn_allFin]
  have hnd : out.flatten.Nodup := nodup_of_countIn_le_one (fun g => by rw [hcnt g, countIn_allFin]; exact Nat.le_refl 1)
  have hle1 := nodup_length_le_of_inj_map out.flatten (allFin m) id hnd (fun g _ => mem_allFin m g) (fun _ _ _ _ h => h)
  have hle2 := nodup_length_le_of_inj_map (allFin m) out.flatten id (nodup_allFin m)
    (fun g _ => mem_iff_countIn_pos.mpr (by dsimp only [id]; rw [hcnt g, countIn_allFin]; omega)) (fun _ _ _ _ h => h)
  rw [allFin_length] at hle1 hle2; omega

/-- **Exact EFX₀ Threshold (Sufficiency, Polymorphic over `OrderedAddVal α`)**:
    For `n ≥ 2`, `m > n`, and `k ≥ m - n + 1`, under identical nonnegative additive valuations,
    existential `k`-witness EF1 is equivalent to exact `EFX₀` (even with empty bundles and zero goods). -/
theorem efx0_threshold_sufficient {α : Type} [O : OrderedAddVal α]
    {n m k : Nat} (_hn : 2 ≤ n) (hmn : n < m) (hk : m - n + 1 ≤ k)
    (v : Fin m → α) (hv : ∀ g, O.le O.zero (v g))
    (out : List (List (Fin m))) :
    IsExistentialKWitnessEF1Alloc v n k out ↔ IsEFX0Alloc v n out := by
  constructor
  · rintro ⟨hlen, hpart, hnd, hwit⟩
    refine ⟨hlen, hpart, hnd, ?_⟩
    intro B hB g hgB C hC
    obtain ⟨W, hWnd, hWsub, hWlen, hWef1⟩ := hwit B hB
    by_cases hBk : B.length ≤ k
    · -- `W` has size `B.length` inside `B.Nodup`, so `g ∈ W`
      have hgW : g ∈ W := by
        apply Classical.byContradiction; intro hnot
        have hlt := nodup_length_le_of_inj_map (g :: W) B id (List.nodup_cons.mpr ⟨hnot, hWnd⟩)
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hxW; exact hgB; exact hWsub x hxW)
          (fun _ _ _ _ h => h)
        rw [List.length_cons] at hlt; omega
      exact hWef1 g hgW C hC
    · -- `B.length ≥ m - n + 2`, so some bundle `E ∈ out` is empty (`v(E) = 0`), forcing `v(B) = 0`!
      have hBbig : m - n + 2 ≤ B.length := by omega
      have htot := sum_bundle_lengths_eq_m hpart
      obtain ⟨bIdx, hbIdx, rfl⟩ := List.getElem_of_mem hB
      have hsp := sumNat_map_removeAt List.length bIdx out hbIdx
      have hrem_len := removeAt_length bIdx out hbIdx
      have hex_empty : ∃ E ∈ removeAt bIdx out, E.length = 0 := by
        apply Classical.byContradiction; intro hno
        have hall1 : ∀ E ∈ removeAt bIdx out, 1 ≤ E.length := fun E hE => by
          have : E.length ≠ 0 := fun h => hno ⟨E, hE, h⟩; omega
        have hge : (removeAt bIdx out).length ≤ sumNat ((removeAt bIdx out).map List.length) := by
          have haux : ∀ (L : List (List (Fin m))), (∀ E ∈ L, 1 ≤ E.length) → L.length ≤ sumNat (L.map List.length) := by
            intro L h1
            induction L with
            | nil => exact Nat.le_refl 0
            | cons E r ihl =>
              have := h1 E (List.mem_cons_self ..)
              have := ihl (fun X hX => h1 X (List.mem_cons_of_mem _ hX))
              simp [sumNat]; omega
          exact haux _ hall1
        omega
      obtain ⟨E, hEr, hE0⟩ := hex_empty
      have hEout : E ∈ out := mem_of_mem_removeAt hEr
      have hEv0 : listVal v E = O.zero := by
        cases hEe : E with | nil => rfl | cons _ _ => rw [hEe] at hE0; simp at hE0
      have hWge2 : 2 ≤ W.length := by omega
      cases hWeq : W with
      | nil => rw [hWeq] at hWge2; simp at hWge2
      | cons w1 rw1 =>
        cases rw1 with
        | nil => rw [hWeq] at hWge2; simp at hWge2
        | cons w2 _ =>
          rw [hWeq, List.nodup_cons] at hWnd
          have hw12 : w1 ≠ w2 := fun h => hWnd.1 (h ▸ List.mem_cons_self ..)
          have hw1_inW : w1 ∈ W := by rw [hWeq]; exact List.mem_cons_self ..
          have hw2_inW : w2 ∈ W := by rw [hWeq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          have hall0 : ∀ x ∈ out[bIdx]'hbIdx, v x = O.zero := by
            intro x hx
            by_cases hxw1 : x = w1
            · subst hxw1
              have htwo := two_mem_val_le_listVal hv (hnd _ (List.getElem_mem hbIdx))
                (hWsub x hw1_inW) (hWsub w2 hw2_inW) hw12
              have hef := hWef1 w2 hw2_inW E hEout; rw [hEv0] at hef
              exact O.le_antisymm (O.le_trans (le_sub_iff.mpr htwo) hef) (hv x)
            · have htwo := two_mem_val_le_listVal hv (hnd _ (List.getElem_mem hbIdx))
                hx (hWsub w1 hw1_inW) hxw1
              have hef := hWef1 w1 hw1_inW E hEout; rw [hEv0] at hef
              exact O.le_antisymm (O.le_trans (le_sub_iff.mpr htwo) hef) (hv x)
          have hBv0 : listVal v (out[bIdx]'hbIdx) = O.zero := listVal_zero_of_all_zero v _ hall0
          have hvg0 : v g = O.zero := hall0 g hgB
          rw [hBv0, hvg0]
          have hsub0 : O.sub O.zero O.zero = O.zero := by
            have := O.sub_add_cancel O.zero O.zero; rwa [O.add_zero] at this
          rw [hsub0]
          exact listVal_nonneg hv C
  · rintro ⟨hlen, hpart, hnd, hefx⟩
    refine ⟨hlen, hpart, hnd, ?_⟩
    intro B hB
    refine ⟨B.take (min k B.length), ?_, ?_, ?_, ?_⟩
    · have hBnd := hnd B hB
      have hsp := List.take_append_drop (min k B.length) B
      rw [← hsp, List.nodup_append] at hBnd
      exact hBnd.1
    · intro g hg
      have hsp := List.take_append_drop (min k B.length) B
      rw [← hsp]; exact List.mem_append_left _ hg
    · rw [List.length_take]; omega
    · intro g hg C hC
      have hgB : g ∈ B := by
        have hsp := List.take_append_drop (min k B.length) B
        rw [← hsp]; exact List.mem_append_left _ hg
      exact hefx B hB g hgB C hC

/-- Explicit necessity counterexample valuation for `1 ≤ k ≤ m - n`:
    - `g = 0`: value `1`
    - `1 ≤ g ≤ m - n - k`: value `0`
    - `m - n - k + 1 ≤ g ≤ m - n`: value `3` (`k` goods)
    - `m - n + 1 ≤ g ≤ m - 1`: value `3*k - 2` (`n - 1` goods). -/
def thresholdCounterVal (n m k : Nat) (g : Fin m) : Nat :=
  if g.val = 0 then 1
  else if g.val ≤ m - n - k then 0
  else if g.val ≤ m - n then 3
  else 3 * k - 2

/-- Explicit ordered allocation for necessity (`1 ≤ k ≤ m - n`):
    `B_0 = [0, 1, ..., m - n]` (with the last `k` goods all of value `3`),
    and `B_j = [m - n + j]` for `1 ≤ j ≤ n - 1`. -/
def thresholdCounterAlloc (n m : Nat) : List (List (Fin m)) :=
  ((allFin m).take (m - n + 1)) :: ((allFin m).drop (m - n + 1)).map (fun g => [g])

private theorem allFin_getElem_w (m : Nat) : ∀ (k : Nat) (hk : k < m),
    (allFin m)[k]'(by rw [allFin_length]; exact hk) = ⟨k, hk⟩ := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    unfold allFin
    by_cases hlt : k < m
    · have hlen : ((allFin m).map Fin.castSucc).length = m := by rw [List.length_map, allFin_length]
      rw [List.getElem_append_left (by omega), List.getElem_map, ih k hlt]; rfl
    · have heq : k = m := by omega
      subst heq
      have hlen : ((allFin k).map Fin.castSucc).length = k := by rw [List.length_map, allFin_length]
      rw [List.getElem_append_right (by omega)]; simp [hlen]

/-- **Exact EFX₀ Threshold (Necessity)**: for ALL `n ≥ 2`, `m > n`, and `1 ≤ k ≤ m - n`,
    there exists a nonnegative valuation and ordered allocation satisfying **certified**
    `k`-witness EF1 while strictly violating `EFX₀`. -/
theorem efx0_threshold_necessary (n m k : Nat) (hn : 2 ≤ n) (hmn : n < m) (hk1 : 1 ≤ k) (hk2 : k ≤ m - n) :
    let v := thresholdCounterVal n m k
    let out := thresholdCounterAlloc n m
    CertifiedKWitnessNat v n k out ∧
    ∃ B ∈ out, ∃ C ∈ out, ∃ g ∈ B, listNatVal v C < listNatVal v B - v g := by
  intro v out
  have ht_le : m - n + 1 ≤ m := by omega
  let B0 := (allFin m).take (m - n + 1)
  let tail := (allFin m).drop (m - n + 1)
  have hB0_len : B0.length = m - n + 1 := by
    dsimp only [B0]; rw [List.length_take, allFin_length]; omega
  have htail_len : tail.length = n - 1 := by
    dsimp only [tail]; rw [List.length_drop, allFin_length]; omega
  have hB0_nd : B0.Nodup := by
    have hsp := List.take_append_drop (m - n + 1) (allFin m)
    have hnd := nodup_allFin m; rw [← hsp, List.nodup_append] at hnd; exact hnd.1
  have hB0_get : ∀ (j : Nat) (hj : j < B0.length), B0[j]'hj = ⟨j, by omega⟩ := by
    intro j hj
    have h1 : B0[j]'hj = (allFin m)[j]'(by rw [allFin_length]; omega) := List.getElem_take ..
    rw [h1, allFin_getElem_w m j (by omega)]
  have htail_get : ∀ (j : Nat) (hj : j < tail.length), tail[j]'hj = ⟨m - n + 1 + j, by omega⟩ := by
    intro j hj
    have h1 : tail[j]'hj = (allFin m)[m - n + 1 + j]'(by rw [allFin_length]; omega) := List.getElem_drop ..
    rw [h1, allFin_getElem_w m (m - n + 1 + j) (by omega)]
  have hB0_val : listNatVal v B0 = 3 * k + 1 := by
    have haux : ∀ (r : Nat) (hr : r ≤ m - n + 1),
        listNatVal v ((allFin m).take r) =
          (if r = 0 then 0 else 1) + 3 * (r - 1 - (m - n - k)) := by
      intro r
      induction r with
      | zero => intro _; simp [listNatVal]
      | succ r' ih =>
        intro hr
        have hlt : r' < (allFin m).length := by rw [allFin_length]; omega
        rw [List.take_succ_eq_append_getElem hlt, listNatVal_append, listNatVal, listNatVal,
            Nat.add_zero, allFin_getElem_w m r' (by omega), ih (by omega)]
        dsimp only [v, thresholdCounterVal]
        by_cases hr0 : r' = 0
        · subst hr0; simp
        · by_cases hmid : r' ≤ m - n - k
          · simp [hr0, hmid]; omega
          · have hhi : r' ≤ m - n := by omega
            simp [hr0, hmid, hhi]; omega
    have hfin := haux (m - n + 1) (Nat.le_refl _)
    dsimp only [B0]; rw [hfin]; simp; omega
  have hsing_val : ∀ g ∈ tail, listNatVal v [g] = 3 * k - 2 := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    rw [htail_get j hj]
    simp only [listNatVal, Nat.add_zero, v, thresholdCounterVal]
    have h2 : ¬(m - n + 1 + j ≤ m - n - k) := by omega
    have h3 : ¬(m - n + 1 + j ≤ m - n) := by omega
    simp [h2, h3]
  have hout_len : out.length = n := by
    simp only [out, thresholdCounterAlloc, List.length_cons, List.length_map]
    change tail.length + 1 = n; omega
  have hout_part : ∀ g : Fin m, sumNat (out.map (countIn g)) = 1 := by
    intro g
    have htail_cnt : ∀ (L : List (Fin m)), sumNat ((L.map (fun x => [x])).map (countIn g)) = countIn g L := by
      intro L; induction L with
      | nil => rfl
      | cons x r ih => simp only [List.map_cons, countIn_cons, countIn_nil, Nat.add_zero, sumNat]; rw [ih]
    simp only [out, thresholdCounterAlloc, List.map_cons, sumNat]
    rw [htail_cnt, list_take_drop_count, countIn_allFin]
  have hout_nd : ∀ B ∈ out, B.Nodup := by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hBm
    · exact hB0_nd
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hBm; simp
  have hcert : CertifiedKWitnessNat v n k out := by
    refine ⟨hout_len, hout_part, hout_nd, ?_⟩
    intro B hB C hC idx hidx htail_idx
    have hCv : 3 * k - 2 ≤ listNatVal v C := by
      rcases List.mem_cons.mp hC with rfl | hCm
      · change 3 * k - 2 ≤ listNatVal v B0; rw [hB0_val]; omega
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hCm
        rw [hsing_val g hg]; exact Nat.le_refl _
    rcases List.mem_cons.mp hB with rfl | hBm
    · change listNatVal v B0 - v (B0[idx]'hidx) ≤ listNatVal v C
      rw [hB0_val, hB0_get idx hidx]
      have hidx_len : idx < B0.length := hidx
      have htail_b0 : B0.length - k ≤ idx := htail_idx
      have hidx_lo : m - n - k + 1 ≤ idx := by omega
      have hidx_hi : idx ≤ m - n := by omega
      have hv3 : v ⟨idx, by omega⟩ = 3 := by
        dsimp only [v, thresholdCounterVal]
        have h1 : ¬(idx = 0) := by omega
        have h2 : ¬(idx ≤ m - n - k) := by omega
        simp [h1, h2, hidx_hi]
      rw [hv3]; omega
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hBm
      have h0 : idx = 0 := by simp at hidx; omega
      subst h0; simp [listNatVal]
  refine ⟨hcert, B0, List.mem_cons_self .., ?_⟩
  have htail_pos : 0 < tail.length := by omega
  let g1 := tail[0]'htail_pos
  have hg1_in : g1 ∈ tail := List.getElem_mem htail_pos
  have hC_in : [g1] ∈ out := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g1, hg1_in, rfl⟩)
  have hg0_in : (⟨0, by omega⟩ : Fin m) ∈ B0 := by
    have h0lt : 0 < B0.length := by omega
    have := hB0_get 0 h0lt
    rw [← this]; exact List.getElem_mem h0lt
  refine ⟨[g1], hC_in, ⟨0, by omega⟩, hg0_in, ?_⟩
  rw [hB0_val, hsing_val g1 hg1_in]
  have hv0 : v ⟨0, by omega⟩ = 1 := by simp [v, thresholdCounterVal]
  rw [hv0]; omega

end EFX0Threshold

/-! ## Section 4: Query Symmetric-Difference Size Lower Bound -/

section QuerySizeLowerBound

/-- Sequence of `(X, Y)` queries along the all-zero path of an `OrderedAllocTree`
    (taking the `yes` branch `0 ≤ 0` at every internal node). -/
def zeroPathQueries {n m : Nat} : OrderedAllocTree n m → List ((Fin m → Bool) × (Fin m → Bool))
  | .leaf _ => []
  | .query X Y yes _ => (X, Y) :: zeroPathQueries yes

/-- Leaf reached along the all-zero path of `T`. -/
def zeroPathLeaf {n m : Nat} : OrderedAllocTree n m → List (List (Fin m))
  | .leaf B => B
  | .query _ _ yes _ => zeroPathLeaf yes

/-- Cardinality of the symmetric difference `X △ Y` inside `Fin m`. -/
def symmDiffSize {m : Nat} (X Y : Fin m → Bool) : Nat :=
  ((allFin m).filter (fun g => X g != Y g)).length

private theorem zeroPathQueries_length_le_depth {n m : Nat} (T : OrderedAllocTree n m) :
    (zeroPathQueries T).length ≤ orderedTreeDepth T := by
  induction T with
  | leaf _ => exact Nat.le_refl 0
  | query _ _ yes no ihy _ =>
    simp only [zeroPathQueries, List.length_cons, orderedTreeDepth]
    have := Nat.le_max_left (orderedTreeDepth yes) (orderedTreeDepth no)
    omega

private theorem length_filter_add_not_w {A : Type} (L : List A) (p : A → Bool) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => rfl
  | cons a r ih => cases h : p a <;> simp [h] <;> omega

private theorem eval_eq_zeroPathLeaf_of_untouched {n m : Nat} (T : OrderedAllocTree n m)
    {a b : Fin m} (ha : ∀ p ∈ zeroPathQueries T, p.1 a = p.2 a)
    (hb : ∀ p ∈ zeroPathQueries T, p.1 b = p.2 b) :
    evalOrderedTree (twoVal a b) T = zeroPathLeaf T := by
  induction T with
  | leaf _ => rfl
  | query X Y yes no ihy _ =>
    have hXa : X a = Y a := ha (X, Y) (List.mem_cons_self ..)
    have hXb : X b = Y b := hb (X, Y) (List.mem_cons_self ..)
    have heq : subsetNatVal (twoVal a b) X = subsetNatVal (twoVal a b) Y := by
      unfold subsetNatVal
      apply sumNat_map_congr; intro g _
      unfold twoVal
      by_cases hga : g = a
      · subst hga; rw [hXa]
      · by_cases hgb : g = b
        · subst hgb; rw [hXb]
        · simp [hga, hgb]
    unfold evalOrderedTree zeroPathLeaf
    have hle : subsetNatVal (twoVal a b) X ≤ subsetNatVal (twoVal a b) Y := by omega
    rw [ite_eq_left hle]
    exact ihy (fun p hp => ha p (List.mem_cons_of_mem _ hp))
              (fun p hp => hb p (List.mem_cons_of_mem _ hp))

/-- **Query Symmetric-Difference Size Lower Bound**:
    Any deterministic comparison tree solving existential `1`-witness EF1 on binary two-ones
    valuations satisfies `m ≤ n + ∑_{(X, Y) ∈ zeroPath(T)} |X △ Y|`. -/
theorem query_symmdiff_size_lower_bound (n m : Nat) (hn : 2 ≤ n)
    (T : OrderedAllocTree n m)
    (hT : ∀ a b : Fin m, a ≠ b → ExistentialKWitnessNat (twoVal a b) n 1 (evalOrderedTree (twoVal a b) T)) :
    m ≤ n + sumNat ((zeroPathQueries T).map (fun p => symmDiffSize p.1 p.2)) := by
  let qs := zeroPathQueries T
  let untouched := (allFin m).filter (fun g => qs.all (fun p => p.1 g == p.2 g))
  let touched := (allFin m).filter (fun g => !(qs.all (fun p => p.1 g == p.2 g)))
  have hsplit : untouched.length + touched.length = m := by
    have h1 := length_filter_add_not_w (allFin m) (fun g => qs.all (fun p => p.1 g == p.2 g))
    rwa [allFin_length] at h1
  -- Bound 1: `touched.length ≤ ∑_{p ∈ qs} |p.1 △ p.2|`
  have htouched_le : touched.length ≤ sumNat (qs.map (fun p => symmDiffSize p.1 p.2)) := by
    let pred : ((Fin m → Bool) × (Fin m → Bool)) → Fin m → Bool := fun p g => p.1 g != p.2 g
    have hcover : ∀ g ∈ touched, ∃ p ∈ qs, pred p g = true := by
      intro g hg
      have hnot := (List.mem_filter.mp hg).2
      apply Classical.byContradiction; intro hno
      have hall : qs.all (fun p => p.1 g == p.2 g) = true := by
        apply List.all_eq_true.mpr
        intro p hp
        have hfalse : (p.1 g != p.2 g) = false := by
          cases hb : (p.1 g != p.2 g)
          · rfl
          · exact False.elim (hno ⟨p, hp, hb⟩)
        cases h1 : p.1 g <;> cases h2 : p.2 g <;> simp [h1, h2] at hfalse ⊢
      rw [hall] at hnot; exact Bool.noConfusion hnot
    have hub := filter_union_bound qs touched pred hcover
    have hstep : sumNat (qs.map (fun p => (touched.filter (pred p)).length)) ≤
        sumNat (qs.map (fun p => symmDiffSize p.1 p.2)) := by
      have haux : ∀ (L : List ((Fin m → Bool) × (Fin m → Bool))),
          sumNat (L.map (fun p => (touched.filter (pred p)).length)) ≤
          sumNat (L.map (fun p => symmDiffSize p.1 p.2)) := by
        intro L
        induction L with
        | nil => exact Nat.le_refl 0
        | cons p r ih =>
          simp only [List.map_cons, sumNat]
          have h1 : (touched.filter (pred p)).length ≤ symmDiffSize p.1 p.2 :=
            nodup_length_le_of_inj_map (touched.filter (pred p))
              ((allFin m).filter (fun g => p.1 g != p.2 g)) id
              (nodup_filter _ (nodup_filter _ (nodup_allFin m)))
              (fun g hg => List.mem_filter.mpr ⟨mem_allFin m g, (List.mem_filter.mp hg).2⟩)
              (fun _ _ _ _ h => h)
          omega
      exact haux qs
    exact Nat.le_trans hub hstep
  -- Bound 2: `untouched.length ≤ n`
  have huntouched_le : untouched.length ≤ n := by
    apply Classical.byContradiction; intro hgt
    have hgt' : n < untouched.length := by omega
    have h2 : 2 ≤ untouched.length := by omega
    cases hu : untouched with
    | nil => rw [hu] at h2; simp at h2
    | cons u0 ru =>
      cases ru with
      | nil => rw [hu] at h2; simp at h2
      | cons u1 _ =>
        have hund : untouched.Nodup := nodup_filter _ (nodup_allFin m)
        rw [hu, List.nodup_cons] at hund
        have hu01 : u0 ≠ u1 := fun h => hund.1 (h ▸ List.mem_cons_self ..)
        have hu0_un : ∀ p ∈ qs, p.1 u0 = p.2 u0 := fun p hp => by
          have hm : u0 ∈ untouched := by rw [hu]; exact List.mem_cons_self ..
          have hall := List.all_eq_true.mp (List.mem_filter.mp hm).2 p hp
          exact beq_iff_eq.mp hall
        have hu1_un : ∀ p ∈ qs, p.1 u1 = p.2 u1 := fun p hp => by
          have hm : u1 ∈ untouched := by rw [hu]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          have hall := List.all_eq_true.mp (List.mem_filter.mp hm).2 p hp
          exact beq_iff_eq.mp hall
        -- `out0 := zeroPathLeaf T` is a valid `n`-bundle partition of `Fin m`
        have hex0 := hT u0 u1 hu01
        rw [eval_eq_zeroPathLeaf_of_untouched T hu0_un hu1_un] at hex0
        rcases hex0 with ⟨hlen0, hpart0, hnd0, _⟩
        let out0 := zeroPathLeaf T
        have hout0_len : out0.length = n := hlen0
        have hout0_part : ∀ g : Fin m, sumNat (out0.map (countIn g)) = 1 := hpart0
        -- Map each `g ∈ untouched` to its unique bundle index in `out0`
        have hex_owner : ∀ g : Fin m, ∃ idx, ∃ (h : idx < out0.length), g ∈ out0[idx]'h := fun g =>
          exists_bundle_with_mem (by rw [hout0_part g]; omega)
        let own : Fin m → Fin n := fun g =>
          ⟨Classical.choose (hex_owner g), by
            have := Classical.choose (Classical.choose_spec (hex_owner g)); omega⟩
        -- By pigeonhole, two distinct `a, b ∈ untouched` share a bundle in `out0`!
        have hpig : ∃ a ∈ untouched, ∃ b ∈ untouched, a ≠ b ∧ own a = own b := by
          apply Classical.byContradiction; intro hno
          have hinj : ∀ a ∈ untouched, ∀ b ∈ untouched, own a = own b → a = b := fun a ha b hb heq =>
            Classical.byContradiction (fun hne => hno ⟨a, ha, b, hb, hne, heq⟩)
          have hle := nodup_length_le_of_inj_map untouched (allFin n) own
            (nodup_filter _ (nodup_allFin m)) (fun g _ => mem_allFin n (own g)) hinj
          rw [allFin_length] at hle; omega
        obtain ⟨a, haU, b, hbU, hab, hsame⟩ := hpig
        have ha_un : ∀ p ∈ qs, p.1 a = p.2 a := fun p hp =>
          beq_iff_eq.mp (List.all_eq_true.mp (List.mem_filter.mp haU).2 p hp)
        have hb_un : ∀ p ∈ qs, p.1 b = p.2 b := fun p hp =>
          beq_iff_eq.mp (List.all_eq_true.mp (List.mem_filter.mp hbU).2 p hp)
        have hexAB := hT a b hab
        rw [eval_eq_zeroPathLeaf_of_untouched T ha_un hb_un] at hexAB
        rcases hexAB with ⟨_, _, _, hwitAB⟩
        let idxA := (own a).val
        have hidxA : idxA < out0.length := by
          have := (own a).isLt; dsimp only [idxA]; omega
        have ha_in : a ∈ out0[idxA]'hidxA := Classical.choose_spec (Classical.choose_spec (hex_owner a))
        have hb_in : b ∈ out0[idxA]'hidxA := by
          have hraw := Classical.choose_spec (Classical.choose_spec (hex_owner b))
          have heq_idx : Classical.choose (hex_owner b) = idxA := (congrArg Fin.val hsame).symm
          have hbe : out0[Classical.choose (hex_owner b)]'(Classical.choose (Classical.choose_spec (hex_owner b))) =
              out0[idxA]'hidxA := by congr 1
          rwa [hbe] at hraw
        -- Pick another bundle `C := out0[idxC]` (`idxC ≠ idxA`), which contains neither `a` nor `b`
        let idxC := if idxA = 0 then 1 else 0
        have hidxC : idxC < out0.length := by dsimp only [idxC]; split <;> omega
        have hneAC : idxC ≠ idxA := by dsimp only [idxC]; split <;> omega
        have hmem_rm : ∀ (i j : Nat) (L : List (List (Fin m))) (hi : i < L.length) (hj : j < L.length),
            j ≠ i → L[j]'hj ∈ removeAt i L := by
          intro i j L
          induction L generalizing i j with
          | nil => intro hi; simp at hi
          | cons x xs ih =>
            intro hi hj hji
            cases i with
            | zero =>
              cases j with
              | zero => exact False.elim (hji rfl)
              | succ j' =>
                change xs[j']'(by simp at hj; omega) ∈ xs
                exact List.getElem_mem (by simp at hj; omega)
            | succ i' =>
              cases j with
              | zero => exact List.mem_cons_self ..
              | succ j' =>
                exact List.mem_cons_of_mem _ (ih i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega))
        have hCin : out0[idxC]'hidxC ∈ removeAt idxA out0 := hmem_rm idxA idxC out0 hidxA hidxC hneAC
        have hC_no_a : a ∉ out0[idxC]'hidxC := by
          intro hma
          have hsp1 := sumNat_map_removeAt (countIn a) idxA out0 hidxA
          have hle := le_sumNat_of_mem (countIn a) hCin
          have c1 := mem_iff_countIn_pos.mp ha_in
          have c2 := mem_iff_countIn_pos.mp hma
          have hp := hout0_part a; omega
        have hC_no_b : b ∉ out0[idxC]'hidxC := by
          intro hmb
          have hsp1 := sumNat_map_removeAt (countIn b) idxA out0 hidxA
          have hle := le_sumNat_of_mem (countIn b) hCin
          have c1 := mem_iff_countIn_pos.mp hb_in
          have c2 := mem_iff_countIn_pos.mp hmb
          have hp := hout0_part b; omega
        have hCv0 : listNatVal (twoVal a b) (out0[idxC]'hidxC) = 0 := by
          have hz : ∀ (L : List (Fin m)), a ∉ L → b ∉ L → listNatVal (twoVal a b) L = 0 := by
            intro L haL hbL
            induction L with
            | nil => rfl
            | cons x r ih =>
              have hxa : x ≠ a := fun h => haL (h ▸ List.mem_cons_self ..)
              have hxb : x ≠ b := fun h => hbL (h ▸ List.mem_cons_self ..)
              simp only [listNatVal, twoVal, hxa, hxb, ↓reduceIte, Nat.zero_add]
              exact ih (fun h => haL (List.mem_cons_of_mem _ h)) (fun h => hbL (List.mem_cons_of_mem _ h))
          exact hz _ hC_no_a hC_no_b
        have hB_ge2 : 2 ≤ listNatVal (twoVal a b) (out0[idxA]'hidxA) := by
          have hndA := hnd0 _ (List.getElem_mem hidxA)
          have htwo : ∀ (L : List (Fin m)), L.Nodup → a ∈ L → b ∈ L →
              twoVal a b a + twoVal a b b ≤ listNatVal (twoVal a b) L := by
            intro L hL haL hbL
            induction L with
            | nil => cases haL
            | cons x r ih =>
              rw [List.nodup_cons] at hL; simp only [listNatVal]
              cases haL with
              | head =>
                cases hbL with
                | head => exact False.elim (hab rfl)
                | tail _ hbr => have := listNatVal_mem_le (twoVal a b) hbr; omega
              | tail _ har =>
                cases hbL with
                | head => have := listNatVal_mem_le (twoVal a b) har; omega
                | tail _ hbr => have := ih hL.2 har hbr; omega
          have h2 := htwo _ hndA ha_in hb_in
          have hva : twoVal a b a = 1 := by simp [twoVal, hab]
          have hvb : twoVal a b b = 1 := by simp [twoVal, Ne.symm hab]
          omega
        obtain ⟨W, _, _, hWlen, hWef1⟩ := hwitAB _ (List.getElem_mem hidxA)
        have hBlen_pos : 0 < (out0[idxA]'hidxA).length := by
          cases hB : out0[idxA]'hidxA with
          | nil => rw [hB] at ha_in; cases ha_in
          | cons _ _ => simp
        cases hW : W with
        | nil => rw [hW] at hWlen; simp at hWlen; omega
        | cons w _ =>
          have hw_le1 : twoVal a b w ≤ 1 := by
            unfold twoVal
            by_cases h1 : w = a
            · subst h1; simp [hab]
            · by_cases h2 : w = b
              · subst h2; simp [Ne.symm hab]
              · simp [h1, h2]
          have hef := hWef1 w (by rw [hW]; exact List.mem_cons_self ..) _ (List.getElem_mem hidxC)
          omega
  dsimp only [qs] at htouched_le
  omega

/-- **Corollary (Bounded-Size Comparison Queries)**:
    If every query `(X, Y)` in a comparison tree `T` solving existential `1`-witness EF1 satisfies
    `|X| ≤ b` and `|Y| ≤ b`, then `m ≤ n + 2 * b * depth(T)`. -/
theorem bounded_bundle_query_lower_bound (n m b : Nat) (hn : 2 ≤ n)
    (T : OrderedAllocTree n m)
    (hsize : ∀ p ∈ zeroPathQueries T,
      ((allFin m).filter p.1).length ≤ b ∧ ((allFin m).filter p.2).length ≤ b)
    (hT : ∀ a b : Fin m, a ≠ b → ExistentialKWitnessNat (twoVal a b) n 1 (evalOrderedTree (twoVal a b) T)) :
    m ≤ n + 2 * b * orderedTreeDepth T := by
  have h1 := query_symmdiff_size_lower_bound n m hn T hT
  have hsd_le : ∀ p ∈ zeroPathQueries T, symmDiffSize p.1 p.2 ≤ 2 * b := by
    intro p hp
    obtain ⟨hX, hY⟩ := hsize p hp
    unfold symmDiffSize
    have hsplit : ∀ (L : List (Fin m)),
        (L.filter (fun g => p.1 g != p.2 g)).length ≤ (L.filter p.1).length + (L.filter p.2).length := by
      intro L
      induction L with
      | nil => exact Nat.le_refl 0
      | cons g r ih =>
        simp only [List.filter_cons]
        cases p.1 g <;> cases p.2 g <;> simp <;> omega
    have := hsplit (allFin m); omega
  have hsum_le : sumNat ((zeroPathQueries T).map (fun p => symmDiffSize p.1 p.2)) ≤
      (zeroPathQueries T).length * (2 * b) := by
    have haux : ∀ (L : List ((Fin m → Bool) × (Fin m → Bool))),
        (∀ p ∈ L, symmDiffSize p.1 p.2 ≤ 2 * b) →
        sumNat (L.map (fun p => symmDiffSize p.1 p.2)) ≤ L.length * (2 * b) := by
      intro L hL
      induction L with
      | nil => simp [sumNat]
      | cons p r ih =>
        have h1' := hL p (List.mem_cons_self ..)
        have h2' := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons, sumNat, List.length_cons]
        rw [Nat.succ_mul]; omega
    exact haux _ hsd_le
  have hmul : (zeroPathQueries T).length * (2 * b) ≤ 2 * b * orderedTreeDepth T := by
    rw [Nat.mul_comm (2 * b)]
    exact Nat.mul_le_mul_right (2 * b) (zeroPathQueries_length_le_depth T)
  omega

end QuerySizeLowerBound

#print axioms three_witness_implies_10_17_mms
#print axioms efx0_threshold_sufficient
#print axioms efx0_threshold_necessary
#print axioms query_symmdiff_size_lower_bound
#print axioms bounded_bundle_query_lower_bound

end EFXQuery
