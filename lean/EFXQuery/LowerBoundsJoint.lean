/-
  EFXQuery.LowerBoundsJoint: Formalized joint `(n, m, k)` comparison-query lower bounds
  F5 (layered permutation forcing), F6 (all heavy bundles capacity, certified & existential),
  and their unified explicit bound `(n * m) ^ t ≤ t ^ t * 2 ^ (12 * d)` (Lean 4.35.0-rc2).

  Proves (zero `sorry`, zero warnings, standard axioms only):
    1. **Theorem F5 (`f5_layered_permutation_bound`, `f5_explicit_pow_bound`)**:
       For all `n ≥ 2`, `a ≥ 1`, `k > a`, `n * a ≤ m`, any comparison decision tree `T`
       computing existential (or certified) `k`-witness EF1 satisfies
         `(fact n) ^ (a - 1) ≤ 2 ^ (orderedTreeDepth T)`
       and (via `(fact n) ^ 2 ≥ n ^ n`)
         `n ^ (n * (a - 1)) ≤ 2 ^ (2 * orderedTreeDepth T)`.
    2. **Theorem F6 (`f6_certified_binomial_bound`, `f6_certified_power_bound`,
       `f6_binary_existential_to_certified`, `f6_existential_binomial_bound`, `f6_existential_power_bound`)**:
       For `n ≥ 2`, `r ≥ 1`, `s = n * r - 1 ≤ m`, `b = (n - 1) * r`:
       - Certified model (`r ≤ k`): `binom m b ≤ n * binom s b * 2 ^ d` and `m ^ b ≤ n * s ^ b * 2 ^ d`.
       - Existential model (`r < k`): same binomial and power lower bounds.
    3. **Unified Joint Theorem (`f5_f6_joint_explicit_bound`)**:
       For ALL `n ≥ 2`, `m ≥ 2 * n`, `3 ≤ k ≤ m`, letting `t = min (n * k) m`,
         `(n * m) ^ t ≤ t ^ t * 2 ^ (12 * orderedTreeDepth T)`,
       i.e., `d ≥ (1/12) * t * log₂(n * m / t)` with explicit global constant `1/12`.
-/

import EFXQuery.LowerBoundsF1F3

namespace EFXQuery

/-! ## Section 1: Factorials, Exact Permutation Enumeration, and `(n!)^2 ≥ n^n` -/

private theorem prod_pair_ge_n (n : Nat) : ∀ j, 1 ≤ j → j ≤ n → n ≤ j * (n + 1 - j) := by
  intro j hj1 hjn
  have ha : j = (j - 1) + 1 := by omega
  have hb : n + 1 - j = (n - j) + 1 := by omega
  have h2 : j * (n + 1 - j) = (j - 1) * (n - j) + (j - 1) + (n - j) + 1 := by
    calc j * (n + 1 - j)
      _ = ((j - 1) + 1) * ((n - j) + 1) := by rw [← ha, ← hb]
      _ = ((j - 1) + 1) * (n - j) + ((j - 1) + 1) * 1 := by rw [Nat.mul_add]
      _ = (j - 1) * (n - j) + 1 * (n - j) + ((j - 1) + 1) := by rw [Nat.add_mul, Nat.mul_one]
      _ = (j - 1) * (n - j) + (j - 1) + (n - j) + 1 := by rw [Nat.one_mul]; omega
  omega

private def prodRange (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prodRange f k * f (k + 1)

private theorem prodRange_id (n : Nat) : prodRange (fun i => i) n = fact n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [prodRange, fact, ih, Nat.mul_comm]

private theorem prodRange_rev (n : Nat) : ∀ k ≤ n,
    prodRange (fun i => n + 1 - i) k * fact (n - k) = fact n := by
  intro k
  induction k with
  | zero => intro _; simp [prodRange]
  | succ k ih =>
    intro hkn
    have hprev := ih (by omega)
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have h1 : fact (n - k) = (n + 1 - (k + 1)) * fact (n - (k + 1)) := by
      rw [hsub]
      change (n - (k + 1) + 1) * fact (n - (k + 1)) = _
      congr 1; omega
    rw [h1] at hprev
    unfold prodRange
    rw [Nat.mul_assoc, hprev]

private theorem prodRange_mul (f g : Nat → Nat) (k : Nat) :
    prodRange f k * prodRange g k = prodRange (fun i => f i * g i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prodRange]
    calc (prodRange f k * f (k + 1)) * (prodRange g k * g (k + 1))
      _ = (prodRange f k * prodRange g k) * (f (k + 1) * g (k + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (f (k + 1)), ← Nat.mul_assoc]
      _ = prodRange (fun i => f i * g i) k * (f (k + 1) * g (k + 1)) := by rw [ih]

private theorem prodRange_le (f g : Nat → Nat) (k : Nat)
    (h : ∀ i, 1 ≤ i → i ≤ k → f i ≤ g i) : prodRange f k ≤ prodRange g k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [prodRange]
    exact Nat.mul_le_mul (ih (fun i h1 h2 => h i h1 (by omega))) (h (k + 1) (by omega) (Nat.le_refl _))

private theorem prodRange_const (c k : Nat) : prodRange (fun _ => c) k = c ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prodRange, ih, Nat.pow_succ]

/-- Explicit elementary factorial bound: `n ^ n ≤ (fact n) ^ 2` for all `n`. -/
theorem fact_sq_ge_pow (n : Nat) : n ^ n ≤ (fact n) ^ 2 := by
  have hrev := prodRange_rev n n (Nat.le_refl n)
  simp only [Nat.sub_self, fact, Nat.mul_one] at hrev
  have hsq : (fact n) ^ 2 = prodRange (fun i => i * (n + 1 - i)) n := by
    calc (fact n) ^ 2
      _ = fact n * fact n := Nat.pow_two _
      _ = prodRange (fun i => i) n * prodRange (fun i => n + 1 - i) n := by rw [prodRange_id n, hrev]
      _ = prodRange (fun i => i * (n + 1 - i)) n := prodRange_mul _ _ _
  rw [hsq, ← prodRange_const n n]
  exact prodRange_le (fun _ => n) (fun i => i * (n + 1 - i)) n (prod_pair_ge_n n)

/-- Insert `x` at every position of list `L`. -/
def insertAt (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | a :: rest => (x :: a :: rest) :: (insertAt x rest).map (a :: ·)

private theorem insertAt_length (x : Nat) (L : List Nat) :
    (insertAt x L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp [insertAt, ih]

private theorem insertAt_mem_props {x : Nat} {L P : List Nat} (hP : P ∈ insertAt x L) :
    P.length = L.length + 1 ∧ (∀ y, y ∈ P ↔ y = x ∨ y ∈ L) ∧ (x ∉ L → L.Nodup → P.Nodup) ∧
    (x ∉ L → eraseOne x P = L) := by
  induction L generalizing P with
  | nil =>
    simp only [insertAt, List.mem_singleton] at hP; subst hP
    exact ⟨rfl, (fun y => by simp), (fun _ _ => by simp), (fun _ => by simp [eraseOne])⟩
  | cons a rest ih =>
    simp only [insertAt, List.mem_cons, List.mem_map] at hP
    rcases hP with rfl | ⟨Q, hQ, rfl⟩
    · refine ⟨rfl, (fun y => by simp), (fun hx hnd => List.nodup_cons.mpr ⟨hx, hnd⟩),
              (fun _ => by simp [eraseOne])⟩
    · obtain ⟨hlen, hmem, hndQ, herQ⟩ := ih hQ
      refine ⟨by simp [hlen], ?_, ?_, ?_⟩
      · intro y; simp only [List.mem_cons, hmem y]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
      · intro hx hnd
        rw [List.nodup_cons] at hnd
        have hax : a ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
        have hxr : x ∉ rest := fun h => hx (List.mem_cons_of_mem _ h)
        exact List.nodup_cons.mpr ⟨fun haQ => by
          rcases (hmem a).mp haQ with rfl | har
          · exact hax rfl
          · exact hnd.1 har, hndQ hxr hnd.2⟩
      · intro hx
        have hax : a ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
        have hxr : x ∉ rest := fun h => hx (List.mem_cons_of_mem _ h)
        unfold eraseOne; simp only [hax, ↓reduceIte]; rw [herQ hxr]

private theorem insertAt_nodup {x : Nat} {L : List Nat} (hx : x ∉ L) : (insertAt x L).Nodup := by
  induction L with
  | nil => simp [insertAt]
  | cons a rest ih =>
    have hax : a ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
    have hxr : x ∉ rest := fun h => hx (List.mem_cons_of_mem _ h)
    simp only [insertAt, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hm
      obtain ⟨Q, _, hQeq⟩ := List.mem_map.mp hm
      injection hQeq with hxa _
      exact hax hxa
    · have hmap_nd : ∀ {U : List (List Nat)}, U.Nodup → (U.map (a :: ·)).Nodup := by
        intro U hU
        induction U with
        | nil => exact List.nodup_nil
        | cons q qs ihq =>
          rw [List.nodup_cons] at hU
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨?_, ihq hU.2⟩
          rintro ⟨q', hq', heq⟩
          injection heq with _ hqq
          exact hU.1 (hqq ▸ hq')
      exact hmap_nd (ih hxr)

private theorem nodup_flatMap {A B : Type} (xs : List A) (f : A → List B)
    (hxs : xs.Nodup) (hf : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y ∈ f a, y ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hxs
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..),
            ih hxs.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))
              (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne), ?_⟩
    intro y hya z hzr heq
    subst heq
    obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hzr
    have hab : a ≠ b := fun h => hxs.1 (h ▸ hb)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hab y hya hyb

private theorem flatMap_length_const_j {A B : Type} (xs : List A) (f : A → List B) (c : Nat)
    (h : ∀ x ∈ xs, (f x).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    omega

/-- All `n!` permutations of `[0, ..., n - 1]`. -/
def permsList : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (permsList n).flatMap (insertAt n)

theorem permsList_props {n : Nat} {p : List Nat} (hp : p ∈ permsList n) :
    p.length = n ∧ p.Nodup ∧ (∀ x, x ∈ p ↔ x < n) := by
  induction n generalizing p with
  | zero =>
    simp only [permsList, List.mem_singleton] at hp; subst hp
    exact ⟨rfl, List.nodup_nil, fun x => by simp⟩
  | succ k ih =>
    obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp
    obtain ⟨hqlen, hqnd, hqmem⟩ := ih hq
    have hkn : k ∉ q := fun h => by have := (hqmem k).mp h; omega
    obtain ⟨hlen, hmem, hnd, _⟩ := insertAt_mem_props hpq
    exact ⟨by omega, hnd hkn hqnd, fun x => by rw [hmem x, hqmem x]; omega⟩

theorem permsList_length (n : Nat) : (permsList n).length = fact n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold permsList fact
    rw [flatMap_length_const_j (permsList k) (insertAt k) (k + 1)
          (fun q hq => by rw [insertAt_length, (permsList_props hq).1]), ih, Nat.mul_comm]

theorem permsList_nodup (n : Nat) : (permsList n).Nodup := by
  induction n with
  | zero => simp [permsList]
  | succ k ih =>
    unfold permsList
    apply nodup_flatMap (permsList k) (insertAt k) ih
    · intro q hq
      have hkn : k ∉ q := fun h => by have := ((permsList_props hq).2.2 k).mp h; omega
      exact insertAt_nodup hkn
    · intro q1 hq1 q2 hq2 hne P hP1 hP2
      have hk1 : k ∉ q1 := fun h => by have := ((permsList_props hq1).2.2 k).mp h; omega
      have hk2 : k ∉ q2 := fun h => by have := ((permsList_props hq2).2.2 k).mp h; omega
      have he1 := (insertAt_mem_props hP1).2.2.2 hk1
      have he2 := (insertAt_mem_props hP2).2.2.2 hk2
      exact hne (he1.symm.trans he2)

/-- All `(n!) ^ L` tuples of `L` permutations of `[0, ..., n - 1]`. -/
def layerPermsList (n : Nat) : Nat → List (List (List Nat))
  | 0 => [[]]
  | L + 1 => (permsList n).flatMap (fun p => (layerPermsList n L).map (p :: ·))

theorem layerPermsList_props {n L : Nat} {ps : List (List Nat)} (h : ps ∈ layerPermsList n L) :
    ps.length = L ∧ ∀ p ∈ ps, p ∈ permsList n := by
  induction L generalizing ps with
  | zero =>
    simp only [layerPermsList, List.mem_singleton] at h; subst h
    exact ⟨rfl, fun _ hm => by cases hm⟩
  | succ L ih =>
    obtain ⟨p, hp, hmap⟩ := List.mem_flatMap.mp h
    obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp hmap
    obtain ⟨hlen, hall⟩ := ih hrest
    refine ⟨by simp [hlen], fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hp
    · exact hall q hq'

theorem layerPermsList_length (n L : Nat) : (layerPermsList n L).length = (fact n) ^ L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold layerPermsList
    rw [flatMap_length_const_j (permsList n) (fun p => (layerPermsList n L).map (p :: ·)) ((fact n) ^ L)
          (fun _ _ => by simp [ih]), permsList_length, Nat.pow_succ, Nat.mul_comm]

theorem layerPermsList_nodup (n L : Nat) : (layerPermsList n L).Nodup := by
  induction L with
  | zero => simp [layerPermsList]
  | succ L ih =>
    unfold layerPermsList
    apply nodup_flatMap (permsList n) (fun p => (layerPermsList n L).map (p :: ·)) (permsList_nodup n)
    · intro p _
      have hmap_nd : ∀ {U : List (List (List Nat))}, U.Nodup → (U.map (p :: ·)).Nodup := by
        intro U hU
        induction U with
        | nil => exact List.nodup_nil
        | cons r rs ihr =>
          rw [List.nodup_cons] at hU
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨?_, ihr hU.2⟩
          rintro ⟨r', hr', heq⟩
          injection heq with _ hrr
          exact hU.1 (hrr ▸ hr')
      exact hmap_nd ih
    · intro p1 _ p2 _ hne ps h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
      injection heq with hp _
      exact hne hp.symm

/-! ## Section 2: Theorem F5 — Layered Permutation Unique Forcing Lower Bound -/

/-- Target anchor `∈ {0, ..., n - 1}` for non-anchor index `q ∈ {0, ..., n*(a-1) - 1}`. -/
def f5Target (n : Nat) (ps : List (List Nat)) (q : Nat) : Nat :=
  (ps.getD (q / n) []).getD (q % n) 0

/-- Deduction for anchor `i < n`: sum of `3^q` over all non-anchors assigned to anchor `i`. -/
def f5AnchorDeduct (n a : Nat) (ps : List (List Nat)) (i : Nat) : Nat :=
  sumNat ((List.range (n * (a - 1))).map (fun q => if f5Target n ps q == i then 3 ^ q else 0))

/-- Layered permutation forcing valuation on `m ≥ n * a` goods:
    - Anchors `0 .. n-1`: `3^(n*a) - f5AnchorDeduct n a ps g`
    - Non-anchors `n .. n*a - 1`: `3^(g - n)`
    - Zero padding `n*a .. m-1`: `0`. -/
def f5Val (n a m : Nat) (ps : List (List Nat)) (g : Fin m) : Nat :=
  if g.val < n then 3 ^ (n * a) - f5AnchorDeduct n a ps g.val
  else if g.val < n * a then 3 ^ (g.val - n)
  else 0

private theorem geom_sum_three_eq (k : Nat) :
    2 * sumNat ((List.range k).map (fun q => 3 ^ q)) + 1 = 3 ^ k := by
  induction k with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil, Nat.pow_succ]
    omega

private theorem sumNat_map_add_j {A : Type} (L : List A) (f g : A → Nat) :
    sumNat (L.map (fun x => f x + g x)) = sumNat (L.map f) + sumNat (L.map g) := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp [sumNat, ih]; omega

private theorem sumNat_map_le_j {A : Type} (L : List A) (f g : A → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : sumNat (L.map f) ≤ sumNat (L.map g) := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [sumNat]; omega

private theorem f5AnchorDeduct_le_all (n a : Nat) (ps : List (List Nat)) (i : Nat) :
    f5AnchorDeduct n a ps i ≤ sumNat ((List.range (n * (a - 1))).map (fun q => 3 ^ q)) := by
  unfold f5AnchorDeduct
  apply sumNat_map_le_j; intro q _
  by_cases h : (f5Target n ps q == i) = true <;> simp [h]

private theorem pow_three_mono {a b : Nat} (h : a ≤ b) : 3 ^ a ≤ 3 ^ b :=
  Nat.pow_le_pow_right (by omega : 0 < 3) h

private theorem f5_nonAnchor_sum_lt_half_V {n a : Nat} (hn : 2 ≤ n) (ha : 1 ≤ a) :
    2 * sumNat ((List.range (n * (a - 1))).map (fun q => 3 ^ q)) + 1 < 3 ^ (n * a) := by
  have h1 := geom_sum_three_eq (n * (a - 1))
  have hlt : n * (a - 1) < n * a := by
    have hsub : n * a = n * (a - 1) + n := by
      have ha1 : a = (a - 1) + 1 := by omega
      conv => lhs; rw [ha1]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hpow : 3 ^ (n * (a - 1)) < 3 ^ (n * a) := Nat.pow_lt_pow_right (by omega : 1 < 3) hlt
  omega

private theorem f5Val_anchor_gt_nonAnchors {n a m : Nat} (hn : 2 ≤ n) (ha : 1 ≤ a)
    (ps : List (List Nat)) (g : Fin m) (hg : g.val < n) :
    sumNat ((List.range (n * (a - 1))).map (fun q => 3 ^ q)) < f5Val n a m ps g := by
  unfold f5Val; simp only [hg, ↓reduceIte]
  have h1 := f5AnchorDeduct_le_all n a ps g.val
  have h2 := f5_nonAnchor_sum_lt_half_V hn ha
  omega

private theorem allFin_getElem (m : Nat) : ∀ (k : Nat) (hk : k < m),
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
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

private theorem listNatVal_eq_range_sum {m : Nat} (v : Fin m → Nat) (B : List (Fin m)) (hBnd : B.Nodup) :
    listNatVal v B = sumNat ((List.range m).map (fun idx =>
      if h : idx < m then (if (⟨idx, h⟩ : Fin m) ∈ B then v ⟨idx, h⟩ else 0) else 0)) := by
  rw [listNatVal_sum_eq_subsetNatVal v B hBnd]
  have haux : ∀ k (hk : k ≤ m),
      sumNat (((allFin m).take k).map (fun g => if g ∈ B then v g else 0)) =
      sumNat ((List.range k).map (fun idx =>
        if h : idx < m then (if (⟨idx, h⟩ : Fin m) ∈ B then v ⟨idx, h⟩ else 0) else 0)) := by
    intro k
    induction k with
    | zero => intro _; simp [sumNat]
    | succ k ih =>
      intro hk
      have hlen : (allFin m).length = m := allFin_length m
      have htk : (allFin m).take (k + 1) = (allFin m).take k ++ [(allFin m)[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hget : (allFin m)[k]'(by omega) = ⟨k, by omega⟩ := allFin_getElem m k (by omega)
      rw [htk, List.map_append, List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil,
          List.range_succ, List.map_append, List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil,
          ih (by omega), hget]
      simp [show k < m by omega]
  have hfin := haux m (Nat.le_refl m)
  rwa [List.take_of_length_le (by rw [allFin_length]; exact Nat.le_refl m)] at hfin

private theorem sumNat_range_split (a b : Nat) (f : Nat → Nat) :
    sumNat ((List.range (a + b)).map f) =
      sumNat ((List.range a).map f) + sumNat ((List.range b).map (fun j => f (a + j))) := by
  induction b with
  | zero => simp [sumNat]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1, List.range_succ, List.map_append, List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil,
        List.range_succ, List.map_append, List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil, ih]
    omega

private theorem unique_bundle_in_out {m : Nat} {out : List (List (Fin m))}
    (hpart : ∀ g : Fin m, sumNat (out.map (countIn g)) = 1) :
    (∀ g : Fin m, ∃ B ∈ out, g ∈ B) ∧
    (∀ g B1 B2, B1 ∈ out → B2 ∈ out → g ∈ B1 → g ∈ B2 → B1 = B2) := by
  constructor
  · intro g
    have hp := hpart g
    apply Classical.byContradiction; intro hno
    have h0 : ∀ B ∈ out, countIn g B = 0 := fun B hB =>
      Classical.byContradiction (fun hne => hno ⟨B, hB, mem_iff_countIn_pos.mpr (by omega)⟩)
    rw [sumNat_map_congr h0, sumNat_map_const] at hp; simp at hp
  · intro g B1 B2 h1 h2 hg1 hg2
    apply Classical.byContradiction; intro hne
    have hsp1 := sumNat_map_eraseOne (countIn g) h1
    have h2' : B2 ∈ eraseOne B1 out := by
      clear hsp1 hg1 hg2 hpart
      induction out with
      | nil => cases h2
      | cons z zs ih =>
        unfold eraseOne
        by_cases hzb : z = B1
        · subst hzb
          cases h2 with
          | head => exact False.elim (hne rfl)
          | tail _ hr => simp only [↓reduceIte]; exact hr
        · simp only [hzb, ↓reduceIte, List.mem_cons]
          cases h2 with
          | head => exact Or.inl rfl
          | tail _ hr => exact Or.inr (ih (by cases h1 with | head => exact False.elim (hzb rfl) | tail _ h => exact h) hr)
    have hsp2 := sumNat_map_eraseOne (countIn g) h2'
    have c1 := mem_iff_countIn_pos.mp hg1
    have c2 := mem_iff_countIn_pos.mp hg2
    have hp := hpart g; omega

private theorem two_mem_val_le_j {m : Nat} (v : Fin m → Nat) {M : List (Fin m)} (hM : M.Nodup)
    {a b : Fin m} (ha : a ∈ M) (hb : b ∈ M) (hne : a ≠ b) :
    v a + v b ≤ listNatVal v M := by
  induction M with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hM; simp only [listNatVal]
    cases ha with
    | head =>
      cases hb with
      | head => exact False.elim (hne rfl)
      | tail _ hr => have := listNatVal_mem_le v hr; omega
    | tail _ hra =>
      cases hb with
      | head => have := listNatVal_mem_le v hra; omega
      | tail _ hrb => have := ih hM.2 hra hrb; omega

private theorem mem_of_mem_eraseOne {A : Type} [DecidableEq A] {a x : A} {L : List A}
    (h : x ∈ eraseOne a L) : x ∈ L := by
  induction L with
  | nil => cases h
  | cons z zs ih =>
    unfold eraseOne at h
    by_cases hza : z = a
    · simp only [hza, ↓reduceIte] at h; exact List.mem_cons_of_mem _ h
    · simp only [hza, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hr)

/-- No bundle in a `k`-witness EF1 allocation (`k ≥ 2`) can hold two anchors under `f5Val`. -/
private theorem f5_one_anchor_per_bundle {n a m k : Nat}
    (hn : 2 ≤ n) (ha : 1 ≤ a) (hk : 2 ≤ k) (hnam : n * a ≤ m)
    {ps : List (List Nat)} {out : List (List (Fin m))}
    (hex : ExistentialKWitnessNat (f5Val n a m ps) n k out) :
    (∀ B ∈ out, ∃ i : Fin n,
      (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_mul_of_pos_right n (by omega)) hnam)⟩ : Fin m) ∈ B ∧
      ∀ j : Fin n,
        (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_trans (Nat.le_mul_of_pos_right n (by omega)) hnam)⟩ : Fin m) ∈ B → j = i) := by
  rcases hex with ⟨hlen, hpart, hnd, hwit⟩
  have hnm : n ≤ m := by
    have : n * 1 ≤ n * a := Nat.mul_le_mul_left n ha
    omega
  -- Count anchors per bundle using `allFin m`
  let ancFin : List (Fin m) := (allFin m).filter (fun g => decide (g.val < n))
  have hanc_mem : ∀ g : Fin m, g ∈ ancFin ↔ g.val < n := fun g => by
    simp [ancFin, mem_allFin]
  have hanc_nd : ancFin.Nodup := nodup_filter _ (nodup_allFin m)
  have hanc_len : ancFin.length = n := by
    have h1 := nodup_length_le_of_inj_map ancFin (List.range n) Fin.val hanc_nd
      (fun g hg => List.mem_range.mpr ((hanc_mem g).mp hg)) (fun _ _ _ _ h => Fin.ext h)
    have h2 := nodup_length_le_of_inj_map (List.range n) (ancFin.map Fin.val) id List.nodup_range
      (fun i hi => by
        have hlt := List.mem_range.mp hi
        exact List.mem_map.mpr ⟨⟨i, by omega⟩, (hanc_mem ⟨i, by omega⟩).mpr hlt, rfl⟩)
      (fun _ _ _ _ h => h)
    rw [List.length_range] at h1 h2
    rw [List.length_map] at h2
    omega
  have hsum_anc : sumNat (out.map (fun B => (B.filter (fun g => decide (g.val < n))).length)) = n := by
    have hcongr : ∀ B ∈ out, (B.filter (fun g => decide (g.val < n))).length = listNatVal (binVal ancFin) B := by
      intro B _
      rw [listNatVal_binVal_eq_filter_len]
      congr 1
      apply List.filter_congr
      intro g _; simp [hanc_mem g]
    rw [sumNat_map_congr hcongr, sum_filter_partition_eq out ancFin hpart hanc_nd, hanc_len]
  -- If any bundle has 0 anchors, some bundle has ≥ 2 anchors -> contradiction
  have hno_zero : ∀ B ∈ out, 1 ≤ (B.filter (fun g => decide (g.val < n))).length := by
    intro B0 hB0
    apply Classical.byContradiction; intro h0
    have hB0_cnt : (B0.filter (fun g => decide (g.val < n))).length = 0 := by omega
    have hB0_no_anc : ∀ g ∈ B0, ¬(g.val < n) := fun g hg hlt => by
      have hm : g ∈ B0.filter (fun x => decide (x.val < n)) := List.mem_filter.mpr ⟨hg, decide_eq_true hlt⟩
      cases hf : B0.filter (fun x => decide (x.val < n)) with
      | nil => rw [hf] at hm; cases hm
      | cons _ _ => rw [hf] at hB0_cnt; simp at hB0_cnt
    have hB0_val_le : listNatVal (f5Val n a m ps) B0 ≤ sumNat ((List.range (n * (a - 1))).map (fun q => 3 ^ q)) := by
      rw [listNatVal_eq_range_sum (f5Val n a m ps) B0 (hnd B0 hB0)]
      have hm_eq : m = n + (n * (a - 1) + (m - n * a)) := by
        have hna : n * a = n + n * (a - 1) := by
          have ha1 : a = (a - 1) + 1 := by omega
          conv => lhs; rw [ha1]; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        omega
      have hrng : List.range m = List.range (n + (n * (a - 1) + (m - n * a))) := congrArg List.range hm_eq
      rw [hrng, sumNat_range_split, sumNat_range_split]
      have hpart1 : sumNat ((List.range n).map (fun idx =>
          if h : idx < m then (if (⟨idx, h⟩ : Fin m) ∈ B0 then f5Val n a m ps ⟨idx, h⟩ else 0) else 0)) = 0 := by
        have hz : ∀ idx ∈ List.range n,
            (if h : idx < m then (if (⟨idx, h⟩ : Fin m) ∈ B0 then f5Val n a m ps ⟨idx, h⟩ else 0) else 0) = 0 := by
          intro idx hidx
          have hlt := List.mem_range.mp hidx
          by_cases hm' : idx < m
          · simp only [hm', ↓reduceDIte]
            by_cases hmem : (⟨idx, hm'⟩ : Fin m) ∈ B0
            · exact False.elim (hB0_no_anc _ hmem hlt)
            · simp [hmem]
          · simp [hm']
        rw [sumNat_map_congr hz, sumNat_map_const]; simp
      have hpart3 : sumNat ((List.range (m - n * a)).map (fun j =>
          if h : n + (n * (a - 1) + j) < m then
            (if (⟨n + (n * (a - 1) + j), h⟩ : Fin m) ∈ B0 then f5Val n a m ps ⟨n + (n * (a - 1) + j), h⟩ else 0)
          else 0)) = 0 := by
        have hz : ∀ j ∈ List.range (m - n * a),
            (if h : n + (n * (a - 1) + j) < m then
              (if (⟨n + (n * (a - 1) + j), h⟩ : Fin m) ∈ B0 then f5Val n a m ps ⟨n + (n * (a - 1) + j), h⟩ else 0)
            else 0) = 0 := by
          intro j _
          by_cases hm' : n + (n * (a - 1) + j) < m
          · simp only [hm', ↓reduceDIte]
            have hge : ¬(n + (n * (a - 1) + j) < n * a) := by
              have hna : n * a = n + n * (a - 1) := by
                have ha1 : a = (a - 1) + 1 := by omega
                conv => lhs; rw [ha1]; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
              omega
            have hge0 : ¬(n + (n * (a - 1) + j) < n) := by omega
            unfold f5Val; simp [hge0, hge]
          · simp [hm']
        rw [sumNat_map_congr hz, sumNat_map_const]; simp
      have hpart2 : sumNat ((List.range (n * (a - 1))).map (fun j =>
          if h : n + j < m then (if (⟨n + j, h⟩ : Fin m) ∈ B0 then f5Val n a m ps ⟨n + j, h⟩ else 0) else 0)) ≤
          sumNat ((List.range (n * (a - 1))).map (fun q => 3 ^ q)) := by
        apply sumNat_map_le_j; intro j hj
        have hjlt := List.mem_range.mp hj
        by_cases hm' : n + j < m
        · simp only [hm', ↓reduceDIte]
          by_cases hmem : (⟨n + j, hm'⟩ : Fin m) ∈ B0
          · simp only [hmem, ↓reduceIte]
            have hna : n * a = n + n * (a - 1) := by
              have ha1 : a = (a - 1) + 1 := by omega
              conv => lhs; rw [ha1]; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
            unfold f5Val
            have h1 : ¬(n + j < n) := by omega
            have h2 : n + j < n * a := by omega
            simp [h1, h2]
          · simp [hmem]
        · simp [hm']
      rw [hpart1, hpart3]; omega
    -- Some bundle `B1` must hold ≥ 2 anchors
    have hex_ge2 : ∃ B1 ∈ out, 2 ≤ (B1.filter (fun g => decide (g.val < n))).length := by
      apply Classical.byContradiction; intro hno2
      have hle1 : ∀ B ∈ eraseOne B0 out, (B.filter (fun g => decide (g.val < n))).length ≤ 1 := by
        intro B hB
        have hBm : B ∈ out := mem_of_mem_eraseOne hB
        have : ¬(2 ≤ (B.filter (fun g => decide (g.val < n))).length) := fun h => hno2 ⟨B, hBm, h⟩
        omega
      have hsum_er : sumNat ((eraseOne B0 out).map (fun B => (B.filter (fun g => decide (g.val < n))).length)) ≤
          (eraseOne B0 out).length := by
        have h1 := sumNat_map_le_j (eraseOne B0 out) _ (fun _ => 1) hle1
        rw [sumNat_map_const] at h1; omega
      have hsp := sumNat_map_eraseOne (fun B => (B.filter (fun g => decide (g.val < n))).length) hB0
      have her_len := eraseOne_length_of_mem hB0
      omega
    obtain ⟨B1, hB1, hge2⟩ := hex_ge2
    obtain ⟨W, _, hWsub, hWlen, hWef1⟩ := hwit B1 hB1
    have hB1_len : 2 ≤ B1.length := Nat.le_trans hge2 (List.length_filter_le ..)
    cases hW : W with
    | nil => rw [hW] at hWlen; simp at hWlen; omega
    | cons w _ =>
      have hw_mem : w ∈ W := by rw [hW]; exact List.mem_cons_self ..
      have hB1_nd := hnd B1 hB1
      -- Pick an anchor `g ∈ B1` distinct from `w`
      have hex_anc : ∃ g ∈ B1, g.val < n ∧ g ≠ w := by
        cases hf : B1.filter (fun x => decide (x.val < n)) with
        | nil => rw [hf] at hge2; simp at hge2
        | cons x rest =>
          cases rest with
          | nil => rw [hf] at hge2; simp at hge2
          | cons y tail =>
            have hf_nd : (B1.filter (fun x => decide (x.val < n))).Nodup := nodup_filter _ hB1_nd
            rw [hf, List.nodup_cons] at hf_nd
            have hxy : x ≠ y := fun h => hf_nd.1 (h ▸ List.mem_cons_self ..)
            have hxm : x ∈ B1.filter (fun z => decide (z.val < n)) := by rw [hf]; exact List.mem_cons_self ..
            have hym : y ∈ B1.filter (fun z => decide (z.val < n)) := by rw [hf]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            by_cases hxw : x = w
            · exact ⟨y, (List.mem_filter.mp hym).1, of_decide_eq_true (List.mem_filter.mp hym).2,
                     fun h => hxy (hxw.trans h.symm)⟩
            · exact ⟨x, (List.mem_filter.mp hxm).1, of_decide_eq_true (List.mem_filter.mp hxm).2, hxw⟩
      obtain ⟨g, hgB1, hglt, hgw⟩ := hex_anc
      have hgt := f5Val_anchor_gt_nonAnchors hn ha ps g hglt
      have htwo := two_mem_val_le_j (f5Val n a m ps) hB1_nd (hWsub w hw_mem) hgB1 (Ne.symm hgw)
      have hbd := hWef1 w hw_mem B0 hB0
      omega
  -- Since every bundle has ≥ 1 anchor and total = n with n bundles, every bundle has = 1 anchor!
  have hall_one : ∀ B ∈ out, (B.filter (fun g => decide (g.val < n))).length = 1 := by
    intro B hB
    have hsp := sumNat_map_eraseOne (fun X => (X.filter (fun g => decide (g.val < n))).length) hB
    have hge_er : (eraseOne B out).length ≤
        sumNat ((eraseOne B out).map (fun X => (X.filter (fun g => decide (g.val < n))).length)) := by
      have h1 := sumNat_map_le_j (eraseOne B out) (fun _ => 1) _ (fun X hX => hno_zero X (mem_of_mem_eraseOne hX))
      rw [sumNat_map_const] at h1; omega
    have her_len := eraseOne_length_of_mem hB
    have hge1 := hno_zero B hB
    omega
  intro B hB
  have hlen1 := hall_one B hB
  cases hf : B.filter (fun g => decide (g.val < n)) with
  | nil => rw [hf] at hlen1; simp at hlen1
  | cons g rest =>
    cases rest with
    | cons _ _ => rw [hf] at hlen1; simp at hlen1
    | nil =>
      have hgm : g ∈ B.filter (fun x => decide (x.val < n)) := by rw [hf]; exact List.mem_cons_self ..
      have hgB := (List.mem_filter.mp hgm).1
      have hglt := of_decide_eq_true (List.mem_filter.mp hgm).2
      refine ⟨⟨g.val, hglt⟩, hgB, fun j hj => ?_⟩
      have hjm : (⟨j.val, by omega⟩ : Fin m) ∈ B.filter (fun x => decide (x.val < n)) :=
        List.mem_filter.mpr ⟨hj, decide_eq_true j.isLt⟩
      rw [hf, List.mem_singleton] at hjm
      exact Fin.ext (by have := congrArg Fin.val hjm; simpa using this)

/-- Exact addition-only bundle-value identity for a bundle holding unique anchor `i < n`. -/
private theorem f5_bundle_val_identity {n a m : Nat} (hn : 2 ≤ n) (ha : 1 ≤ a) (hnam : n * a ≤ m)
    {ps : List (List Nat)} {B : List (Fin m)} (hBnd : B.Nodup)
    {i : Fin n} (hiB : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_mul_of_pos_right n (by omega)) hnam)⟩ : Fin m) ∈ B)
    (hi_uniq : ∀ j : Fin n, (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_trans (Nat.le_mul_of_pos_right n (by omega)) hnam)⟩ : Fin m) ∈ B → j = i) :
    listNatVal (f5Val n a m ps) B +
      sumNat ((List.range (n * (a - 1))).map (fun q =>
        if hq : n + q < m then
          (if f5Target n ps q == i.val && !decide ((⟨n + q, hq⟩ : Fin m) ∈ B) then 3 ^ q else 0)
        else 0)) =
    3 ^ (n * a) +
      sumNat ((List.range (n * (a - 1))).map (fun q =>
        if hq : n + q < m then
          (if !(f5Target n ps q == i.val) && decide ((⟨n + q, hq⟩ : Fin m) ∈ B) then 3 ^ q else 0)
        else 0)) := by
  have hna : n * a = n + n * (a - 1) := by
    have ha1 : a = (a - 1) + 1 := by omega
    conv => lhs; rw [ha1]; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  rw [listNatVal_eq_range_sum (f5Val n a m ps) B hBnd]
  have hm_eq : m = n + (n * (a - 1) + (m - n * a)) := by omega
  have hrng : List.range m = List.range (n + (n * (a - 1) + (m - n * a))) := congrArg List.range hm_eq
  rw [hrng, sumNat_range_split, sumNat_range_split]
  -- Anchor part equals `3^(n*a) - f5AnchorDeduct n a ps i.val`
  have hanc_sum : sumNat ((List.range n).map (fun idx =>
      if h : idx < m then (if (⟨idx, h⟩ : Fin m) ∈ B then f5Val n a m ps ⟨idx, h⟩ else 0) else 0)) =
      3 ^ (n * a) - f5AnchorDeduct n a ps i.val := by
    have hsp := sumNat_map_eraseOne (fun idx =>
      if h : idx < m then (if (⟨idx, h⟩ : Fin m) ∈ B then f5Val n a m ps ⟨idx, h⟩ else 0) else 0)
      (List.mem_range.mpr i.isLt)
    have hrest0 : ∀ idx ∈ eraseOne i.val (List.range n),
        (if h : idx < m then (if (⟨idx, h⟩ : Fin m) ∈ B then f5Val n a m ps ⟨idx, h⟩ else 0) else 0) = 0 := by
      intro idx hidx
      have hm_er := (mem_eraseOne_iff List.nodup_range).mp hidx
      have hlt := List.mem_range.mp hm_er.1
      by_cases hm' : idx < m
      · simp only [hm', ↓reduceDIte]
        by_cases hmem : (⟨idx, hm'⟩ : Fin m) ∈ B
        · have heq := hi_uniq ⟨idx, hlt⟩ hmem
          exact False.elim (hm_er.2 (congrArg Fin.val heq))
        · simp [hmem]
      · simp [hm']
    rw [sumNat_map_congr hrest0, sumNat_map_const] at hsp
    simp only [Nat.mul_zero, Nat.zero_add] at hsp
    rw [← hsp]
    have him : i.val < m := by omega
    simp only [him, ↓reduceDIte, hiB, ↓reduceIte, f5Val, i.isLt]
  -- Zero padding part = 0
  have hzero_sum : sumNat ((List.range (m - n * a)).map (fun j =>
      if h : n + (n * (a - 1) + j) < m then
        (if (⟨n + (n * (a - 1) + j), h⟩ : Fin m) ∈ B then f5Val n a m ps ⟨n + (n * (a - 1) + j), h⟩ else 0)
      else 0)) = 0 := by
    have hz : ∀ j ∈ List.range (m - n * a),
        (if h : n + (n * (a - 1) + j) < m then
          (if (⟨n + (n * (a - 1) + j), h⟩ : Fin m) ∈ B then f5Val n a m ps ⟨n + (n * (a - 1) + j), h⟩ else 0)
        else 0) = 0 := by
      intro j _
      by_cases hm' : n + (n * (a - 1) + j) < m
      · simp only [hm', ↓reduceDIte]
        have h1 : ¬(n + (n * (a - 1) + j) < n) := by omega
        have h2 : ¬(n + (n * (a - 1) + j) < n * a) := by omega
        unfold f5Val; simp [h1, h2]
      · simp [hm']
    rw [sumNat_map_congr hz, sumNat_map_const]; simp
  rw [hanc_sum, hzero_sum, Nat.add_zero]
  have hded_le : f5AnchorDeduct n a ps i.val ≤ 3 ^ (n * a) := by
    have h1 := f5AnchorDeduct_le_all n a ps i.val
    have h2 := f5_nonAnchor_sum_lt_half_V hn ha
    omega
  -- Pointwise identity over `q ∈ List.range (n * (a - 1))`:
  -- `(inB? 3^q) + (isTgt && !inB? 3^q) = (isTgt? 3^q) + (!isTgt && inB? 3^q)`
  have hcomb :
      sumNat ((List.range (n * (a - 1))).map (fun q =>
        if h : n + q < m then (if (⟨n + q, h⟩ : Fin m) ∈ B then f5Val n a m ps ⟨n + q, h⟩ else 0) else 0)) +
      sumNat ((List.range (n * (a - 1))).map (fun q =>
        if hq : n + q < m then
          (if f5Target n ps q == i.val && !decide ((⟨n + q, hq⟩ : Fin m) ∈ B) then 3 ^ q else 0)
        else 0)) =
      f5AnchorDeduct n a ps i.val +
      sumNat ((List.range (n * (a - 1))).map (fun q =>
        if hq : n + q < m then
          (if !(f5Target n ps q == i.val) && decide ((⟨n + q, hq⟩ : Fin m) ∈ B) then 3 ^ q else 0)
        else 0)) := by
    unfold f5AnchorDeduct
    rw [← sumNat_map_add_j, ← sumNat_map_add_j]
    apply sumNat_map_congr; intro q hq
    have hqlt := List.mem_range.mp hq
    have hqm : n + q < m := by omega
    have hqna : n + q < n * a := by omega
    have hqn : ¬(n + q < n) := by omega
    simp only [hqm, ↓reduceDIte, f5Val, hqn, hqna, ↓reduceIte, Nat.add_sub_cancel_left]
    by_cases ht : (f5Target n ps q == i.val) = true <;>
    by_cases hm : (⟨n + q, hqm⟩ : Fin m) ∈ B <;> simp [ht, hm]
  omega

private theorem list_range_add (u v : Nat) :
    List.range (u + v) = List.range u ++ (List.range v).map (fun j => u + j) := by
  induction v with
  | zero => simp
  | succ v ih =>
    have h1 : u + (v + 1) = (u + v) + 1 := by omega
    rw [h1, List.range_succ, ih, List.range_succ, List.map_append, List.map_singleton, List.append_assoc]

private theorem exists_max_nat (N : Nat) (P : Nat → Prop)
    (hex : ∃ q < N, P q) : ∃ q < N, P q ∧ ∀ q', q < q' → q' < N → ¬P q' := by
  induction N with
  | zero => obtain ⟨q, hq, _⟩ := hex; omega
  | succ N ih =>
    by_cases htop : P N
    · exact ⟨N, Nat.lt_succ_self N, htop, fun q' h1 h2 => by omega⟩
    · have hex' : ∃ q < N, P q := by
        obtain ⟨q, hq, hp⟩ := hex
        by_cases heq : q = N
        · subst heq; exact False.elim (htop hp)
        · exact ⟨q, by omega, hp⟩
      obtain ⟨q, hq, hp, hmax⟩ := ih hex'
      refine ⟨q, by omega, hp, fun q' h1 h2 => ?_⟩
      by_cases heq : q' = N
      · subst heq; exact htop
      · exact hmax q' h1 (by omega)

private theorem nodup_getElem_inj {A : Type} {L : List A} (hnd : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length) (heq : L[i]'hi = L[j]'hj) : i = j := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hnd.1 (heq ▸ List.getElem_mem (by simp at hj; omega)))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hnd.1 (heq.symm ▸ List.getElem_mem (by simp at hi; omega)))
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

/-- Each target block of `f5Val` contains at most `a - 1` non-anchors (at most 1 per layer). -/
private theorem f5_target_nonAnchors_count_le {n a : Nat} {ps : List (List Nat)}
    (hn : 2 ≤ n) (hps : ps ∈ layerPermsList n (a - 1)) (i : Nat) :
    ((List.range (n * (a - 1))).filter (fun q => f5Target n ps q == i)).length ≤ a - 1 := by
  have hprops := layerPermsList_props hps
  have haux : ∀ L, L ≤ a - 1 →
      ((List.range (n * L)).filter (fun q => f5Target n ps q == i)).length ≤ L := by
    intro L
    induction L with
    | zero => intro _; simp
    | succ L ih =>
      intro hL
      have hmul : n * (L + 1) = n * L + n := by rw [Nat.mul_add, Nat.mul_one]
      rw [hmul, list_range_add, List.filter_append, List.length_append]
      have hprev := ih (by omega)
      -- At layer `L`, `ps[L]` is a permutation of `[0..n-1]`, so at most 1 index `j < n` maps to `i`.
      have hLlt : L < ps.length := by omega
      have hpL : ps[L]'hLlt ∈ permsList n := hprops.2 _ (List.getElem_mem hLlt)
      have hpL_props := permsList_props hpL
      have hlayer_le : (((List.range n).map (fun j => n * L + j)).filter (fun q => f5Target n ps q == i)).length ≤ 1 := by
        let filt := ((List.range n).map (fun j => n * L + j)).filter (fun q => f5Target n ps q == i)
        show filt.length ≤ 1
        cases hf : filt with
        | nil => simp
        | cons x rest =>
          cases rest with
          | nil => simp
          | cons y tail =>
            exfalso
            have hnd_map : ((List.range n).map (fun j => n * L + j)).Nodup := by
              have haux_nd : ∀ (U : List Nat), U.Nodup → (U.map (fun j => n * L + j)).Nodup := by
                intro U hU
                induction U with
                | nil => exact List.nodup_nil
                | cons u us ihu =>
                  rw [List.nodup_cons] at hU
                  simp only [List.map_cons, List.nodup_cons, List.mem_map]
                  refine ⟨?_, ihu hU.2⟩
                  rintro ⟨v, hv, heq⟩
                  have hvu : v = u := by omega
                  exact hU.1 (hvu ▸ hv)
              exact haux_nd (List.range n) List.nodup_range
            have hnd_f : filt.Nodup := nodup_filter _ hnd_map
            rw [hf, List.nodup_cons] at hnd_f
            have hxy : x ≠ y := fun h => hnd_f.1 (h ▸ List.mem_cons_self ..)
            have hx_m : x ∈ filt := by rw [hf]; exact List.mem_cons_self ..
            have hy_m : y ∈ filt := by rw [hf]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            obtain ⟨jx, hjx_r, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx_m).1
            obtain ⟨jy, hjy_r, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy_m).1
            have hjx : jx < n := List.mem_range.mp hjx_r
            have hjy : jy < n := List.mem_range.mp hjy_r
            have ht_eq : ∀ j (hj : j < n), f5Target n ps (n * L + j) = (ps[L]'hLlt)[j]'(by omega) := by
              intro j hj
              unfold f5Target
              have hdiv : (n * L + j) / n = L := by
                rw [Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt hj, Nat.add_zero]
              have hmod : (n * L + j) % n = j := by
                rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
              rw [hdiv, hmod]
              have hget1 : ps.getD L [] = ps[L]'hLlt := by unfold List.getD; rw [List.getElem?_eq_getElem hLlt]; rfl
              rw [hget1]
              have hjlen : j < (ps[L]'hLlt).length := by omega
              unfold List.getD; rw [List.getElem?_eq_getElem hjlen]; rfl
            have hx_t : f5Target n ps (n * L + jx) = i := beq_iff_eq.mp (List.mem_filter.mp hx_m).2
            have hy_t : f5Target n ps (n * L + jy) = i := beq_iff_eq.mp (List.mem_filter.mp hy_m).2
            rw [ht_eq jx hjx] at hx_t
            rw [ht_eq jy hjy] at hy_t
            have hjeq : jx = jy := nodup_getElem_inj hpL_props.2.1 (by omega) (by omega) (hx_t.trans hy_t.symm)
            exact hxy (by rw [hjeq])
      omega
  exact haux (a - 1) (Nat.le_refl _)

/-- **F5 Unique Support Projection Lemma**:
    For `n ≥ 2`, `1 ≤ a < k`, `n * a ≤ m`, and `ps ∈ layerPermsList n (a - 1)`,
    every existential `k`-witness EF1 allocation under `f5Val n a m ps` places every non-anchor
    `n + q` (`0 ≤ q < n * (a - 1)`) in the SAME bundle as its target anchor `f5Target n ps q`. -/
theorem f5_unique_projection {n a m k : Nat}
    (hn : 2 ≤ n) (ha : 1 ≤ a) (hak : a < k) (hnam : n * a ≤ m)
    {ps : List (List Nat)} (hps : ps ∈ layerPermsList n (a - 1))
    {out : List (List (Fin m))} (hex : ExistentialKWitnessNat (f5Val n a m ps) n k out) :
    ∀ (q : Nat) (hq : q < n * (a - 1)) (B : List (Fin m)), B ∈ out →
      (⟨n + q, by
        have : n * a = n + n * (a - 1) := by
          have ha1 : a = (a - 1) + 1 := by omega
          conv => lhs; rw [ha1]; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        omega⟩ : Fin m) ∈ B →
      (⟨f5Target n ps q, by
        have hprops := layerPermsList_props hps
        have hdiv : q / n < a - 1 := Nat.div_lt_of_lt_mul hq
        have hmod : q % n < n := Nat.mod_lt q (by omega)
        have hLlt : q / n < ps.length := by omega
        have hpL := permsList_props (hprops.2 _ (List.getElem_mem hLlt))
        have hget1 : ps.getD (q / n) [] = ps[q / n]'hLlt := by unfold List.getD; rw [List.getElem?_eq_getElem hLlt]; rfl
        have ht : f5Target n ps q < n := by
          unfold f5Target; rw [hget1]
          have hjlen : q % n < (ps[q / n]'hLlt).length := by omega
          have hget2 : (ps[q / n]'hLlt).getD (q % n) 0 = (ps[q / n]'hLlt)[q % n]'hjlen := by
            unfold List.getD; rw [List.getElem?_eq_getElem hjlen]; rfl
          rw [hget2]; exact (hpL.2.2 _).mp (List.getElem_mem hjlen)
        have : n ≤ m := by have := Nat.mul_le_mul_left n ha; omega
        omega⟩ : Fin m) ∈ B := by
  have hna : n * a = n + n * (a - 1) := by
    have ha1 : a = (a - 1) + 1 := by omega
    conv => lhs; rw [ha1]; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have hnm : n ≤ m := by omega
  have hprops := layerPermsList_props hps
  have ht_lt : ∀ q < n * (a - 1), f5Target n ps q < n := by
    intro q hq
    have hdiv : q / n < a - 1 := Nat.div_lt_of_lt_mul hq
    have hmod : q % n < n := Nat.mod_lt q (by omega)
    have hLlt : q / n < ps.length := by omega
    have hpL := permsList_props (hprops.2 _ (List.getElem_mem hLlt))
    unfold f5Target
    have hget1 : ps.getD (q / n) [] = ps[q / n]'hLlt := by unfold List.getD; rw [List.getElem?_eq_getElem hLlt]; rfl
    rw [hget1]
    have hjlen : q % n < (ps[q / n]'hLlt).length := by omega
    have hget2 : (ps[q / n]'hLlt).getD (q % n) 0 = (ps[q / n]'hLlt)[q % n]'hjlen := by
      unfold List.getD; rw [List.getElem?_eq_getElem hjlen]; rfl
    rw [hget2]; exact (hpL.2.2 _).mp (List.getElem_mem hjlen)
  have hanc := f5_one_anchor_per_bundle hn ha (by omega) hnam hex
  rcases hex with ⟨hlen, hpart, hnd, hwit⟩
  have huniqB := unique_bundle_in_out hpart
  -- Prove by contradiction using the globally maximum misplaced non-anchor `q*`
  apply Classical.byContradiction; intro hnot
  have hex_mis : ∃ q, ∃ hq : q < n * (a - 1),
      ∃ B ∈ out, (⟨n + q, by omega⟩ : Fin m) ∈ B ∧ (⟨f5Target n ps q, by have := ht_lt q hq; omega⟩ : Fin m) ∉ B := by
    apply Classical.byContradiction; intro hno
    exact hnot (fun q hq B hB hqB => Classical.byContradiction (fun hnotT => hno ⟨q, hq, B, hB, hqB, hnotT⟩))
  let MisP : Nat → Prop := fun q =>
    if hq : q < n * (a - 1) then
      ∃ B ∈ out, (⟨n + q, by omega⟩ : Fin m) ∈ B ∧ (⟨f5Target n ps q, by have := ht_lt q hq; omega⟩ : Fin m) ∉ B
    else False
  have hex_misP : ∃ q < n * (a - 1), MisP q := by
    obtain ⟨q, hq, B, hB, hqB, hnotT⟩ := hex_mis
    exact ⟨q, hq, by dsimp only [MisP]; simp only [hq, ↓reduceDIte]; exact ⟨B, hB, hqB, hnotT⟩⟩
  obtain ⟨qstar, hqstar, hmis_star, hmax_star⟩ := exists_max_nat (n * (a - 1)) MisP hex_misP
  dsimp only [MisP] at hmis_star; simp only [hqstar, ↓reduceDIte] at hmis_star
  obtain ⟨Bh, hBh, hqstar_Bh, hnotT_Bh⟩ := hmis_star
  obtain ⟨ih, hih_Bh, hih_uniq⟩ := hanc Bh hBh
  have hlt_star : f5Target n ps qstar < n := ht_lt qstar hqstar
  let il : Fin n := ⟨f5Target n ps qstar, hlt_star⟩
  have hih_ne_il : ih ≠ il := fun heq => hnotT_Bh (by
    have hval : (⟨ih.val, by omega⟩ : Fin m) = ⟨f5Target n ps qstar, by omega⟩ :=
      Fin.ext (show ih.val = f5Target n ps qstar from congrArg Fin.val heq)
    exact hval ▸ hih_Bh)
  obtain ⟨Bl, hBl, hil_Bl⟩ := huniqB.1 ⟨il.val, by omega⟩
  obtain ⟨il', hil'_Bl, hil'_uniq⟩ := hanc Bl hBl
  have hil_eq : il = il' := hil'_uniq il hil_Bl
  subst hil_eq
  have hBh_ne_Bl : Bh ≠ Bl := fun heq => hnotT_Bh (heq ▸ hil_Bl)
  have hqstar_not_Bl : (⟨n + qstar, by omega⟩ : Fin m) ∉ Bl := fun hm =>
    hBh_ne_Bl (huniqB.2 _ Bh Bl hBh hBl hqstar_Bh hm)
  -- For every `q > qstar` (`q < n*(a-1)`), `n + q` is in its true anchor's bundle!
  have hall_above_ok : ∀ q (hq : q < n * (a - 1)), qstar < q →
      ∀ B ∈ out, ∀ i : Fin n, (⟨i.val, by omega⟩ : Fin m) ∈ B →
        ((⟨n + q, by omega⟩ : Fin m) ∈ B ↔ f5Target n ps q = i.val) := by
    intro q hq hgt B hB i hiB
    have hnot_mis := hmax_star q hgt hq
    dsimp only [MisP] at hnot_mis; simp only [hq, ↓reduceDIte] at hnot_mis
    have htq : f5Target n ps q < n := ht_lt q hq
    constructor
    · intro hqB
      have htgB : (⟨f5Target n ps q, by omega⟩ : Fin m) ∈ B :=
        Classical.byContradiction (fun hnt => hnot_mis ⟨B, hB, hqB, hnt⟩)
      obtain ⟨j, _, hj_uniq⟩ := hanc B hB
      have h1 := hj_uniq i hiB
      have h2 := hj_uniq ⟨f5Target n ps q, htq⟩ htgB
      have : (⟨f5Target n ps q, htq⟩ : Fin n) = i := h2.trans h1.symm
      exact congrArg Fin.val this
    · intro hteq
      obtain ⟨Bq, hBq, hqBq⟩ := huniqB.1 ⟨n + q, by omega⟩
      have htgBq : (⟨f5Target n ps q, by omega⟩ : Fin m) ∈ Bq :=
        Classical.byContradiction (fun hnt => hnot_mis ⟨Bq, hBq, hqBq, hnt⟩)
      have hiBq : (⟨i.val, by omega⟩ : Fin m) ∈ Bq := by
        have heq_f : (⟨i.val, by omega⟩ : Fin m) = ⟨f5Target n ps q, by omega⟩ := Fin.ext hteq.symm
        rw [heq_f]; exact htgBq
      have hBeq : Bq = B := huniqB.2 _ Bq B hBq hB hiBq hiB
      exact hBeq ▸ hqBq
  -- Compute bundle value lower/upper bounds via `f5_bundle_val_identity`
  let R := sumNat ((List.range qstar).map (fun q => 3 ^ q))
  have hR_eq : 2 * R + 1 = 3 ^ qstar := geom_sum_three_eq qstar
  have hid_h := f5_bundle_val_identity (ps := ps) hn ha hnam (hnd Bh hBh) hih_Bh hih_uniq
  have hid_l := f5_bundle_val_identity (ps := ps) hn ha hnam (hnd Bl hBl) hil_Bl hil'_uniq
  -- Helper: any sum over `q < n*(a-1)` vanishing for `q ≥ qstar` is `≤ R`
  have hle_R : ∀ (p : Nat → Bool), (∀ q < n * (a - 1), qstar ≤ q → p q = false) →
      sumNat ((List.range (n * (a - 1))).map (fun q => if p q then 3 ^ q else 0)) ≤ R := by
    intro p hp
    have hsp : n * (a - 1) = qstar + (n * (a - 1) - qstar) := by omega
    have hrng : List.range (n * (a - 1)) = List.range (qstar + (n * (a - 1) - qstar)) := congrArg List.range hsp
    rw [hrng, sumNat_range_split]
    have h2 : sumNat ((List.range (n * (a - 1) - qstar)).map (fun j => if p (qstar + j) then 3 ^ (qstar + j) else 0)) = 0 := by
      have hz : ∀ j ∈ List.range (n * (a - 1) - qstar), (if p (qstar + j) then 3 ^ (qstar + j) else 0) = 0 := by
        intro j hj; have := List.mem_range.mp hj; rw [hp (qstar + j) (by omega) (by omega)]; rfl
      rw [sumNat_map_congr hz, sumNat_map_const]; simp
    rw [h2, Nat.add_zero]
    apply sumNat_map_le_j; intro q _; cases p q <;> simp
  -- Helper: any sum over `q < n*(a-1)` where `p qstar = true` is `≥ 3^qstar`
  have hge_w : ∀ (p : Nat → Bool), p qstar = true →
      3 ^ qstar ≤ sumNat ((List.range (n * (a - 1))).map (fun q => if p q then 3 ^ q else 0)) := by
    intro p hp
    have hmem : qstar ∈ List.range (n * (a - 1)) := List.mem_range.mpr hqstar
    have hle := le_sumNat_of_mem (fun q => if p q then 3 ^ q else 0) hmem
    simpa [hp] using hle
  -- Convert `hid_h` and `hid_l` sums to simple Bool predicates
  have hcongr_pred : ∀ (P : Nat → Bool) (F : Nat → Nat),
      (∀ q < n * (a - 1), F q = if P q then 3 ^ q else 0) →
      sumNat ((List.range (n * (a - 1))).map F) = sumNat ((List.range (n * (a - 1))).map (fun q => if P q then 3 ^ q else 0)) := by
    intro P F hF
    apply sumNat_map_congr; intro q hq; exact hF q (List.mem_range.mp hq)
  -- Apply to Bh: lost ≤ R, gained ≥ 3^qstar
  have hBh_lost_le : sumNat ((List.range (n * (a - 1))).map (fun q =>
      if hq : n + q < m then (if f5Target n ps q == ih.val && !decide ((⟨n + q, hq⟩ : Fin m) ∈ Bh) then 3 ^ q else 0) else 0)) ≤ R := by
    let P : Nat → Bool := fun q => if hq : n + q < m then f5Target n ps q == ih.val && !decide ((⟨n + q, hq⟩ : Fin m) ∈ Bh) else false
    rw [hcongr_pred P _ (fun q hq => by dsimp only [P]; simp only [show n + q < m by omega, ↓reduceDIte])]
    apply hle_R; intro q hq hge
    dsimp only [P]; simp only [show n + q < m by omega, ↓reduceDIte]
    by_cases hgt : qstar < q
    · by_cases ht : f5Target n ps q = ih.val
      · have hm := (hall_above_ok q hq hgt Bh hBh ih hih_Bh).mpr ht
        simp [ht, hm]
      · simp [ht]
    · have heq : q = qstar := by omega
      have hne : f5Target n ps q ≠ ih.val := by rw [heq]; exact fun h => hih_ne_il (Fin.ext h.symm)
      simp [hne]
  have hBh_gain_ge : 3 ^ qstar ≤ sumNat ((List.range (n * (a - 1))).map (fun q =>
      if hq : n + q < m then (if !(f5Target n ps q == ih.val) && decide ((⟨n + q, hq⟩ : Fin m) ∈ Bh) then 3 ^ q else 0) else 0)) := by
    let P : Nat → Bool := fun q => if hq : n + q < m then !(f5Target n ps q == ih.val) && decide ((⟨n + q, hq⟩ : Fin m) ∈ Bh) else false
    rw [hcongr_pred P _ (fun q hq => by dsimp only [P]; simp only [show n + q < m by omega, ↓reduceDIte])]
    apply hge_w
    dsimp only [P]; simp only [show n + qstar < m by omega, ↓reduceDIte]
    have hne : f5Target n ps qstar ≠ ih.val := fun h => hih_ne_il (Fin.ext h.symm)
    simp [hne, hqstar_Bh]
  -- Apply to Bl: lost ≥ 3^qstar, gained ≤ R
  have hBl_lost_ge : 3 ^ qstar ≤ sumNat ((List.range (n * (a - 1))).map (fun q =>
      if hq : n + q < m then (if f5Target n ps q == il.val && !decide ((⟨n + q, hq⟩ : Fin m) ∈ Bl) then 3 ^ q else 0) else 0)) := by
    let P : Nat → Bool := fun q => if hq : n + q < m then f5Target n ps q == il.val && !decide ((⟨n + q, hq⟩ : Fin m) ∈ Bl) else false
    rw [hcongr_pred P _ (fun q hq => by dsimp only [P]; simp only [show n + q < m by omega, ↓reduceDIte])]
    apply hge_w
    dsimp only [P]; simp only [show n + qstar < m by omega, ↓reduceDIte]
    simp [il, hqstar_not_Bl]
  have hBl_gain_le : sumNat ((List.range (n * (a - 1))).map (fun q =>
      if hq : n + q < m then (if !(f5Target n ps q == il.val) && decide ((⟨n + q, hq⟩ : Fin m) ∈ Bl) then 3 ^ q else 0) else 0)) ≤ R := by
    let P : Nat → Bool := fun q => if hq : n + q < m then !(f5Target n ps q == il.val) && decide ((⟨n + q, hq⟩ : Fin m) ∈ Bl) else false
    rw [hcongr_pred P _ (fun q hq => by dsimp only [P]; simp only [show n + q < m by omega, ↓reduceDIte])]
    apply hle_R; intro q hq hge
    dsimp only [P]; simp only [show n + q < m by omega, ↓reduceDIte]
    by_cases hgt : qstar < q
    · by_cases hm : (⟨n + q, by omega⟩ : Fin m) ∈ Bl
      · have ht := (hall_above_ok q hq hgt Bl hBl il hil_Bl).mp hm
        simp [ht, hm]
      · simp [hm]
    · have heq : q = qstar := by omega
      subst heq; simp [il]
  have hgap : listNatVal (f5Val n a m ps) Bl + 3 ^ qstar + 1 ≤ listNatVal (f5Val n a m ps) Bh := by omega
  -- Inspect Bh's existential witness set `W`
  obtain ⟨W, hWnd, hWsub, hWlen, hWef1⟩ := hwit Bh hBh
  have hW_gt : ∀ x ∈ W, 3 ^ qstar + 1 ≤ f5Val n a m ps x := by
    intro x hx
    have hle := hWef1 x hx Bl hBl
    omega
  -- `gstar := ⟨n + qstar, _⟩ ∈ Bh` cannot lie in `W`, so `W.length < Bh.length`
  let gstar : Fin m := ⟨n + qstar, by omega⟩
  have hgstar_not_W : gstar ∉ W := by
    intro hm
    have hgt := hW_gt gstar hm
    have hvg : f5Val n a m ps gstar = 3 ^ qstar := by
      unfold f5Val; dsimp only [gstar]
      have h1 : ¬(n + qstar < n) := by omega
      have h2 : n + qstar < n * a := by omega
      simp [h1, h2]
    omega
  have hW_lt_Bh : W.length < Bh.length := by
    have hd : (gstar :: W).Nodup := List.nodup_cons.mpr ⟨hgstar_not_W, hWnd⟩
    have hle := nodup_length_le_of_inj_map (gstar :: W) Bh id hd (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hqstar_Bh
      · exact hWsub x hx') (fun _ _ _ _ h => h)
    rw [List.length_cons] at hle; omega
  -- Every `x ∈ W` maps injectively into `ih.val :: targetNonAnchors(ih)`, which has length ≤ a < k!
  let tgtList : List Nat := ih.val :: ((List.range (n * (a - 1))).filter (fun q => f5Target n ps q == ih.val)).map (fun q => n + q)
  have htgt_len : tgtList.length ≤ a := by
    dsimp only [tgtList]; rw [List.length_cons, List.length_map]
    have hcnt := f5_target_nonAnchors_count_le hn hps ih.val
    omega
  have hW_in_tgt : ∀ x ∈ W, x.val ∈ tgtList := by
    intro x hx
    have hvx := hW_gt x hx
    have hxBh := hWsub x hx
    by_cases hx_anc : x.val < n
    · have heq := hih_uniq ⟨x.val, hx_anc⟩ hxBh
      have hval : x.val = ih.val := congrArg Fin.val heq
      dsimp only [tgtList]; rw [hval]; exact List.mem_cons_self ..
    · by_cases hx_na : x.val < n * a
      · have hv_eq : f5Val n a m ps x = 3 ^ (x.val - n) := by
          unfold f5Val; simp [hx_anc, hx_na]
        rw [hv_eq] at hvx
        have hq_gt : qstar < x.val - n := by
          apply Classical.byContradiction; intro hle
          have hp := pow_three_mono (show x.val - n ≤ qstar by omega)
          omega
        have hq_lt : x.val - n < n * (a - 1) := by omega
        have hx_eq : (⟨n + (x.val - n), by omega⟩ : Fin m) = x := Fin.ext (by dsimp only; omega)
        have hteq : f5Target n ps (x.val - n) = ih.val :=
          (hall_above_ok (x.val - n) hq_lt hq_gt Bh hBh ih hih_Bh).mp (hx_eq.symm ▸ hxBh)
        dsimp only [tgtList]
        apply List.mem_cons_of_mem
        apply List.mem_map.mpr
        exact ⟨x.val - n, List.mem_filter.mpr ⟨List.mem_range.mpr hq_lt, beq_iff_eq.mpr hteq⟩, by omega⟩
      · exfalso
        have hv0 : f5Val n a m ps x = 0 := by unfold f5Val; simp [hx_anc, hx_na]
        omega
  have hW_le_a : W.length ≤ a := Nat.le_trans
    (nodup_length_le_of_inj_map W tgtList Fin.val hWnd hW_in_tgt (fun _ _ _ _ heq => Fin.ext heq))
    htgt_len
  omega

/-- **Theorem F5 (Layered Permutation Lower Bound)**:
    For all `n ≥ 2`, `1 ≤ a < k`, and `n * a ≤ m`, any comparison decision tree `T`
    computing existential (or certified) `k`-witness EF1 satisfies
      `(fact n) ^ (a - 1) ≤ 2 ^ (orderedTreeDepth T)`. -/
theorem f5_layered_permutation_bound (n m k a : Nat)
    (hn : 2 ≤ n) (ha : 1 ≤ a) (hak : a < k) (hnam : n * a ≤ m)
    (T : OrderedAllocTree n m)
    (hT : ∀ v : Fin m → Nat, ExistentialKWitnessNat v n k (evalOrderedTree v T)) :
    (fact n) ^ (a - 1) ≤ 2 ^ (orderedTreeDepth T) := by
  have hna : n * a = n + n * (a - 1) := by
    have ha1 : a = (a - 1) + 1 := by omega
    conv => lhs; rw [ha1]; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have hmap_mem : ∀ ps ∈ layerPermsList n (a - 1),
      evalOrderedTree (f5Val n a m ps) T ∈ orderedTreeLeaves T :=
    fun ps _ => evalOrderedTree_mem_leaves (f5Val n a m ps) T
  have hmap_inj : ∀ ps1 ∈ layerPermsList n (a - 1), ∀ ps2 ∈ layerPermsList n (a - 1),
      evalOrderedTree (f5Val n a m ps1) T = evalOrderedTree (f5Val n a m ps2) T → ps1 = ps2 := by
    intro ps1 h1 ps2 h2 heq
    have hp1 := layerPermsList_props h1
    have hp2 := layerPermsList_props h2
    have hT1 := hT (f5Val n a m ps1)
    have hT2 := hT (f5Val n a m ps2)
    rw [← heq] at hT2
    let out := evalOrderedTree (f5Val n a m ps1) T
    have hanc1 := f5_one_anchor_per_bundle hn ha (by omega) hnam hT1
    have huniq1 := unique_bundle_in_out hT1.2.1
    apply List.ext_getElem (by omega)
    intro L hL1 hL2
    have hpL1 := permsList_props (hp1.2 _ (List.getElem_mem hL1))
    have hpL2 := permsList_props (hp2.2 _ (List.getElem_mem hL2))
    apply List.ext_getElem (by omega)
    intro j hj1 hj2
    have hj_lt : j < n := by omega
    have hq_lt : n * L + j < n * (a - 1) := by
      have h1' : n * (L + 1) ≤ n * (a - 1) := Nat.mul_le_mul_left n (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1'; omega
    obtain ⟨B, hB, hqB⟩ := huniq1.1 ⟨n + (n * L + j), by omega⟩
    have ht1B := f5_unique_projection hn ha hak hnam h1 hT1 (n * L + j) hq_lt B hB hqB
    have ht2B := f5_unique_projection hn ha hak hnam h2 hT2 (n * L + j) hq_lt B hB hqB
    have ht_eq : ∀ (ps : List (List Nat)) (hps : ps ∈ layerPermsList n (a - 1)) (hL : L < ps.length) (hj : j < (ps[L]'hL).length),
        f5Target n ps (n * L + j) = (ps[L]'hL)[j]'hj := by
      intro ps _ hL hj
      unfold f5Target
      have hdiv : (n * L + j) / n = L := by
        rw [Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt hj_lt, Nat.add_zero]
      have hmod : (n * L + j) % n = j := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
      rw [hdiv, hmod]
      have hg1 : ps.getD L [] = ps[L]'hL := by unfold List.getD; rw [List.getElem?_eq_getElem hL]; rfl
      rw [hg1]
      unfold List.getD; rw [List.getElem?_eq_getElem hj]; rfl
    have hlt1 : f5Target n ps1 (n * L + j) < n := by
      rw [ht_eq ps1 h1 hL1 hj1]; exact (hpL1.2.2 _).mp (List.getElem_mem hj1)
    have hlt2 : f5Target n ps2 (n * L + j) < n := by
      rw [ht_eq ps2 h2 hL2 hj2]; exact (hpL2.2.2 _).mp (List.getElem_mem hj2)
    obtain ⟨i0, _, hi0_uniq⟩ := hanc1 B hB
    have he1 := hi0_uniq ⟨f5Target n ps1 (n * L + j), hlt1⟩ ht1B
    have he2 := hi0_uniq ⟨f5Target n ps2 (n * L + j), hlt2⟩ ht2B
    have hfeq : f5Target n ps1 (n * L + j) = f5Target n ps2 (n * L + j) :=
      congrArg Fin.val (he1.trans he2.symm)
    rw [ht_eq ps1 h1 hL1 hj1, ht_eq ps2 h2 hL2 hj2] at hfeq
    exact hfeq
  have hle := nodup_length_le_of_inj_map (layerPermsList n (a - 1)) (orderedTreeLeaves T)
    (fun ps => evalOrderedTree (f5Val n a m ps) T) (layerPermsList_nodup n (a - 1)) hmap_mem hmap_inj
  rw [layerPermsList_length] at hle
  exact Nat.le_trans hle (orderedTreeLeaves_length_le_pow T)

/-- **Theorem F5 Explicit Power Corollary**:
    `n ^ (n * (a - 1)) ≤ 2 ^ (2 * orderedTreeDepth T)` (no factorial factor). -/
theorem f5_explicit_pow_bound (n m k a : Nat)
    (hn : 2 ≤ n) (ha : 1 ≤ a) (hak : a < k) (hnam : n * a ≤ m)
    (T : OrderedAllocTree n m)
    (hT : ∀ v : Fin m → Nat, ExistentialKWitnessNat v n k (evalOrderedTree v T)) :
    n ^ (n * (a - 1)) ≤ 2 ^ (2 * orderedTreeDepth T) := by
  have hf5 := f5_layered_permutation_bound n m k a hn ha hak hnam T hT
  have hsq : ((fact n) ^ (a - 1)) ^ 2 ≤ (2 ^ (orderedTreeDepth T)) ^ 2 :=
    Nat.pow_le_pow_left hf5 2
  have h1 : n ^ (n * (a - 1)) = (n ^ n) ^ (a - 1) := Nat.pow_mul n n (a - 1)
  have h2 : (n ^ n) ^ (a - 1) ≤ ((fact n) ^ 2) ^ (a - 1) := Nat.pow_le_pow_left (fact_sq_ge_pow n) (a - 1)
  have h3 : ((fact n) ^ 2) ^ (a - 1) = ((fact n) ^ (a - 1)) ^ 2 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  have h4 : (2 ^ (orderedTreeDepth T)) ^ 2 = 2 ^ (2 * orderedTreeDepth T) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  omega

/-! ## Section 3: Theorem F6 — All Heavy Bundles Joint Capacity (Certified & Existential) -/

/-- Structural EF1 lemma on `s = n * r - 1` ones:
    there exists a light bundle index `idx < n` with value `r - 1`, and ALL other `n - 1` bundles
    have value `r`. (Light bundle may be empty when `r = 1`.) -/
private theorem f6_heavy_light_structure {n m k r : Nat}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hr : 1 ≤ r)
    {P : List (Fin m)} (hPnd : P.Nodup) (hPlen : P.length = n * r - 1)
    {out : List (List (Fin m))} (hex : ExistentialKWitnessNat (binVal P) n k out) :
    ∃ (idx : Nat) (hidx : idx < out.length),
      listNatVal (binVal P) (out[idx]'hidx) = r - 1 ∧
      ∀ (j : Nat) (hj : j < out.length), j ≠ idx → listNatVal (binVal P) (out[j]'hj) = r := by
  rcases hex with ⟨hlen, hpart, _, hwit⟩
  have hsum : sumNat (out.map (fun B => listNatVal (binVal P) B)) = n * r - 1 := by
    rw [sum_filter_partition_eq out P hpart hPnd, hPlen]
  -- Pairwise EF1 spread on binary valuations: `v(B) ≤ v(C) + 1` for all `B, C ∈ out`
  have hspread : ∀ B ∈ out, ∀ C ∈ out, listNatVal (binVal P) B ≤ listNatVal (binVal P) C + 1 := by
    intro B hB C hC
    by_cases hB0 : B.length = 0
    · have : B = [] := List.eq_nil_of_length_eq_zero hB0
      subst this; simp [listNatVal]
    · obtain ⟨W, _, _, hWlen, hWef1⟩ := hwit B hB
      have hWpos : 0 < W.length := by omega
      have hw := hWef1 (W[0]'hWpos) (List.getElem_mem hWpos) C hC
      have hvle1 : binVal P (W[0]'hWpos) ≤ 1 := by unfold binVal; split <;> omega
      omega
  -- Some bundle has value `≤ r - 1` (else sum `≥ n * r`)
  have hex_le : ∃ B0 ∈ out, listNatVal (binVal P) B0 ≤ r - 1 := by
    apply Classical.byContradiction; intro hno
    have hall : ∀ B ∈ out, r ≤ listNatVal (binVal P) B := fun B hB => by
      have : ¬(listNatVal (binVal P) B ≤ r - 1) := fun h => hno ⟨B, hB, h⟩; omega
    have hge : out.length * r ≤ sumNat (out.map (fun B => listNatVal (binVal P) B)) := by
      have h1 := sumNat_map_le_j out (fun _ => r) (fun B => listNatVal (binVal P) B) hall
      rw [sumNat_map_const] at h1; exact h1
    rw [hlen, hsum] at hge
    have hnr : 1 ≤ n * r := Nat.mul_pos (by omega) (by omega)
    omega
  obtain ⟨B0, hB0, hB0_le⟩ := hex_le
  -- Every bundle has value `≤ r` (by `hspread` against `B0`)
  have hall_le_r : ∀ B ∈ out, listNatVal (binVal P) B ≤ r := fun B hB => by
    have := hspread B hB B0 hB0; omega
  -- In fact `B0` cannot have value `≤ r - 2` (else every bundle `≤ r - 1` and sum `≤ n*(r-1) < nr - 1`)
  have hB0_eq : listNatVal (binVal P) B0 = r - 1 := by
    apply Classical.byContradiction; intro hne
    have hle2 : listNatVal (binVal P) B0 ≤ r - 2 := by omega
    have hall1 : ∀ B ∈ out, listNatVal (binVal P) B ≤ r - 1 := fun B hB => by
      have := hspread B hB B0 hB0; omega
    have hle_sum : sumNat (out.map (fun B => listNatVal (binVal P) B)) ≤ out.length * (r - 1) := by
      have h1 := sumNat_map_le_j out (fun B => listNatVal (binVal P) B) (fun _ => r - 1) hall1
      rw [sumNat_map_const] at h1; exact h1
    rw [hlen, hsum] at hle_sum
    have hnr : n * r = n * (r - 1) + n := by
      have hr1 : r = (r - 1) + 1 := by omega
      conv => lhs; rw [hr1]; rw [Nat.mul_add, Nat.mul_one]
    omega
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hB0
  refine ⟨idx, hidx, hB0_eq, fun j hj hne => ?_⟩
  have hle_j := hall_le_r (out[j]'hj) (List.getElem_mem hj)
  apply Classical.byContradiction; intro hnej
  have hlt_j : listNatVal (binVal P) (out[j]'hj) ≤ r - 1 := by omega
  -- If two distinct indices `idx ≠ j` both have value `≤ r - 1` and all others `≤ r`, sum `≤ n * r - 2`!
  have hdef_sum : ∀ (L : List (List (Fin m))), (∀ B ∈ L, listNatVal (binVal P) B ≤ r) →
      sumNat (L.map (fun B => listNatVal (binVal P) B)) + sumNat (L.map (fun B => r - listNatVal (binVal P) B)) = L.length * r := by
    intro L hL
    induction L with
    | nil => simp [sumNat]
    | cons b bs ih =>
      have hb := hL b (List.mem_cons_self ..)
      have hbs := ih (fun B hB => hL B (List.mem_cons_of_mem _ hB))
      simp only [List.map_cons, sumNat, List.length_cons, Nat.succ_mul]; omega
  have htot := hdef_sum out hall_le_r
  have hdef_idx : 1 ≤ r - listNatVal (binVal P) (out[idx]'hidx) := by omega
  have hdef_j : 1 ≤ r - listNatVal (binVal P) (out[j]'hj) := by omega
  have hmem_le_sum : ∀ (L : List Nat) (v : Nat), v ∈ L → v ≤ sumNat L := by
    intro L v hv
    induction L with
    | nil => cases hv
    | cons y ys ihy =>
      simp only [sumNat]
      cases hv with
      | head => omega
      | tail _ h => have := ihy h; omega
  -- Sum of deficits at two distinct indices `idx ≠ j` is `≥ 2`
  have htwo_idx : ∀ (L : List Nat) (a b : Nat) (ha : a < L.length) (hb : b < L.length), a ≠ b →
      L[a]'ha + L[b]'hb ≤ sumNat L := by
    intro L
    induction L with
    | nil => intro a _ ha; simp at ha
    | cons x xs ih =>
      intro a b ha hb hab
      cases a with
      | zero =>
        cases b with
        | zero => exact False.elim (hab rfl)
        | succ b' =>
          have h1 := hmem_le_sum xs (xs[b']'(by simp at hb; omega)) (List.getElem_mem (by simp at hb; omega))
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, sumNat]; omega
      | succ a' =>
        cases b with
        | zero =>
          have h1 := hmem_le_sum xs (xs[a']'(by simp at ha; omega)) (List.getElem_mem (by simp at ha; omega))
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, sumNat]; omega
        | succ b' =>
          have := ih a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega)
          simp only [List.getElem_cons_succ, sumNat]; omega
  let defL := out.map (fun B => r - listNatVal (binVal P) B)
  have hdef_len : defL.length = out.length := List.length_map ..
  have hge2 := htwo_idx defL idx j (by omega) (by omega) (Ne.symm hne)
  have hg1 : defL[idx]'(by omega) = r - listNatVal (binVal P) (out[idx]'hidx) := List.getElem_map ..
  have hg2 : defL[j]'(by omega) = r - listNatVal (binVal P) (out[j]'hj) := List.getElem_map ..
  rw [hg1, hg2] at hge2
  dsimp only [defL] at hge2
  rw [hsum, hlen] at htot
  have hnr : 2 ≤ n * r := by have := Nat.mul_le_mul hn hr; omega
  omega

private theorem length_filter_add_not {A : Type} (l : List A) (p : A → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-- Extract the concatenated trailing `r` items from every bundle except index `skipIdx`. -/
def heavyTailsAt {m : Nat} (out : List (List (Fin m))) (skipIdx r : Nat) : List (Fin m) :=
  ((List.range out.length).filter (fun j => j != skipIdx)).flatMap (fun j =>
    let B := out.getD j []
    B.drop (B.length - r))

private theorem heavyTailsAt_props {m : Nat} (out : List (List (Fin m)))
    (hpart : ∀ g : Fin m, sumNat (out.map (countIn g)) = 1)
    (hnd : ∀ B ∈ out, B.Nodup)
    (skipIdx r : Nat) (hskip : skipIdx < out.length)
    (hlen_ge : ∀ (j : Nat) (hj : j < out.length), j ≠ skipIdx → r ≤ (out[j]'hj).length) :
    (heavyTailsAt out skipIdx r).length = (out.length - 1) * r ∧
    (heavyTailsAt out skipIdx r).Nodup ∧
    (∀ g ∈ heavyTailsAt out skipIdx r, ∃ (j : Nat) (hj : j < out.length), j ≠ skipIdx ∧
      g ∈ (out[j]'hj).drop ((out[j]'hj).length - r)) ∧
    (∀ (j : Nat) (hj : j < out.length), j ≠ skipIdx →
      ∀ g ∈ (out[j]'hj).drop ((out[j]'hj).length - r), g ∈ heavyTailsAt out skipIdx r) := by
  let idxs := (List.range out.length).filter (fun j => j != skipIdx)
  have hidxs_nd : idxs.Nodup := nodup_filter _ List.nodup_range
  have hidxs_len : idxs.length = out.length - 1 := by
    have hsp := length_filter_add_not (List.range out.length) (fun j => j != skipIdx)
    have hcomp_aux : ∀ (L : List Nat), L.Nodup → (L.filter (fun j => !(j != skipIdx))).length = if skipIdx ∈ L then 1 else 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons a rest ih =>
        rw [List.nodup_cons] at hL
        simp only [List.filter_cons, List.mem_cons]
        by_cases h : a = skipIdx
        · subst h
          have h0 := ih hL.2
          simp [hL.1] at h0
          simp; exact h0
        · have hb : (!(a != skipIdx)) = false := by simp [bne, h]
          rw [hb]
          simp [Ne.symm h, ih hL.2]
    have hcomp : ((List.range out.length).filter (fun j => !(j != skipIdx))).length = 1 := by
      rw [hcomp_aux (List.range out.length) List.nodup_range]
      simp [List.mem_range.mpr hskip]
    dsimp only [idxs]
    rw [List.length_range] at hsp; omega
  have hgetD : ∀ j (hj : j < out.length), out.getD j [] = out[j]'hj := fun j hj => by
    unfold List.getD; rw [List.getElem?_eq_getElem hj]; rfl
  have hpiece_len : ∀ j ∈ idxs, ((out.getD j []).drop ((out.getD j []).length - r)).length = r := by
    intro j hj
    have hjlt := List.mem_range.mp (List.mem_filter.mp hj).1
    have hjne : j ≠ skipIdx := by simpa using (List.mem_filter.mp hj).2
    rw [hgetD j hjlt, List.length_drop]
    have := hlen_ge j hjlt hjne; omega
  have hpiece_nd : ∀ j ∈ idxs, ((out.getD j []).drop ((out.getD j []).length - r)).Nodup := by
    intro j hj
    have hjlt := List.mem_range.mp (List.mem_filter.mp hj).1
    rw [hgetD j hjlt]
    have hBnd := hnd _ (List.getElem_mem hjlt)
    have hsp := List.take_append_drop ((out[j]'hjlt).length - r) (out[j]'hjlt)
    rw [← hsp, List.nodup_append] at hBnd; exact hBnd.2.1
  have hpiece_disj : ∀ j1 ∈ idxs, ∀ j2 ∈ idxs, j1 ≠ j2 →
      ∀ g ∈ (out.getD j1 []).drop ((out.getD j1 []).length - r),
        g ∉ (out.getD j2 []).drop ((out.getD j2 []).length - r) := by
    intro j1 hj1 j2 hj2 hne g hg1 hg2
    have h1lt := List.mem_range.mp (List.mem_filter.mp hj1).1
    have h2lt := List.mem_range.mp (List.mem_filter.mp hj2).1
    rw [hgetD j1 h1lt] at hg1; rw [hgetD j2 h2lt] at hg2
    have hm1 : g ∈ out[j1]'h1lt := by
      have hsp := List.take_append_drop ((out[j1]'h1lt).length - r) (out[j1]'h1lt)
      rw [← hsp]; exact List.mem_append_right _ hg1
    have hm2 : g ∈ out[j2]'h2lt := by
      have hsp := List.take_append_drop ((out[j2]'h2lt).length - r) (out[j2]'h2lt)
      rw [← hsp]; exact List.mem_append_right _ hg2
    -- Two distinct indices in `out` both contain `g`, contradicting `sumNat (out.map (countIn g)) = 1`
    have htwo : ∀ (L : List (List (Fin m))) (a b : Nat) (ha : a < L.length) (hb : b < L.length), a ≠ b →
        countIn g (L[a]'ha) + countIn g (L[b]'hb) ≤ sumNat (L.map (countIn g)) := by
      intro L
      induction L with
      | nil => intro a _ ha; simp at ha
      | cons x xs ih =>
        intro a b ha hb hab
        cases a with
        | zero =>
          cases b with
          | zero => exact False.elim (hab rfl)
          | succ b' =>
            have hb' : b' < xs.length := by simp at hb; omega
            have hle := le_sumNat_of_mem (countIn g) (List.getElem_mem hb')
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, sumNat]; omega
        | succ a' =>
          cases b with
          | zero =>
            have ha' : a' < xs.length := by simp at ha; omega
            have hle := le_sumNat_of_mem (countIn g) (List.getElem_mem ha')
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, sumNat]; omega
          | succ b' =>
            have := ih a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega)
            simp only [List.getElem_cons_succ, List.map_cons, sumNat]; omega
    have hge := htwo out j1 j2 h1lt h2lt hne
    have c1 := mem_iff_countIn_pos.mp hm1
    have c2 := mem_iff_countIn_pos.mp hm2
    have hp := hpart g; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold heavyTailsAt
    rw [flatMap_length_const_j idxs _ r hpiece_len, hidxs_len]
  · exact nodup_flatMap idxs _ hidxs_nd hpiece_nd hpiece_disj
  · intro g hg
    obtain ⟨j, hj, hgj⟩ := List.mem_flatMap.mp hg
    have hjlt := List.mem_range.mp (List.mem_filter.mp hj).1
    have hjne : j ≠ skipIdx := by simpa using (List.mem_filter.mp hj).2
    rw [hgetD j hjlt] at hgj
    exact ⟨j, hjlt, hjne, hgj⟩
  · intro j hj hjne g hg
    apply List.mem_flatMap.mpr
    refine ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [hjne]⟩, ?_⟩
    rwa [hgetD j hj]

/-- **Key F6 Leaf Capacity Lemma (Certified Model, `1 ≤ r ≤ k`, `s = n * r - 1`, `b = (n - 1) * r`)**:
    A SINGLE leaf `out` satisfies at most `n * binom (m - b) (s - b)` binary `s`-subset instances. -/
private theorem f6_certified_leaf_capacity {n m k r : Nat}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrk : r ≤ k) (_hsm : n * r - 1 ≤ m)
    (out : List (List (Fin m))) :
    let s := n * r - 1
    let b := (n - 1) * r
    let validPs := (subsetsOfSize (allFin m) s).filter (fun P =>
      @decide (CertifiedKWitnessNat (binVal P) n k out) (Classical.propDecidable _))
    validPs.length ≤ n * binom (m - b) (s - b) := by
  intro s b validPs
  have hbs : b ≤ s := by
    dsimp only [s, b]
    have hmul : n * r = (n - 1) * r + r := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv => lhs; rw [hn1]; rw [Nat.add_mul, Nat.one_mul]
    omega
  by_cases hout_ok : out.length = n ∧ (∀ g : Fin m, sumNat (out.map (countIn g)) = 1) ∧ (∀ B ∈ out, B.Nodup)
  · rcases hout_ok with ⟨hout_len, hout_part, hout_nd⟩
    let predIdx : Nat → List (Fin m) → Bool := fun skipIdx P =>
      decide (skipIdx < out.length ∧
        (∀ (j : Nat) (hj : j < out.length), j ≠ skipIdx → r ≤ (out[j]'hj).length) ∧
        ∀ g ∈ heavyTailsAt out skipIdx r, g ∈ P)
    have hcover : ∀ P ∈ validPs, ∃ idx ∈ List.range n, predIdx idx P = true := by
      intro P hP
      obtain ⟨hPm, hdec⟩ := List.mem_filter.mp hP
      have hcert : CertifiedKWitnessNat (binVal P) n k out :=
        @of_decide_eq_true _ (Classical.propDecidable _) hdec
      have hPprops := subsetsOfSize_mem_props (nodup_allFin m) hPm
      obtain ⟨idx, hidx, hlight, hheavy⟩ :=
        f6_heavy_light_structure hn (by omega) hr1 hPprops.2.1 hPprops.1 (certified_implies_existential hcert)
      have hlen_ge : ∀ (j : Nat) (hj : j < out.length), j ≠ idx → r ≤ (out[j]'hj).length := by
        intro j hj hjne
        have hv := hheavy j hj hjne
        rw [listNatVal_binVal_eq_filter_len] at hv
        have hfl := List.length_filter_le (fun g => decide (g ∈ P)) (out[j]'hj)
        omega
      have hht_props := heavyTailsAt_props out hout_part hout_nd idx r hidx hlen_ge
      refine ⟨idx, List.mem_range.mpr (by omega), decide_eq_true ⟨hidx, hlen_ge, ?_⟩⟩
      intro g hg
      obtain ⟨j, hj, hjne, hgdrop⟩ := hht_props.2.2.1 g hg
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hgdrop
      have hlenD : ((out[j]'hj).drop ((out[j]'hj).length - r)).length = (out[j]'hj).length - ((out[j]'hj).length - r) :=
        List.length_drop ..
      have hpos_lt : (out[j]'hj).length - r + t < (out[j]'hj).length := by omega
      have hget : ((out[j]'hj).drop ((out[j]'hj).length - r))[t]'ht = (out[j]'hj)[(out[j]'hj).length - r + t]'hpos_lt :=
        List.getElem_drop ..
      rw [hget]
      have hw := hcert.2.2.2 (out[j]'hj) (List.getElem_mem hj) (out[idx]'hidx) (List.getElem_mem hidx)
        ((out[j]'hj).length - r + t) hpos_lt (by omega)
      have hvj := hheavy j hj hjne
      by_cases hmem : (out[j]'hj)[(out[j]'hj).length - r + t]'hpos_lt ∈ P
      · exact hmem
      · exfalso
        have hv0 : binVal P ((out[j]'hj)[(out[j]'hj).length - r + t]'hpos_lt) = 0 := by unfold binVal; simp [hmem]
        rw [hv0, Nat.sub_zero, hvj, hlight] at hw; omega
    have hidx_cap : ∀ idx ∈ List.range n, (validPs.filter (predIdx idx)).length ≤ binom (m - b) (s - b) := by
      intro idx hidx_r
      have hidx : idx < out.length := by have := List.mem_range.mp hidx_r; omega
      by_cases hlen_ok : ∀ (j : Nat) (hj : j < out.length), j ≠ idx → r ≤ (out[j]'hj).length
      · let W := heavyTailsAt out idx r
        have hWprops := heavyTailsAt_props out hout_part hout_nd idx r hidx hlen_ok
        have hWlen : W.length = b := by dsimp only [W, b]; rw [hWprops.1, hout_len]
        have hWnd : W.Nodup := hWprops.2.1
        let Rest := (allFin m).filter (fun x => !decide (x ∈ W))
        have hRest_len : Rest.length = m - b := by
          have hsp := length_filter_add_not (allFin m) (fun x => decide (x ∈ W))
          have hW_eq : ((allFin m).filter (fun x => decide (x ∈ W))).length = W.length := by
            have h1 := nodup_length_le_of_inj_map ((allFin m).filter (fun x => decide (x ∈ W))) W id
              (nodup_filter _ (nodup_allFin m)) (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (fun _ _ _ _ h => h)
            have h2 := nodup_length_le_of_inj_map W ((allFin m).filter (fun x => decide (x ∈ W))) id
              hWnd (fun x hx => List.mem_filter.mpr ⟨mem_allFin m x, decide_eq_true hx⟩) (fun _ _ _ _ h => h)
            omega
          dsimp only [Rest]
          rw [allFin_length, hW_eq, hWlen] at hsp; omega
        let subPs := validPs.filter (predIdx idx)
        have hnd_sub : subPs.Nodup := nodup_filter _ (nodup_filter _ (subsetsOfSize_nodup (nodup_allFin m) s))
        have hmap_mem : ∀ P ∈ subPs, P.filter (fun x => !decide (x ∈ W)) ∈ subsetsOfSize Rest (s - b) := by
          intro P hP
          have hPm : P ∈ subsetsOfSize (allFin m) s := (List.mem_filter.mp (List.mem_filter.mp hP).1).1
          have hPprops := subsetsOfSize_mem_props (nodup_allFin m) hPm
          have hWsub : ∀ g ∈ W, g ∈ P := (of_decide_eq_true (List.mem_filter.mp hP).2).2.2
          have hfilt_len : (P.filter (fun x => !decide (x ∈ W))).length = s - b := by
            have hsp := length_filter_add_not P (fun x => decide (x ∈ W))
            have hPW : (P.filter (fun x => decide (x ∈ W))).length = W.length := by
              have h1 := nodup_length_le_of_inj_map (P.filter (fun x => decide (x ∈ W))) W id
                (nodup_filter _ hPprops.2.1) (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (fun _ _ _ _ h => h)
              have h2 := nodup_length_le_of_inj_map W (P.filter (fun x => decide (x ∈ W))) id
                hWnd (fun x hx => List.mem_filter.mpr ⟨hWsub x hx, decide_eq_true hx⟩) (fun _ _ _ _ h => h)
              omega
            rw [hPW, hWlen, hPprops.1] at hsp; omega
          have hmem_raw := subsetsOfSize_filter_mem (W := W) (nodup_allFin m) hPm
          rwa [hfilt_len] at hmem_raw
        have hmap_inj : ∀ P ∈ subPs, ∀ Q ∈ subPs,
            P.filter (fun x => !decide (x ∈ W)) = Q.filter (fun x => !decide (x ∈ W)) → P = Q := by
          intro P hP Q hQ heq
          have hPm := (List.mem_filter.mp (List.mem_filter.mp hP).1).1
          have hQm := (List.mem_filter.mp (List.mem_filter.mp hQ).1).1
          have hWP : ∀ g ∈ W, g ∈ P := (of_decide_eq_true (List.mem_filter.mp hP).2).2.2
          have hWQ : ∀ g ∈ W, g ∈ Q := (of_decide_eq_true (List.mem_filter.mp hQ).2).2.2
          apply subsetsOfSize_eq_of_mem_iff (nodup_allFin m) hPm hQm
          intro x
          by_cases hxW : x ∈ W
          · exact ⟨fun _ => hWQ x hxW, fun _ => hWP x hxW⟩
          · constructor
            · intro hxP
              have h1 : x ∈ P.filter (fun y => !decide (y ∈ W)) := List.mem_filter.mpr ⟨hxP, by simp [hxW]⟩
              rw [heq] at h1; exact (List.mem_filter.mp h1).1
            · intro hxQ
              have h1 : x ∈ Q.filter (fun y => !decide (y ∈ W)) := List.mem_filter.mpr ⟨hxQ, by simp [hxW]⟩
              rw [← heq] at h1; exact (List.mem_filter.mp h1).1
        have hle := nodup_length_le_of_inj_map subPs (subsetsOfSize Rest (s - b))
          (fun P => P.filter (fun x => !decide (x ∈ W))) hnd_sub hmap_mem hmap_inj
        rwa [subsetsOfSize_length, hRest_len] at hle
      · have hemp : validPs.filter (predIdx idx) = [] := by
          apply List.eq_nil_of_length_eq_zero
          cases h : validPs.filter (predIdx idx) with
          | nil => rfl
          | cons P _ =>
            have hmem : P ∈ validPs.filter (predIdx idx) := by rw [h]; exact List.mem_cons_self ..
            exact False.elim (hlen_ok (of_decide_eq_true (List.mem_filter.mp hmem).2).2.1)
        rw [hemp]; exact Nat.zero_le _
    have hsum_le : sumNat ((List.range n).map (fun idx => (validPs.filter (predIdx idx)).length)) ≤
        (List.range n).length * binom (m - b) (s - b) := by
      have h1 := sumNat_map_le_j (List.range n) _ (fun _ => binom (m - b) (s - b)) hidx_cap
      rw [sumNat_map_const] at h1; exact h1
    have htot := Nat.le_trans (filter_union_bound (List.range n) validPs predIdx hcover) hsum_le
    rwa [List.length_range] at htot
  · have hemp : validPs = [] := by
      apply List.eq_nil_of_length_eq_zero
      cases h : validPs with
      | nil => rfl
      | cons P _ =>
        have hmem : P ∈ validPs := by rw [h]; exact List.mem_cons_self ..
        have hc : CertifiedKWitnessNat (binVal P) n k out :=
          @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hmem).2
        exact False.elim (hout_ok ⟨hc.1, hc.2.1, hc.2.2.1⟩)
    rw [hemp]; exact Nat.zero_le _

/-- **Theorem F6 (Certified Model, Binomial Form)**:
    For `n ≥ 2`, `1 ≤ r ≤ k`, `s = n * r - 1 ≤ m`, and `b = (n - 1) * r`,
      `binom m b ≤ n * binom s b * 2 ^ (orderedTreeDepth T)`. -/
theorem f6_certified_binomial_bound (n m k r : Nat)
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrk : r ≤ k) (hsm : n * r - 1 ≤ m)
    (T : OrderedAllocTree n m)
    (hT : ∀ P ∈ subsetsOfSize (allFin m) (n * r - 1),
      CertifiedKWitnessNat (binVal P) n k (evalOrderedTree (binVal P) T)) :
    binom m ((n - 1) * r) ≤ n * binom (n * r - 1) ((n - 1) * r) * 2 ^ (orderedTreeDepth T) := by
  let s := n * r - 1
  let b := (n - 1) * r
  have hbs : b ≤ s := by
    dsimp only [s, b]
    have hmul : n * r = (n - 1) * r + r := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv => lhs; rw [hn1]; rw [Nat.add_mul, Nat.one_mul]
    omega
  let allPs := subsetsOfSize (allFin m) s
  let predL : List (List (Fin m)) → List (Fin m) → Bool := fun out P =>
    @decide (CertifiedKWitnessNat (binVal P) n k out) (Classical.propDecidable _)
  have hcover_leaves : ∀ P ∈ allPs, ∃ out ∈ orderedTreeLeaves T, predL out P = true := fun P hP =>
    ⟨evalOrderedTree (binVal P) T, evalOrderedTree_mem_leaves (binVal P) T,
     @decide_eq_true _ (Classical.propDecidable _) (hT P hP)⟩
  have hsum_le : sumNat ((orderedTreeLeaves T).map (fun out => (allPs.filter (predL out)).length)) ≤
      (orderedTreeLeaves T).length * (n * binom (m - b) (s - b)) := by
    have h1 := sumNat_map_le_j (orderedTreeLeaves T) _ (fun _ => n * binom (m - b) (s - b))
      (fun out _ => f6_certified_leaf_capacity hn hr1 hrk hsm out)
    rw [sumNat_map_const] at h1; exact h1
  have hmain : binom m s ≤ (orderedTreeLeaves T).length * (n * binom (m - b) (s - b)) := by
    have h1 := Nat.le_trans (filter_union_bound (orderedTreeLeaves T) allPs predL hcover_leaves) hsum_le
    dsimp only [allPs] at h1
    rwa [subsetsOfSize_length, allFin_length] at h1
  have hpow := Nat.le_trans hmain (Nat.mul_le_mul_right _ (orderedTreeLeaves_length_le_pow T))
  have hmul := Nat.mul_le_mul_right (binom s b) hpow
  rw [binom_absorption hbs hsm] at hmul
  have hrearr : (2 ^ (orderedTreeDepth T) * (n * binom (m - b) (s - b))) * binom s b =
      (n * binom s b * 2 ^ (orderedTreeDepth T)) * binom (m - b) (s - b) := by
    calc (2 ^ orderedTreeDepth T * (n * binom (m - b) (s - b))) * binom s b
      _ = (n * 2 ^ orderedTreeDepth T) * (binom (m - b) (s - b) * binom s b) := by
            rw [Nat.mul_left_comm (2 ^ orderedTreeDepth T) n, Nat.mul_assoc n,
                Nat.mul_assoc (2 ^ orderedTreeDepth T), ← Nat.mul_assoc n]
      _ = (n * 2 ^ orderedTreeDepth T) * (binom s b * binom (m - b) (s - b)) := by
            rw [Nat.mul_comm (binom (m - b) (s - b)) (binom s b)]
      _ = (n * 2 ^ orderedTreeDepth T * binom s b) * binom (m - b) (s - b) := (Nat.mul_assoc ..).symm
      _ = (n * binom s b * 2 ^ orderedTreeDepth T) * binom (m - b) (s - b) := by
            rw [Nat.mul_right_comm n (2 ^ orderedTreeDepth T) (binom s b)]
  rw [hrearr] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (binom_pos (by omega))

/-- **Theorem F6 (Certified Model, Power Form)**:
    `m ^ ((n - 1) * r) ≤ n * (n * r - 1) ^ ((n - 1) * r) * 2 ^ (orderedTreeDepth T)`. -/
theorem f6_certified_power_bound (n m k r : Nat)
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrk : r ≤ k) (hsm : n * r - 1 ≤ m)
    (T : OrderedAllocTree n m)
    (hT : ∀ P ∈ subsetsOfSize (allFin m) (n * r - 1),
      CertifiedKWitnessNat (binVal P) n k (evalOrderedTree (binVal P) T)) :
    m ^ ((n - 1) * r) ≤ n * (n * r - 1) ^ ((n - 1) * r) * 2 ^ (orderedTreeDepth T) := by
  let s := n * r - 1
  let b := (n - 1) * r
  have hbs : b ≤ s := by
    dsimp only [s, b]
    have hmul : n * r = (n - 1) * r + r := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv => lhs; rw [hn1]; rw [Nat.add_mul, Nat.one_mul]
    omega
  have hf6 := f6_certified_binomial_bound n m k r hn hr1 hrk hsm T hT
  have h1 := pow_mul_binom_le hbs hsm
  have h2 := Nat.mul_le_mul_left (s ^ b) hf6
  have h3 := Nat.le_trans h1 h2
  have hrearr : s ^ b * (n * binom s b * 2 ^ (orderedTreeDepth T)) =
      (n * s ^ b * 2 ^ (orderedTreeDepth T)) * binom s b := by
    calc s ^ b * (n * binom s b * 2 ^ orderedTreeDepth T)
      _ = (s ^ b * (n * binom s b)) * 2 ^ orderedTreeDepth T := (Nat.mul_assoc ..).symm
      _ = (n * s ^ b * binom s b) * 2 ^ orderedTreeDepth T := by
            rw [Nat.mul_left_comm (s ^ b) n (binom s b), ← Nat.mul_assoc n (s ^ b)]
      _ = (n * s ^ b * 2 ^ orderedTreeDepth T) * binom s b :=
            Nat.mul_right_comm (n * s ^ b) (binom s b) (2 ^ orderedTreeDepth T)
  rw [hrearr] at h3
  exact Nat.le_of_mul_le_mul_right h3 (binom_pos hbs)

/-- **F6 Existential-to-Certified Bridge (`1 ≤ r < k`, `s = n * r - 1`)**:
    Every existential `k`-witness EF1 allocation on `s = n * r - 1` ones automatically satisfies
    certified positional `k`-witness EF1 in ANY within-bundle order (every heavy bundle has exact
    size `r` with all positive items). -/
theorem f6_binary_existential_to_certified {n m k r : Nat}
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hrk : r < k)
    {P : List (Fin m)} (hp : P ∈ subsetsOfSize (allFin m) (n * r - 1))
    {out : List (List (Fin m))} (hok : ExistentialKWitnessNat (binVal P) n k out) :
    CertifiedKWitnessNat (binVal P) n k out := by
  obtain ⟨hl, hpart, hnd, hw⟩ := hok
  obtain ⟨hsize, hpn, _⟩ := subsetsOfSize_mem_props (nodup_allFin m) hp
  obtain ⟨idx, hidx, hlight, hheavy⟩ :=
    f6_heavy_light_structure hn (by omega) hr hpn hsize ⟨hl, hpart, hnd, hw⟩
  refine ⟨hl, hpart, hnd, ?_⟩
  intro B hB C hC j hj _
  by_cases h : listNatVal (binVal P) B ≤ listNatVal (binVal P) C
  · omega
  obtain ⟨W, wnd, sub, len, witness⟩ := hw B hB
  have pos : ∀ x ∈ W, x ∈ P := by
    intro x hx
    have hxw := witness x hx C hC
    apply Classical.byContradiction; intro hxp
    simp [binVal, hxp] at hxw
    exact h (by simpa [binVal] using hxw)
  have cap : W.length ≤ listNatVal (binVal P) B := by
    rw [listNatVal_binVal_eq_filter_len]
    exact nodup_length_le_of_inj_map W _ id wnd
      (fun x hx => List.mem_filter.mpr ⟨sub x hx, decide_eq_true (pos x hx)⟩)
      (fun _ _ _ _ he => he)
  -- `v(B) ≤ r` since every bundle has value `r - 1` or `r`
  have hvB_le : listNatVal (binVal P) B ≤ r := by
    obtain ⟨jb, hjb, rfl⟩ := List.getElem_of_mem hB
    by_cases hjeq : jb = idx
    · subst hjeq; omega
    · have := hheavy jb hjb hjeq; omega
  have mem : B[j] ∈ W := by
    apply Classical.byContradiction; intro hnmem
    have hd : (B[j] :: W).Nodup := List.nodup_cons.mpr ⟨hnmem, wnd⟩
    have hlt := nodup_length_le_of_inj_map (B[j] :: W) B id hd (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.getElem_mem hj
      · exact sub x hx) (fun _ _ _ _ he => he)
    rw [List.length_cons] at hlt
    omega
  exact witness _ mem C hC

/-- **Theorem F6 (Existential / Uncertified Model, Binomial Form, `1 ≤ r < k`)**. -/
theorem f6_existential_binomial_bound (n m k r : Nat)
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hrk : r < k) (hsm : n * r - 1 ≤ m)
    (T : OrderedAllocTree n m)
    (hT : ∀ P ∈ subsetsOfSize (allFin m) (n * r - 1),
      ExistentialKWitnessNat (binVal P) n k (evalOrderedTree (binVal P) T)) :
    binom m ((n - 1) * r) ≤ n * binom (n * r - 1) ((n - 1) * r) * 2 ^ (orderedTreeDepth T) :=
  f6_certified_binomial_bound n m k r hn hr (Nat.le_of_lt hrk) hsm T
    (fun P hp => f6_binary_existential_to_certified hn hr hrk hp (hT P hp))

/-- **Theorem F6 (Existential / Uncertified Model, Power Form, `1 ≤ r < k`)**. -/
theorem f6_existential_power_bound (n m k r : Nat)
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hrk : r < k) (hsm : n * r - 1 ≤ m)
    (T : OrderedAllocTree n m)
    (hT : ∀ P ∈ subsetsOfSize (allFin m) (n * r - 1),
      ExistentialKWitnessNat (binVal P) n k (evalOrderedTree (binVal P) T)) :
    m ^ ((n - 1) * r) ≤ n * (n * r - 1) ^ ((n - 1) * r) * 2 ^ (orderedTreeDepth T) :=
  f6_certified_power_bound n m k r hn hr (Nat.le_of_lt hrk) hsm T
    (fun P hp => f6_binary_existential_to_certified hn hr hrk hp (hT P hp))

/-! ## Section 4: Unified Joint `(n, m, k)` Explicit Theorem (`d ≥ (1/12) t log₂(nm/t)`) -/

private theorem pow_le_of_pow_le_pow {a b e : Nat} (he : 1 ≤ e) (h : a ^ e ≤ b ^ e) : a ≤ b := by
  apply Classical.byContradiction; intro hgt
  have hlt : b < a := by omega
  have hp : b ^ e < a ^ e := Nat.pow_lt_pow_left hlt (by omega)
  omega

/-- **Unified Joint Lower Bound (F5 + F6, Explicit Global Constant `1/12`)**:
    For ALL `n ≥ 2`, `m ≥ 2 * n`, `3 ≤ k ≤ m`, and ANY deterministic comparison decision tree `T`
    computing existential (or certified) `k`-witness EF1, letting `t := min (n * k) m`,
      `(n * m) ^ t ≤ t ^ t * 2 ^ (12 * orderedTreeDepth T)`,
    equivalently `d ≥ (1 / 12) * t * log₂(n * m / t)` with zero hidden constants! -/
theorem f5_f6_joint_explicit_bound (n m k : Nat)
    (hn : 2 ≤ n) (hmn : 2 * n ≤ m) (hk3 : 3 ≤ k) (_hkm : k ≤ m)
    (T : OrderedAllocTree n m)
    (hT : ∀ v : Fin m → Nat, ExistentialKWitnessNat v n k (evalOrderedTree v T)) :
    let t := min (n * k) m
    (n * m) ^ t ≤ t ^ t * 2 ^ (12 * orderedTreeDepth T) := by
  intro t
  let d := orderedTreeDepth T
  -- Step 1: F5 gives `n ^ t ≤ 2 ^ (6 * d)` for ALL `n ≥ 2, m ≥ 2n, k ≥ 3`
  let a := min (k - 1) (m / n)
  have hq2 : 2 ≤ m / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have ha2 : 2 ≤ a := by dsimp only [a]; omega
  have hak : a < k := by dsimp only [a]; omega
  have hnam : n * a ≤ m := by
    have h1 : n * a ≤ n * (m / n) := Nat.mul_le_mul_left n (Nat.min_le_right ..)
    have h2 : n * (m / n) ≤ m := Nat.mul_div_le m n
    omega
  have ht_le_3na : t ≤ 3 * (n * (a - 1)) := by
    by_cases hmin : k - 1 ≤ m / n
    · have ha_eq : a = k - 1 := Nat.min_eq_left hmin
      have ht_le : t ≤ n * k := Nat.min_le_left ..
      have h3k : k ≤ 3 * (k - 2) := by omega
      have hmul : n * k ≤ n * (3 * (k - 2)) := Nat.mul_le_mul_left n h3k
      rw [ha_eq]; have : k - 1 - 1 = k - 2 := by omega
      rw [this]; rw [Nat.mul_left_comm] at hmul; omega
    · have ha_eq : a = m / n := Nat.min_eq_right (by omega)
      have ht_le : t ≤ m := Nat.min_le_right ..
      have hdiv_lt : m < n * (m / n + 1) := by
        have := Nat.div_add_mod m n
        have := Nat.mod_lt m (by omega : 0 < n)
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h3q : m / n + 1 ≤ 3 * (m / n - 1) := by omega
      have hmul : n * (m / n + 1) ≤ n * (3 * (m / n - 1)) := Nat.mul_le_mul_left n h3q
      rw [ha_eq]; rw [Nat.mul_left_comm] at hmul; omega
  have hf5_pow : n ^ (n * (a - 1)) ≤ 2 ^ (2 * d) := f5_explicit_pow_bound n m k a hn (by omega) hak hnam T hT
  have hf5_cube : n ^ (3 * (n * (a - 1))) ≤ 2 ^ (6 * d) := by
    have h1 := Nat.pow_le_pow_left hf5_pow 3
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (n * (a - 1)) 3] at h1
    have h6 : 2 * d * 3 = 6 * d := by omega
    rwa [h6] at h1
  have hn_pow_t : n ^ t ≤ 2 ^ (6 * d) :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < n) ht_le_3na) hf5_cube
  -- Step 2: Split on `n * k > m` (F5 alone suffices) vs `n * k ≤ m` (combine F5 + F6)
  by_cases hnk : m < n * k
  · have ht_eq : t = m := Nat.min_eq_right (by omega)
    rw [ht_eq] at hn_pow_t ⊢
    rw [Nat.mul_pow, Nat.mul_comm (n ^ m) (m ^ m)]
    exact Nat.mul_le_mul_left (m ^ m) (Nat.le_trans hn_pow_t (powTwoMonotone (by omega)))
  · have ht_eq : t = n * k := Nat.min_eq_left (by omega)
    have ht_le_m : t ≤ m := by omega
    have ht_ge6 : 6 ≤ t := by
      have : 2 * 3 ≤ n * k := Nat.mul_le_mul hn hk3; omega
    -- From `n^6 ≤ n^t ≤ (2^d)^6` deduce `n ≤ 2^d`
    have hn_le_2d : n ≤ 2 ^ d := by
      have h6 : n ^ 6 ≤ (2 ^ d) ^ 6 := by
        rw [← Nat.pow_mul, Nat.mul_comm d 6]
        exact Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < n) ht_ge6) hn_pow_t
      exact pow_le_of_pow_le_pow (by omega) h6
    -- Apply F6 with `r = k - 1 < k`
    let r := k - 1
    let b := (n - 1) * r
    let s := n * r - 1
    have hsm : s ≤ m := by
      have : n * r ≤ n * k := Nat.mul_le_mul_left n (by omega)
      omega
    have hst : s ≤ t := by
      have : n * r ≤ n * k := Nat.mul_le_mul_left n (by omega)
      omega
    have hf6 := f6_existential_power_bound n m k r hn (by omega) (by omega) hsm T (fun P _ => hT (binVal P))
    have hf6_t : m ^ b ≤ t ^ b * 2 ^ (2 * d) := by
      have h1 : n * s ^ b * 2 ^ d ≤ (2 ^ d) * t ^ b * 2 ^ d :=
        Nat.mul_le_mul_right (2 ^ d) (Nat.mul_le_mul hn_le_2d (Nat.pow_le_pow_left hst b))
      have h2 : (2 ^ d) * t ^ b * 2 ^ d = t ^ b * 2 ^ (2 * d) := by
        calc 2 ^ d * t ^ b * 2 ^ d
          _ = t ^ b * (2 ^ d * 2 ^ d) := by rw [Nat.mul_comm (2 ^ d) (t ^ b), Nat.mul_assoc]
          _ = t ^ b * 2 ^ (d + d) := by rw [Nat.pow_add]
          _ = t ^ b * 2 ^ (2 * d) := by congr 2; omega
      exact Nat.le_trans hf6 (h2 ▸ h1)
    -- `t ≤ 3 * b` since `n ≥ 2` and `k ≥ 3`
    have ht_le_3b : t ≤ 3 * b := by
      dsimp only [b, r]
      have h1 : n ≤ 2 * (n - 1) := by omega
      have h2 : 2 * k ≤ 3 * (k - 1) := by omega
      have h3 := Nat.mul_le_mul h1 h2
      have hre1 : n * (2 * k) = 2 * (n * k) := by rw [Nat.mul_left_comm]
      have hre2 : 2 * (n - 1) * (3 * (k - 1)) = 2 * (3 * ((n - 1) * (k - 1))) := by
        calc 2 * (n - 1) * (3 * (k - 1))
          _ = (2 * 3) * ((n - 1) * (k - 1)) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (n - 1) 3, ← Nat.mul_assoc]
          _ = 2 * (3 * ((n - 1) * (k - 1))) := by rw [Nat.mul_assoc]
      omega
    have hf6_cube : m ^ (3 * b) ≤ t ^ (3 * b) * 2 ^ (6 * d) := by
      have h1 := Nat.pow_le_pow_left hf6_t 3
      rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
          Nat.mul_comm b 3] at h1
      have h6 : 2 * d * 3 = 6 * d := by omega
      rwa [h6] at h1
    -- Since `t ≤ m` and `t ≤ 3 * b`, `m ^ t * t ^ (3 * b - t) ≤ m ^ (3 * b)`
    have hm_pow_t : m ^ t ≤ t ^ t * 2 ^ (6 * d) := by
      let e := 3 * b - t
      have hsplit : 3 * b = t + e := by dsimp only [e]; omega
      have hleft : m ^ t * t ^ e ≤ m ^ (3 * b) := by
        rw [hsplit, Nat.pow_add]
        exact Nat.mul_le_mul_left (m ^ t) (Nat.pow_le_pow_left ht_le_m e)
      have hright : t ^ (3 * b) * 2 ^ (6 * d) = (t ^ t * 2 ^ (6 * d)) * t ^ e := by
        rw [hsplit, Nat.pow_add, Nat.mul_right_comm]
      have hcomb := Nat.le_trans hleft hf6_cube
      rw [hright] at hcomb
      have ht_pos : 0 < t := by
        have : 2 * 3 ≤ n * k := Nat.mul_le_mul hn hk3; omega
      exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos ht_pos)
    -- Multiply F5 (`n ^ t ≤ 2 ^ (6 * d)`) and F6 (`m ^ t ≤ t ^ t * 2 ^ (6 * d)`)
    have hmul := Nat.mul_le_mul hn_pow_t hm_pow_t
    rw [← Nat.mul_pow] at hmul
    have hrearr : 2 ^ (6 * d) * (t ^ t * 2 ^ (6 * d)) = t ^ t * 2 ^ (12 * d) := by
      calc 2 ^ (6 * d) * (t ^ t * 2 ^ (6 * d))
        _ = t ^ t * (2 ^ (6 * d) * 2 ^ (6 * d)) := by rw [Nat.mul_left_comm]
        _ = t ^ t * 2 ^ (6 * d + 6 * d) := by rw [Nat.pow_add]
        _ = t ^ t * 2 ^ (12 * d) := by congr 2; omega
    rwa [hrearr] at hmul

/-! ## Section 5: Tightened Existential F6 (No Factor `n`) & Global Constant `1/9` -/

private theorem sum_lengths_eq_m_j {m : Nat} {out : List (List (Fin m))}
    (hpart : ∀ g : Fin m, sumNat (out.map (countIn g)) = 1) :
    sumNat (out.map List.length) = m := by
  have hflat : ∀ (L : List (List (Fin m))), sumNat (L.map List.length) = L.flatten.length := by
    intro L; induction L with
    | nil => rfl
    | cons B r ih => simp [sumNat, ih]
  have hcnt_f : ∀ (g : Fin m) (L : List (List (Fin m))), countIn g L.flatten = sumNat (L.map (countIn g)) := by
    intro g L; induction L with
    | nil => rfl
    | cons B r ih => simp [countIn_append, sumNat, ih]
  rw [hflat]
  have hcnt : ∀ g : Fin m, countIn g out.flatten = 1 := fun g => by rw [hcnt_f, hpart g]
  have hnd : out.flatten.Nodup := nodup_of_countIn_le_one (fun g => by rw [hcnt g]; exact Nat.le_refl 1)
  have h1 := nodup_length_le_of_inj_map out.flatten (allFin m) id hnd (fun g _ => mem_allFin m g) (fun _ _ _ _ h => h)
  have h2 := nodup_length_le_of_inj_map (allFin m) out.flatten id (nodup_allFin m)
    (fun g _ => mem_iff_countIn_pos.mpr (by dsimp only [id]; rw [hcnt g]; omega)) (fun _ _ _ _ h => h)
  rw [allFin_length] at h1 h2; omega

/-- **Tightened F6 Leaf Capacity (Existential Model, `1 ≤ r < k`, `n * r < m`)**:
    When `m > n * r`, every heavy bundle has exact length `r` while the unique light bundle
    has length `m - (n - 1) * r > r`, so the light-bundle index is uniquely determined by
    the leaf `out` alone (removing the factor of `n`). -/
private theorem f6_existential_no_n_factor_leaf_capacity {n m k r : Nat}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrk : r < k) (hnrm : n * r < m)
    (out : List (List (Fin m))) :
    let s := n * r - 1
    let b := (n - 1) * r
    let validPs := (subsetsOfSize (allFin m) s).filter (fun P =>
      @decide (ExistentialKWitnessNat (binVal P) n k out) (Classical.propDecidable _))
    validPs.length ≤ binom (m - b) (s - b) := by
  intro s b validPs
  have hmul_nr : n * r = (n - 1) * r + r := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv => lhs; rw [hn1]; rw [Nat.add_mul, Nat.one_mul]
  have hbs : b ≤ s := by dsimp only [s, b]; omega
  cases hV : validPs with
  | nil => simp
  | cons P0 _ =>
    have hP0_mem : P0 ∈ validPs := by rw [hV]; exact List.mem_cons_self ..
    have hP0_ex : ExistentialKWitnessNat (binVal P0) n k out :=
      @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hP0_mem).2
    have hout_len : out.length = n := hP0_ex.1
    have hout_part : ∀ g : Fin m, sumNat (out.map (countIn g)) = 1 := hP0_ex.2.1
    have hout_nd : ∀ B ∈ out, B.Nodup := hP0_ex.2.2.1
    -- Helper: for ANY `P ∈ validPs`, every heavy bundle `j ≠ idx` has exact length `r` and `⊆ P`,
    -- while `idx` has length `> r`.
    have hstruct : ∀ P ∈ validPs, ∃ (idx : Nat) (hidx : idx < out.length),
        r < (out[idx]'hidx).length ∧
        (∀ (j : Nat) (hj : j < out.length), j ≠ idx →
          (out[j]'hj).length = r ∧ ∀ g ∈ out[j]'hj, g ∈ P) := by
      intro P hP
      have hPm := (List.mem_filter.mp hP).1
      have hPex : ExistentialKWitnessNat (binVal P) n k out :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hP).2
      have hPprops := subsetsOfSize_mem_props (nodup_allFin m) hPm
      obtain ⟨idx, hidx, hlight, hheavy⟩ :=
        f6_heavy_light_structure hn (by omega) hr1 hPprops.2.1 hPprops.1 hPex
      have hheavy_exact : ∀ (j : Nat) (hj : j < out.length), j ≠ idx →
          (out[j]'hj).length = r ∧ ∀ g ∈ out[j]'hj, g ∈ P := by
        intro j hj hjne
        have hvj := hheavy j hj hjne
        obtain ⟨W, hWnd, hWsub, hWlen, hWef1⟩ := hPex.2.2.2 (out[j]'hj) (List.getElem_mem hj)
        have hWpos : ∀ x ∈ W, x ∈ P := by
          intro x hx
          have hxw := hWef1 x hx (out[idx]'hidx) (List.getElem_mem hidx)
          apply Classical.byContradiction; intro hxp
          have hv0 : binVal P x = 0 := by unfold binVal; simp [hxp]
          rw [hv0, Nat.sub_zero, hvj, hlight] at hxw; omega
        have hWle_r : W.length ≤ r := by
          have h1 : W.length ≤ ((out[j]'hj).filter (fun g => decide (g ∈ P))).length :=
            nodup_length_le_of_inj_map W _ id hWnd
              (fun x hx => List.mem_filter.mpr ⟨hWsub x hx, decide_eq_true (hWpos x hx)⟩)
              (fun _ _ _ _ h => h)
          rw [listNatVal_binVal_eq_filter_len] at hvj; omega
        have hlen_ge_r : r ≤ (out[j]'hj).length := by
          rw [listNatVal_binVal_eq_filter_len] at hvj
          have hfl := List.length_filter_le (fun g => decide (g ∈ P)) (out[j]'hj)
          omega
        have hlen_eq : (out[j]'hj).length = r := by omega
        refine ⟨hlen_eq, fun g hg => ?_⟩
        -- Since `|out[j]| = r = |(out[j]).filter (· ∈ P)|`, every `g ∈ out[j]` is in `P`!
        apply Classical.byContradiction; intro hgp
        have hfl_lt : ((out[j]'hj).filter (fun x => decide (x ∈ P))).length < (out[j]'hj).length := by
          have hsp := length_filter_add_not (out[j]'hj) (fun x => decide (x ∈ P))
          have hnot_mem : g ∈ (out[j]'hj).filter (fun x => !decide (x ∈ P)) :=
            List.mem_filter.mpr ⟨hg, by simp [hgp]⟩
          cases hf : (out[j]'hj).filter (fun x => !decide (x ∈ P)) with
          | nil => rw [hf] at hnot_mem; cases hnot_mem
          | cons _ _ => rw [hf] at hsp; simp at hsp; omega
        rw [listNatVal_binVal_eq_filter_len] at hvj; omega
      -- Deduce `(out[idx]).length > r` from total length `m > n * r`
      have htot := sum_lengths_eq_m_j hout_part
      have hsum_idx : sumNat (out.map List.length) =
          (out[idx]'hidx).length + sumNat (((List.range out.length).filter (fun j => j != idx)).map
            (fun j => (out.getD j []).length)) := by
        have hrange_sum : ∀ (L : List (List (Fin m))) (i : Nat) (hi : i < L.length),
            sumNat (L.map List.length) = (L[i]'hi).length +
              sumNat (((List.range L.length).filter (fun j => j != i)).map (fun j => (L.getD j []).length)) := by
          intro L
          have h1 : ∀ (k : Nat) (hk : k ≤ L.length),
              sumNat ((L.take k).map List.length) =
                sumNat ((List.range k).map (fun j => (L.getD j []).length)) := by
            intro k; induction k with
            | zero => intro _; simp [sumNat]
            | succ k ih =>
              intro hk
              rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton,
                  sumNat_append, sumNat_cons, sumNat_nil, List.range_succ, List.map_append,
                  List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil, ih (by omega)]
              have hgetD : L.getD k [] = L[k]'(by omega) := by
                simp only [List.getD, List.getElem?_eq_getElem (by omega : k < L.length), Option.getD_some]
              rw [hgetD]
          intro i hi
          have hfull := h1 L.length (Nat.le_refl _)
          rw [List.take_of_length_le (Nat.le_refl _)] at hfull
          rw [hfull]
          have hsp := sumNat_map_eraseOne (fun j => (L.getD j []).length) (List.mem_range.mpr hi)
          have hgetD : L.getD i [] = L[i]'hi := by
            simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
          have hfilt_eq : (List.range L.length).filter (fun j => j != i) = eraseOne i (List.range L.length) := by
            have hgen : ∀ (U : List Nat), U.Nodup → U.filter (fun j => j != i) = eraseOne i U := by
              intro U hU
              induction U with
              | nil => rfl
              | cons a rest ihu =>
                rw [List.nodup_cons] at hU
                unfold eraseOne; simp only [List.filter_cons]
                by_cases hai : a = i
                · subst hai; simp only [bne_self_eq_false, ↓reduceIte]
                  have hnot : ∀ x ∈ rest, (x != a) = true := fun x hx =>
                    bne_iff_ne.mpr (fun he => hU.1 (he ▸ hx))
                  have hflt : ∀ (R : List Nat), (∀ x ∈ R, (x != a) = true) → R.filter (fun j => j != a) = R := by
                    intro R hR; induction R with
                    | nil => rfl
                    | cons z zr ihr => simp [hR z (List.mem_cons_self ..), ihr (fun x hx => hR x (List.mem_cons_of_mem _ hx))]
                  exact hflt rest hnot
                · simp only [hai, ↓reduceIte, bne_iff_ne.mpr hai, ihu hU.2]
            exact hgen (List.range L.length) List.nodup_range
          rw [hfilt_eq, ← hsp, hgetD]; omega
        exact hrange_sum out idx hidx
      have hrest_r : sumNat (((List.range out.length).filter (fun j => j != idx)).map
          (fun j => (out.getD j []).length)) = (n - 1) * r := by
        have hcongr : ∀ j ∈ (List.range out.length).filter (fun x => x != idx),
            (out.getD j []).length = r := by
          intro j hj
          have hjlt := List.mem_range.mp (List.mem_filter.mp hj).1
          have hjne : j ≠ idx := by simpa using (List.mem_filter.mp hj).2
          have hgetD : out.getD j [] = out[j]'hjlt := by
            simp only [List.getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
          rw [hgetD]; exact (hheavy_exact j hjlt hjne).1
        rw [sumNat_map_congr hcongr, sumNat_map_const]
        have hlen_f : ((List.range out.length).filter (fun x => x != idx)).length = n - 1 := by
          have hsp := length_filter_add_not (List.range out.length) (fun x => x != idx)
          have h1 : ((List.range out.length).filter (fun x => !(x != idx))).length = 1 := by
            have hle1 := nodup_length_le_of_inj_map
              ((List.range out.length).filter (fun x => !(x != idx))) [idx] id
              (nodup_filter _ List.nodup_range)
              (fun x hx => by
                have := (List.mem_filter.mp hx).2; simp at this; subst this; exact List.mem_cons_self ..)
              (fun _ _ _ _ h => h)
            have hle2 := nodup_length_le_of_inj_map
              [idx] ((List.range out.length).filter (fun x => !(x != idx))) id
              (by simp)
              (fun x hx => by
                simp at hx; subst hx
                exact List.mem_filter.mpr ⟨List.mem_range.mpr hidx, by simp⟩)
              (fun _ _ _ _ h => h)
            simp at hle1 hle2; omega
          rw [List.length_range] at hsp; omega
        rw [hlen_f]
      exact ⟨idx, hidx, by omega, hheavy_exact⟩
    -- Extract the UNIQUE light index `idx0` from `P0`
    obtain ⟨idx0, hidx0, hgt0, hheavy0⟩ := hstruct P0 hP0_mem
    have hlen_ok0 : ∀ (j : Nat) (hj : j < out.length), j ≠ idx0 → r ≤ (out[j]'hj).length :=
      fun j hj hjne => Nat.le_of_eq (hheavy0 j hj hjne).1.symm
    let W := heavyTailsAt out idx0 r
    have hWprops := heavyTailsAt_props out hout_part hout_nd idx0 r hidx0 hlen_ok0
    have hWlen : W.length = b := by dsimp only [W, b]; rw [hWprops.1, hout_len]
    have hWnd : W.Nodup := hWprops.2.1
    -- Every `P ∈ validPs` has the SAME `idx = idx0`, hence contains ALL of `W`!
    have hall_sub : ∀ P ∈ validPs, ∀ g ∈ W, g ∈ P := by
      intro P hP g hgW
      obtain ⟨idx, hidx, hgt, hheavy⟩ := hstruct P hP
      have hidx_eq : idx = idx0 := by
        apply Classical.byContradiction; intro hne
        have hlen_r := (hheavy0 idx hidx hne).1
        omega
      subst hidx_eq
      obtain ⟨j, hj, hjne, hgdrop⟩ := hWprops.2.2.1 g hgW
      have hgB : g ∈ out[j]'hj := by
        have hsp := List.take_append_drop ((out[j]'hj).length - r) (out[j]'hj)
        rw [← hsp]; exact List.mem_append_right _ hgdrop
      exact (hheavy j hj hjne).2 g hgB
    -- Injection `P ↦ P.filter (!decide (· ∈ W))` into `subsetsOfSize Rest (s - b)`
    let Rest := (allFin m).filter (fun x => !decide (x ∈ W))
    have hRest_len : Rest.length = m - b := by
      have hsp := length_filter_add_not (allFin m) (fun x => decide (x ∈ W))
      have hW_eq : ((allFin m).filter (fun x => decide (x ∈ W))).length = W.length := by
        have h1 := nodup_length_le_of_inj_map ((allFin m).filter (fun x => decide (x ∈ W))) W id
          (nodup_filter _ (nodup_allFin m)) (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (fun _ _ _ _ h => h)
        have h2 := nodup_length_le_of_inj_map W ((allFin m).filter (fun x => decide (x ∈ W))) id
          hWnd (fun x hx => List.mem_filter.mpr ⟨mem_allFin m x, decide_eq_true hx⟩) (fun _ _ _ _ h => h)
        omega
      dsimp only [Rest]; rw [allFin_length, hW_eq, hWlen] at hsp; omega
    have hnd_valid : validPs.Nodup := nodup_filter _ (subsetsOfSize_nodup (nodup_allFin m) s)
    have hmap_mem : ∀ P ∈ validPs, P.filter (fun x => !decide (x ∈ W)) ∈ subsetsOfSize Rest (s - b) := by
      intro P hP
      have hPm := (List.mem_filter.mp hP).1
      have hPprops := subsetsOfSize_mem_props (nodup_allFin m) hPm
      have hWsub := hall_sub P hP
      have hfilt_len : (P.filter (fun x => !decide (x ∈ W))).length = s - b := by
        have hsp := length_filter_add_not P (fun x => decide (x ∈ W))
        have hPW : (P.filter (fun x => decide (x ∈ W))).length = W.length := by
          have h1 := nodup_length_le_of_inj_map (P.filter (fun x => decide (x ∈ W))) W id
            (nodup_filter _ hPprops.2.1) (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (fun _ _ _ _ h => h)
          have h2 := nodup_length_le_of_inj_map W (P.filter (fun x => decide (x ∈ W))) id
            hWnd (fun x hx => List.mem_filter.mpr ⟨hWsub x hx, decide_eq_true hx⟩) (fun _ _ _ _ h => h)
          omega
        rw [hPW, hWlen, hPprops.1] at hsp; omega
      have hmem_raw := subsetsOfSize_filter_mem (W := W) (nodup_allFin m) hPm
      rwa [hfilt_len] at hmem_raw
    have hmap_inj : ∀ P ∈ validPs, ∀ Q ∈ validPs,
        P.filter (fun x => !decide (x ∈ W)) = Q.filter (fun x => !decide (x ∈ W)) → P = Q := by
      intro P hP Q hQ heq
      have hPm := (List.mem_filter.mp hP).1
      have hQm := (List.mem_filter.mp hQ).1
      apply subsetsOfSize_eq_of_mem_iff (nodup_allFin m) hPm hQm
      intro x
      by_cases hxW : x ∈ W
      · exact ⟨fun _ => hall_sub Q hQ x hxW, fun _ => hall_sub P hP x hxW⟩
      · constructor
        · intro hxP
          have h1 : x ∈ P.filter (fun y => !decide (y ∈ W)) := List.mem_filter.mpr ⟨hxP, by simp [hxW]⟩
          rw [heq] at h1; exact (List.mem_filter.mp h1).1
        · intro hxQ
          have h1 : x ∈ Q.filter (fun y => !decide (y ∈ W)) := List.mem_filter.mpr ⟨hxQ, by simp [hxW]⟩
          rw [← heq] at h1; exact (List.mem_filter.mp h1).1
    have hle := nodup_length_le_of_inj_map validPs (subsetsOfSize Rest (s - b))
      (fun P => P.filter (fun x => !decide (x ∈ W))) hnd_valid hmap_mem hmap_inj
    rw [subsetsOfSize_length, hRest_len] at hle
    rwa [← hV]

/-- **Tightened Theorem F6 (Existential Model, Binomial Form without Factor `n`)**:
    For `n ≥ 2`, `1 ≤ r < k`, and `n * r < m`:
      `binom m ((n - 1) * r) ≤ binom (n * r - 1) ((n - 1) * r) * 2 ^ (orderedTreeDepth T)`. -/
theorem f6_existential_no_n_factor_binom (n m k r : Nat)
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrk : r < k) (hnrm : n * r < m)
    (T : OrderedAllocTree n m)
    (hT : ∀ P ∈ subsetsOfSize (allFin m) (n * r - 1),
      ExistentialKWitnessNat (binVal P) n k (evalOrderedTree (binVal P) T)) :
    binom m ((n - 1) * r) ≤ binom (n * r - 1) ((n - 1) * r) * 2 ^ (orderedTreeDepth T) := by
  let s := n * r - 1
  let b := (n - 1) * r
  have hsm : s ≤ m := by dsimp only [s]; omega
  have hbs : b ≤ s := by
    dsimp only [s, b]
    have hmul : n * r = (n - 1) * r + r := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv => lhs; rw [hn1]; rw [Nat.add_mul, Nat.one_mul]
    omega
  let allPs := subsetsOfSize (allFin m) s
  let predL : List (List (Fin m)) → List (Fin m) → Bool := fun out P =>
    @decide (ExistentialKWitnessNat (binVal P) n k out) (Classical.propDecidable _)
  have hcover_leaves : ∀ P ∈ allPs, ∃ out ∈ orderedTreeLeaves T, predL out P = true := fun P hP =>
    ⟨evalOrderedTree (binVal P) T, evalOrderedTree_mem_leaves (binVal P) T,
     @decide_eq_true _ (Classical.propDecidable _) (hT P hP)⟩
  have hsum_le : sumNat ((orderedTreeLeaves T).map (fun out => (allPs.filter (predL out)).length)) ≤
      (orderedTreeLeaves T).length * binom (m - b) (s - b) := by
    have h1 := sumNat_map_le_j (orderedTreeLeaves T) _ (fun _ => binom (m - b) (s - b))
      (fun out _ => f6_existential_no_n_factor_leaf_capacity hn hr1 hrk hnrm out)
    rw [sumNat_map_const] at h1; exact h1
  have hmain : binom m s ≤ (orderedTreeLeaves T).length * binom (m - b) (s - b) := by
    have h1 := Nat.le_trans (filter_union_bound (orderedTreeLeaves T) allPs predL hcover_leaves) hsum_le
    dsimp only [allPs] at h1
    rwa [subsetsOfSize_length, allFin_length] at h1
  have hpow := Nat.le_trans hmain (Nat.mul_le_mul_right _ (orderedTreeLeaves_length_le_pow T))
  have hmul := Nat.mul_le_mul_right (binom s b) hpow
  rw [binom_absorption hbs hsm] at hmul
  have hrearr : (2 ^ orderedTreeDepth T * binom (m - b) (s - b)) * binom s b =
      (binom s b * 2 ^ orderedTreeDepth T) * binom (m - b) (s - b) := by
    calc (2 ^ orderedTreeDepth T * binom (m - b) (s - b)) * binom s b
      _ = 2 ^ orderedTreeDepth T * (binom (m - b) (s - b) * binom s b) := Nat.mul_assoc ..
      _ = 2 ^ orderedTreeDepth T * (binom s b * binom (m - b) (s - b)) := by rw [Nat.mul_comm (binom (m - b) (s - b))]
      _ = (2 ^ orderedTreeDepth T * binom s b) * binom (m - b) (s - b) := (Nat.mul_assoc ..).symm
      _ = (binom s b * 2 ^ orderedTreeDepth T) * binom (m - b) (s - b) := by rw [Nat.mul_comm (2 ^ orderedTreeDepth T)]
  rw [hrearr] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (binom_pos (by omega))

/-- **Tightened Theorem F6 (Existential Model, Power Form without Factor `n`)**:
    `m ^ ((n - 1) * r) ≤ (n * r - 1) ^ ((n - 1) * r) * 2 ^ (orderedTreeDepth T)`. -/
theorem f6_existential_no_n_factor_pow (n m k r : Nat)
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrk : r < k) (hnrm : n * r < m)
    (T : OrderedAllocTree n m)
    (hT : ∀ P ∈ subsetsOfSize (allFin m) (n * r - 1),
      ExistentialKWitnessNat (binVal P) n k (evalOrderedTree (binVal P) T)) :
    m ^ ((n - 1) * r) ≤ (n * r - 1) ^ ((n - 1) * r) * 2 ^ (orderedTreeDepth T) := by
  let s := n * r - 1
  let b := (n - 1) * r
  have hsm : s ≤ m := by dsimp only [s]; omega
  have hbs : b ≤ s := by
    dsimp only [s, b]
    have hmul : n * r = (n - 1) * r + r := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv => lhs; rw [hn1]; rw [Nat.add_mul, Nat.one_mul]
    omega
  have hf6 := f6_existential_no_n_factor_binom n m k r hn hr1 hrk hnrm T hT
  have h1 := pow_mul_binom_le hbs hsm
  have h2 := Nat.mul_le_mul_left (s ^ b) hf6
  have h3 := Nat.le_trans h1 h2
  have hrearr : s ^ b * (binom s b * 2 ^ orderedTreeDepth T) =
      (s ^ b * 2 ^ orderedTreeDepth T) * binom s b := by
    calc s ^ b * (binom s b * 2 ^ orderedTreeDepth T)
      _ = (s ^ b * binom s b) * 2 ^ orderedTreeDepth T := (Nat.mul_assoc ..).symm
      _ = (s ^ b * 2 ^ orderedTreeDepth T) * binom s b := Nat.mul_right_comm ..
  rw [hrearr] at h3
  exact Nat.le_of_mul_le_mul_right h3 (binom_pos hbs)

/-- **Tightened Unified Joint Lower Bound (F5 + Tightened F6, Global Constant `1/9`)**:
    For ALL `n ≥ 2`, `m ≥ 2 * n`, `3 ≤ k ≤ m`, letting `t := min (n * k) m`,
      `(n * m) ^ t ≤ t ^ t * 2 ^ (9 * orderedTreeDepth T)`,
    equivalently `d ≥ (1 / 9) * t * log₂(n * m / t)` with zero hidden constants. -/
theorem f5_f6_joint_explicit_bound_nine (n m k : Nat)
    (hn : 2 ≤ n) (hmn : 2 * n ≤ m) (hk3 : 3 ≤ k) (_hkm : k ≤ m)
    (T : OrderedAllocTree n m)
    (hT : ∀ v : Fin m → Nat, ExistentialKWitnessNat v n k (evalOrderedTree v T)) :
    let t := min (n * k) m
    (n * m) ^ t ≤ t ^ t * 2 ^ (9 * orderedTreeDepth T) := by
  intro t
  let d := orderedTreeDepth T
  -- Step 1: F5 gives `n ^ t ≤ 2 ^ (6 * d)`
  let a := min (k - 1) (m / n)
  have hq2 : 2 ≤ m / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have ha2 : 2 ≤ a := by dsimp only [a]; omega
  have hak : a < k := by dsimp only [a]; omega
  have hnam : n * a ≤ m := by
    have h1 : n * a ≤ n * (m / n) := Nat.mul_le_mul_left n (Nat.min_le_right ..)
    have h2 : n * (m / n) ≤ m := Nat.mul_div_le m n
    omega
  have ht_le_3na : t ≤ 3 * (n * (a - 1)) := by
    by_cases hmin : k - 1 ≤ m / n
    · have ha_eq : a = k - 1 := Nat.min_eq_left hmin
      have ht_le : t ≤ n * k := Nat.min_le_left ..
      have h3k : k ≤ 3 * (k - 2) := by omega
      have hmul : n * k ≤ n * (3 * (k - 2)) := Nat.mul_le_mul_left n h3k
      rw [ha_eq]; have : k - 1 - 1 = k - 2 := by omega
      rw [this]; rw [Nat.mul_left_comm] at hmul; omega
    · have ha_eq : a = m / n := Nat.min_eq_right (by omega)
      have ht_le : t ≤ m := Nat.min_le_right ..
      have hdiv_lt : m < n * (m / n + 1) := by
        have := Nat.div_add_mod m n
        have := Nat.mod_lt m (by omega : 0 < n)
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h3q : m / n + 1 ≤ 3 * (m / n - 1) := by omega
      have hmul : n * (m / n + 1) ≤ n * (3 * (m / n - 1)) := Nat.mul_le_mul_left n h3q
      rw [ha_eq]; rw [Nat.mul_left_comm] at hmul; omega
  have hf5_pow : n ^ (n * (a - 1)) ≤ 2 ^ (2 * d) := f5_explicit_pow_bound n m k a hn (by omega) hak hnam T hT
  have hf5_cube : n ^ (3 * (n * (a - 1))) ≤ 2 ^ (6 * d) := by
    have h1 := Nat.pow_le_pow_left hf5_pow 3
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (n * (a - 1)) 3] at h1
    have h6 : 2 * d * 3 = 6 * d := by omega
    rwa [h6] at h1
  have hn_pow_t : n ^ t ≤ 2 ^ (6 * d) :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < n) ht_le_3na) hf5_cube
  -- Step 2: Split on `n * k > m` vs `n * k ≤ m`
  by_cases hnk : m < n * k
  · have ht_eq : t = m := Nat.min_eq_right (by omega)
    rw [ht_eq] at hn_pow_t ⊢
    rw [Nat.mul_pow, Nat.mul_comm (n ^ m) (m ^ m)]
    exact Nat.mul_le_mul_left (m ^ m) (Nat.le_trans hn_pow_t (powTwoMonotone (by omega)))
  · have ht_eq : t = n * k := Nat.min_eq_left (by omega)
    have ht_le_m : t ≤ m := by omega
    let r := k - 1
    let b := (n - 1) * r
    let s := n * r - 1
    -- Since `n ≥ 2` and `r = k - 1`, `n * r = n * k - n < n * k ≤ m`!
    have hnrm : n * r < m := by
      have hsp : n * k = n * r + n := by
        have hk1 : k = r + 1 := by omega
        conv => lhs; rw [hk1]; rw [Nat.mul_add, Nat.mul_one]
      omega
    have hst : s ≤ t := by
      have : n * r ≤ n * k := Nat.mul_le_mul_left n (by omega)
      dsimp only [s]; omega
    have hf6 := f6_existential_no_n_factor_pow n m k r hn (by omega) (by omega) hnrm T (fun P _ => hT (binVal P))
    have hf6_t : m ^ b ≤ t ^ b * 2 ^ d :=
      Nat.le_trans hf6 (Nat.mul_le_mul_right (2 ^ d) (Nat.pow_le_pow_left hst b))
    have ht_le_3b : t ≤ 3 * b := by
      dsimp only [b, r]
      have h1 : n ≤ 2 * (n - 1) := by omega
      have h2 : 2 * k ≤ 3 * (k - 1) := by omega
      have h3 := Nat.mul_le_mul h1 h2
      have hre1 : n * (2 * k) = 2 * (n * k) := by rw [Nat.mul_left_comm]
      have hre2 : 2 * (n - 1) * (3 * (k - 1)) = 2 * (3 * ((n - 1) * (k - 1))) := by
        calc 2 * (n - 1) * (3 * (k - 1))
          _ = (2 * 3) * ((n - 1) * (k - 1)) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (n - 1) 3, ← Nat.mul_assoc]
          _ = 2 * (3 * ((n - 1) * (k - 1))) := by rw [Nat.mul_assoc]
      omega
    have hf6_cube : m ^ (3 * b) ≤ t ^ (3 * b) * 2 ^ (3 * d) := by
      have h1 := Nat.pow_le_pow_left hf6_t 3
      rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
          Nat.mul_comm b 3] at h1
      have h3d : d * 3 = 3 * d := by omega
      rwa [h3d] at h1
    have hm_pow_t : m ^ t ≤ t ^ t * 2 ^ (3 * d) := by
      let e := 3 * b - t
      have hsplit : 3 * b = t + e := by dsimp only [e]; omega
      have hleft : m ^ t * t ^ e ≤ m ^ (3 * b) := by
        rw [hsplit, Nat.pow_add]
        exact Nat.mul_le_mul_left (m ^ t) (Nat.pow_le_pow_left ht_le_m e)
      have hright : t ^ (3 * b) * 2 ^ (3 * d) = (t ^ t * 2 ^ (3 * d)) * t ^ e := by
        rw [hsplit, Nat.pow_add, Nat.mul_right_comm]
      have hcomb := Nat.le_trans hleft hf6_cube
      rw [hright] at hcomb
      have ht_pos : 0 < t := by
        have : 2 * 3 ≤ n * k := Nat.mul_le_mul hn hk3; omega
      exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos ht_pos)
    have hmul := Nat.mul_le_mul hn_pow_t hm_pow_t
    rw [← Nat.mul_pow] at hmul
    have hrearr : 2 ^ (6 * d) * (t ^ t * 2 ^ (3 * d)) = t ^ t * 2 ^ (9 * d) := by
      calc 2 ^ (6 * d) * (t ^ t * 2 ^ (3 * d))
        _ = t ^ t * (2 ^ (6 * d) * 2 ^ (3 * d)) := by rw [Nat.mul_left_comm]
        _ = t ^ t * 2 ^ (6 * d + 3 * d) := by rw [Nat.pow_add]
        _ = t ^ t * 2 ^ (9 * d) := by congr 2; omega
    rwa [hrearr] at hmul

#print axioms fact_sq_ge_pow
#print axioms f5_unique_projection
#print axioms f5_layered_permutation_bound
#print axioms f5_explicit_pow_bound
#print axioms f6_certified_binomial_bound
#print axioms f6_certified_power_bound
#print axioms f6_binary_existential_to_certified
#print axioms f6_existential_binomial_bound
#print axioms f6_existential_power_bound
#print axioms f5_f6_joint_explicit_bound
#print axioms f6_existential_no_n_factor_binom
#print axioms f6_existential_no_n_factor_pow
#print axioms f5_f6_joint_explicit_bound_nine

end EFXQuery
