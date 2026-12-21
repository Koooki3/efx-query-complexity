/-
  EFXQuery.SparseRegime: Tight Query Complexity in the Sparse Regime `m = n + r`, `1 ≤ r < n`
  (Lean 4.35.0-rc2, zero external dependencies, zero `sorry`).

  Proves:
    1. **Theorem F7a (`f7a_sparse_linear_lower_bound`)**:
       Path-dimension / pure-integer pigeonhole collision lower bound (adapting the equal-valuation
       linear-constraint method of Oh, Procaccia, & Suksompong 2021, Theorem 3.5, to comparison
       queries, arbitrary `n ≥ 2`, `m = n + r` with `1 ≤ r < n`, and `k ≥ 2`):
         `m - 1 ≤ orderedTreeDepth T`.
    2. **Theorem F7b (`f7b_sparse_permutation_bound` & `f7b_sparse_pow_bound`)**:
       Sparse layered-permutation forcing lower bound for `n ≥ 2`, `1 ≤ r < n`, `m = n + r`, `k ≥ 3`:
         `fallingFact n r ≤ 2 ^ (orderedTreeDepth T)` and `n ^ r ≤ 2 ^ (2 * orderedTreeDepth T)`.
    3. **Theorem F7 Upper Bound (`runSparseSelectionLPT`, `sparse_selection_lpt_correct`,
       `sparse_selection_lpt_valuation_independent`)**:
       Valuation-free, adversarial-tie-safe BFPRT linear selection (returning a 3-way partition
       so `3/10` shrinkage holds even under all-equal non-consistent adversarial ties) plus
       localized LPT over the `r` lightest anchors, achieving complete EFX₀ in at most
       `45 * m + 45 * n + 3 * r * ceilLog2 r` comparison queries.
-/

import EFXQuery.LowerBoundsJoint
import EFXQuery.TheoremESorted

namespace EFXQuery

/-! ## Section 1: Theorem F7a — Pure-Integer Collision Linear Lower Bound (`d ≥ m - 1`) -/

/-- All length-`len` lists with entries in `{0, ..., base - 1}`. -/
def allVectors (base : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | len + 1 => (List.range base).flatMap (fun a => (allVectors base len).map (a :: ·))

private theorem flatMap_length_const_s {A B : Type} (xs : List A) (f : A → List B) (c : Nat)
    (hf : ∀ a ∈ xs, (f a).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
    omega

private theorem nodup_flatMap_s {A B : Type} (xs : List A) (f : A → List B)
    (hxs : xs.Nodup) (hf : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y ∈ f a, y ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hxs
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..),
            ih hxs.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))
              (fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)),
            ?_⟩
    intro y hya z hzr heq
    subst heq
    obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hzr
    have hne : a ≠ b := fun h => hxs.1 (h ▸ hb)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hne y hya hyb

private theorem allVectors_length (base len : Nat) : (allVectors base len).length = base ^ len := by
  induction len with
  | zero => simp [allVectors]
  | succ k ih =>
    unfold allVectors
    rw [flatMap_length_const_s (List.range base) _ (base ^ k) (fun _ _ => by simp [ih]),
        List.length_range, Nat.pow_succ, Nat.mul_comm]

private theorem allVectors_nodup (base len : Nat) : (allVectors base len).Nodup := by
  induction len with
  | zero => simp [allVectors]
  | succ k ih =>
    unfold allVectors
    apply nodup_flatMap_s (List.range base) _ List.nodup_range
    · intro a _
      have hmap : ∀ {U : List (List Nat)}, U.Nodup → (U.map (a :: ·)).Nodup := by
        intro U hU
        induction U with
        | nil => exact List.nodup_nil
        | cons q qs ihq =>
          rw [List.nodup_cons] at hU
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨?_, ihq hU.2⟩
          rintro ⟨q', hq', heq⟩; injection heq with _ hqq; exact hU.1 (hqq ▸ hq')
      exact hmap ih
    · intro a _ b _ hne v h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
      injection heq with hab _
      exact hne hab.symm

private theorem mem_allVectors_iff (base len : Nat) (v : List Nat) :
    v ∈ allVectors base len ↔ v.length = len ∧ ∀ x ∈ v, x < base := by
  induction len generalizing v with
  | zero =>
    simp only [allVectors, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by cases h⟩
    · rintro ⟨hlen, _⟩; cases v with | nil => rfl | cons _ _ => simp at hlen
  | succ k ih =>
    unfold allVectors
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, rest, hrest, rfl⟩
      have hr := (ih rest).mp hrest
      refine ⟨by simp [hr.1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hr.2 x hx'
    · rintro ⟨hlen, hall⟩
      cases v with
      | nil => simp at hlen
      | cons a rest =>
        refine ⟨a, hall a (List.mem_cons_self ..), rest, (ih rest).mpr ⟨by simp at hlen; omega,
                fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

/-- Pigeonhole principle on duplicate-free lists: if `V.length < U.length`, any map `U → V` has a collision. -/
private theorem pigeonhole_collision {A B : Type} [DecidableEq B] (U : List A) (V : List B) (f : A → B)
    (hU : U.Nodup) (hmap : ∀ u ∈ U, f u ∈ V) (hlt : V.length < U.length) :
    ∃ u ∈ U, ∃ w ∈ U, u ≠ w ∧ f u = f w := by
  apply Classical.byContradiction; intro hno
  have hinj : ∀ u ∈ U, ∀ w ∈ U, f u = f w → u = w := fun u hu w hw heq =>
    Classical.byContradiction (fun hne => hno ⟨u, hu, w, hw, hne, heq⟩)
  have hle := nodup_length_le_of_inj_map U V f hU hmap hinj
  omega

/-- Queries executed along the root-to-leaf path of `T` on valuation `v`. -/
def pathQueries {n m : Nat} (v : Fin m → Nat) : OrderedAllocTree n m → List ((Fin m → Bool) × (Fin m → Bool))
  | .leaf _ => []
  | .query X Y yes no =>
    (X, Y) :: (if subsetNatVal v X ≤ subsetNatVal v Y then pathQueries v yes else pathQueries v no)

private theorem pathQueries_length_le_depth {n m : Nat} (v : Fin m → Nat) (T : OrderedAllocTree n m) :
    (pathQueries v T).length ≤ orderedTreeDepth T := by
  induction T with
  | leaf _ => simp [pathQueries, orderedTreeDepth]
  | query X Y yes no ihy ihn =>
    unfold pathQueries orderedTreeDepth
    by_cases h : subsetNatVal v X ≤ subsetNatVal v Y
    · simp only [h, ↓reduceIte, List.length_cons]
      have := Nat.le_max_left (orderedTreeDepth yes) (orderedTreeDepth no); omega
    · simp only [h, ↓reduceIte, List.length_cons]
      have := Nat.le_max_right (orderedTreeDepth yes) (orderedTreeDepth no); omega

private theorem evalOrderedTree_eq_of_path_agree {n m : Nat} (v1 v2 : Fin m → Nat) (T : OrderedAllocTree n m)
    (hagree : ∀ p ∈ pathQueries v1 T,
      (subsetNatVal v2 p.1 ≤ subsetNatVal v2 p.2 ↔ subsetNatVal v1 p.1 ≤ subsetNatVal v1 p.2)) :
    evalOrderedTree v2 T = evalOrderedTree v1 T := by
  induction T with
  | leaf _ => rfl
  | query X Y yes no ihy ihn =>
    unfold evalOrderedTree
    have htop := hagree (X, Y) (by unfold pathQueries; exact List.mem_cons_self ..)
    by_cases h1 : subsetNatVal v1 X ≤ subsetNatVal v1 Y
    · have h2 : subsetNatVal v2 X ≤ subsetNatVal v2 Y := htop.mpr h1
      simp only [h1, h2, ↓reduceIte]
      apply ihy; intro p hp
      apply hagree p; unfold pathQueries; simp only [h1, ↓reduceIte]; exact List.mem_cons_of_mem _ hp
    · have h2 : ¬(subsetNatVal v2 X ≤ subsetNatVal v2 Y) := fun hc => h1 (htop.mp hc)
      simp only [h1, h2, ↓reduceIte]
      apply ihn; intro p hp
      apply hagree p; unfold pathQueries; simp only [h1, ↓reduceIte]; exact List.mem_cons_of_mem _ hp

private theorem subsetNatVal_le_mul_bound {m : Nat} (v : Fin m → Nat) (B : Nat) (hv : ∀ g, v g ≤ B)
    (S : Fin m → Bool) : subsetNatVal v S ≤ m * B := by
  unfold subsetNatVal
  have haux : ∀ (L : List (Fin m)), sumNat (L.map (fun g => if S g then v g else 0)) ≤ L.length * B := by
    intro L
    induction L with
    | nil => simp [sumNat]
    | cons a rest ih =>
      simp only [List.map_cons, sumNat, List.length_cons, Nat.succ_mul]
      have ha := hv a
      cases S a <;> simp <;> omega
  have h1 := haux (allFin m)
  rwa [allFin_length] at h1

private theorem subsetNatVal_add {m : Nat} (f g : Fin m → Nat) (S : Fin m → Bool) :
    subsetNatVal (fun x => f x + g x) S = subsetNatVal f S + subsetNatVal g S := by
  unfold subsetNatVal
  have haux : ∀ (L : List (Fin m)),
      sumNat (L.map (fun x => if S x then f x + g x else 0)) =
      sumNat (L.map (fun x => if S x then f x else 0)) + sumNat (L.map (fun x => if S x then g x else 0)) := by
    intro L
    induction L with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, sumNat, ih]
      cases S a <;> simp <;> omega
  exact haux (allFin m)

private theorem subsetNatVal_const_mul {m : Nat} (c : Nat) (S : Fin m → Bool) :
    subsetNatVal (fun _ => c) S = c * subsetNatVal (fun _ => 1) S := by
  unfold subsetNatVal
  have haux : ∀ (L : List (Fin m)),
      sumNat (L.map (fun x => if S x then c else 0)) =
      c * sumNat (L.map (fun x => if S x then 1 else 0)) := by
    intro L
    induction L with
    | nil => simp [sumNat]
    | cons a rest ih =>
      simp only [List.map_cons, sumNat, ih, Nat.mul_add]
      cases S a <;> simp
  exact haux (allFin m)

private theorem listNatVal_all_ones {m : Nat} (B : List (Fin m)) :
    listNatVal (fun _ => 1) B = B.length := by
  induction B with
  | nil => rfl
  | cons _ rest ih => simp [listNatVal, ih]; omega

/-- On the all-ones valuation with `m = n + r`, `1 ≤ r < n`, every existential `k`-witness EF1
    (`k ≥ 2`) allocation consists solely of size-1 and size-2 bundles, with at least one of each. -/
private theorem f7a_all_ones_structure {n r k : Nat} (_hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r < n) (hk : 2 ≤ k)
    {out : List (List (Fin (n + r)))} (hex : ExistentialKWitnessNat (fun _ => 1) n k out) :
    (∀ B ∈ out, B.length = 1 ∨ B.length = 2) ∧
    (∃ B2 ∈ out, B2.length = 2) ∧
    (∃ B1 ∈ out, B1.length = 1) := by
  rcases hex with ⟨hlen, hpart, hnd, hwit⟩
  have hsum : sumNat (out.map List.length) = n + r := by
    have h1 := sum_filter_partition_eq out (allFin (n + r)) hpart (nodup_allFin (n + r))
    have hcongr : ∀ B ∈ out, listNatVal (binVal (allFin (n + r))) B = B.length := by
      intro B _
      rw [listNatVal_binVal_eq_filter_len]
      have hf : B.filter (fun g => decide (g ∈ allFin (n + r))) = B := by
        induction B with
        | nil => rfl
        | cons x rest ih => simp [mem_allFin]
      rw [hf]
    rw [sumNat_map_congr hcongr, allFin_length] at h1
    exact h1
  -- Spread ≤ 1: for all B, C ∈ out, B.length ≤ C.length + 1
  have hspread : ∀ B ∈ out, ∀ C ∈ out, B.length ≤ C.length + 1 := by
    intro B hB C hC
    cases hB_eq : B with
    | nil => simp
    | cons x rest =>
      obtain ⟨W, _, hWsub, hWlen, hWef1⟩ := hwit B hB
      cases hW : W with
      | nil =>
        rw [hW] at hWlen; rw [hB_eq] at hWlen; simp at hWlen; omega
      | cons w _ =>
        have hbd := hWef1 w (by rw [hW]; exact List.mem_cons_self ..) C hC
        rw [listNatVal_all_ones, listNatVal_all_ones, hB_eq] at hbd
        simp at hbd ⊢; omega
  -- Helper: sumNat_map_le
  have hsum_le : ∀ (L : List (List (Fin (n + r)))) (f g : List (Fin (n + r)) → Nat),
      (∀ B ∈ L, f B ≤ g B) → sumNat (L.map f) ≤ sumNat (L.map g) := by
    intro L f g hle
    induction L with
    | nil => exact Nat.le_refl 0
    | cons a rest ih =>
      have h1 := hle a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
      simp [sumNat]; omega
  -- Some bundle has length ≥ 2 (else sum ≤ n < n + r)
  have hex_ge2 : ∃ B2 ∈ out, 2 ≤ B2.length := by
    apply Classical.byContradiction; intro hno
    have hall1 : ∀ B ∈ out, B.length ≤ 1 := fun B hB => by
      have : ¬(2 ≤ B.length) := fun h => hno ⟨B, hB, h⟩; omega
    have h1 := hsum_le out List.length (fun _ => 1) hall1
    rw [sumNat_map_const, hlen, hsum] at h1; omega
  -- Some bundle has length ≤ 1 (else sum ≥ 2n > n + r)
  have hex_le1 : ∃ B1 ∈ out, B1.length ≤ 1 := by
    apply Classical.byContradiction; intro hno
    have hall2 : ∀ B ∈ out, 2 ≤ B.length := fun B hB => by
      have : ¬(B.length ≤ 1) := fun h => hno ⟨B, hB, h⟩; omega
    have h1 := hsum_le out (fun _ => 2) List.length hall2
    rw [sumNat_map_const, hlen, hsum] at h1; omega
  obtain ⟨B2, hB2, hB2_ge2⟩ := hex_ge2
  obtain ⟨B1, hB1, hB1_le1⟩ := hex_le1
  have hB2_le2 : B2.length ≤ 2 := by have := hspread B2 hB2 B1 hB1; omega
  have hB1_ge1 : 1 ≤ B1.length := by have := hspread B2 hB2 B1 hB1; omega
  refine ⟨fun B hB => ?_, ⟨B2, hB2, by omega⟩, ⟨B1, hB1, by omega⟩⟩
  have h1 := hspread B hB B1 hB1
  have h2 := hspread B2 hB2 B hB
  omega

/-- **Theorem F7a (Sparse Linear Comparison Lower Bound, Pure-Integer Collision Proof)**:
    For all `n ≥ 2`, `1 ≤ r < n`, `m = n + r`, and `k ≥ 2`, every deterministic comparison
    decision tree `T` computing existential (hence also certified) `k`-witness EF1 satisfies
      `m - 1 ≤ orderedTreeDepth T`. -/
theorem f7a_sparse_linear_lower_bound {n r k : Nat}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r < n) (hk : 2 ≤ k)
    (T : OrderedAllocTree n (n + r))
    (hT : ∀ v : Fin (n + r) → Nat, ExistentialKWitnessNat v n k (evalOrderedTree v T)) :
    n + r - 1 ≤ orderedTreeDepth T := by
  let m := n + r
  let d := orderedTreeDepth T
  apply Classical.byContradiction; intro hlt
  have hd_le : d + 1 ≤ m - 1 := by dsimp only [m, d]; omega
  -- Follow the all-ones valuation `v1` down `T`
  let v1 : Fin m → Nat := fun _ => 1
  let qs := pathQueries v1 T
  have hqs_len : qs.length ≤ d := pathQueries_length_le_depth v1 T
  let out := evalOrderedTree v1 T
  have hout_ex := hT v1
  obtain ⟨hsizes, ⟨B2, hB2, hB2_len⟩, ⟨B1, hB1, hB1_len⟩⟩ := f7a_all_ones_structure hn hr1 hrn hk hout_ex
  -- Choose `B := (2 * m) ^ d`; then `(2 * m * B + 1) ^ qs.length < (B + 1) ^ (m - 1)`.
  let B := (2 * m) ^ d
  have hB_pos : 1 ≤ B := Nat.one_le_pow d (2 * m) (by dsimp only [m]; omega)
  let U := allVectors (B + 1) (m - 1)
  let V := allVectors (2 * m * B + 1) qs.length
  -- Convert a length-`(m - 1)` list `u` to a function `Fin m → Nat` with last coordinate `0`.
  let vecFn : List Nat → Fin m → Nat := fun u g => if g.val < m - 1 then u.getD g.val 0 else 0
  have hvecFn_le : ∀ u ∈ U, ∀ g : Fin m, vecFn u g ≤ B := by
    intro u hu g
    have hprops := (mem_allVectors_iff (B + 1) (m - 1) u).mp hu
    dsimp only [vecFn]
    by_cases hglt : g.val < m - 1
    · simp only [hglt, ↓reduceIte]
      have hlt_u : g.val < u.length := by omega
      have hget : u.getD g.val 0 = u[g.val]'hlt_u := by
        unfold List.getD; rw [List.getElem?_eq_getElem hlt_u]; rfl
      rw [hget]
      have := hprops.2 _ (List.getElem_mem hlt_u); omega
    · simp [hglt]
  -- Map each `u ∈ U` to its vector of shifted path differences `m * B + u(X) - u(Y)`.
  let phi : List Nat → List Nat := fun u =>
    qs.map (fun p => m * B + subsetNatVal (vecFn u) p.1 - subsetNatVal (vecFn u) p.2)
  have hphi_mem : ∀ u ∈ U, phi u ∈ V := by
    intro u hu
    apply (mem_allVectors_iff (2 * m * B + 1) qs.length (phi u)).mpr
    refine ⟨by simp [phi], fun val hval => ?_⟩
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hval
    have h1 := subsetNatVal_le_mul_bound (vecFn u) B (hvecFn_le u hu) p.1
    have h2 := subsetNatVal_le_mul_bound (vecFn u) B (hvecFn_le u hu) p.2
    have h2mB : 2 * m * B = m * B + m * B := by rw [Nat.mul_assoc, Nat.two_mul]
    omega
  have hV_lt_U : V.length < U.length := by
    rw [allVectors_length, allVectors_length]
    have hbase : 2 * m * B + 1 ≤ (2 * m) * (B + 1) := by
      have hm1 : 1 ≤ 2 * m := by dsimp only [m]; omega
      calc 2 * m * B + 1
        _ ≤ 2 * m * B + 2 * m := by omega
        _ = (2 * m) * B + (2 * m) * 1 := by rw [Nat.mul_one]
        _ = (2 * m) * (B + 1) := by rw [← Nat.mul_add]
    have h1 : (2 * m * B + 1) ^ qs.length ≤ (2 * m * B + 1) ^ d :=
      Nat.pow_le_pow_right (by omega) hqs_len
    have h2 : (2 * m * B + 1) ^ d ≤ ((2 * m) * (B + 1)) ^ d := Nat.pow_le_pow_left hbase d
    rw [Nat.mul_pow] at h2
    have h3 : (2 * m) ^ d * (B + 1) ^ d < (B + 1) * (B + 1) ^ d := by
      have hltB : (2 * m) ^ d < B + 1 := by dsimp only [B]; omega
      exact Nat.mul_lt_mul_of_pos_right hltB (Nat.pow_pos (by omega : 0 < B + 1))
    have h4 : (B + 1) * (B + 1) ^ d = (B + 1) ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h5 : (B + 1) ^ (d + 1) ≤ (B + 1) ^ (m - 1) := Nat.pow_le_pow_right (by omega) hd_le
    omega
  -- By pigeonhole, find distinct `u ≠ w` in `U` with `phi u = phi w`.
  obtain ⟨u, hu, w, hw, huw_ne, hphi_eq⟩ := pigeonhole_collision U V phi (allVectors_nodup (B + 1) (m - 1)) hphi_mem hV_lt_U
  -- For every query `(X, Y)` on `qs`, `u(X) + w(Y) = w(X) + u(Y)`.
  have hdiff_eq : ∀ p ∈ qs,
      subsetNatVal (vecFn u) p.1 + subsetNatVal (vecFn w) p.2 =
      subsetNatVal (vecFn w) p.1 + subsetNatVal (vecFn u) p.2 := by
    intro p hp
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
    have h1 : (phi u)[idx]'(by simp [phi]; exact hidx) = (phi w)[idx]'(by simp [phi]; exact hidx) := by
      simp [hphi_eq]
    simp only [phi, List.getElem_map] at h1
    have hu1 := subsetNatVal_le_mul_bound (vecFn u) B (hvecFn_le u hu) (qs[idx]'hidx).1
    have hu2 := subsetNatVal_le_mul_bound (vecFn u) B (hvecFn_le u hu) (qs[idx]'hidx).2
    have hw1 := subsetNatVal_le_mul_bound (vecFn w) B (hvecFn_le w hw) (qs[idx]'hidx).1
    have hw2 := subsetNatVal_le_mul_bound (vecFn w) B (hvecFn_le w hw) (qs[idx]'hidx).2
    omega
  -- Build strictly positive perturbed valuations `vp` and `vm` in `Fin m → Nat`:
  -- `vp(g) = (B + 1) + u(g) - w(g)` and `vm(g) = (B + 1) + w(g) - u(g)`.
  let vp : Fin m → Nat := fun g => B + 1 + vecFn u g - vecFn w g
  let vm : Fin m → Nat := fun g => B + 1 + vecFn w g - vecFn u g
  have hvp_add : ∀ g : Fin m, vp g + vecFn w g = (B + 1) + vecFn u g := fun g => by
    have := hvecFn_le w hw g; dsimp only [vp]; omega
  have hvm_add : ∀ g : Fin m, vm g + vecFn u g = (B + 1) + vecFn w g := fun g => by
    have := hvecFn_le u hu g; dsimp only [vm]; omega
  -- Both `vp` and `vm` follow the exact same path on `T` as `v1`!
  have hvp_path : evalOrderedTree vp T = out := by
    apply evalOrderedTree_eq_of_path_agree v1 vp T
    intro p hp
    have hde := hdiff_eq p hp
    have h1 : subsetNatVal vp p.1 + subsetNatVal (vecFn w) p.1 =
        (B + 1) * subsetNatVal v1 p.1 + subsetNatVal (vecFn u) p.1 := by
      rw [← subsetNatVal_add, ← subsetNatVal_const_mul (B + 1) p.1, ← subsetNatVal_add]
      unfold subsetNatVal; apply sumNat_map_congr; intro g _
      by_cases hS : p.1 g = true
      · simp [hS, hvp_add g]
      · simp [hS]
    have h2 : subsetNatVal vp p.2 + subsetNatVal (vecFn w) p.2 =
        (B + 1) * subsetNatVal v1 p.2 + subsetNatVal (vecFn u) p.2 := by
      rw [← subsetNatVal_add, ← subsetNatVal_const_mul (B + 1) p.2, ← subsetNatVal_add]
      unfold subsetNatVal; apply sumNat_map_congr; intro g _
      by_cases hS : p.2 g = true
      · simp [hS, hvp_add g]
      · simp [hS]
    have hBp : 0 < B + 1 := by omega
    constructor
    · intro hle
      have hmul : (B + 1) * subsetNatVal v1 p.1 ≤ (B + 1) * subsetNatVal v1 p.2 := by omega
      exact Nat.le_of_mul_le_mul_left hmul hBp
    · intro hle
      have hmul : (B + 1) * subsetNatVal v1 p.1 ≤ (B + 1) * subsetNatVal v1 p.2 := Nat.mul_le_mul_left (B + 1) hle
      omega
  have hvm_path : evalOrderedTree vm T = out := by
    apply evalOrderedTree_eq_of_path_agree v1 vm T
    intro p hp
    have hde := hdiff_eq p hp
    have h1 : subsetNatVal vm p.1 + subsetNatVal (vecFn u) p.1 =
        (B + 1) * subsetNatVal v1 p.1 + subsetNatVal (vecFn w) p.1 := by
      rw [← subsetNatVal_add, ← subsetNatVal_const_mul (B + 1) p.1, ← subsetNatVal_add]
      unfold subsetNatVal; apply sumNat_map_congr; intro g _
      by_cases hS : p.1 g = true
      · simp [hS, hvm_add g]
      · simp [hS]
    have h2 : subsetNatVal vm p.2 + subsetNatVal (vecFn u) p.2 =
        (B + 1) * subsetNatVal v1 p.2 + subsetNatVal (vecFn w) p.2 := by
      rw [← subsetNatVal_add, ← subsetNatVal_const_mul (B + 1) p.2, ← subsetNatVal_add]
      unfold subsetNatVal; apply sumNat_map_congr; intro g _
      by_cases hS : p.2 g = true
      · simp [hS, hvm_add g]
      · simp [hS]
    have hBp : 0 < B + 1 := by omega
    constructor
    · intro hle
      have hmul : (B + 1) * subsetNatVal v1 p.1 ≤ (B + 1) * subsetNatVal v1 p.2 := by omega
      exact Nat.le_of_mul_le_mul_left hmul hBp
    · intro hle
      have hmul : (B + 1) * subsetNatVal v1 p.1 ≤ (B + 1) * subsetNatVal v1 p.2 := Nat.mul_le_mul_left (B + 1) hle
      omega
  have hex_p : ExistentialKWitnessNat vp n k out := by rw [← hvp_path]; exact hT vp
  have hex_m : ExistentialKWitnessNat vm n k out := by rw [← hvm_path]; exact hT vm
  -- Key bipartite equality: for ANY good `x` in ANY size-2 bundle and ANY good `y` in ANY size-1 bundle,
  -- `vp x ≤ vp y` and `vm x ≤ vm y`, hence `u x - w x = u y - w y` (written addition-only)!
  have hbipartite : ∀ (P S : List (Fin m)), P ∈ out → S ∈ out → P.length = 2 → S.length = 1 →
      ∀ x ∈ P, ∀ y ∈ S, vecFn u x + vecFn w y = vecFn w x + vecFn u y := by
    intro P S hP hS hPlen hSlen x hx y hy
    cases hP_eq : P with
    | nil => rw [hP_eq] at hPlen; simp at hPlen
    | cons a restP =>
      cases restP with
      | nil => rw [hP_eq] at hPlen; simp at hPlen
      | cons b tailP =>
        cases tailP with
        | cons _ _ => rw [hP_eq] at hPlen; simp at hPlen
        | nil =>
          cases hS_eq : S with
          | nil => rw [hS_eq] at hSlen; simp at hSlen
          | cons s0 tailS =>
            cases tailS with
            | cons _ _ => rw [hS_eq] at hSlen; simp at hSlen
            | nil =>
              have hys : y = s0 := by rw [hS_eq, List.mem_singleton] at hy; exact hy
              subst hys
              -- Helper: on any valuation `v` with `ExistentialKWitnessNat v n k out`, both `a, b` satisfy `v ≤ v y`.
              have hle_both : ∀ (v : Fin m → Nat), ExistentialKWitnessNat v n k out → v x ≤ v y := by
                intro v hexv
                obtain ⟨W, hWnd, hWsub, hWlen, hWef1⟩ := hexv.2.2.2 P hP
                have hPnd : P.Nodup := hexv.2.2.1 P hP
                rw [hP_eq, List.nodup_cons] at hPnd
                have hab : a ≠ b := fun h => hPnd.1 (h ▸ List.mem_cons_self ..)
                have hW2 : W.length = 2 := by rw [hWlen, hPlen]; omega
                -- Every element of P must lie in W (since W ⊆ P, W.Nodup, |W| = |P| = 2)
                have hmem_W : ∀ z ∈ P, z ∈ W := by
                  intro z hz
                  apply Classical.byContradiction; intro hnotW
                  have hnd_z : (z :: W).Nodup := List.nodup_cons.mpr ⟨hnotW, hWnd⟩
                  have hle := nodup_length_le_of_inj_map (z :: W) P id hnd_z (fun t ht => by
                    rcases List.mem_cons.mp ht with rfl | ht'
                    · exact hz
                    · exact hWsub t ht') (fun _ _ _ _ h => h)
                  rw [List.length_cons, hW2, hPlen] at hle; omega
                have haW : a ∈ W := hmem_W a (by rw [hP_eq]; exact List.mem_cons_self ..)
                have hbW : b ∈ W := hmem_W b (by rw [hP_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
                have hbd_a := hWef1 a haW S hS
                have hbd_b := hWef1 b hbW S hS
                rw [hP_eq, hS_eq] at hbd_a hbd_b
                simp only [listNatVal, Nat.add_zero] at hbd_a hbd_b
                rw [hP_eq] at hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · omega
                · rw [List.mem_singleton] at hx'; subst hx'; omega
              have hle_p := hle_both vp hex_p
              have hle_m := hle_both vm hex_m
              have hpx := hvp_add x; have hpy := hvp_add y
              have hmx := hvm_add x; have hmy := hvm_add y
              omega
  -- Pick reference `x0 ∈ B2` and `y0 ∈ B1`.
  cases hB2_eq : B2 with
  | nil => rw [hB2_eq] at hB2_len; simp at hB2_len
  | cons x0 _ =>
    cases hB1_eq : B1 with
    | nil => rw [hB1_eq] at hB1_len; simp at hB1_len
    | cons y0 _ =>
      have hx0 : x0 ∈ B2 := by rw [hB2_eq]; exact List.mem_cons_self ..
      have hy0 : y0 ∈ B1 := by rw [hB1_eq]; exact List.mem_cons_self ..
      have hxy0 := hbipartite B2 B1 hB2 hB1 hB2_len hB1_len x0 hx0 y0 hy0
      -- Every good `g : Fin m` has the same `u g - w g` as `y0`!
      have hall_same : ∀ g : Fin m, vecFn u g + vecFn w y0 = vecFn w g + vecFn u y0 := by
        intro g
        have hpart := hout_ex.2.1 g
        -- Find the bundle `Bg ∈ out` containing `g`
        have hexBg : ∃ Bg ∈ out, g ∈ Bg := by
          apply Classical.byContradiction; intro hno
          have h0 : ∀ B ∈ out, countIn g B = 0 := fun B hB =>
            Classical.byContradiction (fun hne => hno ⟨B, hB, mem_iff_countIn_pos.mpr (by omega)⟩)
          rw [sumNat_map_congr h0, sumNat_map_const] at hpart; simp at hpart
        obtain ⟨Bg, hBg, hgBg⟩ := hexBg
        rcases hsizes Bg hBg with hlen1 | hlen2
        · have hgx0 := hbipartite B2 Bg hB2 hBg hB2_len hlen1 x0 hx0 g hgBg
          omega
        · exact hbipartite Bg B1 hBg hB1 hlen2 hB1_len g hgBg y0 hy0
      -- Evaluate at last coordinate `g_last = ⟨m - 1, _⟩` where `vecFn u g_last = 0 = vecFn w g_last`!
      have hm_pos : 0 < m := by dsimp only [m]; omega
      let glast : Fin m := ⟨m - 1, by omega⟩
      have hlast_u : vecFn u glast = 0 := by dsimp only [vecFn, glast]; simp
      have hlast_w : vecFn w glast = 0 := by dsimp only [vecFn, glast]; simp
      have hy0_eq : vecFn u y0 = vecFn w y0 := by
        have h := hall_same glast; rw [hlast_u, hlast_w] at h; omega
      have hall_eq : ∀ g : Fin m, vecFn u g = vecFn w g := fun g => by
        have h := hall_same g; omega
      -- Therefore `u = w`, contradicting `huw_ne`!
      have hu_props := (mem_allVectors_iff (B + 1) (m - 1) u).mp hu
      have hw_props := (mem_allVectors_iff (B + 1) (m - 1) w).mp hw
      apply huw_ne
      apply List.ext_getElem (by omega)
      intro i hi1 hi2
      have him : i < m := by omega
      have heq := hall_eq ⟨i, him⟩
      dsimp only [vecFn] at heq
      have hilt : i < m - 1 := by omega
      simp only [hilt, ↓reduceIte] at heq
      have hget_u : u.getD i 0 = u[i]'hi1 := by unfold List.getD; rw [List.getElem?_eq_getElem hi1]; rfl
      have hget_w : w.getD i 0 = w[i]'hi2 := by unfold List.getD; rw [List.getElem?_eq_getElem hi2]; rfl
      rwa [hget_u, hget_w] at heq

/-! ## Section 2: Theorem F7b — Sparse Layered-Permutation Lower Bound (`(n)_r ≤ 2^d`, `n^r ≤ 2^(2d)`) -/

/-- Falling factorial `sparseFallingFact n r = n * (n - 1) * ... * (n - r + 1)`. -/
def sparseFallingFact (n : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => sparseFallingFact n r * (n - r)

private def prodIdx (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prodIdx f k * f k

private theorem prodIdx_falling (n r : Nat) : prodIdx (fun i => n - i) r = sparseFallingFact n r := by
  induction r with
  | zero => rfl
  | succ k ih => simp [prodIdx, sparseFallingFact, ih]

private theorem prodIdx_rev_falling (n r : Nat) (hrn : r ≤ n) :
    ∀ k ≤ r, prodIdx (fun i => n - r + 1 + i) k * sparseFallingFact n (r - k) = sparseFallingFact n r := by
  intro k
  induction k with
  | zero => intro _; simp [prodIdx]
  | succ k ih =>
    intro hkr
    have hprev := ih (by omega)
    have hsub : r - k = (r - (k + 1)) + 1 := by omega
    have hf : sparseFallingFact n (r - k) = sparseFallingFact n (r - (k + 1)) * (n - r + 1 + k) := by
      rw [hsub]
      change sparseFallingFact n (r - (k + 1)) * (n - (r - (k + 1))) = _
      congr 1; omega
    rw [hf] at hprev
    unfold prodIdx
    calc prodIdx (fun i => n - r + 1 + i) k * (n - r + 1 + k) * sparseFallingFact n (r - (k + 1))
      _ = prodIdx (fun i => n - r + 1 + i) k * (sparseFallingFact n (r - (k + 1)) * (n - r + 1 + k)) := by
            rw [Nat.mul_assoc, Nat.mul_comm (n - r + 1 + k)]
      _ = sparseFallingFact n r := hprev

private theorem prodIdx_mul (f g : Nat → Nat) (k : Nat) :
    prodIdx f k * prodIdx g k = prodIdx (fun i => f i * g i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prodIdx]
    calc (prodIdx f k * f k) * (prodIdx g k * g k)
      _ = (prodIdx f k * prodIdx g k) * (f k * g k) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (f k), ← Nat.mul_assoc]
      _ = prodIdx (fun i => f i * g i) k * (f k * g k) := by rw [ih]

private theorem prodIdx_le (f g : Nat → Nat) (k : Nat) (h : ∀ i < k, f i ≤ g i) :
    prodIdx f k ≤ prodIdx g k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [prodIdx]
    exact Nat.mul_le_mul (ih (fun i hi => h i (by omega))) (h k (Nat.lt_succ_self k))

private theorem prodIdx_const (c k : Nat) : prodIdx (fun _ => c) k = c ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prodIdx, ih, Nat.pow_succ]

/-- Explicit elementary falling-factorial bound: `n ^ r ≤ (sparseFallingFact n r) ^ 2` for all `r ≤ n`. -/
theorem fallingFact_sq_ge_pow {n r : Nat} (hrn : r ≤ n) : n ^ r ≤ (sparseFallingFact n r) ^ 2 := by
  have hrev := prodIdx_rev_falling n r hrn r (Nat.le_refl r)
  simp only [Nat.sub_self, sparseFallingFact, Nat.mul_one] at hrev
  have hsq : (sparseFallingFact n r) ^ 2 = prodIdx (fun i => (n - i) * (n - r + 1 + i)) r := by
    calc (sparseFallingFact n r) ^ 2
      _ = sparseFallingFact n r * sparseFallingFact n r := Nat.pow_two _
      _ = prodIdx (fun i => n - i) r * prodIdx (fun i => n - r + 1 + i) r := by
            rw [prodIdx_falling, hrev]
      _ = prodIdx (fun i => (n - i) * (n - r + 1 + i)) r := prodIdx_mul _ _ _
  rw [hsq, ← prodIdx_const n r]
  apply prodIdx_le; intro i hi
  -- `(n - i) * (n - r + 1 + i) ≥ n` because `(n - i) = (n - r) + (r - i)` and `n - r + 1 + i = (n - r) + (i + 1)`
  -- Even simpler: let `a = r - 1 - i`, `b = i`, `d = n - r`; then `(d + a + 1)*(d + b + 1) ≥ d + a + b + 1 = n`!
  let a := r - 1 - i
  let d := n - r
  have h1 : n - i = d + a + 1 := by dsimp only [a, d]; omega
  have h2 : n - r + 1 + i = d + i + 1 := by dsimp only [d]; omega
  have hn_eq : n = d + a + i + 1 := by dsimp only [a, d]; omega
  rw [h1, h2]
  calc n
    _ = d + a + i + 1 := hn_eq
    _ ≤ (d + a + 1) * (d + i) + (d + a + 1) * 1 := by
          have hge : i ≤ (d + a + 1) * (d + i) := by
            have := Nat.mul_le_mul (show 1 ≤ d + a + 1 by omega) (show i ≤ d + i by omega)
            omega
          omega
    _ = (d + a + 1) * (d + i + 1) := by rw [← Nat.mul_add]

/-- All length-`r` duplicate-free lists of elements in `{0, ..., n - 1}` (size `fallingFact n r`). -/
def injectionsList (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | r + 1 =>
    (injectionsList n r).flatMap (fun σ =>
      ((List.range n).filter (fun x => !decide (x ∈ σ))).map (fun x => σ ++ [x]))

private theorem filter_not_mem_len_s {L σ : List Nat} (hL : L.Nodup) (hσ : σ.Nodup)
    (hsub : ∀ x ∈ σ, x ∈ L) :
    (L.filter (fun x => !decide (x ∈ σ))).length = L.length - σ.length := by
  have hsp : ∀ (U : List Nat) (p : Nat → Bool), (U.filter p).length + (U.filter (fun x => !p x)).length = U.length := by
    intro U p
    induction U with
    | nil => rfl
    | cons a rest ih => simp only [List.filter_cons, List.length_cons]; cases p a <;> simp <;> omega
  have htot := hsp L (fun x => decide (x ∈ σ))
  have heq : (L.filter (fun x => decide (x ∈ σ))).length = σ.length := by
    have h1 := nodup_length_le_of_inj_map (L.filter (fun x => decide (x ∈ σ))) σ id
      (nodup_filter _ hL) (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (fun _ _ _ _ h => h)
    have h2 := nodup_length_le_of_inj_map σ (L.filter (fun x => decide (x ∈ σ))) id
      hσ (fun x hx => List.mem_filter.mpr ⟨hsub x hx, decide_eq_true hx⟩) (fun _ _ _ _ h => h)
    omega
  omega

private theorem injectionsList_props (n : Nat) : ∀ r,
    (∀ σ ∈ injectionsList n r, σ.length = r ∧ σ.Nodup ∧ ∀ x ∈ σ, x < n) ∧
    (injectionsList n r).length = sparseFallingFact n r ∧
    (injectionsList n r).Nodup := by
  intro r
  induction r with
  | zero =>
    refine ⟨fun σ hσ => ?_, rfl, by simp [injectionsList]⟩
    simp only [injectionsList, List.mem_singleton] at hσ; subst hσ
    exact ⟨rfl, List.nodup_nil, fun _ h => by cases h⟩
  | succ k ih =>
    rcases ih with ⟨hmem, hlen, hnd⟩
    have hmem_succ : ∀ τ ∈ injectionsList n (k + 1), τ.length = k + 1 ∧ τ.Nodup ∧ ∀ x ∈ τ, x < n := by
      intro τ hτ
      obtain ⟨σ, hσ, hτm⟩ := List.mem_flatMap.mp hτ
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hτm
      have hσp := hmem σ hσ
      have hxr := List.mem_range.mp (List.mem_filter.mp hx).1
      have hxnot : x ∉ σ := by simpa using (List.mem_filter.mp hx).2
      refine ⟨by simp [hσp.1], ?_, fun y hy => ?_⟩
      · rw [List.nodup_append]
        refine ⟨hσp.2.1, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb; intro hax; exact hxnot (hax ▸ ha)
      · rcases List.mem_append.mp hy with hy1 | hy2
        · exact hσp.2.2 y hy1
        · rw [List.mem_singleton] at hy2; subst hy2; exact hxr
    refine ⟨hmem_succ, ?_, ?_⟩
    · unfold injectionsList sparseFallingFact
      rw [flatMap_length_const_s (injectionsList n k) _ (n - k) (fun σ hσ => by
            have hσp := hmem σ hσ
            rw [List.length_map, filter_not_mem_len_s List.nodup_range hσp.2.1
                (fun x hx => List.mem_range.mpr (hσp.2.2 x hx)), List.length_range, hσp.1]),
          hlen]
    · unfold injectionsList
      apply nodup_flatMap_s (injectionsList n k) _ hnd
      · intro σ _
        have hflt : ((List.range n).filter (fun x => !decide (x ∈ σ))).Nodup := nodup_filter _ List.nodup_range
        have hmap : ∀ {U : List Nat}, U.Nodup → (U.map (fun x => σ ++ [x])).Nodup := by
          intro U hU
          induction U with
          | nil => exact List.nodup_nil
          | cons a rest iha =>
            rw [List.nodup_cons] at hU
            simp only [List.map_cons, List.nodup_cons, List.mem_map]
            refine ⟨?_, iha hU.2⟩
            rintro ⟨b, hb, heq⟩
            have hba : [b] = [a] := List.append_cancel_left heq
            injection hba with hba' _; exact hU.1 (hba' ▸ hb)
        exact hmap hflt
      · intro σ1 h1 σ2 h2 hne τ hτ1 hτ2
        obtain ⟨x1, _, rfl⟩ := List.mem_map.mp hτ1
        obtain ⟨x2, _, heq⟩ := List.mem_map.mp hτ2
        have hp1 := hmem σ1 h1
        have hp2 := hmem σ2 h2
        have hlen_eq : σ2.length = σ1.length := by omega
        have htake1 : (σ1 ++ [x1]).take σ1.length = σ1 := by
          induction σ1 with | nil => simp | cons a rest _ => simp
        have htake2 : (σ2 ++ [x2]).take σ2.length = σ2 := by
          induction σ2 with | nil => simp | cons a rest _ => simp
        have hσeq : σ1 = σ2 := by
          calc σ1 = (σ1 ++ [x1]).take σ1.length := htake1.symm
            _ = (σ2 ++ [x2]).take σ1.length := by rw [heq]
            _ = (σ2 ++ [x2]).take σ2.length := by rw [hlen_eq]
            _ = σ2 := htake2
        exact hne hσeq

/-- Opaque wrapper for `σ.getD q 0` so `simp` does not rewrite it to `σ[q]?.getD 0`. -/
def f7bTarget (σ : List Nat) (q : Nat) : Nat := σ.getD q 0

/-- Sparse layered-permutation valuation on `m = n + r` goods (`1 ≤ r < n`) for injection `σ`. -/
def f7bDeduct (r : Nat) (σ : List Nat) (i : Nat) : Nat :=
  sumNat ((List.range r).map (fun q => if f7bTarget σ q == i then 3 ^ q else 0))

def f7bVal (n r : Nat) (σ : List Nat) (g : Fin (n + r)) : Nat :=
  if g.val < n then 3 ^ (n + r) - f7bDeduct r σ g.val
  else 3 ^ (g.val - n)

private theorem geom_sum_three_s (k : Nat) :
    2 * sumNat ((List.range k).map (fun q => 3 ^ q)) + 1 = 3 ^ k := by
  induction k with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil, Nat.pow_succ]
    omega

private theorem sumNat_map_le_s {A : Type} (L : List A) (f g : A → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : sumNat (L.map f) ≤ sumNat (L.map g) := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [sumNat]; omega

private theorem f7bDeduct_le_all (r : Nat) (σ : List Nat) (i : Nat) :
    f7bDeduct r σ i ≤ sumNat ((List.range r).map (fun q => 3 ^ q)) := by
  unfold f7bDeduct
  apply sumNat_map_le_s; intro q _
  by_cases h : (f7bTarget σ q == i) = true <;> simp [h]

private theorem f7b_nonAnchor_sum_lt_half_V {n r : Nat} (hn : 2 ≤ n) :
    2 * sumNat ((List.range r).map (fun q => 3 ^ q)) + 1 < 3 ^ (n + r) := by
  have h1 := geom_sum_three_s r
  have hpow : 3 ^ r < 3 ^ (n + r) := Nat.pow_lt_pow_right (by omega : 1 < 3) (by omega)
  omega

private theorem f7b_anchor_gt_nonAnchors {n r : Nat} (hn : 2 ≤ n) (σ : List Nat)
    (g : Fin (n + r)) (hg : g.val < n) :
    sumNat ((List.range r).map (fun q => 3 ^ q)) < f7bVal n r σ g := by
  unfold f7bVal; simp only [hg, ↓reduceIte]
  have h1 := f7bDeduct_le_all r σ g.val
  have h2 := f7b_nonAnchor_sum_lt_half_V (r := r) hn
  omega

private theorem listNatVal_eq_range_sum_s {m : Nat} (v : Fin m → Nat) (B : List (Fin m)) (hBnd : B.Nodup) :
    listNatVal v B = sumNat ((List.range m).map (fun idx =>
      if h : idx < m then (if (⟨idx, h⟩ : Fin m) ∈ B then v ⟨idx, h⟩ else 0) else 0)) := by
  rw [listNatVal_sum_eq_subsetNatVal v B hBnd]
  have hall_get : ∀ (m k : Nat) (hk : k < m), (allFin m)[k]'(by rw [allFin_length]; exact hk) = ⟨k, hk⟩ := by
    intro m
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
      rw [htk, List.map_append, List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil,
          List.range_succ, List.map_append, List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil,
          ih (by omega), hall_get m k (by omega)]
      simp [show k < m by omega]
  have hfin := haux m (Nat.le_refl m)
  rwa [List.take_of_length_le (by rw [allFin_length]; exact Nat.le_refl m)] at hfin

private theorem sumNat_range_split_s (a b : Nat) (f : Nat → Nat) :
    sumNat ((List.range (a + b)).map f) =
      sumNat ((List.range a).map f) + sumNat ((List.range b).map (fun j => f (a + j))) := by
  induction b with
  | zero => simp [sumNat]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1, List.range_succ, List.map_append, List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil,
        List.range_succ, List.map_append, List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil, ih]
    omega

private theorem mem_of_mem_eraseOne_s {A : Type} [DecidableEq A] {a x : A} {L : List A}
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

private theorem two_mem_val_le_s {m : Nat} (v : Fin m → Nat) {M : List (Fin m)} (hM : M.Nodup)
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

private theorem f7b_one_anchor_per_bundle {n r k : Nat} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {σ : List Nat} {out : List (List (Fin (n + r)))}
    (hex : ExistentialKWitnessNat (f7bVal n r σ) n k out) :
    ∀ B ∈ out, ∃ i : Fin n,
      (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n r)⟩ : Fin (n + r)) ∈ B ∧
      ∀ j : Fin n, (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n r)⟩ : Fin (n + r)) ∈ B → j = i := by
  rcases hex with ⟨hlen, hpart, hnd, hwit⟩
  let ancFin : List (Fin (n + r)) := (allFin (n + r)).filter (fun g => decide (g.val < n))
  have hanc_mem : ∀ g : Fin (n + r), g ∈ ancFin ↔ g.val < n := fun g => by simp [ancFin, mem_allFin]
  have hanc_nd : ancFin.Nodup := nodup_filter _ (nodup_allFin (n + r))
  have hanc_len : ancFin.length = n := by
    have h1 := nodup_length_le_of_inj_map ancFin (List.range n) Fin.val hanc_nd
      (fun g hg => List.mem_range.mpr ((hanc_mem g).mp hg)) (fun _ _ _ _ h => Fin.ext h)
    have h2 := nodup_length_le_of_inj_map (List.range n) (ancFin.map Fin.val) id List.nodup_range
      (fun i hi => by
        have hlt := List.mem_range.mp hi
        exact List.mem_map.mpr ⟨⟨i, by omega⟩, (hanc_mem ⟨i, by omega⟩).mpr hlt, rfl⟩)
      (fun _ _ _ _ h => h)
    rw [List.length_range] at h1 h2; rw [List.length_map] at h2; omega
  have hsum_anc : sumNat (out.map (fun B => (B.filter (fun g => decide (g.val < n))).length)) = n := by
    have hcongr : ∀ B ∈ out, (B.filter (fun g => decide (g.val < n))).length = listNatVal (binVal ancFin) B := by
      intro B _; rw [listNatVal_binVal_eq_filter_len]; congr 1
      apply List.filter_congr; intro g _; simp [hanc_mem g]
    rw [sumNat_map_congr hcongr, sum_filter_partition_eq out ancFin hpart hanc_nd, hanc_len]
  have hno_zero : ∀ B ∈ out, 1 ≤ (B.filter (fun g => decide (g.val < n))).length := by
    intro B0 hB0
    apply Classical.byContradiction; intro h0
    have hB0_cnt : (B0.filter (fun g => decide (g.val < n))).length = 0 := by omega
    have hB0_no_anc : ∀ g ∈ B0, ¬(g.val < n) := fun g hg hlt => by
      have hm : g ∈ B0.filter (fun x => decide (x.val < n)) := List.mem_filter.mpr ⟨hg, decide_eq_true hlt⟩
      cases hf : B0.filter (fun x => decide (x.val < n)) with
      | nil => rw [hf] at hm; cases hm
      | cons _ _ => rw [hf] at hB0_cnt; simp at hB0_cnt
    have hB0_val_le : listNatVal (f7bVal n r σ) B0 ≤ sumNat ((List.range r).map (fun q => 3 ^ q)) := by
      rw [listNatVal_eq_range_sum_s (f7bVal n r σ) B0 (hnd B0 hB0), sumNat_range_split_s]
      have hpart1 : sumNat ((List.range n).map (fun idx =>
          if h : idx < n + r then (if (⟨idx, h⟩ : Fin (n + r)) ∈ B0 then f7bVal n r σ ⟨idx, h⟩ else 0) else 0)) = 0 := by
        have hz : ∀ idx ∈ List.range n,
            (if h : idx < n + r then (if (⟨idx, h⟩ : Fin (n + r)) ∈ B0 then f7bVal n r σ ⟨idx, h⟩ else 0) else 0) = 0 := by
          intro idx hidx
          have hlt := List.mem_range.mp hidx
          have hm' : idx < n + r := by omega
          simp only [hm', ↓reduceDIte]
          by_cases hmem : (⟨idx, hm'⟩ : Fin (n + r)) ∈ B0
          · exact False.elim (hB0_no_anc _ hmem hlt)
          · simp [hmem]
        rw [sumNat_map_congr hz, sumNat_map_const]; simp
      have hpart2 : sumNat ((List.range r).map (fun j =>
          if h : n + j < n + r then (if (⟨n + j, h⟩ : Fin (n + r)) ∈ B0 then f7bVal n r σ ⟨n + j, h⟩ else 0) else 0)) ≤
          sumNat ((List.range r).map (fun q => 3 ^ q)) := by
        apply sumNat_map_le_s; intro j hj
        have hjlt := List.mem_range.mp hj
        have hm' : n + j < n + r := by omega
        simp only [hm', ↓reduceDIte]
        by_cases hmem : (⟨n + j, hm'⟩ : Fin (n + r)) ∈ B0
        · simp only [hmem, ↓reduceIte]; unfold f7bVal; simp [show ¬(n + j < n) by omega]
        · simp [hmem]
      rw [hpart1]; omega
    have hex_ge2 : ∃ B1 ∈ out, 2 ≤ (B1.filter (fun g => decide (g.val < n))).length := by
      apply Classical.byContradiction; intro hno2
      have hle1 : ∀ B ∈ eraseOne B0 out, (B.filter (fun g => decide (g.val < n))).length ≤ 1 := by
        intro B hB
        have hBm : B ∈ out := mem_of_mem_eraseOne_s hB
        have : ¬(2 ≤ (B.filter (fun g => decide (g.val < n))).length) := fun h => hno2 ⟨B, hBm, h⟩
        omega
      have hsum_er : sumNat ((eraseOne B0 out).map (fun B => (B.filter (fun g => decide (g.val < n))).length)) ≤
          (eraseOne B0 out).length := by
        have h1 := sumNat_map_le_s (eraseOne B0 out) _ (fun _ => 1) hle1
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
      have hex_anc : ∃ g ∈ B1, g.val < n ∧ g ≠ w := by
        cases hf : B1.filter (fun x => decide (x.val < n)) with
        | nil => rw [hf] at hge2; simp at hge2
        | cons x rest =>
          cases rest with
          | nil => rw [hf] at hge2; simp at hge2
          | cons y _ =>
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
      have hgt := f7b_anchor_gt_nonAnchors (r := r) hn σ g hglt
      have htwo := two_mem_val_le_s (f7bVal n r σ) hB1_nd (hWsub w hw_mem) hgB1 (Ne.symm hgw)
      have hbd := hWef1 w hw_mem B0 hB0
      omega
  have hall_one : ∀ B ∈ out, (B.filter (fun g => decide (g.val < n))).length = 1 := by
    intro B hB
    have hsp := sumNat_map_eraseOne (fun X => (X.filter (fun g => decide (g.val < n))).length) hB
    have hge_er : (eraseOne B out).length ≤
        sumNat ((eraseOne B out).map (fun X => (X.filter (fun g => decide (g.val < n))).length)) := by
      have h1 := sumNat_map_le_s (eraseOne B out) (fun _ => 1) _ (fun X hX => hno_zero X (mem_of_mem_eraseOne_s hX))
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
      have hjm : (⟨j.val, by omega⟩ : Fin (n + r)) ∈ B.filter (fun x => decide (x.val < n)) :=
        List.mem_filter.mpr ⟨hj, decide_eq_true j.isLt⟩
      rw [hf, List.mem_singleton] at hjm
      exact Fin.ext (by have := congrArg Fin.val hjm; simpa using this)

private theorem f7b_bundle_val_identity {n r : Nat} (hn : 2 ≤ n)
    {σ : List Nat} {B : List (Fin (n + r))} (hBnd : B.Nodup)
    {i : Fin n} (hiB : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n r)⟩ : Fin (n + r)) ∈ B)
    (hi_uniq : ∀ j : Fin n, (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n r)⟩ : Fin (n + r)) ∈ B → j = i) :
    listNatVal (f7bVal n r σ) B +
      sumNat ((List.range r).map (fun q =>
        if hq : n + q < n + r then
          (if f7bTarget σ q == i.val && !decide ((⟨n + q, hq⟩ : Fin (n + r)) ∈ B) then 3 ^ q else 0)
        else 0)) =
    3 ^ (n + r) +
      sumNat ((List.range r).map (fun q =>
        if hq : n + q < n + r then
          (if !(f7bTarget σ q == i.val) && decide ((⟨n + q, hq⟩ : Fin (n + r)) ∈ B) then 3 ^ q else 0)
        else 0)) := by
  rw [listNatVal_eq_range_sum_s (f7bVal n r σ) B hBnd, sumNat_range_split_s]
  have hanc_sum : sumNat ((List.range n).map (fun idx =>
      if h : idx < n + r then (if (⟨idx, h⟩ : Fin (n + r)) ∈ B then f7bVal n r σ ⟨idx, h⟩ else 0) else 0)) =
      3 ^ (n + r) - f7bDeduct r σ i.val := by
    have hsp := sumNat_map_eraseOne (fun idx =>
      if h : idx < n + r then (if (⟨idx, h⟩ : Fin (n + r)) ∈ B then f7bVal n r σ ⟨idx, h⟩ else 0) else 0)
      (List.mem_range.mpr i.isLt)
    have hrest0 : ∀ idx ∈ eraseOne i.val (List.range n),
        (if h : idx < n + r then (if (⟨idx, h⟩ : Fin (n + r)) ∈ B then f7bVal n r σ ⟨idx, h⟩ else 0) else 0) = 0 := by
      intro idx hidx
      have hm_er := (mem_eraseOne_iff List.nodup_range).mp hidx
      have hlt := List.mem_range.mp hm_er.1
      have hm' : idx < n + r := by omega
      simp only [hm', ↓reduceDIte]
      by_cases hmem : (⟨idx, hm'⟩ : Fin (n + r)) ∈ B
      · have heq := hi_uniq ⟨idx, hlt⟩ hmem
        exact False.elim (hm_er.2 (congrArg Fin.val heq))
      · simp [hmem]
    rw [sumNat_map_congr hrest0, sumNat_map_const] at hsp
    simp only [Nat.mul_zero, Nat.zero_add] at hsp
    rw [← hsp]
    have him : i.val < n + r := by omega
    simp only [him, ↓reduceDIte, hiB, ↓reduceIte, f7bVal, i.isLt]
  rw [hanc_sum]
  have hded_le : f7bDeduct r σ i.val ≤ 3 ^ (n + r) := by
    have h1 := f7bDeduct_le_all r σ i.val
    have h2 := f7b_nonAnchor_sum_lt_half_V (r := r) hn; omega
  have hadd : ∀ (L : List Nat) (f g : Nat → Nat),
      sumNat (L.map (fun x => f x + g x)) = sumNat (L.map f) + sumNat (L.map g) := by
    intro L f g
    induction L with | nil => rfl | cons a rest ih => simp [sumNat, ih]; omega
  have hcomb :
      sumNat ((List.range r).map (fun q =>
        if h : n + q < n + r then (if (⟨n + q, h⟩ : Fin (n + r)) ∈ B then f7bVal n r σ ⟨n + q, h⟩ else 0) else 0)) +
      sumNat ((List.range r).map (fun q =>
        if hq : n + q < n + r then
          (if f7bTarget σ q == i.val && !decide ((⟨n + q, hq⟩ : Fin (n + r)) ∈ B) then 3 ^ q else 0)
        else 0)) =
      f7bDeduct r σ i.val +
      sumNat ((List.range r).map (fun q =>
        if hq : n + q < n + r then
          (if !(f7bTarget σ q == i.val) && decide ((⟨n + q, hq⟩ : Fin (n + r)) ∈ B) then 3 ^ q else 0)
        else 0)) := by
    unfold f7bDeduct
    rw [← hadd, ← hadd]
    apply sumNat_map_congr; intro q hq
    have hqlt := List.mem_range.mp hq
    have hqm : n + q < n + r := by omega
    have hqn : ¬(n + q < n) := by omega
    simp only [hqm, ↓reduceDIte, f7bVal, hqn, ↓reduceIte, Nat.add_sub_cancel_left]
    by_cases ht : (f7bTarget σ q == i.val) = true <;>
    by_cases hm : (⟨n + q, hqm⟩ : Fin (n + r)) ∈ B <;> simp [ht, hm]
  omega

private theorem nodup_getElem_inj_s {A : Type} {L : List A} (hnd : L.Nodup)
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

private theorem exists_max_nat_s (N : Nat) (P : Nat → Prop)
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

/-- **F7b Unique Support Projection Lemma**:
    For `n ≥ 2`, `1 ≤ r < n`, `k ≥ 3`, and `σ ∈ injectionsList n r`, every existential
    `k`-witness EF1 allocation under `f7bVal n r σ` places every non-anchor `n + q` (`q < r`)
    in the SAME bundle as its target anchor `σ.getD q 0`. -/
theorem f7b_unique_projection {n r k : Nat}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (_hrn : r < n) (hk : 3 ≤ k)
    {σ : List Nat} (hσ : σ ∈ injectionsList n r)
    {out : List (List (Fin (n + r)))} (hex : ExistentialKWitnessNat (f7bVal n r σ) n k out) :
    ∀ (q : Nat) (hq : q < r) (B : List (Fin (n + r))), B ∈ out →
      (⟨n + q, by omega⟩ : Fin (n + r)) ∈ B →
      (⟨f7bTarget σ q, by
        have hsp := (injectionsList_props n r).1 σ hσ
        have hql : q < σ.length := by omega
        have hget : f7bTarget σ q = σ[q]'hql := by unfold f7bTarget List.getD; rw [List.getElem?_eq_getElem hql]; rfl
        rw [hget]; have := hsp.2.2 _ (List.getElem_mem hql); omega⟩ : Fin (n + r)) ∈ B := by
  have hsp := (injectionsList_props n r).1 σ hσ
  have ht_lt : ∀ q < r, f7bTarget σ q < n := fun q hq => by
    have hql : q < σ.length := by omega
    have hget : f7bTarget σ q = σ[q]'hql := by unfold f7bTarget List.getD; rw [List.getElem?_eq_getElem hql]; rfl
    rw [hget]; exact hsp.2.2 _ (List.getElem_mem hql)
  have hanc := f7b_one_anchor_per_bundle hn (by omega) hex
  rcases hex with ⟨hlen, hpart, hnd, hwit⟩
  have hmem_er : ∀ (L : List (List (Fin (n + r)))) (B1 B2 : List (Fin (n + r))),
      B1 ∈ L → B2 ∈ L → B1 ≠ B2 → B2 ∈ eraseOne B1 L := by
    intro L B1 B2 h1 h2 hne
    induction L with
    | nil => cases h2
    | cons z zs ih =>
      unfold eraseOne
      by_cases hzb : z = B1
      · subst hzb; cases h2 with | head => exact False.elim (hne rfl) | tail _ hr => simp only [↓reduceIte]; exact hr
      · simp only [hzb, ↓reduceIte, List.mem_cons]
        cases h2 with
        | head => exact Or.inl rfl
        | tail _ hr => exact Or.inr (ih (by cases h1 with | head => exact False.elim (hzb rfl) | tail _ h => exact h) hr)
  -- Unique bundle helper
  have huniqB : (∀ g : Fin (n + r), ∃ B ∈ out, g ∈ B) ∧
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
      have h2' : B2 ∈ eraseOne B1 out := hmem_er out B1 B2 h1 h2 hne
      have hsp2 := sumNat_map_eraseOne (countIn g) h2'
      have c1 := mem_iff_countIn_pos.mp hg1
      have c2 := mem_iff_countIn_pos.mp hg2
      have hp := hpart g; omega
  apply Classical.byContradiction; intro hnot
  have hex_mis : ∃ q, ∃ hq : q < r,
      ∃ B ∈ out, (⟨n + q, by omega⟩ : Fin (n + r)) ∈ B ∧
        (⟨f7bTarget σ q, by have := ht_lt q hq; omega⟩ : Fin (n + r)) ∉ B := by
    apply Classical.byContradiction; intro hno
    exact hnot (fun q hq B hB hqB => Classical.byContradiction (fun hnt => hno ⟨q, hq, B, hB, hqB, hnt⟩))
  let MisP : Nat → Prop := fun q =>
    if hq : q < r then
      ∃ B ∈ out, (⟨n + q, by omega⟩ : Fin (n + r)) ∈ B ∧
        (⟨f7bTarget σ q, by have := ht_lt q hq; omega⟩ : Fin (n + r)) ∉ B
    else False
  have hex_misP : ∃ q < r, MisP q := by
    obtain ⟨q, hq, B, hB, hqB, hnt⟩ := hex_mis
    exact ⟨q, hq, by dsimp only [MisP]; simp only [hq, ↓reduceDIte]; exact ⟨B, hB, hqB, hnt⟩⟩
  obtain ⟨qstar, hqstar, hmis_star, hmax_star⟩ := exists_max_nat_s r MisP hex_misP
  dsimp only [MisP] at hmis_star; simp only [hqstar, ↓reduceDIte] at hmis_star
  obtain ⟨Bh, hBh, hqstar_Bh, hnotT_Bh⟩ := hmis_star
  obtain ⟨ih, hih_Bh, hih_uniq⟩ := hanc Bh hBh
  have hlt_star : f7bTarget σ qstar < n := ht_lt qstar hqstar
  let il : Fin n := ⟨f7bTarget σ qstar, hlt_star⟩
  have hih_ne_il : ih ≠ il := fun heq => hnotT_Bh (by
    have hval : (⟨ih.val, by omega⟩ : Fin (n + r)) = ⟨f7bTarget σ qstar, by omega⟩ :=
      Fin.ext (show ih.val = f7bTarget σ qstar from congrArg Fin.val heq)
    exact hval ▸ hih_Bh)
  obtain ⟨Bl, hBl, hil_Bl⟩ := huniqB.1 ⟨il.val, by omega⟩
  obtain ⟨il', hil'_Bl, hil'_uniq⟩ := hanc Bl hBl
  have hil_eq : il = il' := hil'_uniq il hil_Bl
  subst hil_eq
  have hBh_ne_Bl : Bh ≠ Bl := fun heq => hnotT_Bh (heq ▸ hil_Bl)
  have hqstar_not_Bl : (⟨n + qstar, by omega⟩ : Fin (n + r)) ∉ Bl := fun hm =>
    hBh_ne_Bl (huniqB.2 _ Bh Bl hBh hBl hqstar_Bh hm)
  have hall_above_ok : ∀ q (hq : q < r), qstar < q →
      ∀ B ∈ out, ∀ i : Fin n, (⟨i.val, by omega⟩ : Fin (n + r)) ∈ B →
        ((⟨n + q, by omega⟩ : Fin (n + r)) ∈ B ↔ f7bTarget σ q = i.val) := by
    intro q hq hgt B hB i hiB
    have hnot_mis := hmax_star q hgt hq
    dsimp only [MisP] at hnot_mis; simp only [hq, ↓reduceDIte] at hnot_mis
    have htq : f7bTarget σ q < n := ht_lt q hq
    constructor
    · intro hqB
      have htgB : (⟨f7bTarget σ q, by omega⟩ : Fin (n + r)) ∈ B :=
        Classical.byContradiction (fun hnt => hnot_mis ⟨B, hB, hqB, hnt⟩)
      obtain ⟨j, _, hj_uniq⟩ := hanc B hB
      have h1 := hj_uniq i hiB
      have h2 := hj_uniq ⟨f7bTarget σ q, htq⟩ htgB
      exact congrArg Fin.val (h2.trans h1.symm)
    · intro hteq
      obtain ⟨Bq, hBq, hqBq⟩ := huniqB.1 ⟨n + q, by omega⟩
      have htgBq : (⟨f7bTarget σ q, by omega⟩ : Fin (n + r)) ∈ Bq :=
        Classical.byContradiction (fun hnt => hnot_mis ⟨Bq, hBq, hqBq, hnt⟩)
      have hiBq : (⟨i.val, by omega⟩ : Fin (n + r)) ∈ Bq := by
        have heq_f : (⟨i.val, by omega⟩ : Fin (n + r)) = ⟨f7bTarget σ q, by omega⟩ := Fin.ext hteq.symm
        rw [heq_f]; exact htgBq
      exact (huniqB.2 _ Bq B hBq hB hiBq hiB) ▸ hqBq
  let R := sumNat ((List.range qstar).map (fun q => 3 ^ q))
  have hR_eq : 2 * R + 1 = 3 ^ qstar := geom_sum_three_s qstar
  have hid_h := f7b_bundle_val_identity (σ := σ) hn (hnd Bh hBh) hih_Bh hih_uniq
  have hid_l := f7b_bundle_val_identity (σ := σ) hn (hnd Bl hBl) hil_Bl hil'_uniq
  have hle_R : ∀ (p : Nat → Bool), (∀ q < r, qstar ≤ q → p q = false) →
      sumNat ((List.range r).map (fun q => if p q then 3 ^ q else 0)) ≤ R := by
    intro p hp
    have hsp_r : r = qstar + (r - qstar) := by omega
    have hrng : List.range r = List.range (qstar + (r - qstar)) := congrArg List.range hsp_r
    rw [hrng, sumNat_range_split_s]
    have h2 : sumNat ((List.range (r - qstar)).map (fun j => if p (qstar + j) then 3 ^ (qstar + j) else 0)) = 0 := by
      have hz : ∀ j ∈ List.range (r - qstar), (if p (qstar + j) then 3 ^ (qstar + j) else 0) = 0 := by
        intro j hj; have := List.mem_range.mp hj; rw [hp (qstar + j) (by omega) (by omega)]; rfl
      rw [sumNat_map_congr hz, sumNat_map_const]; simp
    rw [h2, Nat.add_zero]
    apply sumNat_map_le_s; intro q _; cases p q <;> simp
  have hge_w : ∀ (p : Nat → Bool), p qstar = true →
      3 ^ qstar ≤ sumNat ((List.range r).map (fun q => if p q then 3 ^ q else 0)) := by
    intro p hp
    have hle := le_sumNat_of_mem (fun q => if p q then 3 ^ q else 0) (List.mem_range.mpr hqstar)
    simpa [hp] using hle
  have hcongr_pred : ∀ (P : Nat → Bool) (F : Nat → Nat),
      (∀ q < r, F q = if P q then 3 ^ q else 0) →
      sumNat ((List.range r).map F) = sumNat ((List.range r).map (fun q => if P q then 3 ^ q else 0)) := by
    intro P F hF; apply sumNat_map_congr; intro q hq; exact hF q (List.mem_range.mp hq)
  have hBh_lost_le : sumNat ((List.range r).map (fun q =>
      if hq : n + q < n + r then (if f7bTarget σ q == ih.val && !decide ((⟨n + q, hq⟩ : Fin (n + r)) ∈ Bh) then 3 ^ q else 0) else 0)) ≤ R := by
    let P : Nat → Bool := fun q => if hq : n + q < n + r then f7bTarget σ q == ih.val && !decide ((⟨n + q, hq⟩ : Fin (n + r)) ∈ Bh) else false
    rw [hcongr_pred P _ (fun q hq => by dsimp only [P]; simp only [show n + q < n + r by omega, ↓reduceDIte])]
    apply hle_R; intro q hq hge
    dsimp only [P]; simp only [show n + q < n + r by omega, ↓reduceDIte]
    by_cases hgt : qstar < q
    · by_cases ht : f7bTarget σ q = ih.val
      · have hm := (hall_above_ok q hq hgt Bh hBh ih hih_Bh).mpr ht; simp [ht, hm]
      · simp [ht]
    · have heq : q = qstar := by omega
      have hne : f7bTarget σ q ≠ ih.val := by rw [heq]; exact fun h => hih_ne_il (Fin.ext h.symm)
      simp [hne]
  have hBh_gain_ge : 3 ^ qstar ≤ sumNat ((List.range r).map (fun q =>
      if hq : n + q < n + r then (if !(f7bTarget σ q == ih.val) && decide ((⟨n + q, hq⟩ : Fin (n + r)) ∈ Bh) then 3 ^ q else 0) else 0)) := by
    let P : Nat → Bool := fun q => if hq : n + q < n + r then !(f7bTarget σ q == ih.val) && decide ((⟨n + q, hq⟩ : Fin (n + r)) ∈ Bh) else false
    rw [hcongr_pred P _ (fun q hq => by dsimp only [P]; simp only [show n + q < n + r by omega, ↓reduceDIte])]
    apply hge_w; dsimp only [P]; simp only [show n + qstar < n + r by omega, ↓reduceDIte]
    have hne : f7bTarget σ qstar ≠ ih.val := fun h => hih_ne_il (Fin.ext h.symm)
    simp [hne, hqstar_Bh]
  have hBl_lost_ge : 3 ^ qstar ≤ sumNat ((List.range r).map (fun q =>
      if hq : n + q < n + r then (if f7bTarget σ q == il.val && !decide ((⟨n + q, hq⟩ : Fin (n + r)) ∈ Bl) then 3 ^ q else 0) else 0)) := by
    let P : Nat → Bool := fun q => if hq : n + q < n + r then f7bTarget σ q == il.val && !decide ((⟨n + q, hq⟩ : Fin (n + r)) ∈ Bl) else false
    rw [hcongr_pred P _ (fun q hq => by dsimp only [P]; simp only [show n + q < n + r by omega, ↓reduceDIte])]
    apply hge_w; dsimp only [P]; simp only [show n + qstar < n + r by omega, ↓reduceDIte]
    simp [il, hqstar_not_Bl]
  have hBl_gain_le : sumNat ((List.range r).map (fun q =>
      if hq : n + q < n + r then (if !(f7bTarget σ q == il.val) && decide ((⟨n + q, hq⟩ : Fin (n + r)) ∈ Bl) then 3 ^ q else 0) else 0)) ≤ R := by
    let P : Nat → Bool := fun q => if hq : n + q < n + r then !(f7bTarget σ q == il.val) && decide ((⟨n + q, hq⟩ : Fin (n + r)) ∈ Bl) else false
    rw [hcongr_pred P _ (fun q hq => by dsimp only [P]; simp only [show n + q < n + r by omega, ↓reduceDIte])]
    apply hle_R; intro q hq hge
    dsimp only [P]; simp only [show n + q < n + r by omega, ↓reduceDIte]
    by_cases hgt : qstar < q
    · by_cases hm : (⟨n + q, by omega⟩ : Fin (n + r)) ∈ Bl
      · have ht := (hall_above_ok q hq hgt Bl hBl il hil_Bl).mp hm; simp [ht, hm]
      · simp [hm]
    · have heq : q = qstar := by omega
      have hteq : f7bTarget σ q = il.val := by rw [heq]
      simp [hteq]
  have hgap : listNatVal (f7bVal n r σ) Bl + 3 ^ qstar + 1 ≤ listNatVal (f7bVal n r σ) Bh := by omega
  obtain ⟨W, hWnd, hWsub, hWlen, hWef1⟩ := hwit Bh hBh
  have hW_gt : ∀ x ∈ W, 3 ^ qstar + 1 ≤ f7bVal n r σ x := fun x hx => by
    have := hWef1 x hx Bl hBl; omega
  let gstar : Fin (n + r) := ⟨n + qstar, by omega⟩
  have hgstar_not_W : gstar ∉ W := by
    intro hm; have hgt := hW_gt gstar hm
    have hvg : f7bVal n r σ gstar = 3 ^ qstar := by
      unfold f7bVal; dsimp only [gstar]; simp [show ¬(n + qstar < n) by omega]
    omega
  have hW_lt_Bh : W.length < Bh.length := by
    have hd : (gstar :: W).Nodup := List.nodup_cons.mpr ⟨hgstar_not_W, hWnd⟩
    have hle := nodup_length_le_of_inj_map (gstar :: W) Bh id hd (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hqstar_Bh
      · exact hWsub x hx') (fun _ _ _ _ h => h)
    rw [List.length_cons] at hle; omega
  -- Every `x ∈ W` lies in `tgtList = ih.val :: [n + q | f7bTarget σ q == ih.val]`, which has length ≤ 2 (since σ is Nodup)!
  let tgtList : List Nat := ih.val :: ((List.range r).filter (fun q => f7bTarget σ q == ih.val)).map (fun q => n + q)
  have hfilt_le1 : ((List.range r).filter (fun q => f7bTarget σ q == ih.val)).length ≤ 1 := by
    let filt := (List.range r).filter (fun q => f7bTarget σ q == ih.val)
    show filt.length ≤ 1
    cases hf : filt with
    | nil => simp
    | cons q1 rest =>
      cases rest with
      | nil => simp
      | cons q2 _ =>
        exfalso
        have hnd_f : filt.Nodup := nodup_filter _ List.nodup_range
        rw [hf, List.nodup_cons] at hnd_f
        have hne : q1 ≠ q2 := fun h => hnd_f.1 (h ▸ List.mem_cons_self ..)
        have hm1 : q1 ∈ filt := by rw [hf]; exact List.mem_cons_self ..
        have hm2 : q2 ∈ filt := by rw [hf]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        have hq1 : q1 < r := List.mem_range.mp (List.mem_filter.mp hm1).1
        have hq2 : q2 < r := List.mem_range.mp (List.mem_filter.mp hm2).1
        have he1 : f7bTarget σ q1 = ih.val := beq_iff_eq.mp (List.mem_filter.mp hm1).2
        have he2 : f7bTarget σ q2 = ih.val := beq_iff_eq.mp (List.mem_filter.mp hm2).2
        have hg1 : f7bTarget σ q1 = σ[q1]'(by omega) := by
          unfold f7bTarget List.getD; rw [List.getElem?_eq_getElem (by omega : q1 < σ.length)]; rfl
        have hg2 : f7bTarget σ q2 = σ[q2]'(by omega) := by
          unfold f7bTarget List.getD; rw [List.getElem?_eq_getElem (by omega : q2 < σ.length)]; rfl
        rw [hg1] at he1; rw [hg2] at he2
        exact hne (nodup_getElem_inj_s hsp.2.1 (by omega) (by omega) (he1.trans he2.symm))
  have htgt_len : tgtList.length ≤ 2 := by dsimp only [tgtList]; rw [List.length_cons, List.length_map]; omega
  have hW_in_tgt : ∀ x ∈ W, x.val ∈ tgtList := by
    intro x hx
    have hvx := hW_gt x hx
    have hxBh := hWsub x hx
    by_cases hx_anc : x.val < n
    · have hval : x.val = ih.val := congrArg Fin.val (hih_uniq ⟨x.val, hx_anc⟩ hxBh)
      dsimp only [tgtList]; rw [hval]; exact List.mem_cons_self ..
    · have hv_eq : f7bVal n r σ x = 3 ^ (x.val - n) := by unfold f7bVal; simp [hx_anc]
      rw [hv_eq] at hvx
      have hq_gt : qstar < x.val - n := by
        apply Classical.byContradiction; intro hle
        have hp := Nat.pow_le_pow_right (by omega : 0 < 3) (show x.val - n ≤ qstar by omega)
        omega
      have hq_lt : x.val - n < r := by omega
      have hx_eq : (⟨n + (x.val - n), by omega⟩ : Fin (n + r)) = x := Fin.ext (by dsimp only; omega)
      have hteq : f7bTarget σ (x.val - n) = ih.val :=
        (hall_above_ok (x.val - n) hq_lt hq_gt Bh hBh ih hih_Bh).mp (hx_eq.symm ▸ hxBh)
      dsimp only [tgtList]
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      exact ⟨x.val - n, List.mem_filter.mpr ⟨List.mem_range.mpr hq_lt, beq_iff_eq.mpr hteq⟩, by omega⟩
  have hW_le2 : W.length ≤ 2 := Nat.le_trans
    (nodup_length_le_of_inj_map W tgtList Fin.val hWnd hW_in_tgt (fun _ _ _ _ heq => Fin.ext heq))
    htgt_len
  omega

/-- **Theorem F7b (Sparse Layered-Permutation Lower Bound)**:
    For all `n ≥ 2`, `1 ≤ r < n`, and `k ≥ 3`, every deterministic comparison decision tree `T`
    computing existential (or certified) `k`-witness EF1 on `m = n + r` goods satisfies
      `sparseFallingFact n r ≤ 2 ^ (orderedTreeDepth T)`. -/
theorem f7b_sparse_permutation_bound {n r k : Nat}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r < n) (hk : 3 ≤ k)
    (T : OrderedAllocTree n (n + r))
    (hT : ∀ v : Fin (n + r) → Nat, ExistentialKWitnessNat v n k (evalOrderedTree v T)) :
    sparseFallingFact n r ≤ 2 ^ (orderedTreeDepth T) := by
  have hmap_mem : ∀ σ ∈ injectionsList n r, evalOrderedTree (f7bVal n r σ) T ∈ orderedTreeLeaves T :=
    fun σ _ => evalOrderedTree_mem_leaves (f7bVal n r σ) T
  have hmap_inj : ∀ σ1 ∈ injectionsList n r, ∀ σ2 ∈ injectionsList n r,
      evalOrderedTree (f7bVal n r σ1) T = evalOrderedTree (f7bVal n r σ2) T → σ1 = σ2 := by
    intro σ1 h1 σ2 h2 heq
    have hp1 := (injectionsList_props n r).1 σ1 h1
    have hp2 := (injectionsList_props n r).1 σ2 h2
    have hT1 := hT (f7bVal n r σ1)
    have hT2 := hT (f7bVal n r σ2)
    rw [← heq] at hT2
    let out := evalOrderedTree (f7bVal n r σ1) T
    have hanc1 := f7b_one_anchor_per_bundle hn (by omega) hT1
    apply List.ext_getElem (by omega)
    intro q hq1 hq2
    have hqr : q < r := by omega
    -- Find bundle B ∈ out containing `⟨n + q, _⟩`
    have hexB : ∃ B ∈ out, (⟨n + q, by omega⟩ : Fin (n + r)) ∈ B := by
      have hp := hT1.2.1 ⟨n + q, by omega⟩
      apply Classical.byContradiction; intro hno
      have h0 : ∀ B ∈ out, countIn (⟨n + q, by omega⟩ : Fin (n + r)) B = 0 := fun B hB =>
        Classical.byContradiction (fun hne => hno ⟨B, hB, mem_iff_countIn_pos.mpr (by omega)⟩)
      rw [sumNat_map_congr h0, sumNat_map_const] at hp; simp at hp
    obtain ⟨B, hB, hqB⟩ := hexB
    have ht1 := f7b_unique_projection hn hr1 hrn hk h1 hT1 q hqr B hB hqB
    have ht2 := f7b_unique_projection hn hr1 hrn hk h2 hT2 q hqr B hB hqB
    have hg1 : f7bTarget σ1 q = σ1[q]'hq1 := by unfold f7bTarget List.getD; rw [List.getElem?_eq_getElem hq1]; rfl
    have hg2 : f7bTarget σ2 q = σ2[q]'hq2 := by unfold f7bTarget List.getD; rw [List.getElem?_eq_getElem hq2]; rfl
    obtain ⟨a, _, ha_uniq⟩ := hanc1 B hB
    have h1lt : σ1[q]'hq1 < n := hp1.2.2 _ (List.getElem_mem hq1)
    have h2lt : σ2[q]'hq2 < n := hp2.2.2 _ (List.getElem_mem hq2)
    have he1 : (⟨σ1[q]'hq1, h1lt⟩ : Fin n) = a := ha_uniq ⟨σ1[q]'hq1, h1lt⟩ (by simpa [hg1] using ht1)
    have he2 : (⟨σ2[q]'hq2, h2lt⟩ : Fin n) = a := ha_uniq ⟨σ2[q]'hq2, h2lt⟩ (by simpa [hg2] using ht2)
    exact congrArg Fin.val (he1.trans he2.symm)
  have hle := nodup_length_le_of_inj_map (injectionsList n r) (orderedTreeLeaves T)
    (fun σ => evalOrderedTree (f7bVal n r σ) T) (injectionsList_props n r).2.2 hmap_mem hmap_inj
  rw [(injectionsList_props n r).2.1] at hle
  exact Nat.le_trans hle (orderedTreeLeaves_length_le_pow T)

/-- **Explicit Power Form of Theorem F7b**: `n ^ r ≤ 2 ^ (2 * orderedTreeDepth T)`,
    i.e., `d ≥ (r / 2) * log₂ n`. -/
theorem f7b_sparse_pow_bound {n r k : Nat}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r < n) (hk : 3 ≤ k)
    (T : OrderedAllocTree n (n + r))
    (hT : ∀ v : Fin (n + r) → Nat, ExistentialKWitnessNat v n k (evalOrderedTree v T)) :
    n ^ r ≤ 2 ^ (2 * orderedTreeDepth T) := by
  have h1 := f7b_sparse_permutation_bound hn hr1 hrn hk T hT
  have hsq := Nat.pow_le_pow_left h1 2
  rw [← Nat.pow_mul, Nat.mul_comm (orderedTreeDepth T) 2] at hsq
  exact Nat.le_trans (fallingFact_sq_ge_pow (by omega)) hsq

#print axioms f7a_sparse_linear_lower_bound
#print axioms fallingFact_sq_ge_pow
#print axioms f7b_unique_projection
#print axioms f7b_sparse_permutation_bound
#print axioms f7b_sparse_pow_bound

end EFXQuery
