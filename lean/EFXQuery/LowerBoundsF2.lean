/-
  EFXQuery.LowerBoundsF2: Formalized Stirling Joint Lower Bound F2 (Lean 4.35.0-rc2).

  Proves Theorem F2 (`f2_stirling_joint_lower_bound`, zero `sorry`, standard axioms only):
    For ALL `m ≥ n ≥ 2`, `k ≥ 1`, `n ≤ s ≤ min m (n + k - 1)`, and `r` with `s * 2 ^ r ≤ m`,
    ANY deterministic comparison decision tree `T` solving even existential (uncertified)
    `k`-witness EF1 satisfies:
      `stirling2 s n * 2 ^ r ≤ 2 ^ (orderedTreeDepth T)`.

  Uses our simplified direct base-3 unique EFX forcing valuation on all `S(s, n)` unlabeled
  `n`-block partitions of a size-`s` positive support `P` (no LPT ordering or permutation needed).
-/

import EFXQuery.LowerBoundsF1F3

namespace EFXQuery

/-! ## Section 1: Stirling Numbers `S(s, n)` & Restricted Growth Functions (RGF) -/

def stirling2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | s + 1, n + 1 => stirling2 s n + (n + 1) * stirling2 s (n + 1)

def rgfLists : (s n : Nat) → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => []
  | s + 1, n + 1 =>
    (rgfLists s n).map (fun L => L ++ [n]) ++
    ((List.range (n + 1)).flatMap (fun c => (rgfLists s (n + 1)).map (fun L => L ++ [c])))

private theorem flatMap_length_const {A B : Type} (xs : List A) (f : A → List B) (c : Nat)
    (h : ∀ x ∈ xs, (f x).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    omega

theorem rgfLists_length (s n : Nat) : (rgfLists s n).length = stirling2 s n := by
  induction s generalizing n with
  | zero => cases n <;> rfl
  | succ s ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [rgfLists, stirling2, List.length_append, List.length_map, ih]
      have hfm := flatMap_length_const (List.range (n + 1))
        (fun c => (rgfLists s (n + 1)).map (fun L => L ++ [c]))
        (stirling2 s (n + 1)) (fun _ _ => by simp [ih])
      rw [hfm, List.length_range]

theorem rgfLists_props {s n : Nat} {L : List Nat} (hL : L ∈ rgfLists s n) :
    L.length = s ∧ (∀ c ∈ L, c < n) ∧ (∀ c < n, c ∈ L) := by
  induction s generalizing n L with
  | zero =>
    cases n with
    | zero => simp [rgfLists] at hL; subst hL; exact ⟨rfl, (fun _ h => nomatch h), (fun _ h => by omega)⟩
    | succ _ => simp [rgfLists] at hL
  | succ s ih =>
    cases n with
    | zero => simp [rgfLists] at hL
    | succ n =>
      simp only [rgfLists, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hL
      rcases hL with ⟨L', hL', rfl⟩ | ⟨c, hc, L', hL', rfl⟩
      · rcases ih hL' with ⟨hl, hlt, hsurj⟩
        refine ⟨by simp [hl], ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx' | hx'
          · have := hlt x hx'; omega
          · simp at hx'; omega
        · intro x hx
          by_cases hxn : x < n
          · exact List.mem_append_left _ (hsurj x hxn)
          · have : x = n := by omega
            subst this; exact List.mem_append_right _ (by simp)
      · rcases ih hL' with ⟨hl, hlt, hsurj⟩
        refine ⟨by simp [hl], ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx' | hx'
          · exact hlt x hx'
          · simp at hx'; omega
        · intro x hx
          exact List.mem_append_left _ (hsurj x hx)

theorem rgfLists_eq_of_same_equiv {s n : Nat} {L1 L2 : List Nat}
    (h1 : L1 ∈ rgfLists s n) (h2 : L2 ∈ rgfLists s n)
    (heq : ∀ (i j : Nat) (hi1 : i < L1.length) (hj1 : j < L1.length)
             (hi2 : i < L2.length) (hj2 : j < L2.length),
      L1[i]'hi1 = L1[j]'hj1 ↔ L2[i]'hi2 = L2[j]'hj2) :
    L1 = L2 := by
  induction s generalizing n L1 L2 with
  | zero =>
    cases n with
    | zero => simp [rgfLists] at h1 h2; rw [h1, h2]
    | succ _ => simp [rgfLists] at h1
  | succ s ih =>
    cases n with
    | zero => simp [rgfLists] at h1
    | succ n =>
      simp only [rgfLists, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at h1 h2
      rcases h1 with ⟨A, hA, rfl⟩ | ⟨c1, hc1, A, hA, rfl⟩ <;>
      rcases h2 with ⟨B, hB, rfl⟩ | ⟨c2, hc2, B, hB, rfl⟩
      · have hAB : A = B := ih hA hB (fun i j hi1 hj1 hi2 hj2 => by
          have h := heq i j (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
          simpa [List.getElem_append_left hi1, List.getElem_append_left hj1,
                 List.getElem_append_left hi2, List.getElem_append_left hj2] using h)
        rw [hAB]
      · exfalso
        have hAp := rgfLists_props hA; have hBp := rgfLists_props hB
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (hBp.2.2 c2 hc2)
        have h := heq s j (by simp [hAp.1]) (by simp [hAp.1]; omega)
                          (by simp [hBp.1]) (by simp [hBp.1]; omega)
        have hl1 : (A ++ [n])[s]'(by simp [hAp.1]) = n := by
          rw [List.getElem_append_right (by omega)]; simp [hAp.1]
        have hl2 : (A ++ [n])[j]'(by simp [hAp.1]; omega) = A[j]'(by omega) := List.getElem_append_left (by omega)
        have hr1 : (B ++ [c2])[s]'(by simp [hBp.1]) = c2 := by
          rw [List.getElem_append_right (by omega)]; simp [hBp.1]
        have hr2 : (B ++ [c2])[j]'(by simp [hBp.1]; omega) = B[j]'hj := List.getElem_append_left hj
        rw [hl1, hl2, hr1, hr2] at h
        have hAn := h.mpr hj_eq.symm
        have hlt := hAp.2.1 (A[j]'(by omega)) (List.getElem_mem _)
        omega
      · exfalso
        have hAp := rgfLists_props hA; have hBp := rgfLists_props hB
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (hAp.2.2 c1 hc1)
        have h := heq s j (by simp [hAp.1]) (by simp [hAp.1]; omega)
                          (by simp [hBp.1]) (by simp [hBp.1]; omega)
        have hl1 : (A ++ [c1])[s]'(by simp [hAp.1]) = c1 := by
          rw [List.getElem_append_right (by omega)]; simp [hAp.1]
        have hl2 : (A ++ [c1])[j]'(by simp [hAp.1]; omega) = A[j]'hj := List.getElem_append_left hj
        have hr1 : (B ++ [n])[s]'(by simp [hBp.1]) = n := by
          rw [List.getElem_append_right (by omega)]; simp [hBp.1]
        have hr2 : (B ++ [n])[j]'(by simp [hBp.1]; omega) = B[j]'(by omega) := List.getElem_append_left (by omega)
        rw [hl1, hl2, hr1, hr2] at h
        have hBn := h.mp hj_eq.symm
        have hlt := hBp.2.1 (B[j]'(by omega)) (List.getElem_mem _)
        omega
      · have hAp := rgfLists_props hA
        have hAB : A = B := ih hA hB (fun i j hi1 hj1 hi2 hj2 => by
          have h := heq i j (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
          simpa [List.getElem_append_left hi1, List.getElem_append_left hj1,
                 List.getElem_append_left hi2, List.getElem_append_left hj2] using h)
        subst hAB
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (hAp.2.2 c1 hc1)
        have h := heq s j (by simp [hAp.1]) (by simp [hAp.1]; omega)
                          (by simp [hAp.1]) (by simp [hAp.1]; omega)
        have hl1 : (A ++ [c1])[s]'(by simp [hAp.1]) = c1 := by
          rw [List.getElem_append_right (by omega)]; simp [hAp.1]
        have hl2 : (A ++ [c1])[j]'(by simp [hAp.1]; omega) = A[j]'hj := List.getElem_append_left hj
        have hr1 : (A ++ [c2])[s]'(by simp [hAp.1]) = c2 := by
          rw [List.getElem_append_right (by omega)]; simp [hAp.1]
        have hr2 : (A ++ [c2])[j]'(by simp [hAp.1]; omega) = A[j]'hj := List.getElem_append_left hj
        rw [hl1, hl2, hr1, hr2] at h
        have hc_eq : c2 = A[j]'hj := h.mp hj_eq.symm
        rw [hc_eq, hj_eq]

private theorem nodup_map_inj' {A B : Type} {f : A → B} {xs : List A}
    (hinj : ∀ x y, f x = f y → x = y) (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => by rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩; exact hnd.1 (hinj y a hfy ▸ hy), ih hnd.2⟩

theorem rgfLists_nodup (s n : Nat) : (rgfLists s n).Nodup := by
  induction s generalizing n with
  | zero => cases n <;> simp [rgfLists]
  | succ s ih =>
    cases n with
    | zero => simp [rgfLists]
    | succ n =>
      simp only [rgfLists, List.nodup_append]
      refine ⟨nodup_map_inj' (fun _ _ h => List.append_inj_left' h rfl) (ih n), ?_, ?_⟩
      · have hnd_fm : ∀ (cs : List Nat), cs.Nodup →
            (cs.flatMap (fun c => (rgfLists s (n + 1)).map (fun L => L ++ [c]))).Nodup := by
          intro cs hcs
          induction cs with
          | nil => simp
          | cons c rest ihr =>
            rw [List.nodup_cons] at hcs
            simp only [List.flatMap_cons, List.nodup_append]
            refine ⟨nodup_map_inj' (fun _ _ h => List.append_inj_left' h rfl) (ih (n + 1)), ihr hcs.2, ?_⟩
            intro x hx y hy heq; subst heq
            rcases List.mem_map.mp hx with ⟨L1, _, rfl⟩
            rcases List.mem_flatMap.mp hy with ⟨c', hc', hmem'⟩
            rcases List.mem_map.mp hmem' with ⟨L2, _, heq2⟩
            have hc_eq : c = c' := ((List.cons.inj (List.append_inj_right' heq2 rfl)).1).symm
            exact hcs.1 (hc_eq ▸ hc')
        exact hnd_fm (List.range (n + 1)) List.nodup_range
      · intro x hx y hy heq; subst heq
        rcases List.mem_map.mp hx with ⟨L1, hL1, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨c', _, hmem'⟩
        rcases List.mem_map.mp hmem' with ⟨L2, hL2, heq2⟩
        have hL_eq : L1 = L2 := List.append_inj_left' heq2.symm rfl
        have hp1 := rgfLists_props hL1
        have hp2 := rgfLists_props hL2
        have hn_in_L2 : n ∈ L2 := hp2.2.2 n (by omega)
        rw [← hL_eq] at hn_in_L2
        have := hp1.2.1 n hn_in_L2
        omega

/-! ## Section 2: Direct Base-3 Unique EFX Forcing Valuation -/

def isAnchorAt (L : List Nat) (i : Nat) : Bool :=
  match L[i]? with
  | none => false
  | some c => !(L.take i).contains c

def nonAnchorRank (L : List Nat) (i : Nat) : Nat :=
  ((List.range i).filter (fun j => !isAnchorAt L j)).length

def base3IdxVal (L : List Nat) (i : Nat) : Nat :=
  if isAnchorAt L i then
    let c := L.getD i 0
    let blockNonAncSum := sumNat ((List.range L.length).map (fun j =>
      if !isAnchorAt L j && L.getD j 0 == c then 3 ^ (nonAnchorRank L j) else 0))
    3 ^ L.length - blockNonAncSum
  else
    3 ^ (nonAnchorRank L i)

private theorem geom_sum_three_lt (r : Nat) :
    2 * sumNat ((List.range r).map (fun j => 3 ^ j)) + 1 = 3 ^ r := by
  induction r with
  | zero => simp [sumNat]
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil, Nat.pow_succ]
    omega

private theorem nonAnchorRank_lt_len (L : List Nat) (i : Nat) (hi : i < L.length) :
    nonAnchorRank L i < L.length := by
  unfold nonAnchorRank
  have h1 : ((List.range i).filter (fun j => !isAnchorAt L j)).length ≤ (List.range i).length :=
    List.length_filter_le ..
  rw [List.length_range] at h1; omega

private theorem nonAnchorRank_strict_mono (L : List Nat) {i j : Nat}
    (hij : i < j) (hni : isAnchorAt L i = false) :
    nonAnchorRank L i < nonAnchorRank L j := by
  unfold nonAnchorRank
  have hsplit : List.range j = List.range i ++ (i :: (List.range (j - i - 1)).map (fun d => i + 1 + d)) := by
    have haux : ∀ d, List.range (i + 1 + d) = List.range i ++ (i :: (List.range d).map (fun t => i + 1 + t)) := by
      intro d
      induction d with
      | zero => simp [List.range_succ]
      | succ d ihd =>
        have h1 : i + 1 + (d + 1) = (i + 1 + d) + 1 := by omega
        rw [h1, List.range_succ, ihd, List.range_succ, List.map_append, List.map_singleton]
        simp [List.append_assoc]
    have hj : j = i + 1 + (j - i - 1) := by omega
    conv => lhs; rw [hj]
    exact haux (j - i - 1)
  rw [hsplit, List.filter_append, List.length_append, List.filter_cons, hni]
  simp

private theorem sumNat_map_add {A : Type} (M : List A) (f g : A → Nat) :
    sumNat (M.map (fun x => f x + g x)) = sumNat (M.map f) + sumNat (M.map g) := by
  induction M with
  | nil => rfl
  | cons a bs ihb => simp [sumNat, ihb]; omega

private theorem sumNat_map_le {A : Type} (M : List A) (f g : A → Nat) (h : ∀ x ∈ M, f x ≤ g x) :
    sumNat (M.map f) ≤ sumNat (M.map g) := by
  induction M with
  | nil => exact Nat.le_refl 0
  | cons a bs ihb =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ihb (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [sumNat]; omega

private theorem sum_nonAnchors_lt_bound (L : List Nat) (r : Nat) (p : Nat → Bool) :
    sumNat ((List.range L.length).map (fun j =>
      if !isAnchorAt L j && p j && decide (nonAnchorRank L j < r) then 3 ^ (nonAnchorRank L j) else 0)) ≤
      sumNat ((List.range r).map (fun t => 3 ^ t)) := by
  have haux : ∀ (U : List Nat), U.Nodup → (∀ j ∈ U, j < L.length) →
      ∀ (k : Nat),
        sumNat (U.map (fun j =>
          if !isAnchorAt L j && p j && decide (nonAnchorRank L j < k) then 3 ^ (nonAnchorRank L j) else 0)) ≤
        sumNat ((List.range k).map (fun t => 3 ^ t)) := by
    intro U hU hUlt k
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [sumNat_map_const]; simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil, Nat.add_zero]
      have hsplit : ∀ j ∈ U,
          (if !isAnchorAt L j && p j && decide (nonAnchorRank L j < k + 1) then 3 ^ (nonAnchorRank L j) else 0) =
          (if !isAnchorAt L j && p j && decide (nonAnchorRank L j < k) then 3 ^ (nonAnchorRank L j) else 0) +
          (if !isAnchorAt L j && p j && decide (nonAnchorRank L j = k) then 3 ^ k else 0) := by
        intro j _
        by_cases h1 : (!isAnchorAt L j && p j) = true
        · simp only [h1, Bool.true_and]
          by_cases hlt : nonAnchorRank L j < k
          · have hne : nonAnchorRank L j ≠ k := by omega
            have hlt1 : nonAnchorRank L j < k + 1 := by omega
            simp [hlt, hne, hlt1]
          · by_cases heq : nonAnchorRank L j = k
            · simp [heq]
            · have hlt1 : ¬(nonAnchorRank L j < k + 1) := by omega
              simp [hlt, heq, hlt1]
        · simp [h1]
      rw [sumNat_map_congr hsplit, sumNat_map_add]
      have hone : sumNat (U.map (fun j =>
          if !isAnchorAt L j && p j && decide (nonAnchorRank L j = k) then 3 ^ k else 0)) ≤ 3 ^ k := by
        clear ih hsplit
        induction U with
        | nil => simp [sumNat]
        | cons a rest ihr =>
          rw [List.nodup_cons] at hU
          simp only [List.map_cons, sumNat]
          by_cases ha : (!isAnchorAt L a && p a && decide (nonAnchorRank L a = k)) = true
          · simp only [ha, ↓reduceIte]
            have ha_na : isAnchorAt L a = false := by cases h : isAnchorAt L a <;> simp [h] at ha ⊢
            have ha_rk : nonAnchorRank L a = k := by simp [ha_na] at ha; exact ha.2
            have hrest0 : ∀ j ∈ rest,
                (if !isAnchorAt L j && p j && decide (nonAnchorRank L j = k) then 3 ^ k else 0) = 0 := by
              intro j hj
              by_cases hj_cond : (!isAnchorAt L j && p j && decide (nonAnchorRank L j = k)) = true
              · exfalso
                have hj_na : isAnchorAt L j = false := by cases h : isAnchorAt L j <;> simp [h] at hj_cond ⊢
                have hj_rk : nonAnchorRank L j = k := by simp [hj_na] at hj_cond; exact hj_cond.2
                have hne : a ≠ j := fun h => hU.1 (h ▸ hj)
                by_cases hlt : a < j
                · have := nonAnchorRank_strict_mono L hlt ha_na; omega
                · have := nonAnchorRank_strict_mono L (by omega : j < a) hj_na; omega
              · simp [hj_cond]
            rw [sumNat_map_congr hrest0, sumNat_map_const]; simp
          · simp only [ha, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact ihr hU.2 (fun j hj => hUlt j (List.mem_cons_of_mem _ hj))
      omega
  exact haux (List.range L.length) List.nodup_range (fun j hj => List.mem_range.mp hj) r

private theorem sum_all_nonAnchors_le (L : List Nat) (p : Nat → Bool) :
    2 * sumNat ((List.range L.length).map (fun j =>
      if !isAnchorAt L j && p j then 3 ^ (nonAnchorRank L j) else 0)) + 1 ≤ 3 ^ L.length := by
  have hcongr : sumNat ((List.range L.length).map (fun j =>
      if !isAnchorAt L j && p j then 3 ^ (nonAnchorRank L j) else 0)) =
      sumNat ((List.range L.length).map (fun j =>
      if !isAnchorAt L j && p j && decide (nonAnchorRank L j < L.length) then 3 ^ (nonAnchorRank L j) else 0)) := by
    apply sumNat_map_congr; intro j hj
    have hlt := nonAnchorRank_lt_len L j (List.mem_range.mp hj); simp [hlt]
  rw [hcongr]
  have h1 := sum_nonAnchors_lt_bound L L.length p
  have h2 := geom_sum_three_lt L.length
  omega

theorem base3IdxVal_pos (L : List Nat) {i : Nat} (_hi : i < L.length) :
    0 < base3IdxVal L i := by
  unfold base3IdxVal
  by_cases ha : isAnchorAt L i = true
  · simp only [ha, ↓reduceIte]
    have hle := sum_all_nonAnchors_le L (fun j => L.getD j 0 == L.getD i 0); omega
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    exact Nat.pow_pos (by omega : 0 < 3)

theorem base3IdxVal_anchor_gt_nonAnchors (L : List Nat) {i : Nat} (ha : isAnchorAt L i = true) :
    sumNat ((List.range L.length).map (fun j => if !isAnchorAt L j then base3IdxVal L j else 0)) <
      base3IdxVal L i := by
  have hcongr : sumNat ((List.range L.length).map (fun j => if !isAnchorAt L j then base3IdxVal L j else 0)) =
      sumNat ((List.range L.length).map (fun j =>
        if !isAnchorAt L j && true then 3 ^ (nonAnchorRank L j) else 0)) := by
    apply sumNat_map_congr; intro j _
    cases h : isAnchorAt L j <;> simp [base3IdxVal, h]
  rw [hcongr]
  have h1 := sum_all_nonAnchors_le L (fun _ => true)
  have h2 := sum_all_nonAnchors_le L (fun j => L.getD j 0 == L.getD i 0)
  unfold base3IdxVal; simp only [ha, ↓reduceIte]; omega

def indexOfFin {m : Nat} (g : Fin m) : List (Fin m) → Option Nat
  | [] => none
  | x :: rest => if x = g then some 0 else (indexOfFin g rest).map (· + 1)

theorem indexOfFin_getElem {m : Nat} {P : List (Fin m)} (hnd : P.Nodup) {i : Nat} (hi : i < P.length) :
    indexOfFin (P[i]'hi) P = some i := by
  induction P generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero => simp [indexOfFin]
    | succ j =>
      simp only [List.getElem_cons_succ, indexOfFin]
      have hne : a ≠ rest[j]'(by simp at hi; omega) := fun h => hnd.1 (h ▸ List.getElem_mem _)
      simp [hne, ih hnd.2 (by simp at hi; omega)]

theorem indexOfFin_none_of_not_mem {m : Nat} {P : List (Fin m)} {g : Fin m} (h : g ∉ P) :
    indexOfFin g P = none := by
  induction P with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [indexOfFin, show a ≠ g from fun heq => h.1 heq.symm, ↓reduceIte, ih h.2]
    rfl

def base3Val {m : Nat} (P : List (Fin m)) (L : List Nat) (g : Fin m) : Nat :=
  match indexOfFin g P with
  | some i => base3IdxVal L i
  | none => 0

theorem base3Val_pos_iff {m : Nat} {P : List (Fin m)} {L : List Nat}
    (hnd : P.Nodup) (hlen : P.length = L.length) (g : Fin m) :
    0 < base3Val P L g ↔ g ∈ P := by
  unfold base3Val
  by_cases hg : g ∈ P
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    rw [indexOfFin_getElem hnd hi]
    exact ⟨fun _ => hg, fun _ => base3IdxVal_pos L (by omega)⟩
  · rw [indexOfFin_none_of_not_mem hg]; simp [hg]

theorem base3Val_getElem {m : Nat} {P : List (Fin m)} {L : List Nat}
    (hnd : P.Nodup) {i : Nat} (hi : i < P.length) :
    base3Val P L (P[i]'hi) = base3IdxVal L i := by
  unfold base3Val; rw [indexOfFin_getElem hnd hi]

private theorem exists_unique_anchor {s n : Nat} {L : List Nat} (hL : L ∈ rgfLists s n)
    (c : Nat) (hc : c < n) :
    ∃ i < L.length, isAnchorAt L i = true ∧ L.getD i 0 = c ∧
      ∀ j < L.length, isAnchorAt L j = true → L.getD j 0 = c → j = i := by
  have hp := rgfLists_props hL
  have hfirst : ∀ (M : List Nat), c ∈ M → ∃ i < M.length, M[i]? = some c ∧ !(M.take i).contains c = true := by
    intro M hM
    induction M with
    | nil => cases hM
    | cons a rest ih =>
      by_cases hac : a = c
      · subst hac; exact ⟨0, by simp, rfl, by simp⟩
      · have hr : c ∈ rest := by cases hM with | head => exact False.elim (hac rfl) | tail _ h => exact h
        obtain ⟨j, hj, hget, hnot⟩ := ih hr
        refine ⟨j + 1, by simp; omega, by simpa using hget, ?_⟩
        rw [List.take_succ_cons, List.contains_cons, beq_false_of_ne (Ne.symm hac), Bool.false_or]
        exact hnot
  obtain ⟨i, hi, hget, hnot⟩ := hfirst L (hp.2.2 c hc)
  have hgetD : L.getD i 0 = c := by unfold List.getD; rw [hget]; rfl
  have hanc : isAnchorAt L i = true := by unfold isAnchorAt; rw [hget]; exact hnot
  refine ⟨i, hi, hanc, hgetD, ?_⟩
  intro j hj hancj hgetDj
  have hgetj : L[j]? = some c := by
    rw [List.getElem?_eq_getElem hj]
    have : L.getD j 0 = L[j]'hj := by unfold List.getD; rw [List.getElem?_eq_getElem hj]; rfl
    rw [← this, hgetDj]
  unfold isAnchorAt at hancj; rw [hgetj] at hancj
  by_cases hlt : i < j
  · exfalso
    have hci : c ∈ L.take j := by
      have hi' : i < (L.take j).length := by rw [List.length_take]; omega
      have hgi : (L.take j)[i]'hi' = L[i]'hi := List.getElem_take
      have hLi : L[i]'hi = c := by rw [List.getElem?_eq_getElem hi] at hget; exact Option.some.inj hget
      rw [← hLi, ← hgi]; exact List.getElem_mem hi'
    have hcont : (L.take j).contains c = true := List.contains_iff_mem.mpr hci
    change (!(L.take j).contains c) = true at hancj
    rw [hcont] at hancj; cases hancj
  · by_cases hgt : j < i
    · exfalso
      have hcj : c ∈ L.take i := by
        have hj' : j < (L.take i).length := by rw [List.length_take]; omega
        have hgj : (L.take i)[j]'hj' = L[j]'hj := List.getElem_take
        have hLj : L[j]'hj = c := by rw [List.getElem?_eq_getElem hj] at hgetj; exact Option.some.inj hgetj
        rw [← hLj, ← hgj]; exact List.getElem_mem hj'
      have hcont : (L.take i).contains c = true := List.contains_iff_mem.mpr hcj
      rw [hcont] at hnot; cases hnot
    · omega

/-! ## Section 3: Modular Helpers for Projection EFX & Uniqueness -/

private theorem mem_of_mem_eraseOne {A : Type} [DecidableEq A] {a x : A} {L : List A}
    (h : x ∈ eraseOne a L) : x ∈ L := by
  induction L with
  | nil => cases h
  | cons z zs ih =>
    unfold eraseOne at h
    by_cases hza : z = a
    · simp [hza] at h; exact List.mem_cons_of_mem _ h
    · simp [hza] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hr)

private theorem mem_eraseOne_of_ne {A : Type} [DecidableEq A] {a x : A} {L : List A}
    (hx : x ∈ L) (hne : x ≠ a) : x ∈ eraseOne a L := by
  induction L with
  | nil => cases hx
  | cons z zs ih =>
    unfold eraseOne
    by_cases hza : z = a
    · subst hza
      cases hx with
      | head => exact False.elim (hne rfl)
      | tail _ hr => simp only [↓reduceIte]; exact hr
    · simp only [hza, ↓reduceIte, List.mem_cons]
      cases hx with
      | head => exact Or.inl rfl
      | tail _ hr => exact Or.inr (ih hr)

private theorem two_mem_val_le {m : Nat} (v : Fin m → Nat) {M : List (Fin m)} (hM : M.Nodup)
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

/-- Exact EFX on `P`: every bundle hits `P` nonemptily, and every item in `B ∩ P` eliminates envy. -/
def IsProjEFX {m : Nat} (v : Fin m → Nat) (P : List (Fin m)) (out : List (List (Fin m))) : Prop :=
  (∀ B ∈ out, ∃ g ∈ B, g ∈ P) ∧
  (∀ B ∈ out, ∀ C ∈ out, ∀ g ∈ B, g ∈ P → listNatVal v B - v g ≤ listNatVal v C)

theorem existential_kwitness_implies_proj_efx {n m k s : Nat}
    (_hn : 2 ≤ n) (hk : 1 ≤ k) (hns : n ≤ s) (hsk : s ≤ n + k - 1)
    {P : List (Fin m)} (hPnd : P.Nodup) (hPlen : P.length = s)
    {v : Fin m → Nat} (hv : ∀ g, 0 < v g ↔ g ∈ P)
    {out : List (List (Fin m))} (hex : ExistentialKWitnessNat v n k out) :
    IsProjEFX v P out := by
  rcases hex with ⟨hout_len, hout_part, hout_nd, hwit⟩
  have hsumP : sumNat (out.map (fun B => (B.filter (fun g => decide (g ∈ P))).length)) = s := by
    have hcongr : ∀ B ∈ out, (B.filter (fun g => decide (g ∈ P))).length = listNatVal (binVal P) B :=
      fun B _ => (listNatVal_binVal_eq_filter_len P B).symm
    rw [sumNat_map_congr hcongr, sum_filter_partition_eq out P hout_part hPnd, hPlen]
  have hval_zero : ∀ B, (∀ g ∈ B, g ∉ P) → listNatVal v B = 0 := by
    intro B hno
    induction B with
    | nil => rfl
    | cons a rest ih =>
      have ha0 : v a = 0 := Classical.byContradiction (fun hne => hno a (List.mem_cons_self ..) ((hv a).mp (by omega)))
      simp [listNatVal, ha0, ih (fun g hg => hno g (List.mem_cons_of_mem _ hg))]
  have hnonempty : ∀ B ∈ out, ∃ g ∈ B, g ∈ P := by
    intro B0 hB0
    apply Classical.byContradiction; intro hno
    have hB0_zero : listNatVal v B0 = 0 := hval_zero B0 (fun g hg hP => hno ⟨g, hg, hP⟩)
    have hB0_cnt0 : (B0.filter (fun g => decide (g ∈ P))).length = 0 := by
      cases h : B0.filter (fun g => decide (g ∈ P)) with
      | nil => rfl
      | cons g _ =>
        have hm : g ∈ B0.filter (fun g => decide (g ∈ P)) := by rw [h]; exact List.mem_cons_self ..
        exact False.elim (hno ⟨g, (List.mem_filter.mp hm).1, of_decide_eq_true (List.mem_filter.mp hm).2⟩)
    have hex_ge2 : ∃ B1 ∈ out, 2 ≤ (B1.filter (fun g => decide (g ∈ P))).length := by
      apply Classical.byContradiction; intro hno2
      have hle1 : ∀ B ∈ eraseOne B0 out, (B.filter (fun g => decide (g ∈ P))).length ≤ 1 := by
        intro B hB
        have : ¬(2 ≤ (B.filter (fun g => decide (g ∈ P))).length) := fun h => hno2 ⟨B, mem_of_mem_eraseOne hB, h⟩
        omega
      have hsum_er : sumNat ((eraseOne B0 out).map (fun B => (B.filter (fun g => decide (g ∈ P))).length)) ≤
          (eraseOne B0 out).length := by
        have h1 := sumNat_map_le (eraseOne B0 out) (fun B => (B.filter (fun g => decide (g ∈ P))).length)
          (fun _ => 1) hle1
        rw [sumNat_map_const] at h1; omega
      have hsp := sumNat_map_eraseOne (fun B => (B.filter (fun g => decide (g ∈ P))).length) hB0
      have hlen_er := eraseOne_length_of_mem hB0
      omega
    obtain ⟨B1, hB1, hge2⟩ := hex_ge2
    obtain ⟨W, _, hWsub, hWlen, hWef1⟩ := hwit B1 hB1
    have hB1_len : 2 ≤ B1.length := Nat.le_trans hge2 (List.length_filter_le ..)
    cases hW : W with
    | nil => rw [hW] at hWlen; simp at hWlen; omega
    | cons w _ =>
      have hw_mem : w ∈ W := by rw [hW]; exact List.mem_cons_self ..
      have hB1_nd := hout_nd B1 hB1
      have hex_other : ∃ g ∈ B1, g ∈ P ∧ g ≠ w := by
        cases hf : B1.filter (fun g => decide (g ∈ P)) with
        | nil => rw [hf] at hge2; simp at hge2
        | cons x rest =>
          cases rest with
          | nil => rw [hf] at hge2; simp at hge2
          | cons y tail =>
            have hf_nd : (B1.filter (fun g => decide (g ∈ P))).Nodup := nodup_filter _ hB1_nd
            rw [hf, List.nodup_cons] at hf_nd
            have hxy : x ≠ y := fun h => hf_nd.1 (h ▸ List.mem_cons_self ..)
            have hx_m : x ∈ B1.filter (fun g => decide (g ∈ P)) := by rw [hf]; exact List.mem_cons_self ..
            have hy_m : y ∈ B1.filter (fun g => decide (g ∈ P)) := by rw [hf]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            by_cases hxw : x = w
            · exact ⟨y, (List.mem_filter.mp hy_m).1, of_decide_eq_true (List.mem_filter.mp hy_m).2,
                     fun h => hxy (hxw.trans h.symm)⟩
            · exact ⟨x, (List.mem_filter.mp hx_m).1, of_decide_eq_true (List.mem_filter.mp hx_m).2, hxw⟩
      obtain ⟨g, hgB1, hgP, hgw⟩ := hex_other
      have hvg_pos : 0 < v g := (hv g).mpr hgP
      have hsum_two := two_mem_val_le v hB1_nd (hWsub w hw_mem) hgB1 (Ne.symm hgw)
      have hbd := hWef1 w hw_mem B0 hB0
      rw [hB0_zero] at hbd; omega
  refine ⟨hnonempty, ?_⟩
  intro B hB C hC g hgB hgP
  have hB_cnt_le : (B.filter (fun x => decide (x ∈ P))).length ≤ k := by
    have hsp := sumNat_map_eraseOne (fun X => (X.filter (fun x => decide (x ∈ P))).length) hB
    have hge1 : (eraseOne B out).length ≤
        sumNat ((eraseOne B out).map (fun X => (X.filter (fun x => decide (x ∈ P))).length)) := by
      have h1 := sumNat_map_le (eraseOne B out) (fun _ => 1)
        (fun X => (X.filter (fun x => decide (x ∈ P))).length) (fun X hX => by
          obtain ⟨y, hyX, hyP⟩ := hnonempty X (mem_of_mem_eraseOne hX)
          have hyf : y ∈ X.filter (fun x => decide (x ∈ P)) := List.mem_filter.mpr ⟨hyX, decide_eq_true hyP⟩
          cases hf : X.filter (fun x => decide (x ∈ P)) with
          | nil => rw [hf] at hyf; cases hyf
          | cons _ _ => simp)
      rw [sumNat_map_const] at h1; omega
    have hlen_er := eraseOne_length_of_mem hB
    omega
  obtain ⟨W, hWnd, hWsub, hWlen, hWef1⟩ := hwit B hB
  by_cases hzero : ∃ z ∈ W, z ∉ P
  · obtain ⟨z, hzW, hzP⟩ := hzero
    have hvz : v z = 0 := Classical.byContradiction (fun hne => hzP ((hv z).mp (by omega)))
    have hle := hWef1 z hzW C hC
    rw [hvz, Nat.sub_zero] at hle; omega
  · have hW_in_BP : ∀ x ∈ W, x ∈ B.filter (fun y => decide (y ∈ P)) := fun x hxW =>
      List.mem_filter.mpr ⟨hWsub x hxW, decide_eq_true (Classical.byContradiction (fun h => hzero ⟨x, hxW, h⟩))⟩
    have hg_in_W : g ∈ W := by
      by_cases hBk : B.length ≤ k
      · apply Classical.byContradiction; intro hgW
        have hle := nodup_length_le_of_inj_map W (eraseOne g B) id hWnd
          (fun x hxW => mem_eraseOne_of_ne (hWsub x hxW) (fun h => hgW (h ▸ hxW))) (fun _ _ _ _ h => h)
        have her := eraseOne_length_of_mem hgB; omega
      · apply Classical.byContradiction; intro hgW
        let BP := B.filter (fun y => decide (y ∈ P))
        have hBP_le : BP.length ≤ k := hB_cnt_le
        have hgBP : g ∈ BP := List.mem_filter.mpr ⟨hgB, decide_eq_true hgP⟩
        have hle := nodup_length_le_of_inj_map W (eraseOne g BP) id hWnd
          (fun x hxW => mem_eraseOne_of_ne (hW_in_BP x hxW) (fun h => hgW (h ▸ hxW))) (fun _ _ _ _ h => h)
        have her := eraseOne_length_of_mem hgBP; omega
    exact hWef1 g hg_in_W C hC

private theorem bundle_val_eq_idx_sum {m s : Nat}
    {P : List (Fin m)} (hPnd : P.Nodup) (hPlen : P.length = s)
    {L : List Nat} (hLlen : L.length = s)
    {B : List (Fin m)} (hBnd : B.Nodup) :
    listNatVal (base3Val P L) B =
      sumNat ((List.range L.length).map (fun i =>
        if hi : i < P.length then (if P[i]'hi ∈ B then base3IdxVal L i else 0) else 0)) := by
  let v := base3Val P L
  rw [listNatVal_sum_eq_subsetNatVal v B hBnd]
  have hzero_out : ∀ g ∈ allFin m, g ∉ P → (if g ∈ B then v g else 0) = 0 := by
    intro g _ hgP
    have hv0 : v g = 0 := by dsimp only [v, base3Val]; rw [indexOfFin_none_of_not_mem hgP]
    simp [hv0]
  have hsum_P : sumNat ((allFin m).map (fun g => if g ∈ B then v g else 0)) =
      sumNat (P.map (fun g => if g ∈ B then v g else 0)) := by
    have haux : ∀ (Q U : List (Fin m)), Q.Nodup → U.Nodup → (∀ x ∈ Q, x ∈ U) →
        (∀ g ∈ U, g ∉ Q → (if g ∈ B then v g else 0) = 0) →
        sumNat (U.map (fun g => if g ∈ B then v g else 0)) =
          sumNat (Q.map (fun g => if g ∈ B then v g else 0)) := by
      intro Q
      induction Q with
      | nil =>
        intro U _ _ _ h0
        rw [sumNat_map_congr (fun g hg => h0 g hg List.not_mem_nil), sumNat_map_const]; simp [sumNat]
      | cons a rest ih =>
        intro U hQ hU hsub h0
        rw [List.nodup_cons] at hQ
        have haU : a ∈ U := hsub a (List.mem_cons_self ..)
        have hsp := sumNat_map_eraseOne (fun g => if g ∈ B then v g else 0) haU
        have hsub' : ∀ x ∈ rest, x ∈ eraseOne a U := fun x hx =>
          (mem_eraseOne_iff hU).mpr ⟨hsub x (List.mem_cons_of_mem _ hx), fun h => hQ.1 (h ▸ hx)⟩
        have h0' : ∀ g ∈ eraseOne a U, g ∉ rest → (if g ∈ B then v g else 0) = 0 := by
          intro g hg hgr; have hgU := (mem_eraseOne_iff hU).mp hg
          exact h0 g hgU.1 (by simp [hgU.2, hgr])
        have hrec := ih (eraseOne a U) hQ.2 (nodup_eraseOne hU) hsub' h0'
        simp only [List.map_cons, sumNat]; omega
    exact haux P (allFin m) hPnd (nodup_allFin m) (fun x _ => mem_allFin m x) hzero_out
  rw [hsum_P]
  have hidx : ∀ (k : Nat) (hk : k ≤ P.length),
      sumNat ((P.take k).map (fun g => if g ∈ B then v g else 0)) =
      sumNat ((List.range k).map (fun i =>
        if hi : i < P.length then (if P[i]'hi ∈ B then base3IdxVal L i else 0) else 0)) := by
    intro k
    induction k with
    | zero => intro _; simp [sumNat]
    | succ k ih =>
      intro hk
      have htk : P.take (k + 1) = P.take k ++ [P[k]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
      rw [htk, List.map_append, List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil,
          List.range_succ, List.map_append, List.map_singleton, sumNat_append, sumNat_cons, sumNat_nil,
          ih (by omega)]
      simp only [show k < P.length by omega, ↓reduceDIte]
      have hv_eq : v (P[k]'(by omega)) = base3IdxVal L k := base3Val_getElem hPnd (by omega)
      rw [hv_eq]
  have hfin := hidx L.length (by omega)
  have htake : P.take L.length = P := List.take_of_length_le (by omega)
  rwa [htake] at hfin

private theorem unique_bundle_of_partition {m : Nat} {out : List (List (Fin m))}
    (hout_part : ∀ g : Fin m, sumNat (out.map (countIn g)) = 1) :
    (∀ g : Fin m, ∃ B ∈ out, g ∈ B) ∧
    (∀ g B1 B2, B1 ∈ out → B2 ∈ out → g ∈ B1 → g ∈ B2 → B1 = B2) := by
  constructor
  · intro g
    have hp := hout_part g
    apply Classical.byContradiction; intro hno
    have h0 : ∀ B ∈ out, countIn g B = 0 := fun B hB =>
      Classical.byContradiction (fun hne => hno ⟨B, hB, mem_iff_countIn_pos.mpr (by omega)⟩)
    rw [sumNat_map_congr h0, sumNat_map_const] at hp; simp at hp
  · intro g B1 B2 h1 h2 hg1 hg2
    apply Classical.byContradiction; intro hne
    have hsp1 := sumNat_map_eraseOne (countIn g) h1
    have h2' := mem_eraseOne_of_ne h2 (Ne.symm hne)
    have hsp2 := sumNat_map_eraseOne (countIn g) h2'
    have c1 := mem_iff_countIn_pos.mp hg1
    have c2 := mem_iff_countIn_pos.mp hg2
    have hp := hout_part g; omega

private theorem no_two_anchors_in_bundle {n m s : Nat}
    {P : List (Fin m)} (hPnd : P.Nodup) (hPlen : P.length = s)
    {L : List Nat} (hL : L ∈ rgfLists s n)
    {out : List (List (Fin m))}
    (hout_len : out.length = n)
    (hout_part : ∀ g : Fin m, sumNat (out.map (countIn g)) = 1)
    (hout_nd : ∀ B ∈ out, B.Nodup)
    (hefx : IsProjEFX (base3Val P L) P out) :
    ∀ B ∈ out, ∀ i1 < L.length, ∀ i2 < L.length,
      isAnchorAt L i1 = true → isAnchorAt L i2 = true → i1 ≠ i2 →
      ∀ (hi1 : i1 < P.length) (hi2 : i2 < P.length), P[i1]'hi1 ∈ B → P[i2]'hi2 ∈ B → False := by
  have hLp := rgfLists_props hL
  intro B hB i1 hi1L i2 hi2L ha1 ha2 hne hi1 hi2 h1B h2B
  -- Some `B0 ∈ out` must contain NO anchor (since total anchors ≤ n and `B` holds ≥ 2)!
  have hex_no_anc : ∃ B0 ∈ out, ∀ j < L.length, isAnchorAt L j = true → ∀ (hj : j < P.length), P[j]'hj ∉ B0 := by
    apply Classical.byContradiction; intro hall_anc
    let ancList := (List.range L.length).filter (fun j => isAnchorAt L j)
    have hanc_le_n : ancList.length ≤ n := by
      have hle := nodup_length_le_of_inj_map ancList (List.range n) (fun j => L.getD j 0)
        (nodup_filter _ List.nodup_range)
        (fun j hj => by
          have hjL := List.mem_range.mp (List.mem_filter.mp hj).1
          have hget : L.getD j 0 = L[j]'hjL := by unfold List.getD; rw [List.getElem?_eq_getElem hjL]; rfl
          rw [hget]; exact List.mem_range.mpr (hLp.2.1 _ (List.getElem_mem hjL)))
        (fun x hx y hy heq => by
          have hxL := List.mem_range.mp (List.mem_filter.mp hx).1
          have hyL := List.mem_range.mp (List.mem_filter.mp hy).1
          have hax := (List.mem_filter.mp hx).2
          have hay := (List.mem_filter.mp hy).2
          have hxlt : L.getD x 0 < n := by
            have hget : L.getD x 0 = L[x]'hxL := by unfold List.getD; rw [List.getElem?_eq_getElem hxL]; rfl
            rw [hget]; exact hLp.2.1 _ (List.getElem_mem hxL)
          obtain ⟨a, _, _, _, ha_uniq⟩ := exists_unique_anchor hL (L.getD x 0) hxlt
          exact (ha_uniq x hxL hax rfl).trans (ha_uniq y hyL hay heq.symm).symm)
      rwa [List.length_range] at hle
    let cntAnc := fun (X : List (Fin m)) => (ancList.filter (fun j =>
      if hj : j < P.length then decide (P[j]'hj ∈ X) else false)).length
    have hsum_anc : sumNat (out.map cntAnc) = ancList.length := by
      have haux : ∀ (A : List Nat), (∀ j ∈ A, j < P.length) →
          sumNat (out.map (fun X => (A.filter (fun j =>
            if hj : j < P.length then decide (P[j]'hj ∈ X) else false)).length)) = A.length := by
        intro A hA
        induction A with
        | nil =>
          have h0 : ∀ X ∈ out, (([] : List Nat).filter (fun j =>
              if hj : j < P.length then decide (P[j]'hj ∈ X) else false)).length = 0 := fun _ _ => rfl
          rw [sumNat_map_congr h0, sumNat_map_const]; simp
        | cons a rest ih =>
          have haP : a < P.length := hA a (List.mem_cons_self ..)
          have hsplit : ∀ X ∈ out,
              ((a :: rest).filter (fun j => if hj : j < P.length then decide (P[j]'hj ∈ X) else false)).length =
              countIn (P[a]'haP) X + (rest.filter (fun j => if hj : j < P.length then decide (P[j]'hj ∈ X) else false)).length := by
            intro X hX
            simp only [List.filter_cons, haP, ↓reduceDIte]
            by_cases hm : P[a]'haP ∈ X
            · have hc1 : countIn (P[a]'haP) X = 1 := by
                have := mem_iff_countIn_pos.mp hm; have := countIn_le_one_of_nodup (hout_nd X hX) (P[a]'haP); omega
              simp [hm, hc1]; omega
            · have hc0 : countIn (P[a]'haP) X = 0 := Classical.byContradiction (fun h => hm (mem_iff_countIn_pos.mpr (by omega)))
              simp [hm, hc0]
          rw [sumNat_map_congr hsplit, sumNat_map_add, hout_part (P[a]'haP), ih (fun j hj => hA j (List.mem_cons_of_mem _ hj))]
          simp; omega
      exact haux ancList (fun j hj => by have := List.mem_range.mp (List.mem_filter.mp hj).1; omega)
    have hB_ge2 : 2 ≤ cntAnc B := by
      have hi1_m : i1 ∈ ancList.filter (fun j => if hj : j < P.length then decide (P[j]'hj ∈ B) else false) :=
        List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hi1L, ha1⟩, by simp [hi1, h1B]⟩
      have hi2_m : i2 ∈ ancList.filter (fun j => if hj : j < P.length then decide (P[j]'hj ∈ B) else false) :=
        List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hi2L, ha2⟩, by simp [hi2, h2B]⟩
      have hle := nodup_length_le_of_inj_map [i1, i2]
        (ancList.filter (fun j => if hj : j < P.length then decide (P[j]'hj ∈ B) else false)) id (by simp [hne])
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hi1_m
          · simp at hx'; exact hx' ▸ hi2_m)
        (fun _ _ _ _ h => h)
      simpa using hle
    have hrest_ge : (eraseOne B out).length ≤ sumNat ((eraseOne B out).map cntAnc) := by
      have h1 := sumNat_map_le (eraseOne B out) (fun _ => 1) cntAnc (fun X hX => by
        have hXm := mem_of_mem_eraseOne hX
        have hex : ∃ j < L.length, isAnchorAt L j = true ∧ ∃ (hj : j < P.length), P[j]'hj ∈ X := by
          apply Classical.byContradiction; intro hno
          exact hall_anc ⟨X, hXm, fun j hj haj hjP hm => hno ⟨j, hj, haj, hjP, hm⟩⟩
        obtain ⟨j, hjL, haj, hjP, hjX⟩ := hex
        have hjm : j ∈ ancList.filter (fun t => if ht : t < P.length then decide (P[t]'ht ∈ X) else false) :=
          List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hjL, haj⟩, by simp [hjP, hjX]⟩
        dsimp only [cntAnc]
        cases hf : ancList.filter (fun t => if ht : t < P.length then decide (P[t]'ht ∈ X) else false) with
        | nil => rw [hf] at hjm; cases hjm
        | cons _ _ => simp)
      rw [sumNat_map_const] at h1; omega
    have hsp := sumNat_map_eraseOne cntAnc hB
    have hlen_er := eraseOne_length_of_mem hB
    omega
  obtain ⟨B0, hB0, hB0_no⟩ := hex_no_anc
  have hB0_le : listNatVal (base3Val P L) B0 ≤
      sumNat ((List.range L.length).map (fun j => if !isAnchorAt L j then base3IdxVal L j else 0)) := by
    rw [bundle_val_eq_idx_sum hPnd hPlen hLp.1 (hout_nd B0 hB0)]
    apply sumNat_map_le
    intro a haR
    have haL := List.mem_range.mp haR
    simp only [show a < P.length by omega, ↓reduceDIte]
    by_cases ha_anc : isAnchorAt L a = true
    · have hnot := hB0_no a haL ha_anc (by omega)
      simp [ha_anc, hnot]
    · have haf : isAnchorAt L a = false := by cases h : isAnchorAt L a <;> simp_all
      by_cases hm : P[a]'(by omega) ∈ B0 <;> simp [haf, hm]
  have hPne : P[i1]'hi1 ≠ P[i2]'hi2 := fun heq => by
    have h1 := indexOfFin_getElem hPnd hi1; have h2 := indexOfFin_getElem hPnd hi2
    rw [heq] at h1; rw [h1] at h2; exact hne (Option.some.inj h2)
  have hB_ge := two_mem_val_le (base3Val P L) (hout_nd B hB) h1B h2B hPne
  have hefx_bd := hefx.2 B hB B0 hB0 (P[i1]'hi1) h1B (List.getElem_mem hi1)
  have hv2 : base3Val P L (P[i2]'hi2) = base3IdxVal L i2 := base3Val_getElem hPnd hi2
  have hgt := base3IdxVal_anchor_gt_nonAnchors L ha2
  omega

private theorem each_bundle_unique_anchor {n m s : Nat}
    {P : List (Fin m)} (hPnd : P.Nodup) (hPlen : P.length = s)
    {L : List Nat} (hL : L ∈ rgfLists s n)
    {out : List (List (Fin m))}
    (hout_len : out.length = n)
    (hout_part : ∀ g : Fin m, sumNat (out.map (countIn g)) = 1)
    (hout_nd : ∀ B ∈ out, B.Nodup)
    (hefx : IsProjEFX (base3Val P L) P out) :
    ∀ B ∈ out, ∃ i < L.length, isAnchorAt L i = true ∧
      (∀ (hi : i < P.length), P[i]'hi ∈ B) ∧
      ∀ j < L.length, isAnchorAt L j = true → (∀ (hj : j < P.length), P[j]'hj ∈ B) → j = i := by
  have hLp := rgfLists_props hL
  have hno_two := no_two_anchors_in_bundle hPnd hPlen hL hout_len hout_part hout_nd hefx
  have hex_bundle := (unique_bundle_of_partition hout_part).1
  intro B hB
  have hex_anc : ∃ i < L.length, isAnchorAt L i = true ∧ (∀ (hi : i < P.length), P[i]'hi ∈ B) := by
    apply Classical.byContradiction; intro hnoB
    let bundleOfColor : Nat → List (Fin m) := fun c =>
      if hc : c < n then
        let i := Classical.choose (exists_unique_anchor hL c hc)
        have hi : i < P.length := by
          have := (Classical.choose_spec (exists_unique_anchor hL c hc)).1; omega
        Classical.choose (hex_bundle (P[i]'hi))
      else []
    have hmem_er : ∀ c ∈ List.range n, bundleOfColor c ∈ eraseOne B out := by
      intro c hc
      have hclt := List.mem_range.mp hc
      dsimp only [bundleOfColor]; rw [dite_eq_left hclt]
      let i := Classical.choose (exists_unique_anchor hL c hclt)
      have hsp_a := Classical.choose_spec (exists_unique_anchor hL c hclt)
      have hi : i < P.length := by omega
      have hsp_b := Classical.choose_spec (hex_bundle (P[i]'hi))
      have hneB : Classical.choose (hex_bundle (P[i]'hi)) ≠ B := by
        intro heq; apply hnoB
        refine ⟨i, hsp_a.1, hsp_a.2.1, fun hi' => ?_⟩
        have hm := hsp_b.2; rw [heq] at hm; exact hm
      exact mem_eraseOne_of_ne hsp_b.1 hneB
    have hnot_inj : ¬(∀ c1 ∈ List.range n, ∀ c2 ∈ List.range n, bundleOfColor c1 = bundleOfColor c2 → c1 = c2) := by
      intro hinj
      have hle := nodup_length_le_of_inj_map (List.range n) (eraseOne B out) bundleOfColor
        List.nodup_range hmem_er hinj
      have her := eraseOne_length_of_mem hB
      rw [List.length_range] at hle; omega
    have hex_pair : ∃ c1 < n, ∃ c2 < n, c1 ≠ c2 ∧ bundleOfColor c1 = bundleOfColor c2 := by
      apply Classical.byContradiction; intro hno
      exact hnot_inj (fun c1 hc1 c2 hc2 heq => Classical.byContradiction (fun hne =>
        hno ⟨c1, List.mem_range.mp hc1, c2, List.mem_range.mp hc2, hne, heq⟩))
    obtain ⟨c1, hc1, c2, hc2, hcne, hbeq⟩ := hex_pair
    have hsp1 := Classical.choose_spec (exists_unique_anchor hL c1 hc1)
    have hsp2 := Classical.choose_spec (exists_unique_anchor hL c2 hc2)
    let i1 := Classical.choose (exists_unique_anchor hL c1 hc1)
    let i2 := Classical.choose (exists_unique_anchor hL c2 hc2)
    have hi1_ne : i1 ≠ i2 := by
      intro h
      have hc1_eq : L.getD i1 0 = c1 := hsp1.2.2.1
      have hc2_eq : L.getD i2 0 = c2 := hsp2.2.2.1
      exact hcne (by rw [← hc1_eq, h, hc2_eq])
    have hb1_eq : bundleOfColor c1 = Classical.choose (hex_bundle (P[i1]'(by omega))) := by
      dsimp only [bundleOfColor, i1]; rw [dite_eq_left hc1]
    have hb2_eq : bundleOfColor c2 = Classical.choose (hex_bundle (P[i2]'(by omega))) := by
      dsimp only [bundleOfColor, i2]; rw [dite_eq_left hc2]
    have hsb1 := Classical.choose_spec (hex_bundle (P[i1]'(by omega)))
    have hsb2 := Classical.choose_spec (hex_bundle (P[i2]'(by omega)))
    rw [hb1_eq, hb2_eq] at hbeq
    have hm2 : P[i2]'(by omega) ∈ Classical.choose (hex_bundle (P[i1]'(by omega))) := by rw [hbeq]; exact hsb2.2
    exact hno_two _ hsb1.1 i1 hsp1.1 i2 hsp2.1 hsp1.2.1 hsp2.2.1 hi1_ne (by omega) (by omega) hsb1.2 hm2
  obtain ⟨i, hiL, hai, hiB⟩ := hex_anc
  exact ⟨i, hiL, hai, hiB, fun j hjL haj hjB => Classical.byContradiction (fun hne =>
    hno_two B hB j hjL i hiL haj hai hne (by omega) (by omega) (hjB _) (hiB _))⟩

private theorem sum_range_singleton {N j c : Nat} (hj : j < N) :
    sumNat ((List.range N).map (fun t => if t = j then c else 0)) = c := by
  have hsp := sumNat_map_eraseOne (fun t => if t = j then c else 0) (List.mem_range.mpr hj)
  have h0 : ∀ t ∈ eraseOne j (List.range N), (if t = j then c else 0) = 0 := fun t ht => by
    have hne := ((mem_eraseOne_iff List.nodup_range).mp ht).2; simp [hne]
  rw [sumNat_map_congr h0, sumNat_map_const] at hsp; simp at hsp; omega

private theorem sum_range_split_anchor {m : Nat} {P : List (Fin m)} {L : List Nat}
    {B : List (Fin m)} {ap : Nat} (hapL : ap < L.length) (hapP : ap < P.length) (hapB : P[ap]'hapP ∈ B) :
    sumNat ((List.range L.length).map (fun t =>
      if t = ap then 0 else if ht : t < P.length then (if P[t]'ht ∈ B then base3IdxVal L t else 0) else 0)) +
    base3IdxVal L ap =
    sumNat ((List.range L.length).map (fun t =>
      if ht : t < P.length then (if P[t]'ht ∈ B then base3IdxVal L t else 0) else 0)) := by
  have hsp1 := sumNat_map_eraseOne (fun t =>
    if t = ap then 0 else if ht : t < P.length then (if P[t]'ht ∈ B then base3IdxVal L t else 0) else 0)
    (List.mem_range.mpr hapL)
  have hsp2 := sumNat_map_eraseOne (fun t =>
    if ht : t < P.length then (if P[t]'ht ∈ B then base3IdxVal L t else 0) else 0)
    (List.mem_range.mpr hapL)
  have hcg : sumNat ((eraseOne ap (List.range L.length)).map (fun t =>
      if t = ap then 0 else if ht : t < P.length then (if P[t]'ht ∈ B then base3IdxVal L t else 0) else 0)) =
      sumNat ((eraseOne ap (List.range L.length)).map (fun t =>
      if ht : t < P.length then (if P[t]'ht ∈ B then base3IdxVal L t else 0) else 0)) :=
    sumNat_map_congr (fun t ht => by have hne := ((mem_eraseOne_iff List.nodup_range).mp ht).2; simp [hne])
  simp only [↓reduceIte, hapP, ↓reduceDIte, hapB] at hsp1 hsp2
  omega

private theorem bp_lower_bound {m s : Nat}
    {P : List (Fin m)} (hPnd : P.Nodup) (hPlen : P.length = s)
    {L : List Nat} (hLlen : L.length = s)
    {Bp : List (Fin m)} (hBp_nd : Bp.Nodup)
    {ap j : Nat} (hapL : ap < L.length) (hap_anc : isAnchorAt L ap = true)
    (hapP : ap < P.length) (hapBp : P[ap]'hapP ∈ Bp)
    (hjL : j < L.length) (hjP : j < P.length) (hj_na : isAnchorAt L j = false) (hjBp : P[j]'hjP ∈ Bp)
    (hcp_ne_cq : L.getD ap 0 ≠ L.getD j 0)
    (heq_rk : ∀ t, isAnchorAt L t = false → nonAnchorRank L t = nonAnchorRank L j → t = j)
    (hhigher : ∀ (t : Nat) (_htL : t < L.length) (htP : t < P.length),
      nonAnchorRank L j < nonAnchorRank L t → isAnchorAt L t = false →
      (P[t]'htP ∈ Bp ↔ L.getD t 0 = L.getD ap 0)) :
    3 ^ L.length ≤ listNatVal (base3Val P L) Bp - base3Val P L (P[j]'hjP) +
      sumNat ((List.range (nonAnchorRank L j)).map (fun d => 3 ^ d)) := by
  let rk := nonAnchorRank L j
  rw [bundle_val_eq_idx_sum hPnd hPlen hLlen hBp_nd]
  have hvj : base3Val P L (P[j]'hjP) = 3 ^ rk := by
    rw [base3Val_getElem hPnd hjP]; unfold base3IdxVal; simp [hj_na, rk]
  rw [hvj]
  have hap_val : base3IdxVal L ap = 3 ^ L.length -
      sumNat ((List.range L.length).map (fun t =>
        if !isAnchorAt L t && L.getD t 0 == L.getD ap 0 then 3 ^ (nonAnchorRank L t) else 0)) := by
    unfold base3IdxVal; simp [hap_anc]
  have htarget_le : sumNat ((List.range L.length).map (fun t =>
      if !isAnchorAt L t && L.getD t 0 == L.getD ap 0 then 3 ^ (nonAnchorRank L t) else 0)) ≤ 3 ^ L.length := by
    have := sum_all_nonAnchors_le L (fun t => L.getD t 0 == L.getD ap 0); omega
  have hle_sum := sumNat_map_le (List.range L.length)
    (fun t => (if !isAnchorAt L t && L.getD t 0 == L.getD ap 0 then 3 ^ (nonAnchorRank L t) else 0) +
              (if t = j then 3 ^ rk else 0))
    (fun t => (if t = ap then 0 else if ht : t < P.length then (if P[t]'ht ∈ Bp then base3IdxVal L t else 0) else 0) +
              (if !isAnchorAt L t && L.getD t 0 == L.getD ap 0 && decide (nonAnchorRank L t < rk) then 3 ^ (nonAnchorRank L t) else 0))
    (fun t htR => by
      have htL := List.mem_range.mp htR
      have htP : t < P.length := by omega
      by_cases htap : t = ap
      · have hne_j : t ≠ j := fun h => by rw [htap] at h; rw [h, hj_na] at hap_anc; cases hap_anc
        have ht_anc : isAnchorAt L t = true := htap ▸ hap_anc
        simp [ht_anc, hne_j]
      · simp only [htap, ↓reduceIte, htP, ↓reduceDIte]
        by_cases ht_anc : isAnchorAt L t = true
        · have hne_j : t ≠ j := fun h => by rw [h, hj_na] at ht_anc; cases ht_anc
          simp [ht_anc, hne_j]
        · have ht_na : isAnchorAt L t = false := by cases h : isAnchorAt L t <;> simp_all
          have hval_t : base3IdxVal L t = 3 ^ (nonAnchorRank L t) := by unfold base3IdxVal; simp [ht_na]
          rw [hval_t]
          by_cases htj : t = j
          · subst htj
            unfold List.getD at hcp_ne_cq
            simp [ht_na, Ne.symm hcp_ne_cq, hjBp, rk]
          · simp only [htj, ↓reduceIte, Nat.add_zero]
            by_cases hlt : nonAnchorRank L t < rk
            · simp [ht_na, hlt]
            · have hgt : rk < nonAnchorRank L t :=
                Classical.byContradiction (fun hnot => htj (heq_rk t ht_na (by omega)))
              have hiff := hhigher t htL htP hgt ht_na
              by_cases hc : L.getD t 0 = L.getD ap 0
              · have hm : P[t]'htP ∈ Bp := hiff.mpr hc
                unfold List.getD at hc
                simp [ht_na, hc, hm, hlt]
              · unfold List.getD at hc
                simp [ht_na, hc, hlt])
  rw [sumNat_map_add, sumNat_map_add, sum_range_singleton hjL] at hle_sum
  have hsum_ap := sum_range_split_anchor hapL hapP hapBp
  have hlow_bd := sum_nonAnchors_lt_bound L rk (fun t => L.getD t 0 == L.getD ap 0)
  dsimp only [rk] at hvj hle_sum hlow_bd ⊢
  omega

private theorem bq_upper_bound {m s : Nat}
    {P : List (Fin m)} (hPnd : P.Nodup) (hPlen : P.length = s)
    {L : List Nat} (hLlen : L.length = s)
    {Bq : List (Fin m)} (hBq_nd : Bq.Nodup)
    {a j : Nat} (haL : a < L.length) (ha_anc : isAnchorAt L a = true)
    (haP : a < P.length) (haBq : P[a]'haP ∈ Bq)
    (ha_uniq_in_Bq : ∀ t < L.length, isAnchorAt L t = true → (∀ (ht : t < P.length), P[t]'ht ∈ Bq) → t = a)
    (hjL : j < L.length) (hjP : j < P.length) (hj_na : isAnchorAt L j = false) (hj_not_Bq : P[j]'hjP ∉ Bq)
    (ha_eq : L.getD a 0 = L.getD j 0)
    (heq_rk : ∀ t, isAnchorAt L t = false → nonAnchorRank L t = nonAnchorRank L j → t = j)
    (hhigher : ∀ (t : Nat) (_htL : t < L.length) (htP : t < P.length),
      nonAnchorRank L j < nonAnchorRank L t → isAnchorAt L t = false →
      (P[t]'htP ∈ Bq ↔ L.getD t 0 = L.getD a 0)) :
    listNatVal (base3Val P L) Bq + 3 ^ (nonAnchorRank L j) ≤
      3 ^ L.length + sumNat ((List.range (nonAnchorRank L j)).map (fun d => 3 ^ d)) := by
  let rk := nonAnchorRank L j
  rw [bundle_val_eq_idx_sum hPnd hPlen hLlen hBq_nd]
  have ha_val : base3IdxVal L a = 3 ^ L.length -
      sumNat ((List.range L.length).map (fun t =>
        if !isAnchorAt L t && L.getD t 0 == L.getD a 0 then 3 ^ (nonAnchorRank L t) else 0)) := by
    unfold base3IdxVal; simp [ha_anc]
  have htarget_le : sumNat ((List.range L.length).map (fun t =>
      if !isAnchorAt L t && L.getD t 0 == L.getD a 0 then 3 ^ (nonAnchorRank L t) else 0)) ≤ 3 ^ L.length := by
    have := sum_all_nonAnchors_le L (fun t => L.getD t 0 == L.getD a 0); omega
  have hle_sum := sumNat_map_le (List.range L.length)
    (fun t => (if t = a then 0 else if ht : t < P.length then (if P[t]'ht ∈ Bq then base3IdxVal L t else 0) else 0) +
              (if t = j then 3 ^ rk else 0))
    (fun t => (if !isAnchorAt L t && L.getD t 0 == L.getD a 0 then 3 ^ (nonAnchorRank L t) else 0) +
              (if !isAnchorAt L t && true && decide (nonAnchorRank L t < rk) then 3 ^ (nonAnchorRank L t) else 0))
    (fun t htR => by
      have htL := List.mem_range.mp htR
      have htP : t < P.length := by omega
      by_cases hta : t = a
      · subst hta
        have hne_j : t ≠ j := fun h => by rw [h, hj_na] at ha_anc; cases ha_anc
        simp only [hne_j, ↓reduceIte, Nat.add_zero]; exact Nat.zero_le _
      · simp only [hta, ↓reduceIte, htP, ↓reduceDIte]
        by_cases ht_anc : isAnchorAt L t = true
        · have hne_j : t ≠ j := fun h => by rw [h, hj_na] at ht_anc; cases ht_anc
          have ht_not_Bq : P[t]'htP ∉ Bq := fun hm => hta (ha_uniq_in_Bq t htL ht_anc (fun _ => hm))
          simp [ht_anc, hne_j, ht_not_Bq]
        · have ht_na : isAnchorAt L t = false := by cases h : isAnchorAt L t <;> simp_all
          have hval_t : base3IdxVal L t = 3 ^ (nonAnchorRank L t) := by unfold base3IdxVal; simp [ht_na]
          rw [hval_t]
          by_cases htj : t = j
          · subst htj
            unfold List.getD at ha_eq
            simp [ht_na, hj_not_Bq, ha_eq.symm, rk]
          · simp only [htj, ↓reduceIte, Nat.add_zero]
            by_cases hlt : nonAnchorRank L t < rk
            · by_cases hm : P[t]'htP ∈ Bq <;> simp [ht_na, hlt, hm]
            · have hgt : rk < nonAnchorRank L t :=
                Classical.byContradiction (fun hnot => htj (heq_rk t ht_na (by omega)))
              have hiff := hhigher t htL htP hgt ht_na
              by_cases hm : P[t]'htP ∈ Bq
              · have hc := hiff.mp hm
                unfold List.getD at hc
                simp [ht_na, hm, hc, hlt]
              · simp [ht_na, hm, hlt])
  rw [sumNat_map_add, sumNat_map_add, sum_range_singleton hjL] at hle_sum
  have hsum_a := sum_range_split_anchor haL haP haBq
  have hlow_bd := sum_nonAnchors_lt_bound L rk (fun _ => true)
  dsimp only [rk] at hle_sum hlow_bd
  omega

/-- Step 3 of F2: Under `base3Val P L`, ANY `IsProjEFX` partition `out` of `Fin m` into `n` bundles
    induces the EXACT equivalence relation of `L` on `P`! -/
theorem base3Val_unique_proj_efx {n m s : Nat}
    {P : List (Fin m)} (hPnd : P.Nodup) (hPlen : P.length = s)
    {L : List Nat} (hL : L ∈ rgfLists s n)
    {out : List (List (Fin m))}
    (hout_len : out.length = n)
    (hout_part : ∀ g : Fin m, sumNat (out.map (countIn g)) = 1)
    (hout_nd : ∀ B ∈ out, B.Nodup)
    (hefx : IsProjEFX (base3Val P L) P out) :
    ∀ (i j : Nat) (hi : i < P.length) (hj : j < P.length)
      (hiL : i < L.length) (hjL : j < L.length),
      (∃ B ∈ out, P[i]'hi ∈ B ∧ P[j]'hj ∈ B) ↔ L[i]'hiL = L[j]'hjL := by
  have hLp := rgfLists_props hL
  have hLlen : L.length = s := hLp.1
  obtain ⟨hex_bundle, huniq_bundle⟩ := unique_bundle_of_partition hout_part
  have hanc_per_bundle := each_bundle_unique_anchor hPnd hPlen hL hout_len hout_part hout_nd hefx
  have hmatch_all : ∀ (r : Nat) (j : Nat) (hjL : j < L.length) (hjP : j < P.length),
      L.length - nonAnchorRank L j ≤ r →
      ∀ (a : Nat) (haL : a < L.length) (haP : a < P.length),
        isAnchorAt L a = true → L.getD a 0 = L.getD j 0 →
        ∀ B ∈ out, P[a]'haP ∈ B → P[j]'hjP ∈ B := by
    intro r
    induction r with
    | zero => intro j hjL _ hle; have := nonAnchorRank_lt_len L j hjL; omega
    | succ r ih =>
      intro j hjL hjP hle a haL haP ha_anc ha_eq Bq hBq haBq
      by_cases hj_anc : isAnchorAt L j = true
      · have hjlt : L.getD j 0 < n := by
          have hget : L.getD j 0 = L[j]'hjL := by unfold List.getD; rw [List.getElem?_eq_getElem hjL]; rfl
          rw [hget]; exact hLp.2.1 _ (List.getElem_mem hjL)
        obtain ⟨_, _, _, _, hu_uniq⟩ := exists_unique_anchor hL (L.getD j 0) hjlt
        have hja : j = a := (hu_uniq j hjL hj_anc rfl).trans (hu_uniq a haL ha_anc ha_eq).symm
        subst hja; exact haBq
      · have hj_na : isAnchorAt L j = false := by cases h : isAnchorAt L j <;> simp_all
        apply Classical.byContradiction; intro hj_not_Bq
        obtain ⟨Bp, hBp, hjBp⟩ := hex_bundle (P[j]'hjP)
        obtain ⟨ap, hapL, hap_anc, hapBp, hap_uniq⟩ := hanc_per_bundle Bp hBp
        have hcp_ne_cq : L.getD ap 0 ≠ L.getD j 0 := by
          intro heq
          have hlt : L.getD j 0 < n := by
            have hget : L.getD j 0 = L[j]'hjL := by unfold List.getD; rw [List.getElem?_eq_getElem hjL]; rfl
            rw [hget]; exact hLp.2.1 _ (List.getElem_mem hjL)
          obtain ⟨_, _, _, _, hu_uniq⟩ := exists_unique_anchor hL (L.getD j 0) hlt
          have hap_a : ap = a := (hu_uniq ap hapL hap_anc heq).trans (hu_uniq a haL ha_anc ha_eq).symm
          subst hap_a
          have hBp_eq_Bq := huniq_bundle (P[ap]'haP) Bp Bq hBp hBq (hapBp haP) haBq
          rw [hBp_eq_Bq] at hjBp; exact hj_not_Bq hjBp
        have hhigher : ∀ (t : Nat) (htL : t < L.length) (htP : t < P.length),
            nonAnchorRank L j < nonAnchorRank L t → isAnchorAt L t = false →
            (P[t]'htP ∈ Bp ↔ L.getD t 0 = L.getD ap 0) ∧
            (P[t]'htP ∈ Bq ↔ L.getD t 0 = L.getD a 0) := by
          intro t htL htP hgt ht_na
          have htlt : L.getD t 0 < n := by
            have hget : L.getD t 0 = L[t]'htL := by unfold List.getD; rw [List.getElem?_eq_getElem htL]; rfl
            rw [hget]; exact hLp.2.1 _ (List.getElem_mem htL)
          obtain ⟨at_, hatL, hat_anc, hat_c, hat_uniq⟩ := exists_unique_anchor hL (L.getD t 0) htlt
          obtain ⟨Bt, hBt, hatBt⟩ := hex_bundle (P[at_]'(by omega))
          have htBt : P[t]'htP ∈ Bt := ih t htL htP (by omega) at_ hatL (by omega) hat_anc hat_c Bt hBt hatBt
          constructor
          · constructor
            · intro htBp
              have hBt_eq := huniq_bundle (P[t]'htP) Bt Bp hBt hBp htBt htBp
              rw [hBt_eq] at hatBt
              have heq_a := hap_uniq at_ hatL hat_anc (fun _ => hatBt)
              rw [← heq_a, hat_c]
            · intro hc_eq
              have heq_a := hat_uniq ap hapL hap_anc hc_eq.symm
              have hatBp : P[at_]'(by omega) ∈ Bp := by
                have hPeq : P[at_]'(by omega) = P[ap]'(by omega) := by congr 1; exact heq_a.symm
                rw [hPeq]; exact hapBp (by omega)
              have hBt_eq := huniq_bundle (P[at_]'(by omega)) Bt Bp hBt hBp hatBt hatBp
              rwa [← hBt_eq]
          · constructor
            · intro htBq
              have hBt_eq := huniq_bundle (P[t]'htP) Bt Bq hBt hBq htBt htBq
              rw [hBt_eq] at hatBt
              obtain ⟨aq, _, _, _, haq_uniq⟩ := hanc_per_bundle Bq hBq
              have ha_eq_aq := haq_uniq a haL ha_anc (fun _ => haBq)
              have hat_eq_aq := haq_uniq at_ hatL hat_anc (fun _ => hatBt)
              rw [← ha_eq_aq] at hat_eq_aq; rw [← hat_eq_aq, hat_c]
            · intro hc_eq
              have heq_a := hat_uniq a haL ha_anc hc_eq.symm
              have hatBq : P[at_]'(by omega) ∈ Bq := by
                have hPeq : P[at_]'(by omega) = P[a]'haP := by congr 1; exact heq_a.symm
                rw [hPeq]; exact haBq
              have hBt_eq := huniq_bundle (P[at_]'(by omega)) Bt Bq hBt hBq hatBt hatBq
              rwa [← hBt_eq]
        have heq_rk : ∀ (t : Nat), isAnchorAt L t = false → nonAnchorRank L t = nonAnchorRank L j → t = j := by
          intro t ht_na hrk
          by_cases hlt : t < j
          · have := nonAnchorRank_strict_mono L hlt ht_na; omega
          · by_cases hgt : j < t
            · have := nonAnchorRank_strict_mono L hgt hj_na; omega
            · omega
        have hgeom := geom_sum_three_lt (nonAnchorRank L j)
        have hBp_lb := bp_lower_bound hPnd hPlen hLlen (hout_nd Bp hBp) hapL hap_anc (by omega) (hapBp (by omega))
          hjL hjP hj_na hjBp hcp_ne_cq heq_rk (fun t htL htP hgt ht_na => (hhigher t htL htP hgt ht_na).1)
        obtain ⟨aq, _, _, _, haq_uniq⟩ := hanc_per_bundle Bq hBq
        have ha_eq_aq := haq_uniq a haL ha_anc (fun _ => haBq)
        have hBq_ub := bq_upper_bound hPnd hPlen hLlen (hout_nd Bq hBq) haL ha_anc haP haBq
          (fun t htL ht_anc htBq => (haq_uniq t htL ht_anc htBq).trans ha_eq_aq.symm)
          hjL hjP hj_na hj_not_Bq ha_eq heq_rk (fun t htL htP hgt ht_na => (hhigher t htL htP hgt ht_na).2)
        have hefx_j := hefx.2 Bp hBp Bq hBq (P[j]'hjP) hjBp (List.getElem_mem hjP)
        omega
  intro i j hi hj hiL hjL
  have hgi : L.getD i 0 = L[i]'hiL := by unfold List.getD; rw [List.getElem?_eq_getElem hiL]; rfl
  have hgj : L.getD j 0 = L[j]'hjL := by unfold List.getD; rw [List.getElem?_eq_getElem hjL]; rfl
  have hilt : L.getD i 0 < n := by rw [hgi]; exact hLp.2.1 _ (List.getElem_mem hiL)
  have hjlt : L.getD j 0 < n := by rw [hgj]; exact hLp.2.1 _ (List.getElem_mem hjL)
  obtain ⟨ai, haiL, hai_anc, hai_c, _⟩ := exists_unique_anchor hL (L.getD i 0) hilt
  obtain ⟨aj, hajL, haj_anc, haj_c, _⟩ := exists_unique_anchor hL (L.getD j 0) hjlt
  obtain ⟨Bi, hBi, haiBi⟩ := hex_bundle (P[ai]'(by omega))
  obtain ⟨Bj, hBj, hajBj⟩ := hex_bundle (P[aj]'(by omega))
  have hiBi : P[i]'hi ∈ Bi := hmatch_all L.length i hiL hi (by omega) ai haiL (by omega) hai_anc hai_c Bi hBi haiBi
  have hjBj : P[j]'hj ∈ Bj := hmatch_all L.length j hjL hj (by omega) aj hajL (by omega) haj_anc haj_c Bj hBj hajBj
  constructor
  · rintro ⟨B, hB, hiB, hjB⟩
    have hBi_eq := huniq_bundle (P[i]'hi) Bi B hBi hB hiBi hiB
    have hBj_eq := huniq_bundle (P[j]'hj) Bj B hBj hB hjBj hjB
    rw [hBi_eq] at haiBi; rw [hBj_eq] at hajBj
    obtain ⟨_, _, _, _, hab_uniq⟩ := hanc_per_bundle B hB
    have heq : ai = aj := (hab_uniq ai haiL hai_anc (fun _ => haiBi)).trans (hab_uniq aj hajL haj_anc (fun _ => hajBj)).symm
    rw [← hgi, ← hgj, ← hai_c, heq, haj_c]
  · intro hLij
    have heq_c : L.getD i 0 = L.getD j 0 := by rw [hgi, hgj, hLij]
    obtain ⟨_, _, _, _, hu_uniq⟩ := exists_unique_anchor hL (L.getD i 0) hilt
    have heq_a : ai = aj := (hu_uniq ai haiL hai_anc hai_c).trans (hu_uniq aj hajL haj_anc (haj_c.trans heq_c.symm)).symm
    have haiBj : P[ai]'(by omega) ∈ Bj := by
      have hPeq : P[ai]'(by omega) = P[aj]'(by omega) := by congr 1
      rw [hPeq]; exact hajBj
    have hBi_eq := huniq_bundle (P[ai]'(by omega)) Bi Bj hBi hBj haiBi haiBj
    rw [← hBi_eq] at hjBj
    exact ⟨Bi, hBi, hiBi, hjBj⟩

/-! ## Section 4: Prefix Binary-Split Descent & Main Theorem F2 -/

private theorem subsetNatVal_uniform_of_support {m : Nat} (X Y : Fin m → Bool)
    (C : List (Fin m)) (v : Fin m → Nat)
    (hsupp : ∀ g : Fin m, 0 < v g → g ∈ C) :
    ((∀ g ∈ C, !(X g && !(Y g)) = true) → subsetNatVal v X ≤ subsetNatVal v Y) ∧
    ((∀ g ∈ C, (X g && !(Y g)) = true) → (∃ g, 0 < v g) → ¬(subsetNatVal v X ≤ subsetNatVal v Y)) := by
  constructor
  · intro hL
    unfold subsetNatVal
    apply sumNat_map_le
    intro g _
    by_cases hpos : 0 < v g
    · have hgC := hL g (hsupp g hpos)
      cases hx : X g <;> cases hy : Y g <;> simp [hx, hy] at hgC ⊢
    · have hv0 : v g = 0 := by omega
      simp [hv0]
  · intro hR ⟨g0, hg0⟩
    unfold subsetNatVal
    have hY0 : sumNat ((allFin m).map (fun g => if Y g then v g else 0)) = 0 := by
      have h0 : ∀ g ∈ allFin m, (if Y g then v g else 0) = 0 := by
        intro g _
        by_cases hpos : 0 < v g
        · have hgR := hR g (hsupp g hpos)
          cases hx : X g <;> cases hy : Y g <;> simp [hx, hy] at hgR ⊢
        · have hv0 : v g = 0 := by omega
          simp [hv0]
      rw [sumNat_map_congr h0, sumNat_map_const]; simp
    have hX_pos : 0 < sumNat ((allFin m).map (fun g => if X g then v g else 0)) := by
      have hg0R := hR g0 (hsupp g0 hg0)
      have hXg0 : X g0 = true := by cases hx : X g0 <;> simp [hx] at hg0R ⊢
      have hle := le_sumNat_of_mem (fun g => if X g then v g else 0) (mem_allFin m g0)
      simp only [hXg0, ↓reduceIte] at hle; omega
    omega

private theorem leaf_contradiction_of_gt_n {n m k : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (out : List (List (Fin m))) (C : List (Fin m)) (hnd : C.Nodup) (hC_gt : n < C.length)
    (hok : ∀ v : Fin m → Nat, (∃ g, 0 < v g) → (∀ g, 0 < v g → g ∈ C) →
      ExistentialKWitnessNat v n k out) : False := by
  cases hC : C with
  | nil => rw [hC] at hC_gt; simp at hC_gt
  | cons c0 _ =>
    have hc0 : c0 ∈ C := by rw [hC]; exact List.mem_cons_self ..
    have hvalid0 := hok (fun g => if g = c0 then 1 else 0) ⟨c0, by simp⟩ (fun g hg => by
      by_cases h : g = c0
      · exact h ▸ hc0
      · simp [h] at hg)
    rcases hvalid0 with ⟨hout_len, hout_part, hout_nd, _⟩
    have hex_b := (unique_bundle_of_partition hout_part).1
    let ownerB : Fin m → List (Fin m) := fun x => Classical.choose (hex_b x)
    have hnot_inj : ¬(∀ a ∈ C, ∀ b ∈ C, ownerB a = ownerB b → a = b) := by
      intro hinj
      have hle_out := nodup_length_le_of_inj_map C out ownerB hnd
        (fun x _ => (Classical.choose_spec (hex_b x)).1) hinj
      omega
    have hex_pair : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ownerB a = ownerB b := by
      apply Classical.byContradiction; intro hno
      exact hnot_inj (fun a ha b hb heq => Classical.byContradiction (fun hne => hno ⟨a, ha, b, hb, hne, heq⟩))
    obtain ⟨a, haC, b, hbC, hab, hbeq⟩ := hex_pair
    have ha_sp := Classical.choose_spec (hex_b a)
    have hb_sp := Classical.choose_spec (hex_b b)
    let B1 := Classical.choose (hex_b a)
    have hB1_out : B1 ∈ out := ha_sp.1
    have haB1 : a ∈ B1 := ha_sp.2
    have hbB1 : b ∈ B1 := by
      have h1 : Classical.choose (hex_b b) = B1 := hbeq.symm
      rw [← h1]; exact hb_sp.2
    have hv2_ok := hok (twoVal a b) ⟨a, by unfold twoVal; simp [hab]⟩
      (fun g hg => by
        unfold twoVal at hg
        by_cases h1 : g = a
        · exact h1 ▸ haC
        · by_cases h2 : g = b
          · exact h2 ▸ hbC
          · simp [h1, h2] at hg)
    have her_len := eraseOne_length_of_mem hB1_out
    cases her : eraseOne B1 out with
    | nil => rw [her] at her_len; simp at her_len; omega
    | cons B2 _ =>
      have hB2_er : B2 ∈ eraseOne B1 out := by rw [her]; exact List.mem_cons_self ..
      have hB2_out : B2 ∈ out := mem_of_mem_eraseOne hB2_er
      have ha_not_B2 : a ∉ B2 := by
        intro hm
        have hsp1 := sumNat_map_eraseOne (countIn a) hB1_out
        have hsp2 := sumNat_map_eraseOne (countIn a) hB2_er
        have c1 := mem_iff_countIn_pos.mp haB1; have c2 := mem_iff_countIn_pos.mp hm
        have hp := hout_part a; omega
      have hb_not_B2 : b ∉ B2 := by
        intro hm
        have hsp1 := sumNat_map_eraseOne (countIn b) hB1_out
        have hsp2 := sumNat_map_eraseOne (countIn b) hB2_er
        have c1 := mem_iff_countIn_pos.mp hbB1; have c2 := mem_iff_countIn_pos.mp hm
        have hp := hout_part b; omega
      have hB2_val0 : listNatVal (twoVal a b) B2 = 0 := by
        have hAux : ∀ (M : List (Fin m)), a ∉ M → b ∉ M → listNatVal (twoVal a b) M = 0 := by
          intro M ha' hb'; induction M with | nil => rfl | cons x xs ihx =>
            simp only [List.mem_cons, not_or] at ha' hb'
            have hxa : x ≠ a := fun h => ha'.1 h.symm
            have hxb : x ≠ b := fun h => hb'.1 h.symm
            simp [listNatVal, twoVal, hxa, hxb, ihx ha'.2 hb'.2]
        exact hAux B2 ha_not_B2 hb_not_B2
      have hB1_val2 : 2 ≤ listNatVal (twoVal a b) B1 := by
        have h2 := two_mem_val_le (twoVal a b) (hout_nd B1 hB1_out) haB1 hbB1 hab
        have hva : twoVal a b a = 1 := by unfold twoVal; simp [hab]
        have hvb : twoVal a b b = 1 := by unfold twoVal; simp [Ne.symm hab]
        omega
      obtain ⟨W, _, _, hWlen, hWef1⟩ := hv2_ok.2.2.2 B1 hB1_out
      have hB1_len : 1 ≤ B1.length := by
        cases h : B1 with
        | nil => rw [h] at haB1; cases haB1
        | cons _ _ => simp
      cases hW : W with
      | nil => rw [hW] at hWlen; simp at hWlen; omega
      | cons w _ =>
        have hbd := hWef1 w (by rw [hW]; exact List.mem_cons_self ..) B2 hB2_out
        have hw_le1 : twoVal a b w ≤ 1 := by
          unfold twoVal
          by_cases h1 : w = a
          · subst h1; simp [hab]
          · by_cases h2 : w = b
            · subst h2; simp [Ne.symm hab]
            · simp [h1, h2]
        rw [hB2_val0] at hbd; omega

private theorem f2_prefix_descend {n m k s : Nat} (hn : 2 ≤ n) (hk : 1 ≤ k) (hns : n ≤ s) :
    ∀ (r : Nat) (t : OrderedAllocTree n m) (C : List (Fin m)),
      C.Nodup → s * 2 ^ r ≤ C.length →
      (∀ v : Fin m → Nat, (∃ g, 0 < v g) → (∀ g, 0 < v g → g ∈ C) →
        ExistentialKWitnessNat v n k (evalOrderedTree v t)) →
      ∃ (t' : OrderedAllocTree n m) (C' : List (Fin m)),
        C'.Nodup ∧ (∀ x ∈ C', x ∈ C) ∧ s ≤ C'.length ∧ r + orderedTreeDepth t' ≤ orderedTreeDepth t ∧
        ∀ v : Fin m → Nat, (∃ g, 0 < v g) → (∀ g, 0 < v g → g ∈ C') →
          evalOrderedTree v t = evalOrderedTree v t' := by
  intro r
  induction r with
  | zero =>
    intro t C hnd hle _
    exact ⟨t, C, hnd, (fun _ h => h), by simpa using hle, by simp, fun _ _ _ => rfl⟩
  | succ r ih =>
    intro t C hnd hle hok
    cases t with
    | leaf out =>
      have hC_gt : n < C.length := by
        have hp : 2 ≤ 2 ^ (r + 1) := by rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := r) (by omega); omega
        have hm : s * 2 ≤ s * 2 ^ (r + 1) := Nat.mul_le_mul_left s hp
        omega
      exact False.elim (leaf_contradiction_of_gt_n hn hk out C hnd hC_gt hok)
    | query X Y yes no =>
      let p := fun x => X x && !(Y x)
      let L := C.filter (fun x => !(p x))
      let R := C.filter p
      have hlen : L.length + R.length = C.length := by
        dsimp only [L, R]; clear hok hnd hle
        induction C with
        | nil => rfl
        | cons x xs ihc => cases h : p x <;> simp [List.filter, h] <;> omega
      rw [Nat.pow_succ, ← Nat.mul_assoc] at hle
      by_cases hLbig : s * 2 ^ r ≤ L.length
      · have hokL : ∀ v : Fin m → Nat, (∃ g, 0 < v g) → (∀ g, 0 < v g → g ∈ L) →
            ExistentialKWitnessNat v n k (evalOrderedTree v yes) := by
          intro v hne hsupp
          have hsub : ∀ g, 0 < v g → g ∈ C := fun g hg => (List.mem_filter.mp (hsupp g hg)).1
          have hunif := (subsetNatVal_uniform_of_support X Y L v hsupp).1
            (fun g hg => (List.mem_filter.mp hg).2)
          have hv_ok := hok v hne hsub
          rw [evalOrderedTree, ite_eq_left hunif] at hv_ok; exact hv_ok
        obtain ⟨t', C', hnd', hC'L, hs', hdep', heval'⟩ := ih yes L (nodup_filter _ hnd) hLbig hokL
        refine ⟨t', C', hnd', (fun x hx => (List.mem_filter.mp (hC'L x hx)).1), hs', ?_, ?_⟩
        · have hd : orderedTreeDepth (OrderedAllocTree.query X Y yes no) =
              1 + max (orderedTreeDepth yes) (orderedTreeDepth no) := rfl
          have hm := Nat.le_max_left (orderedTreeDepth yes) (orderedTreeDepth no)
          omega
        · intro v hne hsupp
          have hsuppL : ∀ g, 0 < v g → g ∈ L := fun g hg => hC'L g (hsupp g hg)
          have hunif := (subsetNatVal_uniform_of_support X Y L v hsuppL).1
            (fun g hg => (List.mem_filter.mp hg).2)
          have hq : evalOrderedTree v (OrderedAllocTree.query X Y yes no) = evalOrderedTree v yes := by
            rw [evalOrderedTree]; exact ite_eq_left hunif
          exact hq.trans (heval' v hne hsupp)
      · have hRbig : s * 2 ^ r ≤ R.length := by omega
        have hokR : ∀ v : Fin m → Nat, (∃ g, 0 < v g) → (∀ g, 0 < v g → g ∈ R) →
            ExistentialKWitnessNat v n k (evalOrderedTree v no) := by
          intro v hne hsupp
          have hsub : ∀ g, 0 < v g → g ∈ C := fun g hg => (List.mem_filter.mp (hsupp g hg)).1
          have hunif := (subsetNatVal_uniform_of_support X Y R v hsupp).2
            (fun g hg => (List.mem_filter.mp hg).2) hne
          have hv_ok := hok v hne hsub
          rw [evalOrderedTree, ite_eq_right hunif] at hv_ok; exact hv_ok
        obtain ⟨t', C', hnd', hC'R, hs', hdep', heval'⟩ := ih no R (nodup_filter _ hnd) hRbig hokR
        refine ⟨t', C', hnd', (fun x hx => (List.mem_filter.mp (hC'R x hx)).1), hs', ?_, ?_⟩
        · have hd : orderedTreeDepth (OrderedAllocTree.query X Y yes no) =
              1 + max (orderedTreeDepth yes) (orderedTreeDepth no) := rfl
          have hm := Nat.le_max_right (orderedTreeDepth yes) (orderedTreeDepth no)
          omega
        · intro v hne hsupp
          have hsuppR : ∀ g, 0 < v g → g ∈ R := fun g hg => hC'R g (hsupp g hg)
          have hunif := (subsetNatVal_uniform_of_support X Y R v hsuppR).2
            (fun g hg => (List.mem_filter.mp hg).2) hne
          have hq : evalOrderedTree v (OrderedAllocTree.query X Y yes no) = evalOrderedTree v no := by
            rw [evalOrderedTree]; exact ite_eq_right hunif
          exact hq.trans (heval' v hne hsupp)

/-- **Theorem F2 (Stirling Joint Lower Bound, Formally Verified in Lean 4.35)**:
    For ALL `m ≥ n ≥ 2`, `k ≥ 1`, `n ≤ s ≤ min m (n + k - 1)`, and `r` with `s * 2 ^ r ≤ m`,
    ANY deterministic comparison decision tree `T` solving even existential (uncertified)
    `k`-witness EF1 satisfies:
      `stirling2 s n * 2 ^ r ≤ 2 ^ (orderedTreeDepth T)`. -/
theorem f2_stirling_joint_lower_bound (n m k s r : Nat)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hns : n ≤ s) (hsk : s ≤ n + k - 1)
    (hrm : s * 2 ^ r ≤ m)
    (T : OrderedAllocTree n m)
    (hT : ∀ v : Fin m → Nat, ExistentialKWitnessNat v n k (evalOrderedTree v T)) :
    stirling2 s n * 2 ^ r ≤ 2 ^ (orderedTreeDepth T) := by
  obtain ⟨t', C', hC'nd, _, hC's, hdep, heval⟩ :=
    f2_prefix_descend hn hk hns r T (allFin m) (nodup_allFin m)
      (by rw [allFin_length]; exact hrm) (fun v _ _ => hT v)
  let P := C'.take s
  have hPnd : P.Nodup := by
    have hsp : P ++ C'.drop s = C' := List.take_append_drop s C'
    rw [← hsp, List.nodup_append] at hC'nd; exact hC'nd.1
  have hPlen : P.length = s := by dsimp only [P]; rw [List.length_take]; omega
  have hPsub : ∀ g ∈ P, g ∈ C' := fun g hg => by
    have hsp : P ++ C'.drop s = C' := List.take_append_drop s C'
    rw [← hsp]; exact List.mem_append_left _ hg
  have hmap_mem : ∀ L ∈ rgfLists s n, evalOrderedTree (base3Val P L) t' ∈ orderedTreeLeaves t' :=
    fun L _ => evalOrderedTree_mem_leaves (base3Val P L) t'
  have hmap_inj : ∀ L1 ∈ rgfLists s n, ∀ L2 ∈ rgfLists s n,
      evalOrderedTree (base3Val P L1) t' = evalOrderedTree (base3Val P L2) t' → L1 = L2 := by
    intro L1 hL1 L2 hL2 heq_out
    have hp1 := rgfLists_props hL1
    have hp2 := rgfLists_props hL2
    have hpos1 : ∀ g, 0 < base3Val P L1 g ↔ g ∈ P := base3Val_pos_iff hPnd (by omega)
    have hpos2 : ∀ g, 0 < base3Val P L2 g ↔ g ∈ P := base3Val_pos_iff hPnd (by omega)
    have hP0 : 0 < P.length := by omega
    have hne1 : ∃ g, 0 < base3Val P L1 g := ⟨P[0]'hP0, (hpos1 _).mpr (List.getElem_mem hP0)⟩
    have hne2 : ∃ g, 0 < base3Val P L2 g := ⟨P[0]'hP0, (hpos2 _).mpr (List.getElem_mem hP0)⟩
    have hT1 := hT (base3Val P L1)
    have hT2 := hT (base3Val P L2)
    rw [heval (base3Val P L1) hne1 (fun g hg => hPsub g ((hpos1 g).mp hg))] at hT1
    rw [heval (base3Val P L2) hne2 (fun g hg => hPsub g ((hpos2 g).mp hg))] at hT2
    rw [← heq_out] at hT2
    have hefx1 := existential_kwitness_implies_proj_efx hn hk hns hsk hPnd hPlen hpos1 hT1
    have hefx2 := existential_kwitness_implies_proj_efx hn hk hns hsk hPnd hPlen hpos2 hT2
    have huniq1 := base3Val_unique_proj_efx hPnd hPlen hL1 hT1.1 hT1.2.1 hT1.2.2.1 hefx1
    have huniq2 := base3Val_unique_proj_efx hPnd hPlen hL2 hT2.1 hT2.2.1 hT2.2.2.1 hefx2
    apply rgfLists_eq_of_same_equiv hL1 hL2
    intro i j hi1 hj1 hi2 hj2
    have hiP : i < P.length := by omega
    have hjP : j < P.length := by omega
    exact (huniq1 i j hiP hjP hi1 hj1).symm.trans (huniq2 i j hiP hjP hi2 hj2)
  have hS_le : stirling2 s n ≤ (orderedTreeLeaves t').length := by
    rw [← rgfLists_length s n]
    exact nodup_length_le_of_inj_map (rgfLists s n) (orderedTreeLeaves t')
      (fun L => evalOrderedTree (base3Val P L) t') (rgfLists_nodup s n) hmap_mem hmap_inj
  have hpow_t' := Nat.le_trans hS_le (orderedTreeLeaves_length_le_pow t')
  have hmul := Nat.mul_le_mul_right (2 ^ r) hpow_t'
  rw [← Nat.pow_add] at hmul
  exact Nat.le_trans hmul (powTwoMonotone (by omega))

/-- Elementary lower bound on Stirling numbers of the second kind:
    for all `n ≥ 1` and `s ≥ n`, `n ^ (s - n) ≤ stirling2 s n`. -/
theorem stirling2_ge_pow (s n : Nat) (hn : 1 ≤ n) (hns : n ≤ s) :
    n ^ (s - n) ≤ stirling2 s n := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases heq : n = s + 1
    · subst heq
      have hdiag : ∀ t, stirling2 t t = 1 := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
          have hzero : ∀ a b, a < b → stirling2 a b = 0 := by
            intro a
            induction a with
            | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
            | succ a iha =>
              intro b hb; cases b with
              | zero => omega
              | succ b => simp [stirling2, iha b (by omega), iha (b + 1) (by omega)]
          simp [stirling2, iht, hzero t (t + 1) (by omega)]
      simp [hdiag]
    · have hle : n ≤ s := by omega
      have hprev := ih hle
      cases n with
      | zero => omega
      | succ n' =>
        have hstep : (n' + 1) * stirling2 s (n' + 1) ≤ stirling2 (s + 1) (n' + 1) := by
          simp [stirling2]
        have hsub : s + 1 - (n' + 1) = (s - (n' + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm]
        exact Nat.le_trans (Nat.mul_le_mul_left (n' + 1) hprev) hstep

/-- **Theorem F2 Explicit Exponential Corollary**:
    For all `m ≥ n ≥ 2`, `k ≥ 1`, `n ≤ s ≤ n + k - 1`, and `s * 2 ^ r ≤ m`,
      `n ^ (s - n) * 2 ^ r ≤ 2 ^ (orderedTreeDepth T)`. -/
theorem f2_explicit_pow_lower_bound (n m k s r : Nat)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hns : n ≤ s) (hsk : s ≤ n + k - 1)
    (hrm : s * 2 ^ r ≤ m)
    (T : OrderedAllocTree n m)
    (hT : ∀ v : Fin m → Nat, ExistentialKWitnessNat v n k (evalOrderedTree v T)) :
    n ^ (s - n) * 2 ^ r ≤ 2 ^ (orderedTreeDepth T) :=
  Nat.le_trans (Nat.mul_le_mul_right (2 ^ r) (stirling2_ge_pow s n (by omega) hns))
    (f2_stirling_joint_lower_bound n m k s r hn hk hns hsk hrm T hT)

#print axioms f2_stirling_joint_lower_bound
#print axioms f2_explicit_pow_lower_bound

end EFXQuery
