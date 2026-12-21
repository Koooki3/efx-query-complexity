import EFXQuery.TheoremE

/-!
# Theorem E-Sorted: Computable Valuation-Free `O(k n^2 log n log m)` Algorithm & Meta-E0 Instance

This module formalizes **E-Sorted** (replacing the `O(n)` min-bundle scan per subdivision step
with a comparison-maintained sorted order of active bundles via binary insertion):
1. `binInsertFuel`, `binInsertChecked`, `binSortChecked`, `subdivStepSortedRaw`,
   `subdivPassSortedRaw`, `subdivHalvingSortedRaw`, `subdivAllSortedRaw`, `sortedRawBalancer`,
   and `runTheoremESorted` are **100% computable and valuation-FREE** (taking only `RawOracle m σ`;
   zero `noncomputable`, zero `Classical.choose`).
2. `SortedBy v S ord` is preserved under **arbitrary stateful non-consistent adversarial ties**.
3. `sortedRawBalancer` instantiates BOTH `RawBalancerSound` and `RawBalancerReplayDet` from the
   executable **Meta-Theorem E0** (`runLockAndEvict`), directly yielding:
   - `theoremE_sorted_correct`: complete certified `k`-witness EF1 in at most
     `(n * k + n) * (2 * (n - 1) + n * ceilLog2 n + n * (1 + 2 * ceilLog2 n) * (1 + ceilLog2 m))`
     comparison queries (`O(k n^2 log n log m)`).
   - `theoremE_sorted_valuation_independent`: exact answer-history replay determinism,
     identical-answer-history bisimulation, and `calls = trace.length` (standard axioms only).
-/

namespace EFXQuery

/-! ## Section 1: Pure List & Binary-Insertion Query Bound Helpers -/

private theorem le_two_pow_ceilLog2Aux : ∀ (fuel n : Nat), n ≤ fuel → n ≤ 2 ^ ceilLog2Aux fuel n
  | 0, n, hn => by cases n with | zero => simp [ceilLog2Aux] | succ _ => omega
  | fuel + 1, n, hn => by
    unfold ceilLog2Aux
    by_cases h1 : n ≤ 1
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      have ih := le_two_pow_ceilLog2Aux fuel ((n + 1) / 2) (by omega)
      have hpow : 2 ^ (1 + ceilLog2Aux fuel ((n + 1) / 2)) = 2 * 2 ^ ceilLog2Aux fuel ((n + 1) / 2) := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      omega

theorem le_two_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n :=
  le_two_pow_ceilLog2Aux n n (Nat.le_refl n)

theorem lt_two_pow_ceilLog2 {n : Nat} (hn : 1 ≤ n) : n - 1 < 2 ^ ceilLog2 n := by
  have h1 := le_two_pow_ceilLog2 n
  omega

private theorem take_append_prefix_eq {A : Type} (xs ys : List A) :
    (xs ++ ys).take xs.length = xs := by
  induction xs with | nil => simp | cons a rest ih => simp [ih]

private theorem list_length_le_of_nodup_subset {A : Type} [DecidableEq A] :
    ∀ (xs ys : List A), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, ys, hnd, hsub => by
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hnd_r := (List.nodup_cons.mp hnd).2
    have ha_not := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ x ∈ rest, x ∈ eraseOne a ys := by
      intro x hx
      have hxy := hsub x (List.mem_cons_of_mem _ hx)
      have hxa : x ≠ a := fun h => ha_not (h ▸ hx)
      clear ha ha_not hnd_r hnd hsub
      induction ys with
      | nil => cases hxy
      | cons b bs ihb =>
        unfold eraseOne
        by_cases hba : b = a
        · subst hba; simp only [↓reduceIte]
          rcases List.mem_cons.mp hxy with rfl | hb'
          · exact False.elim (hxa rfl)
          · exact hb'
        · simp only [hba, ↓reduceIte]
          rcases List.mem_cons.mp hxy with rfl | hb'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ihb hb')
    have hrec := list_length_le_of_nodup_subset rest (eraseOne a ys) hnd_r hsub'
    have hlen := eraseOne_length_of_mem ha
    simp only [List.length_cons]; omega

private theorem list_length_eq_of_nodup_mem_iff {A : Type} [DecidableEq A]
    {xs ys : List A} (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ z, z ∈ xs ↔ z ∈ ys) :
    xs.length = ys.length :=
  Nat.le_antisymm
    (list_length_le_of_nodup_subset xs ys hx (fun z hz => (hiff z).mp hz))
    (list_length_le_of_nodup_subset ys xs hy (fun z hz => (hiff z).mpr hz))

/-- List permutation-as-membership + `Nodup` preservation for `eraseOrd`. -/
private def eraseOrd {n : Nat} (u : Fin n) (xs : List (Fin n)) : List (Fin n) :=
  eraseOne u xs

private theorem mem_eraseOrd {n : Nat} {u x : Fin n} {xs : List (Fin n)} (hnd : xs.Nodup) :
    x ∈ eraseOrd u xs ↔ x ∈ xs ∧ x ≠ u :=
  mem_eraseOne_iff hnd

private theorem nodup_eraseOrd {n : Nat} {u : Fin n} {xs : List (Fin n)} (hnd : xs.Nodup) :
    (eraseOrd u xs).Nodup :=
  nodup_eraseOne hnd

private theorem binInsert_left_inv {n : Nat} {u piv : Fin n} {left right xs ins : List (Fin n)}
    (hsplit : left ++ piv :: right = xs) (hu_not : u ∉ xs) (hnd : xs.Nodup)
    (hmem : ∀ y, y ∈ ins ↔ y = u ∨ y ∈ left) (hnd_ins : ins.Nodup) (hlen_ins : ins.length = left.length + 1) :
    (∀ y, y ∈ ins ++ piv :: right ↔ y = u ∨ y ∈ xs) ∧
    (ins ++ piv :: right).Nodup ∧
    (ins ++ piv :: right).length = xs.length + 1 := by
  have hnd_sp : (left ++ piv :: right).Nodup := by rw [hsplit]; exact hnd
  have hnd_PR : (piv :: right).Nodup := (List.nodup_append.mp hnd_sp).2.1
  have hdisj : ∀ x ∈ left, ∀ y ∈ piv :: right, x ≠ y := (List.nodup_append.mp hnd_sp).2.2
  have hu_ne_piv : u ≠ piv := fun h => hu_not (by rw [← hsplit, h]; exact List.mem_append_right _ (List.mem_cons_self ..))
  have hu_not_R : u ∉ right := fun h => hu_not (by rw [← hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hlen_sp : left.length + (right.length + 1) = xs.length := by
    have := congrArg List.length hsplit; simp only [List.length_append, List.length_cons] at this; omega
  refine ⟨?_, ?_, ?_⟩
  · intro y; rw [List.mem_append, hmem y, ← hsplit, List.mem_append]
    constructor
    · rintro ((rfl | hL) | hR)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hL)
      · exact Or.inr (Or.inr hR)
    · rintro (rfl | hL | hR)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hL)
      · exact Or.inr hR
  · exact List.nodup_append.mpr ⟨hnd_ins, hnd_PR, fun x hx y hy => by
      rcases (hmem x).mp hx with rfl | hxL
      · rcases List.mem_cons.mp hy with rfl | hyR
        · exact hu_ne_piv
        · exact fun h => hu_not_R (h ▸ hyR)
      · exact hdisj x hxL y hy⟩
  · simp only [List.length_append, List.length_cons, hlen_ins]; omega

private theorem binInsert_right_inv {n : Nat} {u piv : Fin n} {left right xs ins : List (Fin n)}
    (hsplit : left ++ piv :: right = xs) (hu_not : u ∉ xs) (hnd : xs.Nodup)
    (hmem : ∀ y, y ∈ ins ↔ y = u ∨ y ∈ right) (hnd_ins : ins.Nodup) (hlen_ins : ins.length = right.length + 1) :
    (∀ y, y ∈ left ++ piv :: ins ↔ y = u ∨ y ∈ xs) ∧
    (left ++ piv :: ins).Nodup ∧
    (left ++ piv :: ins).length = xs.length + 1 := by
  have hnd_sp : (left ++ piv :: right).Nodup := by rw [hsplit]; exact hnd
  have hnd_L : left.Nodup := (List.nodup_append.mp hnd_sp).1
  have hnd_PR : (piv :: right).Nodup := (List.nodup_append.mp hnd_sp).2.1
  have hdisj : ∀ x ∈ left, ∀ y ∈ piv :: right, x ≠ y := (List.nodup_append.mp hnd_sp).2.2
  have hpiv_not_R : piv ∉ right := (List.nodup_cons.mp hnd_PR).1
  have hu_not_L : u ∉ left := fun h => hu_not (by rw [← hsplit]; exact List.mem_append_left _ h)
  have hu_ne_piv : u ≠ piv := fun h => hu_not (by rw [← hsplit, h]; exact List.mem_append_right _ (List.mem_cons_self ..))
  have hlen_sp : left.length + (right.length + 1) = xs.length := by
    have := congrArg List.length hsplit; simp only [List.length_append, List.length_cons] at this; omega
  refine ⟨?_, ?_, ?_⟩
  · intro y; rw [List.mem_append, List.mem_cons, hmem y, ← hsplit, List.mem_append, List.mem_cons]
    constructor
    · rintro (hL | rfl | (rfl | hR))
      · exact Or.inr (Or.inl hL)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr hR))
    · rintro (rfl | hL | rfl | hR)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl hL
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr hR))
  · exact List.nodup_append.mpr ⟨hnd_L, List.nodup_cons.mpr ⟨fun hp => by
      rcases (hmem piv).mp hp with heq | hR
      · exact hu_ne_piv heq.symm
      · exact hpiv_not_R hR,
      hnd_ins⟩, fun x hx y hy => by
      rcases List.mem_cons.mp hy with rfl | hyR
      · exact hdisj x hx y (List.mem_cons_self ..)
      · rcases (hmem y).mp hyR with rfl | hyR0
        · exact fun h => hu_not_L (h ▸ hx)
        · exact hdisj x hx y (List.mem_cons_of_mem _ hyR0)⟩
  · simp only [List.length_append, List.length_cons, hlen_ins]; omega

/-- Structurally recursive binary insertion keeping `mem` and `Nodup` invariant. -/
def binInsertFuel {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1)
    (u : Fin n) (hu : u ∈ S.active) :
    (fuel : Nat) → (xs : List (Fin n)) → (∀ y ∈ xs, y ∈ S.active) → u ∉ xs → xs.Nodup →
    ExecState m σ →
    { p : List (Fin n) × ExecState m σ //
      (∀ y, y ∈ p.1 ↔ y = u ∨ y ∈ xs) ∧ p.1.Nodup ∧ p.1.length = xs.length + 1 }
  | 0, xs, _, hu_not, hnd, es =>
    ⟨(u :: xs, es), (fun y => by simp), List.nodup_cons.mpr ⟨hu_not, hnd⟩, rfl⟩
  | fuel + 1, [], _, _, _, es =>
    ⟨([u], es), (fun y => by simp), by simp, rfl⟩
  | fuel + 1, a :: rest, hxs, hu_not, hnd, es =>
    let mid := (a :: rest).length / 2
    let left := (a :: rest).take mid
    let rightWithPiv := (a :: rest).drop mid
    match hdrop : rightWithPiv with
    | [] =>
      False.elim (by
        have h1 : rightWithPiv.length = 0 := congrArg List.length hdrop
        have h2 : 0 < rightWithPiv.length := by dsimp only [rightWithPiv, mid]; rw [List.length_drop]; simp; omega
        omega)
    | piv :: right =>
      have hsplit : left ++ piv :: right = a :: rest := by
        rw [← hdrop]; exact List.take_append_drop mid (a :: rest)
      have hnd_sp : (left ++ piv :: right).Nodup := by rw [hsplit]; exact hnd
      have hpiv_mem : piv ∈ S.active := hxs piv (by rw [← hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..))
      let X : ValidBundle m := ⟨bundleOf (S.bs u), active_bundle_nodup hpart hu⟩
      let Y : ValidBundle m := ⟨bundleOf (S.bs piv), active_bundle_nodup hpart hpiv_mem⟩
      let cmp := queryRaw orc es X Y
      if cmp.1 then
        let insL := binInsertFuel orc S hpart u hu fuel left
          (fun y hy => hxs y (by rw [← hsplit]; exact List.mem_append_left _ hy))
          (fun h => hu_not (by rw [← hsplit]; exact List.mem_append_left _ h))
          (List.nodup_append.mp hnd_sp).1 cmp.2
        ⟨(insL.1.1 ++ piv :: right, insL.1.2),
         binInsert_left_inv hsplit hu_not hnd insL.2.1 insL.2.2.1 insL.2.2.2⟩
      else
        let insR := binInsertFuel orc S hpart u hu fuel right
          (fun y hy => hxs y (by rw [← hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)))
          (fun h => hu_not (by rw [← hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h)))
          (List.nodup_cons.mp (List.nodup_append.mp hnd_sp).2.1).2 cmp.2
        ⟨(left ++ piv :: insR.1.1, insR.1.2),
         binInsert_right_inv hsplit hu_not hnd insR.2.1 insR.2.2.1 insR.2.2.2⟩

def binInsertChecked {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1)
    (u : Fin n) (hu : u ∈ S.active)
    (xs : List (Fin n)) (hxs : ∀ y ∈ xs, y ∈ S.active) (hu_not : u ∉ xs) (hnd : xs.Nodup)
    (es : ExecState m σ) :
    { p : List (Fin n) × ExecState m σ //
      (∀ y, y ∈ p.1 ↔ y = u ∨ y ∈ xs) ∧ p.1.Nodup ∧ p.1.length = xs.length + 1 } :=
  binInsertFuel orc S hpart u hu xs.length xs hxs hu_not hnd es

def binSortChecked {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1) :
    (xs : List (Fin n)) → (∀ y ∈ xs, y ∈ S.active) → xs.Nodup → ExecState m σ →
    { p : List (Fin n) × ExecState m σ //
      (∀ y, y ∈ p.1 ↔ y ∈ xs) ∧ p.1.Nodup ∧ p.1.length = xs.length }
  | [], _, _, es => ⟨([], es), fun _ => Iff.rfl, List.nodup_nil, rfl⟩
  | u :: rest, hxs, hnd, es =>
    let r1 := binSortChecked orc S hpart rest
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) (List.nodup_cons.mp hnd).2 es
    have hu_not_r1 : u ∉ r1.1.1 := fun hu => (List.nodup_cons.mp hnd).1 ((r1.2.1 u).mp hu)
    let r2 := binInsertChecked orc S hpart u (hxs u (List.mem_cons_self ..)) r1.1.1
      (fun y hy => hxs y (List.mem_cons_of_mem _ ((r1.2.1 y).mp hy))) hu_not_r1 r1.2.2.1 r1.1.2
    ⟨r2.1,
     (fun y => by rw [r2.2.1 y, r1.2.1 y, List.mem_cons]),
     r2.2.2.1,
     (by rw [r2.2.2.2, r1.2.2.2]; rfl)⟩

/-- Valuation-FREE computable sorted subdivision step maintaining `ord : List (Fin n)`
    with `∀ y, y ∈ ord ↔ y ∈ S.active` and `ord.Nodup`. -/
def subdivStepSortedRaw {n m : Nat} {σ : Type} (orc : RawOracle m σ) (level0 : Bool)
    (S : StateE n m) (hs : StructValid S) (_hne : S.active ≠ [])
    (ord : List (Fin n)) (hord_mem : ∀ y, y ∈ ord ↔ y ∈ S.active) (hord_nd : ord.Nodup)
    (pending : Fin n → Bool) (i : Fin n) (hi : i ∈ S.active) (es : ExecState m σ) :
    { p : StateE n m × List (Fin n) × (Fin n → Bool) × ExecState m σ //
      p.1.active = S.active ∧ p.1.finished = S.finished ∧ StructValid p.1 ∧
      (∀ y, y ∈ p.2.1 ↔ y ∈ p.1.active) ∧ p.2.1.Nodup } :=
  if !(pending i) || (S.bs i).tail == 0 then
    ⟨(S, ord, fun x => if x = i then false else pending x, es),
     rfl, rfl, hs, hord_mem, hord_nd⟩
  else
    match ord, hord_mem, hord_nd with
    | [], hord_mem, _ =>
      False.elim (List.not_mem_nil ((hord_mem i).mpr hi))
    | j :: restOrd, hord_mem, hord_nd =>
      have hj_mem : j ∈ S.active := (hord_mem j).mp (List.mem_cons_self ..)
      let t := if level0 then (S.bs i).tail else ((S.bs i).tail + 1) / 2
      if hEq : i = j then
        let bs' : Fin n → BundleState m := fun x => if x = i then { S.bs i with tail := t } else S.bs x
        let S' : StateE n m := { S with bs := bs' }
        have hs' : StructValid S' := by
          rcases hs with ⟨hnd, hpart, hfin⟩
          refine ⟨hnd, ?_, hfin⟩
          intro g; unfold totalCountIn at hpart ⊢; dsimp only [S']
          have hcg : sumNat (S.active.map (fun x => countIn g (bundleOf (bs' x)))) =
              sumNat (S.active.map (fun x => countIn g (bundleOf (S.bs x)))) :=
            sumNat_map_congr (fun x _ => by dsimp only [bs']; by_cases hx : x = i <;> simp [hx, bundleOf])
          rw [hcg]; exact hpart g
        ⟨(S', j :: restOrd, fun x => if x = i then false else pending x, es),
         rfl, rfl, hs', hord_mem, hord_nd⟩
      else
        let X : ValidBundle m := ⟨(S.bs i).locked ++ prefixWithoutTail (S.bs i).free t, active_rem_nodup hs.2.1 hi t⟩
        let Y : ValidBundle m := ⟨bundleOf (S.bs j), active_bundle_nodup hs.2.1 hj_mem⟩
        let cmp := queryRaw orc es X Y
        if cmp.1 then
          let bs' : Fin n → BundleState m := fun x => if x = i then { S.bs i with tail := t } else S.bs x
          let S' : StateE n m := { S with bs := bs' }
          have hs' : StructValid S' := by
            rcases hs with ⟨hnd, hpart, hfin⟩
            refine ⟨hnd, ?_, hfin⟩
            intro g; unfold totalCountIn at hpart ⊢; dsimp only [S']
            have hcg : sumNat (S.active.map (fun x => countIn g (bundleOf (bs' x)))) =
                sumNat (S.active.map (fun x => countIn g (bundleOf (S.bs x)))) :=
              sumNat_map_congr (fun x _ => by dsimp only [bs']; by_cases hx : x = i <;> simp [hx, bundleOf])
            rw [hcg]; exact hpart g
          ⟨(S', j :: restOrd, fun x => if x = i then false else pending x, cmp.2),
           rfl, rfl, hs', hord_mem, hord_nd⟩
        else
          let T := tailSlice (S.bs i).free t
          let keep := prefixWithoutTail (S.bs i).free t
          let bi' : BundleState m := { free := keep, locked := (S.bs i).locked, tail := (S.bs i).tail - t }
          let bj' : BundleState m := { free := (S.bs j).free ++ T, locked := (S.bs j).locked, tail := t }
          let bs' : Fin n → BundleState m := fun x => if x = i then bi' else if x = j then bj' else S.bs x
          let S' : StateE n m := { S with bs := bs' }
          have hs' : StructValid S' := by
            rcases hs with ⟨hnd, hpart, hfin⟩
            refine ⟨hnd, ?_, hfin⟩
            intro g; have htot := hpart g; unfold totalCountIn at htot ⊢; dsimp only [S']
            have hupd := sumNat_map_update_two S.active hnd i j hi hj_mem hEq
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
          -- Remove `j` (head of `ord`) and `i` (from `restOrd`), then binary-insert `i` and `j` into `S'`.
          have hnd_rest : restOrd.Nodup := (List.nodup_cons.mp hord_nd).2
          have hj_not_rest : j ∉ restOrd := (List.nodup_cons.mp hord_nd).1
          let remOrd := eraseOrd i restOrd
          have hrem_nd : remOrd.Nodup := nodup_eraseOrd hnd_rest
          have hrem_mem : ∀ y, y ∈ remOrd ↔ y ∈ S'.active ∧ y ≠ j ∧ y ≠ i := by
            intro y; dsimp only [remOrd, S']
            rw [mem_eraseOrd hnd_rest]
            have hmy : y ∈ S.active ↔ y = j ∨ y ∈ restOrd := by
              rw [← hord_mem y, List.mem_cons]
            constructor
            · intro ⟨hyR, hyi⟩
              exact ⟨hmy.mpr (Or.inr hyR), fun h => hj_not_rest (h ▸ hyR), hyi⟩
            · intro ⟨hyA, hyj, hyi⟩
              rcases hmy.mp hyA with rfl | hyR
              · exact False.elim (hyj rfl)
              · exact ⟨hyR, hyi⟩
          have hi_not_rem : i ∉ remOrd := fun h => ((hrem_mem i).mp h).2.2 rfl
          let ins1 := binInsertChecked orc S' hs'.2.1 i hi remOrd (fun y hy => ((hrem_mem y).mp hy).1) hi_not_rem hrem_nd cmp.2
          have hj_not_ins1 : j ∉ ins1.1.1 := fun h => by
            rcases (ins1.2.1 j).mp h with hji | hjr
            · exact hEq hji.symm
            · exact ((hrem_mem j).mp hjr).2.1 rfl
          let ins2 := binInsertChecked orc S' hs'.2.1 j hj_mem ins1.1.1
            (fun y hy => by
              rcases (ins1.2.1 y).mp hy with rfl | hyr
              · exact hi
              · exact ((hrem_mem y).mp hyr).1)
            hj_not_ins1 ins1.2.2.1 ins1.1.2
          ⟨(S', ins2.1.1, fun x => if x = i || x = j then false else pending x, ins2.1.2),
           rfl, rfl, hs',
           (fun y => by
             rw [ins2.2.1 y, ins1.2.1 y, hrem_mem y]
             constructor
             · intro h
               rcases h with rfl | rfl | ⟨hyA, _, _⟩
               · exact hj_mem
               · exact hi
               · exact hyA
             · intro hyA
               by_cases hyj : y = j
               · exact Or.inl hyj
               · by_cases hyi : y = i
                 · exact Or.inr (Or.inl hyi)
                 · exact Or.inr (Or.inr ⟨hyA, hyj, hyi⟩)),
           ins2.2.2.1⟩

def subdivPassSortedRaw {n m : Nat} {σ : Type} (orc : RawOracle m σ) (level0 : Bool) :
    (todo : List (Fin n)) → (S : StateE n m) → StructValid S → S.active ≠ [] →
    (∀ x ∈ todo, x ∈ S.active) → (ord : List (Fin n)) →
    (∀ y, y ∈ ord ↔ y ∈ S.active) → ord.Nodup →
    (Fin n → Bool) → ExecState m σ →
    { p : StateE n m × List (Fin n) × (Fin n → Bool) × ExecState m σ //
      p.1.active = S.active ∧ p.1.finished = S.finished ∧ StructValid p.1 ∧
      (∀ y, y ∈ p.2.1 ↔ y ∈ p.1.active) ∧ p.2.1.Nodup }
  | [], S, hs, _, _, ord, hord_mem, hord_nd, pend, es =>
    ⟨(S, ord, pend, es), rfl, rfl, hs, hord_mem, hord_nd⟩
  | i :: rest, S, hs, hne, htodo, ord, hord_mem, hord_nd, pend, es =>
    let st1 := subdivStepSortedRaw orc level0 S hs hne ord hord_mem hord_nd pend i
      (htodo i (List.mem_cons_self ..)) es
    let st2 := subdivPassSortedRaw orc level0 rest st1.1.1 st1.2.2.2.1 (by rw [st1.2.1]; exact hne)
      (fun x hx => by rw [st1.2.1]; exact htodo x (List.mem_cons_of_mem _ hx))
      st1.1.2.1 st1.2.2.2.2.1 st1.2.2.2.2.2 st1.1.2.2.1 st1.1.2.2.2
    ⟨st2.1, st2.2.1.trans st1.2.1, st2.2.2.1.trans st1.2.2.1, st2.2.2.2.1, st2.2.2.2.2.1, st2.2.2.2.2.2⟩

def subdivHalvingSortedRaw {n m : Nat} {σ : Type} (orc : RawOracle m σ) :
    Nat → (S : StateE n m) → StructValid S → S.active ≠ [] →
    (ord : List (Fin n)) → (∀ y, y ∈ ord ↔ y ∈ S.active) → ord.Nodup → ExecState m σ →
    { p : StateE n m × List (Fin n) × ExecState m σ //
      p.1.active = S.active ∧ p.1.finished = S.finished ∧ StructValid p.1 ∧
      (∀ y, y ∈ p.2.1 ↔ y ∈ p.1.active) ∧ p.2.1.Nodup }
  | 0, S, hs, _, ord, hord_mem, hord_nd, es =>
    ⟨(S, ord, es), rfl, rfl, hs, hord_mem, hord_nd⟩
  | r + 1, S, hs, hne, ord, hord_mem, hord_nd, es =>
    let pass := subdivPassSortedRaw orc false S.active S hs hne (fun _ h => h) ord hord_mem hord_nd (fun _ => true) es
    let recRes := subdivHalvingSortedRaw orc r pass.1.1 pass.2.2.2.1 (by rw [pass.2.1]; exact hne)
      pass.1.2.1 pass.2.2.2.2.1 pass.2.2.2.2.2 pass.1.2.2.2
    ⟨recRes.1, recRes.2.1.trans pass.2.1, recRes.2.2.1.trans pass.2.2.1, recRes.2.2.2.1,
     recRes.2.2.2.2.1, recRes.2.2.2.2.2⟩

/-- Valuation-FREE computable `O(n log n log m)` sorted balancer subroutine. -/
def subdivAllSortedRaw {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ []) (es : ExecState m σ) :
    { p : StateE n m × ExecState m σ //
      p.1.active = S.active ∧ p.1.finished = S.finished ∧ StructValid p.1 } :=
  let S0 := resetTails S
  let srt := binSortChecked orc S0 (resetTails_struct hs).2.1 S0.active (fun _ h => h) hs.1 es
  let pass0 := subdivPassSortedRaw orc true S0.active S0 (resetTails_struct hs) hne (fun _ h => h)
    srt.1.1 srt.2.1 srt.2.2.1 (fun _ => true) srt.1.2
  let loop := subdivHalvingSortedRaw orc (ceilLog2 m) pass0.1.1 pass0.2.2.2.1 (by rw [pass0.2.1]; exact hne)
    pass0.1.2.1 pass0.2.2.2.2.1 pass0.2.2.2.2.2 pass0.1.2.2.2
  ⟨(loop.1.1, loop.1.2.2), loop.2.1.trans pass0.2.1, loop.2.2.1.trans pass0.2.2.1, loop.2.2.2.1⟩

/-- Valuation-free `RawBalancer` instance for E-Sorted. -/
def sortedRawBalancer {n m : Nat} : RawBalancer n m where
  run orc S hs hne es := subdivAllSortedRaw orc S hs hne es

/-- **Computable, Valuation-Free E-Sorted Algorithm (`O(k n^2 log n log m)`)**,
    instantiated directly as `runLockAndEvict sortedRawBalancer`. -/
def runTheoremESorted (n m k : Nat) (hn : 1 ≤ n) {σ : Type} (orc : RawOracle m σ) (s0 : σ) :
    List (List (Fin m)) × ExecState m σ :=
  runLockAndEvict sortedRawBalancer k hn orc s0

/-! ## Section 1b: Answer-History Replay Determinism & Exact Call Accounting for E-Sorted -/

private theorem binInsertFuel_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1) (u : Fin n) (hu : u ∈ S.active) :
    ∀ (fuel : Nat) (xs : List (Fin n)) (hxs : ∀ y ∈ xs, y ∈ S.active) (hu_not : u ∉ xs) (hnd : xs.Nodup)
      (es1 : ExecState m σ),
      let r1 := binInsertFuel orc S hpart u hu fuel xs hxs hu_not hnd es1
      ∃ log, r1.1.2.trace = es1.trace ++ log ∧
        ∀ suffix : List Bool,
          let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
          let r2 := binInsertFuel (replayOracle m) S hpart u hu fuel xs hxs hu_not hnd es2
          r2.1.1 = r1.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1.1.2.calls ∧ r2.1.2.trace = r1.1.2.trace := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hxs hu_not hnd es1
    exact ⟨[], by simp [binInsertFuel], fun suffix => by simp [binInsertFuel, traceAnswers]⟩
  | succ f ih =>
    intro xs hxs hu_not hnd es1
    cases xs with
    | nil =>
      exact ⟨[], by simp [binInsertFuel], fun suffix => by simp [binInsertFuel, traceAnswers]⟩
    | cons a rest =>
      unfold binInsertFuel; dsimp only
      let mid := (a :: rest).length / 2
      let left := (a :: rest).take mid
      split
      · rename_i hdrop
        exfalso
        have h1 : (List.drop mid (a :: rest)).length = 0 := congrArg List.length hdrop
        have h2 : 0 < (List.drop mid (a :: rest)).length := by dsimp only [mid]; rw [List.length_drop]; simp; omega
        omega
      · rename_i piv right hdrop
        have hsplit : left ++ piv :: right = a :: rest := by
          rw [← hdrop]; exact List.take_append_drop mid (a :: rest)
        have hnd_sp : (left ++ piv :: right).Nodup := by rw [hsplit]; exact hnd
        have hpiv_mem : piv ∈ S.active := hxs piv (by rw [← hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..))
        let X : ValidBundle m := ⟨bundleOf (S.bs u), active_bundle_nodup hpart hu⟩
        let Y : ValidBundle m := ⟨bundleOf (S.bs piv), active_bundle_nodup hpart hpiv_mem⟩
        let cmp := queryRaw orc es1 X Y
        have hcmp_c : cmp.2.calls = es1.calls + 1 := rfl
        have hcmp_tr : cmp.2.trace = es1.trace ++ [(X.items, Y.items, cmp.1)] := rfl
        by_cases hcb : cmp.1 = true
        · rw [ite_eq_left hcb]
          obtain ⟨log, hlog, hrep⟩ := ih left
            (fun y hy => hxs y (by rw [← hsplit]; exact List.mem_append_left _ hy))
            (fun h => hu_not (by rw [← hsplit]; exact List.mem_append_left _ h))
            (List.nodup_append.mp hnd_sp).1 cmp.2
          refine ⟨[(X.items, Y.items, true)] ++ log, by rw [hlog, hcmp_tr, hcb, List.append_assoc], fun suffix => ?_⟩
          have hq2 : queryRaw (replayOracle m)
              ({ adv := traceAnswers ([(X.items, Y.items, true)] ++ log) ++ suffix, calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) X Y =
              (true, { adv := traceAnswers log ++ suffix, calls := cmp.2.calls, trace := cmp.2.trace }) := by
            simp [queryRaw, replayOracle, traceAnswers, hcmp_c, hcmp_tr, hcb]
          have hq2_1 : (queryRaw (replayOracle m)
              ({ adv := traceAnswers ([(X.items, Y.items, true)] ++ log) ++ suffix, calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) X Y).1 = true := by
            rw [hq2]
          have hq2_2 : (queryRaw (replayOracle m)
              ({ adv := traceAnswers ([(X.items, Y.items, true)] ++ log) ++ suffix, calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) X Y).2 =
              { adv := traceAnswers log ++ suffix, calls := cmp.2.calls, trace := cmp.2.trace } := by
            rw [hq2]
          dsimp only
          rw [ite_eq_left hq2_1]; dsimp only; rw [hq2_2]
          have hr := hrep suffix
          exact ⟨congrArg (fun L => L ++ piv :: right) hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩
        · rw [ite_eq_right hcb]
          have hcf : cmp.1 = false := by cases h : cmp.1 <;> simp [h] at hcb ⊢
          obtain ⟨log, hlog, hrep⟩ := ih right
            (fun y hy => hxs y (by rw [← hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)))
            (fun h => hu_not (by rw [← hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h)))
            (List.nodup_cons.mp (List.nodup_append.mp hnd_sp).2.1).2 cmp.2
          refine ⟨[(X.items, Y.items, false)] ++ log, by rw [hlog, hcmp_tr, hcf, List.append_assoc], fun suffix => ?_⟩
          have hq2 : queryRaw (replayOracle m)
              ({ adv := traceAnswers ([(X.items, Y.items, false)] ++ log) ++ suffix, calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) X Y =
              (false, { adv := traceAnswers log ++ suffix, calls := cmp.2.calls, trace := cmp.2.trace }) := by
            simp [queryRaw, replayOracle, traceAnswers, hcmp_c, hcmp_tr, hcf]
          have hq2_1 : ¬((queryRaw (replayOracle m)
              ({ adv := traceAnswers ([(X.items, Y.items, false)] ++ log) ++ suffix, calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) X Y).1 = true) := by
            rw [hq2]; simp
          have hq2_2 : (queryRaw (replayOracle m)
              ({ adv := traceAnswers ([(X.items, Y.items, false)] ++ log) ++ suffix, calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) X Y).2 =
              { adv := traceAnswers log ++ suffix, calls := cmp.2.calls, trace := cmp.2.trace } := by
            rw [hq2]
          dsimp only
          rw [ite_eq_right hq2_1]; dsimp only; rw [hq2_2]
          have hr := hrep suffix
          exact ⟨congrArg (fun L => left ++ piv :: L) hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩

private theorem binInsertChecked_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1) (u : Fin n) (hu : u ∈ S.active)
    (xs : List (Fin n)) (hxs : ∀ y ∈ xs, y ∈ S.active) (hu_not : u ∉ xs) (hnd : xs.Nodup)
    (es1 : ExecState m σ) :
    let r1 := binInsertChecked orc S hpart u hu xs hxs hu_not hnd es1
    ∃ log, r1.1.2.trace = es1.trace ++ log ∧
      ∀ suffix : List Bool,
        let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
        let r2 := binInsertChecked (replayOracle m) S hpart u hu xs hxs hu_not hnd es2
        r2.1.1 = r1.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1.1.2.calls ∧ r2.1.2.trace = r1.1.2.trace :=
  binInsertFuel_replay orc S hpart u hu xs.length xs hxs hu_not hnd es1

private theorem binSortChecked_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1) :
    ∀ (xs : List (Fin n)) (hxs : ∀ y ∈ xs, y ∈ S.active) (hnd : xs.Nodup) (es1 : ExecState m σ),
      let r1 := binSortChecked orc S hpart xs hxs hnd es1
      ∃ log, r1.1.2.trace = es1.trace ++ log ∧
        ∀ suffix : List Bool,
          let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
          let r2 := binSortChecked (replayOracle m) S hpart xs hxs hnd es2
          r2.1.1 = r1.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1.1.2.calls ∧ r2.1.2.trace = r1.1.2.trace := by
  intro xs
  induction xs with
  | nil => intro _ _ es1; exact ⟨[], by simp [binSortChecked], fun suffix => by simp [binSortChecked, traceAnswers]⟩
  | cons u rest ih =>
    intro hxs hnd es1
    unfold binSortChecked; dsimp only
    let r1 := binSortChecked orc S hpart rest (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) (List.nodup_cons.mp hnd).2 es1
    obtain ⟨log1, hlog1, hrep1⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) (List.nodup_cons.mp hnd).2 es1
    have hu_not_r1 : u ∉ r1.1.1 := fun hu => (List.nodup_cons.mp hnd).1 ((r1.2.1 u).mp hu)
    obtain ⟨log2, hlog2, hrep2⟩ := binInsertChecked_replay orc S hpart u (hxs u (List.mem_cons_self ..)) r1.1.1
      (fun y hy => hxs y (List.mem_cons_of_mem _ ((r1.2.1 y).mp hy))) hu_not_r1 r1.2.2.1 r1.1.2
    refine ⟨log1 ++ log2, by rw [hlog2, hlog1, List.append_assoc], fun suffix => ?_⟩
    have hadv_eq : traceAnswers (log1 ++ log2) ++ suffix = traceAnswers log1 ++ (traceAnswers log2 ++ suffix) := by
      rw [traceAnswers_append, List.append_assoc]
    rw [hadv_eq]
    have hr1 := hrep1 (traceAnswers log2 ++ suffix)
    rcases hr1 with ⟨hL_eq, hadv1, hc1, htr1⟩
    let es2_0 : ExecState m (List Bool) := { adv := traceAnswers log1 ++ (traceAnswers log2 ++ suffix), calls := es1.calls, trace := es1.trace }
    let r1_r := binSortChecked (replayOracle m) S hpart rest (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) (List.nodup_cons.mp hnd).2 es2_0
    have hes1_eq : r1_r.1.2 = { adv := traceAnswers log2 ++ suffix, calls := r1.1.2.calls, trace := r1.1.2.trace } :=
      exec_state_eq hadv1 hc1 htr1
    have hsub : ∀ (L' : List (Fin n)) (hL' : ∀ y ∈ L', y ∈ S.active) (hu' : u ∉ L') (hnd' : L'.Nodup) (e' : ExecState m (List Bool)),
        L' = r1.1.1 → e' = { adv := traceAnswers log2 ++ suffix, calls := r1.1.2.calls, trace := r1.1.2.trace } →
        let r2 := binInsertChecked (replayOracle m) S hpart u (hxs u (List.mem_cons_self ..)) L' hL' hu' hnd' e'
        let r2_orig := binInsertChecked orc S hpart u (hxs u (List.mem_cons_self ..)) r1.1.1
          (fun y hy => hxs y (List.mem_cons_of_mem _ ((r1.2.1 y).mp hy))) hu_not_r1 r1.2.2.1 r1.1.2
        r2.1.1 = r2_orig.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r2_orig.1.2.calls ∧ r2.1.2.trace = r2_orig.1.2.trace := by
      intro L' hL' hu' hnd' e' hLe hee; subst hLe; subst hee; exact hrep2 suffix
    exact hsub r1_r.1.1 _ _ r1_r.2.2.1 r1_r.1.2 hL_eq hes1_eq

private theorem subdivStepSortedRaw_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ) (l0 : Bool)
    (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ [])
    (ord : List (Fin n)) (hord_mem : ∀ y, y ∈ ord ↔ y ∈ S.active) (hord_nd : ord.Nodup)
    (pend : Fin n → Bool) (i : Fin n) (hi : i ∈ S.active) (es1 : ExecState m σ) :
    let r1 := subdivStepSortedRaw orc l0 S hs hne ord hord_mem hord_nd pend i hi es1
    ∃ log, r1.1.2.2.2.trace = es1.trace ++ log ∧
      ∀ suffix : List Bool,
        let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
        let r2 := subdivStepSortedRaw (replayOracle m) l0 S hs hne ord hord_mem hord_nd pend i hi es2
        r2.1.1 = r1.1.1 ∧ r2.1.2.1 = r1.1.2.1 ∧ r2.1.2.2.1 = r1.1.2.2.1 ∧
        r2.1.2.2.2.adv = suffix ∧ r2.1.2.2.2.calls = r1.1.2.2.2.calls ∧ r2.1.2.2.2.trace = r1.1.2.2.2.trace := by
  unfold subdivStepSortedRaw
  by_cases hsk : (!(pend i) || (S.bs i).tail == 0) = true
  · simp only [hsk, ↓reduceIte]
    exact ⟨[], by simp, fun suffix => by simp [traceAnswers]⟩
  · simp only [hsk, Bool.false_eq_true, ↓reduceIte]
    cases ord with
    | nil => exact False.elim (List.not_mem_nil ((hord_mem i).mpr hi))
    | cons j restOrd =>
      dsimp only
      by_cases hEq : i = j
      · simp only [hEq, ↓reduceDIte]
        exact ⟨[], by simp, fun suffix => by simp [traceAnswers]⟩
      · simp only [hEq, ↓reduceDIte]
        have hj_mem : j ∈ S.active := (hord_mem j).mp (List.mem_cons_self ..)
        let t := if l0 then (S.bs i).tail else ((S.bs i).tail + 1) / 2
        let X : ValidBundle m := ⟨(S.bs i).locked ++ prefixWithoutTail (S.bs i).free t, active_rem_nodup hs.2.1 hi t⟩
        let Y : ValidBundle m := ⟨bundleOf (S.bs j), active_bundle_nodup hs.2.1 hj_mem⟩
        let cmp := queryRaw orc es1 X Y
        have hcmp_c : cmp.2.calls = es1.calls + 1 := rfl
        have hcmp_tr : cmp.2.trace = es1.trace ++ [(X.items, Y.items, cmp.1)] := rfl
        by_cases hcb : cmp.1 = true
        · rw [ite_eq_left hcb]
          refine ⟨[(X.items, Y.items, true)], by rw [hcmp_tr, hcb], fun suffix => ?_⟩
          have hq2 : queryRaw (replayOracle m)
              ({ adv := traceAnswers [(X.items, Y.items, true)] ++ suffix, calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) X Y =
              (true, { adv := suffix, calls := cmp.2.calls, trace := cmp.2.trace }) := by
            simp [queryRaw, replayOracle, traceAnswers, hcmp_c, hcmp_tr, hcb]
          have hq2_1 : (queryRaw (replayOracle m)
              ({ adv := traceAnswers [(X.items, Y.items, true)] ++ suffix, calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) X Y).1 = true := by
            rw [hq2]
          have hq2_2 : (queryRaw (replayOracle m)
              ({ adv := traceAnswers [(X.items, Y.items, true)] ++ suffix, calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) X Y).2 =
              { adv := suffix, calls := cmp.2.calls, trace := cmp.2.trace } := by
            rw [hq2]
          dsimp only
          rw [ite_eq_left hq2_1]; dsimp only; rw [hq2_2]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [ite_eq_right hcb]
          have hcf : cmp.1 = false := by cases h : cmp.1 <;> simp [h] at hcb ⊢
          let T := tailSlice (S.bs i).free t
          let keep := prefixWithoutTail (S.bs i).free t
          let bi' : BundleState m := { free := keep, locked := (S.bs i).locked, tail := (S.bs i).tail - t }
          let bj' : BundleState m := { free := (S.bs j).free ++ T, locked := (S.bs j).locked, tail := t }
          let bs' : Fin n → BundleState m := fun x => if x = i then bi' else if x = j then bj' else S.bs x
          let S' : StateE n m := { S with bs := bs' }
          have hs' : StructValid S' := by
            rcases hs with ⟨hnd, hpart, hfin⟩
            refine ⟨hnd, ?_, hfin⟩
            intro g; have htot := hpart g; unfold totalCountIn at htot ⊢; dsimp only [S']
            have hupd := sumNat_map_update_two S.active hnd i j hi hj_mem hEq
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
          have hnd_rest : restOrd.Nodup := (List.nodup_cons.mp hord_nd).2
          have hj_not_rest : j ∉ restOrd := (List.nodup_cons.mp hord_nd).1
          let remOrd := eraseOrd i restOrd
          have hrem_nd : remOrd.Nodup := nodup_eraseOrd hnd_rest
          have hrem_mem : ∀ y, y ∈ remOrd ↔ y ∈ S'.active ∧ y ≠ j ∧ y ≠ i := by
            intro y; dsimp only [remOrd, S']; rw [mem_eraseOrd hnd_rest]
            have hmy : y ∈ S.active ↔ y = j ∨ y ∈ restOrd := by rw [← hord_mem y, List.mem_cons]
            constructor
            · intro ⟨hyR, hyi⟩; exact ⟨hmy.mpr (Or.inr hyR), fun h => hj_not_rest (h ▸ hyR), hyi⟩
            · intro ⟨hyA, hyj, hyi⟩
              rcases hmy.mp hyA with rfl | hyR
              · exact False.elim (hyj rfl)
              · exact ⟨hyR, hyi⟩
          have hi_not_rem : i ∉ remOrd := fun h => ((hrem_mem i).mp h).2.2 rfl
          let ins1 := binInsertChecked orc S' hs'.2.1 i hi remOrd (fun y hy => ((hrem_mem y).mp hy).1) hi_not_rem hrem_nd cmp.2
          obtain ⟨log1, hlog1, hrep1⟩ := binInsertChecked_replay orc S' hs'.2.1 i hi remOrd
            (fun y hy => ((hrem_mem y).mp hy).1) hi_not_rem hrem_nd cmp.2
          have hj_not_ins1 : j ∉ ins1.1.1 := fun h => by
            rcases (ins1.2.1 j).mp h with hji | hjr
            · exact hEq hji.symm
            · exact ((hrem_mem j).mp hjr).2.1 rfl
          obtain ⟨log2, hlog2, hrep2⟩ := binInsertChecked_replay orc S' hs'.2.1 j hj_mem ins1.1.1
            (fun y hy => by rcases (ins1.2.1 y).mp hy with rfl | hyr; exact hi; exact ((hrem_mem y).mp hyr).1)
            hj_not_ins1 ins1.2.2.1 ins1.1.2
          refine ⟨[(X.items, Y.items, false)] ++ log1 ++ log2,
                  by rw [hlog2, hlog1, hcmp_tr, hcf]; simp [List.append_assoc], fun suffix => ?_⟩
          have hadv_eq : traceAnswers ([(X.items, Y.items, false)] ++ log1 ++ log2) ++ suffix =
              false :: (traceAnswers log1 ++ (traceAnswers log2 ++ suffix)) := by
            simp [traceAnswers, List.append_assoc]
          have hq2 : queryRaw (replayOracle m)
              ({ adv := traceAnswers ([(X.items, Y.items, false)] ++ log1 ++ log2) ++ suffix,
                 calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) X Y =
              (false, { adv := traceAnswers log1 ++ (traceAnswers log2 ++ suffix),
                        calls := cmp.2.calls, trace := cmp.2.trace }) := by
            rw [hadv_eq]; simp [queryRaw, replayOracle, hcmp_c, hcmp_tr, hcf]
          have hq2_1 : ¬((queryRaw (replayOracle m)
              ({ adv := traceAnswers ([(X.items, Y.items, false)] ++ log1 ++ log2) ++ suffix,
                 calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) X Y).1 = true) := by
            rw [hq2]; simp
          have hq2_2 : (queryRaw (replayOracle m)
              ({ adv := traceAnswers ([(X.items, Y.items, false)] ++ log1 ++ log2) ++ suffix,
                 calls := es1.calls, trace := es1.trace } : ExecState m (List Bool)) X Y).2 =
              { adv := traceAnswers log1 ++ (traceAnswers log2 ++ suffix),
                calls := cmp.2.calls, trace := cmp.2.trace } := by
            rw [hq2]
          dsimp only
          rw [ite_eq_right hq2_1]; dsimp only
          have hr1 := hrep1 (traceAnswers log2 ++ suffix)
          rcases hr1 with ⟨hL1_eq, hadv1, hc1, htr1⟩
          let es2_1 : ExecState m (List Bool) := { adv := traceAnswers log1 ++ (traceAnswers log2 ++ suffix),
                                                   calls := cmp.2.calls, trace := cmp.2.trace }
          have hfin_sub : ∀ (e0 : ExecState m (List Bool)), e0 = es2_1 →
              let ins1_r := binInsertChecked (replayOracle m) S' hs'.2.1 i hi remOrd
                (fun y hy => ((hrem_mem y).mp hy).1) hi_not_rem hrem_nd e0
              have hj_not_ins1_r : j ∉ ins1_r.1.1 := fun h => by
                rcases (ins1_r.2.1 j).mp h with hji | hjr
                · exact hEq hji.symm
                · exact ((hrem_mem j).mp hjr).2.1 rfl
              let ins2_r := binInsertChecked (replayOracle m) S' hs'.2.1 j hj_mem ins1_r.1.1
                (fun y hy => by rcases (ins1_r.2.1 y).mp hy with rfl | hyr; exact hi; exact ((hrem_mem y).mp hyr).1)
                hj_not_ins1_r ins1_r.2.2.1 ins1_r.1.2
              let ins2_orig := binInsertChecked orc S' hs'.2.1 j hj_mem ins1.1.1
                (fun y hy => by rcases (ins1.2.1 y).mp hy with rfl | hyr; exact hi; exact ((hrem_mem y).mp hyr).1)
                hj_not_ins1 ins1.2.2.1 ins1.1.2
              S' = S' ∧ ins2_r.1.1 = ins2_orig.1.1 ∧
              (fun x => if (x == i || x == j) = true then false else pend x) =
                (fun x => if (x == i || x == j) = true then false else pend x) ∧
              ins2_r.1.2.adv = suffix ∧ ins2_r.1.2.calls = ins2_orig.1.2.calls ∧ ins2_r.1.2.trace = ins2_orig.1.2.trace := by
            intro e0 he0; subst he0
            let ins1_r := binInsertChecked (replayOracle m) S' hs'.2.1 i hi remOrd
              (fun y hy => ((hrem_mem y).mp hy).1) hi_not_rem hrem_nd es2_1
            have hes1_eq : ins1_r.1.2 = { adv := traceAnswers log2 ++ suffix, calls := ins1.1.2.calls, trace := ins1.1.2.trace } :=
              exec_state_eq hadv1 hc1 htr1
            have hsub : ∀ (L' : List (Fin n)) (hL' : ∀ y ∈ L', y ∈ S'.active) (hj' : j ∉ L') (hnd' : L'.Nodup) (e' : ExecState m (List Bool)),
                L' = ins1.1.1 → e' = { adv := traceAnswers log2 ++ suffix, calls := ins1.1.2.calls, trace := ins1.1.2.trace } →
                let r2 := binInsertChecked (replayOracle m) S' hs'.2.1 j hj_mem L' hL' hj' hnd' e'
                let r2_orig := binInsertChecked orc S' hs'.2.1 j hj_mem ins1.1.1
                  (fun y hy => by rcases (ins1.2.1 y).mp hy with rfl | hyr; exact hi; exact ((hrem_mem y).mp hyr).1)
                  hj_not_ins1 ins1.2.2.1 ins1.1.2
                r2.1.1 = r2_orig.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r2_orig.1.2.calls ∧ r2.1.2.trace = r2_orig.1.2.trace := by
              intro L' hL' hj' hnd' e' hLe hee; subst hLe; subst hee; exact hrep2 suffix
            have hj_not_ins1_r : j ∉ ins1_r.1.1 := fun h => by
              rcases (ins1_r.2.1 j).mp h with hji | hjr
              · exact hEq hji.symm
              · exact ((hrem_mem j).mp hjr).2.1 rfl
            have hL1_mem_r : ∀ y ∈ ins1_r.1.1, y ∈ S'.active := fun y hy => by
              rcases (ins1_r.2.1 y).mp hy with rfl | hyr
              · exact hi
              · exact ((hrem_mem y).mp hyr).1
            have hr2 := hsub ins1_r.1.1 hL1_mem_r hj_not_ins1_r ins1_r.2.2.1 ins1_r.1.2 hL1_eq hes1_eq
            exact ⟨rfl, hr2.1, rfl, hr2.2.1, hr2.2.2.1, hr2.2.2.2⟩
          exact hfin_sub _ hq2_2

private theorem subdivPassSortedRaw_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ) (l0 : Bool) :
    ∀ (todo : List (Fin n)) (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ [])
      (htodo : ∀ x ∈ todo, x ∈ S.active) (ord : List (Fin n))
      (hord_mem : ∀ y, y ∈ ord ↔ y ∈ S.active) (hord_nd : ord.Nodup)
      (pend : Fin n → Bool) (es1 : ExecState m σ),
      let r1 := subdivPassSortedRaw orc l0 todo S hs hne htodo ord hord_mem hord_nd pend es1
      ∃ log, r1.1.2.2.2.trace = es1.trace ++ log ∧
        ∀ suffix : List Bool,
          let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
          let r2 := subdivPassSortedRaw (replayOracle m) l0 todo S hs hne htodo ord hord_mem hord_nd pend es2
          r2.1.1 = r1.1.1 ∧ r2.1.2.1 = r1.1.2.1 ∧ r2.1.2.2.1 = r1.1.2.2.1 ∧
          r2.1.2.2.2.adv = suffix ∧ r2.1.2.2.2.calls = r1.1.2.2.2.calls ∧ r2.1.2.2.2.trace = r1.1.2.2.2.trace := by
  intro todo
  induction todo with
  | nil =>
    intro S hs hne htodo ord hord_mem hord_nd pend es1
    exact ⟨[], by simp [subdivPassSortedRaw], fun suffix => by simp [subdivPassSortedRaw, traceAnswers]⟩
  | cons i rest ih =>
    intro S hs hne htodo ord hord_mem hord_nd pend es1
    unfold subdivPassSortedRaw; dsimp only
    let st1 := subdivStepSortedRaw orc l0 S hs hne ord hord_mem hord_nd pend i (htodo i (List.mem_cons_self ..)) es1
    obtain ⟨log1, hlog1, hrep1⟩ := subdivStepSortedRaw_replay orc l0 S hs hne ord hord_mem hord_nd pend i (htodo i (List.mem_cons_self ..)) es1
    obtain ⟨log2, hlog2, hrep2⟩ := ih st1.1.1 st1.2.2.2.1 (by rw [st1.2.1]; exact hne)
      (fun x hx => by rw [st1.2.1]; exact htodo x (List.mem_cons_of_mem _ hx))
      st1.1.2.1 st1.2.2.2.2.1 st1.2.2.2.2.2 st1.1.2.2.1 st1.1.2.2.2
    refine ⟨log1 ++ log2, by rw [hlog2, hlog1, List.append_assoc], fun suffix => ?_⟩
    have hadv_eq : traceAnswers (log1 ++ log2) ++ suffix = traceAnswers log1 ++ (traceAnswers log2 ++ suffix) := by
      rw [traceAnswers_append, List.append_assoc]
    rw [hadv_eq]
    have hr1 := hrep1 (traceAnswers log2 ++ suffix)
    rcases hr1 with ⟨hS_eq, hord_eq, hp_eq, hadv1, hc1, htr1⟩
    let es2_0 : ExecState m (List Bool) := { adv := traceAnswers log1 ++ (traceAnswers log2 ++ suffix), calls := es1.calls, trace := es1.trace }
    let st2 := subdivStepSortedRaw (replayOracle m) l0 S hs hne ord hord_mem hord_nd pend i (htodo i (List.mem_cons_self ..)) es2_0
    have hes2_eq : st2.1.2.2.2 = { adv := traceAnswers log2 ++ suffix, calls := st1.1.2.2.2.calls, trace := st1.1.2.2.2.trace } :=
      exec_state_eq hadv1 hc1 htr1
    have hsub : ∀ (S' : StateE n m) (hs' : StructValid S') (hne' : S'.active ≠ [])
        (ht' : ∀ x ∈ rest, x ∈ S'.active) (ord' : List (Fin n)) (hm' : ∀ y, y ∈ ord' ↔ y ∈ S'.active)
        (hnd' : ord'.Nodup) (p' : Fin n → Bool) (e' : ExecState m (List Bool)),
        S' = st1.1.1 → ord' = st1.1.2.1 → p' = st1.1.2.2.1 →
        e' = { adv := traceAnswers log2 ++ suffix, calls := st1.1.2.2.2.calls, trace := st1.1.2.2.2.trace } →
        let r2 := subdivPassSortedRaw (replayOracle m) l0 rest S' hs' hne' ht' ord' hm' hnd' p' e'
        let r1_rec := subdivPassSortedRaw orc l0 rest st1.1.1 st1.2.2.2.1 (by rw [st1.2.1]; exact hne)
          (fun x hx => by rw [st1.2.1]; exact htodo x (List.mem_cons_of_mem _ hx))
          st1.1.2.1 st1.2.2.2.2.1 st1.2.2.2.2.2 st1.1.2.2.1 st1.1.2.2.2
        r2.1.1 = r1_rec.1.1 ∧ r2.1.2.1 = r1_rec.1.2.1 ∧ r2.1.2.2.1 = r1_rec.1.2.2.1 ∧
        r2.1.2.2.2.adv = suffix ∧ r2.1.2.2.2.calls = r1_rec.1.2.2.2.calls ∧ r2.1.2.2.2.trace = r1_rec.1.2.2.2.trace := by
      intro S' hs' hne' ht' ord' hm' hnd' p' e' hSe hoe hpe hee; subst hSe; subst hoe; subst hpe; subst hee; exact hrep2 suffix
    exact hsub st2.1.1 st2.2.2.2.1 _ _ st2.1.2.1 st2.2.2.2.2.1 st2.2.2.2.2.2 st2.1.2.2.1 st2.1.2.2.2 hS_eq hord_eq hp_eq hes2_eq

private theorem subdivHalvingSortedRaw_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ) :
    ∀ (lv : Nat) (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ [])
      (ord : List (Fin n)) (hord_mem : ∀ y, y ∈ ord ↔ y ∈ S.active) (hord_nd : ord.Nodup)
      (es1 : ExecState m σ),
      let r1 := subdivHalvingSortedRaw orc lv S hs hne ord hord_mem hord_nd es1
      ∃ log, r1.1.2.2.trace = es1.trace ++ log ∧
        ∀ suffix : List Bool,
          let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
          let r2 := subdivHalvingSortedRaw (replayOracle m) lv S hs hne ord hord_mem hord_nd es2
          r2.1.1 = r1.1.1 ∧ r2.1.2.1 = r1.1.2.1 ∧
          r2.1.2.2.adv = suffix ∧ r2.1.2.2.calls = r1.1.2.2.calls ∧ r2.1.2.2.trace = r1.1.2.2.trace := by
  intro lv
  induction lv with
  | zero =>
    intro S hs hne ord hord_mem hord_nd es1
    exact ⟨[], by simp [subdivHalvingSortedRaw], fun suffix => by simp [subdivHalvingSortedRaw, traceAnswers]⟩
  | succ r ih =>
    intro S hs hne ord hord_mem hord_nd es1
    unfold subdivHalvingSortedRaw; dsimp only
    let p1 := subdivPassSortedRaw orc false S.active S hs hne (fun _ h => h) ord hord_mem hord_nd (fun _ => true) es1
    obtain ⟨log1, hlog1, hrep1⟩ := subdivPassSortedRaw_replay orc false S.active S hs hne (fun _ h => h) ord hord_mem hord_nd (fun _ => true) es1
    obtain ⟨log2, hlog2, hrep2⟩ := ih p1.1.1 p1.2.2.2.1 (by rw [p1.2.1]; exact hne)
      p1.1.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2 p1.1.2.2.2
    refine ⟨log1 ++ log2, by rw [hlog2, hlog1, List.append_assoc], fun suffix => ?_⟩
    have hadv_eq : traceAnswers (log1 ++ log2) ++ suffix = traceAnswers log1 ++ (traceAnswers log2 ++ suffix) := by
      rw [traceAnswers_append, List.append_assoc]
    rw [hadv_eq]
    have hr1 := hrep1 (traceAnswers log2 ++ suffix)
    rcases hr1 with ⟨hS_eq, hord_eq, _, hadv1, hc1, htr1⟩
    let es2_0 : ExecState m (List Bool) := { adv := traceAnswers log1 ++ (traceAnswers log2 ++ suffix), calls := es1.calls, trace := es1.trace }
    let p2 := subdivPassSortedRaw (replayOracle m) false S.active S hs hne (fun _ h => h) ord hord_mem hord_nd (fun _ => true) es2_0
    have hes2_eq : p2.1.2.2.2 = { adv := traceAnswers log2 ++ suffix, calls := p1.1.2.2.2.calls, trace := p1.1.2.2.2.trace } :=
      exec_state_eq hadv1 hc1 htr1
    have hsub : ∀ (S' : StateE n m) (hs' : StructValid S') (hne' : S'.active ≠ [])
        (ord' : List (Fin n)) (hm' : ∀ y, y ∈ ord' ↔ y ∈ S'.active) (hnd' : ord'.Nodup) (e' : ExecState m (List Bool)),
        S' = p1.1.1 → ord' = p1.1.2.1 →
        e' = { adv := traceAnswers log2 ++ suffix, calls := p1.1.2.2.2.calls, trace := p1.1.2.2.2.trace } →
        let r2 := subdivHalvingSortedRaw (replayOracle m) r S' hs' hne' ord' hm' hnd' e'
        let r1_rec := subdivHalvingSortedRaw orc r p1.1.1 p1.2.2.2.1 (by rw [p1.2.1]; exact hne)
          p1.1.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2 p1.1.2.2.2
        r2.1.1 = r1_rec.1.1 ∧ r2.1.2.1 = r1_rec.1.2.1 ∧
        r2.1.2.2.adv = suffix ∧ r2.1.2.2.calls = r1_rec.1.2.2.calls ∧ r2.1.2.2.trace = r1_rec.1.2.2.trace := by
      intro S' hs' hne' ord' hm' hnd' e' hSe hoe hee; subst hSe; subst hoe; subst hee; exact hrep2 suffix
    exact hsub p2.1.1 p2.2.2.2.1 _ p2.1.2.1 p2.2.2.2.2.1 p2.2.2.2.2.2 p2.1.2.2.2 hS_eq hord_eq hes2_eq

private theorem subdivAllSortedRaw_replay {n m : Nat} {σ : Type} (orc : RawOracle m σ)
    (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ []) (es1 : ExecState m σ) :
    let r1 := subdivAllSortedRaw orc S hs hne es1
    ∃ log, r1.1.2.trace = es1.trace ++ log ∧
      ∀ suffix : List Bool,
        let es2 : ExecState m (List Bool) := { adv := traceAnswers log ++ suffix, calls := es1.calls, trace := es1.trace }
        let r2 := subdivAllSortedRaw (replayOracle m) S hs hne es2
        r2.1.1 = r1.1.1 ∧ r2.1.2.adv = suffix ∧ r2.1.2.calls = r1.1.2.calls ∧ r2.1.2.trace = r1.1.2.trace := by
  unfold subdivAllSortedRaw; dsimp only
  let S0 := resetTails S
  let srt1 := binSortChecked orc S0 (resetTails_struct hs).2.1 S0.active (fun _ h => h) hs.1 es1
  obtain ⟨log0, hlog0, hrep0⟩ := binSortChecked_replay orc S0 (resetTails_struct hs).2.1 S0.active (fun _ h => h) hs.1 es1
  let p1 := subdivPassSortedRaw orc true S0.active S0 (resetTails_struct hs) hne (fun _ h => h)
    srt1.1.1 srt1.2.1 srt1.2.2.1 (fun _ => true) srt1.1.2
  obtain ⟨log1, hlog1, hrep1⟩ := subdivPassSortedRaw_replay orc true S0.active S0 (resetTails_struct hs) hne (fun _ h => h)
    srt1.1.1 srt1.2.1 srt1.2.2.1 (fun _ => true) srt1.1.2
  obtain ⟨log2, hlog2, hrep2⟩ := subdivHalvingSortedRaw_replay orc (ceilLog2 m) p1.1.1 p1.2.2.2.1
    (by rw [p1.2.1]; exact hne) p1.1.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2 p1.1.2.2.2
  refine ⟨log0 ++ log1 ++ log2, by rw [hlog2, hlog1, hlog0]; simp [List.append_assoc], fun suffix => ?_⟩
  have hadv_eq : traceAnswers (log0 ++ log1 ++ log2) ++ suffix =
      traceAnswers log0 ++ (traceAnswers log1 ++ (traceAnswers log2 ++ suffix)) := by
    rw [traceAnswers_append, traceAnswers_append, List.append_assoc, List.append_assoc]
  rw [hadv_eq]
  have hr0 := hrep0 (traceAnswers log1 ++ (traceAnswers log2 ++ suffix))
  rcases hr0 with ⟨hord0_eq, hadv0, hc0, htr0⟩
  let es2_0 : ExecState m (List Bool) := { adv := traceAnswers log0 ++ (traceAnswers log1 ++ (traceAnswers log2 ++ suffix)),
                                           calls := es1.calls, trace := es1.trace }
  let srt2 := binSortChecked (replayOracle m) S0 (resetTails_struct hs).2.1 S0.active (fun _ h => h) hs.1 es2_0
  have hes0_eq : srt2.1.2 = { adv := traceAnswers log1 ++ (traceAnswers log2 ++ suffix), calls := srt1.1.2.calls, trace := srt1.1.2.trace } :=
    exec_state_eq hadv0 hc0 htr0
  have hsub1 : ∀ (ord0 : List (Fin n)) (hm0 : ∀ y, y ∈ ord0 ↔ y ∈ S0.active) (hnd0 : ord0.Nodup) (e0 : ExecState m (List Bool)),
      ord0 = srt1.1.1 → e0 = { adv := traceAnswers log1 ++ (traceAnswers log2 ++ suffix), calls := srt1.1.2.calls, trace := srt1.1.2.trace } →
      let p2 := subdivPassSortedRaw (replayOracle m) true S0.active S0 (resetTails_struct hs) hne (fun _ h => h) ord0 hm0 hnd0 (fun _ => true) e0
      p2.1.1 = p1.1.1 ∧ p2.1.2.1 = p1.1.2.1 ∧
      p2.1.2.2.2.adv = traceAnswers log2 ++ suffix ∧ p2.1.2.2.2.calls = p1.1.2.2.2.calls ∧ p2.1.2.2.2.trace = p1.1.2.2.2.trace := by
    intro ord0 hm0 hnd0 e0 ho he; subst ho; subst he
    have hr := hrep1 (traceAnswers log2 ++ suffix)
    exact ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
  have hr1 := hsub1 srt2.1.1 srt2.2.1 srt2.2.2.1 srt2.1.2 hord0_eq hes0_eq
  rcases hr1 with ⟨hS1_eq, hord1_eq, hadv1, hc1, htr1⟩
  let p2 := subdivPassSortedRaw (replayOracle m) true S0.active S0 (resetTails_struct hs) hne (fun _ h => h)
    srt2.1.1 srt2.2.1 srt2.2.2.1 (fun _ => true) srt2.1.2
  have hes1_eq : p2.1.2.2.2 = { adv := traceAnswers log2 ++ suffix, calls := p1.1.2.2.2.calls, trace := p1.1.2.2.2.trace } :=
    exec_state_eq hadv1 hc1 htr1
  have hsub2 : ∀ (S' : StateE n m) (hs' : StructValid S') (hne' : S'.active ≠ [])
      (ord' : List (Fin n)) (hm' : ∀ y, y ∈ ord' ↔ y ∈ S'.active) (hnd' : ord'.Nodup) (e' : ExecState m (List Bool)),
      S' = p1.1.1 → ord' = p1.1.2.1 → e' = { adv := traceAnswers log2 ++ suffix, calls := p1.1.2.2.2.calls, trace := p1.1.2.2.2.trace } →
      let r2 := subdivHalvingSortedRaw (replayOracle m) (ceilLog2 m) S' hs' hne' ord' hm' hnd' e'
      let r1_rec := subdivHalvingSortedRaw orc (ceilLog2 m) p1.1.1 p1.2.2.2.1 (by rw [p1.2.1]; exact hne)
        p1.1.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2 p1.1.2.2.2
      r2.1.1 = r1_rec.1.1 ∧ r2.1.2.2.adv = suffix ∧ r2.1.2.2.calls = r1_rec.1.2.2.calls ∧ r2.1.2.2.trace = r1_rec.1.2.2.trace := by
    intro S' hs' hne' ord' hm' hnd' e' hSe hoe hee; subst hSe; subst hoe; subst hee
    have hr := hrep2 suffix
    exact ⟨hr.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩
  exact hsub2 p2.1.1 p2.2.2.2.1 _ p2.1.2.1 p2.2.2.2.2.1 p2.2.2.2.2.2 p2.1.2.2.2 hS1_eq hord1_eq hes1_eq

private theorem binInsertFuel_calls_eq_trace {n m : Nat} {τ : Type} (o : RawOracle m τ)
    (S : StateE n m) (hp : ∀ g, totalCountIn S g = 1) (u : Fin n) (hu : u ∈ S.active) :
    ∀ (fuel : Nat) (xs : List (Fin n)) (hxs : ∀ y ∈ xs, y ∈ S.active) (hu_not : u ∉ xs) (hnd : xs.Nodup)
      (es : ExecState m τ), es.calls = es.trace.length →
      (binInsertFuel o S hp u hu fuel xs hxs hu_not hnd es).1.2.calls =
      (binInsertFuel o S hp u hu fuel xs hxs hu_not hnd es).1.2.trace.length := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ es h0; exact h0
  | succ f ih =>
    intro xs hxs hu_not hnd es h0
    cases xs with
    | nil => exact h0
    | cons a rest =>
      unfold binInsertFuel; dsimp only
      let mid := (a :: rest).length / 2
      let left := (a :: rest).take mid
      split
      · rename_i hdrop
        exfalso
        have h1 : (List.drop mid (a :: rest)).length = 0 := congrArg List.length hdrop
        have h2 : 0 < (List.drop mid (a :: rest)).length := by dsimp only [mid]; rw [List.length_drop]; simp; omega
        omega
      · rename_i piv right hdrop
        have hsplit : left ++ piv :: right = a :: rest := by
          rw [← hdrop]; exact List.take_append_drop mid (a :: rest)
        have hnd_sp : (left ++ piv :: right).Nodup := by rw [hsplit]; exact hnd
        have hpiv_mem : piv ∈ S.active := hxs piv (by rw [← hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..))
        let X : ValidBundle m := ⟨bundleOf (S.bs u), active_bundle_nodup hp hu⟩
        let Y : ValidBundle m := ⟨bundleOf (S.bs piv), active_bundle_nodup hp hpiv_mem⟩
        have h1 : (queryRaw o es X Y).2.calls = (queryRaw o es X Y).2.trace.length := by simp [queryRaw, h0]
        by_cases hcb : (queryRaw o es X Y).1 = true
        · rw [ite_eq_left hcb]; exact ih left _ _ _ (queryRaw o es X Y).2 h1
        · rw [ite_eq_right hcb]; exact ih right _ _ _ (queryRaw o es X Y).2 h1

private theorem binSortChecked_calls_eq_trace {n m : Nat} {τ : Type} (o : RawOracle m τ)
    (S : StateE n m) (hp : ∀ g, totalCountIn S g = 1) :
    ∀ (xs : List (Fin n)) (hxs : ∀ y ∈ xs, y ∈ S.active) (hnd : xs.Nodup) (es : ExecState m τ),
      es.calls = es.trace.length →
      (binSortChecked o S hp xs hxs hnd es).1.2.calls = (binSortChecked o S hp xs hxs hnd es).1.2.trace.length := by
  intro xs
  induction xs with
  | nil => intro _ _ es h0; exact h0
  | cons u rest ih =>
    intro hxs hnd es h0
    unfold binSortChecked; dsimp only
    exact binInsertFuel_calls_eq_trace o S hp u _ _ _ _ _ _ _ (ih _ _ es h0)

private theorem subdivStepSortedRaw_calls_eq_trace {n m : Nat} {τ : Type} (o : RawOracle m τ) (l0 : Bool)
    (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ [])
    (ord : List (Fin n)) (hord_mem : ∀ y, y ∈ ord ↔ y ∈ S.active) (hord_nd : ord.Nodup)
    (pend : Fin n → Bool) (i : Fin n) (hi : i ∈ S.active) (es : ExecState m τ)
    (h0 : es.calls = es.trace.length) :
    (subdivStepSortedRaw o l0 S hs hne ord hord_mem hord_nd pend i hi es).1.2.2.2.calls =
    (subdivStepSortedRaw o l0 S hs hne ord hord_mem hord_nd pend i hi es).1.2.2.2.trace.length := by
  unfold subdivStepSortedRaw
  by_cases hsk : (!(pend i) || (S.bs i).tail == 0) = true
  · rw [ite_eq_left hsk]; exact h0
  · rw [ite_eq_right hsk]
    cases ord with
    | nil => exact False.elim (List.not_mem_nil ((hord_mem i).mpr hi))
    | cons j restOrd =>
      dsimp only
      by_cases hEq : i = j
      · rw [dite_eq_left hEq]; exact h0
      · rw [dite_eq_right hEq]
        have hj_mem : j ∈ S.active := (hord_mem j).mp (List.mem_cons_self ..)
        let t := if l0 then (S.bs i).tail else ((S.bs i).tail + 1) / 2
        let X : ValidBundle m := ⟨(S.bs i).locked ++ prefixWithoutTail (S.bs i).free t, active_rem_nodup hs.2.1 hi t⟩
        let Y : ValidBundle m := ⟨bundleOf (S.bs j), active_bundle_nodup hs.2.1 hj_mem⟩
        have h1 : (queryRaw o es X Y).2.calls = (queryRaw o es X Y).2.trace.length := by simp [queryRaw, h0]
        by_cases hcb : (queryRaw o es X Y).1 = true
        · rw [ite_eq_left hcb]; exact h1
        · rw [ite_eq_right hcb]
          dsimp only [binInsertChecked]
          apply binInsertFuel_calls_eq_trace
          exact binInsertFuel_calls_eq_trace _ _ _ _ _ _ _ _ _ _ _ h1

private theorem subdivPassSortedRaw_calls_eq_trace {n m : Nat} {τ : Type} (o : RawOracle m τ) (l0 : Bool) :
    ∀ (todo : List (Fin n)) (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ [])
      (htodo : ∀ x ∈ todo, x ∈ S.active) (ord : List (Fin n))
      (hord_mem : ∀ y, y ∈ ord ↔ y ∈ S.active) (hord_nd : ord.Nodup)
      (pend : Fin n → Bool) (es : ExecState m τ), es.calls = es.trace.length →
      (subdivPassSortedRaw o l0 todo S hs hne htodo ord hord_mem hord_nd pend es).1.2.2.2.calls =
      (subdivPassSortedRaw o l0 todo S hs hne htodo ord hord_mem hord_nd pend es).1.2.2.2.trace.length := by
  intro todo
  induction todo with
  | nil => intro _ _ _ _ _ _ _ _ es h0; exact h0
  | cons i rest ih =>
    intro S hs hne htodo ord hord_mem hord_nd pend es h0
    unfold subdivPassSortedRaw; dsimp only
    exact ih _ _ _ _ _ _ _ _ _ (subdivStepSortedRaw_calls_eq_trace o l0 S hs hne ord hord_mem hord_nd pend i _ es h0)

private theorem subdivHalvingSortedRaw_calls_eq_trace {n m : Nat} {τ : Type} (o : RawOracle m τ) :
    ∀ (lv : Nat) (S : StateE n m) (hs : StructValid S) (hne : S.active ≠ [])
      (ord : List (Fin n)) (hord_mem : ∀ y, y ∈ ord ↔ y ∈ S.active) (hord_nd : ord.Nodup)
      (es : ExecState m τ), es.calls = es.trace.length →
      (subdivHalvingSortedRaw o lv S hs hne ord hord_mem hord_nd es).1.2.2.calls =
      (subdivHalvingSortedRaw o lv S hs hne ord hord_mem hord_nd es).1.2.2.trace.length := by
  intro lv
  induction lv with
  | zero => intro _ _ _ _ _ _ es h0; exact h0
  | succ r ih =>
    intro S hs hne ord hord_mem hord_nd es h0
    unfold subdivHalvingSortedRaw; dsimp only
    exact ih _ _ _ _ _ _ _ (subdivPassSortedRaw_calls_eq_trace o false _ S hs hne _ ord hord_mem hord_nd _ es h0)

/-- `sortedRawBalancer` satisfies exact answer-history replay determinism and `calls = trace.length`. -/
theorem sortedRawBalancer_replayDet {n m : Nat} :
    RawBalancerReplayDet (sortedRawBalancer (n := n) (m := m)) := by
  refine ⟨fun orc S hs hne es => subdivAllSortedRaw_replay orc S hs hne es, fun orc S hs hne es h0 => ?_⟩
  unfold sortedRawBalancer subdivAllSortedRaw; dsimp only
  let S0 := resetTails S
  let srt := binSortChecked orc S0 (resetTails_struct hs).2.1 S0.active (fun _ h => h) hs.1 es
  have h1 := binSortChecked_calls_eq_trace orc S0 (resetTails_struct hs).2.1 S0.active (fun _ h => h) hs.1 es h0
  have h2 := subdivPassSortedRaw_calls_eq_trace orc true S0.active S0 (resetTails_struct hs) hne (fun _ h => h)
    srt.1.1 srt.2.1 srt.2.2.1 (fun _ => true) srt.1.2 h1
  exact subdivHalvingSortedRaw_calls_eq_trace orc (ceilLog2 m) _ _ _ _ _ _ _ h2

/-- **Exact Replay & Valuation-Independence Theorem for Theorem E-Sorted**:
    1. Every execution `(orc, s0)` of `runTheoremESorted` is **100% determined by its boolean answer history**.
    2. Any two executions with identical answer histories yield identical output, call count, and trace.
    3. `r.2.calls = r.2.trace.length` holds unconditionally (`[propext, Quot.sound]`). -/
theorem theoremE_sorted_valuation_independent {n m k : Nat} (hn : 1 ≤ n)
    {σ₁ σ₂ : Type} (orc₁ : RawOracle m σ₁) (s₁ : σ₁) (orc₂ : RawOracle m σ₂) (s₂ : σ₂) :
    let r₁ := runTheoremESorted n m k hn orc₁ s₁
    let r₂ := runTheoremESorted n m k hn orc₂ s₂
    let rr₁ := runTheoremESorted n m k hn (replayOracle m) (r₁.2.trace.map (fun e => e.2.2))
    (rr₁.1 = r₁.1 ∧ rr₁.2.calls = r₁.2.calls ∧ rr₁.2.trace = r₁.2.trace) ∧
    (r₁.2.trace.map (fun e => e.2.2) = r₂.2.trace.map (fun e => e.2.2) →
      r₁.1 = r₂.1 ∧ r₁.2.calls = r₂.2.calls ∧ r₁.2.trace = r₂.2.trace) ∧
    (r₁.2.calls = r₁.2.trace.length) :=
  metaTheoremE0_valuation_independent hn sortedRawBalancer_replayDet orc₁ s₁ orc₂ s₂

/-! ## Section 2: Soundness of Binary Insertion, Sorted Balancer, Meta-E0 Instance & E-Sorted -/

section SoundnessSorted

variable {α : Type} [O : OrderedAddVal α]

local infixl:65 " ⊞ " => OrderedAddVal.add
local infixl:65 " ⊟ " => OrderedAddVal.sub
local infix:50 " ≼ " => OrderedAddVal.le

/-- Pairwise non-decreasing order of active bundle values along `xs`. -/
def SortedBy {n m : Nat} (v : Fin m → α) (S : StateE n m) : List (Fin n) → Prop
  | [] => True
  | a :: rest => (∀ y ∈ rest, bVal v (S.bs a) ≼ bVal v (S.bs y)) ∧ SortedBy v S rest

private theorem sortedBy_append {n m : Nat} {v : Fin m → α} {S : StateE n m} {xs ys : List (Fin n)}
    (hx : SortedBy v S xs) (hy : SortedBy v S ys)
    (hxy : ∀ x ∈ xs, ∀ y ∈ ys, bVal v (S.bs x) ≼ bVal v (S.bs y)) :
    SortedBy v S (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a rest ih =>
    refine ⟨fun y hy' => ?_, ih hx.2 (fun x hx' y' hy' => hxy x (List.mem_cons_of_mem _ hx') y' hy')⟩
    rcases List.mem_append.mp hy' with h1 | h2
    · exact hx.1 y h1
    · exact hxy a (List.mem_cons_self ..) y h2

private theorem sortedBy_append_split {n m : Nat} {v : Fin m → α} {S : StateE n m} {xs ys : List (Fin n)}
    (h : SortedBy v S (xs ++ ys)) :
    SortedBy v S xs ∧ SortedBy v S ys ∧ (∀ x ∈ xs, ∀ y ∈ ys, bVal v (S.bs x) ≼ bVal v (S.bs y)) := by
  induction xs with
  | nil => exact ⟨trivial, h, fun _ hx => by cases hx⟩
  | cons a rest ih =>
    rcases h with ⟨ha, hrest⟩
    rcases ih hrest with ⟨h1, h2, h3⟩
    refine ⟨⟨fun y hy => ha y (List.mem_append_left _ hy), h1⟩, h2, fun x hx y hy => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha y (List.mem_append_right _ hy)
    · exact h3 x hx' y hy

private theorem sortedBy_eraseOrd {n m : Nat} {v : Fin m → α} {S : StateE n m} {u : Fin n}
    {xs : List (Fin n)} (hnd : xs.Nodup) (hs : SortedBy v S xs) :
    SortedBy v S (eraseOrd u xs) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    unfold eraseOrd eraseOne
    by_cases hau : a = u
    · simp only [hau, ↓reduceIte]; exact hs.2
    · simp only [hau, ↓reduceIte]
      have hnd_r := (List.nodup_cons.mp hnd).2
      refine ⟨fun y hy => hs.1 y ((mem_eraseOrd hnd_r).mp hy).1, ih hnd_r hs.2⟩

private theorem sortedBy_congr {n m : Nat} {v : Fin m → α} {S S' : StateE n m} {xs : List (Fin n)}
    (h : SortedBy v S xs) (heq : ∀ x ∈ xs, bVal v (S'.bs x) = bVal v (S.bs x)) :
    SortedBy v S' xs := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    refine ⟨fun y hy => ?_, ih h.2 (fun x hx => heq x (List.mem_cons_of_mem _ hx))⟩
    rw [heq a (List.mem_cons_self ..), heq y (List.mem_cons_of_mem _ hy)]
    exact h.1 y hy

/-- Binary insertion query bound and `SortedBy` preservation under arbitrary adversarial ties. -/
theorem binInsertFuel_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1)
    (u : Fin n) (hu : u ∈ S.active) :
    ∀ (d fuel : Nat) (xs : List (Fin n)) (hxs : ∀ y ∈ xs, y ∈ S.active) (hu_not : u ∉ xs) (hnd : xs.Nodup),
      xs.length ≤ fuel → xs.length < 2 ^ d → SortedBy v S xs → ∀ (es : ExecState m σ),
      let r := binInsertFuel orc S hpart u hu fuel xs hxs hu_not hnd es
      SortedBy v S r.1.1 ∧ r.1.2.calls ≤ es.calls + d := by
  intro d
  induction d with
  | zero =>
    intro fuel xs hxs hu_not hnd _ hlen hs es
    cases xs with
    | nil =>
      cases fuel with
      | zero => exact ⟨⟨(fun _ h => by cases h), trivial⟩, Nat.le_refl _⟩
      | succ _ => exact ⟨⟨(fun _ h => by cases h), trivial⟩, Nat.le_refl _⟩
    | cons a rest => simp at hlen
  | succ r ih =>
    intro fuel xs hxs hu_not hnd hfuel hlen hs es
    cases xs with
    | nil =>
      cases fuel with
      | zero => exact ⟨⟨(fun _ h => by cases h), trivial⟩, Nat.le_add_right ..⟩
      | succ _ => exact ⟨⟨(fun _ h => by cases h), trivial⟩, Nat.le_add_right ..⟩
    | cons a rest =>
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
        unfold binInsertFuel; dsimp only
        let mid := (a :: rest).length / 2
        let left := (a :: rest).take mid
        split
        · rename_i hdrop
          have h1 : (List.drop mid (a :: rest)).length = 0 := congrArg List.length hdrop
          have h2 : 0 < (List.drop mid (a :: rest)).length := by dsimp only [mid]; rw [List.length_drop]; simp; omega
          omega
        · rename_i piv right hdrop
          have hsplit : left ++ piv :: right = a :: rest := by rw [← hdrop]; exact List.take_append_drop mid (a :: rest)
          have hL_eq : left.length = (a :: rest).length / 2 := by dsimp only [left, mid]; rw [List.length_take]; simp; omega
          have hsp_len : left.length + (right.length + 1) = (a :: rest).length := by
            have := congrArg List.length hsplit; simp only [List.length_append, List.length_cons] at this; omega
          have hlen_L : left.length < 2 ^ r := by simp only [Nat.pow_succ] at hlen; omega
          have hlen_R : right.length < 2 ^ r := by simp only [Nat.pow_succ] at hlen; omega
          have hf_L : left.length ≤ f := by simp only [List.length_cons] at hfuel hL_eq; omega
          have hf_R : right.length ≤ f := by simp only [List.length_cons] at hfuel hL_eq hsp_len; omega
          have hsp_sort := sortedBy_append_split (by rw [hsplit]; exact hs : SortedBy v S (left ++ piv :: right))
          rcases hsp_sort with ⟨hs_L, ⟨hpiv_R, hs_R⟩, hL_PR⟩
          let X : ValidBundle m := ⟨bundleOf (S.bs u), active_bundle_nodup hpart hu⟩
          let Y : ValidBundle m := ⟨bundleOf (S.bs piv), active_bundle_nodup hpart (hxs piv (by rw [← hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)))⟩
          let cmp := queryRaw orc es X Y
          have hcalls1 : cmp.2.calls = es.calls + 1 := rfl
          have hnd_sp : (left ++ piv :: right).Nodup := by rw [hsplit]; exact hnd
          have hL_mem : ∀ y ∈ left, y ∈ S.active := fun y hy => hxs y (by rw [← hsplit]; exact List.mem_append_left _ hy)
          have hR_mem : ∀ y ∈ right, y ∈ S.active := fun y hy => hxs y (by rw [← hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy))
          have hu_not_L : u ∉ left := fun h => hu_not (by rw [← hsplit]; exact List.mem_append_left _ h)
          have hu_not_R : u ∉ right := fun h => hu_not (by rw [← hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
          have hnd_L : left.Nodup := (List.nodup_append.mp hnd_sp).1
          have hnd_R : right.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd_sp).2.1).2
          by_cases hcb : cmp.1 = true
          · rw [ite_eq_left hcb]
            have hu_le_piv : bVal v (S.bs u) ≼ bVal v (S.bs piv) :=
              hsound.1 es.adv X Y hcb
            have hrec := ih f left hL_mem hu_not_L hnd_L hf_L hlen_L hs_L cmp.2
            refine ⟨?_, ?_⟩
            · dsimp only
              have hpr : SortedBy v S (piv :: right) := ⟨hpiv_R, hs_R⟩
              apply sortedBy_append hrec.1 hpr
              intro x hx y hy
              rcases ((binInsertFuel orc S hpart u hu f left hL_mem hu_not_L hnd_L cmp.2).2.1 x).mp hx with rfl | hxL
              · rcases List.mem_cons.mp hy with rfl | hyR
                · exact hu_le_piv
                · exact O.le_trans hu_le_piv (hpiv_R y hyR)
              · exact hL_PR x hxL y hy
            · dsimp only
              have hc : (binInsertFuel orc S hpart u hu f left hL_mem hu_not_L hnd_L cmp.2).1.2.calls ≤ cmp.2.calls + r := hrec.2
              dsimp only [left, mid, cmp, X, Y] at hc hcalls1 ⊢
              omega
          · rw [ite_eq_right hcb]
            have hcb_f : cmp.1 = false := by cases h : cmp.1 <;> simp_all
            have hpiv_le_u : bVal v (S.bs piv) ≼ bVal v (S.bs u) :=
              hsound.2 es.adv X Y hcb_f
            have hrec := ih f right hR_mem hu_not_R hnd_R hf_R hlen_R hs_R cmp.2
            refine ⟨?_, ?_⟩
            · dsimp only
              apply sortedBy_append hs_L
              · refine ⟨fun y hy => ?_, hrec.1⟩
                rcases ((binInsertFuel orc S hpart u hu f right hR_mem hu_not_R hnd_R cmp.2).2.1 y).mp hy with rfl | hyR
                · exact hpiv_le_u
                · exact hpiv_R y hyR
              · intro x hx y hy
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact hL_PR x hx y (List.mem_cons_self ..)
                · rcases ((binInsertFuel orc S hpart u hu f right hR_mem hu_not_R hnd_R cmp.2).2.1 y).mp hy' with rfl | hyR
                  · exact O.le_trans (hL_PR x hx piv (List.mem_cons_self ..)) hpiv_le_u
                  · exact hL_PR x hx y (List.mem_cons_of_mem _ hyR)
            · dsimp only
              have hc : (binInsertFuel orc S hpart u hu f right hR_mem hu_not_R hnd_R cmp.2).1.2.calls ≤ cmp.2.calls + r := hrec.2
              dsimp only [left, mid, cmp, X, Y] at hc hcalls1 ⊢
              omega

theorem binInsertChecked_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1)
    (u : Fin n) (hu : u ∈ S.active)
    (d : Nat) (xs : List (Fin n)) (hxs : ∀ y ∈ xs, y ∈ S.active) (hu_not : u ∉ xs) (hnd : xs.Nodup)
    (hlen : xs.length < 2 ^ d) (hs : SortedBy v S xs) (es : ExecState m σ) :
    let r := binInsertChecked orc S hpart u hu xs hxs hu_not hnd es
    SortedBy v S r.1.1 ∧ r.1.2.calls ≤ es.calls + d :=
  binInsertFuel_spec hsound S hpart u hu d xs.length xs hxs hu_not hnd (Nat.le_refl _) hlen hs es

theorem binSortChecked_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (S : StateE n m) (hpart : ∀ g, totalCountIn S g = 1) (hn : 1 ≤ n)
    (xs : List (Fin n)) (hxs : ∀ y ∈ xs, y ∈ S.active) (hnd : xs.Nodup) (hlen : xs.length ≤ n)
    (es : ExecState m σ) :
    let r := binSortChecked orc S hpart xs hxs hnd es
    SortedBy v S r.1.1 ∧ r.1.2.calls ≤ es.calls + xs.length * ceilLog2 n := by
  induction xs generalizing es with
  | nil => exact ⟨trivial, by simp [binSortChecked]⟩
  | cons u rest ih =>
    unfold binSortChecked; dsimp only
    have hnd_r := (List.nodup_cons.mp hnd).2
    have hrec := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hnd_r (by simp at hlen; omega) es
    let r1 := binSortChecked orc S hpart rest (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hnd_r es
    have hlen_r1 : r1.1.1.length < 2 ^ ceilLog2 n := by
      have h1 := r1.2.2.2; have h2 := lt_two_pow_ceilLog2 hn; simp at hlen; omega
    have hu_not_r1 : u ∉ r1.1.1 := fun hu => (List.nodup_cons.mp hnd).1 ((r1.2.1 u).mp hu)
    have hr1_mem : ∀ y ∈ r1.1.1, y ∈ S.active := fun y hy => hxs y (List.mem_cons_of_mem _ ((r1.2.1 y).mp hy))
    have hins := binInsertChecked_spec hsound S hpart u (hxs u (List.mem_cons_self ..))
      (ceilLog2 n) r1.1.1 hr1_mem hu_not_r1 r1.2.2.1 hlen_r1 hrec.1 r1.1.2
    refine ⟨hins.1, ?_⟩
    have hmul : (u :: rest).length * ceilLog2 n = rest.length * ceilLog2 n + ceilLog2 n := by
      simp only [List.length_cons, Nat.succ_mul]
    have hc1 : r1.1.2.calls ≤ es.calls + rest.length * ceilLog2 n := hrec.2
    have hc2 : (binInsertChecked orc S hpart u (hxs u (List.mem_cons_self ..)) r1.1.1 hr1_mem hu_not_r1 r1.2.2.1 r1.1.2).1.2.calls ≤
        r1.1.2.calls + ceilLog2 n := hins.2
    change (binInsertChecked orc S hpart u (hxs u (List.mem_cons_self ..)) r1.1.1 hr1_mem hu_not_r1 r1.2.2.1 r1.1.2).1.2.calls ≤
      es.calls + (u :: rest).length * ceilLog2 n
    omega

theorem subdivStepSortedRaw_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (hn : 1 ≤ n) (level0 : Bool) (S : StateE n m) (k Bprev Bnext : Nat) (lo hi : α)
    (houter : ValidOuterE v k S lo hi) (hne : S.active ≠ [])
    (ord : List (Fin n)) (hord_mem : ∀ y, y ∈ ord ↔ y ∈ S.active) (hord_nd : ord.Nodup)
    (hord_sort : SortedBy v S ord)
    (pending : Fin n → Bool) (i : Fin n) (hi_mem : i ∈ S.active)
    (hB_step : if level0 then Bnext = Bprev else Bnext = (Bprev + 1) / 2)
    (hpend_prev : ∀ x ∈ S.active, pending x = true →
      if level0 then (S.bs x).tail = (S.bs x).free.length ∧ (S.bs x).tail ≤ Bprev
      else BundleTailInv v (S.bs x) lo Bprev)
    (hdone_next : ∀ x ∈ S.active, pending x = false → BundleTailInv v (S.bs x) lo Bnext)
    (es : ExecState m σ) :
    let res := (subdivStepSortedRaw orc level0 S houter.1 hne ord hord_mem hord_nd pending i hi_mem es).1
    (∀ x ∈ S.active, (res.1.bs x).locked = (S.bs x).locked) ∧
    res.2.2.2.calls ≤ es.calls + (1 + 2 * ceilLog2 n) ∧
    (∀ x, res.2.2.1 x = true → pending x = true) ∧
    res.2.2.1 i = false ∧
    SortedBy v res.1 res.2.1 ∧
    ∃ lo' : α, lo ≼ lo' ∧ ValidOuterE v k res.1 lo' hi ∧
      (∀ x ∈ res.1.active, res.2.2.1 x = true →
        if level0 then (res.1.bs x).tail = (res.1.bs x).free.length ∧ (res.1.bs x).tail ≤ Bprev
        else BundleTailInv v (res.1.bs x) lo' Bprev) ∧
      (∀ x ∈ res.1.active, res.2.2.1 x = false → BundleTailInv v (res.1.bs x) lo' Bnext) := by
  have hact_le : S.active.length ≤ n := by have := houter.2.1; omega
  unfold subdivStepSortedRaw
  by_cases hskip : (!(pending i) || (S.bs i).tail == 0) = true
  · rw [ite_eq_left hskip]; dsimp only
    refine ⟨(fun _ _ => rfl), Nat.le_add_right .., ?_, by simp, hord_sort, lo, O.le_refl _, houter, ?_, ?_⟩
    · intro x hx; by_cases hxi : x = i; · simp [hxi] at hx
      · simp only [hxi, ↓reduceIte] at hx; exact hx
    · intro x hx hpx; by_cases hxi : x = i; · simp [hxi] at hpx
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
    cases ord with
    | nil =>
      exact False.elim (List.not_mem_nil ((hord_mem i).mpr hi_mem))
    | cons j restOrd =>
      dsimp only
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
      have hj_mem : j ∈ S.active := (hord_mem j).mp (List.mem_cons_self ..)
      have hord_sort' : SortedBy v S (j :: restOrd) := hord_sort
      have hj_min : ∀ y ∈ S.active, bVal v (S.bs j) ≼ bVal v (S.bs y) := by
        intro y hy
        have hyo : y ∈ j :: restOrd := (hord_mem y).mpr hy
        rcases List.mem_cons.mp hyo with rfl | hyR
        · exact O.le_refl _
        · exact hord_sort'.1 y hyR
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
          SortedBy v S' (j :: restOrd) ∧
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
        refine ⟨(fun x _ => hlk_eq x), ?_, by simp, sortedBy_congr hord_sort' (fun x _ => hbval_eq x), ?_, ?_, ?_⟩
        · intro x hx; by_cases hxi : x = i; · simp [hxi] at hx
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
        rcases hno_transfer hcert_self with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        exact ⟨h1, Nat.le_add_right .., h2, h3, h4, bVal v (S.bs j), hlo_le_j, h5, h6, h7⟩
      · rw [dite_eq_right hEq]
        let rem := (S.bs i).locked ++ prefixWithoutTail (S.bs i).free t
        let X : ValidBundle m := ⟨rem, active_rem_nodup houter.1.2.1 hi_mem t⟩
        let Y : ValidBundle m := ⟨bundleOf (S.bs j), active_bundle_nodup houter.1.2.1 hj_mem⟩
        let cmp := queryRaw orc es X Y
        let es1 := cmp.2
        have hcalls1 : es1.calls = es.calls + 1 := rfl
        by_cases hcb : cmp.1 = true
        · rw [ite_eq_left hcb]; dsimp only
          have hcert : listVal v (S.bs i).locked ⊞ listVal v (prefixWithoutTail (S.bs i).free t) ≼ bVal v (S.bs j) := by
            have h := hsound.1 es.adv X Y hcb
            dsimp only [X, rem] at h; rw [listVal_append] at h; exact h
          rcases hno_transfer hcert with ⟨h1, h2, h3, h4, h5, h6, h7⟩
          exact ⟨h1, by change es1.calls ≤ es.calls + (1 + 2 * ceilLog2 n); omega, h2, h3, h4, bVal v (S.bs j), hlo_le_j, h5, h6, h7⟩
        · rw [ite_eq_right hcb]
          have hcb_f : cmp.1 = false := by cases h : cmp.1 <;> simp_all
          have hj_le_rem : bVal v (S.bs j) ≼ listVal v (S.bs i).locked ⊞ listVal v (prefixWithoutTail (S.bs i).free t) := by
            have h := hsound.2 es.adv X Y hcb_f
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
            by_cases hxi : x = i; · subst hxi; simp [bi']
            · by_cases hxj : x = j; · subst hxj; simp [hxi, bj']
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
          -- Sortedness and query bound for the two binary insertions
          have hnd_ord' : (j :: restOrd).Nodup := hord_nd
          have hnd_rest := (List.nodup_cons.mp hnd_ord').2
          have hj_not_rest := (List.nodup_cons.mp hnd_ord').1
          let remOrd := eraseOrd i restOrd
          have hord_len_eq : (j :: restOrd).length = S.active.length :=
            list_length_eq_of_nodup_mem_iff hord_nd houter.1.1 hord_mem
          have hi_in_rest : i ∈ restOrd := by
            have hi_o : i ∈ j :: restOrd := (hord_mem i).mpr hi_mem
            rcases List.mem_cons.mp hi_o with rfl | hR
            · exact False.elim (hEq rfl)
            · exact hR
          have hrem_len : remOrd.length + 2 = S.active.length := by
            have h1 := eraseOne_length_of_mem hi_in_rest
            simp only [List.length_cons] at hord_len_eq
            dsimp only [remOrd, eraseOrd]; omega
          have hrem_sort_S' : SortedBy v S' remOrd := by
            apply sortedBy_congr (sortedBy_eraseOrd hnd_rest hord_sort'.2)
            intro x hx
            have hxi : x ≠ i := ((mem_eraseOrd hnd_rest).mp hx).2
            have hxj : x ≠ j := fun h => hj_not_rest (h ▸ ((mem_eraseOrd hnd_rest).mp hx).1)
            dsimp only [S', bs']; simp [hxi, hxj]
          have hpow := lt_two_pow_ceilLog2 hn
          have hrem_lt : remOrd.length < 2 ^ ceilLog2 n := by omega
          have hrem_mem_S' : ∀ y ∈ remOrd, y ∈ S'.active := fun y hy =>
            (hord_mem y).mp (List.mem_cons_of_mem _ ((mem_eraseOrd hnd_rest).mp hy).1)
          have hi_not_rem' : i ∉ remOrd := fun h => ((mem_eraseOrd hnd_rest).mp h).2 rfl
          let ins1 := binInsertChecked orc S' hpart' i hi_mem remOrd hrem_mem_S' hi_not_rem' (nodup_eraseOrd hnd_rest) es1
          have hins1 := binInsertChecked_spec hsound S' hpart' i hi_mem (ceilLog2 n) remOrd hrem_mem_S' hi_not_rem'
            (nodup_eraseOrd hnd_rest) hrem_lt hrem_sort_S' es1
          have hins1_lt : ins1.1.1.length < 2 ^ ceilLog2 n := by
            have h1 := ins1.2.2.2; omega
          have hins1_mem_S' : ∀ y ∈ ins1.1.1, y ∈ S'.active := fun y hy => by
            rcases (ins1.2.1 y).mp hy with rfl | hyr
            · exact hi_mem
            · exact hrem_mem_S' y hyr
          have hj_not_ins1' : j ∉ ins1.1.1 := fun h => by
            rcases (ins1.2.1 j).mp h with hji | hjr
            · exact hEq hji.symm
            · exact hj_not_rest ((mem_eraseOrd hnd_rest).mp hjr).1
          let ins2 := binInsertChecked orc S' hpart' j hj_mem ins1.1.1 hins1_mem_S' hj_not_ins1' ins1.2.2.1 ins1.1.2
          have hins2 := binInsertChecked_spec hsound S' hpart' j hj_mem (ceilLog2 n) ins1.1.1 hins1_mem_S' hj_not_ins1'
            ins1.2.2.1 hins1_lt hins1.1 ins1.1.2
          refine ⟨(fun x _ => hlk_eq' x), ?_, ?_, by simp, hins2.1, bVal v (S.bs j), hlo_le_j, houter', ?_, ?_⟩
          · change ins2.1.2.calls ≤ es.calls + (1 + 2 * ceilLog2 n)
            have hc1 : ins1.1.2.calls ≤ es1.calls + ceilLog2 n := hins1.2
            have hc2 : ins2.1.2.calls ≤ ins1.1.2.calls + ceilLog2 n := hins2.2
            omega
          · intro x hx
            by_cases hxi : x = i; · simp [hxi] at hx
            · by_cases hxj : x = j; · simp [hxj] at hx
              · simp only [hxi, hxj, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hx; exact hx
          · intro x hx hpx
            by_cases hxi : x = i; · simp [hxi] at hpx
            · by_cases hxj : x = j; · simp [hxj] at hpx
              · simp only [hxi, hxj, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hpx
                dsimp only [S', bs']; simp only [hxi, hxj, ↓reduceIte]
                have hp := hpend_prev x hx hpx
                cases level0
                · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢; exact bundleTailInv_mono_lo hp hlo_le_j
                · simp only [↓reduceIte] at hp ⊢; exact hp
          · intro x hx hpx; dsimp only [S', bs']
            by_cases hxi : x = i
            · subst hxi; simp only [↓reduceIte]
              have hkeep_len : keep.length = (S.bs x).free.length - t := by
                dsimp only [keep]; unfold prefixWithoutTail; rw [List.length_take]; omega
              refine ⟨by dsimp only [bi', keep, t] at hkeep_len ⊢; dsimp only [t] at ht_le_tail ht_le_free; omega,
                      by dsimp only [bi', t]; exact hrem_le_Bn, ?_⟩
              intro hne_k
              cases level0
              · simp only [Bool.false_eq_true, ↓reduceIte] at hprev_i
                have hfree_ne : (S.bs x).free ≠ [] := fun h => by rw [h] at htail_le_free; simp at htail_le_free; omega
                have hpref_eq : prefixWithoutTail keep ((S.bs x).tail - t) = prefixWithoutTail (S.bs x).free (S.bs x).tail := by
                  dsimp only [keep]; unfold prefixWithoutTail
                  rw [List.take_take]
                  have hmin : min ((List.take ((S.bs x).free.length - t) (S.bs x).free).length - ((S.bs x).tail - t))
                      ((S.bs x).free.length - t) = (S.bs x).free.length - (S.bs x).tail := by
                    have hl : (List.take ((S.bs x).free.length - t) (S.bs x).free).length = (S.bs x).free.length - t := by
                      rw [List.length_take]; omega
                    omega
                  rw [hmin]
                change listVal v (S.bs x).locked ⊞ listVal v (prefixWithoutTail keep ((S.bs x).tail - t)) ≼ bVal v (S.bs j)
                rw [hpref_eq]
                exact O.le_trans (hprev_i.2.2 hfree_ne) hlo_le_j
              · have hk_nil : keep = [] := by
                  dsimp only [keep]; unfold prefixWithoutTail
                  have : (S.bs x).free.length - t = 0 := by dsimp only [t]; simp only [↓reduceIte] at hprev_i ⊢; omega
                  rw [this]; rfl
                exact False.elim (hne_k hk_nil)
            · by_cases hxj : x = j
              · subst hxj; simp only [hxi, ↓reduceIte]
                have hT_len : T.length = t := by dsimp only [T]; unfold tailSlice; rw [List.length_drop]; omega
                refine ⟨by dsimp only [bj', T, t] at hT_len ⊢; rw [List.length_append, hT_len]; omega,
                        by dsimp only [bj', t]; exact ht_le_Bn, ?_⟩
                intro _
                have hpref_j : prefixWithoutTail ((S.bs x).free ++ T) t = (S.bs x).free := by
                  unfold prefixWithoutTail; rw [List.length_append, hT_len, Nat.add_sub_cancel]
                  exact take_append_prefix_eq (S.bs x).free T
                change listVal v (S.bs x).locked ⊞ listVal v (prefixWithoutTail ((S.bs x).free ++ T) t) ≼ bVal v (S.bs x)
                rw [hpref_j, O.add_comm, ← bVal_eq]; exact O.le_refl _
              · simp only [hxi, hxj, ↓reduceIte]
                simp only [hxi, hxj, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hpx
                exact bundleTailInv_mono_lo (hdone_next x hx hpx) hlo_le_j

theorem subdivPassSortedRaw_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (hn : 1 ≤ n) (level0 : Bool) (k Bprev Bnext : Nat)
    (hB_step : if level0 then Bnext = Bprev else Bnext = (Bprev + 1) / 2) :
    ∀ (todo : List (Fin n)) (S : StateE n m) (lo hi : α)
      (houter : ValidOuterE v k S lo hi) (hne : S.active ≠ [])
      (htodo : ∀ x ∈ todo, x ∈ S.active)
      (ord : List (Fin n)) (hord_mem : ∀ y, y ∈ ord ↔ y ∈ S.active) (hord_nd : ord.Nodup)
      (_hord_sort : SortedBy v S ord)
      (pend : Fin n → Bool)
      (_hpp : ∀ x ∈ S.active, pend x = true →
        if level0 then (S.bs x).tail = (S.bs x).free.length ∧ (S.bs x).tail ≤ Bprev
        else BundleTailInv v (S.bs x) lo Bprev)
      (_hdn : ∀ x ∈ S.active, pend x = false → BundleTailInv v (S.bs x) lo Bnext)
      (es : ExecState m σ),
      let res := (subdivPassSortedRaw orc level0 todo S houter.1 hne htodo ord hord_mem hord_nd pend es).1
      (∀ x ∈ S.active, (res.1.bs x).locked = (S.bs x).locked) ∧
      res.2.2.2.calls ≤ es.calls + todo.length * (1 + 2 * ceilLog2 n) ∧
      (∀ x ∈ todo, res.2.2.1 x = false) ∧
      (∀ x, res.2.2.1 x = true → pend x = true) ∧
      SortedBy v res.1 res.2.1 ∧
      ∃ lo' : α, lo ≼ lo' ∧ ValidOuterE v k res.1 lo' hi ∧
        (∀ x ∈ res.1.active, res.2.2.1 x = true →
          if level0 then (res.1.bs x).tail = (res.1.bs x).free.length ∧ (res.1.bs x).tail ≤ Bprev
          else BundleTailInv v (res.1.bs x) lo' Bprev) ∧
        (∀ x ∈ res.1.active, res.2.2.1 x = false → BundleTailInv v (res.1.bs x) lo' Bnext) := by
  intro todo
  induction todo with
  | nil =>
    intro S lo hi houter _ _ ord _ _ hord_sort pend hpp hdn es
    exact ⟨(fun _ _ => rfl), by simp [subdivPassSortedRaw], (fun _ h => by cases h), (fun _ h => h),
           hord_sort, lo, O.le_refl _, houter, hpp, hdn⟩
  | cons i rest ih =>
    intro S lo hi houter hne htodo ord hord_mem hord_nd hord_sort pend hpp hdn es
    unfold subdivPassSortedRaw; dsimp only
    let st1 := subdivStepSortedRaw orc level0 S houter.1 hne ord hord_mem hord_nd pend i
      (htodo i (List.mem_cons_self ..)) es
    have hsp1 := subdivStepSortedRaw_spec hv hsound hn level0 S k Bprev Bnext lo hi houter hne
      ord hord_mem hord_nd hord_sort pend i (htodo i (List.mem_cons_self ..)) hB_step hpp hdn es
    rcases hsp1 with ⟨h1_lk, h1_c, h1_sub, h1_i, h1_sort, lo1, hlo1_ge, houter1, hpp1, hdn1⟩
    have hrec := ih st1.1.1 lo1 hi houter1 (by rw [st1.2.1]; exact hne)
      (fun x hx => by rw [st1.2.1]; exact htodo x (List.mem_cons_of_mem _ hx))
      st1.1.2.1 st1.2.2.2.2.1 st1.2.2.2.2.2 h1_sort st1.1.2.2.1 hpp1 hdn1 st1.1.2.2.2
    rcases hrec with ⟨hr_lk, hr_c, hr_todo, hr_sub, hr_sort, lo2, hlo2_ge, houter2, hpp2, hdn2⟩
    refine ⟨(fun x hx => (hr_lk x (by rw [st1.2.1]; exact hx)).trans (h1_lk x hx)), ?_, ?_,
            (fun x hx => h1_sub x (hr_sub x hx)), hr_sort, lo2, O.le_trans hlo1_ge hlo2_ge, houter2, hpp2, hdn2⟩
    · change (subdivPassSortedRaw orc level0 rest st1.1.1 st1.2.2.2.1 _ _ st1.1.2.1 _ _ st1.1.2.2.1 st1.1.2.2.2).1.2.2.2.calls ≤
        es.calls + (i :: rest).length * (1 + 2 * ceilLog2 n)
      change st1.1.2.2.2.calls ≤ es.calls + (1 + 2 * ceilLog2 n) at h1_c
      have hmul : (i :: rest).length * (1 + 2 * ceilLog2 n) = rest.length * (1 + 2 * ceilLog2 n) + (1 + 2 * ceilLog2 n) := by
        simp only [List.length_cons, Nat.succ_mul]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · cases hpx : (subdivPassSortedRaw orc level0 rest st1.1.1 st1.2.2.2.1 _ _ st1.1.2.1 _ _ st1.1.2.2.1 st1.1.2.2.2).1.2.2.1 x
        · rfl
        · have := hr_sub x hpx; rw [h1_i] at this; cases this
      · exact hr_todo x hx'

theorem subdivHalvingSortedRaw_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (hn : 1 ≤ n) (k levels B : Nat) (S : StateE n m) (lo hi : α)
    (houter : ValidOuterE v k S lo hi) (hne : S.active ≠ [])
    (ord : List (Fin n)) (hord_mem : ∀ y, y ∈ ord ↔ y ∈ S.active) (hord_nd : ord.Nodup)
    (hord_sort : SortedBy v S ord)
    (hinv : ∀ x ∈ S.active, BundleTailInv v (S.bs x) lo B) (es : ExecState m σ) :
    let res := (subdivHalvingSortedRaw orc levels S houter.1 hne ord hord_mem hord_nd es).1
    (∀ x ∈ S.active, (res.1.bs x).locked = (S.bs x).locked) ∧
    res.2.2.calls ≤ es.calls + levels * (n * (1 + 2 * ceilLog2 n)) ∧
    ∃ lo' : α, lo ≼ lo' ∧ ValidOuterE v k res.1 lo' hi ∧
      ∀ x ∈ res.1.active, BundleTailInv v (res.1.bs x) lo' (halveIter levels B) := by
  induction levels generalizing B S lo ord es with
  | zero => exact ⟨(fun _ _ => rfl), by simp [subdivHalvingSortedRaw], lo, O.le_refl _, houter, hinv⟩
  | succ r ih =>
    unfold subdivHalvingSortedRaw; dsimp only
    have hact_le : S.active.length ≤ n := by have := houter.2.1; omega
    let pass := subdivPassSortedRaw orc false S.active S houter.1 hne (fun _ h => h) ord hord_mem hord_nd (fun _ => true) es
    have hp := subdivPassSortedRaw_spec hv hsound hn false k B ((B + 1) / 2) rfl S.active S lo hi houter hne
      (fun _ h => h) ord hord_mem hord_nd hord_sort (fun _ => true) (fun x hx _ => hinv x hx) (fun _ _ h => nomatch h) es
    rcases hp with ⟨hp_lk, hp_c, hp_todo, _, hp_sort, lo1, hlo1_ge, houter1, _, hdn1⟩
    have hinv1 : ∀ x ∈ pass.1.1.active, BundleTailInv v (pass.1.1.bs x) lo1 ((B + 1) / 2) :=
      fun x hx => hdn1 x hx (hp_todo x (by rw [← pass.2.1]; exact hx))
    have hrec := ih ((B + 1) / 2) pass.1.1 lo1 houter1 (by rw [pass.2.1]; exact hne)
      pass.1.2.1 pass.2.2.2.2.1 pass.2.2.2.2.2 hp_sort hinv1 pass.1.2.2.2
    rcases hrec with ⟨hr_lk, hr_c, lo2, hlo2_ge, houter2, hinv2⟩
    refine ⟨(fun x hx => (hr_lk x (by rw [pass.2.1]; exact hx)).trans (hp_lk x hx)), ?_,
            lo2, O.le_trans hlo1_ge hlo2_ge, houter2, hinv2⟩
    change (subdivHalvingSortedRaw orc r pass.1.1 pass.2.2.2.1 _ pass.1.2.1 _ _ pass.1.2.2.2).1.2.2.calls ≤
      es.calls + (r + 1) * (n * (1 + 2 * ceilLog2 n))
    change pass.1.2.2.2.calls ≤ es.calls + S.active.length * (1 + 2 * ceilLog2 n) at hp_c
    have hle_mul : S.active.length * (1 + 2 * ceilLog2 n) ≤ n * (1 + 2 * ceilLog2 n) :=
      Nat.mul_le_mul_right _ hact_le
    have hmul : (r + 1) * (n * (1 + 2 * ceilLog2 n)) = r * (n * (1 + 2 * ceilLog2 n)) + n * (1 + 2 * ceilLog2 n) :=
      Nat.succ_mul r _
    omega

theorem subdivAllSortedRaw_spec {n m : Nat} {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (hn : 1 ≤ n) (k : Nat) (S : StateE n m) (lo hi : α)
    (houter : ValidOuterE v k S lo hi) (hne : S.active ≠ []) (es : ExecState m σ) :
    let res := (subdivAllSortedRaw orc S houter.1 hne es).1
    (∀ x ∈ S.active, (res.1.bs x).locked = (S.bs x).locked) ∧
    res.2.calls ≤ es.calls + n * ceilLog2 n + n * (1 + 2 * ceilLog2 n) * (1 + ceilLog2 m) ∧
    ∃ lo' : α, lo ≼ lo' ∧ ValidOuterE v k res.1 lo' hi ∧
      ∀ x ∈ res.1.active, BundleTailInv v (res.1.bs x) lo' 1 := by
  have hact_le : S.active.length ≤ n := by have := houter.2.1; omega
  unfold subdivAllSortedRaw; dsimp only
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
  let srt := binSortChecked orc S0 (resetTails_struct houter.1).2.1 S0.active (fun _ h => h) houter.1.1 es
  have hsrt := binSortChecked_spec hsound S0 (resetTails_struct houter.1).2.1 hn S0.active (fun _ h => h) houter.1.1 hact_le es
  let pass0 := subdivPassSortedRaw orc true S0.active S0 (resetTails_struct houter.1) hne (fun _ h => h)
    srt.1.1 srt.2.1 srt.2.2.1 (fun _ => true) srt.1.2
  have hp0 := subdivPassSortedRaw_spec hv hsound hn true k m m rfl S0.active S0 lo hi houter0 hne
    (fun _ h => h) srt.1.1 srt.2.1 srt.2.2.1 hsrt.1 (fun _ => true) (fun x hx _ => hrt_len x hx) (fun _ _ h => nomatch h) srt.1.2
  rcases hp0 with ⟨hp0_lk, hp0_c, hp0_todo, _, hp0_sort, lo0, hlo0_ge, houter1, _, hdn0⟩
  have hinv0 : ∀ x ∈ pass0.1.1.active, BundleTailInv v (pass0.1.1.bs x) lo0 m :=
    fun x hx => hdn0 x hx (hp0_todo x (by rw [← pass0.2.1]; exact hx))
  have hloop := subdivHalvingSortedRaw_spec hv hsound hn k (ceilLog2 m) m pass0.1.1 lo0 hi houter1
    (by rw [pass0.2.1]; exact hne) pass0.1.2.1 pass0.2.2.2.2.1 pass0.2.2.2.2.2 hp0_sort hinv0 pass0.1.2.2.2
  rcases hloop with ⟨hl_lk, hl_c, loF, hloF_ge, houterF, hinvF⟩
  refine ⟨(fun x hx => (hl_lk x (by rw [pass0.2.1]; exact hx)).trans (hp0_lk x hx)), ?_,
          loF, O.le_trans hlo0_ge hloF_ge, houterF, fun x hx => ?_⟩
  · change (subdivHalvingSortedRaw orc (ceilLog2 m) pass0.1.1 pass0.2.2.2.1 _ pass0.1.2.1 _ _ pass0.1.2.2.2).1.2.2.calls ≤
      es.calls + n * ceilLog2 n + n * (1 + 2 * ceilLog2 n) * (1 + ceilLog2 m)
    have hsrt_c : srt.1.2.calls ≤ es.calls + S0.active.length * ceilLog2 n := hsrt.2
    change pass0.1.2.2.2.calls ≤ srt.1.2.calls + S0.active.length * (1 + 2 * ceilLog2 n) at hp0_c
    have hle1 : S0.active.length * ceilLog2 n ≤ n * ceilLog2 n := Nat.mul_le_mul_right _ hact_le
    have hle2 : S0.active.length * (1 + 2 * ceilLog2 n) ≤ n * (1 + 2 * ceilLog2 n) := Nat.mul_le_mul_right _ hact_le
    have hmul : n * (1 + 2 * ceilLog2 n) * (1 + ceilLog2 m) =
        n * (1 + 2 * ceilLog2 n) + ceilLog2 m * (n * (1 + 2 * ceilLog2 n)) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (ceilLog2 m)]
    omega
  · have h1 := hinvF x hx
    exact ⟨h1.1, Nat.le_trans h1.2.1 (halveIter_ceilLog2_le_one m), h1.2.2⟩

/-- **Concrete `Meta-Theorem E0` Soundness Instance**: `sortedRawBalancer` satisfies the sufficient
    interface `RawBalancerSound` with `Q_bal = n * ceilLog2 n + n * (1 + 2 * ceilLog2 n) * (1 + ceilLog2 m)`. -/
theorem sortedRawBalancer_sound {n m k : Nat} (hn : 1 ≤ n) {v : Fin m → α}
    (hv : ∀ g, O.zero ≼ v g) :
    RawBalancerSound v k (n * ceilLog2 n + n * (1 + 2 * ceilLog2 n) * (1 + ceilLog2 m))
      (sortedRawBalancer (n := n) (m := m)) := by
  intro σ orc hsound S lo hi houter hne es
  dsimp only [sortedRawBalancer]
  obtain ⟨hlk, hc, lo', hlo', houter', hinv'⟩ := subdivAllSortedRaw_spec hv hsound hn k S lo hi houter hne es
  exact ⟨hlk, by omega, lo', hlo', houter', fun h hh _ => hinv' h hh⟩

/-- **Theorem E-Sorted (Computable, Valuation-Free `O(k n^2 log n log m)` Soundness & Query Bound)**:
    Directly instantiated via executable Meta-Theorem E0 (`metaTheoremE0_lock_evict`).
    Works for ALL `OrderedAddVal α` (`Int`, `QVal`, etc.), ALL `n ≥ 2, m ≥ 0, k ≥ 1`,
    ALL nonnegative `v : Fin m → α`, and ALL stateful adversarial `OracleSound v orc`. -/
theorem theoremE_sorted_correct {n m : Nat} (hn : 2 ≤ n) {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc) (k : Nat) (s0 : σ) :
    let res := runTheoremESorted n m k (by omega : 1 ≤ n) orc s0
    res.1.length = n ∧
    IsCertifiedKWitnessEF1Alloc v k res.1 ∧
    res.2.calls ≤ (n * k + n) * (2 * (n - 1) + (n * ceilLog2 n + n * (1 + 2 * ceilLog2 n) * (1 + ceilLog2 m))) :=
  metaTheoremE0_lock_evict hn hv hsound (sortedRawBalancer_sound (by omega) hv) s0

end SoundnessSorted

#print axioms runTheoremESorted
#print axioms sortedRawBalancer_replayDet
#print axioms theoremE_sorted_valuation_independent
#print axioms sortedRawBalancer_sound
#print axioms theoremE_sorted_correct

end EFXQuery
