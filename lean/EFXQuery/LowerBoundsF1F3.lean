/-
  EFXQuery.LowerBoundsF1F3: Formalized binary-valuation comparison-query lower bounds F1, F3, and F4 (Lean 4.35.0-rc2).

  Proves (zero `sorry`, zero warnings, standard axioms only):
    1. **Theorem F1 (`f1_binary_depth_bound`)**:
       Binary-split lower bound `m ≤ n * 2 ^ (allocTreeDepth T)` for uncertified EF1
       under arbitrary overlapping subset comparisons.
    2. **Theorem F3 (`f3_certified_kwitness_lower_bound` & `f3_power_corollary`)**:
       Exact witness-locating lower bound for certified positional `k`-witness EF1 (`arXiv:2608.16109` §7)
       on binary `{0, 1}` valuations: for all `n ≥ 2`, `1 ≤ r ≤ k`, `s = n * (r - 1) + 1 ≤ m`,
         `binom m r ≤ n * binom s r * 2 ^ (orderedTreeDepth T)`
       and
         `m ^ r ≤ n * s ^ r * 2 ^ (orderedTreeDepth T)`.
    3. **Theorem F4 (`binary_existential_to_certified`, `f4_existential_binomial_bound`, `f4_existential_power`)**:
       Existential-to-certified reduction for `1 ≤ r < k`, `s = n * (r - 1) + 1 ≤ m`:
       on binary valuations with `s` ones, every existential `k`-witness EF1 allocation automatically
       satisfies certified positional `k`-witness EF1 in any within-bundle order, giving identical
       binomial and power lower bounds for uncertified existential `k`-witness EF1 (hence tight
       `Θ(k log m)` for both certified and existential models whenever `1 ≤ k ≤ m^(1-ε)`).
-/

import EFXQuery.Common

namespace EFXQuery

/-! ## Section 1: Theorem F1 — Binary-Split Lower Bound for Uncertified EF1 -/

def twoVal {m : Nat} (a b g : Fin m) : Nat :=
  (if g = a then 1 else 0) + (if g = b then 1 else 0)

def subsetTwoVal {m : Nat} (a b : Fin m) (S : Fin m → Bool) : Nat :=
  (if S a then 1 else 0) + (if S b then 1 else 0)

def evalAllocTree {n m : Nat} (a b : Fin m) : AllocCompTree n m → (Fin m → Fin n)
  | .leaf owner => owner
  | .query X Y yes no =>
    if subsetTwoVal a b X ≤ subsetTwoVal a b Y then evalAllocTree a b yes else evalAllocTree a b no

def SatisfiesTwoValEF1 {n m : Nat} (a b : Fin m) (owner : Fin m → Fin n) : Prop :=
  owner a ≠ owner b

private theorem pigeonhole_list_fin {n m : Nat} (C : List (Fin m)) (hnd : C.Nodup)
    (owner : Fin m → Fin n) (hbig : n < C.length) :
    ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ owner a = owner b := by
  have haux : ∀ (L : List (Fin m)), L.Nodup →
      (∀ a ∈ L, ∀ b ∈ L, owner a = owner b → a = b) →
      ∀ (k : Nat), (∀ x ∈ L, (owner x).val < k) → L.length ≤ k := by
    intro L hL hinj k
    induction k generalizing L with
    | zero =>
      intro hlt
      cases L with
      | nil => exact Nat.le_refl 0
      | cons x _ => have := hlt x (List.mem_cons_self ..); omega
    | succ r ih =>
      intro hlt
      let L_lt := L.filter (fun x => decide ((owner x).val < r))
      let L_eq := L.filter (fun x => decide ((owner x).val = r))
      have hlen : L.length = L_lt.length + L_eq.length := by
        dsimp only [L_lt, L_eq]
        clear ih hinj hL
        induction L with
        | nil => rfl
        | cons x rest ihr =>
          have hx := hlt x (List.mem_cons_self ..)
          have hrest := ihr (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
          simp only [List.length_cons, List.filter_cons]
          by_cases hxr : (owner x).val < r
          · have hne : (owner x).val ≠ r := by omega
            simp [hxr, hne]; omega
          · have heq : (owner x).val = r := by omega
            simp [heq]; omega
      have hlt_le : L_lt.length ≤ r :=
        ih L_lt (nodup_filter _ hL)
          (fun a ha b hb => hinj a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1)
          (fun x hx => by have := (List.mem_filter.mp hx).2; simpa using this)
      have heq_le : L_eq.length ≤ 1 := by
        cases hEq : L_eq with
        | nil => simp
        | cons x rest =>
          cases rest with
          | nil => simp
          | cons y tail =>
            have hnd_eq : L_eq.Nodup := nodup_filter _ hL
            rw [hEq, List.nodup_cons] at hnd_eq
            have hx_m : x ∈ L_eq := by rw [hEq]; exact List.mem_cons_self ..
            have hy_m : y ∈ L_eq := by rw [hEq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            have hx_val : (owner x).val = r := by simpa using (List.mem_filter.mp hx_m).2
            have hy_val : (owner y).val = r := by simpa using (List.mem_filter.mp hy_m).2
            have hxy := hinj x (List.mem_filter.mp hx_m).1 y (List.mem_filter.mp hy_m).1 (Fin.ext (by omega))
            subst hxy
            exact False.elim (hnd_eq.1 (List.mem_cons_self ..))
      omega
  apply Classical.byContradiction
  intro hno
  have hinj : ∀ a ∈ C, ∀ b ∈ C, owner a = owner b → a = b := by
    intro a ha b hb heq
    apply Classical.byContradiction
    intro hne
    exact hno ⟨a, ha, b, hb, hne, heq⟩
  have hle := haux C hnd hinj n (fun x _ => (owner x).isLt)
  omega

/-- **Theorem F1**: Any comparison decision tree solving uncertified EF1 on `n ≥ 2` agents and
    `m` goods (even restricted to two-heavy-goods `{0, 1}` valuations) satisfies `m ≤ n * 2^d`. -/
theorem f1_binary_depth_bound (n m : Nat) (_hn : 2 ≤ n)
    (T : AllocCompTree n m)
    (hT : ∀ a b : Fin m, a ≠ b → SatisfiesTwoValEF1 a b (evalAllocTree a b T)) :
    m ≤ n * 2 ^ (allocTreeDepth T) := by
  have haux : ∀ (t : AllocCompTree n m) (C : List (Fin m)), C.Nodup →
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → SatisfiesTwoValEF1 a b (evalAllocTree a b t)) →
      C.length ≤ n * 2 ^ (allocTreeDepth t) := by
    intro t
    induction t with
    | leaf owner =>
      intro C hnd hok
      simp only [allocTreeDepth, Nat.pow_zero, Nat.mul_one]
      apply Classical.byContradiction
      intro hgt
      rcases pigeonhole_list_fin C hnd owner (by omega) with ⟨a, ha, b, hb, hne, hsame⟩
      exact hok a ha b hb hne hsame
    | query X Y yes no ihy ihn =>
      intro C hnd hok
      let p := fun x => X x && !(Y x)
      let L := C.filter (fun x => !(p x))
      let R := C.filter p
      have hlen : L.length + R.length = C.length := by
        unfold L R; clear hok hnd
        induction C with
        | nil => rfl
        | cons x xs ih => cases h : p x <;> simp [List.filter, h] <;> omega
      have hL := ihy L (nodup_filter _ hnd) (by
        intro a ha b hb ne
        obtain ⟨ha', pa⟩ := List.mem_filter.mp ha
        obtain ⟨hb', pb⟩ := List.mem_filter.mp hb
        have hc : subsetTwoVal a b X ≤ subsetTwoVal a b Y := by
          unfold p at pa pb; unfold subsetTwoVal
          cases xa : X a <;> cases ya : Y a <;> cases xb : X b <;> cases yb : Y b <;>
            simp [xa, ya, xb, yb] at pa pb ⊢
        simpa only [evalAllocTree, ite_eq_left hc] using hok a ha' b hb' ne)
      have hR := ihn R (nodup_filter _ hnd) (by
        intro a ha b hb ne
        obtain ⟨ha', pa⟩ := List.mem_filter.mp ha
        obtain ⟨hb', pb⟩ := List.mem_filter.mp hb
        have hc : ¬ subsetTwoVal a b X ≤ subsetTwoVal a b Y := by
          simp [p] at pa pb; simp [subsetTwoVal, pa.1, pa.2, pb.1, pb.2]
        simpa only [evalAllocTree, ite_eq_right hc] using hok a ha' b hb' ne)
      have l := Nat.le_trans hL (Nat.mul_le_mul_left n (powTwoMonotone (Nat.le_max_left (allocTreeDepth yes) (allocTreeDepth no))))
      have r := Nat.le_trans hR (Nat.mul_le_mul_left n (powTwoMonotone (Nat.le_max_right (allocTreeDepth yes) (allocTreeDepth no))))
      unfold allocTreeDepth
      rw [Nat.add_comm 1, Nat.pow_succ, ← Nat.mul_assoc]
      omega
  have hres := haux T (allFin m) (nodup_allFin m) (fun a _ b _ hne => hT a b hne)
  rwa [allFin_length] at hres

/-! ## Section 2: Shared `Nat`-Valued Predicates & Combinatorial Helpers -/

def listNatVal {m : Nat} (v : Fin m → Nat) : List (Fin m) → Nat
  | [] => 0
  | g :: rest => v g + listNatVal v rest

theorem listNatVal_append {m : Nat} (v : Fin m → Nat) (xs ys : List (Fin m)) :
    listNatVal v (xs ++ ys) = listNatVal v xs + listNatVal v ys := by
  induction xs with
  | nil => simp [listNatVal]
  | cons a rest ih => simp [listNatVal, ih]; omega

theorem listNatVal_mem_le {m : Nat} (v : Fin m → Nat) {g : Fin m} {xs : List (Fin m)} (h : g ∈ xs) :
    v g ≤ listNatVal v xs := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    cases h with
    | head => simp [listNatVal]
    | tail _ hr => have := ih hr; simp [listNatVal]; omega

theorem listNatVal_sum_eq_subsetNatVal {m : Nat} (v : Fin m → Nat) (L : List (Fin m))
    (hnd : L.Nodup) :
    listNatVal v L = sumNat ((allFin m).map (fun g => if g ∈ L then v g else 0)) := by
  have haux : ∀ (U : List (Fin m)), U.Nodup → (∀ x ∈ L, x ∈ U) →
      listNatVal v L = sumNat (U.map (fun g => if g ∈ L then v g else 0)) := by
    intro U hU hsub
    induction L generalizing U with
    | nil =>
      simp only [listNatVal, List.not_mem_nil, ↓reduceIte]
      rw [sumNat_map_const]; simp
    | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      have haU : a ∈ U := hsub a (List.mem_cons_self ..)
      have hsplit := sumNat_map_eraseOne (fun g => if g ∈ a :: rest then v g else 0) haU
      have ha_val : (if a ∈ a :: rest then v a else 0) = v a := by simp
      have hcongr : sumNat ((eraseOne a U).map (fun g => if g ∈ a :: rest then v g else 0)) =
          sumNat ((eraseOne a U).map (fun g => if g ∈ rest then v g else 0)) := by
        apply sumNat_map_congr
        intro x hx
        have hne : x ≠ a := ((mem_eraseOne_iff hU).mp hx).2
        simp [hne]
      have hsub' : ∀ x ∈ rest, x ∈ eraseOne a U := fun x hx =>
        (mem_eraseOne_iff hU).mpr ⟨hsub x (List.mem_cons_of_mem _ hx), fun heq => hnd.1 (heq ▸ hx)⟩
      have hrec := ih hnd.2 (eraseOne a U) (nodup_eraseOne hU) hsub'
      rw [listNatVal, ← hsplit, ha_val, hcongr, ← hrec]; omega
  exact haux (allFin m) (nodup_allFin m) (fun x _ => mem_allFin m x)

/-- Exact certified `k`-witness EF1 predicate (`arXiv:2608.16109` §7) on `Nat` valuations. -/
def CertifiedKWitnessNat {m : Nat} (v : Fin m → Nat) (n k : Nat) (out : List (List (Fin m))) : Prop :=
  out.length = n ∧
  (∀ g : Fin m, sumNat (out.map (countIn g)) = 1) ∧
  (∀ B ∈ out, B.Nodup) ∧
  (∀ B ∈ out, ∀ C ∈ out, ∀ (idx : Nat) (h : idx < B.length), B.length - k ≤ idx →
    listNatVal v B - v (B[idx]'h) ≤ listNatVal v C)

/-- Existential (uncertified) `k`-witness EF1 predicate on `Nat` valuations. -/
def ExistentialKWitnessNat {m : Nat} (v : Fin m → Nat) (n k : Nat) (out : List (List (Fin m))) : Prop :=
  out.length = n ∧
  (∀ g : Fin m, sumNat (out.map (countIn g)) = 1) ∧
  (∀ B ∈ out, B.Nodup) ∧
  (∀ B ∈ out, ∃ W : List (Fin m), W.Nodup ∧ (∀ g ∈ W, g ∈ B) ∧ W.length = min k B.length ∧
    ∀ g ∈ W, ∀ C ∈ out, listNatVal v B - v g ≤ listNatVal v C)

theorem certified_implies_existential {m : Nat} {v : Fin m → Nat} {n k : Nat} {out : List (List (Fin m))}
    (h : CertifiedKWitnessNat v n k out) : ExistentialKWitnessNat v n k out := by
  rcases h with ⟨hlen, hpart, hnd, hwit⟩
  refine ⟨hlen, hpart, hnd, ?_⟩
  intro B hB
  let W := B.drop (B.length - k)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · have hBnd := hnd B hB
    have hsplit : B.take (B.length - k) ++ W = B := List.take_append_drop (B.length - k) B
    rw [← hsplit, List.nodup_append] at hBnd
    exact hBnd.2.1
  · intro g hg
    have hsplit : B.take (B.length - k) ++ W = B := List.take_append_drop (B.length - k) B
    rw [← hsplit]; exact List.mem_append_right _ hg
  · dsimp only [W]; rw [List.length_drop]; omega
  · intro g hg C hC
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have hlenW : W.length = B.length - (B.length - k) := List.length_drop ..
    have hidx_lt : B.length - k + j < B.length := by omega
    have hget : W[j]'hj = B[B.length - k + j]'hidx_lt := List.getElem_drop ..
    rw [hget]
    exact hwit B hB C hC (B.length - k + j) hidx_lt (by omega)

theorem nodup_length_le_of_inj_map {A B : Type} [DecidableEq B]
    (xs : List A) (ys : List B) (f : A → B)
    (hnd : xs.Nodup)
    (hmem : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have haY : f a ∈ ys := hmem a (List.mem_cons_self ..)
    have hmem' : ∀ x ∈ rest, f x ∈ eraseOne (f a) ys := by
      intro x hx
      have hne : f x ≠ f a := fun heq =>
        hnd.1 (hinj x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) heq ▸ hx)
      have hAux : ∀ (L : List B) (u v : B), u ∈ L → u ≠ v → u ∈ eraseOne v L := by
        intro L u v hu huv
        induction L with
        | nil => cases hu
        | cons z zs ihz =>
          unfold eraseOne
          by_cases hzv : z = v
          · subst hzv
            cases hu with
            | head => exact False.elim (huv rfl)
            | tail _ hr => simp only [↓reduceIte]; exact hr
          · simp only [hzv, ↓reduceIte, List.mem_cons]
            cases hu with
            | head => exact Or.inl rfl
            | tail _ hr => exact Or.inr (ihz hr)
      exact hAux ys (f x) (f a) (hmem x (List.mem_cons_of_mem _ hx)) hne
    have hrec := ih (eraseOne (f a) ys) hnd.2 hmem'
      (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have hlen := eraseOne_length_of_mem haY
    simp only [List.length_cons]; omega

def binVal {m : Nat} (P : List (Fin m)) (g : Fin m) : Nat :=
  if g ∈ P then 1 else 0

theorem listNatVal_binVal_eq_filter_len {m : Nat} (P B : List (Fin m)) :
    listNatVal (binVal P) B = (B.filter (fun g => decide (g ∈ P))).length := by
  induction B with
  | nil => rfl
  | cons a rest ih =>
    rw [listNatVal, List.filter_cons, ih]
    by_cases ha : a ∈ P
    · have h1 : binVal P a = 1 := ite_eq_left ha
      simp only [h1, ha, decide_true, ↓reduceIte, List.length_cons]; omega
    · have h0 : binVal P a = 0 := ite_eq_right ha
      simp only [h0, ha, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem sum_filter_partition_eq {m : Nat} (out : List (List (Fin m))) (P : List (Fin m))
    (hpart : ∀ g : Fin m, sumNat (out.map (countIn g)) = 1)
    (hPnd : P.Nodup) :
    sumNat (out.map (fun B => listNatVal (binVal P) B)) = P.length := by
  have haux : ∀ (Q : List (Fin m)), Q.Nodup →
      sumNat (out.map (fun B => listNatVal (binVal Q) B)) = Q.length := by
    intro Q hQ
    induction Q with
    | nil =>
      have h0 : ∀ (B : List (Fin m)), listNatVal (binVal []) B = 0 := by
        intro B
        induction B with
        | nil => rfl
        | cons a rest ih =>
          rw [listNatVal, ih]
          have : binVal [] a = 0 := ite_eq_right List.not_mem_nil
          rw [this]
      rw [sumNat_map_congr (fun B _ => h0 B), sumNat_map_const]; simp
    | cons a rest ih =>
      rw [List.nodup_cons] at hQ
      have hsplit : ∀ (B : List (Fin m)), listNatVal (binVal (a :: rest)) B =
          countIn a B + listNatVal (binVal rest) B := by
        intro B
        induction B with
        | nil => rfl
        | cons x xs ihx =>
          rw [listNatVal, countIn, listNatVal, ihx]
          by_cases hxa : x = a
          · subst hxa
            have h1 : binVal (x :: rest) x = 1 := ite_eq_left (List.mem_cons_self ..)
            have h0 : binVal rest x = 0 := ite_eq_right hQ.1
            simp only [h1, h0, ↓reduceIte]; omega
          · have h1 : binVal (a :: rest) x = binVal rest x := by
              unfold binVal; simp [hxa]
            simp only [h1, hxa, ↓reduceIte]; omega
      have hadd : ∀ (L : List (List (Fin m))) (f g : List (Fin m) → Nat),
          sumNat (L.map (fun B => f B + g B)) = sumNat (L.map f) + sumNat (L.map g) := by
        intro L f g
        induction L with
        | nil => rfl
        | cons b bs ihb => simp [sumNat, ihb]; omega
      rw [sumNat_map_congr (fun B _ => hsplit B), hadd, hpart a, ih hQ.2]
      simp; omega
  exact haux P hPnd

/-! ## Section 3: Theorem F3 — Exact Witness-Locating Lower Bound for Certified `k`-Witness EF1 -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def fallingFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => fallingFact n k * (n - k)

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => unfold fact; exact Nat.mul_pos (Nat.succ_pos k) ih

theorem binom_pos {n k : Nat} (h : k ≤ n) : 0 < binom n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact Nat.zero_lt_one
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_lt_one
    | succ k =>
      unfold binom
      have h1 := ih (k := k) (by omega)
      omega

theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => unfold binom; rw [ih (by omega), ih (by omega)]

theorem fact_mul_binom (n k : Nat) : fact k * binom n k = fallingFact n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [binom, fallingFact]
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have hff : ∀ (a j : Nat), fallingFact (a + 1) (j + 1) = (a + 1) * fallingFact a j := by
        intro a j
        induction j with
        | zero => simp [fallingFact]
        | succ j ihj =>
          unfold fallingFact
          rw [ihj, Nat.mul_assoc]
          have hsub : a + 1 - (j + 1) = a - j := by omega
          rw [hsub]
      have h1 := ih k
      have h2 := ih (k + 1)
      by_cases hkn : k ≤ n
      · unfold binom
        rw [Nat.mul_add, h2, hff n k]
        have hfk : fact (k + 1) = (k + 1) * fact k := rfl
        rw [hfk, Nat.mul_assoc, h1]
        have hstep : fallingFact n (k + 1) = fallingFact n k * (n - k) := rfl
        rw [hstep]
        rw [Nat.mul_comm (fallingFact n k) (n - k), ← Nat.add_mul]
        have hadd : k + 1 + (n - k) = n + 1 := by omega
        rw [hadd]
      · have hgt : n + 1 < k + 1 := by omega
        rw [binom_eq_zero_of_lt hgt, Nat.mul_zero]
        have hff0 : ∀ (a j : Nat), a < j → fallingFact a j = 0 := by
          intro a j
          induction j with
          | zero => omega
          | succ j ihj =>
            intro hlt; unfold fallingFact
            by_cases hle : a ≤ j
            · have : a - j = 0 := by omega
              rw [this, Nat.mul_zero]
            · rw [ihj (by omega), Nat.zero_mul]
        exact (hff0 (n + 1) (k + 1) hgt).symm

theorem fallingFact_mul_fact {s r : Nat} (hrs : r ≤ s) :
    fallingFact s r * fact (s - r) = fact s := by
  induction r with
  | zero => simp [fallingFact]
  | succ r ih =>
    have hsub : s - r = (s - (r + 1)) + 1 := by omega
    have hfs : fact (s - r) = (s - r) * fact (s - (r + 1)) := by
      have h1 : fact ((s - (r + 1)) + 1) = ((s - (r + 1)) + 1) * fact (s - (r + 1)) := rfl
      rw [← hsub] at h1; exact h1
    have hff : fallingFact s (r + 1) = fallingFact s r * (s - r) := rfl
    rw [hff, Nat.mul_assoc, ← hfs]
    exact ih (by omega)

theorem binom_absorption {m s r : Nat} (hrs : r ≤ s) (hsm : s ≤ m) :
    binom m s * binom s r = binom m r * binom (m - r) (s - r) := by
  have hff_split : ∀ (a b c : Nat), b ≤ c → c ≤ a →
      fallingFact a c = fallingFact a b * fallingFact (a - b) (c - b) := by
    intro a b c hbc hca
    have haux : ∀ (d : Nat), b + d ≤ a → fallingFact a (b + d) = fallingFact a b * fallingFact (a - b) d := by
      intro d
      induction d with
      | zero => intro _; simp [fallingFact]
      | succ d ih =>
        intro hbd
        have h1 : b + (d + 1) = (b + d) + 1 := by omega
        have hstep1 : fallingFact a ((b + d) + 1) = fallingFact a (b + d) * (a - (b + d)) := rfl
        have hstep2 : fallingFact (a - b) (d + 1) = fallingFact (a - b) d * (a - b - d) := rfl
        rw [h1, hstep1, ih (by omega), Nat.mul_assoc, hstep2]
        have hsub : a - (b + d) = a - b - d := by omega
        rw [hsub]
    have hcd : c = b + (c - b) := by omega
    have hres := haux (c - b) (by omega)
    rw [← hcd] at hres
    exact hres
  have hfs_eq : fact s = fact r * fact (s - r) * binom s r := by
    rw [← fallingFact_mul_fact hrs, ← fact_mul_binom s r]
    rw [Nat.mul_right_comm (fact r) (binom s r) (fact (s - r))]
  apply Nat.eq_of_mul_eq_mul_left (fact_pos s)
  calc fact s * (binom m s * binom s r)
    _ = (fact s * binom m s) * binom s r := (Nat.mul_assoc ..).symm
    _ = fallingFact m s * binom s r := by rw [fact_mul_binom]
    _ = (fallingFact m r * fallingFact (m - r) (s - r)) * binom s r := by rw [hff_split m r s hrs hsm]
    _ = ((fact r * binom m r) * (fact (s - r) * binom (m - r) (s - r))) * binom s r := by
          rw [fact_mul_binom, fact_mul_binom]
    _ = (fact r * fact (s - r) * binom s r) * (binom m r * binom (m - r) (s - r)) := by
          have t1 : (fact r * binom m r) * (fact (s - r) * binom (m - r) (s - r)) =
              (fact r * fact (s - r)) * (binom m r * binom (m - r) (s - r)) := by
            rw [Nat.mul_assoc (fact r), Nat.mul_left_comm (binom m r) (fact (s - r)), ← Nat.mul_assoc]
          rw [t1, Nat.mul_right_comm (fact r * fact (s - r)) (binom m r * binom (m - r) (s - r)) (binom s r)]
    _ = fact s * (binom m r * binom (m - r) (s - r)) := by rw [← hfs_eq]

theorem pow_mul_binom_le {m s r : Nat} (hrs : r ≤ s) (hsm : s ≤ m) :
    m ^ r * binom s r ≤ s ^ r * binom m r := by
  have hff : m ^ r * fallingFact s r ≤ s ^ r * fallingFact m r := by
    induction r with
    | zero => simp [fallingFact]
    | succ j ih =>
      have hprev := ih (by omega)
      have hff1 : fallingFact s (j + 1) = fallingFact s j * (s - j) := rfl
      have hff2 : fallingFact m (j + 1) = fallingFact m j * (m - j) := rfl
      rw [hff1, hff2, Nat.pow_succ, Nat.pow_succ]
      have hstep : m * (s - j) ≤ s * (m - j) := by
        have h1 : m * (s - j) + m * j = m * s := by rw [← Nat.mul_add]; congr 1; omega
        have h2 : s * (m - j) + s * j = s * m := by rw [← Nat.mul_add]; congr 1; omega
        have h3 : s * j ≤ m * j := Nat.mul_le_mul_right j hsm
        rw [Nat.mul_comm s m] at h2; omega
      calc m ^ j * m * (fallingFact s j * (s - j))
        _ = (m ^ j * fallingFact s j) * (m * (s - j)) := by
              rw [Nat.mul_assoc (m ^ j), Nat.mul_left_comm m (fallingFact s j), ← Nat.mul_assoc]
        _ ≤ (s ^ j * fallingFact m j) * (s * (m - j)) := Nat.mul_le_mul hprev hstep
        _ = s ^ j * s * (fallingFact m j * (m - j)) := by
              rw [Nat.mul_assoc (s ^ j), Nat.mul_left_comm (fallingFact m j) s, ← Nat.mul_assoc]
  have hmul : fact r * (m ^ r * binom s r) ≤ fact r * (s ^ r * binom m r) := by
    rw [Nat.mul_left_comm (fact r) (m ^ r), Nat.mul_left_comm (fact r) (s ^ r),
        fact_mul_binom, fact_mul_binom]
    exact hff
  exact Nat.le_of_mul_le_mul_left hmul (fact_pos r)

def subsetsOfSize {A : Type} : List A → Nat → List (List A)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: rest, k + 1 => (subsetsOfSize rest k).map (a :: ·) ++ subsetsOfSize rest (k + 1)

theorem subsetsOfSize_length {A : Type} (L : List A) (r : Nat) :
    (subsetsOfSize L r).length = binom L.length r := by
  induction L generalizing r with
  | nil => cases r <;> rfl
  | cons a rest ih =>
    cases r with
    | zero => rfl
    | succ k => simp [subsetsOfSize, binom, ih]

theorem subsetsOfSize_mem_props {A : Type} {L : List A} {r : Nat} {P : List A}
    (hnd : L.Nodup) (hP : P ∈ subsetsOfSize L r) :
    P.length = r ∧ P.Nodup ∧ (∀ x ∈ P, x ∈ L) := by
  induction L generalizing r P with
  | nil =>
    cases r with
    | zero => simp [subsetsOfSize] at hP; subst hP; exact ⟨rfl, List.nodup_nil, fun _ h => nomatch h⟩
    | succ _ => simp [subsetsOfSize] at hP
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases r with
    | zero => simp [subsetsOfSize] at hP; subst hP; exact ⟨rfl, List.nodup_nil, fun _ h => nomatch h⟩
    | succ k =>
      simp only [subsetsOfSize, List.mem_append, List.mem_map] at hP
      rcases hP with ⟨Q, hQ, rfl⟩ | hQ
      · rcases ih hnd.2 hQ with ⟨hl, hqnd, hqsub⟩
        refine ⟨by simp [hl], List.nodup_cons.mpr ⟨fun ha => hnd.1 (hqsub a ha), hqnd⟩, ?_⟩
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hqsub x hx')
      · rcases ih hnd.2 hQ with ⟨hl, hqnd, hqsub⟩
        exact ⟨hl, hqnd, fun x hx => List.mem_cons_of_mem _ (hqsub x hx)⟩

theorem subsetsOfSize_eq_of_mem_iff {A : Type} {L : List A} {r : Nat} {P Q : List A}
    (hnd : L.Nodup) (hP : P ∈ subsetsOfSize L r) (hQ : Q ∈ subsetsOfSize L r)
    (heq : ∀ x, x ∈ P ↔ x ∈ Q) : P = Q := by
  induction L generalizing r P Q with
  | nil =>
    cases r with
    | zero => simp [subsetsOfSize] at hP hQ; rw [hP, hQ]
    | succ _ => simp [subsetsOfSize] at hP
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases r with
    | zero => simp [subsetsOfSize] at hP hQ; rw [hP, hQ]
    | succ k =>
      simp only [subsetsOfSize, List.mem_append, List.mem_map] at hP hQ
      rcases hP with ⟨P', hP', rfl⟩ | hP' <;> rcases hQ with ⟨Q', hQ', rfl⟩ | hQ'
      · congr 1
        apply ih hnd.2 hP' hQ'
        intro x
        have h1 := (subsetsOfSize_mem_props hnd.2 hP').2.2
        have h2 := (subsetsOfSize_mem_props hnd.2 hQ').2.2
        have hiff := heq x
        simp only [List.mem_cons] at hiff
        constructor
        · intro hx
          have hne : x ≠ a := fun h => hnd.1 (h ▸ h1 x hx)
          rcases hiff.mp (Or.inr hx) with rfl | hxq
          · exact False.elim (hne rfl)
          · exact hxq
        · intro hx
          have hne : x ≠ a := fun h => hnd.1 (h ▸ h2 x hx)
          rcases hiff.mpr (Or.inr hx) with rfl | hxp
          · exact False.elim (hne rfl)
          · exact hxp
      · exfalso
        have haQ : a ∈ Q := (heq a).mp (List.mem_cons_self ..)
        exact hnd.1 ((subsetsOfSize_mem_props hnd.2 hQ').2.2 a haQ)
      · exfalso
        have haP : a ∈ P := (heq a).mpr (List.mem_cons_self ..)
        exact hnd.1 ((subsetsOfSize_mem_props hnd.2 hP').2.2 a haP)
      · exact ih hnd.2 hP' hQ' heq

private theorem nodup_map_inj {A B : Type} {f : A → B} {xs : List A}
    (hinj : ∀ x y, f x = f y → x = y) (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    exact hnd.1 (hinj y a hfy ▸ hy)

theorem subsetsOfSize_nodup {A : Type} {L : List A} (hnd : L.Nodup) (r : Nat) :
    (subsetsOfSize L r).Nodup := by
  induction L generalizing r with
  | nil => cases r <;> simp [subsetsOfSize]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases r with
    | zero => simp [subsetsOfSize]
    | succ k =>
      simp only [subsetsOfSize, List.nodup_append]
      refine ⟨nodup_map_inj (fun _ _ h => (List.cons.inj h).2) (ih hnd.2 k), ih hnd.2 (k + 1), ?_⟩
      intro X hX Y hY heq
      subst heq
      rcases List.mem_map.mp hX with ⟨P', _, rfl⟩
      exact hnd.1 ((subsetsOfSize_mem_props hnd.2 hY).2.2 a (List.mem_cons_self ..))

theorem subsetsOfSize_filter_mem {A : Type} [DecidableEq A] {L : List A} {W : List A} {r : Nat}
    {P : List A} (hnd : L.Nodup) (hP : P ∈ subsetsOfSize L r) :
    P.filter (fun x => !decide (x ∈ W)) ∈
      subsetsOfSize (L.filter (fun x => !decide (x ∈ W))) (P.filter (fun x => !decide (x ∈ W))).length := by
  induction L generalizing r P with
  | nil =>
    cases r with
    | zero => simp [subsetsOfSize] at hP; subst hP; simp [subsetsOfSize]
    | succ _ => simp [subsetsOfSize] at hP
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases r with
    | zero => simp [subsetsOfSize] at hP; subst hP; simp [subsetsOfSize]
    | succ k =>
      simp only [subsetsOfSize, List.mem_append, List.mem_map] at hP
      simp only [List.filter_cons]
      rcases hP with ⟨Q, hQ, rfl⟩ | hQ
      · have hih := ih hnd.2 hQ
        by_cases haW : a ∈ W
        · simp [haW]; exact hih
        · simp only [List.filter_cons, haW, decide_false, Bool.not_false, ↓reduceIte, List.length_cons]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hih, rfl⟩)
      · have hih := ih hnd.2 hQ
        by_cases haW : a ∈ W
        · simp [haW]; exact hih
        · simp only [haW, decide_false, Bool.not_false, ↓reduceIte]
          cases hlen : (P.filter (fun x => !decide (x ∈ W))).length with
          | zero => rw [hlen] at hih; simp [subsetsOfSize] at hih ⊢; exact hih
          | succ j => rw [hlen] at hih; exact List.mem_append_right _ hih

/-- Shared pigeonhole averaging lemma used by both F3 and F4:
    if `n ≥ 2` nonnegative integers sum to `n * (r - 1) + 1` (`r ≥ 1`),
    some element is `≥ r` and some element is `≤ r - 1`. -/
theorem exists_ge_and_le_of_sum {A : Type} (L : List A) (f : A → Nat) (n r : Nat)
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hlen : L.length = n)
    (hsum : sumNat (L.map f) = n * (r - 1) + 1) :
    (∃ x ∈ L, r ≤ f x) ∧ (∃ y ∈ L, f y ≤ r - 1) := by
  constructor
  · apply Classical.byContradiction
    intro hno
    have hall : ∀ x ∈ L, f x ≤ r - 1 := fun x hx => by
      have : ¬(r ≤ f x) := fun h => hno ⟨x, hx, h⟩
      omega
    have hle : ∀ (M : List A), (∀ x ∈ M, f x ≤ r - 1) → sumNat (M.map f) ≤ M.length * (r - 1) := by
      intro M hM
      induction M with
      | nil => simp [sumNat]
      | cons a rest ih =>
        have ha := hM a (List.mem_cons_self ..)
        have hr' := ih (fun x hx => hM x (List.mem_cons_of_mem _ hx))
        simp [sumNat, Nat.succ_mul]; omega
    have hbd := hle L hall
    rw [hlen] at hbd; omega
  · apply Classical.byContradiction
    intro hno
    have hall : ∀ x ∈ L, r ≤ f x := fun x hx => by
      have : ¬(f x ≤ r - 1) := fun h => hno ⟨x, hx, h⟩
      omega
    have hge : ∀ (M : List A), (∀ x ∈ M, r ≤ f x) → M.length * r ≤ sumNat (M.map f) := by
      intro M hM
      induction M with
      | nil => simp [sumNat]
      | cons a rest ih =>
        have ha := hM a (List.mem_cons_self ..)
        have hr' := ih (fun x hx => hM x (List.mem_cons_of_mem _ hx))
        simp [sumNat, Nat.succ_mul]; omega
    have hbd := hge L hall
    rw [hlen] at hbd
    have hmul : n * r = n * (r - 1) + n := by
      have h1 : r = (r - 1) + 1 := by omega
      conv => lhs; rw [h1]
      rw [Nat.mul_add, Nat.mul_one]
    omega

theorem filter_union_bound {A B : Type} (Bs : List B) (Ps : List A) (pred : B → A → Bool)
    (hcov : ∀ P ∈ Ps, ∃ b ∈ Bs, pred b P = true) :
    Ps.length ≤ sumNat (Bs.map (fun b => (Ps.filter (pred b)).length)) := by
  induction Ps with
  | nil => simp
  | cons P rest ih =>
    obtain ⟨b0, hb0, hp0⟩ := hcov P (List.mem_cons_self ..)
    have hih := ih (fun Q hQ => hcov Q (List.mem_cons_of_mem _ hQ))
    have hmono : ∀ (L : List B),
        sumNat (L.map (fun b => (rest.filter (pred b)).length)) ≤
        sumNat (L.map (fun b => ((P :: rest).filter (pred b)).length)) := by
      intro L
      induction L with
      | nil => exact Nat.le_refl 0
      | cons x xs ihx =>
        rw [List.map_cons, List.map_cons, sumNat, sumNat, List.filter_cons]
        cases pred x P <;> simp <;> omega
    have hstep : sumNat (Bs.map (fun b => (rest.filter (pred b)).length)) + 1 ≤
        sumNat (Bs.map (fun b => ((P :: rest).filter (pred b)).length)) := by
      clear hcov ih hih
      induction Bs with
      | nil => cases hb0
      | cons x xs ihx =>
        rw [List.map_cons, List.map_cons, sumNat, sumNat, List.filter_cons]
        cases hb0 with
        | head =>
          simp only [hp0, ↓reduceIte, List.length_cons]
          have := hmono xs; omega
        | tail _ hb0' =>
          have h1 := ihx hb0'
          cases pred x P <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    simp only [List.length_cons]; omega

/-- Key F3 Leaf Capacity Lemma: a SINGLE leaf `out` of length `n` satisfies at most
    `n * binom (m - r) (s - r)` binary subsets `P` of size `s = n * (r - 1) + 1`. -/
private theorem f3_leaf_capacity {n m k r : Nat} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (_hsm : n * (r - 1) + 1 ≤ m)
    (out : List (List (Fin m))) :
    let s := n * (r - 1) + 1
    let validPs := (subsetsOfSize (allFin m) s).filter (fun P =>
      @decide (CertifiedKWitnessNat (binVal P) n k out) (Classical.propDecidable _))
    validPs.length ≤ n * binom (m - r) (s - r) := by
  intro s validPs
  by_cases hout_ok : out.length = n ∧ (∀ g : Fin m, sumNat (out.map (countIn g)) = 1) ∧ (∀ B ∈ out, B.Nodup)
  · rcases hout_ok with ⟨hout_len, hout_part, hout_nd⟩
    let predB : List (Fin m) → List (Fin m) → Bool := fun B P =>
      decide (r ≤ B.length ∧ ∀ g ∈ B.drop (B.length - r), g ∈ P)
    have hcover : ∀ P ∈ validPs, ∃ B ∈ out, predB B P = true := by
      intro P hP
      obtain ⟨hPm, hdec⟩ := List.mem_filter.mp hP
      have hcert : CertifiedKWitnessNat (binVal P) n k out :=
        @of_decide_eq_true _ (Classical.propDecidable _) hdec
      have hPprops := subsetsOfSize_mem_props (nodup_allFin m) hPm
      have hsum := sum_filter_partition_eq out P hout_part hPprops.2.1
      rw [hPprops.1] at hsum
      obtain ⟨⟨Bh, hBh, hge⟩, ⟨Bl, hBl, hle⟩⟩ :=
        exists_ge_and_le_of_sum out (fun B => listNatVal (binVal P) B) n r hn hr1 hout_len hsum
      have hlen_ge : r ≤ Bh.length := by
        rw [listNatVal_binVal_eq_filter_len] at hge
        have hfl : (Bh.filter (fun g => decide (g ∈ P))).length ≤ Bh.length := List.length_filter_le ..
        omega
      refine ⟨Bh, hBh, decide_eq_true ⟨hlen_ge, ?_⟩⟩
      intro g hg
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      have hlenW : (Bh.drop (Bh.length - r)).length = Bh.length - (Bh.length - r) := List.length_drop ..
      have hidx_lt : Bh.length - r + j < Bh.length := by omega
      have hget : (Bh.drop (Bh.length - r))[j]'hj = Bh[Bh.length - r + j]'hidx_lt := List.getElem_drop ..
      rw [hget]
      have hw := hcert.2.2.2 Bh hBh Bl hBl (Bh.length - r + j) hidx_lt (by omega)
      by_cases hmem : Bh[Bh.length - r + j]'hidx_lt ∈ P
      · exact hmem
      · exfalso
        have hv0 : binVal P (Bh[Bh.length - r + j]'hidx_lt) = 0 := by unfold binVal; simp [hmem]
        rw [hv0, Nat.sub_zero] at hw
        omega
    have hbundle_cap : ∀ B ∈ out, (validPs.filter (predB B)).length ≤ binom (m - r) (s - r) := by
      intro B hB
      by_cases hlenB : r ≤ B.length
      · let W := B.drop (B.length - r)
        have hWnd : W.Nodup := by
          have hBnd := hout_nd B hB
          have hsp : B.take (B.length - r) ++ W = B := List.take_append_drop (B.length - r) B
          rw [← hsp, List.nodup_append] at hBnd; exact hBnd.2.1
        have hWlen : W.length = r := by dsimp only [W]; rw [List.length_drop]; omega
        let Rest := (allFin m).filter (fun x => !decide (x ∈ W))
        have hRest_len : Rest.length = m - r := by
          have hpart_all : ((allFin m).filter (fun x => decide (x ∈ W))).length + Rest.length = (allFin m).length := by
            dsimp only [Rest]
            have hAux : ∀ (L : List (Fin m)), (L.filter (fun x => decide (x ∈ W))).length +
                (L.filter (fun x => !decide (x ∈ W))).length = L.length := by
              intro L; induction L with | nil => rfl | cons z zs ihz =>
                simp only [List.filter_cons, List.length_cons]
                by_cases hz : z ∈ W <;> simp [hz] <;> omega
            exact hAux (allFin m)
          have hW_in_all : ((allFin m).filter (fun x => decide (x ∈ W))).length = W.length := by
            have hle1 : ((allFin m).filter (fun x => decide (x ∈ W))).length ≤ W.length :=
              nodup_length_le_of_inj_map _ W id (nodup_filter _ (nodup_allFin m))
                (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (fun _ _ _ _ h => h)
            have hle2 : W.length ≤ ((allFin m).filter (fun x => decide (x ∈ W))).length :=
              nodup_length_le_of_inj_map W _ id hWnd
                (fun x hx => List.mem_filter.mpr ⟨mem_allFin m x, decide_eq_true hx⟩) (fun _ _ _ _ h => h)
            omega
          rw [allFin_length, hW_in_all, hWlen] at hpart_all; omega
        let subPs := validPs.filter (predB B)
        have hnd_sub : subPs.Nodup :=
          nodup_filter _ (nodup_filter _ (subsetsOfSize_nodup (nodup_allFin m) s))
        have hmap_mem : ∀ P ∈ subPs, P.filter (fun x => !decide (x ∈ W)) ∈ subsetsOfSize Rest (s - r) := by
          intro P hP
          obtain ⟨hPv, hdec⟩ := List.mem_filter.mp hP
          have hPm := (List.mem_filter.mp hPv).1
          have hWsub : ∀ g ∈ W, g ∈ P := (of_decide_eq_true hdec).2
          have hPprops := subsetsOfSize_mem_props (nodup_allFin m) hPm
          have hfilt_len : (P.filter (fun x => !decide (x ∈ W))).length = s - r := by
            have hsp : (P.filter (fun x => decide (x ∈ W))).length +
                (P.filter (fun x => !decide (x ∈ W))).length = P.length := by
              have hAux : ∀ (L : List (Fin m)), (L.filter (fun x => decide (x ∈ W))).length +
                  (L.filter (fun x => !decide (x ∈ W))).length = L.length := by
                intro L; induction L with | nil => rfl | cons z zs ihz =>
                  simp only [List.filter_cons, List.length_cons]
                  by_cases hz : z ∈ W <;> simp [hz] <;> omega
              exact hAux P
            have hPW : (P.filter (fun x => decide (x ∈ W))).length = W.length := by
              have h1 := nodup_length_le_of_inj_map (P.filter (fun x => decide (x ∈ W))) W id
                (nodup_filter _ hPprops.2.1)
                (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2) (fun _ _ _ _ h => h)
              have h2 := nodup_length_le_of_inj_map W (P.filter (fun x => decide (x ∈ W))) id hWnd
                (fun x hx => List.mem_filter.mpr ⟨hWsub x hx, decide_eq_true hx⟩) (fun _ _ _ _ h => h)
              omega
            rw [hPW, hWlen, hPprops.1] at hsp; omega
          have hmem_raw := subsetsOfSize_filter_mem (W := W) (nodup_allFin m) hPm
          rwa [hfilt_len] at hmem_raw
        have hmap_inj : ∀ P ∈ subPs, ∀ Q ∈ subPs,
            P.filter (fun x => !decide (x ∈ W)) = Q.filter (fun x => !decide (x ∈ W)) → P = Q := by
          intro P hP Q hQ heq
          have hPm := (List.mem_filter.mp (List.mem_filter.mp hP).1).1
          have hQm := (List.mem_filter.mp (List.mem_filter.mp hQ).1).1
          have hWP : ∀ g ∈ W, g ∈ P := (of_decide_eq_true (List.mem_filter.mp hP).2).2
          have hWQ : ∀ g ∈ W, g ∈ Q := (of_decide_eq_true (List.mem_filter.mp hQ).2).2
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
        have hle := nodup_length_le_of_inj_map subPs (subsetsOfSize Rest (s - r))
          (fun P => P.filter (fun x => !decide (x ∈ W))) hnd_sub hmap_mem hmap_inj
        rwa [subsetsOfSize_length, hRest_len] at hle
      · have hemp : validPs.filter (predB B) = [] := by
          apply List.eq_nil_of_length_eq_zero
          cases h : validPs.filter (predB B) with
          | nil => rfl
          | cons P _ =>
            have hmem : P ∈ validPs.filter (predB B) := by rw [h]; exact List.mem_cons_self ..
            exact False.elim (hlenB (of_decide_eq_true (List.mem_filter.mp hmem).2).1)
        rw [hemp]; exact Nat.zero_le _
    have hsum_le : ∀ (Bs : List (List (Fin m))),
        (∀ B ∈ Bs, (validPs.filter (predB B)).length ≤ binom (m - r) (s - r)) →
        sumNat (Bs.map (fun B => (validPs.filter (predB B)).length)) ≤ Bs.length * binom (m - r) (s - r) := by
      intro Bs hBs
      induction Bs with
      | nil => simp [sumNat]
      | cons b bs ih =>
        have h1 := hBs b (List.mem_cons_self ..)
        have h2 := ih (fun B hB => hBs B (List.mem_cons_of_mem _ hB))
        simp [sumNat, Nat.succ_mul]; omega
    have htot := Nat.le_trans (filter_union_bound out validPs predB hcover) (hsum_le out hbundle_cap)
    rwa [hout_len] at htot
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

/-- **Theorem F3 (Exact Witness-Locating Lower Bound for Certified `k`-Witness EF1)**:
    For ALL `n ≥ 2`, `k ≥ 1`, `1 ≤ r ≤ k` with `s = n * (r - 1) + 1 ≤ m`, ANY deterministic
    comparison decision tree `T` computing certified `k`-witness EF1 (`arXiv:2608.16109` §7)
    on binary `{0, 1}` valuations satisfies:
      `binom m r ≤ n * binom (n * (r - 1) + 1) r * 2 ^ (orderedTreeDepth T)`. -/
theorem f3_certified_kwitness_lower_bound (n m k r : Nat)
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrk : r ≤ k) (hsm : n * (r - 1) + 1 ≤ m)
    (T : OrderedAllocTree n m)
    (hT : ∀ P : List (Fin m), P ∈ subsetsOfSize (allFin m) (n * (r - 1) + 1) →
      CertifiedKWitnessNat (binVal P) n k (evalOrderedTree (binVal P) T)) :
    binom m r ≤ n * binom (n * (r - 1) + 1) r * 2 ^ (orderedTreeDepth T) := by
  let s := n * (r - 1) + 1
  have hrs : r ≤ s := by dsimp only [s]; have : 2 * (r - 1) ≤ n * (r - 1) := Nat.mul_le_mul_right (r - 1) hn; omega
  let allPs := subsetsOfSize (allFin m) s
  let predL : List (List (Fin m)) → List (Fin m) → Bool := fun out P =>
    @decide (CertifiedKWitnessNat (binVal P) n k out) (Classical.propDecidable _)
  have hcover_leaves : ∀ P ∈ allPs, ∃ out ∈ orderedTreeLeaves T, predL out P = true := fun P hP =>
    ⟨evalOrderedTree (binVal P) T, evalOrderedTree_mem_leaves (binVal P) T,
     @decide_eq_true _ (Classical.propDecidable _) (hT P hP)⟩
  have hsum_le : ∀ (Ls : List (List (List (Fin m)))),
      sumNat (Ls.map (fun out => (allPs.filter (predL out)).length)) ≤
        Ls.length * (n * binom (m - r) (s - r)) := by
    intro Ls
    induction Ls with
    | nil => simp [sumNat]
    | cons l ls ih =>
      have hl : (allPs.filter (predL l)).length ≤ n * binom (m - r) (s - r) := f3_leaf_capacity hn hr1 hrk hsm l
      simp only [List.map_cons, sumNat, List.length_cons, Nat.succ_mul]
      omega
  have hmain : binom m s ≤ (orderedTreeLeaves T).length * (n * binom (m - r) (s - r)) := by
    have h1 := Nat.le_trans (filter_union_bound (orderedTreeLeaves T) allPs predL hcover_leaves)
      (hsum_le (orderedTreeLeaves T))
    dsimp only [allPs] at h1
    rwa [subsetsOfSize_length, allFin_length] at h1
  have hpow := Nat.le_trans hmain (Nat.mul_le_mul_right _ (orderedTreeLeaves_length_le_pow T))
  have hmul : binom m s * binom s r ≤ (2 ^ (orderedTreeDepth T) * (n * binom (m - r) (s - r))) * binom s r :=
    Nat.mul_le_mul_right (binom s r) hpow
  rw [binom_absorption hrs hsm] at hmul
  have hrearr : (2 ^ (orderedTreeDepth T) * (n * binom (m - r) (s - r))) * binom s r =
      (n * binom s r * 2 ^ (orderedTreeDepth T)) * binom (m - r) (s - r) := by
    calc (2 ^ orderedTreeDepth T * (n * binom (m - r) (s - r))) * binom s r
      _ = (n * 2 ^ orderedTreeDepth T) * (binom (m - r) (s - r) * binom s r) := by
            rw [Nat.mul_left_comm (2 ^ orderedTreeDepth T) n, Nat.mul_assoc n,
                Nat.mul_assoc (2 ^ orderedTreeDepth T), ← Nat.mul_assoc n]
      _ = (n * 2 ^ orderedTreeDepth T) * (binom s r * binom (m - r) (s - r)) := by
            rw [Nat.mul_comm (binom (m - r) (s - r)) (binom s r)]
      _ = (n * 2 ^ orderedTreeDepth T * binom s r) * binom (m - r) (s - r) := (Nat.mul_assoc ..).symm
      _ = (n * binom s r * 2 ^ orderedTreeDepth T) * binom (m - r) (s - r) := by
            rw [Nat.mul_right_comm n (2 ^ orderedTreeDepth T) (binom s r)]
  rw [hrearr] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (binom_pos (by omega))

/-- **Theorem F3 Power Corollary (Direct `Ω(r log(m / (nr)))` Bound)**:
    `m ^ r ≤ n * (n * (r - 1) + 1) ^ r * 2 ^ (orderedTreeDepth T)`. -/
theorem f3_power_corollary (n m k r : Nat)
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrk : r ≤ k) (hsm : n * (r - 1) + 1 ≤ m)
    (T : OrderedAllocTree n m)
    (hT : ∀ P : List (Fin m), P ∈ subsetsOfSize (allFin m) (n * (r - 1) + 1) →
      CertifiedKWitnessNat (binVal P) n k (evalOrderedTree (binVal P) T)) :
    m ^ r ≤ n * (n * (r - 1) + 1) ^ r * 2 ^ (orderedTreeDepth T) := by
  let s := n * (r - 1) + 1
  have hrs : r ≤ s := by dsimp only [s]; have : 2 * (r - 1) ≤ n * (r - 1) := Nat.mul_le_mul_right (r - 1) hn; omega
  have hf3 := f3_certified_kwitness_lower_bound n m k r hn hr1 hrk hsm T hT
  have h1 := pow_mul_binom_le hrs hsm
  have h2 := Nat.mul_le_mul_left (s ^ r) hf3
  have h3 := Nat.le_trans h1 h2
  have hrearr : s ^ r * (n * binom s r * 2 ^ (orderedTreeDepth T)) =
      (n * s ^ r * 2 ^ (orderedTreeDepth T)) * binom s r := by
    calc s ^ r * (n * binom s r * 2 ^ orderedTreeDepth T)
      _ = (s ^ r * (n * binom s r)) * 2 ^ orderedTreeDepth T := (Nat.mul_assoc ..).symm
      _ = (n * s ^ r * binom s r) * 2 ^ orderedTreeDepth T := by
            rw [Nat.mul_left_comm (s ^ r) n (binom s r), ← Nat.mul_assoc n (s ^ r)]
      _ = (n * s ^ r * 2 ^ orderedTreeDepth T) * binom s r :=
            Nat.mul_right_comm (n * s ^ r) (binom s r) (2 ^ orderedTreeDepth T)
  rw [hrearr] at h3
  exact Nat.le_of_mul_le_mul_right h3 (binom_pos hrs)

/-! ## Section 4: Theorem F4 — Existential (Uncertified) Growing-`k` Lower Bound -/

/-- **Key F4 Bridge Lemma (Existential-to-Certified Reduction)**:
    For `n ≥ 2`, `1 ≤ r < k`, and any binary valuation `binVal P` with `|P| = n * (r - 1) + 1`,
    every existential (uncertified) `k`-witness EF1 allocation automatically satisfies certified
    positional `k`-witness EF1 under ANY within-bundle ordering.
    The strict inequality `r < k` is tight (fails locally at `r = k`). -/
theorem binary_existential_to_certified {n m k r : Nat}
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hrk : r < k)
    {P : List (Fin m)} (hp : P ∈ subsetsOfSize (allFin m) (n * (r - 1) + 1))
    {out : List (List (Fin m))} (hok : ExistentialKWitnessNat (binVal P) n k out) :
    CertifiedKWitnessNat (binVal P) n k out := by
  obtain ⟨hl, hpart, hnd, hw⟩ := hok
  obtain ⟨hsize, hpn, _⟩ := subsetsOfSize_mem_props (nodup_allFin m) hp
  have hsum := sum_filter_partition_eq out P hpart hpn
  rw [hsize] at hsum
  obtain ⟨_, L, hL, light⟩ :=
    exists_ge_and_le_of_sum out (fun B => listNatVal (binVal P) B) n r hn hr hl hsum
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
  have mem : B[j] ∈ W := by
    apply Classical.byContradiction; intro hnmem
    have hd : (B[j] :: W).Nodup := List.nodup_cons.mpr ⟨hnmem, wnd⟩
    have hlt := nodup_length_le_of_inj_map (B[j] :: W) B id hd (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.getElem_mem hj
      · exact sub x hx) (fun _ _ _ _ he => he)
    rw [List.length_cons] at hlt
    have hwlen : 0 < W.length := by omega
    have hx := List.getElem_mem (l := W) hwlen
    have low := witness W[0] hx L hL
    have one : binVal P W[0] = 1 := by simp [binVal, pos _ hx]
    rw [one] at low
    omega
  exact witness _ mem C hC

/-- **Theorem F4 (Binomial Form for Existential / Uncertified `k`-Witness EF1)**:
    For all `n ≥ 2`, `1 ≤ r < k`, and `s = n * (r - 1) + 1 ≤ m`, any comparison decision tree `T`
    computing existential (uncertified) `k`-witness EF1 on binary `{0, 1}` valuations satisfies
      `binom m r ≤ n * binom (n * (r - 1) + 1) r * 2 ^ (orderedTreeDepth T)`. -/
theorem f4_existential_binomial_bound (n m k r : Nat)
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hrk : r < k) (hs : n * (r - 1) + 1 ≤ m)
    (T : OrderedAllocTree n m)
    (hT : ∀ P ∈ subsetsOfSize (allFin m) (n * (r - 1) + 1),
      ExistentialKWitnessNat (binVal P) n k (evalOrderedTree (binVal P) T)) :
    binom m r ≤ n * binom (n * (r - 1) + 1) r * 2 ^ (orderedTreeDepth T) :=
  f3_certified_kwitness_lower_bound n m k r hn hr (Nat.le_of_lt hrk) hs T
    (fun P hp => binary_existential_to_certified hn hr hrk hp (hT P hp))

/-- **Theorem F4 (Power Form for Existential / Uncertified `k`-Witness EF1)**:
    For all `n ≥ 2`, `1 ≤ r < k`, and `s = n * (r - 1) + 1 ≤ m`,
      `m ^ r ≤ n * (n * (r - 1) + 1) ^ r * 2 ^ (orderedTreeDepth T)`. -/
theorem f4_existential_power (n m k r : Nat)
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hrk : r < k) (hs : n * (r - 1) + 1 ≤ m)
    (T : OrderedAllocTree n m)
    (hT : ∀ P ∈ subsetsOfSize (allFin m) (n * (r - 1) + 1),
      ExistentialKWitnessNat (binVal P) n k (evalOrderedTree (binVal P) T)) :
    m ^ r ≤ n * (n * (r - 1) + 1) ^ r * 2 ^ (orderedTreeDepth T) :=
  f3_power_corollary n m k r hn hr (Nat.le_of_lt hrk) hs T
    (fun P hp => binary_existential_to_certified hn hr hrk hp (hT P hp))

#print axioms f1_binary_depth_bound
#print axioms f3_certified_kwitness_lower_bound
#print axioms f3_power_corollary
#print axioms binary_existential_to_certified
#print axioms f4_existential_binomial_bound
#print axioms f4_existential_power

end EFXQuery
