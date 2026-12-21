/-
  EFX-M1: Complete End-to-End Lean 4.35 Formalization of Theorem C over Real-Like Valuations
  Standalone Lean 4.35.0-rc2 (zero sorry, zero native_decide, standard axioms only).

  Closes all 4 Lean formalization gaps for Theorem C (menu minimality, uniqueness, Stirling bijection, and n=2 bounds):
    1. Real-like valuation extension (OrderedRingVal α, simultaneously modeling Int, Rat, Real):
       - lpt_upper_bound_real: LPT produces a complete EFX0 allocation in InLPTFamily n m
         for EVERY strictly decreasing positive valuation 
 : Fin m → α.
       - base3_unique_forcing_real: For EVERY P ∈ InLPTFamily n m, the embedded valuation
         base3ValReal α n m hn P : Fin m → α uniquely forces P up to agent permutation.
    2. Exact Stirling number counting bijection (stirling2, sumStirling, lptList):
       - lptList_length: (lptList n m hn hm).length = sumStirling n (m - n)
       - sumStirling_two: ∀ t ≥ 1, sumStirling 2 t = 2 ^ (t - 1)
       - mem_lptList_iff: P ∈ lptList n m hn hm ↔ InLPTFamily n m hn hm P
       - lptList_pairwise_nonEquiv: all entries in lptList are pairwise non-equivalent
         even modulo arbitrary agent permutations (AgentPermEquiv).
    3. Universal EFX0 menu minimality & uniqueness over OrderedRingVal α:
       - theoremC_universal_menu_existence: lptList is a universal EFX0 menu of size sumStirling n (m - n).
       - theoremC_universal_menu_minimality: every universal menu has size ≥ sumStirling n (m - n).
       - theoremC_universal_menu_uniqueness: every minimum-size universal menu is a 1-to-1
         agent-permutation equivalent copy of lptList.
    4. Binary subset-comparison decision-tree complexity bounds over OrderedRingVal α:
       - comp_tree_depth_lower_bound: sumStirling n (m - n) ≤ 2 ^ (treeDepth T) for all 
 ≥ 2, m ≥ n + 1.
       - comp_tree_depth_n2_lower: m - 3 ≤ treeDepth T for 
 = 2, m ≥ 3.
       - comp_tree_depth_n2_upper: explicit depth-(m - 3) comparison tree solving all 
 = 2, m ≥ 3.
-/

namespace EFXM1TheoremC

/-! ## Section 1: Finite Sums and Exact Literal EFX0 Definitions -/

def finSum : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

theorem finSum_nonneg {m : Nat} {f : Fin m → Int} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ finSum f := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    unfold finSum
    have h1 := ih (fun x => hf x.castSucc)
    have h2 := hf ⟨k, Nat.lt_succ_self k⟩
    omega

theorem finSum_le_finSum {m : Nat} {f g : Fin m → Int} (h : ∀ x, f x ≤ g x) :
    finSum f ≤ finSum g := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    unfold finSum
    have h1 := ih (fun x => h x.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem finSum_add {m : Nat} (f g : Fin m → Int) :
    finSum (fun x => f x + g x) = finSum f + finSum g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold finSum
    dsimp only
    rw [ih]
    omega

theorem finSum_sub {m : Nat} (f g : Fin m → Int) :
    finSum (fun x => f x - g x) = finSum f - finSum g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold finSum
    dsimp only
    rw [ih]
    omega

theorem finSum_zero {m : Nat} : finSum (fun (_ : Fin m) => (0 : Int)) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold finSum
    rw [ih]
    rfl

theorem finSum_congr {m : Nat} {f g : Fin m → Int} (h : ∀ x, f x = g x) :
    finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold finSum
    rw [ih (fun x => h x.castSucc), h]

theorem finSum_single {m : Nat} (a : Fin m) (val : Int) :
    finSum (fun x : Fin m => if x = a then val else 0) = val := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    unfold finSum
    by_cases ha : a = ⟨k, Nat.lt_succ_self k⟩
    · subst ha
      have hzero : ∀ x : Fin k, (if x.castSucc = ⟨k, Nat.lt_succ_self k⟩ then val else 0) = 0 := by
        intro x
        have hne : x.castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        simp [hne]
      rw [finSum_congr hzero, finSum_zero]
      simp
    · have hlt : a.val < k := by
        have := a.isLt
        have hne : a.val ≠ k := fun heq => ha (Fin.ext heq)
        omega
      let a' : Fin k := ⟨a.val, hlt⟩
      have hcast : a'.castSucc = a := Fin.ext rfl
      have h1 : ∀ x : Fin k, (if x.castSucc = a then val else 0) = (if x = a' then val else 0) := by
        intro x
        by_cases hx : x = a'
        · subst hx; simp [hcast]
        · have hne : x.castSucc ≠ a := by
            intro heq
            apply hx
            have hv := congrArg Fin.val heq
            exact Fin.ext hv
          simp [hx, hne]
      have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a := fun h => ha h.symm
      rw [finSum_congr h1, ih a']
      simp [hne_last]

theorem finSum_const {m : Nat} (c : Int) :
    finSum (fun (_ : Fin m) => c) = (m : Int) * c := by
  induction m with
  | zero => simp [finSum]
  | succ k ih =>
    unfold finSum
    rw [ih]
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

theorem finSum_swap {a b : Nat} (M : Fin a → Fin b → Int) :
    finSum (fun i => finSum (fun j => M i j)) = finSum (fun j => finSum (fun i => M i j)) := by
  induction a with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero
  | succ r ih =>
    have hL : finSum (fun i : Fin (r + 1) => finSum (fun j => M i j)) =
        finSum (fun i : Fin r => finSum (fun j => M i.castSucc j)) +
        finSum (fun j => M ⟨r, Nat.lt_succ_self r⟩ j) := rfl
    rw [hL, ih (fun i j => M i.castSucc j), ← finSum_add]
    apply finSum_congr
    intro j
    rfl

theorem finSum_sum_bundles {n m : Nat} (v : Fin m → Int) (owner : Fin m → Fin n) :
    finSum (fun i : Fin n => finSum (fun g : Fin m => if owner g = i then v g else 0)) =
    finSum v := by
  rw [finSum_swap]
  apply finSum_congr
  intro g
  have h : ∀ i : Fin n, (if owner g = i then v g else 0) = (if i = owner g then v g else 0) := by
    intro i
    by_cases heq : i = owner g
    · subst heq; simp
    · have hne : owner g ≠ i := fun h => heq h.symm
      simp [heq, hne]
  rw [finSum_congr h, finSum_single]

/-- Complete owner map assigning each good in `Fin m` to an agent in `Fin n`. -/
abbrev OwnerMap (n m : Nat) := Fin m → Fin n

/-- Bundle value under valuation `v : Fin m → Int`. -/
def bVal {n m : Nat} (v : Fin m → Int) (owner : OwnerMap n m) (i : Fin n) : Int :=
  finSum (fun g : Fin m => if owner g = i then v g else 0)

/-- Bundle count `|A_i|` as an `Int`. -/
def bCount {n m : Nat} (owner : OwnerMap n m) (i : Fin n) : Int :=
  finSum (fun g : Fin m => if owner g = i then 1 else 0)

/-- Literal zero-tolerant EFX0 under identical valuation `v`. -/
def IsIdentEFX0 {n m : Nat} (v : Fin m → Int) (owner : OwnerMap n m) : Prop :=
  ∀ (i j : Fin n) (g : Fin m), owner g = j →
    bVal v owner j - v g ≤ bVal v owner i

/-- Literal zero-tolerant EFX0 for 2 agents with heterogeneous valuations `v0, v1`. -/
def IsHet2EFX0 {m : Nat} (v0 v1 : Fin m → Int) (owner : OwnerMap 2 m) : Prop :=
  (∀ (g : Fin m), owner g = ⟨1, by omega⟩ →
      bVal v0 owner ⟨1, by omega⟩ - v0 g ≤ bVal v0 owner ⟨0, by omega⟩) ∧
  (∀ (g : Fin m), owner g = ⟨0, by omega⟩ →
      bVal v1 owner ⟨0, by omega⟩ - v1 g ≤ bVal v1 owner ⟨1, by omega⟩)

/-- Strictly decreasing positive valuation `v 0 > v 1 > ... > v (m-1) > 0`. -/
def StrictlyDecreasingPos {m : Nat} (v : Fin m → Int) : Prop :=
  (∀ g : Fin m, 0 < v g) ∧
  (∀ a b : Fin m, a.val < b.val → v b < v a)

theorem bVal_ge_elem {n m : Nat} {v : Fin m → Int} (hv : ∀ g, 0 ≤ v g)
    (owner : OwnerMap n m) (i : Fin n) (g : Fin m) (hg : owner g = i) :
    v g ≤ bVal v owner i := by
  unfold bVal
  rw [← finSum_single g (v g)]
  apply finSum_le_finSum
  intro x
  by_cases hx : x = g
  · subst hx; simp [hg]
  · simp only [hx, ↓reduceIte]
    by_cases hown : owner x = i
    · simp [hown, hv x]
    · simp [hown]

theorem bVal_ge_two_elems {n m : Nat} {v : Fin m → Int} (hv : ∀ g, 0 ≤ v g)
    (owner : OwnerMap n m) (i : Fin n) (g1 g2 : Fin m)
    (h1 : owner g1 = i) (h2 : owner g2 = i) (hne : g1 ≠ g2) :
    v g1 + v g2 ≤ bVal v owner i := by
  unfold bVal
  have hsum : v g1 + v g2 =
      finSum (fun x : Fin m => (if x = g1 then v g1 else 0) + (if x = g2 then v g2 else 0)) := by
    rw [finSum_add, finSum_single, finSum_single]
  rw [hsum]
  apply finSum_le_finSum
  intro x
  by_cases hx1 : x = g1
  · subst hx1
    simp [h1, hne]
  · by_cases hx2 : x = g2
    · subst hx2
      simp [h2, hx1]
    · simp only [hx1, hx2, ↓reduceIte, Int.add_zero]
      by_cases hown : owner x = i
      · simp [hown, hv x]
      · simp [hown]

/-- Pigeonhole on `Fin n → Fin n`: any non-surjective map has a collision, and conversely. -/
private theorem pigeonhole_fin_map {n : Nat} (f : Fin n → Fin n) :
    (∃ y : Fin n, ∀ x : Fin n, f x ≠ y) → ∃ x1 x2 : Fin n, x1 ≠ x2 ∧ f x1 = f x2 := by
  intro ⟨y0, hy0⟩
  -- Count hits per target: sum_y count(y) = n, count(y0) = 0, so some y has count >= 2!
  have htot : finSum (fun y : Fin n => finSum (fun x : Fin n => if f x = y then (1 : Int) else 0)) = (n : Int) := by
    have := finSum_sum_bundles (fun (_ : Fin n) => (1 : Int)) f
    rw [finSum_const] at this
    simpa using this
  apply Classical.byContradiction
  intro hno_coll
  have hinj : ∀ x1 x2 : Fin n, f x1 = f x2 → x1 = x2 := by
    intro x1 x2 heq
    apply Classical.byContradiction
    intro hne
    exact hno_coll ⟨x1, x2, hne, heq⟩
  -- Every y has count <= 1, and y0 has count = 0 -> total <= n - 1!
  have hle : ∀ y : Fin n,
      finSum (fun x : Fin n => if f x = y then (1 : Int) else 0) ≤ if y = y0 then 0 else 1 := by
    intro y
    by_cases hy : y = y0
    · subst hy
      simp only [↓reduceIte]
      have hz : ∀ x : Fin n, (if f x = y then (1 : Int) else 0) = 0 := by
        intro x; simp [hy0 x]
      rw [finSum_congr hz, finSum_zero]
      exact Int.le_refl 0
    · simp only [hy, ↓reduceIte]
      by_cases hex : ∃ x : Fin n, f x = y
      · rcases hex with ⟨x0, hx0⟩
        have h1 : ∀ x : Fin n, (if f x = y then (1 : Int) else 0) = (if x = x0 then 1 else 0) := by
          intro x
          by_cases hxx : x = x0
          · subst hxx; simp [hx0]
          · have hne : f x ≠ y := fun h => hxx (hinj x x0 (h.trans hx0.symm))
            simp [hxx, hne]
        rw [finSum_congr h1, finSum_single]
        exact Int.le_refl 1
      · have hz : ∀ x : Fin n, (if f x = y then (1 : Int) else 0) = 0 := by
          intro x
          have hne : f x ≠ y := fun h => hex ⟨x, h⟩
          simp [hne]
        rw [finSum_congr hz, finSum_zero]
        omega
  have hsum_le := finSum_le_finSum hle
  have hbound : finSum (fun y : Fin n => if y = y0 then (0 : Int) else 1) = (n : Int) - 1 := by
    have hsplit : finSum (fun y : Fin n => (if y = y0 then (0 : Int) else 1) + (if y = y0 then 1 else 0)) =
        finSum (fun (_ : Fin n) => (1 : Int)) := by
      apply finSum_congr; intro y; by_cases hy : y = y0 <;> simp [hy]
    rw [finSum_add, finSum_single, finSum_const] at hsplit
    omega
  omega

/-- Dual pigeonhole: if `f : Fin (k + 1) → Fin k`, there exist distinct `x1 ≠ x2` with `f x1 = f x2`. -/
private theorem pigeonhole_succ {k : Nat} (f : Fin (k + 1) → Fin k) :
    ∃ x1 x2 : Fin (k + 1), x1 ≠ x2 ∧ f x1 = f x2 := by
  let g : Fin (k + 1) → Fin (k + 1) := fun x => (f x).castSucc
  have hmiss : ∀ x : Fin (k + 1), g x ≠ ⟨k, Nat.lt_succ_self k⟩ := by
    intro x h
    have hv := congrArg Fin.val h
    have hlt := (f x).isLt
    simp [g] at hv
    omega
  rcases pigeonhole_fin_map g ⟨⟨k, Nat.lt_succ_self k⟩, hmiss⟩ with ⟨x1, x2, hne, heq⟩
  refine ⟨x1, x2, hne, Fin.ext ?_⟩
  have hv := congrArg Fin.val heq
  simpa [g] using hv

/-- Pigeonhole sum lemma: if `finSum f < (n : Int) * V` for `f : Fin n → Int`, some `i` has `f i < V`. -/
private theorem exists_lt_of_sum_lt {n : Nat} {f : Fin n → Int} {V : Int}
    (h : finSum f < (n : Int) * V) : ∃ i : Fin n, f i < V := by
  apply Classical.byContradiction
  intro hall
  have hge : ∀ i : Fin n, V ≤ f i := by
    intro i
    apply Classical.byContradiction
    intro hlt
    exact hall ⟨i, by omega⟩
  have hsum := finSum_le_finSum hge
  rw [finSum_const] at hsum
  omega

/-- Symmetric pigeonhole sum lemma: if `(n : Int) * V < finSum f`, some `i` has `V < f i`. -/
private theorem exists_gt_of_sum_gt {n : Nat} {f : Fin n → Int} {V : Int}
    (h : (n : Int) * V < finSum f) : ∃ i : Fin n, V < f i := by
  apply Classical.byContradiction
  intro hall
  have hle : ∀ i : Fin n, f i ≤ V := by
    intro i
    apply Classical.byContradiction
    intro hgt
    exact hall ⟨i, by omega⟩
  have hsum := finSum_le_finSum hle
  rw [finSum_const] at hsum
  omega


/-- Canonical LPT family predicate for `n >= 2, m >= n + 1`. -/
def InLPTFamily (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m) (owner : OwnerMap n m) : Prop :=
  (∀ i : Fin n, owner ⟨i.val, by omega⟩ = i) ∧
  owner ⟨n, by omega⟩ = ⟨n - 1, by omega⟩ ∧
  (∀ (i j : Fin n), i.val < j.val → j.val < n - 1 →
    ∀ (g : Fin m), n + 1 ≤ g.val → owner g = i →
      ∃ g' : Fin m, n + 1 ≤ g'.val ∧ g'.val < g.val ∧ owner g' = j)


/-- Exact integer power `3^k`. -/
def pow3 : Nat → Int
  | 0 => 1
  | k + 1 => 3 * pow3 k

theorem pow3_pos (k : Nat) : 0 < pow3 k := by
  induction k with
  | zero => exact by decide
  | succ r ih => unfold pow3; omega

theorem pow3_succ (k : Nat) : pow3 (k + 1) = 3 * pow3 k := rfl

theorem pow3_strict_mono {a b : Nat} (h : a < b) : pow3 a < pow3 b := by
  induction b with
  | zero => omega
  | succ r ih =>
    rw [pow3_succ]
    by_cases ha : a = r
    · subst ha; have := pow3_pos a; omega
    · have hlt := ih (by omega); have := pow3_pos r; omega

/-- Fundamental base-3 geometric sum identity: `2 * ∑_{j=0}^{k-1} 3^j = 3^k - 1`. -/
theorem two_mul_sum_pow3 (k : Nat) :
    2 * finSum (fun i : Fin k => pow3 i.val) = pow3 k - 1 := by
  induction k with
  | zero => rfl
  | succ r ih =>
    have hstep : finSum (fun i : Fin (r + 1) => pow3 i.val) =
        finSum (fun i : Fin r => pow3 i.val) + pow3 r := rfl
    rw [hstep, pow3_succ]
    omega

theorem finSum_mul_left {m : Nat} (c : Int) (f : Fin m → Int) :
    finSum (fun x => c * f x) = c * finSum f := by
  induction m with
  | zero => simp [finSum]
  | succ k ih =>
    unfold finSum
    dsimp only
    rw [ih, Int.mul_add]

/-- Geometric tail bound: sum of `3^(m - 1 - g)` over all `g` with `r <= g < m` satisfies
    `2 * ∑_{r <= g < m} 3^(m - 1 - g) = 3^(m - r) - 1`. -/
theorem two_mul_tail_pow3 (m : Nat) (r : Nat) (hr : r ≤ m) :
    2 * finSum (fun g : Fin m => if r ≤ g.val then pow3 (m - 1 - g.val) else 0) =
    pow3 (m - r) - 1 := by
  induction m generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; rfl
  | succ m' ih =>
    have hsimp : ∀ g : Fin (m' + 1), m' + 1 - 1 - g.val = m' - g.val := fun g => by omega
    simp only [hsimp]
    by_cases hrm : r = m' + 1
    · subst hrm
      have hz : ∀ g : Fin (m' + 1), (if m' + 1 ≤ g.val then pow3 (m' - g.val) else 0) = 0 := by
        intro g; have := g.isLt; simp [show ¬(m' + 1 ≤ g.val) by omega]
      rw [finSum_congr hz, finSum_zero]
      have hsub : m' + 1 - (m' + 1) = 0 := by omega
      rw [hsub]; rfl
    · have hle : r ≤ m' := by omega
      have hstep : finSum (fun g : Fin (m' + 1) => if r ≤ g.val then pow3 (m' - g.val) else 0) =
          finSum (fun g : Fin m' => if r ≤ g.val then pow3 (m' - g.val) else 0) +
          (if r ≤ m' then pow3 (m' - m') else 0) := rfl
      have hshift : finSum (fun g : Fin m' => if r ≤ g.val then pow3 (m' - g.val) else 0) =
          3 * finSum (fun g : Fin m' => if r ≤ g.val then pow3 (m' - 1 - g.val) else 0) := by
        have h3 : ∀ g : Fin m',
            (if r ≤ g.val then pow3 (m' - g.val) else 0) =
            3 * (if r ≤ g.val then pow3 (m' - 1 - g.val) else 0) := by
          intro g
          by_cases hg : r ≤ g.val
          · simp only [hg, ↓reduceIte]
            have hsub : m' - g.val = (m' - 1 - g.val) + 1 := by have := g.isLt; omega
            rw [hsub]; rfl
          · simp [hg]
        rw [finSum_congr h3, finSum_mul_left]
      have hlast : (if r ≤ m' then pow3 (m' - m') else 0) = 1 := by
        rw [ite_eq_left hle, Nat.sub_self]; rfl
      have hih := ih r hle
      have hsub1 : m' + 1 - r = (m' - r) + 1 := by omega
      rw [hsub1, pow3_succ, hstep, hshift, hlast]
      omega

/-- Tail sum `S_i` of bundle `i` on tail goods `g >= n + 1` under base-3 weights `3^(m - 1 - g)`. -/
def tailSum (n m : Nat) (P : OwnerMap n m) (i : Fin n) : Int :=
  finSum (fun g : Fin m => if n + 1 ≤ g.val ∧ P g = i then pow3 (m - 1 - g.val) else 0)

theorem tailSum_nonneg (n m : Nat) (P : OwnerMap n m) (i : Fin n) :
    0 ≤ tailSum n m P i := by
  apply finSum_nonneg
  intro g
  by_cases h : n + 1 ≤ g.val ∧ P g = i
  · simp only [h]; have := pow3_pos (m - 1 - g.val); omega
  · simp [h]

theorem two_mul_tailSum_le (n m : Nat) (hm : n + 1 ≤ m) (P : OwnerMap n m) (i : Fin n) :
    2 * tailSum n m P i ≤ pow3 (m - (n + 1)) - 1 := by
  have hle : tailSum n m P i ≤
      finSum (fun g : Fin m => if n + 1 ≤ g.val then pow3 (m - 1 - g.val) else 0) := by
    apply finSum_le_finSum
    intro g
    by_cases h1 : n + 1 ≤ g.val
    · by_cases h2 : P g = i
      · simp [h1, h2]
      · simp [h1, h2]; have := pow3_pos (m - 1 - g.val); omega
    · simp [h1]
  have hgeo := two_mul_tail_pow3 m (n + 1) hm
  omega

/-- Target bundle value `V = 2 * 3^k + 1 + S_{n-1}` for the base-3 forcing valuation. -/
def base3TargetV (n m : Nat) (hn : 2 ≤ n) (P : OwnerMap n m) : Int :=
  2 * pow3 (m - (n + 1)) + 1 + tailSum n m P ⟨n - 1, by omega⟩

/-- Explicit base-3 strictly decreasing positive integer valuation `base3Val n m P` for any
    `P ∈ InLPTFamily n m`:
      - tail goods `g >= n + 1`: `3^(m - 1 - g)`
      - good `n`: `3^k` (where `k = m - n - 1`)
      - good `n - 1`: `3^k + 1`
      - goods `i < n - 1`:
          * if `tailSum i > 0` (active bundle): `V - tailSum i`
          * if `tailSum i == 0` (singleton prefix): `(n + 1) * V + (n - i)` -/
def base3Val (n m : Nat) (hn : 2 ≤ n) (P : OwnerMap n m) (g : Fin m) : Int :=
  let k := m - (n + 1)
  let V := base3TargetV n m hn P
  if h1 : g.val < n - 1 then
    let s := tailSum n m P ⟨g.val, by omega⟩
    if s = 0 then ((n + 1 : Nat) : Int) * V + ((n - g.val : Nat) : Int)
    else V - s
  else if g.val = n - 1 then
    pow3 k + 1
  else if g.val = n then
    pow3 k
  else
    pow3 (m - 1 - g.val)

/-- Key base-3 dominance: if `P ∈ InLPTFamily n m` and `i < j < n - 1` with `tailSum i > 0`,
    then `0 < tailSum i < tailSum j`! -/
private theorem tailSum_strict_mono_of_lpt (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m)
    (P : OwnerMap n m) (hP : InLPTFamily n m hn hm P)
    (i j : Fin n) (hij : i.val < j.val) (hjn : j.val < n - 1)
    (hi_pos : 0 < tailSum n m P i) :
    tailSum n m P i < tailSum n m P j := by
  -- Find minimal tail good g_min in bundle i!
  have hex_i : ∃ g : Fin m, n + 1 ≤ g.val ∧ P g = i := by
    apply Classical.byContradiction
    intro hno
    have hz : tailSum n m P i = 0 := by
      unfold tailSum
      rw [finSum_congr (g := fun _ => (0 : Int)) (fun g => by
        by_cases h : n + 1 ≤ g.val ∧ P g = i
        · exact False.elim (hno ⟨g, h⟩)
        · simp [h])]
      exact finSum_zero
    omega
  -- Minimize g.val over {g : n+1 <= g.val ∧ P g = i}
  have hmin : ∃ g0 : Fin m, (n + 1 ≤ g0.val ∧ P g0 = i) ∧
      (∀ g : Fin m, n + 1 ≤ g.val → P g = i → g0.val ≤ g.val) := by
    let Q : Nat → Prop := fun t => ∃ ht : t < m, n + 1 ≤ t ∧ P ⟨t, ht⟩ = i
    have aux : ∀ r, Q r → ∃ t, Q t ∧ ∀ t' < t, ¬Q t' := by
      intro r
      induction r using Nat.strongRecOn with
      | ind r ih =>
        intro hr
        by_cases hsm : ∃ t' < r, Q t'
        · rcases hsm with ⟨t', ht'r, hQt'⟩; exact ih t' ht'r hQt'
        · exact ⟨r, hr, fun t' ht' hQ => hsm ⟨t', ht', hQ⟩⟩
    rcases hex_i with ⟨g, hg1, hg2⟩
    rcases aux g.val ⟨g.isLt, hg1, hg2⟩ with ⟨t, ⟨ht, ht1, ht2⟩, hmint⟩
    refine ⟨⟨t, ht⟩, ⟨ht1, ht2⟩, ?_⟩
    intro g' hg'1 hg'2
    apply Classical.byContradiction
    intro hlt
    dsimp only at hlt
    have hlt' : g'.val < t := by omega
    exact hmint g'.val hlt' ⟨g'.isLt, hg'1, hg'2⟩
  rcases hmin with ⟨g0, ⟨hg0_ge, hg0_own⟩, hg0_min⟩
  -- By InLPTFamily, bundle j has some tail good g' with n+1 <= g' < g0!
  rcases hP.2.2 i j hij hjn g0 hg0_ge hg0_own with ⟨g', hg'_ge, hg'_lt, hg'_own⟩
  -- Lower bound tailSum j >= pow3 (m - 1 - g')
  have hj_ge : pow3 (m - 1 - g'.val) ≤ tailSum n m P j := by
    unfold tailSum
    rw [← finSum_single g' (pow3 (m - 1 - g'.val))]
    apply finSum_le_finSum
    intro x
    by_cases hx : x = g'
    · subst hx; simp [hg'_ge, hg'_own]
    · simp only [hx, ↓reduceIte]
      by_cases h : n + 1 ≤ x.val ∧ P x = j
      · simp only [h]; have := pow3_pos (m - 1 - x.val); omega
      · simp [h]
  -- Upper bound tailSum i <= sum_{g >= g0} pow3 (m - 1 - g) <= sum_{g >= g'+1} pow3 (m - 1 - g) = (pow3(m - 1 - g') - 1)/2 < pow3(m - 1 - g')!
  have hi_le : tailSum n m P i ≤
      finSum (fun g : Fin m => if g'.val + 1 ≤ g.val then pow3 (m - 1 - g.val) else 0) := by
    apply finSum_le_finSum
    intro g
    by_cases h : n + 1 ≤ g.val ∧ P g = i
    · have hge_g0 := hg0_min g h.1 h.2
      have hge1 : g'.val + 1 ≤ g.val := by omega
      simp [h.1, h.2, hge1]
    · simp only [h, ↓reduceIte]
      by_cases h2 : g'.val + 1 ≤ g.val
      · simp only [h2, ↓reduceIte]; have := pow3_pos (m - 1 - g.val); omega
      · simp [h2]
  have hgeo := two_mul_tail_pow3 m (g'.val + 1) (by have := g'.isLt; omega)
  have hsub : m - (g'.val + 1) = m - 1 - g'.val := by omega
  rw [hsub] at hgeo
  have hpos := pow3_pos (m - 1 - g'.val)
  omega

/-- Theorem C1: `base3Val n m P` is ALWAYS strictly decreasing and strictly positive for every `P ∈ InLPTFamily n m`! -/
theorem base3Val_strictly_decreasing (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m)
    (P : OwnerMap n m) (hP : InLPTFamily n m hn hm P) :
    StrictlyDecreasingPos (base3Val n m hn P) := by
  have hpk : 1 ≤ pow3 (m - (n + 1)) := by have := pow3_pos (m - (n + 1)); omega
  have hSn_nn : 0 ≤ tailSum n m P ⟨n - 1, by omega⟩ := tailSum_nonneg n m P ⟨n - 1, by omega⟩
  have hV_pos : 3 ≤ base3TargetV n m hn P := by unfold base3TargetV; omega
  -- Helper: adjacent inequality v(g + 1) < v(g) implies all a < b give v b < v a
  have hadj : ∀ (t : Nat) (ht : t + 1 < m),
      base3Val n m hn P ⟨t + 1, ht⟩ < base3Val n m hn P ⟨t, by omega⟩ := by
    intro t ht
    by_cases h1 : t + 1 < n - 1
    · have ht_lt : t < n - 1 := by omega
      unfold base3Val
      simp only [h1, ht_lt, ↓reduceDIte]
      have hst_nn := tailSum_nonneg n m P ⟨t, by omega⟩
      have hst1_nn := tailSum_nonneg n m P ⟨t + 1, by omega⟩
      by_cases hs0 : tailSum n m P ⟨t, by omega⟩ = 0
      · simp only [hs0, ↓reduceIte]
        by_cases hs1 : tailSum n m P ⟨t + 1, by omega⟩ = 0
        · simp only [hs1, ↓reduceIte]; omega
        · simp only [hs1, ↓reduceIte]
          have : (2 : Int) * base3TargetV n m hn P ≤ ((n + 1 : Nat) : Int) * base3TargetV n m hn P := by
            have hn2 : (2 : Int) ≤ ((n + 1 : Nat) : Int) := by omega
            exact Int.mul_le_mul_of_nonneg_right hn2 (by omega)
          omega
      · -- tailSum t > 0 -> by InLPTFamily, tailSum (t+1) > tailSum t > 0!
        have ht_pos : 0 < tailSum n m P ⟨t, by omega⟩ := by omega
        have hlt_s := tailSum_strict_mono_of_lpt n m hn hm P hP ⟨t, by omega⟩ ⟨t + 1, by omega⟩
          (by simp) h1 ht_pos
        have hs1 : tailSum n m P ⟨t + 1, by omega⟩ ≠ 0 := by omega
        simp only [hs0, hs1, ↓reduceIte]
        omega
    · by_cases h2 : t + 1 = n - 1
      · have ht_lt : t < n - 1 := by omega
        have hv_r : base3Val n m hn P ⟨t + 1, ht⟩ = pow3 (m - (n + 1)) + 1 := by
          unfold base3Val; dsimp only
          rw [dite_eq_right h1, ite_eq_left h2]
        rw [hv_r]
        unfold base3Val; dsimp only
        rw [dite_eq_left ht_lt]
        have hst_le := two_mul_tailSum_le n m hm P ⟨t, by omega⟩
        by_cases hs0 : tailSum n m P ⟨t, by omega⟩ = 0
        · rw [ite_eq_left hs0]
          have hmul : (2 : Int) * base3TargetV n m hn P ≤ ((n + 1 : Nat) : Int) * base3TargetV n m hn P :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          unfold base3TargetV at hmul ⊢
          omega
        · rw [ite_eq_right hs0]
          unfold base3TargetV
          omega
      · by_cases h3 : t + 1 = n
        · have ht_eq : t = n - 1 := by omega
          have hv_l : base3Val n m hn P ⟨t + 1, ht⟩ = pow3 (m - (n + 1)) := by
            unfold base3Val; dsimp only
            rw [dite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          have hv_r : base3Val n m hn P ⟨t, by omega⟩ = pow3 (m - (n + 1)) + 1 := by
            unfold base3Val; dsimp only
            rw [dite_eq_right (by omega), ite_eq_left ht_eq]
          rw [hv_l, hv_r]
          omega
        · by_cases h4 : t = n
          · have hv_l : base3Val n m hn P ⟨t + 1, ht⟩ = pow3 (m - 1 - (t + 1)) := by
              unfold base3Val; dsimp only
              rw [dite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            have hv_r : base3Val n m hn P ⟨t, by omega⟩ = pow3 (m - (n + 1)) := by
              unfold base3Val; dsimp only
              rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h4]
            rw [hv_l, hv_r]
            have hlt_exp : m - 1 - (t + 1) < m - (n + 1) := by omega
            exact pow3_strict_mono hlt_exp
          · have hv_l : base3Val n m hn P ⟨t + 1, ht⟩ = pow3 (m - 1 - (t + 1)) := by
              unfold base3Val; dsimp only
              rw [dite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            have hv_r : base3Val n m hn P ⟨t, by omega⟩ = pow3 (m - 1 - t) := by
              unfold base3Val; dsimp only
              rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h4]
            rw [hv_l, hv_r]
            have hlt_exp : m - 1 - (t + 1) < m - 1 - t := by omega
            exact pow3_strict_mono hlt_exp
  have hmono : ∀ (a b : Fin m), a.val < b.val → base3Val n m hn P b < base3Val n m hn P a := by
    intro a b hab
    -- Induct on d = b.val - a.val
    have aux : ∀ (d : Nat) (x y : Fin m), y.val = x.val + d + 1 →
        base3Val n m hn P y < base3Val n m hn P x := by
      intro d
      induction d with
      | zero =>
        intro x y hxy
        have hy : y = ⟨x.val + 1, by have := y.isLt; omega⟩ := Fin.ext hxy
        rw [hy]
        exact hadj x.val (by have := y.isLt; omega)
      | succ r ih =>
        intro x y hxy
        let mid : Fin m := ⟨x.val + r + 1, by have := y.isLt; omega⟩
        have h1 := ih x mid rfl
        have hmid_val : mid.val = x.val + r + 1 := rfl
        have hy : y = ⟨mid.val + 1, by have := y.isLt; omega⟩ := Fin.ext (by omega)
        have h2 : base3Val n m hn P y < base3Val n m hn P mid := by
          rw [hy]; exact hadj mid.val (by have := y.isLt; omega)
        omega
    exact aux (b.val - a.val - 1) a b (by omega)
  have hpos_last : 0 < base3Val n m hn P ⟨m - 1, by omega⟩ := by
    unfold base3Val
    have h1 : ¬(m - 1 < n - 1) := by omega
    have h2 : ¬(m - 1 = n - 1) := by omega
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
    by_cases h3 : m - 1 = n
    · simp only [h3, ↓reduceIte]; exact pow3_pos _
    · simp only [h3, ↓reduceIte]; exact pow3_pos _
  refine ⟨?_, hmono⟩
  intro g
  by_cases hlast : g.val = m - 1
  · have hg : g = ⟨m - 1, by omega⟩ := Fin.ext hlast
    rw [hg]; exact hpos_last
  · have hlt_last : g.val < m - 1 := by have := g.isLt; omega
    have hlt := hmono g ⟨m - 1, by omega⟩ hlt_last
    omega

/-- Helper: exact bundle value of `P` under `base3Val n m P`. -/
private theorem bVal_base3_P (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m)
    (P : OwnerMap n m) (hP : InLPTFamily n m hn hm P) (i : Fin n) :
    bVal (base3Val n m hn P) P i =
      if i.val < n - 1 ∧ tailSum n m P i = 0 then
        ((n + 1 : Nat) : Int) * base3TargetV n m hn P + ((n - i.val : Nat) : Int)
      else base3TargetV n m hn P := by
  let v := base3Val n m hn P
  -- Split bVal into goods <= n and goods >= n + 1
  have hsplit : bVal v P i =
      finSum (fun g : Fin m => if g.val ≤ n ∧ P g = i then v g else 0) +
      tailSum n m P i := by
    unfold bVal tailSum
    rw [← finSum_add]
    apply finSum_congr
    intro g
    by_cases hgn : g.val ≤ n
    · have hnot : ¬(n + 1 ≤ g.val) := by omega
      by_cases ho : P g = i <;> simp [hgn, hnot, ho]
    · have hge : n + 1 ≤ g.val := by omega
      have hvg : v g = pow3 (m - 1 - g.val) := by
        dsimp only [v]; unfold base3Val
        simp only [show ¬(g.val < n - 1) by omega, show ¬(g.val = n - 1) by omega,
                   show ¬(g.val = n) by omega, ↓reduceDIte, ↓reduceIte]
      by_cases ho : P g = i <;> simp [hgn, hge, ho, hvg]
  rw [hsplit]
  by_cases hi : i.val < n - 1
  · -- Only good i (among 0..n) belongs to bundle i!
    have hpre : finSum (fun g : Fin m => if g.val ≤ n ∧ P g = i then v g else 0) =
        v ⟨i.val, by omega⟩ := by
      have h1 : ∀ g : Fin m, (if g.val ≤ n ∧ P g = i then v g else 0) =
          (if g = ⟨i.val, by omega⟩ then v ⟨i.val, by omega⟩ else 0) := by
        intro g
        by_cases hg : g = ⟨i.val, by omega⟩
        · subst hg; simp only [↓reduceIte, show i.val ≤ n by omega, hP.1 i, and_self]
        · have hnot : ¬(g.val ≤ n ∧ P g = i) := by
            intro ⟨hgn, hown⟩
            by_cases hgn' : g.val < n
            · have hpg := hP.1 ⟨g.val, hgn'⟩
              have heq : (⟨g.val, hgn'⟩ : Fin n) = i := by
                have hc : (⟨g.val, by omega⟩ : Fin m) = g := Fin.ext rfl
                rw [hc] at hpg; exact hpg.symm.trans hown
              have hv := congrArg Fin.val heq
              exact hg (Fin.ext hv)
            · have hgv : g.val = n := by omega
              have hgn_eq : g = ⟨n, by omega⟩ := Fin.ext hgv
              rw [hgn_eq, hP.2.1] at hown
              have := congrArg Fin.val hown; simp at this; omega
          simp [hg, hnot]
      rw [finSum_congr h1, finSum_single]
    rw [hpre]
    dsimp only [v]; unfold base3Val
    dsimp only
    simp only [hi, ↓reduceDIte]
    have hi_id : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
    rw [hi_id]
    by_cases hs : tailSum n m P i = 0
    · simp only [hs, ↓reduceIte, and_true]; omega
    · simp only [hs, ↓reduceIte, and_false]; omega
  · -- i = n - 1: goods n - 1 and n belong to bundle i!
    have hn1 : n - 1 < n := by omega
    have hiv : i.val = n - 1 := by have := i.isLt; omega
    have hi_eq : i = ⟨n - 1, hn1⟩ := Fin.ext hiv
    subst hi_eq
    have hpre : finSum (fun g : Fin m => if g.val ≤ n ∧ P g = ⟨n - 1, by omega⟩ then v g else 0) =
        v ⟨n - 1, by omega⟩ + v ⟨n, by omega⟩ := by
      have h1 : ∀ g : Fin m, (if g.val ≤ n ∧ P g = ⟨n - 1, by omega⟩ then v g else 0) =
          (if g = ⟨n - 1, by omega⟩ then v ⟨n - 1, by omega⟩ else 0) +
          (if g = ⟨n, by omega⟩ then v ⟨n, by omega⟩ else 0) := by
        intro g
        by_cases hg1 : g = ⟨n - 1, by omega⟩
        · subst hg1
          have hne : (⟨n - 1, by omega⟩ : Fin m) ≠ ⟨n, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp only [↓reduceIte, hne, Int.add_zero, show n - 1 ≤ n by omega, hP.1 ⟨n - 1, by omega⟩, and_self]
        · by_cases hg2 : g = ⟨n, by omega⟩
          · subst hg2
            simp only [hg1, ↓reduceIte, Int.zero_add, show n ≤ n by omega, hP.2.1, and_self]
          · have hnot : ¬(g.val ≤ n ∧ P g = ⟨n - 1, by omega⟩) := by
              intro ⟨hgn, hown⟩
              by_cases hgn' : g.val < n
              · have hpg := hP.1 ⟨g.val, hgn'⟩
                have hc : (⟨g.val, by omega⟩ : Fin m) = g := Fin.ext rfl
                rw [hc] at hpg
                have heq : (⟨g.val, hgn'⟩ : Fin n) = ⟨n - 1, by omega⟩ := hpg.symm.trans hown
                have hv := congrArg Fin.val heq
                exact hg1 (Fin.ext hv)
              · have hgv : g.val = n := by omega
                exact hg2 (Fin.ext hgv)
            simp [hg1, hg2, hnot]
      rw [finSum_congr h1, finSum_add, finSum_single, finSum_single]
    rw [hpre]
    have hv1 : v ⟨n - 1, by omega⟩ = pow3 (m - (n + 1)) + 1 := by
      dsimp only [v]; unfold base3Val
      simp only [show ¬(n - 1 < n - 1) by omega, ↓reduceDIte, ↓reduceIte]
    have hv2 : v ⟨n, by omega⟩ = pow3 (m - (n + 1)) := by
      dsimp only [v]; unfold base3Val
      simp only [show ¬(n < n - 1) by omega, show ¬(n = n - 1) by omega, ↓reduceDIte, ↓reduceIte]
    rw [hv1, hv2]
    simp only [show ¬(n - 1 < n - 1) by omega, false_and, ↓reduceIte]
    unfold base3TargetV
    omega

/-- Theorem C2: `P` itself is `IsIdentEFX0` for `base3Val n m P`. -/
theorem base3Val_P_is_efx0 (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m)
    (P : OwnerMap n m) (hP : InLPTFamily n m hn hm P) :
    IsIdentEFX0 (base3Val n m hn P) P := by
  have hdec := base3Val_strictly_decreasing n m hn hm P hP
  have hV_pos : 3 ≤ base3TargetV n m hn P := by
    unfold base3TargetV
    have := pow3_pos (m - (n + 1))
    have := tailSum_nonneg n m P ⟨n - 1, by omega⟩
    omega
  intro i j g hg
  have hbi := bVal_base3_P n m hn hm P hP i
  have hbj := bVal_base3_P n m hn hm P hP j
  have hbi_ge : base3TargetV n m hn P ≤ bVal (base3Val n m hn P) P i := by
    rw [hbi]
    by_cases h : i.val < n - 1 ∧ tailSum n m P i = 0
    · simp only [h]
      have : (2 : Int) * base3TargetV n m hn P ≤ ((n + 1 : Nat) : Int) * base3TargetV n m hn P :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · simp only [h, ite_false]; exact Int.le_refl _
  by_cases hj : j.val < n - 1 ∧ tailSum n m P j = 0
  · -- Bundle j is the singleton {j}! So g = j and bVal j - v g = 0 <= bVal i!
    have hg_eq : g = ⟨j.val, by omega⟩ := by
      apply Classical.byContradiction
      intro hne
      by_cases hgn : g.val < n
      · have hpg := hP.1 ⟨g.val, hgn⟩
        have hc : (⟨g.val, by omega⟩ : Fin m) = g := Fin.ext rfl
        rw [hc] at hpg
        have hv := congrArg Fin.val (hpg.symm.trans hg)
        exact hne (Fin.ext hv)
      · by_cases hgeq : g.val = n
        · have hc : g = ⟨n, by omega⟩ := Fin.ext hgeq
          rw [hc, hP.2.1] at hg
          have := congrArg Fin.val hg; simp at this; omega
        · -- g >= n + 1 in bundle j -> tailSum j >= pow3 > 0, contradicting hj.2!
          have hpos : pow3 (m - 1 - g.val) ≤ tailSum n m P j := by
            unfold tailSum
            rw [← finSum_single g (pow3 (m - 1 - g.val))]
            apply finSum_le_finSum
            intro x
            by_cases hx : x = g
            · subst hx; simp [show n + 1 ≤ x.val by omega, hg]
            · simp only [hx, ↓reduceIte]
              by_cases h : n + 1 ≤ x.val ∧ P x = j
              · simp only [h]; have := pow3_pos (m - 1 - x.val); omega
              · simp [h]
          have := pow3_pos (m - 1 - g.val)
          omega
    rw [hbj, ite_eq_left hj, hg_eq]
    have hvg : base3Val n m hn P ⟨j.val, by omega⟩ =
        ((n + 1 : Nat) : Int) * base3TargetV n m hn P + ((n - j.val : Nat) : Int) := by
      unfold base3Val; simp only [hj.1, hj.2, ↓reduceDIte, ↓reduceIte]
    rw [hvg]
    omega
  · rw [hbj, ite_eq_right hj]
    have hvg := hdec.1 g
    omega

/-- Theorem C3 (MAIN EXACT UNIQUE-FORCING THEOREM FOR ALL `n >= 2`, `m >= n + 1`):
    For EVERY `P ∈ InLPTFamily n m`, `P` is the UNIQUE `IsIdentEFX0` unlabeled partition
    of `base3Val n m P`: any `IsIdentEFX0` allocation `Q` equals `π ∘ P` for a bijection `π`! -/
theorem base3_unique_forcing_general (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m)
    (P : OwnerMap n m) (hP : InLPTFamily n m hn hm P)
    (Q : OwnerMap n m) (hQ : IsIdentEFX0 (base3Val n m hn P) Q) :
    ∃ π : Fin n → Fin n,
      (∀ x y, π x = π y → x = y) ∧
      (∀ y, ∃ x, π x = y) ∧
      (∀ g : Fin m, Q g = π (P g)) := by
  let v := base3Val n m hn P
  let V := base3TargetV n m hn P
  let k := m - (n + 1)
  have hdec : StrictlyDecreasingPos v := base3Val_strictly_decreasing n m hn hm P hP
  have hQ' : IsIdentEFX0 v Q := hQ
  have hv_nn : ∀ g, 0 ≤ v g := fun g => by have := hdec.1 g; omega
  have hpk : 1 ≤ pow3 k := by have := pow3_pos k; omega
  have hSn_nn : 0 ≤ tailSum n m P ⟨n - 1, by omega⟩ := tailSum_nonneg n m P ⟨n - 1, by omega⟩
  have hV_def : V = 2 * pow3 k + 1 + tailSum n m P ⟨n - 1, by omega⟩ := rfl
  have hV_pos : 3 ≤ V := by omega
  -- Define singleton predicate `isSing (i : Fin n) := i.val < n - 1 ∧ tailSum n m P i = 0`.
  let isSing : Fin n → Prop := fun i => i.val < n - 1 ∧ tailSum n m P i = 0
  -- Sum of all non-singleton goods equals (count of non-singleton bundles) * V!
  let nonSingCount : Int := finSum (fun i : Fin n => if isSing i then (0 : Int) else 1)
  have hns_pos : 1 ≤ nonSingCount := by
    unfold nonSingCount
    have h1 := bVal_ge_elem (v := fun i : Fin n => if isSing i then (0 : Int) else 1)
      (fun i => by by_cases h : isSing i <;> simp [h])
      (fun _ : Fin n => (⟨0, by omega⟩ : Fin 1)) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ rfl
    unfold bVal at h1
    simp only [↓reduceIte, isSing, show ¬(n - 1 < n - 1) by omega, false_and] at h1
    exact h1
  -- Exact sum of non-singleton goods (goods g where ¬isSing (P g)):
  have hnonSing_sum :
      finSum (fun g : Fin m => if isSing (P g) then 0 else v g) = nonSingCount * V := by
    have h1 : finSum (fun g : Fin m => if isSing (P g) then 0 else v g) =
        finSum (fun i : Fin n => finSum (fun g : Fin m => if P g = i then (if isSing (P g) then 0 else v g) else 0)) :=
      (finSum_sum_bundles (fun g => if isSing (P g) then 0 else v g) P).symm
    rw [h1]
    have h2 : ∀ i : Fin n,
        finSum (fun g : Fin m => if P g = i then (if isSing (P g) then 0 else v g) else 0) =
        (if isSing i then (0 : Int) else 1) * V := by
      intro i
      by_cases hs : isSing i
      · simp only [hs, ↓reduceIte, Int.zero_mul]
        rw [finSum_congr (g := fun _ => (0 : Int)) (fun g => by
          by_cases hpg : P g = i
          · subst hpg; simp [hs]
          · simp [hpg])]
        exact finSum_zero
      · simp only [hs, ↓reduceIte, Int.one_mul]
        have heq : finSum (fun g : Fin m => if P g = i then (if isSing (P g) then 0 else v g) else 0) =
            bVal v P i := by
          unfold bVal; apply finSum_congr; intro g
          by_cases hpg : P g = i
          · subst hpg; simp [hs]
          · simp [hpg]
        rw [heq, bVal_base3_P n m hn hm P hP i, ite_eq_right hs]
    rw [finSum_congr h2]
    -- Pull V out of finSum
    have hmul : finSum (fun i : Fin n => (if isSing i then (0 : Int) else 1) * V) =
        V * finSum (fun i : Fin n => if isSing i then (0 : Int) else 1) := by
      rw [← finSum_mul_left]
      apply finSum_congr; intro i; exact Int.mul_comm _ _
    rw [hmul, Int.mul_comm]
  -- Helper: every singleton good i (with isSing i) has v i >= (n + 1) * V!
  have hsing_big : ∀ i : Fin n, isSing i → ((n + 1 : Nat) : Int) * V ≤ v ⟨i.val, by omega⟩ := by
    intro i hi
    dsimp only [v, V]; unfold base3Val
    dsimp only
    have hi_id : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
    simp only [hi.1, ↓reduceDIte, hi_id, hi.2, ↓reduceIte]
    omega
  -- Helper: if g is a singleton good (`isSing (P g)`), then `g = ⟨(P g).val, _⟩`!
  have hsing_only_good : ∀ g : Fin m, isSing (P g) → g.val = (P g).val := by
    intro g hsg
    by_cases hgn : g.val < n
    · have hpg := hP.1 ⟨g.val, hgn⟩
      have hc : (⟨g.val, by omega⟩ : Fin m) = g := Fin.ext rfl
      rw [hc] at hpg
      have hv := congrArg Fin.val hpg
      exact hv.symm
    · by_cases hgeq : g.val = n
      · have hc : g = ⟨n, by omega⟩ := Fin.ext hgeq
        rw [hc, hP.2.1] at hsg
        exact False.elim (by have := hsg.1; simp at this)
      · have hpos : pow3 (m - 1 - g.val) ≤ tailSum n m P (P g) := by
          unfold tailSum
          rw [← finSum_single g (pow3 (m - 1 - g.val))]
          apply finSum_le_finSum
          intro x
          by_cases hx : x = g
          · subst hx; simp [show n + 1 ≤ x.val by omega]
          · simp only [hx, ↓reduceIte]
            by_cases h : n + 1 ≤ x.val ∧ P x = P g
            · simp only [h]; have := pow3_pos (m - 1 - x.val); omega
            · simp [h]
        have := pow3_pos (m - 1 - g.val)
        have := hsg.2
        omega
  -- STEP 1: Every singleton good i (with isSing i) MUST be a singleton bundle in Q!
  -- Proof: For any a ∈ Fin n that receives NO singleton good, its value comes purely from non-singleton goods.
  -- First, show two distinct singleton goods cannot be in the same bundle of Q:
  have hsing_distinct : ∀ i j : Fin n, isSing i → isSing j →
      Q ⟨i.val, by omega⟩ = Q ⟨j.val, by omega⟩ → i = j := by
    intro i j hi hj hsame
    apply Classical.byContradiction
    intro hne
    -- Count agents in Q holding NO singleton good: since >= 2 singletons collide,
    -- there are at least nonSingCount + 1 agents holding NO singleton good!
    let hasSingQ : Fin n → Prop := fun a => ∃ s : Fin n, isSing s ∧ Q ⟨s.val, by omega⟩ = a
    have hsum_noSing :
        finSum (fun a : Fin n => if hasSingQ a then (0 : Int) else bVal v Q a) ≤ nonSingCount * V := by
      rw [← hnonSing_sum]
      have h1 : finSum (fun g : Fin m => if isSing (P g) then 0 else v g) =
          finSum (fun a : Fin n => finSum (fun g : Fin m => if Q g = a then (if isSing (P g) then 0 else v g) else 0)) :=
        (finSum_sum_bundles _ Q).symm
      rw [h1]
      apply finSum_le_finSum
      intro a
      by_cases ha : hasSingQ a
      · simp only [ha, ↓reduceIte]
        apply finSum_nonneg
        intro g
        by_cases hqg : Q g = a
        · by_cases hsp : isSing (P g) <;> simp [hqg, hsp, hv_nn g]
        · simp [hqg]
      · simp only [ha, ↓reduceIte]
        unfold bVal
        apply finSum_le_finSum
        intro g
        by_cases hqg : Q g = a
        · have hnot : ¬isSing (P g) := by
            intro hsp
            have hgeq := hsing_only_good g hsp
            have hc : (⟨(P g).val, by omega⟩ : Fin m) = g := Fin.ext hgeq.symm
            exact ha ⟨P g, hsp, by rw [hc]; exact hqg⟩
          simp [hqg, hnot]
        · simp [hqg]
    -- Show there exists at least one agent a0 with ¬hasSingQ a0 AND bVal v Q a0 <= V!
    -- Actually, how many agents have ¬hasSingQ a? Strictly more than nonSingCount (so >= nonSingCount + 1)!
    -- Wait: simpler! Just show count(hasSingQ) <= (n - nonSingCount) - 1, so count(¬hasSingQ) >= nonSingCount + 1!
    have hcount_has : finSum (fun a : Fin n => if hasSingQ a then (1 : Int) else 0) ≤
        finSum (fun s : Fin n => if isSing s then (1 : Int) else 0) - 1 := by
      -- Map each s with isSing s to Q s; since i ≠ j collide, sum_{a} 1_{hasSingQ a} <= sum_s 1_{isSing s} - 1!
      have htot_s : finSum (fun a : Fin n => finSum (fun s : Fin n =>
          if Q ⟨s.val, by omega⟩ = a then (if isSing s then (1 : Int) else 0) else 0)) =
          finSum (fun s : Fin n => if isSing s then (1 : Int) else 0) :=
        finSum_sum_bundles (fun s => if isSing s then (1 : Int) else 0) (fun s => Q ⟨s.val, by omega⟩)
      have hle_a : ∀ a : Fin n,
          (if hasSingQ a then (1 : Int) else 0) + (if a = Q ⟨i.val, by omega⟩ then 1 else 0) ≤
          finSum (fun s : Fin n => if Q ⟨s.val, by omega⟩ = a then (if isSing s then (1 : Int) else 0) else 0) := by
        intro a
        by_cases ha_i : a = Q ⟨i.val, by omega⟩
        · subst ha_i
          have hhs : hasSingQ (Q ⟨i.val, by omega⟩) := ⟨i, hi, rfl⟩
          simp only [hhs, ↓reduceIte]
          have h2 := bVal_ge_two_elems (v := fun s : Fin n => if isSing s then (1 : Int) else 0)
            (fun s => by by_cases h : isSing s <;> simp [h])
            (fun s => Q ⟨s.val, by omega⟩) (Q ⟨i.val, by omega⟩) i j rfl hsame.symm hne
          unfold bVal at h2
          simp only [hi, hj, ↓reduceIte] at h2
          have hcongr : finSum (fun s : Fin n => if Q ⟨s.val, by omega⟩ = Q ⟨i.val, by omega⟩ then
              (if isSing s then (1 : Int) else 0) else 0) =
              finSum (fun s : Fin n => if Q ⟨s.val, by omega⟩ = Q ⟨i.val, by omega⟩ then
              (if isSing s then (1 : Int) else 0) else 0) := rfl
          omega
        · simp only [ha_i, ↓reduceIte, Int.add_zero]
          by_cases hhs : hasSingQ a
          · simp only [hhs, ↓reduceIte]
            rcases hhs with ⟨s0, hs0, hqs0⟩
            have h1 := bVal_ge_elem (v := fun s : Fin n => if isSing s then (1 : Int) else 0)
              (fun s => by by_cases h : isSing s <;> simp [h])
              (fun s => Q ⟨s.val, by omega⟩) a s0 hqs0
            unfold bVal at h1
            simp only [hs0, ↓reduceIte] at h1
            exact h1
          · simp only [hhs, ↓reduceIte]
            apply finSum_nonneg; intro s
            by_cases h1 : Q ⟨s.val, by omega⟩ = a
            · by_cases h2 : isSing s <;> simp [h1, h2]
            · simp [h1]
      have hsum := finSum_le_finSum hle_a
      rw [finSum_add, finSum_single, htot_s] at hsum
      omega
    -- Therefore count(¬hasSingQ) >= nonSingCount + 1 >= 2, and sum of bVal over ¬hasSingQ <= nonSingCount * V!
    -- Hence SOME a0 with ¬hasSingQ a0 has bVal v Q a0 < V!
    have hcount_no : nonSingCount + 1 ≤ finSum (fun a : Fin n => if hasSingQ a then (0 : Int) else 1) := by
      have h1 : finSum (fun a : Fin n => (if hasSingQ a then (1 : Int) else 0) + (if hasSingQ a then 0 else 1)) = (n : Int) := by
        rw [finSum_congr (g := fun _ => (1 : Int)) (fun a => by by_cases h : hasSingQ a <;> simp [h]), finSum_const]; omega
      have h2 : finSum (fun s : Fin n => (if isSing s then (1 : Int) else 0) + (if isSing s then 0 else 1)) = (n : Int) := by
        rw [finSum_congr (g := fun _ => (1 : Int)) (fun s => by by_cases h : isSing s <;> simp [h]), finSum_const]; omega
      rw [finSum_add] at h1 h2
      dsimp only [nonSingCount] at *
      omega
    have hex_low : ∃ a0 : Fin n, ¬hasSingQ a0 ∧ bVal v Q a0 < V := by
      apply Classical.byContradiction
      intro hno
      have hge : ∀ a : Fin n, (if hasSingQ a then (0 : Int) else 1) * V ≤
          (if hasSingQ a then (0 : Int) else bVal v Q a) := by
        intro a
        by_cases ha : hasSingQ a
        · simp [ha]
        · simp only [ha, ↓reduceIte, Int.one_mul]
          apply Classical.byContradiction
          intro hlt; exact hno ⟨a, ha, by omega⟩
      have hs := finSum_le_finSum hge
      have hmul : finSum (fun a : Fin n => (if hasSingQ a then (0 : Int) else 1) * V) =
          V * finSum (fun a : Fin n => if hasSingQ a then (0 : Int) else 1) := by
        rw [← finSum_mul_left]; apply finSum_congr; intro a; exact Int.mul_comm _ _
      rw [hmul] at hs
      have hgt : nonSingCount * V < V * finSum (fun a : Fin n => if hasSingQ a then (0 : Int) else 1) := by
        have h1 : (nonSingCount + 1) * V ≤ finSum (fun a : Fin n => if hasSingQ a then (0 : Int) else 1) * V :=
          Int.mul_le_mul_of_nonneg_right hcount_no (by omega)
        rw [Int.add_mul, Int.one_mul] at h1
        rw [Int.mul_comm V]
        omega
      omega
    rcases hex_low with ⟨a0, _, ha0_lt⟩
    -- Bundle Q i holds BOTH i and j -> removing j leaves >= v i >= (n+1)*V > V > bVal a0!
    have hne_ij : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨j.val, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; exact hne (Fin.ext hv)
    have hge2 := bVal_ge_two_elems hv_nn Q (Q ⟨i.val, by omega⟩) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      rfl hsame.symm hne_ij
    have hefx := hQ' a0 (Q ⟨i.val, by omega⟩) ⟨j.val, by omega⟩ hsame.symm
    have hvi := hsing_big i hi
    have h1 : V ≤ ((n + 1 : Nat) : Int) * V := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ ((n + 1 : Nat) : Int) by omega) (by omega : 0 ≤ V)
      omega
    omega
  -- STEP 1b: No singleton bundle `Q i` (`isSing i`) can hold ANY extra good `g ≠ i`!
  have hsing_exact : ∀ (i : Fin n), isSing i → ∀ (g : Fin m), Q g = Q ⟨i.val, by omega⟩ → g = ⟨i.val, by omega⟩ := by
    intro i hi g hg
    apply Classical.byContradiction
    intro hne
    -- g cannot be another singleton good (by hsing_distinct), so g is a non-singleton good!
    have hg_ns : ¬isSing (P g) := by
      intro hsg
      have hgeq := hsing_only_good g hsg
      have hc : (⟨(P g).val, by omega⟩ : Fin m) = g := Fin.ext hgeq.symm
      have heq_ij := hsing_distinct (P g) i hsg hi (by rw [hc]; exact hg)
      exact hne (Fin.ext (by rw [hgeq, heq_ij]))
    -- All agents with ¬hasSingQ share total value <= nonSingCount * V - v g < nonSingCount * V!
    let hasSingQ : Fin n → Prop := fun a => ∃ s : Fin n, isSing s ∧ Q ⟨s.val, by omega⟩ = a
    have hcount_has_eq : finSum (fun a : Fin n => if hasSingQ a then (1 : Int) else 0) =
        finSum (fun s : Fin n => if isSing s then (1 : Int) else 0) := by
      have htot_s := finSum_sum_bundles (fun s : Fin n => if isSing s then (1 : Int) else 0)
        (fun s : Fin n => Q ⟨s.val, by omega⟩)
      rw [← htot_s]
      apply finSum_congr
      intro a
      by_cases hhs : hasSingQ a
      · simp only [hhs, ↓reduceIte]
        rcases hhs with ⟨s0, hs0, hqs0⟩
        have h1 : ∀ s : Fin n, (if Q ⟨s.val, by omega⟩ = a then (if isSing s then (1 : Int) else 0) else 0) =
            (if s = s0 then 1 else 0) := by
          intro s
          by_cases hss : s = s0
          · subst hss; simp [hqs0, hs0]
          · by_cases hqs : Q ⟨s.val, by omega⟩ = a
            · by_cases hss' : isSing s
              · exact False.elim (hss (hsing_distinct s s0 hss' hs0 (hqs.trans hqs0.symm)))
              · simp [hss, hqs, hss']
            · simp [hss, hqs]
        rw [finSum_congr h1, finSum_single]
      · simp only [hhs, ↓reduceIte]
        symm
        rw [finSum_congr (g := fun _ => (0 : Int)) (fun s => by
          by_cases hqs : Q ⟨s.val, by omega⟩ = a
          · by_cases hs : isSing s
            · exact False.elim (hhs ⟨s, hs, hqs⟩)
            · simp [hqs, hs]
          · simp [hqs])]
        exact finSum_zero
    have hcount_no_eq : finSum (fun a : Fin n => if hasSingQ a then (0 : Int) else 1) = nonSingCount := by
      have h1 : finSum (fun a : Fin n => (if hasSingQ a then (1 : Int) else 0) + (if hasSingQ a then 0 else 1)) = (n : Int) := by
        rw [finSum_congr (g := fun _ => (1 : Int)) (fun a => by by_cases h : hasSingQ a <;> simp [h]), finSum_const]; omega
      have h2 : finSum (fun s : Fin n => (if isSing s then (1 : Int) else 0) + (if isSing s then 0 else 1)) = (n : Int) := by
        rw [finSum_congr (g := fun _ => (1 : Int)) (fun s => by by_cases h : isSing s <;> simp [h]), finSum_const]; omega
      rw [finSum_add] at h1 h2
      dsimp only [nonSingCount] at *
      omega
    have hsum_strict :
        finSum (fun a : Fin n => if hasSingQ a then (0 : Int) else bVal v Q a) ≤ nonSingCount * V - v g := by
      have h1 : finSum (fun x : Fin m => if isSing (P x) then 0 else v x) - v g =
          finSum (fun x : Fin m => if isSing (P x) ∨ x = g then 0 else v x) := by
        have hadd : finSum (fun x : Fin m => (if isSing (P x) ∨ x = g then 0 else v x) + (if x = g then v g else 0)) =
            finSum (fun x : Fin m => if isSing (P x) then 0 else v x) := by
          apply finSum_congr; intro x
          by_cases hxg : x = g
          · subst hxg; simp [hg_ns]
          · by_cases hsp : isSing (P x) <;> simp [hxg, hsp]
        rw [finSum_add, finSum_single] at hadd
        omega
      rw [← hnonSing_sum, h1]
      rw [← finSum_sum_bundles (fun x => if isSing (P x) ∨ x = g then 0 else v x) Q]
      apply finSum_le_finSum
      intro a
      by_cases ha : hasSingQ a
      · simp only [ha, ↓reduceIte]
        apply finSum_nonneg; intro x
        by_cases hqx : Q x = a
        · by_cases h2 : isSing (P x) ∨ x = g <;> simp [hqx, h2, hv_nn x]
        · simp [hqx]
      · simp only [ha, ↓reduceIte]
        unfold bVal
        apply finSum_le_finSum
        intro x
        by_cases hqx : Q x = a
        · have hnot1 : ¬isSing (P x) := by
            intro hsp
            have hxeq := hsing_only_good x hsp
            have hc : (⟨(P x).val, by omega⟩ : Fin m) = x := Fin.ext hxeq.symm
            exact ha ⟨P x, hsp, by rw [hc]; exact hqx⟩
          have hnot2 : x ≠ g := by
            intro heq; subst heq
            exact ha ⟨i, hi, hg.symm.trans hqx⟩
          simp [hqx, hnot1, hnot2]
        · simp [hqx]
    -- Since count(¬hasSingQ) == nonSingCount >= 1 and sum <= nonSingCount * V - v g < nonSingCount * V,
    -- some a0 with ¬hasSingQ a0 has bVal v Q a0 < V!
    have hex_low : ∃ a0 : Fin n, ¬hasSingQ a0 ∧ bVal v Q a0 < V := by
      apply Classical.byContradiction
      intro hno
      have hge : ∀ a : Fin n, (if hasSingQ a then (0 : Int) else 1) * V ≤
          (if hasSingQ a then (0 : Int) else bVal v Q a) := by
        intro a
        by_cases ha : hasSingQ a
        · simp [ha]
        · simp only [ha, ↓reduceIte, Int.one_mul]
          apply Classical.byContradiction; intro hlt; exact hno ⟨a, ha, by omega⟩
      have hs := finSum_le_finSum hge
      have hmul : finSum (fun a : Fin n => (if hasSingQ a then (0 : Int) else 1) * V) =
          V * finSum (fun a : Fin n => if hasSingQ a then (0 : Int) else 1) := by
        rw [← finSum_mul_left]; apply finSum_congr; intro a; exact Int.mul_comm _ _
      rw [hmul, hcount_no_eq, Int.mul_comm] at hs
      have hvg_pos : 0 < v g := hdec.1 g
      omega
    rcases hex_low with ⟨a0, _, ha0_lt⟩
    have hge2 := bVal_ge_two_elems hv_nn Q (Q ⟨i.val, by omega⟩) ⟨i.val, by omega⟩ g rfl hg (fun h => hne h.symm)
    have hefx := hQ' a0 (Q ⟨i.val, by omega⟩) g hg
    have hvi := hsing_big i hi
    have h1 : V ≤ ((n + 1 : Nat) : Int) * V := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ ((n + 1 : Nat) : Int) by omega) (by omega : 0 ≤ V)
      omega
    omega
  -- STEP 2: Define the candidate permutation π : Fin n → Fin n directly from the `n` anchor goods `0..n-1`!
  -- Specifically, `π i := Q ⟨i.val, _⟩`!
  -- We prove: (a) `π` is injective (hence bijective on Fin n), (b) `Q n = π (n - 1)`, (c) `Q g = π (P g)` for all `g >= n + 1`!
  -- First, show every non-singleton agent `a` (not in `Q(singletons)`) holds at least one active big good `{i : ¬isSing i} ∪ {n}`!
  have hS_tail_bound :
      2 * finSum (fun g : Fin m => if n + 1 ≤ g.val then v g else 0) = pow3 k - 1 := by
    have h1 : ∀ g : Fin m, (if n + 1 ≤ g.val then v g else 0) =
        (if n + 1 ≤ g.val then pow3 (m - 1 - g.val) else 0) := by
      intro g
      by_cases h : n + 1 ≤ g.val
      · simp only [h, ↓reduceIte]
        dsimp only [v]; unfold base3Val
        simp only [show ¬(g.val < n - 1) by omega, show ¬(g.val = n - 1) by omega,
                   show ¬(g.val = n) by omega, ↓reduceDIte, ↓reduceIte]
      · simp [h]
    rw [finSum_congr h1]
    exact two_mul_tail_pow3 m (n + 1) hm
  let tailTotal : Int := finSum (fun g : Fin m => if n + 1 ≤ g.val then v g else 0)
  have h2tt : 2 * tailTotal = pow3 k - 1 := hS_tail_bound
  have hvn_eq : v ⟨n, by omega⟩ = pow3 k := by
    dsimp only [v, k]; unfold base3Val
    simp only [show ¬(n < n - 1) by omega, show ¬(n = n - 1) by omega, ↓reduceDIte, ↓reduceIte]
  have hvn1_eq : v ⟨n - 1, by omega⟩ = pow3 k + 1 := by
    dsimp only [v, k]; unfold base3Val
    simp only [show ¬(n - 1 < n - 1) by omega, ↓reduceDIte, ↓reduceIte]
  -- Helper: any active big good `x` (`¬isSing x` and `x <= n`) has `v x >= pow3 k > tailTotal`!
  have hact_ge_pow3 : ∀ g : Fin m, g.val ≤ n → pow3 k ≤ v g := by
    intro g hgn
    by_cases hEq : g.val = n
    · have : g = ⟨n, by omega⟩ := Fin.ext hEq; rw [this, hvn_eq]; exact Int.le_refl _
    · have hlt : g.val < n := by omega
      have hdec_g : v ⟨n, by omega⟩ < v g := hdec.2 g ⟨n, by omega⟩ hlt
      rw [hvn_eq] at hdec_g
      omega
  -- Helper: any non-singleton good `i < n - 1` (`¬isSing i`) has `2 * v i >= 3 * pow3 k + 3`!
  have hact_strict_ge : ∀ i : Fin n, i.val < n - 1 → ¬isSing i →
      3 * pow3 k + 3 ≤ 2 * v ⟨i.val, by omega⟩ := by
    intro i hi hns
    have hts : tailSum n m P i ≠ 0 := fun h => hns ⟨hi, h⟩
    have hle := two_mul_tailSum_le n m hm P i
    dsimp only [v, k]; unfold base3Val
    dsimp only
    have hi_id : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
    simp only [hi, ↓reduceDIte, hi_id, hts, ↓reduceIte]
    unfold base3TargetV
    omega
  -- STEP 2a: Every bundle `a` in Q holds at least one good from `{0, ..., n}`!
  have hall_have_big : ∀ a : Fin n, ∃ g : Fin m, g.val ≤ n ∧ Q g = a := by
    intro a
    apply Classical.byContradiction
    intro hno
    -- Bundle a has only tail goods, so bVal v Q a <= tailTotal!
    have ha_le : bVal v Q a ≤ tailTotal := by
      unfold bVal; dsimp only [tailTotal]
      apply finSum_le_finSum
      intro g
      by_cases hgn : n + 1 ≤ g.val
      · by_cases hqg : Q g = a <;> simp [hgn, hqg, hv_nn g]
      · have hnot : Q g ≠ a := fun h => hno ⟨g, by omega, h⟩
        simp [hgn, hnot]
    -- There are n + 1 goods {0..n} in n bundles -> by pigeonhole_succ, some bundle b holds >= 2 goods g1 ≠ g2 <= n!
    let f : Fin (n + 1) → Fin n := fun x => Q ⟨x.val, by omega⟩
    rcases pigeonhole_succ f with ⟨x1, x2, hne, hsame⟩
    let b := Q ⟨x1.val, by omega⟩
    have hne_g : (⟨x1.val, by omega⟩ : Fin m) ≠ ⟨x2.val, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; exact hne (Fin.ext hv)
    have hge2 := bVal_ge_two_elems hv_nn Q b ⟨x1.val, by omega⟩ ⟨x2.val, by omega⟩
      rfl hsame.symm hne_g
    have hefx : bVal v Q b - v ⟨x1.val, by omega⟩ ≤ bVal v Q a := hQ' a b ⟨x1.val, by omega⟩ rfl
    have hx2_le : (⟨x2.val, by omega⟩ : Fin m).val ≤ n := by dsimp only; have := x2.isLt; omega
    have hv2 := hact_ge_pow3 ⟨x2.val, by omega⟩ hx2_le
    omega
  -- STEP 2b: No good `i < n - 1` can share its Q-bundle with ANY other good `g2 ≤ n`!
  -- Because then: (1) if `isSing i`, impossible by `hsing_exact`;
  -- (2) if `¬isSing i`, then among `{n - 1, n}`, at least one good `z` is ALONE among big goods `{0..n}` in some bundle `a_z`
  -- (since n + 1 big goods in n bundles with >= 1 per bundle means ONLY ONE pair exists!),
  -- so `bVal a_z <= v (n-1) + tailTotal = (3*pow3 k + 1)/2 < (3*pow3 k + 3)/2 <= v i <= bVal (Q i) - v g2`!
  have hpair_must_be_last : ∀ (x1 x2 : Fin (n + 1)), x1 ≠ x2 →
      Q ⟨x1.val, by omega⟩ = Q ⟨x2.val, by omega⟩ →
      (x1.val = n - 1 ∧ x2.val = n) ∨ (x1.val = n ∧ x2.val = n - 1) := by
    intro x1 x2 hne hsame
    -- First establish that ONLY ONE collision exists among `{0..n}` in Q (since every agent in Fin n gets >= 1 big good!).
    let f : Fin (n + 1) → Fin n := fun x => Q ⟨x.val, by omega⟩
    have huniq_coll : ∀ (y1 y2 : Fin (n + 1)), y1 ≠ y2 → f y1 = f y2 →
        (y1 = x1 ∧ y2 = x2) ∨ (y1 = x2 ∧ y2 = x1) := by
      -- Sum of bundle big-good counts over Fin n is n + 1; every agent has count >= 1, and f x1 has count >= 2!
      -- So f x1 has count == 2 and all other agents have count == 1!
      have hge1 : ∀ a : Fin n, (1 : Int) ≤ finSum (fun x : Fin (n + 1) => if f x = a then 1 else 0) := by
        intro a
        rcases hall_have_big a with ⟨g, hgn, hqg⟩
        have h1 := bVal_ge_elem (v := fun (_ : Fin (n + 1)) => (1 : Int)) (fun _ => by omega)
          f a ⟨g.val, by omega⟩ hqg
        simpa [bVal] using h1
      have hge2 : (2 : Int) ≤ finSum (fun x : Fin (n + 1) => if f x = f x1 then 1 else 0) := by
        have := bVal_ge_two_elems (v := fun (_ : Fin (n + 1)) => (1 : Int)) (fun _ => by omega)
          f (f x1) x1 x2 rfl hsame.symm hne
        simpa [bVal] using this
      have htot_f : finSum (fun a : Fin n => finSum (fun x : Fin (n + 1) => if f x = a then (1 : Int) else 0)) =
          (n : Int) + 1 := by
        have := finSum_sum_bundles (fun (_ : Fin (n + 1)) => (1 : Int)) f
        rw [finSum_const] at this
        omega
      have hexact_count : ∀ a : Fin n,
          finSum (fun x : Fin (n + 1) => if f x = a then (1 : Int) else 0) =
          (1 : Int) + (if a = f x1 then 1 else 0) := by
        intro a
        apply Classical.byContradiction
        intro hne_c
        have hlb : ∀ b : Fin n, (1 : Int) + (if b = f x1 then 1 else 0) ≤
            finSum (fun x : Fin (n + 1) => if f x = b then (1 : Int) else 0) := by
          intro b
          by_cases hb : b = f x1
          · subst hb; simp only [↓reduceIte]; exact hge2
          · simp only [hb, ↓reduceIte]; exact hge1 b
        have hstrict : ∀ b : Fin n,
            (1 : Int) + (if b = f x1 then 1 else 0) + (if b = a then 1 else 0) ≤
            finSum (fun x : Fin (n + 1) => if f x = b then (1 : Int) else 0) := by
          intro b
          have := hlb b
          by_cases hb : b = a
          · subst hb; simp only [↓reduceIte]; omega
          · simp only [hb, ↓reduceIte]; omega
        have hsum := finSum_le_finSum hstrict
        rw [finSum_add, finSum_add, finSum_const, finSum_single, finSum_single, htot_f] at hsum
        omega
      intro y1 y2 hyne hysame
      have hfy : f y1 = f x1 := by
        apply Classical.byContradiction
        intro hdiff
        have h2 : (2 : Int) ≤ finSum (fun x : Fin (n + 1) => if f x = f y1 then (1 : Int) else 0) := by
          have := bVal_ge_two_elems (v := fun (_ : Fin (n + 1)) => (1 : Int)) (fun _ => by omega)
            f (f y1) y1 y2 rfl hysame.symm hyne
          simpa [bVal] using this
        have heq := hexact_count (f y1)
        simp only [hdiff, ↓reduceIte, Int.add_zero] at heq
        omega
      -- Now y1, y2, x1, x2 all map to f x1, whose preimage has size 2!
      have hmem : ∀ z : Fin (n + 1), f z = f x1 → z = x1 ∨ z = x2 := by
        intro z hz
        apply Classical.byContradiction
        intro hnot
        have hz1 : z ≠ x1 := fun h => hnot (Or.inl h)
        have hz2 : z ≠ x2 := fun h => hnot (Or.inr h)
        -- 3 distinct elements map to f x1 -> count >= 3, contradicting count == 2!
        have h3 : (3 : Int) ≤ finSum (fun x : Fin (n + 1) => if f x = f x1 then 1 else 0) := by
          have hsum3 : (3 : Int) = finSum (fun x : Fin (n + 1) =>
              (if x = x1 then (1 : Int) else 0) + (if x = x2 then 1 else 0) + (if x = z then 1 else 0)) := by
            rw [finSum_add, finSum_add, finSum_single, finSum_single, finSum_single]; omega
          rw [hsum3]
          apply finSum_le_finSum
          intro x
          by_cases h1 : x = x1
          · subst h1; simp [hne, hz1.symm]
          · by_cases h2 : x = x2
            · rw [h2]
              have hfx2 : f x2 = f x1 := hsame.symm
              have hx21 : x2 ≠ x1 := hne.symm
              simp only [hx21, ↓reduceIte, hz2.symm, hfx2]
              omega
            · by_cases h3' : x = z
              · subst h3'; simp [h1, h2, hz]
              · by_cases hf : f x = f x1 <;> simp [h1, h2, h3', hf]
        have heq := hexact_count (f x1)
        simp only [↓reduceIte] at heq
        omega
      rcases hmem y1 hfy with rfl | rfl
      · rcases hmem y2 (hysame.symm.trans hfy) with rfl | rfl
        · exact False.elim (hyne rfl)
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases hmem y2 (hysame.symm.trans hfy) with rfl | rfl
        · exact Or.inr ⟨rfl, rfl⟩
        · exact False.elim (hyne rfl)
    -- Now prove neither x1 nor x2 can have val < n - 1!
    have hnot_lt : ∀ (xa xb : Fin (n + 1)), xa ≠ xb → f xa = f xb → ¬(xa.val < n - 1) := by
      intro xa xb hne' hsame' hlt
      by_cases hs : isSing ⟨xa.val, by omega⟩
      · have hzero := hsing_exact ⟨xa.val, by omega⟩ hs ⟨xb.val, by omega⟩ hsame'.symm
        exact hne' (Fin.ext (congrArg Fin.val hzero).symm)
      · -- Since xa < n - 1, at least one of {n-1, n} (call it z) is distinct from both xa and xb!
        have hex_z : ∃ z : Fin (n + 1), (z.val = n - 1 ∨ z.val = n) ∧ z ≠ xa ∧ z ≠ xb := by
          by_cases hxb : xb.val = n - 1
          · refine ⟨⟨n, by omega⟩, Or.inr rfl, ?_, ?_⟩
            · intro h; have := congrArg Fin.val h; simp at this; omega
            · intro h; have := congrArg Fin.val h; simp at this; omega
          · refine ⟨⟨n - 1, by omega⟩, Or.inl rfl, ?_, ?_⟩
            · intro h; have := congrArg Fin.val h; simp at this; omega
            · intro h; have := congrArg Fin.val h; simp at this; omega
        rcases hex_z with ⟨z, hz_val, hza, hzb⟩
        -- Because z ∉ {x1, x2} (the unique collision pair!), z is the ONLY big good in bundle `f z`!
        have hz_alone : ∀ w : Fin (n + 1), f w = f z → w = z := by
          intro w hw
          apply Classical.byContradiction
          intro hne_wz
          rcases huniq_coll w z hne_wz hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases huniq_coll xa xb hne' hsame' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hzb rfl
            · exact hza rfl
          · rcases huniq_coll xa xb hne' hsame' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hza rfl
            · exact hzb rfl
        -- Bound bVal v Q (f z) <= v (n - 1) + tailTotal!
        have hbz_le : bVal v Q (f z) ≤ v ⟨n - 1, by omega⟩ + tailTotal := by
          have hvz_le : v ⟨z.val, by omega⟩ ≤ v ⟨n - 1, by omega⟩ := by
            rcases hz_val with hz1 | hz2
            · have : (⟨z.val, by omega⟩ : Fin m) = ⟨n - 1, by omega⟩ := Fin.ext hz1
              rw [this]; exact Int.le_refl _
            · have : (⟨z.val, by omega⟩ : Fin m) = ⟨n, by omega⟩ := Fin.ext hz2
              rw [this, hvn_eq, hvn1_eq]; omega
          have hsplit_z : bVal v Q (f z) ≤ v ⟨z.val, by omega⟩ + tailTotal := by
            unfold bVal; dsimp only [tailTotal]
            have hsingle := finSum_single (⟨z.val, by omega⟩ : Fin m) (v ⟨z.val, by omega⟩)
            rw [← hsingle, ← finSum_add]
            apply finSum_le_finSum
            intro g
            by_cases hgn : n + 1 ≤ g.val
            · have hnez : g ≠ ⟨z.val, by omega⟩ := by
                intro h; have := congrArg Fin.val h; simp at this; rcases hz_val with h1 | h2 <;> omega
              by_cases hqg : Q g = f z <;> simp [hgn, hnez, hqg, hv_nn g]
            · by_cases hqg : Q g = f z
              · have hgz : g = ⟨z.val, by omega⟩ := by
                  have h1 := hz_alone ⟨g.val, by omega⟩ hqg
                  have hv : g.val = z.val := congrArg Fin.val h1
                  exact Fin.ext hv
                have hq_z : Q ⟨z.val, by omega⟩ = f z := rfl
                rw [hgz]; simp [hq_z, show ¬(n + 1 ≤ z.val) by rcases hz_val with h1 | h2 <;> omega]
              · by_cases hgz : g = ⟨z.val, by omega⟩
                · rw [hgz] at hqg; exact False.elim (hqg rfl)
                · simp [hgn, hqg, hgz]
          omega
        -- Meanwhile bundle `f xa` holds xa and xb, so removing xb leaves >= v xa!
        have hne_ab : (⟨xa.val, by omega⟩ : Fin m) ≠ ⟨xb.val, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; exact hne' (Fin.ext hv)
        have hge2 := bVal_ge_two_elems hv_nn Q (f xa) ⟨xa.val, by omega⟩ ⟨xb.val, by omega⟩
          rfl hsame'.symm hne_ab
        have hefx : bVal v Q (f xa) - v ⟨xb.val, by omega⟩ ≤ bVal v Q (f z) :=
          hQ' (f z) (f xa) ⟨xb.val, by omega⟩ hsame'.symm
        have hxa_big := hact_strict_ge ⟨xa.val, by omega⟩ hlt hs
        have hxa_id : (⟨(⟨xa.val, by omega⟩ : Fin n).val, by omega⟩ : Fin m) = ⟨xa.val, by omega⟩ := Fin.ext rfl
        rw [hxa_id] at hxa_big
        rw [hvn1_eq] at hbz_le
        omega
    have h1 := hnot_lt x1 x2 hne hsame
    have h2 := hnot_lt x2 x1 hne.symm hsame.symm
    have hx1 := x1.isLt
    have hx2 := x2.isLt
    have hne_val : x1.val ≠ x2.val := fun h => hne (Fin.ext h)
    omega
  -- STEP 2c: Therefore `π (i : Fin n) := Q ⟨i.val, _⟩` is injective (hence bijective), AND `Q n = π (n - 1)`!
  let π : Fin n → Fin n := fun i => Q ⟨i.val, by omega⟩
  have hπ_inj : ∀ x y : Fin n, π x = π y → x = y := by
    intro x y hxy
    apply Classical.byContradiction
    intro hne
    have hne_xy : (⟨x.val, by omega⟩ : Fin (n + 1)) ≠ ⟨y.val, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; exact hne (Fin.ext hv)
    have hres := hpair_must_be_last ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ hne_xy hxy
    have hx := x.isLt; have hy := y.isLt
    rcases hres with ⟨_, h2⟩ | ⟨h1, _⟩ <;> simp at * <;> omega
  have hπ_surj : ∀ y : Fin n, ∃ x : Fin n, π x = y := by
    intro y
    apply Classical.byContradiction
    intro hmiss
    rcases pigeonhole_fin_map π ⟨y, fun x hx => hmiss ⟨x, hx⟩⟩ with ⟨x1, x2, hne, heq⟩
    exact hne (hπ_inj x1 x2 heq)
  have hQn : Q ⟨n, by omega⟩ = π ⟨n - 1, by omega⟩ := by
    rcases hπ_surj (Q ⟨n, by omega⟩) with ⟨x, hx⟩
    have hne_xn : (⟨x.val, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := by
      intro h; have hv : x.val = n := congrArg Fin.val h; have := x.isLt; omega
    have hres := hpair_must_be_last ⟨x.val, by omega⟩ ⟨n, by omega⟩ hne_xn hx
    have hx_eq : x = ⟨n - 1, by omega⟩ := by
      rcases hres with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Fin.ext h1
      · have hlt := x.isLt; simp at h1; omega
    rw [← hx, hx_eq]
  -- STEP 3: Every tail good `g >= n + 1` ALSO satisfies `Q g = π (P g)`!
  have hQ_all : ∀ g : Fin m, Q g = π (P g) := by
    apply Classical.byContradiction
    intro hnot_all
    -- Find the FIRST (minimum index) good `g*` where `Q g* ≠ π (P g*)`!
    have hex_bad : ∃ g : Fin m, Q g ≠ π (P g) := by
      apply Classical.byContradiction; intro hno; exact hnot_all (fun g =>
        Classical.byContradiction (fun hne => hno ⟨g, hne⟩))
    have hmin_bad : ∃ gstar : Fin m, Q gstar ≠ π (P gstar) ∧
        ∀ g : Fin m, g.val < gstar.val → Q g = π (P g) := by
      let R : Nat → Prop := fun t => ∃ ht : t < m, Q ⟨t, ht⟩ ≠ π (P ⟨t, ht⟩)
      have aux : ∀ r, R r → ∃ t, R t ∧ ∀ t' < t, ¬R t' := by
        intro r
        induction r using Nat.strongRecOn with
        | ind r ih =>
          intro hr
          by_cases hsm : ∃ t' < r, R t'
          · rcases hsm with ⟨t', ht'r, hRt'⟩; exact ih t' ht'r hRt'
          · exact ⟨r, hr, fun t' ht' hR => hsm ⟨t', ht', hR⟩⟩
      rcases hex_bad with ⟨g, hg⟩
      rcases aux g.val ⟨g.isLt, hg⟩ with ⟨t, ⟨ht, hne⟩, hmint⟩
      refine ⟨⟨t, ht⟩, hne, ?_⟩
      intro g' hg'
      apply Classical.byContradiction
      intro hne'
      exact hmint g'.val hg' ⟨g'.isLt, hne'⟩
    rcases hmin_bad with ⟨gstar, hgst_ne, hgst_min⟩
    -- Notice gstar.val >= n + 1 (because for g < n, P g = g so Q g = π g = π (P g); and for g = n, P n = n - 1 so Q n = π (n - 1) = π (P n))!
    have hgst_tail : n + 1 ≤ gstar.val := by
      apply Classical.byContradiction
      intro hlt
      by_cases hgn : gstar.val < n
      · have hpg := hP.1 ⟨gstar.val, hgn⟩
        have hc : (⟨gstar.val, by omega⟩ : Fin m) = gstar := Fin.ext rfl
        rw [hc] at hpg
        have hqg : Q gstar = π (P gstar) := by
          rw [hpg]
        exact hgst_ne hqg
      · have hval_n : gstar.val = n := by omega
        have hgeq : gstar = ⟨n, by omega⟩ := Fin.ext hval_n
        rw [hgeq, hP.2.1] at hgst_ne
        exact hgst_ne hQn
    -- Let `a := P gstar` and `b` be the preimage of `Q gstar` under `π` (so `Q gstar = π b` and `b ≠ a`)!
    let a : Fin n := P gstar
    rcases hπ_surj (Q gstar) with ⟨b, hb_eq⟩
    have hba : b ≠ a := fun h => hgst_ne (by rw [← hb_eq, h])
    -- Neither a nor b is a singleton in P:
    --   a has tail good gstar -> tailSum a > 0 -> ¬isSing a;
    --   π b = Q gstar with gstar >= n + 1 -> if isSing b, hsing_exact forces gstar = b < n - 1, contradiction!
    have ha_ns : ¬isSing a := by
      intro hsa
      have := hsing_only_good gstar hsa
      have := a.isLt
      omega
    have hb_ns : ¬isSing b := by
      intro hsb
      have := hsing_exact b hsb gstar hb_eq.symm
      have := congrArg Fin.val this; simp at this; omega
    -- Therefore in P, BOTH bundles `a` and `b` have exact value `V`!
    have hPa_V : bVal v P a = V := by rw [bVal_base3_P n m hn hm P hP a, ite_eq_right ha_ns]
    have hPb_V : bVal v P b = V := by rw [bVal_base3_P n m hn hm P hP b, ite_eq_right hb_ns]
    -- Compare `bVal v Q (π b) - bVal v P b` and `bVal v P a - bVal v Q (π a)`!
    -- For every good g < gstar: `Q g = π (P g)`, so `Q g = π i ↔ P g = i`!
    -- At `g = gstar`: `gstar` is IN `Q⁻¹(π b)` and NOT in `P⁻¹(b)`; and IN `P⁻¹(a)` and NOT in `Q⁻¹(π a)`!
    -- And `v gstar = pow3 (m - 1 - gstar.val)`!
    have hvgst : v gstar = pow3 (m - 1 - gstar.val) := by
      dsimp only [v]; unfold base3Val
      simp only [show ¬(gstar.val < n - 1) by omega, show ¬(gstar.val = n - 1) by omega,
                 show ¬(gstar.val = n) by omega, ↓reduceDIte, ↓reduceIte]
    let remSum : Int := finSum (fun g : Fin m => if gstar.val + 1 ≤ g.val then pow3 (m - 1 - g.val) else 0)
    have hrem_geo : 2 * remSum = pow3 (m - 1 - gstar.val) - 1 := by
      have h := two_mul_tail_pow3 m (gstar.val + 1) (by have := gstar.isLt; omega)
      have hsub : m - (gstar.val + 1) = m - 1 - gstar.val := by omega
      rw [hsub] at h
      exact h
    -- Lower bound: bVal v Q (π b) - V >= v gstar - remSum!
    have hb_gain : v gstar - remSum ≤ bVal v Q (π b) - V := by
      rw [← hPb_V]
      unfold bVal; dsimp only [remSum]
      rw [← finSum_sub, ← finSum_single gstar (v gstar), ← finSum_sub]
      apply finSum_le_finSum
      intro g
      by_cases hlt : g.val < gstar.val
      · have hq := hgst_min g hlt
        have hiff : Q g = π b ↔ P g = b := by rw [hq]; exact ⟨hπ_inj _ _, fun h => by rw [h]⟩
        have hne_g : g ≠ gstar := fun h => by subst h; omega
        have hnot_ge : ¬(gstar.val + 1 ≤ g.val) := by omega
        by_cases hp : P g = b
        · simp [hp, hiff.mpr hp, hne_g, hnot_ge]
        · have hnq : Q g ≠ π b := fun h => hp (hiff.mp h)
          simp [hp, hnq, hne_g, hnot_ge]
      · by_cases heq : g = gstar
        · subst heq
          have hpb_ne : P g ≠ b := fun h => hba h.symm
          simp [hb_eq.symm, hpb_ne, show ¬(g.val + 1 ≤ g.val) by omega]
        · have hge1 : gstar.val + 1 ≤ g.val := by
            have hne_v : g.val ≠ gstar.val := fun h => heq (Fin.ext h)
            omega
          have hvg : v g = pow3 (m - 1 - g.val) := by
            dsimp only [v]; unfold base3Val
            simp only [show ¬(g.val < n - 1) by omega, show ¬(g.val = n - 1) by omega,
                       show ¬(g.val = n) by omega, ↓reduceDIte, ↓reduceIte]
          have hpos := pow3_pos (m - 1 - g.val)
          simp only [heq, hge1, ↓reduceIte, Int.zero_sub]
          by_cases hq : Q g = π b <;> by_cases hp : P g = b <;> simp [hq, hp, hvg] <;> omega
    -- Lower bound: V - bVal v Q (π a) >= v gstar - remSum!
    have ha_loss : v gstar - remSum ≤ V - bVal v Q (π a) := by
      rw [← hPa_V]
      unfold bVal; dsimp only [remSum]
      rw [← finSum_sub, ← finSum_single gstar (v gstar), ← finSum_sub]
      apply finSum_le_finSum
      intro g
      by_cases hlt : g.val < gstar.val
      · have hq := hgst_min g hlt
        have hiff : Q g = π a ↔ P g = a := by rw [hq]; exact ⟨hπ_inj _ _, fun h => by rw [h]⟩
        have hne_g : g ≠ gstar := fun h => by subst h; omega
        have hnot_ge : ¬(gstar.val + 1 ≤ g.val) := by omega
        by_cases hp : P g = a
        · simp [hp, hiff.mpr hp, hne_g, hnot_ge]
        · have hnq : Q g ≠ π a := fun h => hp (hiff.mp h)
          simp [hp, hnq, hne_g, hnot_ge]
      · by_cases heq : g = gstar
        · subst heq
          simp [a, hgst_ne, show ¬(g.val + 1 ≤ g.val) by omega]
        · have hge1 : gstar.val + 1 ≤ g.val := by
            have hne_v : g.val ≠ gstar.val := fun h => heq (Fin.ext h)
            omega
          have hvg : v g = pow3 (m - 1 - g.val) := by
            dsimp only [v]; unfold base3Val
            simp only [show ¬(g.val < n - 1) by omega, show ¬(g.val = n - 1) by omega,
                       show ¬(g.val = n) by omega, ↓reduceDIte, ↓reduceIte]
          have hpos := pow3_pos (m - 1 - g.val)
          simp only [heq, hge1, ↓reduceIte, Int.zero_sub]
          by_cases hq : Q g = π a <;> by_cases hp : P g = a <;> simp [hq, hp, hvg] <;> omega
    -- Now apply EFX0 of Q on agent `π a` against bundle `π b` removing `gstar` (`Q gstar = π b`)!
    have hefx_ab : bVal v Q (π b) - v gstar ≤ bVal v Q (π a) := hQ (π a) (π b) gstar hb_eq.symm
    -- Combining: bVal Q (π b) - v gstar - bVal Q (π a) >= v gstar - 2 * remSum = 1 > 0!
    rw [hvgst] at hb_gain ha_loss hefx_ab
    omega
  exact ⟨π, hπ_inj, hπ_surj, hQ_all⟩


/-! ## Section 3: Generic Real-Like Valuation Structure (`OrderedRingVal α`) -/

/-- Totally ordered commutative additive group with positive unit `one` and
    strictly order-preserving additive integer embedding `zmul : Int → α`.
    Simultaneously models `Int`, `Rat`, and the real numbers `ℝ`. -/
class OrderedRingVal (α : Type) where
  zero : α
  one : α
  add : α → α → α
  sub : α → α → α
  le : α → α → Prop
  zmul : Int → α
  decLe : DecidableRel le
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  sub_add_cancel : ∀ a b, sub (add a b) b = a
  add_sub_cancel : ∀ a b, add (sub a b) b = a
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  le_of_add_le_add_left : ∀ {a b c}, le (add c a) (add c b) → le a b
  zmul_zero : zmul 0 = zero
  zmul_one : zmul 1 = one
  zmul_add : ∀ a b, zmul (a + b) = add (zmul a) (zmul b)
  zmul_le_iff : ∀ a b, le (zmul a) (zmul b) ↔ a ≤ b

/-- Non-vacuity witness: `Int` satisfies `OrderedRingVal`. -/
instance : OrderedRingVal Int where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  le := (· ≤ ·)
  zmul := id
  decLe := inferInstance
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  add_zero := Int.add_zero
  sub_add_cancel := Int.add_sub_cancel
  add_sub_cancel := Int.sub_add_cancel
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  le_total := Int.le_total
  add_le_add_left := fun h c => Int.add_le_add_left h c
  le_of_add_le_add_left := fun h => Int.le_of_add_le_add_left h
  zmul_zero := rfl
  zmul_one := rfl
  zmul_add := fun _ _ => rfl
  zmul_le_iff := fun _ _ => Iff.rfl

section RealTheory

variable {α : Type} [O : OrderedRingVal α]

local infixl:65 " ⊞ " => OrderedRingVal.add
local infixl:65 " ⊟ " => OrderedRingVal.sub
local infix:50 " ≼ " => OrderedRingVal.le

def ltR (a b : α) : Prop := (a ≼ b) ∧ a ≠ b

local infix:50 " ≺ " => ltR

theorem zero_add_R (a : α) : O.zero ⊞ a = a := by
  rw [O.add_comm, O.add_zero]

theorem add_le_add_right_R {a b : α} (h : a ≼ b) (c : α) : (a ⊞ c) ≼ (b ⊞ c) := by
  rw [O.add_comm a c, O.add_comm b c]
  exact O.add_le_add_left h c

theorem add_le_add_R {a b c d : α} (h1 : a ≼ b) (h2 : c ≼ d) : (a ⊞ c) ≼ (b ⊞ d) :=
  O.le_trans (add_le_add_right_R h1 c) (O.add_le_add_left h2 b)

theorem sub_le_iff_R {a b c : α} : (a ⊟ b) ≼ c ↔ a ≼ (c ⊞ b) := by
  constructor
  · intro h
    have h1 := add_le_add_right_R h b
    rwa [O.add_sub_cancel] at h1
  · intro h
    have h1 : ((a ⊟ b) ⊞ b) ≼ (c ⊞ b) := by rwa [O.add_sub_cancel]
    rw [O.add_comm (a ⊟ b) b, O.add_comm c b] at h1
    exact O.le_of_add_le_add_left h1

theorem sub_self_R (a : α) : a ⊟ a = O.zero := by
  have h : a ⊟ a = (O.zero ⊞ a) ⊟ a := by rw [zero_add_R]
  rw [h, O.sub_add_cancel]

theorem sub_le_sub_right_R {a b : α} (h : a ≼ b) (c : α) : (a ⊟ c) ≼ (b ⊟ c) := by
  rw [sub_le_iff_R, O.add_sub_cancel]; exact h

theorem sub_le_sub_left_R {a b : α} (h : a ≼ b) (c : α) : (c ⊟ b) ≼ (c ⊟ a) := by
  rw [sub_le_iff_R]
  have h1 : ((c ⊟ a) ⊞ a) ≼ ((c ⊟ a) ⊞ b) := O.add_le_add_left h (c ⊟ a)
  rwa [O.add_sub_cancel] at h1

theorem le_add_of_nonneg_right_R {a b : α} (hb : O.zero ≼ b) : a ≼ (a ⊞ b) := by
  have h := O.add_le_add_left hb a
  rwa [O.add_zero] at h

theorem le_add_of_nonneg_left_R {a b : α} (ha : O.zero ≼ a) : b ≼ (a ⊞ b) := by
  rw [O.add_comm]; exact le_add_of_nonneg_right_R ha

theorem sub_nonneg_of_le_R {a b : α} (h : b ≼ a) : O.zero ≼ (a ⊟ b) := by
  have h1 : (O.zero ⊞ b) ≼ ((a ⊟ b) ⊞ b) := by rw [zero_add_R, O.add_sub_cancel]; exact h
  rw [O.add_comm O.zero b, O.add_comm (a ⊟ b) b] at h1
  exact O.le_of_add_le_add_left h1

theorem lt_of_lt_of_le_R {a b c : α} (h1 : a ≺ b) (h2 : b ≼ c) : a ≺ c := by
  refine ⟨O.le_trans h1.1 h2, ?_⟩
  intro heq; subst heq
  exact h1.2 (O.le_antisymm h1.1 h2)

theorem lt_of_le_of_lt_R {a b c : α} (h1 : a ≼ b) (h2 : b ≺ c) : a ≺ c := by
  refine ⟨O.le_trans h1 h2.1, ?_⟩
  intro heq; subst heq
  exact h2.2 (O.le_antisymm h2.1 h1)

theorem not_le_of_lt_R {a b : α} (h : a ≺ b) : ¬(b ≼ a) := by
  intro hba
  exact h.2 (O.le_antisymm h.1 hba)

theorem zmul_sub_R (a b : Int) : O.zmul (a - b) = O.zmul a ⊟ O.zmul b := by
  have h1 : O.zmul ((a - b) + b) = O.zmul (a - b) ⊞ O.zmul b := O.zmul_add (a - b) b
  have h2 : (a - b) + b = a := Int.sub_add_cancel a b
  rw [h2] at h1
  rw [h1, O.sub_add_cancel]

theorem zmul_lt_iff_R (a b : Int) : (O.zmul a ≺ O.zmul b) ↔ a < b := by
  constructor
  · intro ⟨hle, hne⟩
    have h1 : a ≤ b := (O.zmul_le_iff a b).mp hle
    have h2 : a ≠ b := fun h => hne (by rw [h])
    omega
  · intro hlt
    refine ⟨(O.zmul_le_iff a b).mpr (by omega), ?_⟩
    intro heq
    have hba : b ≤ a := (O.zmul_le_iff b a).mp (by rw [heq]; exact O.le_refl _)
    omega

/-- Finite sum over `Fin m` in generic `OrderedRingVal α`. -/
def finSumR : {m : Nat} → (Fin m → α) → α
  | 0, _ => O.zero
  | _ + 1, f => finSumR (fun i => f i.castSucc) ⊞ f ⟨_, Nat.lt_succ_self _⟩

theorem finSumR_nonneg {m : Nat} {f : Fin m → α} (hf : ∀ x, O.zero ≼ f x) :
    O.zero ≼ finSumR f := by
  induction m with
  | zero => exact O.le_refl O.zero
  | succ k ih =>
    unfold finSumR
    have h1 := ih (fun x => hf x.castSucc)
    have h2 := hf ⟨k, Nat.lt_succ_self k⟩
    have h3 := add_le_add_R h1 h2
    rwa [O.add_zero] at h3

theorem finSumR_le {m : Nat} {f g : Fin m → α} (h : ∀ x, f x ≼ g x) :
    finSumR f ≼ finSumR g := by
  induction m with
  | zero => exact O.le_refl O.zero
  | succ k ih =>
    unfold finSumR
    exact add_le_add_R (ih (fun x => h x.castSucc)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem finSumR_add {m : Nat} (f g : Fin m → α) :
    finSumR (fun x => f x ⊞ g x) = finSumR f ⊞ finSumR g := by
  induction m with
  | zero => simp [finSumR, O.add_zero]
  | succ k ih =>
    unfold finSumR
    dsimp only
    rw [ih]
    let A := finSumR (fun i : Fin k => f i.castSucc)
    let B := finSumR (fun i : Fin k => g i.castSucc)
    let c := f ⟨k, Nat.lt_succ_self k⟩
    let d := g ⟨k, Nat.lt_succ_self k⟩
    change (A ⊞ B) ⊞ (c ⊞ d) = (A ⊞ c) ⊞ (B ⊞ d)
    rw [O.add_assoc A B (c ⊞ d), ← O.add_assoc B c d, O.add_comm B c,
        O.add_assoc c B d, ← O.add_assoc A c (B ⊞ d)]

theorem finSumR_zero {m : Nat} : finSumR (fun (_ : Fin m) => O.zero) = O.zero := by
  induction m with
  | zero => rfl
  | succ k ih => unfold finSumR; rw [ih, O.add_zero]

theorem finSumR_congr {m : Nat} {f g : Fin m → α} (h : ∀ x, f x = g x) :
    finSumR f = finSumR g := by
  induction m with
  | zero => rfl
  | succ k ih => unfold finSumR; rw [ih (fun x => h x.castSucc), h]

theorem finSumR_single {m : Nat} (a : Fin m) (val : α) :
    finSumR (fun x : Fin m => if x = a then val else O.zero) = val := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    unfold finSumR
    by_cases ha : a = ⟨k, Nat.lt_succ_self k⟩
    · subst ha
      have hzero : ∀ x : Fin k, (if x.castSucc = ⟨k, Nat.lt_succ_self k⟩ then val else O.zero) = O.zero := by
        intro x
        have hne : x.castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        simp [hne]
      rw [finSumR_congr hzero, finSumR_zero, zero_add_R]
      simp
    · have hlt : a.val < k := by
        have := a.isLt; have hne : a.val ≠ k := fun heq => ha (Fin.ext heq); omega
      let a' : Fin k := ⟨a.val, hlt⟩
      have hcast : a'.castSucc = a := Fin.ext rfl
      have h1 : ∀ x : Fin k, (if x.castSucc = a then val else O.zero) =
          (if x = a' then val else O.zero) := by
        intro x
        by_cases hx : x = a'
        · subst hx; simp [hcast]
        · have hne : x.castSucc ≠ a := by
            intro heq; apply hx; have hv := congrArg Fin.val heq; exact Fin.ext hv
          simp [hx, hne]
      have hne_last : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a := fun h => ha h.symm
      rw [finSumR_congr h1, ih a']
      simp [hne_last, O.add_zero]

theorem finSumR_zmul {m : Nat} (f : Fin m → Int) :
    finSumR (fun x => O.zmul (f x)) = O.zmul (finSum f) := by
  induction m with
  | zero => exact O.zmul_zero.symm
  | succ k ih =>
    unfold finSumR finSum
    dsimp only
    rw [ih (fun i => f i.castSucc), ← O.zmul_add]

/-- Bundle value in generic `OrderedRingVal α`. -/
def bValR {n m : Nat} (v : Fin m → α) (owner : OwnerMap n m) (i : Fin n) : α :=
  finSumR (fun g : Fin m => if owner g = i then v g else O.zero)

/-- Literal EFX0 in generic `OrderedRingVal α` (zero-tolerant, empty-bundle tolerant). -/
def IsIdentEFX0R {n m : Nat} (v : Fin m → α) (owner : OwnerMap n m) : Prop :=
  ∀ i j : Fin n, ∀ g : Fin m, owner g = j → (bValR v owner j ⊟ v g) ≼ bValR v owner i

/-- Strictly decreasing positive valuation in `OrderedRingVal α`. -/
def StrictlyDecreasingPosR {m : Nat} (v : Fin m → α) : Prop :=
  (∀ g : Fin m, O.zero ≺ v g) ∧ (∀ a b : Fin m, a.val < b.val → v b ≺ v a)

/-- Agent-permutation equivalence of two allocations. -/
def AgentPermEquiv {n m : Nat} (P Q : OwnerMap n m) : Prop :=
  ∃ π : Fin n → Fin n, (∀ x y, π x = π y → x = y) ∧ (∀ y, ∃ x, π x = y) ∧ (∀ g, Q g = π (P g))

theorem agentPermEquiv_refl {n m : Nat} (P : OwnerMap n m) : AgentPermEquiv P P :=
  ⟨id, fun _ _ h => h, fun y => ⟨y, rfl⟩, fun _ => rfl⟩

theorem agentPermEquiv_symm {n m : Nat} {P Q : OwnerMap n m} (h : AgentPermEquiv P Q) :
    AgentPermEquiv Q P := by
  rcases h with ⟨π, hinj, hsurj, hmap⟩
  let inv : Fin n → Fin n := fun y => Classical.choose (hsurj y)
  have hinv : ∀ y, π (inv y) = y := fun y => Classical.choose_spec (hsurj y)
  refine ⟨inv, ?_, ?_, ?_⟩
  · intro x y hxy
    have h1 := congrArg π hxy
    rw [hinv x, hinv y] at h1
    exact h1
  · intro x
    refine ⟨π x, hinj _ _ (hinv (π x))⟩
  · intro g
    rw [hmap g]
    exact (hinj _ _ (hinv (π (P g)))).symm

theorem agentPermEquiv_trans {n m : Nat} {P Q R : OwnerMap n m}
    (h1 : AgentPermEquiv P Q) (h2 : AgentPermEquiv Q R) : AgentPermEquiv P R := by
  rcases h1 with ⟨π1, hinj1, hsurj1, hmap1⟩
  rcases h2 with ⟨π2, hinj2, hsurj2, hmap2⟩
  refine ⟨fun x => π2 (π1 x), fun x y h => hinj1 _ _ (hinj2 _ _ h), ?_, fun g => by rw [hmap2, hmap1]⟩
  intro z
  rcases hsurj2 z with ⟨y, hy⟩
  rcases hsurj1 y with ⟨x, hx⟩
  exact ⟨x, by dsimp only; rw [hx, hy]⟩

theorem bValR_zmul {n m : Nat} (v : Fin m → Int) (owner : OwnerMap n m) (i : Fin n) :
    bValR (fun g => O.zmul (v g)) owner i = O.zmul (bVal v owner i) := by
  unfold bValR bVal
  rw [← finSumR_zmul]
  apply finSumR_congr
  intro g
  by_cases h : owner g = i
  · simp [h]
  · simp [h, O.zmul_zero]

theorem isIdentEFX0R_zmul_iff {n m : Nat} (v : Fin m → Int) (owner : OwnerMap n m) :
    IsIdentEFX0R (fun g => O.zmul (v g)) owner ↔ IsIdentEFX0 v owner := by
  unfold IsIdentEFX0R IsIdentEFX0
  constructor
  · intro h i j g hg
    have h1 := h i j g hg
    rw [bValR_zmul, bValR_zmul, ← zmul_sub_R] at h1
    exact (O.zmul_le_iff _ _).mp h1
  · intro h i j g hg
    rw [bValR_zmul, bValR_zmul, ← zmul_sub_R]
    exact (O.zmul_le_iff _ _).mpr (h i j g hg)

/-- Embedded base-3 forcing valuation inside ANY `OrderedRingVal α` (e.g. `ℝ`). -/
def base3ValR (α : Type) [O : OrderedRingVal α] (n m : Nat) (hn : 2 ≤ n) (P : OwnerMap n m) :
    Fin m → α :=
  fun g => O.zmul (base3Val n m hn P g)

/-- **Theorem 3.1 (Real-Like Base-3 Unique Forcing)**:
    For ANY `OrderedRingVal α` (including `Int`, `Rat`, `ℝ`), ANY `n ≥ 2, m ≥ n + 1`,
    and ANY `P ∈ InLPTFamily n m`:
    `base3ValR α n m hn P` is strictly decreasing positive in `α`, admits `P` as EFX0,
    and UNIQUELY forces `P` up to agent permutation! -/
theorem base3_unique_forcing_real (α : Type) [O : OrderedRingVal α]
    (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m)
    (P : OwnerMap n m) (hP : InLPTFamily n m hn hm P) :
    StrictlyDecreasingPosR (base3ValR α n m hn P) ∧
    IsIdentEFX0R (base3ValR α n m hn P) P ∧
    (∀ Q : OwnerMap n m, IsIdentEFX0R (base3ValR α n m hn P) Q → AgentPermEquiv P Q) := by
  have hdec := base3Val_strictly_decreasing n m hn hm P hP
  have hefx := base3Val_P_is_efx0 n m hn hm P hP
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun g => ?_, fun a b hab => ?_⟩
    · dsimp only [base3ValR]
      rw [← O.zmul_zero]
      exact (zmul_lt_iff_R 0 _).mpr (hdec.1 g)
    · dsimp only [base3ValR]
      exact (zmul_lt_iff_R _ _).mpr (hdec.2 a b hab)
  · exact (isIdentEFX0R_zmul_iff _ P).mpr hefx
  · intro Q hQ
    exact base3_unique_forcing_general n m hn hm P hP Q ((isIdentEFX0R_zmul_iff _ Q).mp hQ)

/-! ## Section 4: Real-Valuation LPT Upper Bound (`lpt_upper_bound_real`) -/

private def argMinBundleR {n : Nat} (hn : 0 < n) (f : Fin n → α) : Fin n :=
  let rec go : (k : Nat) → (hk : k < n) → Fin n
    | 0, hk => ⟨0, hk⟩
    | k + 1, hk =>
      let prev := go k (by omega)
      match O.decLe (f ⟨k + 1, hk⟩) (f prev) with
      | isTrue _ => ⟨k + 1, hk⟩
      | isFalse _ => prev
  go (n - 1) (by omega)

private theorem argMinBundleR_le {n : Nat} (hn : 0 < n) (f : Fin n → α) (i : Fin n) :
    f (argMinBundleR hn f) ≼ f i := by
  have aux : ∀ (k : Nat) (hk : k < n) (i : Fin n), i.val ≤ k →
      f (argMinBundleR.go f k hk) ≼ f i := by
    intro k
    induction k with
    | zero =>
      intro hk i hi
      have h0 : i = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
      subst h0; exact O.le_refl _
    | succ r ih =>
      intro hk i hi
      unfold argMinBundleR.go
      dsimp only
      cases O.decLe (f ⟨r + 1, hk⟩) (f (argMinBundleR.go f r (by omega))) with
      | isTrue hcmp =>
        dsimp only
        by_cases hlast : i.val = r + 1
        · rw [show i = ⟨r + 1, hk⟩ from Fin.ext hlast]; exact O.le_refl _
        · exact O.le_trans hcmp (ih (by omega) i (by omega))
      | isFalse hcmp =>
        dsimp only
        by_cases hlast : i.val = r + 1
        · rw [show i = ⟨r + 1, hk⟩ from Fin.ext hlast]
          rcases O.le_total (f ⟨r + 1, hk⟩) (f (argMinBundleR.go f r (by omega))) with hle | hge
          · exact False.elim (hcmp hle)
          · exact hge
        · exact ih (by omega) i (by omega)
  exact aux (n - 1) (by omega) i (by have := i.isLt; omega)

private theorem bValR_ge_elem {n m : Nat} {v : Fin m → α} (hv : ∀ g, O.zero ≼ v g)
    (owner : OwnerMap n m) (i : Fin n) (g : Fin m) (hg : owner g = i) :
    v g ≼ bValR v owner i := by
  unfold bValR
  rw [← finSumR_single g (v g)]
  apply finSumR_le
  intro x
  by_cases hx : x = g
  · subst hx; simp [hg]; exact O.le_refl _
  · by_cases hown : owner x = i
    · simp [hx, hown, hv x]
    · simp [hx, hown]; exact O.le_refl _

private theorem lpt_prefix_construct_real (n : Nat) (hn : 2 ≤ n) (t : Nat) (ht : n + 1 ≤ t)
    (v : Fin t → α) (hv : StrictlyDecreasingPosR v) :
    ∃ owner : OwnerMap n t,
      IsIdentEFX0R v owner ∧
      InLPTFamily n t hn ht owner := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hbase : k = n
    · subst k
      let owner : OwnerMap n (n + 1) := fun g =>
        if h : g.val < n then ⟨g.val, h⟩ else ⟨n - 1, by omega⟩
      have hval_lt : ∀ i : Fin n, i.val < n - 1 → bValR v owner i = v ⟨i.val, by omega⟩ := by
        intro i hi
        unfold bValR
        have h1 : ∀ g : Fin (n + 1), (if owner g = i then v g else O.zero) =
            (if g = ⟨i.val, by omega⟩ then v ⟨i.val, by omega⟩ else O.zero) := by
          intro g
          by_cases hg : g = ⟨i.val, by omega⟩
          · subst hg; simp only [↓reduceIte, owner, i.isLt, ↓reduceDIte]
          · have hne : owner g ≠ i := by
              unfold owner
              by_cases hgn : g.val < n
              · rw [dite_eq_left hgn]; intro heq; have hv := congrArg Fin.val heq; exact hg (Fin.ext hv)
              · rw [dite_eq_right hgn]; intro heq; have := congrArg Fin.val heq; simp at this; omega
            simp [hg, hne]
        rw [finSumR_congr h1, finSumR_single]
      have hval_last : bValR v owner ⟨n - 1, by omega⟩ =
          v ⟨n - 1, by omega⟩ ⊞ v ⟨n, by omega⟩ := by
        unfold bValR
        have h1 : ∀ g : Fin (n + 1), (if owner g = ⟨n - 1, by omega⟩ then v g else O.zero) =
            (if g = ⟨n - 1, by omega⟩ then v ⟨n - 1, by omega⟩ else O.zero) ⊞
            (if g = ⟨n, by omega⟩ then v ⟨n, by omega⟩ else O.zero) := by
          intro g
          by_cases hg1 : g = ⟨n - 1, by omega⟩
          · subst hg1
            have hlt : n - 1 < n := by omega
            have hne : (⟨n - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp [owner, hlt, hne, O.add_zero]
          · by_cases hg2 : g = ⟨n, by omega⟩
            · subst hg2
              have hnot : ¬(n < n) := by omega
              simp [owner, hnot, hg1, zero_add_R]
            · have hne : owner g ≠ ⟨n - 1, by omega⟩ := by
                unfold owner
                by_cases hgn : g.val < n
                · rw [dite_eq_left hgn]; intro heq; have hv := congrArg Fin.val heq; exact hg1 (Fin.ext hv)
                · have hge : g.val = n := by have := g.isLt; omega
                  exact False.elim (hg2 (Fin.ext hge))
              simp [hg1, hg2, hne, O.add_zero]
        rw [finSumR_congr h1, finSumR_add, finSumR_single, finSumR_single]
      refine ⟨owner, ?_, ?_⟩
      · intro i j g hg
        by_cases hj : j.val < n - 1
        · have hg_eq : g = ⟨j.val, by omega⟩ := by
            unfold owner at hg
            by_cases hgn : g.val < n
            · rw [dite_eq_left hgn] at hg; have hv := congrArg Fin.val hg; exact Fin.ext hv
            · rw [dite_eq_right hgn] at hg; have := congrArg Fin.val hg; simp at this; omega
          rw [hval_lt j hj, hg_eq, sub_self_R]
          apply finSumR_nonneg; intro x
          by_cases hx : owner x = i
          · simp [hx, (hv.1 x).1]
          · simp [hx]; exact O.le_refl _
        · have hjv : j.val = n - 1 := by have := j.isLt; omega
          have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext hjv
          rw [hj_eq] at hg ⊢
          rw [hval_last]
          have hg_cases : g = ⟨n - 1, by omega⟩ ∨ g = ⟨n, by omega⟩ := by
            unfold owner at hg
            by_cases hgn : g.val < n
            · rw [dite_eq_left hgn] at hg; have hv := congrArg Fin.val hg; exact Or.inl (Fin.ext hv)
            · exact Or.inr (Fin.ext (by dsimp only; have := g.isLt; omega))
          have hbi_ge : v ⟨n - 1, by omega⟩ ≼ bValR v owner i := by
            by_cases hi : i.val < n - 1
            · rw [hval_lt i hi]
              exact (hv.2 ⟨i.val, by omega⟩ ⟨n - 1, by omega⟩ (by simp; omega)).1
            · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.isLt; omega)
              rw [hi_eq, hval_last]
              exact le_add_of_nonneg_right_R (hv.1 ⟨n, by omega⟩).1
          rcases hg_cases with hg1 | hg2
          · rw [hg1, O.add_comm, O.sub_add_cancel]
            exact O.le_trans (hv.2 ⟨n - 1, by omega⟩ ⟨n, by omega⟩ (by dsimp only; omega)).1 hbi_ge
          · rw [hg2, O.sub_add_cancel]; exact hbi_ge
      · refine ⟨?_, ?_, ?_⟩
        · intro i; unfold owner; dsimp only; rw [dite_eq_left i.isLt]
        · unfold owner; dsimp only; rw [dite_eq_right (show ¬(n < n) by omega)]
        · intro i j _ _ g hg; have := g.isLt; omega
    · have hk : n + 1 ≤ k := by omega
      let v_pre : Fin k → α := fun g => v g.castSucc
      have hv_pre : StrictlyDecreasingPosR v_pre :=
        ⟨fun g => hv.1 g.castSucc, fun a b hab => hv.2 a.castSucc b.castSucc hab⟩
      rcases ih hk v_pre hv_pre with ⟨own_pre, hefx_pre, hlpt_pre⟩
      let bstar : Fin n := argMinBundleR (by omega) (bValR v_pre own_pre)
      let owner : OwnerMap n (k + 1) := fun g =>
        if h : g.val < k then own_pre ⟨g.val, h⟩ else bstar
      have hbval_eq : ∀ i : Fin n,
          bValR v owner i = bValR v_pre own_pre i ⊞ (if bstar = i then v ⟨k, Nat.lt_succ_self k⟩ else O.zero) := by
        intro i
        have h1 : ∀ g : Fin k, (if owner g.castSucc = i then v g.castSucc else O.zero) =
            (if own_pre g = i then v_pre g else O.zero) := by
          intro g
          have hg : owner g.castSucc = own_pre g := by
            unfold owner; simp only [Fin.val_castSucc, g.isLt, ↓reduceDIte]
          rw [hg]
        have h2 : owner ⟨k, Nat.lt_succ_self k⟩ = bstar := by
          unfold owner; dsimp only; rw [dite_eq_right (show ¬(k < k) by omega)]
        change finSumR (fun g : Fin k => if owner g.castSucc = i then v g.castSucc else O.zero) ⊞
               (if owner ⟨k, Nat.lt_succ_self k⟩ = i then v ⟨k, Nat.lt_succ_self k⟩ else O.zero) = _
        rw [finSumR_congr h1, h2]
        rfl
      have hbval_ge_pre : ∀ i : Fin n, bValR v_pre own_pre i ≼ bValR v owner i := by
        intro i; rw [hbval_eq i]
        by_cases hbi : bstar = i
        · simp only [hbi, ↓reduceIte]; exact le_add_of_nonneg_right_R (hv.1 _).1
        · simp only [hbi, ↓reduceIte, O.add_zero]; exact O.le_refl _
      refine ⟨owner, ?_, ?_⟩
      · intro i j g hg
        by_cases hjb : j = bstar
        · subst hjb
          have hbj : bValR v owner bstar = bValR v_pre own_pre bstar ⊞ v ⟨k, Nat.lt_succ_self k⟩ := by
            rw [hbval_eq bstar]; simp
          rw [hbj]
          have hmin : bValR v_pre own_pre bstar ≼ bValR v_pre own_pre i :=
            argMinBundleR_le (by omega) (bValR v_pre own_pre) i
          have hle_vg : v ⟨k, Nat.lt_succ_self k⟩ ≼ v g := by
            by_cases hgk : g.val < k
            · exact (hv.2 g ⟨k, Nat.lt_succ_self k⟩ hgk).1
            · have heq : g = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; have := g.isLt; omega)
              rw [heq]; exact O.le_refl _
          have hstep1 : (bValR v_pre own_pre bstar ⊞ v ⟨k, Nat.lt_succ_self k⟩) ⊟ v g ≼ bValR v_pre own_pre bstar := by
            rw [sub_le_iff_R]; exact O.add_le_add_left hle_vg _
          exact O.le_trans hstep1 (O.le_trans hmin (hbval_ge_pre i))
        · have hne : bstar ≠ j := fun h => hjb h.symm
          have hbj : bValR v owner j = bValR v_pre own_pre j := by
            rw [hbval_eq j]; simp [hne, O.add_zero]
          have hgk : g.val < k := by
            apply Classical.byContradiction; intro hnot
            unfold owner at hg; rw [dite_eq_right hnot] at hg; exact hne hg
          have hown_g : own_pre ⟨g.val, hgk⟩ = j := by
            unfold owner at hg; rwa [dite_eq_left hgk] at hg
          have hv_eq : v g = v_pre ⟨g.val, hgk⟩ := rfl
          rw [hbj, hv_eq]
          exact O.le_trans (hefx_pre i j ⟨g.val, hgk⟩ hown_g) (hbval_ge_pre i)
      · refine ⟨?_, ?_, ?_⟩
        · intro i
          have hilt : i.val < k := by have := i.isLt; omega
          unfold owner; dsimp only; rw [dite_eq_left hilt]
          exact hlpt_pre.1 i
        · unfold owner; dsimp only; rw [dite_eq_left (by omega)]
          exact hlpt_pre.2.1
        · intro i j hij hjn g hgn hown_g
          by_cases hgk : g.val < k
          · have hown_pre_g : own_pre ⟨g.val, hgk⟩ = i := by
              unfold owner at hown_g; rwa [dite_eq_left hgk] at hown_g
            rcases hlpt_pre.2.2 i j hij hjn ⟨g.val, hgk⟩ hgn hown_pre_g with ⟨g', hg'1, hg'2, hown_g'⟩
            refine ⟨g'.castSucc, hg'1, hg'2, ?_⟩
            unfold owner; simp only [Fin.val_castSucc, g'.isLt, ↓reduceDIte]; exact hown_g'
          · have hbi : bstar = i := by
              unfold owner at hown_g; rwa [dite_eq_right hgk] at hown_g
            apply Classical.byContradiction
            intro hno_j
            have hj_only : bValR v_pre own_pre j = v_pre ⟨j.val, by omega⟩ := by
              unfold bValR
              have h1 : ∀ x : Fin k, (if own_pre x = j then v_pre x else O.zero) =
                  (if x = ⟨j.val, by omega⟩ then v_pre ⟨j.val, by omega⟩ else O.zero) := by
                intro x
                by_cases hx : x = ⟨j.val, by omega⟩
                · subst hx; simp only [↓reduceIte]; rw [hlpt_pre.1 j]; simp
                · have hne_j : own_pre x ≠ j := by
                    intro hox
                    by_cases hxn : x.val < n
                    · have h1' := hlpt_pre.1 ⟨x.val, hxn⟩
                      have h2' : (⟨x.val, by omega⟩ : Fin k) = x := Fin.ext rfl
                      rw [h2', hox] at h1'
                      have hv := congrArg Fin.val h1'
                      exact hx (Fin.ext hv.symm)
                    · by_cases hxe : x.val = n
                      · have h2' : (⟨n, by omega⟩ : Fin k) = x := Fin.ext hxe.symm
                        rw [← h2'] at hox
                        have h3' := hlpt_pre.2.1
                        rw [h3'] at hox
                        have := congrArg Fin.val hox; simp at this; omega
                      · exact hno_j ⟨x.castSucc, by simp only [Fin.val_castSucc]; omega,
                          by simp only [Fin.val_castSucc]; have := x.isLt; omega,
                          by unfold owner; simp only [Fin.val_castSucc, x.isLt, ↓reduceDIte]; exact hox⟩
                  simp [hx, hne_j]
              rw [finSumR_congr h1, finSumR_single]
            have hi_ge : v_pre ⟨i.val, by omega⟩ ≼ bValR v_pre own_pre i :=
              bValR_ge_elem (fun x => (hv_pre.1 x).1) own_pre i ⟨i.val, by omega⟩ (hlpt_pre.1 i)
            have hmin_ij : bValR v_pre own_pre i ≼ bValR v_pre own_pre j := by
              rw [← hbi]; exact argMinBundleR_le (by omega) (bValR v_pre own_pre) j
            have hstrict : v_pre ⟨j.val, by omega⟩ ≺ v_pre ⟨i.val, by omega⟩ :=
              hv_pre.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
            have hle_ji : v_pre ⟨i.val, by omega⟩ ≼ v_pre ⟨j.val, by omega⟩ := by
              rw [← hj_only]; exact O.le_trans hi_ge hmin_ij
            exact not_le_of_lt_R hstrict hle_ji

/-- **Theorem 4.1 (Real-Like LPT Upper Bound)**:
    For ANY `OrderedRingVal α` (including `ℝ`), ANY `n ≥ 2, m ≥ n + 1`, and ANY strictly decreasing
    positive valuation `v : Fin m → α`, there exists `owner ∈ InLPTFamily n m` satisfying `IsIdentEFX0R v`. -/
theorem lpt_upper_bound_real (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m)
    (v : Fin m → α) (hv : StrictlyDecreasingPosR v) :
    ∃ owner : OwnerMap n m, IsIdentEFX0R v owner ∧ InLPTFamily n m hn hm owner :=
  lpt_prefix_construct_real n hn m hm v hv

end RealTheory

/-! ## Section 5: Exact Stirling Number Counting Bijection (`stirling2`, `sumStirling`, `lptList`) -/

/-- Stirling numbers of the second kind `S(t, k)`. -/
def stirling2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | t + 1, k + 1 => (k + 1) * stirling2 t (k + 1) + stirling2 t k

/-- Partial Bell sum `M(n, n + t) = sum_{s=1}^n S(t, s)`. -/
def sumStirling : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, t => sumStirling k t + stirling2 t (k + 1)

theorem stirling2_one (t : Nat) (ht : 1 ≤ t) : stirling2 t 1 = 1 := by
  induction t with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => rfl
    | succ r' =>
      unfold stirling2
      have h1 := ih (by omega)
      have h0 : stirling2 (r' + 1) 0 = 0 := rfl
      rw [h1, h0]

theorem stirling2_two_succ (t : Nat) (ht : 1 ≤ t) : stirling2 t 2 + 1 = 2 ^ (t - 1) := by
  induction t with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => rfl
    | succ r' =>
      have hih := ih (by omega)
      have h1 : stirling2 (r' + 1) 1 = 1 := stirling2_one (r' + 1) (by omega)
      have hrec : stirling2 (r' + 2) 2 = 2 * stirling2 (r' + 1) 2 + stirling2 (r' + 1) 1 := rfl
      rw [hrec, h1]
      have hsub1 : r' + 1 + 1 - 1 = r' + 1 := by omega
      have hsub2 : r' + 1 - 1 = r' := by omega
      rw [hsub1]
      rw [hsub2] at hih
      rw [Nat.pow_succ]
      omega

/-- Exact formula for `n = 2`: `sumStirling 2 t = 2^(t - 1)` for all `t >= 1`. -/
theorem sumStirling_two (t : Nat) (ht : 1 ≤ t) : sumStirling 2 t = 2 ^ (t - 1) := by
  unfold sumStirling sumStirling sumStirling
  rw [Nat.zero_add, stirling2_one t ht, Nat.add_comm]
  exact stirling2_two_succ t ht

/-- Restricted growth string predicate: every symbol `b < x` appears strictly before `x`. -/
def IsRGS (xs : List Nat) : Prop :=
  ∀ p x q, xs = p ++ x :: q → ∀ b, b < x → b ∈ p

/-- Exact `k`-block RGS of length `t`. -/
def IsRGSExact (xs : List Nat) (t k : Nat) : Prop :=
  xs.length = t ∧ (∀ x ∈ xs, x < k) ∧ (∀ b, b < k → b ∈ xs) ∧ IsRGS xs

/-- Canonical enumeration of all length-`t` RGS with exactly `k` blocks. -/
def rgsExactList : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => []
  | t + 1, k + 1 =>
    ((List.range (k + 1)).flatMap (fun d => (rgsExactList t (k + 1)).map (fun xs => xs ++ [d]))) ++
    ((rgsExactList t k).map (fun xs => xs ++ [k]))

private theorem length_flatMap_const {A B : Type} (l : List A) (f : A → List B) (c : Nat)
    (hc : ∀ a ∈ l, (f a).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hc a (List.mem_cons_self ..), ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))]
    rw [Nat.succ_mul, Nat.add_comm]

theorem rgsExactList_length (t k : Nat) : (rgsExactList t k).length = stirling2 t k := by
  induction t generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => rfl
  | succ t' ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      unfold rgsExactList stirling2
      rw [List.length_append, List.length_map, ih k']
      have hflat : ((List.range (k' + 1)).flatMap
          (fun d => (rgsExactList t' (k' + 1)).map (fun xs => xs ++ [d]))).length =
          (k' + 1) * stirling2 t' (k' + 1) := by
        rw [length_flatMap_const _ _ (stirling2 t' (k' + 1))]
        · rw [List.length_range]
        · intro d _; rw [List.length_map, ih (k' + 1)]
      rw [hflat]

private theorem exists_snoc_of_ne_nil {A : Type} :
    ∀ (l : List A), l ≠ [] → ∃ init a, l = init ++ [a]
  | [], h => False.elim (h rfl)
  | [a], _ => ⟨[], a, rfl⟩
  | b :: c :: rest, _ => by
    rcases exists_snoc_of_ne_nil (c :: rest) (by simp) with ⟨init, a, heq⟩
    exact ⟨b :: init, a, by rw [heq]; rfl⟩

private theorem snoc_inj {A : Type} {p1 p2 : List A} {a1 a2 : A}
    (h : p1 ++ [a1] = p2 ++ [a2]) : p1 = p2 ∧ a1 = a2 := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
             List.singleton_append] at hrev
  injection hrev with ha hr
  exact ⟨List.reverse_inj.mp hr, ha⟩

private theorem isRGS_append_singleton (init : List Nat) (a : Nat) :
    IsRGS (init ++ [a]) ↔ IsRGS init ∧ (∀ b, b < a → b ∈ init) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro p x q heq b hbx
      have heq2 : init ++ [a] = p ++ x :: (q ++ [a]) := by rw [heq]; simp
      exact h p x (q ++ [a]) heq2 b hbx
    · intro b hba
      exact h init a [] rfl b hba
  · intro ⟨hinit, ha⟩ p x q heq b hbx
    cases q with
    | nil =>
      rcases snoc_inj heq with ⟨hp, hx⟩
      subst hp; subst hx
      exact ha b hbx
    | cons q0 qrest =>
      rcases exists_snoc_of_ne_nil (q0 :: qrest) (by simp) with ⟨qinit, qlast, hq⟩
      have heq2 : init ++ [a] = (p ++ x :: qinit) ++ [qlast] := by
        rw [heq, hq]; simp
      have hinit_eq : init = p ++ x :: qinit := (snoc_inj heq2).1
      exact hinit p x qinit hinit_eq b hbx

theorem mem_rgsExactList_iff (t k : Nat) (xs : List Nat) :
    xs ∈ rgsExactList t k ↔ IsRGSExact xs t k := by
  induction t generalizing k xs with
  | zero =>
    cases k with
    | zero =>
      simp only [rgsExactList, List.mem_singleton, IsRGSExact]
      constructor
      · intro h; subst h
        refine ⟨rfl, (fun _ hx => by cases hx), (fun _ hb => by omega), ?_⟩
        intro p x q heq; cases p <;> cases heq
      · intro ⟨hlen, _, _, _⟩
        exact List.eq_nil_of_length_eq_zero hlen
    | succ k' =>
      simp only [rgsExactList, List.not_mem_nil, false_iff, IsRGSExact]
      intro ⟨hlen, _, hcov, _⟩
      have h0 := hcov 0 (by omega)
      rw [List.eq_nil_of_length_eq_zero hlen] at h0
      cases h0
  | succ t' ih =>
    cases k with
    | zero =>
      simp only [rgsExactList, List.not_mem_nil, false_iff, IsRGSExact]
      intro ⟨hlen, hlt, _, _⟩
      cases xs with
      | nil => simp at hlen
      | cons x _ => have := hlt x (List.mem_cons_self ..); omega
    | succ k' =>
      unfold rgsExactList
      rw [List.mem_append, List.mem_flatMap, List.mem_map]
      constructor
      · intro h
        rcases h with ⟨d, hd, hmem⟩ | ⟨init, hinit, heq⟩
        · rw [List.mem_range] at hd
          rw [List.mem_map] at hmem
          rcases hmem with ⟨init, hinit, heq⟩
          subst heq
          rcases (ih (k' + 1) init).mp hinit with ⟨hlen, hlt, hcov, hrgs⟩
          refine ⟨by simp [hlen], ?_, ?_, ?_⟩
          · intro x hx
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | hx
            · exact hlt x hx
            · subst hx; exact hd
          · intro b hb
            rw [List.mem_append]; exact Or.inl (hcov b hb)
          · exact (isRGS_append_singleton init d).mpr ⟨hrgs, fun b hb => hcov b (by omega)⟩
        · subst heq
          rcases (ih k' init).mp hinit with ⟨hlen, hlt, hcov, hrgs⟩
          refine ⟨by simp [hlen], ?_, ?_, ?_⟩
          · intro x hx
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | hx
            · have := hlt x hx; omega
            · subst hx; omega
          · intro b hb
            rw [List.mem_append, List.mem_singleton]
            by_cases hbk : b < k'
            · exact Or.inl (hcov b hbk)
            · exact Or.inr (by omega)
          · exact (isRGS_append_singleton init k').mpr ⟨hrgs, hcov⟩
      · intro ⟨hlen, hlt, hcov, hrgs⟩
        have hne : xs ≠ [] := by intro h; subst h; simp at hlen
        rcases exists_snoc_of_ne_nil xs hne with ⟨init, a, heq⟩
        subst heq
        have hlen_init : init.length = t' := by simp at hlen; omega
        have hrgs_parts := (isRGS_append_singleton init a).mp hrgs
        have ha_lt : a < k' + 1 := hlt a (by simp)
        by_cases ha_in : a ∈ init
        · left
          refine ⟨a, List.mem_range.mpr ha_lt, List.mem_map.mpr ⟨init, ?_, rfl⟩⟩
          apply (ih (k' + 1) init).mpr
          refine ⟨hlen_init, fun x hx => hlt x (by simp [hx]), ?_, hrgs_parts.1⟩
          intro b hb
          have hb_xs := hcov b hb
          rw [List.mem_append, List.mem_singleton] at hb_xs
          rcases hb_xs with h1 | h2
          · exact h1
          · subst h2; exact ha_in
        · right
          have hinit_lt_a : ∀ y ∈ init, y < a := by
            intro y hy
            apply Classical.byContradiction
            intro hge
            by_cases hya : y = a
            · subst hya; exact ha_in hy
            · have hay : a < y := by omega
              rcases List.append_of_mem hy with ⟨p, q, hpq⟩
              have ha_in_p : a ∈ p := hrgs_parts.1 p y q hpq a hay
              rw [hpq] at ha_in
              exact ha_in (List.mem_append_left _ ha_in_p)
          have ha_eq : a = k' := by
            have hk_in := hcov k' (by omega)
            rw [List.mem_append, List.mem_singleton] at hk_in
            rcases hk_in with h1 | h2
            · have := hinit_lt_a k' h1; omega
            · exact h2.symm
          subst ha_eq
          refine ⟨init, ?_, rfl⟩
          apply (ih a init).mpr
          exact ⟨hlen_init, hinit_lt_a, hrgs_parts.2, hrgs_parts.1⟩

private theorem nodup_map_injective {A B : Type} {f : A → B} {l : List A}
    (hinj : ∀ x y, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have heq := hinj b a hfb
    subst heq; exact hnd.1 hb

private theorem nodup_flatMap_disjoint {A B : Type} {l : List A} {f : A → List B}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a1 ∈ l, ∀ a2 ∈ l, a1 ≠ a2 → ∀ b, b ∈ f a1 → b ∉ f a2) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    rw [List.nodup_cons] at hl
    rw [List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..), ?_, ?_⟩
    · exact ih hl.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne)
    · intro b1 hb1 b2 hb2 heq
      subst heq
      rcases List.mem_flatMap.mp hb2 with ⟨a2, ha2, hb2'⟩
      have hne : a ≠ a2 := fun heq => hl.1 (heq ▸ ha2)
      exact hdisj a (List.mem_cons_self ..) a2 (List.mem_cons_of_mem _ ha2) hne b1 hb1 hb2'

theorem nodup_rgsExactList (t k : Nat) : (rgsExactList t k).Nodup := by
  induction t generalizing k with
  | zero =>
    cases k <;> simp [rgsExactList]
  | succ t' ih =>
    cases k with
    | zero => simp [rgsExactList]
    | succ k' =>
      unfold rgsExactList
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · apply nodup_flatMap_disjoint List.nodup_range
        · intro d _
          exact nodup_map_injective (fun x y h => (snoc_inj h).1) (ih (k' + 1))
        · intro d1 _ d2 _ hne b hb1 hb2
          rcases List.mem_map.mp hb1 with ⟨x1, _, hx1⟩
          rcases List.mem_map.mp hb2 with ⟨x2, _, hx2⟩
          exact hne (snoc_inj (hx1.trans hx2.symm)).2
      · exact nodup_map_injective (fun x y h => (snoc_inj h).1) (ih k')
      · intro b1 hb1 b2 hb2 heq
        subst heq
        rcases List.mem_flatMap.mp hb1 with ⟨d, _, hd_mem⟩
        rcases List.mem_map.mp hd_mem with ⟨x1, hx1, hbx1⟩
        rcases List.mem_map.mp hb2 with ⟨x2, hx2, hbx2⟩
        have hx1_eq : x1 = x2 := (snoc_inj (hbx1.trans hbx2.symm)).1
        subst hx1_eq
        have hcov := ((mem_rgsExactList_iff t' (k' + 1) x1).mp hx1).2.2.1 k' (by omega)
        have hlt := ((mem_rgsExactList_iff t' k' x1).mp hx2).2.1 k' hcov
        omega

/-- All RGS of length `t` with at most `n` blocks (exact count `sumStirling n t`). -/
def rgsUpToList : Nat → Nat → List (List Nat)
  | 0, _ => []
  | k + 1, t => rgsUpToList k t ++ rgsExactList t (k + 1)

theorem rgsUpToList_length (n t : Nat) : (rgsUpToList n t).length = sumStirling n t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold rgsUpToList sumStirling
    rw [List.length_append, ih, rgsExactList_length]

theorem mem_rgsUpToList_iff (n t : Nat) (ht : 1 ≤ t) (xs : List Nat) :
    xs ∈ rgsUpToList n t ↔ xs.length = t ∧ (∀ x ∈ xs, x < n) ∧ IsRGS xs := by
  induction n with
  | zero =>
    simp only [rgsUpToList, List.not_mem_nil, false_iff]
    intro ⟨hlen, hlt, _⟩
    cases xs with
    | nil => simp at hlen; omega
    | cons x _ => have := hlt x (List.mem_cons_self ..); omega
  | succ k ih =>
    unfold rgsUpToList
    rw [List.mem_append, ih, mem_rgsExactList_iff]
    constructor
    · intro h
      rcases h with ⟨hlen, hlt, hrgs⟩ | ⟨hlen, hlt, _, hrgs⟩
      · exact ⟨hlen, fun x hx => Nat.lt_succ_of_lt (hlt x hx), hrgs⟩
      · exact ⟨hlen, hlt, hrgs⟩
    · intro ⟨hlen, hlt, hrgs⟩
      by_cases hk_in : k ∈ xs
      · right
        refine ⟨hlen, hlt, ?_, hrgs⟩
        intro b hb
        by_cases hbk : b < k
        · rcases List.append_of_mem hk_in with ⟨p, q, hpq⟩
          have hb_p := hrgs p k q hpq b hbk
          rw [hpq]; exact List.mem_append_left _ hb_p
        · have : b = k := by omega
          subst this; exact hk_in
      · left
        refine ⟨hlen, ?_, hrgs⟩
        intro x hx
        have h1 := hlt x hx
        have hne : x ≠ k := fun h => hk_in (h ▸ hx)
        omega

theorem nodup_rgsUpToList (n t : Nat) (ht : 1 ≤ t) : (rgsUpToList n t).Nodup := by
  induction n with
  | zero => simp [rgsUpToList]
  | succ k ih =>
    unfold rgsUpToList
    rw [List.nodup_append]
    refine ⟨ih, nodup_rgsExactList t (k + 1), ?_⟩
    intro xs1 h1 xs2 h2 heq
    subst heq
    have hlt := ((mem_rgsUpToList_iff k t ht xs1).mp h1).2.1
    have hcov := ((mem_rgsExactList_iff t (k + 1) xs1).mp h2).2.2.1 k (by omega)
    have := hlt k hcov
    omega

/-- Map an RGS `xs` of length `m - n` over `{0, ..., n - 1}` to its canonical `OwnerMap n m`. -/
def ownerOfRGS (n m : Nat) (hn : 2 ≤ n) (xs : List Nat) : OwnerMap n m :=
  fun g =>
    if h : g.val < n then ⟨g.val, h⟩
    else ⟨n - 1 - xs.getD (g.val - n) 0, by omega⟩

/-- Inverse map extracting the length-`(m - n)` RGS from an `OwnerMap n m`. -/
def rgsOfOwner (n m : Nat) (_hm : n + 1 ≤ m) (P : OwnerMap n m) : List Nat :=
  (List.range (m - n)).map (fun j =>
    if h : n + j < m then n - 1 - (P ⟨n + j, h⟩).val else 0)

/-- Canonical enumerated LPT family list `lptList n m hn hm` of exact length `sumStirling n (m - n)`. -/
def lptList (n m : Nat) (hn : 2 ≤ n) (_hm : n + 1 ≤ m) : List (OwnerMap n m) :=
  (rgsUpToList n (m - n)).map (ownerOfRGS n m hn)

/-- **Theorem 5.1 (Exact Stirling Cardinality of `lptList`)**:
    `(lptList n m hn hm).length = sumStirling n (m - n)` (`= 2^(m - 3)` for `n = 2`). -/
theorem lptList_length (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m) :
    (lptList n m hn hm).length = sumStirling n (m - n) := by
  unfold lptList
  rw [List.length_map, rgsUpToList_length]

private theorem getD_eq_getElem_nat (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    xs.getD i 0 = xs[i]'hi := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.getD, List.getElem?_cons_succ, List.getElem_cons_succ]
      exact ih i' (by simp at hi; omega)

private theorem list_split_at_idx (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    xs = xs.take i ++ (xs[i]'hi) :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (a :: ·) (ih i' (by simp at hi; omega))

private theorem mem_take_iff_exists_lt (xs : List Nat) (i : Nat) (b : Nat) :
    b ∈ xs.take i ↔ ∃ j, j < i ∧ ∃ hj : j < xs.length, xs[j]'hj = b := by
  induction xs generalizing i with
  | nil => simp
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.take_succ_cons, List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | hrest
        · exact ⟨0, Nat.zero_lt_succ _, by simp, rfl⟩
        · rcases (ih i').mp hrest with ⟨j, hj1, hj2, hval⟩
          exact ⟨j + 1, Nat.succ_lt_succ hj1, by simp; omega, hval⟩
      · intro ⟨j, hj1, hj2, hval⟩
        cases j with
        | zero => exact Or.inl hval.symm
        | succ j' =>
          right
          exact (ih i').mpr ⟨j', Nat.lt_of_succ_lt_succ hj1, by simp at hj2; omega, hval⟩

private theorem ownerOfRGS_in_lpt (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m)
    (xs : List Nat) (hxs : xs ∈ rgsUpToList n (m - n)) :
    InLPTFamily n m hn hm (ownerOfRGS n m hn xs) := by
  rcases (mem_rgsUpToList_iff n (m - n) (by omega) xs).mp hxs with ⟨hlen, hlt, hrgs⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i; unfold ownerOfRGS; dsimp only; rw [dite_eq_left i.isLt]
  · unfold ownerOfRGS; dsimp only; rw [dite_eq_right (show ¬(n < n) by omega)]
    have h0lt : 0 < xs.length := by omega
    have hget0 : xs.getD (n - n) 0 = xs[0]'h0lt := by
      have : n - n = 0 := Nat.sub_self n
      rw [this]; exact getD_eq_getElem_nat xs 0 h0lt
    have hx0 : xs[0]'h0lt = 0 := by
      apply Classical.byContradiction
      intro hne
      have hpos : 0 < xs[0]'h0lt := by omega
      have hsplit := list_split_at_idx xs 0 h0lt
      have hmem := hrgs (xs.take 0) (xs[0]'h0lt) (xs.drop 1) hsplit 0 hpos
      simp at hmem
    apply Fin.ext; dsimp only; rw [hget0, hx0]; omega
  · intro i j hij hjn g hgn hown
    unfold ownerOfRGS at hown
    rw [dite_eq_right (show ¬(g.val < n) by omega)] at hown
    have hidx : g.val - n < xs.length := by have := g.isLt; omega
    have hget : xs.getD (g.val - n) 0 = xs[g.val - n]'hidx := getD_eq_getElem_nat xs (g.val - n) hidx
    have hxi_lt : xs[g.val - n]'hidx < n := hlt _ (List.getElem_mem hidx)
    have hval_eq := congrArg Fin.val hown
    dsimp only at hval_eq
    rw [hget] at hval_eq
    have hb_lt : n - 1 - j.val < xs[g.val - n]'hidx := by omega
    have hsplit := list_split_at_idx xs (g.val - n) hidx
    have hmem_take := hrgs (xs.take (g.val - n)) (xs[g.val - n]'hidx) (xs.drop (g.val - n + 1)) hsplit
      (n - 1 - j.val) hb_lt
    rcases (mem_take_iff_exists_lt xs (g.val - n) (n - 1 - j.val)).mp hmem_take with ⟨r, hr1, hr2, hrval⟩
    have hr_pos : 1 ≤ r := by
      apply Classical.byContradiction; intro hr0
      have hr_eq : r = 0 := by omega
      have hx0 : xs[0]'(by omega) = 0 := by
        apply Classical.byContradiction; intro hne
        have hsp := list_split_at_idx xs 0 (by omega)
        have hm0 := hrgs (xs.take 0) (xs[0]'(by omega)) (xs.drop 1) hsp 0 (by omega)
        simp at hm0
      have : xs[r]'hr2 = xs[0]'(by omega) := by congr 1
      omega
    refine ⟨⟨n + r, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
    unfold ownerOfRGS; dsimp only; rw [dite_eq_right (show ¬(n + r < n) by omega)]
    have hsub : n + r - n = r := by omega
    apply Fin.ext; dsimp only
    rw [hsub, getD_eq_getElem_nat xs r hr2, hrval]
    have := j.isLt; omega

private theorem rgsOfOwner_mem (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m)
    (P : OwnerMap n m) (hP : InLPTFamily n m hn hm P) :
    rgsOfOwner n m hm P ∈ rgsUpToList n (m - n) := by
  apply (mem_rgsUpToList_iff n (m - n) (by omega) _).mpr
  refine ⟨by unfold rgsOfOwner; simp, ?_, ?_⟩
  · intro x hx
    unfold rgsOfOwner at hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    have hnj : n + j < m := by omega
    rw [dite_eq_left hnj]; omega
  · intro p x q heq b hbx
    have hlen : (rgsOfOwner n m hm P).length = m - n := by unfold rgsOfOwner; simp
    have hp_lt : p.length < (rgsOfOwner n m hm P).length := by
      have h1 : (rgsOfOwner n m hm P).length = p.length + (1 + q.length) := by rw [heq]; simp; omega
      omega
    have hx_get : (rgsOfOwner n m hm P)[p.length]'hp_lt = x := by
      have h1 : (p ++ x :: q)[p.length]'(by simp) = x := by simp
      have h2 : (rgsOfOwner n m hm P)[p.length]'hp_lt = (p ++ x :: q)[p.length]'(by simp) := by
        simp [heq]
      rw [h2, h1]
    have hp_eq_take : p = (rgsOfOwner n m hm P).take p.length := by
      have h1 : (p ++ x :: q).take p.length = p := by simp
      rw [← heq] at h1; exact h1.symm
    have hget_formula : ∀ (r : Nat) (hr : r < m - n),
        (rgsOfOwner n m hm P)[r]'(by omega) = n - 1 - (P ⟨n + r, by omega⟩).val := by
      intro r hr
      unfold rgsOfOwner
      rw [List.getElem_map, List.getElem_range]
      rw [dite_eq_left (by omega)]
    have hx_val : x = n - 1 - (P ⟨n + p.length, by omega⟩).val := by
      rw [← hx_get]; exact hget_formula p.length (by omega)
    have hP_pos : p.length ≠ 0 := by
      intro h0
      have hgn : (⟨n + p.length, by omega⟩ : Fin m) = ⟨n, by omega⟩ := Fin.ext (by simp [h0])
      rw [hgn, hP.2.1] at hx_val
      simp at hx_val; omega
    by_cases hb0 : b = 0
    · subst hb0
      rw [hp_eq_take]
      apply (mem_take_iff_exists_lt (rgsOfOwner n m hm P) p.length 0).mpr
      refine ⟨0, by omega, by omega, ?_⟩
      rw [hget_formula 0 (by omega)]
      have hgn : (⟨n + 0, by omega⟩ : Fin m) = ⟨n, by omega⟩ := Fin.ext (by simp)
      rw [hgn, hP.2.1]; simp
    · let i : Fin n := P ⟨n + p.length, by omega⟩
      let j : Fin n := ⟨n - 1 - b, by omega⟩
      have hij : i.val < j.val := by
        have := i.isLt; dsimp only [i, j] at *; omega
      have hjn : j.val < n - 1 := by dsimp only [j]; omega
      rcases hP.2.2 i j hij hjn ⟨n + p.length, by omega⟩ (by dsimp only; omega) rfl with
        ⟨g', hg'1, hg'2, hPg'⟩
      rw [hp_eq_take]
      apply (mem_take_iff_exists_lt (rgsOfOwner n m hm P) p.length b).mpr
      refine ⟨g'.val - n, by dsimp only at hg'2; omega, by have := g'.isLt; omega, ?_⟩
      rw [hget_formula (g'.val - n) (by have := g'.isLt; omega)]
      have hg'_eq : (⟨n + (g'.val - n), by have := g'.isLt; omega⟩ : Fin m) = g' := Fin.ext (by dsimp only; omega)
      rw [hg'_eq, hPg']
      dsimp only [j]; omega

private theorem ownerOfRGS_rgsOfOwner (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m)
    (P : OwnerMap n m) (hP : InLPTFamily n m hn hm P) :
    ownerOfRGS n m hn (rgsOfOwner n m hm P) = P := by
  funext g
  unfold ownerOfRGS
  by_cases hgn : g.val < n
  · rw [dite_eq_left hgn]
    have h1 := hP.1 ⟨g.val, hgn⟩
    have h2 : (⟨g.val, by omega⟩ : Fin m) = g := Fin.ext rfl
    rw [h2] at h1; exact h1.symm
  · rw [dite_eq_right hgn]
    apply Fin.ext; dsimp only
    unfold rgsOfOwner
    have hidx : g.val - n < ((List.range (m - n)).map (fun j =>
        if h : n + j < m then n - 1 - (P ⟨n + j, h⟩).val else 0)).length := by
      have := g.isLt; simp; omega
    rw [getD_eq_getElem_nat _ (g.val - n) hidx, List.getElem_map, List.getElem_range]
    have hadd : n + (g.val - n) < m := by have := g.isLt; omega
    rw [dite_eq_left hadd]
    have hg_eq : (⟨n + (g.val - n), hadd⟩ : Fin m) = g := Fin.ext (by dsimp only; omega)
    rw [hg_eq]
    have := (P g).isLt; omega

/-- **Theorem 5.2 (Exact Membership Characterization of `lptList`)**:
    `P ∈ lptList n m hn hm ↔ InLPTFamily n m hn hm P`. -/
theorem mem_lptList_iff (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m) (P : OwnerMap n m) :
    P ∈ lptList n m hn hm ↔ InLPTFamily n m hn hm P := by
  unfold lptList
  rw [List.mem_map]
  constructor
  · rintro ⟨xs, hxs, rfl⟩
    exact ownerOfRGS_in_lpt n m hn hm xs hxs
  · intro hP
    exact ⟨rgsOfOwner n m hm P, rgsOfOwner_mem n m hn hm P hP, ownerOfRGS_rgsOfOwner n m hn hm P hP⟩

/-- **Theorem 5.3 (Pairwise Non-Equivalence Modulo Agent Permutations)**:
    No two distinct entries of `lptList n m hn hm` are `AgentPermEquiv`. -/
theorem lptList_pairwise_nonEquiv (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m) :
    (lptList n m hn hm).Pairwise (fun P Q => ¬AgentPermEquiv P Q) := by
  unfold lptList
  have hnd : (rgsUpToList n (m - n)).Nodup := nodup_rgsUpToList n (m - n) (by omega)
  have hall : ∀ xs ∈ rgsUpToList n (m - n), xs.length = m - n ∧ ∀ x ∈ xs, x < n := fun xs h => by
    have := (mem_rgsUpToList_iff n (m - n) (by omega) xs).mp h
    exact ⟨this.1, this.2.1⟩
  have haux : ∀ (l : List (List Nat)), l.Nodup →
      (∀ xs ∈ l, xs.length = m - n ∧ ∀ x ∈ xs, x < n) →
      (l.map (ownerOfRGS n m hn)).Pairwise (fun P Q => ¬AgentPermEquiv P Q) := by
    intro l hl hprop
    induction l with
    | nil => simp
    | cons xs rest ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih hl.2 (fun y hy => hprop y (List.mem_cons_of_mem _ hy))⟩
      intro Q hQ hequiv
      rcases List.mem_map.mp hQ with ⟨ys, hys, rfl⟩
      rcases hequiv with ⟨π, _, _, hmap⟩
      have hπ_id : ∀ i : Fin n, π i = i := by
        intro i
        have hi := hmap ⟨i.val, by omega⟩
        simp only [ownerOfRGS, i.isLt, ↓reduceDIte] at hi
        exact hi.symm
      have hxs_prop := hprop xs (List.mem_cons_self ..)
      have hys_prop := hprop ys (List.mem_cons_of_mem _ hys)
      have hxy : xs = ys := by
        apply List.ext_getElem (by omega)
        intro idx hi1 hi2
        have hg := hmap ⟨n + idx, by omega⟩
        rw [hπ_id] at hg
        simp only [ownerOfRGS, show ¬(n + idx < n) by omega, ↓reduceDIte] at hg
        have hsub : n + idx - n = idx := by omega
        have hval := congrArg Fin.val hg
        dsimp only at hval
        rw [hsub, getD_eq_getElem_nat xs idx hi1, getD_eq_getElem_nat ys idx hi2] at hval
        have hxlt := hxs_prop.2 _ (List.getElem_mem hi1)
        have hylt := hys_prop.2 _ (List.getElem_mem hi2)
        omega
      subst hxy; exact hl.1 hys
  exact haux (rgsUpToList n (m - n)) hnd hall

/-! ## Section 6: Universal EFX0 Menu Minimality and Uniqueness over Real-Like Valuations -/

/-- A finite list `menu` is a universal EFX0 menu over `OrderedRingVal α` if every strictly
    decreasing positive `α`-valuation admits an EFX0 allocation in `menu`. -/
def IsUniversalEFX0Menu (α : Type) [OrderedRingVal α] (n m : Nat) (menu : List (OwnerMap n m)) : Prop :=
  ∀ v : Fin m → α, StrictlyDecreasingPosR v → ∃ Q ∈ menu, IsIdentEFX0R v Q

private theorem equiv_pigeonhole_unique {A : Type} (R : A → A → Prop)
    (_hRefl : ∀ x, R x x) (hSymm : ∀ {x y}, R x y → R y x)
    (hTrans : ∀ {x y z}, R x y → R y z → R x z)
    (L M : List A)
    (hL : L.Pairwise (fun a b => ¬R a b))
    (hCov : ∀ a ∈ L, ∃ b ∈ M, R a b) :
    L.length ≤ M.length ∧
    (M.length = L.length →
      (∀ b ∈ M, ∃ a ∈ L, R a b) ∧ M.Pairwise (fun x y => ¬R x y)) := by
  induction L generalizing M with
  | nil =>
    refine ⟨Nat.zero_le _, ?_⟩
    intro hlen
    have hMnil : M = [] := List.eq_nil_of_length_eq_zero hlen
    subst hMnil; simp
  | cons a L' ih =>
    rw [List.pairwise_cons] at hL
    rcases hCov a (List.mem_cons_self ..) with ⟨b, hbM, hRab⟩
    rcases List.append_of_mem hbM with ⟨M1, M2, hM_eq⟩
    let M' := M1 ++ M2
    have hM_len : M.length = M'.length + 1 := by
      rw [hM_eq]; dsimp only [M']; simp; omega
    have hCov' : ∀ a' ∈ L', ∃ b' ∈ M', R a' b' := by
      intro a' ha'
      rcases hCov a' (List.mem_cons_of_mem _ ha') with ⟨b', hb'M, hRa'b'⟩
      rw [hM_eq, List.mem_append, List.mem_cons] at hb'M
      rcases hb'M with h1 | rfl | h2
      · exact ⟨b', List.mem_append_left _ h1, hRa'b'⟩
      · exact False.elim (hL.1 a' ha' (hTrans hRab (hSymm hRa'b')))
      · exact ⟨b', List.mem_append_right _ h2, hRa'b'⟩
    have hih := ih M' hL.2 hCov'
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    intro hlen_eq
    have hM'_len : M'.length = L'.length := by simp only [List.length_cons] at hlen_eq; omega
    rcases hih.2 hM'_len with ⟨hM'_cov, hM'_pw⟩
    have hno_b_M' : ∀ q ∈ M', ¬R b q := by
      intro q hq hRbq
      rcases hM'_cov q hq with ⟨a', ha', hRa'q⟩
      exact hL.1 a' ha' (hTrans hRab (hTrans hRbq (hSymm hRa'q)))
    refine ⟨?_, ?_⟩
    · intro q hq
      rw [hM_eq, List.mem_append, List.mem_cons] at hq
      rcases hq with h1 | rfl | h2
      · rcases hM'_cov q (List.mem_append_left _ h1) with ⟨a', ha', hr⟩
        exact ⟨a', List.mem_cons_of_mem _ ha', hr⟩
      · exact ⟨a, List.mem_cons_self .., hRab⟩
      · rcases hM'_cov q (List.mem_append_right _ h2) with ⟨a', ha', hr⟩
        exact ⟨a', List.mem_cons_of_mem _ ha', hr⟩
    · rw [hM_eq]
      rw [List.pairwise_append] at hM'_pw ⊢
      refine ⟨hM'_pw.1, List.pairwise_cons.mpr ⟨fun q hq => hno_b_M' q (List.mem_append_right _ hq), hM'_pw.2.1⟩, ?_⟩
      intro x hx y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy2
      · intro hRxb
        exact hno_b_M' x (List.mem_append_left _ hx) (hSymm hRxb)
      · exact hM'_pw.2.2 x hx y hy2

/-- **Theorem 6.1 (Theorem C Existence over Real-Like Valuations)**:
    `lptList n m hn hm` is a universal EFX0 menu over ANY `OrderedRingVal α`
    of exact cardinality `sumStirling n (m - n)`. -/
theorem theoremC_universal_menu_existence (α : Type) [OrderedRingVal α]
    (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m) :
    IsUniversalEFX0Menu α n m (lptList n m hn hm) ∧
    (lptList n m hn hm).length = sumStirling n (m - n) := by
  refine ⟨?_, lptList_length n m hn hm⟩
  intro v hv
  rcases lpt_upper_bound_real n m hn hm v hv with ⟨owner, hefx, hlpt⟩
  exact ⟨owner, (mem_lptList_iff n m hn hm owner).mpr hlpt, hefx⟩

/-- **Theorem 6.2 (Theorem C Minimality and Uniqueness over Real-Like Valuations)**:
    For ANY `OrderedRingVal α` (including `ℝ`), ANY `n ≥ 2, m ≥ n + 1`, and ANY universal EFX0
    menu `menu` over `α`:
    1. Every `P ∈ lptList n m hn hm` appears in `menu` up to agent permutation.
    2. `sumStirling n (m - n) ≤ menu.length` (exact lower bound).
    3. Uniqueness: if `menu.length = sumStirling n (m - n)`, then every `Q ∈ menu` is
       `AgentPermEquiv` to a unique `P ∈ lptList n m hn hm` and no two entries in `menu`
       are `AgentPermEquiv`. -/
theorem theoremC_universal_menu_minimality_and_uniqueness (α : Type) [OrderedRingVal α]
    (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m)
    (menu : List (OwnerMap n m)) (hmenu : IsUniversalEFX0Menu α n m menu) :
    (∀ P ∈ lptList n m hn hm, ∃ Q ∈ menu, AgentPermEquiv P Q) ∧
    sumStirling n (m - n) ≤ menu.length ∧
    (menu.length = sumStirling n (m - n) →
      (∀ Q ∈ menu, ∃ P ∈ lptList n m hn hm, AgentPermEquiv P Q) ∧
      menu.Pairwise (fun Q1 Q2 => ¬AgentPermEquiv Q1 Q2)) := by
  have hCov : ∀ P ∈ lptList n m hn hm, ∃ Q ∈ menu, AgentPermEquiv P Q := by
    intro P hP
    have hlpt : InLPTFamily n m hn hm P := (mem_lptList_iff n m hn hm P).mp hP
    have hforce := base3_unique_forcing_real α n m hn hm P hlpt
    rcases hmenu (base3ValR α n m hn P) hforce.1 with ⟨Q, hQmem, hQefx⟩
    exact ⟨Q, hQmem, hforce.2.2 Q hQefx⟩
  have hRes := equiv_pigeonhole_unique AgentPermEquiv
    agentPermEquiv_refl (fun h => agentPermEquiv_symm h) (fun h1 h2 => agentPermEquiv_trans h1 h2)
    (lptList n m hn hm) menu (lptList_pairwise_nonEquiv n m hn hm) hCov
  rw [lptList_length n m hn hm] at hRes
  exact ⟨hCov, hRes.1, hRes.2⟩

/-! ## Section 7: Binary Subset-Comparison Decision-Tree Complexity Bounds -/

/-- Binary subset-comparison decision tree outputting an `OwnerMap n m`.
    Each internal node queries `v(A) ≤ v(B)` for two subsets `A, B ⊆ Fin m`. -/
inductive CompTree (n m : Nat) where
  | leaf (owner : OwnerMap n m) : CompTree n m
  | query (A B : Fin m → Bool) (yes no : CompTree n m) : CompTree n m

/-- Evaluate subset sum `v(S)` in `OrderedRingVal α`. -/
def subsetValR {α : Type} [O : OrderedRingVal α] {m : Nat} (v : Fin m → α) (S : Fin m → Bool) : α :=
  finSumR (fun g : Fin m => if S g then v g else O.zero)

/-- Execute a `CompTree` on valuation `v : Fin m → α`. -/
def evalTree {α : Type} [O : OrderedRingVal α] {n m : Nat} (v : Fin m → α) :
    CompTree n m → OwnerMap n m
  | .leaf owner => owner
  | .query A B yes no =>
    if @decide (O.le (subsetValR v A) (subsetValR v B)) (O.decLe _ _) then
      evalTree v yes
    else
      evalTree v no

/-- Worst-case query depth of a `CompTree`. -/
def treeDepth {n m : Nat} : CompTree n m → Nat
  | .leaf _ => 0
  | .query _ _ yes no => 1 + max (treeDepth yes) (treeDepth no)

/-- List of all leaf outputs of a `CompTree`. -/
def treeLeaves {n m : Nat} : CompTree n m → List (OwnerMap n m)
  | .leaf owner => [owner]
  | .query _ _ yes no => treeLeaves yes ++ treeLeaves no

theorem evalTree_mem_leaves {α : Type} [O : OrderedRingVal α] {n m : Nat}
    (v : Fin m → α) (T : CompTree n m) : evalTree v T ∈ treeLeaves T := by
  induction T with
  | leaf owner => exact List.mem_cons_self ..
  | query A B yes no ihy ihn =>
    unfold evalTree treeLeaves
    by_cases h : (@decide (O.le (subsetValR v A) (subsetValR v B)) (O.decLe _ _)) = true
    · rw [h]; simp only [↓reduceIte]; exact List.mem_append_left _ ihy
    · have hf : (@decide (O.le (subsetValR v A) (subsetValR v B)) (O.decLe _ _)) = false := by
        cases h' : @decide (O.le (subsetValR v A) (subsetValR v B)) (O.decLe _ _) <;> simp_all
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]; exact List.mem_append_right _ ihn

private theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; omega

private theorem le_of_pow2_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  apply Classical.byContradiction
  intro hgt
  have h1 : b + 1 ≤ a := by omega
  have h2 : 2 ^ (b + 1) ≤ 2 ^ a := pow2_mono h1
  have h3 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
  have hpos : 0 < 2 ^ b := Nat.pow_pos (by omega)
  omega

theorem treeLeaves_length_le {n m : Nat} (T : CompTree n m) :
    (treeLeaves T).length ≤ 2 ^ (treeDepth T) := by
  induction T with
  | leaf _ => simp [treeLeaves, treeDepth]
  | query _ _ yes no ihy ihn =>
    simp only [treeLeaves, treeDepth, List.length_append]
    have hy := Nat.le_trans ihy (pow2_mono (Nat.le_max_left (treeDepth yes) (treeDepth no)))
    have hn := Nat.le_trans ihn (pow2_mono (Nat.le_max_right (treeDepth yes) (treeDepth no)))
    have hpow : 2 ^ (1 + max (treeDepth yes) (treeDepth no)) =
        2 ^ max (treeDepth yes) (treeDepth no) + 2 ^ max (treeDepth yes) (treeDepth no) := by
      have : 1 + max (treeDepth yes) (treeDepth no) = max (treeDepth yes) (treeDepth no) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    omega

/-- **Theorem 7.1 (Comparison Decision-Tree Lower Bound over Real-Like Valuations)**:
    Any binary subset-comparison decision tree computing complete EFX0 for all strictly
    decreasing positive `α`-valuations satisfies `sumStirling n (m - n) ≤ 2^(treeDepth T)`. -/
theorem comp_tree_depth_lower_bound (α : Type) [OrderedRingVal α]
    (n m : Nat) (hn : 2 ≤ n) (hm : n + 1 ≤ m)
    (T : CompTree n m)
    (hT : ∀ v : Fin m → α, StrictlyDecreasingPosR v → IsIdentEFX0R v (evalTree v T)) :
    sumStirling n (m - n) ≤ 2 ^ (treeDepth T) := by
  have hmenu : IsUniversalEFX0Menu α n m (treeLeaves T) := fun v hv =>
    ⟨evalTree v T, evalTree_mem_leaves v T, hT v hv⟩
  have hmin := (theoremC_universal_menu_minimality_and_uniqueness α n m hn hm (treeLeaves T) hmenu).2.1
  exact Nat.le_trans hmin (treeLeaves_length_le T)

/-- **Theorem 7.2 (Exact `n = 2` Comparison Decision-Tree Lower Bound)**:
    For `n = 2, m ≥ 3`, every comparison decision tree solving EFX0 on strictly decreasing
    positive `α`-valuations has depth at least `m - 3`. -/
theorem comp_tree_depth_n2_lower (α : Type) [OrderedRingVal α]
    (m : Nat) (hm : 3 ≤ m)
    (T : CompTree 2 m)
    (hT : ∀ v : Fin m → α, StrictlyDecreasingPosR v → IsIdentEFX0R v (evalTree v T)) :
    m - 3 ≤ treeDepth T := by
  have h1 := comp_tree_depth_lower_bound α 2 m (by omega) (by omega) T hT
  rw [sumStirling_two (m - 2) (by omega)] at h1
  have hsub : m - 2 - 1 = m - 3 := by omega
  rw [hsub] at h1
  exact le_of_pow2_le h1

/-- Explicit `m - 3`-depth LPT comparison decision tree for `n = 2, m ≥ 3`:
    fixes `0 ↦ 0, 1 ↦ 1, 2 ↦ 1` and places each `j = 3, ..., m - 1` using 1 bundle comparison. -/
def buildLPTTree2 (m step : Nat) (_hstep : step ≤ m) (own : OwnerMap 2 m) : CompTree 2 m :=
  if h : step < m then
    let S0 : Fin m → Bool := fun g => decide (g.val < step ∧ own g = ⟨0, by omega⟩)
    let S1 : Fin m → Bool := fun g => decide (g.val < step ∧ own g = ⟨1, by omega⟩)
    let own0 : OwnerMap 2 m := fun g => if g.val = step then ⟨0, by omega⟩ else own g
    let own1 : OwnerMap 2 m := fun g => if g.val = step then ⟨1, by omega⟩ else own g
    .query S0 S1 (buildLPTTree2 m (step + 1) (by omega) own0)
                 (buildLPTTree2 m (step + 1) (by omega) own1)
  else
    .leaf own
termination_by m - step

def initOwner2 (m : Nat) : OwnerMap 2 m :=
  fun g => if g.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩

def lptTree2 (m : Nat) (hm : 3 ≤ m) : CompTree 2 m :=
  buildLPTTree2 m 3 hm (initOwner2 m)

private theorem buildLPTTree2_depth (m step : Nat) (hstep : step ≤ m) (own : OwnerMap 2 m) :
    treeDepth (buildLPTTree2 m step hstep own) = m - step := by
  have aux : ∀ (rem step : Nat) (hstep : step ≤ m) (hrem : m - step = rem) (own : OwnerMap 2 m),
      treeDepth (buildLPTTree2 m step hstep own) = rem := by
    intro rem
    induction rem with
    | zero =>
      intro step hstep _hrem own
      unfold buildLPTTree2
      rw [dite_eq_right (by omega)]
      rfl
    | succ r ih =>
      intro step hstep hrem own
      unfold buildLPTTree2
      rw [dite_eq_left (by omega)]
      unfold treeDepth
      rw [ih (step + 1) (by omega) (by omega), ih (step + 1) (by omega) (by omega)]
      simp; omega
  exact aux (m - step) step hstep rfl own

private theorem buildLPTTree2_correct {α : Type} [O : OrderedRingVal α]
    (m : Nat) (v : Fin m → α) (hv : StrictlyDecreasingPosR v) :
    ∀ (rem step : Nat) (hstep : step ≤ m), m - step = rem → ∀ (own : OwnerMap 2 m),
      (∀ (i j : Fin 2) (g : Fin m), g.val < step → own g = j →
        O.le (O.sub (finSumR (fun x : Fin m => if x.val < step ∧ own x = j then v x else O.zero)) (v g))
             (finSumR (fun x : Fin m => if x.val < step ∧ own x = i then v x else O.zero))) →
      IsIdentEFX0R v (evalTree v (buildLPTTree2 m step hstep own)) := by
  intro rem
  induction rem with
  | zero =>
    intro step hstep hrem own hinv
    have hsm : step = m := by omega
    unfold buildLPTTree2
    rw [dite_eq_right (by omega)]
    unfold evalTree
    intro i j g hg
    have h1 := hinv i j g (by have := g.isLt; omega) hg
    have hconv : ∀ a : Fin 2,
        finSumR (fun x : Fin m => if x.val < step ∧ own x = a then v x else O.zero) = bValR v own a := by
      intro a; unfold bValR; apply finSumR_congr; intro x
      have hx : x.val < step := by have := x.isLt; omega
      simp [hx]
    rwa [hconv j, hconv i] at h1
  | succ r ih =>
    intro step hstep hrem own hinv
    have hlt : step < m := by omega
    unfold buildLPTTree2
    rw [dite_eq_left hlt]
    unfold evalTree
    let S0 : Fin m → Bool := fun g => decide (g.val < step ∧ own g = ⟨0, by omega⟩)
    let S1 : Fin m → Bool := fun g => decide (g.val < step ∧ own g = ⟨1, by omega⟩)
    let own0 : OwnerMap 2 m := fun g => if g.val = step then ⟨0, by omega⟩ else own g
    let own1 : OwnerMap 2 m := fun g => if g.val = step then ⟨1, by omega⟩ else own g
    have hSval : ∀ (a : Fin 2),
        subsetValR v (fun g => decide (g.val < step ∧ own g = a)) =
        finSumR (fun x : Fin m => if x.val < step ∧ own x = a then v x else O.zero) := by
      intro a; unfold subsetValR; apply finSumR_congr; intro x
      by_cases hx : x.val < step ∧ own x = a <;> simp [hx]
    have hstep_sum : ∀ (bstar : Fin 2) (a : Fin 2),
        finSumR (fun x : Fin m =>
          if x.val < step + 1 ∧ (if x.val = step then bstar else own x) = a then v x else O.zero) =
        O.add (finSumR (fun x : Fin m => if x.val < step ∧ own x = a then v x else O.zero))
              (if bstar = a then v ⟨step, hlt⟩ else O.zero) := by
      intro bstar a
      rw [← finSumR_single ⟨step, hlt⟩ (if bstar = a then v ⟨step, hlt⟩ else O.zero), ← finSumR_add]
      apply finSumR_congr; intro x
      by_cases hxe : x = ⟨step, hlt⟩
      · subst hxe
        have hnot : ¬(step < step) := by omega
        by_cases hba : bstar = a <;> simp [hnot, hba, zero_add_R]
      · have hne : x.val ≠ step := fun h => hxe (Fin.ext h)
        have hiff : x.val < step + 1 ↔ x.val < step := by omega
        simp [hxe, hne, hiff, O.add_zero]
    have hstep_inv : ∀ (bstar : Fin 2),
        (∀ a : Fin 2, O.le (finSumR (fun x : Fin m => if x.val < step ∧ own x = bstar then v x else O.zero))
                           (finSumR (fun x : Fin m => if x.val < step ∧ own x = a then v x else O.zero))) →
        ∀ (i j : Fin 2) (g : Fin m), g.val < step + 1 →
          (if g.val = step then bstar else own g) = j →
          O.le (O.sub (finSumR (fun x : Fin m => if x.val < step + 1 ∧ (if x.val = step then bstar else own x) = j then v x else O.zero)) (v g))
               (finSumR (fun x : Fin m => if x.val < step + 1 ∧ (if x.val = step then bstar else own x) = i then v x else O.zero)) := by
      intro bstar hmin i j g hg hown_g
      rw [hstep_sum bstar j, hstep_sum bstar i]
      have hi_ge : O.le (finSumR (fun x : Fin m => if x.val < step ∧ own x = i then v x else O.zero))
                        (O.add (finSumR (fun x : Fin m => if x.val < step ∧ own x = i then v x else O.zero))
                               (if bstar = i then v ⟨step, hlt⟩ else O.zero)) := by
        by_cases hbi : bstar = i
        · simp only [hbi, ↓reduceIte]; exact le_add_of_nonneg_right_R (hv.1 _).1
        · simp only [hbi, ↓reduceIte, O.add_zero]; exact O.le_refl _
      by_cases hjb : bstar = j
      · subst hjb
        simp only [↓reduceIte]
        have hle_vg : O.le (v ⟨step, hlt⟩) (v g) := by
          by_cases hgs : g.val < step
          · exact (hv.2 g ⟨step, hlt⟩ hgs).1
          · have heq : g = ⟨step, hlt⟩ := Fin.ext (by dsimp only; omega)
            rw [heq]; exact O.le_refl _
        have h1 : O.le (O.sub (O.add (finSumR (fun x : Fin m => if x.val < step ∧ own x = bstar then v x else O.zero))
                                     (v ⟨step, hlt⟩)) (v g))
                       (finSumR (fun x : Fin m => if x.val < step ∧ own x = bstar then v x else O.zero)) := by
          rw [sub_le_iff_R]; exact O.add_le_add_left hle_vg _
        exact O.le_trans h1 (O.le_trans (hmin i) hi_ge)
      · simp only [hjb, ↓reduceIte, O.add_zero]
        have hgs : g.val < step := by
          by_cases hge : g.val = step
          · simp [hge] at hown_g; exact False.elim (hjb hown_g)
          · omega
        have hown_g' : own g = j := by
          have hne : g.val ≠ step := by omega
          simpa [hne] using hown_g
        exact O.le_trans (hinv i j g hgs hown_g') hi_ge
    by_cases hcmp : O.le (subsetValR v S0) (subsetValR v S1)
    · have hd : (@decide (O.le (subsetValR v S0) (subsetValR v S1)) (O.decLe _ _)) = true :=
        @decide_eq_true _ (O.decLe _ _) hcmp
      rw [hd]; simp only [↓reduceIte]
      apply ih (step + 1) (by omega) (by omega) own0
      apply hstep_inv ⟨0, by omega⟩
      intro a
      have ha : a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩ := by
        have := a.isLt; by_cases h0 : a.val = 0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by dsimp only; omega))
      rcases ha with rfl | rfl
      · exact O.le_refl _
      · rwa [hSval ⟨0, by omega⟩, hSval ⟨1, by omega⟩] at hcmp
    · have hd : (@decide (O.le (subsetValR v S0) (subsetValR v S1)) (O.decLe _ _)) = false :=
        @decide_eq_false _ (O.decLe _ _) hcmp
      rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih (step + 1) (by omega) (by omega) own1
      apply hstep_inv ⟨1, by omega⟩
      intro a
      have ha : a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩ := by
        have := a.isLt; by_cases h0 : a.val = 0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by dsimp only; omega))
      rcases ha with rfl | rfl
      · rcases O.le_total (subsetValR v S0) (subsetValR v S1) with hle | hge
        · exact False.elim (hcmp hle)
        · rwa [hSval ⟨0, by omega⟩, hSval ⟨1, by omega⟩] at hge
      · exact O.le_refl _

/-- **Theorem 7.3 (Exact `n = 2` Comparison Decision-Tree Upper Bound = `m - 3`)**:
    For `n = 2, m ≥ 3` and ANY `OrderedRingVal α`, `lptTree2 m hm` has depth `EXACTLY m - 3`
    and computes a complete EFX0 allocation for EVERY strictly decreasing positive `v : Fin m → α`. -/
theorem comp_tree_depth_n2_upper (α : Type) [O : OrderedRingVal α]
    (m : Nat) (hm : 3 ≤ m) :
    treeDepth (lptTree2 m hm) = m - 3 ∧
    (∀ v : Fin m → α, StrictlyDecreasingPosR v → IsIdentEFX0R v (evalTree v (lptTree2 m hm))) := by
  refine ⟨buildLPTTree2_depth m 3 hm (initOwner2 m), ?_⟩
  intro v hv
  apply buildLPTTree2_correct m v hv (m - 3) 3 hm rfl (initOwner2 m)
  have hsum0 : finSumR (fun x : Fin m => if x.val < 3 ∧ initOwner2 m x = (⟨0, by omega⟩ : Fin 2) then v x else O.zero) =
      v (⟨0, by omega⟩ : Fin m) := by
    rw [← finSumR_single (⟨0, by omega⟩ : Fin m) (v (⟨0, by omega⟩ : Fin m))]
    apply finSumR_congr; intro x
    by_cases hx0 : x = (⟨0, by omega⟩ : Fin m)
    · subst hx0; simp [initOwner2]
    · have hne : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
      simp [hx0, initOwner2, hne]
  have hsum1 : finSumR (fun x : Fin m => if x.val < 3 ∧ initOwner2 m x = (⟨1, by omega⟩ : Fin 2) then v x else O.zero) =
      O.add (v (⟨1, by omega⟩ : Fin m)) (v (⟨2, by omega⟩ : Fin m)) := by
    rw [← finSumR_single (⟨1, by omega⟩ : Fin m) (v (⟨1, by omega⟩ : Fin m)),
        ← finSumR_single (⟨2, by omega⟩ : Fin m) (v (⟨2, by omega⟩ : Fin m)), ← finSumR_add]
    apply finSumR_congr; intro x
    by_cases hx1 : x = (⟨1, by omega⟩ : Fin m)
    · subst hx1
      have hne2 : (⟨1, by omega⟩ : Fin m) ≠ (⟨2, by omega⟩ : Fin m) := by intro h; have := congrArg Fin.val h; simp at this
      simp [initOwner2, hne2, O.add_zero]
    · by_cases hx2 : x = (⟨2, by omega⟩ : Fin m)
      · subst hx2; simp [initOwner2, hx1, zero_add_R]
      · have hnot : ¬(x.val < 3 ∧ initOwner2 m x = (⟨1, by omega⟩ : Fin 2)) := by
          intro ⟨hlt3, hown⟩
          have hne1 : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
          have hne2 : x.val ≠ 2 := fun h => hx2 (Fin.ext h)
          have hx0 : x.val = 0 := by omega
          simp [initOwner2, hx0] at hown
        rw [ite_eq_right hnot]
        simp [hx1, hx2, O.add_zero]
  intro i j g hg hown
  have hj : j = (⟨0, by omega⟩ : Fin 2) ∨ j = (⟨1, by omega⟩ : Fin 2) := by
    have := j.isLt; by_cases h0 : j.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by dsimp only; omega))
  have hi : i = (⟨0, by omega⟩ : Fin 2) ∨ i = (⟨1, by omega⟩ : Fin 2) := by
    have := i.isLt; by_cases h0 : i.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by dsimp only; omega))
  rcases hj with hj0 | hj1
  · rw [hj0] at hown ⊢
    have hg0 : g = (⟨0, by omega⟩ : Fin m) := by
      apply Classical.byContradiction; intro hne
      have : g.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [initOwner2, this] at hown
    rw [hg0, hsum0, sub_self_R]
    apply finSumR_nonneg; intro x
    by_cases h : x.val < 3 ∧ initOwner2 m x = i
    · simp [h, (hv.1 x).1]
    · simp [h]; exact O.le_refl _
  · rw [hj1] at hown ⊢
    rw [hsum1]
    have hg12 : g = (⟨1, by omega⟩ : Fin m) ∨ g = (⟨2, by omega⟩ : Fin m) := by
      have hne0 : g.val ≠ 0 := by intro h0; simp [initOwner2, h0] at hown
      by_cases h1 : g.val = 1
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext (by dsimp only; omega))
    have hi_ge : O.le (v (⟨1, by omega⟩ : Fin m))
        (finSumR (fun x : Fin m => if x.val < 3 ∧ initOwner2 m x = i then v x else O.zero)) := by
      rcases hi with hi0 | hi1
      · rw [hi0, hsum0]; exact (hv.2 (⟨0, by omega⟩ : Fin m) (⟨1, by omega⟩ : Fin m) (by dsimp only; omega)).1
      · rw [hi1, hsum1]; exact le_add_of_nonneg_right_R (hv.1 _).1
    rcases hg12 with hg1 | hg2
    · rw [hg1, O.add_comm, O.sub_add_cancel]
      exact O.le_trans (hv.2 (⟨1, by omega⟩ : Fin m) (⟨2, by omega⟩ : Fin m) (by dsimp only; omega)).1 hi_ge
    · rw [hg2, O.sub_add_cancel]; exact hi_ge

#print axioms base3_unique_forcing_real
#print axioms lpt_upper_bound_real
#print axioms lptList_length
#print axioms sumStirling_two
#print axioms mem_lptList_iff
#print axioms lptList_pairwise_nonEquiv
#print axioms theoremC_universal_menu_existence
#print axioms theoremC_universal_menu_minimality_and_uniqueness
#print axioms comp_tree_depth_lower_bound
#print axioms comp_tree_depth_n2_lower
#print axioms comp_tree_depth_n2_upper

end EFXM1TheoremC
