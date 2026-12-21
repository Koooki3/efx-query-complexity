import EFXQuery.Common

/-!
# Theorem D: Computable Valuation-Free 2-Agent `k`-Witness EF1 (`(2k-1) ceilLog2 m + 4k - 3`)

Formalizes the simplified 2-agent unsorted `k`-witness EF1 algorithm (fixing M1's `+6` counterexample
on `m = 8` all-zero valuations by dropping redundant minimum-witness maintenance):
1. `runTheoremD` is **100% computable and valuation-FREE** (taking only `RawOracle m σ`).
2. `theoremD_identical_correct`: for ALL `OrderedAddVal α` (`Int`, `QVal`, `ℝ`), ALL `m ≥ 0, k ≥ 1`,
   ALL nonnegative `v : Fin m → α`, and ALL stateful adversarial `OracleSound v orc`,
   `runTheoremD m k orc s0` outputs a complete certified `k`-witness EF1 2-partition in at most
   `(2 * k - 1) * ceilLog2 m + 4 * k - 3` comparison queries (for `k = 2`: `3 * ceilLog2 m + 5`).
3. `theoremD_het2_cut_and_choose`: 2-agent heterogeneous Cut-and-Choose gives certified `k`-witness EF1
   for two distinct valuations `(v₁, v₂)` in at most `(2 * k - 1) * ceilLog2 m + 4 * k - 2` queries.
-/

namespace EFXQuery

/-- Disjoint 4-way partition state `(R, V, Lfree, W)` of `allFin m`:
    - High bundle `H = R ++ V` (with locked witnesses `V` at suffix).
    - Low bundle  `L = Lfree ++ W` (with locked witnesses `W` at suffix). -/
structure StateD (m : Nat) where
  R : List (Fin m)
  V : List (Fin m)
  Lfree : List (Fin m)
  W : List (Fin m)

def StateD.H {m : Nat} (S : StateD m) : List (Fin m) := S.R ++ S.V
def StateD.L {m : Nat} (S : StateD m) : List (Fin m) := S.Lfree ++ S.W

def StateD.StructValid {m : Nat} (S : StateD m) : Prop :=
  ∀ g : Fin m, countIn g S.R + countIn g S.V + countIn g S.Lfree + countIn g S.W = 1

private theorem list_nodup_of_count_le_one {m : Nat} {xs : List (Fin m)}
    (h : ∀ g, countIn g xs ≤ 1) : xs.Nodup :=
  nodup_of_countIn_le_one h

/-- Binary search in `R` maintaining `lo < hi`, using `steps` halving queries. -/
def binSearchCut {m : Nat} {σ : Type} (orc : RawOracle m σ)
    (R V L : List (Fin m)) (hpart : ∀ g, countIn g R + countIn g V + countIn g L = 1) :
    Nat → (lo hi : Nat) → lo < hi → hi ≤ R.length → ExecState m σ →
    { p : Nat × ExecState m σ // p.1 < R.length }
  | 0, lo, _, hlt, hle, es => ⟨(lo, es), by omega⟩
  | steps + 1, lo, hi, hlt, hle, es =>
    if h1 : hi - lo ≤ 1 then
      ⟨(lo, es), by omega⟩
    else
      let t := (lo + hi) / 2
      have hX_nd : (L ++ R.take t).Nodup := list_nodup_of_count_le_one (fun g => by
        rw [countIn_append]; have := list_take_drop_count R t g; have := hpart g; omega)
      have hY_nd : (V ++ R.drop t).Nodup := list_nodup_of_count_le_one (fun g => by
        rw [countIn_append]; have := list_take_drop_count R t g; have := hpart g; omega)
      let X : ValidBundle m := ⟨L ++ R.take t, hX_nd⟩
      let Y : ValidBundle m := ⟨V ++ R.drop t, hY_nd⟩
      let cmp := queryRaw orc es X Y
      if cmp.1 then
        binSearchCut orc R V L hpart steps t hi (by omega) hle cmp.2
      else
        binSearchCut orc R V L hpart steps lo t (by omega) (by omega) cmp.2

/-- Valuation-FREE computable single round of simplified Theorem D. -/
def roundDRaw {m : Nat} {σ : Type} (orc : RawOracle m σ) (k : Nat)
    (S : StateD m) (hs : S.StructValid) (es : ExecState m σ) :
    { p : Bool × StateD m × ExecState m σ // p.2.1.StructValid } :=
  if hdone : S.V.length ≥ k ∨ S.R = [] then
    ⟨(true, S, es), hs⟩
  else
    let hpartRVL : ∀ g, countIn g S.R + countIn g S.V + countIn g S.L = 1 := fun g => by
      unfold StateD.L; rw [countIn_append]; have := hs g; omega
    let stepAfterCheck (es0 : ExecState m σ) (doneEarly : Bool) :
        { p : Bool × StateD m × ExecState m σ // p.2.1.StructValid } :=
      if doneEarly then
        let S' : StateD m := { R := [], V := S.V, Lfree := S.Lfree ++ S.R, W := S.W }
        ⟨(true, S', es0), fun g => by
          dsimp only [S']; rw [countIn_nil, countIn_append]; have := hs g; omega⟩
      else
        have hR_pos : 0 < S.R.length := by
          cases h : S.R with | nil => exact False.elim (hdone (Or.inr h)) | cons _ _ => simp
        let bs := binSearchCut orc S.R S.V S.L hpartRVL (ceilLog2 m) 0 S.R.length hR_pos (Nat.le_refl _) es0
        let idx := bs.1.1
        have hidx : idx < S.R.length := bs.2
        let x := S.R[idx]'hidx
        let pref := S.R.take idx
        let suff := S.R.drop (idx + 1)
        have hR_split : ∀ g, countIn g pref + countIn g [x] + countIn g suff = countIn g S.R := by
          intro g
          have h1 : S.R.take idx ++ x :: S.R.drop (idx + 1) = S.R := by
            have := List.take_append_drop idx S.R
            have hd : S.R.drop idx = x :: S.R.drop (idx + 1) := by
              rw [List.drop_eq_getElem_cons hidx]
            rw [hd] at this; exact this
          have hc := congrArg (countIn g) h1
          rw [countIn_append, countIn_cons] at hc
          dsimp only [pref, suff]; simp only [countIn_cons, countIn_nil, Nat.add_zero]; omega
        have hA_nd : (S.V ++ suff).Nodup := list_nodup_of_count_le_one (fun g => by
          rw [countIn_append]; have := hR_split g; have := hs g; omega)
        have hB_nd : (S.L ++ pref).Nodup := list_nodup_of_count_le_one (fun g => by
          rw [countIn_append]; unfold StateD.L; rw [countIn_append]; have := hR_split g; have := hs g; omega)
        let A : ValidBundle m := ⟨S.V ++ suff, hA_nd⟩
        let B : ValidBundle m := ⟨S.L ++ pref, hB_nd⟩
        let cmp := queryRaw orc bs.1.2 A B
        let S' : StateD m :=
          if cmp.1 then
            { R := suff, V := S.V ++ [x], Lfree := S.Lfree ++ pref, W := S.W }
          else
            { R := S.Lfree ++ pref, V := S.W ++ [x], Lfree := suff, W := S.V }
        ⟨(false, S', cmp.2), fun g => by
          dsimp only [S']; cases cmp.1 <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, countIn_append]; have := hR_split g; have := hs g; omega)⟩
    if S.V = [] then
      stepAfterCheck es false
    else
      have hV_nd : S.V.Nodup := list_nodup_of_count_le_one (fun g => by have := hs g; omega)
      have hLR_nd : (S.L ++ S.R).Nodup := list_nodup_of_count_le_one (fun g => by
        rw [countIn_append]; unfold StateD.L; rw [countIn_append]; have := hs g; omega)
      let cmp0 := queryRaw orc es ⟨S.V, hV_nd⟩ ⟨S.L ++ S.R, hLR_nd⟩
      stepAfterCheck cmp0.2 (!cmp0.1)

def loopDRaw {m : Nat} {σ : Type} (orc : RawOracle m σ) (k : Nat) :
    Nat → (S : StateD m) → S.StructValid → ExecState m σ →
    { p : StateD m × ExecState m σ // p.1.StructValid }
  | 0, S, hs, es => ⟨(S, es), hs⟩
  | fuel + 1, S, hs, es =>
    let r := roundDRaw orc k S hs es
    if r.1.1 then ⟨(r.1.2.1, r.1.2.2), r.2⟩
    else loopDRaw orc k fuel r.1.2.1 r.2 r.1.2.2

def initStateD (m : Nat) : StateD m :=
  { R := allFin m, V := [], Lfree := [], W := [] }

theorem initStateD_struct (m : Nat) : (initStateD m).StructValid := fun g => by
  dsimp only [initStateD]; rw [countIn_allFin]; simp [countIn]

/-- **Computable, Valuation-Free Simplified Theorem D Algorithm**:
    Outputs `(H, L)` (a complete 2-partition of `allFin m`) and final `ExecState`. -/
def runTheoremD (m k : Nat) {σ : Type} (orc : RawOracle m σ) (s0 : σ) :
    (List (Fin m) × List (Fin m)) × ExecState m σ :=
  let final := loopDRaw orc k (2 * k - 1) (initStateD m) (initStateD_struct m) (initExecState s0)
  ((final.1.1.H, final.1.1.L), final.1.2)

/-! ## Section 2: Soundness & Exact `(2k-1) ceilLog2 m + 4k - 3` Query Bound -/

section SoundnessD

variable {α : Type} [O : OrderedAddVal α]

local infixl:65 " ⊞ " => OrderedAddVal.add
local infixl:65 " ⊟ " => OrderedAddVal.sub
local infix:50 " ≼ " => OrderedAddVal.le

def ValidD {m : Nat} (v : Fin m → α) (k : Nat) (S : StateD m) : Prop :=
  S.StructValid ∧
  S.V.length ≤ k ∧
  S.W.length ≤ k ∧
  listVal v S.L ≼ listVal v S.H ∧
  (∀ g ∈ S.V, (listVal v S.H ⊟ listVal v S.L) ≼ v g) ∧
  (∀ g ∈ S.W, (listVal v S.H ⊟ listVal v S.L) ≼ v g)

private theorem le_two_pow_ceilLog2D (m : Nat) : m ≤ 2 ^ ceilLog2 m := by
  have haux : ∀ (fuel n : Nat), n ≤ fuel → n ≤ 2 ^ ceilLog2Aux fuel n := by
    intro fuel
    induction fuel with
    | zero => intro n hn; cases n with | zero => simp [ceilLog2Aux] | succ _ => omega
    | succ f ih =>
      intro n hn; unfold ceilLog2Aux
      by_cases h1 : n ≤ 1
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        have hsub := ih ((n + 1) / 2) (by omega)
        have hpow : 2 ^ (1 + ceilLog2Aux f ((n + 1) / 2)) = 2 * 2 ^ ceilLog2Aux f ((n + 1) / 2) := by
          rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
        omega
  exact haux m m (Nat.le_refl m)

private theorem binSearchCut_spec {m : Nat} {v : Fin m → α} {σ : Type}
    {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (R V L : List (Fin m)) (hpart : ∀ g, countIn g R + countIn g V + countIn g L = 1) :
    ∀ (steps lo hi : Nat) (hlt : lo < hi) (hle : hi ≤ R.length) (es : ExecState m σ),
      hi - lo ≤ 2 ^ steps →
      listVal v (L ++ R.take lo) ≼ listVal v (V ++ R.drop lo) →
      listVal v (V ++ R.drop hi) ≼ listVal v (L ++ R.take hi) →
      let r := binSearchCut orc R V L hpart steps lo hi hlt hle es
      r.1.2.calls ≤ es.calls + steps ∧
      listVal v (L ++ R.take r.1.1) ≼ listVal v (V ++ R.drop r.1.1) ∧
      listVal v (V ++ R.drop (r.1.1 + 1)) ≼ listVal v (L ++ R.take (r.1.1 + 1)) := by
  intro steps
  induction steps with
  | zero =>
    intro lo hi hlt hle es hgap hlo hhi
    have hhi_eq : hi = lo + 1 := by simp at hgap; omega
    subst hhi_eq
    exact ⟨Nat.le_refl _, hlo, hhi⟩
  | succ s ih =>
    intro lo hi hlt hle es hgap hlo hhi
    unfold binSearchCut
    by_cases h1 : hi - lo ≤ 1
    · rw [dite_eq_left h1]
      have hhi_eq : hi = lo + 1 := by omega
      subst hhi_eq
      exact ⟨Nat.le_add_right .., hlo, hhi⟩
    · rw [dite_eq_right h1]; dsimp only
      let t := (lo + hi) / 2
      let X : ValidBundle m := ⟨L ++ R.take t, list_nodup_of_count_le_one (fun g => by
        rw [countIn_append]; have := list_take_drop_count R t g; have := hpart g; omega)⟩
      let Y : ValidBundle m := ⟨V ++ R.drop t, list_nodup_of_count_le_one (fun g => by
        rw [countIn_append]; have := list_take_drop_count R t g; have := hpart g; omega)⟩
      let cmp := queryRaw orc es X Y
      have hcalls1 : cmp.2.calls = es.calls + 1 := rfl
      have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hcb : cmp.1 = true
      · rw [ite_eq_left hcb]
        have hrec := ih t hi (by omega) hle cmp.2 (by dsimp only [t]; omega) (hsound.1 es.adv X Y hcb) hhi
        exact ⟨by have hc := hrec.1; dsimp only [cmp, X, Y, t] at hc hcalls1 ⊢; omega, hrec.2.1, hrec.2.2⟩
      · rw [ite_eq_right hcb]
        have hcb_f : cmp.1 = false := by cases h : cmp.1 <;> simp_all
        have hrec := ih lo t (by omega) (by omega) cmp.2 (by dsimp only [t]; omega) hlo (hsound.2 es.adv X Y hcb_f)
        exact ⟨by have hc := hrec.1; dsimp only [cmp, X, Y, t] at hc hcalls1 ⊢; omega, hrec.2.1, hrec.2.2⟩

private theorem roundDRaw_spec {m : Nat} {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (k : Nat) (S : StateD m) (hval : ValidD v k S)
    (hWlt : S.W.length < k ∨ S.V.length = k ∨ S.R = []) (es : ExecState m σ) :
    let r := roundDRaw orc k S hval.1 es
    ValidD v k r.1.2.1 ∧
    r.1.2.2.calls ≤ es.calls + (if S.V = [] then 0 else 1) + ceilLog2 m + 1 ∧
    (r.1.1 = true → r.1.2.1.V.length = k ∨ r.1.2.1.R = []) ∧
    (r.1.1 = false → r.1.2.1.V.length + r.1.2.1.W.length = S.V.length + S.W.length + 1 ∧
                      r.1.2.1.W.length < k) := by
  rcases hval with ⟨hs, hVk, hWk, hLH, hVdom, hWdom⟩
  unfold roundDRaw
  by_cases hdone : S.V.length ≥ k ∨ S.R = []
  · rw [dite_eq_left hdone]; dsimp only
    refine ⟨⟨hs, hVk, hWk, hLH, hVdom, hWdom⟩, by omega, ?_, fun h => by cases h⟩
    intro _
    rcases hdone with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr h2
  · rw [dite_eq_right hdone]; dsimp only
    have hVlt : S.V.length < k := by omega
    have hRne : S.R ≠ [] := fun h => hdone (Or.inr h)
    have hWlt' : S.W.length < k := by
      rcases hWlt with h1 | h2 | h3
      · exact h1
      · omega
      · exact False.elim (hRne h3)
    have hRpos : 0 < S.R.length := by cases h : S.R with | nil => exact False.elim (hRne h) | cons _ _ => simp
    have hRlen_le : S.R.length ≤ m := length_le_m_of_count_le_one S.R (fun g => by have := hs g; omega)
    have hstep_main : ∀ (es0 : ExecState m σ),
        listVal v S.V ≼ listVal v (S.L ++ S.R) →
        let hpartRVL : ∀ g, countIn g S.R + countIn g S.V + countIn g S.L = 1 := fun g => by
          unfold StateD.L; rw [countIn_append]; have := hs g; omega
        let bs := binSearchCut orc S.R S.V S.L hpartRVL (ceilLog2 m) 0 S.R.length hRpos (Nat.le_refl _) es0
        let idx := bs.1.1
        let x := S.R[idx]'bs.2
        let pref := S.R.take idx
        let suff := S.R.drop (idx + 1)
        let A : ValidBundle m := ⟨S.V ++ suff, list_nodup_of_count_le_one (fun g => by
          rw [countIn_append]
          have h1 : S.R.take idx ++ x :: S.R.drop (idx + 1) = S.R := by
            have := List.take_append_drop idx S.R; rw [List.drop_eq_getElem_cons bs.2] at this; exact this
          have hc := congrArg (countIn g) h1; rw [countIn_append, countIn_cons] at hc
          dsimp only [suff]; have := hs g; omega)⟩
        let B : ValidBundle m := ⟨S.L ++ pref, list_nodup_of_count_le_one (fun g => by
          rw [countIn_append]; unfold StateD.L; rw [countIn_append]
          have h1 : S.R.take idx ++ x :: S.R.drop (idx + 1) = S.R := by
            have := List.take_append_drop idx S.R; rw [List.drop_eq_getElem_cons bs.2] at this; exact this
          have hc := congrArg (countIn g) h1; rw [countIn_append, countIn_cons] at hc
          dsimp only [pref]; have := hs g; omega)⟩
        let cmp := queryRaw orc bs.1.2 A B
        let S' : StateD m := if cmp.1 then
            { R := suff, V := S.V ++ [x], Lfree := S.Lfree ++ pref, W := S.W }
          else
            { R := S.Lfree ++ pref, V := S.W ++ [x], Lfree := suff, W := S.V }
        ValidD v k S' ∧
        cmp.2.calls ≤ es0.calls + ceilLog2 m + 1 ∧
        S'.V.length + S'.W.length = S.V.length + S.W.length + 1 ∧
        S'.W.length < k := by
      intro es0 hV_le_LR
      have hpartRVL : ∀ g, countIn g S.R + countIn g S.V + countIn g S.L = 1 := fun g => by
        unfold StateD.L; rw [countIn_append]; have := hs g; omega
      have hlo0 : listVal v (S.L ++ S.R.take 0) ≼ listVal v (S.V ++ S.R.drop 0) := by
        simp only [List.take_zero, List.append_nil, List.drop_zero, listVal_append]
        rw [O.add_comm]; unfold StateD.H at hLH; rw [listVal_append] at hLH; exact hLH
      have hhi0 : listVal v (S.V ++ S.R.drop S.R.length) ≼ listVal v (S.L ++ S.R.take S.R.length) := by
        simp only [List.drop_length, List.append_nil, List.take_length]; exact hV_le_LR
      have hpow := le_two_pow_ceilLog2D m
      have hbs := binSearchCut_spec hsound S.R S.V S.L hpartRVL (ceilLog2 m) 0 S.R.length hRpos (Nat.le_refl _) es0
        (by omega) hlo0 hhi0
      let bs := binSearchCut orc S.R S.V S.L hpartRVL (ceilLog2 m) 0 S.R.length hRpos (Nat.le_refl _) es0
      let idx := bs.1.1
      have hidx : idx < S.R.length := bs.2
      let x := S.R[idx]'hidx
      let pref := S.R.take idx
      let suff := S.R.drop (idx + 1)
      have hR_app : pref ++ x :: suff = S.R := by
        have := List.take_append_drop idx S.R; rw [List.drop_eq_getElem_cons hidx] at this; exact this
      have hR_take1 : S.R.take (idx + 1) = pref ++ [x] := by
        dsimp only [pref, x]; rw [List.take_succ_eq_append_getElem hidx]
      have hR_drop0 : S.R.drop idx = x :: suff := List.drop_eq_getElem_cons hidx
      have hB_le_Ax : listVal v (S.L ++ pref) ≼ listVal v (S.V ++ suff) ⊞ v x := by
        have h1 : listVal v (S.L ++ pref) ≼ listVal v (S.V ++ x :: suff) := by
          rw [← hR_drop0]; exact hbs.2.1
        rw [listVal_append v S.V (x :: suff), listVal_cons] at h1
        have h2 : listVal v S.V ⊞ (v x ⊞ listVal v suff) = listVal v (S.V ++ suff) ⊞ v x := by
          rw [listVal_append, O.add_comm (v x) (listVal v suff), ← O.add_assoc]
        rwa [h2] at h1
      have hA_le_Bx : listVal v (S.V ++ suff) ≼ listVal v (S.L ++ pref) ⊞ v x := by
        have h1 : listVal v (S.V ++ suff) ≼ listVal v (S.L ++ (pref ++ [x])) := by
          rw [← hR_take1]; exact hbs.2.2
        have h2 : listVal v (S.L ++ (pref ++ [x])) = listVal v (S.L ++ pref) ⊞ v x := by
          rw [listVal_append, listVal_append, listVal_cons, listVal_nil, O.add_zero,
              ← O.add_assoc, ← listVal_append]
        rwa [h2] at h1
      have hH_eq : listVal v S.H = listVal v (S.V ++ suff) ⊞ listVal v pref ⊞ v x := by
        unfold StateD.H
        have hlv : listVal v S.R = listVal v pref ⊞ (v x ⊞ listVal v suff) := by
          have := (congrArg (listVal v) hR_app.symm).trans (listVal_append v pref (x :: suff))
          rw [listVal_cons] at this; exact this
        rw [listVal_append, hlv, listVal_append]
        calc (listVal v pref ⊞ (v x ⊞ listVal v suff)) ⊞ listVal v S.V
          _ = listVal v S.V ⊞ (listVal v pref ⊞ (listVal v suff ⊞ v x)) := by
                rw [O.add_comm _ (listVal v S.V), O.add_comm (v x) (listVal v suff)]
          _ = listVal v S.V ⊞ ((listVal v suff ⊞ listVal v pref) ⊞ v x) := by
                rw [← O.add_assoc (listVal v pref) (listVal v suff) (v x), O.add_comm (listVal v pref) (listVal v suff)]
          _ = (listVal v S.V ⊞ listVal v suff) ⊞ listVal v pref ⊞ v x := by
                rw [← O.add_assoc (listVal v S.V) (listVal v suff ⊞ listVal v pref) (v x), ← O.add_assoc]
      have hL_le_B : listVal v S.L ≼ listVal v (S.L ++ pref) := by
        rw [listVal_append]; exact le_add_of_nonneg_right (listVal_nonneg hv pref)
      have hR_split_cnt : ∀ g, countIn g pref + countIn g [x] + countIn g suff = countIn g S.R := by
        intro g; have hc := congrArg (countIn g) hR_app
        rw [countIn_append, countIn_cons] at hc; simp only [countIn_cons, countIn_nil, Nat.add_zero]; omega
      let A : ValidBundle m := ⟨S.V ++ suff, list_nodup_of_count_le_one (fun g => by
        rw [countIn_append]; have := hR_split_cnt g; have := hs g; omega)⟩
      let B : ValidBundle m := ⟨S.L ++ pref, list_nodup_of_count_le_one (fun g => by
        rw [countIn_append]; unfold StateD.L; rw [countIn_append]; have := hR_split_cnt g; have := hs g; omega)⟩
      let cmp := queryRaw orc bs.1.2 A B
      have hc_bs : bs.1.2.calls ≤ es0.calls + ceilLog2 m := hbs.1
      have hc_cmp : cmp.2.calls ≤ es0.calls + ceilLog2 m + 1 := by
        change bs.1.2.calls + 1 ≤ es0.calls + ceilLog2 m + 1; omega
      dsimp only
      by_cases hcb : cmp.1 = true
      · rw [ite_eq_left hcb]
        have hA_le_B : listVal v (S.V ++ suff) ≼ listVal v (S.L ++ pref) := hsound.1 bs.1.2.adv A B hcb
        let S' : StateD m := { R := suff, V := S.V ++ [x], Lfree := S.Lfree ++ pref, W := S.W }
        have hS'_H : listVal v S'.H = listVal v (S.V ++ suff) ⊞ v x := by
          unfold StateD.H; dsimp only [S']
          rw [listVal_append, listVal_append, listVal_append, listVal_cons, listVal_nil, O.add_zero,
              O.add_comm (listVal v suff) (listVal v S.V ⊞ v x), O.add_assoc, O.add_comm (v x) (listVal v suff), ← O.add_assoc]
        have hS'_L : listVal v S'.L = listVal v (S.L ++ pref) := by
          unfold StateD.L; dsimp only [S']
          rw [listVal_append, listVal_append, listVal_append, listVal_append,
              O.add_assoc, O.add_comm (listVal v pref) (listVal v S.W), ← O.add_assoc]
        have hgap_le_x : listVal v S'.H ⊟ listVal v S'.L ≼ v x := by
          rw [hS'_H, hS'_L]; apply spread_le_of_sub_le
          rw [O.sub_add_cancel]; exact hA_le_B
        have hgap_mono : listVal v S'.H ⊟ listVal v S'.L ≼ listVal v S.H ⊟ listVal v S.L := by
          rw [hS'_H, hS'_L]
          have hH'_le_H : listVal v (S.V ++ suff) ⊞ v x ≼ listVal v S.H := by
            rw [hH_eq, O.add_assoc, O.add_comm (listVal v pref) (v x), ← O.add_assoc]
            exact le_add_of_nonneg_right (listVal_nonneg hv pref)
          exact O.le_trans (sub_le_sub_right hH'_le_H _) (sub_le_sub_left hL_le_B _)
        have hS'_struct : S'.StructValid := fun g => by
          dsimp only [S']; rw [countIn_append, countIn_append]; have := hR_split_cnt g; have := hs g; omega
        refine ⟨⟨hS'_struct, by dsimp only [S']; simp; omega, hWk, by rw [hS'_H, hS'_L]; exact hB_le_Ax, ?_, ?_⟩,
                hc_cmp, by dsimp only [S']; simp; omega, hWlt'⟩
        · intro g hg; dsimp only [S'] at hg
          rcases List.mem_append.mp hg with h1 | h2
          · exact O.le_trans hgap_mono (hVdom g h1)
          · rcases List.mem_singleton.mp h2 with rfl; exact hgap_le_x
        · intro g hg; exact O.le_trans hgap_mono (hWdom g hg)
      · rw [ite_eq_right hcb]
        have hcb_f : cmp.1 = false := by cases h : cmp.1 <;> simp_all
        have hB_le_A : listVal v (S.L ++ pref) ≼ listVal v (S.V ++ suff) := hsound.2 bs.1.2.adv A B hcb_f
        let S' : StateD m := { R := S.Lfree ++ pref, V := S.W ++ [x], Lfree := suff, W := S.V }
        have hS'_H : listVal v S'.H = listVal v (S.L ++ pref) ⊞ v x := by
          unfold StateD.H StateD.L; dsimp only [S']
          rw [listVal_append, listVal_append, listVal_append, listVal_append, listVal_append,
              listVal_cons, listVal_nil, O.add_zero]
          calc (listVal v S.Lfree ⊞ listVal v pref) ⊞ (listVal v S.W ⊞ v x)
            _ = (listVal v S.Lfree ⊞ listVal v pref ⊞ listVal v S.W) ⊞ v x := by rw [← O.add_assoc]
            _ = ((listVal v S.Lfree ⊞ listVal v S.W) ⊞ listVal v pref) ⊞ v x := by
                  rw [O.add_assoc (listVal v S.Lfree), O.add_comm (listVal v pref) (listVal v S.W), ← O.add_assoc]
        have hS'_L : listVal v S'.L = listVal v (S.V ++ suff) := by
          unfold StateD.L; dsimp only [S']; rw [listVal_append, listVal_append, O.add_comm]
        have hgap_le_x : listVal v S'.H ⊟ listVal v S'.L ≼ v x := by
          rw [hS'_H, hS'_L]; apply spread_le_of_sub_le
          rw [O.sub_add_cancel]; exact hB_le_A
        have hgap_mono : listVal v S'.H ⊟ listVal v S'.L ≼ listVal v S.H ⊟ listVal v S.L := by
          rw [hS'_H, hS'_L]
          have hL_le_A : listVal v S.L ≼ listVal v (S.V ++ suff) := O.le_trans hL_le_B hB_le_A
          have hB_eq : listVal v (S.L ++ pref) ⊞ v x = listVal v S.L ⊞ listVal v pref ⊞ v x := by
            rw [listVal_append]
          rw [hB_eq, hH_eq]
          have h1 : listVal v S.L ⊞ listVal v pref ⊞ v x ≼ listVal v (S.V ++ suff) ⊞ listVal v pref ⊞ v x :=
            add_le_add_right (add_le_add_right hL_le_A _) _
          exact O.le_trans (sub_le_sub_right h1 _) (sub_le_sub_left hL_le_A _)
        have hS'_struct : S'.StructValid := fun g => by
          dsimp only [S']; rw [countIn_append, countIn_append]; have := hR_split_cnt g; have := hs g; omega
        refine ⟨⟨hS'_struct, by dsimp only [S']; simp; omega, by dsimp only [S']; omega, by rw [hS'_H, hS'_L]; exact hA_le_Bx, ?_, ?_⟩,
                hc_cmp, by dsimp only [S']; simp; omega, hVlt⟩
        · intro g hg; dsimp only [S'] at hg
          rcases List.mem_append.mp hg with h1 | h2
          · exact O.le_trans hgap_mono (hWdom g h1)
          · rcases List.mem_singleton.mp h2 with rfl; exact hgap_le_x
        · intro g hg; exact O.le_trans hgap_mono (hVdom g hg)
    by_cases hV0 : S.V = []
    · rw [ite_eq_left hV0, ite_eq_right Bool.false_ne_true]
      have h0 : listVal v S.V ≼ listVal v (S.L ++ S.R) := by
        rw [hV0, listVal_nil]; exact listVal_nonneg hv _
      have hm := hstep_main es h0
      refine ⟨hm.1, ?_, (fun h => by cases h), (fun _ => ⟨hm.2.2.1, hm.2.2.2⟩)⟩
      rw [ite_eq_left hV0]
      exact Nat.le_trans hm.2.1 (by omega)
    · rw [ite_eq_right hV0]
      let X0 : ValidBundle m := ⟨S.V, list_nodup_of_count_le_one (fun g => by have := hs g; omega)⟩
      let Y0 : ValidBundle m := ⟨S.L ++ S.R, list_nodup_of_count_le_one (fun g => by
        rw [countIn_append]; unfold StateD.L; rw [countIn_append]; have := hs g; omega)⟩
      let cmp0 := queryRaw orc es X0 Y0
      have hc0 : cmp0.2.calls = es.calls + 1 := rfl
      by_cases hcb0 : cmp0.1 = true
      · have hnot : ¬((!cmp0.1) = true) := by simp [hcb0]
        rw [ite_eq_right hnot]
        have hm := hstep_main cmp0.2 (hsound.1 es.adv X0 Y0 hcb0)
        refine ⟨hm.1, ?_, (fun h => by cases h), (fun _ => ⟨hm.2.2.1, hm.2.2.2⟩)⟩
        simp only [hV0, ↓reduceIte]
        have hc := hm.2.1
        dsimp only [cmp0, X0, Y0] at hc hc0 ⊢; omega
      · have hcb0_f : cmp0.1 = false := by cases h : cmp0.1 <;> simp_all
        have hnot : (!cmp0.1) = true := by simp [hcb0_f]
        rw [ite_eq_left hnot]
        have hLR_le_V : listVal v (S.L ++ S.R) ≼ listVal v S.V := hsound.2 es.adv X0 Y0 hcb0_f
        let S' : StateD m := { R := [], V := S.V, Lfree := S.Lfree ++ S.R, W := S.W }
        have hS'_H : listVal v S'.H = listVal v S.V := by unfold StateD.H; dsimp only [S']; rfl
        have hS'_L : listVal v S'.L = listVal v (S.L ++ S.R) := by
          unfold StateD.L; dsimp only [S']
          rw [listVal_append, listVal_append, listVal_append, listVal_append,
              O.add_assoc, O.add_comm (listVal v S.R) (listVal v S.W), ← O.add_assoc]
        have hV_le_H : listVal v S.V ≼ listVal v S.H := by
          unfold StateD.H; rw [listVal_append, O.add_comm]; exact le_add_of_nonneg_right (listVal_nonneg hv S.R)
        have hL_le_LR : listVal v S.L ≼ listVal v (S.L ++ S.R) := by
          rw [listVal_append]; exact le_add_of_nonneg_right (listVal_nonneg hv S.R)
        have hgap_mono : listVal v S'.H ⊟ listVal v S'.L ≼ listVal v S.H ⊟ listVal v S.L := by
          rw [hS'_H, hS'_L]; exact O.le_trans (sub_le_sub_right hV_le_H _) (sub_le_sub_left hL_le_LR _)
        refine ⟨⟨(fun g => by dsimp only [S']; rw [countIn_nil, countIn_append]; have := hs g; omega),
                 hVk, hWk, by rw [hS'_H, hS'_L]; exact hLR_le_V,
                 (fun g hg => O.le_trans hgap_mono (hVdom g hg)),
                 (fun g hg => O.le_trans hgap_mono (hWdom g hg))⟩,
                by simp only [hV0, ↓reduceIte]; dsimp only [cmp0, X0, Y0] at hc0 ⊢; omega,
                fun _ => Or.inr rfl, fun h => by cases h⟩

private theorem loopDRaw_spec {m : Nat} {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (k : Nat) :
    ∀ (fuel : Nat) (S : StateD m) (hval : ValidD v k S)
      (_hfuel : S.V.length + S.W.length + fuel ≥ 2 * k - 1)
      (_hWlt : S.W.length < k ∨ S.V.length = k ∨ S.R = [])
      (es : ExecState m σ),
      let r := loopDRaw orc k fuel S hval.1 es
      ValidD v k r.1.1 ∧
      (r.1.1.V.length = k ∨ r.1.1.R = []) ∧
      r.1.2.calls ≤ es.calls + fuel * (ceilLog2 m + 2) - (if S.V = [] ∧ 1 ≤ fuel then 1 else 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro S hval hfuel hWlt es
    have hdone : S.V.length = k ∨ S.R = [] := by
      have h1 := hval.2.1
      rcases hWlt with hW | hV | hR
      · exact Or.inl (by omega)
      · exact Or.inl hV
      · exact Or.inr hR
    exact ⟨hval, hdone, by simp [loopDRaw]⟩
  | succ f ih =>
    intro S hval hfuel hWlt es
    unfold loopDRaw; dsimp only
    let rd := roundDRaw orc k S hval.1 es
    have hrd := roundDRaw_spec hv hsound k S hval hWlt es
    rcases hrd with ⟨hval1, hc1, hdone1, hcont1⟩
    by_cases hb : rd.1.1 = true
    · rw [ite_eq_left hb]
      refine ⟨hval1, hdone1 hb, ?_⟩
      change rd.1.2.2.calls ≤ es.calls + (f + 1) * (ceilLog2 m + 2) - (if S.V = [] ∧ 1 ≤ f + 1 then 1 else 0)
      change rd.1.2.2.calls ≤ es.calls + (if S.V = [] then 0 else 1) + ceilLog2 m + 1 at hc1
      have hmul : (f + 1) * (ceilLog2 m + 2) = f * (ceilLog2 m + 2) + (ceilLog2 m + 2) := Nat.succ_mul f _
      by_cases hV0 : S.V = [] <;> simp [hV0] at hc1 ⊢ <;> omega
    · rw [ite_eq_right hb]
      have hbf : rd.1.1 = false := by cases h : rd.1.1 <;> simp_all
      rcases hcont1 hbf with ⟨hinc, hWlt1⟩
      change rd.1.2.1.V.length + rd.1.2.1.W.length = S.V.length + S.W.length + 1 at hinc
      have hrec := ih rd.1.2.1 hval1 (by omega) (Or.inl hWlt1) rd.1.2.2
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      change (loopDRaw orc k f rd.1.2.1 rd.2 rd.1.2.2).1.2.calls ≤
        es.calls + (f + 1) * (ceilLog2 m + 2) - (if S.V = [] ∧ 1 ≤ f + 1 then 1 else 0)
      change rd.1.2.2.calls ≤ es.calls + (if S.V = [] then 0 else 1) + ceilLog2 m + 1 at hc1
      have hc2 := hrec.2.2
      have hmul : (f + 1) * (ceilLog2 m + 2) = f * (ceilLog2 m + 2) + (ceilLog2 m + 2) := Nat.succ_mul f _
      by_cases hV0 : S.V = [] <;> simp [hV0] at hc1 ⊢ <;> omega

private theorem stateD_certified {m : Nat} {v : Fin m → α} {k : Nat}
    (hv : ∀ g, O.zero ≼ v g) {S : StateD m} (hval : ValidD v k S)
    (hdone : S.V.length = k ∨ S.R = []) :
    IsCertifiedKWitnessEF1Alloc v k [S.H, S.L] := by
  rcases hval with ⟨hs, hVk, _, hLH, hVdom, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro g; unfold StateD.H StateD.L sumNat
    simp only [List.map_cons, List.map_nil, countIn_append, sumNat, Nat.add_zero]
    have := hs g; omega
  · intro B hB
    rcases List.mem_cons.mp hB with rfl | hB'
    · exact list_nodup_of_count_le_one (fun g => by unfold StateD.H; rw [countIn_append]; have := hs g; omega)
    · rcases List.mem_cons.mp hB' with rfl | hB''
      · exact list_nodup_of_count_le_one (fun g => by unfold StateD.L; rw [countIn_append]; have := hs g; omega)
      · cases hB''
  · intro B hB C hC idx hidx htail
    rcases List.mem_cons.mp hB with rfl | hB'
    · have hg_in_V : S.H[idx]'hidx ∈ S.V := by
        unfold StateD.H at hidx htail ⊢
        rcases hdone with hVk_eq | hR_nil
        · have hlen := List.length_append (as := S.R) (bs := S.V)
          have hge : S.R.length ≤ idx := by omega
          rw [List.getElem_append_right hge]; exact List.getElem_mem _
        · have hge : S.R.length ≤ idx := by rw [hR_nil]; exact Nat.zero_le idx
          rw [List.getElem_append_right hge]; exact List.getElem_mem _
      have hsub_le_L : listVal v S.H ⊟ v (S.H[idx]'hidx) ≼ listVal v S.L :=
        sub_le_of_spread_le (O.le_refl _) (hVdom _ hg_in_V)
      rcases List.mem_cons.mp hC with rfl | hC'
      · exact sub_le_self_of_nonneg (hv _)
      · rcases List.mem_cons.mp hC' with rfl | hC''
        · exact hsub_le_L
        · cases hC''
    · rcases List.mem_cons.mp hB' with rfl | hB''
      · rcases List.mem_cons.mp hC with rfl | hC'
        · exact O.le_trans (sub_le_self_of_nonneg (hv _)) hLH
        · rcases List.mem_cons.mp hC' with rfl | hC''
          · exact sub_le_self_of_nonneg (hv _)
          · cases hC''
      · cases hB''

/-- **Theorem D (2-Agent Identical, Unsorted, Arbitrary Adversarial Ties)**:
    Computable valuation-free `runTheoremD` achieves complete certified `k`-witness EF1 in at most
    `(2 * k - 1) * ceilLog2 m + 4 * k - 3` comparison queries (for `k = 2`: `3 * ceilLog2 m + 5`). -/
theorem theoremD_identical_correct {m k : Nat} (hk : 1 ≤ k) {v : Fin m → α} {σ : Type}
    (hv : ∀ g, O.zero ≼ v g) {orc : RawOracle m σ} (hsound : OracleSound v orc) (s0 : σ) :
    let res := runTheoremD m k orc s0
    IsCertifiedKWitnessEF1Alloc v k [res.1.1, res.1.2] ∧
    res.2.calls ≤ (2 * k - 1) * ceilLog2 m + 4 * k - 3 := by
  have hinit : ValidD v k (initStateD m) := by
    refine ⟨initStateD_struct m, by simp [initStateD], by simp [initStateD], ?_,
            (fun _ h => by cases h), (fun _ h => by cases h)⟩
    unfold StateD.L StateD.H initStateD
    simp only [List.append_nil, listVal_nil]
    exact listVal_nonneg hv _
  unfold runTheoremD; dsimp only
  have hloop := loopDRaw_spec hv hsound k (2 * k - 1) (initStateD m) hinit (by simp [initStateD])
    (Or.inl (by simp [initStateD]; omega)) (initExecState s0)
  refine ⟨stateD_certified hv hloop.1 hloop.2.1, ?_⟩
  have hc := hloop.2.2
  have hc0 : (initExecState (m := m) s0).calls = 0 := rfl
  have hV0 : (initStateD m).V = [] := rfl
  have h1 : 1 ≤ 2 * k - 1 := by omega
  have hcond : ((initStateD m).V = [] ∧ 1 ≤ 2 * k - 1) := ⟨hV0, h1⟩
  rw [hc0, ite_eq_left hcond] at hc
  have hmul : (2 * k - 1) * (ceilLog2 m + 2) = (2 * k - 1) * ceilLog2 m + (2 * k - 1) * 2 :=
    Nat.mul_add ..
  change (loopDRaw orc k (2 * k - 1) (initStateD m) (initStateD_struct m) (initExecState s0)).1.2.calls ≤
    (2 * k - 1) * ceilLog2 m + 4 * k - 3
  omega

/-- **Theorem D (2-Agent Heterogeneous Cut-and-Choose)**:
    Run `runTheoremD` using Agent 1's oracle to obtain `(H, L)`, then let Agent 2 compare `H` vs `L`
    in 1 additional query: total queries `≤ (2 * k - 1) * ceilLog2 m + 4 * k - 2`. -/
theorem theoremD_het2_cut_and_choose {m k : Nat} (hk : 1 ≤ k)
    {v₁ v₂ : Fin m → α} {σ₁ σ₂ : Type}
    (hv₁ : ∀ g, O.zero ≼ v₁ g) (hv₂ : ∀ g, O.zero ≼ v₂ g)
    {orc₁ : RawOracle m σ₁} (hs₁ : OracleSound v₁ orc₁)
    {orc₂ : RawOracle m σ₂} (hs₂ : OracleSound v₂ orc₂)
    (s₁ : σ₁) (s₂ : σ₂) :
    let r₁ := runTheoremD m k orc₁ s₁
    let hpart := (theoremD_identical_correct hk hv₁ hs₁ s₁).1
    let hH_nd : r₁.1.1.Nodup := hpart.2.1 r₁.1.1 (List.mem_cons_self ..)
    let hL_nd : r₁.1.2.Nodup := hpart.2.1 r₁.1.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    let cmp₂ := queryRaw orc₂ (initExecState s₂) ⟨r₁.1.1, hH_nd⟩ ⟨r₁.1.2, hL_nd⟩
    let B₁ := if cmp₂.1 then r₁.1.1 else r₁.1.2
    let B₂ := if cmp₂.1 then r₁.1.2 else r₁.1.1
    -- Complete partition, Agent 2 is completely envy-free, Agent 1 is certified k-witness EF1,
    -- and total queries across both agents ≤ (2k-1) ceilLog2 m + 4k - 2:
    (∀ g, countIn g B₁ + countIn g B₂ = 1) ∧
    listVal v₂ B₁ ≼ listVal v₂ B₂ ∧
    (∀ idx (hidx : idx < B₂.length), B₂.length - k ≤ idx →
      listVal v₁ B₂ ⊟ v₁ (B₂[idx]'hidx) ≼ listVal v₁ B₁) ∧
    r₁.2.calls + cmp₂.2.calls ≤ (2 * k - 1) * ceilLog2 m + 4 * k - 2 := by
  have _ := hv₂
  dsimp only
  have h1 := theoremD_identical_correct hk hv₁ hs₁ s₁
  rcases h1 with ⟨⟨hcov, hnd, hcert⟩, hq1⟩
  let r₁ := runTheoremD m k orc₁ s₁
  have hH_nd : r₁.1.1.Nodup := hnd r₁.1.1 (List.mem_cons_self ..)
  have hL_nd : r₁.1.2.Nodup := hnd r₁.1.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  let X : ValidBundle m := ⟨r₁.1.1, hH_nd⟩
  let Y : ValidBundle m := ⟨r₁.1.2, hL_nd⟩
  let cmp₂ := queryRaw orc₂ (initExecState s₂) X Y
  have hq2 : cmp₂.2.calls = 1 := rfl
  have hq1' : r₁.2.calls ≤ (2 * k - 1) * ceilLog2 m + 4 * k - 3 := hq1
  have hcov_pair : ∀ g, countIn g r₁.1.1 + countIn g r₁.1.2 = 1 := fun g => by
    have := hcov g; unfold sumNat at this; simp at this; exact this
  by_cases hcb : cmp₂.1 = true
  · rw [ite_eq_left hcb, ite_eq_left hcb]
    refine ⟨hcov_pair, hs₂.1 s₂ X Y hcb, ?_, by change r₁.2.calls + cmp₂.2.calls ≤ _; omega⟩
    intro idx hidx htail
    exact hcert r₁.1.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) r₁.1.1 (List.mem_cons_self ..) idx hidx htail
  · have hcb_f : cmp₂.1 = false := by cases h : cmp₂.1 <;> simp_all
    rw [ite_eq_right hcb, ite_eq_right hcb]
    refine ⟨fun g => by have := hcov_pair g; dsimp only [r₁] at this; omega, hs₂.2 s₂ X Y hcb_f, ?_,
            by change r₁.2.calls + cmp₂.2.calls ≤ _; omega⟩
    intro idx hidx htail
    exact hcert r₁.1.1 (List.mem_cons_self ..) r₁.1.2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) idx hidx htail

end SoundnessD

#print axioms runTheoremD
#print axioms theoremD_identical_correct
#print axioms theoremD_het2_cut_and_choose

end EFXQuery
