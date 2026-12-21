/-
  EFXQuery.SortLPT: Computable, Valuation-Free, Adversarial-Tie-Safe Sort + LPT
  for Exact Complete EFX₀ Across All `n ≥ 1, m ≥ 0`
  (Lean 4.35.0-rc2, zero external dependencies, zero `sorry`).

  Proves (Proposition 4.6):
    1. `runSortLPTEFX0`: deterministic, valuation-free binary-insertion sort followed by
       binary-insertion LPT over `n` initially empty bundles (`0` queries when `m ≤ n`).
    2. `sort_lpt_efx0_correct`: over any totally ordered abelian group `OrderedAddVal α`,
       any nonnegative additive valuation `v : Fin m → α`, and any consistent stateful
       adversarial comparison oracle `RawOracle m σ`, outputs a complete `EFX₀` allocation
       of length `n` using `0` queries when `m ≤ n` and at most
       `binSortRangeBound 0 m + m * ceilLog2 n` (= `∑_{i=1}^{m-1} lg_+(i+1) + m * lg_+(n)`)
       queries when `m > n`.
    3. `sort_lpt_efx0_valuation_independent`: standard-axiom answer-history
       replay determinism and exact call accounting `calls = trace.length`.
-/

import EFXQuery.SparseUpperBound

namespace EFXQuery

/-- Exact cumulative binary-insertion comparison budget starting from sorted prefix length `start`
    for `len` insertions: `binSortRangeBound 0 m = ∑_{i=0}^{m-1} ceilLog2 (i + 1) = ∑_{i=1}^{m-1} ceilLog2 (i + 1)`. -/
def binSortRangeBound (start : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => ceilLog2 (start + 1) + binSortRangeBound (start + 1) k

/-- Exact worst-case comparison-query upper bound of Proposition 4.6 (`0` when `m ≤ n`). -/
def sortLPTQueryBound (n m : Nat) : Nat :=
  if m ≤ n then 0 else binSortRangeBound 0 m + m * ceilLog2 n

/-- **Computable, Valuation-Free Adversarial-Tie-Safe Sort + LPT (`runSortLPTEFX0`)**:
    - When `m ≤ n`: assigns at most one singleton good per agent in `0` queries.
    - When `m > n`: binary-insertion sorts `allFin m` in descending order, then runs
      binary-insertion LPT across `n` initially empty bundles via `localLPTLoop`. -/
def runSortLPTEFX0 (n m : Nat) {σ : Type} (orc : RawOracle m σ) (s0 : σ) :
    List (List (Fin m)) × ExecState m σ :=
  if m ≤ n then
    ((allFin m).map (fun g => [g]) ++ List.replicate (n - m) [], initExecState (m := m) s0)
  else
    let (sortedDesc, st1) := binSortKeyRaw id false orc (initExecState (m := m) s0) (allFin m)
    let initBundles : List (ValidBundle m) := List.replicate n ⟨[], List.nodup_nil⟩
    let (finalOrd, st2) := localLPTLoop orc st1 initBundles sortedDesc
    (finalOrd.map ValidBundle.items, st2)

private theorem binSortKeyAux_exact_spec {α : Type} [O : OrderedAddVal α] {A : Type} [DecidableEq A]
    {m : Nat} {σ : Type} {v : Fin m → α} {orc : RawOracle m σ} (hsound : OracleSound v orc)
    (keyOf : A → Fin m) (asc : Bool) :
    ∀ (xs acc : List A) (st : ExecState m σ),
      PairwiseOrd (fun a => v (keyOf a)) asc acc →
      let res := binSortKeyAux keyOf asc orc st acc xs
      res.1.length = acc.length + xs.length ∧
      (∀ a, countEq a res.1 = countEq a acc + countEq a xs) ∧
      PairwiseOrd (fun a => v (keyOf a)) asc res.1 ∧
      res.2.calls ≤ st.calls + binSortRangeBound acc.length xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro acc st hord
    exact ⟨by simp [binSortKeyAux], fun _ => by simp [binSortKeyAux, countEq], hord,
           by simp [binSortKeyAux, binSortRangeBound]⟩
  | cons x rest ih =>
    intro acc st hord
    unfold binSortKeyAux
    have hins := binInsertKeyRaw_spec hsound keyOf asc st acc x hord
    generalize hr : binInsertKeyRaw keyOf asc orc st acc x = r at hins ⊢
    rcases r with ⟨acc1, st1⟩; dsimp only at hins ⊢
    have hsub := ih acc1 st1 hins.2.2.1
    refine ⟨by simp [hsub.1, hins.1]; omega, fun a => ?_, hsub.2.2.1, ?_⟩
    · rw [hsub.2.1 a, hins.2.1 a]; simp only [countEq]; omega
    · rw [hins.1] at hsub
      simp only [List.length_cons, binSortRangeBound]
      have := hins.2.2.2; have := hsub.2.2.2; omega

private theorem generalLPTLoop_spec {α : Type} [O : OrderedAddVal α] {m : Nat} {σ : Type}
    {v : Fin m → α} (hv_nn : ∀ g, O.le O.zero (v g))
    {orc : RawOracle m σ} (hsound : OracleSound v orc) :
    ∀ (ts : List (Fin m)) (ord : List (ValidBundle m)) (st : ExecState m σ),
      1 ≤ ord.length →
      PairwiseOrd v false ts →
      PairwiseOrd (fun X : ValidBundle m => listVal v X.items) true ord →
      (∀ t ∈ ts, ∀ B ∈ ord, ∀ x ∈ B.items, O.le (v t) (v x)) →
      (∀ t ∈ ts, ∀ B ∈ ord, t ∉ B.items) →
      ts.Nodup →
      (∀ B ∈ ord, ∀ x ∈ B.items, ∀ C ∈ ord, O.le (O.sub (listVal v B.items) (v x)) (listVal v C.items)) →
      let res := localLPTLoop orc st ord ts
      res.1.length = ord.length ∧
      (∀ g : Fin m, sumNat (res.1.map (fun X => countIn g X.items)) =
        countIn g ts + sumNat (ord.map (fun X => countIn g X.items))) ∧
      (∀ B ∈ res.1, ∀ x ∈ B.items, ∀ C ∈ res.1, O.le (O.sub (listVal v B.items) (v x)) (listVal v C.items)) ∧
      res.2.calls ≤ st.calls + ts.length * ceilLog2 ord.length := by
  intro ts
  induction ts with
  | nil =>
    intro ord st _ _ _ _ _ _ hefx
    exact ⟨rfl, fun _ => by simp [localLPTLoop, countIn], hefx, by simp [localLPTLoop]⟩
  | cons t rest ih =>
    intro ord st hne hts_ord hord ht_min ht_fresh hts_nd hefx
    rw [List.nodup_cons] at hts_nd
    cases ord with
    | nil => simp at hne
    | cons B ordRest =>
      unfold localLPTLoop
      have ht_notB : t ∉ B.items := ht_fresh t (List.mem_cons_self ..) B (List.mem_cons_self ..)
      simp only [ht_notB, ↓reduceDIte]
      let B' : ValidBundle m := ⟨t :: B.items, List.nodup_cons.mpr ⟨ht_notB, B.nodup⟩⟩
      have hB_le_ord : ∀ C ∈ (B :: ordRest), O.le (listVal v B.items) (listVal v C.items) := by
        intro C hC
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact O.le_refl _
        · exact hord.1 C hC'
      have hins := binInsertBundleRaw_spec hsound st ordRest B' hord.2
      generalize hr : binInsertBundleRaw orc st ordRest B' = r at hins ⊢
      rcases r with ⟨ord1, st1⟩; dsimp only at hins ⊢
      have hB'_val : listVal v B'.items = O.add (v t) (listVal v B.items) := rfl
      have hB_le_B' : O.le (listVal v B.items) (listVal v B'.items) := by
        rw [hB'_val, O.add_comm (v t)]
        have h1 := O.add_le_add_left (hv_nn t) (listVal v B.items)
        rwa [O.add_zero] at h1
      have hB'_efx_B : ∀ x ∈ B'.items, O.le (O.sub (listVal v B'.items) (v x)) (listVal v B.items) := by
        intro x hx
        have htx : O.le (v t) (v x) := by
          rcases List.mem_cons.mp hx with rfl | hxB
          · exact O.le_refl _
          · exact ht_min t (List.mem_cons_self ..) B (List.mem_cons_self ..) x hxB
        apply O.le_of_add_le_add_left (c := v t)
        have h1 : O.le (O.add (O.sub (listVal v B'.items) (v x)) (v t))
                       (O.add (O.sub (listVal v B'.items) (v x)) (v x)) :=
          O.add_le_add_left htx (O.sub (listVal v B'.items) (v x))
        rw [O.add_sub_cancel, O.add_comm] at h1
        rwa [← hB'_val]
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
      have hefx1 : ∀ X ∈ ord1, ∀ x ∈ X.items, ∀ C ∈ ord1,
          O.le (O.sub (listVal v X.items) (v x)) (listVal v C.items) := by
        intro X hX x hx C hC
        rcases (hins.2.1 X).mp hX with rfl | hXrest
        · rcases (hins.2.1 C).mp hC with rfl | hCrest
          · exact O.le_trans (hB'_efx_B x hx) hB_le_B'
          · exact O.le_trans (hB'_efx_B x hx) (hB_le_ord C (List.mem_cons_of_mem _ hCrest))
        · have hprev := hefx X (List.mem_cons_of_mem _ hXrest) x hx
          rcases (hins.2.1 C).mp hC with rfl | hCrest
          · exact O.le_trans (hprev B (List.mem_cons_self ..)) hB_le_B'
          · exact hprev C (List.mem_cons_of_mem _ hCrest)
      have hne1 : 1 ≤ ord1.length := by rw [hins.1]; omega
      have hsub := ih ord1 st1 hne1 hts_ord.2 hins.2.2.2.2.1 ht_min1 ht_fresh1 hts_nd.2 hefx1
      refine ⟨by rw [hsub.1, hins.1]; simp, fun g => ?_, hsub.2.2.1, ?_⟩
      · rw [hsub.2.1 g, hins.2.2.1 g]
        simp only [B', List.map_cons, sumNat, countIn]; omega
      · have hlen_eq : ord1.length = (B :: ordRest).length := by rw [hins.1]; simp
        have hlen_r : ordRest.length + 1 = (B :: ordRest).length := by simp
        rw [hlen_eq] at hsub; rw [hlen_r] at hins
        have hlen_t : (t :: rest).length = rest.length + 1 := rfl
        rw [hlen_t, Nat.succ_mul]
        have := hins.2.2.2.2.2; have := hsub.2.2.2; omega

private theorem pairwiseOrd_replicate_empty {α : Type} [O : OrderedAddVal α] {m : Nat}
    (v : Fin m → α) :
    ∀ n : Nat, PairwiseOrd (fun X : ValidBundle m => listVal v X.items) true
      (List.replicate n ⟨[], List.nodup_nil⟩)
  | 0 => trivial
  | n + 1 => by
    simp only [List.replicate_succ]
    refine ⟨fun Y hY => ?_, pairwiseOrd_replicate_empty v n⟩
    have hYeq : Y = ⟨[], List.nodup_nil⟩ := List.eq_of_mem_replicate hY
    rw [hYeq]; exact O.le_refl _

private theorem sumNat_replicate_zero {m : Nat} (g : Fin m) :
    ∀ n : Nat, sumNat ((List.replicate n (⟨[], List.nodup_nil⟩ : ValidBundle m)).map (fun X => countIn g X.items)) = 0
  | 0 => rfl
  | n + 1 => by simp only [List.replicate_succ, List.map_cons, sumNat, countIn, sumNat_replicate_zero g n]

private theorem sumNat_replicate_nil {m : Nat} (g : Fin m) :
    ∀ k : Nat, sumNat ((List.replicate k ([] : List (Fin m))).map (fun B => countIn g B)) = 0
  | 0 => rfl
  | k + 1 => by simp only [List.replicate_succ, List.map_cons, sumNat, countIn, sumNat_replicate_nil g k]

/-- **Main Correctness & Exact Query Bound for Sort + LPT (`sort_lpt_efx0_correct`)**:
    For every `n ≥ 1`, `m ≥ 0`, any `OrderedAddVal α`, any nonnegative additive valuation `v`,
    and any consistent stateful adversarial comparison oracle `orc`, `runSortLPTEFX0` returns
    a complete `EFX₀` allocation of length `n` in at most `sortLPTQueryBound n m` queries. -/
theorem sort_lpt_efx0_correct {α : Type} [O : OrderedAddVal α] {n m : Nat} {σ : Type}
    (hn : 1 ≤ n)
    (v : Fin m → α) (hv_nn : ∀ g, O.le O.zero (v g))
    (orc : RawOracle m σ) (hsound : OracleSound v orc) (s0 : σ) :
    let res := runSortLPTEFX0 n m orc s0
    res.1.length = n ∧
    IsCertifiedKWitnessEF1Alloc v m res.1 ∧
    res.2.calls ≤ sortLPTQueryBound n m := by
  unfold runSortLPTEFX0 sortLPTQueryBound
  by_cases hmn : m ≤ n
  · simp only [hmn, ↓reduceIte]
    refine ⟨?_, ⟨?_, ?_, ?_⟩, Nat.le_refl _⟩
    · rw [List.length_append, List.length_map, allFin_length, List.length_replicate]; omega
    · intro g
      rw [List.map_append, sumNat_append, List.map_map, sumNat_replicate_nil]
      have h1 : sumNat ((allFin m).map (fun x => countIn g [x])) = countIn g (allFin m) := by
        have haux : ∀ (L : List (Fin m)), sumNat (L.map (fun x => countIn g [x])) = countIn g L := by
          intro L; induction L with | nil => rfl | cons a rest ih =>
            simp only [List.map_cons, sumNat]; rw [ih]; simp only [countIn]; omega
        exact haux (allFin m)
      change sumNat ((allFin m).map (fun x => countIn g [x])) + 0 = 1
      rw [h1, countIn_allFin]
    · intro B hB
      rcases List.mem_append.mp hB with hB1 | hB2
      · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hB1
        exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
      · rw [List.eq_of_mem_replicate hB2]; exact List.nodup_nil
    · intro B hB C hC idx hidx _
      rcases List.mem_append.mp hB with hB1 | hB2
      · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hB1
        have hidx0 : idx = 0 := by simp at hidx; omega
        subst hidx0
        have h0 : O.sub (listVal v [g]) (v g) = O.zero := by
          simp only [listVal, O.add_zero]; exact sub_self_eq_zero_s (v g)
        simp only [List.getElem_cons_zero, h0]
        exact listVal_nonneg_s hv_nn C
      · rw [List.eq_of_mem_replicate hB2] at hidx; simp at hidx
  · simp only [hmn, ↓reduceIte]
    have hsort := binSortKeyAux_exact_spec hsound id false (allFin m) [] (initExecState (m := m) s0) trivial
    generalize hr1 : binSortKeyRaw id false orc (initExecState (m := m) s0) (allFin m) = r1
    have hr1' : binSortKeyAux id false orc (initExecState (m := m) s0) [] (allFin m) = r1 := hr1
    rw [hr1'] at hsort; rcases r1 with ⟨sortedDesc, st1⟩; dsimp only at hsort ⊢
    have hcnt_desc : ∀ g : Fin m, countIn g sortedDesc = 1 := by
      intro g
      have h1 := hsort.2.1 g
      rw [countEq_eq_countIn_fin, countEq_eq_countIn_fin, countEq_eq_countIn_fin] at h1
      simp only [countIn] at h1
      rw [countIn_allFin] at h1; omega
    have hnd_desc : sortedDesc.Nodup := nodup_of_countIn_le_one (fun g => by rw [hcnt_desc g]; exact Nat.le_refl 1)
    let initBundles : List (ValidBundle m) := List.replicate n ⟨[], List.nodup_nil⟩
    have hlpt := generalLPTLoop_spec hv_nn hsound sortedDesc initBundles st1
      (by simp [initBundles]; omega)
      hsort.2.2.1
      (pairwiseOrd_replicate_empty v n)
      (fun _ _ B hB x hx => by
        have hBeq : B = ⟨[], List.nodup_nil⟩ := List.eq_of_mem_replicate hB
        rw [hBeq] at hx; simp at hx)
      (fun _ _ B hB htB => by
        have hBeq : B = ⟨[], List.nodup_nil⟩ := List.eq_of_mem_replicate hB
        rw [hBeq] at htB; simp at htB)
      hnd_desc
      (fun B hB x hx => by
        have hBeq : B = ⟨[], List.nodup_nil⟩ := List.eq_of_mem_replicate hB
        rw [hBeq] at hx; simp at hx)
    generalize hr2 : localLPTLoop orc st1 initBundles sortedDesc = r2 at hlpt ⊢
    rcases r2 with ⟨finalOrd, st2⟩; dsimp only at hlpt ⊢
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [List.length_map, hlpt.1, List.length_replicate]
    · intro g
      rw [List.map_map]
      change sumNat (finalOrd.map (fun X => countIn g X.items)) = 1
      rw [hlpt.2.1 g, hcnt_desc g, sumNat_replicate_zero]
    · intro B hB
      obtain ⟨X, _, rfl⟩ := List.mem_map.mp hB; exact X.nodup
    · intro B hB C hC idx hidx _
      obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hB
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hC
      exact hlpt.2.2.1 X hX (X.items[idx]'hidx) (List.getElem_mem hidx) Y hY
    · have hc1 := hsort.2.2.2
      have hc2 := hlpt.2.2.2
      have hlen_sd : sortedDesc.length = m := by rw [hsort.1, allFin_length]; simp
      have hlen_ib : initBundles.length = n := List.length_replicate
      have hst0 : (initExecState (m := m) s0).calls = 0 := rfl
      rw [allFin_length, hst0] at hc1
      rw [hlen_sd, hlen_ib] at hc2
      simp only [List.length_nil] at hc1
      omega

/-- **Valuation-Independence & Exact Call Accounting (`sort_lpt_efx0_valuation_independent`)**:
    Proves `runSortLPTEFX0` depends strictly on the boolean answer stream and satisfies
    `calls = trace.length` on every execution, using standard axioms only. -/
theorem sort_lpt_efx0_valuation_independent (n m : Nat) {σ : Type}
    (orc : RawOracle m σ) (s0 : σ) :
    let res := runSortLPTEFX0 n m orc s0
    ∃ ans : List Bool,
      res.2.calls = ans.length ∧
      res.2.trace.length = ans.length ∧
      runSortLPTEFX0 n m (replayOracle m) ans =
        (res.1, { adv := [], calls := res.2.calls, trace := res.2.trace }) := by
  unfold runSortLPTEFX0
  by_cases hmn : m ≤ n
  · simp only [hmn, ↓reduceIte]
    exact ⟨[], rfl, rfl, rfl⟩
  · simp only [hmn, ↓reduceIte]
    obtain ⟨a1, hc1, ht1, hr1⟩ := binSortKeyAux_replay id false orc (allFin m) [] (initExecState (m := m) s0)
    generalize h1 : binSortKeyRaw id false orc (initExecState (m := m) s0) (allFin m) = r1
    have h1' : binSortKeyAux id false orc (initExecState (m := m) s0) [] (allFin m) = r1 := h1
    rw [h1'] at hc1 ht1 hr1; rcases r1 with ⟨sortedDesc, st1⟩; dsimp only at hc1 ht1 hr1 ⊢
    let initBundles : List (ValidBundle m) := List.replicate n ⟨[], List.nodup_nil⟩
    obtain ⟨a2, hc2, ht2, hr2⟩ := localLPTLoop_replay orc sortedDesc initBundles st1
    generalize h2 : localLPTLoop orc st1 initBundles sortedDesc = r2 at hc2 ht2 hr2 ⊢
    rcases r2 with ⟨finalOrd, st2⟩; dsimp only at hc2 ht2 hr2 ⊢
    refine ⟨a1 ++ a2, ?_, ?_, ?_⟩
    · have h0c : (initExecState (m := m) s0).calls = 0 := rfl; simp [hc1, hc2, h0c]
    · have h0t : (initExecState (m := m) s0).trace.length = 0 := rfl; simp [ht1, ht2, h0t]
    · have hinit : initExecState (m := m) (a1 ++ a2) =
          { adv := a1 ++ (a2 ++ []),
            calls := (initExecState (m := m) s0).calls,
            trace := (initExecState (m := m) s0).trace } := by
        simp [initExecState]
      rw [hinit]
      have s1 : binSortKeyRaw id false (replayOracle m)
          { adv := a1 ++ (a2 ++ []), calls := (initExecState (m := m) s0).calls, trace := (initExecState (m := m) s0).trace } (allFin m) =
          (sortedDesc, { adv := a2 ++ [], calls := st1.calls, trace := st1.trace }) := hr1 (a2 ++ [])
      rw [s1]; dsimp only
      have s2 := hr2 []
      change (let (finalOrd', st2') := localLPTLoop (replayOracle m) { adv := a2 ++ [], calls := st1.calls, trace := st1.trace } initBundles sortedDesc
              (finalOrd'.map ValidBundle.items, st2')) = _
      rw [s2]

#print axioms runSortLPTEFX0
#print axioms sort_lpt_efx0_correct
#print axioms sort_lpt_efx0_valuation_independent

end EFXQuery
