/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Injection.CornerState
import FTQCLean.FT.UnionFind.FowlerGraph

/-!
# Corner injection with postselection in the first two rounds

The experiment of `CornerCircuit.lean`, where a run is discarded if a check near the corner fires in
the first two rounds, as in the scheme of Li, arXiv:1410.7808. The checks are the detectors
`(t, X, Y)` with `t ≤ 1`, `X ≤ r` and `Y ≤ r`, for some `r ≥ 3` (`IsQuiet`).

For depolarizing noise of rate `p ≤ 1/62720` on every operation, `ρ = √(980 p)`, and the code of
distance `d = m + 1 ≥ 4`:

* a run is accepted and the matching decoder flips the logical operator with probability at most
  `22 p + 2.1 · 10⁹ p² + 6 (T + 2) d ρ ^ d` (`postselectedFail_le`);
* a run is rejected with probability at most `231 r (r + 1) p` (`rejectedInjection_le`).

**The leading term `22 p` comes only from single faults that no detector sees**: they act on the
lines that connect the two boundaries directly at the corner (`directLinks`), four lines in the
basis `Z` and two in the basis `X`. A single fault on a longer connection makes a check near the
corner fire. Without postselection the leading term is `430 p`, and the same count gives the bound
`430 p + 2.1 · 10⁹ p² + 6 (T + 2) d ρ ^ d` (`injectionFail_le_sq`), which improves
`injectionFail_le`.

The coefficients of `p²` and of the rejection come from crude counts. The first term dominates the
second one for `p` below `10 ^ (-8)`.
-/

open Finset Matrix QuantumCircuit

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-! ### The links that connect the boundaries directly -/

/-- The lines from the boundary `X = 0` to a random check of the first round. -/
def directLinks : CheckBasis → Finset (Sym2 (ℤ × ℤ × ℤ))
  | .Z => {s((0, 0, 0), (0, 1, 0)), s((0, 0, 1), (0, 1, 1)), s((1, 0, 1), (0, 1, 0)),
      s((1, 0, 2), (0, 1, 1))}
  | .X => {s((0, 0, 0), (0, 1, 0)), s((0, 0, 1), (0, 1, 1))}

theorem mem_directLinks {a x : ℤ × ℤ × ℤ} (ha : a ∈ cornerStarts) (hx : x ∈ directions b)
    (h : IsOpenCheck (a + x)) : s(a, a + x) ∈ directLinks b := by
  have key : ∀ a ∈ cornerStarts, ∀ x ∈ directions b, IsOpenCheck (a + x) →
      s(a, a + x) ∈ directLinks b := by
    cases b <;> decide +kernel
  exact key a ha x hx h

/-- The faults on the direct lines have total rate at most `22 p`. -/
theorem sum_directLinks_le {p : ℝ} (hp : 0 < p) (hm : 2 ≤ m) :
    ∑ e ∈ directLinks b, linkRate (injGraph b m T).lab
      ((circuit b m T).faultRate (strength p p)) e ≤ 22 * p := by
  have h1 : ∀ e, linkRate (injGraph b m T).lab ((circuit b m T).faultRate (strength p p)) e ≤
      2 * lineRate b m p p e := fun e =>
    (injGraph_rate_le hp (by omega) e).trans (mul_le_mul_of_nonneg_right
      (injGraph_boundaryFactor_mem e).2 (lineRate_nonneg hp.le hp.le e))
  refine (sum_le_sum fun e _ => h1 e).trans ?_
  have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
  cases b
  · rw [directLinks, sum_pair (by decide)]
    simp only [lineRate_mk, dirRate, orient]
    norm_num
    split_ifs <;> linarith
  · rw [directLinks, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
    simp only [lineRate_mk, dirRate, orient]
    norm_num
    split_ifs <;> linarith

/-! ### Two faults -/

/-- The vertices in the middle of a connection with two lines. -/
def middleVertices : Finset (ℤ × ℤ × ℤ) :=
  ({0, 1} : Finset ℤ) ×ˢ (({1} : Finset ℤ) ×ˢ ({0, 1, 2, 3} : Finset ℤ))

/-- The faults on the lines at a vertex have total rate at most `576 p / 5`. -/
theorem sum_rate_at_vertex_le {p : ℝ} (hp : 0 < p) (hm : 1 ≤ m) (u : ℤ × ℤ × ℤ) :
    ∑ μ with ∃ e, (matchingGraph b m T).lab μ = some e ∧ u ∈ e,
      (circuit b m T).faultRate (strength p p) μ ≤ 576 / 5 * p := by
  classical
  have hq := (circuit b m T).faultRate_nonneg (strength_nonneg hp.le hp.le)
  obtain ⟨D, hD, hcard⟩ : ∃ D : Finset (ℤ × ℤ × ℤ), (∀ μ u v,
      (matchingGraph b m T).lab μ = some s(u, v) → v - u ∈ D) ∧ #D = 12 :=
    ⟨directions b, fun _ _ _ h => sub_mem_directions h, card_directions b⟩
  have h1 : ∀ x ∈ D, ∑ μ with (matchingGraph b m T).lab μ = some s(u, u + x),
      (circuit b m T).faultRate (strength p p) μ ≤ 2 * (72 / 15 * p) := fun x _ =>
    (injGraph_rate_le (T := T) hp hm s(u, u + x)).trans
      (mul_le_mul (injGraph_boundaryFactor_mem _).2 (lineRate_le hp _)
        (lineRate_nonneg hp.le hp.le _) zero_le_two)
  have h2 : ∑ μ with ∃ e, (matchingGraph b m T).lab μ = some e ∧ u ∈ e,
      (circuit b m T).faultRate (strength p p) μ ≤
      ∑ x ∈ D, ∑ μ with (matchingGraph b m T).lab μ = some s(u, u + x),
        (circuit b m T).faultRate (strength p p) μ := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun μ _ => ?_
    split_ifs with h
    · obtain ⟨e, he, hu⟩ := h
      obtain ⟨v, rfl⟩ := hu
      refine le_trans (le_of_eq ?_) (single_le_sum (fun x _ => ?_) (hD μ u v he))
      · rw [add_sub_cancel, ite_eq_left he]
      · split_ifs
        · exact hq μ
        · exact le_rfl
    · exact sum_nonneg fun x _ => by
        split_ifs
        · exact hq μ
        · exact le_rfl
  refine h2.trans ((sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_))
  rw [hcard, nsmul_eq_mul]
  push_cast
  ring

/-- Two different faults on lines at the vertex `u`. -/
def TwoFaultsAt (b : CheckBasis) (m T : ℕ) (u : ℤ × ℤ × ℤ) (Φ : Finset (circuit b m T).Mech) :
    Prop :=
  ∃ μ ∈ Φ, ∃ μ' ∈ Φ, μ ≠ μ' ∧ (∃ e, (matchingGraph b m T).lab μ = some e ∧ u ∈ e) ∧
    ∃ e, (matchingGraph b m T).lab μ' = some e ∧ u ∈ e

theorem prob_twoFaultsAt_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hm : 1 ≤ m) (u : ℤ × ℤ × ℤ) :
    eventProb ((circuit b m T).depolWeight (strength p p)) (TwoFaultsAt b m T u) ≤
      13272 * p ^ 2 := by
  classical
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  have hq := hw.rate_nonneg
  set q := (circuit b m T).faultRate (strength p p)
  set F := univ.filter fun μ => ∃ e, (matchingGraph b m T).lab μ = some e ∧ u ∈ e with hF
  have h1 : ∑ μ ∈ F, q μ ≤ 576 / 5 * p := sum_rate_at_vertex_le hp hm u
  refine (eventProb_le_sum hw.nonneg ((F ×ˢ F).filter fun a => a.1 ≠ a.2)
    (fun a Φ => {a.1, a.2} ⊆ Φ) (fun Φ ⟨μ, hμ, μ', hμ', hne, h, h'⟩ => ⟨(μ, μ'),
      mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, mem_filter.2 ⟨mem_univ _, h'⟩⟩,
        hne⟩, insert_subset hμ (singleton_subset_iff.2 hμ')⟩) (b := fun a => q a.1 * q a.2)
    fun a ha => ?_).trans ?_
  · have h2 := hw.sum_superset_le {a.1, a.2}
    rwa [prod_pair (mem_filter.1 ha).2, sum_filter_eq_eventProb] at h2
  · refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ =>
      mul_nonneg (hq _) (hq _)).trans ?_
    rw [sum_product, ← sum_mul_sum]
    have h3 : 0 ≤ ∑ μ ∈ F, q μ := sum_nonneg fun μ _ => hq μ
    nlinarith [mul_le_mul h1 h1 h3 (by positivity)]

/-- The start vertices of the connections with three lines. -/
def tripleStarts : Finset (ℤ × ℤ × ℤ) :=
  ({0, 1, 2, 3} : Finset ℤ) ×ˢ (({0} : Finset ℤ) ×ˢ ({0, 1, 2, 3, 4, 5, 6} : Finset ℤ))

/-- Two different lines with faults on a walk with three steps from a vertex near the corner. -/
def TwoFaultsOnTriple (b : CheckBasis) (m T : ℕ) (Φ : Finset (circuit b m T).Mech) : Prop :=
  ∃ i ∈ tripleStarts ×ˢ (directions b ×ˢ (directions b ×ˢ directions b)),
    ∃ C ∈ (stepEdges i.1 [i.2.1, i.2.2.1, i.2.2.2]).toFinset.powersetCard 2,
      ∀ e ∈ C, ∃ μ ∈ Φ, (matchingGraph b m T).lab μ = some e

theorem prob_twoFaultsOnTriple_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hm : 1 ≤ m) :
    eventProb ((circuit b m T).depolWeight (strength p p)) (TwoFaultsOnTriple b m T) ≤
      13380000 * p ^ 2 := by
  classical
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  set I := tripleStarts ×ˢ (directions b ×ˢ (directions b ×ˢ directions b)) with hI
  have hcard : #I = 48384 := by
    rw [hI, card_product, card_product, card_product, card_directions]
    rfl
  refine (eventProb_le_sum hw.nonneg I _ (fun Φ h => h) (b := fun _ => 3 * (48 / 5 * p) ^ 2)
    fun i _ => ?_).trans ?_
  · refine (eventProb_le_sum hw.nonneg _ _ (fun Φ h => h) (b := fun _ => (48 / 5 * p) ^ 2)
      fun C hC => ?_).trans ?_
    · have h1 := hw.sum_forall_mem_label_le (matchingGraph b m T).lab C
      rw [sum_filter_eq_eventProb] at h1
      refine h1.trans ?_
      refine (prod_le_prod₀ (fun e _ => linkRate_nonneg hw.rate_nonneg e)
        (g := fun _ => 48 / 5 * p) fun e _ => ?_).trans_eq ?_
      · refine (injGraph_rate_le (T := T) hp hm e).trans ?_
        refine (mul_le_mul (injGraph_boundaryFactor_mem _).2 (lineRate_le hp _)
          (lineRate_nonneg hp.le hp.le _) zero_le_two).trans_eq ?_
        ring
      · rw [prod_const, (mem_powersetCard.1 hC).2]
    · rw [sum_const, card_powersetCard, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h2 : #(stepEdges i.1 [i.2.1, i.2.2.1, i.2.2.2]).toFinset ≤ 3 :=
        (List.toFinset_card_le _).trans (by rw [length_stepEdges]; rfl)
      exact_mod_cast (Nat.choose_le_choose 2 h2).trans (by decide)
  · rw [sum_const, hcard, nsmul_eq_mul]
    calc ((48384 : ℕ) : ℝ) * (3 * (48 / 5 * p) ^ 2)
        = 48384 * (3 * (48 / 5) ^ 2) * p ^ 2 := by push_cast; ring
      _ ≤ 13380000 * p ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg p)

/-! ### The accepted runs -/

/-- **A quiet run**: no check `(t, X, Y)` with `t ≤ 1`, `X ≤ r` and `Y ≤ r` fires. -/
def IsQuiet (r : ℕ) (s : InjDet m T → F2) : Prop :=
  ∀ d : InjDet m T, d.val.1.val ≤ 1 → d.val.2.1.val + 1 ≤ r → d.val.2.2.val ≤ r → s d = 0

/-- If a detector does not fire and there is a fault on a line at the detector, there is a second
fault on a line at the detector. -/
theorem exists_second_fault {Φ : Finset (circuit b m T).Mech} {d : InjDet m T}
    (hd : ((injProblem b m T).H *ᵥ F2.indicator Φ) d = 0) {μ : (circuit b m T).Mech} (hμ : μ ∈ Φ)
    {v : ℤ × ℤ × ℤ} (hv : v ≠ detPos d.val)
    (h : (matchingGraph b m T).lab μ = some s(detPos d.val, v)) :
    TwoFaultsAt b m T (detPos d.val) Φ := by
  classical
  simp only [mulVec, dotProduct, F2.indicator_apply, mul_ite, mul_one, mul_zero, sum_ite_mem,
    univ_inter] at hd
  rw [← add_sum_erase _ _ hμ, (injGraph b m T).H_eq d μ] at hd
  have h1 : ((injGraph b m T).lab μ).elim 0 (Sym2.incidence {(injGraph b m T).pos d}) = 1 := by
    change ((matchingGraph b m T).lab μ).elim 0 (Sym2.incidence {detPos d.val}) = 1
    rw [h, Option.elim_some, Sym2.incidence_mk]
    simp [hv]
  rw [h1] at hd
  have h2 : ∑ μ' ∈ Φ.erase μ, (injProblem b m T).H d μ' ≠ 0 := fun h0 => by
    rw [h0, add_zero] at hd
    exact one_ne_zero hd
  obtain ⟨μ', hμ', hne⟩ := exists_ne_zero_of_sum_ne_zero h2
  refine ⟨μ, hμ, μ', (mem_erase.1 hμ').2, (mem_erase.1 hμ').1.symm,
    ⟨_, h, Sym2.mem_mk_left _ _⟩, ?_⟩
  rw [(injGraph b m T).H_eq d μ'] at hne
  cases he : (injGraph b m T).lab μ' with
  | none => simp [he] at hne
  | some e =>
    refine ⟨e, he, ?_⟩
    by_contra hno
    refine hne ?_
    rw [he, Option.elim_some]
    exact Sym2.incidence_eq_zero_of_forall_notMem fun w hw hw' => hno (by
      rwa [show w = detPos d.val from hw'] at hw)

theorem ne_zero_of_mem_directions {x : ℤ × ℤ × ℤ} (hx : x ∈ directions b) : x ≠ 0 := by
  have h0 : ∀ x ∈ directions b, x ≠ 0 := by cases b <;> decide
  exact h0 x hx

attribute [local irreducible] cornerLinks directions

/-- The logarithm of the rate of a line is negative. -/
theorem log_lineRate_neg {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720)
    {μ : (circuit b m T).Mech} {e : Sym2 (ℤ × ℤ × ℤ)} (he : (matchingGraph b m T).lab μ = some e) :
    Real.log (lineRate b m p p e) < 0 :=
  Real.log_neg (lineRate_pos_of_lab hp he) ((lineRate_le hp e).trans_lt (by linarith))

/-- The rates of two lines differ by a factor nine at most. -/
theorem le_lineRate_of_lab {p : ℝ} (hp : 0 < p) {μ : (circuit b m T).Mech}
    {e : Sym2 (ℤ × ℤ × ℤ)} (he : (matchingGraph b m T).lab μ = some e) :
    8 / 15 * p ≤ lineRate b m p p e := by
  rcases lineRate_of_lab (p := p) (h := p) he with h1 | ⟨x, h1⟩ <;> rw [h1]
  · linarith
  · unfold dirRate
    split_ifs <;> linarith

/-- Some line of a failing walk has a fault. -/
theorem exists_fault_of_isFailingWalk {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720)
    {Φ : Finset (circuit b m T).Mech} {a : ℤ × ℤ × ℤ} {l : List (ℤ × ℤ × ℤ)}
    (h : (injGraph b m T).IsFailingWalk (lineRate b m p p) Φ a l) :
    ∃ e ∈ stepEdges a l, ∃ μ ∈ Φ, (matchingGraph b m T).lab μ = some e := by
  classical
  obtain ⟨C, hC, hCΦ, hhalf⟩ := h.half
  rcases C.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · exfalso
    have h1 : ∑ e ∈ (stepEdges a l).toFinset, Real.log (lineRate b m p p e) < 0 := by
      refine sum_neg (fun e he => ?_) ?_
      · obtain ⟨μ, hμ⟩ := h.link e (List.mem_toFinset.1 he)
        exact log_lineRate_neg hp hp0 hμ
      · rw [List.toFinset_nonempty_iff, ← List.length_pos_iff, length_stepEdges]
        exact h.pos
    simp at hhalf
    linarith
  · exact ⟨e, List.mem_toFinset.1 (hC he), hCΦ e he⟩

/-- A short walk ends at a random check near the corner. -/
theorem isOpenCheck_of_length_le (hm : 3 ≤ m) {a : ℤ × ℤ × ℤ} (ha : a ∈ startVertices m T)
    {l : List (ℤ × ℤ × ℤ)} (hl : ∀ x ∈ l, x ∈ directions b) (h3 : l.length ≤ 3)
    (hend : a + l.sum ∈ (injGraph b m T).B) (hY : 0 ≤ (a + l.sum).2.2) :
    a.2.1 = 0 ∧ 0 ≤ a.1 ∧ 0 ≤ a.2.2 ∧ IsOpenCheck (a + l.sum) ∧
      (a + l.sum).2.1 ≤ l.length := by
  obtain ⟨⟨t, Y⟩, -, rfl⟩ := mem_image.1 ha
  have h := sum_bounds hl
  simp only [injGraph, boundaryB, openChecks, Set.mem_union, Set.mem_ofPred_eq, Prod.fst_add,
    Prod.snd_add, IsOpenCheck] at hend hY ⊢
  refine ⟨trivial, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

/-- **A failing walk with at most two steps has a fault on a line near the corner.** -/
theorem exists_fault_cornerLinks {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 2 ≤ m)
    {Φ : Finset (circuit b m T).Mech} {a : ℤ × ℤ × ℤ} (ha : a ∈ startVertices m T)
    {l : List (ℤ × ℤ × ℤ)} (hl : ∀ x ∈ l, x ∈ directions b) (h2 : l.length ≤ 2)
    (h : (injGraph b m T).IsFailingWalk (lineRate b m p p) Φ a l) :
    ∃ e ∈ cornerLinks b, ∃ μ ∈ Φ, (matchingGraph b m T).lab μ = some e := by
  obtain ⟨e, he, hμ⟩ := exists_fault_of_isFailingWalk hp hp0 h
  exact ⟨e, mem_cornerLinks hm ha hl h.finish h.link h2 e he, hμ⟩

/-- **A failing walk with one step has a fault on a direct line.** -/
theorem exists_fault_directLinks {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 3 ≤ m)
    {Φ : Finset (circuit b m T).Mech} {a x : ℤ × ℤ × ℤ} (ha : a ∈ startVertices m T)
    (hx : x ∈ directions b)
    (h : (injGraph b m T).IsFailingWalk (lineRate b m p p) Φ a [x]) :
    ∃ e ∈ directLinks b, ∃ μ ∈ Φ, (matchingGraph b m T).lab μ = some e := by
  obtain ⟨e, he, μ, hμ, hlab⟩ := exists_fault_of_isFailingWalk hp hp0 h
  rw [stepEdges_cons, stepEdges_nil, List.mem_singleton] at he
  subst he
  have hbox := (mem_box_of_lab hlab (Sym2.mem_mk_right a (a + x))).2.2.1
  obtain ⟨h1, h2, h3, h4, h5⟩ := isOpenCheck_of_length_le hm ha (l := [x]) (by simpa using hx)
    (by simp) h.finish (by simpa using hbox)
  rw [List.sum_singleton] at h4 h5
  refine ⟨_, mem_directLinks ?_ hx h4, μ, hμ, hlab⟩
  have hb := walk_bounds hx
  obtain ⟨t, X, Y⟩ := a
  obtain ⟨t', X', Y'⟩ := x
  simp only [IsOpenCheck, Prod.mk_add_mk, List.length_singleton] at h1 h2 h3 h4 h5 hb
  simp only [cornerStarts, mem_product, mem_insert, mem_singleton]
  omega

/-- **In a quiet run, a failing walk with two steps has two faults at its middle vertex.** -/
theorem exists_twoFaultsAt {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 3 ≤ m) {r : ℕ}
    (hr : 3 ≤ r) {Φ : Finset (circuit b m T).Mech}
    (hΦ : IsQuiet r ((injProblem b m T).H *ᵥ F2.indicator Φ))
    {a x y : ℤ × ℤ × ℤ} (ha : a ∈ startVertices m T) (hx : x ∈ directions b)
    (hy : y ∈ directions b)
    (h : (injGraph b m T).IsFailingWalk (lineRate b m p p) Φ a [x, y]) :
    ∃ u ∈ middleVertices, TwoFaultsAt b m T u Φ := by
  have hsum : a + [x, y].sum = a + x + y := by simp [add_assoc]
  obtain ⟨μ₁, hμ₁⟩ := h.link s(a, a + x) (by simp)
  obtain ⟨μ₂, hμ₂⟩ := h.link s(a + x, a + x + y) (by simp)
  have hu := (mem_box_of_lab hμ₁ (Sym2.mem_mk_right a (a + x))).2
  have hv := (mem_box_of_lab hμ₂ (Sym2.mem_mk_right (a + x) (a + x + y))).2.2.1
  have hu1 := (mem_box_of_lab hμ₁ (Sym2.mem_mk_right a (a + x))).1
  obtain ⟨h1, h2, h3, h4, h5⟩ := isOpenCheck_of_length_le hm ha (l := [x, y])
    (by simp [hx, hy]) (by simp) h.finish (by rwa [hsum])
  rw [hsum] at h4 h5
  -- the middle vertex is a detector
  have hnot : a + x ∉ (injGraph b m T).A ∪ (injGraph b m T).B := fun hmem => by
    rcases h.interior s(a, a + x) (by simp) _ (Sym2.mem_mk_right _ _) hmem with h6 | h6
    · exact ne_zero_of_mem_directions hx (add_eq_left.1 h6)
    · rw [hsum] at h6
      exact ne_zero_of_mem_directions hy (left_eq_add.1 h6)
  obtain ⟨d, hd⟩ := (injGraph b m T).interior μ₁ _ hμ₁ (a + x) (Sym2.mem_mk_right _ _)
    (fun h6 => hnot (Or.inl h6)) (fun h6 => hnot (Or.inr h6))
  change detPos d.val = a + x at hd
  have hbx := walk_bounds hx
  have hby := walk_bounds hy
  have hmid : a + x ∈ middleVertices ∧ (a + x).1 ≤ 1 ∧ (a + x).2.1 ≤ 1 ∧ (a + x).2.2 ≤ 3 := by
    have hX : (a + x).2.1 = (d.val.2.1 : ℕ) + 1 := by rw [← hd]; rfl
    obtain ⟨t, X, Y⟩ := a
    obtain ⟨t', X', Y'⟩ := x
    obtain ⟨t'', X'', Y''⟩ := y
    simp only [IsOpenCheck, Prod.mk_add_mk, List.length_cons, List.length_nil] at *
    simp only [middleVertices, mem_product, mem_insert, mem_singleton]
    omega
  have hquiet := hΦ d (by
      have h6 : ((d.val.1.val : ℕ) : ℤ) = (a + x).1 := by rw [← hd]; rfl
      omega) (by
      have h6 : ((d.val.2.1.val : ℕ) : ℤ) + 1 = (a + x).2.1 := by rw [← hd]; rfl
      omega) (by
      have h6 : ((d.val.2.2.val : ℕ) : ℤ) = (a + x).2.2 := by rw [← hd]; rfl
      omega)
  refine ⟨a + x, hmid.1, ?_⟩
  obtain ⟨e, he, μ, hμ, hlab⟩ := exists_fault_of_isFailingWalk hp hp0 h
  rw [← hd]
  simp only [stepEdges_cons, stepEdges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine exists_second_fault hquiet hμ (v := a) ?_ (by rw [hd, hlab, Sym2.eq_swap])
    rw [hd]
    exact fun h6 => ne_zero_of_mem_directions hx (left_eq_add.1 h6)
  · refine exists_second_fault hquiet hμ (v := a + x + y) ?_ (by rw [hd, hlab])
    rw [hd]
    exact fun h6 => ne_zero_of_mem_directions hy (add_eq_left.1 h6)

/-- **A failing walk with three steps has faults on two lines.** -/
theorem twoFaultsOnTriple_of_isFailingWalk {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 3 ≤ m)
    {Φ : Finset (circuit b m T).Mech} {a x y z : ℤ × ℤ × ℤ} (ha : a ∈ startVertices m T)
    (hx : x ∈ directions b) (hy : y ∈ directions b) (hz : z ∈ directions b)
    (h : (injGraph b m T).IsFailingWalk (lineRate b m p p) Φ a [x, y, z]) :
    TwoFaultsOnTriple b m T Φ := by
  classical
  have hsum : a + [x, y, z].sum = a + x + y + z := by simp [add_assoc]
  obtain ⟨μ₃, hμ₃⟩ := h.link s(a + x + y, a + x + y + z) (by simp)
  have hv := (mem_box_of_lab hμ₃ (Sym2.mem_mk_right (a + x + y) (a + x + y + z))).2.2.1
  have hl : ∀ w ∈ [x, y, z], w ∈ directions b := by simp [hx, hy, hz]
  obtain ⟨h1, h2, h3, h4, h5⟩ := isOpenCheck_of_length_le hm ha hl (by simp) h.finish
    (by rwa [hsum])
  have hstart : a ∈ tripleStarts := by
    have hb := sum_bounds hl
    generalize [x, y, z].sum = w at *
    obtain ⟨t, X, Y⟩ := a
    obtain ⟨t', X', Y'⟩ := w
    simp only [IsOpenCheck, Prod.mk_add_mk, List.length_cons, List.length_nil] at *
    simp only [tripleStarts, mem_product, mem_insert, mem_singleton]
    omega
  obtain ⟨C, hC, hCΦ, hhalf⟩ := h.half
  have hcard : #(stepEdges a [x, y, z]).toFinset = 3 := by
    rw [List.toFinset_card_of_nodup h.nodup, length_stepEdges]
    rfl
  -- all logarithms are close to `log p`
  have hlog : ∀ e ∈ (stepEdges a [x, y, z]).toFinset,
      Real.log (8 / 15 * p) ≤ Real.log (lineRate b m p p e) ∧
        Real.log (lineRate b m p p e) ≤ Real.log (72 / 15 * p) := fun e he => by
    obtain ⟨μ, hμ⟩ := h.link e (List.mem_toFinset.1 he)
    exact ⟨Real.log_le_log (by positivity) (le_lineRate_of_lab hp hμ),
      Real.log_le_log (lineRate_pos_of_lab hp hμ) (lineRate_le hp e)⟩
  have hgap : 2 * Real.log (72 / 15 * p) < Real.log (8 / 15 * p) := by
    have h6 : 2 * Real.log (72 / 15 * p) = Real.log ((72 / 15 * p) ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [h6]
    exact Real.log_lt_log (by positivity) (by nlinarith)
  have hneg : Real.log (72 / 15 * p) < 0 := Real.log_neg (by positivity) (by linarith)
  have hC2 : 2 ≤ #C := by
    by_contra hlt
    have h6 := card_nsmul_le_sum C (fun e => Real.log (lineRate b m p p e)) _
      fun e he => (hlog e (hC he)).1
    have h7 := sum_le_card_nsmul (stepEdges a [x, y, z]).toFinset
      (fun e => Real.log (lineRate b m p p e)) _ fun e he => (hlog e he).2
    rw [hcard, nsmul_eq_mul] at h7
    rw [nsmul_eq_mul] at h6
    have h8 : (#C : ℝ) ≤ 1 := by exact_mod_cast (by omega : #C ≤ 1)
    have h9 : Real.log (8 / 15 * p) < 0 := Real.log_neg (by positivity) (by linarith)
    push_cast at h7
    -- the walk is `C` and at least two more lines
    have h10 : ∑ e ∈ (stepEdges a [x, y, z]).toFinset \ C, Real.log (lineRate b m p p e) ≤
        2 * Real.log (72 / 15 * p) := by
      have h11 := sum_le_card_nsmul ((stepEdges a [x, y, z]).toFinset \ C)
        (fun e => Real.log (lineRate b m p p e)) _ fun e he => (hlog e (mem_sdiff.1 he).1).2
      have h12 : (2 : ℝ) ≤ #((stepEdges a [x, y, z]).toFinset \ C) := by
        have h13 := card_sdiff_add_card_eq_card hC
        exact_mod_cast (by omega : 2 ≤ #((stepEdges a [x, y, z]).toFinset \ C))
      rw [nsmul_eq_mul] at h11
      nlinarith
    rw [← sum_sdiff hC] at hhalf
    nlinarith
  obtain ⟨C', hC', hC'2⟩ := exists_subset_card_eq hC2
  exact ⟨(a, x, y, z), mem_product.2 ⟨hstart, mem_product.2 ⟨hx, mem_product.2 ⟨hy, hz⟩⟩⟩, C',
    mem_powersetCard.2 ⟨hC'.trans hC, hC'2⟩, fun e he => hCΦ e (hC' he)⟩

/-! ### The probability of an accepted failure -/

/-- The walks with at least four steps contribute a term of order `ρ ^ 3`. -/
theorem sum_cornerDist_four_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 8) :
    ∑ a ∈ startVertices m T, ρ ^ (max (cornerDist m a) 4 - 1) ≤
      375 * ρ ^ 3 + (T + 2) * (m + 1) * ρ ^ m := by
  have hterm : ∀ t Y : ℕ, ρ ^ (max (cornerDist m ((t : ℤ), (0 : ℤ), (Y : ℤ))) 4 - 1) ≤
      15 * ρ ^ 3 * ((4 / 5) ^ t * (4 / 5) ^ Y) + ρ ^ m := by
    intro t Y
    have hρ1 : ρ ≤ 1 := by linarith
    simp only [cornerDist, Int.toNat_natCast]
    rcases le_total (m + 1) ((t + Y + 2) / 3) with h | h
    · rw [min_eq_left h]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      exact pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
    · rw [min_eq_right h]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      obtain ⟨n, hn⟩ : ∃ n, max ((t + Y + 2) / 3) 4 - 1 = n + 3 := ⟨_, (Nat.sub_add_cancel
        (by omega : 3 ≤ max ((t + Y + 2) / 3) 4 - 1)).symm⟩
      rw [hn, pow_add, mul_comm]
      have h1 : ρ ^ n ≤ (4 / 5) ^ (3 * n) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ hρ0.le (by norm_num; linarith) n
      have h2 : ((4 : ℝ) / 5) ^ (3 * n) ≤ 15 * ((4 / 5) ^ t * (4 / 5) ^ Y) := by
        have h3 : ((4 : ℝ) / 5) ^ (3 * n + 12) ≤ (4 / 5) ^ (t + Y) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        rw [pow_add, pow_add] at h3
        have h5 : 0 ≤ ((4 : ℝ) / 5) ^ (3 * n) := by positivity
        have h6 : (1 : ℝ) / 15 ≤ (4 / 5) ^ 12 := by norm_num
        nlinarith [mul_le_mul_of_nonneg_left h6 h5]
      have h4 : 0 ≤ ρ ^ 3 := by positivity
      nlinarith [h1.trans h2]
  have hgeom : ∀ n : ℕ, ∑ t ∈ range n, ((4 : ℝ) / 5) ^ t ≤ 5 := fun n => by
    rw [range_eq_Ico]
    refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans ?_
    norm_num
  rw [startVertices, sum_image fun a _ b _ h => by
    simp only [Prod.mk.injEq, Nat.cast_inj, true_and] at h
    exact Prod.ext h.1 h.2, sum_product]
  calc ∑ t ∈ range (T + 2), ∑ Y ∈ range (m + 1),
        ρ ^ (max (cornerDist m ((t : ℤ), (0 : ℤ), (Y : ℤ))) 4 - 1)
      ≤ ∑ t ∈ range (T + 2), ∑ Y ∈ range (m + 1),
        (15 * ρ ^ 3 * ((4 / 5) ^ t * (4 / 5) ^ Y) + ρ ^ m) :=
        sum_le_sum fun t _ => sum_le_sum fun Y _ => hterm t Y
    _ = 15 * ρ ^ 3 * ((∑ t ∈ range (T + 2), (4 / 5) ^ t) * ∑ Y ∈ range (m + 1), (4 / 5) ^ Y) +
        (T + 2) * (m + 1) * ρ ^ m := by
        simp only [sum_add_distrib, ← mul_sum, sum_mul_sum, sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 15 * ρ ^ 3 * (5 * 5) + (T + 2) * (m + 1) * ρ ^ m := by
        refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul (hgeom _) (hgeom _)
          (sum_nonneg fun _ _ => by positivity) (by norm_num)) (by positivity)) le_rfl
    _ = _ := by ring

/-- **The failure bound with a separate treatment of the walks with at most three steps.** -/
theorem prob_and_injectionFail_le {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 3 ≤ m)
    {dec : Decoder (injProblem b m T)} (hdec : IsInjectionDecoder p dec)
    {Acc Bad : Finset (circuit b m T).Mech → Prop}
    (hBad : ∀ Φ, Acc Φ → ∀ a ∈ startVertices m T, ∀ l : List (ℤ × ℤ × ℤ),
      (∀ x ∈ l, x ∈ directions b) → l.length < 4 →
      (injGraph b m T).IsFailingWalk (lineRate b m p p) Φ a l → Bad Φ) :
    eventProb ((circuit b m T).depolWeight (strength p p)) (fun Φ => Acc Φ ∧
        (injProblem b m T).L *ᵥ (F2.indicator Φ +
          dec.decode ((injProblem b m T).H *ᵥ F2.indicator Φ)) ≠ 0) ≤
      eventProb ((circuit b m T).depolWeight (strength p p)) Bad + 2060000000 * p ^ 2 +
        6 * (T + 2) * (m + 1) * √(p * 980) ^ (m + 1) := by
  classical
  set ρ := √(p * 980) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ8 : ρ ≤ 1 / 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hρ2 : ρ ^ 2 = 980 * p := by rw [hρ, Real.sq_sqrt (by positivity), mul_comm]
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  have s₁ := step_term_le (ε := (52 * p + 20 * p) / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.13998)
    (by rw [hρ2]; linarith)
  have s₂ := step_term_le (ε := (28 * p + 20 * p) / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.11429)
    (by rw [hρ2]; linarith)
  have s₃ := step_term_le (ε := 16 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.06599)
    (by rw [hρ2]; linarith)
  have s₄ := step_term_le (ε := 8 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.04666)
    (by rw [hρ2]; linarith)
  have s₅ := step_term_le (ε := 22 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.0774)
    (by rw [hρ2]; linarith)
  have hK : ∀ e, ρ + 2 * √(lineRate b m p p e) ≤ 5 / 4 * ρ := by
    intro e
    have h1 : √(lineRate b m p p e) ≤ √((52 * p + 20 * p) / 15) :=
      Real.sqrt_le_sqrt ((lineRate_le hp e).trans (by linarith))
    linarith [s₁.1]
  have hsum := sum_lineRate_le (b := b) (m := m) (p := p) (h := p) (ρ := 1)
    (g := fun ε => 2 * √ε / (ρ + 2 * √ε)) (by simp) (by positivity) (by positivity) (by positivity)
    (by positivity) s₁.2 s₂.2 s₃.2 s₄.2 s₅.2 (by norm_num) (by norm_num)
  have key := (injGraph b m T).prob_and_logicalFail_le (ε := lineRate b m p p)
    (steps := directions b) (S := startVertices m T) (D := cornerDist m) (M := 4)
    (κ := 2) (ρ := ρ) (K := 5 / 4 * ρ) neg_mem_directions (fun μ u v h => sub_mem_directions h)
    (fun μ e h => lineRate_pos_of_lab hp h) (injGraph_disjoint (by omega))
    (fun a ha μ e he hae => mem_startVertices_of_lab ha he hae)
    (fun a ha l hl hend => cornerDist_le ha hl hend) (by norm_num) hBad hdec hw
    one_le_two (injGraph_rate_le hp (by omega)) hρ0 (by linarith) hsum (by positivity)
    (fun u x _ => hK _)
  refine key.trans ?_
  have hS := sum_cornerDist_four_le (m := m) (T := T) hρ0 hρ8
  have hfar : ∑ a ∈ startVertices m T,
      (2 : ℝ) ^ 2 * (5 / 4 * ρ * (ρ ^ (max (cornerDist m a) 4 - 1) / (1 - ρ))) ≤
      2060000000 * p ^ 2 + 6 * (T + 2) * (m + 1) * ρ ^ (m + 1) := by
    have h1 : ∑ a ∈ startVertices m T,
        (2 : ℝ) ^ 2 * (5 / 4 * ρ * (ρ ^ (max (cornerDist m a) 4 - 1) / (1 - ρ))) =
        5 * ρ / (1 - ρ) * ∑ a ∈ startVertices m T, ρ ^ (max (cornerDist m a) 4 - 1) := by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring
    have h2 : 5 * ρ / (1 - ρ) ≤ 40 / 7 * ρ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h4 : ρ ^ 4 = 960400 * p ^ 2 := by
      rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hρ2]
      ring
    have h5 : 0 ≤ ((T : ℝ) + 2) * (m + 1) * ρ ^ (m + 1) := by positivity
    have h6 : 0 ≤ p ^ 2 := by positivity
    rw [h1]
    calc _ ≤ 40 / 7 * ρ * (375 * ρ ^ 3 + (T + 2) * (m + 1) * ρ ^ m) :=
          mul_le_mul h2 hS (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 40 / 7 * 375 * ρ ^ 4 + 40 / 7 * ((T + 2) * (m + 1) * ρ ^ (m + 1)) := by ring
      _ ≤ _ := by rw [h4]; linarith
  linarith

/-- The probability of a fault on one of the lines of a set. -/
theorem prob_exists_lab_le {w : Finset (circuit b m T).Mech → ℝ} {q : (circuit b m T).Mech → ℝ}
    (hw : IsLocalStochastic w q) (N : Finset (Sym2 (ℤ × ℤ × ℤ))) :
    eventProb w (fun Φ => ∃ e ∈ N, ∃ μ ∈ Φ, (matchingGraph b m T).lab μ = some e) ≤
      ∑ e ∈ N, linkRate (injGraph b m T).lab q e := by
  classical
  refine eventProb_le_sum hw.nonneg N _ (fun Φ h => h) fun e _ => ?_
  have h1 := hw.sum_forall_mem_label_le (injGraph b m T).lab {e}
  rw [prod_singleton, sum_filter_eq_eventProb] at h1
  exact (eventProb_mono hw.nonneg fun Φ h e' he' => (mem_singleton.1 he') ▸ h).trans h1

/-- The probability that a run is accepted and the decoder flips the logical operator. -/
noncomputable def postselectedFail (p : ℝ) (r : ℕ) (dec : Decoder (injProblem b m T)) : ℝ :=
  eventProb ((circuit b m T).depolWeight (strength p p)) fun Φ =>
    IsQuiet r ((injProblem b m T).H *ᵥ F2.indicator Φ) ∧ (injProblem b m T).L *ᵥ (F2.indicator Φ +
      dec.decode ((injProblem b m T).H *ᵥ F2.indicator Φ)) ≠ 0

/-- The probability that a check near the corner fires in the first two rounds. -/
noncomputable def rejectedInjection (b : CheckBasis) (m T : ℕ) (p : ℝ) (r : ℕ) : ℝ :=
  eventProb ((circuit b m T).depolWeight (strength p p)) fun Φ =>
    ¬ IsQuiet r ((injProblem b m T).H *ᵥ F2.indicator Φ)

/-- **The bound for the accepted failures**, `22 p + 2.1 · 10⁹ p² + 6 (T + 2) d ρ ^ d` with
`ρ = √(980 p)` and `d = m + 1`. -/
noncomputable def postselectedError (m T : ℕ) (p : ℝ) : ℝ :=
  22 * p + 2100000000 * p ^ 2 + 6 * (T + 2) * (m + 1) * √(p * 980) ^ (m + 1)

/-- **Corner injection with postselection** (circuit-level noise). A state on the corner qubit is
injected into the surface code of distance `d = m + 1 ≥ 4` by `T + 1` rounds of the printed circuit,
where every operation fails with probability `p ≤ 1/62720`. A run is discarded if a check
`(t, X, Y)` with `t ≤ 1`, `X ≤ r`, `Y ≤ r` fires, `r ≥ 3`. In both bases, a run is accepted and a
matching decoder flips the logical operator with probability at most
`22 p + 2.1 · 10⁹ p² + 6 (T + 2) d ρ ^ d`, `ρ = √(980 p)`. The term `22 p` is the total rate of
single faults on the lines `directLinks b`, which no detector sees (`directLinks_undetected`). -/
theorem postselectedFail_le {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 3 ≤ m) {r : ℕ}
    (hr : 3 ≤ r) {dec : Decoder (injProblem b m T)} (hdec : IsInjectionDecoder p dec) :
    postselectedFail p r dec ≤ postselectedError m T p := by
  classical
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  have h1 := prob_and_injectionFail_le (T := T) hp hp0 hm hdec
    (Acc := fun Φ => IsQuiet r ((injProblem b m T).H *ᵥ F2.indicator Φ))
    (Bad := fun Φ => ∃ i ∈ (univ : Finset (Fin 3)), ![
      fun Φ => ∃ e ∈ directLinks b, ∃ μ ∈ Φ, (matchingGraph b m T).lab μ = some e,
      fun Φ => ∃ u ∈ middleVertices, TwoFaultsAt b m T u Φ, TwoFaultsOnTriple b m T] i Φ) (by
    intro Φ hΦ a ha l hl h4 h
    match l, hl, h4, h with
    | [], _, _, h => exact absurd h.pos (by simp)
    | [x], hl, _, h =>
      exact ⟨0, mem_univ _, exists_fault_directLinks hp hp0 hm ha (hl x (by simp)) h⟩
    | [x, y], hl, _, h =>
      exact ⟨1, mem_univ _, exists_twoFaultsAt hp hp0 hm hr hΦ ha (hl x (by simp))
        (hl y (by simp)) h⟩
    | [x, y, z], hl, _, h =>
      exact ⟨2, mem_univ _, twoFaultsOnTriple_of_isFailingWalk hp hp0 hm ha (hl x (by simp))
        (hl y (by simp)) (hl z (by simp)) h⟩
    | _ :: _ :: _ :: _ :: _, _, h4, _ => simp at h4; omega)
  have h2 := eventProb_le_sum hw.nonneg (univ : Finset (Fin 3)) (![
      fun Φ => ∃ e ∈ directLinks b, ∃ μ ∈ Φ, (matchingGraph b m T).lab μ = some e,
      fun Φ => ∃ u ∈ middleVertices, TwoFaultsAt b m T u Φ, TwoFaultsOnTriple b m T])
    (fun Φ h => h) (b := ![22 * p, 106176 * p ^ 2, 13380000 * p ^ 2]) (by
      intro i _
      fin_cases i
      · exact (prob_exists_lab_le hw _).trans (sum_directLinks_le hp (by omega))
      · refine (eventProb_le_sum hw.nonneg _ _ (fun Φ h => h)
          fun u _ => prob_twoFaultsAt_le hp (by linarith) (by omega) u).trans_eq ?_
        rw [sum_const, show #middleVertices = 8 from rfl, nsmul_eq_mul]
        simp only [Nat.cast_ofNat, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
      · exact prob_twoFaultsOnTriple_le hp (by linarith) (by omega))
  rw [Fin.sum_univ_three] at h2
  simp only [Matrix.cons_val] at h2
  have h3 : 0 ≤ p ^ 2 := by positivity
  unfold postselectedFail postselectedError
  refine h1.trans ?_
  linarith

/-- **The failure probability without postselection**, with an error of second order: at most
`430 p + 2.1 · 10⁹ p² + 6 (T + 2) d ρ ^ d`. This improves the middle term `1080 ρ ^ 3` of
`injectionFail_le` for small `p`. -/
theorem injectionFail_le_sq {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 3 ≤ m)
    {dec : Decoder (injProblem b m T)} (hdec : IsInjectionDecoder p dec) :
    injectionFail p dec ≤ 430 * p + 2100000000 * p ^ 2 +
      6 * (T + 2) * (m + 1) * √(p * 980) ^ (m + 1) := by
  classical
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  have h1 := prob_and_injectionFail_le (T := T) hp hp0 hm hdec (Acc := fun _ => True)
    (Bad := fun Φ => ∃ i ∈ (univ : Finset (Fin 2)), ![
      fun Φ => ∃ e ∈ cornerLinks b, ∃ μ ∈ Φ, (matchingGraph b m T).lab μ = some e,
      TwoFaultsOnTriple b m T] i Φ) (by
    intro Φ _ a ha l hl h4 h
    by_cases h2 : l.length ≤ 2
    · exact ⟨0, mem_univ _, exists_fault_cornerLinks hp hp0 (by omega) ha hl h2 h⟩
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 (by omega : l.length = 3)
    exact ⟨1, mem_univ _, twoFaultsOnTriple_of_isFailingWalk hp hp0 hm ha (hl x (by simp))
      (hl y (by simp)) (hl z (by simp)) h⟩)
  have h2 := eventProb_le_sum hw.nonneg (univ : Finset (Fin 2)) (![
      fun Φ => ∃ e ∈ cornerLinks b, ∃ μ ∈ Φ, (matchingGraph b m T).lab μ = some e,
      TwoFaultsOnTriple b m T])
    (fun Φ h => h) (b := ![430 * p, 13380000 * p ^ 2]) (by
      intro i _
      fin_cases i
      · exact (prob_exists_lab_le hw _).trans (sum_cornerLinks_le hp (by omega))
      · exact prob_twoFaultsOnTriple_le hp (by linarith) (by omega))
  rw [Fin.sum_univ_two] at h2
  simp only [Matrix.cons_val] at h2
  have h3 : 0 ≤ p ^ 2 := by positivity
  unfold injectionFail ComposableFT.failProb
  rw [sum_filter_eq_eventProb]
  refine (eventProb_mono hw.nonneg fun Φ h => ⟨trivial, h⟩).trans (h1.trans ?_)
  linarith

/-- **A fault on a direct line is invisible and flips the logical operator.** -/
theorem directLinks_undetected (hm : 2 ≤ m) {e : Sym2 (ℤ × ℤ × ℤ)} (he : e ∈ directLinks b)
    {μ : (circuit b m T).Mech} (hμ : (matchingGraph b m T).lab μ = some e) :
    (∀ d, (injProblem b m T).H d μ = 0) ∧ ∀ o, (injProblem b m T).L o μ = 1 := by
  classical
  have key : ∃ u v : ℤ × ℤ × ℤ, e = s(u, v) ∧ u ∈ boundaryA ∧ v ∈ openChecks m := by
    have h2 : (2 : ℤ) ≤ m := by exact_mod_cast hm
    cases b <;> simp only [directLinks, mem_insert, mem_singleton] at he
    · rcases he with rfl | rfl <;>
        exact ⟨_, _, rfl, by simp [boundaryA], by simp [openChecks]; omega⟩
    · rcases he with rfl | rfl | rfl | rfl <;>
        exact ⟨_, _, rfl, by simp [boundaryA], by simp [openChecks]; omega⟩
  obtain ⟨u, v, rfl, hu, hv⟩ := key
  refine ⟨fun d => ?_, fun o => ?_⟩
  · rw [(injGraph b m T).H_eq d μ, show (injGraph b m T).lab μ = some s(u, v) from hμ,
      Option.elim_some]
    refine Sym2.incidence_eq_zero_of_forall_notMem fun w hw hw' => ?_
    have h1 := (injGraph b m T).pos_notMem d
    rw [← show w = (injGraph b m T).pos d from hw'] at h1
    rcases Sym2.mem_iff.1 hw with rfl | rfl
    · exact h1 (Or.inl hu)
    · exact h1 (Or.inr (Or.inr hv))
  · rw [(injGraph b m T).L_eq o μ, show (injGraph b m T).lab μ = some s(u, v) from hμ,
      Option.elim_some, Sym2.incidence_mk]
    have h1 : v ∉ (injGraph b m T).A := fun h =>
      injGraph_disjoint (b := b) (T := T) hm v h (Or.inr hv)
    rw [ite_eq_left (show u ∈ (injGraph b m T).A from hu), ite_eq_right h1, add_zero]

/-! ### The rejected runs -/

/-- **The probability of a rejection** is at most `231 r (r + 1) p`: every line at one of the
`2 r (r + 1)` checks can make it fire. -/
theorem rejectedInjection_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hm : 1 ≤ m) (r : ℕ) :
    rejectedInjection b m T p r ≤ 231 * (r * (r + 1)) * p := by
  classical
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  set U : Finset (ℕ × ℕ × ℕ) := range 2 ×ˢ (range r ×ˢ range (r + 1)) with hU
  have hcase : ∀ Φ, ¬ IsQuiet r ((injProblem b m T).H *ᵥ F2.indicator Φ) → ∃ c ∈ U,
      ∃ μ ∈ Φ, ∃ e, (matchingGraph b m T).lab μ = some e ∧
        ((c.1 : ℤ), (c.2.1 : ℤ) + 1, (c.2.2 : ℤ)) ∈ e := by
    intro Φ h
    simp only [IsQuiet, not_forall] at h
    obtain ⟨d, h1, h2, h3, hne⟩ := h
    refine ⟨(d.val.1.val, d.val.2.1.val, d.val.2.2.val), mem_product.2 ⟨mem_range.2
      (Nat.lt_succ_of_le h1), mem_product.2 ⟨mem_range.2 h2, mem_range.2 (Nat.lt_succ_of_le h3)⟩⟩,
      ?_⟩
    simp only [mulVec, dotProduct, F2.indicator_apply, mul_ite, mul_one, mul_zero, sum_ite_mem,
      univ_inter] at hne
    obtain ⟨μ, hμ, hne⟩ := exists_ne_zero_of_sum_ne_zero hne
    rw [(injGraph b m T).H_eq d μ] at hne
    refine ⟨μ, hμ, ?_⟩
    cases he : (injGraph b m T).lab μ with
    | none => simp [he] at hne
    | some e =>
      refine ⟨e, he, ?_⟩
      by_contra hno
      refine hne ?_
      rw [he, Option.elim_some]
      exact Sym2.incidence_eq_zero_of_forall_notMem fun w hw hw' => hno (by
        rwa [show w = detPos d.val from hw'] at hw)
  refine (eventProb_le_sum hw.nonneg U _ hcase (b := fun _ => 576 / 5 * p) fun c _ => ?_).trans ?_
  · refine (eventProb_le_sum hw.nonneg (univ.filter fun μ => ∃ e, (matchingGraph b m T).lab μ =
      some e ∧ ((c.1 : ℤ), (c.2.1 : ℤ) + 1, (c.2.2 : ℤ)) ∈ e) (fun μ Φ => {μ} ⊆ Φ)
      (fun Φ ⟨μ, hμ, h⟩ => ⟨μ, mem_filter.2 ⟨mem_univ _, h⟩, singleton_subset_iff.2 hμ⟩)
      (b := (circuit b m T).faultRate (strength p p)) fun μ _ => ?_).trans
        (sum_rate_at_vertex_le hp hm _)
    have h2 := hw.sum_superset_le {μ}
    rwa [prod_singleton, sum_filter_eq_eventProb] at h2
  · rw [sum_const, hU, card_product, card_product, card_range, card_range, card_range,
      nsmul_eq_mul]
    push_cast
    have h1 : 0 ≤ (r : ℝ) * (r + 1) * p := by positivity
    linarith

end FowlerCircuit
