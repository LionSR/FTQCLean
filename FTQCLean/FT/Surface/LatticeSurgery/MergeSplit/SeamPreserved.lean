/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.SeamMeasured

/-!
# Separate rounds, merge, and separate rounds: the preserved basis

The checks of the preserved basis `b` in `seamCircuit`. The qubits of the seam are prepared and
measured in this basis, so all detectors of the memory experiment are detectors here: a check at the
seam in a round without merge and the check with the qubits of the seam differ by known values. The
links are those of the memory experiment, without the links of the seam outside the merge. So the
distance is the full width `m + 1`.

A qubit next to the seam waits in a step in which its partner is absent. The bound `seamRate` for
the rates of the links takes this into account. The threshold of the proof is `1/1150`, in place of
`1/980` for the memory experiment. It replaces the threshold `1/4900` of `Dual.lean`, where the seam
qubits are not measured.

* `preservedSeamFail_le`: the failure probability of the preserved logical operator.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis} {k t₁ t₂ : ℕ}

open Classical in
/-- **The decoding problem of the preserved basis**: the detectors of the memory experiment, and the
preserved logical operator. -/
noncomputable def seamProblem (b : CheckBasis) (m T k t₁ t₂ : ℕ) :
    DistProblem (Det m T) (Fin 1) (seamCircuit b m T k t₁ t₂).Mech where
  H := of fun d μ => (seamLab b m T k t₁ t₂ b μ).elim 0 (Sym2.incidence {detPos d})
  L := of fun _ μ => (seamLab b m T k t₁ t₂ b μ).elim 0 (Sym2.incidence boundaryA)

/-- **The matching graph of the preserved basis.** -/
noncomputable def seamGraph (b : CheckBasis) (m T k t₁ t₂ : ℕ) :
    MatchingGraph (seamProblem b m T k t₁ t₂) (ℤ × ℤ × ℤ) where
  pos := detPos
  A := boundaryA
  B := boundaryB m
  lab := seamLab b m T k t₁ t₂ b
  H_eq d μ := by
    classical
    change (seamLab b m T k t₁ t₂ b μ).elim 0 _ = _
    congr!
  L_eq o μ := by
    classical
    change (seamLab b m T k t₁ t₂ b μ).elim 0 _ = _
    congr!
  interior μ e he x hx hA hB := by
    obtain ⟨h1, h2, h3⟩ := mem_box_of_seamLab he hx
    exact exists_detPos h1 h2 h3 hA hB
  pos_notMem d := by
    have := d.2.1.isLt
    simp only [detPos, boundaryA, boundaryB, Set.mem_union, Set.mem_ofPred_eq]
    omega

/-! ### Rates -/

/-- The bound for the rate of a link, as a function of its direction in the basis `Z`. -/
noncomputable def seamDirRate (p : ℝ) (x : ℤ × ℤ × ℤ) : ℝ :=
  if x = (0, 1, 0) ∨ x = -(0, 1, 0) ∨ x = (1, 0, 0) ∨ x = -(1, 0, 0) then 78 * p / 15
  else if x = (0, 0, 1) ∨ x = -(0, 0, 1) then 53 * p / 15
  else if x = (1, 0, 1) ∨ x = -(1, 0, 1) then 28 * p / 15
  else 8 * p / 15

theorem seamDirRate_neg (p : ℝ) (x : ℤ × ℤ × ℤ) : seamDirRate p (-x) = seamDirRate p x := by
  unfold seamDirRate
  simp only [neg_eq_iff_eq_neg, neg_neg, or_comm, or_left_comm]

/-- **The bound for the rate of a link** in the preserved basis. -/
noncomputable def seamRate (b : CheckBasis) (p : ℝ) : Sym2 (ℤ × ℤ × ℤ) → ℝ :=
  Sym2.lift ⟨fun u v => seamDirRate p (orient b (v - u)), fun u v => by
    change seamDirRate p (orient b (v - u)) = seamDirRate p (orient b (u - v))
    rw [← neg_sub u v, orient_neg, seamDirRate_neg]⟩

theorem seamRate_mk (p : ℝ) (u v : ℤ × ℤ × ℤ) :
    seamRate b p s(u, v) = seamDirRate p (orient b (v - u)) := rfl

theorem seamRate_pos {p : ℝ} (hp : 0 < p) (e : Sym2 (ℤ × ℤ × ℤ)) : 0 < seamRate b p e := by
  induction e with
  | _ u v =>
    rw [seamRate_mk]
    unfold seamDirRate
    split_ifs <;> positivity

theorem dirRate_le_seamDirRate {p : ℝ} (hp : 0 ≤ p) (x : ℤ × ℤ × ℤ) :
    dirRate p p x ≤ seamDirRate p x := by
  unfold dirRate seamDirRate
  split_ifs <;> linarith

theorem lineRate_le_seamRate {p : ℝ} (hp : 0 ≤ p) (e : Sym2 (ℤ × ℤ × ℤ)) :
    lineRate b m p p e ≤ seamRate b p e := by
  induction e with
  | _ u v =>
    rw [lineRate_mk, seamRate_mk]
    split_ifs with h
    · obtain ⟨rfl, -, h | h⟩ := h
      · rw [h]
        have : seamDirRate p (orient .X (1, 1, 0)) = 28 * p / 15 := by
          unfold seamDirRate
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
        rw [this]
        linarith
      · rw [← neg_sub, h]
        have : seamDirRate p (orient .X (-(1, 1, 0))) = 28 * p / 15 := by
          unfold seamDirRate
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
        rw [this]
        linarith
    · exact dirRate_le_seamDirRate hp _
    · unfold seamDirRate
      split_ifs <;> positivity

theorem seamDirRate_values (p : ℝ) : seamDirRate p (0, 1, 0) = 78 * p / 15 ∧
    seamDirRate p (1, 0, 0) = 78 * p / 15 ∧ seamDirRate p (0, 0, 1) = 53 * p / 15 ∧
      seamDirRate p (1, 0, 1) = 28 * p / 15 ∧ seamDirRate p (1, -1, 1) = 8 * p / 15 ∧
        seamDirRate p (1, 1, 0) = 8 * p / 15 := by
  unfold seamDirRate
  refine ⟨ite_eq_left (by decide), ite_eq_left (by decide), ?_, ?_, ?_, ?_⟩
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

/-- A bound for the rate of a line with a given direction. -/
theorem lineRate_step_le {p M : ℝ} (u x : ℤ × ℤ × ℤ) (h0 : 0 ≤ M) (h1 : dirRate p p x ≤ M)
    (h2 : b = .X → x = (1, 0, 1) → 22 * p / 15 ≤ M) (h3 : -orient b x ≠ (1, 1, 0)) :
    lineRate b m p p s(u, u + orient b x) ≤ M := by
  rw [lineRate_mk, add_sub_cancel_left, sub_add_cancel_left, orient_orient]
  split_ifs with h
  · obtain ⟨rfl, -, h | h⟩ := h
    · exact h2 rfl (by rw [← orient_orient .X x, h]; rfl)
    · exact absurd h h3
  · exact h1
  · exact h0

theorem seamRate_step (p : ℝ) (u x : ℤ × ℤ × ℤ) :
    seamRate b p s(u, u + orient b x) = seamDirRate p x := by
  rw [seamRate_mk, add_sub_cancel_left, orient_orient]

/-- The bound for a link with an additional rate. -/
theorem IsExtraWire.lineRate_add_le {p : ℝ} (hp : 0 ≤ p) {n : ℕ} {q : Qubit m T}
    (h : IsExtraWire b b k t₁ t₂ n q) {e : Sym2 (ℤ × ℤ × ℤ)} (he : link b (n + 1) q = some e) :
    lineRate b m p p e + wireBoost b b q * p / 15 ≤ seamRate b p e := by
  obtain ⟨v₁, v₂, v₃, v₄, -, -⟩ := seamDirRate_values p
  -- the four directions
  have k₁ : ∀ u : ℤ × ℤ × ℤ, e = s(u, u + orient b (0, 1, 0)) →
      lineRate b m p p e + 6 * p / 15 ≤ seamRate b p e := by
    rintro u rfl
    have := lineRate_step_le (b := b) (m := m) (p := p) (M := 72 * p / 15) u (0, 1, 0)
      (by positivity) (by rw [dirRate_space]; linarith) (by rintro - ⟨⟩) (by cases b <;> decide)
    rw [seamRate_step, v₁]
    linarith
  have k₂ : ∀ u : ℤ × ℤ × ℤ, e = s(u, u + orient b (1, 0, 0)) →
      lineRate b m p p e + 6 * p / 15 ≤ seamRate b p e := by
    rintro u rfl
    have := lineRate_step_le (b := b) (m := m) (p := p) (M := 72 * p / 15) u (1, 0, 0)
      (by positivity) (by rw [dirRate_time]; linarith) (by rintro - ⟨⟩) (by cases b <;> decide)
    rw [seamRate_step, v₂]
    linarith
  have k₃ : ∀ u : ℤ × ℤ × ℤ, e = s(u, u + orient b (0, 0, 1)) →
      lineRate b m p p e + 5 * p / 15 ≤ seamRate b p e := by
    rintro u rfl
    have := lineRate_step_le (b := b) (m := m) (p := p) (M := 48 * p / 15) u (0, 0, 1)
      (by positivity) (by rw [dirRate_row]; linarith) (by rintro - ⟨⟩) (by cases b <;> decide)
    rw [seamRate_step, v₃]
    linarith
  have k₄ : ∀ u : ℤ × ℤ × ℤ, e = s(u, u + orient b (1, 0, 1)) →
      lineRate b m p p e + 6 * p / 15 ≤ seamRate b p e := by
    rintro u rfl
    have := lineRate_step_le (b := b) (m := m) (p := p) (M := 22 * p / 15) u (1, 0, 1)
      (by positivity) (by rw [dirRate_rowDiag]; linarith) (fun _ _ => le_rfl)
      (by cases b <;> decide)
    rw [seamRate_step, v₄]
    linarith
  -- equality of a link with a step
  have hstep : ∀ {t X Y t' X' Y' : ℤ} (x : ℤ × ℤ × ℤ), s((t, X, Y), (t', X', Y')) = e →
      t' = t + (orient b x).1 → X' = X + (orient b x).2.1 → Y' = Y + (orient b x).2.2 →
      e = s((t, X, Y), (t, X, Y) + orient b x) := by
    rintro t X Y t' X' Y' x rfl rfl rfl rfl
    rfl
  cases q with
  | za r i Y =>
    obtain ⟨-, he⟩ := link_za_eq_some.1 he
    exact k₂ _ (hstep _ he (by cases b <;> rfl) (by cases b <;> simp [orient])
      (by cases b <;> simp [orient]))
  | xa r X Y => simp only [IsExtraWire, ite_true] at h
  | h X Y =>
    obtain ⟨-, he⟩ := link_h_eq_some.1 he
    simp only [IsExtraWire, ite_true] at h
    cases b
    · refine k₄ _ (hstep _ he ?_ ?_ ?_) <;> simp only [orient, lag] at h ⊢ <;> omega
    · refine k₁ _ (hstep _ he ?_ ?_ ?_) <;> simp only [orient, lag] at h ⊢ <;> omega
  | v i Y =>
    obtain ⟨-, he⟩ := link_v_eq_some.1 he
    simp only [IsExtraWire, ite_true] at h
    simp only [wireBoost, ite_true]
    cases b
    · refine le_trans ?_ (k₁ _ (hstep _ he ?_ ?_ ?_))
      · linarith
      · simp only [orient, lag] at h ⊢
        omega
      · simp only [orient, add_zero]
      · simp only [orient]
    · refine k₃ _ (hstep _ he ?_ ?_ ?_) <;> simp only [orient, lag] at h ⊢ <;> omega

/-- **The rates of the links in the preserved basis.** -/
theorem seam_rate_le (hm : 1 ≤ m) (ht : t₁ < t₂) {p : ℝ} (hp : 0 ≤ p) (e : Sym2 (ℤ × ℤ × ℤ)) :
    linkRate (seamGraph b m T k t₁ t₂).lab
      ((seamCircuit b m T k t₁ t₂).faultRate (strength p p)) e ≤
        (seamGraph b m T k t₁ t₂).boundaryFactor 2 e * seamRate b p e := by
  have hrate : rate b m T p p e ≤ (seamGraph b m T k t₁ t₂).boundaryFactor 2 e *
      lineRate b m p p e := rate_le (b := b) (T := T) hp hp hm e
  have h1 : 1 ≤ (seamGraph b m T k t₁ t₂).boundaryFactor 2 e := by
    unfold MatchingGraph.boundaryFactor
    split_ifs <;> norm_num
  set c := (seamGraph b m T k t₁ t₂).boundaryFactor 2 e
  by_cases h : ∃ n, ∃ q : Qubit m T, IsExtraWire b b k t₁ t₂ n q ∧ link b (n + 1) q = some e
  · obtain ⟨n, q, hw, hl⟩ := h
    have hb0 : 0 ≤ wireBoost b b q := by
      unfold wireBoost
      split <;> (try split_ifs) <;> norm_num
    have h3 := linkRate_seamLab_le (a := b) (b := b) (m := m) (T := T) (k := k) ht hp (e := e)
      (x := wireBoost b b q) hb0 fun n' q' hw' hl' => by
        rw [(hw'.unique ht hw hl' hl).2]
    have h4 := hw.lineRate_add_le hp hl
    have h5 : 0 ≤ wireBoost b b q * p / 15 := by positivity
    refine h3.trans ?_
    have h6 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ c)
    have h7 := mul_le_mul_of_nonneg_right h1 h5
    linarith
  · push Not at h
    have h3 := linkRate_seamLab_le (a := b) (b := b) (m := m) (T := T) (k := k) ht hp (e := e)
      (x := 0) le_rfl fun n q hw hl => absurd hl (h n q hw)
    refine h3.trans ?_
    rw [zero_mul, zero_div, add_zero]
    exact hrate.trans (mul_le_mul_of_nonneg_left (lineRate_le_seamRate hp e) (by linarith))

/-! ### The failure probability -/

/-- A matching decoder for the preserved basis, with the costs `-log (seamRate)`. -/
def IsSeamDecoder (p : ℝ) (dec : Decoder (seamProblem b m T k t₁ t₂)) : Prop :=
  dec.IsMinCost ((seamGraph b m T k t₁ t₂).linkCost (seamRate b p))

theorem exists_isSeamDecoder (p : ℝ) :
    ∃ dec : Decoder (seamProblem b m T k t₁ t₂), IsSeamDecoder p dec :=
  ⟨_, (seamProblem b m T k t₁ t₂).isMinCost_minCostDecoder _⟩

/-- Sums over the lines at a vertex. -/
theorem sum_seamRate_le {p w₁ w₂ w₃ w₄ : ℝ} {g : ℝ → ℝ} (h₁ : g (78 * p / 15) ≤ w₁)
    (h₂ : g (53 * p / 15) ≤ w₂) (h₃ : g (28 * p / 15) ≤ w₃) (h₄ : g (8 * p / 15) ≤ w₄)
    (hsum : 4 * w₁ + 2 * w₂ + 2 * w₃ + 4 * w₄ ≤ 1) (u : ℤ × ℤ × ℤ) :
    ∑ x ∈ directions b, g (seamRate b p s(u, u + x)) ≤ 1 := by
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆⟩ := seamDirRate_values p
  rw [sum_directions]
  simp only [seamRate_step, seamDirRate_neg, v₁, v₂, v₃, v₄, v₅, v₆]
  linarith

/-- **The preserved basis in the circuit with separate rounds, merge, and separate rounds**, for
every local stochastic distribution `w` of the faults with the rates of the circuit. The exponent is
the full width `m + 1`, and the threshold of the proof is `1/1150`. -/
theorem preservedSeamFail_le (hm : 1 ≤ m) (ht : t₁ < t₂) {p : ℝ} (hp : 0 < p)
    (hp0 : p < 1 / 1150) {w : Finset (seamCircuit b m T k t₁ t₂).Mech → ℝ}
    (hw : IsLocalStochastic w ((seamCircuit b m T k t₁ t₂).faultRate (strength p p)))
    {dec : Decoder (seamProblem b m T k t₁ t₂)} (hdec : IsSeamDecoder p dec) :
    (eventProb w fun Φ => (seamProblem b m T k t₁ t₂).L *ᵥ (F2.indicator Φ +
      dec.decode ((seamProblem b m T k t₁ t₂).H *ᵥ F2.indicator Φ)) ≠ 0) ≤
      5 * (T + 2) * (m + 1) * √(p * 1150) ^ (m + 1) / (1 - √(p * 1150)) := by
  classical
  set ρ := √(p * 1150) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ1 : ρ < 1 := (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq Real.sqrt_one
  have hρ2 : ρ ^ 2 = 1150 * p := by rw [hρ, Real.sq_sqrt (by positivity), mul_comm]
  have s₁ := step_term_le (ε := 78 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.1346)
    (by rw [hρ2]; linarith)
  have s₂ := step_term_le (ε := 53 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.111)
    (by rw [hρ2]; linarith)
  have s₃ := step_term_le (ε := 28 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.0807)
    (by rw [hρ2]; linarith)
  have s₄ := step_term_le (ε := 8 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.0432)
    (by rw [hρ2]; linarith)
  have hK : ∀ e, ρ + 2 * √(seamRate b p e) ≤ 5 / 4 * ρ := by
    intro e
    induction e with
    | _ u v =>
      rw [seamRate_mk]
      unfold seamDirRate
      split_ifs
      · linarith [s₁.1]
      · linarith [s₂.1]
      · linarith [s₃.1]
      · linarith [s₄.1]
  have hsum := sum_seamRate_le (b := b) (p := p) (g := fun ε => 2 * √ε / (ρ + 2 * √ε)) s₁.2 s₂.2
    s₃.2 s₄.2 (by norm_num)
  have key := (seamGraph b m T k t₁ t₂).prob_and_logicalFail_le (ε := seamRate b p)
    (steps := directions b) (S := startVertices m T) (D := fun _ => m + 1) (M := 1)
    (Acc := fun _ => True) (Bad := fun _ => False)
    (κ := 2) (ρ := ρ) (K := 5 / 4 * ρ) neg_mem_directions
    (fun μ u v h => sub_mem_directions_of_seamLab h) (fun μ e _ => seamRate_pos hp e)
    (fun v h1 h2 => by
      simp only [seamGraph, boundaryA, boundaryB, Set.mem_ofPred_eq] at h1 h2
      omega)
    (fun x hx μ e he hxe => mem_windowVertices (k := k) (t₁ := t₁) (j := 0) hx he hxe)
    (fun x hx l hl hend => by
      have h := sum_bounds hl
      obtain ⟨⟨t, Y⟩, -, rfl⟩ := mem_image.1 hx
      simp only [seamGraph, boundaryB, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hend
      omega) le_rfl
    (fun Φ _ a _ l _ hlt h => absurd h.pos (by omega)) hdec hw
    one_le_two (seam_rate_le hm ht hp.le) hρ0 hρ1 hsum (by positivity) (fun u x _ => hK _)
  rw [eventProb_eq_zero (R := fun _ => False) fun _ => not_false, zero_add, sum_const,
    nsmul_eq_mul] at key
  refine (eventProb_mono hw.nonneg fun Φ h => ⟨trivial, h⟩).trans (key.trans ?_)
  have hc : (#(startVertices m T) : ℝ) ≤ (T + 2) * (m + 1) := by
    exact_mod_cast card_startVertices_le (m := m) (T := T)
  have h0 : 0 < 1 - ρ := by linarith
  rw [max_eq_left (by omega), Nat.add_sub_cancel]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

end FowlerCircuit
