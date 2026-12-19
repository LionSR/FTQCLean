/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RegularityUniv
import FTQCLean.FT.Hamiltonian.MixedThreshold

/-!
# Theorem 15.5 for Clifford circuits with no regularity in time of the bath and the coupling

The forms of Theorem 15.5 (p. 309) for Clifford circuits with the schedule and the Hamiltonian
model constructed (`QHam.exists_level_statDist_towerW`,
`QHam.exists_level_polylog_statDist_towerW`, `QHam.exists_level_statDist_clifford_hamiltonian`
and the mixed forms) ask the Hamiltonian of the bath and the coupling of each qubit to be
continuous in time. Definition 15.2 (p. 308) states no regularity in time. Here the same
theorems hold for every Hamiltonian of the bath integrable over the computation and every
strongly measurable coupling of each qubit of norm at most `η`. The Hamiltonian model of the
level (schedule, system Hamiltonian, locations of the coupling terms) is chosen before them.

## Main definitions

* `QHam.HamSimulatesReg`, `QHam.HamSimulatesRegMixed`.

## Main statements

* `QHam.hamSimulatesReg_towerW_succ`, `QHam.exists_level_statDist_towerW_reg`,
  `QHam.exists_level_polylog_statDist_towerW_reg`,
  `QHam.exists_level_statDist_clifford_hamiltonian_reg` and the mixed forms.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309).
-/

open Matrix Finset MeasureTheory

open scoped ComplexOrder

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Out] [DecidableEq Out]

open scoped Classical in
variable (H) in
/-- **The circuit `D` with the schedule `σ` simulates the distribution `P` within `ε` in the
Hamiltonian model with coupling strength `η`, with no regularity in time** (Gottesman,
Definition 15.2, p. 308). There is a Hamiltonian model of `D` with the schedule `σ` such that
for every Hamiltonian of the bath, self-adjoint, acting on the bath only and integrable over the
computation, and every coupling of each qubit to the bath, self-adjoint, strongly measurable,
acting on the qubit and the bath, of norm at most `η`, the model carries this bath Hamiltonian
and coupling terms whose sum at every time is the sum of the couplings of the qubits alive
during the step, and from every normalized state of the bath the outcome distribution is within
statistical distance `ε` of `P`. -/
def HamSimulatesReg (D : STower.Circuit Out) (σ : D.L → ℕ) (P : Out → ℝ) (η ε : ℝ) : Prop :=
  ∃ M : HamModel D H (Fintype.card D.Q - 1), M.time = σ ∧
    ∀ (HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
      (∀ s, HB s ∈ qloc D.L H (∅ : Finset D.Q)) → IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
      ∀ (g : D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H), (∀ q s, IsSelfAdjoint (g q s)) →
        (∀ q s, g q s ∈ qloc D.L H {q}) →
        (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
        (∀ q s, ‖g q s‖ ≤ η) →
        ∃ N : M.Noise, N.HB = HB ∧
          (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
            ∑ q with Alive D.prog σ j q, g q (j + s)) ∧
          ∀ h₀ : H, ‖h₀‖ = 1 →
            statDist (outDistQ (readQ D) (N.evolution (initVec _ _ h₀))) P ≤ ε

open scoped Classical in
variable (H) in
/-- **The circuit `D` with the schedule `σ` simulates `P` within `ε` from every mixed state of
the bath, with no regularity in time**: `QHam.HamSimulatesReg` with the outcome distribution
from a mixed state `ρ` of the bath. The model, the bath Hamiltonian and the coupling do not
depend on `ρ`. -/
def HamSimulatesRegMixed (D : STower.Circuit Out) (σ : D.L → ℕ) (P : Out → ℝ) (η ε : ℝ) :
    Prop :=
  ∃ M : HamModel D H (Fintype.card D.Q - 1), M.time = σ ∧
    ∀ (HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
      (∀ s, HB s ∈ qloc D.L H (∅ : Finset D.Q)) → IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
      ∀ (g : D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H), (∀ q s, IsSelfAdjoint (g q s)) →
        (∀ q s, g q s ∈ qloc D.L H {q}) →
        (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
        (∀ q s, ‖g q s‖ ≤ η) →
        ∃ N : M.Noise, N.HB = HB ∧
          (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
            ∑ q with Alive D.prog σ j q, g q (j + s)) ∧
          ∀ {J : Type} (ρ : BathMixture H J),
            statDist (ρ.law fun h => outDistQ (readQ D) (N.evolution (initVec _ _ h))) P ≤ ε

/-- **The pure form implies the mixed form** for a scheduled circuit, with no regularity in
time. -/
theorem HamSimulatesReg.mixed {D : STower.Circuit Out} {σ : D.L → ℕ} {P : Out → ℝ} {η ε : ℝ}
    (h : HamSimulatesReg H D σ P η ε) : HamSimulatesRegMixed H D σ P η ε := by
  obtain ⟨M, h1, h⟩ := h
  refine ⟨M, h1, fun HB hB hBm hBi g hgs hgm hgi hgη => ?_⟩
  obtain ⟨N, h2, h3, h4⟩ := h HB hB hBm hBi g hgs hgm hgi hgη
  exact ⟨N, h2, h3, fun ρ => ρ.statDist_law_le h4⟩

/-- **The levels `k + 1` of the tower simulate the ideal distribution with no regularity in
time** within the bound of `QHam.statDist_towerW_le_of_hamModel` for `m = 2`: the model is
that of `QHam.exists_hamModel_wfill_noise`, and the bound for all models continuous during each
step passes to the limit (Lemma 15.6, `QHam.HamModel.Noise.evolution_mem_of_isClosed`). -/
theorem hamSimulatesReg_towerW_succ (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {η : ℝ} (hη : 0 ≤ η) (hth : 2 * η ≤ 1 / cohW) (k : ℕ) {ε : ℝ}
    (hε : ((1 + NonMarkovianLevel.towerRate cohW 1 (2 * η) (k + 1)) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohW 1 (2 * η) (k + 1)) ^
          Fintype.card C.L - 1)) ≤ ε) :
    HamSimulatesReg H (towerW C τ (k + 1)) (timeW C τ (k + 1)) (C.bornLaw 0) η ε := by
  obtain ⟨M, -, hMt, hMm, hM⟩ := exists_hamModel_wfill_noise (H := H)
    (sft (towerW C τ k).fixC) (sftTime (towerW C τ k).fixC (timeW C τ k))
    (isSched_sftTime _ _ (isSched_fixC (isSched_towerW C τ hτ k)))
  refine ⟨M, hMt, fun HB hB hBm hBi g hg hgm hgi hgη => ?_⟩
  obtain ⟨N, hNB, hNη, hNs⟩ := hM HB hB hBm hBi g hg hgm hgi hη hgη
  refine ⟨N, hNB, hNs, fun h₀ hn₀ => ?_⟩
  refine N.evolution_mem_of_isClosed (S := {U | statDist (outDistQ (readQ (towerW C τ (k + 1)))
      (U (initVec _ _ h₀))) (C.bornLaw 0) ≤ ε}) hNη
    (isClosed_le (by unfold statDist outDistQ; fun_prop) continuous_const)
    fun M' hst _ _ hcl hη' => ?_
  have h := statDist_towerW_le_of_hamModel C τ hC hτ hfull (k + 1) M' hη'
    (by rw [hcl, hst]; exact hMm) (by rw [Nat.cast_ofNat]; exact hth) h₀ hn₀
  rw [Nat.cast_ofNat] at h
  exact h.trans hε

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 for Clifford circuits, the
threshold, with the schedule constructed and no regularity in time of the bath and of the
coupling** (Gottesman, Theorem 15.5, p. 309). As `QHam.exists_level_statDist_towerW`, with the
same threshold and the same levels, for every Hamiltonian of the bath integrable over the
computation and every strongly measurable coupling of each qubit of norm at most `η`
(`QHam.HamSimulatesReg`).

Restrictions with respect to the book's statement: Clifford circuits; the bath starts in a pure
state; the Hamiltonian of the bath is bounded at each time. -/
theorem exists_level_statDist_towerW_reg (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {η : ℝ} (hη : 0 ≤ η) (hlt : 2 * η < 1 / cohW) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, HamSimulatesReg H (towerW C τ L) (timeW C τ L) (C.bornLaw 0) η ε := by
  have hq₀ : 0 ≤ 2 * η := by positivity
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohW_pos one_ne_zero hq₀
    (by rw [thresholdRate_cohW]; exact hlt) (Fintype.card C.L)
    (lt_min one_pos (by positivity : 0 < ε / 5))
  refine ⟨L₀ + 1, fun L hL => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hL)
  refine hamSimulatesReg_towerW_succ C τ hC hτ hfull hη hlt.le k ?_
  have he := hL₀ (k + 1) (by omega)
  have he0 := one_add_pow_sub_one_nonneg
    (NonMarkovianLevel.towerRate_nonneg (t := 1) cohW_pos hq₀ (k + 1)) (Fintype.card C.L)
  refine (mul_two_add_three_mul_le he0 (he.le.trans (min_le_left _ _))).trans ?_
  linarith [he.trans_le (min_le_right _ _)]

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 for Clifford circuits, with its
overhead, the schedule constructed and no regularity in time of the bath and of the coupling**
(Gottesman, Theorem 15.5, p. 309). As `QHam.exists_level_polylog_statDist_towerW`, with the
same level and the same size, for every integrable Hamiltonian of the bath and every strongly
measurable coupling of each qubit of norm at most `η`. The restrictions are those of
`QHam.exists_level_statDist_towerW_reg`. -/
theorem exists_level_polylog_statDist_towerW_reg (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {η : ℝ} (hη : 0 < η) (hlt : 2 * η < 1 / cohW) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, HamSimulatesReg H (towerW C τ L) (timeW C τ L) (C.bornLaw 0) η (5 * δ) ∧
      (Fintype.card (towerW C τ L).L : ℝ) ≤ 810000 ^ 2 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohW * δ)) /
          Real.log (1 / (cohW * (2 * η)))) ^ Real.logb 2 810000 * Fintype.card C.L := by
  set q : ℝ := 2 * η with hqdef
  have hq : 0 < q := by positivity
  set c : ℝ := cohW with hcdef
  set T := Fintype.card C.L with hT
  have hc : 0 < c := cohW_pos
  have hcq : c * q < 1 := by
    calc c * q < c * (1 / c) := by gcongr
      _ = 1 := by field_simp
  have hcq0 : 0 < c * q := mul_pos hc hq
  set x := max 1 (Real.log (Real.exp 1 * T / (c * δ)) / Real.log (1 / (c * q))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  set L := ⌈Real.logb 2 x⌉₊ with hL
  have h2L : x ≤ ((2 ^ (L + 1) : ℕ) : ℝ) := by
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hx0).symm
      _ ≤ (2 : ℝ) ^ ((L : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ ≤ (2 : ℝ) ^ (((L + 1 : ℕ)) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast Nat.le_succ L)
      _ = ((2 ^ (L + 1) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  refine ⟨L + 1, hamSimulatesReg_towerW_succ C τ hC hτ hfull hη.le hlt.le L ?_, ?_⟩
  · rw [CoherentTower.towerRate_eq_iterate cohW_pos le_rfl, iterate_sq_eq hc.ne']
    have hrate0 : 0 ≤ (c * q) ^ 2 ^ (L + 1) / c := by positivity
    have hbound : (1 + (c * q) ^ 2 ^ (L + 1) / c) ^ T - 1 ≤ δ := by
      rcases Nat.eq_zero_or_pos T with hT0 | hTpos
      · rw [hT0, pow_zero, sub_self]
        exact hδ.le
      have hT0 : (0 : ℝ) < T := by exact_mod_cast hTpos
      have he := Real.exp_pos 1
      have hδ' : 0 < c * δ / (Real.exp 1 * T) := by positivity
      have hlog : Real.log (c * δ / (Real.exp 1 * T)) / Real.log (c * q) ≤
          ((2 ^ (L + 1) : ℕ) : ℝ) := by
        refine le_trans (le_of_eq ?_) ((le_max_right _ _).trans h2L)
        have h1 : Real.log (c * δ / (Real.exp 1 * T)) = -Real.log (Real.exp 1 * T / (c * δ)) := by
          rw [← Real.log_inv, inv_div]
        have h2 : Real.log (c * q) = -Real.log (1 / (c * q)) := by
          rw [← Real.log_inv, one_div, inv_inv]
        rw [h1, h2, neg_div_neg_eq]
      have hpow := pow_le_of_log_div_log_le hcq0 hcq hδ' hlog
      have hp : (c * q) ^ 2 ^ (L + 1) / c ≤ δ / (Real.exp 1 * T) := by
        rw [div_le_iff₀ hc]
        calc (c * q) ^ 2 ^ (L + 1) ≤ c * δ / (Real.exp 1 * T) := hpow
          _ = δ / (Real.exp 1 * T) * c := by ring
      have hTp : (T : ℝ) * ((c * q) ^ 2 ^ (L + 1) / c) ≤ δ / Real.exp 1 := by
        calc (T : ℝ) * ((c * q) ^ 2 ^ (L + 1) / c) ≤ T * (δ / (Real.exp 1 * T)) :=
              mul_le_mul_of_nonneg_left hp hT0.le
          _ = δ / Real.exp 1 := by field_simp
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hTp1 : (T : ℝ) * ((c * q) ^ 2 ^ (L + 1) / c) ≤ 1 :=
        hTp.trans ((div_le_one he).mpr (hδ1.trans he1))
      refine (NonMarkovianOverhead.one_add_pow_sub_one_le hrate0 hTp1).trans ?_
      calc Real.exp 1 * (T * ((c * q) ^ 2 ^ (L + 1) / c)) ≤ Real.exp 1 * (δ / Real.exp 1) :=
            mul_le_mul_of_nonneg_left hTp he.le
        _ = δ := by field_simp
    have h0 := one_add_pow_sub_one_nonneg hrate0 T
    refine (mul_two_add_three_mul_le h0 (hbound.trans hδ1)).trans ?_
    linarith
  · have h1 : (Fintype.card (towerW C τ (L + 1)).L : ℝ) ≤ ((810000 ^ (L + 1) : ℕ) : ℝ) * T := by
      exact_mod_cast card_towerW_le C τ hτ hfull (L + 1)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 810000) hx1
    push_cast
    rw [pow_succ, mul_comm, _root_.sq, mul_assoc]
    gcongr

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2, for every Clifford circuit, with
the schedule constructed and no regularity in time of the bath and of the coupling** (Gottesman,
Theorem 15.5, p. 309). As `QHam.exists_level_statDist_clifford_hamiltonian`, for every
Hamiltonian of the bath integrable over the computation and every strongly measurable coupling
of each qubit of norm at most `η`.

Restrictions with respect to the book's statement: Clifford circuits; the bath starts in a pure
state; the Hamiltonian of the bath is bounded at each time. -/
theorem exists_level_statDist_clifford_hamiltonian_reg (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη : 0 ≤ η) (hlt : 2 * η < 1 / cohW) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, HamSimulatesReg H (towerH C L) (timeH C L) (C.bornLaw 0) η ε := by
  have h := exists_level_statDist_towerW_reg (H := H) (wfill C (seqTime C))
    (wtime C.prog (seqTime C)) (prepFirstH_wfill C _ (isSched_seqTime C) hC)
    (isSched_wprog (isSched_seqTime C)) (isFull_wprog _ _) hη hlt hε
  rw [bornLaw_wfill_zero C _ (isSched_seqTime C)] at h
  exact h

/-- **Theorem 15.5 for every Clifford circuit, with a mixed initial state of the bath and no
regularity in time**: `QHam.exists_level_statDist_clifford_hamiltonian_reg` with the outcome
distribution from every mixed state of the bath. -/
theorem exists_level_statDist_clifford_hamiltonian_mixed_reg (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη : 0 ≤ η) (hlt : 2 * η < 1 / cohW) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, HamSimulatesRegMixed H (towerH C L) (timeH C L) (C.bornLaw 0) η ε := by
  obtain ⟨L₀, h⟩ := exists_level_statDist_clifford_hamiltonian_reg (H := H) C hC hη hlt hε
  exact ⟨L₀, fun L hL => (h L hL).mixed⟩

/-- **Theorem 15.5 for Clifford circuits with its overhead, a mixed initial state of the bath
and no regularity in time**: `QHam.exists_level_polylog_statDist_towerW_reg` with the outcome
distribution from every mixed state of the bath. -/
theorem exists_level_polylog_statDist_towerW_mixed_reg (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {η : ℝ} (hη : 0 < η) (hlt : 2 * η < 1 / cohW) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, HamSimulatesRegMixed H (towerW C τ L) (timeW C τ L) (C.bornLaw 0) η (5 * δ) ∧
      (Fintype.card (towerW C τ L).L : ℝ) ≤ 810000 ^ 2 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohW * δ)) /
          Real.log (1 / (cohW * (2 * η)))) ^ Real.logb 2 810000 * Fintype.card C.L := by
  obtain ⟨L, h1, h2⟩ := exists_level_polylog_statDist_towerW_reg (H := H) C τ hC hτ hfull hη hlt
    hδ hδ1
  exact ⟨L, h1.mixed, h2⟩

end QHam
