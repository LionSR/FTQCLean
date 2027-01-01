/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.Clifford.Pruned
import FTQCLean.FT.Tower.Coherent.Clifford.DD
import FTQCLean.FT.Tower.Coherent.Clifford.AKP

/-!
# Pruned exact-coefficient thresholds for dynamical decoupling and AKP power-law noise

`FTQCLean.FT.Tower.Coherent.Clifford.Pruned` raises the coherent non-Markovian threshold of the
7-qubit Steane Clifford tower `STower.towerS` from `1 / 10484640` to `1 / 236200` (`44.4×`) using
exact Möbius coefficients with pruned malignant pairs (`B = 231681`, `cohPruned < 236200`).

Because both `QCohDD.QDDNoise` (Viola–Knill Eulerian dynamical decoupling on wait locations,
`FTQCLean.FT.Tower.Coherent.Clifford.DD`) and `QCohAKP.QAKPNoise` (Aharonov–Kitaev–Preskill
long-range `d ^ (-α)` pair couplings in `dim < α` dimensions,
`FTQCLean.FT.Tower.Coherent.Clifford.AKP`) reduce to locally bounded fault-path covers whose
supported fault paths satisfy `bornLaw_eq_of_cbadP_eq_empty`, wiring `QCoh.Pruned` into both gives:

1. **Dynamical decoupling (`QCohDD`)**:
   * `QCohDD.exists_level_wrongProbQ_dd_pruned`: gate amplitude `max q (ddRes S) ≤ 1 / 236200`
     (`44.4×` above `1 / 10484640`).
   * `QCohDD.exists_level_wrongProbQ_dd_of_strength_pruned`: bare decoupling strength
     `S = 4 (2 |τ| h_max + |w| f_max) ≤ 1 / 688` (`6.65×` larger than `1 / 4580`).
2. **AKP long-range power-law noise (`QCohAKP`)**:
   * `QCohAKP.QAKPNoise.wrongProbQ_tower_le_pruned`, `QCohAKP.exists_level_wrongProbQ_akp_pruned`:
     per-location rate `√(2 N δ e^{δ η} Λ) ≤ 1 / 236200` (`44.4×` above `1 / 10484640`).
   * `QCohAKP.exists_level_wrongProbQ_akp_strength_pruned`: noise strength
     `N δ e^{δ η} λ₀ ≤ akpThreshold 236200 1 cD α dim`, **`> 1970×` higher** than
     `akpThreshold cohS 1 cD α dim` (`QCohAKP.akpThreshold_pruned_gt_mul_cohS`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 15.8, 16.3, and 18.5; D. Aharonov, A. Kitaev, J. Preskill, arXiv:quant-ph/0510231;
L. Viola and E. Knill, Phys. Rev. Lett. 90, 037901 (2003).
-/

open Finset

/-! ### General cover bound for `QCoh.Pruned` (`≤ 1 / 236200`) -/

namespace QCoh.Pruned

open CSSTower HTower STower CoherentTower

section Cover

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- **Wrong-outcome bound for any locally bounded fault-path cover below `1 / 236200`**: extends
`QCoh.wrongProbQ_le_of_cover` from `cohS = 10484640` to `cohPruned < 236200` (`44.4×`). -/
theorem wrongProbQ_le_of_cover_pruned (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hle : q₀ ≤ 1 / 236200)
    (W : Finset (towerS C L).L → CoherentTower.Op (Cfg (towerS C L).L (towerS C L).Q) H)
    (U : CoherentTower.Op (Cfg (towerS C L).L (towerS C L).Q) H) (hsum : ∑ Φ, W Φ = U)
    (hW : IsLocallyBounded W fun _ => q₀) (h₀ : H)
    (hsupp : ∀ Φ p, W Φ (initVec _ _ h₀) p ≠ 0 → ∃ F : (towerS C L).L → Fault,
      (∀ l, l ∉ Φ → F l = 0) ∧
        0 < (towerS C L).bornLaw F ((towerS C L).readout (regRec (towerS C L).prog p.1))) :
    wrongProbQ C (towerS C L) (U (initVec _ _ h₀)) ≤
      (((1 + NonMarkovianLevel.towerRate cohPruned 1 q₀ L) ^ Fintype.card C.L - 1) * ‖h₀‖) ^ 2 := by
  set ψ₀ := initVec (towerS C L).L (towerS C L).Q h₀
  set good := ∑ Φ with cbadP C L Φ = ∅, W Φ with hgooddef
  set bad := ∑ Φ with ¬ cbadP C L Φ = ∅, W Φ with hbaddef
  have hev : U = good + bad := by
    rw [← hsum]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hzero : ∀ p : Cfg (towerS C L).L (towerS C L).Q,
      C.bornLaw 0 ((towerS C L).readout (regRec (towerS C L).prog p.1)) = 0 →
      good ψ₀ p = 0 := by
    intro p hp
    rw [hgooddef, FunLike.coe_sum, Finset.sum_apply, QCoh.sum_apply']
    refine sum_eq_zero fun Φ hΦ => ?_
    by_contra hne
    obtain ⟨F, hF, hpos⟩ := hsupp Φ p hne
    rw [bornLaw_eq_of_cbadP_eq_empty C hC L Φ F hF (mem_filter.mp hΦ).2, hp] at hpos
    exact lt_irrefl _ hpos
  have hbad : ‖bad‖ ≤ (1 + NonMarkovianLevel.towerRate cohPruned 1 q₀ L) ^ Fintype.card C.L - 1 :=
    norm_sum_cbadP_ne_le C hq₀ hle L W hW
  have hbadv : ‖bad ψ₀‖ ≤
      ((1 + NonMarkovianLevel.towerRate cohPruned 1 q₀ L) ^ Fintype.card C.L - 1) * ‖h₀‖ :=
    (bad.le_opNorm ψ₀).trans (by rw [norm_initVec]; gcongr)
  rw [hev]
  have h1 : wrongProbQ C (towerS C L) ((good + bad) ψ₀) =
      ∑ p with C.bornLaw 0 ((towerS C L).readout (regRec (towerS C L).prog p.1)) = 0,
        ‖bad ψ₀ p‖ ^ 2 := by
    refine sum_congr rfl fun p hp => ?_
    rw [_root_.add_apply, PiLp.add_apply, hzero p (mem_filter.mp hp).2, zero_add]
  rw [h1]
  calc ∑ p with C.bornLaw 0 ((towerS C L).readout (regRec (towerS C L).prog p.1)) = 0,
        ‖bad ψ₀ p‖ ^ 2 ≤ ∑ p, ‖bad ψ₀ p‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ‖bad ψ₀‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ (bad ψ₀)).symm
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hbadv 2

end Cover

end QCoh.Pruned

/-! ### 1. Dynamical decoupling on the quantum Clifford tower (`q ≤ 1 / 236200`, `S ≤ 1 / 688`) -/

namespace QCohDD

open CSSTower HTower STower QCoh CoherentTower DecoupledWaits

section Pruned

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- **Dynamical decoupling inside the pruned coherent Clifford threshold** (Gottesman §§18.5,
15.8): `max q (ddRes S) ≤ 1 / 236200` (`44.4×` above `exists_level_wrongProbQ_dd`). -/
theorem exists_level_wrongProbQ_dd_pruned (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {q τ w hmax fmax : ℝ} (hq : 0 ≤ q)
    (hle : max q (ddRes (ddStrength τ w hmax fmax)) ≤ 1 / 236200) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (Nz : QDDNoise (towerS C L) H q τ w hmax fmax) (h₀ : H),
      wrongProbQ C (towerS C L) (Nz.toQNoise.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  obtain ⟨L₀, hL₀⟩ := QCoh.Pruned.exists_level_wrongProbQ_pruned (H := H) C hC
    (le_max_of_le_left hq) hle hε
  exact ⟨L₀, fun L hL Nz h₀ => hL₀ L hL Nz.toQNoise h₀⟩

/-- **Bare decoupling strength bound `S ≤ 1 / 688`** (`6.65×` larger than `1 / 4580` in
`exists_level_wrongProbQ_dd_of_strength`, with `q ≤ 1 / 236200`). -/
theorem exists_level_wrongProbQ_dd_of_strength_pruned (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {q τ w hmax fmax : ℝ} (hq : 0 ≤ q)
    (hqle : q ≤ 1 / 236200) (hh : 0 ≤ hmax) (hf : 0 ≤ fmax)
    (hS : ddStrength τ w hmax fmax ≤ 1 / 688) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (Nz : QDDNoise (towerS C L) H q τ w hmax fmax) (h₀ : H),
      wrongProbQ C (towerS C L) (Nz.toQNoise.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  refine exists_level_wrongProbQ_dd_pruned C hC hq (max_le hqle ?_) hε
  have h0 := ddStrength_nonneg τ w hh hf
  have h1 : |ddStrength τ w hmax fmax| ≤ 1 := by rw [abs_of_nonneg h0]; linarith
  calc ddRes (ddStrength τ w hmax fmax) ≤ 2 * ddStrength τ w hmax fmax ^ 2 := ddRes_le_sq h1
    _ ≤ 2 * (1 / 688) ^ 2 := by gcongr
    _ ≤ 1 / 236200 := by norm_num

end Pruned

end QCohDD

/-! ### 2. AKP long-range power-law noise (`q₀ ≤ 1 / 236200`, `> 1970×` noise strength) -/

namespace QCohAKP

open CSSTower HTower STower QCoh CoherentTower PowerLawThreshold

section Pruned

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- **AKP long-range power-law bound on the quantum Clifford tower below `1 / 236200`**
(`44.4×` higher per-location amplitude than `QAKPNoise.wrongProbQ_tower_le`). -/
theorem QAKPNoise.wrongProbQ_tower_le_pruned (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {N : ℕ} {δ η lam₀ cD α dim : ℝ}
    (Nz : QAKPNoise (towerS C L) H N δ η lam₀ cD α dim) (hδ : 0 ≤ δ) (hD : dim < α)
    (hcD : 0 ≤ cD) (hlam₀ : 0 ≤ lam₀)
    (hle : √(akpRate N δ η (powerLawSum lam₀ cD α dim)) ≤ 1 / 236200) (h₀ : H) :
    wrongProbQ C (towerS C L) (Nz.evolution (initVec _ _ h₀)) ≤
      (((1 + NonMarkovianLevel.towerRate QCoh.Pruned.cohPruned 1
        (√(akpRate N δ η (powerLawSum lam₀ cD α dim))) L) ^ Fintype.card C.L - 1) * ‖h₀‖) ^ 2 := by
  have h0 := akpRate_nonneg N hδ (powerLawSum_nonneg (α := α) (D := dim) hlam₀ hcD) (η := η)
  have h1 : akpRate N δ η (powerLawSum lam₀ cD α dim) ≤ 1 :=
    calc akpRate N δ η (powerLawSum lam₀ cD α dim)
        = √(akpRate N δ η (powerLawSum lam₀ cD α dim)) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ (1 / 236200) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      _ ≤ 1 := by norm_num
  exact QCoh.Pruned.wrongProbQ_le_of_cover_pruned C hC L (Real.sqrt_nonneg _) hle Nz.W
    Nz.evolution Nz.sum_W (Nz.isLocallyBounded_W hδ hD hcD hlam₀ h1) h₀
    fun Φ p hp => Nz.bornLaw_pos_of_W Φ h₀ p hp

/-- **AKP threshold on the quantum Clifford tower at `q₀ ≤ 1 / 236200`**. -/
theorem exists_level_wrongProbQ_akp_pruned (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {N : ℕ} {δ η lam₀ cD α dim : ℝ} (hδ : 0 ≤ δ)
    (hD : dim < α) (hcD : 0 ≤ cD) (hlam₀ : 0 ≤ lam₀)
    (hle : √(akpRate N δ η (powerLawSum lam₀ cD α dim)) ≤ 1 / 236200) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (Nz : QAKPNoise (towerS C L) H N δ η lam₀ cD α dim) (h₀ : H),
      wrongProbQ C (towerS C L) (Nz.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  set q₀ := √(akpRate N δ η (powerLawSum lam₀ cD α dim))
  have hq₀ : 0 ≤ q₀ := Real.sqrt_nonneg _
  have hlt' : q₀ < thresholdRate QCoh.Pruned.cohPruned 1 :=
    hle.trans_lt QCoh.Pruned.lt_thresholdRate_cohPruned
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt QCoh.Pruned.cohPruned_pos one_ne_zero
    hq₀ hlt' (Fintype.card C.L) hε
  refine ⟨L₀, fun L hL Nz h₀ => ?_⟩
  refine (Nz.wrongProbQ_tower_le_pruned C hC L hδ hD hcD hlam₀ hle h₀).trans ?_
  have h0 : 0 ≤ (1 + NonMarkovianLevel.towerRate QCoh.Pruned.cohPruned 1 q₀ L) ^
      Fintype.card C.L - 1 := sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right
    (NonMarkovianLevel.towerRate_nonneg (t := 1) QCoh.Pruned.cohPruned_pos hq₀ L)))
  rw [← mul_pow]
  gcongr
  exact (hL₀ L hL).le

/-- The pruned AKP noise-strength threshold `akpThreshold 236200 1 cD α dim` exceeds the original
`akpThreshold cohS 1 cD α dim` by **`> 1970×`**. -/
theorem akpThreshold_pruned_gt_mul_cohS {cD α dim : ℝ} (hcD : 0 ≤ cD) :
    1970 * akpThreshold cohS 1 cD α dim < akpThreshold 236200 1 cD α dim := by
  unfold akpThreshold
  have hsum : 0 ≤ ∑' r : ℕ, (r : ℝ) ^ (dim - 1 - α) :=
    tsum_nonneg fun r => Real.rpow_nonneg (Nat.cast_nonneg r) _
  have hden : 0 < 2 * (1 + cD * ∑' r : ℕ, (r : ℝ) ^ (dim - 1 - α)) := by positivity
  rw [mul_div_assoc', div_lt_div_iff_of_pos_right hden, thresholdRate_cohS,
    show thresholdRate (236200 : ℝ) 1 = 1 / 236200 by
      rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, one_div]]
  norm_num

/-- **AKP noise-strength threshold on the quantum Clifford tower**: `N δ e^{δ η} λ₀ ≤
akpThreshold 236200 1 cD α dim` (`> 1970×` higher than `exists_level_wrongProbQ_akp_strength`). -/
theorem exists_level_wrongProbQ_akp_strength_pruned (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {N : ℕ} {δ η lam₀ cD α dim : ℝ} (hδ : 0 ≤ δ)
    (hD : dim < α) (hcD : 0 ≤ cD) (hlam₀ : 0 ≤ lam₀)
    (hlt : N * (δ * Real.exp (δ * η)) * lam₀ < akpThreshold 236200 1 cD α dim) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (Nz : QAKPNoise (towerS C L) H N δ η lam₀ cD α dim) (h₀ : H),
      wrongProbQ C (towerS C L) (Nz.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  have hq := sqrt_akpRate_lt (c := (236200 : ℝ)) (t := 1) (by norm_num) hcD hlt
  rw [show thresholdRate (236200 : ℝ) 1 = 1 / 236200 by
    rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, one_div]] at hq
  exact exists_level_wrongProbQ_akp_pruned C hC hδ hD hcD hlam₀ hq.le hε

end Pruned

end QCohAKP
