/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CSSExtractionSchedule
import FTQCLean.FT.QuantumTannerSingleShotFamily

/-!
# Measuring extraction schedules for quantum Tanner codes

The checks of a quantum Tanner code with `|A| = |B| = Δ` have weight at most `Δ²`, and every
qubit is in at most `2 Δ²` checks of each type. Running first the `X`-type and then the `Z`-type
checks, each in depth `2 Δ²` by König's theorem, gives a schedule of depth `4 Δ²` for which the
noiseless circuit measures the checks (`QuantumTanner.exists_isMeasuringCSS`, from
`ExtractionSchedule.exists_isMeasuringCSS`). In particular, on every qubit, and on every ancilla,
the gates are at distinct time steps.

For a `SingleShotTannerFamily` (`Δ = s⁸`), the circuit-level memory
`SingleShotTannerFamily.singleShot_memory` therefore runs with schedules of depth `S = 4 s¹⁶` at
every size (`SingleShotTannerFamily.exists_isMeasuringCSS`). Its threshold is the explicit positive
constant `SingleShotTannerFamily.threshold (4 s¹⁶)`, which depends only on `s, D, ε, ρ, α`.

## Main results

* `QuantumTanner.hX_mul_hZ_transpose`, `QuantumTanner.exists_isMeasuringCSS`.
* `SingleShotTannerFamily.exists_isMeasuringCSS`, `SingleShotTannerFamily.scheduledThreshold_pos`.
-/

open Finset Matrix ExtractionSchedule

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {Δ : ℕ}

/-- The checks of a quantum Tanner code commute. -/
theorem hX_mul_hZ_transpose : hX CA CB * (hZ CA CB)ᵀ = 0 := by
  ext i j
  have hX' : hX CA CB i ∈ (code CA CB).C_X :=
    ofGenerator_hX (CA := CA) (CB := CB) ▸ Submodule.subset_span ⟨i, rfl⟩
  have hZ' : hZ CA CB j ∈ (code CA CB).C_Z :=
    ofGenerator_hZ (CA := CA) (CB := CB) ▸ Submodule.subset_span ⟨j, rfl⟩
  have h := LinearCode.mem_dual.1 ((code CA CB).orth hX') _ hZ'
  rw [dotProduct_comm] at h
  exact h

/-- **Quantum Tanner codes have measuring common-clock schedules of depth `4 Δ²`.** -/
theorem exists_isMeasuringCSS (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) :
    ∃ (τX : XRow CA CB → Sq A B → Fin (4 * (Δ * Δ)))
      (τZ : ZRow CA CB → Sq A B → Fin (4 * (Δ * Δ))),
      IsMeasuringCSS (hX CA CB) (hZ CA CB) τX τZ := by
  have hΔ2 : 0 < Δ * Δ := Nat.mul_pos hΔ hΔ
  exact ExtractionSchedule.exists_isMeasuringCSS (hX CA CB) (hZ CA CB) hX_mul_hZ_transpose
    (S := 2 * (Δ * Δ)) (by omega) (by omega)
    (fun j => (hammingNorm_row_hX_le hA hB j).trans (by omega))
    (fun j => (hammingNorm_row_hZ_le hA hB j).trans (by omega))
    (fun q => (hammingNorm_col_hX_le hA hB q).trans (by omega))
    fun q => (hammingNorm_col_hZ_le hA hB q).trans (by omega)

end QuantumTanner

namespace SingleShotTannerFamily

open QuantumTanner

variable (Fam : SingleShotTannerFamily)

/-- **Measuring schedules of depth `4 s¹⁶` at every size.** -/
theorem exists_isMeasuringCSS (m : ℕ) :
    ∃ (τX : XRow (Fam.CA m) (Fam.CB m) → Sq (Fam.A m) (Fam.B m) →
        Fin (4 * (Fam.s ^ 8 * Fam.s ^ 8)))
      (τZ : ZRow (Fam.CA m) (Fam.CB m) → Sq (Fam.A m) (Fam.B m) →
        Fin (4 * (Fam.s ^ 8 * Fam.s ^ 8))),
      IsMeasuringCSS (hX (Fam.CA m) (Fam.CB m)) (hZ (Fam.CA m) (Fam.CB m)) τX τZ :=
  QuantumTanner.exists_isMeasuringCSS (Fam.cardA m) (Fam.cardB m) (pow_pos Fam.s_pos 8)

/-- **The threshold for these schedules is an explicit positive constant**, independent of the
size. -/
theorem scheduledThreshold_pos : 0 < Fam.threshold (4 * (Fam.s ^ 8 * Fam.s ^ 8)) :=
  Fam.threshold_pos _

end SingleShotTannerFamily
