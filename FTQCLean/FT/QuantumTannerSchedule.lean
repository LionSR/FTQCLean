/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CSSExtractionSchedule
import FTQCLean.FT.QuantumTannerSingleShotFamily

/-!
# Proper extraction schedules for quantum Tanner codes

The checks of a quantum Tanner code with `|A| = |B| = Δ` have weight at most `Δ²`, and every
qubit is in at most `2 Δ²` checks of each type. By König's theorem
(`ExtractionSchedule.exists_isProper_css`), both types of checks have a proper schedule on a
common clock of depth `4 Δ²` (`QuantumTanner.exists_isProperCSS`): on every qubit, and on every
ancilla, the gates are at distinct time steps.

For a `SingleShotTannerFamily` (`Δ = s⁸`), the circuit-level memory
`SingleShotTannerFamily.singleShot_memory` therefore runs with schedules of depth `S = 4 s¹⁶` at
every size (`SingleShotTannerFamily.exists_isProperCSS`). Its threshold is the explicit positive
constant `SingleShotTannerFamily.threshold (4 s¹⁶)`, which depends only on `s, D, ε, ρ, α`.

## Main results

* `QuantumTanner.exists_isProperCSS`.
* `SingleShotTannerFamily.exists_isProperCSS`, `SingleShotTannerFamily.scheduledThreshold_pos`.
-/

open Finset ExtractionSchedule

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {Δ : ℕ}

/-- **Quantum Tanner codes have proper common-clock schedules of depth `4 Δ²`.** -/
theorem exists_isProperCSS (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) :
    ∃ (τX : XRow CA CB → Sq A B → Fin (4 * (Δ * Δ)))
      (τZ : ZRow CA CB → Sq A B → Fin (4 * (Δ * Δ))),
      IsProperCSS (hX CA CB) (hZ CA CB) τX τZ := by
  have hΔ2 : 0 < Δ * Δ := Nat.mul_pos hΔ hΔ
  refine exists_isProper_css (hX CA CB) (hZ CA CB) (by omega)
    (fun j => (hammingNorm_row_hX_le hA hB j).trans (by omega))
    (fun j => (hammingNorm_row_hZ_le hA hB j).trans (by omega))
    (fun q => ?_)
  have h1 := hammingNorm_col_hX_le (CA := CA) (CB := CB) hA hB q
  have h2 := hammingNorm_col_hZ_le (CA := CA) (CB := CB) hA hB q
  omega

end QuantumTanner

namespace SingleShotTannerFamily

open QuantumTanner

variable (Fam : SingleShotTannerFamily)

/-- **Proper schedules of depth `4 s¹⁶` at every size.** -/
theorem exists_isProperCSS (m : ℕ) :
    ∃ (τX : XRow (Fam.CA m) (Fam.CB m) → Sq (Fam.A m) (Fam.B m) →
        Fin (4 * (Fam.s ^ 8 * Fam.s ^ 8)))
      (τZ : ZRow (Fam.CA m) (Fam.CB m) → Sq (Fam.A m) (Fam.B m) →
        Fin (4 * (Fam.s ^ 8 * Fam.s ^ 8))),
      IsProperCSS (hX (Fam.CA m) (Fam.CB m)) (hZ (Fam.CA m) (Fam.CB m)) τX τZ :=
  QuantumTanner.exists_isProperCSS (Fam.cardA m) (Fam.cardB m) (pow_pos Fam.s_pos 8)

/-- **The threshold for proper schedules is an explicit positive constant**, independent of the
size. -/
theorem scheduledThreshold_pos : 0 < Fam.threshold (4 * (Fam.s ^ 8 * Fam.s ^ 8)) :=
  Fam.threshold_pos _

end SingleShotTannerFamily
