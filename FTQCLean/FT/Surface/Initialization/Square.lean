/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Fold
import FTQCLean.FT.Surface.Initialization.Ledger

/-!
# Matching the square-patch resources of the compiler

The growth and register APIs use different normalizations of the
encoded cosets. Both plus and zero preparations have unit mass,
so the discrepancy can only be a global phase.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Register.Factory
open Bell (pa Mask)
open SurfaceUniversal SurfaceGrowth PatchRegister

variable {m : ℕ}

noncomputable def square (m : ℕ) := rectangle m m le_rfl (Nat.le_succ _)

abbrev Square (m : ℕ) := Block (SurfaceQubit m)

theorem plus_phase (m : ℕ) : Scanned.Phase ((square m).goal true) (Target.ket m .plus) := by
  classical
  refine unit_phase ((square m).unit true) (Target.norm m .plus) ?_
  let c := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (nX m)⁻¹
  have ne : c ≠ 0 := mul_ne_zero (by positivity) (inv_ne_zero (SurfaceUniversal.nX_ne_zero m))
  change ∃ z : ℂ, Relay.Strip.plus (rect m m) = z • Target.ket m .plus
  refine ⟨Relay.Strip.factor (Relay.Strip.positive (rect m m)) / c, ?_⟩
  funext v
  rw [Relay.Strip.plus, Relay.Strip.unitKet, Pi.smul_apply, Pi.smul_apply, Bell.plus_apply,
    Relay.Strip.positive_entry, SurfaceGrowth.rect_HZ]
  by_cases h : v ∈ (surfaceCode m).C_Z.dual
  · rw [ite_eq_left ((mem_surfaceCode_C_Z_dual_iff v).mp h), ite_eq_left h, smul_eq_mul,
      smul_eq_mul,
      mul_one, div_mul_cancel₀ _ ne]
  rw [ite_eq_right (mt (mem_surfaceCode_C_Z_dual_iff v).mpr h), ite_eq_right h, smul_zero,
    smul_zero]

theorem zero_phase (m : ℕ) : Scanned.Phase ((square m).goal false) (Target.ket m .zero) := by
  have e := Protocol.enc_eq m (Pi.single 0 1)
  have a : SurfaceDelivery.enc m (Pi.single 0 1) = (rect m m).ket0 := by
    simp [SurfaceDelivery.enc, CodeGrowth.Code.magic]
  have b : decodedKet m (Pi.single 0 1) = Target.ket m .zero := by
    rw [decodedKet, Finset.sum_eq_single 0]
    · simp [Target.ket]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    simp
  rw [a, b] at e
  refine unit_phase ((square m).unit false) (Target.norm m .zero)
    ⟨Relay.Strip.factor (rect m m).ket0 * Protocol.scale m, ?_⟩
  change Relay.Strip.factor (rect m m).ket0 • (rect m m).ket0 = _
  rw [e, smul_smul]

theorem phase_add {P : Type} [Fintype P] [DecidableEq P] (a b : Mask P) :
    Scanned.Phase (pa a * pa b) (pa (a + b)) := by
  refine reverse ⟨F2.sign ℂ (a.2 ⬝ᵥ b.1), ?_, CodeGrowth.W_mul_W ..⟩
  rw [show F2.sign ℂ (a.2 ⬝ᵥ b.1) =
    Pauli.phaseChar (F2.toPhase (a.2 ⬝ᵥ b.1)) from (Pauli.phaseChar_toPhase _).symm,
      Pauli.normSq_phaseChar]

theorem displace {P : Type} [Fintype P] [DecidableEq P] (a : Mask P)
    {x y : (P → F2) → ℂ} (h : Scanned.Phase x y) :
    Scanned.Phase (pa a *ᵥ x) (pa a *ᵥ y) := (Scanned.Phase.refl (pa a)).apply h

theorem phase_pair {P : Type} [Fintype P] [DecidableEq P] (a b : Mask P)
    (x : (P → F2) → ℂ) : Scanned.Phase (pa a *ᵥ (pa b *ᵥ x)) (pa (a + b) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec]
  exact (phase_add a b).apply (Scanned.Phase.refl _)

end LatticeSurgery.Seam.Parallel.Initialization
