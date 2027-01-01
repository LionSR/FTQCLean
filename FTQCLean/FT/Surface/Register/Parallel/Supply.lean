/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Parallel.Reset
import FTQCLean.FT.Surface.Factory.Distillation.Delivery

/-!
# Normalized register supplies from grown and distilled states

The factory encoder uses a projected zero vector and the rotation convention
for T. We identify its output with the logical block's ket up to a scalar.
The reset instrument takes normalized states. A zero output on a good
positive-probability seed must therefore be excluded separately. No
distribution on the factory's private records is inferred from proportionality.
-/

open Matrix Finset SurfaceComputation SurfaceUniversal SurfaceGrowth SurfaceDelivery
  GateTeleportation LatticeSurgery

namespace LatticeSurgery.Seam.Parallel

variable {m : ℕ}

theorem encoded_ext {χ φ : PatchWord m → ℂ} (hχ : χ ∈ (surfaceCode m).toStabCode.codeSpace)
    (hφ : φ ∈ (surfaceCode m).toStabCode.codeSpace)
    (h : ∀ a : F2, χ (a • surfaceXLog m) = φ (a • surfaceXLog m)) : χ = φ := by
  funext z
  by_cases hz : z ∈ (surfaceCode m).C_Z.dual
  · rw [Readout.representative hχ hz, Readout.representative hφ hz, h]
  · rw [CSSCode.apply_eq_zero_of_mem_codeSpace _ hχ hz, CSSCode.apply_eq_zero_of_mem_codeSpace _ hφ
      hz]

private theorem xL_eq (m : ℕ) : xL m m = surfaceXLog m := by
  funext x
  cases x with
  | inl p => simp [xL, surfaceXLog]
  | inr p => rfl

private theorem relative_phase :
    magicStateT 1 = magicStateT 0 * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
  rw [magicStateT_apply, magicStateT_apply, mul_right_comm (Complex.exp _),
    ← Complex.exp_add]
  congr 2
  norm_num [ZMod.val_one]
  ring

/-- Match the delivery theorem's patch state to the T ket used by teleportation. -/
theorem delivered_ketT (m : ℕ) :
    ∃ a : ℂ, magicPatch m = a • (surfaceLogicalBlock m).ketT := by
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hr : r ≠ 0 := by unfold r; positivity
  refine ⟨magicStateT 0 * (rect m m).ket0 0 * nX m / r,
    encoded_ext magicPatch_mem
      (Submodule.smul_mem _ _ (surfaceLogicalBlock m).ketT_mem_codeSpace) ?_⟩
  intro a
  have h : SurfaceDelivery.enc m magicStateT (a • surfaceXLog m) =
      magicStateT a * (rect m m).ket0 0 := by
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · rw [zero_smul, enc_apply_zero]
    · rw [one_smul, ← xL_eq, enc_apply_xL]
  rw [magicPatch, h, LogicalBlock.ketT, LogicalBlock.ketPhase]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply_smul]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp only [↓reduceIte, one_ne_zero, mul_zero, add_zero]
    change _ = _ / r * (r * _)
    field_simp [SurfaceUniversal.nX_ne_zero m]
  · simp only [↓reduceIte, zero_ne_one, zero_add, relative_phase]
    change _ = _ / r * (r * _)
    field_simp [SurfaceUniversal.nX_ne_zero m]

/-- Targets for destructive measurement followed by a reset. The
zero, plus and Y states are perfect stabilizer preparations. -/
inductive Target
  | zero | plus | y | t

namespace Target

noncomputable def ket (m : ℕ) : Target → PatchWord m → ℂ
  | .zero => (surfaceLogicalBlock m).ket 0
  | .plus => (surfaceLogicalBlock m).ketPlus
  | .y => (surfaceLogicalBlock m).ketY
  | .t => (surfaceLogicalBlock m).ketT

theorem mem (m : ℕ) (a : Target) : ket m a ∈ (surfaceCode m).toStabCode.codeSpace := by
  let B := surfaceLogicalBlock m
  cases a
  · exact B.ket_mem_codeSpace _
  · exact B.ketPlus_mem_codeSpace
  · exact B.ketY_mem_codeSpace
  · exact B.ketT_mem_codeSpace

theorem norm (m : ℕ) (a : Target) : mass (ket m a) = 1 := by
  apply Complex.ofReal_injective
  rw [mass_complex, Complex.ofReal_one]
  let B := surfaceLogicalBlock m
  cases a
  · exact (B.star_ket_dotProduct 0 0).trans (ite_eq_left rfl)
  · exact (B.star_ketX_dotProduct 0 0).trans (ite_eq_left rfl)
  · exact B.star_ketY_dotProduct
  · exact B.star_ketT_dotProduct

end Target

open scoped Classical in
/-- Complete the instrument on failed or rejected preparations too.
A zero branch is filled with a fixed normalized state. -/
noncomputable def normalized (v : PatchWord m → ℂ) : PatchWord m → ℂ :=
  if v = 0 then Target.ket m .zero else ((Real.sqrt (mass v) : ℂ)⁻¹) • v

theorem normalized_mass (v : PatchWord m → ℂ) : mass (normalized v) = 1 := by
  unfold normalized
  split_ifs with h
  · exact Target.norm _ _
  · have h0 := mt (mass_eq_zero_iff v).mp h
    rw [mass_smul, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (mass_nonneg v),
      inv_mul_cancel₀ h0]

namespace Target

noncomputable def supply (v : PatchWord m → ℂ) : Target → PatchWord m → ℂ
  | .t => normalized v
  | a => ket m a

theorem supply_mass (v : PatchWord m → ℂ) (a : Target) : mass (supply v a) = 1 := by
  cases a
  · exact norm _ _
  · exact norm _ _
  · exact norm _ _
  · exact normalized_mass v

variable {Ω Loc : Type*} [DecidableEq Loc] {path : Ω → Finset Loc} {p N₀ δ : ℝ} {r : ℕ}

/-- The growth and distillation theorem supplies the conditional logical ket.
Nonzero output on a realized good seed is a separate premise. -/
theorem supply_good (F : QFactory Ω Loc path p N₀ δ m r) {ω : Ω}
    (good : F.label ω = .good) (live : F.state ω ≠ 0) (a : Target) :
    ∃ c : ℂ, supply (F.state ω) a = c • ket m a := by
  cases a
  · exact ⟨1, (one_smul ℂ _).symm⟩
  · exact ⟨1, (one_smul ℂ _).symm⟩
  · exact ⟨1, (one_smul ℂ _).symm⟩
  · obtain ⟨b, hb⟩ := F.isQSlot.good_imp ω good
    obtain ⟨c, hc⟩ := delivered_ketT m
    refine ⟨((Real.sqrt (mass (F.state ω)) : ℂ)⁻¹) * (b * c), ?_⟩
    rw [supply, normalized, ite_eq_right live, mul_smul, mul_smul, ket, ← hc, ← hb]

end Target

end LatticeSurgery.Seam.Parallel
