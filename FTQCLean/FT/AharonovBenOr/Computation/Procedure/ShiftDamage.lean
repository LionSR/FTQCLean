/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.Control
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.PadSupport
import FTQCLean.Quantum.Code.Equivalence

/-!
# Support in a product of control slices
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q} {c : Code Q S}

namespace Control

variable {D : Control G} {a o : Q}

theorem scalar_support {s : Finset S} {K : S → Mat Q Q}
    (h : ∀ i ∉ s, ∃ z : ℂ, K i = z • (1 : Mat Q Q)) :
    Matrix.IsSupportedOn (X := fun _ : S => Q) (bank K) s := by
  have he (i : S) : ∃ (z : ℂ) (R : Mat Q Q), (i ∉ s → R = 1) ∧ K i = z • R := by
    by_cases hi : i ∈ s
    · exact ⟨1, K i, fun hn => (hn hi).elim, (one_smul _ _).symm⟩
    obtain ⟨z, hz⟩ := h i hi
    exact ⟨z, 1, fun _ => rfl, hz⟩
  choose z R hr hz using he
  have e : bank K = (∏ i, z i) • bank R := by
    rw [funext hz]
    ext
    simp only [bank, Matrix.piKron_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]
  exact e.symm ▸ (product_support hr).smul (∏ i, z i)

theorem shift_damage {K : S → Mat Q Q} {M : Act Q S S} {s : Finset S} (U : Matrix.unitaryGroup Q ℂ)
    (hu : ∀ i ∉ s, ∃ z : ℂ, K i = z • U.val) (hm : LimitedSites M n) :
    ∃ T : Act Q S S, LimitedSites T (s.card + n) ∧
      bank K * M = T * bank (fun _ : S => U.val) := by
  let V := bank (fun _ : S => U.val)
  let W := bank (fun _ : S => U.valᴴ)
  have ul : U.valᴴ * U.val = 1 := U.property.1
  have ur : U.val * U.valᴴ = 1 := U.property.2
  have e : W * V = 1 := by
    unfold W V
    simp only [bank_mul, ul, bank_one]
  have h₁ : LimitedSites (bank K * W) s.card := by
    refine ⟨s, le_rfl, ?_⟩
    unfold W
    rw [bank_mul]
    refine scalar_support fun i hi => ?_
    obtain ⟨z, hz⟩ := hu i hi
    exact ⟨z, by rw [hz, Matrix.smul_mul, ur]⟩
  have h₂ : LimitedSites (V * M * W) n := by
    obtain ⟨t, ht, h⟩ := hm
    exact ⟨t, ht, h.piKron_mul_mul_piKron (fun _ => ur)⟩
  refine ⟨_, h₁.mul h₂, ?_⟩
  rw [Matrix.mul_assoc (bank K * W), Matrix.mul_assoc (V * M), e, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc (bank K), e, Matrix.mul_one]

end Control

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
