/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Barriers.ClusterConfinement
import FTQCLean.Stabilizer.CSS
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# From separate binary syndrome lifts to Pauli confinement

Each classical syndrome need only have a short preimage. There is
no need for the lifts to respect a logical sector or to be linear.
The two binary inequalities give the *same* slope for mixed Paulis,
since the syndrome weights add and the qubit supports may overlap.
-/

open Matrix StabCode Symp Finset

namespace CSSCode

variable {ι ρ τ : Type*} [Fintype ι] [Fintype ρ] [Fintype τ]
    {HX : Matrix ρ ι F2} {HZ : Matrix τ ι F2} {r : ℕ} {α : ℝ}

/-- The column weights count all checks incident to the site. -/
theorem degree_checkGenerators [DecidableEq ι] (HX : Matrix ρ ι F2) (HZ : Matrix τ ι F2) (i : ι) :
    #{j | i ∈ (checkGenerators HX HZ j).support} =
      hammingNorm (HX.col i) + hammingNorm (HZ.col i) := by
  rw [← F2.hammingNorm_sumElim]
  change _ = #{j | Sum.elim (HX.col i) (HZ.col i) j ≠ 0}
  apply congrArg Finset.card
  ext j
  rw [mem_filter, mem_filter]
  cases j <;> simp [GenPauli.mem_support, Matrix.row, Matrix.col]

/-- Existence of separate light lifts suffices even for arbitrarily
many small components and simultaneous bit and phase errors. -/
theorem confine_of_syndrome_lifts (hα : 0 ≤ α)
    (hX : ∀ z : ι → F2, hammingNorm z ≤ r →
      ∃ y, HX *ᵥ y = HX *ᵥ z ∧ α * hammingNorm y ≤ hammingNorm (HX *ᵥ z))
    (hZ : ∀ x : ι → F2, hammingNorm x ≤ r →
      ∃ y, HZ *ᵥ y = HZ *ᵥ x ∧ α * hammingNorm y ≤ hammingNorm (HZ *ᵥ x)) :
    ConfinesComponents (checkGenerators HX HZ) r 0 α := by
  apply confine_of_connected
  intro v hv _ hw
  obtain ⟨z', hz, hz'⟩ := hX (z v) ((hammingNorm_z_le_weight v).trans hw)
  obtain ⟨x', hx, hx'⟩ := hZ (x v) ((hammingNorm_x_le_weight v).trans hw)
  have he (q : Symp ι F2) : sympSyndromeHom (checkGenerators HX HZ) q =
      Sum.elim (HX *ᵥ z q) (HZ *ᵥ x q) := syndrome_checkGenerators HX HZ (GenPauli.ofSymp q)
  have hle : weight v ≤ hammingNorm z' + hammingNorm x' := by
    refine (hv (Symp.mk 0 z' + Symp.mk x' 0) ?_).trans ((weight_add_le _ _).trans_eq ?_)
    · simp [he, hx, hz]
    · rw [weight_mk_zero_left, weight_mk_zero_right]
  rw [he, F2.hammingNorm_sumElim, Nat.cast_add]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hle) hα).trans ?_
  rw [Nat.cast_add, mul_add]
  exact add_le_add hz' hx'

end CSSCode
