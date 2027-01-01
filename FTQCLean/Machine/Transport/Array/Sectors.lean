/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Ancillas
import FTQCLean.Stabilizer.Hilbert.Sectors

/-!
# Coherent extraction on every syndrome sector

A translation by a linear combination of X rows multiplies the amplitude by the corresponding
character. Nonzero amplitudes are supported on the indicated affine Z-check fibre. Therefore
the extracted syndrome is written coherently to the ancillas with no relative phase.
-/

open Finset Matrix ConstantOverheadCSS ExtractionSchedule PauliFrame PauliFrame.ECCircuit

namespace AtomArray.Transport

variable {Q X Z : Type} [Fintype Q] [DecidableEq Q]
  {HX : Matrix X Q F2} {HZ : Matrix Z Q F2}
  {m : X ⊕ Z → F2} {ψ : (Q → F2) → ℂ}

private theorem z_fibre
    (hψ : ψ ∈ Pauli.syndromeSpace (CSSCode.checkGenerators HX HZ) m)
    {d : Q → F2} (hd : ψ d ≠ 0) :
    HZ *ᵥ d = fun j ↦ m (.inr j) := by
  funext j
  have h := congrFun (hψ (.inr j)) d
  rw [CSSCode.checkGenerators_inr, Pauli.toMatrix_ofZ_mulVec_apply, Pi.smul_apply,
    smul_eq_mul] at h
  have eq : Function.Injective (fun a : F2 ↦ (-1 : ℂ) ^ a.val) := by
    intro a b
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      norm_num [show (1 : F2).val = 1 from rfl]
  exact eq (mul_right_cancel₀ hd h)

variable [Fintype X]

private theorem x_character
    (hψ : ψ ∈ Pauli.syndromeSpace (CSSCode.checkGenerators HX HZ) m)
    (a : X → F2) (d : Q → F2) :
    ψ (d + a ᵥ* HX) = sgn (a ⬝ᵥ fun i ↦ m (.inl i)) * ψ d := by
  classical
  have row (i : X) (v : Q → F2) : ψ (v + HX i) = sgn (m (.inl i)) * ψ v := by
    have h := congrFun (hψ (.inl i)) v
    rw [CSSCode.checkGenerators_inl, Pauli.toMatrix_ofX_mulVec_apply, Pi.smul_apply,
      smul_eq_mul, ← Pauli.phaseChar_toPhase] at h
    exact h
  rw [vecMul_eq_sum, dotProduct]
  generalize (univ : Finset X) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    rcases F2.eq_zero_or_eq_one (a i) with ha | ha
    · simpa [ha] using ih
    · rw [ha, one_smul, one_mul, add_comm (HX i), ← add_assoc, row, ih, sgn_add,
        mul_assoc]

variable [Fintype Z] [DecidableEq X] [DecidableEq Z] {S : ℕ}
  {τX : X → Q → Fin S} {τZ : Z → Q → Fin S}

/-- On any syndrome sector, the state after the physical CNOT layers is the final
syndrome string with the X ancillas in the Hadamard basis. -/
theorem sector_layers (h : IsMeasuringCSS HX HZ τX τZ)
    (hψ : ψ ∈ Pauli.syndromeSpace (CSSCode.checkGenerators HX HZ) m) :
    prepare ψ ∘ layersMap HX τX HZ τZ S =
      zeroOp (hadamards (xSites Q X Z)) *ᵥ (initAncilla .inl (Sum.elim 0 m) *ᵥ ψ) := by
  funext s
  obtain ⟨d, a, b, rfl⟩ := wires_cases s
  rw [Function.comp_apply, layersMap_all h, xSites_initial]
  change (hadRow 0 a * if b + HZ *ᵥ (d + a ᵥ* HX) = 0 then ψ (d + a ᵥ* HX) else 0) = _
  have hx := x_character hψ a d
  by_cases hd : ψ (d + a ᵥ* HX) = 0
  · have hd' : ψ d = 0 := by
      have := congrArg (fun c ↦ sgn (a ⬝ᵥ fun i ↦ m (.inl i)) * c) (hx.symm.trans hd)
      simpa only [← mul_assoc, sgn_mul_self, one_mul, mul_zero] using this
    simp [hd, hd']
  · have hadd (v w : Z → F2) : v + w = 0 ↔ v = w := by
      constructor
      · intro he
        rw [← add_zero v, ← ZModModule.add_self w, ← add_assoc, he, zero_add]
      · rintro rfl
        exact ZModModule.add_self _
    simp only [z_fibre hψ hd, hadd, hx]
    split <;> simp [hadRow, mul_assoc]

end AtomArray.Transport
