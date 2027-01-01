/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.PairedColumns
import FTQCLean.Stabilizer.CodeFamilies.EAQECC

/-!
# Whole sites carrying independent symplectic coordinates

A binary Pauli subspace of symplectic rank `2*t` realizes every Pauli
pattern on some set of `t` physical sites. Equivalently, no nonzero
element of its orthogonal is supported on those sites. The pairing
of the two labels at each physical site matters for weight bounds.
-/

open Matrix Finset

namespace Symp

variable {ι : Type*} [Fintype ι]

private theorem sum_swap (u v : Symp ι F2) :
    ∑ i, u (Sum.swap i) * v i = form u v := by
  rw [Fintype.sum_sum_type]
  simp [form_apply, dotProduct, CharTwo.sub_eq_add]

/-- Select `ebitNum V` complete physical sites on which the symplectic
orthogonal of `V` has no nonzero supported vector. -/
theorem exists_information_sites (V : Submodule F2 (Symp ι F2)) :
    ∃ A : Finset ι, #A = ebitNum V ∧ dual V ⊓ supported (A : Set ι) = ⊥ := by
  obtain ⟨D⟩ := exists_darbouxBasis V
  let t := ebitNum V
  let u : Fin t ⊕ Fin t → Symp ι F2 := Sum.elim D.hypX D.hypZ
  have hu (j) : u j ∈ V := by
    rcases j with i | i
    · exact D.hypX_mem i
    · exact D.hypZ_mem i
  let M := Matrix.of fun j i => u j (Sum.swap i)
  let N := Matrix.of fun i j => u j i
  have hm : M * N = Matrix.J (Fin t) F2 := by
    ext i j
    rw [Matrix.mul_apply]
    change ∑ a, u i (Sum.swap a) * u j a = _
    rw [sum_swap]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [u, Matrix.J, Matrix.one_apply, D.form_hypX_hypX, D.form_hypZ_hypZ,
        D.form_hypX_hypZ, D.form_hypZ_hypX]
  have hd : (M * N).det ≠ 0 := by
    rw [hm]
    intro h
    have he := congrArg Matrix.det (Matrix.J_squared (Fin t) F2)
    rw [det_mul, h, zero_mul, det_neg, det_one] at he
    simp at he
  obtain ⟨s, hs, hpair, hs'⟩ := Matrix.exists_invariant_columns Sum.swap Sum.swap_swap
    (A := M) (B := N) (fun i j => by simp [N, M]) hd
  have he : s.toLeft = s.toRight := by
    ext i
    rw [mem_toLeft, mem_toRight]
    exact ⟨hpair (.inl i), hpair (.inr i)⟩
  refine ⟨s.toLeft, ?_, eq_bot_iff.2 ?_⟩
  · rw [← card_toLeft_add_card_toRight, ← he, Fintype.card_sum, Fintype.card_fin] at hs
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by simpa only [two_mul] using hs)
  · intro v hv
    rw [Submodule.mem_bot]
    apply hs'
    · rintro (i | i) hi
      · exact (hv.2 i (mt mem_toLeft.1 hi)).1
      · exact (hv.2 i (fun h => hi (mem_toRight.1 (he ▸ h)))).2
    · funext j
      exact (sum_swap (u j) v).trans (hv.1 _ (hu j))

end Symp
