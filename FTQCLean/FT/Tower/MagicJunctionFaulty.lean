/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.MagicJunctionDelivers

open Matrix Finset CSSTower CSSInput PhaseTeleport CircuitMemory

namespace FTQCLean.Tower

section Partial

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The qubits of `A ⊕ B` outside `A` are those of `B`. -/
def outRestInl : OutRest (Function.Embedding.inl : A ↪ A ⊕ B) ≃ B where
  toFun q := match q with
    | ⟨Sum.inl a, h⟩ => (h a rfl).elim
    | ⟨Sum.inr b, _⟩ => b
  invFun b := ⟨Sum.inr b, fun _ h => Sum.inl_ne_inr h⟩
  left_inv q := by
    rcases q with ⟨a | b, h⟩
    · exact (h a rfl).elim
    · rfl
  right_inv _ := rfl

theorem outTrace_inl_apply (M : Matrix (A ⊕ B → F2) (A ⊕ B → F2) ℂ) (a b : A → F2) :
    outTrace (Function.Embedding.inl : A ↪ A ⊕ B) M a b =
      ∑ r : B → F2, M (Sum.elim a r) (Sum.elim b r) := by
  have hj : ∀ (x : A → F2) (c : OutRest (Function.Embedding.inl : A ↪ A ⊕ B) → F2),
      outJoin Function.Embedding.inl x c = Sum.elim x fun b => c (outRestInl.symm b) := by
    intro x c
    funext q
    rcases q with a | b
    · exact outJoin_out (out := Function.Embedding.inl) x c a
    · exact outJoin_rest x c (outRestInl.symm b)
  simp only [outTrace, hj]
  exact Fintype.sum_equiv (Equiv.arrowCongr outRestInl (Equiv.refl F2)) _ _ fun c => rfl

theorem placeAlong_inr_apply (K : Matrix (B → F2) (B → F2) ℂ) (a b : A → F2) (r r' : B → F2) :
    ManyBody.placeAlong (X := fun _ : A ⊕ B => F2) Function.Embedding.inr K (Sum.elim a r)
      (Sum.elim b r') = if a = b then K r r' else 0 := by
  rw [ManyBody.placeAlong_apply]
  refine if_congr ⟨fun h => funext fun x => h (Sum.inl x) fun _ h' => Sum.inr_ne_inl h',
    fun h v hv => ?_⟩ rfl rfl
  rcases v with x | y
  · exact congrFun h x
  · exact absurd rfl (hv y)

/-- **The partial trace after an operator on the traced qubits**: tracing out `B` from
`K ρ K†`, with `K` acting on `B` only, pairs `ρ` with the matrix `K† K`. -/
theorem outTrace_inl_placeAlong_inr_conj (K : Matrix (B → F2) (B → F2) ℂ)
    (ρ : Matrix (A ⊕ B → F2) (A ⊕ B → F2) ℂ) (a b : A → F2) :
    outTrace (Function.Embedding.inl : A ↪ A ⊕ B)
        (ManyBody.placeAlong (X := fun _ : A ⊕ B => F2) Function.Embedding.inr K * ρ *
          (ManyBody.placeAlong (X := fun _ : A ⊕ B => F2) Function.Embedding.inr K)ᴴ) a b =
      ∑ r' : B → F2, ∑ r'' : B → F2, (Kᴴ * K) r'' r' * ρ (Sum.elim a r') (Sum.elim b r'') := by
  rw [outTrace_inl_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, sum_sumArrow, placeAlong_inr_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, star_ite, star_zero,
    mul_ite, mul_zero, Finset.sum_ite_eq']
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r'' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => by ring

end Partial

end FTQCLean.Tower
