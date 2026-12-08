/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.LogicalCheck.Frame
import FTQCLean.FT.Tower.Noiseless.EncNorm

/-!
# The total weight of the junk states

If the branch operators of a fragment map an input encoder to the junk states tensored with
output encoders and followed by a fixed operator `U`, the junk states have total squared norm
`1`: the branch operators form a complete set of Kraus operators
(`Frag.sum_conjTranspose_locOp_mul`), so the total squared norm of the outputs is the squared norm
of the input, and every output has the squared norm of its junk state times that of `U ψ`
(Gottesman, eq. (6.61): the probabilities of the outcomes of a measurement sum to `1`).

## Main statements

* `FTQCLean.Tower.LogicalCheck.sum_nsq_locOp_mulVec`: completeness on vectors.
* `FTQCLean.Tower.LogicalCheck.sum_nsq_junk_eq_one`: the total squared norm of the junk states.
-/

open Finset Matrix FTQCLean.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower.LogicalCheck

open Noiseless

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **Completeness on vectors**: the squared norms of the images of a vector under the branch
operators of all records add up to its squared norm. -/
theorem sum_nsq_locOp_mulVec (P : Frag Q) (φ : (Q → F2) → ℂ) :
    ∑ t : P.Loc → F2, nsq (P.locOp t *ᵥ φ) = nsq φ := by
  simp only [nsq_mulVec]
  rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, P.sum_conjTranspose_locOp_mul,
    one_mulVec, nsq_eq_re]

variable {n : ℕ} {B Anc X : Type} [Fintype B] [DecidableEq B] [Fintype Anc] [DecidableEq Anc]
  [Fintype X]

theorem vanishOff_encG (ω : Fin n → Matrix (B → F2) F2 ℂ) (φ : (Fin n → F2) → ℂ) :
    VanishOff (univ.map (Function.Embedding.inr : Anc ↪ Fin n × B ⊕ Anc)) (encG ω *ᵥ φ) := by
  intro y hy t ht
  obtain ⟨a, -, rfl⟩ := mem_map.1 ht
  by_contra h
  apply hy
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [encLoc]
  rw [ite_eq_right fun h' => h (h' a)]
  simp

theorem nsq_encG_mulVec (ω : Fin n → Matrix (B → F2) F2 ℂ) (hω : ∀ j, (ω j)ᴴ * ω j = 1)
    (φ : (Fin n → F2) → ℂ) : nsq (encG (Anc := Anc) ω *ᵥ φ) = nsq φ :=
  nsq_enc (Anc := Anc) ω φ fun q => by rw [hω, ManyBody.placeAt_one, one_mulVec]

/-- **The junk states of a fragment have total squared norm `1`**, if every branch operator maps
the input encoder `E` to the junk state tensored with isometric output encoders and followed by
`U`, for a vector `ψ` with `‖U ψ‖ = ‖E ψ‖ ≠ 0`. -/
theorem sum_nsq_junk_eq_one (P : Frag (Fin n × B ⊕ Anc)) (E : Matrix (Fin n × B ⊕ Anc → F2) X ℂ)
    (J : (P.Loc → F2) → (Anc → F2) → ℂ) (ω : (P.Loc → F2) → Fin n → Matrix (B → F2) F2 ℂ)
    (hω : ∀ t j, (ω t j)ᴴ * ω t j = 1) (U : Matrix (Fin n → F2) X ℂ)
    (h : ∀ t, P.locOp t * E = junkMat Function.Embedding.inr (J t) (encG (ω t)) * U)
    (ψ : X → ℂ) (hψ : nsq (U *ᵥ ψ) = nsq (E *ᵥ ψ)) (hne : nsq (E *ᵥ ψ) ≠ 0) :
    ∑ t, nsq (J t) = 1 := by
  have h1 := sum_nsq_locOp_mulVec P (E *ᵥ ψ)
  have h2 : ∀ t, nsq (P.locOp t *ᵥ (E *ᵥ ψ)) = nsq (J t) * nsq (E *ᵥ ψ) := by
    intro t
    rw [mulVec_mulVec, h, ← mulVec_mulVec, junkMat_mulVec,
      nsq_junk _ _ _ (vanishOff_encG _ _), nsq_encG_mulVec _ (hω t), hψ]
  simp only [h2, ← Finset.sum_mul] at h1
  exact (mul_eq_right₀ hne).1 h1

end FTQCLean.Tower.LogicalCheck
