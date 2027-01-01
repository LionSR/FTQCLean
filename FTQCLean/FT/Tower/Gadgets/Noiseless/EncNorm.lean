/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Noiseless.Encoder

/-!
# The encoder of a register preserves squared norms on its support

The encoder of a register of blocks (`Noiseless.enc`) is the Kronecker product of the encoders
`ω q` of the blocks, with the ancillas in `|0⟩`. So `enc ω` preserves the squared norm of every
state `ψ` that is fixed by the operators `(ω q)ᴴ ω q` at the logical qubits `q`
(`vecNormSq_enc`): an isometric encoder (`(ω q)ᴴ ω q = 1`) imposes nothing,
and the encoder
`|0…0⟩⟨e|` of a block that is not yet prepared or already measured asks the qubit `q` to be in the
state `e`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.1.3
(encoders and ideal decoders).

## Main statements

* `vecNormSq_enc`.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower.Noiseless

theorem vecNormSq_eq_re {ι : Type} [Fintype ι] (v : ι → ℂ) : vecNormSq v = (star v ⬝ᵥ v).re := by
  simp only [vecNormSq, dotProduct, Pi.star_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem vecNormSq_mulVec {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℂ) (ψ : n → ℂ) :
    vecNormSq (M *ᵥ ψ) = (star ψ ⬝ᵥ ((Mᴴ * M) *ᵥ ψ)).re := by
  rw [vecNormSq_eq_re, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

variable {Q B Anc : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype Anc]
  [DecidableEq Anc]

/-- Summing over the configurations of the register with every ancilla `0` is summing over the
configurations of the blocks. -/
theorem sum_anc_zero (g : (Q → B → F2) → ℂ) :
    ∑ y : Q × B ⊕ Anc → F2, (if ∀ a, y (.inr a) = 0 then g (blk y) else 0) = ∑ Z, g Z := by
  rw [← sum_filter]
  refine Finset.sum_nbij' (fun y => blk y) (fun Z => Sum.elim (fun p => Z p.1 p.2) 0)
    (fun _ _ => mem_univ _) (fun Z _ => mem_filter.2 ⟨mem_univ _, fun a => rfl⟩)
    (fun y hy => ?_) (fun Z _ => rfl) fun _ _ => rfl
  funext t
  rcases t with ⟨q, b⟩ | a
  · rfl
  · exact ((mem_filter.1 hy).2 a).symm

theorem conjTranspose_enc_mul_enc (ω : Q → Matrix (B → F2) F2 ℂ) :
    (enc (Anc := Anc) ω)ᴴ * enc ω = piKronecker fun q => (ω q)ᴴ * ω q := by
  ext x x'
  simp only [Matrix.mul_apply, conjTranspose_apply, piKronecker_apply]
  rw [Fintype.prod_sum]
  rw [← sum_anc_zero (Anc := Anc) fun Z => ∏ q, star (ω q (Z q) (x q)) * ω q (Z q) (x' q)]
  refine sum_congr rfl fun y _ => ?_
  simp only [enc]
  split_ifs with h
  · rw [one_mul, one_mul, star_prod, ← prod_mul_distrib]
  · simp

theorem piKronecker_mulVec_eq_self (N : Q → Matrix F2 F2 ℂ) (ψ : (Q → F2) → ℂ)
    (h : ∀ q, ManyBody.placeAt (X := fun _ : Q => F2) q (N q) *ᵥ ψ = ψ) :
    piKronecker N *ᵥ ψ = ψ := by
  suffices hS : ∀ S : Finset Q, piKronecker (fun q => if q ∈ S then N q else 1) *ᵥ ψ = ψ by
    simpa using hS univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, ite_false]
    exact (congrArg (· *ᵥ ψ) piKronecker_one).trans (one_mulVec ψ)
  | insert q S hq ih =>
    have : piKronecker (fun p => if p ∈ insert q S then N p else 1) =
        ManyBody.placeAt (X := fun _ : Q => F2) q (N q) *
          piKronecker (fun p => if p ∈ S then N p else 1) := by
      rw [ManyBody.placeAt_eq_piKronecker, piKronecker_mul]
      congr 1
      funext p
      by_cases hp : p = q
      · subst hp
        simp [hq]
      · simp [hp]
    rw [this, ← mulVec_mulVec, ih, h]

/-- **The encoder of a register preserves squared norms on its support.** -/
theorem vecNormSq_enc (ω : Q → Matrix (B → F2) F2 ℂ) (ψ : (Q → F2) → ℂ)
    (h : ∀ q, ManyBody.placeAt (X := fun _ : Q => F2) q ((ω q)ᴴ * ω q) *ᵥ ψ = ψ) :
    vecNormSq (enc (Anc := Anc) ω *ᵥ ψ) = vecNormSq ψ := by
  rw [vecNormSq_mulVec, conjTranspose_enc_mul_enc, piKronecker_mulVec_eq_self _ ψ h,
      vecNormSq_eq_re]

end FTQCLean.Tower.Noiseless
