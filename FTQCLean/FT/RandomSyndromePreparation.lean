/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS
import FTQCLean.Stabilizer.Hilbert.CodeSpace

/-!
# The chance of a zero syndrome without an encoding circuit

A state of a code can be prepared by error correction alone, applied to any input, or by an
encoding circuit followed by error detection. The two simplifications do not combine directly: if
error detection is applied to a state that was never encoded, the syndrome is zero only with an
exponentially small probability. This file gives the probabilities. For a stabilizer `S` of `r`
independent generators the probability of the zero syndrome on a state `φ` is `‖Π φ‖²`, `Π` the
projector onto the code space.

* On a random input (the maximally mixed state) it is `2^{-r}`
  (`StabCode.trace_projector_div`); for an encoded state, `r = n`.
* On a computational basis state, for example `|0…0⟩`, it is `0` or `2^{-r_X}`, with `r_X` the
  dimension of the space of `X` parts of the stabilizer (`StabCode.norm_projector_apply_self_le`,
  `StabCode.projector_apply_self`): the elements of `S` with a nontrivial `X` part have random
  outcomes. For the state `|0…0⟩` and a CSS code, `r_X` is the number of independent generators of
  `X` type (`CSSCode.probZeroSyndrome`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.1.2, the remark on combining the two simplifications of state preparation.

## Main definitions

* `StabCode.xRank S`: the dimension `r_X` of the space of `X` parts of `S`.

## Main statements

* `StabCode.star_projector_mulVec_dotProduct`: the probability of the zero syndrome on `|x⟩` is the
  diagonal entry of the projector.
* `StabCode.trace_projector_div`, `StabCode.norm_projector_apply_self_le`,
  `StabCode.projector_apply_self`, `CSSCode.probZeroSyndrome`.
-/

open Matrix Module

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- The dimension of the space of `X` parts of a stabilizer: the number of independent generators
that remain when the elements of `Z` type are divided out. -/
noncomputable def xRank (S : StabCode ι) : ℕ := finrank F2 (S.hat.map Symp.x)

/-- The elements of `S` of `Z` type are a fraction `2^{-r_X}` of all elements. -/
theorem card_zType_mul (S : StabCode ι) :
    Nat.card {P : S // P.val.x = 0} * 2 ^ S.xRank = Nat.card S := by
  let f : S.hat →ₗ[F2] ι → F2 := Symp.x.domRestrict S.hat
  let e : S ≃ S.hat := Equiv.ofBijective (fun P => ⟨P.val.toSymp, toSymp_mem_hat P.property⟩)
    ⟨fun P Q h => Subtype.ext (S.eq_of_toSymp_eq P.property Q.property (congrArg Subtype.val h)),
      fun ⟨_, P, hP, h⟩ => ⟨⟨P, hP⟩, Subtype.ext h⟩⟩
  have hker : Nat.card {P : S // P.val.x = 0} = 2 ^ finrank F2 (LinearMap.ker f) := by
    have e' : {P : S // P.val.x = 0} ≃ LinearMap.ker f := e.subtypeEquiv fun P => Iff.rfl
    rw [Nat.card_congr e', Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod]
  have hrange : finrank F2 (LinearMap.range f) = S.xRank := by
    rw [xRank, LinearMap.range_domRestrict]
  rw [hker, S.card_eq, rank, ← hrange, ← pow_add, add_comm, f.finrank_range_add_finrank_ker]

variable [DecidableEq ι]

/-- The probability of the zero syndrome on the basis state `|x⟩`, the squared norm of its
projection onto the code space, is the diagonal entry of the projector. -/
theorem star_projector_mulVec_dotProduct (S : StabCode ι) (x : ι → F2) :
    star (S.projector *ᵥ Pi.single x 1) ⬝ᵥ (S.projector *ᵥ Pi.single x 1) = S.projector x x := by
  have hH : S.projectorᴴ = S.projector := by
    rw [S.projector_eq_projMatrix]; exact S.codeSpace.projMatrix_isHermitian
  have hsq : S.projector * S.projector = S.projector := by
    rw [S.projector_eq_projMatrix]; exact S.codeSpace.projMatrix_mul_self
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hH, hsq]
  simp

/-- **Random input** (Gottesman, Section 13.1.2): on the maximally mixed state of `n` qubits the
zero syndrome of a stabilizer with `r` independent generators has probability `2^{-r}`. -/
theorem trace_projector_div (S : StabCode ι) :
    S.projector.trace / 2 ^ Fintype.card ι = (2 ^ S.rank)⁻¹ := by
  rw [S.projector_eq_projMatrix, Submodule.trace_projMatrix, S.finrank_codeSpace,
    ← S.rank_add_numLogical, pow_add]
  push_cast
  field_simp

/-- A diagonal entry of the matrix of a Pauli operator with a nonzero `X` part vanishes. -/
theorem _root_.Pauli.toMatrix_apply_self_of_ne {P : Pauli ι} (h : P.x ≠ 0) (x : ι → F2) :
    Pauli.toMatrix P x x = 0 := by
  rw [Pauli.toMatrix_apply, ite_eq_right fun h1 => h (left_eq_add.1 h1)]

/-- **Basis state input**: on a computational basis state `|x⟩` the zero syndrome has probability at
most `2^{-r_X}`. -/
theorem norm_projector_apply_self_le (S : StabCode ι) (x : ι → F2) :
    ‖S.projector x x‖ ≤ (2 ^ S.xRank)⁻¹ := by
  classical
  have hcard : (0 : ℝ) < Nat.card S := by rw [S.card_eq]; positivity
  have hZ : (Finset.univ.filter fun P : Pauli ι => P ∈ S ∧ P.x = 0).card =
      Nat.card {P : S // P.val.x = 0} := by
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S) fun P : Pauli ι => P.x = 0),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum : ‖∑ P ∈ Finset.univ.filter (· ∈ S), Pauli.toMatrix P x x‖ ≤
      Nat.card {P : S // P.val.x = 0} := by
    rw [← hZ, ← Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => ?_)
    split_ifs with h
    · rw [Pauli.toMatrix_apply]
      split_ifs <;> simp
    · rw [Pauli.toMatrix_apply_self_of_ne h, norm_zero, Nat.cast_zero]
  have hmul : (Nat.card {P : S // P.val.x = 0} : ℝ) * 2 ^ S.xRank = Nat.card S := by
    exact_mod_cast S.card_zType_mul
  rw [projector, Matrix.smul_apply, Matrix.sum_apply, norm_smul, norm_inv,
    Complex.norm_natCast, ← div_eq_inv_mul, div_le_iff₀ hcard, ← hmul, mul_comm (Nat.card _ : ℝ),
    inv_mul_cancel_left₀ (by positivity)]
  exact hsum

/-- If every element of `Z` type of `S` fixes `|x⟩`, the zero syndrome has probability exactly
`2^{-r_X}` on `|x⟩`. -/
theorem projector_apply_self (S : StabCode ι) {x : ι → F2}
    (h : ∀ P ∈ S, P.x = 0 → Pauli.toMatrix P x x = 1) :
    S.projector x x = (2 ^ S.xRank)⁻¹ := by
  classical
  have hcard : (Nat.card S : ℂ) ≠ 0 := by rw [S.card_eq]; positivity
  have hZ : (Finset.univ.filter fun P : Pauli ι => P ∈ S ∧ P.x = 0).card =
      Nat.card {P : S // P.val.x = 0} := by
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S) fun P : Pauli ι => P.x = 0),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum : ∑ P ∈ Finset.univ.filter (· ∈ S), Pauli.toMatrix P x x =
      Nat.card {P : S // P.val.x = 0} := by
    rw [← hZ, ← Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun P hP => ?_
    split_ifs with h0
    · rw [h P (Finset.mem_filter.1 hP).2 h0, Nat.cast_one]
    · rw [Pauli.toMatrix_apply_self_of_ne h0, Nat.cast_zero]
  have hmul : (Nat.card {P : S // P.val.x = 0} : ℂ) * 2 ^ S.xRank = Nat.card S := by
    exact_mod_cast S.card_zType_mul
  rw [projector, Matrix.smul_apply, Matrix.sum_apply, hsum, smul_eq_mul, ← hmul]
  rw [← hmul] at hcard
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ (left_ne_zero_of_mul hcard), one_mul]

end StabCode

/-- **The state `|0…0⟩` and a CSS code** (Gottesman, Section 13.1.2): the zero syndrome of a CSS
code has probability `2^{-r_X}` on `|0…0⟩`, with `r_X` the number of independent generators of
`X` type. -/
theorem CSSCode.probZeroSyndrome {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι) :
    C.toStabCode.projector 0 0 = (2 ^ finrank F2 C.C_X)⁻¹ := by
  have hx : C.toStabCode.hat.map Symp.x = C.C_X := by
    ext v
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (CSSCode.mem_hat_toStabCode.1 hw).1
    · intro hv
      exact ⟨Symp.mk v 0, CSSCode.mem_hat_toStabCode.2 ⟨hv, C.C_Z.zero_mem⟩, rfl⟩
  rw [StabCode.projector_apply_self, StabCode.xRank, hx]
  intro P hP h0
  rw [Pauli.toMatrix_apply, h0, (CSSCode.mem_toStabCode.1 hP).2.2]
  simp
