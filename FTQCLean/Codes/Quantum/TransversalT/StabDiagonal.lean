/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.Diagonal
import FTQCLean.Stabilizer.Hilbert.CodeSpace

/-!
# Transversal `T` on stabilizer codes, CSS or not

For a stabilizer code `S` (any stabilizer group, not necessarily CSS), the projector onto the code
space has `Π(t, s) ≠ 0` exactly when `t = s + x(P)` for some `P ∈ S` and `|s⟩` is fixed by every
Z-type element of `S` (`projector_ne_zero_iff`). With the projector criterion of `Diagonal.lean`
this gives an exact characterization (`transversalT_mem_codeSpace_iff`):

  `T^{⊗n}` preserves the code space of `S` iff `wt (s + x(P)) ≡ wt s (mod 8)` for all `P ∈ S` and
  all bit strings `s` fixed by the Z-type stabilizers (`ZFixed S s`).

For CSS codes this is the coset condition of `Hilbert.lean`. Consequences:

* `even_x_of_transversalT`: every stabilizer has X-part of even weight (Rengaswamy, Calderbank,
  Newman and Pfister, arXiv:1910.09333, Theorem 2(1));
* `eight_dvd_x_of_transversalT`: if `|0…0⟩` is fixed by the Z-type stabilizers, the X-parts are
  triply even.

The characterization is elementary; Rengaswamy et al. derive necessary conditions of a different
form (self-dual Z-codes on each X-support) in the Heisenberg picture. Not done here: length
bounds for non-CSS codes. The set of `Z`-fixed strings is a coset `v + Z₀^⊥`, and a nonzero shift
`v` turns transversal `T` into a pattern of `T` and `T†` on a CSS code, to which the bounds of this
directory (stated for `T` on every qubit) do not directly apply.
-/

open Finset Matrix Pauli

namespace TransversalT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `|s⟩` is fixed by every Z-type element of the stabilizer. -/
def ZFixed (S : StabCode ι) (s : ι → F2) : Prop :=
  ∀ Q ∈ S, Q.x = 0 → toMatrix Q s s = 1

theorem toMatrix_apply_of_x_eq_zero {Q : Pauli ι} (hQ : Q.x = 0) (u s : ι → F2) :
    toMatrix Q u s = if u = s then toMatrix Q s s else 0 := by
  rw [toMatrix_apply, toMatrix_apply, hQ, add_zero]
  split_ifs <;> simp_all

theorem toMatrix_ne_zero (P : Pauli ι) (s : ι → F2) : toMatrix P (s + P.x) s ≠ 0 := by
  rw [toMatrix_apply]
  simp only [↓reduceIte]
  exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ (by norm_num))

theorem toMatrix_mul_apply_of_x_eq_zero (P : Pauli ι) {Q : Pauli ι} (hQ : Q.x = 0)
    (t s : ι → F2) : toMatrix (P * Q) t s = toMatrix P t s * toMatrix Q s s := by
  rw [map_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single s]
  · intro u _ hu
    rw [toMatrix_apply_of_x_eq_zero hQ]
    simp [hu]
  · intro h
    exact absurd (Finset.mem_univ s) h

open Classical in
/-- The sum of the diagonal entry at `s` over the Z-type stabilizers: `|S_Z|` if `|s⟩` is fixed by
all of them, `0` otherwise. -/
theorem sum_Z_apply (S : StabCode ι) (s : ι → F2) :
    (∑ Q ∈ univ.filter (fun Q => Q ∈ S ∧ Q.x = 0), toMatrix Q s s ≠ 0) ↔ ZFixed S s := by
  classical
  set F := univ.filter (fun Q : Pauli ι => Q ∈ S ∧ Q.x = 0)
  constructor
  · intro h
    by_contra hz
    simp only [ZFixed, not_forall] at hz
    obtain ⟨Q1, hQ1, hx1, hne⟩ := hz
    have hshift : ∑ Q ∈ F, toMatrix Q s s = toMatrix Q1 s s * ∑ Q ∈ F, toMatrix Q s s := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun Q _ => Q1⁻¹ * Q) ?_ ?_ ?_ ?_
      · intro Q hQ
        simp only [F, mem_filter, mem_univ, true_and] at hQ ⊢
        exact ⟨mul_mem (inv_mem hQ1) hQ.1, by simp [hx1, hQ.2]⟩
      · intro Q₁ _ Q₂ _ h
        exact mul_left_cancel h
      · intro R hR
        refine ⟨Q1 * R, ?_, by simp⟩
        simp only [F, mem_filter, mem_univ, true_and] at hR ⊢
        exact ⟨mul_mem hQ1 hR.1, by simp [hx1, hR.2]⟩
      · intro Q hQ
        simp only [F, mem_filter, mem_univ, true_and] at hQ
        have e := toMatrix_mul_apply_of_x_eq_zero Q1 (Q := Q1⁻¹ * Q) (by simp [hx1, hQ.2]) s s
        rw [← mul_assoc, mul_inv_cancel, one_mul] at e
        exact e
    apply h
    have : (1 - toMatrix Q1 s s) * ∑ Q ∈ F, toMatrix Q s s = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne))
  · intro hz
    have : ∑ Q ∈ F, toMatrix Q s s = F.card := by
      rw [Finset.sum_congr rfl fun Q hQ => by
        simp only [F, mem_filter, mem_univ, true_and] at hQ
        exact hz Q hQ.1 hQ.2]
      simp
    rw [this, Nat.cast_ne_zero]
    exact Finset.card_ne_zero.2 ⟨1, by simp [F, one_mem]⟩

theorem toMatrix_mul_apply_left (P Q : Pauli ι) {t s : ι → F2} (h : t = s + P.x) :
    toMatrix (P * Q) t s = toMatrix P t s * toMatrix Q s s := by
  rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single s]
  · intro u _ hu
    have : toMatrix P t u = 0 := by
      rw [toMatrix_apply]
      split_ifs with h'
      · exact absurd (add_right_cancel (h'.symm.trans h)) hu
      · rfl
    rw [this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ s) h

open Classical in
/-- **Support of the stabilizer projector.** `Π(t, s) ≠ 0` iff `t = s + x(P)` for some stabilizer
`P` and `|s⟩` is fixed by every Z-type stabilizer. -/
theorem projector_ne_zero_iff (S : StabCode ι) (t s : ι → F2) :
    S.projector t s ≠ 0 ↔ (∃ P ∈ S, t = s + P.x) ∧ ZFixed S s := by
  have hc : (Nat.card S : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  rw [StabCode.projector, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_ne_zero_iff,
    and_iff_right hc]
  by_cases hP : ∃ P ∈ S, t = s + P.x
  · obtain ⟨P0, hP0, ht⟩ := hP
    have hsum : ∑ P ∈ univ.filter (· ∈ S), toMatrix P t s =
        toMatrix P0 t s * ∑ Q ∈ univ.filter (fun Q => Q ∈ S ∧ Q.x = 0), toMatrix Q s s := by
      have h1 : ∑ P ∈ univ.filter (· ∈ S), toMatrix P t s =
          ∑ Q ∈ univ.filter (· ∈ S), toMatrix (P0 * Q) t s := by
        refine (Finset.sum_bij (fun Q _ => P0 * Q) ?_ ?_ ?_ ?_).symm
        · intro Q hQ
          simp only [mem_filter, mem_univ, true_and] at hQ ⊢
          exact mul_mem hP0 hQ
        · intro Q₁ _ Q₂ _ h
          exact mul_left_cancel h
        · intro R hR
          refine ⟨P0⁻¹ * R, ?_, by simp⟩
          simp only [mem_filter, mem_univ, true_and] at hR ⊢
          exact mul_mem (inv_mem hP0) hR
        · intro Q _
          rfl
      rw [h1, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun Q => Q.x = 0)]
      have h2 : ∑ Q ∈ (univ.filter (· ∈ S)).filter (fun Q => ¬ Q.x = 0),
          toMatrix (P0 * Q) t s = 0 := by
        refine Finset.sum_eq_zero fun Q hQ => ?_
        simp only [mem_filter] at hQ
        have hQs : toMatrix Q s s = 0 := by
          rw [toMatrix_apply]
          split_ifs with h
          · exact absurd (by simpa using h) hQ.2
          · rfl
        rw [toMatrix_mul_apply_left P0 Q ht, hQs, mul_zero]
      rw [h2, add_zero, filter_filter]
      exact Finset.sum_congr rfl fun Q _ => toMatrix_mul_apply_left P0 Q ht
    rw [hsum, mul_ne_zero_iff, sum_Z_apply]
    constructor
    · exact fun h => ⟨⟨P0, hP0, ht⟩, h.2⟩
    · intro h
      exact ⟨ht ▸ toMatrix_ne_zero P0 s, h.2⟩
  · have : ∑ P ∈ univ.filter (· ∈ S), toMatrix P t s = 0 := by
      refine Finset.sum_eq_zero fun P hPS => ?_
      simp only [mem_filter, mem_univ, true_and] at hPS
      rw [toMatrix_apply]
      split_ifs with h
      · exact absurd ⟨P, hPS, h⟩ hP
      · rfl
    simp only [this, ne_eq, not_true_eq_false, false_iff, not_and]
    exact fun h => absurd h hP

/-- **Transversal `T` on a stabilizer code.** `T^{⊗n}` maps the code space of a stabilizer code
`S` into itself iff `wt (s + x(P)) ≡ wt s (mod 8)` for every stabilizer `P` and every bit string
`s` fixed by all Z-type stabilizers. -/
theorem transversalT_mem_codeSpace_iff (S : StabCode ι) :
    (∀ ψ ∈ S.codeSpace, (Clifford.transversalT ι) *ᵥ ψ ∈ S.codeSpace) ↔
      ∀ P ∈ S, ∀ s, ZFixed S s → hammingNorm (s + P.x) % 8 = hammingNorm s % 8 := by
  rw [transversalT_mem_iff_projMatrix, ← StabCode.projector_eq_projMatrix]
  constructor
  · intro h P hP s hs
    exact h _ _ ((projector_ne_zero_iff S _ _).2 ⟨⟨P, hP, rfl⟩, hs⟩)
  · intro h t s hts
    obtain ⟨⟨P, hP, rfl⟩, hs⟩ := (projector_ne_zero_iff S _ _).1 hts
    exact h P hP s hs

/-- Some basis state is fixed by every Z-type stabilizer. -/
theorem exists_zFixed (S : StabCode ι) : ∃ s, ZFixed S s := by
  classical
  obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot S.codeSpace_ne_bot
  have hPi : S.projector ≠ 0 := by
    intro h0
    apply hψ0
    rw [← S.codeSpace.projMatrix_mulVec_of_mem hψ, ← StabCode.projector_eq_projMatrix, h0,
      Matrix.zero_mulVec]
  obtain ⟨t, s, hts⟩ : ∃ t s, S.projector t s ≠ 0 := by
    by_contra h
    push Not at h
    exact hPi (Matrix.ext h)
  exact ⟨s, ((projector_ne_zero_iff S t s).1 hts).2⟩

/-- **X-parts of stabilizers have even weight** (Rengaswamy, Calderbank, Newman and Pfister,
arXiv:1910.09333, Theorem 2(1)), for any stabilizer code preserved by `T^{⊗n}`. -/
theorem even_x_of_transversalT (S : StabCode ι)
    (hT : ∀ ψ ∈ S.codeSpace, (Clifford.transversalT ι) *ᵥ ψ ∈ S.codeSpace) {P : Pauli ι}
    (hP : P ∈ S) : hammingNorm P.x % 2 = 0 := by
  obtain ⟨s, hs⟩ := exists_zFixed S
  have h := (transversalT_mem_codeSpace_iff S).1 hT P hP s hs
  have h2 := hammingNorm_add_add_two_mul s P.x
  omega

/-- **X-parts are triply even** when `|0…0⟩` is fixed by every Z-type stabilizer (for example a
CSS code with positive Z stabilizers): every stabilizer has X-part of weight divisible by 8. -/
theorem eight_dvd_x_of_transversalT (S : StabCode ι)
    (hT : ∀ ψ ∈ S.codeSpace, (Clifford.transversalT ι) *ᵥ ψ ∈ S.codeSpace) (h0 : ZFixed S 0)
    {P : Pauli ι} (hP : P ∈ S) : hammingNorm P.x % 8 = 0 := by
  have h := (transversalT_mem_codeSpace_iff S).1 hT P hP 0 h0
  simpa using h

end TransversalT
