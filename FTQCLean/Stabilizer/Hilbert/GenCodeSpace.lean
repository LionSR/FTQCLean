/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.EuclideanBridge
import FTQCLean.Pauli.Image
import FTQCLean.Pauli.Matrix.Trace
import FTQCLean.Quantum.Code.Basic
import FTQCLean.Stabilizer.Hilbert.PauliBridge
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The code space of a stabilizer in a general Pauli group

The theorems on the code space of a stabilizer use only three facts on the Pauli group: the
phases act by an injective character `χ`, the matrix of a Pauli operator that is not a phase has
trace zero, and two Pauli operators commute up to a phase. This file proves them for a subgroup
`S` of `GenPauli ι φ` that contains no nontrivial phase; the stabilizers of qudits of prime
dimension, of registers over a field of odd characteristic and of registers over a field of
characteristic two are instances (Gottesman, *Surviving as a Quantum Computer in a Classical
World*, Sections 3.2 and 8.1.2, Definition 8.6, Proposition 8.5 and Theorem 8.6, pp. 132-133).

## Main definitions

* `GenPauli.fixedSpace χ T`: the states fixed by the matrices of the elements of `T`.
* `GenPauli.stabilizer χ Q`: the elements whose matrices fix every state of `Q`.
* `GenPauli.average χ S`: the average of the matrices of the elements of `S`.

## Main statements

* `GenPauli.commute_of_mem`: a subgroup without nontrivial phases is abelian.
* `GenPauli.average_eq_projMatrix`: the average of a subgroup is the orthogonal projector onto its
  fixed space.
* `GenPauli.finrank_fixedSpace_mul_card`: `dim T(S) * |S| = q ^ n`.
* `GenPauli.stabilizer_fixedSpace`: `S(T(S)) = S`.
* `GenPauli.toMatrix_mem_detectable_iff`: a Pauli error is detectable exactly when it lies outside
  the normalizer or in `S` up to a phase.
-/

open Matrix

noncomputable section

namespace GenPauli

variable {ι K A : Type*} [Fintype ι] [CommRing K] [AddCommGroup A] {φ : K →+ A}

/-! ### Subgroups without nontrivial phases -/

/-- In a subgroup without nontrivial phases, only the identity has trivial symplectic vector. -/
theorem eq_one_of_mem_of_toSymp_eq_zero {S : Subgroup (GenPauli ι φ)}
    (hS : ∀ a, scalar a ∈ S → a = 0) {P : GenPauli ι φ} (hP : P ∈ S) (h : P.toSymp = 0) :
    P = 1 := by
  have hsc := toSymp_eq_zero_iff.1 h
  rw [hsc, hS P.phase (hsc ▸ hP), scalar_zero]

/-- **A subgroup without nontrivial phases is abelian**: the commutator of two of its elements is
a phase (Gottesman, Definition 8.6 and Proposition 8.5, pp. 132-133). -/
theorem commute_of_mem {S : Subgroup (GenPauli ι φ)} (hS : ∀ a, scalar a ∈ S → a = 0)
    {P Q : GenPauli ι φ} (hP : P ∈ S) (hQ : Q ∈ S) : Commute P Q := by
  rw [commute_iff]
  apply hS
  have hcomm : (scalar (φ (Symp.form P.toSymp Q.toSymp)) : GenPauli ι φ) = P * Q * (Q * P)⁻¹ := by
    rw [mul_eq_scalar_mul_mul P Q, mul_inv_cancel_right]
  rw [hcomm]
  exact mul_mem (mul_mem hP hQ) (inv_mem (mul_mem hQ hP))

/-- Two elements of a subgroup without nontrivial phases with the same symplectic vector are
equal. -/
theorem eq_of_mem_of_toSymp_eq {S : Subgroup (GenPauli ι φ)} (hS : ∀ a, scalar a ∈ S → a = 0)
    {P Q : GenPauli ι φ} (hP : P ∈ S) (hQ : Q ∈ S) (h : P.toSymp = Q.toSymp) : P = Q := by
  have h1 : (P⁻¹ * Q).toSymp = 0 := by rw [toSymp_mul, toSymp_inv, h, neg_add_cancel]
  exact inv_mul_eq_one.1 (eq_one_of_mem_of_toSymp_eq_zero hS (mul_mem (inv_mem hP) hQ) h1)

/-- An element has the symplectic vector of an element of `S` iff it lies in `S` up to a phase. -/
theorem exists_mem_toSymp_eq_iff {S : Subgroup (GenPauli ι φ)} {P : GenPauli ι φ} :
    (∃ Q ∈ S, Q.toSymp = P.toSymp) ↔ ∃ a : A, scalar a * P ∈ S := by
  constructor
  · rintro ⟨Q, hQ, h⟩
    obtain ⟨a, rfl⟩ := toSymp_eq_iff.1 h.symm
    exact ⟨a, hQ⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, ha, by rw [toSymp_mul, toSymp_scalar, zero_add]⟩

/-! ### The fixed space and the stabilizer -/

variable [DecidableEq ι] [Fintype K] [DecidableEq K] (χ : AddChar A ℂ)

/-- The space of states fixed by the matrices of all elements of `T`. -/
def fixedSpace (T : Set (GenPauli ι φ)) : QCode (ι → K) where
  carrier := {ψ | ∀ P ∈ T, toMatrix χ P *ᵥ ψ = ψ}
  add_mem' := by
    intro a b ha hb P hP
    rw [Matrix.mulVec_add, ha P hP, hb P hP]
  zero_mem' := fun P _ => Matrix.mulVec_zero _
  smul_mem' := by
    intro c a ha P hP
    rw [Matrix.mulVec_smul, ha P hP]

/-- The elements whose matrices fix every state of `Q` (Gottesman, eq. (8.50), p. 132). -/
def stabilizer (Q : QCode (ι → K)) : Subgroup (GenPauli ι φ) where
  carrier := {P | ∀ ψ ∈ Q, toMatrix χ P *ᵥ ψ = ψ}
  mul_mem' := by
    intro P P' hP hP' ψ hψ
    rw [map_mul, ← Matrix.mulVec_mulVec, hP' ψ hψ, hP ψ hψ]
  one_mem' := by
    intro ψ _
    rw [map_one, Matrix.one_mulVec]
  inv_mem' := by
    intro P hP ψ hψ
    have h : toMatrix χ P⁻¹ *ᵥ (toMatrix χ P *ᵥ ψ) = ψ := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rwa [hP ψ hψ] at h

variable {χ}

/-- A state is fixed by the group generated by `T` iff it is fixed by `T`. -/
theorem fixedSpace_closure (T : Set (GenPauli ι φ)) :
    fixedSpace χ (Subgroup.closure T : Set (GenPauli ι φ)) = fixedSpace χ T :=
  le_antisymm (fun _ hψ P hP => hψ P (Subgroup.subset_closure hP)) fun ψ hψ P hP =>
    (Subgroup.closure_le (K := stabilizer χ (Submodule.span ℂ {ψ}))).2 (fun R hR φ' hφ' => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hφ'
      rw [Matrix.mulVec_smul, hψ R hR]) hP ψ (Submodule.mem_span_singleton_self ψ)

/-- No nonzero state is fixed by a nontrivial phase. -/
theorem fixedSpace_eq_bot_of_scalar_mem (hχ : Function.Injective χ) {T : Set (GenPauli ι φ)}
    {a : A} (ha : a ≠ 0) (h : scalar a ∈ T) : fixedSpace χ T = ⊥ := by
  refine eq_bot_iff.2 fun ψ hψ => ?_
  have h1 := hψ (scalar a) h
  rw [toMatrix_scalar, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have hsub : (χ a - 1) • ψ = 0 := by rw [sub_smul, one_smul, h1, sub_self]
  exact (Submodule.mem_bot ℂ).2 ((smul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 fun h' =>
    ha (hχ (h'.trans (AddChar.map_zero_eq_one χ).symm))))

/-- A nontrivial phase stabilizes `Q` only if `Q = ⊥`. -/
theorem scalar_mem_stabilizer_iff (hχ : Function.Injective χ) {Q : QCode (ι → K)} {a : A}
    (ha : a ≠ 0) : (scalar a : GenPauli ι φ) ∈ stabilizer χ Q ↔ Q = ⊥ := by
  constructor
  · intro h
    have hle : Q ≤ fixedSpace χ ((stabilizer χ Q : Subgroup (GenPauli ι φ)) :
        Set (GenPauli ι φ)) := fun ψ hψ _ hP => hP ψ hψ
    exact eq_bot_iff.2 (hle.trans (fixedSpace_eq_bot_of_scalar_mem hχ ha h).le)
  · rintro rfl ψ hψ
    rw [(Submodule.mem_bot ℂ).1 hψ, Matrix.mulVec_zero]

/-- A code on registers with alphabet `K` has distance at least `d` exactly when every Pauli
operator of weight less than `d` is detectable (Gottesman, Corollary 2.5, p. 33). -/
theorem distGE_iff_toMatrix [Finite A] (hψ : (χ.compAddMonoidHom φ).IsPrimitive)
    {Q : QCode (ι → K)} {d : ℕ} : QCode.DistGE (X := fun _ : ι => K) Q d ↔
      ∀ P : GenPauli ι φ, P.weight < d → toMatrix χ P ∈ QCode.detectable Q := by
  cases d with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => QCode.distGE_zero Q⟩
  | succ d =>
    rw [QCode.distGE_succ_iff_siteErrors_le, ← span_toMatrix_weight_le χ hψ, Submodule.span_le]
    constructor
    · intro h P hP
      exact h ⟨P, Nat.le_of_lt_succ hP, rfl⟩
    · rintro h _ ⟨P, hP, rfl⟩
      exact h P (Nat.lt_succ_of_le hP)

/-! ### The projector and the dimension -/

variable (χ) in
open Classical in
/-- The average of the matrices of the elements of a subgroup (Gottesman, eq. (8.54), p. 132). -/
def average [Fintype A] (S : Subgroup (GenPauli ι φ)) : Matrix (ι → K) (ι → K) ℂ :=
  (Nat.card S : ℂ)⁻¹ • ∑ P ∈ Finset.univ.filter (· ∈ S), toMatrix χ P

/-- **The average of a subgroup is the orthogonal projector onto its fixed space** (Gottesman,
eq. (8.54), p. 132). -/
theorem average_eq_projMatrix [Fintype A] (S : Subgroup (GenPauli ι φ)) :
    average χ S = (fixedSpace χ (S : Set (GenPauli ι φ))).projMatrix := by
  classical
  refine Submodule.eq_projMatrix_of_isHermitian ?_ ?_ ?_
  · rw [average, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
      show star ((Nat.card S : ℂ)⁻¹) = (Nat.card S : ℂ)⁻¹ by simp]
    refine congrArg _ (Finset.sum_equiv (Equiv.inv _) (fun P => ?_) fun P _ => ?_)
    · simp
    · exact conjTranspose_toMatrix χ P
  · intro ψ Q hQ
    have hmul : toMatrix χ Q * average χ S = average χ S := by
      rw [average, Matrix.mul_smul, Matrix.mul_sum]
      refine congrArg _ (Finset.sum_equiv (Equiv.mulLeft Q) (fun P => ?_) fun P _ => ?_)
      · simp [Subgroup.mul_mem_cancel_left S hQ]
      · rw [Equiv.coe_mulLeft, map_mul]
    rw [Matrix.mulVec_mulVec, hmul]
  · intro ψ hψ
    have hψ' : ∀ P ∈ S, toMatrix χ P *ᵥ ψ = ψ := hψ
    rw [average, Matrix.smul_mulVec, Matrix.sum_mulVec,
      Finset.sum_congr rfl fun P hP => hψ' P (Finset.mem_filter.1 hP).2, Finset.sum_const,
      show (Finset.univ.filter (· ∈ S)).card = Nat.card S by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype],
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), one_smul]

section Dimension

variable [Finite A] (hψ : (χ.compAddMonoidHom φ).IsPrimitive) {S : Subgroup (GenPauli ι φ)}
  (hS : ∀ a, scalar a ∈ S → a = 0)

include hψ hS

/-- **The dimension of the code space**: `dim T(S) * |S| = q ^ n` for a stabilizer `S` without
nontrivial phases (Gottesman, Proposition 8.5 and the discussion after Theorem 8.6,
pp. 132-133). -/
theorem finrank_fixedSpace_mul_card :
    Module.finrank ℂ (fixedSpace χ (S : Set (GenPauli ι φ))) * Nat.card S =
      Fintype.card K ^ Fintype.card ι := by
  classical
  cases nonempty_fintype A
  have htr := congrArg Matrix.trace (average_eq_projMatrix (χ := χ) S)
  rw [Submodule.trace_projMatrix, average, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum,
    Finset.sum_eq_single (1 : GenPauli ι φ) (fun P hP hP1 => by
      rw [trace_toMatrix χ hψ, ite_eq_right fun h0 =>
        hP1 (eq_one_of_mem_of_toSymp_eq_zero hS (Finset.mem_filter.1 hP).2 h0)])
      fun h1 => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, one_mem S⟩) h1,
    map_one, Matrix.trace_one, Fintype.card_fun] at htr
  have hmul : (Module.finrank ℂ (fixedSpace χ (S : Set (GenPauli ι φ))) : ℂ) * (Nat.card S : ℂ) =
      ((Fintype.card K ^ Fintype.card ι : ℕ) : ℂ) := by
    rw [← htr, mul_comm ((Nat.card S : ℂ)⁻¹), mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), mul_one]
  exact_mod_cast hmul

/-- The code space of a stabilizer without nontrivial phases is nonzero. -/
theorem fixedSpace_ne_bot [Nonempty K] : fixedSpace χ (S : Set (GenPauli ι φ)) ≠ ⊥ := by
  intro h
  have h1 := finrank_fixedSpace_mul_card hψ hS
  rw [h, finrank_bot, zero_mul] at h1
  exact (pow_pos Fintype.card_pos _).ne h1

/-- **`S(T(S)) = S`** (Gottesman, Proposition 8.5, second part, p. 133): the stabilizer of the
code space of a stabilizer without nontrivial phases is the stabilizer itself. -/
theorem stabilizer_fixedSpace (hχ : Function.Injective χ) :
    stabilizer χ (fixedSpace χ (S : Set (GenPauli ι φ))) = S := by
  have : Nonempty K := ⟨0⟩
  have hne := fixedSpace_ne_bot hψ hS
  set S' : Subgroup (GenPauli ι φ) := stabilizer χ (fixedSpace χ (S : Set (GenPauli ι φ)))
  have hle : S ≤ S' := fun P hP ψ hψ' => hψ' P hP
  have hS' : ∀ a, scalar a ∈ S' → a = 0 := fun a ha => by
    by_contra h0
    exact hne ((scalar_mem_stabilizer_iff hχ h0).1 ha)
  have hcs : fixedSpace χ (S' : Set (GenPauli ι φ)) = fixedSpace χ (S : Set (GenPauli ι φ)) :=
    le_antisymm (fun _ h P hP => h P (hle hP)) fun ψ hψ' P hP => hP ψ hψ'
  have h2 := finrank_fixedSpace_mul_card hψ hS'
  rw [hcs, ← finrank_fixedSpace_mul_card hψ hS] at h2
  exact (Subgroup.eq_of_le_of_card_ge hle (Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.1 h0)) h2).le).symm

end Dimension

/-! ### Detectable errors -/

/-- The elements commuting with `S` preserve its code space. -/
theorem mulVec_mem_fixedSpace {S : Subgroup (GenPauli ι φ)} {N : GenPauli ι φ}
    (hN : ∀ Q ∈ S, Commute Q N) {ψ : (ι → K) → ℂ}
    (hψ : ψ ∈ fixedSpace χ (S : Set (GenPauli ι φ))) :
    toMatrix χ N *ᵥ ψ ∈ fixedSpace χ (S : Set (GenPauli ι φ)) := by
  intro Q hQ
  rw [Matrix.mulVec_mulVec, (toMatrix_commute χ (hN Q hQ)).eq, ← Matrix.mulVec_mulVec, hψ Q hQ]

/-- **Detectable Pauli errors** of the code of a stabilizer without nontrivial phases: a Pauli
operator is detectable exactly when it lies outside the normalizer or in `S` up to a phase
(Gottesman, Theorem 3.4, p. 50, and Theorem 8.6, p. 132). -/
theorem toMatrix_mem_detectable_iff [Finite A] (hψ : (χ.compAddMonoidHom φ).IsPrimitive)
    (hχ : Function.Injective χ) {S : Subgroup (GenPauli ι φ)} (hS : ∀ a, scalar a ∈ S → a = 0)
    {P : GenPauli ι φ} :
    toMatrix χ P ∈ QCode.detectable (fixedSpace χ (S : Set (GenPauli ι φ))) ↔
      ((∀ Q ∈ S, Commute Q P) → ∃ Q ∈ S, Q.toSymp = P.toSymp) := by
  classical
  cases nonempty_fintype A
  have : Nonempty K := ⟨0⟩
  have hne := fixedSpace_ne_bot hψ hS
  set T := fixedSpace χ (S : Set (GenPauli ι φ))
  have hav : average χ S = T.projMatrix := average_eq_projMatrix S
  constructor
  · rintro ⟨c, hc⟩ hP
    have hact : ∀ v ∈ T, toMatrix χ P *ᵥ v = c • v := fun v hv =>
      Matrix.eq_of_forall_star_dotProduct_eq (mulVec_mem_fixedSpace hP hv) (T.smul_mem c hv)
        fun ψ hψ => by rw [hc ψ hψ v hv, dotProduct_smul, smul_eq_mul]
    have hc_ne : c ≠ 0 := by
      intro hc0
      obtain ⟨ψ₀, hψ₀, hψ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      refine hψ₀_ne ?_
      rw [← Matrix.one_mulVec ψ₀, ← map_one (toMatrix (φ := φ) χ), ← inv_mul_cancel P, map_mul,
        ← Matrix.mulVec_mulVec, hact ψ₀ hψ₀, hc0, zero_smul, Matrix.mulVec_zero]
    have hmul : toMatrix χ P * average χ S = c • average χ S := by
      apply Matrix.mulVecLin_injective
      refine LinearMap.ext fun ψ => ?_
      simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
      exact hact _ (hav ▸ T.projMatrix_mulVec_mem ψ)
    by_contra hnot
    have htr := congrArg Matrix.trace hmul
    rw [Matrix.trace_smul, smul_eq_mul] at htr
    conv_rhs at htr => rw [hav, Submodule.trace_projMatrix]
    have hsum0 : ∑ Q ∈ Finset.univ.filter (· ∈ S), (toMatrix χ P * toMatrix χ Q).trace = 0 := by
      refine Finset.sum_eq_zero fun Q hQ => ?_
      rw [← map_mul, trace_toMatrix χ hψ, ite_eq_right]
      intro hsymp
      refine hnot ⟨Q⁻¹, inv_mem (Finset.mem_filter.1 hQ).2, ?_⟩
      rw [toSymp_mul] at hsymp
      rw [toSymp_inv]
      exact (eq_neg_of_add_eq_zero_left hsymp).symm
    rw [average, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum,
      hsum0, mul_zero] at htr
    exact mul_ne_zero hc_ne (Nat.cast_ne_zero.2 fun h0 => hne (Submodule.finrank_eq_zero.1 h0))
      htr.symm
  · intro h
    by_cases hP : ∀ Q ∈ S, Commute Q P
    · obtain ⟨a, ha⟩ := exists_mem_toSymp_eq_iff.1 (h hP)
      refine ⟨χ (-a), fun ψ _ v hv => ?_⟩
      have hPa : P = scalar (-a) * (scalar a * P) := by
        rw [← mul_assoc, ← scalar_add, neg_add_cancel, scalar_zero, one_mul]
      rw [hPa, map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
        hv _ ha, dotProduct_smul, smul_eq_mul]
    · push Not at hP
      obtain ⟨Q, hQ, hnc⟩ := hP
      set ω : ℂ := χ (φ (Symp.form Q.toSymp P.toSymp))
      have hω_ne : ω ≠ 1 := fun h1 =>
        hnc (commute_iff.2 (hχ (h1.trans (AddChar.map_zero_eq_one χ).symm)))
      refine ⟨0, fun ψ hψ v hv => ?_⟩
      rw [zero_mul]
      have hQψ : (toMatrix χ Q)ᴴ *ᵥ ψ = ψ := by
        rw [conjTranspose_toMatrix]
        exact hψ Q⁻¹ (inv_mem hQ)
      have heq : star ψ ⬝ᵥ (toMatrix χ P *ᵥ v) = ω * (star ψ ⬝ᵥ (toMatrix χ P *ᵥ v)) := by
        conv_lhs => rw [← hQψ, ← Matrix.star_dotProduct_mulVec, Matrix.mulVec_mulVec,
          toMatrix_mul_comm, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv Q hQ, dotProduct_smul,
          smul_eq_mul]
      have hsub : (ω - 1) * (star ψ ⬝ᵥ (toMatrix χ P *ᵥ v)) = 0 := by
        rw [sub_mul, one_mul, ← heq, sub_self]
      exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hω_ne)

end GenPauli
