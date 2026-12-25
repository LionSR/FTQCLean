/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.EuclideanBridge
import FTQCLean.Pauli.Matrix.Qubit
import FTQCLean.Pauli.Matrix.Tensor
import FTQCLean.Quantum.Code.Basic
import FTQCLean.Stabilizer.Generators

/-!
# The code space of a stabilizer

The code space `T(S)` of a stabilizer `S` on the qubits `ι` is the space of the states fixed by
every element of `S`. It is a quantum code on the configurations `ι → F2`. The orthogonal
projector onto it is the average of the matrices of the elements of `S`, its dimension is
`2 ^ k`, and `S` is recovered from it as the group of Pauli operators that fix it pointwise.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.3 (Definitions 3.3 to 3.6, Propositions 3.1 to 3.3, eqs. (3.9)-(3.10)),
pp. 46-49.

## Main definitions

* `Pauli.fixedSpace T`: the states fixed by every Pauli operator of the set `T`.
* `QCode.pauliStabilizer Q`: the Pauli operators fixing every state of `Q` (Definition 3.3).
* `QCode.stabCode Q hQ`: the same group, as a stabilizer, for `Q ≠ ⊥` (Proposition 3.1).
* `StabCode.codeSpace S`: the code space `T(S)` (Definition 3.4).
* `StabCode.projector S`: the average of the matrices of the elements of `S`.
* `QCode.IsStabilizerCode Q`: `Q` is the code space of a stabilizer (Definition 3.5).

## Main statements

* `QCode.neg_one_mem_pauliStabilizer_iff`: the stabilizer of a subspace avoids `-1` exactly
  when the subspace is not zero (Proposition 3.1).
* `StabCode.projector_eq_projMatrix`: the group average is the orthogonal projector onto the
  code space (eq. (3.10)); `StabCode.IsGeneratedBy.projector_eq_prod` is eq. (3.9).
* `StabCode.finrank_codeSpace`: the code space has dimension `2 ^ k` (Proposition 3.3).
* `StabCode.pauliStabilizer_codeSpace`: `S(T(S)) = S` (Proposition 3.2).
-/

open Matrix Module

namespace Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The space of the states fixed by every Pauli operator of the set `T` (Gottesman,
Definition 3.4, p. 46, for an arbitrary set of Pauli operators). -/
def fixedSpace (T : Set (Pauli ι)) : QCode (ι → F2) where
  carrier := {ψ | ∀ P ∈ T, toMatrix P *ᵥ ψ = ψ}
  add_mem' := by
    intro a b ha hb P hP
    rw [Matrix.mulVec_add, ha P hP, hb P hP]
  zero_mem' := fun P _ => Matrix.mulVec_zero _
  smul_mem' := by
    intro c a ha P hP
    rw [Matrix.mulVec_smul, ha P hP]

theorem mem_fixedSpace {T : Set (Pauli ι)} {ψ : (ι → F2) → ℂ} :
    ψ ∈ fixedSpace T ↔ ∀ P ∈ T, toMatrix P *ᵥ ψ = ψ :=
  Iff.rfl

theorem fixedSpace_anti {T T' : Set (Pauli ι)} (h : T ⊆ T') : fixedSpace T' ≤ fixedSpace T :=
  fun _ hψ P hP => hψ P (h hP)

/-- A state fixed by a set of Pauli operators is fixed by the subgroup they generate
(Gottesman, Section 3.3, p. 47). -/
theorem fixedSpace_closure (T : Set (Pauli ι)) :
    fixedSpace (Subgroup.closure T : Set (Pauli ι)) = fixedSpace T := by
  refine le_antisymm (fixedSpace_anti Subgroup.subset_closure) fun ψ hψ P hP => ?_
  induction hP using Subgroup.closure_induction with
  | mem Q hQ => exact hψ Q hQ
  | one => rw [map_one, Matrix.one_mulVec]
  | mul Q R _ _ hQ hR => rw [map_mul, ← Matrix.mulVec_mulVec, hR, hQ]
  | inv Q _ hQ =>
    have h : toMatrix Q⁻¹ *ᵥ (toMatrix Q *ᵥ ψ) = ψ := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rwa [hQ] at h

/-- No nonzero state is fixed by `-1` (Gottesman, Proposition 3.1, p. 46). -/
theorem fixedSpace_eq_bot_of_neg_one_mem {T : Set (Pauli ι)} (h : (-1 : Pauli ι) ∈ T) :
    fixedSpace T = ⊥ := by
  refine eq_bot_iff.2 fun ψ hψ => ?_
  have h1 := hψ (-1) h
  rw [toMatrix_neg, map_one, Matrix.neg_mulVec, Matrix.one_mulVec] at h1
  refine (Submodule.mem_bot ℂ).2 (funext fun x => ?_)
  exact CharZero.neg_eq_self_iff.1 (congrFun h1 x)

end Pauli

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The stabilizer `S(Q)` of a subspace: the Pauli operators that fix every state of `Q`
(Gottesman, Definition 3.3, p. 46). -/
def pauliStabilizer (Q : QCode (ι → F2)) : Subgroup (Pauli ι) where
  carrier := {P | ∀ ψ ∈ Q, Pauli.toMatrix P *ᵥ ψ = ψ}
  mul_mem' := by
    intro P P' hP hP' ψ hψ
    rw [map_mul, ← Matrix.mulVec_mulVec, hP' ψ hψ, hP ψ hψ]
  one_mem' := by
    intro ψ _
    rw [map_one, Matrix.one_mulVec]
  inv_mem' := by
    intro P hP ψ hψ
    have h : Pauli.toMatrix P⁻¹ *ᵥ (Pauli.toMatrix P *ᵥ ψ) = ψ := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rwa [hP ψ hψ] at h

theorem mem_pauliStabilizer {Q : QCode (ι → F2)} {P : Pauli ι} :
    P ∈ pauliStabilizer Q ↔ ∀ ψ ∈ Q, Pauli.toMatrix P *ᵥ ψ = ψ :=
  Iff.rfl

/-- A subspace is fixed by its stabilizer. -/
theorem le_fixedSpace_pauliStabilizer (Q : QCode (ι → F2)) :
    Q ≤ Pauli.fixedSpace (pauliStabilizer Q : Set (Pauli ι)) :=
  fun ψ hψ _ hP => hP ψ hψ

/-- The stabilizer of a subspace contains `-1` exactly when the subspace is zero; otherwise it
is an Abelian group (Gottesman, Proposition 3.1, p. 46).

**Book erratum:** the book states that the stabilizer of any subspace is Abelian and does not
contain `-1`. For the zero subspace it is the whole Pauli group. -/
theorem neg_one_mem_pauliStabilizer_iff {Q : QCode (ι → F2)} :
    (-1 : Pauli ι) ∈ pauliStabilizer Q ↔ Q = ⊥ := by
  constructor
  · intro h
    exact eq_bot_iff.2 ((le_fixedSpace_pauliStabilizer Q).trans
      (Pauli.fixedSpace_eq_bot_of_neg_one_mem h).le)
  · rintro rfl ψ hψ
    rw [(Submodule.mem_bot ℂ).1 hψ, Matrix.mulVec_zero]

/-- The stabilizer of a nonzero subspace, as a stabilizer (Gottesman, Proposition 3.1, p. 46). -/
def stabCode (Q : QCode (ι → F2)) (hQ : Q ≠ ⊥) : StabCode ι :=
  ⟨pauliStabilizer Q, fun h => hQ (neg_one_mem_pauliStabilizer_iff.1 h)⟩

@[simp] theorem mem_stabCode {Q : QCode (ι → F2)} {hQ : Q ≠ ⊥} {P : Pauli ι} :
    P ∈ stabCode Q hQ ↔ ∀ ψ ∈ Q, Pauli.toMatrix P *ᵥ ψ = ψ :=
  Iff.rfl

end QCode

namespace StabCode

open Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The code space `T(S)` of a stabilizer: the states fixed by every element of `S`
(Gottesman, Definition 3.4, p. 46). -/
def codeSpace (S : StabCode ι) : QCode (ι → F2) :=
  fixedSpace (S : Set (Pauli ι))

theorem mem_codeSpace {S : StabCode ι} {ψ : (ι → F2) → ℂ} :
    ψ ∈ S.codeSpace ↔ ∀ P ∈ S, toMatrix P *ᵥ ψ = ψ :=
  Iff.rfl

/-- A larger stabilizer has a smaller code space. -/
theorem codeSpace_anti {S T : StabCode ι} (h : S ≤ T) : T.codeSpace ≤ S.codeSpace :=
  fixedSpace_anti h

@[simp] theorem codeSpace_bot : (⊥ : StabCode ι).codeSpace = ⊤ := by
  refine eq_top_iff.2 fun ψ _ P hP => ?_
  rw [mem_bot.1 hP, map_one, Matrix.one_mulVec]

/-- The code space is the space of the states fixed by a generating family. -/
theorem IsGeneratedBy.codeSpace_eq {S : StabCode ι} {M : κ → Pauli ι} (h : S.IsGeneratedBy M) :
    S.codeSpace = fixedSpace (Set.range M) := by
  rw [codeSpace, ← coe_toSubgroup, ← h, fixedSpace_closure]

/-- A state is in the code space exactly when it is fixed by each generator. -/
theorem IsGeneratedBy.mem_codeSpace_iff {S : StabCode ι} {M : κ → Pauli ι}
    (h : S.IsGeneratedBy M) {ψ : (ι → F2) → ℂ} :
    ψ ∈ S.codeSpace ↔ ∀ i, toMatrix (M i) *ᵥ ψ = ψ := by
  rw [h.codeSpace_eq, mem_fixedSpace, Set.forall_mem_range]

open Classical in
/-- The average of the matrices of the elements of a stabilizer (Gottesman, eq. (3.10),
p. 48). It is the orthogonal projector onto the code space, see `projector_eq_projMatrix`. -/
noncomputable def projector (S : StabCode ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  (Nat.card S : ℂ)⁻¹ • ∑ P ∈ Finset.univ.filter (· ∈ S), toMatrix P

private theorem eq_projMatrix_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Submodule ℂ (n → ℂ)} {P : Matrix n n ℂ} (hH : P.IsHermitian)
    (hmem : ∀ ψ, P *ᵥ ψ ∈ Q) (hfix : ∀ ψ ∈ Q, P *ᵥ ψ = ψ) :
    P = Q.projMatrix := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun φ => ?_
  simp only [Matrix.mulVecLin_apply]
  refine eq_of_forall_star_dotProduct_eq (hmem φ) (Q.projMatrix_mulVec_mem φ) fun ψ hψ => ?_
  rw [Matrix.star_dotProduct_mulVec, hH.eq, hfix ψ hψ, Q.star_dotProduct_projMatrix_mulVec hψ]

/-- The average of the elements of a stabilizer is the orthogonal projector onto its code space
(Gottesman, eq. (3.10), p. 48). -/
theorem projector_eq_projMatrix (S : StabCode ι) : S.projector = S.codeSpace.projMatrix := by
  classical
  have hcard_eq : (Finset.univ.filter (· ∈ S)).card = Nat.card S := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_ne : (Nat.card S : ℂ) ≠ 0 := by
    rw [S.card_eq]
    exact_mod_cast (pow_pos two_pos S.rank).ne'
  refine eq_projMatrix_of_isHermitian ?_ ?_ ?_
  · rw [projector, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hstar : star ((Nat.card S : ℂ)⁻¹) = (Nat.card S : ℂ)⁻¹ := by simp
    rw [hstar]
    refine congrArg _ (Finset.sum_congr rfl fun P hP => ?_)
    exact (isHermitian_toMatrix_iff.2 (S.isHermitian (Finset.mem_filter.1 hP).2)).eq
  · intro ψ Q hQ
    have hmul : toMatrix Q * S.projector = S.projector := by
      rw [projector, Matrix.mul_smul, Matrix.mul_sum]
      congr 1
      refine Finset.sum_bij (fun P _ => Q * P) ?_ ?_ ?_ ?_
      · intro P hP
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mul_mem hQ (Finset.mem_filter.1 hP).2⟩
      · intro P₁ _ P₂ _ h
        exact mul_left_cancel h
      · intro R hR
        refine ⟨Q⁻¹ * R, Finset.mem_filter.2
          ⟨Finset.mem_univ _, mul_mem (inv_mem hQ) (Finset.mem_filter.1 hR).2⟩, ?_⟩
        simp
      · intro P _
        rw [map_mul]
    rw [Matrix.mulVec_mulVec, hmul]
  · intro ψ hψ
    rw [projector, Matrix.smul_mulVec, Matrix.sum_mulVec]
    have hsum : ∑ P ∈ Finset.univ.filter (· ∈ S), toMatrix P *ᵥ ψ = (Nat.card S : ℂ) • ψ := by
      calc ∑ P ∈ Finset.univ.filter (· ∈ S), toMatrix P *ᵥ ψ
          = ∑ _P ∈ Finset.univ.filter (· ∈ S), ψ :=
            Finset.sum_congr rfl fun P hP => hψ P (Finset.mem_filter.1 hP).2
        _ = (Finset.univ.filter (· ∈ S)).card • ψ := Finset.sum_const _
        _ = (Nat.card S : ℂ) • ψ := by rw [hcard_eq, Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]

/-- The projector onto the code space is the product of the projectors `(1 + M i) / 2` over a
generating family (Gottesman, eq. (3.9), p. 48). The family need not be independent. -/
theorem IsGeneratedBy.projector_eq_prod {S : StabCode ι} {r : ℕ} {M : Fin r → Pauli ι}
    (h : S.IsGeneratedBy M) :
    S.projector = (List.ofFn fun i => (2 : ℂ)⁻¹ • (1 + toMatrix (M i))).prod := by
  let A : Fin r → Matrix (ι → F2) (ι → F2) ℂ := fun i => (2 : ℂ)⁻¹ • (1 + toMatrix (M i))
  have hMi_herm : ∀ i, (toMatrix (M i)).IsHermitian :=
    fun i => isHermitian_toMatrix_iff.2 (h.isHermitian i)
  have hMi_sq : ∀ i, toMatrix (M i) * toMatrix (M i) = 1 :=
    fun i => toMatrix_mul_self_of_isHermitian (h.isHermitian i)
  have hMi_comm : ∀ i j, Commute (toMatrix (M i)) (toMatrix (M j)) :=
    fun i j => GenPauli.toMatrix_commute phaseChar (h.commute i j)
  have hA_herm : ∀ i, (A i).IsHermitian := fun i => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, (hMi_herm i).eq]
    simp [A]
  have hMA_comm : ∀ i j, Commute (toMatrix (M i)) (A j) := fun i j => by
    simp only [A, Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, (hMi_comm i j).eq]
  have hA_comm : ∀ i j, Commute (A i) (A j) := fun i j => by
    dsimp only [A]
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    refine congrArg _ (congrArg _ ?_)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, (hMi_comm i j).eq]
    abel
  have hMA_eq : ∀ i, toMatrix (M i) * A i = A i := fun i => by
    simp only [A, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hMi_sq i, add_comm]
  have isHermitian_prod : ∀ L : List (Matrix (ι → F2) (ι → F2) ℂ),
      (∀ B ∈ L, B.IsHermitian) → (∀ B ∈ L, ∀ C ∈ L, Commute B C) → L.prod.IsHermitian := by
    intro L
    induction L with
    | nil => intros; exact Matrix.isHermitian_one
    | cons B L ih =>
      intro hH hC
      rw [List.prod_cons, Matrix.IsHermitian, Matrix.conjTranspose_mul,
        (ih (fun C hCL => hH C (List.mem_cons_of_mem B hCL))
          (fun C hCL D hDL =>
            hC C (List.mem_cons_of_mem B hCL) D (List.mem_cons_of_mem B hDL))).eq,
        (hH B List.mem_cons_self).eq]
      exact (Commute.list_prod_right L B fun C hCL =>
        hC B List.mem_cons_self C (List.mem_cons_of_mem B hCL)).eq.symm
  have mul_prod_eq : ∀ (X : Matrix (ι → F2) (ι → F2) ℂ) (L : List (Matrix (ι → F2) (ι → F2) ℂ)),
      (∀ B ∈ L, Commute X B) → (∃ B ∈ L, X * B = B) → X * L.prod = L.prod := by
    intro X L
    induction L with
    | nil => rintro _ ⟨_, hmem, _⟩; cases hmem
    | cons C L ih =>
      rintro hC ⟨B, hBL, hXB⟩
      rw [List.prod_cons]
      rcases List.mem_cons.1 hBL with rfl | hB
      · rw [← Matrix.mul_assoc, hXB]
      · rw [← Matrix.mul_assoc, (hC C List.mem_cons_self).eq, Matrix.mul_assoc,
          ih (fun D hDL => hC D (List.mem_cons_of_mem C hDL)) ⟨B, hB, hXB⟩]
  have prod_mulVec_eq : ∀ (L : List (Matrix (ι → F2) (ι → F2) ℂ)) (ψ : (ι → F2) → ℂ),
      (∀ B ∈ L, B *ᵥ ψ = ψ) → L.prod *ᵥ ψ = ψ := by
    intro L ψ
    induction L with
    | nil => intro _; exact Matrix.one_mulVec ψ
    | cons B L ih =>
      intro hB
      rw [List.prod_cons, ← Matrix.mulVec_mulVec,
        ih (fun C hCL => hB C (List.mem_cons_of_mem B hCL)), hB B List.mem_cons_self]
  rw [S.projector_eq_projMatrix]
  refine (eq_projMatrix_of_isHermitian ?_ ?_ ?_).symm
  · refine isHermitian_prod _ ?_ ?_
    · intro B hB
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hB
      exact hA_herm i
    · intro B hB C hC
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hB
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hC
      exact hA_comm i j
  · intro ψ
    rw [h.mem_codeSpace_iff]
    intro i
    rw [Matrix.mulVec_mulVec]
    congr 1
    refine mul_prod_eq _ _ ?_ ⟨A i, List.mem_ofFn.2 ⟨i, rfl⟩, hMA_eq i⟩
    intro B hB
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hB
    exact hMA_comm i j
  · intro ψ hψ
    refine prod_mulVec_eq _ ψ fun B hB => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hB
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      h.mem_codeSpace_iff.1 hψ i]
    ext x
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring

/-- The dimension of the code space times the number of elements of the stabilizer is `2 ^ n`
(Gottesman, Proposition 3.3, p. 48, without subtraction). -/
theorem finrank_codeSpace_mul_card (S : StabCode ι) :
    finrank ℂ S.codeSpace * Nat.card S = 2 ^ Fintype.card ι := by
  classical
  have htr := congrArg Matrix.trace S.projector_eq_projMatrix
  rw [Submodule.trace_projMatrix, projector, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    at htr
  have hsum : ∑ P ∈ Finset.univ.filter (· ∈ S), (toMatrix P).trace =
      (2 : ℂ) ^ Fintype.card ι := by
    rw [Finset.sum_eq_single (1 : Pauli ι)]
    · rw [map_one, Matrix.trace_one, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    · intro P hP hP1
      rw [Pauli.trace_toMatrix, ite_eq_right]
      intro h0
      exact hP1 (S.eq_one_of_toSymp_eq_zero (Finset.mem_filter.1 hP).2 h0)
    · intro h1
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, one_mem S⟩) h1
  rw [hsum] at htr
  have hcard_ne : (Nat.card S : ℂ) ≠ 0 := by
    rw [S.card_eq]
    exact_mod_cast (pow_pos two_pos S.rank).ne'
  have hmul : (finrank ℂ S.codeSpace : ℂ) * (Nat.card S : ℂ) = (2 : ℂ) ^ Fintype.card ι := by
    rw [← htr, mul_comm ((Nat.card S : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hcard_ne, mul_one]
  exact_mod_cast hmul

/-- The code space of a stabilizer on `n` qubits with `r` independent generators has dimension
`2 ^ k`, where `r + k = n` (Gottesman, Proposition 3.3, p. 48). -/
theorem finrank_codeSpace (S : StabCode ι) : finrank ℂ S.codeSpace = 2 ^ S.numLogical := by
  have h := S.finrank_codeSpace_mul_card
  rw [S.card_eq, ← S.rank_add_numLogical, pow_add, mul_comm (finrank ℂ S.codeSpace)] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos two_pos _) h

/-- The code space of a stabilizer is not zero. -/
theorem codeSpace_ne_bot (S : StabCode ι) : S.codeSpace ≠ ⊥ := by
  intro h
  have h1 := S.finrank_codeSpace
  rw [h, finrank_bot] at h1
  exact (pow_pos two_pos _).ne h1

/-- The code space is one-dimensional, a stabilizer state, exactly when no qubit is encoded
(Gottesman, Definition 3.6, p. 49). -/
theorem finrank_codeSpace_eq_one_iff (S : StabCode ι) :
    finrank ℂ S.codeSpace = 1 ↔ S.numLogical = 0 := by
  rw [S.finrank_codeSpace, Nat.pow_eq_one]
  exact ⟨fun h => h.resolve_left (by decide), Or.inr⟩

/-- A stabilizer is the group of all Pauli operators that fix its code space: `S(T(S)) = S`
(Gottesman, Proposition 3.2, p. 47).

**Book erratum:** the proof in the book treats an operator `N` outside `S` by finding a state
of the code space that it moves, and overlooks the operators `-M` and `± i M` with `M` in `S`
and the case of a full set of `n` generators. The statement is correct. -/
theorem pauliStabilizer_codeSpace (S : StabCode ι) :
    QCode.pauliStabilizer S.codeSpace = S.toSubgroup := by
  let S' : StabCode ι := QCode.stabCode S.codeSpace S.codeSpace_ne_bot
  have hle : S ≤ S' := fun P hP ψ hψ => hψ P hP
  have hcs : S'.codeSpace = S.codeSpace :=
    le_antisymm (codeSpace_anti hle) (QCode.le_fixedSpace_pauliStabilizer S.codeSpace)
  have hnum : S'.numLogical = S.numLogical :=
    Nat.pow_right_injective le_rfl (by
      dsimp only
      rw [← finrank_codeSpace, ← finrank_codeSpace, hcs])
  have hrank : S.rank = S'.rank := by
    have h1 := S.rank_add_numLogical
    have h2 := S'.rank_add_numLogical
    omega
  have hhat : S.hat = S'.hat := Submodule.eq_of_le_of_finrank_eq (hat_mono hle) hrank
  exact (congrArg toSubgroup (eq_of_le_of_hat_le hle hhat.ge)).symm

/-- A stabilizer is determined by its code space. -/
theorem codeSpace_injective :
    Function.Injective (codeSpace : StabCode ι → QCode (ι → F2)) := fun S T h =>
  toSubgroup_injective (by rw [← pauliStabilizer_codeSpace S, h, pauliStabilizer_codeSpace])

/-- Relabelling the qubits of a stabilizer relabels the configurations of its code space
(Gottesman, Definition 2.8, p. 42). -/
theorem codeSpace_reindex {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (e : ι ≃ κ')
    (S : StabCode ι) :
    (S.reindex e).codeSpace =
      S.codeSpace.map (LinearMap.funLeft ℂ ℂ fun x : κ' → F2 => x ∘ e) := by
  let e' : (κ' → F2) ≃ (ι → F2) :=
    { toFun := (· ∘ e)
      invFun := (· ∘ e.symm)
      left_inv := fun x => funext fun k => by simp
      right_inv := fun y => funext fun i => by simp }
  have hmul : ∀ (P : Pauli ι) (ψ : (κ' → F2) → ℂ) (x : κ' → F2),
      (toMatrix (GenPauli.reindex e P) *ᵥ ψ) x = (toMatrix P *ᵥ (ψ ∘ e'.symm)) (e' x) := by
    intro P ψ x
    rw [GenPauli.toMatrix_reindex]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    refine Fintype.sum_equiv e' _ _ fun s => ?_
    change toMatrix P (e' x) (e' s) * ψ s = toMatrix P (e' x) (e' s) * ψ (e'.symm (e' s))
    rw [e'.symm_apply_apply]
  ext ψ
  simp only [mem_codeSpace, Submodule.mem_map]
  constructor
  · intro hψ
    refine ⟨ψ ∘ e'.symm, fun P hP => funext fun y => ?_, funext fun x => ?_⟩
    · have h1 := congrFun (hψ (GenPauli.reindex e P) ⟨P, hP, rfl⟩) (e'.symm y)
      rw [hmul, e'.apply_symm_apply] at h1
      exact h1
    · change (ψ ∘ e'.symm) (e' x) = ψ x
      simp [Function.comp]
  · rintro ⟨φ, hφ, rfl⟩ Q hQ
    obtain ⟨P, hP, rfl⟩ := hQ
    ext x
    have hcomp : ((fun x => φ (x ∘ e)) ∘ e'.symm) = φ := funext fun y => by
      change φ (e' (e'.symm y)) = φ y
      rw [e'.apply_symm_apply]
    change (toMatrix (GenPauli.reindex e P) *ᵥ fun x => φ (x ∘ e)) x = φ (e' x)
    rw [hmul, hcomp]
    exact congrFun (hφ P hP) (e' x)

end StabCode

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A subspace of the space of `n` qubits is a stabilizer code when it is the code space of a
stabilizer (Gottesman, Definition 3.5, p. 47).

**Book ambiguity:** the book defines a stabilizer code as a subspace `T` with `T = T(S(T))`.
The zero subspace satisfies this equation although its stabilizer contains `-1`; it is excluded
here, see `isStabilizerCode_iff`. -/
def IsStabilizerCode (Q : QCode (ι → F2)) : Prop :=
  ∃ S : StabCode ι, S.codeSpace = Q

/-- A subspace is a stabilizer code exactly when it is nonzero and equal to the space fixed by
its own stabilizer (Gottesman, Definition 3.5, p. 47). -/
theorem isStabilizerCode_iff {Q : QCode (ι → F2)} :
    IsStabilizerCode Q ↔
      Q ≠ ⊥ ∧ Pauli.fixedSpace (pauliStabilizer Q : Set (Pauli ι)) = Q := by
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨S.codeSpace_ne_bot, ?_⟩
    rw [S.pauliStabilizer_codeSpace]
    rfl
  · rintro ⟨hQ, hfix⟩
    exact ⟨stabCode Q hQ, hfix⟩

end QCode
