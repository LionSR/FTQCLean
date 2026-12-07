/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.EuclideanBridge
import FTQCLean.Pauli.Matrix.Qubit
import FTQCLean.Pauli.Matrix.Tensor
import FTQCLean.Quantum.Code.Basic
import FTQCSkel.Stabilizer.Generators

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

-- SKEL unit=stab.codespace size=S route=`fixedSpace_anti` one way; conversely the Pauli
--   operators fixing a given state form a subgroup, so `Subgroup.closure_le` applies
/-- A state fixed by a set of Pauli operators is fixed by the subgroup they generate
(Gottesman, Section 3.3, p. 47). -/
theorem fixedSpace_closure (T : Set (Pauli ι)) :
    fixedSpace (Subgroup.closure T : Set (Pauli ι)) = fixedSpace T := by
  sorry

-- SKEL unit=stab.codespace size=S route=`toMatrix_neg` and `map_one` give `-ψ = ψ`, so
--   `ψ = 0` (`self_eq_neg`)
/-- No nonzero state is fixed by `-1` (Gottesman, Proposition 3.1, p. 46). -/
theorem fixedSpace_eq_bot_of_neg_one_mem {T : Set (Pauli ι)} (h : (-1 : Pauli ι) ∈ T) :
    fixedSpace T = ⊥ := by
  sorry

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

-- SKEL unit=stab.codespace size=S route=if `-1` fixes `ψ` then `ψ = 0` as in
--   `Pauli.fixedSpace_eq_bot_of_neg_one_mem`; the zero subspace is fixed by everything
/-- The stabilizer of a subspace contains `-1` exactly when the subspace is zero; otherwise it
is an Abelian group (Gottesman, Proposition 3.1, p. 46).

**Book erratum:** the book states that the stabilizer of any subspace is Abelian and does not
contain `-1`. For the zero subspace it is the whole Pauli group. -/
theorem neg_one_mem_pauliStabilizer_iff {Q : QCode (ι → F2)} :
    (-1 : Pauli ι) ∈ pauliStabilizer Q ↔ Q = ⊥ := by
  sorry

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

-- SKEL unit=stab.codespace size=M route=the average `Π` is Hermitian (`S.isHermitian`,
--   `isHermitian_toMatrix_iff`), satisfies `toMatrix P * Π = Π` for `P ∈ S` (reindex the sum
--   by left multiplication), hence `Π * Π = Π` and its range is in the code space, and fixes
--   the code space; conclude with `Submodule.projMatrix_eq_mul_conjTranspose` or by uniqueness
--   of the orthogonal projector with a given range (`Submodule.range_projMatrix`)
/-- The average of the elements of a stabilizer is the orthogonal projector onto its code space
(Gottesman, eq. (3.10), p. 48). -/
theorem projector_eq_projMatrix (S : StabCode ι) : S.projector = S.codeSpace.projMatrix := by
  sorry

-- SKEL unit=stab.codespace size=M route=each factor `(1 + M i) / 2` is the orthogonal
--   projector onto the states fixed by `M i`; the factors commute, so the product is a
--   Hermitian idempotent whose range is the intersection, the code space
--   (`IsGeneratedBy.mem_codeSpace_iff`); compare with `projector_eq_projMatrix`
/-- The projector onto the code space is the product of the projectors `(1 + M i) / 2` over a
generating family (Gottesman, eq. (3.9), p. 48). The family need not be independent. -/
theorem IsGeneratedBy.projector_eq_prod {S : StabCode ι} {r : ℕ} {M : Fin r → Pauli ι}
    (h : S.IsGeneratedBy M) :
    S.projector = (List.ofFn fun i => (2 : ℂ)⁻¹ • (1 + toMatrix (M i))).prod := by
  sorry

-- SKEL unit=stab.codespace size=M route=take the trace of `projector_eq_projMatrix`:
--   `Submodule.trace_projMatrix` on one side; on the other `Pauli.trace_toMatrix` kills every
--   element of `S` except `1` (`eq_one_of_toSymp_eq_zero`), whose trace is `2 ^ n`
/-- The dimension of the code space times the number of elements of the stabilizer is `2 ^ n`
(Gottesman, Proposition 3.3, p. 48, without subtraction). -/
theorem finrank_codeSpace_mul_card (S : StabCode ι) :
    finrank ℂ S.codeSpace * Nat.card S = 2 ^ Fintype.card ι := by
  sorry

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

-- SKEL unit=stab.codespace size=M route=let `S' = QCode.stabCode S.codeSpace`; then `S ≤ S'`
--   and `S.codeSpace ≤ S'.codeSpace` (`QCode.le_fixedSpace_pauliStabilizer`), so by
--   `finrank_codeSpace_mul_card` for both, `Nat.card S' ≤ Nat.card S`, hence `S' = S`
/-- A stabilizer is the group of all Pauli operators that fix its code space: `S(T(S)) = S`
(Gottesman, Proposition 3.2, p. 47).

**Book erratum:** the proof in the book treats an operator `N` outside `S` by finding a state
of the code space that it moves, and overlooks the operators `-M` and `± i M` with `M` in `S`
and the case of a full set of `n` generators. The statement is correct. -/
theorem pauliStabilizer_codeSpace (S : StabCode ι) :
    QCode.pauliStabilizer S.codeSpace = S.toSubgroup := by
  sorry

/-- A stabilizer is determined by its code space. -/
theorem codeSpace_injective :
    Function.Injective (codeSpace : StabCode ι → QCode (ι → F2)) := fun S T h =>
  toSubgroup_injective (by rw [← pauliStabilizer_codeSpace S, h, pauliStabilizer_codeSpace])

-- SKEL unit=stab.codespace size=S route=`GenPauli.toMatrix_reindex`: the matrix of the
--   relabelled operator is the matrix of the operator in the relabelled basis
/-- Relabelling the qubits of a stabilizer relabels the configurations of its code space
(Gottesman, Definition 2.8, p. 42). -/
theorem codeSpace_reindex {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (e : ι ≃ κ')
    (S : StabCode ι) :
    (S.reindex e).codeSpace =
      S.codeSpace.map (LinearMap.funLeft ℂ ℂ fun x : κ' → F2 => x ∘ e) := by
  sorry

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

-- SKEL unit=stab.codespace size=S route=one way `StabCode.codeSpace_ne_bot` and
--   `StabCode.pauliStabilizer_codeSpace`; conversely the stabilizer `stabCode Q hQ` has code
--   space `fixedSpace (pauliStabilizer Q)`
/-- A subspace is a stabilizer code exactly when it is nonzero and equal to the space fixed by
its own stabilizer (Gottesman, Definition 3.5, p. 47). -/
theorem isStabilizerCode_iff {Q : QCode (ι → F2)} :
    IsStabilizerCode Q ↔
      Q ≠ ⊥ ∧ Pauli.fixedSpace (pauliStabilizer Q : Set (Pauli ι)) = Q := by
  sorry

end QCode
