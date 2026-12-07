/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Clifford.Encoding
import FTQCSkel.Clifford.Matrix.Gates
import FTQCSkel.Stabilizer.Hilbert.CodeSpace

/-!
# Clifford operations and Pauli measurements on stabilizer codes

The stabilizer formalism against the matrix semantics. The code space of a set of Pauli
operators is `Pauli.fixedSpace` and that of a stabilizer is `StabCode.codeSpace`, both from
`FTQCSkel.Stabilizer.Hilbert.CodeSpace`. A Clifford unitary maps the code space of
a stabilizer onto the code space of the image stabilizer (Procedure 6.3). The measurement of a
Hermitian Pauli operator that does not commute with the stabilizer has two outcomes of
probability `1/2`, and each outcome maps the code space onto the code space of the stabilizer
given by the rule of Theorem 6.6, with the logical operators transformed by the same rule.
Putting the steps together gives the Gottesman-Knill theorem: the stabilizer simulation
`StabCircuit.sim` of an adaptive circuit computes the probability of every sequence of
measurement outcomes and a stabilizer of the final state.

The Gottesman-Knill theorem is stated as the correctness of the simulation. The simulation
manipulates only Pauli operators: `n` generators, each a string of `2n + 2` bits, updated by
the rules `StabFrame.map` and `StabFrame.measure`. The running time `O(n^2 m)` of the book is
not formalized.

Source: Gottesman, Sections 6.2.2 and 6.2.3.

## Main definitions

* `Pauli.measProj P b`: the projection `(1 + (-1)^b P) / 2` of the measurement of `P`.
* `StabCircuit.branchOp C bs`: the operator applied by the adaptive circuit `C` to the state
  when the measurement outcomes are `bs`.

## Main statements

* `Pauli.map_fixedSpace_of_forall_mul_eq`, `Clifford.map_fixedSpace`, `Clifford.map_codeSpace`:
  Procedure 6.3.
* `Pauli.map_measProj_fixedSpace`, `Pauli.star_measProj_mulVec`,
  `StabFrame.IsValid.measProj_mul_logX_mulVec`: Theorem 6.6.
* `StabCircuit.sim_spec`: Theorem 6.7 (Gottesman-Knill).
-/

open Matrix

namespace Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Clifford operations on code spaces -/

-- SKEL unit=clifford.matrix.stabilizer size=S route=`U ψ` is fixed by `toMatrix (φ P)` when `ψ`
--   is fixed by `toMatrix P`, by `h`; conversely, for `χ` fixed by all `toMatrix (φ P)`, the
--   vector `Uᴴ χ` is fixed by all `toMatrix P` (multiply `h` by `Uᴴ` on both sides) and
--   `U (Uᴴ χ) = χ`
/-- A unitary that conjugates the matrix of every Pauli operator `P` to the matrix of `φ P`
maps the code space of a set `S` of Pauli operators onto the code space of the image `φ '' S`
(Gottesman, Procedure 6.3, p. 95: the output state lies in the stabilizer code with generators
`U(N_j)`). -/
theorem map_fixedSpace_of_forall_mul_eq {U : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → F2) ℂ) (φ : PauliAut ι)
    (h : ∀ P : Pauli ι, U * toMatrix P = toMatrix (φ P) * U) (S : Set (Pauli ι)) :
    (fixedSpace S).map U.mulVecLin = fixedSpace (φ '' S) := by
  sorry

end Pauli

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- SKEL unit=clifford.matrix.stabilizer size=S route=`Pauli.map_fixedSpace_of_forall_mul_eq` with
--   `φ = conjAut U`; the hypothesis from `toMatrix_conjAut` and unitarity
/-- A Clifford unitary maps the code space of a set `S` of Pauli operators onto the code space
of its image under conjugation (Gottesman, Procedure 6.3, p. 95). -/
theorem map_fixedSpace (U : Clifford ι) (S : Set (Pauli ι)) :
    (fixedSpace S).map
        ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ).mulVecLin =
      fixedSpace (conjAut U '' S) := by
  sorry

/-- A Clifford unitary maps the code space of a stabilizer onto the code space of the image
stabilizer (Gottesman, Procedure 6.3, p. 95). -/
theorem map_codeSpace (U : Clifford ι) (S : StabCode ι) :
    S.codeSpace.map
        ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ).mulVecLin =
      (S.mapAut (conjAut U)).codeSpace :=
  map_fixedSpace U (S : Set (Pauli ι))

end Clifford

/-! ### Measurement of a Pauli operator -/

namespace Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The projection onto the eigenspace of the Hermitian Pauli operator `P` with eigenvalue
`(-1)^b`: the operator applied to the state when the measurement of `P` has outcome `(-1)^b`
(Gottesman, eq. (6.61), p. 96). -/
noncomputable def measProj (P : Pauli ι) (b : F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  (1 / 2 : ℂ) • (1 + toMatrix (signed b P))

-- SKEL unit=clifford.matrix.stabilizer size=S route=`toMatrix (signed b P) *ᵥ ψ = ψ` by
--   `mem_fixedSpace`; then `(1/2) • (ψ + ψ) = ψ`
/-- If `(-1)^b P` is in the stabilizer of the state, the measurement of `P` gives the outcome
`(-1)^b` with certainty and does not change the state (Gottesman, Procedure 6.4, p. 99,
step (c)). -/
theorem measProj_mulVec_of_mem {S : Set (Pauli ι)} {P : Pauli ι} {b : F2}
    (h : signed b P ∈ S) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace S) :
    measProj P b *ᵥ ψ = ψ := by
  sorry

-- SKEL unit=clifford.matrix.stabilizer size=S route=`signed b P = -signed (b + 1) P`
--   (`signed_add_one`, `neg_neg`), `toMatrix_neg`; so `toMatrix (signed b P) *ᵥ ψ = -ψ`
/-- If `-(-1)^b P` is in the stabilizer of the state, the outcome `(-1)^b` does not occur
(Gottesman, Procedure 6.4, p. 99, step (c)). -/
theorem measProj_mulVec_of_neg_mem {S : Set (Pauli ι)} {P : Pauli ι} {b : F2}
    (h : signed (b + 1) P ∈ S) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace S) :
    measProj P b *ᵥ ψ = 0 := by
  sorry

-- SKEL unit=clifford.matrix.stabilizer size=M route=`Π = measProj P b` is a Hermitian idempotent
--   because `signed b P` is Hermitian (`toMatrix_mul_self_of_isHermitian`,
--   `isHermitian_toMatrix_iff`), so the left side is `star ψ ⬝ᵥ Π *ᵥ ψ
--   = (1/2) (star ψ ⬝ᵥ ψ ± star ψ ⬝ᵥ toMatrix P *ᵥ ψ)`. The last term vanishes: with `M ψ = ψ`
--   and `M P = - P M` (`Pauli.commute_or_mul_eq_neg_mul`), unitarity of `toMatrix M` gives
--   `⟨ψ, P ψ⟩ = ⟨M ψ, P M ψ⟩ = -⟨M ψ, M P ψ⟩ = -⟨ψ, P ψ⟩`
/-- When some element of the stabilizer of the state does not commute with the measured
Hermitian Pauli operator `P`, each of the two outcomes has probability `1/2` (Gottesman,
Section 6.2.3, p. 96). -/
theorem star_measProj_mulVec {S : Set (Pauli ι)} {P : Pauli ι} (hP : P.IsHermitian)
    (h : ∃ M ∈ S, ¬ Commute M P) (b : F2) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace S) :
    star (measProj P b *ᵥ ψ) ⬝ᵥ (measProj P b *ᵥ ψ) = (1 / 2 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  sorry

-- SKEL unit=clifford.matrix.stabilizer size=S route=by `fixedSpace_closure` check the
--   generators of `measureSubgroup`: `toMatrix (signed b P) * measProj P b = measProj P b`
--   (Hermitian, squares to one); an `N ∈ S` commuting with `P` commutes with `measProj P b`
--   and fixes `ψ`
/-- After the measurement of a Hermitian Pauli operator `P` with outcome `(-1)^b` on a state
stabilized by `S`, the state is stabilized by `(-1)^b P` and by the elements of `S` commuting
with `P` (Gottesman, Section 6.2.3, p. 97). -/
theorem measProj_mulVec_mem {S : Subgroup (Pauli ι)} {P : Pauli ι} (hP : P.IsHermitian)
    (b : F2) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace (S : Set (Pauli ι))) :
    measProj P b *ᵥ ψ ∈ fixedSpace (measureSubgroup S P b : Set (Pauli ι)) := by
  sorry

-- SKEL unit=clifford.matrix.stabilizer size=M route=`≤` is `measProj_mulVec_mem`. `≥`: for `χ`
--   in the right side put `ψ = χ + toMatrix M *ᵥ χ`. It is fixed by `M` (`M * M = 1` since
--   `-1 ∉ S`) and by the elements of `S` commuting with `P` (`S` is abelian), hence by `S`
--   (every element of `S` is `N` or `M * N` with `N` commuting with `P`). And
--   `measProj P b * toMatrix M = toMatrix M * measProj P (b + 1)` with
--   `measProj P (b + 1) *ᵥ χ = 0`, so `measProj P b *ᵥ ψ = χ`
/-- For a stabilizer `S`, a Hermitian Pauli operator `P` and an element of `S` not commuting
with `P`: the projection of the outcome `(-1)^b` maps the code space of `S` onto the code space
of the stabilizer `Pauli.measureSubgroup S P b`. With `Pauli.star_measProj_mulVec`, which says
that `√2` times the projection preserves inner products on the code space, this is the
statement that no information about the encoded state is lost or gained (Gottesman, Theorem
6.6, pp. 97-98, step 4, and the discussion after Corollary 6.5). -/
theorem map_measProj_fixedSpace {S : Subgroup (Pauli ι)} (hS : (-1 : Pauli ι) ∉ S)
    {P : Pauli ι} (hP : P.IsHermitian) (h : ∃ M ∈ S, ¬ Commute M P) (b : F2) :
    (fixedSpace (S : Set (Pauli ι))).map (measProj P b).mulVecLin =
      fixedSpace (measureSubgroup S P b : Set (Pauli ι)) := by
  sorry

end Pauli

namespace StabFrame

open Pauli

variable {ι ρ κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ρ]

-- SKEL unit=clifford.matrix.stabilizer size=S route=if `logX j` commutes with `P` it commutes
--   with `measProj P b` and the new operator is the old one. Otherwise the new operator is
--   `logX j * gen i₀`, which commutes with `P`, and `toMatrix (gen i₀) *ᵥ ψ = ψ`:
--   `Π X̄ ψ = Π X̄ M ψ = (X̄ M) Π ψ`
/-- The logical `X` operators after the measurement, given by the rule of Theorem 6.6, act on
the state after the measurement as the old ones acted before it: `Π X̄_j ψ = X̄'_j Π ψ` for
`ψ` in the code space (Gottesman, Theorem 6.6, p. 98, step 6). -/
theorem IsValid.measProj_mul_logX_mulVec {F : StabFrame ι ρ κ} (hF : F.IsValid) {P : Pauli ι}
    (hP : P.IsHermitian) {i₀ : ρ} (h : ¬ Commute (F.gen i₀) P) (b : F2) (j : κ)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace (F.stabilizer : Set (Pauli ι))) :
    measProj P b *ᵥ (toMatrix (F.logX j) *ᵥ ψ) =
      toMatrix ((F.measure P i₀ b).logX j) *ᵥ (measProj P b *ᵥ ψ) := by
  sorry

-- SKEL unit=clifford.matrix.stabilizer size=S route=as `measProj_mul_logX_mulVec`
/-- The logical `Z` operators after the measurement, given by the rule of Theorem 6.6, act on
the state after the measurement as the old ones acted before it (Gottesman, Theorem 6.6,
p. 98, step 5). -/
theorem IsValid.measProj_mul_logZ_mulVec {F : StabFrame ι ρ κ} (hF : F.IsValid) {P : Pauli ι}
    (hP : P.IsHermitian) {i₀ : ρ} (h : ¬ Commute (F.gen i₀) P) (b : F2) (j : κ)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace (F.stabilizer : Set (Pauli ι))) :
    measProj P b *ᵥ (toMatrix (F.logZ j) *ᵥ ψ) =
      toMatrix ((F.measure P i₀ b).logZ j) *ᵥ (measProj P b *ᵥ ψ) := by
  sorry

end StabFrame

/-! ### The Gottesman-Knill theorem -/

namespace StabCircuit

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator applied to the state by an adaptive stabilizer circuit when the measurement
outcomes are the list `bs`: the product of the gate matrices and of the projections of the
outcomes along the branch selected by `bs`. It is zero when `bs` is not exactly the list of
outcomes of a branch. The probability of the outcomes `bs` on the unit vector `ψ` is the squared
norm of `branchOp C bs *ᵥ ψ`, and that vector is the unnormalized final state. -/
noncomputable def branchOp : StabCircuit ι → List F2 → Matrix (ι → F2) (ι → F2) ℂ
  | done, [] => 1
  | done, _ :: _ => 0
  | gate g next, bs => branchOp next bs * g.toMatrix
  | measure _ _, [] => 0
  | measure P next, b :: bs => branchOp (next b) bs * measProj P b

-- SKEL unit=clifford.matrix.stabilizer size=M route=induction on the circuit, generalizing
--   `S`, `bs`, `ψ`, `w`, `S'`. Gate: `CliffordGate.toMatrix_mul_toMatrix` and
--   `Pauli.map_fixedSpace_of_forall_mul_eq` put `g.toMatrix *ᵥ ψ` in the code space of the image
--   (`Subgroup.coe_map`), and a unitary preserves `star ψ ⬝ᵥ ψ`. Measurement, by the cases of
--   `sim`: `measProj_mulVec_of_mem` (state unchanged), `measProj_mulVec_of_neg_mem` (zero
--   vector, `w = 0`), and `measProj_mulVec_mem` with `star_measProj_mulVec` (the factor `1/2`;
--   `Option.map_eq_some_iff`). No hypothesis on `S` is needed: if `-1 ∈ S` then `ψ = 0`
/-- **The Gottesman-Knill theorem**, as correctness of the stabilizer simulation. Let `C` be an
adaptive circuit of Clifford gates and measurements of Hermitian Pauli operators, `S` a subgroup
of the Pauli group and `ψ` a vector fixed by `S`. If the simulation `StabCircuit.sim` of the
branch with outcomes `bs` returns the probability `w` and the group `S'`, then the unnormalized
final state `branchOp C bs *ᵥ ψ` of that branch has squared norm `w ⟨ψ, ψ⟩` and is fixed by
`S'`. For a stabilizer state (`S` of size `2^n`) the simulation always returns a result
(`StabCircuit.isSome_sim`), so the outcome distribution and the final stabilizer state of every
such circuit are computed by manipulating Pauli operators (Gottesman, Theorem 6.7, p. 99).

**Book ambiguity:** the book states that "there is an efficient classical simulation of the
circuit", without defining simulation or efficiency. This statement is the correctness of the
simulation of Procedure 6.4; its cost is not formalized. -/
theorem sim_spec (C : StabCircuit ι) (hC : C.MeasHermitian) (S : Subgroup (Pauli ι))
    (bs : List F2) {w : ℚ} {S' : Subgroup (Pauli ι)} (h : C.sim S bs = some (w, S'))
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace (S : Set (Pauli ι))) :
    star (branchOp C bs *ᵥ ψ) ⬝ᵥ (branchOp C bs *ᵥ ψ) = (w : ℂ) * (star ψ ⬝ᵥ ψ) ∧
      branchOp C bs *ᵥ ψ ∈ fixedSpace (S' : Set (Pauli ι)) := by
  sorry

/-- The probability computed by the stabilizer simulation is the probability of the outcomes
(Gottesman, Theorem 6.7, p. 99). -/
theorem star_branchOp_mulVec (C : StabCircuit ι) (hC : C.MeasHermitian) (S : Subgroup (Pauli ι))
    (bs : List F2) {w : ℚ} {S' : Subgroup (Pauli ι)} (h : C.sim S bs = some (w, S'))
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace (S : Set (Pauli ι))) :
    star (branchOp C bs *ᵥ ψ) ⬝ᵥ (branchOp C bs *ᵥ ψ) = (w : ℂ) * (star ψ ⬝ᵥ ψ) :=
  (sim_spec C hC S bs h hψ).1

/-- The group computed by the stabilizer simulation fixes the final state (Gottesman, Theorem
6.7, p. 99). -/
theorem branchOp_mulVec_mem (C : StabCircuit ι) (hC : C.MeasHermitian) (S : Subgroup (Pauli ι))
    (bs : List F2) {w : ℚ} {S' : Subgroup (Pauli ι)} (h : C.sim S bs = some (w, S'))
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace (S : Set (Pauli ι))) :
    branchOp C bs *ᵥ ψ ∈ fixedSpace (S' : Set (Pauli ι)) :=
  (sim_spec C hC S bs h hψ).2

end StabCircuit
