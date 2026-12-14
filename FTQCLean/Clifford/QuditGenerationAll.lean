/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.QuditGeneration
import FTQCLean.Clifford.Matrix.Generation
import FTQCLean.Clifford.Matrix.Quotient
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Generation of the qudit Clifford group for every prime, including `p = 2`

`QuditClifford p ι` is the normalizer of the group `QuditPauli p ι`, whose phases are the `p`-th
roots of unity. For `p = 2` this group has only the phases `±1`, so its normalizer does not
contain the phase gate `S = diag(1, i)` (`S X S† = Y = i X Z`), and Theorem 8.9 cannot be stated
uniformly with it. This file defines the book's Clifford group `C_n(p)` for every prime `p`
without fixing the phases of the Pauli group, `BookClifford p ι`: the unitaries `U` such that
every phase-free Pauli matrix `P_v` is conjugated to a multiple of a phase-free Pauli matrix,
`U P_v U† = c P_w`. It is a group since the induced map `v ↦ w` is injective (the `P_w` are
linearly independent), hence bijective.

1. **Identification.** For odd `p`, `c` is a `p`-th root of unity because `P_v ^ p = 1`, so
   `BookClifford p ι = QuditClifford p ι` (`BookClifford.eq_quditClifford`). For `p = 2`, `c` is
   a fourth root of unity because `P_v ^ 4 = 1`, so `BookClifford 2 ι` is the qubit Clifford
   group `Clifford ι` of Definition 6.1 (`BookClifford.eq_clifford`); the qudit Pauli matrices
   over `ZMod 2` are the qubit Pauli matrices without phase (`BookClifford.matrixBasis_two_eq`).
2. **Gates.** The phase gate is `B_j` for odd `p` and `S_j = diag(1, i)` for `p = 2`
   (`BookClifford.phaseGateMatrix`). For `p = 2`, `F_j` is the Hadamard gate, `SUM_{c, t}` is
   the controlled-NOT, and `S_j = e^{iπ/4} R_{π/4}`.
3. **Theorem 8.9 for all primes.** For odd `p` the generation statement is transported from
   `QuditClifford.closure_gateSet`; for `p = 2` it follows from Theorem 6.8
   (`Clifford.exists_smul_mem_closure_gateSet`), the remaining phase being a generator.

**Book ambiguity:** Theorem 8.9 is stated for the group `C_n(p)` of Definition 8.10, the
normalizer of the Pauli group `P_n(p)`. For `p = 2` the group `P_n(2)` must contain `i` (as in
Chapter 3), not only the `p`-th roots of unity, and the phase gate must be the qubit phase gate
of Chapter 6: the quadratic phase gate `diag(ω^(x (x - 1) / 2))` used for odd `p` is the identity
for `p = 2` (`BookClifford.phaseMatrix_two_eq_one`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 8.3, Definition 8.10, Theorem 8.9; Section 6.1, Definition 6.1;
Section 6.3, Theorem 6.8.

## Main definitions

* `BookClifford.PreservesPauliLines U`: `U P_v U†` is a multiple of some `P_w` for every `v`.
* `BookClifford p ι`: the Clifford group `C_n(p)` for every prime `p`.
* `Qudit.sGate p`, `BookClifford.phaseGateMatrix j`: the phase gate (`S_j` for `p = 2`, `B_j`
  otherwise).
* `BookClifford.gateSet p ι`: the gates `F_j`, the phase gates, `SUM_{c, t}` and the global
  phases.

## Main statements

* `BookClifford.eq_quditClifford`: `C_n(p) = QuditClifford p ι` for odd `p`.
* `BookClifford.eq_clifford`: `C_n(2) = Clifford ι`.
* `BookClifford.fourierMatrix_two_eq_hadamard`, `BookClifford.sumGateMatrix_two_eq_cnot`,
  `BookClifford.phaseGateMatrix_two_eq`: the qudit gates for `p = 2` are the qubit gates.
* `BookClifford.closure_gateSet`: **Theorem 8.9** for every prime `p`.
* `BookClifford.exists_mem_mulVec`: every symplectic matrix over `ZMod p` is induced by an
  element of `C_n(p)`, for every prime `p`.
-/

open Matrix

namespace BookClifford

open QuditPauli

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Unitaries preserving the lines of Pauli matrices -/

/-- A matrix `U` preserves the lines of Pauli matrices if it conjugates every phase-free qudit
Pauli matrix `P_v` to a multiple of a phase-free qudit Pauli matrix: `U P_v U† = c P_w`. This is
membership in the normalizer of the Pauli group with all phases (Definition 8.10). -/
def PreservesPauliLines (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) : Prop :=
  ∀ v : Symp ι (ZMod p), ∃ c : ℂ, ∃ w : Symp ι (ZMod p),
    U * matrixBasis v * Uᴴ = c • matrixBasis w

/-- The phase-free Pauli matrices are unitary. -/
theorem matrixBasis_mul_conjTranspose (v : Symp ι (ZMod p)) :
    (matrixBasis v : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) * (matrixBasis v)ᴴ = 1 := by
  rw [matrixBasis_apply]
  exact Unitary.mul_star_self_of_mem (toMatrix_mem_unitaryGroup _)

/-- The multiple in `U P_v U† = c P_w` is nonzero, for unitary `U`. -/
theorem ne_zero_of_conj_eq {U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ) {v w : Symp ι (ZMod p)} {c : ℂ}
    (h : U * matrixBasis v * Uᴴ = c • matrixBasis w) : c ≠ 0 := by
  rintro rfl
  have h1 : U * matrixBasis v * Uᴴ * (U * matrixBasis v * Uᴴ)ᴴ = 1 := by
    have hU1 : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
    have hU2 : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, ← Matrix.mul_assoc (matrixBasis v),
      matrixBasis_mul_conjTranspose, Matrix.one_mul, hU1]
  rw [h, zero_smul, Matrix.zero_mul] at h1
  exact zero_ne_one h1

/-- Undoing a conjugation by a unitary: `U A U† = B` gives `A = U† B U`. -/
theorem eq_conjTranspose_mul_mul_of_conj_eq {U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ) {A B : Matrix (ι → ZMod p) (ι → ZMod p) ℂ}
    (h : U * A * Uᴴ = B) : A = Uᴴ * B * U := by
  have hU2 : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, hU2, Matrix.mul_one, ← Matrix.mul_assoc, hU2,
    Matrix.one_mul]

/-- The inverse `U†` of a unitary preserving the lines of Pauli matrices preserves them: the
induced map `v ↦ w` is injective by linear independence of the `P_w`, hence onto. -/
theorem PreservesPauliLines.conjTranspose {U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ) (h : PreservesPauliLines U) :
    PreservesPauliLines Uᴴ := by
  choose c w hcw using h
  have hc : ∀ v, c v ≠ 0 := fun v => ne_zero_of_conj_eq hU (hcw v)
  have hinj : Function.Injective w := by
    intro v v' hvv'
    have h1 := eq_conjTranspose_mul_mul_of_conj_eq hU (hcw v)
    have h2 := eq_conjTranspose_mul_mul_of_conj_eq hU (hcw v')
    rw [hvv'] at h1
    refine matrixBasis.linearIndependent.eq_of_smul_apply_eq_smul_apply (c v') (c v) v v'
      (hc v') ?_
    rw [h1, h2]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
  intro v
  obtain ⟨u, rfl⟩ := (Finite.injective_iff_surjective.mp hinj) v
  refine ⟨(c u)⁻¹, u, ?_⟩
  rw [Matrix.conjTranspose_conjTranspose, eq_conjTranspose_mul_mul_of_conj_eq hU (hcw u)]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (hc u), one_smul]

/-- Products of matrices preserving the lines of Pauli matrices preserve them. -/
theorem PreservesPauliLines.mul {U V : Matrix (ι → ZMod p) (ι → ZMod p) ℂ}
    (hU : PreservesPauliLines U) (hV : PreservesPauliLines V) : PreservesPauliLines (U * V) := by
  intro v
  obtain ⟨c, w, hw⟩ := hV v
  obtain ⟨d, u, hu⟩ := hU w
  refine ⟨c * d, u, ?_⟩
  calc U * V * matrixBasis v * (U * V)ᴴ = U * (V * matrixBasis v * Vᴴ) * Uᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (c * d) • matrixBasis u := by
        rw [hw, Matrix.mul_smul, Matrix.smul_mul, hu, smul_smul]

/-- The identity preserves the lines of Pauli matrices. -/
theorem preservesPauliLines_one :
    PreservesPauliLines (1 : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) := fun v =>
  ⟨1, v, by rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, one_smul]⟩

/-- Multiples of a matrix preserving the lines of Pauli matrices preserve them. -/
theorem PreservesPauliLines.smul {U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ}
    (h : PreservesPauliLines U) (a : ℂ) : PreservesPauliLines (a • U) := by
  intro v
  obtain ⟨c, w, hw⟩ := h v
  refine ⟨a * star a * c, w, ?_⟩
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hw,
    smul_smul, smul_smul, mul_assoc]

/-- The global phases preserve the lines of Pauli matrices. -/
theorem preservesPauliLines_smul_one (a : ℂ) :
    PreservesPauliLines (a • (1 : Matrix (ι → ZMod p) (ι → ZMod p) ℂ)) :=
  preservesPauliLines_one.smul a

end BookClifford

/-- The Clifford group `C_n(p)` on the qudits `ι` of prime dimension `p`, for every prime `p`
including `p = 2`: the unitaries `U` such that `U P_v U†` is a multiple of a Pauli matrix for
every Pauli matrix `P_v` (Gottesman, Definition 8.10, and Definition 6.1, p. 88, for
`p = 2`). The phases of the Pauli group are left free; by `BookClifford.eq_quditClifford` and
`BookClifford.eq_clifford` this is the normalizer of the Pauli group with phases `ω^k` for odd
`p` and with phases `i^k` for `p = 2`. -/
noncomputable def BookClifford (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (Matrix.unitaryGroup (ι → ZMod p) ℂ) where
  carrier := {U | BookClifford.PreservesPauliLines (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ)}
  one_mem' := BookClifford.preservesPauliLines_one
  mul_mem' hU hV := hU.mul hV
  inv_mem' {U} hU := BookClifford.PreservesPauliLines.conjTranspose U.property hU

namespace BookClifford

open QuditPauli

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Membership in `BookClifford p ι` is the preservation of the lines of Pauli matrices. -/
theorem mem_iff {U : Matrix.unitaryGroup (ι → ZMod p) ℂ} :
    U ∈ BookClifford p ι ↔ PreservesPauliLines (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) :=
  Iff.rfl

/-- Membership in `BookClifford p ι` of a unitary given by its matrix. -/
theorem mk_mem_iff {M : Matrix (ι → ZMod p) (ι → ZMod p) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ) :
    (⟨M, hM⟩ : Matrix.unitaryGroup (ι → ZMod p) ℂ) ∈ BookClifford p ι ↔ PreservesPauliLines M :=
  Iff.rfl

/-! ### Odd `p`: the group `QuditClifford p ι` -/

/-- A qudit Pauli matrix is its phase `ω^k` times the phase-free Pauli matrix of its vector. -/
theorem toMatrix_eq_smul_matrixBasis (P : QuditPauli p ι) :
    toMatrix P = phaseChar p P.phase •
      (matrixBasis P.toSymp : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) := by
  conv_lhs => rw [GenPauli.eq_scalar_mul_ofSymp P]
  rw [map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, matrixBasis_apply]

/-- Conjugation by a unitary commutes with powers: `(U A U†)^k = U A^k U†`. -/
theorem conj_pow {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) (k : ℕ) :
    (U * A * Uᴴ) ^ k = U * A ^ k * Uᴴ := by
  have hU1 : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hU2 : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hU1]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]

/-- If `A ^ k = 1`, `B ^ k = 1` and `U A U† = c B` for a unitary `U`, then `c ^ k = 1`. -/
theorem pow_eq_one_of_conj_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {U A B : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) {k : ℕ} (hA : A ^ k = 1)
    (hB : B ^ k = 1) {c : ℂ} (h : U * A * Uᴴ = c • B) : c ^ k = 1 := by
  have h' := congrArg (· ^ k) h
  simp only [conj_pow hU, hA, smul_pow, hB, Matrix.mul_one] at h'
  rw [show U * Uᴴ = 1 from Unitary.mul_star_self_of_mem hU] at h'
  exact smul_left_injective ℂ (one_ne_zero (α := Matrix n n ℂ))
    (h'.symm.trans (one_smul ℂ _).symm)

/-- Every `p`-th root of unity is a phase `ω^m`. -/
theorem exists_phaseChar_eq {c : ℂ} (hc : c ^ p = 1) : ∃ m : ZMod p, phaseChar p m = c := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨i, hi, rfl⟩ := (Complex.isPrimitiveRoot_exp p hp0).eq_pow_of_pow_eq_one hc
  refine ⟨i, ?_⟩
  rw [phaseChar_apply_eq_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hi]

/-- For odd `p`, the phase-free Pauli matrices satisfy `P_v ^ p = 1`. -/
theorem matrixBasis_pow_eq_one (hp : Odd p) (v : Symp ι (ZMod p)) :
    (matrixBasis v : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) ^ p = 1 := by
  rw [matrixBasis_apply, ← map_pow, pow_eq_one hp, map_one]

/-- The normalizer `QuditClifford p ι` of the Pauli group with phases `ω^k` is contained in
`C_n(p)`, for every prime `p`. -/
theorem quditClifford_le : QuditClifford p ι ≤ BookClifford p ι := by
  intro U hU v
  obtain ⟨Q, hQ⟩ := QuditClifford.mem_iff.1 hU (GenPauli.ofSymp v)
  exact ⟨phaseChar p Q.phase, Q.toSymp, by
    rw [matrixBasis_apply, hQ, toMatrix_eq_smul_matrixBasis]⟩

/-- For an odd prime `p`, the Clifford group `C_n(p)` of Definition 8.10 is `QuditClifford p ι`:
a unitary conjugating every Pauli matrix to a multiple of a Pauli matrix conjugates it to a
Pauli matrix with phase `ω^k`, since the multiple is a `p`-th root of unity. -/
theorem eq_quditClifford (hp : Odd p) : BookClifford p ι = QuditClifford p ι := by
  refine le_antisymm (fun U h => QuditClifford.mem_iff.2 fun P => ?_) quditClifford_le
  obtain ⟨c, w, hw⟩ := h P.toSymp
  have hc : c ^ p = 1 := pow_eq_one_of_conj_eq U.property (matrixBasis_pow_eq_one hp _)
    (matrixBasis_pow_eq_one hp w) hw
  obtain ⟨m, rfl⟩ := exists_phaseChar_eq hc
  refine ⟨GenPauli.scalar (P.phase + m) * GenPauli.ofSymp w, ?_⟩
  rw [toMatrix_eq_smul_matrixBasis P, Matrix.mul_smul, Matrix.smul_mul, hw, map_mul,
    toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, ← matrixBasis_apply, smul_smul,
    AddChar.map_add_eq_mul]

/-! ### `p = 2`: the qubit Clifford group -/

/-- For `p = 2` the phase character is the sign: `ω^a = (-1)^a`. -/
theorem phaseChar_two_apply (a : ZMod 2) : phaseChar 2 a = (-1) ^ a.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp
  · rw [phaseChar_apply, show (1 : ZMod 2).val = 1 from rfl, pow_one, Nat.cast_one,
      Nat.cast_two, show 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]

/-- For `p = 2` the phase-free qudit Pauli matrices are the phase-free qubit Pauli matrices
`X^x Z^z` of Chapter 3. -/
theorem matrixBasis_two_eq (v : Symp ι (ZMod 2)) :
    (matrixBasis v : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
      Pauli.toMatrix (GenPauli.ofSymp v : Pauli ι) := by
  ext t s
  rw [matrixBasis_apply, QuditPauli.toMatrix_apply, Pauli.toMatrix_apply]
  simp [phaseChar_two_apply]

/-- A qubit Pauli matrix is its phase `i^k` times the phase-free Pauli matrix of its vector. -/
theorem pauli_toMatrix_eq_smul_matrixBasis (P : Pauli ι) :
    Pauli.toMatrix P = Pauli.phaseChar P.phase •
      (matrixBasis P.toSymp : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
  conv_lhs => rw [GenPauli.eq_scalar_mul_ofSymp P]
  rw [map_mul, GenPauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, matrixBasis_two_eq]

/-- Every fourth root of unity is a qubit phase `i^k`. -/
theorem exists_pauli_phaseChar_eq {c : ℂ} (hc : c ^ 4 = 1) :
    ∃ k : ZMod 4, Pauli.phaseChar k = c := by
  obtain ⟨i, hi, rfl⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one hc
  refine ⟨i, ?_⟩
  rw [Pauli.phaseChar_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hi]

/-- For `p = 2`, the phase-free Pauli matrices satisfy `P_v ^ 4 = 1`. -/
theorem matrixBasis_two_pow_four (v : Symp ι (ZMod 2)) :
    (matrixBasis v : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) ^ 4 = 1 := by
  rw [matrixBasis_two_eq, ← map_pow, Pauli.pow_four, map_one]

/-- For `p = 2`, the Clifford group `C_n(2)` is the qubit Clifford group of Definition 6.1, the
normalizer of the Pauli group with phases `i^k`: the multiple in `U P_v U† = c P_w` is a fourth
root of unity. -/
theorem eq_clifford : BookClifford 2 ι = Clifford ι := by
  ext U
  rw [mem_iff, Clifford.mem_iff]
  constructor
  · intro h P
    obtain ⟨c, w, hw⟩ := h P.toSymp
    have hc : c ^ 4 = 1 := pow_eq_one_of_conj_eq U.property (matrixBasis_two_pow_four _)
      (matrixBasis_two_pow_four w) hw
    obtain ⟨k, rfl⟩ := exists_pauli_phaseChar_eq hc
    refine ⟨GenPauli.scalar (P.phase + k) * GenPauli.ofSymp w, ?_⟩
    rw [pauli_toMatrix_eq_smul_matrixBasis P, Matrix.mul_smul, Matrix.smul_mul, hw, map_mul,
      GenPauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, ← matrixBasis_two_eq,
      smul_smul, AddChar.map_add_eq_mul]
  · intro h v
    obtain ⟨Q, hQ⟩ := h (GenPauli.ofSymp v)
    refine ⟨Pauli.phaseChar Q.phase, Q.toSymp, ?_⟩
    rw [matrixBasis_two_eq, hQ, pauli_toMatrix_eq_smul_matrixBasis]

end BookClifford

/-! ### The gates -/

namespace Qudit

/-- The phase gate `S = diag(i^x)` on one qudit; for `p = 2` it is the qubit phase gate
`diag(1, i) = e^{iπ/4} R_{π/4}` (Gottesman, eq. (6.8), p. 89, up to the phase). -/
noncomputable def sGate (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.diagonal fun a : ZMod p => Complex.I ^ a.val

end Qudit

namespace BookClifford

open QuditPauli QuditClifford

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The phase gate of Theorem 8.9 on the qudit `j`: `S_j = diag(1, i)` for `p = 2`, and the
quadratic phase gate `B_j` (Gottesman, eq. (8.86)) for odd `p`. -/
noncomputable def phaseGateMatrix (j : ι) : Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  if p = 2 then Qudit.onSite j (Qudit.sGate p) else phaseMatrix j

/-- For odd `p` the phase gate is `B_j`. -/
theorem phaseGateMatrix_of_ne_two (hp : p ≠ 2) (j : ι) :
    phaseGateMatrix (p := p) j = phaseMatrix j := by
  simp only [phaseGateMatrix, hp, ↓reduceIte]

/-- For `p = 2` the phase gate is `S_j`. -/
theorem phaseGateMatrix_two (j : ι) :
    phaseGateMatrix (p := 2) j = Qudit.onSite j (Qudit.sGate 2) := by
  simp only [phaseGateMatrix, ↓reduceIte]

/-- For `p = 2`, the quadratic phase gate `diag(ω^(2⁻¹ x (x - 1)))` is the identity (with
`2⁻¹ = 0` in `ZMod 2`; also `x (x - 1) / 2 = 0` for `x ∈ {0, 1}`), so it cannot serve as the
phase gate. -/
theorem phaseMatrix_two_eq_one (j : ι) : phaseMatrix (p := 2) j = 1 := by
  have h : Qudit.phase 2 = 1 := by
    rw [Qudit.phase, show (2 : ZMod 2) = 0 from rfl, _root_.inv_zero]
    simp only [zero_mul, AddChar.map_zero_eq_one, Matrix.diagonal_one]
  rw [phaseMatrix, h, Qudit.onSite_one]

/-- For `p = 2`, the one-qudit Fourier matrix is the Hadamard matrix. -/
theorem fourier_two_eq_hadamard : Qudit.fourier 2 = Qubit.hadamard := by
  ext y x
  rw [Qudit.fourier, Qubit.hadamard, Matrix.smul_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.of_apply, phaseChar_two_apply, Nat.cast_ofNat]
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rfl

/-- For `p = 2`, the Fourier gate `F_j` is the Hadamard gate `H_j` (Gottesman, eq. (8.75)
against eq. (6.5)). -/
theorem fourierMatrix_two_eq_hadamard (j : ι) :
    fourierMatrix (p := 2) j = Clifford.hadamard j := by
  rw [fourierMatrix, fourier_two_eq_hadamard, Clifford.hadamard, Qubit.onSite_eq_piKronecker]
  rfl

/-- For `p = 2`, the gate `SUM_{c, t}` is the controlled-NOT with control `c` and target `t`
(Gottesman, eq. (8.78) against eq. (6.11)). -/
theorem sumGateMatrix_two_eq_cnot (c t : ι) (h : c ≠ t) :
    sumGateMatrix (p := 2) c t h = Clifford.cnot c t :=
  rfl

/-- `S = e^{iπ/4} R_{π/4}` on one qubit. -/
theorem sGate_two_eq :
    Qudit.sGate 2 = Complex.exp (Real.pi / 4 * Complex.I) • Qubit.rot (Real.pi / 4) := by
  rw [Qudit.sGate, Qubit.rot, ← Matrix.diagonal_smul]
  congr 1
  funext a
  rw [Pi.smul_apply, smul_eq_mul, ← Complex.exp_add]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rw [show (0 : ZMod 2).val = 0 from rfl]
    push_cast
    ring_nf
    simp
  · rw [show (1 : ZMod 2).val = 1 from rfl,
      show (Real.pi / 4 * Complex.I + (-1 : ℂ) ^ (1 + 1) * ((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
        = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp

/-- For `p = 2`, the phase gate is `S_j = e^{iπ/4} R_{π/4}` with the book's phase gate
`R_{π/4}` of eq. (6.8). -/
theorem phaseGateMatrix_two_eq (j : ι) :
    phaseGateMatrix (p := 2) j =
      Complex.exp (Real.pi / 4 * Complex.I) • Clifford.phaseGate j := by
  rw [phaseGateMatrix_two, sGate_two_eq, Clifford.phaseGate, Clifford.rot,
    Qubit.onSite_eq_piKronecker]
  exact Matrix.piKronecker_update_smul_eq_smul _ j _ _

/-- The Fourier gate preserves the lines of Pauli matrices. -/
theorem preservesPauliLines_fourierMatrix (j : ι) :
    PreservesPauliLines (fourierMatrix (p := p) j) :=
  (mk_mem_iff _).1 (quditClifford_le (fourierMatrix_mem_quditClifford j).fst)

/-- The gate `SUM_{c, t}` preserves the lines of Pauli matrices. -/
theorem preservesPauliLines_sumGateMatrix (c t : ι) (h : c ≠ t) :
    PreservesPauliLines (sumGateMatrix (p := p) c t h) :=
  (mk_mem_iff _).1 (quditClifford_le (sumGateMatrix_mem_quditClifford c t h).fst)

/-- The phase gate preserves the lines of Pauli matrices. -/
theorem preservesPauliLines_phaseGateMatrix (j : ι) :
    PreservesPauliLines (phaseGateMatrix (p := p) j) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [phaseGateMatrix_two_eq]
    refine PreservesPauliLines.smul ?_ _
    have hmem : (⟨Clifford.phaseGate j, Clifford.rot_mem_unitaryGroup _ j⟩ :
        Matrix.unitaryGroup (ι → ZMod 2) ℂ) ∈ BookClifford 2 ι := by
      rw [eq_clifford]
      exact Clifford.closure_gateSet_le (Subgroup.subset_closure (Or.inr (Or.inl ⟨j, rfl⟩)))
    exact (mk_mem_iff _).1 hmem
  · have hp : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
    rw [phaseGateMatrix_of_ne_two hp2]
    exact (mk_mem_iff _).1 (quditClifford_le (phaseMatrix_mem_quditClifford hp j).fst)

/-- The phase gate is unitary. -/
theorem phaseGateMatrix_mem_unitaryGroup (j : ι) :
    phaseGateMatrix (p := p) j ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [phaseGateMatrix_two_eq]
    refine Unitary.smul_mem_of_mem ?_ (Clifford.rot_mem_unitaryGroup _ j)
    have h : star (Complex.exp (Real.pi / 4 * Complex.I)) *
        Complex.exp (Real.pi / 4 * Complex.I) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_div₀,
        Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring_nf
      exact Complex.exp_zero
    exact Unitary.mem_iff.2 ⟨h, by rw [mul_comm]; exact h⟩
  · rw [phaseGateMatrix_of_ne_two hp2]
    exact phaseMatrix_mem_unitaryGroup j

variable (p ι) in
/-- The generators of Theorem 8.9 for every prime `p`: the Fourier gates `F_j`, the phase gates
(`S_j` for `p = 2`, `B_j` for odd `p`), the gates `SUM_{c, t}` and the global phases. -/
noncomputable def gateSet : Set (Matrix.unitaryGroup (ι → ZMod p) ℂ) :=
  {V | (∃ j, (V : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) = fourierMatrix j) ∨
    (∃ j, (V : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) = phaseGateMatrix j) ∨
    (∃ c t : ι, ∃ h : c ≠ t,
      (V : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) = sumGateMatrix c t h) ∨
    ∃ c : ℂ, (V : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) = c • 1}

/-- The generators are in the Clifford group `C_n(p)`. -/
theorem gateSet_subset : gateSet p ι ⊆ BookClifford p ι := by
  rintro V (⟨j, hV⟩ | ⟨j, hV⟩ | ⟨c, t, h, hV⟩ | ⟨c, hV⟩) <;>
    rw [SetLike.mem_coe, mem_iff, hV]
  · exact preservesPauliLines_fourierMatrix j
  · exact preservesPauliLines_phaseGateMatrix j
  · exact preservesPauliLines_sumGateMatrix c t h
  · exact preservesPauliLines_smul_one c

/-- A unitary that is a multiple of an element of the group generated by the gates is in that
group: the multiple is a global phase. -/
theorem mem_closure_of_eq_smul {V W : Matrix.unitaryGroup (ι → ZMod p) ℂ} {c : ℂ}
    (h : (V : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) =
      c • (W : Matrix (ι → ZMod p) (ι → ZMod p) ℂ))
    (hW : W ∈ Subgroup.closure (gateSet p ι)) : V ∈ Subgroup.closure (gateSet p ι) := by
  have hVW : V * W⁻¹ ∈ gateSet p ι := Or.inr (Or.inr (Or.inr ⟨c, by
    rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val, h, Matrix.smul_mul,
      Unitary.mul_star_self_of_mem W.property]⟩))
  simpa using mul_mem (Subgroup.subset_closure hVW) hW

/-- Theorem 8.9 for odd `p`, transported from `QuditClifford.closure_gateSet`. -/
theorem le_closure_gateSet_of_odd (hp : Odd p) :
    BookClifford p ι ≤ Subgroup.closure (gateSet p ι) := by
  intro U hU
  rw [eq_quditClifford hp] at hU
  have h1 : (⟨U, hU⟩ : QuditClifford p ι) ∈ Subgroup.closure (QuditClifford.gateSet hp) := by
    rw [QuditClifford.closure_gateSet hp]
    exact Subgroup.mem_top _
  have h2 := Subgroup.mem_map_of_mem (QuditClifford p ι).subtype h1
  rw [MonoidHom.map_closure] at h2
  refine Subgroup.closure_mono ?_ h2
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ Odd 2) hp
  rintro _ ⟨V, (((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨c, t, h, rfl⟩) | ⟨c, hc⟩), rfl⟩
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr (Or.inl ⟨j, (phaseGateMatrix_of_ne_two hp2 j).symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, t, h, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c, hc⟩))

/-- Theorem 8.9 for `p = 2`, from Theorem 6.8: `H_j = F_j`, `CNOT = SUM` and
`R_{π/4} = e^{-iπ/4} S_j`, and the phase left over by Theorem 6.8 is a generator. -/
theorem le_closure_gateSet_two : BookClifford 2 ι ≤ Subgroup.closure (gateSet 2 ι) := by
  intro U hU
  rw [eq_clifford] at hU
  obtain ⟨c, V, hV, hUV⟩ := Clifford.exists_smul_mem_closure_gateSet ⟨U, hU⟩
  refine mem_closure_of_eq_smul hUV ((Subgroup.closure_le _).2 ?_ hV)
  rintro W (⟨j, hW⟩ | ⟨j, hW⟩ | ⟨c, t, hct, hW⟩)
  · exact Subgroup.subset_closure (Or.inl ⟨j, hW.trans (fourierMatrix_two_eq_hadamard j).symm⟩)
  · let S : Matrix.unitaryGroup (ι → ZMod 2) ℂ :=
      ⟨phaseGateMatrix j, phaseGateMatrix_mem_unitaryGroup j⟩
    refine mem_closure_of_eq_smul (W := S) (c := Complex.exp (-(Real.pi / 4 * Complex.I))) ?_
      (Subgroup.subset_closure (Or.inr (Or.inl ⟨j, rfl⟩)))
    change (W : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = _ • phaseGateMatrix j
    rw [hW, phaseGateMatrix_two_eq, smul_smul, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_smul]
  · exact Subgroup.subset_closure (Or.inr (Or.inr (Or.inl ⟨c, t, hct, hW⟩)))

/-- **Gottesman Theorem 8.9** (Section 8.3, p. 139), for every prime `p` including `p = 2`: the
Fourier gates `F`, the phase gates (`B` for odd `p`, `S = diag(1, i)` for `p = 2`) and the gates
`SUM`, together with the global phases, generate the Clifford group `C_n(p)`. -/
theorem closure_gateSet : Subgroup.closure (gateSet p ι) = BookClifford p ι := by
  refine le_antisymm ((Subgroup.closure_le _).2 gateSet_subset) ?_
  by_cases hp2 : p = 2
  · subst hp2
    exact le_closure_gateSet_two
  · exact le_closure_gateSet_of_odd ((Fact.out : p.Prime).odd_of_ne_two hp2)

/-! ### Every symplectic matrix is induced by a Clifford unitary -/

/-- For odd `p`, every symplectic matrix `A` over `ZMod p` is induced by an element `U` of
`C_n(p)`: `U P_v U† ∝ P_{A v}`. -/
theorem exists_mem_mulVec_of_odd (hp : Odd p) (A : Matrix.symplecticGroup ι (ZMod p)) :
    ∃ U ∈ BookClifford p ι, ∀ v : Symp ι (ZMod p), ∃ c : ℂ,
      (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) * matrixBasis v *
        (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ)ᴴ =
        c • matrixBasis ((A : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod p)) *ᵥ v) := by
  obtain ⟨U, hU⟩ := QuditClifford.toSympHom_surjective (ι := ι) hp A
  refine ⟨U, quditClifford_le U.property,
    fun v => ⟨phaseChar p (conjAut U (GenPauli.ofSymp v)).phase, ?_⟩⟩
  rw [matrixBasis_apply, ← toMatrix_conjAut, toMatrix_eq_smul_matrixBasis, ← hU]
  change _ = _ • matrixBasis ((conjAut U).symplecticMatrix *ᵥ v)
  rw [QuditPauliAut.symplecticMatrix_mulVec]

/-- For `p = 2`, every binary symplectic matrix `A` is induced by an element `U` of `C_n(2)`
(Theorem 6.3): `U P_v U† ∝ P_{A v}`. -/
theorem exists_mem_mulVec_two (A : Matrix.symplecticGroup ι (ZMod 2)) :
    ∃ U ∈ BookClifford 2 ι, ∀ v : Symp ι (ZMod 2), ∃ c : ℂ,
      (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) * matrixBasis v *
        (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ᴴ =
        c • matrixBasis ((A : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod 2)) *ᵥ v) := by
  obtain ⟨U, hU⟩ := Clifford.toSymplectic_surjective (ι := ι) A
  have hU2 : (U : Matrix.unitaryGroup (ι → ZMod 2) ℂ) ∈ BookClifford 2 ι := by
    rw [eq_clifford]
    exact U.property
  refine ⟨U, hU2, fun v => ⟨Pauli.phaseChar (Clifford.conjAut U (GenPauli.ofSymp v)).phase, ?_⟩⟩
  rw [matrixBasis_two_eq, ← Clifford.toMatrix_conjAut, pauli_toMatrix_eq_smul_matrixBasis, ← hU]
  change _ = _ • matrixBasis ((Clifford.conjAut U).symplecticMatrix *ᵥ v)
  rw [PauliAut.symplecticMatrix_mulVec]

/-- For every prime `p`, every symplectic matrix `A` over `ZMod p` is induced by an element `U`
of the Clifford group `C_n(p)`: `U P_v U†` is a multiple of `P_{A v}` for every `v` (Gottesman,
Section 8.3, p. 138, and Theorem 6.3 for `p = 2`). -/
theorem exists_mem_mulVec (A : Matrix.symplecticGroup ι (ZMod p)) :
    ∃ U ∈ BookClifford p ι, ∀ v : Symp ι (ZMod p), ∃ c : ℂ,
      (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) * matrixBasis v *
        (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ)ᴴ =
        c • matrixBasis ((A : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod p)) *ᵥ v) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact exists_mem_mulVec_two A
  · exact exists_mem_mulVec_of_odd ((Fact.out : p.Prime).odd_of_ne_two hp2) A

end BookClifford
