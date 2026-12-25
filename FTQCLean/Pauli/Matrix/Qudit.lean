/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Qudit
import FTQCLean.Pauli.Matrix.Qubit
import FTQCLean.Pauli.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.FieldTheory.Finite.Trace

/-!
# The matrices of the qudit Pauli groups

The qudit Pauli groups of `FTQCLean.Pauli.Qudit` act on the functions on configurations through
`GenPauli.toMatrix`, with the phase `k : ZMod d` going to `ω^k` for `ω = exp (2 π i / d)`:

* `QuditPauli.toMatrix`: `ω^k X^x Z^z` sends `|s⟩` to `ω^(k + z · s) |s + x⟩`; on one qudit
  `X |j⟩ = |j + 1⟩` and `Z |j⟩ = ω^j |j⟩` (Gottesman, eqs. (8.4), (8.5)).
* `FieldPauli.toMatrix`: the same over a finite field `F` of characteristic `p`, with
  `Z^η |s⟩ = ω^(tr (η s)) |s⟩` (Gottesman, eqs. (8.32)-(8.35)).
* `EvenFieldPauli.toMatrix`: over a finite field of characteristic two, with the phase `i^k`.

The generic bridge theorems need the character of the phases to be injective and its composite
with the commutation map to be primitive. For `ZMod d` these are properties of
`ZMod.stdAddChar` for every `d ≠ 0`; for a finite field they follow from the nondegeneracy of
the trace form. They are discharged here once, so the bridge theorems below carry no hypotheses.

Source: Gottesman, Section 8.1 (Definition 8.1, eqs. (8.4)-(8.7), Proposition 8.1,
Definition 8.3, eqs. (8.32)-(8.39)).

## Main definitions

* `QuditPauli.phaseChar`: the character `k ↦ exp (2 π i k / d)` of `ZMod d`.
* `QuditPauli.toMatrix`, `FieldPauli.toMatrix`, `EvenFieldPauli.toMatrix`: the representations.

## Main statements

* `QuditPauli.isPrimitive_phaseChar`, `FieldPauli.isPrimitive_phaseChar_trace`,
  `EvenFieldPauli.isPrimitive_phaseChar_trace`: primitivity of the commutation characters.
* `QuditPauli.toMatrix_X_mulVec_single`, `QuditPauli.toMatrix_Z_mulVec_single`: the action of
  the generators on basis vectors.
* `QuditPauli.toMatrix_injective`, `FieldPauli.toMatrix_injective`,
  `EvenFieldPauli.toMatrix_injective`: the representations are faithful.
* `QuditPauli.trace_toMatrix`, `FieldPauli.trace_toMatrix`: the traces.
-/

/-- For an odd prime `p`, `2` is nonzero in `ZMod p`. -/
theorem ZMod.two_ne_zero_of_odd {p : ℕ} [Fact p.Prime] (hp : Odd p) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; rintro rfl; exact absurd hp (by decide))

open Matrix

namespace QuditPauli

section PhaseChar

variable (d : ℕ) [NeZero d]

/-- The character `k ↦ ω^k` of the phases `ZMod d`, with `ω = exp (2 π i / d)` (Gottesman,
p. 126). -/
noncomputable def phaseChar : AddChar (ZMod d) ℂ := ZMod.stdAddChar

/-- The value of the phase character: `ω^k = exp (2 π i k / d)`. -/
theorem phaseChar_apply (k : ZMod d) :
    phaseChar d k = Complex.exp (2 * Real.pi * Complex.I * k.val / d) :=
  ZMod.toCircle_apply k

/-- The phase character at `k` is the `k`-th power of `ω = exp (2 π i / d)`. -/
theorem phaseChar_apply_eq_pow (k : ZMod d) :
    phaseChar d k = Complex.exp (2 * Real.pi * Complex.I / d) ^ k.val := by
  rw [phaseChar_apply, ← Complex.exp_natCast_mul]
  ring_nf

/-- Distinct phases go to distinct complex numbers. -/
theorem phaseChar_injective : Function.Injective (phaseChar d) :=
  ZMod.injective_stdAddChar

/-- The phase character is primitive, for every `d ≠ 0`; in particular for `d` prime. -/
theorem isPrimitive_phaseChar : (phaseChar d).IsPrimitive :=
  ZMod.isPrimitive_stdAddChar d

/-- The commutation character of `QuditPauli d`, the phase character composed with the identity,
is primitive. -/
theorem isPrimitive_phaseChar_id :
    ((phaseChar d).compAddMonoidHom (AddMonoidHom.id (ZMod d))).IsPrimitive :=
  isPrimitive_phaseChar d

end PhaseChar

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix representation of the qudit Pauli group on the functions on configurations
`ι → ZMod d`: `ω^k X^x Z^z` sends `|s⟩` to `ω^(k + z · s) |s + x⟩` (Gottesman, eq. (8.4),
p. 126). -/
noncomputable abbrev toMatrix : QuditPauli d ι →* Matrix (ι → ZMod d) (ι → ZMod d) ℂ :=
  GenPauli.toMatrix (phaseChar d)

/-- The entries of the matrix of a qudit Pauli operator. -/
theorem toMatrix_apply (P : QuditPauli d ι) (t s : ι → ZMod d) :
    toMatrix P t s = if t = s + P.x then phaseChar d P.phase * phaseChar d (P.z ⬝ᵥ s) else 0 :=
  GenPauli.toMatrix_apply _ P t s

/-- The action on basis vectors: `ω^k X^x Z^z |s⟩ = ω^(k + z · s) |s + x⟩` (Gottesman,
eq. (8.4), p. 126). -/
theorem toMatrix_mulVec_single (P : QuditPauli d ι) (s : ι → ZMod d) :
    toMatrix P *ᵥ Pi.single s 1 =
      (phaseChar d P.phase * phaseChar d (P.z ⬝ᵥ s)) • Pi.single (s + P.x) 1 :=
  GenPauli.toMatrix_mulVec_single _ P s

/-- `X` at the site `j` adds one to the value at `j`: `X |s⟩ = |s + e_j⟩` (Gottesman, eq. (8.5),
p. 126). -/
theorem toMatrix_X_mulVec_single (j : ι) (s : ι → ZMod d) :
    toMatrix (GenPauli.X j : QuditPauli d ι) *ᵥ Pi.single s 1 =
      Pi.single (s + Pi.single j 1) 1 := by
  rw [toMatrix_mulVec_single]
  simp

/-- `Z` at the site `j` multiplies by `ω` to the power of the value at `j`:
`Z |s⟩ = ω^(s j) |s⟩` (Gottesman, eq. (8.5), p. 126). -/
theorem toMatrix_Z_mulVec_single (j : ι) (s : ι → ZMod d) :
    toMatrix (GenPauli.Z j : QuditPauli d ι) *ᵥ Pi.single s 1 =
      phaseChar d (s j) • Pi.single s 1 := by
  rw [toMatrix_mulVec_single]
  simp [single_dotProduct]

/-- The entries of `X` at the site `j`. -/
theorem toMatrix_X_apply (j : ι) (t s : ι → ZMod d) :
    toMatrix (GenPauli.X j : QuditPauli d ι) t s = if t = s + Pi.single j 1 then 1 else 0 := by
  rw [toMatrix_apply]
  simp

/-- The entries of `Z` at the site `j`. -/
theorem toMatrix_Z_apply (j : ι) (t s : ι → ZMod d) :
    toMatrix (GenPauli.Z j : QuditPauli d ι) t s = if t = s then phaseChar d (s j) else 0 := by
  rw [toMatrix_apply]
  simp [single_dotProduct]

/-- The phase `ω^k` goes to the scalar matrix `ω^k`. -/
theorem toMatrix_scalar (k : ZMod d) :
    toMatrix (GenPauli.scalar k : QuditPauli d ι) =
      phaseChar d k • (1 : Matrix (ι → ZMod d) (ι → ZMod d) ℂ) :=
  GenPauli.toMatrix_scalar _ k

/-- The adjoint of the matrix of a qudit Pauli operator is the matrix of its inverse. -/
theorem conjTranspose_toMatrix (P : QuditPauli d ι) : (toMatrix P)ᴴ = toMatrix P⁻¹ :=
  GenPauli.conjTranspose_toMatrix _ P

/-- The matrices of qudit Pauli operators are unitary (Gottesman, p. 126). -/
theorem toMatrix_mem_unitaryGroup (P : QuditPauli d ι) :
    toMatrix P ∈ Matrix.unitaryGroup (ι → ZMod d) ℂ :=
  GenPauli.toMatrix_mem_unitaryGroup _ P

/-- The representation of the qudit Pauli group is faithful. -/
theorem toMatrix_injective : Function.Injective (toMatrix : QuditPauli d ι → _) :=
  GenPauli.toMatrix_injective _ (phaseChar_injective d) (isPrimitive_phaseChar_id d)

/-- The matrix of a qudit Pauli operator is a multiple of the identity exactly when the operator
is a phase. -/
theorem toMatrix_eq_smul_one_iff {P : QuditPauli d ι} :
    (∃ c : ℂ, toMatrix P = c • (1 : Matrix (ι → ZMod d) (ι → ZMod d) ℂ)) ↔ P.toSymp = 0 :=
  GenPauli.toMatrix_eq_smul_one_iff _ (isPrimitive_phaseChar_id d)

/-- Two qudit Pauli matrices commute exactly when the symplectic form of their vectors vanishes
(Gottesman, Proposition 8.1, p. 127). -/
theorem toMatrix_mul_eq_iff {P Q : QuditPauli d ι} :
    toMatrix P * toMatrix Q = toMatrix Q * toMatrix P ↔ Symp.form P.toSymp Q.toSymp = 0 := by
  rw [← map_mul, ← map_mul, toMatrix_injective.eq_iff]
  exact commute_iff

/-- The trace of a qudit Pauli matrix is zero unless the operator is a phase `ω^k`, in which case
it is `d^n ω^k`. -/
theorem trace_toMatrix (P : QuditPauli d ι) :
    (toMatrix P).trace =
      if P.toSymp = 0 then (d : ℂ) ^ Fintype.card ι * phaseChar d P.phase else 0 := by
  rw [GenPauli.trace_toMatrix _ (isPrimitive_phaseChar_id d), ZMod.card]

/-- The qudit Pauli matrices without phase, one for each symplectic vector, as a basis of the
matrix algebra on the configurations. -/
noncomputable def matrixBasis :
    Module.Basis (Symp ι (ZMod d)) ℂ (Matrix (ι → ZMod d) (ι → ZMod d) ℂ) :=
  GenPauli.matrixBasis (φ := AddMonoidHom.id (ZMod d)) (phaseChar d) (isPrimitive_phaseChar_id d)

/-- The basis vector at `v` is the qudit Pauli matrix without phase of `v`. -/
@[simp] theorem matrixBasis_apply (v : Symp ι (ZMod d)) :
    matrixBasis v = toMatrix (GenPauli.ofSymp v : QuditPauli d ι) :=
  GenPauli.matrixBasis_apply _ _ v

end QuditPauli

namespace FieldPauli

section PhaseChar

variable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F] [Algebra (ZMod p) F]

/-- The commutation character `a ↦ ω^(tr a)` of a finite field `F` of characteristic `p` is
primitive, by the nondegeneracy of the trace form (Gottesman, p. 129). -/
theorem isPrimitive_phaseChar_trace :
    ((QuditPauli.phaseChar p).compAddMonoidHom
      (Algebra.trace (ZMod p) F).toAddMonoidHom).IsPrimitive := by
  intro a ha h
  obtain ⟨b, hb⟩ : ∃ b, Algebra.trace (ZMod p) F (a * b) ≠ 0 := by
    by_contra! hf
    exact ha ((traceForm_nondegenerate (ZMod p) F).1 a fun b => by
      rw [Algebra.traceForm_apply]
      exact hf b)
  apply hb
  have := DFunLike.congr_fun h b
  rw [AddChar.mulShift_apply, AddChar.compAddMonoidHom_apply, one_apply,
    ← AddChar.map_zero_eq_one (QuditPauli.phaseChar p)] at this
  exact QuditPauli.phaseChar_injective p this

end PhaseChar

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix representation of the Pauli group over a finite field `F` of characteristic `p`
on the functions on configurations `ι → F`: `ω^k X^x Z^z` sends `|s⟩` to
`ω^(k + tr (z · s)) |s + x⟩` (Gottesman, eqs. (8.32)-(8.35), p. 128). -/
noncomputable abbrev toMatrix : FieldPauli p F ι →* Matrix (ι → F) (ι → F) ℂ :=
  GenPauli.toMatrix (QuditPauli.phaseChar p)

/-- The entries of the matrix of a Pauli operator over a finite field. -/
theorem toMatrix_apply (P : FieldPauli p F ι) (t s : ι → F) :
    toMatrix P t s = if t = s + P.x then
      QuditPauli.phaseChar p P.phase *
        QuditPauli.phaseChar p (Algebra.trace (ZMod p) F (P.z ⬝ᵥ s)) else 0 :=
  GenPauli.toMatrix_apply _ P t s

/-- The matrices of Pauli operators over a finite field are unitary. -/
theorem toMatrix_mem_unitaryGroup (P : FieldPauli p F ι) :
    toMatrix P ∈ Matrix.unitaryGroup (ι → F) ℂ :=
  GenPauli.toMatrix_mem_unitaryGroup _ P

/-- The representation of the Pauli group over a finite field is faithful. -/
theorem toMatrix_injective : Function.Injective (toMatrix : FieldPauli p F ι → _) :=
  GenPauli.toMatrix_injective _ (QuditPauli.phaseChar_injective p)
    (isPrimitive_phaseChar_trace p F)

/-- Two Pauli matrices over a finite field commute exactly when the trace of the symplectic form
of their vectors vanishes (Gottesman, eq. (8.39), p. 129). -/
theorem toMatrix_mul_eq_iff {P Q : FieldPauli p F ι} :
    toMatrix P * toMatrix Q = toMatrix Q * toMatrix P ↔
      Algebra.trace (ZMod p) F (Symp.form P.toSymp Q.toSymp) = 0 := by
  rw [← map_mul, ← map_mul, toMatrix_injective.eq_iff]
  exact commute_iff

/-- The trace of a Pauli matrix over a finite field is zero unless the operator is a phase
`ω^k`, in which case it is `|F|^n ω^k`. -/
theorem trace_toMatrix (P : FieldPauli p F ι) :
    (toMatrix P).trace =
      if P.toSymp = 0 then
        (Fintype.card F : ℂ) ^ Fintype.card ι * QuditPauli.phaseChar p P.phase else 0 :=
  GenPauli.trace_toMatrix _ (isPrimitive_phaseChar_trace p F) P

/-- The Pauli matrices without phase over a finite field, one for each symplectic vector, as a
basis of the matrix algebra on the configurations. -/
noncomputable def matrixBasis : Module.Basis (Symp ι F) ℂ (Matrix (ι → F) (ι → F) ℂ) :=
  GenPauli.matrixBasis (φ := (Algebra.trace (ZMod p) F).toAddMonoidHom)
    (QuditPauli.phaseChar p) (isPrimitive_phaseChar_trace p F)

/-- The basis vector at `v` is the Pauli matrix without phase of `v`. -/
@[simp] theorem matrixBasis_apply (v : Symp ι F) :
    matrixBasis (p := p) v = toMatrix (GenPauli.ofSymp v : FieldPauli p F ι) :=
  GenPauli.matrixBasis_apply _ _ v

end FieldPauli

namespace EvenFieldPauli

section PhaseChar

variable (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F]

/-- The commutation character `a ↦ (-1)^(tr a)` of a finite field `F` of characteristic two is
primitive, by the nondegeneracy of the trace form (Gottesman, p. 129). -/
theorem isPrimitive_phaseChar_trace :
    (Pauli.phaseChar.compAddMonoidHom
      (F2.toPhase.comp (Algebra.trace (ZMod 2) F).toAddMonoidHom)).IsPrimitive := by
  intro a ha h
  obtain ⟨b, hb⟩ : ∃ b, Algebra.trace (ZMod 2) F (a * b) ≠ 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    by_contra! hf
    exact ha ((traceForm_nondegenerate (ZMod 2) F).1 a fun b => by
      rw [Algebra.traceForm_apply]
      exact hf b)
  obtain ⟨c, hc⟩ := AddChar.ne_one_iff.mp (Pauli.isPrimitive_phaseChar_toPhase one_ne_zero)
  have hb1 : Algebra.trace (ZMod 2) F (a * b) = 1 := by
    generalize Algebra.trace (ZMod 2) F (a * b) = t at hb
    fin_cases t
    · exact (hb rfl).elim
    · rfl
  have := DFunLike.congr_fun h b
  rw [AddChar.mulShift_apply, AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, hb1, one_apply] at this
  apply hc
  rw [AddChar.mulShift_apply, AddChar.compAddMonoidHom_apply, one_mul]
  clear hc
  obtain rfl | rfl : c = 0 ∨ c = 1 := by decide +revert
  · rw [map_zero, AddChar.map_zero_eq_one]
  · exact this

end PhaseChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix representation of the Pauli group over a finite field `F` of characteristic two
on the functions on configurations `ι → F`: `i^k X^x Z^z` sends `|s⟩` to
`i^k (-1)^(tr (z · s)) |s + x⟩` (Gottesman, eqs. (8.32)-(8.35), p. 128). -/
noncomputable abbrev toMatrix : EvenFieldPauli F ι →* Matrix (ι → F) (ι → F) ℂ :=
  GenPauli.toMatrix Pauli.phaseChar

/-- The matrices of Pauli operators over a finite field of characteristic two are unitary. -/
theorem toMatrix_mem_unitaryGroup (P : EvenFieldPauli F ι) :
    toMatrix P ∈ Matrix.unitaryGroup (ι → F) ℂ :=
  GenPauli.toMatrix_mem_unitaryGroup _ P

/-- The representation of the Pauli group over a finite field of characteristic two is
faithful. -/
theorem toMatrix_injective : Function.Injective (toMatrix : EvenFieldPauli F ι → _) :=
  GenPauli.toMatrix_injective _ Pauli.phaseChar_injective (isPrimitive_phaseChar_trace F)

/-- The Pauli matrices without phase over a finite field of characteristic two, one for each
symplectic vector, as a basis of the matrix algebra on the configurations. -/
noncomputable def matrixBasis : Module.Basis (Symp ι F) ℂ (Matrix (ι → F) (ι → F) ℂ) :=
  GenPauli.matrixBasis (φ := F2.toPhase.comp (Algebra.trace (ZMod 2) F).toAddMonoidHom)
    Pauli.phaseChar (isPrimitive_phaseChar_trace F)

end EvenFieldPauli
