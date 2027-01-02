/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Qudit.PrimePower
import FTQCLean.Stabilizer.Qudit.EvenField

/-!
# Stabilizers over prime fields are qudit and qubit stabilizers

The Pauli group over a field `F` (Gottesman, Definition 8.3) is `GenPauli` with the phase map
`x ↦ tr_{F/𝔽_p} x`. Over the prime field itself the trace is the identity, so the Pauli group over
`ZMod p` is the qudit Pauli group `QuditPauli p` (Definition 8.1), and for `p = 2` the Pauli group
over `ZMod 2` of even characteristic is the qubit Pauli group `Pauli`. The two types are equal only
up to the proof that the trace is the identity, so the library had no map between the stabilizer
codes over them.

This file gives the isomorphism of Pauli groups along an equality of phase maps, and with it the
equivalences of the stabilizer codes:

* `FieldStabCode p (ZMod p) ι ≃ QuditStabCode p ι` (Gottesman, Definition 8.6 for `q = p`);
* `EvenFieldStabCode (ZMod 2) ι ≃ StabCode ι` (Definition 8.6 for `q = 2` against Definition 3.4:
  for a subgroup of the qubit Pauli group, containing no nontrivial phase is the same as not
  containing `-1`).

## Main definitions

* `GenPauli.congrPhase`: `GenPauli ι φ ≃* GenPauli ι ψ` for `φ = ψ`, the identity on `(x, z, k)`.
* `FieldStabCode.equivQuditZMod`, `EvenFieldStabCode.equivStabCode`.
-/

namespace GenPauli

variable {ι K A : Type*} [Fintype ι] [CommRing K] [AddCommGroup A]

/-- **The Pauli groups of two equal phase maps are isomorphic**, by the identity on the
exponents and the phase. -/
def congrPhase {φ ψ : K →+ A} (h : φ = ψ) : GenPauli ι φ ≃* GenPauli ι ψ where
  toFun P := ⟨P.x, P.z, P.phase⟩
  invFun P := ⟨P.x, P.z, P.phase⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' P Q := by
    subst h
    rfl

variable {φ ψ : K →+ A} (h : φ = ψ)

@[simp] theorem congrPhase_x (P : GenPauli ι φ) : (congrPhase h P).x = P.x := rfl

@[simp] theorem congrPhase_z (P : GenPauli ι φ) : (congrPhase h P).z = P.z := rfl

@[simp] theorem congrPhase_phase (P : GenPauli ι φ) : (congrPhase h P).phase = P.phase := rfl

@[simp] theorem congrPhase_scalar (a : A) :
    congrPhase (ι := ι) h (scalar a) = scalar a := rfl

@[simp] theorem congrPhase_symm_scalar (a : A) :
    (congrPhase (ι := ι) h).symm (scalar a) = scalar a := rfl

end GenPauli

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- Over the prime field the trace is the identity. -/
theorem trace_self_toAddMonoidHom :
    (Algebra.trace (ZMod p) (ZMod p)).toAddMonoidHom = AddMonoidHom.id (ZMod p) := by
  ext a
  simp

/-- The Pauli group over the prime field `ZMod p` is the qudit Pauli group. -/
noncomputable def pauliEquivQudit : FieldPauli p (ZMod p) ι ≃* QuditPauli p ι :=
  GenPauli.congrPhase trace_self_toAddMonoidHom

/-- **A stabilizer over the prime field `ZMod p` is a qudit stabilizer** (Gottesman,
Definition 8.6 for `q = p` against Definition 8.1). -/
noncomputable def equivQuditZMod : FieldStabCode p (ZMod p) ι ≃ QuditStabCode p ι where
  toFun S :=
    { toSubgroup := S.toSubgroup.map pauliEquivQudit.toMonoidHom
      trivial_scalar := fun a ha => by
        obtain ⟨P, hP, hPa⟩ := Subgroup.mem_map.1 ha
        have : P = GenPauli.scalar a := by
          rw [← GenPauli.congrPhase_symm_scalar trace_self_toAddMonoidHom a, ← hPa]
          exact (pauliEquivQudit.symm_apply_apply P).symm
        exact S.trivial_scalar a (this ▸ hP) }
  invFun T :=
    { toSubgroup := T.toSubgroup.map pauliEquivQudit.symm.toMonoidHom
      trivial_scalar := fun a ha => by
        obtain ⟨P, hP, hPa⟩ := Subgroup.mem_map.1 ha
        have : P = GenPauli.scalar a := by
          rw [← GenPauli.congrPhase_scalar trace_self_toAddMonoidHom a, ← hPa]
          exact (pauliEquivQudit.apply_symm_apply P).symm
        exact T.trivial_scalar a (this ▸ hP) }
  left_inv S := by
    cases S
    simp only [FieldStabCode.mk.injEq, Subgroup.map_map]
    convert Subgroup.map_id _
    ext1 P
    exact pauliEquivQudit.symm_apply_apply P
  right_inv T := by
    cases T
    simp only [QuditStabCode.mk.injEq, Subgroup.map_map]
    convert Subgroup.map_id _
    ext1 P
    exact pauliEquivQudit.apply_symm_apply P

/-- The stabilizer of the qudit code of a stabilizer over `ZMod p` is its image in the qudit
Pauli group. -/
theorem equivQuditZMod_toSubgroup (S : FieldStabCode p (ZMod p) ι) :
    (equivQuditZMod S).toSubgroup = S.toSubgroup.map pauliEquivQudit.toMonoidHom :=
  rfl

end FieldStabCode

namespace EvenFieldStabCode

variable {ι : Type*} [Fintype ι]

/-- Over `ZMod 2` the even-field phase map is that of the qubit Pauli group. -/
theorem phase_eq :
    F2.toPhase.comp (Algebra.trace (ZMod 2) (ZMod 2)).toAddMonoidHom = F2.toPhase := by
  ext a
  simp

/-- The Pauli group over `ZMod 2` of even characteristic is the qubit Pauli group. -/
noncomputable def pauliEquiv : EvenFieldPauli (ZMod 2) ι ≃* Pauli ι :=
  GenPauli.congrPhase phase_eq

/-- For a subgroup of the qubit Pauli group, containing no nontrivial phase `i^a` is the same as
not containing `-1`. -/
theorem trivial_scalar_iff_neg_one_notMem (S : Subgroup (Pauli ι)) :
    (∀ a : ZMod 4, (GenPauli.scalar a : Pauli ι) ∈ S → a = 0) ↔ (-1 : Pauli ι) ∉ S := by
  constructor
  · intro h hS
    rw [GenPauli.neg_one_eq_scalar] at hS
    exact absurd (h 2 hS) (by decide)
  · intro h a ha
    have h1 := Pauli.neg_one_notMem_iff.1 h _ ha (by simp)
    exact GenPauli.scalar_eq_one.1 h1

/-- **A stabilizer over `ZMod 2` is a qubit stabilizer** (Gottesman, Definition 8.6 for
`q = 2` against Definition 3.4). -/
noncomputable def equivStabCode : EvenFieldStabCode (ZMod 2) ι ≃ StabCode ι where
  toFun S :=
    { toSubgroup := S.toSubgroup.map pauliEquiv.toMonoidHom
      neg_one_notMem' := (trivial_scalar_iff_neg_one_notMem _).1 fun a ha => by
        obtain ⟨P, hP, hPa⟩ := Subgroup.mem_map.1 ha
        have : P = GenPauli.scalar a := by
          rw [← GenPauli.congrPhase_symm_scalar phase_eq a, ← hPa]
          exact (pauliEquiv.symm_apply_apply P).symm
        exact S.trivial_scalar a (this ▸ hP) }
  invFun T :=
    { toSubgroup := T.toSubgroup.map pauliEquiv.symm.toMonoidHom
      trivial_scalar := fun a ha => by
        obtain ⟨P, hP, hPa⟩ := Subgroup.mem_map.1 ha
        have : P = GenPauli.scalar a := by
          rw [← GenPauli.congrPhase_scalar phase_eq a, ← hPa]
          exact (pauliEquiv.apply_symm_apply P).symm
        exact (trivial_scalar_iff_neg_one_notMem _).2 T.neg_one_notMem' a (this ▸ hP) }
  left_inv S := by
    cases S
    simp only [EvenFieldStabCode.mk.injEq, Subgroup.map_map]
    convert Subgroup.map_id _
    ext1 P
    exact pauliEquiv.symm_apply_apply P
  right_inv T := by
    cases T
    simp only [StabCode.mk.injEq, Subgroup.map_map]
    convert Subgroup.map_id _
    ext1 P
    exact pauliEquiv.apply_symm_apply P

/-- The stabilizer of the qubit code of a stabilizer over `ZMod 2` is its image in the qubit
Pauli group. -/
theorem equivStabCode_toSubgroup (S : EvenFieldStabCode (ZMod 2) ι) :
    (equivStabCode S).toSubgroup = S.toSubgroup.map pauliEquiv.toMonoidHom :=
  rfl

end EvenFieldStabCode
