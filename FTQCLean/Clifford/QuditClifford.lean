/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Group
import QICLean.ManyBody.Sites.Placement.Basic
import QICLean.ManyBody.Sites.RegionMatrix
import QICLean.Algebra.Kronecker.PiKronecker
import FTQCLean.Stabilizer.Qudit
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Prime-Dimension Qudit Clifford Group, Symplectic Quotient, and Gottesman–Knill Theorem

This file develops the Clifford group, Pauli measurements, and classical stabilizer simulation
for qudits of prime dimension `p` (`[Fact p.Prime]`):

1. **Qudit Pauli automorphisms and symplectic quotient**: `QuditPauliAut p ι` is the group of
   automorphisms of `QuditPauli p ι` fixing the central phases `ω^a I`. Each automorphism acts
   on symplectic vectors by a matrix in `Matrix.symplecticGroup ι (ZMod p)`, giving a
   homomorphism `QuditPauliAut.toSympHom` whose kernel is precisely the group of inner
   conjugations `QuditPauliAut.inner Q` by qudit Pauli operators.
2. **Elementary qudit Clifford gates and the unitary Clifford group**: we construct both the
   exact `QuditPauliAut p ι` formulas and the exact unitary matrices on `ι → ZMod p` for all
   Gottesman Section 8.3 generators: the Fourier gate `F_j`, the phase gate `P_j` (for odd
   prime `p`), the multiplier gate `M_{j, a}` (`a : (ZMod p)ˣ`), the controlled-ADD gate
   `SUM_{c, t}` (`c ≠ t`), and qudit Pauli gates `pauli Q`. We define the unitary qudit
   Clifford group `QuditClifford p ι`, prove all generators lie in it with the exact conjugation
   tables, characterize the kernel of `conjAut` as global phases, and prove Procedure 6.3 for
   qudit stabilizer code spaces (`QuditClifford.map_fixedSpace`, `QuditClifford.map_codeSpace`).
3. **Qudit Pauli measurements**: for any `P : QuditPauli p ι` with `P ^ p = 1` (automatic for
   every `P` when `p` is an odd prime), the spectral projectors
   `measProj P k = p⁻¹ ∑ a, ω^(-a k) P^a` form a complete orthogonal resolution of the identity
   onto the `ω^k`-eigenspaces of `P`. Measuring `P` on a stabilizer state yields either a
   deterministic outcome (if `ω^(-k) P ∈ S`) or a uniform `1/p` distribution over all `p`
   outcomes with updated stabilizer `measureSubgroup S P k` of the same cardinality.
4. **Prime-dimension qudit Gottesman–Knill theorem**: for any adaptive circuit
   `QuditStabCircuit p ι` of elementary qudit Clifford gates and Pauli measurements, the pure
   algebraic stabilizer simulator `QuditStabCircuit.sim` computes the exact outcome branch
   probability and post-measurement stabilizer (`QuditStabCircuit.sim_spec`), and never fails on
   pure qudit stabilizer states (`QuditStabCircuit.isSome_sim`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Chapter 8, Section 8.3 (pp. 131–135); D. Gottesman, *Fault-Tolerant Quantum Computation
with Higher-Dimensional Systems*, `quant-ph/9802007`.

## Main definitions

* `QuditPauliAut p ι`, `QuditPauliAut.inner`, `QuditPauliAut.symplecticMatrix`,
  `QuditPauliAut.toSympHom`: phase-fixing automorphisms of `QuditPauli p ι` and their
  symplectic representation.
* `QuditPauliAut.fourier`, `QuditPauliAut.phaseGate`, `QuditPauliAut.mulGate`,
  `QuditPauliAut.sumGate`: the Section 8.3 generators as Pauli automorphisms.
* `QuditClifford p ι`, `QuditClifford.conjAut`, `QuditClifford.toSympHom`,
  `QuditClifford.fourierMatrix`, `QuditClifford.phaseMatrix`, `QuditClifford.mulGateMatrix`,
  `QuditClifford.sumGateMatrix`: the unitary qudit Clifford group and gate matrices.
* `QuditPauli.measProj`, `QuditPauli.measureSubgroup`: spectral projectors and updated
  stabilizer subgroup under qudit Pauli measurement.
* `QuditCliffordGate`, `QuditCliffordCircuit`, `QuditStabCircuit`, `QuditStabCircuit.branchOp`,
  `QuditStabCircuit.sim`: adaptive qudit stabilizer circuits, matrix semantics, and classical
  simulation.

## Main statements

* `QuditPauliAut.toSymp_apply`, `QuditPauliAut.form_toSymp_apply`,
  `QuditPauliAut.ker_toSympHom`: symplectic representation and kernel characterization.
* `QuditClifford.fourierMatrix_mul_toMatrix`, `QuditClifford.phaseMatrix_mul_toMatrix`,
  `QuditClifford.mulGateMatrix_mul_toMatrix`, `QuditClifford.sumGateMatrix_mul_toMatrix`:
  exact conjugation tables for all Section 8.3 unitary gates.
* `QuditClifford.map_fixedSpace`, `QuditClifford.map_codeSpace`: Procedure 6.3 for qudits.
* `QuditPauli.measProj_isHermitian`, `QuditPauli.measProj_mul_measProj`,
  `QuditPauli.sum_measProj`, `QuditPauli.toMatrix_mul_measProj`,
  `QuditPauli.measProj_mulVec_of_mem`, `QuditPauli.measProj_mulVec_of_ne`,
  `QuditPauli.star_measProj_mulVec`, `QuditPauli.measProj_mulVec_mem`,
  `QuditPauli.card_measureSubgroup`, `QuditPauli.map_measProj_fixedSpace`:
  qudit Pauli measurement projection and stabilizer update theorems.
* `QuditStabCircuit.sim_spec`, `QuditStabCircuit.isSome_sim`: prime-dimension qudit
  Gottesman–Knill theorem.
-/

open Matrix Finset

/-! ### Preliminaries for `QuditPauli` -/

namespace QuditPauli

export GenPauli (scalar ofX ofZ X Z ofSymp)

section Helpers

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

/-- For an odd prime `p`, `2` is nonzero in `ZMod p`. -/
theorem two_ne_zero_of_odd (hp : Odd p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 hdvd
  subst hp2
  exact (by decide : ¬ Odd 2) hp

/-- For an odd prime `p`, `2 * 2⁻¹ = 1` in `ZMod p`. -/
theorem two_mul_inv_two_of_odd (hp : Odd p) : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 :=
  mul_inv_cancel₀ (two_ne_zero_of_odd hp)

/-- Orthogonality of the qudit phase character on `ZMod p`: `∑ x, ω^(a x)` equals `p` if `a = 0`
and `0` otherwise. -/
theorem sum_phaseChar_mul (a : ZMod p) :
    ∑ x : ZMod p, phaseChar p (a * x) = if a = 0 then (p : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [ZMod.card]
  · have hne : (phaseChar p).mulShift a ≠ 1 := isPrimitive_phaseChar p ha
    simpa [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one hne

/-- A phase `ω^k` is the `k.val`-th power of `ω`. -/
theorem scalar_eq_pow [Fintype ι] (k : ZMod p) :
    (scalar k : QuditPauli p ι) = scalar 1 ^ k.val := by
  rw [GenPauli.scalar_pow, nsmul_one, ZMod.natCast_zmod_val]

/-- Powers of `X j` in `QuditPauli p ι`. -/
theorem X_pow [Fintype ι] [DecidableEq ι] (j : ι) (n : ℕ) :
    (X j : QuditPauli p ι) ^ n = ofX (Pi.single j (n : ZMod p)) := by
  ext i
  · rw [GenPauli.pow_x, GenPauli.X_x, GenPauli.ofX_x]
    by_cases hi : i = j
    · subst hi; simp [nsmul_eq_mul]
    · simp [hi]
  · rw [GenPauli.pow_z, GenPauli.X_z, GenPauli.ofX_z, smul_zero]
  · rw [GenPauli.pow_phase, GenPauli.X_phase, GenPauli.X_z, zero_dotProduct, map_zero,
      smul_zero, smul_zero, add_zero, GenPauli.ofX_phase]

/-- Powers of `Z j` in `QuditPauli p ι`. -/
theorem Z_pow [Fintype ι] [DecidableEq ι] (j : ι) (n : ℕ) :
    (Z j : QuditPauli p ι) ^ n = ofZ (Pi.single j (n : ZMod p)) := by
  ext i
  · rw [GenPauli.pow_x, GenPauli.Z_x, GenPauli.ofZ_x, smul_zero]
  · rw [GenPauli.pow_z, GenPauli.Z_z, GenPauli.ofZ_z]
    by_cases hi : i = j
    · subst hi; simp [nsmul_eq_mul]
    · simp [hi]
  · rw [GenPauli.pow_phase, GenPauli.Z_phase, GenPauli.Z_x, dotProduct_zero, map_zero,
      smul_zero, smul_zero, add_zero, GenPauli.ofZ_phase]

/-- The qudit Pauli group `QuditPauli p ι` is generated by `ω = scalar 1` and the single-qudit
operators `X j` and `Z j`. -/
theorem closure_generators [Fintype ι] [DecidableEq ι] :
    Subgroup.closure
        ({scalar 1} ∪ Set.range X ∪ Set.range Z : Set (QuditPauli p ι)) = ⊤ := by
  set S := Subgroup.closure ({scalar 1} ∪ Set.range X ∪ Set.range Z : Set (QuditPauli p ι))
  have hX : ∀ a : ι → ZMod p, (ofX a : QuditPauli p ι) ∈ S := fun a => by
    have key : ∀ s : Finset ι, (ofX (∑ j ∈ s, Pi.single j (a j)) : QuditPauli p ι) ∈ S := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, GenPauli.ofX_add]
        have hsingle : (ofX (Pi.single j (a j)) : QuditPauli p ι) = (X j) ^ (a j).val := by
          rw [X_pow, ZMod.natCast_zmod_val]
        rw [hsingle]
        exact S.mul_mem
          (S.pow_mem (Subgroup.subset_closure (Or.inl (Or.inr ⟨j, rfl⟩))) _) ih
    simpa [Finset.univ_sum_single a] using key Finset.univ
  have hZ : ∀ b : ι → ZMod p, (ofZ b : QuditPauli p ι) ∈ S := fun b => by
    have key : ∀ s : Finset ι, (ofZ (∑ j ∈ s, Pi.single j (b j)) : QuditPauli p ι) ∈ S := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, GenPauli.ofZ_add]
        have hsingle : (ofZ (Pi.single j (b j)) : QuditPauli p ι) = (Z j) ^ (b j).val := by
          rw [Z_pow, ZMod.natCast_zmod_val]
        rw [hsingle]
        exact S.mul_mem (S.pow_mem (Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)) _) ih
    simpa [Finset.univ_sum_single b] using key Finset.univ
  refine eq_top_iff.2 fun P _ => ?_
  rw [GenPauli.eq_scalar_mul_ofX_mul_ofZ P, scalar_eq_pow]
  exact S.mul_mem
    (S.mul_mem (S.pow_mem (Subgroup.subset_closure (Or.inl (Or.inl rfl))) _) (hX P.x)) (hZ P.z)

/-- A monoid homomorphism out of `QuditPauli p ι` is determined by its values on `scalar 1`,
`X j`, and `Z j`. -/
theorem hom_ext {M : Type*} [Monoid M] [Fintype ι] [DecidableEq ι]
    {f g : QuditPauli p ι →* M} (hc : f (scalar 1) = g (scalar 1))
    (hX : ∀ j, f (X j) = g (X j)) (hZ : ∀ j, f (Z j) = g (Z j)) : f = g := by
  refine MonoidHom.eq_of_eqOn_dense closure_generators ?_
  rintro P ((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  exacts [hc, hX j, hZ j]

/-- For an element `P` of a group with `P ^ p = 1`, `P ^ (a + b).val = P ^ a.val * P ^ b.val`. -/
theorem pow_val_add {G : Type*} [Group G] {P : G} (hP : P ^ p = 1) (a b : ZMod p) :
    P ^ (a + b).val = P ^ a.val * P ^ b.val := by
  have h := map_mul (Pauli.zmodPowHom P hP) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
  rw [← ofAdd_add, Pauli.zmodPowHom_apply, Pauli.zmodPowHom_apply, Pauli.zmodPowHom_apply] at h
  exact h

/-- For an element `P` of a group with `P ^ p = 1`, `(P ^ a.val)⁻¹ = P ^ (-a).val`. -/
theorem pow_val_inv {G : Type*} [Group G] {P : G} (hP : P ^ p = 1) (a : ZMod p) :
    (P ^ a.val)⁻¹ = P ^ (-a).val := by
  have h := map_inv (Pauli.zmodPowHom P hP) (Multiplicative.ofAdd a)
  rw [← ofAdd_neg, Pauli.zmodPowHom_apply, Pauli.zmodPowHom_apply] at h
  exact h.symm

/-- For prime `p`, `(1 : ZMod p).val = 1`. -/
theorem zmod_val_one : (1 : ZMod p).val = 1 := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  exact ZMod.val_one p

/-- Updating both factors of a dot product over `ZMod p` at single coordinates. -/
theorem update_dotProduct_update [Fintype ι] [DecidableEq ι]
    (a b : ι → ZMod p) (i j : ι) (u v : ZMod p) :
    Function.update a i u ⬝ᵥ Function.update b j v =
      a ⬝ᵥ b + a j * (v - b j) + (u - a i) * b i +
        if i = j then (u - a i) * (v - b j) else 0 := by
  have ha : Function.update a i u = a + Pi.single i (u - a i) := by
    ext l; by_cases h : l = i <;> simp [h]
  have hb : Function.update b j v = b + Pi.single j (v - b j) := by
    ext l; by_cases h : l = j <;> simp [h]
  rw [ha, hb, add_dotProduct, dotProduct_add, dotProduct_add, single_dotProduct,
    dotProduct_single, single_dotProduct, Pi.single_apply]
  split_ifs <;> ring

/-- Updating one coordinate of the left factor of a dot product over `ZMod p`. -/
theorem update_dotProduct [Fintype ι] [DecidableEq ι]
    (a b : ι → ZMod p) (i : ι) (u : ZMod p) :
    Function.update a i u ⬝ᵥ b = a ⬝ᵥ b + (u - a i) * b i := by
  have h := update_dotProduct_update a b i i u (b i)
  rw [Function.update_eq_self] at h
  rw [h]; simp

end Helpers

end QuditPauli

/-! ## Part 1: Qudit Pauli Automorphisms and the Symplectic Representation -/

/-- The subgroup of `MulAut (QuditPauli p ι)` consisting of automorphisms that fix every central
scalar `ω^a I`. Its elements, as a type, are `QuditPauliAut p ι`. -/
def QuditPauli.phaseFixing (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] :
    Subgroup (MulAut (QuditPauli p ι)) where
  carrier := {φ | ∀ k : ZMod p, φ (QuditPauli.scalar k) = QuditPauli.scalar k}
  mul_mem' := by
    intro a b ha hb k
    change a (b (QuditPauli.scalar k)) = QuditPauli.scalar k
    rw [hb k, ha k]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro a ha k
    rw [MulAut.inv_apply, MulEquiv.symm_apply_eq, ha k]

/-- The group of automorphisms of `QuditPauli p ι` fixing every central scalar `ω^a I`: the
qudit Clifford group modulo global phases (Gottesman, Section 8.3). -/
def QuditPauliAut (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] : Type _ :=
  QuditPauli.phaseFixing p ι

namespace QuditPauliAut

open QuditPauli

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

instance : Group (QuditPauliAut p ι) := inferInstanceAs (Group (QuditPauli.phaseFixing p ι))

/-- The underlying group automorphism of `QuditPauli p ι`. -/
def toMulAut : QuditPauliAut p ι →* MulAut (QuditPauli p ι) :=
  (QuditPauli.phaseFixing p ι).subtype

/-- Package a scalar-fixing `MulAut (QuditPauli p ι)` as an element of `QuditPauliAut p ι`. -/
def mk (f : MulAut (QuditPauli p ι))
    (h : ∀ k : ZMod p, f (scalar k) = scalar k) : QuditPauliAut p ι :=
  (⟨f, h⟩ : QuditPauli.phaseFixing p ι)

theorem toMulAut_injective : Function.Injective (toMulAut (p := p) (ι := ι)) :=
  Subtype.val_injective

instance : FunLike (QuditPauliAut p ι) (QuditPauli p ι) (QuditPauli p ι) where
  coe φ := toMulAut φ
  coe_injective _ _ h := toMulAut_injective (DFunLike.coe_injective h)

instance : MonoidHomClass (QuditPauliAut p ι) (QuditPauli p ι) (QuditPauli p ι) where
  map_mul φ := map_mul (toMulAut φ)
  map_one φ := map_one (toMulAut φ)

@[ext] theorem ext {φ ψ : QuditPauliAut p ι} (h : ∀ P, φ P = ψ P) : φ = ψ :=
  DFunLike.ext _ _ h

@[simp] theorem toMulAut_apply (φ : QuditPauliAut p ι) (P : QuditPauli p ι) :
    toMulAut φ P = φ P := rfl

@[simp] theorem mk_apply (f : MulAut (QuditPauli p ι))
    (h : ∀ k : ZMod p, f (scalar k) = scalar k) (P : QuditPauli p ι) :
    mk f h P = f P := rfl

@[simp] theorem one_apply (P : QuditPauli p ι) : (1 : QuditPauliAut p ι) P = P := rfl

@[simp] theorem mul_apply (φ ψ : QuditPauliAut p ι) (P : QuditPauli p ι) :
    (φ * ψ) P = φ (ψ P) := rfl

@[simp] theorem inv_apply_apply (φ : QuditPauliAut p ι) (P : QuditPauli p ι) :
    φ⁻¹ (φ P) = P :=
  MulEquiv.symm_apply_apply (toMulAut φ) P

@[simp] theorem apply_inv_apply (φ : QuditPauliAut p ι) (P : QuditPauli p ι) :
    φ (φ⁻¹ P) = P :=
  MulEquiv.apply_symm_apply (toMulAut φ) P

theorem injective (φ : QuditPauliAut p ι) : Function.Injective φ := (toMulAut φ).injective

theorem surjective (φ : QuditPauliAut p ι) : Function.Surjective φ := (toMulAut φ).surjective

/-- An element of `QuditPauliAut p ι` fixes every central scalar `ω^k I`. -/
@[simp] theorem apply_scalar (φ : QuditPauliAut p ι) (k : ZMod p) :
    φ (scalar k) = scalar k :=
  Subtype.property (p := fun f => f ∈ QuditPauli.phaseFixing p ι) φ k

/-- Two images commute iff the original qudit Pauli operators commute. -/
@[simp] theorem commute_apply (φ : QuditPauliAut p ι) {P Q : QuditPauli p ι} :
    Commute (φ P) (φ Q) ↔ Commute P Q := by
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul, φ.injective.eq_iff]

/-- Every automorphism in `QuditPauliAut p ι` preserves the symplectic form on `Symp ι (ZMod p)`
(Gottesman, Section 8.3). -/
theorem form_toSymp_apply (φ : QuditPauliAut p ι) (P Q : QuditPauli p ι) :
    Symp.form (φ P).toSymp (φ Q).toSymp = Symp.form P.toSymp Q.toSymp := by
  have h1 : φ (P * Q) = φ (scalar (Symp.form P.toSymp Q.toSymp) * (Q * P)) :=
    congrArg φ (QuditPauli.mul_eq_scalar_mul_mul P Q)
  rw [map_mul, map_mul, apply_scalar, map_mul] at h1
  have h2 := QuditPauli.mul_eq_scalar_mul_mul (φ P) (φ Q)
  exact GenPauli.scalar_injective (mul_right_cancel (h2.symm.trans h1))

/-! ### Inner conjugations by qudit Pauli operators -/

/-- Conjugation by a qudit Pauli operator `Q`, as an element of `QuditPauliAut p ι`. -/
def inner : QuditPauli p ι →* QuditPauliAut p ι :=
  (MulAut.conj : QuditPauli p ι →* MulAut (QuditPauli p ι)).codRestrict
    (QuditPauli.phaseFixing p ι) fun Q k => by
      rw [MulAut.conj_apply, ← (GenPauli.scalar_commute k Q).eq, mul_inv_cancel_right]

@[simp] theorem inner_apply (Q P : QuditPauli p ι) : inner Q P = Q * P * Q⁻¹ := rfl

/-- Conjugation by `Q` multiplies `P` by `ω^(form Q P)`. -/
theorem inner_apply_eq_scalar_mul (Q P : QuditPauli p ι) :
    inner Q P = scalar (Symp.form Q.toSymp P.toSymp) * P := by
  rw [inner_apply, QuditPauli.mul_eq_scalar_mul_mul Q P, mul_assoc, mul_inv_cancel_right]

/-- Conjugation by `Q` is trivial iff `Q` is a central scalar. -/
theorem inner_eq_one_iff {Q : QuditPauli p ι} :
    inner Q = 1 ↔ ∃ k : ZMod p, Q = scalar k := by
  constructor
  · intro h
    have h0 : ∀ P : QuditPauli p ι, Symp.form Q.toSymp P.toSymp = 0 := fun P => by
      have hP := congrArg (fun ψ : QuditPauliAut p ι => ψ P) h
      rw [inner_apply_eq_scalar_mul, one_apply] at hP
      exact GenPauli.scalar_eq_one.1 (mul_right_cancel (hP.trans (one_mul P).symm))
    have hsymp : Q.toSymp = 0 :=
      Symp.form_nondegenerate.1 Q.toSymp fun v => by
        simpa [GenPauli.toSymp_ofSymp] using h0 (ofSymp v)
    exact ⟨Q.phase, GenPauli.toSymp_eq_zero_iff.1 hsymp⟩
  · rintro ⟨k, rfl⟩
    refine ext fun P => ?_
    rw [inner_apply_eq_scalar_mul, GenPauli.toSymp_scalar, map_zero, LinearMap.zero_apply,
      GenPauli.scalar_zero, one_mul, one_apply]

/-- Conjugation by `Q` forms a normal subgroup of `QuditPauliAut p ι`. -/
theorem mul_inner_mul_inv (φ : QuditPauliAut p ι) (Q : QuditPauli p ι) :
    φ * inner Q * φ⁻¹ = inner (φ Q) := by
  refine ext fun P => ?_
  simp only [mul_apply, inner_apply, map_mul, map_inv, apply_inv_apply]

/-! ### The symplectic matrix and homomorphism `toSympHom` -/

section Symplectic

variable [DecidableEq ι]

/-- An automorphism in `QuditPauliAut p ι` is determined by its values on `X j` and `Z j`. -/
theorem ext_gen {φ ψ : QuditPauliAut p ι}
    (hX : ∀ j, φ (X j) = ψ (X j)) (hZ : ∀ j, φ (Z j) = ψ (Z j)) : φ = ψ := by
  have h : ((toMulAut φ : QuditPauli p ι ≃* QuditPauli p ι) : QuditPauli p ι →* QuditPauli p ι) =
      (toMulAut ψ : QuditPauli p ι ≃* QuditPauli p ι) :=
    QuditPauli.hom_ext ((apply_scalar φ 1).trans (apply_scalar ψ 1).symm) hX hZ
  exact ext fun P => DFunLike.congr_fun h P

/-- The `(ZMod p)`-symplectic matrix of an automorphism in `QuditPauliAut p ι`: column `inl j` is
the symplectic vector of `φ (X j)` and column `inr j` is the symplectic vector of `φ (Z j)`. -/
def symplecticMatrix (φ : QuditPauliAut p ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod p) :=
  Matrix.of fun r c => (φ (ofSymp (Pi.single c 1))).toSymp r

theorem symplecticMatrix_apply (φ : QuditPauliAut p ι) (r c : ι ⊕ ι) :
    φ.symplecticMatrix r c = (φ (ofSymp (Pi.single c 1))).toSymp r := rfl

omit [DecidableEq ι] in
/-- The additive map on `Symp ι (ZMod p)` induced by an automorphism in `QuditPauliAut p ι`. -/
def sympImage (φ : QuditPauliAut p ι) : Symp ι (ZMod p) →+ Symp ι (ZMod p) where
  toFun v := (φ (ofSymp v)).toSymp
  map_zero' := by
    rw [show (ofSymp 0 : QuditPauli p ι) = 1 from GenPauli.ext rfl rfl rfl, map_one,
      GenPauli.toSymp_one]
  map_add' v w := by
    rw [GenPauli.ofSymp_add, map_mul, map_mul, apply_scalar, GenPauli.toSymp_mul,
      GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add]

omit [DecidableEq ι] in
theorem sympImage_apply (φ : QuditPauliAut p ι) (v : Symp ι (ZMod p)) :
    φ.sympImage v = (φ (ofSymp v)).toSymp := rfl

/-- The symplectic vector of `φ P` is `φ.symplecticMatrix *ᵥ P.toSymp`. -/
theorem toSymp_apply (φ : QuditPauliAut p ι) (P : QuditPauli p ι) :
    (φ P).toSymp = φ.symplecticMatrix *ᵥ P.toSymp := by
  have h : φ.sympImage = (Matrix.mulVecLin φ.symplecticMatrix).toAddMonoidHom := by
    refine AddMonoidHom.functions_ext _ _ _ fun c x => ?_
    have hsingle : (Pi.single c x : Symp ι (ZMod p)) = x.val • Pi.single c (1 : ZMod p) := by
      ext r
      by_cases hr : r = c
      · subst hr; simp [nsmul_eq_mul]
      · simp [hr]
    rw [hsingle, map_nsmul, map_nsmul]
    congr 1
    ext r
    simp [sympImage_apply, symplecticMatrix_apply]
  have hP : (φ P).toSymp = φ.sympImage P.toSymp := by
    conv_lhs => rw [GenPauli.eq_scalar_mul_ofSymp P]
    rw [map_mul, apply_scalar, GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add,
      sympImage_apply]
  rw [hP, h]
  rfl

/-- Applying `φ.symplecticMatrix` to `v` gives `(φ (ofSymp v)).toSymp`. -/
theorem symplecticMatrix_mulVec (φ : QuditPauliAut p ι) (v : Symp ι (ZMod p)) :
    φ.symplecticMatrix *ᵥ v = (φ (ofSymp v)).toSymp := by
  rw [toSymp_apply, GenPauli.toSymp_ofSymp]

/-- The symplectic matrix of an automorphism in `QuditPauliAut p ι` preserves `Symp.form` and
belongs to `Matrix.symplecticGroup ι (ZMod p)`. -/
theorem symplecticMatrix_mem (φ : QuditPauliAut p ι) :
    φ.symplecticMatrix ∈ Matrix.symplecticGroup ι (ZMod p) := by
  refine (Symp.mem_symplecticGroup_iff _).2 fun v w => ?_
  rw [symplecticMatrix_mulVec, symplecticMatrix_mulVec, form_toSymp_apply,
    GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp]

@[simp] theorem symplecticMatrix_one : (1 : QuditPauliAut p ι).symplecticMatrix = 1 := by
  ext r c
  rw [symplecticMatrix_apply, one_apply, GenPauli.toSymp_ofSymp, Pi.single_apply,
    Matrix.one_apply]

@[simp] theorem symplecticMatrix_mul (φ ψ : QuditPauliAut p ι) :
    (φ * ψ).symplecticMatrix = φ.symplecticMatrix * ψ.symplecticMatrix := by
  ext r c
  rw [symplecticMatrix_apply, mul_apply, toSymp_apply φ, ← symplecticMatrix_mulVec ψ,
    mulVec_mulVec, mulVec_single_one]
  rfl

/-- The symplectic representation homomorphism
`QuditPauliAut p ι →* Matrix.symplecticGroup ι (ZMod p)` (Gottesman, Section 8.3). -/
def toSympHom : QuditPauliAut p ι →* Matrix.symplecticGroup ι (ZMod p) where
  toFun φ := ⟨φ.symplecticMatrix, φ.symplecticMatrix_mem⟩
  map_one' := Subtype.ext symplecticMatrix_one
  map_mul' φ ψ := Subtype.ext (symplecticMatrix_mul φ ψ)

@[simp] theorem coe_toSympHom (φ : QuditPauliAut p ι) :
    (toSympHom φ : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod p)) = φ.symplecticMatrix := rfl

/-- An automorphism has trivial symplectic image iff it fixes every symplectic vector (i.e. acts
by multiplying every Pauli operator by a scalar phase). -/
theorem toSympHom_eq_one_iff {φ : QuditPauliAut p ι} :
    toSympHom φ = 1 ↔ ∀ P : QuditPauli p ι, (φ P).toSymp = P.toSymp := by
  rw [← Subtype.coe_inj, coe_toSympHom, OneMemClass.coe_one]
  constructor
  · intro h P
    rw [toSymp_apply, h, one_mulVec]
  · intro h
    ext r c
    rw [symplecticMatrix_apply, h, GenPauli.toSymp_ofSymp, Pi.single_apply, Matrix.one_apply]

/-- **Kernel of the qudit symplectic homomorphism**: an automorphism in `QuditPauliAut p ι` acts
trivially on `Symp ι (ZMod p)` if and only if it is inner conjugation by a qudit Pauli operator
(Gottesman, Section 8.3). -/
theorem ker_toSympHom :
    (toSympHom (p := p) (ι := ι)).ker = (inner (p := p) (ι := ι)).range := by
  ext φ
  rw [MonoidHom.mem_ker, MonoidHom.mem_range, toSympHom_eq_one_iff]
  constructor
  · intro h
    have hX : ∀ j : ι, ∃ a : ZMod p, φ (X j) = scalar a * X j := fun j =>
      GenPauli.toSymp_eq_iff.1 (h (X j)).symm
    have hZ : ∀ j : ι, ∃ b : ZMod p, φ (Z j) = scalar b * Z j := fun j =>
      GenPauli.toSymp_eq_iff.1 (h (Z j)).symm
    choose a ha using hX
    choose b hb using hZ
    refine ⟨ofSymp (Symp.mk (-b) a), ext_gen (fun j => ?_) (fun j => ?_)⟩
    · rw [inner_apply_eq_scalar_mul, ha j, GenPauli.toSymp_ofSymp, GenPauli.X_def,
        GenPauli.toSymp_ofX, Symp.form_mk, dotProduct_zero, sub_zero, dotProduct_single, mul_one]
    · rw [inner_apply_eq_scalar_mul, hb j, GenPauli.toSymp_ofSymp, GenPauli.Z_def,
        GenPauli.toSymp_ofZ, Symp.form_mk, dotProduct_zero, zero_sub, neg_dotProduct, neg_neg,
        dotProduct_single, mul_one]
  · rintro ⟨Q, rfl⟩ P
    rw [inner_apply_eq_scalar_mul, GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add]

end Symplectic

end QuditPauliAut

/-! ## Part 2: Elementary Qudit Clifford Gates and the Unitary Qudit Clifford Group -/

namespace QuditPauli

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]

/-- Normal-form action of the qudit Fourier gate `F_j`: `X_j ↦ Z_j`, `Z_j ↦ X_j⁻¹`, so
`ω^k X^x Z^z` maps `x_j ↦ -z_j`, `z_j ↦ x_j`, `k ↦ k - x_j z_j` (Gottesman, Section 8.3). -/
def fourierFun (j : ι) (P : QuditPauli p ι) : QuditPauli p ι :=
  ⟨Function.update P.x j (-P.z j), Function.update P.z j (P.x j), P.phase - P.x j * P.z j⟩

/-- Normal-form action of the inverse Fourier gate `F_j⁻¹`: `X_j ↦ Z_j⁻¹`, `Z_j ↦ X_j`. -/
def fourierInvFun (j : ι) (P : QuditPauli p ι) : QuditPauli p ι :=
  ⟨Function.update P.x j (P.z j), Function.update P.z j (-P.x j), P.phase - P.x j * P.z j⟩

/-- Normal-form action of the qudit phase gate `P_j` (for odd prime `p`): `X_j ↦ X_j Z_j`,
`Z_j ↦ Z_j`, adding `2⁻¹ * x_j * (x_j - 1)` to the phase (Gottesman, Section 8.3). -/
def phaseFun (j : ι) (P : QuditPauli p ι) : QuditPauli p ι :=
  ⟨P.x, Function.update P.z j (P.z j + P.x j),
    P.phase + (2 : ZMod p)⁻¹ * P.x j * (P.x j - 1)⟩

/-- Normal-form action of the inverse phase gate `P_j⁻¹` (for odd prime `p`). -/
def phaseInvFun (j : ι) (P : QuditPauli p ι) : QuditPauli p ι :=
  ⟨P.x, Function.update P.z j (P.z j - P.x j),
    P.phase - (2 : ZMod p)⁻¹ * P.x j * (P.x j - 1)⟩

/-- Normal-form action of the qudit multiplier gate `M_{j, a}` (`a : (ZMod p)ˣ`): `X_j ↦ X_j^a`,
`Z_j ↦ Z_j^(a⁻¹)` (Gottesman, Section 8.3). -/
def mulGateFun (j : ι) (a : (ZMod p)ˣ) (P : QuditPauli p ι) : QuditPauli p ι :=
  ⟨Function.update P.x j ((a : ZMod p) * P.x j),
    Function.update P.z j (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * P.z j), P.phase⟩

/-- Normal-form action of the qudit controlled-ADD gate `SUM_{c, t}` (`c ≠ t`):
`X_c ↦ X_c X_t`, `X_t ↦ X_t`, `Z_c ↦ Z_c`, `Z_t ↦ Z_c⁻¹ Z_t` (Gottesman, Section 8.3). -/
def sumGateFun (c t : ι) (P : QuditPauli p ι) : QuditPauli p ι :=
  ⟨Function.update P.x t (P.x t + P.x c), Function.update P.z c (P.z c - P.z t), P.phase⟩

/-- Normal-form action of the inverse controlled-ADD gate `SUM_{c, t}⁻¹` (`c ≠ t`). -/
def sumGateInvFun (c t : ι) (P : QuditPauli p ι) : QuditPauli p ι :=
  ⟨Function.update P.x t (P.x t - P.x c), Function.update P.z c (P.z c + P.z t), P.phase⟩

theorem fourierInvFun_fourierFun (j : ι) (P : QuditPauli p ι) :
    fourierInvFun j (fourierFun j P) = P := by
  ext i
  · by_cases h : i = j <;> simp [fourierFun, fourierInvFun, h]
  · by_cases h : i = j <;> simp [fourierFun, fourierInvFun, h]
  · simp [fourierFun, fourierInvFun]; ring

theorem fourierFun_fourierInvFun (j : ι) (P : QuditPauli p ι) :
    fourierFun j (fourierInvFun j P) = P := by
  ext i
  · by_cases h : i = j <;> simp [fourierFun, fourierInvFun, h]
  · by_cases h : i = j <;> simp [fourierFun, fourierInvFun, h]
  · simp [fourierFun, fourierInvFun]; ring

theorem phaseInvFun_phaseFun (j : ι) (P : QuditPauli p ι) :
    phaseInvFun j (phaseFun j P) = P := by
  ext i
  · rfl
  · by_cases h : i = j <;> simp [phaseFun, phaseInvFun, h]
  · simp [phaseFun, phaseInvFun]

theorem phaseFun_phaseInvFun (j : ι) (P : QuditPauli p ι) :
    phaseFun j (phaseInvFun j P) = P := by
  ext i
  · rfl
  · by_cases h : i = j <;> simp [phaseFun, phaseInvFun, h]
  · simp [phaseFun, phaseInvFun]

theorem mulGateFun_mulGateFun (j : ι) (a b : (ZMod p)ˣ) (P : QuditPauli p ι) :
    mulGateFun j a (mulGateFun j b P) = mulGateFun j (a * b) P := by
  ext i
  · by_cases h : i = j <;> simp [-ZMod.inv_coe_unit, mulGateFun, h, mul_assoc]
  · by_cases h : i = j
    · subst h; simp only [mulGateFun, Function.update_self, Function.update_idem, Units.val_mul,
        _root_.mul_inv_rev, mul_assoc]; ring
    · simp [-ZMod.inv_coe_unit, mulGateFun, h]
  · rfl

theorem mulGateFun_one (j : ι) (P : QuditPauli p ι) :
    mulGateFun j 1 P = P := by
  ext i
  · by_cases h : i = j <;> simp [mulGateFun, h]
  · by_cases h : i = j <;> simp [mulGateFun, h]
  · rfl

theorem sumGateInvFun_sumGateFun {c t : ι} (h : c ≠ t) (P : QuditPauli p ι) :
    sumGateInvFun c t (sumGateFun c t P) = P := by
  ext i
  · by_cases hi : i = t <;> simp [sumGateFun, sumGateInvFun, hi, h]
  · by_cases hi : i = c <;> simp [sumGateFun, sumGateInvFun, hi, h.symm]
  · rfl

theorem sumGateFun_sumGateInvFun {c t : ι} (h : c ≠ t) (P : QuditPauli p ι) :
    sumGateFun c t (sumGateInvFun c t P) = P := by
  ext i
  · by_cases hi : i = t <;> simp [sumGateFun, sumGateInvFun, hi, h]
  · by_cases hi : i = c <;> simp [sumGateFun, sumGateInvFun, hi, h.symm]
  · rfl

theorem fourierFun_scalar (j : ι) (k : ZMod p) :
    fourierFun j (scalar k : QuditPauli p ι) = scalar k := by
  ext i
  · by_cases h : i = j <;> simp [fourierFun, h]
  · by_cases h : i = j <;> simp [fourierFun, h]
  · simp [fourierFun]

theorem phaseFun_scalar (j : ι) (k : ZMod p) :
    phaseFun j (scalar k : QuditPauli p ι) = scalar k := by
  ext i
  · rfl
  · by_cases h : i = j <;> simp [phaseFun, h]
  · simp [phaseFun]

theorem mulGateFun_scalar (j : ι) (a : (ZMod p)ˣ) (k : ZMod p) :
    mulGateFun j a (scalar k : QuditPauli p ι) = scalar k := by
  ext i
  · by_cases h : i = j <;> simp [-ZMod.inv_coe_unit, mulGateFun, h]
  · by_cases h : i = j <;> simp [-ZMod.inv_coe_unit, mulGateFun, h]
  · rfl

theorem sumGateFun_scalar (c t : ι) (k : ZMod p) :
    sumGateFun c t (scalar k : QuditPauli p ι) = scalar k := by
  ext i
  · by_cases h : i = t <;> simp [sumGateFun, h]
  · by_cases h : i = c <;> simp [sumGateFun, h]
  · rfl

variable [Fintype ι]

theorem fourierFun_mul (j : ι) (P Q : QuditPauli p ι) :
    fourierFun j (P * Q) = fourierFun j P * fourierFun j Q := by
  ext i
  · by_cases h : i = j <;> simp [fourierFun, h]; ring
  · by_cases h : i = j <;> simp [fourierFun, h]
  · change P.phase + Q.phase + P.z ⬝ᵥ Q.x - (P.x j + Q.x j) * (P.z j + Q.z j) =
      P.phase - P.x j * P.z j + (Q.phase - Q.x j * Q.z j) +
        Function.update P.z j (P.x j) ⬝ᵥ Function.update Q.x j (-Q.z j)
    rw [update_dotProduct_update]
    simp only [↓reduceIte]
    ring

theorem phaseFun_mul (hp : Odd p) (j : ι) (P Q : QuditPauli p ι) :
    phaseFun j (P * Q) = phaseFun j P * phaseFun j Q := by
  have h2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := two_mul_inv_two_of_odd hp
  ext i
  · rfl
  · by_cases h : i = j <;> simp [phaseFun, h]; ring
  · change P.phase + Q.phase + P.z ⬝ᵥ Q.x +
        (2 : ZMod p)⁻¹ * (P.x j + Q.x j) * (P.x j + Q.x j - 1) =
      P.phase + (2 : ZMod p)⁻¹ * P.x j * (P.x j - 1) +
        (Q.phase + (2 : ZMod p)⁻¹ * Q.x j * (Q.x j - 1)) +
        Function.update P.z j (P.z j + P.x j) ⬝ᵥ Q.x
    rw [update_dotProduct]
    have hkey :
        (2 : ZMod p)⁻¹ * (P.x j + Q.x j) * (P.x j + Q.x j - 1) =
          (2 : ZMod p)⁻¹ * P.x j * (P.x j - 1) + (2 : ZMod p)⁻¹ * Q.x j * (Q.x j - 1) +
            P.x j * Q.x j := by
      calc (2 : ZMod p)⁻¹ * (P.x j + Q.x j) * (P.x j + Q.x j - 1)
          = (2 : ZMod p)⁻¹ * P.x j * (P.x j - 1) + (2 : ZMod p)⁻¹ * Q.x j * (Q.x j - 1) +
              ((2 : ZMod p) * (2 : ZMod p)⁻¹) * (P.x j * Q.x j) := by ring
        _ = (2 : ZMod p)⁻¹ * P.x j * (P.x j - 1) + (2 : ZMod p)⁻¹ * Q.x j * (Q.x j - 1) +
              P.x j * Q.x j := by rw [h2, one_mul]
    rw [hkey]
    ring

theorem mulGateFun_mul (j : ι) (a : (ZMod p)ˣ) (P Q : QuditPauli p ι) :
    mulGateFun j a (P * Q) = mulGateFun j a P * mulGateFun j a Q := by
  have ha : ((a⁻¹ : (ZMod p)ˣ) : ZMod p) * (a : ZMod p) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  ext i
  · by_cases h : i = j <;> simp [-ZMod.inv_coe_unit, mulGateFun, h, mul_add]
  · by_cases h : i = j <;> simp [-ZMod.inv_coe_unit, mulGateFun, h, mul_add]
  · change P.phase + Q.phase + P.z ⬝ᵥ Q.x =
      P.phase + Q.phase +
        Function.update P.z j (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * P.z j) ⬝ᵥ
          Function.update Q.x j ((a : ZMod p) * Q.x j)
    rw [update_dotProduct_update]
    simp only [↓reduceIte]
    have hprod :
        P.z j * ((a : ZMod p) * Q.x j - Q.x j) +
          (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * P.z j - P.z j) * Q.x j +
          (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * P.z j - P.z j) * ((a : ZMod p) * Q.x j - Q.x j) = 0 := by
      calc P.z j * ((a : ZMod p) * Q.x j - Q.x j) +
            (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * P.z j - P.z j) * Q.x j +
            (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * P.z j - P.z j) * ((a : ZMod p) * Q.x j - Q.x j)
          = (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * (a : ZMod p) - 1) * (P.z j * Q.x j) := by ring
        _ = 0 := by rw [ha, sub_self, zero_mul]
    linear_combination -hprod

theorem sumGateFun_mul {c t : ι} (h : c ≠ t) (P Q : QuditPauli p ι) :
    sumGateFun c t (P * Q) = sumGateFun c t P * sumGateFun c t Q := by
  ext i
  · by_cases hi : i = t <;> simp [sumGateFun, hi]; ring
  · by_cases hi : i = c <;> simp [sumGateFun, hi]; ring
  · change P.phase + Q.phase + P.z ⬝ᵥ Q.x =
      P.phase + Q.phase +
        Function.update P.z c (P.z c - P.z t) ⬝ᵥ Function.update Q.x t (Q.x t + Q.x c)
    rw [update_dotProduct_update]
    simp only [h, ↓reduceIte]
    ring

end QuditPauli

namespace QuditPauliAut

open QuditPauli

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The qudit Fourier (Hadamard) gate `F_j` as an element of `QuditPauliAut p ι`
(Gottesman, Section 8.3). -/
def fourier (j : ι) : QuditPauliAut p ι :=
  mk { toFun := fourierFun j
       invFun := fourierInvFun j
       left_inv := fourierInvFun_fourierFun j
       right_inv := fourierFun_fourierInvFun j
       map_mul' := fourierFun_mul j }
    (fourierFun_scalar j)

/-- The qudit phase gate `P_j` (for odd prime `p`) as an element of `QuditPauliAut p ι`
(Gottesman, Section 8.3). -/
def phaseGate (hp : Odd p) (j : ι) : QuditPauliAut p ι :=
  mk { toFun := phaseFun j
       invFun := phaseInvFun j
       left_inv := phaseInvFun_phaseFun j
       right_inv := phaseFun_phaseInvFun j
       map_mul' := phaseFun_mul hp j }
    (phaseFun_scalar j)

/-- The qudit multiplier gate `M_{j, a}` (`a : (ZMod p)ˣ`) as an element of `QuditPauliAut p ι`
(Gottesman, Section 8.3). -/
def mulGate (j : ι) (a : (ZMod p)ˣ) : QuditPauliAut p ι :=
  mk { toFun := mulGateFun j a
       invFun := mulGateFun j a⁻¹
       left_inv := fun P => by rw [mulGateFun_mulGateFun, inv_mul_cancel, mulGateFun_one]
       right_inv := fun P => by rw [mulGateFun_mulGateFun, mul_inv_cancel, mulGateFun_one]
       map_mul' := mulGateFun_mul j a }
    (mulGateFun_scalar j a)

/-- The qudit controlled-ADD gate `SUM_{c, t}` (`c ≠ t`) as an element of `QuditPauliAut p ι`
(Gottesman, Section 8.3). -/
def sumGate (c t : ι) (h : c ≠ t) : QuditPauliAut p ι :=
  mk { toFun := sumGateFun c t
       invFun := sumGateInvFun c t
       left_inv := sumGateInvFun_sumGateFun h
       right_inv := sumGateFun_sumGateInvFun h
       map_mul' := sumGateFun_mul h }
    (sumGateFun_scalar c t)

@[simp] theorem fourier_apply (j : ι) (P : QuditPauli p ι) :
    fourier j P = fourierFun j P := rfl

@[simp] theorem phaseGate_apply (hp : Odd p) (j : ι) (P : QuditPauli p ι) :
    phaseGate hp j P = phaseFun j P := rfl

@[simp] theorem mulGate_apply (j : ι) (a : (ZMod p)ˣ) (P : QuditPauli p ι) :
    mulGate j a P = mulGateFun j a P := rfl

@[simp] theorem sumGate_apply (c t : ι) (h : c ≠ t) (P : QuditPauli p ι) :
    sumGate c t h P = sumGateFun c t P := rfl

/-! ### Conjugation tables of the Section 8.3 generators -/

/-- `F_j X_j F_j† = Z_j`. -/
theorem fourier_X (j : ι) : fourier j (X j : QuditPauli p ι) = Z j := by
  ext i
  · by_cases h : i = j <;> simp [fourierFun, h]
  · by_cases h : i = j <;> simp [fourierFun, h]
  · simp [fourierFun]

/-- `F_j Z_j F_j† = X_j⁻¹`. -/
theorem fourier_Z (j : ι) : fourier j (Z j : QuditPauli p ι) = (X j)⁻¹ := by
  ext i
  · by_cases h : i = j <;> simp [fourierFun, h]
  · by_cases h : i = j <;> simp [fourierFun, h]
  · simp [fourierFun]

theorem fourier_apply_of_eq_zero (j : ι) {P : QuditPauli p ι} (hx : P.x j = 0) (hz : P.z j = 0) :
    fourier j P = P := by
  ext i
  · by_cases h : i = j <;> simp [fourierFun, h, hx, hz]
  · by_cases h : i = j <;> simp [fourierFun, h, hx, hz]
  · simp [fourierFun, hx]

/-- `F_j^4 = 1` on `QuditPauli p ι`. -/
theorem fourier_pow_four (j : ι) : (fourier (p := p) j) ^ 4 = 1 := by
  refine ext fun P => ?_
  ext i
  · by_cases h : i = j <;> simp [pow_succ, fourierFun, h]
  · by_cases h : i = j <;> simp [pow_succ, fourierFun, h]
  · simp only [pow_succ, pow_zero, one_mul, mul_apply, fourier_apply, fourierFun,
      Function.update_self, one_apply]
    ring

/-- `P_j X_j P_j† = X_j Z_j` for odd prime `p`. -/
theorem phaseGate_X (hp : Odd p) (j : ι) : phaseGate hp j (X j : QuditPauli p ι) = X j * Z j := by
  ext i
  · simp [phaseFun]
  · by_cases h : i = j <;> simp [phaseFun, h]
  · simp [phaseFun]

/-- `P_j Z_j P_j† = Z_j` for odd prime `p`. -/
theorem phaseGate_Z (hp : Odd p) (j : ι) : phaseGate hp j (Z j : QuditPauli p ι) = Z j := by
  ext i
  · rfl
  · by_cases h : i = j <;> simp [phaseFun, h]
  · simp [phaseFun]

theorem phaseGate_apply_of_eq_zero (hp : Odd p) (j : ι) {P : QuditPauli p ι} (hx : P.x j = 0) :
    phaseGate hp j P = P := by
  ext i
  · rfl
  · by_cases h : i = j <;> simp [phaseFun, h, hx]
  · simp [phaseFun, hx]

/-- `M_{j, a} X_j M_{j, a}† = X_j^a`. -/
theorem mulGate_X (j : ι) (a : (ZMod p)ˣ) :
    mulGate j a (X j : QuditPauli p ι) = (X j) ^ (a : ZMod p).val := by
  rw [X_pow, ZMod.natCast_zmod_val]
  ext i
  · by_cases h : i = j <;> simp [-ZMod.inv_coe_unit, mulGateFun, h]
  · by_cases h : i = j <;> simp [-ZMod.inv_coe_unit, mulGateFun, h]
  · rfl

/-- `M_{j, a} Z_j M_{j, a}† = Z_j^(a⁻¹)`. -/
theorem mulGate_Z (j : ι) (a : (ZMod p)ˣ) :
    mulGate j a (Z j : QuditPauli p ι) = (Z j) ^ ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val := by
  rw [Z_pow, ZMod.natCast_zmod_val]
  ext i
  · by_cases h : i = j <;> simp [-ZMod.inv_coe_unit, mulGateFun, h]
  · by_cases h : i = j <;> simp [-ZMod.inv_coe_unit, mulGateFun, h]
  · rfl

/-- `SUM_{c, t} X_c SUM_{c, t}† = X_c X_t`. -/
theorem sumGate_X_control (c t : ι) (h : c ≠ t) :
    sumGate c t h (X c : QuditPauli p ι) = X c * X t := by
  ext i
  · by_cases hi : i = t <;> simp [sumGateFun, hi, h.symm, Pi.single_apply]
  · by_cases hi : i = c <;> simp [sumGateFun, hi]
  · simp [sumGateFun]

/-- `SUM_{c, t} X_t SUM_{c, t}† = X_t`. -/
theorem sumGate_X_target (c t : ι) (h : c ≠ t) :
    sumGate c t h (X t : QuditPauli p ι) = X t := by
  ext i
  · by_cases hi : i = t <;> simp [sumGateFun, hi, h]
  · by_cases hi : i = c <;> simp [sumGateFun, hi]
  · simp [sumGateFun]

/-- `SUM_{c, t} Z_c SUM_{c, t}† = Z_c`. -/
theorem sumGate_Z_control (c t : ι) (h : c ≠ t) :
    sumGate c t h (Z c : QuditPauli p ι) = Z c := by
  ext i
  · by_cases hi : i = t <;> simp [sumGateFun, hi]
  · by_cases hi : i = c <;> simp [sumGateFun, hi, h.symm]
  · simp [sumGateFun]

/-- `SUM_{c, t} Z_t SUM_{c, t}† = Z_c⁻¹ Z_t`. -/
theorem sumGate_Z_target (c t : ι) (h : c ≠ t) :
    sumGate c t h (Z t : QuditPauli p ι) = (Z c)⁻¹ * Z t := by
  ext i
  · by_cases hi : i = t <;> simp [sumGateFun, hi]
  · by_cases hi : i = c <;> simp [sumGateFun, hi, h, Pi.single_apply]
  · simp [sumGateFun]

/-! ### Symplectic matrices of the Section 8.3 generators -/

/-- The symplectic matrix of the qudit Fourier gate `F_j` over `ZMod p`. -/
theorem symplecticMatrix_fourier (j : ι) :
    (fourier (p := p) j).symplecticMatrix =
      Matrix.fromBlocks (1 - Matrix.single j j 1) (-Matrix.single j j 1)
        (Matrix.single j j 1) (1 - Matrix.single j j 1) := by
  ext (r | r) (c | c) <;>
    simp [symplecticMatrix_apply, fourierFun, GenPauli.toSymp, Pi.single_apply,
      Matrix.single_apply, Matrix.one_apply, Function.update_apply] <;>
    grind

/-- The symplectic matrix of the qudit phase gate `P_j` over `ZMod p`. -/
theorem symplecticMatrix_phaseGate (hp : Odd p) (j : ι) :
    (phaseGate hp j).symplecticMatrix =
      Matrix.fromBlocks 1 0 (Matrix.single j j 1) 1 := by
  ext (r | r) (c | c) <;>
    simp [symplecticMatrix_apply, phaseFun, GenPauli.toSymp, Pi.single_apply,
      Matrix.single_apply, Matrix.one_apply, Function.update_apply] <;>
    grind

/-- The symplectic matrix of the qudit multiplier gate `M_{j, a}` over `ZMod p`. -/
theorem symplecticMatrix_mulGate (j : ι) (a : (ZMod p)ˣ) :
    (mulGate j a).symplecticMatrix =
      Matrix.fromBlocks (1 + Matrix.single j j ((a : ZMod p) - 1)) 0 0
        (1 + Matrix.single j j (((a⁻¹ : (ZMod p)ˣ) : ZMod p) - 1)) := by
  ext (r | r) (c | c) <;>
    simp [-ZMod.inv_coe_unit, symplecticMatrix_apply, mulGateFun, GenPauli.toSymp, Pi.single_apply,
      Matrix.single_apply, Matrix.one_apply, Function.update_apply] <;>
    grind

/-- The symplectic matrix of the qudit controlled-ADD gate `SUM_{c, t}` over `ZMod p`. -/
theorem symplecticMatrix_sumGate (c t : ι) (h : c ≠ t) :
    (sumGate (p := p) c t h).symplecticMatrix =
      Matrix.fromBlocks (1 + Matrix.single t c 1) 0 0 (1 - Matrix.single c t 1) := by
  ext (r | r) (k | k) <;>
    simp [symplecticMatrix_apply, sumGateFun, GenPauli.toSymp, Pi.single_apply,
      Matrix.single_apply, Matrix.one_apply, Function.update_apply] <;>
    grind

end QuditPauliAut

/-! ### Unitary matrices of qudit Clifford gates and the unitary qudit Clifford group -/

namespace Qudit

variable {p : ℕ} [Fact p.Prime]

/-- The single-qudit Fourier (Hadamard) matrix `(1/√p) (ω^(y x))_{y, x}`
(Gottesman, Section 8.3). -/
noncomputable def fourier (p : ℕ) [Fact p.Prime] : Matrix (ZMod p) (ZMod p) ℂ :=
  ((Real.sqrt p : ℝ) : ℂ)⁻¹ • Matrix.of fun y x => QuditPauli.phaseChar p (y * x)

/-- The single-qudit phase gate matrix `diag(ω^(2⁻¹ x (x - 1)))` for odd prime `p`
(Gottesman, Section 8.3; `quant-ph/9802007`). -/
noncomputable def phase (p : ℕ) [Fact p.Prime] : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.diagonal fun a : ZMod p => QuditPauli.phaseChar p ((2 : ZMod p)⁻¹ * a * (a - 1))

/-- The single-qudit shift matrix `X |x⟩ = |x + 1⟩`. -/
def matX (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun y x => if y = x + 1 then 1 else 0

/-- The single-qudit inverse shift matrix `X⁻¹ |x⟩ = |x - 1⟩`. -/
def matXInv (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun y x => if y = x + (-1) then 1 else 0

/-- The single-qudit clock matrix `Z |x⟩ = ω^x |x⟩`. -/
noncomputable def matZ (p : ℕ) [Fact p.Prime] : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.diagonal fun a : ZMod p => QuditPauli.phaseChar p a

/-- The single-qudit matrix `X Z`, with `(X Z) |x⟩ = ω^x |x + 1⟩`. -/
noncomputable def matXZ (p : ℕ) [Fact p.Prime] : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun y x => if y = x + 1 then QuditPauli.phaseChar p x else 0

/-- A single-qudit operator `K` acting on site `j` of a qudit register `ι → ZMod p`, with the
identity on all other sites. -/
noncomputable def onSite {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (K : Matrix (ZMod p) (ZMod p) ℂ) : Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  Matrix.piKronecker (Function.update (fun _ => (1 : Matrix (ZMod p) (ZMod p) ℂ)) j K)

omit [Fact p.Prime] in
@[simp] theorem onSite_one {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    onSite (p := p) j 1 = 1 := by
  unfold onSite
  rw [Function.update_eq_self_iff.2 rfl]
  exact Matrix.piKronecker_one

theorem onSite_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (K L : Matrix (ZMod p) (ZMod p) ℂ) :
    onSite j K * onSite j L = onSite j (K * L) := by
  unfold onSite
  rw [Matrix.piKronecker_mul]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

omit [Fact p.Prime] in
theorem onSite_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    (onSite j K)ᴴ = onSite j Kᴴ := by
  unfold onSite
  rw [Matrix.conjTranspose_piKronecker]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

omit [Fact p.Prime] in
theorem onSite_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (t s : ι → ZMod p) :
    onSite j K t s = if ∀ i ≠ j, t i = s i then K (t j) (s j) else 0 := by
  unfold onSite
  rw [Matrix.piKronecker_update_apply]
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_compl,
    Finset.mem_singleton, mul_ite, mul_one, mul_zero]

theorem onSite_mul_comm {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (K L : Matrix (ZMod p) (ZMod p) ℂ) :
    onSite i K * onSite j L = onSite j L * onSite i K := by
  unfold onSite
  rw [Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1
  funext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

omit [Fact p.Prime] in
theorem onSite_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (d : ZMod p → ℂ) :
    onSite j (Matrix.diagonal d) = Matrix.diagonal (fun s : ι → ZMod p => d (s j)) := by
  ext t s
  rw [onSite_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hts : t = s
  · subst hts; simp
  · rw [ite_eq_right hts]
    split_ifs with h1 h2
    · exact absurd (funext fun i => by by_cases hi : i = j <;> simp_all) hts
    · rfl
    · rfl

/-- The permutation matrix sending basis vector `|s⟩` to `|e s⟩`. -/
def permMatrix {α : Type*} [DecidableEq α] (e : Equiv.Perm α) : Matrix α α ℂ :=
  Matrix.of fun t s => if t = e s then 1 else 0

theorem permMatrix_apply {α : Type*} [DecidableEq α] (e : Equiv.Perm α) (t s : α) :
    permMatrix e t s = if t = e s then 1 else 0 := rfl

theorem permMatrix_conjTranspose {α : Type*} [DecidableEq α] (e : Equiv.Perm α) :
    (permMatrix e)ᴴ = permMatrix e.symm := by
  ext t s
  rw [Matrix.conjTranspose_apply, permMatrix_apply, permMatrix_apply]
  have hiff : s = e t ↔ t = e.symm s := by
    constructor
    · intro h; simp [h]
    · intro h; simp [h]
  simp only [hiff]
  split_ifs <;> simp

theorem mul_permMatrix_apply {α : Type*} [Fintype α] [DecidableEq α] (e : Equiv.Perm α)
    (M : Matrix α α ℂ) (t s : α) :
    (M * permMatrix e) t s = M t (e s) := by
  simp only [Matrix.mul_apply, permMatrix_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem permMatrix_mul_apply {α : Type*} [Fintype α] [DecidableEq α] (e : Equiv.Perm α)
    (M : Matrix α α ℂ) (t s : α) :
    (permMatrix e * M) t s = M (e.symm t) s := by
  simp only [Matrix.mul_apply, permMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (e.symm t)]
  · simp
  · intro u _ hu
    have hne : t ≠ e u := fun heq => hu (by rw [heq, Equiv.symm_apply_apply])
    simp [hne]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

theorem permMatrix_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α] (e : Equiv.Perm α) :
    permMatrix e ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, permMatrix_conjTranspose]
  ext t s
  simp only [permMatrix_mul_apply, permMatrix_apply, Matrix.one_apply, Equiv.symm_symm,
    e.injective.eq_iff]

end Qudit

namespace QuditPauli

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The qudit Pauli matrices as elements of the unitary group on `ι → ZMod p`. -/
noncomputable def toUnitary : QuditPauli p ι →* Matrix.unitaryGroup (ι → ZMod p) ℂ :=
  (toMatrix (d := p) (ι := ι)).codRestrict (Matrix.unitaryGroup (ι → ZMod p) ℂ)
    toMatrix_mem_unitaryGroup

@[simp] theorem coe_toUnitary (P : QuditPauli p ι) :
    (toUnitary P : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) = toMatrix P := rfl

theorem toUnitary_injective : Function.Injective (toUnitary (p := p) (ι := ι)) :=
  fun _ _ h => toMatrix_injective (congrArg Subtype.val h)

/-- Identification of `QuditPauli p ι` with its image in the unitary group. -/
noncomputable def equivRange : QuditPauli p ι ≃* (toUnitary (p := p) (ι := ι)).range :=
  MonoidHom.ofInjective toUnitary_injective

end QuditPauli

/-- The unitary qudit Clifford group on sites `ι` of prime local dimension `p`: the normalizer
of the qudit Pauli group inside `Matrix.unitaryGroup (ι → ZMod p) ℂ`
(Gottesman, Section 8.3). -/
noncomputable def QuditClifford (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (Matrix.unitaryGroup (ι → ZMod p) ℂ) :=
  Subgroup.normalizer
    ((QuditPauli.toUnitary (p := p) (ι := ι)).range : Set (Matrix.unitaryGroup (ι → ZMod p) ℂ))

namespace QuditClifford

open QuditPauli

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mul_conjTranspose_self (U : Matrix.unitaryGroup (ι → ZMod p) ℂ) :
    (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) *
      (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ)ᴴ = 1 :=
  Unitary.mul_star_self_of_mem U.property

theorem conjTranspose_mul_self (U : Matrix.unitaryGroup (ι → ZMod p) ℂ) :
    (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ)ᴴ *
      (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) = 1 :=
  Unitary.star_mul_self_of_mem U.property

/-- Two unitaries with the same conjugation action on `QuditPauli p ι` differ by a global phase. -/
theorem exists_smul_eq_of_forall_conj_eq {U V : Matrix (ι → ZMod p) (ι → ZMod p) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ) (hV : V ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ)
    (h : ∀ P : QuditPauli p ι, U * toMatrix P * Uᴴ = V * toMatrix P * Vᴴ) :
    ∃ c : ℂ, star c * c = 1 ∧ U = c • V :=
  Matrix.exists_smul_eq_of_forall_conj_eq
    (GenPauli.span_range_toMatrix_ofSymp (phaseChar p) (isPrimitive_phaseChar_id p))
    hU hV (by rintro _ ⟨v, rfl⟩; exact h _)

/-- A unitary lies in `QuditClifford p ι` iff it conjugates every qudit Pauli matrix to a qudit
Pauli matrix. -/
theorem mem_iff {U : Matrix.unitaryGroup (ι → ZMod p) ℂ} :
    U ∈ QuditClifford p ι ↔ ∀ P : QuditPauli p ι, ∃ Q : QuditPauli p ι,
      (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) * toMatrix P *
        (U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ)ᴴ = toMatrix Q := by
  constructor
  · intro hU P
    obtain ⟨Q, hQ⟩ := (hU (toUnitary P)).mp ⟨P, rfl⟩
    exact ⟨Q, (congrArg Subtype.val hQ).symm⟩
  · intro h
    choose φ hφ using h
    have hφ' : ∀ P, U * toUnitary P * U⁻¹ = toUnitary (φ P) := fun P => Subtype.ext (hφ P)
    have hinj : Function.Injective φ := fun P P' hPP' => toUnitary_injective <|
      mul_left_cancel (mul_right_cancel ((hφ' P).trans (hPP' ▸ (hφ' P').symm)))
    intro M
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨φ P, (hφ' P).symm⟩
    · rintro ⟨Q, hQ⟩
      obtain ⟨P, rfl⟩ := (Finite.injective_iff_surjective.mp hinj) Q
      exact ⟨P, mul_left_cancel (mul_right_cancel ((hφ' P).trans hQ))⟩

/-- The qudit Pauli group embedded inside `QuditClifford p ι`. -/
noncomputable def ofPauli : QuditPauli p ι →* QuditClifford p ι :=
  (toUnitary (p := p) (ι := ι)).codRestrict (QuditClifford p ι)
    fun Q => Subgroup.le_normalizer ⟨Q, rfl⟩

@[simp] theorem coe_ofPauli (Q : QuditPauli p ι) :
    ((ofPauli Q : Matrix.unitaryGroup (ι → ZMod p) ℂ) :
      Matrix (ι → ZMod p) (ι → ZMod p) ℂ) = toMatrix Q := rfl

/-- The conjugation action of `QuditClifford p ι` on `QuditPauli p ι`. -/
noncomputable def conjMulAut : QuditClifford p ι →* MulAut (QuditPauli p ι) :=
  (MulAut.congr (equivRange (p := p) (ι := ι)).symm).toMonoidHom.comp
    (Subgroup.normalizerMonoidHom (toUnitary (p := p) (ι := ι)).range)

theorem toMatrix_conjMulAut (U : QuditClifford p ι) (P : QuditPauli p ι) :
    toMatrix (conjMulAut U P) =
      ((U : Matrix.unitaryGroup (ι → ZMod p) ℂ) : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) *
        toMatrix P *
        ((U : Matrix.unitaryGroup (ι → ZMod p) ℂ) : Matrix (ι → ZMod p) (ι → ZMod p) ℂ)ᴴ :=
  congrArg (fun x : (toUnitary (p := p) (ι := ι)).range =>
    ((x : Matrix.unitaryGroup (ι → ZMod p) ℂ) : Matrix (ι → ZMod p) (ι → ZMod p) ℂ))
    ((equivRange (p := p) (ι := ι)).apply_symm_apply
      (Subgroup.normalizerMonoidHom (toUnitary (p := p) (ι := ι)).range U (equivRange P)))

theorem conjMulAut_scalar (U : QuditClifford p ι) (k : ZMod p) :
    conjMulAut U (scalar k) = scalar k := by
  apply toMatrix_injective
  rw [toMatrix_conjMulAut, toMatrix_scalar, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    mul_conjTranspose_self]

/-- Conjugation by a qudit Clifford unitary as a homomorphism
`QuditClifford p ι →* QuditPauliAut p ι`. -/
noncomputable def conjAut : QuditClifford p ι →* QuditPauliAut p ι :=
  (conjMulAut (p := p) (ι := ι)).codRestrict (QuditPauli.phaseFixing p ι) conjMulAut_scalar

theorem toMatrix_conjAut (U : QuditClifford p ι) (P : QuditPauli p ι) :
    toMatrix (conjAut U P) =
      ((U : Matrix.unitaryGroup (ι → ZMod p) ℂ) : Matrix (ι → ZMod p) (ι → ZMod p) ℂ) *
        toMatrix P *
        ((U : Matrix.unitaryGroup (ι → ZMod p) ℂ) : Matrix (ι → ZMod p) (ι → ZMod p) ℂ)ᴴ :=
  toMatrix_conjMulAut U P

/-- A unitary intertwining every qudit Pauli matrix `P` with `φ P` lies in `QuditClifford p ι`
and induces `φ` under conjugation. -/
theorem exists_conjAut_eq_of_forall_mul_eq {U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ) (φ : QuditPauliAut p ι)
    (h : ∀ P : QuditPauli p ι, U * toMatrix P = toMatrix (φ P) * U) :
    ∃ hC : (⟨U, hU⟩ : Matrix.unitaryGroup (ι → ZMod p) ℂ) ∈ QuditClifford p ι,
      conjAut ⟨⟨U, hU⟩, hC⟩ = φ := by
  have hconj : ∀ P : QuditPauli p ι, U * toMatrix P * Uᴴ = toMatrix (φ P) := fun P => by
    rw [h, Matrix.mul_assoc, mul_conjTranspose_self ⟨U, hU⟩, Matrix.mul_one]
  exact ⟨mem_iff.mpr fun P => ⟨φ P, hconj P⟩,
    QuditPauliAut.ext fun P => toMatrix_injective ((toMatrix_conjAut _ P).trans (hconj P))⟩

theorem conjAut_ofPauli (Q : QuditPauli p ι) : conjAut (ofPauli Q) = QuditPauliAut.inner Q := by
  refine QuditPauliAut.ext fun P => toMatrix_injective ?_
  rw [toMatrix_conjAut, coe_ofPauli, conjTranspose_toMatrix, QuditPauliAut.inner_apply, map_mul,
    map_mul]

/-- The kernel of `QuditClifford.conjAut` consists precisely of scalar unitaries `c • 1`. -/
theorem mem_ker_conjAut {U : QuditClifford p ι} :
    U ∈ (conjAut (p := p) (ι := ι)).ker ↔
      ∃ c : ℂ, ((U : Matrix.unitaryGroup (ι → ZMod p) ℂ) :
        Matrix (ι → ZMod p) (ι → ZMod p) ℂ) = c • 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hU
    obtain ⟨c, -, hc⟩ := exists_smul_eq_of_forall_conj_eq (U : Matrix.unitaryGroup _ ℂ).property
      (Matrix.unitaryGroup (ι → ZMod p) ℂ).one_mem fun P => by
        rw [← toMatrix_conjAut, hU, QuditPauliAut.one_apply, Matrix.conjTranspose_one,
          Matrix.one_mul, Matrix.mul_one]
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    refine QuditPauliAut.ext fun P => toMatrix_injective ?_
    have hcomm : Commute ((U : Matrix.unitaryGroup (ι → ZMod p) ℂ) :
        Matrix (ι → ZMod p) (ι → ZMod p) ℂ) (toMatrix P) := by
      rw [hc]
      exact (Commute.one_left _).smul_left c
    rw [toMatrix_conjAut, hcomm.eq, Matrix.mul_assoc, mul_conjTranspose_self, Matrix.mul_one,
      QuditPauliAut.one_apply]

/-- The symplectic homomorphism `QuditClifford p ι →* Matrix.symplecticGroup ι (ZMod p)`. -/
noncomputable def toSympHom : QuditClifford p ι →* Matrix.symplecticGroup ι (ZMod p) :=
  QuditPauliAut.toSympHom.comp conjAut

/-! ### Exact unitary matrices for all Section 8.3 generators -/

/-- The qudit Fourier (Hadamard) gate matrix `F_j` on register `ι → ZMod p`
(Gottesman, Section 8.3). -/
noncomputable def fourierMatrix (j : ι) : Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  Qudit.onSite j (Qudit.fourier p)

/-- The qudit phase gate matrix `P_j` on register `ι → ZMod p` (for odd prime `p`,
Gottesman, Section 8.3). -/
noncomputable def phaseMatrix (j : ι) : Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  Qudit.onSite j (Qudit.phase p)

/-- The bijection `|s⟩ ↦ |s[j ↦ a * s j]⟩` underlying the qudit multiplier gate `M_{j, a}`. -/
def mulEquiv (j : ι) (a : (ZMod p)ˣ) : Equiv.Perm (ι → ZMod p) where
  toFun s := Function.update s j ((a : ZMod p) * s j)
  invFun s := Function.update s j (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * s j)
  left_inv s := by
    ext i
    by_cases h : i = j
    · subst h
      simp only [Function.update_self, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mul]
    · simp only [Function.update_of_ne h]
  right_inv s := by
    ext i
    by_cases h : i = j
    · subst h
      simp only [Function.update_self, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mul]
    · simp only [Function.update_of_ne h]

/-- The qudit multiplier gate matrix `M_{j, a}` sending `|x⟩ ↦ |x[j ↦ a * x j]⟩`
(Gottesman, Section 8.3). -/
def mulGateMatrix (j : ι) (a : (ZMod p)ˣ) : Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  Qudit.permMatrix (mulEquiv j a)

/-- The bijection `|s⟩ ↦ |s[t ↦ s t + s c]⟩` underlying `SUM_{c, t}` (`c ≠ t`). -/
def sumEquiv (c t : ι) (h : c ≠ t) : Equiv.Perm (ι → ZMod p) where
  toFun s := Function.update s t (s t + s c)
  invFun s := Function.update s t (s t - s c)
  left_inv s := by
    ext i
    by_cases hi : i = t
    · subst hi; simp [h]
    · simp [hi]
  right_inv s := by
    ext i
    by_cases hi : i = t
    · subst hi; simp [h]
    · simp [hi]

/-- The qudit controlled-ADD gate matrix `SUM_{c, t}` sending `|x⟩ ↦ |x[t ↦ x t + x c]⟩`
(Gottesman, Section 8.3). -/
def sumGateMatrix (c t : ι) (h : c ≠ t) : Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  Qudit.permMatrix (sumEquiv c t h)

theorem fourierMatrix_apply (j : ι) (y x : ι → ZMod p) :
    fourierMatrix (p := p) j y x =
      if ∀ k ≠ j, y k = x k then
        ((Real.sqrt p : ℝ) : ℂ)⁻¹ * phaseChar p (y j * x j)
      else 0 := by
  rw [fourierMatrix, Qudit.onSite_apply]
  simp [Qudit.fourier]

theorem phaseMatrix_eq_diagonal (j : ι) :
    phaseMatrix (p := p) j =
      Matrix.diagonal fun x : ι → ZMod p => phaseChar p ((2 : ZMod p)⁻¹ * x j * (x j - 1)) :=
  Qudit.onSite_diagonal j _

omit [Fact p.Prime] in
private theorem inv_sqrt_p_mul_self :
    ((Real.sqrt p : ℝ) : ℂ)⁻¹ * ((Real.sqrt p : ℝ) : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p),
    Complex.ofReal_natCast]

private theorem qudit_fourier_conjTranspose_mul_self :
    (Qudit.fourier p)ᴴ * Qudit.fourier p = 1 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hstar : star (((Real.sqrt p : ℝ) : ℂ)⁻¹) = ((Real.sqrt p : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ext a b
  rw [Qudit.fourier, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hstar, inv_sqrt_p_mul_self, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ u : ZMod p, (Matrix.of fun y x : ZMod p => phaseChar p (y * x))ᴴ a u *
          (Matrix.of fun y x : ZMod p => phaseChar p (y * x)) u b =
        ∑ u : ZMod p, phaseChar p ((b - a) * u) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, GenPauli.star_addChar,
      ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hsum, sum_phaseChar_mul]
  split_ifs with h1 h2 h3
  · exact inv_mul_cancel₀ hp_ne
  · exact absurd (sub_eq_zero.1 h1).symm h2
  · exact absurd (sub_eq_zero.2 h3.symm) h1
  · exact mul_zero _

/-- The qudit Fourier gate `F_j` is unitary. -/
theorem fourierMatrix_mem_unitaryGroup (j : ι) :
    fourierMatrix (p := p) j ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, fourierMatrix,
    Qudit.onSite_conjTranspose, Qudit.onSite_mul, qudit_fourier_conjTranspose_mul_self,
    Qudit.onSite_one]

/-- The qudit phase gate `P_j` is unitary. -/
theorem phaseMatrix_mem_unitaryGroup (j : ι) :
    phaseMatrix (p := p) j ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, phaseMatrix_eq_diagonal,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with s
  rw [Pi.star_apply, GenPauli.star_addChar, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one]

/-- The qudit multiplier gate `M_{j, a}` is unitary. -/
theorem mulGateMatrix_mem_unitaryGroup (j : ι) (a : (ZMod p)ˣ) :
    mulGateMatrix j a ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ :=
  Qudit.permMatrix_mem_unitaryGroup _

/-- The qudit controlled-ADD gate `SUM_{c, t}` is unitary. -/
theorem sumGateMatrix_mem_unitaryGroup (c t : ι) (h : c ≠ t) :
    sumGateMatrix (p := p) c t h ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ :=
  Qudit.permMatrix_mem_unitaryGroup _

private theorem mul_toMatrix_of_generators {U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ) (φ : QuditPauliAut p ι)
    (hX : ∀ i, U * toMatrix (X i) = toMatrix (φ (X i)) * U)
    (hZ : ∀ i, U * toMatrix (Z i) = toMatrix (φ (Z i)) * U) (P : QuditPauli p ι) :
    U * toMatrix P = toMatrix (φ P) * U := by
  have hU1 : U * Uᴴ = 1 := mul_conjTranspose_self ⟨U, hU⟩
  have hU2 : Uᴴ * U = 1 := conjTranspose_mul_self ⟨U, hU⟩
  let f : QuditPauli p ι →* Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
    { toFun := fun Q => U * toMatrix Q * Uᴴ
      map_one' := by simp [hU1]
      map_mul' := fun Q R => by
        simp only [map_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ, hU2, Matrix.one_mul] }
  let g : QuditPauli p ι →* Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
    toMatrix.comp (QuditPauliAut.toMulAut φ).toMonoidHom
  have hfg : f = g := QuditPauli.hom_ext
    (by
      change U * toMatrix (scalar 1) * Uᴴ = toMatrix (φ (scalar 1))
      rw [QuditPauliAut.apply_scalar, toMatrix_scalar, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hU1])
    (fun i => by
      change U * toMatrix (X i) * Uᴴ = toMatrix (φ (X i))
      rw [hX i, Matrix.mul_assoc, hU1, Matrix.mul_one])
    (fun i => by
      change U * toMatrix (Z i) * Uᴴ = toMatrix (φ (Z i))
      rw [hZ i, Matrix.mul_assoc, hU1, Matrix.mul_one])
  have hP : U * toMatrix P * Uᴴ = toMatrix (φ P) := DFunLike.congr_fun hfg P
  calc U * toMatrix P = U * toMatrix P * (Uᴴ * U) := by rw [hU2, Matrix.mul_one]
    _ = (U * toMatrix P * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    _ = toMatrix (φ P) * U := by rw [hP]

omit [Fintype ι] in
private theorem eq_add_single_iff (j : ι) (c : ZMod p) (t s : ι → ZMod p) :
    t = s + Pi.single j c ↔ (∀ i ≠ j, t i = s i) ∧ t j = s j + c := by
  constructor
  · intro ht
    refine ⟨fun i hi => ?_, ?_⟩
    · simpa [Pi.single_eq_of_ne hi] using congrFun ht i
    · simpa using congrFun ht j
  · rintro ⟨hne, hj⟩
    ext i
    by_cases hi : i = j
    · subst hi; simpa using hj
    · simp [Pi.single_eq_of_ne hi, hne i hi]

private theorem toMatrix_X_eq_onSite (j : ι) :
    toMatrix (X j : QuditPauli p ι) = Qudit.onSite j (Qudit.matX p) := by
  ext t s
  rw [toMatrix_X_apply, Qudit.onSite_apply]
  simp only [eq_add_single_iff j 1, Qudit.matX, Matrix.of_apply]
  split_ifs <;> simp_all

private theorem toMatrix_X_inv_eq_onSite (j : ι) :
    toMatrix ((X j : QuditPauli p ι)⁻¹) = Qudit.onSite j (Qudit.matXInv p) := by
  ext t s
  rw [toMatrix_apply, Qudit.onSite_apply]
  have hx : ((X j : QuditPauli p ι)⁻¹).x = Pi.single j (-1 : ZMod p) := by
    ext i; by_cases hi : i = j <;> simp [hi]
  have hz : ((X j : QuditPauli p ι)⁻¹).z = 0 := by simp
  have hph : ((X j : QuditPauli p ι)⁻¹).phase = 0 := by simp
  rw [hx, hz, hph, zero_dotProduct, AddChar.map_zero_eq_one, mul_one]
  simp only [eq_add_single_iff j (-1), Qudit.matXInv, Matrix.of_apply]
  split_ifs <;> simp_all

private theorem toMatrix_Z_eq_onSite (j : ι) :
    toMatrix (Z j : QuditPauli p ι) = Qudit.onSite j (Qudit.matZ p) := by
  ext t s
  rw [toMatrix_Z_apply, Qudit.onSite_apply]
  have h : t = s ↔ (∀ i ≠ j, t i = s i) ∧ t j = s j := by
    constructor
    · intro ht; exact ⟨fun i _ => congrFun ht i, congrFun ht j⟩
    · rintro ⟨hne, hj⟩; ext i; by_cases hi : i = j <;> simp_all
  simp only [h, Qudit.matZ, Matrix.diagonal_apply]
  split_ifs <;> simp_all

private theorem toMatrix_X_mul_Z_eq_onSite (j : ι) :
    toMatrix (X j * Z j : QuditPauli p ι) = Qudit.onSite j (Qudit.matXZ p) := by
  ext t s
  rw [toMatrix_apply, Qudit.onSite_apply]
  have hx : (X j * Z j : QuditPauli p ι).x = Pi.single j 1 := by simp
  have hz : (X j * Z j : QuditPauli p ι).z = Pi.single j 1 := by simp
  have hph : (X j * Z j : QuditPauli p ι).phase = 0 := by simp
  rw [hx, hz, hph, AddChar.map_zero_eq_one, one_mul, single_dotProduct, one_mul]
  simp only [eq_add_single_iff j 1, Qudit.matXZ, Matrix.of_apply]
  split_ifs <;> simp_all

/-- Exact conjugation action of the qudit Fourier gate matrix `F_j`:
`F_j * toMatrix P = toMatrix (fourier j P) * F_j` (in particular `F_j X_j F_j† = Z_j` and
`F_j Z_j F_j† = X_j⁻¹`; Gottesman, Section 8.3). -/
theorem fourierMatrix_mul_toMatrix (j : ι) (P : QuditPauli p ι) :
    fourierMatrix j * toMatrix P = toMatrix (QuditPauliAut.fourier j P) * fourierMatrix j := by
  refine mul_toMatrix_of_generators (fourierMatrix_mem_unitaryGroup j) (QuditPauliAut.fourier j)
    (fun i => ?_) (fun i => ?_) P
  · by_cases hij : i = j
    · subst hij
      rw [QuditPauliAut.fourier_X, fourierMatrix, toMatrix_X_eq_onSite, toMatrix_Z_eq_onSite,
        Qudit.onSite_mul, Qudit.onSite_mul]
      congr 1
      ext y x
      simp only [Matrix.mul_apply, Qudit.fourier, Qudit.matX, Qudit.matZ, Matrix.smul_apply,
        Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [mul_add, mul_one, AddChar.map_add_eq_mul]
      ring
    · rw [QuditPauliAut.fourier_apply_of_eq_zero j (by simp [hij]) (by simp), fourierMatrix,
        toMatrix_X_eq_onSite, Qudit.onSite_mul_comm (Ne.symm hij)]
  · by_cases hij : i = j
    · subst hij
      rw [QuditPauliAut.fourier_Z, fourierMatrix, toMatrix_Z_eq_onSite, toMatrix_X_inv_eq_onSite,
        Qudit.onSite_mul, Qudit.onSite_mul]
      congr 1
      ext y x
      simp only [Matrix.mul_apply, Qudit.fourier, Qudit.matZ, Qudit.matXInv, Matrix.smul_apply,
        Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_eq_single (y + 1)]
      · have h1 : y = y + 1 + (-1) := by ring
        rw [ite_eq_left h1, add_mul, one_mul, AddChar.map_add_eq_mul]
        ring
      · intro u _ hu
        have hne : y ≠ u + (-1) := fun heq => hu (by rw [heq]; ring)
        rw [ite_eq_right hne]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · rw [QuditPauliAut.fourier_apply_of_eq_zero j (by simp) (by simp [hij]), fourierMatrix,
        toMatrix_Z_eq_onSite, Qudit.onSite_mul_comm (Ne.symm hij)]

/-- Exact conjugation action of the qudit phase gate matrix `P_j` (for odd prime `p`):
`P_j * toMatrix P = toMatrix (phaseGate hp j P) * P_j` (in particular `P_j X_j P_j† = X_j Z_j`
and `P_j Z_j P_j† = Z_j`; Gottesman, Section 8.3). -/
theorem phaseMatrix_mul_toMatrix (hp : Odd p) (j : ι) (P : QuditPauli p ι) :
    phaseMatrix j * toMatrix P = toMatrix (QuditPauliAut.phaseGate hp j P) * phaseMatrix j := by
  have h2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := two_mul_inv_two_of_odd hp
  refine mul_toMatrix_of_generators (phaseMatrix_mem_unitaryGroup j)
    (QuditPauliAut.phaseGate hp j) (fun i => ?_) (fun i => ?_) P
  · by_cases hij : i = j
    · subst hij
      rw [QuditPauliAut.phaseGate_X, phaseMatrix, toMatrix_X_eq_onSite, toMatrix_X_mul_Z_eq_onSite,
        Qudit.onSite_mul, Qudit.onSite_mul]
      congr 1
      ext y x
      rw [Qudit.phase, Matrix.diagonal_mul, Matrix.mul_diagonal]
      simp only [Qudit.matX, Qudit.matXZ, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul]
      split_ifs with h
      · subst h
        rw [← AddChar.map_add_eq_mul]
        congr 1
        calc (2 : ZMod p)⁻¹ * (x + 1) * (x + 1 - 1)
            = (2 : ZMod p)⁻¹ * x * (x - 1) + ((2 : ZMod p) * (2 : ZMod p)⁻¹) * x := by ring
          _ = (2 : ZMod p)⁻¹ * x * (x - 1) + x := by rw [h2, one_mul]
          _ = x + (2 : ZMod p)⁻¹ * x * (x - 1) := add_comm _ _
      · rfl
    · rw [QuditPauliAut.phaseGate_apply_of_eq_zero hp j (by simp [hij]), phaseMatrix,
        toMatrix_X_eq_onSite, Qudit.onSite_mul_comm (Ne.symm hij)]
  · by_cases hij : i = j
    · subst hij
      rw [QuditPauliAut.phaseGate_Z, phaseMatrix, toMatrix_Z_eq_onSite,
        Qudit.onSite_mul, Qudit.onSite_mul]
      refine congrArg _ ?_
      rw [Qudit.phase, Qudit.matZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext a
      exact mul_comm _ _
    · rw [QuditPauliAut.phaseGate_apply_of_eq_zero hp j (by simp), phaseMatrix,
        toMatrix_Z_eq_onSite, Qudit.onSite_mul_comm (Ne.symm hij)]

/-- Exact conjugation action of the qudit multiplier gate matrix `M_{j, a}`:
`M_{j, a} * toMatrix P = toMatrix (mulGate j a P) * M_{j, a}` (Gottesman, Section 8.3). -/
theorem mulGateMatrix_mul_toMatrix (j : ι) (a : (ZMod p)ˣ) (P : QuditPauli p ι) :
    mulGateMatrix j a * toMatrix P =
      toMatrix (QuditPauliAut.mulGate j a P) * mulGateMatrix j a := by
  have ha : ((a⁻¹ : (ZMod p)ˣ) : ZMod p) * (a : ZMod p) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hadd : ∀ u v : ι → ZMod p, mulEquiv j a (u + v) = mulEquiv j a u + mulEquiv j a v := by
    intro u v
    ext i
    by_cases hi : i = j <;> simp [-ZMod.inv_coe_unit, mulEquiv, hi, mul_add]
  ext y x
  rw [mulGateMatrix, Qudit.permMatrix_mul_apply, Qudit.mul_permMatrix_apply,
    QuditPauliAut.mulGate_apply, toMatrix_apply, toMatrix_apply]
  have hcond :
      (mulEquiv j a).symm y = x + P.x ↔ y = mulEquiv j a x + (mulGateFun j a P).x := by
    change (mulEquiv j a).symm y = x + P.x ↔ y = mulEquiv j a x + mulEquiv j a P.x
    rw [← hadd]
    exact ⟨fun heq => by rw [← (mulEquiv j a).apply_symm_apply y, heq],
      fun heq => by rw [heq, (mulEquiv j a).symm_apply_apply]⟩
  have hdot : (mulGateFun j a P).z ⬝ᵥ mulEquiv j a x = P.z ⬝ᵥ x := by
    change Function.update P.z j (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * P.z j) ⬝ᵥ
        Function.update x j ((a : ZMod p) * x j) = P.z ⬝ᵥ x
    rw [update_dotProduct_update]
    simp only [↓reduceIte]
    calc P.z ⬝ᵥ x + P.z j * ((a : ZMod p) * x j - x j) +
          (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * P.z j - P.z j) * x j +
          (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * P.z j - P.z j) * ((a : ZMod p) * x j - x j)
        = P.z ⬝ᵥ x + (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * (a : ZMod p) - 1) * (P.z j * x j) := by ring
      _ = P.z ⬝ᵥ x := by rw [ha, sub_self, zero_mul, add_zero]
  simp only [hcond, hdot]
  rfl

/-- Exact conjugation action of the qudit controlled-ADD gate matrix `SUM_{c, t}` (`c ≠ t`):
`SUM_{c, t} * toMatrix P = toMatrix (sumGate c t h P) * SUM_{c, t}` (Gottesman, Section 8.3). -/
theorem sumGateMatrix_mul_toMatrix (c t : ι) (h : c ≠ t) (P : QuditPauli p ι) :
    sumGateMatrix c t h * toMatrix P =
      toMatrix (QuditPauliAut.sumGate c t h P) * sumGateMatrix c t h := by
  have hadd : ∀ u v : ι → ZMod p,
      sumEquiv c t h (u + v) = sumEquiv c t h u + sumEquiv c t h v := by
    intro u v
    ext i
    by_cases hi : i = t <;> simp [sumEquiv, hi]; ring
  ext y x
  rw [sumGateMatrix, Qudit.permMatrix_mul_apply, Qudit.mul_permMatrix_apply,
    QuditPauliAut.sumGate_apply, toMatrix_apply, toMatrix_apply]
  have hcond :
      (sumEquiv c t h).symm y = x + P.x ↔ y = sumEquiv c t h x + (sumGateFun c t P).x := by
    change (sumEquiv c t h).symm y = x + P.x ↔ y = sumEquiv c t h x + sumEquiv c t h P.x
    rw [← hadd]
    exact ⟨fun heq => by rw [← (sumEquiv c t h).apply_symm_apply y, heq],
      fun heq => by rw [heq, (sumEquiv c t h).symm_apply_apply]⟩
  have hdot : (sumGateFun c t P).z ⬝ᵥ sumEquiv c t h x = P.z ⬝ᵥ x := by
    change Function.update P.z c (P.z c - P.z t) ⬝ᵥ Function.update x t (x t + x c) = P.z ⬝ᵥ x
    rw [update_dotProduct_update]
    simp only [h, ↓reduceIte]
    ring
  simp only [hcond, hdot]
  rfl

/-- `F_j` belongs to `QuditClifford p ι` and induces `QuditPauliAut.fourier j`. -/
theorem fourierMatrix_mem_quditClifford (j : ι) :
    ∃ hC : (⟨fourierMatrix j, fourierMatrix_mem_unitaryGroup j⟩ :
      Matrix.unitaryGroup (ι → ZMod p) ℂ) ∈ QuditClifford p ι,
      conjAut ⟨⟨fourierMatrix j, fourierMatrix_mem_unitaryGroup j⟩, hC⟩ =
        QuditPauliAut.fourier j :=
  exists_conjAut_eq_of_forall_mul_eq (fourierMatrix_mem_unitaryGroup j)
    (QuditPauliAut.fourier j) (fourierMatrix_mul_toMatrix j)

/-- `P_j` (for odd prime `p`) belongs to `QuditClifford p ι` and induces `phaseGate hp j`. -/
theorem phaseMatrix_mem_quditClifford (hp : Odd p) (j : ι) :
    ∃ hC : (⟨phaseMatrix j, phaseMatrix_mem_unitaryGroup j⟩ :
      Matrix.unitaryGroup (ι → ZMod p) ℂ) ∈ QuditClifford p ι,
      conjAut ⟨⟨phaseMatrix j, phaseMatrix_mem_unitaryGroup j⟩, hC⟩ =
        QuditPauliAut.phaseGate hp j :=
  exists_conjAut_eq_of_forall_mul_eq (phaseMatrix_mem_unitaryGroup j)
    (QuditPauliAut.phaseGate hp j) (phaseMatrix_mul_toMatrix hp j)

/-- `M_{j, a}` belongs to `QuditClifford p ι` and induces `QuditPauliAut.mulGate j a`. -/
theorem mulGateMatrix_mem_quditClifford (j : ι) (a : (ZMod p)ˣ) :
    ∃ hC : (⟨mulGateMatrix j a, mulGateMatrix_mem_unitaryGroup j a⟩ :
      Matrix.unitaryGroup (ι → ZMod p) ℂ) ∈ QuditClifford p ι,
      conjAut ⟨⟨mulGateMatrix j a, mulGateMatrix_mem_unitaryGroup j a⟩, hC⟩ =
        QuditPauliAut.mulGate j a :=
  exists_conjAut_eq_of_forall_mul_eq (mulGateMatrix_mem_unitaryGroup j a)
    (QuditPauliAut.mulGate j a) (mulGateMatrix_mul_toMatrix j a)

/-- `SUM_{c, t}` belongs to `QuditClifford p ι` and induces `QuditPauliAut.sumGate c t h`. -/
theorem sumGateMatrix_mem_quditClifford (c t : ι) (h : c ≠ t) :
    ∃ hC : (⟨sumGateMatrix c t h, sumGateMatrix_mem_unitaryGroup c t h⟩ :
      Matrix.unitaryGroup (ι → ZMod p) ℂ) ∈ QuditClifford p ι,
      conjAut ⟨⟨sumGateMatrix c t h, sumGateMatrix_mem_unitaryGroup c t h⟩, hC⟩ =
        QuditPauliAut.sumGate c t h :=
  exists_conjAut_eq_of_forall_mul_eq (sumGateMatrix_mem_unitaryGroup c t h)
    (QuditPauliAut.sumGate c t h) (sumGateMatrix_mul_toMatrix c t h)

end QuditClifford

/-! ### Action of qudit Clifford operations on code spaces (Procedure 6.3 for qudits) -/

namespace QuditStabCode

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- The image of a qudit stabilizer code under a phase-fixing Pauli automorphism `φ`. -/
def mapAut (S : QuditStabCode p ι) (φ : QuditPauliAut p ι) : QuditStabCode p ι where
  toSubgroup :=
    S.toSubgroup.map
      ((QuditPauliAut.toMulAut φ : QuditPauli p ι ≃* QuditPauli p ι) :
        QuditPauli p ι →* QuditPauli p ι)
  trivial_scalar a ha := by
    obtain ⟨P, hP, hPa⟩ := ha
    have h1 : φ P = φ (QuditPauli.scalar a) := by
      simpa [QuditPauliAut.apply_scalar] using hPa
    exact S.trivial_scalar a (φ.injective h1 ▸ hP)

@[simp] theorem coe_mapAut (S : QuditStabCode p ι) (φ : QuditPauliAut p ι) :
    (S.mapAut φ : Set (QuditPauli p ι)) = φ '' (S : Set (QuditPauli p ι)) :=
  Subgroup.coe_map _ _

end QuditStabCode

namespace QuditPauli

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary conjugating every qudit Pauli matrix `P` to `φ P` maps the fixed space of `S`
onto the fixed space of `φ '' S` (Procedure 6.3 for qudits). -/
theorem map_fixedSpace_of_forall_mul_eq {U : Matrix (ι → ZMod p) (ι → ZMod p) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ) (φ : QuditPauliAut p ι)
    (h : ∀ P : QuditPauli p ι, U * toMatrix P = toMatrix (φ P) * U)
    (S : Set (QuditPauli p ι)) :
    (fixedSpace S).map U.mulVecLin = fixedSpace (φ '' S) := by
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hU'U : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  ext χ
  simp only [Submodule.mem_map, mem_fixedSpace, Matrix.mulVecLin_apply, Set.forall_mem_image]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩ P hP
    rw [Matrix.mulVec_mulVec, ← h P, ← Matrix.mulVec_mulVec, hψ P hP]
  · intro hχ
    refine ⟨Uᴴ *ᵥ χ, fun P hP => ?_, by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]⟩
    have hconj : toMatrix P * Uᴴ = Uᴴ * toMatrix (φ P) := by
      calc toMatrix P * Uᴴ
          = (Uᴴ * U) * toMatrix P * Uᴴ := by rw [hU'U, Matrix.one_mul]
        _ = Uᴴ * (U * toMatrix P) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (toMatrix (φ P) * U) * Uᴴ := by rw [h P]
        _ = Uᴴ * toMatrix (φ P) * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * toMatrix (φ P) := by rw [hUU, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, hconj, ← Matrix.mulVec_mulVec, hχ hP]

end QuditPauli

namespace QuditClifford

open QuditPauli

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A qudit Clifford unitary maps `fixedSpace S` onto `fixedSpace (conjAut U '' S)`
(Procedure 6.3 for qudits). -/
theorem map_fixedSpace (U : QuditClifford p ι) (S : Set (QuditPauli p ι)) :
    (fixedSpace S).map
        ((U : Matrix.unitaryGroup (ι → ZMod p) ℂ) :
          Matrix (ι → ZMod p) (ι → ZMod p) ℂ).mulVecLin =
      fixedSpace (conjAut U '' S) :=
  QuditPauli.map_fixedSpace_of_forall_mul_eq (U : Matrix.unitaryGroup (ι → ZMod p) ℂ).property
    (conjAut U)
    (fun P => by rw [toMatrix_conjAut, Matrix.mul_assoc, conjTranspose_mul_self, Matrix.mul_one]) S

/-- A qudit Clifford unitary maps the code space of `S` onto the code space of
`S.mapAut (conjAut U)` (Procedure 6.3 for qudits). -/
theorem map_codeSpace (U : QuditClifford p ι) (S : QuditStabCode p ι) :
    S.codeSpace.map
        ((U : Matrix.unitaryGroup (ι → ZMod p) ℂ) :
          Matrix (ι → ZMod p) (ι → ZMod p) ℂ).mulVecLin =
      (S.mapAut (conjAut U)).codeSpace := by
  rw [QuditStabCode.codeSpace, QuditStabCode.codeSpace, QuditStabCode.coe_mapAut]
  exact map_fixedSpace U (S : Set (QuditPauli p ι))

end QuditClifford

/-! ## Part 3: Qudit Pauli Measurements and Stabilizer Update Theorem -/

namespace QuditPauli

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

section MeasSubgroup

/-- The stabilizer subgroup after measuring a qudit Pauli operator `P` with outcome `k : ZMod p`
on a state stabilized by `S`: generated by `ω^(-k) P` and the elements of `S` commuting with
`P`. -/
def measureSubgroup (S : Subgroup (QuditPauli p ι)) (P : QuditPauli p ι) (k : ZMod p) :
    Subgroup (QuditPauli p ι) :=
  Subgroup.closure (insert (scalar (-k) * P) {M | M ∈ S ∧ Commute M P})

private def commuteSubgroup (S : Subgroup (QuditPauli p ι)) (P : QuditPauli p ι) :
    Subgroup (QuditPauli p ι) where
  carrier := {M | M ∈ S ∧ Commute M P}
  mul_mem' ha hb := ⟨S.mul_mem ha.1 hb.1, ha.2.mul_left hb.2⟩
  one_mem' := ⟨S.one_mem, Commute.one_left P⟩
  inv_mem' ha := ⟨S.inv_mem ha.1, ha.2.inv_left⟩

private theorem scalar_mul_pow_eq_one {P : QuditPauli p ι} (hP : P ^ p = 1) (k : ZMod p) :
    (scalar (-k) * P) ^ p = 1 := by
  rw [(GenPauli.scalar_commute (-k) P).mul_pow, GenPauli.scalar_pow, hP, mul_one]
  have hp0 : p • (-k) = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [hp0, GenPauli.scalar_zero]

private theorem commute_of_trivial_scalar {S : Subgroup (QuditPauli p ι)}
    (hS : ∀ a : ZMod p, (scalar a : QuditPauli p ι) ∈ S → a = 0)
    {A B : QuditPauli p ι} (hA : A ∈ S) (hB : B ∈ S) : Commute A B := by
  rw [commute_iff]
  apply hS
  have hcomm :
      (scalar (Symp.form A.toSymp B.toSymp) : QuditPauli p ι) = A * B * (B * A)⁻¹ := by
    rw [mul_eq_scalar_mul_mul A B, mul_inv_cancel_right]
  rw [hcomm]
  exact S.mul_mem (S.mul_mem hA hB) (S.inv_mem (S.mul_mem hB hA))

private theorem pow_eq_one_of_mem_of_trivial_scalar {S : Subgroup (QuditPauli p ι)}
    (hS : ∀ a : ZMod p, (scalar a : QuditPauli p ι) ∈ S → a = 0)
    {M : QuditPauli p ι} (hM : M ∈ S) : M ^ p = 1 := by
  have hsymp : (M ^ p).toSymp = 0 := by
    rw [GenPauli.toSymp_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  have hsc := GenPauli.toSymp_eq_zero_iff.1 hsymp
  have ha : (M ^ p).phase = 0 := hS _ (hsc ▸ S.pow_mem hM p)
  rw [hsc, ha, GenPauli.scalar_zero]

private theorem mem_measureSubgroup_iff {S : Subgroup (QuditPauli p ι)} {P : QuditPauli p ι}
    (hP : P ^ p = 1) (k : ZMod p) {x : QuditPauli p ι} :
    x ∈ measureSubgroup S P k ↔
      ∃ a : ZMod p, (scalar (-k) * P) ^ a.val * x ∈ commuteSubgroup S P := by
  set S₀ := commuteSubgroup S P
  set P' := scalar (-k) * P
  have hP' : P' ^ p = 1 := scalar_mul_pow_eq_one hP k
  have hP'_symp : P'.toSymp = P.toSymp := by simp [P']
  have hcomm : ∀ {N : QuditPauli p ι}, N ∈ S₀ → Commute N P' := fun hN =>
    (GenPauli.commute_congr rfl hP'_symp.symm).1 hN.2
  let H : Subgroup (QuditPauli p ι) :=
    { carrier := {y | ∃ a : ZMod p, P' ^ a.val * y ∈ S₀}
      one_mem' := ⟨0, by simp [S₀.one_mem]⟩
      mul_mem' := by
        rintro y z ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨b + a, ?_⟩
        have hcb : Commute (P' ^ a.val * y) (P' ^ b.val) := (hcomm ha).pow_right b.val
        have hmul :
            (P' ^ a.val * y) * (P' ^ b.val * z) = P' ^ (b + a).val * (y * z) := by
          calc (P' ^ a.val * y) * (P' ^ b.val * z)
              = ((P' ^ a.val * y) * P' ^ b.val) * z := (mul_assoc _ _ _).symm
            _ = (P' ^ b.val * (P' ^ a.val * y)) * z := by rw [hcb.eq]
            _ = (P' ^ b.val * P' ^ a.val) * (y * z) := by simp only [mul_assoc]
            _ = P' ^ (b + a).val * (y * z) := by rw [← pow_val_add hP' b a]
        exact hmul ▸ S₀.mul_mem ha hb
      inv_mem' := by
        rintro y ⟨a, ha⟩
        refine ⟨-a, ?_⟩
        have hca : Commute (P' ^ a.val * y) (P' ^ a.val) := (hcomm ha).pow_right a.val
        have hcy : P' ^ a.val * y = y * P' ^ a.val := by
          calc P' ^ a.val * y
              = (P' ^ a.val)⁻¹ * (P' ^ a.val * (P' ^ a.val * y)) := by
                  rw [← mul_assoc, inv_mul_cancel, one_mul]
            _ = (P' ^ a.val)⁻¹ * ((P' ^ a.val * y) * P' ^ a.val) := by rw [hca.eq]
            _ = ((P' ^ a.val)⁻¹ * P' ^ a.val) * y * P' ^ a.val := by simp only [mul_assoc]
            _ = y * P' ^ a.val := by rw [inv_mul_cancel, one_mul]
        have hinv : P' ^ (-a).val * y⁻¹ = (P' ^ a.val * y)⁻¹ := by
          rw [hcy, _root_.mul_inv_rev, pow_val_inv hP' a]
        exact hinv ▸ S₀.inv_mem ha }
  have hEq : measureSubgroup S P k = H := by
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
    · rintro y (rfl | hy)
      · refine ⟨-1, ?_⟩
        have h1 : P' ^ (-1 : ZMod p).val * P' = 1 := by
          conv_rhs => rw [← pow_zero P']
          rw [show (0 : ℕ) = (-1 + 1 : ZMod p).val by simp, pow_val_add hP' (-1) 1,
            zmod_val_one, pow_one]
        exact h1 ▸ S₀.one_mem
      · exact ⟨0, by rw [ZMod.val_zero, pow_zero, one_mul]; exact hy⟩
    · rintro y ⟨a, ha⟩
      have h1 : P' ^ (-a).val ∈ measureSubgroup S P k :=
        (measureSubgroup S P k).pow_mem (Subgroup.subset_closure (Or.inl rfl)) _
      have h2 : P' ^ a.val * y ∈ measureSubgroup S P k := Subgroup.subset_closure (Or.inr ha)
      have h3 : P' ^ (-a).val * (P' ^ a.val * y) = y := by
        rw [← mul_assoc, ← pow_val_add hP' (-a) a, neg_add_cancel, ZMod.val_zero, pow_zero,
          one_mul]
      exact h3 ▸ (measureSubgroup S P k).mul_mem h1 h2
  rw [hEq]
  rfl

/-- If `S` contains no nontrivial scalar and some `M ∈ S` does not commute with `P` (with
`P ^ p = 1`), then `measureSubgroup S P k` also contains no nontrivial scalar. -/
theorem trivial_scalar_measureSubgroup {S : Subgroup (QuditPauli p ι)}
    (hS : ∀ a : ZMod p, (scalar a : QuditPauli p ι) ∈ S → a = 0)
    {P : QuditPauli p ι} (hP : P ^ p = 1) (h : ∃ M ∈ S, ¬ Commute M P) (k : ZMod p) :
    ∀ c : ZMod p, (scalar c : QuditPauli p ι) ∈ measureSubgroup S P k → c = 0 := by
  obtain ⟨M, hM, hMP⟩ := h
  intro c hc
  obtain ⟨a, ha⟩ := (mem_measureSubgroup_iff hP k).1 hc
  have hcomm : Commute M ((scalar (-k) * P) ^ a.val * scalar c) :=
    commute_of_trivial_scalar hS hM ha.1
  have hform : Symp.form M.toSymp ((scalar (-k) * P) ^ a.val * scalar c).toSymp = 0 :=
    commute_iff.1 hcomm
  rw [GenPauli.toSymp_mul, GenPauli.toSymp_pow, GenPauli.toSymp_mul, GenPauli.toSymp_scalar,
    GenPauli.toSymp_scalar, zero_add, add_zero, ← Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_zmod_val, map_smul, smul_eq_mul] at hform
  have hMP' : Symp.form M.toSymp P.toSymp ≠ 0 := mt commute_iff.2 hMP
  have ha0 : a = 0 := (mul_eq_zero.1 hform).resolve_right hMP'
  subst ha0
  simp only [ZMod.val_zero, pow_zero, one_mul] at ha
  exact hS c ha.1

/-- If some `M ∈ S` does not commute with `P`, then exactly a `1/p` fraction of `S` commutes
with `P`: `p * |{N ∈ S | Commute N P}| = |S|`. -/
theorem p_mul_card_commute (S : Subgroup (QuditPauli p ι)) (P : QuditPauli p ι)
    (h : ∃ M ∈ S, ¬ Commute M P) :
    p * Nat.card (commuteSubgroup S P) = Nat.card S := by
  obtain ⟨M, hM, hMP⟩ := h
  let φ : S →* Multiplicative (ZMod p) :=
    { toFun := fun N => Multiplicative.ofAdd (Symp.form N.val.toSymp P.toSymp)
      map_one' := by simp
      map_mul' := fun A B => by
        change Multiplicative.ofAdd (Symp.form (A.val * B.val).toSymp P.toSymp) = _
        rw [GenPauli.toSymp_mul, map_add, LinearMap.add_apply, ofAdd_add] }
  have hsurj : Function.Surjective φ := by
    intro y
    set r : ZMod p := Symp.form M.toSymp P.toSymp
    have hr : r ≠ 0 := mt commute_iff.2 hMP
    set a : ZMod p := y.toAdd * r⁻¹
    refine ⟨⟨M ^ a.val, S.pow_mem hM a.val⟩, ?_⟩
    change Multiplicative.ofAdd (Symp.form (M ^ a.val).toSymp P.toSymp) = y
    rw [GenPauli.toSymp_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    change Multiplicative.ofAdd (a * r) = y
    rw [show a * r = y.toAdd from by simp [a, inv_mul_cancel_right₀ hr], ofAdd_toAdd]
  have hker : Nat.card φ.ker = Nat.card (commuteSubgroup S P) := by
    refine Nat.card_congr
      { toFun := fun N => ⟨N.val.val, N.val.property,
          commute_iff.2 (Multiplicative.ofAdd.injective N.property)⟩
        invFun := fun N => ⟨⟨N.val, N.property.1⟩, by
          change Multiplicative.ofAdd (Symp.form N.val.toSymp P.toSymp) = 1
          rw [commute_iff.1 N.property.2]; rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hq : Nat.card (S ⧸ φ.ker) = p := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [hq, hker] at hlag
  exact hlag.symm

/-- Measuring a qudit Pauli operator `P` (with `P ^ p = 1`) that does not commute with `S`
preserves the cardinality of the stabilizer: `|measureSubgroup S P k| = |S|`. -/
theorem card_measureSubgroup {S : Subgroup (QuditPauli p ι)}
    (hS : ∀ a : ZMod p, (scalar a : QuditPauli p ι) ∈ S → a = 0)
    {P : QuditPauli p ι} (hP : P ^ p = 1) (h : ∃ M ∈ S, ¬ Commute M P) (k : ZMod p) :
    Nat.card (measureSubgroup S P k) = Nat.card S := by
  classical
  obtain ⟨M, hM, hMP⟩ := h
  set S₀ := commuteSubgroup S P
  set P' := scalar (-k) * P
  have hP' : P' ^ p = 1 := scalar_mul_pow_eq_one hP k
  have hMP' : Symp.form M.toSymp P.toSymp ≠ 0 := mt commute_iff.2 hMP
  let f : ZMod p × S₀ → measureSubgroup S P k := fun q =>
    ⟨P' ^ q.1.val * q.2.val,
      (measureSubgroup S P k).mul_mem
        ((measureSubgroup S P k).pow_mem (Subgroup.subset_closure (Or.inl rfl)) _)
        (Subgroup.subset_closure (Or.inr q.2.property))⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨a, N₁⟩ ⟨b, N₂⟩ hab
      have hval : P' ^ a.val * N₁.val = P' ^ b.val * N₂.val := congrArg Subtype.val hab
      have hmem : P' ^ (a - b).val ∈ S := by
        have heq : P' ^ (a - b).val = N₂.val * N₁.val⁻¹ := by
          rw [sub_eq_add_neg, pow_val_add hP' a (-b), ← pow_val_inv hP' b]
          calc P' ^ a.val * (P' ^ b.val)⁻¹
              = (P' ^ a.val * N₁.val) * N₁.val⁻¹ * (P' ^ b.val)⁻¹ := by rw [mul_inv_cancel_right]
            _ = (P' ^ b.val * N₂.val) * N₁.val⁻¹ * (P' ^ b.val)⁻¹ := by rw [hval]
            _ = P' ^ b.val * (N₂.val * N₁.val⁻¹) * (P' ^ b.val)⁻¹ := by simp only [mul_assoc]
            _ = (N₂.val * N₁.val⁻¹) * P' ^ b.val * (P' ^ b.val)⁻¹ := by
                have hc : Commute (P' ^ b.val) (N₂.val * N₁.val⁻¹) :=
                  ((GenPauli.commute_congr rfl (by simp [P'] : P'.toSymp = P.toSymp).symm).1
                    (N₂.property.2.mul_left N₁.property.2.inv_left)).symm.pow_left b.val
                rw [hc.eq]
            _ = N₂.val * N₁.val⁻¹ := mul_inv_cancel_right _ _
        exact heq ▸ S.mul_mem N₂.property.1 (S.inv_mem N₁.property.1)
      have hform : Symp.form M.toSymp (P' ^ (a - b).val).toSymp = 0 :=
        commute_iff.1 (commute_of_trivial_scalar hS hM hmem)
      rw [GenPauli.toSymp_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val,
        show P'.toSymp = P.toSymp by simp [P'], map_smul, smul_eq_mul] at hform
      have hab' : a = b := sub_eq_zero.1 ((mul_eq_zero.1 hform).resolve_right hMP')
      subst hab'
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel hval))
    · rintro ⟨x, hx⟩
      obtain ⟨a, ha⟩ := (mem_measureSubgroup_iff hP k).1 hx
      refine ⟨(-a, ⟨P' ^ a.val * x, ha⟩), Subtype.ext ?_⟩
      change P' ^ (-a).val * (P' ^ a.val * x) = x
      rw [← mul_assoc, ← pow_val_add hP' (-a) a, neg_add_cancel, ZMod.val_zero, pow_zero, one_mul]
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, Nat.card_zmod]
  exact p_mul_card_commute S P ⟨M, hM, hMP⟩

/-- On a maximal qudit stabilizer state (`|S| = p ^ |ι|`), the post-measurement stabilizer
subgroup still has cardinality `p ^ |ι|`. -/
theorem card_measureSubgroup_of_card_eq {S : Subgroup (QuditPauli p ι)}
    (hS : ∀ a : ZMod p, (scalar a : QuditPauli p ι) ∈ S → a = 0)
    (hcard : Nat.card S = p ^ Fintype.card ι) {P : QuditPauli p ι} (hP : P ^ p = 1)
    (h : ∃ M ∈ S, ¬ Commute M P) (k : ZMod p) :
    Nat.card (measureSubgroup S P k) = p ^ Fintype.card ι :=
  (card_measureSubgroup hS hP h k).trans hcard

/-- A qudit Pauli operator commuting with a maximal stabilizer (`|S| = p ^ |ι|`, no nontrivial
scalars) belongs to `S` up to a scalar phase `ω^(-k)`. -/
theorem exists_scalar_mul_mem_of_card_eq {S : Subgroup (QuditPauli p ι)}
    (hS : ∀ a : ZMod p, (scalar a : QuditPauli p ι) ∈ S → a = 0)
    (hcard : Nat.card S = p ^ Fintype.card ι) {P : QuditPauli p ι}
    (h : ∀ M ∈ S, Commute M P) : ∃ k : ZMod p, scalar (-k) * P ∈ S := by
  let C : QuditStabCode p ι := ⟨S, hS⟩
  have hrank : C.rank = Fintype.card ι :=
    Nat.pow_right_injective (Fact.out : p.Prime).one_lt (C.card_eq.symm.trans hcard)
  have hnum : C.numLogical = 0 := by
    have := C.rank_add_numLogical
    omega
  have hdual : Symp.dual C.hat = C.hat := C.numLogical_eq_zero_iff.1 hnum
  have hP_hat : P.toSymp ∈ C.hat := by
    rw [← hdual]
    exact C.mem_normalizer_iff_toSymp.1 h
  obtain ⟨a, ha⟩ := C.toSymp_mem_hat_iff.1 hP_hat
  exact ⟨-a, by rw [neg_neg]; exact ha⟩

end MeasSubgroup

section MeasProj

variable [DecidableEq ι]

/-- The spectral projector onto the `ω^k`-eigenspace of a qudit Pauli operator `P` (for `P^p = 1`):
`measProj P k = p⁻¹ ∑_{a ∈ ZMod p} ω^(-a k) P^a`. -/
noncomputable def measProj (P : QuditPauli p ι) (k : ZMod p) :
    Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  (p : ℂ)⁻¹ • ∑ a : ZMod p, phaseChar p (-a * k) • toMatrix (P ^ a.val)

/-- `measProj P k` is Hermitian whenever `P ^ p = 1`. -/
theorem measProj_isHermitian {P : QuditPauli p ι} (hP : P ^ p = 1) (k : ZMod p) :
    (measProj P k).IsHermitian := by
  rw [measProj, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hstar : star ((p : ℂ)⁻¹) = (p : ℂ)⁻¹ := by simp
  rw [hstar]
  refine congrArg _ ?_
  refine Finset.sum_bij (fun a _ => -a) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => neg_injective h) (fun b _ => ⟨-b, Finset.mem_univ _, neg_neg b⟩)
    fun a _ => ?_
  rw [Matrix.conjTranspose_smul, GenPauli.star_addChar, conjTranspose_toMatrix, pow_val_inv hP a]
  congr 1
  congr 1
  ring

/-- `toMatrix (P ^ b.val) * measProj P k = ω^(b * k) • measProj P k` whenever `P ^ p = 1`. -/
theorem toMatrix_pow_mul_measProj {P : QuditPauli p ι} (hP : P ^ p = 1) (b k : ZMod p) :
    toMatrix (P ^ b.val) * measProj P k = phaseChar p (b * k) • measProj P k := by
  rw [measProj, Matrix.mul_smul, Matrix.mul_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_bij (fun a _ => b + a) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => add_left_cancel h) (fun c _ => ⟨c - b, Finset.mem_univ _, add_sub_cancel _ _⟩)
    fun a _ => ?_
  rw [Matrix.mul_smul, ← map_mul, ← pow_val_add hP b a, smul_smul, ← AddChar.map_add_eq_mul]
  congr 1
  congr 1
  ring

/-- `measProj P k` projects onto the `ω^k`-eigenspace of `toMatrix P`. -/
theorem toMatrix_mul_measProj {P : QuditPauli p ι} (hP : P ^ p = 1) (k : ZMod p) :
    toMatrix P * measProj P k = phaseChar p k • measProj P k := by
  simpa [zmod_val_one, one_mul] using toMatrix_pow_mul_measProj hP 1 k

/-- `toMatrix (scalar (-k) * P) * measProj P k = measProj P k`. -/
theorem toMatrix_scalar_mul_measProj {P : QuditPauli p ι} (hP : P ^ p = 1) (k : ZMod p) :
    toMatrix (scalar (-k) * P) * measProj P k = measProj P k := by
  rw [map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    toMatrix_mul_measProj hP k, smul_smul, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one, one_smul]

/-- The spectral projectors `measProj P j` and `measProj P k` are pairwise orthogonal and
idempotent. -/
theorem measProj_mul_measProj {P : QuditPauli p ι} (hP : P ^ p = 1) (j k : ZMod p) :
    measProj P j * measProj P k = if j = k then measProj P k else 0 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  calc measProj P j * measProj P k
      = (p : ℂ)⁻¹ • ∑ a : ZMod p,
          phaseChar p (-a * j) • (toMatrix (P ^ a.val) * measProj P k) := by
          rw [measProj, Matrix.smul_mul, Matrix.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun a _ => Matrix.smul_mul _ _ _
    _ = (p : ℂ)⁻¹ • ∑ a : ZMod p,
          phaseChar p ((k - j) * a) • measProj P k := by
          refine congrArg _ ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [toMatrix_pow_mul_measProj hP a k, smul_smul, ← AddChar.map_add_eq_mul]
          congr 2
          ring
    _ = ((p : ℂ)⁻¹ * ∑ a : ZMod p, phaseChar p ((k - j) * a)) • measProj P k := by
          rw [← Finset.sum_smul, smul_smul]
    _ = if j = k then measProj P k else 0 := by
          rw [sum_phaseChar_mul]
          split_ifs with h1 h2 h3
          · rw [inv_mul_cancel₀ hp_ne, one_smul]
          · exact absurd (sub_eq_zero.1 h1).symm h2
          · exact absurd (sub_eq_zero.2 h3.symm) h1
          · rw [mul_zero, zero_smul]

/-- The spectral projectors `measProj P k` sum to the identity matrix. -/
theorem sum_measProj (P : QuditPauli p ι) :
    ∑ k : ZMod p, measProj P k = 1 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  calc ∑ k : ZMod p, measProj P k
      = (p : ℂ)⁻¹ • ∑ k : ZMod p, ∑ a : ZMod p,
          phaseChar p (-a * k) • toMatrix (P ^ a.val) := by
          simp only [measProj, ← Finset.smul_sum]
    _ = (p : ℂ)⁻¹ • ∑ a : ZMod p,
          (∑ k : ZMod p, phaseChar p (-a * k)) • toMatrix (P ^ a.val) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_smul]
    _ = (p : ℂ)⁻¹ • ((p : ℂ) • toMatrix (P ^ (0 : ZMod p).val)) := by
          congr 1
          rw [Finset.sum_eq_single (0 : ZMod p)]
          · rw [neg_zero, sum_phaseChar_mul, ite_eq_left rfl]
          · intro a _ ha
            rw [sum_phaseChar_mul, ite_eq_right (neg_ne_zero.2 ha), zero_smul]
          · intro habs; exact absurd (Finset.mem_univ _) habs
    _ = 1 := by
          rw [ZMod.val_zero, pow_zero, map_one, smul_smul, inv_mul_cancel₀ hp_ne, one_smul]

private theorem commute_toMatrix_measProj {N P : QuditPauli p ι} (h : Commute N P) (k : ZMod p) :
    Commute (toMatrix N) (measProj P k) := by
  unfold Commute SemiconjBy
  rw [measProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg _ ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul,
    (GenPauli.toMatrix_commute (phaseChar p) (h.pow_right _)).eq]

private theorem measProj_mul_toMatrix_pow {M P : QuditPauli p ι} (a : ZMod p) (k : ZMod p) :
    measProj P k * toMatrix (M ^ a.val) =
      toMatrix (M ^ a.val) * measProj P (k - a * Symp.form P.toSymp M.toSymp) := by
  rw [measProj, measProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  refine congrArg _ ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, GenPauli.toMatrix_mul_comm]
  have hform :
      Symp.form (P ^ b.val).toSymp (M ^ a.val).toSymp = b * a * Symp.form P.toSymp M.toSymp := by
    rw [GenPauli.toSymp_pow, GenPauli.toSymp_pow, ← Nat.cast_smul_eq_nsmul (ZMod p),
      ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [AddMonoidHom.id_apply, hform, smul_smul, ← AddChar.map_add_eq_mul]
  congr 2
  ring

private theorem toMatrix_pow_mulVec_of_scalar_mul_mem {S : Set (QuditPauli p ι)}
    {P : QuditPauli p ι} {k : ZMod p} (h : scalar (-k) * P ∈ S)
    {ψ : (ι → ZMod p) → ℂ} (hψ : ψ ∈ fixedSpace S) (n : ℕ) :
    toMatrix (P ^ n) *ᵥ ψ = phaseChar p ((n : ZMod p) * k) • ψ := by
  have h1 : toMatrix P *ᵥ ψ = phaseChar p k • ψ := by
    have hm := hψ (scalar (-k) * P) h
    rw [map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec] at hm
    calc toMatrix P *ᵥ ψ
        = phaseChar p k • (phaseChar p (-k) • (toMatrix P *ᵥ ψ)) := by
            rw [smul_smul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
              one_smul]
      _ = phaseChar p k • ψ := by rw [hm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h1, smul_smul,
      ← AddChar.map_add_eq_mul, Nat.cast_succ]
    congr 2
    ring

/-- **Qudit measurement (Case 1, deterministic outcome)**: if `ω^(-k) P ∈ S` and `ψ ∈ fixedSpace S`,
then `measProj P j *ᵥ ψ = if j = k then ψ else 0`. -/
theorem measProj_mulVec_of_scalar_mul_mem {S : Set (QuditPauli p ι)} {P : QuditPauli p ι}
    {k : ZMod p} (h : scalar (-k) * P ∈ S) (j : ZMod p)
    {ψ : (ι → ZMod p) → ℂ} (hψ : ψ ∈ fixedSpace S) :
    measProj P j *ᵥ ψ = if j = k then ψ else 0 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  calc measProj P j *ᵥ ψ
      = (p : ℂ)⁻¹ • ∑ a : ZMod p,
          phaseChar p (-a * j) • (toMatrix (P ^ a.val) *ᵥ ψ) := by
          rw [measProj, Matrix.smul_mulVec, Matrix.sum_mulVec]
          congr 1
          refine Finset.sum_congr rfl fun a _ => Matrix.smul_mulVec _ _ _
    _ = (p : ℂ)⁻¹ • ∑ a : ZMod p, phaseChar p ((k - j) * a) • ψ := by
          refine congrArg _ ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [toMatrix_pow_mulVec_of_scalar_mul_mem h hψ a.val, ZMod.natCast_zmod_val,
            smul_smul, ← AddChar.map_add_eq_mul]
          congr 2
          ring
    _ = ((p : ℂ)⁻¹ * ∑ a : ZMod p, phaseChar p ((k - j) * a)) • ψ := by
          rw [← Finset.sum_smul, smul_smul]
    _ = if j = k then ψ else 0 := by
          rw [sum_phaseChar_mul]
          split_ifs with h1 h2 h3
          · rw [inv_mul_cancel₀ hp_ne, one_smul]
          · exact absurd (sub_eq_zero.1 h1).symm h2
          · exact absurd (sub_eq_zero.2 h3.symm) h1
          · rw [mul_zero, zero_smul]

/-- **Qudit measurement (Case 1, certain outcome)**: if `ω^(-k) P ∈ S`, outcome `k` occurs with
certainty (`measProj P k *ᵥ ψ = ψ`). -/
theorem measProj_mulVec_of_mem {S : Set (QuditPauli p ι)} {P : QuditPauli p ι} {k : ZMod p}
    (h : scalar (-k) * P ∈ S) {ψ : (ι → ZMod p) → ℂ} (hψ : ψ ∈ fixedSpace S) :
    measProj P k *ᵥ ψ = ψ := by
  simpa using measProj_mulVec_of_scalar_mul_mem h k hψ

/-- **Qudit measurement (Case 1, impossible outcome)**: if `ω^(-k) P ∈ S` and `j ≠ k`, outcome `j`
has zero amplitude (`measProj P j *ᵥ ψ = 0`). -/
theorem measProj_mulVec_of_ne {S : Set (QuditPauli p ι)} {P : QuditPauli p ι} {j k : ZMod p}
    (hjk : j ≠ k) (h : scalar (-k) * P ∈ S) {ψ : (ι → ZMod p) → ℂ} (hψ : ψ ∈ fixedSpace S) :
    measProj P j *ᵥ ψ = 0 := by
  simpa [hjk] using measProj_mulVec_of_scalar_mul_mem h j hψ

/-- **Qudit measurement (Case 2, uniform `1/p` probability)**: if `P ^ p = 1` and some `g ∈ S`
does not commute with `P` (i.e., `form g P ≠ 0`), then every outcome `k : ZMod p` occurs with
exact probability `1/p`:
`⟨measProj P k ψ, measProj P k ψ⟩ = p⁻¹ ⟨ψ, ψ⟩`. -/
theorem star_measProj_mulVec {S : Set (QuditPauli p ι)} {P : QuditPauli p ι} (hP : P ^ p = 1)
    (h : ∃ g ∈ S, ¬ Commute g P) (k : ZMod p)
    {ψ : (ι → ZMod p) → ℂ} (hψ : ψ ∈ fixedSpace S) :
    star (measProj P k *ᵥ ψ) ⬝ᵥ (measProj P k *ᵥ ψ) = (p : ℂ)⁻¹ * (star ψ ⬝ᵥ ψ) := by
  obtain ⟨g, hg, hgP⟩ := h
  have hr : Symp.form g.toSymp P.toSymp ≠ 0 := mt commute_iff.2 hgP
  have hgψ : toMatrix g *ᵥ ψ = ψ := hψ g hg
  have hg_unit : (toMatrix g)ᴴ * toMatrix g = 1 :=
    Unitary.star_mul_self_of_mem (toMatrix_mem_unitaryGroup g)
  have hzero : ∀ a : ZMod p, a ≠ 0 → star ψ ⬝ᵥ (toMatrix (P ^ a.val) *ᵥ ψ) = 0 := by
    intro a ha
    set Q := P ^ a.val
    have hform : Symp.form Q.toSymp g.toSymp = -(a * Symp.form g.toSymp P.toSymp) := by
      rw [Symp.form_swap, GenPauli.toSymp_pow, ← Nat.cast_smul_eq_nsmul (ZMod p),
        ZMod.natCast_zmod_val, map_smul, smul_eq_mul]
    set ω := phaseChar p (Symp.form Q.toSymp g.toSymp)
    have hω_ne : ω ≠ 1 := fun h1 => by
      have h0 : Symp.form Q.toSymp g.toSymp = 0 :=
        phaseChar_injective p (h1.trans (AddChar.map_zero_eq_one (phaseChar p)).symm)
      rw [hform, neg_eq_zero] at h0
      exact mul_ne_zero ha hr h0
    have heq : star ψ ⬝ᵥ (toMatrix Q *ᵥ ψ) = ω * (star ψ ⬝ᵥ (toMatrix Q *ᵥ ψ)) := by
      calc star ψ ⬝ᵥ (toMatrix Q *ᵥ ψ)
          = star (toMatrix g *ᵥ ψ) ⬝ᵥ (toMatrix Q *ᵥ (toMatrix g *ᵥ ψ)) := by rw [hgψ]
        _ = star (toMatrix g *ᵥ ψ) ⬝ᵥ ((toMatrix Q * toMatrix g) *ᵥ ψ) := by
            rw [Matrix.mulVec_mulVec]
        _ = star (toMatrix g *ᵥ ψ) ⬝ᵥ ((ω • (toMatrix g * toMatrix Q)) *ᵥ ψ) := by
            rw [GenPauli.toMatrix_mul_comm]; rfl
        _ = ω * (star (toMatrix g *ᵥ ψ) ⬝ᵥ (toMatrix g *ᵥ (toMatrix Q *ᵥ ψ))) := by
            rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, dotProduct_smul, smul_eq_mul]
        _ = ω * (star ψ ⬝ᵥ (toMatrix Q *ᵥ ψ)) := by
            rw [Matrix.star_mulVec_dotProduct_mulVec_of_isometry hg_unit]
    have hsub : (ω - 1) * (star ψ ⬝ᵥ (toMatrix Q *ᵥ ψ)) = 0 := by
      rw [sub_mul, one_mul, ← heq, sub_self]
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hω_ne)
  rw [Matrix.star_mulVec_dotProduct_mulVec, (measProj_isHermitian hP k).eq,
    measProj_mul_measProj hP k k, ite_eq_left rfl, measProj, Matrix.smul_mulVec, Matrix.sum_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_sum]
  congr 1
  rw [Finset.sum_eq_single (0 : ZMod p)]
  · simp
  · intro a _ ha
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hzero a ha, mul_zero]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- After measuring `P` (with `P ^ p = 1`) with outcome `k`, the post-measurement state
`measProj P k *ᵥ ψ` is fixed by `measureSubgroup S P k`. -/
theorem measProj_mulVec_mem {S : Subgroup (QuditPauli p ι)} {P : QuditPauli p ι}
    (hP : P ^ p = 1) (k : ZMod p) {ψ : (ι → ZMod p) → ℂ}
    (hψ : ψ ∈ fixedSpace (S : Set (QuditPauli p ι))) :
    measProj P k *ᵥ ψ ∈ fixedSpace (measureSubgroup S P k : Set (QuditPauli p ι)) := by
  rw [measureSubgroup, fixedSpace_closure, mem_fixedSpace]
  rintro Q (rfl | ⟨hQ, hQP⟩)
  · rw [Matrix.mulVec_mulVec, toMatrix_scalar_mul_measProj hP k]
  · rw [Matrix.mulVec_mulVec, (commute_toMatrix_measProj hQP k).eq, ← Matrix.mulVec_mulVec,
      hψ Q hQ]

/-- The projection `measProj P k` maps the code space `fixedSpace S` onto
`fixedSpace (measureSubgroup S P k)` whenever `S` has no nontrivial scalars, `P ^ p = 1`, and
some element of `S` does not commute with `P`. -/
theorem map_measProj_fixedSpace {S : Subgroup (QuditPauli p ι)}
    (hS : ∀ a : ZMod p, (scalar a : QuditPauli p ι) ∈ S → a = 0)
    {P : QuditPauli p ι} (hP : P ^ p = 1) (h : ∃ M ∈ S, ¬ Commute M P) (k : ZMod p) :
    (fixedSpace (S : Set (QuditPauli p ι))).map (measProj P k).mulVecLin =
      fixedSpace (measureSubgroup S P k : Set (QuditPauli p ι)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact measProj_mulVec_mem hP k hψ
  · intro χ hχ
    obtain ⟨M, hM, hMP⟩ := h
    have hMp : M ^ p = 1 := pow_eq_one_of_mem_of_trivial_scalar hS hM
    have hComm : ∀ A ∈ S, ∀ B ∈ S, Commute A B := fun A hA B hB =>
      commute_of_trivial_scalar hS hA hB
    have hMP_ne : Symp.form M.toSymp P.toSymp ≠ 0 := mt commute_iff.2 hMP
    have hPM_ne : Symp.form P.toSymp M.toSymp ≠ 0 := by
      rw [Symp.form_swap]; exact neg_ne_zero.2 hMP_ne
    let ψ : (ι → ZMod p) → ℂ := ∑ a : ZMod p, toMatrix (M ^ a.val) *ᵥ χ
    have hM_pow : ∀ b : ZMod p, toMatrix (M ^ b.val) *ᵥ ψ = ψ := fun b => by
      simp only [ψ, Matrix.mulVec_sum]
      refine Finset.sum_bij (fun a _ => b + a) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => add_left_cancel heq)
        (fun c _ => ⟨c - b, Finset.mem_univ _, add_sub_cancel _ _⟩) fun a _ => ?_
      rw [Matrix.mulVec_mulVec, ← map_mul, ← pow_val_add hMp b a]
    have hN_fix : ∀ N ∈ S, Commute N P → toMatrix N *ᵥ ψ = ψ := fun N hN hNP => by
      have hNχ : toMatrix N *ᵥ χ = χ := hχ N (Subgroup.subset_closure (Or.inr ⟨hN, hNP⟩))
      simp only [ψ, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hc : Commute N (M ^ a.val) := (hComm N hN M hM).pow_right a.val
      rw [Matrix.mulVec_mulVec, (GenPauli.toMatrix_commute (phaseChar p) hc).eq,
        ← Matrix.mulVec_mulVec, hNχ]
    refine ⟨ψ, fun Q hQ => ?_, ?_⟩
    · set c : ZMod p := Symp.form Q.toSymp P.toSymp * (Symp.form M.toSymp P.toSymp)⁻¹
      have hMQ : M ^ (-c).val * Q ∈ S := S.mul_mem (S.pow_mem hM _) hQ
      have hMQ_comm : Commute (M ^ (-c).val * Q) P := by
        rw [commute_iff, GenPauli.toSymp_mul, GenPauli.toSymp_pow,
          ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, map_add, LinearMap.add_apply,
          map_smul, LinearMap.smul_apply, smul_eq_mul, neg_mul,
          show c * Symp.form M.toSymp P.toSymp = Symp.form Q.toSymp P.toSymp from
            inv_mul_cancel_right₀ hMP_ne _, neg_add_cancel]
      have hQ_eq : M ^ c.val * (M ^ (-c).val * Q) = Q := by
        rw [← mul_assoc, ← pow_val_add hMp c (-c), add_neg_cancel, ZMod.val_zero, pow_zero,
          one_mul]
      calc toMatrix Q *ᵥ ψ
          = toMatrix (M ^ c.val * (M ^ (-c).val * Q)) *ᵥ ψ := by rw [hQ_eq]
        _ = toMatrix (M ^ c.val) *ᵥ (toMatrix (M ^ (-c).val * Q) *ᵥ ψ) := by
            rw [map_mul, ← Matrix.mulVec_mulVec]
        _ = toMatrix (M ^ c.val) *ᵥ ψ := by rw [hN_fix _ hMQ hMQ_comm]
        _ = ψ := hM_pow c
    · change measProj P k *ᵥ ψ = χ
      have hPχ : scalar (-k) * P ∈ measureSubgroup S P k := Subgroup.subset_closure (Or.inl rfl)
      simp only [ψ, Matrix.mulVec_sum]
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · rw [ZMod.val_zero, pow_zero, map_one, Matrix.one_mulVec, measProj_mulVec_of_mem hPχ hχ]
      · intro a _ ha
        rw [Matrix.mulVec_mulVec, measProj_mul_toMatrix_pow, ← Matrix.mulVec_mulVec]
        have hne : k - a * Symp.form P.toSymp M.toSymp ≠ k := fun heq =>
          mul_ne_zero ha hPM_ne (sub_eq_self.1 heq)
        rw [measProj_mulVec_of_ne hne hPχ hχ, Matrix.mulVec_zero]
      · intro habs; exact absurd (Finset.mem_univ _) habs

end MeasProj

end QuditPauli

/-! ## Part 4: Prime-Dimension Qudit Gottesman–Knill Theorem -/

/-- Elementary qudit Clifford gates on sites `ι` of prime local dimension `p`:
Fourier `F_j`, phase `P_j` (for odd prime `p`), multiplier `M_{j, a}`, controlled-ADD
`SUM_{c, t}` (`c ≠ t`), and qudit Pauli operators `pauli Q` (Gottesman, Section 8.3). -/
inductive QuditCliffordGate (p : ℕ) [Fact p.Prime] (ι : Type*) where
  /-- The qudit Fourier (Hadamard) gate `F_j`. -/
  | F (j : ι) : QuditCliffordGate p ι
  /-- The qudit phase gate `P_j` (for odd prime `p`). -/
  | P (j : ι) (hp : Odd p) : QuditCliffordGate p ι
  /-- The qudit multiplier gate `M_{j, a}` (`a : (ZMod p)ˣ`). -/
  | M (j : ι) (a : (ZMod p)ˣ) : QuditCliffordGate p ι
  /-- The qudit controlled-ADD gate `SUM_{c, t}` (`c ≠ t`). -/
  | SUM (c t : ι) (h : c ≠ t) : QuditCliffordGate p ι
  /-- A qudit Pauli operator as a gate. -/
  | pauli (Q : QuditPauli p ι) : QuditCliffordGate p ι

namespace QuditCliffordGate

open QuditPauli

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Computable conjugation action of an elementary qudit Clifford gate on normal forms. -/
def apply : QuditCliffordGate p ι → QuditPauli p ι → QuditPauli p ι
  | F j, R => fourierFun j R
  | P j _, R => phaseFun j R
  | M j a, R => mulGateFun j a R
  | SUM c t _, R => sumGateFun c t R
  | pauli Q, R => Q * R * Q⁻¹

/-- The phase-fixing automorphism of `QuditPauli p ι` induced by an elementary gate. -/
def toPauliAut : QuditCliffordGate p ι → QuditPauliAut p ι
  | F j => QuditPauliAut.fourier j
  | P j hp => QuditPauliAut.phaseGate hp j
  | M j a => QuditPauliAut.mulGate j a
  | SUM c t h => QuditPauliAut.sumGate c t h
  | pauli Q => QuditPauliAut.inner Q

@[simp] theorem toPauliAut_apply (g : QuditCliffordGate p ι) (P : QuditPauli p ι) :
    g.toPauliAut P = g.apply P := by
  cases g <;> rfl

/-- The exact unitary matrix of an elementary qudit Clifford gate. -/
noncomputable def toMatrix : QuditCliffordGate p ι → Matrix (ι → ZMod p) (ι → ZMod p) ℂ
  | F j => QuditClifford.fourierMatrix j
  | P j _ => QuditClifford.phaseMatrix j
  | M j a => QuditClifford.mulGateMatrix j a
  | SUM c t h => QuditClifford.sumGateMatrix c t h
  | pauli Q => QuditPauli.toMatrix Q

/-- Every elementary qudit Clifford gate matrix is unitary. -/
theorem toMatrix_mem_unitaryGroup (g : QuditCliffordGate p ι) :
    g.toMatrix ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ := by
  cases g with
  | F j => exact QuditClifford.fourierMatrix_mem_unitaryGroup j
  | P j _ => exact QuditClifford.phaseMatrix_mem_unitaryGroup j
  | M j a => exact QuditClifford.mulGateMatrix_mem_unitaryGroup j a
  | SUM c t h => exact QuditClifford.sumGateMatrix_mem_unitaryGroup c t h
  | pauli Q => exact QuditPauli.toMatrix_mem_unitaryGroup Q

/-- Every elementary qudit Clifford gate intertwines Pauli matrices via `g.apply`. -/
theorem toMatrix_mul_toMatrix (g : QuditCliffordGate p ι) (P : QuditPauli p ι) :
    g.toMatrix * QuditPauli.toMatrix P = QuditPauli.toMatrix (g.apply P) * g.toMatrix := by
  cases g with
  | F j => exact QuditClifford.fourierMatrix_mul_toMatrix j P
  | P j hp => exact QuditClifford.phaseMatrix_mul_toMatrix hp j P
  | M j a => exact QuditClifford.mulGateMatrix_mul_toMatrix j a P
  | SUM c t h => exact QuditClifford.sumGateMatrix_mul_toMatrix c t h P
  | pauli Q =>
    change QuditPauli.toMatrix Q * QuditPauli.toMatrix P =
      QuditPauli.toMatrix (Q * P * Q⁻¹) * QuditPauli.toMatrix Q
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]

end QuditCliffordGate

/-- A circuit of elementary qudit Clifford gates, applied from head to tail. -/
abbrev QuditCliffordCircuit (p : ℕ) [Fact p.Prime] (ι : Type*) := List (QuditCliffordGate p ι)

namespace QuditCliffordCircuit

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The conjugation action of a qudit Clifford circuit on a qudit Pauli operator. -/
def apply (C : QuditCliffordCircuit p ι) (P : QuditPauli p ι) : QuditPauli p ι :=
  C.foldl (fun P g => g.apply P) P

/-- The automorphism of `QuditPauli p ι` induced by a qudit Clifford circuit. -/
def toPauliAut : QuditCliffordCircuit p ι → QuditPauliAut p ι
  | [] => 1
  | g :: C => toPauliAut C * g.toPauliAut

/-- The unitary matrix of a qudit Clifford circuit (first gate rightmost). -/
noncomputable def toMatrix : QuditCliffordCircuit p ι → Matrix (ι → ZMod p) (ι → ZMod p) ℂ
  | [] => 1
  | g :: C => toMatrix C * g.toMatrix

theorem toPauliAut_apply (C : QuditCliffordCircuit p ι) (P : QuditPauli p ι) :
    toPauliAut C P = C.apply P := by
  induction C generalizing P with
  | nil => rfl
  | cons g C ih =>
    rw [toPauliAut, QuditPauliAut.mul_apply, ih, QuditCliffordGate.toPauliAut_apply]
    rfl

theorem toMatrix_mem_unitaryGroup (C : QuditCliffordCircuit p ι) :
    toMatrix C ∈ Matrix.unitaryGroup (ι → ZMod p) ℂ := by
  induction C with
  | nil => exact one_mem _
  | cons g C ih => exact mul_mem ih g.toMatrix_mem_unitaryGroup

/-- A qudit Clifford circuit conjugates `toMatrix P` to `toMatrix (C.apply P)`. -/
theorem toMatrix_mul_toMatrix (C : QuditCliffordCircuit p ι) (P : QuditPauli p ι) :
    toMatrix C * QuditPauli.toMatrix P = QuditPauli.toMatrix (C.apply P) * toMatrix C := by
  induction C generalizing P with
  | nil => simp [toMatrix, apply]
  | cons g C ih =>
    change toMatrix C * g.toMatrix * QuditPauli.toMatrix P =
      QuditPauli.toMatrix (apply C (g.apply P)) * (toMatrix C * g.toMatrix)
    rw [Matrix.mul_assoc, g.toMatrix_mul_toMatrix, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

end QuditCliffordCircuit

/-- An adaptive qudit stabilizer circuit on sites `ι` of prime dimension `p`: elementary qudit
Clifford gates and qudit Pauli measurements whose continuation may depend arbitrarily on the
`ZMod p`-valued measurement outcomes. -/
inductive QuditStabCircuit (p : ℕ) [Fact p.Prime] (ι : Type*) where
  /-- The empty circuit. -/
  | done : QuditStabCircuit p ι
  /-- An elementary qudit Clifford gate followed by the rest of the circuit. -/
  | gate (g : QuditCliffordGate p ι) (next : QuditStabCircuit p ι) : QuditStabCircuit p ι
  /-- Measurement of a qudit Pauli operator `P`, branching on the outcome `k : ZMod p`. -/
  | measure (P : QuditPauli p ι) (next : ZMod p → QuditStabCircuit p ι) : QuditStabCircuit p ι

namespace QuditStabCircuit

open QuditPauli

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- Every measured operator in the circuit satisfies `P ^ p = 1` (automatic for every circuit
when `p` is an odd prime; see `measOrderP_of_odd`). -/
def MeasOrderP : QuditStabCircuit p ι → Prop
  | done => True
  | gate _ next => next.MeasOrderP
  | measure P next => P ^ p = 1 ∧ ∀ k : ZMod p, (next k).MeasOrderP

/-- For any odd prime `p`, every adaptive qudit stabilizer circuit satisfies `MeasOrderP`. -/
theorem measOrderP_of_odd (hp : Odd p) (C : QuditStabCircuit p ι) : C.MeasOrderP := by
  induction C with
  | done => trivial
  | gate _ _ ih => exact ih
  | measure P _ ih => exact ⟨QuditPauli.pow_eq_one hp P, ih⟩

variable [DecidableEq ι]

/-- The matrix operator applied along the measurement branch with outcome sequence `ks`. -/
noncomputable def branchOp :
    QuditStabCircuit p ι → List (ZMod p) → Matrix (ι → ZMod p) (ι → ZMod p) ℂ
  | done, [] => 1
  | done, _ :: _ => 0
  | gate g next, ks => branchOp next ks * g.toMatrix
  | measure _ _, [] => 0
  | measure P next, k :: ks => branchOp (next k) ks * measProj P k

open Classical in
/-- Pure algebraic stabilizer simulator for an adaptive qudit stabilizer circuit. Given a
stabilizer subgroup `S` and outcome sequence `ks : List (ZMod p)`, it returns `some (w, S')`
where `w : ℚ` is the exact branch probability and `S'` is a stabilizer subgroup fixing the
post-circuit state, or `none` if an undetermined logical measurement is encountered. -/
noncomputable def sim :
    QuditStabCircuit p ι → Subgroup (QuditPauli p ι) → List (ZMod p) →
      Option (ℚ × Subgroup (QuditPauli p ι))
  | done, S, [] => some (1, S)
  | done, S, _ :: _ => some (0, S)
  | gate g next, S, ks =>
      sim next (S.map ((QuditPauliAut.toMulAut g.toPauliAut :
        QuditPauli p ι ≃* QuditPauli p ι) : QuditPauli p ι →* QuditPauli p ι)) ks
  | measure _ _, S, [] => some (0, S)
  | measure P next, S, k :: ks =>
      if scalar (-k) * P ∈ S then sim (next k) S ks
      else if ∃ j : ZMod p, j ≠ k ∧ scalar (-j) * P ∈ S then some (0, S)
      else if ∃ M ∈ S, ¬ Commute M P then
        (sim (next k) (measureSubgroup S P k) ks).map fun r => (r.1 / p, r.2)
      else none

/-- **Prime-Dimension Qudit Gottesman–Knill Theorem**: for any adaptive qudit stabilizer circuit
`C` (with `P ^ p = 1` on all measurements), stabilizer subgroup `S`, outcome sequence `ks`, and
state `ψ ∈ fixedSpace S`, if `C.sim S ks = some (w, S')`, then the branch operator `branchOp C ks`
scales the squared norm of `ψ` by `w` and maps `ψ` into `fixedSpace S'`. -/
theorem sim_spec (C : QuditStabCircuit p ι) (hC : C.MeasOrderP) (S : Subgroup (QuditPauli p ι))
    (ks : List (ZMod p)) {w : ℚ} {S' : Subgroup (QuditPauli p ι)}
    (h : C.sim S ks = some (w, S')) {ψ : (ι → ZMod p) → ℂ}
    (hψ : ψ ∈ fixedSpace (S : Set (QuditPauli p ι))) :
    star (branchOp C ks *ᵥ ψ) ⬝ᵥ (branchOp C ks *ᵥ ψ) = (w : ℂ) * (star ψ ⬝ᵥ ψ) ∧
      branchOp C ks *ᵥ ψ ∈ fixedSpace (S' : Set (QuditPauli p ι)) := by
  induction C generalizing S ks w S' ψ with
  | done =>
    cases ks with
    | nil =>
      simp only [sim, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [branchOp, hψ]
    | cons k ks =>
      simp only [sim, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [branchOp]
  | gate g next ih =>
    let f : QuditPauli p ι →* QuditPauli p ι :=
      ((QuditPauliAut.toMulAut g.toPauliAut : QuditPauli p ι ≃* QuditPauli p ι) :
        QuditPauli p ι →* QuditPauli p ι)
    have hmap : (fixedSpace (S : Set (QuditPauli p ι))).map g.toMatrix.mulVecLin =
        fixedSpace ((S.map f : Subgroup (QuditPauli p ι)) : Set (QuditPauli p ι)) := by
      rw [Subgroup.coe_map]
      exact QuditPauli.map_fixedSpace_of_forall_mul_eq g.toMatrix_mem_unitaryGroup g.toPauliAut
        (fun P => by rw [QuditCliffordGate.toPauliAut_apply, g.toMatrix_mul_toMatrix])
        (S : Set (QuditPauli p ι))
    have hψ' : g.toMatrix *ᵥ ψ ∈
        fixedSpace ((S.map f : Subgroup (QuditPauli p ι)) : Set (QuditPauli p ι)) :=
      hmap ▸ ⟨ψ, hψ, rfl⟩
    have hunit : g.toMatrixᴴ * g.toMatrix = 1 :=
      Unitary.star_mul_self_of_mem g.toMatrix_mem_unitaryGroup
    obtain ⟨hprob, hmem⟩ := ih hC (S.map f) ks h hψ'
    refine ⟨?_, ?_⟩
    · rw [branchOp, ← Matrix.mulVec_mulVec, hprob,
        Matrix.star_mulVec_dotProduct_mulVec_of_isometry hunit]
    · rw [branchOp, ← Matrix.mulVec_mulVec]
      exact hmem
  | measure P next ih =>
    cases ks with
    | nil =>
      simp only [sim, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [branchOp]
    | cons k ks =>
      obtain ⟨hP, hnext⟩ := hC
      simp only [sim] at h
      split_ifs at h with h1 h2 h3
      · have hproj : measProj P k *ᵥ ψ = ψ := measProj_mulVec_of_mem h1 hψ
        simpa [branchOp, ← Matrix.mulVec_mulVec, hproj] using ih k (hnext k) S ks h hψ
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨j, hjk, hj⟩ := h2
        have hproj : measProj P k *ᵥ ψ = 0 := measProj_mulVec_of_ne hjk.symm hj hψ
        simp [branchOp, ← Matrix.mulVec_mulVec, hproj]
      · obtain ⟨⟨w₀, S₀⟩, hsim, heq⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hψ' : measProj P k *ᵥ ψ ∈
            fixedSpace (measureSubgroup S P k : Set (QuditPauli p ι)) :=
          measProj_mulVec_mem hP k hψ
        obtain ⟨hprob, hmem⟩ := ih k (hnext k) (measureSubgroup S P k) ks hsim hψ'
        refine ⟨?_, ?_⟩
        · rw [branchOp, ← Matrix.mulVec_mulVec, hprob, star_measProj_mulVec hP h3 k hψ]
          push_cast
          ring
        · rw [branchOp, ← Matrix.mulVec_mulVec]
          exact hmem

/-- The probability returned by `QuditStabCircuit.sim` equals the exact quantum branch
probability. -/
theorem star_branchOp_mulVec (C : QuditStabCircuit p ι) (hC : C.MeasOrderP)
    (S : Subgroup (QuditPauli p ι)) (ks : List (ZMod p)) {w : ℚ}
    {S' : Subgroup (QuditPauli p ι)} (h : C.sim S ks = some (w, S'))
    {ψ : (ι → ZMod p) → ℂ} (hψ : ψ ∈ fixedSpace (S : Set (QuditPauli p ι))) :
    star (branchOp C ks *ᵥ ψ) ⬝ᵥ (branchOp C ks *ᵥ ψ) = (w : ℂ) * (star ψ ⬝ᵥ ψ) :=
  (sim_spec C hC S ks h hψ).1

/-- The final stabilizer returned by `QuditStabCircuit.sim` fixes the post-circuit branch state. -/
theorem branchOp_mulVec_mem (C : QuditStabCircuit p ι) (hC : C.MeasOrderP)
    (S : Subgroup (QuditPauli p ι)) (ks : List (ZMod p)) {w : ℚ}
    {S' : Subgroup (QuditPauli p ι)} (h : C.sim S ks = some (w, S'))
    {ψ : (ι → ZMod p) → ℂ} (hψ : ψ ∈ fixedSpace (S : Set (QuditPauli p ι))) :
    branchOp C ks *ᵥ ψ ∈ fixedSpace (S' : Set (QuditPauli p ι)) :=
  (sim_spec C hC S ks h hψ).2

/-- For odd prime `p`, the qudit Gottesman–Knill theorem requires no order hypothesis on the
measured operators. -/
theorem sim_spec_of_odd (hp : Odd p) (C : QuditStabCircuit p ι) (S : Subgroup (QuditPauli p ι))
    (ks : List (ZMod p)) {w : ℚ} {S' : Subgroup (QuditPauli p ι)}
    (h : C.sim S ks = some (w, S')) {ψ : (ι → ZMod p) → ℂ}
    (hψ : ψ ∈ fixedSpace (S : Set (QuditPauli p ι))) :
    star (branchOp C ks *ᵥ ψ) ⬝ᵥ (branchOp C ks *ᵥ ψ) = (w : ℂ) * (star ψ ⬝ᵥ ψ) ∧
      branchOp C ks *ᵥ ψ ∈ fixedSpace (S' : Set (QuditPauli p ι)) :=
  sim_spec C (measOrderP_of_odd hp C) S ks h hψ

/-- **Completeness of qudit stabilizer simulation on pure stabilizer states**: if `S` contains no
nontrivial scalars and has maximal size `|S| = p ^ |ι|`, then `C.sim S ks` succeeds (`isSome`)
for every outcome sequence `ks`. -/
theorem isSome_sim (C : QuditStabCircuit p ι) (hC : C.MeasOrderP)
    {S : Subgroup (QuditPauli p ι)}
    (hS : ∀ a : ZMod p, (scalar a : QuditPauli p ι) ∈ S → a = 0)
    (hcard : Nat.card S = p ^ Fintype.card ι) (ks : List (ZMod p)) :
    (C.sim S ks).isSome := by
  induction C generalizing S ks with
  | done =>
    cases ks <;> rfl
  | gate g next ih =>
    let f : QuditPauli p ι →* QuditPauli p ι :=
      ((QuditPauliAut.toMulAut g.toPauliAut : QuditPauli p ι ≃* QuditPauli p ι) :
        QuditPauli p ι →* QuditPauli p ι)
    have hf_inj : Function.Injective f := g.toPauliAut.injective
    have hS' : ∀ a : ZMod p, (scalar a : QuditPauli p ι) ∈ S.map f → a = 0 := by
      rintro a ⟨M, hM, hMa⟩
      have hsc : f (scalar a) = scalar a := g.toPauliAut.apply_scalar a
      exact hS a (hf_inj (hMa.trans hsc.symm) ▸ hM)
    have hcard' : Nat.card (S.map f) = p ^ Fintype.card ι := by
      rw [← Nat.card_congr (S.equivMapOfInjective f hf_inj).toEquiv, hcard]
    exact ih hC hS' hcard' ks
  | measure P next ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      obtain ⟨hP, hnext⟩ := hC
      simp only [sim]
      split_ifs with h1 h2 h3
      · exact ih k (hnext k) hS hcard ks
      · rfl
      · rw [Option.isSome_map]
        exact ih k (hnext k) (trivial_scalar_measureSubgroup hS hP h3 k)
          (card_measureSubgroup_of_card_eq hS hcard hP h3 k) ks
      · exfalso
        push Not at h3
        obtain ⟨j, hj⟩ := exists_scalar_mul_mem_of_card_eq hS hcard h3
        by_cases hjk : j = k
        · subst hjk; exact h1 hj
        · exact h2 ⟨j, hjk, hj⟩

/-- For odd prime `p`, stabilizer simulation succeeds on every pure qudit stabilizer state and
every adaptive circuit without any order hypothesis. -/
theorem isSome_sim_of_odd (hp : Odd p) (C : QuditStabCircuit p ι)
    {S : Subgroup (QuditPauli p ι)}
    (hS : ∀ a : ZMod p, (scalar a : QuditPauli p ι) ∈ S → a = 0)
    (hcard : Nat.card S = p ^ Fintype.card ι) (ks : List (ZMod p)) :
    (C.sim S ks).isSome :=
  isSome_sim C (measOrderP_of_odd hp C) hS hcard ks

end QuditStabCircuit
