/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.KrausFamily
import FTQCLean.Quantum.Register.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Operations on Kraus families

Three constructions of quantum operations in operator-sum form: the composition of two
operations, the product of operations acting independently on the sites of a register, and
the mixture that applies one of finitely many operators with given probabilities.

Source: Gottesman, Section 1.2 (operator-sum representation, pp. 10-13) and Section 1.3,
Definition 1.8 (p. 17).

## Main definitions

* `KrausFamily.comp L K`: first `K`, then `L`.
* `KrausFamily.pi K`: the operation `K i` on site `i`, independently for all sites.
* `KrausFamily.mixture p U`: the operator `U i` with probability `p i`.
* `Matrix.fiberProj f o`: the diagonal projector onto the basis states on which `f` takes the
  value `o`.

## Main statements

* `KrausFamily.isTP_iff_forall_trace_map`: a family is a quantum channel exactly when its map
  preserves the trace.
* `KrausFamily.map_comp`: the map of a composition is the composition of the maps.
* `KrausFamily.IsTP.comp`, `KrausFamily.isTP_pi`, `KrausFamily.isTP_mixture`: the three
  constructions give quantum channels from quantum channels, respectively from isometries
  and a probability distribution.
* `KrausFamily.map_mixture`: the map of a mixture is `ρ ↦ ∑ i, p i • (U i * ρ * (U i)ᴴ)`.
* `KrausFamily.map_pi_piKron`: an independent product acts factorwise on product operators.
* `KrausFamily.IsTraceNonincreasing.comp`: composition preserves trace nonincrease.
* `KrausFamily.map_posSemidef`: the map of a Kraus family preserves positive semidefiniteness.
-/

open Matrix
open scoped ComplexOrder

namespace Matrix

variable {X O : Type*} [Fintype X] [DecidableEq X] [DecidableEq O]

/-- The diagonal projector onto the basis states on which `f` takes the value `o`. -/
def fiberProj (f : X → O) (o : O) : Matrix X X ℂ :=
  diagonal fun x => if f x = o then 1 else 0

omit [Fintype X] in
theorem fiberProj_conjTranspose (f : X → O) (o : O) : (fiberProj f o)ᴴ = fiberProj f o := by
  rw [fiberProj, diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split <;> simp

theorem fiberProj_mul_self (f : X → O) (o : O) : fiberProj f o * fiberProj f o = fiberProj f o := by
  rw [fiberProj, diagonal_mul_diagonal]
  congr 1
  funext x
  split <;> simp

end Matrix

namespace KrausFamily

variable {α β γ : Type}

/-- A Kraus family has effect `1` exactly when its map preserves the trace of every matrix
(Gottesman, Definition 1.1 and the completeness relation of the operator-sum representation,
p. 10). -/
theorem isTP_iff_forall_trace_map [Fintype α] [Fintype β] [DecidableEq α]
    {K : KrausFamily α β} : K.IsTP ↔ ∀ ρ : Matrix α α ℂ, (K.map ρ).trace = ρ.trace := by
  refine ⟨fun h ρ ↦ trace_map h ρ, fun h ↦ ?_⟩
  rw [isTP_iff_effect_eq_one]
  refine Matrix.ext_iff_trace_mul_left.mpr fun ρ ↦ ?_
  rw [Matrix.mul_one, ← h ρ, map_apply, trace_sum, effect, Matrix.mul_sum, trace_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (Matrix.trace_mul_comm ρ _).trans (Matrix.trace_mul_cycle (K.op i) ρ (K.op i)ᴴ).symm

section Comp

/-- The composition of two Kraus families, first `K`, then `L`: the products of their
operators, indexed by pairs. -/
def comp [Fintype β] (L : KrausFamily β γ) (K : KrausFamily α β) : KrausFamily α γ :=
  ⟨L.Index × K.Index, fun p ↦ L.op p.1 * K.op p.2⟩

@[simp]
theorem comp_op [Fintype β] (L : KrausFamily β γ) (K : KrausFamily α β)
    (p : L.Index × K.Index) : (L.comp K).op p = L.op p.1 * K.op p.2 :=
  rfl

/-- The map of a composition of Kraus families is the composition of their maps. -/
theorem map_comp [Fintype α] [Fintype β] (L : KrausFamily β γ)
    (K : KrausFamily α β) (ρ : Matrix α α ℂ) : (L.comp K).map ρ = L.map (K.map ρ) := by
  change ∑ p : L.Index × K.Index, (L.op p.1 * K.op p.2) * ρ * (L.op p.1 * K.op p.2)ᴴ =
    ∑ i, L.op i * (∑ j, K.op j * ρ * (K.op j)ᴴ) * (L.op i)ᴴ
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- The composition of two quantum channels is a quantum channel. -/
theorem IsTP.comp [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    {L : KrausFamily β γ} {K : KrausFamily α β} (hL : L.IsTP) (hK : K.IsTP) :
    (L.comp K).IsTP := by
  have hL' : ∑ i, (L.op i)ᴴ * L.op i = 1 := hL
  have hK' : ∑ j, (K.op j)ᴴ * K.op j = 1 := hK
  change ∑ p : L.Index × K.Index, (L.op p.1 * K.op p.2)ᴴ * (L.op p.1 * K.op p.2) = 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ j : K.Index, ∑ i : L.Index, (L.op i * K.op j)ᴴ * (L.op i * K.op j) =
      (K.op j)ᴴ * K.op j := fun j ↦ by
    calc ∑ i, (L.op i * K.op j)ᴴ * (L.op i * K.op j)
        = ∑ i, (K.op j)ᴴ * ((L.op i)ᴴ * L.op i) * K.op j := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (K.op j)ᴴ * (∑ i, (L.op i)ᴴ * L.op i) * K.op j := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = (K.op j)ᴴ * K.op j := by rw [hL', Matrix.mul_one]
  rw [Finset.sum_congr rfl fun j _ ↦ h j, hK']

open scoped MatrixOrder in
/-- The composition of two trace-nonincreasing Kraus families is trace nonincreasing: its
effect is `∑ j, (K j)ᴴ * E_L * K j`, at most `∑ j, (K j)ᴴ * K j`, at most `1`. -/
theorem IsTraceNonincreasing.comp [Finite α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] {L : KrausFamily β γ} {K : KrausFamily α β}
    (hL : L.IsTraceNonincreasing) (hK : K.IsTraceNonincreasing) :
    (L.comp K).IsTraceNonincreasing := by
  have hE : (L.comp K).effect = ∑ j, (K.op j)ᴴ * L.effect * K.op j := by
    change ∑ p : L.Index × K.Index, (L.op p.1 * K.op p.2)ᴴ * (L.op p.1 * K.op p.2) = _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [effect, Matrix.mul_sum, Matrix.sum_mul]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hsub : (1 : Matrix α α ℂ) - (L.comp K).effect =
      (1 - K.effect) + ∑ j, (K.op j)ᴴ * (1 - L.effect) * K.op j := by
    rw [hE]
    simp only [effect, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Finset.sum_sub_distrib]
    abel
  rw [IsTraceNonincreasing, Matrix.le_iff, hsub]
  exact (Matrix.le_iff.mp hK).add (posSemidef_sum _ fun j _ ↦
    (Matrix.le_iff.mp hL).conjTranspose_mul_mul_same (K.op j))

end Comp

section Pi

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → Type}

/-- The independent product of Kraus families over the sites of a register: the family `K i`
acts on site `i` (Gottesman, Definition 1.8, p. 17). Its operators are the products over the
sites of one operator of each family. -/
def pi (K : ∀ i, KrausFamily (X i) (Y i)) : KrausFamily (∀ i, X i) (∀ i, Y i) :=
  ⟨∀ i, (K i).Index, fun j ↦ piKron fun i ↦ (K i).op (j i)⟩

@[simp]
theorem pi_op (K : ∀ i, KrausFamily (X i) (Y i)) (j : ∀ i, (K i).Index) :
    (pi K).op j = piKron fun i ↦ (K i).op (j i) :=
  rfl

/-- A sum over choice functions of product operators is the product operator of the sums:
`∑ j, ⨂ i, f i (j i) = ⨂ i, ∑ k, f i k`. -/
theorem sum_piKron {J : ι → Type} [∀ i, Fintype (J i)] {Z W : ι → Type}
    (f : ∀ i, J i → Matrix (Z i) (W i) ℂ) :
    ∑ j : ∀ i, J i, piKron (fun i ↦ f i (j i)) = piKron fun i ↦ ∑ k, f i k := by
  ext x y
  simp only [Matrix.sum_apply, piKron_apply]
  exact (Fintype.prod_sum fun i k ↦ f i k (x i) (y i)).symm

/-- An independent product of quantum channels is a quantum channel
(Gottesman, Definition 1.8, p. 17). -/
theorem isTP_pi [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)]
    {K : ∀ i, KrausFamily (X i) (Y i)} (h : ∀ i, (K i).IsTP) : (pi K).IsTP := by
  change ∑ j : ∀ i, (K i).Index, (piKron fun i ↦ (K i).op (j i))ᴴ *
    piKron (fun i ↦ (K i).op (j i)) = 1
  simp only [piKron_conjTranspose, piKron_mul]
  rw [sum_piKron (fun i k ↦ ((K i).op k)ᴴ * (K i).op k)]
  exact (congrArg piKron (funext h)).trans piKron_one

/-- The independent product of Kraus families sends a product operator to the product of the
images of its factors (Gottesman, Definition 1.8, p. 17). -/
theorem map_pi_piKron [∀ i, Fintype (X i)]
    (K : ∀ i, KrausFamily (X i) (Y i)) (ρ : ∀ i, Matrix (X i) (X i) ℂ) :
    (pi K).map (piKron ρ) = piKron fun i ↦ (K i).map (ρ i) := by
  change ∑ j : ∀ i, (K i).Index, (piKron fun i ↦ (K i).op (j i)) * piKron ρ *
    (piKron fun i ↦ (K i).op (j i))ᴴ = _
  simp only [piKron_conjTranspose, piKron_mul]
  exact sum_piKron (fun i k ↦ (K i).op k * ρ i * ((K i).op k)ᴴ)

end Pi

section Mixture

variable {κ : Type} [Fintype κ]

/-- The mixture that applies the operator `U i` with probability `p i`: the Kraus operators
are `√(p i) • U i`. -/
noncomputable def mixture (p : κ → ℝ) (U : κ → Matrix β α ℂ) : KrausFamily α β :=
  ⟨κ, fun i ↦ ((√(p i) : ℝ) : ℂ) • U i⟩

@[simp]
theorem mixture_op (p : κ → ℝ) (U : κ → Matrix β α ℂ) (i : κ) :
    (mixture p U).op i = ((√(p i) : ℝ) : ℂ) • U i :=
  rfl

theorem ofReal_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) :
    ((√x : ℝ) : ℂ) * ((√x : ℝ) : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- The map of a mixture with nonnegative weights is `ρ ↦ ∑ i, p i • (U i * ρ * (U i)ᴴ)`. -/
theorem map_mixture [Fintype α] {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (U : κ → Matrix β α ℂ)
    (ρ : Matrix α α ℂ) :
    (mixture p U).map ρ = ∑ i, (p i : ℂ) • (U i * ρ * (U i)ᴴ) := by
  change ∑ i : κ, ((√(p i) : ℝ) : ℂ) • U i * ρ * (((√(p i) : ℝ) : ℂ) • U i)ᴴ = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ofReal_sqrt_mul_self (hp i)]

/-- A mixture of isometries with a probability distribution as weights is a quantum
channel. -/
theorem isTP_mixture [Fintype β] [DecidableEq α] {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) {U : κ → Matrix β α ℂ} (hU : ∀ i, (U i)ᴴ * U i = 1) :
    (mixture p U).IsTP := by
  change ∑ i : κ, (((√(p i) : ℝ) : ℂ) • U i)ᴴ * (((√(p i) : ℝ) : ℂ) • U i) = 1
  have h : ∀ i : κ, (((√(p i) : ℝ) : ℂ) • U i)ᴴ * (((√(p i) : ℝ) : ℂ) • U i) =
      (p i : ℂ) • (1 : Matrix α α ℂ) := fun i ↦ by
    simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ofReal_sqrt_mul_self (hp i), hU i]
  rw [Finset.sum_congr rfl fun i _ ↦ h i, ← Finset.sum_smul, ← Complex.ofReal_sum, hsum,
    Complex.ofReal_one, one_smul]

end Mixture

/-- The map of a Kraus family sends positive semidefinite matrices to positive semidefinite
matrices (Gottesman, Section 1.2.3, p. 10). -/
theorem map_posSemidef [Fintype α] [Finite β] (K : KrausFamily α β) {ρ : Matrix α α ℂ}
    (hρ : ρ.PosSemidef) : (K.map ρ).PosSemidef := by
  rw [map_apply]
  exact posSemidef_sum _ fun i _ ↦ hρ.mul_mul_conjTranspose_same (K.op i)

/-- The conjugate of a `0`/`1` indicator. -/
theorem star_ite_one_zero (p : Prop) [Decidable p] :
    star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

end KrausFamily
