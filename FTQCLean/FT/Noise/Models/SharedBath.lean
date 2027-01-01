/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.GroupedAmplitude
import FTQCLean.FT.Gadget.PersistentEnvironment

/-!
# Ordered local interactions with one quantum environment

The bath is carried coherently through the sequence. At one elementary
location the full perturbation is an arbitrary unitary on its data
support and the bath. The smallness condition is distance from a
contraction acting on the bath alone. In particular one may subtract
the identity-Pauli coefficient as in Aliferis, Gottesman and Preskill,
[§11, Eqs. 60–61](https://arxiv.org/abs/quant-ph/0504218).
No sum of norms of Pauli components enters the bound.
-/

open Finset Matrix AmplitudeMasks
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace PersistentEnv

noncomputable section

variable {Q E L : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] {η : ℝ}

/-- Joint operators on qubits and a bath with arbitrary basis type. -/
abbrev Joint (Q E : Type) := Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ

omit [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] in
theorem supported_block {S : Finset Q} {A : Joint Q E} (ha : A ∈ interactionsOn S) (i j : E) :
    (envBlock A i j).IsSupportedOn S := by
  induction ha using Submodule.span_induction with
  | mem U h =>
    obtain ⟨M,V,hm,rfl⟩ := h
    rw [envBlock_kronecker]
    exact hm.smul _
  | zero => exact Matrix.IsSupportedOn.zero _
  | add _ _ _ _ h h' => exact h.add h'
  | smul c _ _ h => exact h.smul c

theorem free_le (A : Matrix E E ℂ) (ha : Aᴴ * A ≤ 1) :
    ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ A)ᴴ * (1 ⊗ₖ A) ≤ 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  have he : (1 : Joint Q E) - (1 ⊗ₖ (Aᴴ * A)) =
      (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (1 - Aᴴ * A) := by
    conv => lhs; lhs; rw [← one_kronecker_one]
    ext x y
    simp only [Matrix.sub_apply, kroneckerMap_apply, mul_sub]
  rw [Matrix.le_iff, he]
  exact (nonneg_iff_posSemidef.mp zero_le_one).kronecker (Matrix.le_iff.mp ha)

/-- Every Pauli coefficient of a joint isometry is contractive on the
bath. The identity coefficient can thus be taken as the free part. -/
theorem coefficient_le {A : Joint Q E} (ha : Aᴴ * A = 1) (v : Symp Q F2) :
    (envCoeff A v)ᴴ * envCoeff A v ≤ 1 := by
  have h := sum_conjTranspose_mul_eq_one _ (eq_sum_envCoeff A) ha
  refine le_trans ?_ h.le
  exact single_le_sum (f := fun i => (envCoeff A i)ᴴ * envCoeff A i)
    (fun i _ => nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self _)) (mem_univ v)

/-- The order is part of the implementation, even for interactions
on disjoint sets of qubits. The bath may be common to all of them. -/
structure Couplings (S : L → Finset Q) (E : Type) [Fintype E] [DecidableEq E] (w : L → ℝ) where
  order : List L
  once : order.Nodup
  all : ∀ l, l ∈ order
  U : L → Joint Q E
  neutral : L → Matrix E E ℂ
  support : ∀ l, U l ∈ interactionsOn (S l)
  unitary : ∀ l, (U l)ᴴ * U l = 1
  contract : ∀ l, (neutral l)ᴴ * neutral l ≤ 1
  small : ∀ l, ‖U l - (1 ⊗ₖ neutral l)‖ ≤ w l

/-- The homogeneous case. -/
abbrev Layer (S : L → Finset Q) (E : Type) [Fintype E] [DecidableEq E] (η : ℝ) :=
  Couplings S E (fun _ => η)

namespace Couplings

variable {S : L → Finset Q} {w : L → ℝ} (P : Couplings S E w)

def step (l : L) := relative (P.U l) (1 ⊗ₖ P.neutral l) (w l)

def eval (a : L → Mode) := ordered P.step P.order a

theorem varies : Grouped.Varying P.eval w :=
  fun l _ ha => ordered_split _ (relative_split (P.small l)) ha P.once (P.all l)

theorem gram (a : L → Mode) : (P.eval a)ᴴ * P.eval a ≤ 1 :=
  ordered_le _ _ (fun l => relative_le (P.unitary l)
    (free_le _ (P.contract l)) (P.small l)) a

theorem full : (P.eval fun _ => .actual)ᴴ * P.eval (fun _ => .actual) = 1 :=
  ordered_full P.step P.order P.unitary

private theorem step_support (l : L) (m : Mode) {Z : Finset Q} (h : m ≠ .ideal → S l ⊆ Z)
    (i j : E) : (envBlock (P.step l m) i j).IsSupportedOn Z := by
  have hn : (envBlock ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ P.neutral l) i j).IsSupportedOn Z := by
    rw [envBlock_kronecker]
    exact (Matrix.isSupportedOn_one _).smul _
  cases m with
  | actual => exact (supported_block (P.support l) i j).mono (h (by decide))
  | ideal => exact hn
  | fault =>
    have hu := (supported_block (P.support l) i j).mono (h (by decide))
    exact (hu.sub hn).smul ((w l : ℂ)⁻¹)

/-- After making any substitutions, every environment block acts
only on the union of the nonideal supports. The intermediate bath
indices are summed coherently. -/
theorem block_support {a : L → Mode} {Z : Finset Q} (h : ∀ l, a l ≠ .ideal → S l ⊆ Z)
    (i j : E) : (envBlock (P.eval a) i j).IsSupportedOn Z := by
  unfold eval
  induction P.order generalizing i j with
  | nil =>
    rw [ordered, List.map_nil, List.prod_nil, ← one_kronecker_one, envBlock_kronecker]
    exact (Matrix.isSupportedOn_one _).smul _
  | cons l s ih =>
    rw [ordered, List.map_cons, List.prod_cons, envBlock_mul]
    change _ ∈ supportedOperators (fun _ : Q => F2) Z
    exact sum_mem fun k _ => (P.step_support l _ (h l) i k).mul (ih k j)

/-- The strength can be measured by the norm of the *sum* of all
nonidentity system Pauli components of the perturbation. -/
def ofPauli [Fintype L] (U : L → Joint Q E) (hs : ∀ l, U l ∈ interactionsOn (S l))
    (hu : ∀ l, (U l)ᴴ * U l = 1) (he : ∀ l, ‖U l - (1 ⊗ₖ envCoeff (U l) 0)‖ ≤ w l) :
    Couplings S E w :=
  ⟨univ.toList, nodup_toList _, fun _ => mem_toList.mpr (mem_univ _), U,
    fun l => envCoeff (U l) 0, hs, hu, fun l => coefficient_le (hu l) _, he⟩

include P in
theorem nonneg (l : L) : 0 ≤ w l := (norm_nonneg _).trans (P.small l)

end Couplings

namespace Layer

variable {S : L → Finset Q} (P : Layer S E η)

abbrev step := Couplings.step P

abbrev eval := Couplings.eval P

theorem expands : Expands P.eval η := P.varies

theorem gram (a : L → Mode) : (P.eval a)ᴴ * P.eval a ≤ 1 := Couplings.gram P a

theorem full : (P.eval fun _ => .actual)ᴴ * P.eval (fun _ => .actual) = 1 :=
  Couplings.full P

theorem block_support {a : L → Mode} {Z : Finset Q} (h : ∀ l, a l ≠ .ideal → S l ⊆ Z)
    (i j : E) : (envBlock (P.eval a) i j).IsSupportedOn Z :=
  Couplings.block_support P h i j

def ofPauli [Fintype L] (U : L → Joint Q E) (hs : ∀ l, U l ∈ interactionsOn (S l))
    (hu : ∀ l, (U l)ᴴ * U l = 1) (he : ∀ l, ‖U l - (1 ⊗ₖ envCoeff (U l) 0)‖ ≤ η) :
    Layer S E η :=
  Couplings.ofPauli U hs hu he

end Layer

section Boundaries

variable {X Y R : Type}

/-- Tensor an input with the fixed initial pure state of the bath. -/
def enter (ξ : E → ℂ) (v : X → ℂ) (x : X × E) := v x.1 * ξ x.2

/-- Fix a pure initial bath vector. Only the output basis index is
resolved. In particular no intermediate environment measurement occurs. -/
def exit (ξ : E → ℂ) (i : E) :
    Matrix (Y × E) (X × E) ℂ →ₗ[ℂ] Matrix Y X ℂ :=
  ∑ j, ξ j • envBlockLM i j

omit [DecidableEq E] in
theorem exit_apply (ξ : E → ℂ) (i : E) (M : Matrix (Y × E) (X × E) ℂ) :
    exit ξ i M = ∑ j, ξ j • envBlock M i j := by
  simp [exit, LinearMap.sum_apply, envBlockLM]

omit [DecidableEq E] in
theorem enter_norm [Fintype X] {ξ : E → ℂ} (hξ : star ξ ⬝ᵥ ξ = 1) (v : X → ℂ) :
    star (enter ξ v) ⬝ᵥ enter ξ v = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, enter, star_mul, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  conv => rhs; rw [← mul_one (star (v x) * v x), ← hξ, dotProduct, Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [Pi.star_apply]; ring

omit [DecidableEq E] in
theorem exit_mulVec [Fintype X] (ξ : E → ℂ) (i : E)
    (M : Matrix (Y × E) (X × E) ℂ) (v : X → ℂ) (y : Y) :
    (exit ξ i M *ᵥ v) y = (M *ᵥ enter ξ v) (y,i) := by
  simp only [exit_apply, mulVec, dotProduct, envBlock, Matrix.of_apply, Fintype.sum_prod_type,
    enter, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ring

omit [DecidableEq E] in
theorem exit_mass [Fintype X] [Fintype Y] [Fintype R] (ξ : E → ℂ)
    (M : R → Matrix (Y × E) (X × E) ℂ) (v : X → ℂ) :
    mass (fun y : R × E => exit ξ y.2 (M y.1) *ᵥ v) = mass (fun y => M y *ᵥ enter ξ v) := by
  simp only [mass, dotProduct, Pi.star_apply, Fintype.sum_prod_type, exit_mulVec]
  exact sum_congr rfl fun y _ => sum_comm

end Boundaries

end

end PersistentEnv
