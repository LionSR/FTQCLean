/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.ProjectiveDensity

/-!
# Universality on a tensor factor

A matrix algebra on a chosen tensor factor, local tangent directions, and projective universality
after relabelling the wires.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

section

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : N ≃ A × B)

local notation "MA" => Matrix A A ℂ
local notation "MB" => Matrix B B ℂ
local notation "UA" => Matrix.unitaryGroup A ℂ

/-!
## A local matrix algebra on a chosen tensor factor

The identification of the full register with the local and idle wires
is explicit. Reindexing in both directions uses the same permutation.
-/

def factor (e : N ≃ A × B) : MA →ₐ[ℂ] Mat where
  toFun X := (X ⊗ₖ (1 : MB)).submatrix e e
  map_add' X Y := by rw [add_kronecker]; rfl
  map_zero' := by rw [zero_kronecker]; rfl
  map_one' := by rw [one_kronecker_one, submatrix_one_equiv]
  map_mul' X Y := by rw [submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_kronecker,
      one_kronecker_one]
    change z • (1 : Matrix (A × B) (A × B) ℂ).submatrix e e = _
    rw [submatrix_one_equiv]

theorem factor_entry (X : MA) (u v : N) :
    factor e X u v =
      if (e u).2 = (e v).2 then X (e u).1 (e v).1 else 0 := by
  change ((X ⊗ₖ (1 : MB)).submatrix e e) u v = _
  simp [kroneckerMap_apply, Matrix.one_apply]

theorem factor_star (X : MA) : (factor e X)ᴴ = factor e Xᴴ := by
  ext u v
  by_cases h : (e u).2 = (e v).2
  · simp [Matrix.conjTranspose_apply, factor_entry, h]
  simp [Matrix.conjTranspose_apply, factor_entry, h, Ne.symm h]

theorem factor_continuous : Continuous (factor e) :=
  (factor e).toLinearMap.continuous_of_finiteDimensional

theorem factor_real (s : ℝ) (X : MA) : factor e (s • X) = s • factor e X := by
  ext u v
  simp [factor_entry]

theorem factor_exp (X : MA) :
    factor e (NormedSpace.exp X) = NormedSpace.exp (factor e X) := by
  have _ : CompleteSpace MA := FiniteDimensional.completeSpace ℂ MA
  apply NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (factor e) (factor_continuous e) X
  rw [NormedSpace.expSeries_radius_eq_top]
  exact edist_lt_top _ _

def located (e : N ≃ A × B) : UA →* Un where
  toFun g := ⟨factor e g.val, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    rw [factor_star, ← map_mul, conjTranspose_mul_self' g.property, map_one]⟩
  map_one' := Subtype.ext (map_one (factor e))
  map_mul' g h := Subtype.ext (map_mul (factor e) g.val h.val)

theorem located_continuous : Continuous (located e) :=
  ((factor_continuous e).comp continuous_subtypeVal).subtype_mk _

/-!
## Projective density supplies local tangent directions

An added scalar on the active register acts as one global scalar even
in the presence of spectators. Closure and differentiation take place
in the entire register.
-/

section

variable {S : Set (Matrix.unitaryGroup A ℂ)}

theorem Universal.local_closure (hs : Universal S) (hp : AllPhases K)
    (hl : ∀ g ∈ S, located e g ∈ K) (u : UA) : located e u ∈ K.topologicalClosure := by
  have h : Subgroup.closure (S ∪ ScalarSet A) ≤ K.comap (located e) := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    change located e g ∈ K
    rcases hg with h | ⟨z, he⟩
    · exact hl _ h
    refine hp _ ⟨z, ?_⟩
    change factor e g.val = _
    rw [he, map_smul, map_one]
  have h' : (Subgroup.closure (S ∪ ScalarSet A) : Set UA) ⊆
      (located e) ⁻¹' (K.topologicalClosure : Set Un) :=
    fun _ ha => K.le_topologicalClosure (h ha)
  exact closure_minimal h' (K.isClosed_topologicalClosure.preimage (located_continuous e))
    (hs.projective u)

theorem Universal.tangent (hs : Universal S) (hp : AllPhases K)
    (hl : ∀ g ∈ S, located e g ∈ K) {X : MA} (hx : Xᴴ = -X) :
    factor e X ∈ lieAlgebra K := by
  refine mem_lieAlgebra_iff.mpr ⟨by rw [factor_star, hx, map_neg], fun t => ?_⟩
  let g : UA := ⟨NormedSpace.exp (t • X), EastinKnill.exp_smul_mem_unitaryGroup hx t⟩
  refine ⟨located e g, hs.local_closure e hp hl g, ?_⟩
  change factor e (NormedSpace.exp (t • X)) = _
  rw [factor_exp, factor_real]

end

end

/-!
## Projective universality in the user layout

Changing the names of basis elements conjugates both the generated
subgroup and its closure.
-/

section

variable {A : Type} [Fintype A] [DecidableEq A] (e : N ≃ A)

def byOne (e : N ≃ A) : N ≃ A × Unit where
  toFun x := (e x, ())
  invFun p := e.symm p.1
  left_inv := e.left_inv
  right_inv p := Prod.ext (e.apply_symm_apply p.1) rfl

def relabel (e : N ≃ A) : Matrix.unitaryGroup A ℂ →* Un :=
  located (byOne e)

theorem relabel_apply (g : Matrix.unitaryGroup A ℂ) :
    (relabel e g : Mat) = g.val.submatrix e e := by
  ext i j
  change factor (byOne e) g.val i j = _
  rw [factor_entry, ite_eq_left rfl]
  rfl

theorem relabel_inverse (g : Un) : relabel e (relabel e.symm g) = g := by
  apply Subtype.ext
  rw [relabel_apply, relabel_apply, Matrix.submatrix_submatrix]
  simp

theorem Universal.relabeling {S : Set (Matrix.unitaryGroup A ℂ)} (h : Universal S) :
    Universal (relabel e '' S) := by
  constructor
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨u⁻¹, h.inverse u hu, map_inv _ _⟩
  let H := Subgroup.closure (relabel e '' S ∪ ScalarSet N)
  have hp : AllPhases H := fun _ hh => Subgroup.subset_closure (.inr hh)
  have hh (u) (hu : u ∈ S) : located (byOne e) u ∈ H :=
    Subgroup.subset_closure (.inl ⟨u, hu, rfl⟩)
  intro g
  have hg : relabel e (relabel e.symm g) ∈ H.topologicalClosure :=
    h.local_closure _ hp hh (relabel e.symm g)
  rw [relabel_inverse] at hg
  exact hg

end

end

end FTQCLean.AharonovBenOr.PolynomialDensity
