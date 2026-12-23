/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Universal.Factor

/-!
# Projective density supplies local tangent directions

An added scalar on the active register acts as one global scalar even
in the presence of spectators. Closure and differentiation take place
in the entire register.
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

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : N ≃ A × B)

local notation "MA" => Matrix A A ℂ
local notation "MB" => Matrix B B ℂ
local notation "UA" => Matrix.unitaryGroup A ℂ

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

end FTQCLean.AharonovBenOr.PolynomialDensity
