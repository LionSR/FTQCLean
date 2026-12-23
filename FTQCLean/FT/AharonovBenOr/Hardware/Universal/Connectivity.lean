/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Selection
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Diagonal

/-!
# Connectivity of the register basis

Two pure basis states differing in many symbols are joined by
single-symbol updates. Taking a bracket along the path gives
the entire complex off-diagonal plane for the two endpoints.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {I A C Q : Type}
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype Q] [DecidableEq Q]

local notation "Wd" => I → Q
local notation "M₁" => Matrix (I → Q) (I → Q) ℂ
local notation "U₁" => Matrix.unitaryGroup (I → Q) ℂ
local notation "U₀" => Matrix.unitaryGroup (A → Q) ℂ

variable {K : Subgroup (Matrix.unitaryGroup (I → Q) ℂ)} {i j : I} {x y : I → Q}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

theorem SiteBasis.adjacent (h : SiteBasis K) (ha : Away i x y)
    (hne : x ≠ y) (z : ℂ) : edge x y z ∈ lieAlgebra K := by
  obtain ⟨M, hm, he, hu⟩ := h.restrict ha (fun e => hne (ha.same e))
    (univ.erase i) (notMem_erase _ _) z
  have hm' : M = edge x y (M x y) := by
    apply edge_eq hne (mem_lieAlgebra_iff.mp hm).1
    intro u v hx hy
    by_contra hv
    obtain ⟨ht, hw, h₀⟩ := hu u v hv
    have e : Away i u x := fun j hj => h₀ j (mem_erase_of_ne_of_mem hj (mem_univ _))
    have e' : Away i v x := fun j hj => (ht j hj).symm.trans (e j hj)
    have d : Away i u y := fun j hj => (e j hj).trans (ha j hj)
    have d' : Away i v y := fun j hj => (e' j hj).trans (ha j hj)
    rcases hw with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
    · exact hx ⟨e.reverse.same hu', d'.reverse.same hv'⟩
    exact hy ⟨d.reverse.same hu', e'.reverse.same hv'⟩
  rw [he] at hm'
  exact hm' ▸ hm

theorem SiteBasis.connected (h : SiteBasis K) (S : Finset I)
    (ha : ∀ j ∉ S, x j = y j) (hne : x ≠ y) (z : ℂ) :
    edge x y z ∈ lieAlgebra K := by
  induction S using Finset.induction_on generalizing x z with
  | empty => exact (hne (funext fun j => ha j (notMem_empty _))).elim
  | @insert i S _ ih =>
    let w := Function.update x i (y i)
    have ht : Away i x w := by
      intro j hj
      simp [w, hj]
    have hs : ∀ j ∉ S, w j = y j := by
      intro j hj
      by_cases hji : j = i
      · simp [w, hji]
      exact (ht j hji).symm.trans (ha j (by simp [hji, hj]))
    by_cases hw : w = y
    · exact h.adjacent (hw ▸ ht) hne z
    by_cases hx : x = w
    · exact hx.symm ▸ ih hs hw z
    rw [← chain_edge hx hw hne]
    exact tangent_bracket (h.adjacent ht hx z) (ih hs hw 1)

theorem SiteBasis.edges (h : SiteBasis K) : AllEdges K :=
  fun _ _ hne z => h.connected univ (by simp) hne z

theorem SiteBasis.dense (h : SiteBasis K) (hp : AllPhases K) :
    Dense (K : Set U₁) := h.edges.dense hp

end

end FTQCLean.AharonovBenOr.PolynomialDensity
