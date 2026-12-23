/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ReferencePatches
import FTQCLean.FT.AharonovBenOr.Network.Basis.Comparison
import FTQCLean.FT.AharonovBenOr.Computation.Code.Definition

/-!
# Complementary marginals of basis inputs
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

local instance noStartSites : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace BasisCase

def state (x : Wire A Q) : Act Q (side A start) (side A start) :=
  Entrance.density ((split A start Q).symm (x, default))

theorem state_marginal (s : Finset A) (x : Wire A Q)
    (a b : GoodPart Q s) (i j : Wire start Q) :
    outside s (state x) (a, i) (b, j) =
      if a = (siteSplit Q s x).2 ∧ b = (siteSplit Q s x).2 then 1 else 0 := by
  classical
  rw [state, Entrance.density_formula]
  simp only [outside, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_unique,
    loadWord, Matrix.of_apply, Equiv.symm_apply_eq, Equiv.apply_symm_apply,
    Prod.ext_iff, Subsingleton.elim i default, Subsingleton.elim j default, and_true]
  let e := siteSplit Q s
  change (∑ d, (@ite ℂ (e.symm (d, a) = x) (Classical.propDecidable _) 1 0) *
    star (@ite ℂ (e.symm (d, b) = x) (Classical.propDecidable _) 1 0)) =
    if a = (e x).2 ∧ b = (e x).2 then 1 else 0
  rw [Finset.sum_eq_single_of_mem (e x).1 (mem_univ _)]
  · simp only [Equiv.symm_apply_eq, Prod.ext_iff, true_and]
    by_cases ha : a = (e x).2 <;> by_cases hb : b = (e x).2 <;> simp [ha, hb]
  intro d _ hd
  simp [Equiv.symm_apply_eq, Prod.ext_iff, hd]

theorem outside_iff (s : Finset A) (x y : Wire A Q) :
    outside s (state x) = outside s (state y) ↔ ∀ i ∉ s, x i = y i := by
  classical
  constructor
  · intro h i hi
    let u : GoodPart Q s × Wire start Q := ((siteSplit Q s x).2, default)
    have h' := congrFun (congrFun h u) u
    simp only [u, state_marginal, and_self, ite_true] at h'
    have e : (siteSplit Q s x).2 = (siteSplit Q s y).2 := by
      split at h'
      · assumption
      exact False.elim (one_ne_zero h')
    exact congrFun e ⟨i, hi⟩
  intro h
  have e : (siteSplit Q s x).2 = (siteSplit Q s y).2 :=
    funext fun i => h i.val i.property
  funext ⟨a, i⟩ ⟨b, j⟩
  rw [state_marginal, state_marginal, e]

theorem deviates_iff (x y : Wire A Q) (n : Unit → ℕ) :
    Deviation (oneBlock A) n (state x) (state y) ↔
      ∃ s : Finset A, s.card ≤ n () ∧ ∀ i ∉ s, x i = y i := by
  classical
  simp [Deviation, oneBlock, outside_iff, Unique.forall_iff]

end BasisCase

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
