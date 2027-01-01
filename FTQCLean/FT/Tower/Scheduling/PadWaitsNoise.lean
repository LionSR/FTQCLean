/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode.Bad

/-!
# Bad families pulled back along a map of locations

A circuit padded with wait locations (Gottesman, `arXiv:1310.2984v3`, l.95: a wait is a
location) has more locations than the original one. A map `π : Ω' → Ω` sends each location of
the padded circuit to the location that absorbs its faults (a wait to its owner, every other
location to itself). If the logical failure of the original circuit is controlled by a bad family
`F` of `Ω`, the failure of the padded circuit, read through `π`, is controlled by the pulled back
family `F.pull π`: the sets of locations of `Ω'` that contain exactly one point of the fibre of
each location of a member of `F`. When every fibre has at most `k` points, its enumerator at the
rate `p` is at most the enumerator of `F` at the rate `k p`.

The matching statement for random fault sets is `SmallSetFlip.IsLocalStochasticSet.image`
(`FT/Noise/TailBounds/FaultSetBound.lean`): the image along `π` of a fault set with a local
stochastic law of rate `p` has a local stochastic law of rate `k p`. So the threshold loses the
factor `k`, the largest number of locations absorbed by one location.

## Main definitions

* `BadFamily.pull`: the pulled back bad family.

## Main statements

* `BadFamily.avoiding_pull_iff`: a fault set avoids `F.pull π` if and only if its image avoids
  `F`.
* `BadFamily.enumerator_pull_le`: `enum (F.pull π) p ≤ enum F (k p)` when every fibre of `π` has
  at most `k` points.
-/

open Finset

namespace BadFamily

variable {Ω Ω' : Type*} [Fintype Ω'] [DecidableEq Ω] [DecidableEq Ω']

/-- **The pullback of a bad family** along `π : Ω' → Ω`: the unions over a member `f` of `F` of
one point of the fibre of each location of `f`. -/
def pull (F : BadFamily Ω) (π : Ω' → Ω) : BadFamily Ω' :=
  F.compDisj fun l => (univ.filter fun b => π b = l).image singleton

/-- A fault set avoids the pullback of `F` if and only if its image avoids `F`. -/
theorem avoiding_pull_iff (F : BadFamily Ω) (π : Ω' → Ω) (X : Finset Ω') :
    (F.pull π).Avoiding X ↔ F.Avoiding (X.image π) := by
  constructor
  · intro h f hf hfX
    have hex : ∀ i ∈ f, ∃ b ∈ X, π b = i := fun i hi => mem_image.1 (hfX hi)
    choose b hbX hbπ using hex
    let c : Ω → Finset Ω' := fun i => if hi : i ∈ f then {b i hi} else ∅
    have hc : ∀ i (hi : i ∈ f), c i = {b i hi} := fun i hi => dite_eq_left hi
    refine h (f.biUnion c) (mem_compDisj_of hf (fun i hi => ?_) fun i hi j hj hij => ?_) ?_
    · rw [hc i hi]
      exact mem_image.2 ⟨b i hi, mem_filter.2 ⟨mem_univ _, hbπ i hi⟩, rfl⟩
    · rw [hc i hi, hc j hj, disjoint_singleton]
      intro hb
      exact hij ((hbπ i hi).symm.trans ((congrArg π hb).trans (hbπ j hj)))
    · refine biUnion_subset.2 fun i hi => ?_
      rw [hc i hi, singleton_subset_iff]
      exact hbX i hi
  · intro h g hg hgX
    obtain ⟨f, hf, hg⟩ := mem_biUnion.1 hg
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hg
    refine h f hf fun i hi => ?_
    obtain ⟨b, hb, hbc⟩ := mem_image.1 (mem_pi.1 (mem_filter.1 hc).1 i hi)
    refine mem_image.2 ⟨b, hgX (mem_biUnion.2 ⟨⟨i, hi⟩, mem_attach _ _, ?_⟩), ?_⟩
    · rw [← hbc]
      exact mem_singleton_self b
    · exact (mem_filter.1 hb).2

/-- **The enumerator of a pullback.** If every fibre of `π` has at most `k` points, the
enumerator of `F.pull π` at the rate `p ≥ 0` is at most the enumerator of `F` at the rate
`k p`. -/
theorem enumerator_pull_le (F : BadFamily Ω) (π : Ω' → Ω) {k : ℕ}
    (hk : ∀ l, #(univ.filter fun b => π b = l) ≤ k) {p : ℝ} (hp : 0 ≤ p) :
    (F.pull π).enumerator (fun _ => p) ≤ F.enumerator fun _ => k * p := by
  refine (enumerator_compDisj_le _ _ fun _ => hp).trans
    (F.enumerator_mono (fun _ => enumerator_nonneg _ fun _ => hp) fun l => ?_)
  unfold enumerator
  rw [sum_image fun _ _ _ _ h => singleton_injective h]
  simp only [prod_singleton, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk l) hp

end BadFamily
