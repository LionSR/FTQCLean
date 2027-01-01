/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Reduction.LevelReduction
import FTQCLean.ForMathlib.Probability.UnionBound

/-!
# Level reduction with bad locations that depend on the realization

In a level reduction (`LevelReduction`) the bad locations of the simulated circuit are a function of
the fault path. When the simulated circuit makes choices, a fault of a location of the simulation
can be charged to different simulated locations, according to the choices, which depend on the
faults themselves and not only on their places. Here the bad locations are found for every
realization, and only the malignant sets are fixed. The rate of a location is again the sum over its
malignant sets of the products of the rates (`AdvNoise.exists_reduce_of_witness`).

A frequent family of malignant sets consists of the sets with one location in each of `m` out of `N`
groups (`FaultGroups.pick`), as for the errors that defeat a majority. If the rates of every group
add up to at most `w`, the sum is at most `N.choose m * w ^ m` (`FaultGroups.sum_pick_le`).

## Main definitions

* `FaultGroups.pick`: the sets with one element in each of `m` groups.

## Main statements

* `AdvNoise.exists_reduce_of_witness`: level reduction.
* `FaultGroups.exists_pick`, `FaultGroups.sum_pick_le`: the groups.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 14.3 (Lemma 14.5, Procedure 14.1, Theorem 14.6); P. Aliferis and
J. Preskill, *Fault-tolerant quantum computation against biased noise*, arXiv:0710.1301, Section IV.
-/

open Finset

namespace AdvNoise

variable {Loc₁ Loc₀ Out I : Type*} [Fintype Out] [Fintype I] [Finite Loc₁] [DecidableEq Loc₁]
  [DecidableEq Loc₀] {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out}

/-- **Level reduction with bad locations that depend on the realization**: if every realization of
`N₁` has the outcome distribution of a realization of `N₀` whose faulty locations have pairwise
disjoint malignant witnesses in the fault path, noise on `N₁` is simulated by noise on `N₀` with
the same hidden variable and, at every location, the sum over its malignant sets of the products of
the rates. -/
theorem exists_reduce_of_witness (malignant : Loc₀ → Finset (Finset Loc₁))
    (h : ∀ (Φ : Finset Loc₁) (r : N₁.Real Φ), ∃ (B : Finset Loc₀) (r' : N₀.Real B),
      N₀.out r' = N₁.out r ∧ ∃ g : Loc₀ → Finset Loc₁,
        (∀ L ∈ B, g L ∈ malignant L ∧ g L ⊆ Φ) ∧
          ∀ L ∈ B, ∀ L' ∈ B, L ≠ L' → Disjoint (g L) (g L'))
    (ν : AdvNoise N₁ I) : ∃ ν' : AdvNoise N₀ I, ν'.out = ν.out ∧
      ∀ L, ν'.rate L = ∑ S ∈ malignant L, ∏ l ∈ S, ν.rate l := by
  classical
  cases nonempty_fintype Loc₁
  choose B r' hr' g hg hd using h
  refine ⟨{ w := ν.w
            w_nonneg := ν.w_nonneg
            w_sum := ν.w_sum
            path := fun i => B (ν.path i) (ν.real i)
            real := fun i => r' (ν.path i) (ν.real i)
            rate := fun L => ∑ S ∈ malignant L, ∏ l ∈ S, ν.rate l
            sum_superset_le := fun T => ?_ }, ?_, fun _ => rfl⟩
  · let E : Finset Loc₁ → Prop := fun Φ => ∃ g : Loc₀ → Finset Loc₁,
      (∀ L ∈ T, g L ∈ malignant L ∧ g L ⊆ Φ) ∧
        ∀ L ∈ T, ∀ L' ∈ T, L ≠ L' → Disjoint (g L) (g L')
    refine le_trans ?_ (ν.isLocalStochastic_pathWeight.sum_le_prod_of_disjoint_witness T malignant
      E fun Φ hΦ => hΦ)
    rw [ν.sum_pathWeight E]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => ν.w_nonneg i
    have hi' := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ i, g (ν.path i) (ν.real i), fun L hL => hg _ _ L (hi' hL),
      fun L hL L' hL' => hd _ _ L (hi' hL) L' (hi' hL')⟩
  · funext x
    exact sum_congr rfl fun i _ => by rw [hr']

end AdvNoise

namespace FaultGroups

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- **The sets with one element in each of `m` of the groups `G`.** -/
def pick (G : ι → Finset α) (m : ℕ) : Finset (Finset α) :=
  (powersetCard m (univ : Finset ι)).biUnion fun K =>
    (K.pi G).image fun f => K.attach.image fun k => f k.val k.property

/-- **If `m` groups meet a set, it contains one of the picked sets**. -/
theorem exists_pick {G : ι → Finset α} {m : ℕ} {Φ : Finset α}
    (h : m ≤ #{k | ∃ a ∈ G k, a ∈ Φ}) : ∃ S ∈ pick G m, S ⊆ Φ := by
  obtain ⟨K, hK, hKm⟩ := exists_subset_card_eq h
  have hk : ∀ k ∈ K, ∃ a, a ∈ G k ∧ a ∈ Φ := fun k hk => (mem_filter.mp (hK hk)).2
  choose f hf1 hf2 using hk
  refine ⟨K.attach.image fun k => f k.val k.property, mem_biUnion.mpr ⟨K, mem_powersetCard.mpr
    ⟨subset_univ K, hKm⟩, mem_image.mpr ⟨f, mem_pi.mpr hf1, rfl⟩⟩, fun a ha => ?_⟩
  obtain ⟨k, -, rfl⟩ := mem_image.mp ha
  exact hf2 k.val k.property

/-- The picked sets lie in the groups. -/
theorem exists_mem_of_mem_pick {G : ι → Finset α} {m : ℕ} {S : Finset α} (hS : S ∈ pick G m)
    {a : α} (ha : a ∈ S) : ∃ k, a ∈ G k := by
  obtain ⟨K, -, hS⟩ := mem_biUnion.mp hS
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hS
  obtain ⟨k, -, rfl⟩ := mem_image.mp ha
  exact ⟨k.val, mem_pi.mp hf k.val k.property⟩

/-- **The weight of the picked sets**: at most `N.choose m * w ^ m` when the groups are pairwise
disjoint and the weights of every group add up to at most `w`. -/
theorem sum_pick_le {G : ι → Finset α} (hG : ∀ k k', k ≠ k' → Disjoint (G k) (G k')) (m : ℕ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) {w : ℝ} (hw : ∀ k, ∑ a ∈ G k, p a ≤ w) :
    ∑ S ∈ pick G m, ∏ a ∈ S, p a ≤ (Fintype.card ι).choose m * w ^ m := by
  have hprod : ∀ S : Finset α, 0 ≤ ∏ a ∈ S, p a := fun S => prod_nonneg fun a _ => hp a
  calc ∑ S ∈ pick G m, ∏ a ∈ S, p a
      ≤ ∑ K ∈ powersetCard m (univ : Finset ι), ∑ S ∈ (K.pi G).image fun f =>
          K.attach.image fun k => f k.val k.property, ∏ a ∈ S, p a :=
        sum_biUnion_le_sum_of_nonneg _ _ _ hprod
    _ ≤ ∑ K ∈ powersetCard m (univ : Finset ι), w ^ m := sum_le_sum fun K hK => ?_
    _ = _ := by
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  calc ∑ S ∈ (K.pi G).image fun f => K.attach.image fun k => f k.val k.property, ∏ a ∈ S, p a
      ≤ ∑ f ∈ K.pi G, ∏ a ∈ K.attach.image fun k => f k.val k.property, p a :=
        sum_image_le_of_nonneg fun f _ => hprod _
    _ = ∑ f ∈ K.pi G, ∏ k ∈ K.attach, p (f k.val k.property) := by
        refine sum_congr rfl fun f hf => prod_image fun k _ k' _ h => ?_
        by_contra hne
        refine disjoint_left.mp (hG k.val k'.val fun he => hne (Subtype.ext he))
          (mem_pi.mp hf k.val k.property) ?_
        change f k.val k.property = f k'.val k'.property at h
        rw [h]
        exact mem_pi.mp hf k'.val k'.property
    _ = ∏ k ∈ K, ∑ a ∈ G k, p a := (prod_sum _ _ fun _ a => p a).symm
    _ ≤ ∏ _k ∈ K, w := prod_le_prod₀ (fun k _ => sum_nonneg fun a _ => hp a) fun k _ => hw k
    _ = w ^ m := by rw [prod_const, (mem_powersetCard.mp hK).2]

end FaultGroups
