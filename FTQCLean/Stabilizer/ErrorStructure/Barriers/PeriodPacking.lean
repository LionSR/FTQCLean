/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Barriers.PeriodCovering

/-!
# Disjoint checks exclude error periods

If a check has `e` disjoint nontrivial checks outside its support,
it belongs to the largest seed of the radius-`e` error space.
There is no need for the disjoint checks to be part of a specified
generating set.
-/

open Symp Finset

namespace Symp

variable {ι μ : Type*} [Fintype ι] [Fintype μ] {U : Submodule F2 (Symp ι F2)}
    {G : μ → Symp ι F2} {B : μ → Set ι}

/-- Disjoint nonzero checks admit a syndrome requiring an error
in every region, even allowing arbitrary degeneracy. -/
theorem exists_hard_syndrome (hg : ∀ i, G i ∈ U) (hn : ∀ i, G i ≠ 0)
    (hs : ∀ i, G i ∈ supported (B i)) (hd : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∃ p, ∀ q, p - q ∈ dual U → Fintype.card μ ≤ weight q := by
  classical
  have he (i) : ∃ p ∈ supported (B i), form (G i) p ≠ 0 := by
    by_contra! h
    apply hn i
    apply form_nondegenerate.1
    intro w
    have hh := h _ (restrict_mem_supported (B i) w)
    rwa [← form_restrict_left, restrict_eq_self_iff.2 (hs i)] at hh
  choose p hp hh using he
  refine ⟨∑ i, p i, fun q hq => ?_⟩
  have hit (i) : ∃ x ∈ support q, x ∈ B i := by
    by_contra! h
    have hz : form (G i) q = 0 :=
      form_eq_zero_of_disjoint (Set.disjoint_right.2 h) (hs i)
        (mem_supported_iff.2 (Set.Subset.refl _))
    have hi := hq (G i) (hg i)
    rw [map_sub, hz, sub_zero, map_sum, sum_eq_single_of_mem i (mem_univ i)
      (fun j _ hj => form_eq_zero_of_disjoint (hd (Ne.symm hj)) (hs i) (hp j))] at hi
    exact hh i hi
  choose f hf hf' using hit
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hn
    exact Set.disjoint_left.1 (hd hn) (hf' i) (hij.symm ▸ hf' j)
  simpa [weight] using card_le_card_of_injOn f (s := univ) (t := support q)
    (fun i _ => hf i) hinj.injOn

end Symp

namespace StabCode

variable {ι μ : Type*} [Fintype ι] [Fintype μ] {S : StabCode ι} {x : Symp ι F2}
    {e : ℕ} {A : Set ι} {G : μ → Symp ι F2} {B : μ → Set ι}

/-- **Protection by disjoint checks.** The sign of this check is
recoverable from the radius-`e` error space. -/
theorem mem_hat_errorSeed_of_disjoint (hx : x ∈ S.checksWithin A)
    (he : e ≤ Fintype.card μ) (hg : ∀ i, G i ∈ S.checksWithin Aᶜ)
    (hn : ∀ i, G i ≠ 0) (hs : ∀ i, G i ∈ supported (B i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) :
    x ∈ (S.errorSeed {P | P.weight ≤ e}).hat := by
  by_contra h
  obtain ⟨p, hp⟩ := exists_hard_syndrome hg hn hs hd
  obtain ⟨q, _, hw, hq⟩ := cover_compl_of_lost_check hx h p
  exact hw.not_ge (he.trans (hp q hq))

end StabCode
