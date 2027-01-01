/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Noise.NoisyCircuit
import Mathlib.Data.Fintype.BigOperators

/-!
# Charging the faults of some locations to others

A location that acts on a qubit right before another one can be charged to it: a fault of either
is a fault of the second. If every location `l'` of a circuit `N₁` is charged to the location
`f l'` of a circuit `N₀`, an adversarial local stochastic noise on `N₁` (Gottesman,
Definition 14.1) becomes one on `N₀`, and the rate of a location is the sum of the rates of the
locations charged to it.

## Main definitions

* `AdvNoise.charge`: the noise on `N₀`.

## Main statements

* `AdvNoise.charge_rate_elim_le`: with one additional location charged to some of the locations,
  rates at most `p` become rates at most `2 p`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 14.1 (p. 246).
-/

open Finset

namespace AdvNoise

variable {Loc₁ Loc₀ Out Out' I : Type*} [Fintype Out] [Fintype Out'] [Fintype I] [Fintype Loc₁]
  [DecidableEq Loc₁] [DecidableEq Loc₀] {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out'}

/-- **The faults of `N₁` charged to locations of `N₀`** along `f`: the fault path `Φ` gives the
fault path `g Φ` of locations to which a location of `Φ` is charged, and `conv` turns the
realizations into realizations of `N₀`. The rate of a location is the sum of the rates of the
locations charged to it. -/
noncomputable def charge (f : Loc₁ → Loc₀) (g : Finset Loc₁ → Finset Loc₀)
    (hg : ∀ Φ, ∀ l ∈ g Φ, ∃ l' ∈ Φ, f l' = l) (conv : ∀ ⦃Φ⦄, N₁.Real Φ → N₀.Real (g Φ))
    (ν : AdvNoise N₁ I) : AdvNoise N₀ I where
  w := ν.w
  w_nonneg := ν.w_nonneg
  w_sum := ν.w_sum
  path i := g (ν.path i)
  real i := conv (ν.real i)
  rate l := ∑ l' with f l' = l, ν.rate l'
  sum_superset_le T := by
    rw [← ν.sum_pathWeight fun Φ => T ⊆ g Φ]
    refine (ν.isLocalStochastic_pathWeight.sum_le_prod_of_disjoint_witness T
      (fun l => (univ.filter fun l' => f l' = l).image singleton) (fun Φ => T ⊆ g Φ)
      fun Φ hΦ => ?_).trans_eq (prod_congr rfl fun l _ => ?_)
    · have h : ∀ l, ∃ s : Finset Loc₁, l ∈ g Φ → ∃ l' ∈ Φ, f l' = l ∧ s = {l'} := fun l => by
        by_cases hl : l ∈ g Φ
        · obtain ⟨l', h1, h2⟩ := hg Φ l hl
          exact ⟨{l'}, fun _ => ⟨l', h1, h2, rfl⟩⟩
        · exact ⟨∅, fun h => absurd h hl⟩
      choose s hs using h
      refine ⟨s, fun l hl => ?_, fun l hl l' hl' hne => ?_⟩
      · obtain ⟨k, h1, h2, h3⟩ := hs l (hΦ hl)
        rw [h3]
        exact ⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ k, h2⟩), singleton_subset_iff.mpr h1⟩
      · obtain ⟨k, -, h2, h3⟩ := hs l (hΦ hl)
        obtain ⟨k', -, h2', h3'⟩ := hs l' (hΦ hl')
        rw [h3, h3', disjoint_singleton]
        exact fun e => hne (h2.symm.trans ((congrArg f e).trans h2'))
    · rw [sum_image fun a _ b _ => singleton_injective.eq_iff.mp]
      simp only [prod_singleton]

end AdvNoise

/-- **One additional location charged to some of the locations doubles the rates**: the locations
`L` are charged to themselves and the additional location `r` to `s r`, no two to the same. -/
theorem AdvNoise.charge_rate_elim_le {L R Out Out' I : Type*} [Fintype Out] [Fintype Out']
    [Fintype I] [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {N₁ : NoisyCircuit (L ⊕ R) Out} {N₀ : NoisyCircuit L Out'} {s : R → L}
    (hs : Function.Injective s) {g : Finset (L ⊕ R) → Finset L}
    {hg : ∀ Φ, ∀ l ∈ g Φ, ∃ l' ∈ Φ, Sum.elim id s l' = l}
    {conv : ∀ ⦃Φ⦄, N₁.Real Φ → N₀.Real (g Φ)} (ν : AdvNoise N₁ I) {p : ℝ} (hp : 0 ≤ p)
    (hν : ∀ l, ν.rate l ≤ p) (l : L) : (ν.charge (Sum.elim id s) g hg conv).rate l ≤ 2 * p := by
  change ∑ l' with Sum.elim id s l' = l, ν.rate l' ≤ _
  rw [sum_filter, Fintype.sum_sum_type]
  change (∑ l', if l' = l then ν.rate (.inl l') else 0) +
    (∑ r, if s r = l then ν.rate (.inr r) else 0) ≤ 2 * p
  rw [sum_ite_eq', ite_eq_left (mem_univ l), two_mul]
  refine add_le_add (hν _) ?_
  by_cases h : ∃ r, s r = l
  · obtain ⟨r, rfl⟩ := h
    rw [sum_eq_single r (fun r' _ hr => ite_eq_right fun e => hr (hs e))
      fun h => absurd (mem_univ r) h, ite_eq_left rfl]
    exact hν _
  · rw [sum_eq_zero fun r _ => ite_eq_right fun e => h ⟨r, e⟩]
    exact hp

/-- The locations of a fault path `Φ` of `L ⊕ R` with the additional locations `R` charged to the
locations `s r`. -/
def chargePath {L R : Type*} [DecidableEq L] (s : R → L) (Φ : Finset (L ⊕ R)) : Finset L :=
  Φ.toLeft ∪ Φ.toRight.image s

/-- Without faults nothing is charged. -/
theorem chargePath_empty {L R : Type*} [DecidableEq L] (s : R → L) :
    chargePath s (∅ : Finset (L ⊕ R)) = ∅ := by
  ext l
  simp [chargePath]

/-- Every location of `chargePath s Φ` is charged with a fault of `Φ`. -/
theorem exists_of_mem_chargePath {L R : Type*} [DecidableEq L] (s : R → L) (Φ : Finset (L ⊕ R)) :
    ∀ l ∈ chargePath s Φ, ∃ l' ∈ Φ, Sum.elim id s l' = l := by
  intro l hl
  rcases mem_union.mp hl with h | h
  · exact ⟨.inl l, mem_toLeft.mp h, rfl⟩
  · obtain ⟨r, hr, rfl⟩ := mem_image.mp h
    exact ⟨.inr r, mem_toRight.mp hr, rfl⟩
