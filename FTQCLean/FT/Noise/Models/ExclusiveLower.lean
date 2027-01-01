/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.Exclusive
import Mathlib.Tactic.Linarith

/-!
# Lower bounds on the weights of exclusive noise

Exclusive noise (`FT/Noise/Models/Exclusive.lean`) switches on at most one mechanism per site. A
fault path `Φ` with at most one mechanism per site arises from exactly one choice: its own mechanism
at each of its sites and none elsewhere. So its weight is at least the probability of that choice.
For a constant rate `r` per mechanism and total rate at most `p` per site, this is at least
`r^|Φ| (1 - p)^|sites|`.

## Main results

* `le_exclusiveWeight`: the weight of a fault path with at most one mechanism per site is at
  least the probability of its own choice.
* `pow_mul_pow_le_exclusiveWeight`: `r^|Φ| (1 - p)^|sites| ≤ exclusiveWeight σ (fun _ => r) Φ`.
-/

open Finset

variable {Loc Site : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype Site] [DecidableEq Site]
variable {σ : Loc → Site} {q : Loc → ℝ}

open Classical in
/-- The choice of a fault path with at most one mechanism per site: its own mechanism at each of
its sites, none elsewhere. -/
noncomputable def choiceOf (σ : Loc → Site) (Φ : Finset Loc) (s : Site) : Option Loc :=
  if h : ∃ l ∈ Φ, σ l = s then some (Classical.choose h) else none

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem choiceOf_of_mem {Φ : Finset Loc} (hinj : Set.InjOn σ Φ) {l : Loc} (hl : l ∈ Φ) :
    choiceOf σ Φ (σ l) = some l := by
  have h : ∃ l' ∈ Φ, σ l' = σ l := ⟨l, hl, rfl⟩
  simp only [choiceOf, h, ↓reduceDIte]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  exact congrArg some (hinj h1 hl h2)

omit [Fintype Loc] [DecidableEq Loc] [Fintype Site] in
theorem choiceOf_of_not_mem {Φ : Finset Loc} {s : Site} (hs : ∀ l ∈ Φ, σ l ≠ s) :
    choiceOf σ Φ s = none := by
  have hn : ¬ ∃ l ∈ Φ, σ l = s := fun ⟨l, hl, h⟩ => hs l hl h
  simp only [choiceOf, hn, ↓reduceDIte]

omit [Fintype Site] in
theorem choicePath_choiceOf {Φ : Finset Loc} (hinj : Set.InjOn σ Φ) :
    choicePath σ (choiceOf σ Φ) = Φ := by
  ext l
  rw [mem_choicePath]
  refine ⟨fun h => ?_, choiceOf_of_mem hinj⟩
  have hex : ∃ l' ∈ Φ, σ l' = σ l := by
    by_contra hn
    simp only [choiceOf, hn, ↓reduceDIte] at h
    exact Option.some_ne_none l h.symm
  simp only [choiceOf, hex, ↓reduceDIte] at h
  have := (Classical.choose_spec hex).1
  rwa [Option.some_injective _ h] at this

/-- **The weight of a fault path with at most one mechanism per site** is at least the
probability of its own choice. -/
theorem le_exclusiveWeight (hq0 : ∀ l, 0 ≤ q l) (hq1 : ∀ s, ∑ l with σ l = s, q l ≤ 1)
    {Φ : Finset Loc} (hinj : Set.InjOn σ Φ) :
    ∏ s, siteProb σ q s (choiceOf σ Φ s) ≤ exclusiveWeight σ q Φ := by
  unfold exclusiveWeight
  have hterm := Finset.single_le_sum (f := fun c : Site → Option Loc =>
      if choicePath σ c = Φ then ∏ s, siteProb σ q s (c s) else 0)
    (fun c _ => by
      split_ifs
      · exact prod_nonneg fun s _ => siteProb_nonneg hq0 hq1 s _
      · exact le_rfl)
    (mem_univ (choiceOf σ Φ))
  simp only [choicePath_choiceOf hinj, ↓reduceIte] at hterm
  exact hterm

/-- **Lower bound on the weight of exclusive noise**: with rate `r` per mechanism and total rate
at most `p ≤ 1` per site, a fault path `Φ` with at most one mechanism per site has weight at least
`r^|Φ| (1 - p)^|sites|`. -/
theorem pow_mul_pow_le_exclusiveWeight {r p : ℝ} (hr : 0 ≤ r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : ∀ s, ∑ l with σ l = s, r ≤ p) {Φ : Finset Loc} (hinj : Set.InjOn σ Φ) :
    r ^ Φ.card * (1 - p) ^ Fintype.card Site ≤ exclusiveWeight σ (fun _ => r) Φ := by
  refine le_trans ?_ (le_exclusiveWeight (fun _ => hr) (fun s => (hq s).trans hp1) hinj)
  have hg : ∀ s ∈ (univ : Finset Site),
      (if s ∈ Φ.image σ then r else 1 - p) ≤ siteProb σ (fun _ => r) s (choiceOf σ Φ s) := by
    intro s _
    split_ifs with hs
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hs
      rw [choiceOf_of_mem hinj hl]
      simp [siteProb]
    · rw [choiceOf_of_not_mem fun l hl h => hs (mem_image.2 ⟨l, hl, h⟩)]
      simp only [siteProb]
      linarith [hq s]
  refine le_trans ?_ (prod_le_prod₀ (fun s _ => by split_ifs <;> linarith) hg)
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter,
    card_image_of_injOn hinj]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr _)
  exact pow_le_pow_of_le_one (by linarith) (by linarith) (card_le_univ _)
