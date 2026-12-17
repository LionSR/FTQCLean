/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Function.Iterate

/-!
# Stable matchings

Men `M` and women `W` rank each other: `pm m w` is the rank of `w` for `m` and `pw w m` the rank
of `m` for `w`, smaller being better, without ties. A *matching* is a set of pairs `(m, w)` with
every person in at most one pair. A pair `(m, w)` outside the matching *blocks* it if each of them
prefers the other to their partner, an unmatched person preferring anyone.

**Theorem** (`StableMatching.exists_stable`; Gale and Shapley 1962). A stable matching exists:
one with no blocking pair. If there are at most as many men as women, every man is matched
(`StableMatching.exists_stable_perfect`).

**Proof** (deferred acceptance). Track the set `R` of rejected pairs. Each man proposes to his
favourite woman who has not rejected him (`StableMatching.IsProp`); each woman rejects every
proposer but her favourite (`StableMatching.step`). Rejections only accumulate, so the process
reaches a fixed point, where each woman has at most one proposer. Throughout, a woman who rejected
`m` holds a proposal from a man she prefers to `m` (`StableMatching.Inv`): her favourite proposer
is never rejected and keeps proposing to her. At the fixed point, a man who prefers `w` to his
partner was rejected by `w`, who holds a better man: there is no blocking pair.

## References

* D. Gale and L. S. Shapley, *College admissions and the stability of marriage*, Amer. Math.
  Monthly 69 (1962).
-/

open Finset Function

namespace StableMatching

variable {M W : Type*} (pm : M → W → ℕ) (pw : W → M → ℕ)

/-- `m` proposes to `w`: his favourite woman who has not rejected him. -/
def IsProp (R : Finset (M × W)) (m : M) (w : W) : Prop :=
  (m, w) ∉ R ∧ ∀ w', (m, w') ∉ R → pm m w ≤ pm m w'

open Classical in
/-- One round: every proposer but each woman's favourite is rejected. -/
noncomputable def step [Fintype M] [Fintype W] (R : Finset (M × W)) : Finset (M × W) :=
  R ∪ univ.filter fun p : M × W =>
    IsProp pm R p.1 p.2 ∧ ∃ m', IsProp pm R m' p.2 ∧ pw p.2 m' < pw p.2 p.1

/-- The invariant: a woman who rejected `m` holds a proposal from a man she prefers. -/
def Inv (R : Finset (M × W)) : Prop :=
  ∀ m w, (m, w) ∈ R → ∃ m', IsProp pm R m' w ∧ pw w m' < pw w m

variable {pm pw}

theorem subset_step [Fintype M] [Fintype W] (R : Finset (M × W)) : R ⊆ step pm pw R :=
  fun x hx => by unfold step; simp only [mem_union, hx, true_or]

theorem mem_step [Fintype M] [Fintype W] {R : Finset (M × W)} {m : M} {w : W} :
    (m, w) ∈ step pm pw R ↔
      (m, w) ∈ R ∨ (IsProp pm R m w ∧ ∃ m', IsProp pm R m' w ∧ pw w m' < pw w m) := by
  classical
  simp [step]

/-- A woman's favourite proposer is not rejected and keeps proposing to her. -/
theorem isProp_step [Fintype M] [Fintype W] {R : Finset (M × W)} {mb : M} {w : W}
    (hb : IsProp pm R mb w)
    (hbest : ∀ m', IsProp pm R m' w → pw w mb ≤ pw w m') : IsProp pm (step pm pw R) mb w := by
  refine ⟨fun h => ?_, fun w' hw' => hb.2 w' fun h => hw' (subset_step R h)⟩
  rcases mem_step.1 h with h | ⟨-, m', hm', hlt⟩
  · exact hb.1 h
  · exact absurd (hbest m' hm') (not_le.2 hlt)

/-- The invariant is preserved. -/
theorem inv_step [Fintype M] [Fintype W] {R : Finset (M × W)} (hR : Inv pm pw R) :
    Inv pm pw (step pm pw R) := by
  intro m w hmw
  -- some proposer to `w` beats `m`
  obtain ⟨m₁, hm₁, hlt₁⟩ : ∃ m', IsProp pm R m' w ∧ pw w m' < pw w m := by
    rcases mem_step.1 hmw with h | ⟨-, h⟩
    · exact hR m w h
    · exact h
  classical
  obtain ⟨mb, hmb, hbest⟩ := exists_min_image (univ.filter fun m' => IsProp pm R m' w) (pw w)
    ⟨m₁, mem_filter.2 ⟨mem_univ _, hm₁⟩⟩
  have hmb' := (mem_filter.1 hmb).2
  refine ⟨mb, isProp_step hmb' fun m' hm' => hbest m' (mem_filter.2 ⟨mem_univ _, hm'⟩), ?_⟩
  exact (hbest m₁ (mem_filter.2 ⟨mem_univ _, hm₁⟩)).trans_lt hlt₁

theorem inv_empty : Inv pm pw (∅ : Finset (M × W)) := by simp [Inv]

/-- The process reaches a fixed point. -/
theorem exists_fixed [Fintype M] [Fintype W] :
    ∃ k, step pm pw ((step pm pw)^[k] ∅) = (step pm pw)^[k] ∅ := by
  by_contra hno
  push Not at hno
  have hgrow : ∀ k, k ≤ #((step pm pw)^[k] (∅ : Finset (M × W))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply']
      have := card_lt_card ((subset_step _).ssubset_of_ne (hno k).symm)
      omega
  have := hgrow (Fintype.card (M × W) + 1)
  have := card_le_univ ((step pm pw)^[Fintype.card (M × W) + 1] (∅ : Finset (M × W)))
  omega

/-- At a fixed point each woman has at most one proposer. -/
theorem eq_of_isProp [Fintype M] [Fintype W] {R : Finset (M × W)} (hfix : step pm pw R = R)
    (hpw : ∀ w, Injective (pw w))
    {m₁ m₂ : M} {w : W} (h₁ : IsProp pm R m₁ w) (h₂ : IsProp pm R m₂ w) : m₁ = m₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hpw w h)) with hlt | hlt
  · exact h₂.1 (hfix ▸ mem_step.2 (Or.inr ⟨h₂, m₁, h₁, hlt⟩))
  · exact h₁.1 (hfix ▸ mem_step.2 (Or.inr ⟨h₁, m₂, h₂, hlt⟩))

/-- Each man proposes to at most one woman. -/
theorem eq_of_isProp' (hpm : ∀ m, Injective (pm m)) {R : Finset (M × W)} {m : M} {w₁ w₂ : W}
    (h₁ : IsProp pm R m w₁) (h₂ : IsProp pm R m w₂) : w₁ = w₂ :=
  hpm m (le_antisymm (h₁.2 w₂ h₂.1) (h₂.2 w₁ h₁.1))

/-- `μ` is a matching: everyone in at most one pair. -/
def IsMatching (μ : M → W → Prop) : Prop :=
  (∀ m w₁ w₂, μ m w₁ → μ m w₂ → w₁ = w₂) ∧ ∀ m₁ m₂ w, μ m₁ w → μ m₂ w → m₁ = m₂

variable (pm pw) in
/-- `(m, w)` blocks `μ`: each prefers the other to any partner. -/
def Blocks (μ : M → W → Prop) (m : M) (w : W) : Prop :=
  ¬ μ m w ∧ (∀ w', μ m w' → pm m w < pm m w') ∧ ∀ m', μ m' w → pw w m < pw w m'

/-- The matching of the fixed point is stable, and a woman who rejected `m` is matched to a man
she prefers. -/
theorem stable_of_fixed [Fintype M] [Fintype W] (hpm : ∀ m, Injective (pm m))
    (hpw : ∀ w, Injective (pw w))
    {R : Finset (M × W)} (hfix : step pm pw R = R) (hR : Inv pm pw R) :
    IsMatching (IsProp pm R) ∧ ∀ m w, ¬ Blocks pm pw (IsProp pm R) m w := by
  refine ⟨⟨fun m w₁ w₂ => eq_of_isProp' hpm, fun m₁ m₂ w => eq_of_isProp hfix hpw⟩, ?_⟩
  rintro m w ⟨hnot, hm, hw⟩
  by_cases hR' : (m, w) ∈ R
  · obtain ⟨m', hm', hlt⟩ := hR m w hR'
    exact absurd (hw m' hm') (not_lt.2 hlt.le)
  · classical
    obtain ⟨w₀, hw₀, hmin⟩ := exists_min_image (univ.filter fun w' => (m, w') ∉ R) (pm m)
      ⟨w, mem_filter.2 ⟨mem_univ _, hR'⟩⟩
    have hprop : IsProp pm R m w₀ :=
      ⟨(mem_filter.1 hw₀).2, fun w' hw' => hmin w' (mem_filter.2 ⟨mem_univ _, hw'⟩)⟩
    have h1 := hm w₀ hprop
    have h2 := hprop.2 w hR'
    omega

/-- **Gale–Shapley.** A stable matching exists. -/
theorem exists_stable [Finite M] [Finite W] (hpm : ∀ m, Injective (pm m))
    (hpw : ∀ w, Injective (pw w)) :
    ∃ μ : M → W → Prop, IsMatching μ ∧ ∀ m w, ¬ Blocks pm pw μ m w := by
  have := Fintype.ofFinite M
  have := Fintype.ofFinite W
  obtain ⟨k, hk⟩ := exists_fixed (pm := pm) (pw := pw)
  have hinv : ∀ j, Inv pm pw ((step pm pw)^[j] (∅ : Finset (M × W))) := by
    intro j
    induction j with
    | zero => exact inv_empty
    | succ j ih => rw [iterate_succ_apply']; exact inv_step ih
  exact ⟨_, stable_of_fixed hpm hpw hk (hinv k)⟩

/-- **Gale–Shapley.** If there are at most as many men as women, some stable matching matches
every man. -/
theorem exists_stable_perfect [Fintype M] [Fintype W] (hpm : ∀ m, Injective (pm m))
    (hpw : ∀ w, Injective (pw w))
    (hcard : Fintype.card M ≤ Fintype.card W) :
    ∃ μ : M → W → Prop, IsMatching μ ∧ (∀ m w, ¬ Blocks pm pw μ m w) ∧ ∀ m, ∃ w, μ m w := by
  obtain ⟨k, hk⟩ := exists_fixed (pm := pm) (pw := pw)
  set R := (step pm pw)^[k] (∅ : Finset (M × W))
  have hinv : ∀ j, Inv pm pw ((step pm pw)^[j] (∅ : Finset (M × W))) := by
    intro j
    induction j with
    | zero => exact inv_empty
    | succ j ih => rw [iterate_succ_apply']; exact inv_step ih
  obtain ⟨hmat, hstab⟩ := stable_of_fixed hpm hpw hk (hinv k)
  refine ⟨_, hmat, hstab, fun m => ?_⟩
  by_contra hno
  push Not at hno
  -- `m` was rejected by every woman, so every woman holds another man
  have hall : ∀ w, (m, w) ∈ R := fun w => by
    by_contra hw
    classical
    obtain ⟨w₀, hw₀, hmin⟩ := exists_min_image (univ.filter fun w' => (m, w') ∉ R) (pm m)
      ⟨w, mem_filter.2 ⟨mem_univ _, hw⟩⟩
    exact hno w₀ ⟨(mem_filter.1 hw₀).2, fun w' hw' => hmin w' (mem_filter.2 ⟨mem_univ _, hw'⟩)⟩
  choose f hf _ using fun w => hinv k m w (hall w)
  have hfinj : Injective f := fun w₁ w₂ h => hmat.1 (f w₁) w₁ w₂ (hf w₁) (h ▸ hf w₂)
  have hfm : ∀ w, f w ≠ m := fun w h => hno w (h ▸ hf w)
  classical
  have := Fintype.card_le_of_injective (fun w => (⟨f w, hfm w⟩ : {m' // m' ≠ m})) fun w₁ w₂ h =>
    hfinj (congrArg Subtype.val h)
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at this
  have : 0 < Fintype.card M := Fintype.card_pos_iff.2 ⟨m⟩
  omega

end StableMatching
