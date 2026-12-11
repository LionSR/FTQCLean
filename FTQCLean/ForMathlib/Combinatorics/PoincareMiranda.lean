/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Brouwer2D

/-!
# Brouwer for the square, Poincaré–Miranda, and 2 × 2 Nash equilibria

Consequences of `Brouwer2D.brouwer`:

* `PoincareMiranda.brouwer_square`: a continuous self-map of the unit square `[0, 1]²` has a
  fixed point (shrink the square into the triangle and clamp).
* `PoincareMiranda.poincare_miranda` (Poincaré 1883, Miranda 1940): if `f = (f₁, f₂)` is
  continuous on `[0, 1]²` with `f₁ ≤ 0` on the left edge, `f₁ ≥ 0` on the right edge, `f₂ ≤ 0`
  on the bottom edge and `f₂ ≥ 0` on the top edge, then `f` has a zero: the two-dimensional
  intermediate value theorem. Apply Brouwer to `p ↦ clamp (p - f p)`.
* `PoincareMiranda.exists_nash`: every two-player game with two strategies per player has a
  mixed Nash equilibrium (Nash 1950), via the map `(p, q) ↦ clamp (p + D₁ q, q + D₂ p)` where
  `Dᵢ` is the payoff advantage of a player's second strategy over the first.
-/

open Set Brouwer2D

namespace PoincareMiranda

/-- The unit square. -/
def S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

/-- Clamp to `[0, 1]`. -/
noncomputable def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clamp_mem (t : ℝ) : 0 ≤ clamp t ∧ clamp t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

/-- `clamp t = x` with `x` the clamped value: the three cases. -/
theorem clamp_cases {t x : ℝ} (h : clamp t = x) :
    (x = 0 ∧ t ≤ 0) ∨ (x = t) ∨ (x = 1 ∧ 1 ≤ t) := by
  unfold clamp at h
  rcases le_total t 0 with h0 | h0
  · left; rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0] at h; exact ⟨h.symm, h0⟩
  · rcases le_total t 1 with h1 | h1
    · right; left; rw [min_eq_right h1, max_eq_right h0] at h; exact h.symm
    · right; right; rw [min_eq_left h1, max_eq_right zero_le_one] at h; exact ⟨h.symm, h1⟩

/-- **Brouwer's fixed point theorem for the square.** -/
theorem brouwer_square {f : ℝ × ℝ → ℝ × ℝ} (hf : ContinuousOn f S) (hmap : MapsTo f S S) :
    ∃ p ∈ S, f p = p := by
  -- shrink into `[0, 1/2]² ⊆ T`
  set r : ℝ × ℝ → ℝ × ℝ := fun p => (2 * min p.1 (1 / 2), 2 * min p.2 (1 / 2))
  have hr : MapsTo r T S := fun p ⟨h1, h2, _⟩ => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [r]
    · have := le_min h1 (by norm_num : (0 : ℝ) ≤ 1 / 2); linarith
    · have := min_le_right p.1 (1 / 2); linarith
    · have := le_min h2 (by norm_num : (0 : ℝ) ≤ 1 / 2); linarith
    · have := min_le_right p.2 (1 / 2); linarith
  set g : ℝ × ℝ → ℝ × ℝ := fun p => ((f (r p)).1 / 2, (f (r p)).2 / 2)
  have hgc : ContinuousOn g T := by
    have hrc : Continuous r := by simp only [r]; fun_prop
    have hfr : ContinuousOn (fun p => f (r p)) T := hf.comp hrc.continuousOn hr
    exact ((continuous_fst.comp_continuousOn hfr).div_const 2).prodMk
      ((continuous_snd.comp_continuousOn hfr).div_const 2)
  have hgm : MapsTo g T T := fun p hp => by
    obtain ⟨a1, a2, a3, a4⟩ := hmap (hr hp)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [g] <;> linarith
  obtain ⟨p, hp, hfix⟩ := brouwer hgc hgm
  have h1 : p.1 = (f (r p)).1 / 2 := (congrArg Prod.fst hfix).symm
  have h2 : p.2 = (f (r p)).2 / 2 := (congrArg Prod.snd hfix).symm
  obtain ⟨a1, a2, a3, a4⟩ := hmap (hr hp)
  have hrp : r p = (2 * p.1, 2 * p.2) := by
    simp only [r]
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
  rw [hrp] at h1 h2 a1 a2 a3 a4
  refine ⟨(2 * p.1, 2 * p.2), ⟨by linarith, by linarith, by linarith, by linarith⟩,
    Prod.ext ?_ ?_⟩
  · change (f (2 * p.1, 2 * p.2)).1 = 2 * p.1; linarith
  · change (f (2 * p.1, 2 * p.2)).2 = 2 * p.2; linarith

/-- **Poincaré–Miranda theorem** in two dimensions. -/
theorem poincare_miranda {f : ℝ × ℝ → ℝ × ℝ} (hf : ContinuousOn f S)
    (hL : ∀ p ∈ S, p.1 = 0 → (f p).1 ≤ 0) (hR : ∀ p ∈ S, p.1 = 1 → 0 ≤ (f p).1)
    (hB : ∀ p ∈ S, p.2 = 0 → (f p).2 ≤ 0) (hT : ∀ p ∈ S, p.2 = 1 → 0 ≤ (f p).2) :
    ∃ p ∈ S, f p = 0 := by
  set g : ℝ × ℝ → ℝ × ℝ := fun p => (clamp (p.1 - (f p).1), clamp (p.2 - (f p).2))
  have hgc : ContinuousOn g S :=
    (continuous_clamp.comp_continuousOn (continuousOn_fst.sub
      (continuous_fst.comp_continuousOn hf))).prodMk
    (continuous_clamp.comp_continuousOn (continuousOn_snd.sub
      (continuous_snd.comp_continuousOn hf)))
  have hgm : MapsTo g S S := fun p _ =>
    ⟨(clamp_mem _).1, (clamp_mem _).2, (clamp_mem _).1, (clamp_mem _).2⟩
  obtain ⟨p, hp, hfix⟩ := brouwer_square hgc hgm
  refine ⟨p, hp, Prod.ext ?_ ?_⟩
  · rcases clamp_cases (congrArg Prod.fst hfix) with ⟨h, ht⟩ | h | ⟨h, ht⟩
    · have := hL p hp h; simp only [Prod.fst_zero]; linarith
    · simp only [Prod.fst_zero]; linarith
    · have := hR p hp h; simp only [Prod.fst_zero]; linarith
  · rcases clamp_cases (congrArg Prod.snd hfix) with ⟨h, ht⟩ | h | ⟨h, ht⟩
    · have := hB p hp h; simp only [Prod.snd_zero]; linarith
    · simp only [Prod.snd_zero]; linarith
    · have := hT p hp h; simp only [Prod.snd_zero]; linarith

/-- Expected payoff when the row player plays their second strategy with probability `p` and
the column player plays their second strategy with probability `q`. -/
def pay (A : Fin 2 → Fin 2 → ℝ) (p q : ℝ) : ℝ :=
  (1 - p) * (1 - q) * A 0 0 + (1 - p) * q * A 0 1 + p * (1 - q) * A 1 0 + p * q * A 1 1

/-- A mixed Nash equilibrium of the bimatrix game `(A, B)`. -/
def IsNash (A B : Fin 2 → Fin 2 → ℝ) (p q : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ (∀ p', 0 ≤ p' → p' ≤ 1 → pay A p' q ≤ pay A p q) ∧
    ∀ q', 0 ≤ q' → q' ≤ 1 → pay B p q' ≤ pay B p q

/-- **Nash's theorem** for `2 × 2` games. -/
theorem exists_nash (A B : Fin 2 → Fin 2 → ℝ) : ∃ p q, IsNash A B p q := by
  set D₁ : ℝ → ℝ := fun q => (1 - q) * (A 1 0 - A 0 0) + q * (A 1 1 - A 0 1)
  set D₂ : ℝ → ℝ := fun p => (1 - p) * (B 0 1 - B 0 0) + p * (B 1 1 - B 1 0)
  have e₁ : ∀ p p' q, pay A p' q - pay A p q = (p' - p) * D₁ q := fun p p' q => by
    simp only [pay, D₁]; ring
  have e₂ : ∀ p q q', pay B p q' - pay B p q = (q' - q) * D₂ p := fun p q q' => by
    simp only [pay, D₂]; ring
  set g : ℝ × ℝ → ℝ × ℝ := fun x => (clamp (x.1 + D₁ x.2), clamp (x.2 + D₂ x.1))
  have hgc : ContinuousOn g S := by
    refine Continuous.continuousOn ?_
    simp only [g, D₁, D₂]
    exact (continuous_clamp.comp (by fun_prop)).prodMk (continuous_clamp.comp (by fun_prop))
  have hgm : MapsTo g S S := fun p _ =>
    ⟨(clamp_mem _).1, (clamp_mem _).2, (clamp_mem _).1, (clamp_mem _).2⟩
  obtain ⟨x, ⟨h1, h2, h3, h4⟩, hfix⟩ := brouwer_square hgc hgm
  refine ⟨x.1, x.2, h1, h2, h3, h4, fun p' hp0 hp1 => ?_, fun q' hq0 hq1 => ?_⟩
  · have := e₁ x.1 p' x.2
    rcases clamp_cases (congrArg Prod.fst hfix) with ⟨h, ht⟩ | h | ⟨h, ht⟩
    · rw [h] at ht this ⊢
      nlinarith [mul_nonneg hp0 (by linarith : 0 ≤ -D₁ x.2)]
    · have hD : D₁ x.2 = 0 := by linarith
      rw [hD, mul_zero] at this; linarith
    · rw [h] at ht this ⊢
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - p') (by linarith : 0 ≤ D₁ x.2)]
  · have := e₂ x.1 x.2 q'
    rcases clamp_cases (congrArg Prod.snd hfix) with ⟨h, ht⟩ | h | ⟨h, ht⟩
    · rw [h] at ht this ⊢
      nlinarith [mul_nonneg hq0 (by linarith : 0 ≤ -D₂ x.1)]
    · have hD : D₂ x.1 = 0 := by linarith
      rw [hD, mul_zero] at this; linarith
    · rw [h] at ht this ⊢
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - q') (by linarith : 0 ≤ D₂ x.1)]

end PoincareMiranda
