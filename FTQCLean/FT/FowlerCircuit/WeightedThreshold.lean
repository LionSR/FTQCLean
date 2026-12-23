/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.EdgeNoise
import FTQCLean.FT.FowlerCircuit.WalkWeight

/-!
# The threshold of matching with different rates of the lines

This file combines the previous steps into a threshold theorem for an arbitrary matching graph whose
lines have different error rates. Every single error of a circuit triggers the detection events at
the ends of one line. If the line `e` has error rate at most `r e`, and a matching decoder gives it
the weight `- log (y e)`, then the counting argument of Fowler (`1206.0800`, p. 3) needs the numbers
`b e = r e / y e + y e`, and it succeeds as soon as the sum of `b e / (1 + b e)` over the lines at a
vertex is less than one. The source uses the largest rate for all lines; for equal rates `r` and
equal weights the best choice `y = √r` gives `b = 2 √r` and, with twelve lines at every vertex, the
condition `22 √r < 1` of the source.

## Main definitions

* `Fowler.walkRate kinds`: the sum `2 ∑ b / (1 + b)` over the kinds of lines, the growth rate of the
  weight of the paths if every vertex has at most two lines of every kind.

## Main results

* `Fowler.prob_decodingFailure_le`: **the threshold theorem** for a matching graph with different
  rates of the lines.
* `Fowler.sum_stepsFrom_le_walkRate`: the condition at a vertex, if the lines have finitely many
  kinds and a line is determined by its kind and its first end, and by its kind and its second end.
-/

open Finset

namespace Fowler

/-- The growth rate of the total weight of the paths if every vertex has at most two lines of every
kind, and the lines of the kind `k` have weight `b k`. -/
noncomputable def walkRate {K : Type*} [Fintype K] (b : K → ℝ) : ℝ := ∑ k, 2 * (b k / (1 + b k))

theorem walkRate_nonneg {K : Type*} [Fintype K] {b : K → ℝ} (hb : ∀ k, 0 ≤ b k) :
    0 ≤ walkRate b :=
  sum_nonneg fun k _ => mul_nonneg zero_le_two (div_nonneg (hb k) (by linarith [hb k]))

/-- The growth rate increases with the weights. -/
theorem walkRate_mono {K : Type*} [Fintype K] {b b' : K → ℝ} (hb : ∀ k, 0 ≤ b k)
    (h : ∀ k, b k ≤ b' k) : walkRate b ≤ walkRate b' := by
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [div_le_div_iff₀ (by linarith [hb k]) (by linarith [hb k, h k])]
  nlinarith [h k]

variable {W Line D Fault : Type*} [Fintype W] [DecidableEq W] [Fintype Line] [DecidableEq Line]

omit [DecidableEq Line] in
/-- The condition at a vertex, if there are at most two lines of every kind. -/
theorem sum_stepsFrom_le_walkRate {K : Type*} [Fintype K] {ends : Line → W × W} (kind : Line → K)
    (h1 : ∀ e e', kind e = kind e' → (ends e).1 = (ends e').1 → e = e')
    (h2 : ∀ e e', kind e = kind e' → (ends e).2 = (ends e').2 → e = e') {b : K → ℝ}
    (hb : ∀ k, 0 ≤ b k) (u : W) :
    ∑ p ∈ stepsFrom ends u, b (kind p.1) / (1 + b (kind p.1)) ≤ walkRate b := by
  classical
  have hφ : ∀ k, 0 ≤ b k / (1 + b k) := fun k => div_nonneg (hb k) (by linarith [hb k])
  have key : ∀ s : Finset Line, Set.InjOn kind (s : Set Line) →
      ∑ e ∈ s, b (kind e) / (1 + b (kind e)) ≤ ∑ k, b k / (1 + b k) := by
    intro s hs
    rw [← sum_image (f := fun k => b k / (1 + b k)) hs]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hφ k
  refine (sum_stepsFrom_le u (φ := fun e => b (kind e) / (1 + b (kind e))) fun e => hφ _).trans ?_
  have h3 := key (univ.filter fun e => (ends e).1 = u) fun e he e' he' h =>
    h1 e e' h ((mem_filter.1 (mem_coe.1 he)).2.trans (mem_filter.1 (mem_coe.1 he')).2.symm)
  have h4 := key (univ.filter fun e => (ends e).2 = u) fun e he e' he' h =>
    h2 e e' h ((mem_filter.1 (mem_coe.1 he)).2.trans (mem_filter.1 (mem_coe.1 he')).2.symm)
  rw [walkRate, ← mul_sum]
  linarith

/-- **The threshold theorem for a matching graph with different rates of the lines.** The errors of
a circuit are distributed according to `ν`, the error `μ` has rate `ρ μ`, and it triggers the
detection events at the ends of the line `f μ`. The rates of the errors on a line `e` sum to at most
`r e` for a line in the interior and to at most `κ r e` for a line at the boundary. The decoder
returns a set of lines of least weight for the weights `- log (y e)`. If the sum of `b / (1 + b)`
with `b = r / y + y` over the lines at every vertex is at most `G < 1`, and every path from the left
to the right boundary has at least `L` lines, then the decoder fails with probability at most
`2 κ² N G ^ L / (1 - G)`, where `N` is the number of vertices on the left boundary. -/
theorem prob_decodingFailure_le [Fintype Fault] [DecidableEq Fault] {ends : Line → W × W}
    {vtx : D → W} {left right : W → Prop} [DecidablePred left] {f : Fault → Option Line}
    {ν : Finset Fault → ℝ}
    {ρ : Fault → ℝ} {r y : Line → ℝ} {G κ : ℝ} {L : ℕ} (hν : IsLocalStochastic ν ρ)
    (hρ0 : ∀ μ, 0 ≤ ρ μ)
    (hy0 : ∀ e, 0 < y e) (hy1 : ∀ e, y e ≤ 1) {dec : (D → F2) → Finset Line}
    (hdec : IsLeastWeightMatching ends vtx (fun e => -Real.log (y e)) dec)
    (hcov : ∀ v, left v ∨ right v ∨ ∃ d, vtx d = v) (hl : ∀ d, ¬ left (vtx d))
    (hr : ∀ d, ¬ right (vtx d)) (hr0 : ∀ e, 0 ≤ r e)
    (hq : ∀ e, IsInterior ends left right e → ∑ μ with f μ = some e, ρ μ ≤ r e) (hκ : 1 ≤ κ)
    (hqκ : ∀ e, ∑ μ with f μ = some e, ρ μ ≤ κ * r e) (hb1 : ∀ e, r e / y e + y e ≤ 1) (hG1 : G < 1)
    (hG : ∀ u, ∑ p ∈ stepsFrom ends u,
      (r p.1 / y p.1 + y p.1) / (1 + (r p.1 / y p.1 + y p.1)) ≤ G)
    (hL : ∀ (n : ℕ) (v : Fin (n + 1) → W) (e : Fin n → Line),
      IsProperCrossing ends left right v e → L ≤ n)
    (fails : Finset Fault → Prop) [DecidablePred fails]
    (hfails : ∀ Φ, fails Φ → ∃ E ⊆ hitLines f Φ,
      leftParity ends left (dec (lineSyndrome ends vtx E)) ≠ leftParity ends left E) :
    ∑ Φ with fails Φ, ν Φ ≤ 2 * κ ^ 2 * (univ.filter left).card * G ^ L / (1 - G) := by
  classical
  have hw : ∀ e, 0 ≤ -Real.log (y e) := fun e =>
    neg_nonneg.2 (Real.log_nonpos (hy0 e).le (hy1 e))
  let q : Line → ℝ := fun e => ∑ μ with f μ = some e, ρ μ
  have hq0 : ∀ e, 0 ≤ q e := fun e => sum_nonneg fun μ _ => hρ0 μ
  let A : Finset Line → Prop := fun E => ∃ P ∈ properCrossings ends left right,
    ∑ e ∈ P \ E, -Real.log (y e) ≤ ∑ e ∈ P ∩ E, -Real.log (y e)
  have h1 : ∀ Φ, fails Φ → A (hitLines f Φ) := by
    intro Φ hΦ
    obtain ⟨E, hE, hne⟩ := hfails Φ hΦ
    obtain ⟨n, v, e, hc, hle⟩ := hdec.exists_crossing hw hcov hl hr E hne
    refine ⟨univ.image e, mem_filter.2 ⟨mem_univ _, n, v, e, hc, rfl⟩, ?_⟩
    calc _ ≤ ∑ l ∈ univ.image e \ E, -Real.log (y l) :=
          sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff subset_rfl hE) fun l _ _ => hw l
      _ ≤ _ := hle
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (inter_subset_inter_left hE) fun l _ _ => hw l
  calc ∑ Φ with fails Φ, ν Φ
      ≤ ∑ Φ with A (hitLines f Φ), ν Φ :=
        sum_le_sum_of_subset_of_nonneg
          (fun Φ hΦ => mem_filter.2 ⟨mem_univ _, h1 Φ (mem_filter.1 hΦ).2⟩) fun Φ _ _ => hν.nonneg Φ
    _ = ∑ E with A E, lineWeight f ν E := (sum_filter_lineWeight f ν A).symm
    _ ≤ ∑ P ∈ properCrossings ends left right, ∏ e ∈ P, (q e / y e + y e) :=
        prob_exists_halfWeight_le (isLocalStochastic_lineWeight hν f) hy0 _ A fun E h => h
    _ ≤ _ := by
        refine sum_properCrossings_le (b := fun e => r e / y e + y e)
          (fun e => add_nonneg (div_nonneg (hr0 e) (hy0 e).le) (hy0 e).le) hb1 hG1 hG hκ
          (fun e => add_nonneg (div_nonneg (hq0 e) (hy0 e).le) (hy0 e).le) (fun e he => ?_)
          (fun e => ?_) hL
        · exact add_le_add_left (div_le_div_of_nonneg_right (hq e he) (hy0 e).le) _
        · have h2 := div_le_div_of_nonneg_right (hqκ e) (hy0 e).le
          have h3 : y e ≤ κ * y e := le_mul_of_one_le_left (hy0 e).le hκ
          calc _ ≤ κ * r e / y e + κ * y e := add_le_add h2 h3
            _ = _ := by ring

end Fowler
