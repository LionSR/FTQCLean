/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.SpacetimePathThreshold
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The threshold from a polygon count, and memories of polynomial length

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.3. DKLP bound the number of
self-avoiding polygons of `ℓ` links by `P(ℓ) μ ^ ℓ` with a connective constant `μ`, and conclude
that the failure probability is at most a sum of `(2 μ √m) ^ ℓ` over `ℓ ≥ L`.

* `sum_le_of_count`: the Peierls sum for any family of witnesses whose members of size `n`
  number at most `K μ ^ n`.
* `Toric.Spacetime.prob_logicalFailure_le_of_count`: **conditional form.** If the simple cycles
  of `n ≥ L` links of the spacetime lattice number at most `K μ ^ n` (DKLP's
  `n_SAP(ℓ) ≤ P₃(ℓ) μ₃ ^ ℓ`, with the polynomial and the number of starting points absorbed in
  `K`, which may depend on `L` and `T`), then `P_fail ≤ K (2 μ √m) ^ L / (1 - 2 μ √m)` for
  `2 μ √m < 1`. The hypothesis is not proved here; with `μ = μ₃ < 4.7387` (Pönitz–Tittmann) it
  gives DKLP's threshold up to the constant of the count.
* `Toric.Spacetime.tendsto_prob_logicalFailure_of_polynomial`: below the threshold
  `10 √m < 1`, a memory of `T ≤ C L ^ k` noisy rounds fails with probability tending to zero as
  `L → ∞` (DKLP §5.3, which confines the polygons to a slab of `T` rounds and notes that
  `T = O(L)` may be assumed; any polynomial `T` is allowed here).

**Scope restriction (counting hypothesis):** the conditional form assumes the polygon count
as a hypothesis; DKLP quote it from the numerical literature. Documented in
`docs/paper-gaps/dklp02_path_counting.tex`.
-/

open Finset Filter Topology

section Count

variable {α : Type*} [Fintype α]

/-- **Peierls sum from a count of witnesses.** If every bad fault set contains a heavy member of
`𝒲` of size at least `ℓ`, a fixed member `C` is heavy with probability at most `u ^ #C`, and
`𝒲` has at most `K μ ^ n` members of each size `n ≥ ℓ`, then the bad event has probability at
most `K (μ u) ^ ℓ / (1 - μ u)` when `μ u < 1`. -/
theorem sum_le_of_count (w : Finset α → ℝ) (hw : ∀ F, 0 ≤ w F) (bad : Finset α → Prop)
    [DecidablePred bad] (𝒲 : Finset (Finset α)) (heavy : Finset α → Finset α → Prop)
    [∀ C, DecidablePred (heavy C)] {u μ K : ℝ} (hu : 0 ≤ u) (hμ : 0 ≤ μ) (hK : 0 ≤ K)
    (hr : μ * u < 1) (ℓ : ℕ) (witness : ∀ F, bad F → ∃ C ∈ 𝒲, ℓ ≤ C.card ∧ heavy C F)
    (fixed : ∀ C ∈ 𝒲, ∑ F with heavy C F, w F ≤ u ^ C.card)
    (count : ∀ n, ℓ ≤ n → ((𝒲.filter fun C => C.card = n).card : ℝ) ≤ K * μ ^ n) :
    ∑ F with bad F, w F ≤ K * (μ * u) ^ ℓ / (1 - μ * u) := by
  classical
  set 𝒲' := 𝒲.filter fun C => ℓ ≤ C.card
  calc ∑ F with bad F, w F
      ≤ ∑ F ∈ 𝒲'.biUnion (fun C => univ.filter (heavy C)), w F := by
        refine sum_le_sum_of_subset_of_nonneg (fun F hF => ?_) fun F _ _ => hw F
        obtain ⟨C, hC, long, hv⟩ := witness F (mem_filter.mp hF).2
        exact mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨hC, long⟩, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
    _ ≤ ∑ C ∈ 𝒲', ∑ F with heavy C F, w F := sum_biUnion_le_sum_of_nonneg _ _ _ hw
    _ ≤ ∑ C ∈ 𝒲', u ^ C.card := sum_le_sum fun C hC => fixed C (mem_filter.mp hC).1
    _ = ∑ n ∈ Ico ℓ (Fintype.card α + 1), ∑ C ∈ 𝒲' with C.card = n, u ^ C.card :=
        (sum_fiberwise_of_maps_to (fun C hC => mem_Ico.mpr ⟨(mem_filter.mp hC).2,
          Nat.lt_succ_of_le (card_le_univ C)⟩) _).symm
    _ ≤ ∑ n ∈ Ico ℓ (Fintype.card α + 1), K * (μ * u) ^ n := by
        refine sum_le_sum fun n hn => ?_
        rw [sum_congr rfl fun C hC => by rw [(mem_filter.mp hC).2], sum_const, nsmul_eq_mul,
          mul_pow, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card ?_)).trans
          (count n (mem_Ico.mp hn).1)) (pow_nonneg hu _)
        intro C hC
        simp only [𝒲', mem_filter] at hC ⊢
        exact ⟨hC.1.1, hC.2⟩
    _ ≤ K * (μ * u) ^ ℓ / (1 - μ * u) := by
        rw [← mul_sum, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (geom_sum_Ico_le_of_lt_one (mul_nonneg hμ hu) hr) hK

end Count

namespace Toric.Spacetime

variable {L T : ℕ}

open scoped Classical in
/-- **Threshold from a connective constant** (DKLP §5.3, eqs. (saw_3) and (threshold_iso)).
If the simple cycles of `n ≥ L` links of the spacetime lattice number at most `K μ ^ n`, then
for local stochastic faults with rates `p` (data) and `q` (readout), odds-matched integer costs,
and `2 μ √m < 1`, `m = max(p (1 - p), q (1 - q))`, minimum-weight decoding fails with
probability at most `K (2 μ √m) ^ L / (1 - 2 μ √m)`. -/
theorem prob_logicalFailure_le_of_count {w : Finset (Location L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)))
    (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q) {μ K : ℝ} (hμ : 0 ≤ μ)
    (hK : 0 ≤ K)
    (count : ∀ n, L ≤ n → ((univ.filter fun C : Finset (Location L T) =>
      LabelledCycles.IsSimpleCycle linkEnds C ∧ C.card = n).card : ℝ) ≤ K * μ ^ n)
    (hr : 2 * μ * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1) :
    ∑ F with logicalFailure cut h v F, w F ≤
      K * (2 * μ * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ L /
        (1 - 2 * μ * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) := by
  set s := Real.sqrt (max (p * (1 - p)) (q * (1 - q)))
  have hμu : μ * (2 * s) = 2 * μ * s := by ring
  have bound := sum_le_of_count w noise.nonneg (fun F => logicalFailure cut h v F = true)
    (univ.filter fun C => LabelledCycles.IsSimpleCycle linkEnds C)
    (fun C F => setCost h v C ≤ 2 * setCost h v (C ∩ F)) (u := 2 * s) (by positivity) hμ hK
    (by rw [hμu]; exact hr) L ?witness ?fixed ?count
  · rwa [hμu] at bound
  case witness =>
    intro F bad
    obtain ⟨C, cyc, _, _, long, heavy⟩ := exists_polygon_of_logicalFailure hL cut h v bad
    exact ⟨C, mem_filter.mpr ⟨mem_univ _, cyc⟩, long.trans (setCost_one_zero_le_card C), heavy⟩
  case fixed =>
    intro C _
    refine (half_weight_odds_bound noise h v C hb (fun i _ => noise.rate_nonneg i)
      (fun i _ => by cases i <;> assumption)).trans ?_
    calc _ ≤ ∏ _i ∈ C, 2 * s := prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
            rcases i with _ | _
            · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _))
                zero_le_two
            · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _))
                zero_le_two
      _ = _ := by rw [prod_const]
  case count =>
    intro n hn
    rw [filter_filter]
    exact count n hn

/-- The bound of `prob_logicalFailure_le_pathTail` with `T ≤ C L ^ k` tends to zero. -/
theorem tendsto_pathTail_bound {s : ℝ} (hs : 0 ≤ s) (hr : s < 1) (C : ℝ) (k : ℕ) :
    Tendsto (fun L : ℕ => 6 / 5 * (C * L ^ k) * L ^ 2 * s ^ L / (1 - s)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (k + 2)
    (by rwa [abs_of_nonneg hs])).const_mul (6 / 5 * C / (1 - s))
  rw [mul_zero] at h
  refine h.congr fun L => ?_
  have : 1 - s ≠ 0 := by linarith
  field_simp
  ring

/-- **Memories of polynomial length** (DKLP §5.3, eq. (saw_prob) with `T` polynomial in `L`).
Below the threshold `10 √m < 1`, for every `ε > 0` there is `L₀` such that for every `L ≥ L₀`
and every number of rounds `T ≤ C L ^ k`, minimum-weight decoding of `T` noisy rounds of the
toric code of size `L` fails with probability at most `ε`, for every local stochastic noise
with rates `p` (data) and `q` (readout) and odds-matched integer costs. -/
theorem eventually_prob_logicalFailure_le {p q : ℝ} (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hr : 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1) (C : ℝ) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℕ, (T : ℝ) ≤ C * L ^ k →
      ∀ (w : Finset (Location L T) → ℝ),
        IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)) → ∀ cut : Site L,
          ∑ F with logicalFailure cut h v F, w F ≤ ε := by
  set s := 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))
  have hs : 0 ≤ s := by positivity
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp
    ((tendsto_pathTail_bound hs hr C k).eventually (gt_mem_nhds hε))
  refine ⟨max L₁ 2, fun L hL T hT w noise cut => ?_⟩
  refine (prob_logicalFailure_le_pathTail noise (le_of_max_le_right hL) cut h v hb oh ov
    hr).trans (le_of_lt (lt_of_le_of_lt ?_ (hL₁ L (le_of_max_le_left hL))))
  have h1 : 0 < 1 - s := by linarith
  gcongr

end Toric.Spacetime
