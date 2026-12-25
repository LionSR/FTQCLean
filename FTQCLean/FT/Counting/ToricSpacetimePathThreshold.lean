/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricSpacetimePolygon

/-!
# Threshold of minimum-weight decoding of the toric code with explicit constants

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.2–5.3. A failure of
minimum-weight decoding produces a winding polygon of at least `L` links, at least half
of whose weight lies on actual faults (`exists_polygon_of_logicalFailure`). A fixed polygon
of `ℓ` links is half-faulty with probability at most `(2 √m) ^ ℓ`,
`m = max(p (1 - p), q (1 - q))` (DKLP §5.2, `Prob(H,V) ≤ 2^(H+V) (p̃^H q̃^V)^(1/2)`).
Polygons of `ℓ` links are counted by non-backtracking walks: at most `6 T L² · 5 ^ (ℓ - 1)`
in the spacetime lattice of `T` noisy rounds (degree six), and at most `4 L² · 3 ^ (ℓ - 1)`
within one slice (degree four).

* `prob_logicalFailure_le_pathTail`: three dimensions, noisy syndrome measurement,
  `P_fail ≤ (6/5) T L² (10 √m) ^ L / (1 - 10 √m)` for `10 √m < 1` (so `p, q < 0.0101`).
* `prob_logicalFailure_le_pathTail_succ`: the same with the prefactor `(6/5) (T + 1) L²`.
* `prob_logicalFailure_le_planeTail`: two dimensions, one round of data faults read out
  perfectly, `P_fail ≤ (4/3) L² (6 √(p (1 - p))) ^ L / (1 - 6 √(p (1 - p)))`
  for `6 √(p (1 - p)) < 1` (so `p < 0.0286`).

**Local fix (constants):** DKLP §5.3 bound the number of self-avoiding polygons through the
numerical connective constants `μ₃ ≈ 4.684`, `μ₂ ≈ 2.638` and obtain `p, q < 0.0114`
(3D) and `p < 0.0373` (2D). The theorems here use the rigorous non-backtracking count
`2d (2d - 1) ^ (ℓ - 1)`, which DKLP state as their crude bound, giving `0.0101` and `0.0286`.
Documented in `docs/paper-gaps/dklp02_path_counting.tex`.

The noise is local stochastic with rates `p` on data links and `q` on readout links, which
includes independent faults (`prob_logicalFailure_le_pathTail_independent`); the decoder's
integer costs `h`, `v` match the log-odds through a common base `b`.
-/

open Finset

namespace Toric.Spacetime

variable {L T : ℕ}

/-- The per-link factor `2 √m` dominates the odds-matched factors of both link types. -/
private theorem factor_le {p q : ℝ} (i : Location L T) :
    2 * Real.sqrt (Sum.elim (fun _ => p) (fun _ => q) i *
      (1 - Sum.elim (fun _ => p) (fun _ => q) i)) ≤
      2 * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) := by
  rcases i with _ | _
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _)) zero_le_two
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _)) zero_le_two

/-- **Three-dimensional threshold with explicit constants** (DKLP §5.2–5.3,
eqs. (saw_prob), (saw_L), (threshold_iso) and (fail_iso), with the crude count
`n_SAP(ℓ) ≤ 6 · 5^(ℓ-1)` in place of eq. (saw_3)). For local stochastic faults with rates
`p` (data) and `q` (readout), odds-matched integer costs, and `10 √m < 1` with
`m = max(p (1 - p), q (1 - q))`, minimum-weight decoding of `T` noisy rounds fails with
probability at most `(6/5) T L² (10 √m) ^ L / (1 - 10 √m)`. -/
theorem prob_logicalFailure_le_pathTail {w : Finset (Location L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)))
    (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hr : 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1) :
    ∑ F with logicalFailure cut h v F, w F ≤
      6 / 5 * T * L ^ 2 * (10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ L /
        (1 - 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) := by
  set s := Real.sqrt (max (p * (1 - p)) (q * (1 - q)))
  have h10 : ((5 : ℕ) : ℝ) * (2 * s) = 10 * s := by push_cast; ring
  have bound := LabelledCycles.sum_le_of_cycle_witness linkEnds univ (D := 5) (by norm_num)
    (fun x => degreeIn_le_six hL x) (fun i _ => linkEnds_ne hL i) w noise.nonneg
    (fun F => logicalFailure cut h v F = true)
    (fun C F => setCost h v C ≤ 2 * setCost h v (C ∩ F)) (u := 2 * s) (by positivity)
    (by rw [h10]; exact hr) (L := L) (by omega) ?witness ?fixed
  · rw [h10, card_univ, card_location] at bound
    refine bound.trans (le_of_eq ?_)
    push_cast
    ring
  case witness =>
    intro F bad
    obtain ⟨C, cyc, _, _, long, heavy⟩ := exists_polygon_of_logicalFailure hL cut h v bad
    exact ⟨C, subset_univ C, cyc, long.trans (setCost_one_zero_le_card C), heavy⟩
  case fixed =>
    intro C _
    refine (half_weight_odds_bound noise h v C hb (fun i _ => noise.rate_nonneg i)
      (fun i _ => by cases i <;> assumption)).trans ?_
    calc _ ≤ ∏ _i ∈ C, 2 * s := prod_le_prod₀ (fun _ _ => by positivity) fun i _ => factor_le i
      _ = _ := by rw [prod_const]

/-- The three-dimensional bound with the prefactor `(6/5) (T + 1) L²`, the count of detectors
times `6/5`, as stated in the formalization ledger. -/
theorem prob_logicalFailure_le_pathTail_succ {w : Finset (Location L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)))
    (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hr : 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1) :
    ∑ F with logicalFailure cut h v F, w F ≤
      6 / 5 * (T + 1) * L ^ 2 * (10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ L /
        (1 - 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) := by
  refine (prob_logicalFailure_le_pathTail noise hL cut h v hb oh ov hr).trans ?_
  have hpos : 0 < 1 - 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) := by linarith
  gcongr
  linarith

/-- The three-dimensional bound for independent faults with rates `p` and `q`
(DKLP §4.1 error model). -/
theorem prob_logicalFailure_le_pathTail_independent {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hr : 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1) :
    ∑ F with logicalFailure cut h v F,
        faultWeight (Sum.elim (fun _ : Fin T × Edge L => p) fun _ : Fin T × Site L => q) F ≤
      6 / 5 * T * L ^ 2 * (10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ L /
        (1 - 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) :=
  prob_logicalFailure_le_pathTail
    (isLocalStochastic_faultWeight (fun i => by cases i <;> assumption)
      (fun i => by cases i <;> assumption)) hL cut h v hb oh ov hr

/-- With one noisy round, the final perfect readout leaves a single link at each site of
the last slice, so no closed set of links contains a readout flip. -/
theorem subset_spatialLinks_of_closed (hL : 2 ≤ L) {C : Finset (Location L 1)}
    (closed : chainBoundary (ofSet C) = 0) : C ⊆ spatialLinks := by
  have even := (chainBoundary_ofSet_eq_zero_iff hL C).mp closed
  rintro (⟨t, q⟩ | ⟨t, w⟩) hi
  · simp [spatialLinks]
  · exfalso
    obtain rfl : t = 0 := Subsingleton.elim t 0
    refine LabelledCycles.notMem_of_forall_incident_eq linkEnds even (u := (1, w))
      (Or.inr rfl) (linkEnds_ne hL _) ?_ hi
    rintro (⟨t', q'⟩ | ⟨t', w'⟩) _ hinc
    · obtain rfl : t' = 0 := Subsingleton.elim t' 0
      rcases q' with ⟨a, b⟩ | ⟨a, b⟩ <;>
        simp [LabelledCycles.Incident, linkEnds, Prod.ext_iff] at hinc
    · obtain rfl : t' = 0 := Subsingleton.elim t' 0
      simp only [LabelledCycles.Incident, linkEnds, Prod.ext_iff] at hinc
      rcases hinc with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 (by decide)
      · rw [show w' = w from Prod.ext h2.1 h2.2]

/-- One slice has `2 L²` spatial links. -/
theorem card_spatialLinks_one : (spatialLinks (L := L) (T := 1)).card = 2 * L ^ 2 := by
  have : (spatialLinks (L := L) (T := 1)) = univ.map Function.Embedding.inl := by
    ext i
    rcases i with _ | _ <;> simp [spatialLinks]
  rw [this, card_map, card_univ]
  simp [Edge, Site, Fintype.card_prod]
  ring

/-- **Two-dimensional threshold with explicit constants** (DKLP §5.3, the `q → 0` case,
eq. (threshold_iso_2): `p < 0.0286` here, `0.0373` in DKLP with eq. (saw_2)). For local
stochastic data faults with rate `p` and odds-matched spatial cost, minimum-weight decoding
fails with probability at most `(4/3) L² (6 √(p (1 - p))) ^ L / (1 - 6 √(p (1 - p)))`.

**Scope restriction (perfect measurement as one round):** the perfect-measurement memory is
the spacetime model with `T = 1`: data faults, one readout, then the perfect readout. The
readout-flip rate `q` and cost `v` are arbitrary (`q = 0` is perfect measurement), and the
bound does not depend on them, because no closed set of links contains a readout flip
(`subset_spatialLinks_of_closed`). Documented in `docs/paper-gaps/dklp02_path_counting.tex`. The
bound on the two-dimensional decoding objects for every `L` is `Toric.prob_minCorrection_failure_le`
(`FTQCLean.FT.Counting.ToricPlaneThreshold`). -/
theorem prob_logicalFailure_le_planeTail {w : Finset (Location L 1) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)))
    (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (hr : 6 * Real.sqrt (p * (1 - p)) < 1) :
    ∑ F with logicalFailure cut h v F, w F ≤
      4 / 3 * L ^ 2 * (6 * Real.sqrt (p * (1 - p))) ^ L / (1 - 6 * Real.sqrt (p * (1 - p))) := by
  set s := Real.sqrt (p * (1 - p))
  have h6 : ((3 : ℕ) : ℝ) * (2 * s) = 6 * s := by push_cast; ring
  have bound := LabelledCycles.sum_le_of_cycle_witness linkEnds spatialLinks (D := 3)
    (by norm_num) (fun x => degreeIn_spatialLinks_le_four hL x) (fun i _ => linkEnds_ne hL i)
    w noise.nonneg (fun F => logicalFailure cut h v F = true)
    (fun C F => setCost h v C ≤ 2 * setCost h v (C ∩ F)) (u := 2 * s) (by positivity)
    (by rw [h6]; exact hr) (L := L) (by omega) ?witness ?fixed
  · rw [h6, card_spatialLinks_one] at bound
    refine bound.trans (le_of_eq ?_)
    push_cast
    ring
  case witness =>
    intro F bad
    obtain ⟨C, cyc, closed, _, long, heavy⟩ := exists_polygon_of_logicalFailure hL cut h v bad
    exact ⟨C, subset_spatialLinks_of_closed hL closed, cyc,
      long.trans (setCost_one_zero_le_card C), heavy⟩
  case fixed =>
    intro C hC
    have spatial (i) (hi : i ∈ C) : i.isLeft := (mem_filter.mp (hC hi)).2
    refine (half_weight_odds_bound noise h v C hb (fun i _ => noise.rate_nonneg i)
      (fun i hi => ?_)).trans ?_
    · rcases i with _ | _
      · exact oh
      · exact absurd (spatial _ hi) (by simp)
    calc _ ≤ ∏ _i ∈ C, 2 * s := prod_le_prod₀ (fun _ _ => by positivity) fun i hi => by
          rcases i with _ | _
          · exact le_rfl
          · exact absurd (spatial _ hi) (by simp)
      _ = _ := by rw [prod_const]

end Toric.Spacetime
