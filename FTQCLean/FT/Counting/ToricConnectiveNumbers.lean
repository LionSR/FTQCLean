/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricSpacetimeConnective

/-!
# The printed thresholds `0.0114` and `0.0373` from the connective constants

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.3, eqs. (threshold_iso) and
(threshold_iso_2) (toric.tex lines 936–972): with `μ₃ ≈ 4.684` the condition `4 μ₃² p̃ < 1`
reads `p̃ < 1/87.8`, printed as `p, q < 0.0114`; with `μ₂ ≈ 2.638` and perfect measurement the
condition `4 μ₂² p̃ < 1` gives `p < 0.0373`.

* `Toric.Spacetime.PolygonCount`: **the named hypothesis**, the count `K μ ^ n` of the simple
  cycles of `n ≥ L` links of the spacetime lattice (DKLP's `n_SAP(ℓ) ≤ P₃(ℓ) μ₃^ℓ`, summed over
  the starting points).
* `Toric.Spacetime.prob_logicalFailure_le_of_polygonCount`: the failure bound
  `K (2 μ √m) ^ L / (1 - 2 μ √m)` under `PolygonCount`.
* `Toric.Spacetime.two_mul_mu_sqrt_lt_one_of_lt`: `μ ≤ 4.684` and `m < 1/87.8` give
  `2 μ √m < 1` (`4 · 4.684² = 87.76… < 87.8`).
* `Toric.Spacetime.two_mul_mu_sqrt_lt_one`: **the printed 3D threshold, derived.** For
  `μ ≤ 4.684`, `0 ≤ p ≤ 0.0115` and `q ≤ 0.0115`,
  `2 μ √(max (p (1 - p)) (q (1 - q))) < 1`; in particular for `p, q < 0.0114` as printed.
* `Toric.Spacetime.prob_logicalFailure_le_of_polygonCount_numeric`: the failure bound at
  `p, q ≤ 0.0115` from `PolygonCount` with `μ ≤ 4.684`.
* `Toric.Spacetime.polygonCount_five`: **the count proved for `μ = 5`**, `K = (6/5) T L²`, by
  non-backtracking walks (`card_polygons_le`); `prob_logicalFailure_le_of_polygonCount_five`:
  the resulting threshold `p, q ≤ 0.0101` (from `p̃ < 1/100`).
* `Toric.two_mul_mu_sqrt_lt_one_plane`: **the printed 2D threshold, derived.** For `μ ≤ 2.638`
  and `0 ≤ p ≤ 0.0373`, `2 μ √(p (1 - p)) < 1`.

**Scope restriction (counting hypothesis):** `PolygonCount` is proved only for `μ = 5`
(`polygonCount_five`), which gives `p, q ≤ 0.0101`; for `μ ≤ 4.684` it is not proved; the values
`μ₃ ≈ 4.684`, `μ₂ ≈ 2.638` are numerical estimates (rigorously `μ₃ < 4.7387`, Pönitz–Tittmann),
and only the arithmetic from the count to the printed thresholds is derived here. The 2D
statement is the arithmetic only: no count-conditional failure bound for the plane is stated
(the plane bound with the crude count is `Toric.prob_minCorrection_failure_le`).
**Local fix (printed digits):** `p̃ < 1/87.8` holds for every `p ≤ 0.0115`, so the printed
`0.0114` is conservative (the bound on `p` is `0.01153`). Documented in
`docs/paper-gaps/dklp02_path_counting.tex`.
-/

open Finset

/-- `2 μ √m < 1` from `4 μ² m < 1` (DKLP §5.3, eq. (threshold_iso)). -/
theorem two_mul_mul_sqrt_lt_one_of_sq {μ m : ℝ} (hμ : 0 ≤ μ) (hm : 0 ≤ m)
    (h : 4 * μ ^ 2 * m < 1) : 2 * μ * Real.sqrt m < 1 := by
  have hs : (2 * μ * Real.sqrt m) ^ 2 = 4 * μ ^ 2 * m := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hm]; ring
  have h0 : 0 ≤ 2 * μ * Real.sqrt m := by positivity
  nlinarith

/-- `p (1 - p)` increases on `[0, 1/2]` (DKLP §5.3, used to pass from `p̃` to `p`). -/
theorem mul_one_sub_le_of_le {p c : ℝ} (hp : p ≤ c) (hc : c ≤ 1 / 2) :
    p * (1 - p) ≤ c * (1 - c) := by
  nlinarith

namespace Toric.Spacetime

variable {L T : ℕ}

open scoped Classical in
/-- **The polygon count** (DKLP §5.3, eq. (saw_3): `n_SAP(ℓ) ≤ P₃(ℓ) μ₃ ^ ℓ`): the simple
cycles of `n ≥ L` links of the spacetime lattice of `L × L × T` number at most `K μ ^ n`. The
polynomial and the number of starting sites are absorbed in `K`, which may depend on `L` and
`T`. This is the one hypothesis between the formalized bound and the printed threshold. -/
def PolygonCount (L T : ℕ) (μ K : ℝ) : Prop :=
  ∀ n, L ≤ n → ((univ.filter fun C : Finset (Location L T) =>
    LabelledCycles.IsSimpleCycle linkEnds C ∧ C.card = n).card : ℝ) ≤ K * μ ^ n

open scoped Classical in
/-- **Threshold from the polygon count** (DKLP §5.3, eqs. (saw_3), (threshold_iso)):
`prob_logicalFailure_le_of_count` with its count stated as `PolygonCount`. -/
theorem prob_logicalFailure_le_of_polygonCount {w : Finset (Location L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)))
    (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q) {μ K : ℝ} (hμ : 0 ≤ μ)
    (hK : 0 ≤ K) (count : PolygonCount L T μ K)
    (hr : 2 * μ * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1) :
    ∑ F with logicalFailure cut h v F, w F ≤
      K * (2 * μ * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ L /
        (1 - 2 * μ * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) :=
  prob_logicalFailure_le_of_count noise hL cut h v hb oh ov hμ hK count hr

/-- **`p̃ < 1/87.8` suffices for `μ ≤ 4.684`** (DKLP §5.3, toric.tex line 940:
`4 μ₃² p̃ < 1`, i.e. `p̃ < 1/87.8`): `4 · 4.684² = 87.76… < 87.8`. -/
theorem two_mul_mu_sqrt_lt_one_of_lt {μ m : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 4684 / 1000)
    (hm0 : 0 ≤ m) (hm : m < 10 / 878) : 2 * μ * Real.sqrt m < 1 := by
  refine two_mul_mul_sqrt_lt_one_of_sq hμ0 hm0 ?_
  have hμ2 : μ ^ 2 ≤ (4684 / 1000) ^ 2 := pow_le_pow_left₀ hμ0 hμ 2
  nlinarith

/-- **The printed three-dimensional threshold, derived** (DKLP §5.3, eq. (threshold_iso),
"`p, q < 0.0114`"). For `μ ≤ 4.684`, `0 ≤ p ≤ 0.0115` and `q ≤ 0.0115`, with
`m = max(p(1-p), q(1-q))`, `2 μ √m < 1`. **Local fix (printed digits):** the printed `0.0114`
is the bound on `p̃`; the bound on `p` is `0.01153`, and `0.0115` is used here
(`docs/paper-gaps/dklp02_path_counting.tex`). -/
theorem two_mul_mu_sqrt_lt_one {μ p q : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 4684 / 1000)
    (hp0 : 0 ≤ p) (hp : p ≤ 115 / 10000) (hq : q ≤ 115 / 10000) :
    2 * μ * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1 := by
  have h1 := mul_one_sub_le_of_le hp (by norm_num)
  have h2 := mul_one_sub_le_of_le hq (by norm_num)
  refine two_mul_mu_sqrt_lt_one_of_lt hμ0 hμ (le_max_of_le_left (by nlinarith)) ?_
  refine max_lt (lt_of_le_of_lt h1 (by norm_num)) (lt_of_le_of_lt h2 (by norm_num))

open scoped Classical in
/-- **The three-dimensional threshold of DKLP §5.3 from the polygon count** (eqs. (saw_3),
(threshold_iso)): under `PolygonCount L T μ K` with `μ ≤ 4.684` (the printed `μ₃`), local
stochastic faults with rates `0 ≤ p ≤ 0.0115`, `q ≤ 0.0115` and odds-matched costs, minimum-weight
decoding fails with probability at most `K (2 μ √m) ^ L / (1 - 2 μ √m)`, and `2 μ √m < 1`. -/
theorem prob_logicalFailure_le_of_polygonCount_numeric {w : Finset (Location L T) → ℝ}
    {p q : ℝ} (noise : IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)))
    (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q) {μ K : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 4684 / 1000) (hK : 0 ≤ K) (count : PolygonCount L T μ K)
    (hp0 : 0 ≤ p) (hp : p ≤ 115 / 10000) (hq : q ≤ 115 / 10000) :
    2 * μ * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1 ∧
    ∑ F with logicalFailure cut h v F, w F ≤
      K * (2 * μ * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ L /
        (1 - 2 * μ * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) := by
  have hr := two_mul_mu_sqrt_lt_one hμ0 hμ hp0 hp hq
  exact ⟨hr, prob_logicalFailure_le_of_polygonCount noise hL cut h v hb oh ov hμ0 hK count hr⟩

open scoped Classical in
/-- **The polygon count with `μ = 5`, proved** (DKLP §5.3, eq. (saw_3) with the elementary bound
`n_SAP(ℓ) ≤ 2d (2d - 1)^(ℓ - 1)`, toric.tex lines 896–905, `d = 3`): every
simple cycle of `n ≥ 1` links is a non-backtracking walk from one of its ends, so there are at
most `6 T L² · 5 ^ (n - 1)` of them (`card_polygons_le`), that is `PolygonCount L T 5 K` with
`K = (6/5) T L²`. -/
theorem polygonCount_five (hL : 2 ≤ L) : PolygonCount L T 5 (6 / 5 * T * L ^ 2) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hc := card_polygons_le (T := T) hL
    (univ.filter fun C => LabelledCycles.IsSimpleCycle linkEnds C)
    (fun C hC => (mem_filter.mp hC).2) k
  rw [filter_filter] at hc
  calc ((univ.filter fun C : Finset (Location L T) =>
        LabelledCycles.IsSimpleCycle linkEnds C ∧ C.card = k + 1).card : ℝ)
      ≤ 6 * T * L ^ 2 * 5 ^ k := by exact_mod_cast hc
    _ = 6 / 5 * T * L ^ 2 * 5 ^ (k + 1) := by ring

open scoped Classical in
/-- **The three-dimensional threshold with the proved count `μ = 5`** (DKLP §5.3,
eqs. (saw_3), (threshold_iso), toric.tex lines 896–940). `PolygonCount L T 5 ((6/5) T L²)` is
`polygonCount_five`; the condition `4 μ² p̃ < 1` reads `p̃ < 1/100`, which holds for
`0 ≤ p ≤ 0.0101` and `q ≤ 0.0101` (`0.0101 · 0.9899 < 0.01`; the exact bound on `p` is
`(1 - √0.96)/2 = 0.010102…`). Minimum-weight decoding then fails with probability at most
`(6/5) T L² (10 √m) ^ L / (1 - 10 √m)`, `m = max (p (1 - p)) (q (1 - q))`. The printed
`p, q < 0.0114` needs `μ ≤ 4.684`, which stays the hypothesis of
`prob_logicalFailure_le_of_polygonCount_numeric`. -/
theorem prob_logicalFailure_le_of_polygonCount_five {w : Finset (Location L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)))
    (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hp0 : 0 ≤ p) (hp : p ≤ 101 / 10000) (hq : q ≤ 101 / 10000) :
    2 * 5 * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1 ∧
    ∑ F with logicalFailure cut h v F, w F ≤
      6 / 5 * T * L ^ 2 * (2 * 5 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ L /
        (1 - 2 * 5 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) := by
  have h1 := mul_one_sub_le_of_le hp (by norm_num)
  have h2 := mul_one_sub_le_of_le hq (by norm_num)
  have hm0 : 0 ≤ max (p * (1 - p)) (q * (1 - q)) := le_max_of_le_left (by nlinarith)
  have hm : max (p * (1 - p)) (q * (1 - q)) < 1 / 100 :=
    max_lt (lt_of_le_of_lt h1 (by norm_num)) (lt_of_le_of_lt h2 (by norm_num))
  have hr : 2 * 5 * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1 :=
    two_mul_mul_sqrt_lt_one_of_sq (by norm_num) hm0 (by nlinarith)
  exact ⟨hr, prob_logicalFailure_le_of_polygonCount noise hL cut h v hb oh ov (by norm_num)
    (by positivity) (polygonCount_five hL) hr⟩

end Toric.Spacetime

/-- **The printed two-dimensional threshold, derived** (DKLP §5.3, eq. (threshold_iso_2),
"`p < 0.0373`"): for `μ ≤ 2.638` (the printed `μ₂`) and `0 ≤ p ≤ 0.0373`,
`2 μ √(p (1 - p)) < 1` (`4 · 2.638² · 0.0373 · 0.9627 = 0.9996…`). Arithmetic only: the
count-conditional failure bound for the plane is not stated. -/
theorem Toric.two_mul_mu_sqrt_lt_one_plane {μ p : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 2638 / 1000)
    (hp0 : 0 ≤ p) (hp : p ≤ 373 / 10000) : 2 * μ * Real.sqrt (p * (1 - p)) < 1 := by
  have h1 := mul_one_sub_le_of_le hp (by norm_num)
  refine two_mul_mul_sqrt_lt_one_of_sq hμ0 (by nlinarith) ?_
  have hμ2 : μ ^ 2 ≤ (2638 / 1000) ^ 2 := pow_le_pow_left₀ hμ0 hμ 2
  have hpp : 0 ≤ p * (1 - p) := by nlinarith
  nlinarith
