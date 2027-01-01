/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.SpacetimeConnective
import FTQCLean.FT.Counting.Toric.PlaneThreshold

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
* `Toric.PolygonCountPlane`: **the named 2D hypothesis**, the count `K μ ^ n` of simple cycles of
  `n ≥ L` edges of the `L × L` torus.
* `Toric.prob_minWeight_failure_le_of_polygonCount`,
  `Toric.prob_minCorrection_failure_le_of_polygonCount`: the 2D failure bound
  `K (2 μ √(p (1 - p))) ^ L / (1 - 2 μ √(p (1 - p)))` under `PolygonCountPlane`.
* `Toric.prob_minCorrection_failure_le_of_polygonCount_numeric`: the 2D failure bound at
  `0 < p ≤ 0.0373` from `PolygonCountPlane` with `μ ≤ 2.638`.
* `Toric.polygonCountPlane_three`: **the 2D count proved for `μ = 3`**, `K = (4/3) L²`, by
  non-backtracking walks; `Toric.prob_minCorrection_failure_le_of_polygonCount_three`: the
  resulting threshold `0 < p ≤ 0.02859` (`p̃ < 1/36`, exact root `(3 - 2√2)/6 = 0.028595…`).

**Scope restriction (counting hypothesis):** `PolygonCount` is proved only for `μ = 5`
(`polygonCount_five`), which gives `p, q ≤ 0.0101`, and `PolygonCountPlane` only for `μ = 3`
(`polygonCountPlane_three`), which gives `p ≤ 0.02859`; for `μ ≤ 4.684` (3D) and `μ ≤ 2.638` (2D)
the counts are not proved; the values `μ₃ ≈ 4.684`, `μ₂ ≈ 2.638` are numerical estimates
(rigorously `μ₃ < 4.7387`, Pönitz–Tittmann).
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
`2 μ √(p (1 - p)) < 1` (`4 · 2.638² · 0.0373 · 0.9627 = 0.9996…`). -/
theorem Toric.two_mul_mu_sqrt_lt_one_plane {μ p : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 2638 / 1000)
    (hp0 : 0 ≤ p) (hp : p ≤ 373 / 10000) : 2 * μ * Real.sqrt (p * (1 - p)) < 1 := by
  have h1 := mul_one_sub_le_of_le hp (by norm_num)
  refine two_mul_mul_sqrt_lt_one_of_sq hμ0 (by nlinarith) ?_
  have hμ2 : μ ^ 2 ≤ (2638 / 1000) ^ 2 := pow_le_pow_left₀ hμ0 hμ 2
  have hpp : 0 ≤ p * (1 - p) := by nlinarith
  nlinarith

namespace Toric

open scoped symmDiff

variable {L : ℕ}

open scoped Classical in
/-- **The two-dimensional polygon count** (DKLP §5.3, eq. (saw_2): `n_SAP(ℓ) ≤ P₂(ℓ) μ₂ ^ ℓ`):
the simple cycles of `n ≥ L` edges of the `L × L` torus number at most `K μ ^ n`. The polynomial
and the number of starting sites are absorbed in `K`, which may depend on `L`. -/
def PolygonCountPlane (L : ℕ) (μ K : ℝ) : Prop :=
  ∀ n, L ≤ n → ((univ.filter fun C : Finset (Edge L) =>
    LabelledCycles.IsSimpleCycle edgeEnds C ∧ C.card = n).card : ℝ) ≤ K * μ ^ n

open scoped Classical in
/-- **Two-dimensional threshold from a polygon count, for any minimum-weight decoder**
(DKLP §5.3, eqs. (saw_2), (threshold_iso_2), perfect syndrome measurement). Under
`PolygonCountPlane L μ K` and `2 μ √(p (1 - p)) < 1` (`0 < p ≤ 1/2`), minimum-weight decoding
leaves a logical error with probability at most
`K (2 μ √(p (1 - p))) ^ L / (1 - 2 μ √(p (1 - p)))`. -/
theorem prob_minWeight_failure_le_of_polygonCount {w : Finset (Edge L) → ℝ} {p : ℝ}
    (noise : IsLocalStochastic w fun _ => p) (hL : 2 ≤ L) (cut : Site L) (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) {μ K : ℝ} (hμ : 0 ≤ μ) (hK : 0 ≤ K) (count : PolygonCountPlane L μ K)
    (hr : 2 * μ * Real.sqrt (p * (1 - p)) < 1) (dec : Finset (Edge L) → Finset (Edge L))
    (hsyn : ∀ F, boundary (F2.indicator (dec F)) = boundary (F2.indicator F))
    (hmin : ∀ F G, boundary (F2.indicator G) = boundary (F2.indicator F) →
      (dec F).card ≤ G.card) :
    ∑ F with winding cut (F2.indicator (F ∆ dec F)) ≠ 0, w F ≤
      K * (2 * μ * Real.sqrt (p * (1 - p))) ^ L /
        (1 - 2 * μ * Real.sqrt (p * (1 - p))) := by
  have : NeZero L := ⟨by omega⟩
  set s := Real.sqrt (p * (1 - p))
  set b := Real.sqrt ((1 - p) / p) with hbdef
  have hq : 1 ≤ (1 - p) / p := by rw [le_div_iff₀ hp]; linarith
  have hb : 1 ≤ b := Real.one_le_sqrt.mpr hq
  have odds : p * b ^ (2 * 1) = 1 - p := by
    rw [mul_one, Real.sq_sqrt (by linarith)]
    field_simp
  have hμu : μ * (2 * s) = 2 * μ * s := by ring
  have hIndSymm : ∀ A B : Finset (Edge L),
      F2.indicator (A ∆ B) = F2.indicator A + F2.indicator B := fun A B => by
    funext i
    by_cases ha : i ∈ A <;> by_cases hb' : i ∈ B <;> simp [ha, hb', mem_symmDiff, F2.add_self]
  have hIndUnion : ∀ A B : Finset (Edge L), Disjoint A B →
      F2.indicator (A ∪ B) = F2.indicator A + F2.indicator B := fun A B hAB => by
    funext i
    by_cases ha : i ∈ A
    · simp [ha, disjoint_left.mp hAB ha]
    · by_cases hb' : i ∈ B <;> simp [ha, hb']
  have hClosed : ∀ S : Finset (Edge L),
      LabelledCycles.IsRelClosed edgeEnds (fun _ => False) S ↔
        boundary (F2.indicator S) = 0 := fun S => by
    rw [LabelledCycles.IsRelClosed, ← boundary_indicator]
    exact ⟨fun h => funext fun v => h v id, fun h v _ => by rw [h]; rfl⟩
  have hClosedF : ∀ F G : Finset (Edge L),
      LabelledCycles.IsRelClosed edgeEnds (fun _ => False) (F ∆ G) ↔
        boundary (F2.indicator G) = boundary (F2.indicator F) := fun F G => by
    rw [hClosed, hIndSymm, map_add, add_eq_zero_iff_eq_neg,
      show -boundary (F2.indicator G) = boundary (F2.indicator G) from
        funext fun _ => F2.neg_eq _, eq_comm]
  have bound := sum_le_of_count w noise.nonneg
    (fun F => winding cut (F2.indicator (F ∆ dec F)) ≠ 0)
    (univ.filter fun C : Finset (Edge L) => LabelledCycles.IsSimpleCycle edgeEnds C)
    (fun C F => C.card ≤ 2 * (C ∩ F).card) (u := 2 * s) (by positivity) hμ hK
    (by rw [hμu]; exact hr) L ?witness ?fixed ?count
  · rwa [hμu] at bound
  case witness =>
    intro F hbad
    have hFclosed : LabelledCycles.marks edgeEnds (F ∆ dec F) = 0 := by
      rw [← boundary_indicator]
      exact (hClosed _).1 ((hClosedF F (dec F)).2 (hsyn F))
    obtain ⟨C, hCsub, hCcyc, hCzero, hCwind⟩ := LabelledCycles.exists_isSimpleCycle_of_additive
      edgeEnds (fun S => winding cut (F2.indicator S))
      (fun A B hAB => by rw [hIndUnion A B hAB, map_add]) (F ∆ dec F)
      (fun i _ => edgeEnds_ne hL i) hFclosed hbad
    have hCclosed : boundary (F2.indicator C) = 0 := by
      rw [boundary_indicator, LabelledCycles.marks, hCzero]
    have hlen : L ≤ C.card := card_le_of_winding hL cut hCclosed hCwind
    have hheavy : LabelledCycles.labelCost (fun _ => 1) C ≤
        2 * LabelledCycles.labelCost (fun _ => 1) (C ∩ F) :=
      LabelledCycles.half_weight_of_minCost edgeEnds (fun _ => False) (fun _ => 1)
        ((hClosedF F (dec F)).2 (hsyn F))
        (fun G hG => by
          simp only [LabelledCycles.labelCost, sum_const, smul_eq_mul, mul_one]
          exact hmin F G ((hClosedF F G).1 hG))
        hCsub ((hClosed C).2 hCclosed)
    simp only [LabelledCycles.labelCost, sum_const, smul_eq_mul, mul_one] at hheavy
    exact ⟨C, mem_filter.mpr ⟨mem_univ _, hCcyc⟩, hlen, hheavy⟩
  case fixed =>
    intro C _
    have h1 := LabelledCycles.sum_heavy_le noise (fun _ => 1) C hb
    simp only [LabelledCycles.labelCost, sum_const, smul_eq_mul, mul_one] at h1
    refine h1.trans ?_
    calc ∏ _i ∈ C, ((1 - p) / b ^ 1 + p * b ^ 1)
        ≤ ∏ _i ∈ C, (2 * s) := prod_le_prod₀
            (fun _ _ => LabelledCycles.factor_nonneg hp.le hb)
            (fun _ _ => LabelledCycles.momentFactor_le_of_odds hp.le le_rfl hb odds)
      _ = (2 * s) ^ C.card := prod_const _
  case count =>
    intro n hn
    rw [filter_filter]
    exact count n hn

open scoped Classical in
/-- **Two-dimensional threshold from a polygon count, on the library's `minCorrection` decoder**
(DKLP §5.3, eqs. (saw_2), (threshold_iso_2)). -/
theorem prob_minCorrection_failure_le_of_polygonCount {w : Finset (Edge L) → ℝ} {p : ℝ}
    (noise : IsLocalStochastic w fun _ => p) (hL : 2 ≤ L) (hp : 0 < p) (hp2 : p ≤ 1 / 2)
    {μ K : ℝ} (hμ : 0 ≤ μ) (hK : 0 ≤ K) (count : PolygonCountPlane L μ K)
    (hr : 2 * μ * Real.sqrt (p * (1 - p)) < 1) :
    ∑ F with F2.indicator F + minCorrection hL (boundary (F2.indicator F)) ∉
        (toricCode L hL).C_Z, w F ≤
      K * (2 * μ * Real.sqrt (p * (1 - p))) ^ L /
        (1 - 2 * μ * Real.sqrt (p * (1 - p))) := by
  have : NeZero L := ⟨by omega⟩
  let cut : Site L := (0, 0)
  let dec (F : Finset (Edge L)) : Finset (Edge L) :=
    F2.support (minCorrection hL (boundary (F2.indicator F)))
  have syn (F : Finset (Edge L)) :
      boundary (minCorrection hL (boundary (F2.indicator F))) = boundary (F2.indicator F) := by
    rw [← checks_mulVec_eq_boundary hL, minCorrection]
    exact LinearCode.mulVec_minWeightDecoder ⟨F2.indicator F, checks_mulVec_eq_boundary hL _⟩
  have hsyn (F : Finset (Edge L)) :
      boundary (F2.indicator (dec F)) = boundary (F2.indicator F) := by
    simp only [dec, F2.indicator_support]
    exact syn F
  have hmin (F G : Finset (Edge L)) (hG : boundary (F2.indicator G) = boundary (F2.indicator F)) :
      (dec F).card ≤ G.card := by
    simp only [dec, F2.card_support]
    rw [← F2.hammingNorm_indicator G]
    exact LinearCode.hammingNorm_minWeightDecoder_le (by rw [checks_mulVec_eq_boundary, hG])
  have hIndSymm : ∀ A B : Finset (Edge L),
      F2.indicator (A ∆ B) = F2.indicator A + F2.indicator B := fun A B => by
    funext i
    by_cases ha : i ∈ A <;> by_cases hb' : i ∈ B <;> simp [ha, hb', mem_symmDiff, F2.add_self]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun F hF => ?_)
    fun F _ _ => noise.nonneg F)
    (prob_minWeight_failure_le_of_polygonCount noise hL cut hp hp2 hμ hK count hr dec hsyn hmin)
  simp only [mem_filter, mem_univ, true_and] at hF ⊢
  rw [hIndSymm]
  simp only [dec, F2.indicator_support]
  intro h0
  apply hF
  rw [correction_iff hL cut]
  refine ⟨(syn F).symm, ?_⟩
  rw [map_add, CharTwo.add_eq_zero] at h0
  exact h0

open scoped Classical in
/-- **The printed two-dimensional threshold of DKLP §5.3 from the polygon count**
(eqs. (saw_2), (threshold_iso_2)): under `PolygonCountPlane L μ K` with `μ ≤ 2.638` (the printed
`μ₂`) and local stochastic `Z` errors of rate `0 < p ≤ 0.0373`, minimum-weight decoding of one
perfect syndrome fails with probability at most `K (2 μ √(p (1 - p))) ^ L / (1 - 2 μ √(p (1 - p)))`,
and `2 μ √(p (1 - p)) < 1`. -/
theorem prob_minCorrection_failure_le_of_polygonCount_numeric {w : Finset (Edge L) → ℝ} {p : ℝ}
    (noise : IsLocalStochastic w fun _ => p) (hL : 2 ≤ L) {μ K : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ 2638 / 1000) (hK : 0 ≤ K) (count : PolygonCountPlane L μ K)
    (hp0 : 0 < p) (hp : p ≤ 373 / 10000) :
    2 * μ * Real.sqrt (p * (1 - p)) < 1 ∧
    ∑ F with F2.indicator F + minCorrection hL (boundary (F2.indicator F)) ∉
        (toricCode L hL).C_Z, w F ≤
      K * (2 * μ * Real.sqrt (p * (1 - p))) ^ L /
        (1 - 2 * μ * Real.sqrt (p * (1 - p))) := by
  have hr := two_mul_mu_sqrt_lt_one_plane hμ0 hμ hp0.le hp
  exact ⟨hr, prob_minCorrection_failure_le_of_polygonCount noise hL hp0 (by linarith) hμ0 hK
    count hr⟩

open scoped Classical in
/-- **The two-dimensional polygon count with `μ = 3`, proved** (DKLP §5.3, eq. (saw_2) with the
elementary bound `n_SAP(ℓ) ≤ 2d (2d - 1)^(ℓ - 1)`, `d = 2`): every simple cycle of `n ≥ 1` edges
of the `L × L` torus is a non-backtracking walk from one of its ends, so there are at most
`4 L² · 3 ^ (n - 1) = (4/3) L² · 3 ^ n` of them. -/
theorem polygonCountPlane_three (hL : 2 ≤ L) : PolygonCountPlane L 3 (4 / 3 * L ^ 2) := by
  have : NeZero L := ⟨by omega⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let W := (univ : Finset (Site L)).sigma fun x =>
    LabelledCycles.walks edgeEnds (univ : Finset (Edge L)) (k + 1) x none
  have hsub : (univ.filter fun C : Finset (Edge L) =>
        LabelledCycles.IsSimpleCycle edgeEnds C ∧ C.card = k + 1) ⊆
      W.image fun j => j.2.toFinset := by
    intro C hC
    obtain ⟨_, hcyc, hcard⟩ := mem_filter.mp hC
    obtain ⟨x, l, hl, _, hlC⟩ := LabelledCycles.exists_walk_of_isSimpleCycle hcyc (subset_univ C)
    rw [hcard] at hl
    exact mem_image.mpr ⟨⟨x, l⟩, mem_sigma.mpr ⟨mem_univ _, hl⟩, hlC⟩
  have hcardE : (univ : Finset (Edge L)).card = 2 * L ^ 2 := by
    simp [Edge, Site, Fintype.card_sum, Fintype.card_prod]
    ring
  have hc : (univ.filter fun C : Finset (Edge L) =>
      LabelledCycles.IsSimpleCycle edgeEnds C ∧ C.card = k + 1).card ≤ 4 * L ^ 2 * 3 ^ k := by
    calc _ ≤ (W.image fun j => j.2.toFinset).card := card_le_card hsub
      _ ≤ W.card := card_image_le
      _ = ∑ x, (LabelledCycles.walks edgeEnds univ (k + 1) x none).card := card_sigma _ _
      _ ≤ ∑ x, LabelledCycles.degreeIn edgeEnds (univ : Finset (Edge L)) x * 3 ^ k :=
          sum_le_sum fun x _ => LabelledCycles.card_walks_none degreeIn_edgeEnds_le_four k x
      _ = 2 * (univ : Finset (Edge L)).card * 3 ^ k := by
          rw [← sum_mul, LabelledCycles.sum_degreeIn edgeEnds _ fun i _ => edgeEnds_ne hL i]
      _ = 4 * L ^ 2 * 3 ^ k := by rw [hcardE]; ring
  calc ((univ.filter fun C : Finset (Edge L) =>
        LabelledCycles.IsSimpleCycle edgeEnds C ∧ C.card = k + 1).card : ℝ)
      ≤ 4 * L ^ 2 * 3 ^ k := by exact_mod_cast hc
    _ = 4 / 3 * L ^ 2 * 3 ^ (k + 1) := by ring

open scoped Classical in
/-- **The two-dimensional threshold with the proved count `μ = 3`** (DKLP §5.3, eqs. (saw_2),
(threshold_iso_2)). `PolygonCountPlane L 3 ((4/3) L²)` is `polygonCountPlane_three`; `4 · 3² p̃ < 1`
reads `p̃ < 1/36`, which holds for `0 < p ≤ 0.02859` (`0.02859 · 0.97141 = 0.0277726… < 1/36`,
exact root `(3 - 2√2)/6 = 0.028595…`). -/
theorem prob_minCorrection_failure_le_of_polygonCount_three {w : Finset (Edge L) → ℝ} {p : ℝ}
    (noise : IsLocalStochastic w fun _ => p) (hL : 2 ≤ L) (hp0 : 0 < p) (hp : p ≤ 2859 / 100000) :
    2 * 3 * Real.sqrt (p * (1 - p)) < 1 ∧
    ∑ F with F2.indicator F + minCorrection hL (boundary (F2.indicator F)) ∉
        (toricCode L hL).C_Z, w F ≤
      4 / 3 * L ^ 2 * (2 * 3 * Real.sqrt (p * (1 - p))) ^ L /
        (1 - 2 * 3 * Real.sqrt (p * (1 - p))) := by
  have h1 := mul_one_sub_le_of_le hp (by norm_num)
  have hr : 2 * 3 * Real.sqrt (p * (1 - p)) < 1 :=
    two_mul_mul_sqrt_lt_one_of_sq (by norm_num) (by nlinarith) (by nlinarith)
  exact ⟨hr, prob_minCorrection_failure_le_of_polygonCount noise hL hp0 (by linarith) (by norm_num)
    (by positivity) (polygonCountPlane_three hL) hr⟩

end Toric
