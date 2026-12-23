/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.OperationThreshold
import FTQCLean.FT.FowlerCircuit.RealisticThreshold

/-!
# A threshold region for the failure probabilities of gates and measurements

For the surface code circuit of `1009.3686`, Fig. 1, with ancillas that are measured in every round
and never reset, let `p` be the failure probability of a `CNOT` gate, `p_I ≤ 6 p / 5` that of an
idle step and `p_M` that of a measurement and of a preparation. All operations are noisy, including
the preparation of the product state at the start. If

* `460 p + 93 p_I + 100 p_M ≤ 1`,
* `438 p + 37 p_I + 184 p_M ≤ 1`,
* `380 p + 238 p_M ≤ 1`,

then the failure probabilities of the two logical readouts decrease exponentially with the size of
the code. This region contains the points with `p_I = p_M = p ≤ 1.5 · 10⁻³`. It also contains the
points of the two other error models of `1009.3686`: `p_I = 4 p / 5`, `p_M = 8 p / 15` for
`p ≤ 1.7 · 10⁻³`, and `p_I = p / 1000`, `p_M = p / 100` for `p ≤ 2.16 · 10⁻³`. For `p_I = p` the
region in the `(p, p_M)` plane reaches from `(1.8 · 10⁻³, 0)` to `(0, 4.2 · 10⁻³)`.

The second result covers measurements that report the wrong eigenstate and leave the ancilla in the
right one. If the operations fail with probability at most `p ≤ 1.1 · 10⁻³`, and the failures of the
measurements of the ancillas are divided in any way into wrong projections and misreports, then the
failure probabilities decrease exponentially for a decoder that uses the lines over two rounds.

The numerical thresholds of `1009.3686` for the three error models are larger, about `1.1 · 10⁻²` to
`1.4 · 10⁻²`. The bounds proved here are lower bounds.

## Main definitions

* `PlanarCode.regionWeight`, `PlanarCode.regionWeightX`, `PlanarCode.misreadWeight`,
  `PlanarCode.misreadWeightX`: the numbers `y` that give the weights `- log y` of the lines.
* `PlanarCode.OpRates.InRegion`: the threshold region.

## Main results

* `PlanarCode.OpRates.InRegion.prob_wrong_readout_le`,
  `PlanarCode.OpRates.InRegion.prob_wrong_readoutX_le`: the failure probabilities in the region.
* `PlanarCode.OpRates.tendsto_prob_wrong_readout_region`: **the threshold region**.
* `PlanarCode.OpRates.inRegion_standard`, `PlanarCode.OpRates.inRegion_balanced`,
  `PlanarCode.OpRates.inRegion_ionTrap`: the three error models of `1009.3686`.
* `PlanarCode.OpRates.tendsto_prob_wrong_readout_misread`: **the threshold of at least
  `1.1 · 10⁻³` for all divisions of the measurement errors** into wrong projections and misreports.
-/

open Matrix FlatCircuit Finset ParallelSched

namespace PlanarCode

variable {m C T : ℕ}

/-! ### Estimates for the contribution of a line -/

/-- The contribution of a line is at most its tangent in the rate. -/
theorem lineTerm_le_tangent {r y : ℝ} (t : ℝ) (hr : 0 ≤ r) (hy : 0 < y) (ht : 0 < t) :
    lineTerm r y ≤ 1 - 2 / t + (1 + (r / y + y)) / t ^ 2 := by
  unfold lineTerm
  have hb : 0 ≤ r / y + y := by positivity
  generalize r / y + y = b at hb ⊢
  have h : 0 < 1 + b := by linarith
  have h1 : 1 - 2 / t + (1 + b) / t ^ 2 - b / (1 + b) = (t - (1 + b)) ^ 2 / (t ^ 2 * (1 + b)) := by
    field_simp
    ring
  have h2 : 0 ≤ (t - (1 + b)) ^ 2 / (t ^ 2 * (1 + b)) := by positivity
  linarith

/-- An additional line without errors contributes at most the number `z` of its weight. -/
theorem lineTerm_zero_le {z : ℝ} (hz : 0 < z) : lineTerm 0 z ≤ z := by
  unfold lineTerm
  rw [zero_div, zero_add, div_le_iff₀ (by linarith)]
  nlinarith

/-! ### The weights -/

/-- The numbers `y` for the weights of the lines in the graph of the `Z`-checks, close to the square
roots of the rates for `p = p_I = p_M = 1.5 · 10⁻³`. -/
noncomputable def regionWeight : LineKind → Bool → ℝ
  | .h, _ => 13 / 200
  | .v, _ => 9 / 200
  | .s, _ => 7 / 100
  | .hs, _ => 3 / 100
  | .vs, _ => 1 / 25
  | .ds, _ => 3 / 100

/-- The numbers `y` for the weights of the lines in the graph of the `X`-checks. -/
noncomputable def regionWeightX : LineKind → Bool → ℝ
  | .h, _ => 9 / 200
  | .v, _ => 13 / 200
  | .s, _ => 7 / 100
  | .hs, false => 1 / 25
  | .hs, true => 9 / 200
  | .vs, _ => 3 / 100
  | .ds, _ => 3 / 100

/-- The numbers `y` for the weights of the lines in the graph of the `Z`-checks if misreports
occur. -/
noncomputable def misreadWeight : LineKind → Bool → ℝ
  | .h, _ => 11 / 200
  | .v, _ => 7 / 200
  | .s, _ => 3 / 50
  | .hs, _ => 1 / 40
  | .vs, _ => 7 / 200
  | .ds, _ => 1 / 40

/-- The numbers `y` for the weights of the lines in the graph of the `X`-checks if misreports
occur. -/
noncomputable def misreadWeightX : LineKind → Bool → ℝ
  | .h, _ => 7 / 200
  | .v, _ => 11 / 200
  | .s, _ => 3 / 50
  | .hs, false => 7 / 200
  | .hs, true => 1 / 25
  | .vs, _ => 1 / 40
  | .ds, _ => 1 / 40

/-! ### The region -/

/-- **The threshold region.** The number `p` bounds the failure probability of a gate, `i ≤ 6 p / 5`
that of an idle step, and `q` that of a measurement and that of a preparation. A failing measurement
of an ancilla projects into the wrong eigenstate. -/
structure OpRates.InRegion (e : OpRates) (p i q : ℝ) : Prop where
  /-- The gates. -/
  gate_le : e.gate ≤ p
  /-- The idle steps. -/
  idle_le : e.idle ≤ i
  /-- The measurements. -/
  project_le : e.project ≤ q
  /-- The preparations. -/
  prep_le : e.prep ≤ q
  /-- There are no misreports that leave the ancilla unchanged. -/
  misread_eq : e.misread = 0
  /-- The rate of the idle steps is not much larger than that of the gates. -/
  idle_le_gate : i ≤ 6 / 5 * p
  /-- The first side of the region. -/
  side₁ : 460 * p + 93 * i + 100 * q ≤ 1
  /-- The second side of the region. -/
  side₂ : 438 * p + 37 * i + 184 * q ≤ 1
  /-- The third side of the region. -/
  side₃ : 380 * p + 238 * q ≤ 1

theorem zLineRate_nonneg {g i f s : ℝ} (hg : 0 ≤ g) (hi : 0 ≤ i) (hs : 0 ≤ s) (k : LineKind)
    (x : Bool) : 0 ≤ zLineRate g i f s k x := by
  have h1 : 0 ≤ max (16 / 15 * g + 2 / 3 * i) f := le_max_of_le_left (by positivity)
  have h2 : 0 ≤ max (4 / 15 * g + 2 / 3 * i) f := le_max_of_le_left (by positivity)
  cases k <;> cases x <;> simp only [zLineRate] <;> positivity

theorem xLineRate_nonneg {g i f s : ℝ} (hg : 0 ≤ g) (hi : 0 ≤ i) (hs : 0 ≤ s) (k : LineKind)
    (x : Bool) : 0 ≤ xLineRate g i f s k x := by
  have h1 : 0 ≤ max (16 / 15 * g + 2 / 3 * i) f := le_max_of_le_left (by positivity)
  have h2 : 0 ≤ max (4 / 15 * g + 2 / 3 * i) f := le_max_of_le_left (by positivity)
  cases k <;> cases x <;> simp only [xLineRate] <;> positivity

section Region

variable {p i q : ℝ}

/-- The condition for the graph of the `Z`-checks in the threshold region. -/
theorem isAdmissibleFull_region (hp : 0 ≤ p) (hi : 0 ≤ i) (hq : 0 ≤ q) (h0 : i ≤ 6 / 5 * p)
    (h1 : 460 * p + 93 * i + 100 * q ≤ 1) (h2 : 438 * p + 37 * i + 184 * q ≤ 1)
    (h3 : 380 * p + 238 * q ≤ 1) :
    IsAdmissibleFull (zLineRate p i q (2 * q)) regionWeight 0 (1 / 10 ^ 6) (999 / 1000) := by
  have hR := zLineRate_nonneg (f := q) hp hi (by linarith : 0 ≤ 2 * q)
  have hz := lineTerm_zero_le (z := 1 / 10 ^ 6) (by norm_num)
  have hy : ∀ k x, 0 < regionWeight k x := by
    intro k x; cases k <;> norm_num [regionWeight]
  refine ⟨hy, ?_, by norm_num, hR, le_rfl, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro k x; cases k <;> norm_num [regionWeight]
  · intro k x
    rcases max_cases (16 / 15 * p + 2 / 3 * i) q with ⟨a, _⟩ | ⟨a, _⟩ <;>
      rcases max_cases (4 / 15 * p + 2 / 3 * i) q with ⟨b, _⟩ | ⟨b, _⟩ <;>
      cases k <;> cases x <;> simp only [zLineRate, regionWeight, a, b] <;> linarith
  · have t1 := lineTerm_le_tangent (113 / 100) (hR .h false) (hy .h false) (by norm_num)
    have t2 := lineTerm_le_tangent (109 / 100) (hR .v false) (hy .v false) (by norm_num)
    have t3 := lineTerm_le_tangent (57 / 50) (hR .s false) (hy .s false) (by norm_num)
    have t4 := lineTerm_le_tangent (53 / 50) (hR .hs false) (hy .hs false) (by norm_num)
    have t5 := lineTerm_le_tangent (27 / 25) (hR .vs false) (hy .vs false) (by norm_num)
    have t6 := lineTerm_le_tangent (53 / 50) (hR .ds false) (hy .ds false) (by norm_num)
    unfold bulkSum
    simp only [zLineRate, regionWeight] at t1 t2 t3 t4 t5 t6 ⊢
    rcases max_cases (16 / 15 * p + 2 / 3 * i) q with ⟨a, _⟩ | ⟨a, _⟩ <;>
      rcases max_cases (4 / 15 * p + 2 / 3 * i) q with ⟨b, _⟩ | ⟨b, _⟩ <;>
      rw [a] at t1 ⊢ <;> rw [b] at t2 ⊢ <;> norm_num at t1 t2 t3 t4 t5 t6 hz ⊢ <;> linarith
  · have t1 := lineTerm_le_tangent (113 / 100) (hR .h true) (hy .h true) (by norm_num)
    have t2 := lineTerm_le_tangent (109 / 100) (hR .v false) (hy .v false) (by norm_num)
    have t3 := lineTerm_le_tangent (57 / 50) (hR .s true) (hy .s true) (by norm_num)
    have t4 := lineTerm_le_tangent (53 / 50) (hR .hs true) (hy .hs true) (by norm_num)
    have t5 := lineTerm_le_tangent (27 / 25) (hR .vs false) (hy .vs false) (by norm_num)
    have t6 := lineTerm_le_tangent (53 / 50) (hR .ds false) (hy .ds false) (by norm_num)
    unfold edgeSum
    simp only [zLineRate, regionWeight] at t1 t2 t3 t4 t5 t6 ⊢
    rcases max_cases (4 / 15 * p + 2 / 3 * i) q with ⟨b, _⟩ | ⟨b, _⟩ <;>
      rw [b] at t1 t2 ⊢ <;> norm_num at t1 t2 t3 t4 t5 t6 hz ⊢ <;> linarith

/-- The condition for the graph of the `X`-checks in the threshold region. -/
theorem isAdmissibleFull_regionX (hp : 0 ≤ p) (hi : 0 ≤ i) (hq : 0 ≤ q) (h0 : i ≤ 6 / 5 * p)
    (h1 : 460 * p + 93 * i + 100 * q ≤ 1) (h2 : 438 * p + 37 * i + 184 * q ≤ 1)
    (h3 : 380 * p + 238 * q ≤ 1) :
    IsAdmissibleFull (xLineRate p i q (2 * q)) regionWeightX 0 (1 / 10 ^ 6) (999 / 1000) := by
  have hR := xLineRate_nonneg (f := q) hp hi (by linarith : 0 ≤ 2 * q)
  have hz := lineTerm_zero_le (z := 1 / 10 ^ 6) (by norm_num)
  have hy : ∀ k x, 0 < regionWeightX k x := by
    intro k x; cases k <;> cases x <;> norm_num [regionWeightX]
  refine ⟨hy, ?_, by norm_num, hR, le_rfl, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro k x; cases k <;> cases x <;> norm_num [regionWeightX]
  · intro k x
    rcases max_cases (16 / 15 * p + 2 / 3 * i) q with ⟨a, _⟩ | ⟨a, _⟩ <;>
      rcases max_cases (4 / 15 * p + 2 / 3 * i) q with ⟨b, _⟩ | ⟨b, _⟩ <;>
      cases k <;> cases x <;> simp only [xLineRate, regionWeightX, a, b] <;> linarith
  · have t1 := lineTerm_le_tangent (109 / 100) (hR .h false) (hy .h false) (by norm_num)
    have t2 := lineTerm_le_tangent (113 / 100) (hR .v false) (hy .v false) (by norm_num)
    have t3 := lineTerm_le_tangent (57 / 50) (hR .s false) (hy .s false) (by norm_num)
    have t4 := lineTerm_le_tangent (27 / 25) (hR .hs false) (hy .hs false) (by norm_num)
    have t5 := lineTerm_le_tangent (53 / 50) (hR .vs false) (hy .vs false) (by norm_num)
    have t6 := lineTerm_le_tangent (53 / 50) (hR .ds false) (hy .ds false) (by norm_num)
    unfold bulkSum
    simp only [xLineRate, regionWeightX] at t1 t2 t3 t4 t5 t6 ⊢
    rcases max_cases (16 / 15 * p + 2 / 3 * i) q with ⟨a, _⟩ | ⟨a, _⟩ <;>
      rcases max_cases (4 / 15 * p + 2 / 3 * i) q with ⟨b, _⟩ | ⟨b, _⟩ <;>
      rw [a] at t2 ⊢ <;> rw [b] at t1 ⊢ <;> norm_num at t1 t2 t3 t4 t5 t6 hz ⊢ <;> linarith
  · have t1 := lineTerm_le_tangent (109 / 100) (hR .h true) (hy .h true) (by norm_num)
    have t2 := lineTerm_le_tangent (113 / 100) (hR .v false) (hy .v false) (by norm_num)
    have t3 := lineTerm_le_tangent (57 / 50) (hR .s true) (hy .s true) (by norm_num)
    have t4 := lineTerm_le_tangent (109 / 100) (hR .hs true) (hy .hs true) (by norm_num)
    have t5 := lineTerm_le_tangent (53 / 50) (hR .vs false) (hy .vs false) (by norm_num)
    have t6 := lineTerm_le_tangent (53 / 50) (hR .ds false) (hy .ds false) (by norm_num)
    unfold edgeSum
    simp only [xLineRate, regionWeightX] at t1 t2 t3 t4 t5 t6 ⊢
    rcases max_cases (16 / 15 * p + 2 / 3 * i) q with ⟨a, _⟩ | ⟨a, _⟩ <;>
      rcases max_cases (4 / 15 * p + 2 / 3 * i) q with ⟨b, _⟩ | ⟨b, _⟩ <;>
      rw [a] at t2 ⊢ <;> rw [b] at t1 ⊢ <;> norm_num at t1 t2 t3 t4 t5 t6 hz ⊢ <;> linarith

end Region

/-- The condition for the graph of the `Z`-checks if every operation fails with probability at most
`1.1 · 10⁻³`, with lines over two rounds. -/
theorem isAdmissibleFull_misread :
    IsAdmissibleFull (zLineRate (11 / 10000) (11 / 10000) (11 / 10000) (22 / 10000)) misreadWeight
      (11 / 10000) (7 / 200) (493 / 500) := by
  have a : max (16 / 15 * (11 / 10000) + 2 / 3 * (11 / 10000)) (11 / 10000 : ℝ) =
      16 / 15 * (11 / 10000) + 2 / 3 * (11 / 10000) := max_eq_left (by norm_num)
  have b : max (4 / 15 * (11 / 10000) + 2 / 3 * (11 / 10000)) (11 / 10000 : ℝ) =
      11 / 10000 := max_eq_right (by norm_num)
  refine ⟨?_, ?_, by norm_num, zLineRate_nonneg (by norm_num) (by norm_num) (by norm_num),
    by norm_num, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro k x; cases k <;> norm_num [misreadWeight]
  · intro k x; cases k <;> norm_num [misreadWeight]
  · intro k x
    cases k <;> cases x <;> simp only [zLineRate, misreadWeight, a, b] <;> norm_num
  · simp only [bulkSum, zLineRate, misreadWeight, a, b, lineTerm]
    norm_num
  · simp only [edgeSum, zLineRate, misreadWeight, b, lineTerm]
    norm_num

/-- The condition for the graph of the `X`-checks if every operation fails with probability at most
`1.1 · 10⁻³`, with lines over two rounds. -/
theorem isAdmissibleFull_misreadX :
    IsAdmissibleFull (xLineRate (11 / 10000) (11 / 10000) (11 / 10000) (22 / 10000)) misreadWeightX
      (11 / 10000) (7 / 200) (493 / 500) := by
  have a : max (16 / 15 * (11 / 10000) + 2 / 3 * (11 / 10000)) (11 / 10000 : ℝ) =
      16 / 15 * (11 / 10000) + 2 / 3 * (11 / 10000) := max_eq_left (by norm_num)
  have b : max (4 / 15 * (11 / 10000) + 2 / 3 * (11 / 10000)) (11 / 10000 : ℝ) =
      11 / 10000 := max_eq_right (by norm_num)
  refine ⟨?_, ?_, by norm_num, xLineRate_nonneg (by norm_num) (by norm_num) (by norm_num),
    by norm_num, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro k x; cases k <;> cases x <;> norm_num [misreadWeightX]
  · intro k x; cases k <;> cases x <;> norm_num [misreadWeightX]
  · intro k x
    cases k <;> cases x <;> simp only [xLineRate, misreadWeightX, a, b] <;> norm_num
  · simp only [bulkSum, xLineRate, misreadWeightX, a, b, lineTerm]
    norm_num
  · simp only [edgeSum, xLineRate, misreadWeightX, a, b, lineTerm]
    norm_num

namespace OpRates

variable {e : OpRates} {p i q : ℝ}

/-! ### The three error models of `1009.3686` -/

/-- The standard error model: all operations fail with probability `p ≤ 1.5 · 10⁻³`. -/
theorem inRegion_standard {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 3 / 2000) :
    (⟨p, p, p, 0, p⟩ : OpRates).InRegion p p p :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, rfl, by linarith, by linarith, by linarith, by linarith⟩

/-- The balanced error model, `p_I = 4 p / 5` and `p_M = 2 p_I / 3`, for `p ≤ 1.7 · 10⁻³`. -/
theorem inRegion_balanced {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 17 / 10000) :
    (⟨p, 4 / 5 * p, 8 / 15 * p, 0, 8 / 15 * p⟩ : OpRates).InRegion p (4 / 5 * p) (8 / 15 * p) :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, rfl, by linarith, by linarith, by linarith, by linarith⟩

/-- The error model for ion traps, `p_I = p / 1000` and `p_M = p / 100`, for
`p ≤ 2.16 · 10⁻³`. -/
theorem inRegion_ionTrap {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 27 / 12500) :
    (⟨p, p / 1000, p / 100, 0, p / 100⟩ : OpRates).InRegion p (p / 1000) (p / 100) :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, rfl, by linarith, by linarith, by linarith, by linarith⟩

/-- **The region in the `(p, p_M)` plane** for idle steps that fail with the same probability as the
gates. -/
theorem inRegion_plane {p q : ℝ} (hp0 : 0 ≤ p) (h1 : 553 * p + 100 * q ≤ 1)
    (h2 : 475 * p + 184 * q ≤ 1) (h3 : 380 * p + 238 * q ≤ 1) :
    (⟨p, p, q, 0, q⟩ : OpRates).InRegion p p q :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, rfl, by linarith, by linarith, by linarith, h3⟩

/-! ### The failure probabilities -/

variable (O : Serialization (Data m C) (XCheck m C) (ZCheck m C) T)
variable {ψ : (QubitR m C → F2) → ℂ}

theorem InRegion.isBounded (h : e.InRegion p i q) : e.IsBounded p i q (2 * q) 0 :=
  ⟨h.gate_le, h.idle_le, by linarith [h.project_le, h.misread_eq], h.prep_le,
    by linarith [h.project_le, h.prep_le], h.misread_eq.le⟩

/-- **The failure probability of the logical `Z` readout in the threshold region.** -/
theorem InRegion.prob_wrong_readout_le (h : e.InRegion p i q) (hm : 1 ≤ m) (he : e.IsValid)
    {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsLeastWeightMatching ends vtx (lineCost regionWeight) dec)
    (hψ : ψ ∈ (productState m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity ends IsLeft (dec x.1) ≠ 0, e.outcomeLaw O ψ x ≤
      32000 * ((m + 1) * (T + 1)) * (999 / 1000) ^ (C + 1) := by
  refine (prob_wrong_readout_of_misread_eq_zero_le O hm he h.isBounded h.idle_le_gate
    (isAdmissibleFull_region (he.gate_nonneg.trans h.gate_le) (he.idle_nonneg.trans h.idle_le)
      (he.prep_nonneg.trans h.prep_le) h.idle_le_gate h.side₁ h.side₂ h.side₃)
    (fun x => by norm_num [regionWeight]) hdec hψ hnorm).trans_eq ?_
  ring

/-- **The failure probability of the logical `X` readout in the threshold region.** -/
theorem InRegion.prob_wrong_readoutX_le (h : e.InRegion p i q) (hC : 1 ≤ C) (he : e.IsValid)
    {dec : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)}
    (hdec : Fowler.IsLeastWeightMatching endsX vtxX (lineCost regionWeightX) dec)
    (hψ : ψ ∈ (productStateX m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity endsX IsLeft (dec x.1) ≠ 0, e.outcomeLawX O ψ x ≤
      32000 * ((C + 1) * (T + 1)) * (999 / 1000) ^ (m + 1) := by
  refine (prob_wrong_readoutX_of_misread_eq_zero_le O hC he h.isBounded h.idle_le_gate
    (isAdmissibleFull_regionX (he.gate_nonneg.trans h.gate_le) (he.idle_nonneg.trans h.idle_le)
      (he.prep_nonneg.trans h.prep_le) h.idle_le_gate h.side₁ h.side₂ h.side₃)
    (fun x => by norm_num [regionWeightX]) hdec hψ hnorm).trans_eq ?_
  ring

/-- **The threshold region of the surface code.** The circuit of `1009.3686`, Fig. 1, starts in a
product state and runs with ancillas that are measured in every round and never reset. Every
operation is noisy: the gates, the idle steps, the measurements and the preparations. If their
failure probabilities are in the region `InRegion`, then the probability that the corrected logical
`Z` readout is wrong and the probability that the corrected logical `X` readout is wrong, each for
its input state and its final measurement, tend to zero with the size of the code. The number of
rounds grows with the size. -/
theorem tendsto_prob_wrong_readout_region (h : e.InRegion p i q) (he : e.IsValid)
    (O : ∀ n, Serialization (Data (n + 1) (n + 1)) (XCheck (n + 1) (n + 1))
      (ZCheck (n + 1) (n + 1)) (n + 1))
    (dec : ∀ n, (Fin (n + 1 + 1) × ZCheck (n + 1) (n + 1) → F2) →
      Finset (Line (n + 1) (n + 1) (n + 1)))
    (hdec : ∀ n, Fowler.IsLeastWeightMatching ends vtx (lineCost regionWeight) (dec n))
    (decX : ∀ n, (Fin (n + 1 + 1) × XCheck (n + 1) (n + 1) → F2) →
      Finset (Line (n + 1) (n + 1) (n + 1)))
    (hdecX : ∀ n, Fowler.IsLeastWeightMatching endsX vtxX (lineCost regionWeightX) (decX n))
    (ψ φ : ∀ n, (QubitR (n + 1) (n + 1) → F2) → ℂ)
    (hψ : ∀ n, ψ n ∈ (productState (n + 1) (n + 1)).codeSpace ∧ star (ψ n) ⬝ᵥ ψ n = 1)
    (hφ : ∀ n, φ n ∈ (productStateX (n + 1) (n + 1)).codeSpace ∧ star (φ n) ⬝ᵥ φ n = 1) :
    Filter.Tendsto (fun n =>
      ∑ x with x.2 () + Fowler.leftParity ends IsLeft (dec n x.1) ≠ 0,
          e.outcomeLaw (O n) (ψ n) x +
        ∑ x with x.2 () + Fowler.leftParity endsX IsLeft (decX n x.1) ≠ 0,
          e.outcomeLawX (O n) (φ n) x)
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n => ?_) (fun n => ?_)
    (tendsto_bound (G := 999 / 1000) (by norm_num) (by norm_num) 32000)
  · exact add_nonneg
      (prob_wrong_readout_nonneg (O n) he (fun d => Fowler.leftParity ends IsLeft (dec n d))
        (hψ n).1 (hψ n).2)
      (prob_wrong_readoutX_nonneg (O n) he (fun d => Fowler.leftParity endsX IsLeft (decX n d))
        (hφ n).1 (hφ n).2)
  · refine (add_le_add
      (h.prob_wrong_readout_le (O n) (Nat.succ_pos n) he (hdec n) (hψ n).1 (hψ n).2)
      (h.prob_wrong_readoutX_le (O n) (Nat.succ_pos n) he (hdecX n) (hφ n).1
        (hφ n).2)).trans_eq ?_
    ring

/-! ### Misreported measurements -/

theorem isBounded_misread (hg : e.gate ≤ 11 / 10000) (hi : e.idle ≤ 11 / 10000)
    (hM : e.project + e.misread ≤ 11 / 10000) (hP : e.prep ≤ 11 / 10000) (he : e.IsValid) :
    e.IsBounded (11 / 10000) (11 / 10000) (11 / 10000) (22 / 10000) (11 / 10000) :=
  ⟨hg, hi, hM, hP, by linarith [he.misread_nonneg], by linarith [he.project_nonneg]⟩

/-- **The failure probability of the logical `Z` readout with misreported measurements.** All
operations fail with probability at most `1.1 · 10⁻³`, and the failures of the measurements of the
ancillas are divided in any way into wrong projections and misreports. -/
theorem prob_wrong_readout_misread_le (hg : e.gate ≤ 11 / 10000) (hi : e.idle ≤ 11 / 10000)
    (hM : e.project + e.misread ≤ 11 / 10000) (hP : e.prep ≤ 11 / 10000) (he : e.IsValid)
    (hm : 1 ≤ m) {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (FullLine m C T)}
    (hdec : Fowler.IsLeastWeightMatching (fullEnds ends) vtx (fullCost misreadWeight (7 / 200)) dec)
    (hψ : ψ ∈ (productState m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity (fullEnds ends) IsLeft (dec x.1) ≠ 0,
        e.outcomeLaw O ψ x ≤
      16000 / 7 * ((m + 1) * (T + 1)) * (493 / 500) ^ (C + 1) := by
  refine (prob_wrong_readout_le O hm he (isBounded_misread hg hi hM hP he) (by norm_num)
    isAdmissibleFull_misread hdec hψ hnorm).trans_eq ?_
  ring

/-- **The failure probability of the logical `X` readout with misreported measurements.** -/
theorem prob_wrong_readoutX_misread_le (hg : e.gate ≤ 11 / 10000) (hi : e.idle ≤ 11 / 10000)
    (hM : e.project + e.misread ≤ 11 / 10000) (hP : e.prep ≤ 11 / 10000) (he : e.IsValid)
    (hC : 1 ≤ C) {dec : (Fin (T + 1) × XCheck m C → F2) → Finset (FullLine C m T)}
    (hdec : Fowler.IsLeastWeightMatching (fullEnds endsX) vtxX
      (fullCost misreadWeightX (7 / 200)) dec)
    (hψ : ψ ∈ (productStateX m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity (fullEnds endsX) IsLeft (dec x.1) ≠ 0,
        e.outcomeLawX O ψ x ≤
      16000 / 7 * ((C + 1) * (T + 1)) * (493 / 500) ^ (m + 1) := by
  refine (prob_wrong_readoutX_le O hC he (isBounded_misread hg hi hM hP he) (by norm_num)
    isAdmissibleFull_misreadX hdec hψ hnorm).trans_eq ?_
  ring

/-- **The surface code has a threshold of at least `1.1 · 10⁻³` with misreported measurements.** The
gates, the idle steps, the measurements and the preparations fail with probability at most
`1.1 · 10⁻³`. A failing measurement of an ancilla reports the wrong eigenstate and leaves the
ancilla either in this eigenstate or in the right one, with any two probabilities. The probabilities
that the two corrected logical readouts are wrong tend to zero with the size of the code. -/
theorem tendsto_prob_wrong_readout_misread (hg : e.gate ≤ 11 / 10000) (hi : e.idle ≤ 11 / 10000)
    (hM : e.project + e.misread ≤ 11 / 10000) (hP : e.prep ≤ 11 / 10000) (he : e.IsValid)
    (O : ∀ n, Serialization (Data (n + 1) (n + 1)) (XCheck (n + 1) (n + 1))
      (ZCheck (n + 1) (n + 1)) (n + 1))
    (dec : ∀ n, (Fin (n + 1 + 1) × ZCheck (n + 1) (n + 1) → F2) →
      Finset (FullLine (n + 1) (n + 1) (n + 1)))
    (hdec : ∀ n, Fowler.IsLeastWeightMatching (fullEnds ends) vtx
      (fullCost misreadWeight (7 / 200)) (dec n))
    (decX : ∀ n, (Fin (n + 1 + 1) × XCheck (n + 1) (n + 1) → F2) →
      Finset (FullLine (n + 1) (n + 1) (n + 1)))
    (hdecX : ∀ n, Fowler.IsLeastWeightMatching (fullEnds endsX) vtxX
      (fullCost misreadWeightX (7 / 200)) (decX n))
    (ψ φ : ∀ n, (QubitR (n + 1) (n + 1) → F2) → ℂ)
    (hψ : ∀ n, ψ n ∈ (productState (n + 1) (n + 1)).codeSpace ∧ star (ψ n) ⬝ᵥ ψ n = 1)
    (hφ : ∀ n, φ n ∈ (productStateX (n + 1) (n + 1)).codeSpace ∧ star (φ n) ⬝ᵥ φ n = 1) :
    Filter.Tendsto (fun n =>
      ∑ x with x.2 () + Fowler.leftParity (fullEnds ends) IsLeft (dec n x.1) ≠ 0,
          e.outcomeLaw (O n) (ψ n) x +
        ∑ x with x.2 () + Fowler.leftParity (fullEnds endsX) IsLeft (decX n x.1) ≠ 0,
          e.outcomeLawX (O n) (φ n) x)
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n => ?_) (fun n => ?_)
    (tendsto_bound (G := 493 / 500) (by norm_num) (by norm_num) (16000 / 7))
  · exact add_nonneg
      (prob_wrong_readout_nonneg (O n) he
        (fun d => Fowler.leftParity (fullEnds ends) IsLeft (dec n d)) (hψ n).1 (hψ n).2)
      (prob_wrong_readoutX_nonneg (O n) he
        (fun d => Fowler.leftParity (fullEnds endsX) IsLeft (decX n d)) (hφ n).1 (hφ n).2)
  · refine (add_le_add
      (prob_wrong_readout_misread_le (O n) hg hi hM hP he (Nat.succ_pos n) (hdec n) (hψ n).1
        (hψ n).2)
      (prob_wrong_readoutX_misread_le (O n) hg hi hM hP he (Nat.succ_pos n) (hdecX n) (hφ n).1
        (hφ n).2)).trans_eq ?_
    ring

end OpRates

end PlanarCode
