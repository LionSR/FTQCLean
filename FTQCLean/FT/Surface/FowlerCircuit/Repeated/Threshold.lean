/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.MinWeightMatching
import FTQCLean.FT.Surface.FowlerCircuit.Repeated.Lines

/-!
# Thresholds for the circuit with repeated measurements

The surface code circuit of `1009.3686`, Fig. 1, measures its ancillas in every round and never
resets them. Let `p` be the failure probability of a `CNOT` gate, `p_I ≤ 6 p / 5` that of a waiting
qubit and `p_M` that of a measurement and of a preparation. If

* `460 p + 93 p_I + 100 p_M ≤ 1`,
* `438 p + 37 p_I + 184 p_M ≤ 1`,
* `380 p + 238 p_M ≤ 1`,

then the output of the quantum circuit with a matching decoder is exponentially close to the
noiseless output, in both bases. This region contains the points with `p_I = p_M = p ≤ 1.5 · 10⁻³`.
It also contains the points of the two other error models of `1009.3686`: `p_I = 4 p / 5`,
`p_M = 8 p / 15` for `p ≤ 1.7 · 10⁻³`, and `p_I = p / 1000`, `p_M = p / 100` for
`p ≤ 2.16 · 10⁻³`. For `p_I = p` the region in the `(p, p_M)` plane reaches from
`(1.8 · 10⁻³, 0)` to `(0, 4.2 · 10⁻³)`.

A measurement can also project on the right eigenstate and report the wrong one. If the operations
fail with probability at most `1.1 · 10⁻³`, and the failures of the measurements are divided in any
way into wrong projections and wrong reports, then the same holds for a decoder that uses the lines
between checks two rounds apart.

The numerical thresholds of `1009.3686` for the three error models are larger, about `1.1 · 10⁻²` to
`1.4 · 10⁻²`. The bounds proved here are lower bounds.

## Main definitions

* `repeatedLaw e S dec`: the law of the corrected logical operator of the noisy circuit.
* `IsWeightedMatching`: decoders of least cost for weights by the kinds of the lines.
* `IsAdmissible r y ρ`: the numerical conditions for the rates `r` and the weights `-log y`.
* `OpRates.InRegion`: the threshold region.

## Main statements

* `tvDist_repeatedLaw_le_of_isAdmissible`: the bound for admissible weights.
* `OpRates.InRegion.tvDist_repeatedLaw_le`, `OpRates.InRegion.tendsto_tvDist_repeatedLaw`: **the
  threshold region**.
* `OpRates.inRegion_standard`, `OpRates.inRegion_balanced`, `OpRates.inRegion_ionTrap`: the three
  error models of `1009.3686`.
* `tvDist_repeatedLaw_le_of_misreport`, `tendsto_tvDist_repeatedLaw_of_misreport`: **the
  threshold of at least `1.1 · 10⁻³` for all divisions of the measurement errors**.
-/

open Finset Matrix ComposableFT

namespace FowlerCircuit

variable {b : CheckBasis} {m T : ℕ} {e : OpRates} {S : Finset (RepeatedReport b m T)}

/-! ### The output of the quantum circuit -/

/-- **The law of the corrected logical operator** of the memory experiment in the basis `b`, with
the failure probabilities `e` and wrong reports of the measurements in `S`. -/
noncomputable def repeatedLaw (e : OpRates) (S : Finset (RepeatedReport b m T))
    (dec : Decoder (repeatedProblem b m T S)) : OptionOutLaw (Fin 1 → F2) :=
  mixedDecodedOutLaw (repeatedCircuit b m T).flat (repeatedDetectors b m T)
    ((repeatedCircuit b m T).reportModel S) dec 0 (repeatedInput b m) (repeatedNoise e S)

/-- The output law of the noisy circuit is within the failure probability of the decoder of the
noiseless output. -/
theorem tvDist_repeatedLaw_le (he : e.IsValid) {dec : Decoder (repeatedProblem b m T S)}
    (hdec : dec.IsConsistent) :
    tvDist (repeatedLaw e S dec) (pointDistOn (some 0)) ≤ failProb dec (repeatedNoise e S) :=
  tvDist_mixedDecodedOutLaw_le_of_det _ _ _ hdec _ 0 0 repeated_cleanDetObsProb_eq
    (isLocalStochastic_repeatedNoise he).nonneg (isLocalStochastic_repeatedNoise he).sum_eq_one

/-! ### Admissible weights -/

/-- **Weighted matching**: a decoder of least cost, where a line of kind `k` costs `-log (y k s)`.
The number `s` says whether the line lies in the first or last row. -/
def IsWeightedMatching (y : LineKind → Bool → ℝ) (dec : Decoder (repeatedProblem b m T S)) : Prop :=
  dec.IsMinCost ((repeatedGraph b m T S).linkCost (lineVal b m y))

/-- Such decoders exist. -/
theorem exists_isWeightedMatching (y : LineKind → Bool → ℝ) :
    ∃ dec : Decoder (repeatedProblem b m T S), IsWeightedMatching y dec :=
  ⟨_, (repeatedProblem b m T S).isMinCost_minCostDecoder _⟩

/-- **The numerical conditions** for the rates `r` and the weights `-log y` of the lines, with decay
rate `ρ`. The contribution of a line is `c / (1 + c)` with `c = r / y + y`. -/
structure IsAdmissible (r y : LineKind → Bool → ℝ) (ρ : ℝ) : Prop where
  /-- The numbers `y` are not negative. -/
  nonneg : ∀ k s, 0 ≤ y k s
  /-- The costs `-log y` are not negative. -/
  le_one : ∀ k s, y k s ≤ 1
  /-- The costs are finite, except for the long lines. -/
  pos : ∀ k s, k ≠ .long → 0 < y k s
  /-- The decay rate is positive. -/
  rho_pos : 0 < ρ
  /-- The decay rate is less than one. -/
  rho_lt : ρ < 1
  /-- The factor of a single line. -/
  factor_le : ∀ k s, r k s / y k s + y k s ≤ ρ / 4
  /-- The sum over the lines at a vertex inside the patch. -/
  bulk : bulkSum (fun k s => (r k s / y k s + y k s) / (1 + (r k s / y k s + y k s))) ≤ ρ
  /-- The sum over the lines at a vertex in the first or last row. -/
  side : sideSum (fun k s => (r k s / y k s + y k s) / (1 + (r k s / y k s + y k s))) ≤ ρ

/-- **The bound for admissible weights**: the output of the noisy circuit with a weighted matching
decoder is within `5 (T + 2) d ρ ^ d / (1 - ρ)` of the noiseless output, with `d = m + 1`. The long
lines need a finite cost if there are wrong reports. -/
theorem tvDist_repeatedLaw_le_of_isAdmissible (he : e.IsValid) {g i f s q : ℝ}
    (hb : e.IsBounded g i f s q) (hm : 1 ≤ m) {y : LineKind → Bool → ℝ} {ρ : ℝ}
    (hy : IsAdmissible (repeatedRates b g i f s q) y ρ) (hlong : (∀ s, 0 < y .long s) ∨ S = ∅)
    {dec : Decoder (repeatedProblem b m T S)} (hdec : IsWeightedMatching y dec) :
    tvDist (repeatedLaw e S dec) (pointDistOn (some 0)) ≤
      5 * (T + 2) * (m + 1) * ρ ^ (m + 1) / (1 - ρ) := by
  have hs0 : 0 ≤ s := by linarith [he.project_nonneg, he.misread_nonneg, he.prep_nonneg, hb.time_le]
  refine (tvDist_repeatedLaw_le he hdec.1).trans
    (isPatchGraph_repeatedGraph.failProb_le_of_weights' (isLocalStochastic_repeatedNoise he)
      (repeatedRates_nonneg (he.gate_nonneg.trans hb.gate_le) (he.idle_nonneg.trans hb.idle_le) hs0
        (he.misread_nonneg.trans hb.misread_le))
      hy.nonneg hy.le_one hy.pos ?_ (repeatedRate_le he hb hm) hy.rho_pos hy.rho_lt hy.factor_le
      hy.bulk hy.side hdec)
  rcases hlong with h | rfl
  · exact Or.inl h
  · exact Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph

/-! ### The region -/

/-- The contribution of a line is at most its tangent in the rate. -/
theorem lineTerm_le_tangent {r y : ℝ} (t : ℝ) (hr : 0 ≤ r) (hy : 0 < y) (ht : 0 < t) :
    (r / y + y) / (1 + (r / y + y)) ≤ 1 - 2 / t + (1 + (r / y + y)) / t ^ 2 := by
  have hb : 0 ≤ r / y + y := by positivity
  generalize r / y + y = b at hb ⊢
  have h : 0 < 1 + b := by linarith
  have h1 : 1 - 2 / t + (1 + b) / t ^ 2 - b / (1 + b) = (t - (1 + b)) ^ 2 / (t ^ 2 * (1 + b)) := by
    field_simp
    ring
  have h2 : 0 ≤ (t - (1 + b)) ^ 2 / (t ^ 2 * (1 + b)) := by positivity
  linarith

/-- The numbers `y` for the weights of the lines in the region, close to the square roots of the
rates for `p = p_I = p_M = 1.5 · 10⁻³`. There are no long lines. -/
noncomputable def regionWeight (b : CheckBasis) : LineKind → Bool → ℝ
  | .h, _ => match b with | .Z => 13 / 200 | .X => 9 / 200
  | .v, _ => match b with | .Z => 9 / 200 | .X => 13 / 200
  | .s, _ => 7 / 100
  | .hs, side => match b with | .Z => 3 / 100 | .X => if side then 9 / 200 else 1 / 25
  | .vs, _ => match b with | .Z => 1 / 25 | .X => 3 / 100
  | .ds, _ => 3 / 100
  | .long, _ => 0

/-- **The threshold region.** The number `p` bounds the failure probability of a gate, `i ≤ 6 p / 5`
that of a waiting qubit, and `q` that of a measurement and that of a preparation. A failing
measurement projects on the wrong eigenstate. -/
structure OpRates.InRegion (e : OpRates) (p i q : ℝ) : Prop where
  /-- The gates. -/
  gate_le : e.gate ≤ p
  /-- The waiting qubits. -/
  idle_le : e.idle ≤ i
  /-- The measurements. -/
  project_le : e.project ≤ q
  /-- The preparations. -/
  prep_le : e.prep ≤ q
  /-- There are no wrong reports. -/
  misread_eq : e.misread = 0
  /-- The rate of the waiting qubits is not much larger than that of the gates. -/
  idle_le_gate : i ≤ 6 / 5 * p
  /-- The first side of the region. -/
  side₁ : 460 * p + 93 * i + 100 * q ≤ 1
  /-- The second side of the region. -/
  side₂ : 438 * p + 37 * i + 184 * q ≤ 1
  /-- The third side of the region. -/
  side₃ : 380 * p + 238 * q ≤ 1

theorem regionWeight_pos {k : LineKind} (hk : k ≠ .long) (s : Bool) : 0 < regionWeight b k s := by
  cases k <;> cases s <;> cases b <;> first | exact absurd rfl hk | norm_num [regionWeight]

section Region

variable {p i q : ℝ}

/-- The two maxima in the rates, one of two numbers each. -/
theorem exists_max_eq (x y : ℝ) : ∃ A, max x y = A ∧ (A = x ∨ A = y) :=
  ⟨_, rfl, max_choice x y⟩

theorem bulkSum_region_le (hp : 0 ≤ p) (hi : 0 ≤ i) (hq : 0 ≤ q)
    (h1 : 460 * p + 93 * i + 100 * q ≤ 1) (h2 : 438 * p + 37 * i + 184 * q ≤ 1)
    (h3 : 380 * p + 238 * q ≤ 1) :
    bulkSum (fun k s => (repeatedRates b p i q (2 * q) 0 k s / regionWeight b k s +
      regionWeight b k s) / (1 + (repeatedRates b p i q (2 * q) 0 k s / regionWeight b k s +
        regionWeight b k s))) ≤ 999 / 1000 := by
  have hR := repeatedRates_nonneg (b := b) (f := q) hp hi (by linarith : 0 ≤ 2 * q) le_rfl
  have t (k : LineKind) (hk : k ≠ .long) (t : ℝ) (ht : 0 < t) :=
    lineTerm_le_tangent t (hR k false) (regionWeight_pos (b := b) hk false) ht
  have t3 := t .s nofun (57 / 50) (by norm_num)
  have t6 := t .ds nofun (53 / 50) (by norm_num)
  obtain ⟨A, hA, hA'⟩ := exists_max_eq (16 / 15 * p + 2 / 3 * i) q
  obtain ⟨B, hB, hB'⟩ := exists_max_eq (4 / 15 * p + 2 / 3 * i) q
  cases b
  · have t1 := t .h nofun (109 / 100) (by norm_num)
    have t2 := t .v nofun (113 / 100) (by norm_num)
    have t4 := t .hs nofun (27 / 25) (by norm_num)
    have t5 := t .vs nofun (53 / 50) (by norm_num)
    clear t hR
    simp only [bulkSum, repeatedRates, regionWeight, hA, hB, Bool.false_eq_true, ite_false]
      at t1 t2 t3 t4 t5 t6 ⊢
    norm_num at t1 t2 t3 t4 t5 t6 ⊢
    rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl <;> linarith
  · have t1 := t .h nofun (113 / 100) (by norm_num)
    have t2 := t .v nofun (109 / 100) (by norm_num)
    have t4 := t .hs nofun (53 / 50) (by norm_num)
    have t5 := t .vs nofun (27 / 25) (by norm_num)
    clear t hR
    simp only [bulkSum, repeatedRates, regionWeight, hA, hB, Bool.false_eq_true, ite_false]
      at t1 t2 t3 t4 t5 t6 ⊢
    norm_num at t1 t2 t3 t4 t5 t6 ⊢
    rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl <;> linarith

theorem sideSum_region_le (hp : 0 ≤ p) (hi : 0 ≤ i) (hq : 0 ≤ q) (h0 : i ≤ 6 / 5 * p)
    (h1 : 460 * p + 93 * i + 100 * q ≤ 1) (h2 : 438 * p + 37 * i + 184 * q ≤ 1)
    (h3 : 380 * p + 238 * q ≤ 1) :
    sideSum (fun k s => (repeatedRates b p i q (2 * q) 0 k s / regionWeight b k s +
      regionWeight b k s) / (1 + (repeatedRates b p i q (2 * q) 0 k s / regionWeight b k s +
        regionWeight b k s))) ≤ 999 / 1000 := by
  have hR := repeatedRates_nonneg (b := b) (f := q) hp hi (by linarith : 0 ≤ 2 * q) le_rfl
  have t (k : LineKind) (hk : k ≠ .long) (s : Bool) (t : ℝ) (ht : 0 < t) :=
    lineTerm_le_tangent t (hR k s) (regionWeight_pos (b := b) hk s) ht
  have t3 := t .s nofun true (57 / 50) (by norm_num)
  have t6 := t .ds nofun false (53 / 50) (by norm_num)
  obtain ⟨A, hA, hA'⟩ := exists_max_eq (16 / 15 * p + 2 / 3 * i) q
  obtain ⟨B, hB, hB'⟩ := exists_max_eq (4 / 15 * p + 2 / 3 * i) q
  cases b
  · have t1 := t .h nofun true (109 / 100) (by norm_num)
    have t2 := t .v nofun false (113 / 100) (by norm_num)
    have t4 := t .hs nofun true (109 / 100) (by norm_num)
    have t5 := t .vs nofun false (53 / 50) (by norm_num)
    clear t hR
    simp only [sideSum, repeatedRates, regionWeight, hA, hB, ite_true] at t1 t2 t3 t4 t5 t6 ⊢
    norm_num at t1 t2 t3 t4 t5 t6 ⊢
    rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl <;> linarith
  · have t1 := t .h nofun true (113 / 100) (by norm_num)
    have t2 := t .v nofun false (109 / 100) (by norm_num)
    have t4 := t .hs nofun true (53 / 50) (by norm_num)
    have t5 := t .vs nofun false (27 / 25) (by norm_num)
    clear t hR
    simp only [sideSum, repeatedRates, regionWeight, hB, ite_true] at t1 t2 t3 t4 t5 t6 ⊢
    norm_num at t1 t2 t3 t4 t5 t6 ⊢
    rcases hB' with rfl | rfl <;> linarith

/-- The weights are admissible in the whole region. -/
theorem isAdmissible_region (hp : 0 ≤ p) (hi : 0 ≤ i) (hq : 0 ≤ q) (h0 : i ≤ 6 / 5 * p)
    (h1 : 460 * p + 93 * i + 100 * q ≤ 1) (h2 : 438 * p + 37 * i + 184 * q ≤ 1)
    (h3 : 380 * p + 238 * q ≤ 1) :
    IsAdmissible (repeatedRates b p i q (2 * q) 0) (regionWeight b) (999 / 1000) := by
  refine ⟨fun k s => ?_, fun k s => ?_, fun k s hk => regionWeight_pos hk s, by norm_num,
    by norm_num, fun k s => ?_, bulkSum_region_le hp hi hq h1 h2 h3,
    sideSum_region_le hp hi hq h0 h1 h2 h3⟩
  · cases k <;> cases s <;> cases b <;> norm_num [regionWeight]
  · cases k <;> cases s <;> cases b <;> norm_num [regionWeight]
  · obtain ⟨A, hA, hA'⟩ := exists_max_eq (16 / 15 * p + 2 / 3 * i) q
    obtain ⟨B, hB, hB'⟩ := exists_max_eq (4 / 15 * p + 2 / 3 * i) q
    have hA1 : A ≤ 1 / 200 := by rcases hA' with rfl | rfl <;> linarith
    have hB1 : B ≤ 1 / 200 := by rcases hB' with rfl | rfl <;> linarith
    cases k <;> cases s <;> cases b <;>
      simp only [repeatedRates, regionWeight, hA, hB, ite_true, ite_false, Bool.false_eq_true] <;>
      linarith

end Region

namespace OpRates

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

/-- **The region in the `(p, p_M)` plane** for waiting qubits that fail with the same probability as
the gates. -/
theorem inRegion_plane {p q : ℝ} (hp0 : 0 ≤ p) (h1 : 553 * p + 100 * q ≤ 1)
    (h2 : 475 * p + 184 * q ≤ 1) (h3 : 380 * p + 238 * q ≤ 1) :
    (⟨p, p, q, 0, q⟩ : OpRates).InRegion p p q :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, rfl, by linarith, by linarith, by linarith, h3⟩

variable {p i q : ℝ}

theorem InRegion.isBounded (h : e.InRegion p i q) : e.IsBounded p i q (2 * q) 0 :=
  ⟨h.gate_le, h.idle_le, by linarith [h.project_le, h.misread_eq], h.prep_le,
    by linarith [h.project_le, h.prep_le, h.misread_eq], h.misread_eq.le, h.idle_le_gate⟩

/-- **The threshold region.** For failure probabilities in the region, the corrected logical
operator of the distance-`(m + 1)` code after `T + 1` rounds is within
`5000 (T + 2) (m + 1) (999/1000) ^ (m + 1)` of its noiseless value, in both bases `b`. -/
theorem InRegion.tvDist_repeatedLaw_le (h : e.InRegion p i q) (he : e.IsValid) (hm : 1 ≤ m)
    {dec : Decoder (repeatedProblem b m T ∅)} (hdec : IsWeightedMatching (regionWeight b) dec) :
    tvDist (repeatedLaw e ∅ dec) (pointDistOn (some 0)) ≤
      5000 * (T + 2) * (m + 1) * (999 / 1000) ^ (m + 1) := by
  refine (tvDist_repeatedLaw_le_of_isAdmissible he h.isBounded hm (isAdmissible_region
    (he.gate_nonneg.trans h.gate_le) (he.idle_nonneg.trans h.idle_le)
    (he.project_nonneg.trans h.project_le) h.idle_le_gate h.side₁ h.side₂ h.side₃) (Or.inr rfl)
    hdec).trans_eq ?_
  norm_num
  ring

/-- **In the threshold region the corrected logical operator tends to its noiseless value** with the
size of the code. -/
theorem InRegion.tendsto_tvDist_repeatedLaw (h : e.InRegion p i q) (he : e.IsValid)
    {dec : ∀ n, Decoder (repeatedProblem b (n + 1) (n + 1) ∅)}
    (hdec : ∀ n, IsWeightedMatching (regionWeight b) (dec n)) :
    Filter.Tendsto (fun n => tvDist (repeatedLaw e ∅ (dec n)) (pointDistOn (some 0))) Filter.atTop
      (nhds 0) := by
  refine squeeze_zero (fun _ => tvDist_nonneg _ _) (fun n => ?_)
    (tendsto_failureBound (ρ := 999 / 1000) (by norm_num) (by norm_num))
  refine (h.tvDist_repeatedLaw_le he (Nat.succ_pos n) (hdec n)).trans_eq ?_
  norm_num
  ring

end OpRates

/-! ### Wrong reports -/

/-- The numbers `y` for the weights of the lines if there are wrong reports. -/
noncomputable def misreportWeight (b : CheckBasis) : LineKind → Bool → ℝ
  | .h, _ => match b with | .Z => 11 / 200 | .X => 7 / 200
  | .v, _ => match b with | .Z => 7 / 200 | .X => 11 / 200
  | .s, _ => 3 / 50
  | .hs, side => match b with | .Z => 1 / 40 | .X => if side then 1 / 25 else 7 / 200
  | .vs, _ => match b with | .Z => 7 / 200 | .X => 1 / 40
  | .ds, _ => 1 / 40
  | .long, _ => 7 / 200

/-- The two maxima in the rates of the lines, if all operations fail with the same probability. -/
theorem max_rates {p : ℝ} (hp : 0 ≤ p) : max (16 / 15 * p + 2 / 3 * p) p = 26 / 15 * p ∧
    max (4 / 15 * p + 2 / 3 * p) p = p :=
  ⟨(max_eq_left (by linarith)).trans (by ring), max_eq_right (by linarith)⟩

theorem isAdmissible_misreport : IsAdmissible
    (repeatedRates b (11 / 10000) (11 / 10000) (11 / 10000) (22 / 10000) (11 / 10000))
    (misreportWeight b) (493 / 500) := by
  obtain ⟨a, a'⟩ := max_rates (p := 11 / 10000) (by norm_num)
  refine ⟨fun k s => ?_, fun k s => ?_, fun k s _ => ?_, by norm_num, by norm_num, fun k s => ?_,
    ?_, ?_⟩
  · cases k <;> cases s <;> cases b <;> norm_num [misreportWeight]
  · cases k <;> cases s <;> cases b <;> norm_num [misreportWeight]
  · cases k <;> cases s <;> cases b <;> norm_num [misreportWeight]
  · cases k <;> cases s <;> cases b <;> simp only [repeatedRates, misreportWeight, a, a'] <;>
      norm_num
  · cases b <;> simp only [bulkSum, repeatedRates, misreportWeight, a, a'] <;> norm_num
  · cases b <;> simp only [sideSum, repeatedRates, misreportWeight, a, a'] <;> norm_num

/-- **Wrong reports.** All operations fail with probability at most `1.1 · 10⁻³`. The failures of
the measurements in any set `S` are divided in any way into wrong projections and wrong reports.
Then the corrected logical operator is within `(2500/7) (T + 2) (m + 1) (493/500) ^ (m + 1)` of its
noiseless value, in both bases `b`. -/
theorem tvDist_repeatedLaw_le_of_misreport (hg : e.gate ≤ 11 / 10000) (hi : e.idle ≤ 11 / 10000)
    (hM : e.project + e.misread ≤ 11 / 10000) (hP : e.prep ≤ 11 / 10000) (he : e.IsValid)
    (hm : 1 ≤ m) {dec : Decoder (repeatedProblem b m T S)}
    (hdec : IsWeightedMatching (misreportWeight b) dec) :
    tvDist (repeatedLaw e S dec) (pointDistOn (some 0)) ≤
      2500 / 7 * (T + 2) * (m + 1) * (493 / 500) ^ (m + 1) := by
  refine (tvDist_repeatedLaw_le_of_isAdmissible he ⟨hg, hi, hM, hP, by linarith,
    by linarith [he.project_nonneg], by norm_num⟩ hm
    isAdmissible_misreport (Or.inl fun _ => by norm_num [misreportWeight]) hdec).trans_eq ?_
  norm_num
  ring

/-- **The surface code has a threshold of at least `1.1 · 10⁻³` with wrong reports**: the corrected
logical operator tends to its noiseless value with the size of the code. -/
theorem tendsto_tvDist_repeatedLaw_of_misreport (hg : e.gate ≤ 11 / 10000)
    (hi : e.idle ≤ 11 / 10000) (hM : e.project + e.misread ≤ 11 / 10000)
    (hP : e.prep ≤ 11 / 10000) (he : e.IsValid)
    {S : ∀ n, Finset (RepeatedReport b (n + 1) (n + 1))}
    {dec : ∀ n, Decoder (repeatedProblem b (n + 1) (n + 1) (S n))}
    (hdec : ∀ n, IsWeightedMatching (misreportWeight b) (dec n)) :
    Filter.Tendsto (fun n => tvDist (repeatedLaw e (S n) (dec n)) (pointDistOn (some 0)))
        Filter.atTop
      (nhds 0) := by
  refine squeeze_zero (fun _ => tvDist_nonneg _ _) (fun n => ?_)
    (tendsto_failureBound (ρ := 493 / 500) (by norm_num) (by norm_num))
  refine (tvDist_repeatedLaw_le_of_misreport hg hi hM hP he (Nat.succ_pos n) (hdec n)).trans_eq ?_
  norm_num
  ring

end FowlerCircuit
