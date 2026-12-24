/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LineRates
import FTQCLean.FT.FowlerCircuit.MirrorSignature
import FTQCLean.FT.FowlerCircuit.LayeredThreshold
import FTQCLean.FT.FowlerCircuit.VertexWeight
import FTQCLean.FT.FowlerCircuit.WeightedThreshold

/-!
# The failure probability of the surface code with line-dependent weights

This file applies the threshold theorem for matching graphs with different rates of the lines to the
syndrome extraction circuit of the planar surface code (Fowler `1206.0800`, Fig. 2), for both types
of errors: the `X` errors, which the `Z`-checks detect and which can flip the logical `Z` readout,
and the `Z` errors, which the `X`-checks detect and which can flip the logical `X` readout. The
errors of the circuit are the same in both cases, and so is their distribution `noise`.

The decoder is any matching decoder that returns a set of lines of least weight, where the weight
of a line depends on its type and on whether it stays in the first or in the last row. The decoder
for equal weights, minimum-weight matching, is the special case of constant weights.

## Main definitions

* `PlanarCode.FailsX O cyc dec Φ`: the logical `X` readout is wrong after the correction.
* `PlanarCode.lineCost y`: the weight `- log y` of a line.
* `PlanarCode.IsAdmissible R y p₀ G`: the condition on the rates `R`, the weights `y`, the failure
  probability `p₀` of an operation and the growth rate `G` of the path sum.

## Main results

* `PlanarCode.prob_fails_weighted_le`, `PlanarCode.prob_failsX_weighted_le`: **the failure
  probabilities of the logical `Z` and of the logical `X` readout**.
* `PlanarCode.prob_fails_or_failsX_le`: **the probability that one of the two readouts fails** is at
  most the sum of the two bounds.
-/

open Matrix FlatCircuit Finset

namespace PlanarCode

variable {m C T : ℕ}
variable (O : ParallelSched.Serialization (Data m C) (XCheck m C) (ZCheck m C) T) (cyc : Cycle)

/-! ### Failure of the logical `X` readout -/

/-- The flips of the measurement record of the circuit with the final measurement of `X` when the
errors `Φ` happen. -/
noncomputable def recordFlipsX (Φ : Finset (Fault cyc m C T)) : Fin (circuitX O).numMeas → F2 :=
  (circuitX O).recordShift ((faultModelX O cyc).combinedPauli Φ) ((faultModelX O cyc).combinedRo Φ)

/-- The detection events of the `X`-checks are the ends of the lines with an odd number of
errors. -/
theorem det_mulVec_recordFlipsX (Φ : Finset (Fault cyc m C T)) :
    (detectorsX O).det *ᵥ recordFlipsX O cyc Φ =
      Fowler.lineSyndrome endsX vtxX (Fowler.oddLines Fault.lineX Φ) := by
  funext d
  have h : ((detectorsX O).det *ᵥ recordFlipsX O cyc Φ) d =
      ∑ μ ∈ Φ, ((detectorsX O).det *ᵥ (faultModelX O cyc).flipVec μ) d :=
    Fowler.mulVec_recordShift_apply (faultModelX O cyc) _ Φ d
  refine h.trans ((sum_congr rfl fun μ _ => ?_).trans (Fowler.sum_elim_eq_sum_oddLines _ _ _))
  exact (dem_H_apply (circuitX O) (detectorsX O) (faultModelX O cyc) d μ).symm.trans
    (demX_H_eq O cyc d μ)

/-- The logical `X` readout is flipped by the parity of the line ends on the left boundary. -/
theorem obs_mulVec_recordFlipsX (Φ : Finset (Fault cyc m C T)) (u : Unit) :
    ((detectorsX O).obs *ᵥ recordFlipsX O cyc Φ) u =
      Fowler.leftParity endsX IsLeft (Fowler.oddLines Fault.lineX Φ) := by
  have h : ((detectorsX O).obs *ᵥ recordFlipsX O cyc Φ) u =
      ∑ μ ∈ Φ, ((detectorsX O).obs *ᵥ (faultModelX O cyc).flipVec μ) u :=
    Fowler.mulVec_recordShift_apply (faultModelX O cyc) _ Φ u
  refine h.trans ((sum_congr rfl fun μ _ => ?_).trans (Fowler.sum_elim_eq_sum_oddLines _ _ _))
  exact (dem_L_apply (circuitX O) (detectorsX O) (faultModelX O cyc) u μ).symm.trans
    (demX_L_eq O cyc u μ)

/-- **Failure of the logical `X` readout**: the decoder `dec` finds a set of lines from the
detection events of the `X`-checks, and the parity of its ends on the left boundary, which
represents the first row of the code, differs from the flip of the logical `X` readout. -/
def FailsX (dec : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T))
    (Φ : Finset (Fault cyc m C T)) : Prop :=
  Fowler.leftParity endsX IsLeft (dec ((detectorsX O).det *ᵥ recordFlipsX O cyc Φ)) ≠
    ((detectorsX O).obs *ᵥ recordFlipsX O cyc Φ) ()

theorem left_or_right_or_vtxX (v : Vertex C m T) :
    IsLeft v ∨ IsRight v ∨ ∃ d, vtxX (m := m) (C := C) d = v := by
  rcases left_or_right_or_vtx v with h | h | ⟨⟨t, b⟩, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨(t, b.swap), h⟩)

/-! ### Weights and rates -/

/-- The weight of a line, `- log y` for the number `y` that belongs to its type and tells whether it
stays in the first or in the last row. -/
noncomputable def lineCost (y : LineKind → Bool → ℝ) (e : Line m C T) : ℝ :=
  -Real.log (y e.kind e.extreme)

/-- The weight of a line in the sum over the paths, for a line with rate `R p₀` and weight
`- log y`. -/
noncomputable def pathCost (R y : LineKind → Bool → ℝ) (p₀ : ℝ) (k : LineKind) (x : Bool) : ℝ :=
  R k x * p₀ / y k x + y k x

/-- **The condition for a threshold of at least `p₀`**: the lines of the type `k` have rates at most
`R k x · p₀` and weights `- log (y k x)`, and the resulting sum over the lines at every vertex is at
most `G < 1`. -/
structure IsAdmissible (R y : LineKind → Bool → ℝ) (p₀ G : ℝ) : Prop where
  /-- The numbers `y` are positive. -/
  pos : ∀ k x, 0 < y k x
  /-- The weights `- log y` are not negative. -/
  le_one : ∀ k x, y k x ≤ 1
  /-- Every line contributes a factor of at most one to the weight of a path. -/
  cost_le_one : ∀ k x, pathCost R y p₀ k x ≤ 1
  /-- The growth rate is less than one. -/
  lt_one : G < 1
  /-- The sum over the lines at a vertex in the middle. -/
  bulk : bulkSum (fun k x => pathCost R y p₀ k x / (1 + pathCost R y p₀ k x)) ≤ G
  /-- The sum over the lines at a vertex in the first or in the last row. -/
  edge : edgeSum (fun k x => pathCost R y p₀ k x / (1 + pathCost R y p₀ k x)) ≤ G

/-- The threshold theorem for the matching graph with the ends `E` of the lines, for errors on the
lines `f` with rates bounded by the type of the line. -/
theorem prob_decodingFailure_surface_le {m' C' : ℕ} {D : Type*} {p p₀ G : ℝ}
    {R y : LineKind → Bool → ℝ} (hW : IsAdmissible R y p₀ G) (hR : ∀ k x, 0 ≤ R k x)
    (hR1 : 1 ≤ R .s false) (hp0 : 0 ≤ p) (hp : p ≤ p₀)
    {E : Line m' C' T → Vertex m' C' T × Vertex m' C' T} (hE : E = ends ∨ E = endsX)
    {vt : D → Vertex m' C' T} (hcov : ∀ v, IsLeft v ∨ IsRight v ∨ ∃ d, vt d = v)
    (hl : ∀ d, ¬ IsLeft (vt d)) (hr : ∀ d, ¬ IsRight (vt d))
    {f : Fault cyc m C T → Option (Line m' C' T)}
    (hf : ∀ e, (Fowler.IsInterior E IsLeft IsRight e →
        ∑ μ with f μ = some e, Fault.rate p μ ≤ R e.kind e.extreme * p) ∧
      ∑ μ with f μ = some e, Fault.rate p μ ≤ 4 * (R e.kind e.extreme * p))
    {dec : (D → F2) → Finset (Line m' C' T)}
    (hdec : Fowler.IsLeastWeightMatching E vt (lineCost y) dec)
    (fails : Finset (Fault cyc m C T) → Prop) [DecidablePred fails]
    (hfails : ∀ Φ, fails Φ →
      Fowler.leftParity E IsLeft (dec (Fowler.lineSyndrome E vt (Fowler.oddLines f Φ))) ≠
        Fowler.leftParity E IsLeft (Fowler.oddLines f Φ)) :
    ∑ Φ with fails Φ, noise cyc p Φ ≤
      32 * ((m' + 1) * (T + 1)) * G ^ (C' + 1) / (1 - G) := by
  have hp₀ : 0 ≤ p₀ := hp0.trans hp
  have hb0 : ∀ k x, 0 ≤ pathCost R y p₀ k x := fun k x =>
    add_nonneg (div_nonneg (mul_nonneg (hR k x) hp₀) (hW.pos k x).le) (hW.pos k x).le
  have hp1 : p ≤ 1 := by
    have h1 := hW.cost_le_one .s false
    have h2 := hW.pos .s false
    have h3 : R .s false * p₀ / y .s false ≤ 1 := by unfold pathCost at h1; linarith
    rw [div_le_one h2] at h3
    nlinarith [hW.le_one .s false]
  have hG0 : 0 ≤ G := by
    refine le_trans ?_ hW.bulk
    have h1 : ∀ k x, 0 ≤ pathCost R y p₀ k x / (1 + pathCost R y p₀ k x) := fun k x =>
      div_nonneg (hb0 k x) (by linarith [hb0 k x])
    unfold bulkSum
    linarith [h1 .h false, h1 .v false, h1 .s false, h1 .hs false, h1 .vs false, h1 .ds false]
  have hmono : ∀ e : Line m' C' T, R e.kind e.extreme * p ≤ R e.kind e.extreme * p₀ := fun e =>
    mul_le_mul_of_nonneg_left hp (hR _ _)
  have h := Fowler.prob_decodingFailure_le (ends := E) (vtx := vt) (left := IsLeft)
    (right := IsRight) (f := f) (κ := 4) (L := C' + 1) (G := G)
    (r := fun e => R e.kind e.extreme * p₀) (y := fun e => y e.kind e.extreme)
    (isLocalStochastic_noise cyc hp0 hp1) (Fault.rate_nonneg hp0) (fun e => hW.pos _ _)
    (fun e => hW.le_one _ _) hdec hcov hl hr (fun e => mul_nonneg (hR _ _) hp₀)
    (fun e he => ((hf e).1 he).trans (hmono e)) (by norm_num)
    (fun e => (hf e).2.trans (mul_le_mul_of_nonneg_left (hmono e) (by norm_num)))
    (fun e => hW.cost_le_one _ _) hW.lt_one
    (fun u => sum_stepsFrom_le_max hE
      (φ := fun k x => pathCost R y p₀ k x / (1 + pathCost R y p₀ k x))
      (fun k x => div_nonneg (hb0 k x) (by linarith [hb0 k x])) hW.bulk hW.edge u)
    (fun n v e hc => by
      rcases hE with rfl | rfl
      · exact le_of_isCrossing hc.toIsCrossing
      · exact le_of_isCrossing_endsX hc.toIsCrossing)
    fails (fun Φ hΦ => ⟨_, Fowler.oddLines_subset_hitLines f Φ, hfails Φ hΦ⟩)
  refine h.trans ?_
  have h1 : 0 < 1 - G := by linarith [hW.lt_one]
  have h2 : (0 : ℝ) ≤ G ^ (C' + 1) := pow_nonneg hG0 _
  rw [div_le_div_iff_of_pos_right h1]
  refine mul_le_mul_of_nonneg_right ?_ h2
  have h3 := card_isLeft_le (m := m') (C := C') (T := T)
  linarith

/-! ### The two logical readouts -/

variable {p p₀ G : ℝ} {y yX : LineKind → Bool → ℝ}

open Classical in
/-- **The failure probability of the logical `Z` readout.** Every operation of the circuit fails
with probability `p ≤ p₀`, and the detection events of the `Z`-checks are corrected by a matching of
least weight for the weights `- log y`. If the condition `IsAdmissible` holds for the rates `zRate`,
the readout fails with probability at most `32 (m + 1) (T + 1) G ^ (C + 1) / (1 - G)`. -/
theorem prob_fails_weighted_le (hm : 1 ≤ m) (hW : IsAdmissible (zRate cyc) y p₀ G)
    (hp0 : 0 ≤ p) (hp : p ≤ p₀) {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsLeastWeightMatching ends vtx (lineCost y) dec) :
    ∑ Φ with Fails O cyc dec Φ, noise cyc p Φ ≤
      32 * ((m + 1) * (T + 1)) * G ^ (C + 1) / (1 - G) := by
  refine prob_decodingFailure_surface_le cyc hW (zRate_nonneg cyc) ?_ hp0 hp (Or.inl rfl)
    left_or_right_or_vtx not_isLeft_vtx not_isRight_vtx (sum_rate_line_le_zRate hm hp0) hdec
    (Fails O cyc dec) fun Φ hΦ => ?_
  · have h1 : (0 : ℝ) ≤ cyc.prep := by positivity
    have h2 : (0 : ℝ) ≤ cyc.single := by positivity
    simp only [zRate]
    linarith
  · rwa [Fails, det_mulVec_recordFlips, obs_mulVec_recordFlips] at hΦ

open Classical in
/-- **The failure probability of the logical `X` readout.** Every operation of the circuit fails
with probability `p ≤ p₀`, and the detection events of the `X`-checks are corrected by a matching of
least weight for the weights `- log y`. If the condition `IsAdmissible` holds for the rates `xRate`,
the readout fails with probability at most `32 (C + 1) (T + 1) G ^ (m + 1) / (1 - G)`. -/
theorem prob_failsX_weighted_le (hC : 1 ≤ C) (hW : IsAdmissible (xRate cyc) y p₀ G)
    (hp0 : 0 ≤ p) (hp : p ≤ p₀) {dec : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)}
    (hdec : Fowler.IsLeastWeightMatching endsX vtxX (lineCost y) dec) :
    ∑ Φ with FailsX O cyc dec Φ, noise cyc p Φ ≤
      32 * ((C + 1) * (T + 1)) * G ^ (m + 1) / (1 - G) := by
  refine prob_decodingFailure_surface_le cyc hW (xRate_nonneg cyc) ?_ hp0 hp (Or.inr rfl)
    left_or_right_or_vtxX (fun d => not_isLeft_vtx _) (fun d => not_isRight_vtx _)
    (sum_rate_lineX_le_xRate hC hp0) hdec (FailsX O cyc dec) fun Φ hΦ => ?_
  · have h1 : (0 : ℝ) ≤ cyc.prep := by positivity
    have h2 : (0 : ℝ) ≤ cyc.single := by positivity
    simp only [xRate]
    linarith
  · rwa [FailsX, det_mulVec_recordFlipsX, obs_mulVec_recordFlipsX] at hΦ

open Classical in
/-- **The probability that the logical `Z` readout or the logical `X` readout fails** for the same
errors of the circuit is at most the sum of the two failure probabilities, for any two decoders. -/
theorem prob_fails_or_failsX_le_add (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T))
    (decX : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)) :
    ∑ Φ with Fails O cyc dec Φ ∨ FailsX O cyc decX Φ, noise cyc p Φ ≤
      ∑ Φ with Fails O cyc dec Φ, noise cyc p Φ + ∑ Φ with FailsX O cyc decX Φ, noise cyc p Φ := by
  rw [filter_or]
  have h1 := sum_union_inter (s₁ := univ.filter (Fails O cyc dec))
    (s₂ := univ.filter (FailsX O cyc decX)) (f := noise cyc p)
  have h2 : 0 ≤ ∑ Φ ∈ univ.filter (Fails O cyc dec) ∩ univ.filter (FailsX O cyc decX),
      noise cyc p Φ := sum_nonneg fun Φ _ => (isLocalStochastic_noise cyc hp0 hp1).nonneg Φ
  linarith

end PlanarCode
