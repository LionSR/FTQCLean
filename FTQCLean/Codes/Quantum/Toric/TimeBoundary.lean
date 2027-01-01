/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Spacetime

/-!
# Time boundaries of the spacetime matching problem

`FTQCLean.Codes.Quantum.Toric.Spacetime` treats repeated toric star measurements that start from
a known zero syndrome and end with a perfect measurement, so every readout flip is a temporal
edge with two endpoints. In an error-correction step that is one of many, neither end is perfect:
the reference syndrome handed over by the previous step may be wrong, and the last round is as
noisy as the others. The detector graph then acquires the two *time boundaries* of §17.2.3: a
wrong reference is a temporal edge from the initial time boundary to the first layer, and a
readout flip in the last round a temporal edge from the last layer to the final time boundary.

Here rounds are indexed by `ℕ` and a step with rounds `0, …, T` is considered. A history
(`TimeBoundary.History`) records new data errors before each round, readout flips in each round,
and the error of the reference record.

## Main results

* `TimeBoundary.detector_eq_chainBoundary`: the detectors (differences of consecutive records,
  the first one taken against the reference) are the spacetime boundary, with the two time
  boundaries as sinks.
* `TimeBoundary.sum_chainBoundary`: summed over the rounds, the detectors give the spatial
  boundary of the projected data error *plus the temporal edges at both time boundaries*.
* `TimeBoundary.boundary_residual`: **what decoding with time boundaries leaves behind.** If a
  correction history has the same detectors as the actual one, the accumulated residual data
  error has as syndrome exactly the residual's temporal edges at the two time boundaries; it is a
  cycle only if these cancel.
* `TimeBoundary.recovery_iff`, `TimeBoundary.recovers_of_cost_sum_lt`: **correctness.** When the
  residual has no net edge into the time boundaries, success up to a stabilizer is decided by the
  windings, and it is guaranteed when the total weighted cost is below `spatial * L`.
* `TimeBoundary.late_error_indistinguishable`: a data error in the last round has the same
  detectors as readout flips at its endpoints (pairing with the final time boundary), so late
  errors may stay uncorrected, as stated in the text.
* `TimeBoundary.vertical_undetectable`: a temporal path from the initial to the final time
  boundary at one site (a wrong reference and a flip in every round) has no detector at all,
  although it changes the reference that the next step receives; this is the failure mode
  "vertical paths between time boundaries" of the text.
* `TimeBoundary.chainBoundary_glue_right`: cutting a run of rounds after round `T₁` into two
  steps, with the last record of the first as the reference of the second, reproduces every
  detector of the later rounds: the final time boundary of one step is the initial time boundary
  of the next.

## Left out

The weights of the matching problem (the probabilities `p` and `q` of the text) beyond the
homogeneous costs, and any statement about decoders that fail when paths reach the time
boundaries beyond the exact indistinguishability results above.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.3 (the time boundaries in the 3D matching problem and the discussion of paths between
them).
-/

namespace Toric.TimeBoundary

open Finset

variable {L : ℕ}

/-- A history of one error-correction step: new data errors before round `t`, readout flips in
round `t`, and the error of the reference record handed over by the previous step. -/
@[ext]
structure History (L : ℕ) where
  /-- New Z errors on the data before round `t`. -/
  data : ℕ → Edge L → F2
  /-- Readout flips in round `t`. -/
  readout : ℕ → Site L → F2
  /-- The error of the reference record. -/
  init : Site L → F2

instance : Add (History L) := ⟨fun f g => ⟨f.data + g.data, f.readout + g.readout, f.init + g.init⟩⟩

@[simp] theorem add_data (f g : History L) : (f + g).data = f.data + g.data := rfl
@[simp] theorem add_readout (f g : History L) : (f + g).readout = f.readout + g.readout := rfl
@[simp] theorem add_init (f g : History L) : (f + g).init = f.init + g.init := rfl

/-- The data error accumulated up to round `t`. -/
def acc (f : History L) (t : ℕ) : Edge L → F2 := ∑ s ∈ range (t + 1), f.data s

/-- The star record of round `t`. -/
def record (f : History L) (t : ℕ) : Site L → F2 := boundary (acc f t) + f.readout t

/-- The detectors: each record against the previous one, the first against the reference
(whose true value is `0`, so it reads `init`). -/
def detector (f : History L) : ℕ → Site L → F2
  | 0 => record f 0 + f.init
  | t + 1 => record f (t + 1) + record f t

/-- The temporal edge below layer `t`: the previous readout flip, or the reference error. -/
def below (f : History L) : ℕ → Site L → F2
  | 0 => f.init
  | t + 1 => f.readout t

/-- The spacetime boundary at layer `t`: spatial endpoints of the new data error, and the
temporal edges above and below. -/
def chainBoundary (f : History L) (t : ℕ) : Site L → F2 :=
  boundary (f.data t) + f.readout t + below f t

/-- The detectors are the spacetime boundary of the history. -/
theorem detector_eq_chainBoundary (f : History L) (t : ℕ) :
    detector f t = chainBoundary f t := by
  cases t with
  | zero => simp [detector, record, acc, chainBoundary, below]
  | succ t =>
    simp only [detector, record, acc, chainBoundary, below, sum_range_succ (n := t + 1), map_add]
    rw [show ∀ a b c d : Site L → F2, a + b + c + (a + d) = b + c + d by
      intro a b c d
      calc
        _ = (a + a) + (b + c + d) := by abel
        _ = _ := by rw [F2.vec_add_self, zero_add]]

theorem chainBoundary_add (f g : History L) (t : ℕ) :
    chainBoundary (f + g) t = chainBoundary f t + chainBoundary g t := by
  cases t <;> simp only [chainBoundary, below, add_data, add_readout, add_init, Pi.add_apply,
    map_add] <;> abel

/-- The accumulated data error after round `T`. -/
def project (f : History L) (T : ℕ) : Edge L → F2 := acc f T

/-- The temporal edges at the two time boundaries of rounds `0, …, T`. -/
def timeEdges (f : History L) (T : ℕ) : Site L → F2 := f.init + f.readout T

theorem timeEdges_add (f g : History L) (T : ℕ) :
    timeEdges (f + g) T = timeEdges f T + timeEdges g T := by
  simp only [timeEdges, add_init, add_readout, Pi.add_apply]; abel

/-- **Summing the detectors with time boundaries.** Every temporal edge between two layers is
counted twice and cancels; the temporal edges at the two time boundaries remain. -/
theorem sum_chainBoundary (f : History L) (T : ℕ) :
    ∑ t ∈ range (T + 1), chainBoundary f t = boundary (project f T) + timeEdges f T := by
  induction T with
  | zero => simp [chainBoundary, below, project, acc, timeEdges]; abel
  | succ T ih =>
    rw [sum_range_succ, ih]
    simp only [chainBoundary, below, project, acc, timeEdges, sum_range_succ (n := T + 1),
      map_add]
    rw [show ∀ a b c d e : Site L → F2, a + (c + d) + (b + e + d) = a + b + (c + e) by
      intro a b c d e
      calc
        _ = a + b + (c + e) + (d + d) := by abel
        _ = _ := by rw [F2.vec_add_self, add_zero]]

/-- **The residual of decoding with time boundaries.** If a correction history `c` has the same
detectors as the actual history `f` in rounds `0, …, T`, the syndrome of the accumulated residual
data error is the sum of the temporal edges of `f` and `c` at the two time boundaries. -/
theorem boundary_residual {f c : History L} {T : ℕ}
    (h : ∀ t ≤ T, chainBoundary f t = chainBoundary c t) :
    boundary (project f T + project c T) = timeEdges f T + timeEdges c T := by
  have hsum := sum_chainBoundary (f + c) T
  have hzero : ∑ t ∈ range (T + 1), chainBoundary (f + c) t = 0 := by
    refine sum_eq_zero fun t ht => ?_
    rw [chainBoundary_add, h t (by simp at ht; omega), F2.vec_add_self]
  rw [hzero, timeEdges_add] at hsum
  have hp : project (f + c) T = project f T + project c T := by
    simp only [project, acc, add_data, Pi.add_apply, sum_add_distrib]
  rw [hp] at hsum
  calc boundary (project f T + project c T)
      = boundary (project f T + project c T) + 0 := by rw [add_zero]
    _ = boundary (project f T + project c T) +
        (boundary (project f T + project c T) + (timeEdges f T + timeEdges c T)) := by
        rw [hsum]
    _ = timeEdges f T + timeEdges c T := by
        rw [← add_assoc, F2.vec_add_self, zero_add]

/-- **Correct decoding with time boundaries.** If moreover the residual has no net temporal edge
at the time boundaries, the corrected data are in the code space, and success up to a Z
stabilizer is decided by the two windings. -/
theorem recovery_iff (hL : 2 ≤ L) (cut : Site L) {f c : History L} {T : ℕ}
    (h : ∀ t ≤ T, chainBoundary f t = chainBoundary c t)
    (hb : timeEdges f T = timeEdges c T) :
    project f T + project c T ∈ (toricCode L hL).C_Z ↔
      winding cut (project f T) = winding cut (project c T) := by
  have hbd := boundary_residual h
  rw [hb, F2.vec_add_self, map_add, add_eq_zero_iff_eq_neg,
    show -boundary (project c T) = boundary (project c T) from funext fun _ => F2.neg_eq _]
    at hbd
  rw [correction_iff hL cut, and_iff_right hbd]

/-- Homogeneous integer costs per spatial data fault and per temporal edge (readout flip or
reference error). -/
def cost (spatial temporal T : ℕ) (f : History L) : ℕ :=
  spatial * (∑ t ∈ range (T + 1), hammingNorm (f.data t)) +
    temporal * (hammingNorm f.init + ∑ t ∈ range (T + 1), hammingNorm (f.readout t))

theorem weight_project_le (f : History L) (T : ℕ) :
    hammingNorm (project f T) ≤ ∑ t ∈ range (T + 1), hammingNorm (f.data t) := by
  unfold project acc
  induction T + 1 with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_right ih _)

/-- **A low-cost residual not ending on a time boundary is harmless.** -/
theorem recovers_of_cost_sum_lt (hL : 2 ≤ L) {f c : History L} {T spatial temporal : ℕ}
    (h : ∀ t ≤ T, chainBoundary f t = chainBoundary c t)
    (hb : timeEdges f T = timeEdges c T)
    (hw : cost spatial temporal T f + cost spatial temporal T c < spatial * L) :
    project f T + project c T ∈ (toricCode L hL).C_Z := by
  have hbd := boundary_residual h
  rw [hb, F2.vec_add_self] at hbd
  have hd : (toricCode L hL).ZDistGE L :=
    CSSCode.le_zDistance_iff.mp (by rw [zDistance_toricCode])
  apply hd
  · exact (mem_dual_xStabilizers_iff hL _).2 hbd
  · have bound (g : History L) :
        spatial * hammingNorm (project g T) ≤ cost spatial temporal T g :=
      (Nat.mul_le_mul_left _ (weight_project_le g T)).trans (Nat.le_add_right _ _)
    have hlt : spatial * (hammingNorm (project f T) + hammingNorm (project c T)) <
        spatial * L := by
      rw [Nat.mul_add]
      exact lt_of_le_of_lt (Nat.add_le_add (bound f) (bound c)) hw
    exact lt_of_le_of_lt (hammingNorm_add_le _ _) (Nat.lt_of_mul_lt_mul_left hlt)

/-! ### Late errors and paths between the time boundaries -/

/-- The history with the data error `e` in round `T` and nothing else. -/
def lateData (T : ℕ) (e : Edge L → F2) : History L :=
  ⟨fun t => if t = T then e else 0, fun _ => 0, 0⟩

/-- The history with readout flips at the endpoints of `e` in round `T` and nothing else:
`e`'s two defects paired with the final time boundary. -/
def lateFlips (T : ℕ) (e : Edge L → F2) : History L :=
  ⟨fun _ => 0, fun t => if t = T then boundary e else 0, 0⟩

/-- **Errors at the last round may stay uncorrected.** A data error in the last round and
readout flips at its endpoints have the same detectors in every round up to `T`; their
residual is the whole error `e`, and its syndrome is `∂e`, the residual's temporal edges at the
final time boundary. No decoder of rounds `0, …, T` can tell the two apart. -/
theorem late_error_indistinguishable (T : ℕ) (e : Edge L → F2) :
    (∀ t ≤ T, chainBoundary (lateData T e) t = chainBoundary (lateFlips T e) t) ∧
      project (lateData T e) T + project (lateFlips T e) T = e ∧
      timeEdges (lateData T e) T + timeEdges (lateFlips T e) T = boundary e := by
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · cases t with
    | zero =>
      by_cases h0 : T = 0
      · subst h0; simp [chainBoundary, below, lateData, lateFlips]
      · simp [chainBoundary, below, lateData, lateFlips, Ne.symm h0]
    | succ t =>
      by_cases hT : t + 1 = T
      · subst hT; simp [chainBoundary, below, lateData, lateFlips]
      · have : t ≠ T := by omega
        simp [chainBoundary, below, lateData, lateFlips, hT, this]
  · simp only [project, acc, lateData, lateFlips, sum_const_zero, add_zero]
    rw [sum_ite_eq' (range (T + 1)) T (fun _ => e)]
    simp
  · simp [timeEdges, lateData, lateFlips]

/-- The temporal path at the site `v` from the initial to the final time boundary: a wrong
reference at `v` and a readout flip at `v` in every round. -/
def vertical (v : Site L) : History L :=
  ⟨fun _ => 0, fun _ => Pi.single v 1, Pi.single v 1⟩

/-- **Paths between the time boundaries are invisible.** The temporal path at `v` has no
detector in any round and no data error, yet the reference of the next step (the last record)
is off at `v`, and so is the reference error it was handed. -/
theorem vertical_undetectable (v : Site L) (T : ℕ) :
    (∀ t, chainBoundary (vertical v) t = 0) ∧ project (vertical v) T = 0 ∧
      record (vertical v) T = Pi.single v 1 ∧ (vertical v).init = Pi.single v 1 := by
  refine ⟨fun t => ?_, ?_, ?_, rfl⟩
  · cases t <;> simp [chainBoundary, below, vertical, F2.vec_add_self]
  · simp [project, acc, vertical]
  · simp [record, acc, vertical]

/-! ### Gluing consecutive steps -/

/-- The rounds after `T₁`, as a step whose reference is the last record of the first step: its
reference error is the readout flip of round `T₁`. -/
def right (f : History L) (T₁ : ℕ) : History L :=
  ⟨fun t => f.data (T₁ + 1 + t), fun t => f.readout (T₁ + 1 + t), f.readout T₁⟩

/-- **The final time boundary of one step is the initial time boundary of the next.** Every
detector of the later rounds is a detector of the second step, whose reference error is the
readout flip of the last round of the first step. -/
theorem chainBoundary_glue_right (f : History L) (T₁ t : ℕ) :
    chainBoundary (right f T₁) t = chainBoundary f (T₁ + 1 + t) := by
  cases t with
  | zero => simp [chainBoundary, below, right]
  | succ t =>
    simp only [chainBoundary, below, right]
    rw [show T₁ + 1 + (t + 1) = (T₁ + 1 + t) + 1 by omega]
    rfl

end Toric.TimeBoundary
