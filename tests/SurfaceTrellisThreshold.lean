import FTQCLean.FT.Surface.Register.Thresholds.Trellis

/-! Public regressions for the streaming threshold and rolling decoders. -/

open Finset Matrix LatticeSurgery LatticeSurgery.Seam.Parallel SurfaceComputation
  SurfaceUniversal PatchRegister Register Register.Logical Register.Factory
  Memory.Extraction Prepared Prepared.Streaming

namespace SurfaceTrellisThresholdTest

-- Use both H and T, an entangling gate, a reset and a second read
-- whose target gate is chosen from the first readout.
private def program : Circuit 2 (F2 × F2) 8 :=
  .gate (.had 0) <| .gate (.phase 0) <| .gate (.had 0) <|
    .gate (.cnot 0 1 (by decide)) <|
    .measure 0 fun b =>
    .gate (.had 0) <|
    .gate (if b = 0 then .cnot 0 1 (by decide) else .had 1) <|
    .measure 1 fun c => .output (b, c)

-- The same p and physical parameters work for all independent
-- conditional stamp laws, including faults touching both outputs.
example {ε : ℝ} (h : 0 < ε) (u : ε ≤ 1) :
    ∃ K r, ∀ (x : Logical.Bits 2) (p : ℝ) (a : Stamp → ℝ),
      0 ≤ p → p ≤ Prepared.rate → (∀ z, 0 ≤ a z) → (∑ z, a z) = 1 →
      statDist (independent K r x (by decide) program p a)
        (program.law (Logical.ket x)) ≤ ε := by
  obtain ⟨_, _, _, choose⟩ := iid_threshold
  obtain ⟨K, r, _, _, _, run⟩ := choose 2 8 (by decide) ε h u
  refine ⟨K, r, fun x p a hp hu ha n => ?_⟩
  exact (run program x p a hp hu ha n).2.2.2

example {m T : ℕ} (o : Bell.MergeTape m T) :
    Bell.parity o = Frontier.parity ((DecoderPort.jointCycle m T).finish o.1.1).2.2 :=
  DecoderPort.sign_feedback o

example {m T : ℕ} (o : Bell.SplitTape m T) (s : Bell.Sheet m) :
    Bell.sz (Bell.mergeDecode o s + s) = 0 ∧ Bell.sx (Bell.mergeDecode o s + s) = 0 :=
  joint_return o s

example {m T : ℕ} (o v : Reports m T) (i : Fin (T + 1))
    (h : ∀ j : Fin (T + 1), j.val < i.val → o j = v j) (z : (o i).1 = (v i).1) :
    let c := DecoderPort.jointCycle m T
    c.early i.val (c.run o i.val) (o i).1 = c.early i.val (c.run v i.val) (v i).1 :=
  (DecoderPort.jointCycle m T).between i h z

example {K r n k : ℕ} (A : MemoryBank.Readers K r n k) (c : MemoryBank.Packing A)
    (u v : MemoryBank.Reports K r n k) (t : ℕ) (h : MemoryBank.Past u v t) :
    MemoryBank.bank A c u t = MemoryBank.bank A c v t :=
  MemoryBank.causal A c u v t h

-- A real input reservation on the same fault draw as the
-- streaming program. The old alarm and exact output coexist.
example {p ε : ℝ} (hp : 0 < p) (hu : p ≤ Prepared.rate)
    (he : 0 < ε) (h : ε ≤ 1) (b : ℕ) :
    ∃ K r, 1 - ε < Comparison.separation (n := 2) (k := 8) (by decide)
      (Basis.first K r (Timed.Pad.width 2) (by decide)) b p := by
  obtain ⟨K, r, hit, _⟩ := Comparison.contrast hp hu b 2 (show 0 < 8 by decide) he h
  exact ⟨K, r, hit _⟩

open Merged.Deadline

-- A one-round commitment already has error at least p, independent
-- of the distance, even if more rounds are physically executed.
example {m T : ℕ} (D : Decision m T 1) {p : ℝ} (hp : 0 < p) (hu : p ≤ 1 / 2) :
    ∃ b, p ≤ statDist (bitLaw D p b) (expected m b) := by
  have e : 1 - ceiling p 1 = p := by
    rw [ceiling, pow_one, probOdds]
    have h : 0 < 1 - p := by linarith
    have d : 0 < 1 + p / (1 - p) := by positivity
    field_simp
    ring
  obtain ⟨b, h⟩ := one hp hu (show 1 ≤ T + 1 by omega) D
  exact ⟨b, e.ge.trans h⟩

open scoped Topology

-- Even an arbitrary randomized controller cannot avoid the
-- one-half minimax limit at any fixed commitment time.
example (w : ℕ) :
    Filter.Tendsto (fun m => minimax (1 / 1000) m m w 1) Filter.atTop (𝓝 (1 / 2)) :=
  one_bit_limit (by norm_num) (by norm_num) w

example {p : ℝ} (hp : 0 < p) (hu : p ≤ 1 / 2) (b : ℕ) :
    ∃ m₀, ∀ m ≥ m₀, b ≤ m → ∃ a, ∀ d,
      0.49 < statDist (finished (deterministic (commits m m b)) p d a) (expected m a) := by
  obtain ⟨m₀, h⟩ := completed_window hp hu b (show (0 : ℝ) < 0.01 by norm_num)
  refine ⟨m₀, fun m hm hb => ?_⟩
  simpa only [show (1 / 2 - 0.01 : ℝ) = 0.49 by norm_num] using h m hm m hb

-- A strict two-report majority with a fair tie has the same
-- Bayes error as one report. Extra rounds beyond the deadline
-- cannot change this value in the physical readout model.
example {p : ℝ} (hp : 0 < p) (hu : p < 1 / 2) (m T k : ℕ) (ht : 1 ≤ T) :
    let M := Mixed.Readout.onlyReads hp hu
    M.informed m T 2 k = M.informed m T 1 k := by
  dsimp only
  rw [Mixed.Readout.exact_risk hp hu (show 2 ≤ T + 1 by omega),
    Mixed.Readout.exact_risk hp hu (show 1 ≤ T + 1 by omega)]
  have h : ToggleLaw.majority p 2 = ToggleLaw.majority p 1 := by
    norm_num [ToggleLaw.majority, ToggleLaw.loss, sum_range_succ, Nat.choose]
    ring
  rw [h]

-- All words have this limit for the implemented band rule
-- under the circuit-level noise law, with no small-rate premise.
example (r : ℕ) (b : Merged.Deadline.Bits 2) :
    let M := Mixed.Circuit.experiment (p := 1 / 1000) (by norm_num) (by norm_num)
    Filter.Tendsto (fun m => M.bandRisk m m r b) Filter.atTop (𝓝 (3 / 4)) := by
  let M := Mixed.Circuit.experiment (p := 1 / 1000) (by norm_num) (by norm_num)
  have t := M.band_limit r id (Filter.eventually_ge_atTop r) (fun _ => b)
  norm_num at t
  exact t

-- The same circuit-level controller can succeed by growing its
-- deadline. The assumptions impose a conservative small rate.
example {p : ℝ} (hp : 0 < p) (hu : p < 1 / 2) (small : p ≤ Short.rate)
    (k : ℕ) (b : Merged.Deadline.Bits k) :
    let M := Mixed.Circuit.experiment hp hu
    Filter.Tendsto (fun m => M.bandRisk m m (Short.width m - 1) b) Filter.atTop (𝓝 0) := by
  apply (Mixed.Circuit.experiment hp hu).band_logarithmic small (fun _ => k) id
    _ _ (fun _ => b)
  · exact (Filter.eventually_ge_atTop 31).mono fun m h => Short.fits (by omega)
  have h : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  exact tendsto_const_nhds.div_atTop (by simpa using h)

namespace Probe

open Initialization.Rolling
open Filter

-- Even a change of distance at every invocation cannot keep
-- the joint error below 1/2 with one future row.
example {p : ℝ} (hp : 0 < p) (hu : p ≤ Row.rate) :
    ∃ K, ∀ k ≥ K, ∀ m : Fin k → ℕ,
      1 / 2 < statDist (Row.trials m (fun _ => 1) p) (Row.ideal m) := by
  obtain ⟨K,h⟩ := Row.fixed_failure hp hu 1 (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨K, fun k hk m => ?_⟩
  have t := (h k hk m (fun _ => 1) (fun _ => le_rfl)).2
  linarith only [t]

-- Both answers are deterministic and opposite on these draws,
-- including noise on the destructive readouts.
example {p : ℝ} (hp : 0 < p) (hu : p ≤ Joint.threshold) :
    ∀ᶠ m in atTop, p ^ 6 / 2 < Odds.chance p (Joint.Split (m := m) 1) := by
  apply Joint.separation hp hu
  norm_num
  linarith [pow_pos hp 6]

-- A nonempty set of sufficient lookaheads has a least element.
-- This conclusion uses the same decoder for the lower and upper
-- bounds, with strong quantification over the source in Enough.
example (k : ℕ) (hk : 0 < k) :
    ∃ B, IsLeast {b | Certified.Enough Certified.rate k (1 / 4) b} B ∧
      B ≤ Certified.distance k (1 / 4) := by
  obtain ⟨_,_,need⟩ := Certified.logarithmic Certified.rate_pos le_rfl
  obtain ⟨B,h,_,l⟩ := need hk (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num)
  exact ⟨B,h,l⟩

-- A joint receiver can act on all released blocks, including
-- their phase syndromes. It still has a bad input word at every
-- sufficiently large word length, even with variable distances.
example :
    ∃ K, ∀ k ≥ K, ∀ m : Fin k → ℕ, ∀ D : Loader.Receiver m,
      ∃ x, 3 / 4 < statDist (D.law (fun _ => 2) (1 / 1000) x) (Loader.Receiver.ideal x) := by
  obtain ⟨K,h⟩ := Loader.fixed_failure (show (0 : ℝ) < 1 / 1000 by norm_num)
    (by norm_num) 2 (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨K, fun k hk m D => ?_⟩
  obtain ⟨x,_,hx⟩ := h k hk m (fun _ => 2) (fun _ => le_rfl) D
  exact ⟨x,by linarith only [hx]⟩

end Probe

namespace Probe

open Initialization.Rolling
open Loader.Execution Filter

-- Simultaneous moving defects wash out the bit on a single
-- patch, even after the actual noisy destructive measurement.
example :
    Tendsto (fun m => statDist
      (Lanes.Track.law (1 / 1000) m 2 (Row.stages m 2)) (Read.ideal m))
      atTop (𝓝 (1 / 2)) :=
  Lanes.Track.fair_limit (by norm_num) (by norm_num) 2 (fun _ => 2) (fun _ => le_rfl)

-- The ideal adaptive experiment returns just the last bit.
example :
    statDist (Interference.program.law (ket 0)) (Interference.program.law (ket 1)) =
      Real.sqrt 2 / 4 := Interference.signal

-- Fix the first decision window to three reports and let
-- the other jobs keep the original distance-sized lookahead.
-- The same physical marks work for all four runs.
example {p : ℝ} (hp : 0 < p) (h : p ≤ Prepared.Buffered.rate) :
    ∃ N : ℕ, ∀ K ≥ N, ∃ r, ∀ Z : Location K r 1 6 → Stamp, ∃ x,
      let policy := single 2 (K + 2)
      let goal := Interference.program.law (ket x)
      1 / 8 ≤ statDist (parallelLaw (by decide) fitOne Interference.program policy Z p x) goal ∧
      statDist (longLaw (by decide) fitOne Interference.program policy Z p x) goal ≤ 1 / 32 ∧
      statDist (streamLaw (by decide) fitOne Interference.program policy Z p x) goal ≤ 1 / 64 ∧
      statDist (Interference.logLaw 2 Z p (1 / 32) x) goal ≤ 1 / 32 := by
  have t : (1 : ℝ) / 8 ≤ Real.sqrt 2 / 8 - (1 / 32) / 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have u : (1 / 32 : ℝ) / 2 ≤ 1 / 64 := by norm_num
  obtain ⟨N,g⟩ := Interference.separation hp h 2 (show (0 : ℝ) < 1 / 32 by norm_num)
    (by norm_num)
  refine ⟨N,?_⟩
  intro K hK
  obtain ⟨_,⟨r,hr⟩,all⟩ := g hK
  refine ⟨r,fun Z => ?_⟩
  obtain ⟨x,_,_,_,_,lo,hi,a,b⟩ := (all r hr).2 2 le_rfl Z
  exact ⟨x,t.trans lo,hi,a.trans u,b⟩

-- The upper bound covers the full reservation pool in a
-- three-step program on three inputs at every large distance.
example {p ε : ℝ} (hp : 0 < p) (hu : p ≤ Prepared.Buffered.rate)
    (he : 0 < ε) (ht : ε ≤ 1 / 4) :
    ∃ L : ℝ, ∀ K : ℕ, L ≤ K + (2 : ℝ) → ∃ r w, w ≤ Sizing.ceiling (K + 2) 3 ε ∧
      UniformAt (by decide : 0 < 3) (show Timed.Fits 3 by unfold Timed.Fits;decide) K r p ε w := by
  obtain ⟨L,_,g⟩ := logarithmic_at_distance hp hu
  refine ⟨L * (1 + Real.log ((3 : ℕ) / ε)),?_⟩
  intro K hK
  have t : L * (1 + Real.log ((3 : ℕ) / ε)) ≤ ((K + 2 : ℕ) : ℝ) := by
    push_cast
    exact hK
  obtain ⟨r,_,w,_,_,a,_,_,hw⟩ := g (by decide : 0 < 3) (by unfold Timed.Fits;decide) he ht t
  exact ⟨r,w,hw.trans (min_le_right ..),a.1⟩

-- A message consisting only of the projected emitted frames
-- makes the bits recoverable for the marked family with an
-- ideal receiver. Unknown physical labels are not sent.
example (k : ℕ) :
    ∃ P : Lanes.Message.Protocol 8 k k, ∀ x, statDist
      (Lanes.Message.law (fun _ => 2) (fun _ => 1) P (1 / 1000) x)
      (Loader.Receiver.ideal x) = 0 := by
  obtain ⟨_,P,_,g⟩ := Lanes.Message.scheme (m := 8) (le_refl k) (fun _ => 2)
    (fun _ => by decide) (show (0 : ℝ) ≤ 1 / 1000 by norm_num) (by norm_num)
  have e : Lanes.Message.durations 8 (fun _ : Fin k => 2) = fun _ => 1 := by
    funext i
    rfl
  exact ⟨P,fun x => by simpa only [e,Nat.sub_self,pow_zero,sub_self] using g x⟩

end Probe

end SurfaceTrellisThresholdTest
