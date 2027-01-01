/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Uniform
import FTQCLean.FT.Surface.Trellis.Preparation.Pulse
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Latency
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Dichotomy
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Critical
import FTQCLean.FT.Surface.Trellis.BandDecoder.Limit
import FTQCLean.FT.Surface.Trellis.Controller.Comparison
import FTQCLean.FT.Surface.Loader.DistanceWindow
import FTQCLean.FT.Surface.Loader.Sizing
import FTQCLean.FT.Surface.Loader.Interference
import FTQCLean.FT.Surface.Loader.FrameMessage
import FTQCLean.FT.Surface.Rolling.Lookahead.Threshold
import FTQCLean.FT.Surface.Rolling.Lookahead.Separation
import FTQCLean.FT.Surface.Register.Thresholds.Buffered

/-!
# Adaptive surface-code threshold with single-pass syndrome decoding

One round of raw readouts enters at a time. The Z reads arrive
before the X reads. There is no future query, traceback or final
pass over a tape. Each preparation updates the committed Pauli
frame and carries a table of relative costs, indexed by the
possible spatial frames. The residual endpoint is included by
XOR in the next update. Reset is local to a new reservation.
A single classical bank serves even overlapping preparations.

For memory, surgery and growth there is one previous check word
per port and a score for each pair of boundary syndrome and frame
(or sign). A transition tests only columns starting on its slice.
The destructive terminal presents a final spatial word. The merge
sign uses a separate initial latch and a table, and is decided
after the scheduled noisy joint rounds. It is not due a constant
number of rounds after the seam opens.

This is fixed raw lookahead with extra classical state. The bounds
count stored bits between transitions. They are exponential in
patch area and exclude read-only tables, within-step workspace and
the general classical program. The finite minimizations are exact
and the model gives classical control zero latency. No claim of a
small-memory or efficient decoder is made.

One optional joint Pauli stamp per elementary occurrence is sampled
before the measurement outcomes. Correlation subject to the local
stochastic bound is allowed. The independent version uses the same
fault probability at every occurrence. All unselected routes and
private measurement branches retain their original weights.

Inputs are classical. The adaptive Clifford and T program includes
readout and reset. Connectivity and wire naming are unrestricted.
Quantum space, depth and size are for the shared physical calendar.

The separate deadline converse concerns newly measured ZZ on two
encoded inputs with an unknown logical parity. The bit is final
after w report pairs, however long the physical merge continues.
This includes committing the bit of a first-slice rolling fit.
The single-pass construction has a later sign deadline.

In Merged.Deadline.Mixed, Source.sharp gives the exact minimax
word risk even with arbitrary finite disclosure after each answer.
Circuit.law uses independent physical occurrences, depolarizing
single and paired gates, idle noise and preparation and readout
flips. Circuit.separation gives limiting error 1 - 2^(-k) for
fixed w and zero for logarithmic w at small fixed positive rate.
For the actual band solution, Source.band_failure is uniform in
distance and Source.band_logarithmic covers every input word
with a sublinear number of signs. The upper bound uses only
the measured prefix, without a clean terminal syndrome.

Readout.exact_risk and the exponent results give the binomial
formula and sharp leading logarithmic constant when only seam
readouts are noisy. Both models concern the sign on fresh
encoded pairs. Early signs give no guarantee about the outgoing
quantum frame. The adaptive compiler keeps its original timing.

For preparation, Comparison.contrast compares two events on the
same draw of the full circuit. Fix any lookahead for the previous
sparsity test. At sufficiently large selected distance, the test
fails at a given input patch with arbitrarily high probability
even while the streaming machine produces the ideal output law.
That test alone gives no logical error bound from below.

For the actual rolling preparation decoder, see
Initialization.Rolling. The experiment prepares a fresh zero
patch of distance d = m + 1 with its usual d² + m² + 1 noisy
report pairs, then destructively reads every data qubit and
decodes the word. It keeps every private branch. At each cut
the finite minimum sees the current detector row and at most b
future rows. It commits the first slice, carries the XOR of
its future endpoints and accumulates the Pauli correction.
A bounded raw queue, the initial word and a fitted offset
resolve the open boundaries. There is no terminal check oracle.

Row.fixed_failure gives output error tending to one for a
growing number of independent such calls with any bounded b,
uniformly over all choices of distances. Every physical site
has an independent Bernoulli support bit of common rate p.
Each preparation site has a nonidentity Pauli type fixed in
advance by location and schedule. The destructive readouts
flip independently at p. These types are inhomogeneous.
Joint.separation compares both controllers on the same draws.
On an event of asymptotically positive probability the rolling
result is certainly one and the streaming result certainly zero.

Certified.logarithmic bounds the least sufficient b for the
whole k-bit word when one may choose a common distance. For
fixed sufficiently small positive p, the order is log(k/ε)
for ε bounded away from one. The upper bound permits correlated
supports under the per-call local stochastic constraint.
Certified.larger_distance allows separate distance and horizon
choices. These results concern this particular fresh preparation
and destructive readout policy. Its behavior under homogeneous
depolarizing noise remains open.

Rolling.Loader uses the actual private-bit feedback pulse,
with its lookahead as a parameter. At b = d it reduces to the
basis loader in the buffered compiler. On the paired draw,
keeping the other faults and omitting both endpoint strings,
the opposite input produces the same released state up to a
global phase. This is true for every positive-weight tape.
If the strings would overlap, a final logical X suffices.

Loader.fixed_failure and Loader.necessary allow arbitrary
joint processing of the released blocks. A receiver has no
separate copy of the input, hidden marks or discarded tapes,
and its output law respects independent global phases. It can
use independent auxiliary systems and randomness. At any
0 < p ≤ 1/2 in this marked model the worst-case word error
tends to one at bounded lookahead. The marks are fixed once
per distance and width for both values of the input.

Rolling.Lanes.Track uses simultaneous faults on rows separated
by 2b+3. Every minimum avoids vertical edges for these records.
The numeric tie rule makes each such row independent of the
others even when several minima exist. The committed decisions
move the residuals across the patch. Track.fair_limit gives
single-patch TV tending to 1/2 with noisy destructive readout.
Track.logarithmic bounds the necessary and sufficient lookahead
at each sufficiently large prescribed distance.

Rolling.Lanes.Message.sharp gives the cost of retaining extra
information about these preparations. For k patches, retaining
s ≤ k bits gives limiting worst-input error 1 - 2^(s-k) at
fixed k. The converse even grants an omniscient sender. One
attaining strategy keeps a single column parity of the emitted
X frame per selected patch. Its receiver has ideal measurements
after the noisy preparations. This strategy uses the particular
mark geometry and does not cover the noisy destructive readout.

Rolling.Loader.Execution uses the timed controller, allowing
different input horizons and a common horizon for all other
preparations. At b = d it agrees with the buffered compiler.
Execution.erasure bounds the distance between output laws for
any two words differing only on bounded-lookahead slots, for
any subsequent adaptive circuit and factory level. Under the
specified fixed marks, the bound decays exponentially in d
per differing input. Execution.Interference.separation compares
four policies on one actual adaptive H, T, H and reset program.

Execution.logarithmic_at_distance gives matching logarithmic
orders for n inputs and n instructions with Timed.Fits n.
Above a constant multiple of 1 + log(n/ε), the least sufficient
lookahead has order log(nd/ε). Necessity uses only the initial
data slots. Sufficiency takes one horizon on the whole pool.
It allows the original correlated local stochastic model.
The measurement calendar, sign latency, connections and ideal
classical control are unchanged.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Timed.SpaceTime (Resources unitSpace)
open Buffered.Compiled (Pattern events marks)

/-- One choice of physical dimensions and one controller per input
word work for every program, every marked seed space and every joint
law in the stated rate class. The size bounds are in Resources. -/
theorem compiled_threshold :
    0 < Prepared.rate ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hk : 0 < k) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let T := L * (1 + Real.log (N / ε))
      ∃ K r : ℕ, Ports K ∧ Resources K r n k T ∧
        (MemoryBank.bits K r (Timed.Pad.width n) : ℝ) ≤
          MemoryBank.width K * ((n + 1) * unitSpace T) ∧
        ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          (P : Logical.Circuit n Y k) (path : Ω → Finset (Timed.Space K r n k))
          (M : Timed.Marks Ω K r n k) (x : Logical.Bits n) (μ : Ω → ℝ),
          let actual := Compiled.law path M x hk P μ
          let ideal := P.law (Logical.ket x)
          (∀ ω, Realized path M x hk P ω T ∧
            Compiled.run x hk P (Buffered.Compiled.encode (path ω) (M ω)) =
              simulate path M x hk P ω) ∧
          actual = layoutLaw path M x hk P μ ∧
          ∀ p : Timed.Space K r n k → ℝ,
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) p →
            (∀ l, p l ≤ Prepared.rate) →
            IsProbDist actual ∧ IsProbDist ideal ∧ statDist actual ideal ≤ ε := by
  obtain ⟨pos, L, hL, choose⟩ := uniform_threshold
  refine ⟨pos, L, hL, ?_⟩
  intro n k hk ε hε he N T
  obtain ⟨K, r, port, h, bank, use⟩ := choose n k hk ε hε he
  refine ⟨K, r, port, h, bank, ?_⟩
  intro Ω Y _ _ _ P path M x μ actual ideal
  have eq : actual = layoutLaw path M x hk P μ := Compiled.agrees_law path M x hk P μ
  obtain ⟨plan, limit⟩ := use P path M x
  refine ⟨fun ω => ⟨plan ω, Compiled.agrees path M x hk P ω⟩, eq, ?_⟩
  intro p hμ noise hp
  rw [eq]
  exact (limit μ p hμ noise hp).2

noncomputable def independent {n k : ℕ} {Y : Type} [DecidableEq Y] (K r : ℕ)
    (x : Logical.Bits n) (hk : 0 < k) (P : Logical.Circuit n Y k)
    (p : ℝ) (a : Stamp → ℝ) (y : Y) :=
  ∑ z : Pattern (Timed.Space K r n k), Marked.law p a z * Compiled.run x hk P z y

/-- IID marked occurrences at any common rate up to the constant.
The mark can correlate the two ports of the same gate. -/
theorem iid_threshold :
    0 < Prepared.rate ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hk : 0 < k) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let T := L * (1 + Real.log (N / ε))
      ∃ K r : ℕ, Ports K ∧ Resources K r n k T ∧
        (MemoryBank.bits K r (Timed.Pad.width n) : ℝ) ≤
          MemoryBank.width K * ((n + 1) * unitSpace T) ∧
        ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (P : Logical.Circuit n Y k)
          (x : Logical.Bits n) (p : ℝ) (a : Stamp → ℝ),
          0 ≤ p → p ≤ Prepared.rate → (∀ u, 0 ≤ a u) → (∑ u, a u) = 1 →
          let actual := independent K r x hk P p a
          let ideal := P.law (Logical.ket x)
          (∀ z : Pattern (Timed.Space K r n k),
            Realized events marks x hk P z T ∧
            Compiled.run x hk P z = simulate events marks x hk P z) ∧
          IsProbDist actual ∧ IsProbDist ideal ∧ statDist actual ideal ≤ ε := by
  obtain ⟨pos, L, hL, choose⟩ := compiled_threshold
  refine ⟨pos, L, hL, ?_⟩
  intro n k hk ε hε he N T
  obtain ⟨K, r, port, h, bank, use⟩ := choose n k hk ε hε he
  refine ⟨K, r, port, h, bank, ?_⟩
  intro Y _ _ P x p a hp hu ha norm actual ideal
  have hl := hu.trans Prepared.rate_le_one
  obtain ⟨plan, _, bound⟩ := use (Ω := Pattern (Timed.Space K r n k)) P events marks x
    (Marked.law p a)
  have e := bound (fun _ => p) (Marked.nonneg hp hl ha)
    (Marked.stochastic hp hl norm) (fun _ => hu)
  have eq : actual = Compiled.law (Ω := Pattern (Timed.Space K r n k)) events marks
      x hk P (Marked.law p a) := by
    funext y
    unfold Compiled.law
    simp only [Buffered.Compiled.round_trip]
    rfl
  refine ⟨fun z => ?_, ?_⟩
  · simpa only [Buffered.Compiled.round_trip] using plan z
  rw [eq]
  exact e

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
