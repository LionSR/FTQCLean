/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceTrellisUniform
import FTQCLean.FT.SurfaceTrellisPulse
import FTQCLean.FT.SurfaceTrellisLatency
import FTQCLean.FT.SurfaceTrellisDichotomy
import FTQCLean.FT.SurfaceTrellisCritical
import FTQCLean.FT.SurfaceTrellisBandLimit
import FTQCLean.FT.SurfaceTrellisComparison
import FTQCLean.FT.SurfaceCodeBufferedThreshold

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
This does not imply logical failure of the earlier decoder.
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
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) p →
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
