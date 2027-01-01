/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Experiment
import FTQCLean.FT.Surface.Window.Controller.Front
import FTQCLean.FT.Surface.Window.Controller.Compiled
import FTQCLean.FT.Surface.Window.Decoder.PhysicalCut

/-!
# Adaptive surface-code threshold with rolling preparation feedback

The public compiled_threshold fixes the preparation drivers before
the physical noise model is given. One optional stamp represents a
whole gate occurrence. On every draw the simulator uses only the
marks of faulty gates. The same drivers serve every source program
and every distribution with the prescribed support bound.

Choose d = K + 2. During a quadratic-length initialization each
check family fits at most d+1 detector layers, commits one slice
and passes its future endpoints to the next fit. Its rolling state
takes at most 3(d+6)d² bits between solves. This also applies to
preparations for folded Y and distillation, including the two
strips of each growth step.

The preparation cutoff is the same as for the full-record theorem.
A cluster test changes the failure budget. A final-only comparison
has isolated data columns, so it incurs no second loss of rate.

A pair of finite controllers accepts one X/Z word per round.
Each reads its stream once in order, even on a bad draw. Each
local fit tests all patterns in order of a binary counter.
The column numbering is fixed independently of reports. For either
family the queue, accumulators, slice index and search state together
take at most (18d+36)d²+1 bits between candidate tests. At most
(3d²+1) · 2^(6(d+1)d²) candidates are tested per family.
A shared bank reserves 12d+28 bits per wire address, sufficient for
both families including startup and the held output. The address
is fixed for the lifetime of a job. The shared bank is updated
in place at offsets 10 and 20 of each 21-layer round. Only the
current layer's readouts enter a transition. The complete bank is
identical on tapes agreeing up to the preceding layer. It supplies
the final pulse and preserves every branch weight and packet. The
number of candidates tested across all jobs is fixed in advance.
The capacity bound excludes read-only matrices, arithmetic within
one candidate test and classical control outside these registers.

The remaining recoveries use the full short record of one gadget.
Memory and surgery take d noisy rounds and a destructive terminal.
Growth takes at most d noisy rounds per strip and a destructive
terminal. The local tape bounds include the bridge and Bell words.
No constant-width buffer, efficient classical solver or bound on the
storage of controller decisions is asserted.

The source has classical input, adaptive Clifford and T, readout
and reset, with a positive instruction budget. All fault labels
are sampled before private measurements. The joint support may be
correlated. Physical pairing and wire naming are unrestricted.
Decoding, classical control and wire naming have zero latency.
The earlier full-history threshold remains available.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Timed (depth)
open Timed.SpaceTime (Resources resources unitSpace unitVolume)

/-- Separate space, time and size bounds for the same implementation
and fault law. See Resources for overlap, early-preparation and ratio
bounds, Short for whole local tape bounds, and Realized for the shared
feedback bank and branchwise wire and controller certificates. -/
theorem uniform_threshold :
    0 < rate ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hk : 0 < k) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let T := L * (1 + Real.log (N / ε))
      ∃ K r : ℕ, Short K ∧ Resources K r n k T ∧
        (Fintype.card (Timed.SpaceTime.Wire K r (Timed.Pad.width n)) : ℝ) ≤ (n + 1) * unitSpace T ∧
        (depth K r k : ℝ) ≤ 27617 * T ^ 2 + 192 * k * T ∧
        (Fintype.card (Timed.Space K r n k) : ℝ) ≤ (n + 1) * k * unitVolume T ∧
        ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          (P : Logical.Circuit n Y k) (path : Ω → Finset (Timed.Space K r n k))
          (M : Timed.Marks Ω K r n k) (x : Logical.Bits n),
          (∀ ω : Ω, Realized path M x hk P ω T) ∧
          ∀ (μ : Ω → ℝ) (p : Timed.Space K r n k → ℝ),
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) p →
            (∀ l, p l ≤ rate) →
            let actual := layoutLaw path M x hk P μ
            let ideal := P.law (Logical.ket x)
            actual = outputLaw path M x hk P μ ∧
            IsProbDist actual ∧ IsProbDist ideal ∧ statDist actual ideal ≤ ε := by
  obtain ⟨L, hL, choose⟩ := parameters
  refine ⟨rate_pos, L, hL, ?_⟩
  intro n k hk ε hε he N T
  have plan := choose (Timed.Pad.width n) k ε hε he
  rw [Timed.Pad.steps] at plan
  obtain ⟨K, r, hd, hr, pay⟩ := plan
  have h : Resources K r n k T := resources hd hr n hk
  refine ⟨K, r, short K, h, h.space, h.time, h.volume, ?_⟩
  intro Ω Y _ _ _ P path M x
  refine ⟨fun ω => realized path M x hk P ω h, ?_⟩
  intro μ p hμ noise hp actual ideal
  have a : actual = outputLaw path M x hk P μ := forget path M x hk P μ
  refine ⟨a, ?_⟩
  rw [a]
  obtain ⟨act, target, tv⟩ := bound path M x hk P hμ noise hp
  exact ⟨act, target, tv.trans pay⟩

namespace Feedback

variable {K r n k : ℕ} {Ω Y : Type} [DecidableEq Y]
    (path : Ω → Finset (Timed.Space K r n k)) (M : Timed.Marks Ω K r n k)
    (x : Logical.Bits n) (C : Network path M ((Timed.Pad.choose n).bits x))
    (hk : 0 < k) (P : Logical.Circuit n Y k)

noncomputable def law [Fintype Ω] (μ : Ω → ℝ) (y : Y) :=
  ∑ ω, μ ω * run path M ((Timed.Pad.choose n).bits x) C ω (Timed.Pad.fits n) hk
    ((Timed.Pad.choose n).source P) y

theorem same_law [Fintype Ω] (h : Running path M ((Timed.Pad.choose n).bits x) C)
    (μ : Ω → ℝ) :
    law path M x C hk P μ = layoutLaw path M x hk P μ := by
  rw [forget]
  funext y
  unfold law outputLaw simulate
  simp only [h.output]

end Feedback

/-- The same threshold for the implementation with shared classical
storage. One fixed driver per job serves all physical draws and all
source programs. Resources bounds the wires, depth and volume. -/
theorem bank_threshold :
    0 < Prepared.rate ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hk : 0 < k) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let T := L * (1 + Real.log (N / ε))
      ∃ K r : ℕ, Short K ∧ Resources K r n k T ∧
        (Feedback.bits K r (Timed.Pad.width n) : ℝ) ≤ (12 * T + 28) * ((n + 1) * unitSpace T) ∧
        ∀ {Ω : Type} [Fintype Ω] (path : Ω → Finset (Timed.Space K r n k))
          (M : Timed.Marks Ω K r n k) (x : Logical.Bits n),
          ∃ C, Feedback.Running path M ((Timed.Pad.choose n).bits x) C ∧
            ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (P : Logical.Circuit n Y k),
              (∀ ω, Realized path M x hk P ω T) ∧
              ∀ (μ : Ω → ℝ) (p : Timed.Space K r n k → ℝ),
                (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) p →
                (∀ l, p l ≤ Prepared.rate) →
                let actual := Feedback.law path M x C hk P μ
                let ideal := P.law (Logical.ket x)
                actual = layoutLaw path M x hk P μ ∧
                  IsProbDist actual ∧ IsProbDist ideal ∧ statDist actual ideal ≤ ε := by
  obtain ⟨_, L, hL, choose⟩ := uniform_threshold
  refine ⟨Prepared.rate_pos, L, hL, ?_⟩
  intro n k hk ε hε he N T
  obtain ⟨K, r, short, h, _, _, _, use⟩ := choose n k hk ε hε he
  refine ⟨K, r, short, h, Feedback.bound h, ?_⟩
  intro Ω _ path M x
  obtain ⟨C, hC⟩ := Feedback.running path M ((Timed.Pad.choose n).bits x)
  refine ⟨C, hC, ?_⟩
  intro Y _ _ P
  obtain ⟨plan, result⟩ := use P path M x
  refine ⟨plan, ?_⟩
  intro μ p pos noise hp actual ideal
  have eq : actual = layoutLaw path M x hk P μ := Feedback.same_law path M x C hk P hC μ
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (result μ p pos noise (fun l => (hp l).trans rate_eq.ge)).2

/-- A fixed preparation network handles every representation of the
joint physical draw. The equalities hold even on bad draws, before
assuming local stochasticity. -/
theorem compiled_threshold :
    0 < Prepared.rate ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hk : 0 < k) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let T := L * (1 + Real.log (N / ε))
      ∃ K r : ℕ, Short K ∧ Resources K r n k T ∧
        (Feedback.bits K r (Timed.Pad.width n) : ℝ) ≤ (12 * T + 28) * ((n + 1) * unitSpace T) ∧
        (∀ x : Logical.Bits n, Feedback.Running Compiled.events Compiled.marks
          ((Timed.Pad.choose n).bits x) (Compiled.drivers K r n k x)) ∧
        ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          (P : Logical.Circuit n Y k) (path : Ω → Finset (Timed.Space K r n k))
          (M : Timed.Marks Ω K r n k) (x : Logical.Bits n) (μ : Ω → ℝ),
            let actual := Compiled.law path M x hk P μ
            let ideal := P.law (Logical.ket x)
            (∀ ω, Realized path M x hk P ω T ∧
              Compiled.run x hk P (Compiled.encode (path ω) (M ω)) = simulate path M x hk P ω) ∧
            actual = layoutLaw path M x hk P μ ∧
            ∀ p : Timed.Space K r n k → ℝ,
              (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) p →
              (∀ l, p l ≤ Prepared.rate) →
              IsProbDist actual ∧ IsProbDist ideal ∧ statDist actual ideal ≤ ε := by
  obtain ⟨_, L, hL, choose⟩ := uniform_threshold
  refine ⟨Prepared.rate_pos, L, hL, ?_⟩
  intro n k hk ε hε he N T
  obtain ⟨K, r, short, h, _, _, _, use⟩ := choose n k hk ε hε he
  refine ⟨K, r, short, h, Feedback.bound h, Compiled.running K r n k, ?_⟩
  intro Ω Y _ _ _ P path M x μ actual ideal
  have eq : actual = layoutLaw path M x hk P μ := Compiled.agrees_law path M x hk P μ
  obtain ⟨plan, bound⟩ := use P path M x
  refine ⟨fun ω => ⟨plan ω, Compiled.agrees path M x hk P ω⟩, eq, ?_⟩
  intro p pos noise hp
  rw [eq]
  exact (bound μ p pos noise (fun l => (hp l).trans rate_eq.ge)).2

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
