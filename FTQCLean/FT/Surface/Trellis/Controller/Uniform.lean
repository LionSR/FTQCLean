/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Compiled
import FTQCLean.FT.Surface.Trellis.Controller.Realized
import FTQCLean.FT.Surface.Trellis.RowContrast.IID

/-!
# The physical one-report law and its resources

The same branchwise certificates apply to arbitrary labels, even
at zero or bad mass. The bank is charged at peak occupancy. For
each short recovery or growth block we count the actual two-strobe
state, including the independently latched seam sign.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Timed.SpaceTime (Resources resources unitSpace unitVolume)
open Timed (depth)
open Frontier (Bounded maxBits)
open DecoderPort (Hold Joint holdCycle jointCycle)
open CodeGrowth SurfaceGrowth

structure Ports (K : ℕ) : Prop where
  memory : Bounded (Hold (K + 1) (K + 1)) (maxBits (K + 2))
  merge : Bounded (Joint (K + 1) (K + 1)) (maxBits (K + 2))
  strips : ∀ i : Fin K,
    Bounded (Relay.Strip.Books (G₁ (Nat.le_succ (i.val + 1))) (i.val + 1)) (maxBits (K + 2)) ∧
    Bounded (Relay.Strip.Books (G₂ (Nat.le_succ (i.val + 1))) (i.val + 1)) (maxBits (K + 2))
  stored : ∀ o : Memory.Reports (K + 1) (K + 1),
    Bell.memDecode o = DecoderPort.applyHold ((holdCycle (K + 1) (K + 1)).finish o)
  joint : ∀ o : Bell.SplitTape (K + 1) (K + 1),
    Bell.mergeDecode o = DecoderPort.applyJoint ((jointCycle (K + 1) (K + 1)).finish o.1)
  sign : ∀ o : Bell.MergeTape (K + 1) (K + 1),
    Bell.parity o = Frontier.parity ((jointCycle (K + 1) (K + 1)).finish o.1.1).2.2

theorem ports (K : ℕ) : Ports K where
  memory := (Frontier.hold _).weaken (by
    rw [show K + 1 + 1 = K + 2 by rfl]
    unfold maxBits
    omega)
  merge := Frontier.joint _
  strips := Frontier.stage
  stored := DecoderPort.hold_feedback
  joint := DecoderPort.joint_feedback
  sign := DecoderPort.sign_feedback

theorem uniform_threshold :
    0 < Prepared.rate ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hk : 0 < k) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let T := L * (1 + Real.log (N / ε))
      ∃ K r : ℕ, Ports K ∧ Resources K r n k T ∧
        (MemoryBank.bits K r (Timed.Pad.width n) : ℝ) ≤
          MemoryBank.width K * ((n + 1) * unitSpace T) ∧
        ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          (P : Logical.Circuit n Y k) (path : Ω → Finset (Timed.Space K r n k))
          (M : Timed.Marks Ω K r n k) (x : Logical.Bits n),
          (∀ ω : Ω, Realized path M x hk P ω T) ∧
          ∀ (μ : Ω → ℝ) (p : Timed.Space K r n k → ℝ),
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) p →
            (∀ l, p l ≤ Prepared.rate) →
            let actual := layoutLaw path M x hk P μ
            let ideal := P.law (Logical.ket x)
            actual = outputLaw path M x hk P μ ∧
            IsProbDist actual ∧ IsProbDist ideal ∧ statDist actual ideal ≤ ε := by
  obtain ⟨L, hL, choose⟩ := Prepared.parameters
  refine ⟨Prepared.rate_pos, L, hL, ?_⟩
  intro n k hk ε hε he N T
  have plan := choose (Timed.Pad.width n) k ε hε he
  rw [Timed.Pad.steps] at plan
  obtain ⟨K, r, hd, hr, pay⟩ := plan
  have h : Resources K r n k T := resources hd hr n hk
  refine ⟨K, r, ports K, h, MemoryBank.limit h, ?_⟩
  intro Ω Y _ _ _ P path M x
  refine ⟨fun ω => realized path M x hk P ω h, ?_⟩
  intro μ p hμ noise hp actual ideal
  have a : actual = outputLaw path M x hk P μ := forget path M x hk P μ
  refine ⟨a, ?_⟩
  rw [a]
  obtain ⟨act, target, tv⟩ := bound path M x hk P hμ noise hp
  exact ⟨act, target, tv.trans pay⟩

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
