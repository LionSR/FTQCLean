/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Handoff
import FTQCLean.FT.Surface.Timed.Factory.Trial

/-!
# A faulty T load and its next merge

The compiled T instruction starts with a real packet load and an
immediate ZZ merge. Both are covered by the same occurrence table.
The load detector mark is sampled at its full probability.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (RowIndex Packet PortIndex)
open Bell (MemTape)
open Route (marks corner)
open Calendar (instant idOf)

namespace Detected

variable {K r n k : ℕ}


open Sweep.Latency (selectSite)

theorem phase_start {Y : Type} {w : ℕ} (s : Pad.Shift n w) (i : Fin n)
    (P : Logical.Circuit n Y k) :
    ∃ (a : Fin w) (tail : F2 → Controller (w + 1) 1 Y (8 * k + 6)),
      (s.source (.gate (.phase i) P)).compile selectSite =
        .step 0 (.read 0 .t) (fun _ =>
          .step 0 (.merge ⟨0, a.succ, (Fin.succ_ne_zero a).symm, false⟩) tail) := by
  cases s with
  | same => exact ⟨i, _, rfl⟩
  | plus => exact ⟨i.succ, _, rfl⟩

theorem experiment (n : ℕ) (hk : 0 < k) :
    ∃ K r, ∀ (j : Fin (8 * k)) (p : ℝ), 0 < p → p ≤ 1 →
      let f := path K r (Pad.width n) j
      IsLocalStochastic (fiberWeight f (bernoulliWeight p)) (fun _ => p) ∧
      instant hk (key K r (Pad.width n) j) + 1 = launch K j.val + duration K r ∧
      (∀ v : Stock K r (Pad.width n) k, ∀ y,
        word y (lines v j (Fin.succ 0)).station.base.feedback =
          y + Pi.single (corner K) 1) ∧
      ∀ {Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k) (x : Logical.Bits n),
        (∀ ω, Implements f marks x hk P ω) ∧ outputLaw f marks x hk P (bernoulliWeight p) =
          P.law (Logical.ket x) := by
  obtain ⟨K, r, good⟩ := choose_clear (Pad.width n) k 1
  refine ⟨K, r, ?_⟩
  intro j p hp h1 f
  have ok (b) := good f (fuse marks) b (by cases b <;> simp [f, path, Bell.LastPulse.path])
  refine ⟨Bell.LastPulse.coin _ hp.le h1, (last K r _ hk j).trans (delivery _ _ _).symm,
    fun v => flip v j, ?_⟩
  intro Y _ P x
  refine ⟨implements f marks x hk P, ?_⟩
  funext y
  unfold outputLaw
  rw [Fintype.sum_bool, ideal _ _ x hk P (ok true),
    ideal _ _ x hk P (ok false), ← add_mul]
  simp [bernoulliWeight]

end Detected

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
