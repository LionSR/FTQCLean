/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Corner

/-!
# Off-code execution under the same local-stochastic law

At positive probability the data enter the register outside the
code. The complete private tape weight remains exactly that
probability. Every adaptive circuit has the correct output law.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (RowIndex)
open Route (marks corner)
open Bell.LastPulse (corner_seen)
open Calendar (instant idOf jobTime beginAt)

namespace Strike

variable {K r n k : ℕ} (hk : 0 < k)

theorem experiment (n : ℕ) :
    ∃ K r, ∀ (i : Fin (Pad.width n)) (x : Logical.Bits n) (p : ℝ), 0 < p → p ≤ 1 →
      let f := Basis.Strike.path K r hk i
      let S := draw hk K r i ((Pad.choose n).bits x)
      instant hk (key hk K r i) + 1 = start K r ∧
      IsLocalStochastic (fiberWeight f (bernoulliWeight p)) (fun _ => p) ∧
      (∑ t, bernoulliWeight p true * S.weight t) = p ∧
      S.Ensures (fun v => Basis.input hk v ∉ surfRegCode (Pad.width n + 1) (K + 1)) ∧
      ∀ {Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k),
        (∀ ω, Implements f marks x hk P ω) ∧ outputLaw f marks x hk P (bernoulliWeight p) =
          P.law (Logical.ket x) := by
  obtain ⟨K, r, good⟩ := choose_clear (Pad.width n) k 1
  refine ⟨K, r, ?_⟩
  intro i x p hp high f S
  have ok (b) := good f (fuse marks) b (by
    cases b <;> simp [f, Basis.Strike.path, Bell.LastPulse.path])
  refine ⟨boundary hk _, Bell.LastPulse.coin _ hp.le high, ?_,
    (off hk K r i _).mono (fun _ h => h.2), ?_⟩
  · rw [← Finset.mul_sum, S.total, mul_one]
    rfl
  intro Y _ P
  refine ⟨implements f marks x hk P, ?_⟩
  funext y
  unfold outputLaw
  rw [Fintype.sum_bool, ideal _ _ x hk P (ok true),
    ideal _ _ x hk P (ok false), ← add_mul]
  simp [bernoulliWeight]

end Strike

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
