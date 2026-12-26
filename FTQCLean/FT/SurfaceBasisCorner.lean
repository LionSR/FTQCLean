/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceBasisStrike

/-!
# Fault tolerance from a raw input through destructive readout

The same corner is fixed before the physical seed or tape is known.
The fault carries its full probability even after the input and
factory records are included. The output is exact throughout this
experiment because the chosen distance handles either possible path.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Basis

open Relay (Packet PortIndex RowIndex Roots Seeds RegisterKet)
open Route (origins history comparison)
open Sweep.Latency (compile steps compile_correct)
open Sweep.Latency.Concurrent (group)
open Initialization (Block Square)

variable {K r n k : ℕ}
open Route (marks corner)
open Bell.LastPulse (weight corner_seen)

namespace Strike

theorem correct (hk : 0 < k) (i : Fin n) (ok : ∀ b, ¬ Bad (path K r hk i) marks b)
    {Y : Type} [DecidableEq Y] (hn : 0 < n) (P : Logical.Circuit n Y k)
    (p : ℝ) (x : Logical.Bits n) :
    output (path K r hk i) marks x hn hk P (Bell.LastPulse.weight p) =
      P.law (Logical.ket x) := by
  funext y
  unfold output
  rw [Fintype.sum_bool, evaluate_eq _ _ x hn hk P (ok true),
    evaluate_eq _ _ x hn hk P (ok false), ← add_mul]
  simp [Bell.LastPulse.weight]

theorem experiment (hn : 0 < n) (hk : 0 < k) :
    ∃ K r, ∀ (i : Fin n) (x : Logical.Bits n) (p : ℝ), 0 < p → p ≤ 1 →
      let f := path K r hk i
      let S := batch f marks x true
      IsLocalStochastic (pathLaw f (Bell.LastPulse.weight p)) (fun _ => p) ∧
      (∑ t, Bell.LastPulse.weight p true * S.weight t) = p ∧
      S.Ensures (fun t =>
        (blocks hk t.1 i.succ).ket ∉ (surfaceCode (K + 1)).toStabCode.codeSpace ∧
        input hk t.1 ∉ surfRegCode (n + 1) (K + 1)) ∧
      ∀ {Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k),
        (∀ b, Scheduled f marks x hn hk P b) ∧
        output f marks x hn hk P (Bell.LastPulse.weight p) = P.law (Logical.ket x) := by
  obtain ⟨K, r, good⟩ := choose_clear n k 1
  refine ⟨K, r, ?_⟩
  intro i x p hp high f S
  have ok (b) := good f marks b (by cases b <;> simp [f, path, Bell.LastPulse.path])
  refine ⟨Bell.LastPulse.coin _ hp.le high, ?_, every K r hk i x, ?_⟩
  · rw [← Finset.mul_sum, S.total, mul_one]
    rfl
  intro Y _ P
  exact ⟨scheduled f marks x hn hk P, correct hk i ok hn P p x⟩

end Strike

end Basis

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
