/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfacePreparedOutside

/-!
# A preparation fault that the computation tolerates

The lone potential fault is fixed before every measurement. It
leaves the actual work state and the joint register outside their
respective codes with probability p. The complete adaptive law is
exactly the source law for every p, even p = 1.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (RowIndex PortIndex)
open Bell (Frame)
open Route (workJob marks corner)

namespace Corner

variable {K r n k : ℕ}

theorem correct (hk : 0 < k) (ok : ∀ b, ¬ Bad (path K r n hk) marks b)
    {Y : Type} [DecidableEq Y] (hn : 0 < n) (P : Logical.Circuit n Y k)
    (p : ℝ) (ψ : Logical.State n) :
    output (path K r n hk) marks hn P (Bell.LastPulse.weight p) ψ = P.law ψ := by
  funext y
  unfold output
  rw [Fintype.sum_bool, evaluate_eq _ _ hn P (ok true),
    evaluate_eq _ _ hn P (ok false), ← add_mul]
  simp [Bell.LastPulse.weight]

theorem experiment (hn : 0 < n) (hk : 0 < k) :
    ∃ (K r : ℕ), ∀ p : ℝ, 0 < p → p ≤ 1 →
      let f := path K r n hk
      let S := batch f marks true
      IsLocalStochastic (pathLaw f (Bell.LastPulse.weight p)) (fun _ => p) ∧
      (∑ t, Bell.LastPulse.weight p true * S.weight t) = p ∧
      S.Ensures (fun x =>
        (work (row f marks true x.1)).ket ∉ (surfaceCode (K + 1)).toStabCode.codeSpace ∧
        ∀ ψ, mass ψ = 1 → input f marks true x.1 ψ ∉ surfRegCode (n + 1) (K + 1)) ∧
      ∀ {Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k),
        (∀ b, Scheduled f marks hn P b) ∧
        ∀ ψ, output f marks hn P (Bell.LastPulse.weight p) ψ = P.law ψ := by
  obtain ⟨K, r, good⟩ := choose_clear n k 1
  have ok (b) := good (path K r n hk) marks b (by cases b <;> simp [path, Bell.LastPulse.path])
  refine ⟨K, r, ?_⟩
  intro p hp high f S
  refine ⟨Bell.LastPulse.coin _ hp.le high, ?_, every K r n hk, ?_⟩
  · rw [← Finset.mul_sum, S.total, mul_one]
    rfl
  intro Y _ P
  exact ⟨scheduled f marks hn P, correct hk ok hn P p⟩

end Corner

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
