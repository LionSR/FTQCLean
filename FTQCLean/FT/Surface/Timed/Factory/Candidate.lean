/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Round

/-!
# Output of a synchronized round

The disposition is exactly the four reported check bits. Each tape
has its actual squared norm including the destructive disposal of
the five non-target patches. A zero-weight vector never produces
an acceptance witness.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Relay (Supplies)

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (Packet)
open Bell (Single Allowed EndDraw)
open Initialization (Block Square)
variable {R : Type} {m : ℕ} {D : R → EndDraw m}

open SurfaceDelivery
open Relay (Sound FactorsOut)
open Bell (Frame Live)

noncomputable def raw (s : Panel m) (p : Supplies m) : Factory.Batch (SurfReg 6 m) m :=
  (round s p).bind (takeTarget m)

/-- A branch delivers only when all four check bits vanish. -/
noncomputable def candidate (s : Panel m) (p : Supplies m) : Draw (Option (Packet m)) :=
  (raw s p).draw (Setup.start s) (Setup.mass_start s) fun r =>
    if (raw s p).value r then some (pack ((raw s p).run (Setup.start s) r)) else none

theorem candidate_weight (s : Panel m) (p : Supplies m) (r : (candidate s p).Tape) :
    (candidate s p).weight r = mass ((raw s p).run (Setup.start s) r) := rfl

theorem candidate_flag (s : Panel m) (p : Supplies m) (r : (candidate s p).Tape) :
    (candidate s p).value r = none ↔ (round s p).value r.1 ≠ 0 := by
  change (if decide ((round s p).value r.1 = 0) then some _ else none) = none ↔ _
  split <;> simp_all

variable {s : Panel m} {d : Relay.Panel m} {p : Supplies m} {q : Children m}

theorem raw_branch (ok : ∀ j, Valid D (s j) (d j)) (hp : ∀ u, (p u).Carries D (q u))
    (r : (raw s p).Tape) (nz : (raw s p).run (Setup.start s) r ≠ 0) :
    ∃ (y : Four) (f : Factors) (a : Single m) (c : ℂ),
      (raw s p).value r = decide (y = 0) ∧ Supported q f ∧ Allowed D a ∧
        (raw s p).run (Setup.start s) r = c • pa a *ᵥ decodedKet m (result (post f) y) := by
  unfold raw at r nz ⊢
  let t := r.1
  obtain ⟨a, ha, z, hz⟩ := Setup.ready ok
  have live : (round s p).run (a.op *ᵥ encode m prep) t ≠ 0 := by
    intro zero
    apply nz
    rw [Process.run_bind, hz, Process.run_smul, zero, smul_zero, Process.run, Matrix.mulVec_zero]
  obtain ⟨u, hu, _, b, hb, c, hc⟩ := round_follows ok hp a ha (encode_mem m prep) t live
  let V := fun i => (d i).compare
  have good : ∀ i, ¬ (V i).Bad := fun i => (ok i).row.clear
  obtain ⟨f, x, hf, hx⟩ := Factory.round_branch good q u
  let y := (Factory.round V q).value u
  have right : FactorsOut (decodedKet m (result (post f) y))
      ((Factory.round V q).run (encode m prep) u) := by
    rw [hx]
    exact (FactorsOut.checked_target m (post f) y).smul x
  have physical : FactorsOut (pa (b target) *ᵥ decodedKet m (result (post f) y))
      ((round s p).run (Setup.start s) t) := by
    rw [hz, Process.run_smul, hc]
    exact ((right.frame b).smul c).smul z
  obtain ⟨w, hw⟩ := physical.take r.2
  refine ⟨y, f, _, w, ?_, hf, hb target, ?_⟩
  · change decide ((round s p).value t = 0) = decide (y = 0)
    exact congrArg (fun w => decide (w = 0)) hu
  · rw [Process.run_bind]
    exact hw

theorem candidate_sound (ok : ∀ j, Valid D (s j) (d j))
    (hp : ∀ u, (p u).Carries D (q u))
    {E : Finset QRM15Point} (h : #E ≤ 2) (clean : ∀ u ∉ E, (q u).Perfect) :
    (candidate s p).Ensures (Sound D) := by
  refine Process.ensures_draw _ _ _ _ _ fun r live => ?_
  obtain ⟨y, f, a, c, bit, hf, ha, he⟩ := raw_branch ok hp r live
  intro v hv
  split at hv
  · next hx =>
    have hz : y = 0 := of_decide_eq_true (bit.symm.trans hx)
    subst y
    obtain ⟨b, hb⟩ := accepted_result h f fun u hu => hf u (clean u hu)
    rw [← Option.some.inj hv]
    exact pack_good live ha (c := c * (b / invRoot))
      (by rw [he, decoded_phase _ _ hb, Matrix.mulVec_smul, smul_smul])
  · contradiction

theorem candidate_present (ok : ∀ j, Valid D (s j) (d j))
    (hp : ∀ u, (p u).Carries D (q u))
    (clean : ∀ u, (q u).Perfect) : (candidate s p).Ensures (fun x => x ≠ none) := by
  refine Process.ensures_draw _ _ _ _ _ fun r live => ?_
  obtain ⟨y, f, a, c, bit, hf, _, he⟩ := raw_branch ok hp r live
  have one : f = 1 := funext fun u => hf u (clean u)
  have hz : y = 0 := by
    by_contra no
    apply live
    rw [he, one]
    simp [decodedKet, rejected_result no]
  simp [bit, hz]

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
