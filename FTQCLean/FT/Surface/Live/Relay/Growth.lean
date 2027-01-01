/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Extension

/-!
# Both live growth regions of one factory stage

The incoming mask extends by zero when adding the first strip. A
first Bell terminal outputs the rectangular mask used when adding
the second strip. The second terminal hands its square output
directly to the next stage or to a parent. The operational circuit
has no incoming frame parameter.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal
open HGP.OpenPatch (Qubit)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open SurfaceGrowth
open Memory.Extraction (GrowthDraw rectRound)
open Expansion.Lines (addZeros addPluses)

namespace Strip

variable {P Q U : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  [Fintype U] [DecidableEq U]

theorem with_fresh {K V : QubitOp P} (e : Q ↪ P) (plus : Bool) {a : Bell.Mask Q}
    {b : Bell.Mask P} (h : Scales (K * pa (push e a)) (pa b * V)) :
    Scales ((K * Expansion.fresh e plus) * pa a) (pa b * (V * Expansion.fresh e plus)) := by
  rw [Matrix.mul_assoc, fresh_pa, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact h.right _

theorem chain {K V : Matrix (P → F2) (Q → F2) ℂ} {L W : Matrix (U → F2) (P → F2) ℂ}
    {a : Bell.Mask Q} {b : Bell.Mask P} {c : Bell.Mask U}
    (h : Scales (K * pa a) (pa b * V)) (g : Scales (L * pa b) (pa c * W)) :
    Scales (L * K * pa a) (pa c * (W * V)) := by
  rw [Matrix.mul_assoc]
  refine (h.left _).trans ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact g.right _

end Strip

structure Stage (k : ℕ) where
  scans : GrowthDraw k
  left : Bell.Draw (Qubit (k + 2) (k + 1))
  right : Bell.Draw (Qubit (k + 2) (k + 2))

namespace Stage

abbrev Half (k b : ℕ) := Strip.Tape (Qubit (k + 2) b) (RX (k + 2) b) (RZ (k + 2) b) (k + 1)
abbrev Tape (k : ℕ) := Half k (k + 1) × Half k (k + 2)

noncomputable instance halfFinite (k b : ℕ) : Fintype (Half k b) := by
  unfold Half Strip.Tape Expansion.Reports Expansion.Readings Bell.Mask
  infer_instance

noncomputable instance tapeFinite (k : ℕ) : Fintype (Tape k) := instFintypeProd _ _

variable {k : ℕ} (s : Stage k) (a : Single (k + 1))

noncomputable def x₁ := edges ((rectRound _ _).xHistory (GrowthDraw.a s.scans))
  (Strip.push (addZeros k) a).1 s.left.arrive.1

noncomputable def z₁ := edges ((rectRound _ _).zHistory (GrowthDraw.a s.scans))
  (Strip.push (addZeros k) a).2 s.left.arrive.2

noncomputable def x₂ := edges ((rectRound _ _).xHistory (GrowthDraw.b s.scans))
  (Strip.push (addPluses k) s.left.release).1 s.right.arrive.1

noncomputable def z₂ := edges ((rectRound _ _).zHistory (GrowthDraw.b s.scans))
  (Strip.push (addPluses k) s.left.release).2 s.right.arrive.2

noncomputable def lines : Expansion.Lines k where
  x₁ := F2.support (s.x₁ a)
  z₁ := F2.support (s.z₁ a)
  x₂ := F2.support s.x₂
  z₂ := F2.support s.z₂

noncomputable def first :=
  Strip.circuit (G₁ (Nat.le_succ (k + 1))) (rectRound _ _) (GrowthDraw.a s.scans)
    (Frontier.leftX k).decoder (Frontier.leftZ k).decoder s.left

noncomputable def second :=
  Strip.circuit (G₂ (Nat.le_succ (k + 1))) (rectRound _ _) (GrowthDraw.b s.scans)
    (Frontier.rightX k).decoder (Frontier.rightZ k).decoder s.right

noncomputable def op (r : Tape k) :=
  (s.second r.2 * Expansion.fresh (addPluses k) true) *
    (s.first r.1 * Expansion.fresh (addZeros k) false)

theorem complete : Kraus.IsTP s.op := by
  have left : Kraus.IsTP s.first := Strip.complete _ _ _ _ _ _
  have right : Kraus.IsTP s.second := Strip.complete _ _ _ _ _ _
  exact tp_pair (tp_after left (Expansion.fresh_iso (addZeros k) false))
    (L := fun _ i => s.second i * Expansion.fresh (addPluses k) true)
    (fun _ => tp_after right (Expansion.fresh_iso (addPluses k) true))

noncomputable def process : Process (PatchWord (k + 1)) (PatchWord (k + 2)) Unit :=
  ⟨Tape k, fun _ => (), s.op, s.complete⟩

noncomputable def view (r : Tape k) : Expansion.FullTape k :=
  (Strip.view (G₁ (Nat.le_succ (k + 1))) r.1, Strip.view (G₂ (Nat.le_succ (k + 1))) r.2)

set_option maxHeartbeats 800000 in
-- Conversion compares the rectangular checks with the dependent decoder types.
theorem left_scale (r : Tape k) :
    Scales (s.first r.1 * pa (Strip.push (addZeros k) a))
      (pa s.left.release * (s.lines a).left (view r).1) := by
  unfold Expansion.Lines.left
  rw [show F2.indicator (s.lines a).x₁ = s.x₁ a from F2.indicator_support _,
    show F2.indicator (s.lines a).z₁ = s.z₁ a from F2.indicator_support _]
  exact Strip.circuit_scale (G₁ (Nat.le_succ (k + 1))) (rectRound _ _)
    (GrowthDraw.a s.scans)
    (Frontier.leftX k).decoder (Frontier.leftZ k).decoder
    s.left rfl rfl (Strip.push (addZeros k) a) r.1

set_option maxHeartbeats 800000 in
-- As above for the second strip, with the left release on the old sites.
theorem right_scale (r : Tape k) :
    Scales (s.second r.2 * pa (Strip.push (addPluses k) s.left.release))
      (pa s.right.release * (s.lines a).right (view r).2) := by
  unfold Expansion.Lines.right
  rw [show F2.indicator (s.lines a).x₂ = s.x₂ from F2.indicator_support _,
    show F2.indicator (s.lines a).z₂ = s.z₂ from F2.indicator_support _]
  exact Strip.circuit_scale (G₂ (Nat.le_succ (k + 1))) (rectRound _ _)
    (GrowthDraw.b s.scans)
    (Frontier.rightX k).decoder (Frontier.rightZ k).decoder
    s.right rfl rfl (Strip.push (addPluses k) s.left.release) r.2

theorem stage_scale (r : Tape k) :
    Scales (s.op r * pa a) (pa s.right.release * (s.lines a).apply (view r)) :=
  Strip.chain (Strip.with_fresh (addZeros k) false (s.left_scale a r))
    (Strip.with_fresh (addPluses k) true (s.right_scale a r))

open SurfaceDelivery

theorem correct (ok : ¬ (s.lines a).Bad) (r : s.process.Tape) :
    ∃ c : ℂ, s.process.run (pa a *ᵥ magicPatch (k + 1)) r =
      c • pa s.right.release *ᵥ magicPatch (k + 2) := by
  change Tape k at r
  obtain ⟨b, hb⟩ := s.stage_scale a r
  obtain ⟨c, hc⟩ := (s.lines a).correct ok (view r)
  change (s.lines a).apply (view r) *ᵥ _ = _ at hc
  refine ⟨b * c, ?_⟩
  change s.op r *ᵥ _ = _
  rw [Matrix.mulVec_mulVec, hb, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hc,
    Matrix.mulVec_smul, smul_smul]

end Stage

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
