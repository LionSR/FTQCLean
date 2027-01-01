/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Growth

/-!
# A factory leaf with no terminal test

The raw circuit has 25 locations. Start with its actual normalized
output, apply both physical growth strips at each new distance, then
use the Born draw directly. A release from the last square strip is
allowed to remain on the packet. At zero growth steps the input is
simply the output of the raw encoder.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open SurfaceDelivery

abbrev Stages (K : ℕ) := (i : Fin K) → Stage i.val

namespace Stages

variable {K : ℕ}

/-- The proof frame at a cut depends on the physical draw alone. -/
def frame (s : Stages K) : (j : ℕ) → j ≤ K → Single (j + 1)
  | 0, _ => 0
  | j + 1, h => (s ⟨j, h⟩).right.release

def outputFrame (s : Stages K) := frame s K le_rfl

noncomputable def lines (s : Stages K) (i : Fin K) :=
  (s i).lines (frame s i.val i.isLt.le)

noncomputable def grow : (K : ℕ) → Stages K → Process (PatchWord 1) (PatchWord (K + 1)) Unit
  | 0, _ => Process.ret _ ()
  | k + 1, s => (grow k fun i => s i.castSucc).thenDo (s (Fin.last k)).process

theorem before_stage (s : Stages (K + 1)) :
    outputFrame (fun i : Fin K => s i.castSucc) = frame s K (Nat.le_succ K) := by
  cases K <;> rfl

theorem prefix_lines (s : Stages (K + 1)) (i : Fin K) :
    lines (fun j : Fin K => s j.castSucc) i = lines s i.castSucc := by
  rcases i with ⟨_|j, h⟩ <;> rfl

theorem lands (s : Stages K) (ok : ∀ i, ¬ (lines s i).Bad) (r : (grow K s).Tape) :
    ∃ c : ℂ, (grow K s).run (magicPatch 1) r =
      c • pa (outputFrame s) *ᵥ magicPatch (K + 1) := by
  induction K with
  | zero =>
    refine ⟨1, ?_⟩
    simp [grow, Process.ret, Process.run, outputFrame, frame]
  | succ k ih =>
    simp only [grow, Process.thenDo] at r ⊢
    have clear (i : Fin k) : ¬ (lines (fun j : Fin k => s j.castSucc) i).Bad := by
      rw [prefix_lines]
      exact ok _
    obtain ⟨a, ha⟩ := ih (fun j => s j.castSucc) clear r.1
    rw [before_stage] at ha
    obtain ⟨b, hb⟩ := (s (Fin.last k)).correct (frame s k (Nat.le_succ k)) (ok (Fin.last k)) r.2
    refine ⟨a * b, ?_⟩
    rw [Process.run_bind, ha, Process.run_smul, mul_smul]
    exact congrArg (a • ·) hb

end Stages

structure Leaf (K : ℕ) where
  raw : Raw.Idle.Faults
  path : Stages K

namespace Leaf

variable {K : ℕ} {R : Type} (s : Leaf K)

noncomputable def draw : Draw (Packet (K + 1)) :=
  (Stages.grow K s.path).draw (Raw.Idle.run s.raw) (Raw.Idle.run_unit _) fun r =>
    Packet.pack ((Stages.grow K s.path).run (Raw.Idle.run s.raw) r)

def Bad : Prop := s.raw ≠ 0 ∨ ∃ i, (Stages.lines s.path i).Bad

theorem weight (r : s.draw.Tape) :
    s.draw.weight r = mass ((Stages.grow K s.path).run (Raw.Idle.run s.raw) r) := rfl

theorem good {D : R → EndDraw (K + 1)}
    (ok : ¬ s.Bad) (ha : Allowed D (Stages.outputFrame s.path)) :
    s.draw.Ensures (Packet.Good D) := by
  simp only [Bad, not_or, not_not, not_exists] at ok
  refine Process.ensures_draw _ _ _ _ _ fun r live => ?_
  obtain ⟨a, h⟩ := Stages.lands s.path ok.2 r
  obtain ⟨b, e⟩ := delivered_ketT (K + 1)
  refine Packet.good live ha (c := ((Real.sqrt (mass (magicPatch 1)) : ℂ)⁻¹) * a * b) ?_
  rw [ok.1, ← Raw.Idle.clean, normalized, ite_eq_right (Expansion.magic_ne _), Process.run_smul,
    h, e, Matrix.mulVec_smul, smul_smul, smul_smul]
  rfl

end Leaf

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
