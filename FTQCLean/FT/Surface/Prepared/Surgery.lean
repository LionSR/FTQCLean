/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Memory

/-!
# Native split and Bell recovery with prepared supplies

The measured bridge and the full native extraction histories feed
the decoder. Both surgery orientations are trace preserving with
any normalized inputs. The comparison retains every private word
and logical parity, even alongside an untouched reference.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Initialization (Block Square Kind)
open Bell (Allowed Single Sheet EndDraw packMask)
open Memory.Extraction (DeviceDraw MemoryDraw)
open Relay (Packet)

variable {R : Type} {m n : ℕ}

open Bell (MemTape MergeTape)
open SurfaceDual
open Initialization (chain)

variable {u : Line m} {D : R → EndDraw m} {v : Relay.Row m}

theorem split_tp (f : Merged.Ledger m m) : Kraus.IsTP (Merged.split f) := by
  refine Eq.trans ?_ (Bell.rawSplit_tp (Merged.history f))
  apply sum_congr rfl
  intro r _
  rw [← Merged.split_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm (star _), Merged.scalar_star, one_smul]

namespace Line

variable (s : Line m)

noncomputable def join (r : MergeTape m m) :=
  s.station.terminal (Bell.mergeDecode r.1) r.2 * Merged.split s.merge r.1

theorem join_tp : Kraus.IsTP s.join :=
  tp_pair (split_tp s.merge) (L := fun o => s.station.terminal (Bell.mergeDecode o))
    (fun _ => s.station.tp _)

noncomputable def surgery (g : Pair n) (r : MergeTape m m) :=
  PatchRegister.lift g.i g.j (g.oriented (s.join r))

theorem surgery_tp (g : Pair n) : Kraus.IsTP (s.surgery g) := by
  apply PatchRegister.lift_tp g.ne
  by_cases h : g.rough
  · simp only [Pair.oriented, h, ↓reduceIte]
    exact tp_after (tp_correct s.join_tp (A := fun _ => dual m)
      (fun _ => dual_isometry m)) (dual_isometry m)
  simpa only [Pair.oriented, h, Bool.false_eq_true, ↓reduceIte] using s.join_tp

end Line

theorem Valid.surgery (h : Valid D u v) (g : Pair n) (r : MergeTape m m) :
    Scanned.Phase (u.surgery g r) (Bell.surgery g (DeviceDraw.device v.base).merge v.last r) := by
  rw [h.merge]
  refine chain ?_ (Scanned.Phase.merge g u.merge v.last r)
  exact lift_phase _ _ (rotate_phase g ((h.station.same (Bell.mergeDecode r.1) r.2).mul
    (Scanned.Phase.refl _)))

open scoped Kronecker

theorem channel {J : Type} [Fintype J] [DecidableEq J] {a b : Bell.RegOp n m}
    (h : Scanned.Phase a b) (ρ : Bell.Joint n m J) : Bell.evolve a ρ = Bell.evolve b ρ := by
  obtain ⟨c, hc, rfl⟩ := h
  have unit : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hc, Complex.ofReal_one]
  rw [Bell.evolve, Bell.evolve, smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, unit, one_smul]

theorem record_channel {J : Type} [Fintype J] [DecidableEq J] (h : Valid D u v)
    (g : Pair n) (r : MergeTape m m) (ρ : Bell.Joint n m J) :
    Bell.evolve (u.surgery g r) ρ =
      Bell.evolve (Bell.surgery g (DeviceDraw.device v.base).merge v.last r) ρ :=
  channel (h.surgery g r) ρ

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
