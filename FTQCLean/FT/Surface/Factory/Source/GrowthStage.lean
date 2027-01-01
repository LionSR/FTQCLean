/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Source.Fresh
import FTQCLean.FT.Surface.Factory.Source.GrowthTP
import FTQCLean.FT.Surface.Trellis.Scan.Growth

/-!
# A physical distance-increasing growth stage

For fixed X and Z locations, realize the two noisy merges of the
existing rectangular growth construction. The locations do not depend
on the measurement results. The same stage witnesses therefore apply
to every member of the complete instrument.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal
open HGP.OpenPatch (Qubit)

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Expansion

open SurfaceGrowth SurfaceDelivery GateTeleportation

variable {k : ℕ}

structure Lines (k : ℕ) where
  x₁ : Finset (FrameDem.Fault (Qubit (k + 2) (k + 1)) (RZ (k + 2) (k + 1)) (k + 1))
  z₁ : Finset (FrameDem.Fault (Qubit (k + 2) (k + 1)) (RX (k + 2) (k + 1)) (k + 1))
  x₂ : Finset (FrameDem.Fault (Qubit (k + 2) (k + 2)) (RZ (k + 2) (k + 2)) (k + 1))
  z₂ : Finset (FrameDem.Fault (Qubit (k + 2) (k + 2)) (RX (k + 2) (k + 2)) (k + 1))

abbrev LeftTape (k : ℕ) := Tape (RX (k + 2) (k + 1)) (RZ (k + 2) (k + 1)) (k + 1)
abbrev RightTape (k : ℕ) := Tape (RX (k + 2) (k + 2)) (RZ (k + 2) (k + 2)) (k + 1)
abbrev FullTape (k : ℕ) := LeftTape k × RightTape k

private noncomputable abbrev tapeFinite (X Z : Type) [Fintype X] [Fintype Z]
    [DecidableEq X] [DecidableEq Z] (T : ℕ) :
    Fintype (Tape X Z T) := by
  unfold Tape Reports Readings
  infer_instance

noncomputable local instance leftFinite (k : ℕ) : Fintype (LeftTape k) := tapeFinite _ _ _

noncomputable local instance rightFinite (k : ℕ) : Fintype (RightTape k) := tapeFinite _ _ _

noncomputable instance fullFinite (k : ℕ) : Fintype (FullTape k) := instFintypeProd _ _

noncomputable def stage {Ω : Type} (F : Ω → Lines k) (r : Ω → FullTape k) :
    Stage Ω (k + 1) (k + 2) (k + 1) (by omega) where
  decX₁ := (Frontier.leftX k).decoder
  decZ₁ := (Frontier.leftZ k).decoder
  decX₂ := (Frontier.rightX k).decoder
  decZ₂ := (Frontier.rightZ k).decoder
  hX₁ := (Frontier.leftX k).minimum.isClusterHalving
  hZ₁ := (Frontier.leftZ k).minimum.isClusterHalving
  hX₂ := (Frontier.rightX k).minimum.isClusterHalving
  hZ₂ := (Frontier.rightZ k).minimum.isClusterHalving
  locX₁ ω := (F ω).x₁
  locZ₁ ω := (F ω).z₁
  locX₂ ω := (F ω).x₂
  locZ₂ ω := (F ω).z₂
  oZ₁ ω j := ((r ω).1.1 j).1
  oX₁ ω j := ((r ω).1.1 j).2
  wZ₁ ω := (r ω).1.2.1
  wX₁ ω := (r ω).1.2.2
  oZ₂ ω j := ((r ω).2.1 j).1
  oX₂ ω j := ((r ω).2.1 j).2
  wZ₂ ω := (r ω).2.2.1
  wX₂ ω := (r ω).2.2.2

namespace Lines

variable (F : Lines k)

noncomputable def model := stage (fun _ : FullTape k => F) id

def Bad : Prop := F.model.gadget.fails 0

theorem fail_iff (r : FullTape k) : F.model.gadget.fails r ↔ F.Bad := Iff.rfl

noncomputable def left (r : LeftTape k) :=
  op (G₁ (Nat.le_succ (k + 1))) (F2.indicator F.x₁) (F2.indicator F.z₁)
    F.model.decX₁ F.model.decZ₁ r

noncomputable def right (r : RightTape k) :=
  op (G₂ (Nat.le_succ (k + 1))) (F2.indicator F.x₂) (F2.indicator F.z₂)
    F.model.decX₂ F.model.decZ₂ r

abbrev addZeros (k : ℕ) := emb₁ (b := k + 1) (Nat.le_succ (k + 1))
abbrev addPluses (k : ℕ) := emb₂ (a := k + 2) (Nat.le_succ (k + 1))

noncomputable def apply (r : FullTape k) :=
  (F.right r.2 * fresh (addPluses k) true) * (F.left r.1 * fresh (addZeros k) false)

theorem complete : Kraus.IsTP F.apply := by
  have l : Kraus.IsTP F.left := tp (G₁ (Nat.le_succ (k + 1))) (F2.indicator F.x₁)
    (F2.indicator F.z₁) F.model.decX₁ F.model.decZ₁
  have r : Kraus.IsTP F.right := tp (G₂ (Nat.le_succ (k + 1))) (F2.indicator F.x₂)
    (F2.indicator F.z₂) F.model.decX₂ F.model.decZ₂
  exact tp_pair (tp_after l (fresh_iso (addZeros k) false))
    (L := fun _ i => F.right i * fresh (addPluses k) true)
    (fun _ => tp_after r (fresh_iso (addPluses k) true))

theorem apply_eq (r : FullTape k) :
    F.apply r = (scale (addPluses k) true * scale (addZeros k) false) • F.model.gadget.op r := by
  change _ = _ • (F.right r.2 * (CodeGrowth.prep (addPluses k) true *
    (F.left r.1 * CodeGrowth.prep (addZeros k) false)))
  rw [apply, fresh, fresh, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

noncomputable def process : Process (PatchWord (k + 1)) (PatchWord (k + 2)) Unit :=
  ⟨FullTape k, fun _ => (), F.apply, F.complete⟩

theorem correct (ok : ¬ F.Bad) :
    F.process.Lands (magicPatch (k + 1)) (magicPatch (k + 2)) := by
  intro r
  change FullTape k at r
  obtain ⟨c, hc⟩ := F.model.gadget.law r (mt (F.fail_iff r).mp ok)
  obtain ⟨a, _, ha⟩ := F.model.ideal_magic (magicStateT 0) (magicStateT 1)
  have he : F.model.gadget.ideal *ᵥ magicPatch (k + 1) = a • magicPatch (k + 2) := ha
  have hm : magicPatch (k + 1) ∈ (rect (k + 1) (k + 1)).space :=
    (rect _ _).magic_mem _ _
  change ∃ x : ℂ, F.apply r *ᵥ _ = x • _
  rw [apply_eq, Matrix.smul_mulVec, hc _ hm, he, smul_smul, smul_smul]
  exact ⟨_, rfl⟩

end Lines

end Expansion

end LatticeSurgery.Seam.Parallel.Register.Factory
