/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Timeline
import FTQCLean.FT.AharonovBenOr.Network.Response.PostJoint
import FTQCLean.FT.AharonovBenOr.Network.Channel.RowResponse
import FTQCLean.FT.AharonovBenOr.Network.Channel.RowIdeal

/-!
# Adversarial joint noise after each physical time step

One trace-preserving channel is chosen on all faulty outputs
of each slice. The collection of choices may vary with the
entire path. There is no factorization into independent locations.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
abbrev SliceFault (Q : Ports) (s : B → Bool) :=
  {K : Device Q (active s) (active s) // K.IsTP}

namespace Rows

def Noise (h : J → Bool) : {A B : Ports} → Rows G J A B → Type 1
  | _, _, .last s _ => SliceFault Q (s.struck h)
  | _, _, .cons s _ t => SliceFault Q (s.struck h) × Noise h t

def operate (h : J → Bool) : {A B : Ports} → (t : Rows G J A B) → t.Noise h → Device Q A B
  | _, _, .last s _, d => (jointLift (s.struck h) d.val).comp s.ideal
  | _, _, .cons s _ t, d =>
    (operate h t d.2).comp ((jointLift (s.struck h) d.1.val).comp s.ideal)

theorem operate_tp (h : J → Bool) (t : Rows G J A B) (d : t.Noise h) :
    (t.operate h d).IsTP := by
  induction t with
  | last s _ => exact (jointLift_tp _ _ d.property).comp s.ideal_tp
  | cons s _ t ih =>
    exact (ih d.2).comp ((jointLift_tp _ _ d.1.property).comp s.ideal_tp)

theorem operate_mem (h : J → Bool) (t : Rows G J A B) (d : t.Noise h) :
    (t.operate h d).adjoint.map ∈ t.net.response h := by
  have he {A B C : Ports} (R : Device Q B C) (L : Device Q A B) :
      (R.comp L).adjoint.map = L.adjoint.map.comp R.adjoint.map := LinearMap.ext (pull_comp _ _)
  induction t with
  | last s ht =>
    rw [operate, he]
    exact s.post_joint h ht d.val
  | cons s ht t ih =>
    rw [operate, he, he]
    exact Net.response_seq (s.post_joint h ht d.1.val) (ih d.2)

end Rows

namespace Net

def adversarial (u : Net G J A B) (ht : u.Timed) (h : J → Bool)
    (d : (u.timeline ht).Noise h) : Device Q A B :=
  (u.timeline ht).operate h d

theorem adversarial_tp (u : Net G J A B) (ht : u.Timed) (h : J → Bool)
    (d : (u.timeline ht).Noise h) : (u.adversarial ht h d).IsTP :=
  (u.timeline ht).operate_tp h d

theorem adversarial_mem (u : Net G J A B) (ht : u.Timed) (h : J → Bool)
    (d : (u.timeline ht).Noise h) : (u.adversarial ht h d).adjoint.map ∈ u.response h :=
  (u.timeline_spec ht).response h ((u.timeline ht).operate_mem h d)

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
