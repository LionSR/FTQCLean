/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Words
import FTQCLean.FT.AharonovBenOr.Network.Channel.Outputs

/-!
# The clean channel of an implementation

A Kraus-line proof and trace preservation identify the total
map. In particular no branch of scratch readout is postselected.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Program

variable {X Y : Type} {L : Layout Q X} {M : Layout Q Y}

def channel (P : Program G L M) : KrausFamily X Y :=
  P.net.ideal.reindex L.unpack.symm M.unpack.symm

private theorem forget_program (u : Script G A B) : u.forget = u := by
  induction u <;> simp_all only [Net.forget, Net.index]

theorem channel_act (P : Program G L M) (i : P.channel.Index) :
    P.act 0 (P.channel.op i) := by
  have h := P.net.run_branch (fun _ => false) (G.intact Unit) i
  rw [forget_program, Net.fired_false] at h
  exact ⟨_, h, rfl⟩

variable [DecidableEq X] [Fintype Y]

theorem channel_tp (P : Program G L M) : P.channel.IsTP :=
  P.net.ideal_tp.reindex _ _

variable [Fintype X]

theorem Line.channel [Nonempty X] {P : Program G L M} {T : Matrix Y X ℂ}
    (hp : P.Line T) (ht : Tᴴ * T = 1) :
    P.channel.map = (KrausFamily.single T).map := by
  have hu : (KrausFamily.single T).IsTP := by
    rwa [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  exact line_agreement (Classical.arbitrary X) P.channel_tp hu T
    (fun i => hp _ (P.channel_act i)) (fun _ => ⟨1, (one_smul _ _).symm⟩)

theorem Line.unitary_channel [Nonempty X] {P : Program G L L}
    {u : Matrix.unitaryGroup X ℂ} (hp : P.Line (u : Matrix X X ℂ)) :
    P.channel.map = (KrausFamily.single (u : Matrix X X ℂ)).map :=
  hp.channel (Matrix.mem_unitaryGroup_iff'.mp u.property)

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
