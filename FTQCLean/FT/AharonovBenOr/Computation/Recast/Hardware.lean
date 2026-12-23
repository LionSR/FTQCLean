/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Definition
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Reverse

/-!
# Deriving hardware facilities using only the actual recovery gates
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Recast

variable {E D : Ports} {W : Target.SetUp Q}

open Target

variable {h : Definition20 G W S q ℓ}

theorem facilities (v : Script (alphabet W).clocked S S) (hv : Available H v)
    (hn : v.ideal.map 1 ≠ 1) :
    H.Has (Instruction.operation (T := W) .fresh) ∧
      H.Has (Instruction.operation (T := W) .discard) := by
  have work (up : Bool)
      (hx : up = false → ¬ H.Has (Instruction.operation (T := W) .fresh))
      (hy : up = true → ¬ H.Has (Instruction.operation (T := W) .discard)) : False := by
    apply hn
    refine (hv.balance (up := up) ?_).2 rfl
    intro g hg
    have same (A : Ports) : Net.moves up (Fintype.card A) (Fintype.card A) := by
      cases up <;> exact le_rfl
    rcases g with _ | (g | _ | _ | _)
    · exact ⟨same one, fun _ => by
        change (Alphabet.idle Q).map 1 = 1
        simp [Alphabet.idle, KrausFamily.map_single]⟩
    · refine ⟨same W.arity, fun _ => ?_⟩
      change (KrausFamily.single g.val.val).map 1 = 1
      rw [KrausFamily.map_single, Matrix.mul_one]
      exact g.val.property.2
    · exact ⟨same one, fun _ => by
        change (Alphabet.idle Q).map 1 = 1
        simp [Alphabet.idle, KrausFamily.map_single]⟩
    · cases up
      · exact (hx rfl hg).elim
      exact ⟨show Fintype.card start ≤ Fintype.card one by decide,
        fun he => False.elim ((show Fintype.card start ≠ Fintype.card one by decide) he)⟩
    cases up
    · exact ⟨show Fintype.card start ≤ Fintype.card one by decide,
        fun he => False.elim ((show Fintype.card one ≠ Fintype.card start by decide) he)⟩
    exact (hy rfl hg).elim
  constructor
  · by_contra hf
    exact work false (fun _ => hf) (by simp)
  by_contra hd
  exact work true (by simp) (fun _ => hd)

/-- No hypothesis on unused gates of the laboratory alphabet is needed.
The correction alone forces usable preparation and discard facilities. -/
theorem hardware (ha : Available (alphabet W).clocked h.recovery) :
    G.clocked.UniversalFamily := by
  let _ := h.universal.alphabet_size
  obtain ⟨v, hv⟩ := ha.realize
  have he : v.ideal.map 1 ≠ 1 := by
    rw [← hv.ideal]
    exact h.clean.nonunital
  obtain ⟨hf, hd⟩ := facilities v hv.reverse he
  refine ⟨W, h.universal, ?_⟩
  intro g
  rcases g with a | _ | _ | _
  · exact (h.uses a).clocked
  · exact G.clocked_idle
  · exact hf
  exact hd

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
