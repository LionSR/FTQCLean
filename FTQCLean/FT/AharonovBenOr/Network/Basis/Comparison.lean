/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Basis.Recursion
import FTQCLean.FT.AharonovBenOr.Network.Response.JointOutput

/-!
# The comparison map for the loaded computation

On a simple source, a whole sparse term is a scalar times the
intended pullback including the selected input. This statement
allows a linear response with no positivity assumption.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
local instance in11Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

def prepare (x : Wire A Q) : Device Q start A := KrausFamily.single (loadWord x)

theorem prepare_tp (x : Wire A Q) : (prepare x).IsTP := loadWord_tp _

def density (x : Wire A Q) := (prepare x).map 1

theorem density_formula (x : Wire A Q) :
    density x = loadWord x * (loadWord x)ᴴ := by
  rw [density, prepare, KrausFamily.map_single, Matrix.mul_one]

theorem density_trace (x : Wire A Q) : (density x).trace = 1 := by
  rw [density, KrausFamily.trace_map (prepare_tp _), closed_identity]

theorem basis_thin (x : Wire A Q) : Thin (basis x (Clean A)) := by
  refine ⟨loadWord x, fun M hm => ?_⟩
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp (basis_clean x hm)
  exact ⟨_, hz.symm⟩

theorem source_thin (u : Net G J A B) (hu : u.Simple) (x : Wire A Q) :
    Thin (serial (u.path (fun _ => false)) (basis x (Clean A))) :=
  thin_serial (u.simple_thin hu) (basis_thin _)

def expected (u : Net G J A B) (x : Wire A Q) [DecidableEq O] (f : Wire B Q → O) :=
  SupportedChannel.born f (u.ideal.map (density x))

variable [Nonempty S] [Nonempty A] {u : Net G J A B} {a : J → Labels m r}
    {T : Pull Q (region S r A) (region S r B)}

theorem cross_input (l : P.LocalRule c.cut k) (hl : L.Writes c k)
    (ha : ∀ j, Labels.Sparse k (a j))
    (ht : T ∈ cross ((compile P L r e u).path (flatten m r a))) (x : Wire A Q) :
    (prepare (repetition S r x)).adjoint.map.comp (T.comp (c.unpack r B).adjoint.map) ∈
      cross (serial (u.path (fun _ => false)) (basis x (Clean A))) :=
  cross_enclose _ _ (fun M hm i _ => sparse l hl r u e ha x M hm i) ht

theorem simple_input (l : P.LocalRule c.cut k) (hl : L.Writes c k) (hu : u.Simple)
    (ha : ∀ j, Labels.Sparse k (a j))
    (ht : T ∈ cross ((compile P L r e u).path (flatten m r a))) (x : Wire A Q) :
    ∃ z : ℂ, (prepare (repetition S r x)).adjoint.map.comp (T.comp (c.unpack r B).adjoint.map) =
      z • (u.ideal.comp (prepare x)).adjoint.map := by
  refine cross_pure _ (u.ideal_tp.comp (prepare_tp _)) c.letter ?_ (source_thin u hu x)
    (cross_input l hl ha ht x)
  intro i
  exact serial_mem (u.ideal_mem i.1) (own x _)

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
