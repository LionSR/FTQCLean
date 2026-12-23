/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Outputs

/-!
# Initial preparation and physical readout

The source starts with no quantum wires. All computational input
letters are supplied by vertices in the source circuit. Every such
vertex is recursively expanded and noisy under the same physical
draw. Only the classical postprocessing of measured letters is free.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open scoped ComplexOrder

abbrev start : Ports := Ports.of Empty

local instance startEmpty : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

variable {S : Ports} {G : Alphabet Q} {m k r : ℕ} {J O : Type}
    {P : Book G S m} {c : Coding Q S}

theorem region_empty (S A : Ports) (r : ℕ) (h : IsEmpty A) :
    IsEmpty (region S r A) := by
  induction r generalizing A with
  | zero => exact h
  | succ r ih => exact ih _ ⟨fun p => h.false p.1⟩

theorem closed_input (c : Coding Q S) (r : ℕ) :
    (c.load r start).map 1 = 1 := by
  let := region_empty S start r inferInstance
  let x : Wire start Q := fun _ => c.letter
  ext u v
  rw [(c.load_tp r start).map_apply_of_subsingleton _ x x, Matrix.one_apply_eq,
    Subsingleton.elim u v, Matrix.one_apply_eq]

variable [DecidableEq O]

def Book.output (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (f : Wire B Q → O) (a : J → Labels m r)
    (d : Hardware G (sites m r J)) : O → ℝ :=
  SupportedChannel.born (f ∘ c.outcome r B) ((P.execute r u a d).map 1)

def Net.expected (u : Net G J start B) (f : Wire B Q → O) : O → ℝ :=
  SupportedChannel.born f (u.ideal.map 1)

theorem Book.LocalRule.output_eq (h : P.LocalRule c.cut k) (u : Net G J start B)
    (hp : u.Simple) (f : Wire B Q → O) (a : J → Labels m r)
    (d : Hardware G (sites m r J)) (ha : ∀ j, Labels.Sparse k (a j)) :
    P.output c r u f a d = u.expected f := by
  have he := h.actual_born u hp a d ha f 1
  rwa [closed_input] at he

variable [Fintype O]

private theorem empty_born {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [Subsingleton I] [Nonempty I] (K : KrausFamily I T) (h : K.IsTP) (f : T → O) :
    IsProbDist (SupportedChannel.born f (K.map 1)) :=
  SupportedChannel.born_dist _ (K.map_posSemidef Matrix.PosSemidef.one)
    (by rw [KrausFamily.trace_map h, Matrix.trace_one, Fintype.card_eq_one_iff.mpr
      ⟨Classical.arbitrary _, fun _ => Subsingleton.elim _ _⟩]; simp)

theorem Net.expected_dist (u : Net G J start B) (f : Wire B Q → O) :
    IsProbDist (u.expected f) :=
  empty_born _ u.ideal_tp _

theorem Book.output_dist (P : Book G S m) (c : Coding Q S) (r : ℕ)
    (u : Net G J start B) (f : Wire B Q → O) (a : J → Labels m r)
    (d : Hardware G (sites m r J)) : IsProbDist (P.output c r u f a d) := by
  let := region_empty S start r inferInstance
  exact empty_born _ (P.execute_tp _ _ _ _) _

end

end FTQCLean.AharonovBenOr.LevelReduction
