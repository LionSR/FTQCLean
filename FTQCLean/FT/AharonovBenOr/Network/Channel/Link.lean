/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Pull

/-!
# Tracing out wires that cannot influence the result

The comparison is between *channels*. It applies to every input and
to all observables, including ones entangling separate subnetworks.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

/-- Agreement on the visible outputs, for every observable. -/
def Link (i : A → C) (o : B → D) (L : Device Q A B) (R : Device Q C D) : Prop :=
  ∀ M, R.adjoint.map (expose o M) = expose i (L.adjoint.map M)

variable {i : A → C} {o : B → D} {L : Device Q A B} {R : Device Q C D}

theorem Link.refl (L : Device Q A B) : Link id id L L := by
  intro M
  rw [expose_id, expose_id]

theorem Link.sink (h : IsEmpty B) (hl : L.IsTP) (hr : R.IsTP) : Link i o L R := by
  intro M
  obtain ⟨c, h₁, h₂⟩ := expose_sink o h M
  rw [h₁, h₂, map_smul, map_smul, pull_one R hr, pull_one L hl, map_smul, expose_one]

theorem Link.thenDo {g : E → F} {U : Device Q B E} {V : Device Q D F}
    (h : Link i o L R) (k : Link o g U V) : Link i g (U.comp L) (V.comp R) := by
  intro M
  rw [pull_comp, pull_comp, k, h]

theorem Link.attach (h : Link i o L R) (T : Device Q E F) (ht : T.IsTP) :
    Link (onLeft E i) (onLeft F o) L (tensorDevice R T) := by
  intro M
  rw [expose_left, expose_left, pull_tensor, h, pull_one T ht]

theorem Link.wires {i' : E → H} {o' : F → K}
    (h : Link i o L R) (a : E ≃ A) (b : F ≃ B) (c : H ≃ C) (d : K ≃ D)
    (ha : ∀ x, c (i' x) = i (a x)) (hb : ∀ y, d (o' y) = o (b y)) :
    Link i' o' (L.reindex (move Q a) (move Q b)) (R.reindex (move Q c) (move Q d)) := by
  intro M
  rw [← move_back b M, expose_move hb, pull_move, pull_move, expose_move ha, h]

theorem Link.reroute {i' : A → E} {o' : B → F}
    (h : Link i o L R) (a : E ≃ C) (b : F ≃ D)
    (ha : ∀ x, a (i' x) = i x) (hb : ∀ y, b (o' y) = o y) :
    Link i' o' L (R.reindex (move Q a) (move Q b)) := by
  intro M
  have he {X Y Z : Ports} {j : X → Z} {k : X → Y} {u : Y ≃ Z}
      (hu : ∀ x, u (k x) = j x) (N : Act Q X X) :
      expose k N = rename u u (expose j N) := by
    exact expose_move (f := j) (g := k) (i := Equiv.refl X) (j := u) hu N
  rw [he hb, pull_move, h, he ha]

end

end FTQCLean.AharonovBenOr.LevelReduction
