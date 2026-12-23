/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Response

/-!
# Compatibility with additional wires for linear responses

Neither response is required to be a channel. On a new hidden
component one may always use the ideal unital pullback.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
def Tied (i : A → C) (o : B → D) (L : Pull Q A B) (N : Pull Q C D) : Prop :=
  ∀ M, N (expose o M) = expose i (L M)

variable {i : A → C} {o : B → D} {L : Pull Q A B} {R : Pull Q C D}

theorem Tied.refl (L : Pull Q A B) : Tied id id L L := by
  intro M
  rw [expose_id, expose_id]

theorem Tied.thenDo {g : E → F} {U : Pull Q B E} {V : Pull Q D F}
    (h : Tied i o L R) (k : Tied o g U V) : Tied i g (L.comp U) (R.comp V) := by
  intro M
  rw [LinearMap.comp_apply, LinearMap.comp_apply, k, h]

theorem Tied.attach (h : Tied i o L R) (T : Pull Q E F) (ht : T 1 = 1) :
    Tied (onLeft E i) (onLeft F o) L (pullPair R T) := by
  intro M
  rw [expose_left, expose_left, pullPair_apply, h, ht]

theorem Tied.both {i : A → C} {o : B → D} {L : Pull Q A B} {R : Pull Q C D}
    {f : E → H} {g : F → K} {U : Pull Q E F} {V : Pull Q H K}
    (h : Tied i o L R) (k : Tied f g U V) :
    Tied (onBoth i f) (onBoth o g) (pullPair L U) (pullPair R V) := by
  intro M
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [side_single, expose_both, pullPair_apply, pullPair_apply, h, k, expose_both]

theorem Tied.wires {i' : E → H} {o' : F → K}
    (h : Tied i o L R) (a : E ≃ A) (b : F ≃ B) (c : H ≃ C) (d : K ≃ D)
    (ha : ∀ x, c (i' x) = i (a x)) (hb : ∀ y, d (o' y) = o (b y)) :
    Tied i' o' (realign a b L) (realign c d R) := by
  intro M
  rw [← move_back b M, expose_move hb, realign_eq, realign_eq, expose_move ha, h]

theorem Tied.reroute {i' : A → E} {o' : B → F}
    (h : Tied i o L R) (a : E ≃ C) (b : F ≃ D)
    (ha : ∀ x, a (i' x) = i x) (hb : ∀ y, b (o' y) = o y) :
    Tied i' o' L (realign a b R) := by
  intro M
  have he {X Y Z : Ports} {j : X → Z} {k : X → Y} {u : Y ≃ Z}
      (hu : ∀ x, u (k x) = j x) (N : Act Q X X) :
      expose k N = rename u u (expose j N) := by
    exact expose_move (f := j) (g := k) (i := Equiv.refl X) (j := u) hu N
  rw [he hb, realign_eq, h, he ha]

end

end FTQCLean.AharonovBenOr.LevelReduction
