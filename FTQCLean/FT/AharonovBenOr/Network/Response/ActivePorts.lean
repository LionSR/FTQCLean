/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Cross

/-!
# One joint channel on a specified set of ports

The active ports carry one arbitrary Kraus family. Only the
complementary wires are tensored with an identity. The construction
covers the empty and full masks.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
variable (s : B → Bool)

def active : Ports := Ports.of {b : B // s b = true}
def inactive : Ports := Ports.of {b : B // ¬s b = true}

def parts (Q : Ports) : Wire B Q ≃ Wire (active s) Q × Wire (inactive s) Q where
  toFun x := (fun i => x i.val, fun i => x i.val)
  invFun y i := if h : s i = true then y.1 ⟨i, h⟩ else y.2 ⟨i, h⟩
  left_inv x := by
    funext i
    dsimp only
    split <;> rfl
  right_inv y := by
    apply Prod.ext
    · funext i
      exact dite_eq_left i.property
    funext i
    exact dite_eq_right i.property

def jointLift (K : Device Q (active s) (active s)) : Device Q B B :=
  (K.prod (KrausFamily.single (1 : Act Q (inactive s) (inactive s)))).reindex
    (parts s Q) (parts s Q)

theorem jointLift_tp (K : Device Q (active s) (active s)) (h : K.IsTP) :
    (jointLift s K).IsTP :=
  (h.prod (Coding.identity_tp Q _)).reindex _ _

def liftActive : Act Q (active s) (active s) →ₗ[ℂ] Act Q B B where
  toFun M := (M ⊗ₖ (1 : Act Q (inactive s) (inactive s))).submatrix (parts s Q) (parts s Q)
  map_add' _ _ := by rw [Matrix.add_kronecker]; rfl
  map_smul' _ _ := by rw [Matrix.smul_kronecker, RingHom.id_apply]; rfl

theorem joint_op (K : Device Q (active s) (active s)) (i : (jointLift s K).Index) :
    (jointLift s K).op i = liftActive s (K.op i.1) := rfl

def maskedEntry (x y : Wire (active s) Q) (b : B) : Mat Q Q :=
  if h : s b = true then Matrix.single (x ⟨b, h⟩) (y ⟨b, h⟩) 1 else 1

theorem masked_idle (x y : Wire (active s) Q) (b : B) (hb : s b = false) :
    maskedEntry s x y b = 1 :=
  dite_eq_right (Bool.eq_false_iff.mp hb)

end

end FTQCLean.AharonovBenOr.LevelReduction
