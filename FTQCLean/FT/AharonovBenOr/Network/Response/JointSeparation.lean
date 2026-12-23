/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.ActiveExpansion
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Pairs

/-!
# Two struck wires need not have a product response

A wire swap is a legal joint operation. Its first output can
distinguish states differing only on the second input. A tensor
product of local channels cannot do this.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
def crossedPair (Q : Ports) : Device Q (side one one) (side one one) :=
  (KrausFamily.single (1 : Act Q (side one one) (side one one))).reindex
    (move Q (Equiv.sumComm Unit Unit)) (move Q (Equiv.refl (side one one)))

theorem crossed_tp (Q : Ports) : (crossedPair Q).IsTP :=
  (Coding.identity_tp Q (side one one)).reindex _ _

theorem crossed_pull (M : Act Q (side one one) (side one one)) :
    (crossedPair Q).adjoint.map M =
      rename (Equiv.sumComm Unit Unit) (Equiv.sumComm Unit Unit) M := by
  have he : (KrausFamily.single (1 : Act Q (side one one) (side one one))).adjoint.map M = M := by
    rw [pull_sum]
    change (∑ _i : Unit, sandwich (1 : Act Q (side one one) (side one one)) 1) M = M
    rw [Fintype.sum_unique, sandwich_one, LinearMap.id_apply]
  have hh := pull_move (C := side one one)
    (KrausFamily.single (1 : Act Q (side one one) (side one one)))
    (Equiv.sumComm Unit Unit) (Equiv.refl (side one one)) M
  rw [he] at hh
  exact hh

theorem crossed_not_product (x y : Q) (hxy : x ≠ y)
    (L R : Device Q one one) (hr : R.IsTP) :
    (crossedPair Q).adjoint.map ≠ (tensorDevice L R).adjoint.map := by
  intro h
  let a : Wire one Q := fun _ => x
  let b : Wire one Q := fun _ => y
  let X : Act Q one one := Matrix.single a a 1
  have he := LinearMap.congr_fun h (beside X 1)
  rw [crossed_pull, pull_tensor, pull_one _ hr] at he
  have hc (c : Wire one Q) : X c c = L.adjoint.map X a a := by
    let w := (split one one Q).symm (a, c)
    have hh := congrArg (fun T : Act Q (side one one) (side one one) => T w w) he
    change X c c * (1 : Act Q one one) a a =
      L.adjoint.map X a a * (1 : Act Q one one) c c at hh
    rwa [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, mul_one] at hh
  have hab : a ≠ b := fun h => hxy (congrFun h ())
  have hk := (hc a).trans (hc b).symm
  simp [X, hab] at hk

def allActive (B : Ports) : active (fun _ : B => true) ≃ B where
  toFun i := i.val
  invFun b := ⟨b, rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem joint_full (K : Device Q B B) :
    ∃ L : Device Q (active (fun _ : B => true)) (active (fun _ : B => true)),
      (K.IsTP → L.IsTP) ∧ (jointLift (fun _ : B => true) L).adjoint.map = K.adjoint.map := by
  let e := move Q (allActive B)
  let L := K.reindex e e
  refine ⟨L, fun h => h.reindex _ _, ?_⟩
  have he (i : K.Index) : liftActive (fun _ : B => true) (L.op i) = K.op i := by
    ext x y
    let : Subsingleton (Wire (inactive (fun _ : B => true)) Q) :=
      ⟨fun _ _ => funext fun j => (j.property rfl).elim⟩
    change (L.op i) (parts (fun _ : B => true) Q x).1 (parts (fun _ : B => true) Q y).1 *
      (1 : Act Q (inactive (fun _ : B => true)) (inactive (fun _ : B => true)))
        (parts (fun _ : B => true) Q x).2
        (parts (fun _ : B => true) Q y).2 = _
    rw [Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _), mul_one]
    rfl
  rw [pull_sum, pull_sum]
  change (∑ i : K.Index × Unit, sandwich (liftActive (fun _ : B => true) (L.op i.1))
    (liftActive (fun _ : B => true) (L.op i.1))) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, he]

end

end FTQCLean.AharonovBenOr.LevelReduction
