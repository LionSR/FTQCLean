/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.ActivePorts

/-!
# The operator expansion of a joint fault

Each matrix unit on all selected wires factors into a bank. The
unselected wires contribute identities, including off the diagonal
of the joint operator.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
variable (s : B → Bool)

theorem bank_restrict (L : B → Mat Q Q) (x y : Wire B Q) :
    bank L x y =
      bank (fun i : active s => L i.val) (parts s Q x).1 (parts s Q y).1 *
      bank (fun i : inactive s => L i.val) (parts s Q x).2 (parts s Q y).2 :=
  (Fintype.prod_subtype_mul_prod_subtype (fun i => s i = true) (fun i => L i (x i) (y i))).symm

theorem lift_single (x y : Wire (active s) Q) :
    liftActive s (Matrix.single x y 1) = bank (maskedEntry s x y) := by
  have ha : (fun i : active s => maskedEntry s x y i.val) =
      fun i => Matrix.single (x i) (y i) 1 :=
    funext fun i => dite_eq_left i.property
  have hb : (fun i : inactive s => maskedEntry s x y i.val) = fun _ => 1 :=
    funext fun i => dite_eq_right i.property
  ext a b
  rw [bank_restrict s, ha, hb, bank_single, bank_one]
  rfl

def onMask (s : B → Bool) (Q : Ports) : Space Q B B :=
  Submodule.span ℂ {M | ∃ L : B → Mat Q Q, (∀ i, s i = false → L i = 1) ∧ M = bank L}

theorem lift_mem (M : Act Q (active s) (active s)) : liftActive s M ∈ onMask s Q := by
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ => ?_
  have he : Matrix.single x y (M x y) = M x y • Matrix.single x y (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, lift_single]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, masked_idle s x y, rfl⟩)

theorem joint_cross (K : Device Q (active s) (active s)) :
    (jointLift s K).adjoint.map ∈ cross (onMask s Q) := by
  refine cross_pull _ fun i => ?_
  rw [joint_op]
  exact lift_mem s _

end

end FTQCLean.AharonovBenOr.LevelReduction
