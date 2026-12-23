/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Stripe

/-!
# Joint errors on a bounded set of columns

Within a single faulty column the channel may couple all rows.
Expand this joint operator into a linear combination of products
of individual matrix units. Columns outside the chosen set use
only identity factors.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports}

theorem weave_sum {J : Type} [Fintype J] (c : S → J → ℂ) (M : S → J → Act Q B A) :
    weave (fun i => ∑ j, c i j • M i j) =
      ∑ z : S → J, (∏ i, c i (z i)) • weave (fun i => M i (z i)) := by
  ext x y
  simp only [weave_entry, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum _

abbrev Entry (A Q : Ports) := Option (Wire A Q × Wire A Q)

def entryWeight (M : Act Q A A) (b : Bool) : Entry A Q → ℂ
  | none => if b then 0 else 1
  | some (x, y) => if b then M x y else 0

def entryUnit (b : Bool) : Entry A Q → A → Mat Q Q
  | none, _ => 1
  | some (x, y), i => if b then Matrix.single (x i) (y i) 1 else 1

theorem entry_id (z : Entry A Q) (i : A) : entryUnit false z i = 1 := by
  cases z <;> rfl

theorem entry_sum (M : Act Q A A) (b : Bool) (h : b = false → M = 1) :
    ∑ z, entryWeight M b z • bank (entryUnit b z) = M := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  cases b with
  | false =>
    have hu : bank (A := A) (Q := Q) (X := Q) (entryUnit false none) = 1 := bank_one
    simp [entryWeight, h rfl, hu]
  | true =>
    simp only [entryWeight, ite_true, zero_smul, zero_add]
    refine Eq.trans ?_ (Matrix.matrix_eq_sum_single M).symm
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have he : bank (entryUnit true (some (x, y))) = Matrix.single x y (1 : ℂ) :=
      bank_single x y
    rw [he, Matrix.smul_single, smul_eq_mul, mul_one]

/-- Every term has the same allowed support. -/
theorem weave_expansion (M : S → Act Q A A) (s : Finset S)
    (hm : ∀ i ∉ s, M i = 1) :
    ∃ (c : (S → Entry A Q) → ℂ) (R : (S → Entry A Q) → S → A → Mat Q Q),
      (∀ z i, i ∉ s → ∀ a, R z i a = 1) ∧
      weave M = ∑ z, c z • weave (fun i => bank (R z i)) := by
  let f := fun i => decide (i ∈ s)
  let w := fun i => entryWeight (M i) (f i)
  let U := fun (i : S) => entryUnit (A := A) (Q := Q) (f i)
  refine ⟨fun z => ∏ i, w i (z i), fun z i => U i (z i), ?_, ?_⟩
  · intro z i hi a
    have hi' : f i = false := decide_eq_false hi
    exact (congrArg (fun b => entryUnit b (z i) a) hi').trans (entry_id _ _)
  refine Eq.trans ?_ (weave_sum w (fun i r => bank (U i r)))
  apply congrArg weave
  funext i
  exact (entry_sum _ _ (fun hi => hm i (of_decide_eq_false hi))).symm

end

end FTQCLean.AharonovBenOr.LevelReduction
