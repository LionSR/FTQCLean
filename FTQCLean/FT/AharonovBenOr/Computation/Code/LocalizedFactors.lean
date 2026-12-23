/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ExactReset

/-!
# Local matrix-unit factors of an overwrite
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def factors (s : Finset A) (d b : BadPart Q s) (i : A) : Mat Q Q :=
  if h : i ∈ s then Matrix.single (d ⟨i, h⟩) (b ⟨i, h⟩) 1 else 1

theorem factors_off (s : Finset A) (d b : BadPart Q s) (i : A) (hi : i ∉ s) :
    factors s d b i = 1 := dite_eq_right hi

theorem partition_product (p : A → Prop)
    [u : Fintype {i : A // p i}] [v : Fintype {i : A // ¬p i}] (f : A → ℂ) :
    ∏ i, f i = (∏ i : {i : A // p i}, f i.val) * ∏ i : {i : A // ¬p i}, f i.val := by
  classical
  let aux (q : A → Prop) [DecidablePred q] : Fintype {i : A // q i} := inferInstance
  rw [Subsingleton.elim u (aux p), Subsingleton.elim v (aux (fun i => ¬ p i))]
  exact (Fintype.prod_subtype_mul_prod_subtype p f).symm

theorem overwrite_bank (s : Finset A) (d b : BadPart Q s) :
    bank (factors s d b) = (overwrite s d).op (b, ()) := by
  let U := Ports.of s
  let V := Ports.of {i : A // i ∉ s}
  let e := siteSplit Q s
  have hu : (fun i : U => factors s d b i.val) =
      fun i : U => Matrix.single (d i) (b i) (1 : ℂ) :=
    funext fun i => dite_eq_left i.property
  have hv : (fun i : V => factors s d b i.val) = fun _ => 1 :=
    funext fun i => factors_off s d b i.val i.property
  ext x y
  have h : bank (factors s d b) x y =
      bank (fun i : U => factors s d b i.val) (e x).1 (e y).1 *
      bank (fun i : V => factors s d b i.val) (e x).2 (e y).2 :=
    partition_product (u := U.finite) (v := V.finite) (fun i => i ∈ s)
      (fun i => factors s d b i (x i) (y i))
  rw [h, hu, hv]
  have hi := bank_single (Q := Q) (X := Q) (A := U) d b
  rw [hi, bank_one]
  rfl

theorem patch_factor (s : Finset A) (d b : BadPart Q s) (E : Act Q A X) :
    patch (siteSplit Q s) d b E = bank (factors s d b) * E := by
  rw [overwrite_bank, overwrite_action]

def expense (s : Finset A) (i : A) := if i ∈ s then 1 else (0 : ℕ)

theorem expense_sum (s : Finset A) : ∑ i, expense s i = s.card := by
  simp [expense]

theorem expense_zero {s : Finset A} {i : A} (hi : expense s i = 0) : i ∉ s := by
  simpa [expense] using hi

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
