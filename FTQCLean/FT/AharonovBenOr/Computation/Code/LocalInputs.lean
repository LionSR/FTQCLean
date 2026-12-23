/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Columns

/-!
# Joint block inputs with a total weight bound
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def localInputs (c : Code Q S) (n : ℕ) : Set (Mat (words S Q) Q) :=
  {T | ∃ (w : S → ℕ) (L : S → Mat Q Q), (∑ j, w j) ≤ n ∧
    (∀ j, w j = 0 → L j = 1) ∧ T =
      (show Mat (words S Q) (words S Q) from bank L) * outputBlock c.embed}

theorem localized {c : Code Q S} {T : Act Q S one} (ht : T ∈ sector c n) :
    outputBlock T ∈ Submodule.span ℂ (localInputs c n) := by
  let V := Submodule.span ℂ (localInputs c n)
  refine Submodule.span_induction (p := fun P _ => outputBlock P ∈ V) ?_ V.zero_mem
    (fun _ _ _ _ => V.add_mem) (fun a _ _ => V.smul_mem a) ht
  rintro _ ⟨s, hs, d, b, _, rfl⟩
  rw [KrausFamily.single_op, patch_factor]
  refine Submodule.subset_span ⟨expense s, factors s d b, ?_,
    fun j hj => factors_off _ _ _ _ (expense_zero hj), ?_⟩
  · rw [expense_sum]
    exact Limited.card hs
  exact (Matrix.submatrix_mul_equiv (bank (factors s d b)) c.embed
    (Equiv.refl _) (Equiv.refl _) (oneBasis Q).symm).symm

theorem total_weight {v : A → S → ℕ} {w : A → ℕ} (h : ∀ i, ∑ j, v i j ≤ w i) :
    ∑ x : grid A S, v x.1 x.2 ≤ ∑ i, w i :=
  le_trans (Fintype.sum_prod_type (fun x : A × S => v x.1 x.2)).le
    (sum_le_sum (fun i _ => h i))

theorem local_to_grid {c : Code Q S} {w : A → ℕ} {T : A → Mat (words S Q) Q}
    (ht : ∀ i, T i ∈ localInputs c (w i)) :
    ∃ (v : grid A S → ℕ) (L : grid A S → Mat Q Q), (∑ j, v j) ≤ ∑ i, w i ∧
      (∀ j, v j = 0 → L j = 1) ∧ bank T = groupOutputs (bank L * c.columns A) := by
  choose v L hv hl e using ht
  refine ⟨fun x => v x.1 x.2, fun x => L x.1 x.2, total_weight hv, fun x => hl x.1 x.2, ?_⟩
  rw [group_error, funext e]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
