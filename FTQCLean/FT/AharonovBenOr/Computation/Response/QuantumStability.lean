/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumSelection

/-!
# One-site commutation suffices on left-closed output spaces
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {α : A → Bool} {β : B → Bool} {U : Space Q B A}
    {V : Space (words S Q) B A} {c : Code Q S}
    {W : Space Q (grid B S) (grid A S)}
    {P : Book G S m} {R : Reader G S m}

variable {D : Act Q B B} {v : Script H S S}

def SingleSite (L : B → Mat Q Q) : Prop := ∃ i, ∀ j, j ≠ i → L j = 1

theorem stable_of_single
    (h : ∀ {M : Act Q B A}, M ∈ U → ∀ {L : B → Mat Q Q}, SingleSite L →
      D * (bank L * M) = bank L * (D * M)) : StableTest U D := by
  intro β hb M hm L hl
  suffices hc : ∀ (s : Finset B) (N : B → Mat Q Q), Allows Scalar β N →
      (∀ j ∉ s, Scalar (N j)) → D * (bank N * M) = bank N * (D * M) from
    hc univ L hl (fun j hj => (hj (mem_univ _)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro N _ hn
    exact commutes_clean U D hm (L := N) (fun j _ => hn j (notMem_empty _))
  | @insert i s _ ih =>
    intro N hn ho
    let E : B → Mat Q Q := fun j => if j = i then N i else 1
    let F : B → Mat Q Q := fun j => if j = i then 1 else N j
    have h₁ : Scalar (1 : Mat Q Q) := ⟨1, (one_smul _ _).symm⟩
    have hf : Allows Scalar β F := by
      intro j hj
      unfold F
      split
      · exact h₁
      exact hn j hj
    have hs : ∀ j ∉ s, Scalar (F j) := by
      intro j hj
      unfold F
      split
      · exact h₁
      next he => exact ho j (by simp [he, hj])
    have he : bank N = bank E * bank F := by
      rw [bank_mul]
      apply congrArg bank
      funext j
      by_cases hj : j = i <;> simp [E, F, hj]
    rw [he, Matrix.mul_assoc, Matrix.mul_assoc, h (hb hm hf) (L := E)
      ⟨i, fun j hj => ite_eq_right hj⟩, ih _ hf hs]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
