/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.LoaderBook
import FTQCLean.FT.AharonovBenOr.Computation.Code.Comparison
import FTQCLean.FT.AharonovBenOr.Network.Basis.Bundle

/-!
# A block column and its comparison channel
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
    {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

local instance emptyLoaderBundle : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

theorem blank_column {a : Q} {M : Act Q S S} {y : Wire S Q}
    (h : M * loadWord y ∈ blanks c a k) :
    ∃ E : Mat (words S Q) Q, (cut c k).write E ∧ ∀ z, M z y = E z a := by
  have he : ∃ T ∈ sector c k,
      M * loadWord y = T * loadWord (A := one) (fun _ => a) := by
    refine Submodule.span_induction
      (p := fun N _ => ∃ T ∈ sector c k, N = T * loadWord (A := one) (fun _ => a))
      ?_ ?_ ?_ ?_ h
    · exact fun _ ht => ht
    · exact ⟨0, Submodule.zero_mem _, (Matrix.zero_mul _).symm⟩
    · rintro _ _ _ _ ⟨L, hl, rfl⟩ ⟨K, hk, rfl⟩
      exact ⟨L + K, Submodule.add_mem _ hl hk, (Matrix.add_mul _ _ _).symm⟩
    · rintro z _ _ ⟨L, hl, rfl⟩
      exact ⟨z • L, Submodule.smul_mem _ z hl, (Matrix.smul_mul _ _ _).symm⟩
  obtain ⟨T, ht, he⟩ := he
  refine ⟨outputBlock T, ⟨T, ht, rfl⟩, fun z => ?_⟩
  have hz := congrArg (fun N => N z default) he
  rw [mul_word, mul_word] at hz
  exact hz

theorem compare_bundle (i : (compareBlocks c v B).Index)
    (N : Act Q (grid B S) start) :
    (compareBlocks c v B).op i * N =
      bank (fun j => (useBlock c v).op (i j)) * bundle N *
        bank (fun _ : start => outputBlock c.embed) := by
  ext y a
  conv_rhs =>
    rw [Matrix.mul_apply, Fintype.sum_unique, void_bank, mul_one, Matrix.mul_apply]
  rw [Matrix.mul_apply, Subsingleton.elim a default]
  refine Fintype.sum_equiv (collect B S Q) _ _ (fun x => ?_)
  rw [bundle, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

theorem bank_column (c : Code Q S) (k : ℕ) (x : Wire A Q) (β : A → Bool)
    {E : A → Mat (words S Q) Q} (he : Allows (cut c k).write β E)
    {H : A → Mat (words S Q) (words S Q)} {z : Wire A (words S Q)}
    (hh : ∀ i y, H i y (z i) = E i y (x i)) :
    bank H * loadWord z ∈ (cut c k).through (Clean start) β (basis x β) := by
  let F : start → Mat Q (words S Q) := fun _ => 0
  have hf : Allows (cut c k).read (Clean start) F := fun i => isEmptyElim i
  suffices bank H * loadWord z = bank E * loadWord x * bank F from
    this.symm ▸ (cut c k).factor hf he (own x β)
  ext y a
  rw [mul_word, Matrix.mul_apply, Fintype.sum_unique, void_bank, mul_one]
  have hm : (bank E * loadWord x) y default = bank E y x := by
    simp [Matrix.mul_apply, loadWord]
  rw [hm]
  rw [bank, bank, Matrix.piKron_apply, Matrix.piKron_apply]
  exact prod_congr rfl fun i _ => hh i _

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
