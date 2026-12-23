/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionBasisInput

/-!
# Regrouping basis columns at a physical input cut

The empty input of a basis column has a unique wire assignment.
Regrouping does not insert a preparatory gate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
local instance in7Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

def bundle (M : Act Q (grid B S) start) : Act (words S Q) B start :=
  M.submatrix (collect B S Q).symm (fun _ => default)

theorem bundle_mul (M : Act Q (grid B S) (grid A S)) (N : Act Q (grid A S) start) :
    bundle (M * N) = blocks M * bundle N :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

theorem bundle_word (z : Wire (grid A S) Q) :
    bundle (loadWord z) = loadWord (collect A S Q z) := by
  ext y i
  simp only [bundle, Matrix.submatrix_apply, loadWord, Matrix.of_apply, Equiv.symm_apply_eq]

theorem void_bank (D : start → Mat Q S) (a : Wire start Q) (b : Wire start S) :
    bank D a b = 1 := by
  rw [bank, Matrix.piKron_apply, Fintype.prod_empty]

theorem read_bundle (c : Coding Q S) (i : (c.read B).Index)
    (N : Act Q (grid B S) start) :
    (c.read B).op i * N =
      bank (fun j => c.decode.op (i j)) * bundle N * bank (fun _ : start => c.encode) := by
  ext y a
  conv_rhs =>
    rw [Matrix.mul_apply, Fintype.sum_unique, void_bank, mul_one, Matrix.mul_apply]
  rw [Matrix.mul_apply, Subsingleton.elim a default]
  refine Fintype.sum_equiv (collect B S Q) _ _ (fun x => ?_)
  rw [bundle, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

theorem writer_word (c : Coding Q S) (x : Wire A Q) (β : A → Bool)
    {E : A → Mat (words S Q) Q} (he : Allows c.cut.write β E)
    {H : A → Mat (words S Q) (words S Q)} {z : Wire A (words S Q)}
    (hh : ∀ i y, H i y (z i) = E i y (x i)) :
    bank H * loadWord z ∈ c.cut.through (Clean start) β (basis x β) := by
  let F : start → Mat Q (words S Q) := fun _ => 0
  have hf : Allows c.cut.read (Clean start) F := fun i => isEmptyElim i
  suffices bank H * loadWord z = bank E * loadWord x * bank F from
    this.symm ▸ c.cut.factor hf he (own x β)
  ext y a
  rw [mul_word, Matrix.mul_apply, Fintype.sum_unique, void_bank, mul_one]
  have hm : (bank E * loadWord x) y default = bank E y x := by
    simp [Matrix.mul_apply, loadWord]
  rw [hm]
  rw [bank, bank, Matrix.piKron_apply, Matrix.piKron_apply]
  exact prod_congr rfl fun i _ => hh i _

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
