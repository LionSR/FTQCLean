/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Contractions

/-!
# Selection of the distinguished factor by the other rows
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

namespace Reserve

variable {W : SetUp Q} {c : Code Q S} {D : Type}

variable [Fintype D] (e : A ≃ Unit ⊕ D) {Z : Type}

def entry (o : Q) : Matrix (Wire A Q) Q ℂ :=
  join e 1 (fun _ x => if x = o then 1 else 0)

def exit (v : D → Q → ℂ) : Matrix Q (Wire A Q) ℂ :=
  (join e 1 v)ᵀ

theorem entry_mul (K : A → Mat X Q) (o : Q) (L : Matrix Q Z ℂ) :
    bank K * entry e o * L = join e (K (e.symm (.inl ())) * L)
      (fun j t => K (e.symm (.inr j)) t o) := by
  rw [entry, left_join, Matrix.mul_one, join_mul]
  congr 1
  funext j t
  simp [Matrix.mulVec, dotProduct]

theorem exit_mul (K : A → Mat Y X) (L : Matrix Y Z ℂ) (R : D → Y → ℂ) :
    ∃ V : D → X → ℂ,
      (join e L R)ᵀ * bank K = Lᵀ * K (e.symm (.inl ())) * exit e V := by
  rw [right_join]
  refine ⟨fun j => ((K (e.symm (.inr j)))ᵀ).mulVec (R j), ?_⟩
  rw [exit, ← Matrix.transpose_transpose (Lᵀ * K (e.symm (.inl ()))),
    ← Matrix.transpose_mul, join_mul, Matrix.one_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

theorem exit_entry (v : D → Q → ℂ) (o : Q) :
    exit e v * entry e o = (∏ j, v j o) • (1 : Mat Q Q) := by
  ext x y
  let L : A → Q → ℂ := bundle e (fun t => if t = x then 1 else 0) v
  let R : A → Q → ℂ :=
    bundle e (fun t => if t = y then 1 else 0) (fun _ t => if t = o then 1 else 0)
  have he : (exit e v * entry e o) x y =
      ∏ i : A, ∑ t : Q, L i t * R i t := by
    rw [Matrix.mul_apply, Fintype.prod_sum]
    refine sum_congr rfl fun z _ => ?_
    have h₁ := prod_join e (1 : Mat Q Q) v z x
    have h₂ := prod_join e (1 : Mat Q Q) (fun _ t => if t = o then 1 else 0) z y
    rw [prod_mul_distrib]
    exact (congrArg₂ (· * ·) h₁ h₂).symm
  rw [he, split_product e]
  simp [L, R, Matrix.one_apply, mul_comm, eq_comm]

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
