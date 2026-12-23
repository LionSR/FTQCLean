/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Headline

/-!
# Product decoding of the visible registers commutes with removing spare wires
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable (c : Coding Q S)

theorem read_bank (M : A → Mat Q Q) :
    blocks ((c.read A).adjoint.map (bank M)) =
      bank (Q := words S Q) (X := words S Q) (fun i => c.decode.adjoint.map (M i)) := by
  let L := KrausFamily.pi (fun _ : A => c.decode)
  have he : blocks ((c.read A).adjoint.map (bank M)) = L.adjoint.map (bank M) := by
    have hh := pull_reindex L (collect A S Q) (Equiv.refl _) (bank M)
    exact congrArg (blocks (S := S) (B := A) (A := A) (Q := Q)) hh
  rw [he]
  change (∑ j : A → c.decode.Index, (Matrix.piKron fun i => c.decode.op (j i))ᴴ *
    Matrix.piKron M * ((Matrix.piKron fun i => c.decode.op (j i))ᴴ)ᴴ) = _
  simp only [Matrix.piKron_conjTranspose, Matrix.piKron_mul]
  exact KrausFamily.sum_piKron (fun i j => (c.decode.op j)ᴴ * M i * ((c.decode.op j)ᴴ)ᴴ)

theorem read_product {i : A → B} (hi : Function.Injective i) (M : A → Mat Q Q) :
    (c.read B).adjoint.map (expose i (bank M)) =
      expose (gridLift S i) ((c.read A).adjoint.map (bank M)) := by
  classical
  let N : B → Mat Q Q := fun b => if h : ∃ a, i a = b then M h.choose else 1
  have h (a : A) : N (i a) = M a := by
    unfold N
    split
    · next h => exact congrArg M (hi h.choose_spec)
    next hn => exact False.elim (hn ⟨a, rfl⟩)
  have h₀ (b : B) (hn : ∀ a, i a ≠ b) : N b = 1 := dite_eq_right (not_exists.mpr hn)
  have ht : c.decode.adjoint.map 1 = 1 := by
    simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
      Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
      KrausFamily.isTP_iff_effect_eq_one.mp c.tp
  apply blocks_injective
  rw [expose_bank hi h h₀, read_bank, blocks_expose, read_bank]
  symm
  apply expose_bank hi
  · intro a
    rw [h]
  intro b hb
  rw [h₀ _ hb, ht]

theorem read_link {i : A → B} (hi : Function.Injective i) :
    Link (gridLift S i) i (c.read A) (c.read B) := by
  intro M
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hs : Matrix.single x y (M x y) = M x y • Matrix.single x y (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, ← bank_single, map_smul, map_smul, map_smul, map_smul, read_product c hi]

theorem unpack_link (r : ℕ) {i : A → B} (hi : Function.Injective i) :
    Link (regionMap S r i) i (c.unpack r A) (c.unpack r B) := by
  induction r generalizing A B with
  | zero =>
    intro M
    change (KrausFamily.single (1 : Act Q B B)).adjoint.map (expose i M) =
      expose i ((KrausFamily.single (1 : Act Q A A)).adjoint.map M)
    simp only [KrausFamily.map_apply, KrausFamily.adjoint, KrausFamily.single,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Fintype.sum_unique]
  | succ r ih => exact (ih (grid_injection hi S)).thenDo (read_link c hi)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
