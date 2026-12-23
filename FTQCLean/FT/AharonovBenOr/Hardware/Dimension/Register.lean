/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Adapter
import FTQCLean.FT.AharonovBenOr.Network.Basis.Comparison

/-!
# Encoding and resetting complete registers

The input map is a basis inclusion. The output map is a tensor product,
so a leaked symbol never triggers a reset at an unaffected symbol.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

namespace Adapter

variable (a : Adapter Q T)

def input (x : Wire A Q) : Wire A T := a.embed ∘ x

def output (y : Wire A T) : Wire A Q := a.report ∘ y

def tag (y : Wire A T) : A → a.Mark := a.mark ∘ y

theorem output_input (x : Wire A Q) : a.output (a.input x) = x :=
  funext fun _ => a.report_embed _

theorem tag_input (x : Wire A Q) : a.tag (a.input x) = fun _ => .inl () :=
  funext fun _ => a.mark_embed _

theorem input_injective : Function.Injective (a.input (A := A)) :=
  Function.LeftInverse.injective a.output_input

def inclusion (A : Ports) : Wire A Q ↪ Wire A T := ⟨a.input, a.input_injective⟩

def pack (A : Ports) : KrausFamily (Wire A Q) (Wire A T) :=
  KrausFamily.embed (a.inclusion A)

def unpack (A : Ports) : KrausFamily (Wire A T) (Wire A Q) :=
  KrausFamily.pi (fun _ : A => a.decoder)

theorem pack_tp (A : Ports) : (a.pack A).IsTP := KrausFamily.isTP_embed _

theorem unpack_tp (A : Ports) : (a.unpack A).IsTP := KrausFamily.isTP_pi fun _ => a.decoder_tp

theorem inclusion_bank (A : Ports) :
    Matrix.basisInclusion (a.inclusion A) = bank (fun _ : A => Matrix.basisInclusion a.embed) := by
  ext x y
  simp only [bank, Matrix.piKron_apply, Matrix.basisInclusion, Matrix.submatrix_apply,
    Matrix.one_apply, id_eq, Fintype.prod_boole, ← funext_iff]
  rfl

theorem pack_density (x : Wire A Q) :
    (a.pack A).map (Entrance.density x) = Entrance.density (a.input x) := by
  let : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩
  rw [pack, KrausFamily.map_embed_apply, Entrance.density_formula, Entrance.density_formula]
  have he : Matrix.basisInclusion (a.inclusion A) * loadWord x =
      (loadWord (a.input x)).submatrix id (fun _ (e : start) => isEmptyElim e) := by
    ext y z
    simp [Matrix.mul_apply, loadWord, Matrix.basisInclusion, Matrix.one_apply, inclusion]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, he]
  ext y z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    id_eq, Fintype.sum_unique]
  rfl

theorem unpack_entry (j : A → a.Mark) (x : Wire A Q) (y : Wire A T) :
    (a.unpack A).op j x y = if j = a.tag y ∧ x = a.output y then 1 else 0 := by
  change (∏ i, a.decoder.op (j i) (x i) (y i)) = _
  simp only [decoder_entry, Fintype.prod_boole, forall_and, ← funext_iff]
  rfl

theorem unpack_born [DecidableEq O] (f : Wire A Q → O) (M : Act T A A) :
    SupportedChannel.born f ((a.unpack A).map M) =
      SupportedChannel.born (f ∘ a.output) M := by
  let R (y : Wire A T) (x : Wire A Q) := x = a.output y
  have h (j : A → a.Mark) (y : Wire A T) (x : Wire A Q)
      (hj : (a.unpack A).op j x y ≠ 0) : R y x := by
    rw [a.unpack_entry j x y] at hj
    by_contra he
    exact hj (ite_eq_right fun e => he e.2)
  let D : SupportedChannel R := ⟨a.unpack A, a.unpack_tp A, h⟩
  exact SupportedChannel.born_map D (f ∘ a.output) f (fun _ _ e => congrArg f e) M

end Adapter

end

end FTQCLean.AharonovBenOr.LevelReduction
