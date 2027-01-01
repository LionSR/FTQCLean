/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Concatenation.Decoding
import FTQCLean.Stabilizer.ErrorStructure.Erasure.ErasureRank
import FTQCLean.Classical.Weights.GeneralizedHammingWeights

/-!
# Logical erasure counts of classical codes and repetition blocks

For a Z-type stabilizer built from a classical code C, logical leakage
on E is dim C plus the dimension shortened to E minus that shortened
to its complement. For disjoint repetition blocks, the two shortenings
count completely erased and completely surviving blocks respectively.

This calculation permits variable block sizes, holes and arbitrary
correlations between the physical erasures.
-/

open Finset Module

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- Stabilizers of the Z-type code supported on E are shortened dual words. -/
theorem stabilizerCount_zType (C : LinearCode F2 ι) (E : Finset ι) :
    (zType C).toStabCode.stabilizerCount E =
      finrank F2 (C.dual ⊓ LinearCode.supported E : Submodule F2 (ι → F2)) := by
  let V := (zType C).toStabCode.hat ⊓ Symp.supported (E : Set ι)
  let W := C.dual ⊓ LinearCode.supported E
  have e : V ≃ₗ[F2] W :=
    { toFun := fun v => ⟨Symp.z v.val, (mem_hat_toStabCode.1 v.property.1).2,
        fun i hi => (Symp.mem_supported.1 v.property.2 i hi).2⟩
      invFun := fun x => ⟨Symp.mk 0 x.val, mem_hat_toStabCode.2 ⟨zero_mem _, x.property.1⟩,
        fun i hi => ⟨rfl, x.property.2 i hi⟩⟩
      map_add' := fun _ _ => Subtype.ext (map_add Symp.z _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul Symp.z _ _)
      left_inv := fun v => Subtype.ext (by
        have h : Symp.x v.val = 0 := (Submodule.mem_bot F2).1
          (mem_hat_toStabCode.1 v.property.1).1
        change Symp.mk 0 (Symp.z v.val) = v.val
        exact h ▸ Symp.mk_x_z v.val)
      right_inv := fun _ => Subtype.ext rfl }
  exact e.finrank_eq

/-- Leakage is determined by the two classical shortening dimensions. -/
theorem logicalCount_zType [DecidableEq ι] (C : LinearCode F2 ι) (E : Finset ι) :
    (zType C).toStabCode.logicalCount E +
        finrank F2 (C ⊓ LinearCode.supported Eᶜ : Submodule F2 (ι → F2)) =
      finrank F2 C + finrank F2 (C ⊓ LinearCode.supported E : Submodule F2 (ι → F2)) := by
  have h := (zType C).toStabCode.logicalCount_add_rank_add_stabilizerCount E
  rw [stabilizerCount_zType, stabilizerCount_zType] at h
  have hn := (zType C).toStabCode.rank_add_numLogical
  rw [numLogical_zType] at hn
  have ha := LinearCode.finrank_inf_supported_dual C E
  have hb := LinearCode.finrank_inf_supported_dual C Eᶜ
  rw [compl_compl] at hb
  have := card_add_card_compl E
  omega

end CSSCode

/-- A family of pairwise disjoint nonempty blocks. Sites outside the
blocks are allowed and will be fixed to zero. -/
structure RepetitionBlocks (κ ι : Type*) where
  block : κ → Finset ι
  nonempty : ∀ a, (block a).Nonempty
  disjoint : Pairwise (fun a b => Disjoint (block a) (block b))

namespace RepetitionBlocks

variable {κ ι : Type*} [Fintype κ] [DecidableEq ι] (B : RepetitionBlocks κ ι)

/-- The classical encoding repeats each bit on its own block. -/
def repeatMap : (κ → F2) →ₗ[F2] (ι → F2) where
  toFun x i := ∑ a, if i ∈ B.block a then x a else 0
  map_add' x y := by
    ext i
    rw [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by simp [ite_add_ite]
  map_smul' c x := by
    ext i
    rw [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact sum_congr rfl fun a _ => by simp

theorem repeatMap_apply (x : κ → F2) {a : κ} {i : ι} (hi : i ∈ B.block a) :
    B.repeatMap x i = x a := by
  classical
  change (∑ b, if i ∈ B.block b then x b else 0) = x a
  rw [sum_eq_single_of_mem a (mem_univ _), ite_eq_left hi]
  exact fun b _ hb => ite_eq_right (disjoint_right.1 (B.disjoint hb) hi)

theorem repeatMap_injective : Function.Injective B.repeatMap := by
  intro x y h
  funext a
  obtain ⟨i, hi⟩ := B.nonempty a
  rw [← B.repeatMap_apply x hi, ← B.repeatMap_apply y hi, h]

/-- Blocks contained in a region. -/
def full (E : Finset ι) : Finset κ := univ.filter fun a => B.block a ⊆ E

@[simp] theorem mem_full {a : κ} {E : Finset ι} :
    a ∈ B.full E ↔ B.block a ⊆ E := by simp [full]

theorem finrank_supported (E : Finset ι) :
    finrank F2 (LinearMap.range B.repeatMap ⊓ LinearCode.supported E :
      Submodule F2 (ι → F2)) = (B.full E).card := by
  have he : LinearMap.range B.repeatMap ⊓ LinearCode.supported E =
      (LinearCode.supported (B.full E)).map B.repeatMap := by
    ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      refine ⟨x, fun a ha => ?_, rfl⟩
      obtain ⟨i, hi, he⟩ := not_subset.1 (mt B.mem_full.2 ha)
      exact (B.repeatMap_apply x hi).symm.trans (hx i he)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, fun i hi => ?_⟩
      change (∑ a, if i ∈ B.block a then x a else 0) = 0
      refine sum_eq_zero fun a _ => ?_
      split_ifs with ha
      · exact hx a (fun hu => hi (B.mem_full.1 hu ha))
      · rfl
  rw [he, ← (Submodule.equivMapOfInjective B.repeatMap B.repeatMap_injective _).finrank_eq,
    LinearCode.finrank_supported]

variable [Fintype ι]

/-- Quantum repetition inside each block. -/
def code : StabCode ι := (CSSCode.zType (LinearMap.range B.repeatMap)).toStabCode

@[simp] theorem numLogical : B.code.numLogical = Fintype.card κ := by
  rw [code, CSSCode.numLogical_zType, LinearMap.finrank_range_of_inj B.repeatMap_injective,
    Module.finrank_fintype_fun_eq_card]

/-- Each fully erased block leaks two logical Pauli bits, a partly
erased block leaks one, and a surviving block leaks none. -/
theorem logicalCount (E : Finset ι) :
    B.code.logicalCount E + (B.full Eᶜ).card = Fintype.card κ + (B.full E).card := by
  rw [code, ← B.finrank_supported, ← B.finrank_supported, CSSCode.logicalCount_zType,
    LinearMap.finrank_range_of_inj B.repeatMap_injective, Module.finrank_fintype_fun_eq_card]

end RepetitionBlocks
