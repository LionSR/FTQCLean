/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.CutIncidence

/-!
# Charging a check only to blocks its support meets

Choose original checks forming a basis modulo the kernel of the
restriction. The same cut space remains and every selected check
must touch this block. A nonnegative cost attached to a check can
therefore be charged at most its weight times over a partition.
-/

open Finset Symp

namespace StabCode

variable {ι J B : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq B]
  {C : StabCode ι} {G : J → Pauli ι}

/-- Preserve the whole restricted space and discard checks that
vanish on this block. No correctness assumption on the block. -/
theorem IsGeneratedBy.block_basis (hG : C.IsGeneratedBy G) (f : ι → B) (i : B) :
    ∃ (L : Finset J) (T : StabCode ι), T.IsBasis (fun j : ↥L => G j) ∧
      T.cutSpace (Fintype.fiber f i) = C.cutSpace (Fintype.fiber f i) ∧
      ∀ j ∈ L, i ∈ (G j).support.image f := by
  let r := Symp.restrict (K := F2) (Fintype.fiber f i : Set ι)
  obtain ⟨L, T, ht, hb, hd, hc, _⟩ := hG.exists_basis_mod (LinearMap.ker r)
  refine ⟨L, T, hb, le_antisymm (Submodule.map_mono (hat_mono ht)) ?_, ?_⟩
  · rw [cutSpace, cutSpace, Submodule.map_le_iff_le_comap, Submodule.comap_map_eq]
    exact hc
  intro j hj
  apply mem_image_of_restrict_ne_zero
  intro he
  exact hb.isIndependent.ne_zero ⟨j, hj⟩ (Submodule.disjoint_def.mp hd _
    (toSymp_mem_hat (hb.isGeneratedBy.mem ⟨j, hj⟩)) (LinearMap.mem_ker.mpr he))

variable [Fintype J] [Fintype B]

/-- Transfer a bound valid for every independent subfamily to the
sum of cut ebits. Also retains possible savings when several sites
of the same check lie inside a single block. -/
theorem IsGeneratedBy.sum_block_price (hG : C.IsGeneratedBy G) (f : ι → B)
    (a : ℝ) (t : B → ℝ) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (h : ∀ (i : B) (L : Finset J) (T : StabCode ι), T.IsBasis (fun j : ↥L => G j) →
      T.cutEbits (Fintype.fiber f i) * a ≤ t i + ∑ j : ↥L, w j) :
    (∑ i, (C.cutEbits (Fintype.fiber f i) : ℝ)) * a ≤
      ∑ i, t i + ∑ j, ((G j).support.image f).card * w j := by
  classical
  have he (i : B) : C.cutEbits (Fintype.fiber f i) * a ≤
      t i + ∑ j : J, if i ∈ (G j).support.image f then w j else 0 := by
    obtain ⟨L, T, hb, hd, hl⟩ := hG.block_basis f i
    rw [cutEbits, ← hd]
    refine (h i L T hb).trans (add_le_add le_rfl ?_)
    rw [← L.sum_subtype (fun _ => Iff.rfl) w, ← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_filter.mpr ⟨mem_univ j, hl j hj⟩) (fun j _ _ => hw j)
  rw [Finset.sum_mul]
  refine (sum_le_sum fun i _ => he i).trans_eq ?_
  rw [sum_add_distrib, sum_comm (s := univ) (t := univ) (f := fun i j =>
    if i ∈ (G j).support.image f then w j else 0)]
  simp only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

/-- A uniform lower bound on the total cut ebits over partitions
into correctable regions. -/
def BlockBound (C : StabCode ι) (q : ℝ) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] (g : ι → D),
    (∀ i, C.IsCorrectable (Fintype.fiber g i : Set ι)) →
      q ≤ ∑ i, (C.cutEbits (Fintype.fiber g i) : ℝ)

theorem blockBound (C : StabCode ι) : C.BlockBound C.numLogical := by
  intro D _ _ g hg
  rw [← Nat.cast_sum]
  exact_mod_cast C.numLogical_le_sum_block_cutEbits g hg

omit [Fintype J] in
/-- Use the incidence inequality where there is a weight cap. -/
theorem IsGeneratedBy.blockBound (hG : C.IsGeneratedBy G) {w : ℕ} (hw : 2 < w)
    (h : ∀ j, (G j).support.card ≤ w) :
    C.BlockBound (w * C.numLogical / ((w : ℝ) - 2)) := by
  intro D _ _ g hg
  have hc := hG.cut_incidence g hg (fun j => card_image_le.trans (h j))
  have hh : (2 : ℝ) * ∑ i, (C.cutEbits (Fintype.fiber g i) : ℝ) + w * C.numLogical ≤
      w * ∑ i, (C.cutEbits (Fintype.fiber g i) : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hc
  rw [div_le_iff₀ (sub_pos.mpr (by exact_mod_cast hw))]
  linarith only [hh]

end StabCode
