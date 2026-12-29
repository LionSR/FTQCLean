/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SparseShifts
import FTQCLean.Stabilizer.BPT.Correctable

/-!
# Sampling a cut of correctable regions

A logical operator supported in a union of correctable regions must change
the syndrome on at least one piece. For checks of weight at most `D`, some
bipartition of the pieces detects at least `1/D` of the logical dimension in
independent common shifts. The conclusion has no degree or distance factor.
-/

open Finset Module LinearMap LocalCode

variable {ι B α : Type} [Fintype ι] [DecidableEq ι] {C : StabCode ι} {M : B → Pauli ι}
  {A : Finset ι} {D R : ℕ}

namespace StabCode.IsGeneratedBy

/-- Shared shift rank is intrinsic to the stabilizer, independently of the choice
of generators or redundant reported checks. -/
theorem shiftRank_eq {B' : Type} {M' : B' → Pauli ι} (hM : C.IsGeneratedBy M)
    (hM' : C.IsGeneratedBy M') (U V : Finset ι) :
    shiftRank C M U V = shiftRank C M' U V := by
  have he : LinearMap.ker (cutShift M U) = LinearMap.ker (cutShift M' U) := by
    ext v
    rw [mem_ker, mem_ker, cutShift_eq, cutShift_eq, hM.syndrome_eq_zero_iff,
      hM'.syndrome_eq_zero_iff]
  have h := (normalizersOn C (U ∪ V)).finrank_map_add_finrank_inf_ker (cutShift M U)
  rw [he] at h
  exact Nat.add_right_cancel (h.trans
    ((normalizersOn C (U ∪ V)).finrank_map_add_finrank_inf_ker (cutShift M' U)).symm)

variable [Finite α] [DecidableEq α]

private theorem checks_of_rows_zero (hM : C.IsGeneratedBy M) (c : ι → α)
    (hc : ∀ t, C.CorrectsErasure (A.filter fun i => c i = t)) (v : normalizersOn C A)
    (hv : ∀ j x, shiftRow C M A c j x v = 0) : v.val ∈ C.hat := by
  let := Fintype.ofFinite α
  let U := fun t => A.filter fun i => c i = t
  have hsum : v.val = ∑ t, Symp.restrict (U t : Set ι) v.val := by
    calc
      v.val = Symp.restrict (A : Set ι) v.val :=
        (Symp.restrict_eq_self_iff.mpr v.property.2).symm
      _ = _ := by
        funext j
        cases j with
        | inl i => by_cases hi : i ∈ A <;> simp [Finset.sum_apply, U, hi]
        | inr i => by_cases hi : i ∈ A <;> simp [Finset.sum_apply, U, hi]
  rw [hsum]
  apply Submodule.sum_mem
  intro t _
  have hz : cutShift M (U t) v.val = 0 := by
    let x : α → F2 := fun z => if z = t then 1 else 0
    have he : U t = selected A c x := by
      ext i
      by_cases hi : c i = t <;> simp [U, selected, x, hi]
    rw [he]
    exact funext fun j => hv j x
  rw [cutShift_eq, hM.syndrome_eq_zero_iff, StabCode.mem_normalizer_iff_toSymp,
    Pauli.toSymp_herm] at hz
  exact correctsErasure_iff_symp.mp (hc t) ⟨hz, Symp.restrict_mem_supported _ _⟩

/-- **Bounded-weight cut lemma.** A whole coloring is sampled by a single cut.
The upper bound on shared syndrome rank need only hold between unions of colors. -/
theorem logicalDim_colors (hM : C.IsGeneratedBy M) (hD : 0 < D)
    (hw : ∀ j, (M j).weight ≤ D) (c : ι → α)
    (hc : ∀ t, C.CorrectsErasure (A.filter fun i => c i = t))
    (hr : ∀ x, shiftRank C M (selected A c x) (A \ selected A c x) ≤ R) :
    C.logicalDim A ≤ D * R := by
  let N := normalizersOn C A
  let L := shiftRow C M A c
  let P := ⨆ j, LinearMap.range (L j)
  let f := fun x => (cutShift M (selected A c x)).domRestrict N
  have hf (x) : finrank F2 (LinearMap.range (f x)) ≤ R := by
    have h := hr x
    rw [shiftRank, union_sdiff_of_subset (show selected A c x ⊆ A from filter_subset _ _)] at h
    unfold f
    rw [range_domRestrict]
    exact h
  have hp : finrank F2 P ≤ D * R :=
    joint_rank_le L f (fun _ _ _ => rfl) (fun j => shiftRow_rank hM A c j hD (hw j)) hf
  have hs : P.dualCoannihilator.map N.subtype ≤ C.hat ⊓ Symp.supported (A : Set ι) := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
    refine ⟨hM.checks_of_rows_zero c hc v ?_, v.property.2⟩
    exact fun j x => (Submodule.mem_dualCoannihilator v).mp hv _
      (Submodule.mem_iSup_of_mem j (mem_range_self (L j) x))
  have hk := Submodule.finrank_mono hs
  rw [Submodule.finrank_map_subtype_eq] at hk
  have he := Subspace.finrank_add_finrank_dualCoannihilator_eq P
  exact Nat.le_of_add_le_add_right
    (((C.logicalDim_add A).trans he.symm).le.trans (Nat.add_le_add hp hk))

end StabCode.IsGeneratedBy
