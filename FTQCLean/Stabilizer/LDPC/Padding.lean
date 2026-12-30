/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.BoundedChecks
import FTQCLean.Stabilizer.LogicalCounting
import FTQCLean.ForMathlib.LinearAlgebra.FinrankMap

/-!
# Placing a sparse stabilizer code on a larger array

An embedding can leave unused physical sites. Give each unused site
one single-qubit Z check. They contribute the same kernel to supported
normalizers and supported checks, so the full logical-count profile pulls
back along the embedding, even when those extra sites are erased.
-/

open Finset Module

namespace StabCode.Padding

variable {ι ν : Type} (e : ι ↪ ν)

private def cut : Symp ν F2 →ₗ[F2] Symp ι F2 :=
  LinearMap.funLeft F2 F2 (Sum.map e e)

private noncomputable def put (v : Symp ι F2) : Symp ν F2 :=
  Symp.mk (Function.extend e (Symp.x v) 0) (Function.extend e (Symp.z v) 0)

private theorem cut_put (v : Symp ι F2) : cut e (put e v) = v := by
  funext s
  cases s with
  | inl i => exact e.injective.extend_apply _ _ i
  | inr i => exact e.injective.extend_apply _ _ i

private def Fixed (v : Symp ν F2) : Prop :=
  ∀ j ∉ Set.range e, v (.inl j) = 0

private theorem put_out (v : Symp ι F2) (j : ν) (hj : j ∉ Set.range e) :
    put e v (.inl j) = 0 ∧ put e v (.inr j) = 0 :=
  ⟨Function.extend_apply' _ _ j hj, Function.extend_apply' _ _ j hj⟩

private def space (V : Submodule F2 (Symp ι F2)) : Submodule F2 (Symp ν F2) where
  carrier := {v | cut e v ∈ V ∧ Fixed e v}
  zero_mem' := ⟨by rw [map_zero]; exact V.zero_mem, fun _ _ => rfl⟩
  add_mem' {v u} hv hu := ⟨by rw [map_add]; exact V.add_mem hv.1 hu.1, fun j hj => by
    simp [hv.2 j hj, hu.2 j hj]⟩
  smul_mem' c v hv := ⟨by rw [map_smul]; exact V.smul_mem c hv.1, fun j hj => by
    simp [hv.2 j hj]⟩

private theorem put_mem {V : Submodule F2 (Symp ι F2)} {v : Symp ι F2}
    (hv : v ∈ V) : put e v ∈ space e V :=
  ⟨by rwa [cut_put], fun j hj => (put_out e v j hj).1⟩

variable [Fintype ι] [Fintype ν]

private theorem weight_cut_le (v : Symp ν F2) : (cut e v).weight ≤ v.weight := by
  refine card_le_card_of_injOn e ?_ e.injective.injOn
  intro i hi
  exact Symp.mem_support.mpr ((Symp.mem_support (v := cut e v) (i := i)).mp hi)

private theorem form_cut {u v : Symp ν F2}
    (h : ∀ j ∉ Set.range e, u (.inr j) * v (.inl j) = 0 ∧ u (.inl j) * v (.inr j) = 0) :
    Symp.form (cut e u) (cut e v) = Symp.form u v := by
  rw [Symp.form_apply, Symp.form_apply]
  exact congrArg₂ (· - ·)
    (Fintype.sum_of_injective e e.injective _ _ (fun j hj => (h j hj).1) (fun _ => rfl))
    (Fintype.sum_of_injective e e.injective _ _ (fun j hj => (h j hj).2) (fun _ => rfl))

private theorem form_put (v : Symp ι F2) (u : Symp ν F2) :
    Symp.form (put e v) u = Symp.form v (cut e u) := by
  rw [← form_cut e, cut_put]
  intro j hj
  simp [(put_out e v j hj).1, (put_out e v j hj).2]

private theorem space_dual_le (V : Submodule F2 (Symp ι F2)) :
    space e (Symp.dual V) ≤ Symp.dual (space e V) := by
  intro v hv
  refine Symp.mem_dual.mpr fun u hu => ?_
  rw [← form_cut e]
  · exact Symp.mem_dual.mp hv.1 _ hu.1
  intro j hj
  simp [hu.2 j hj, hv.2 j hj]

private theorem isotropic (S : StabCode ι) : Symp.IsIsotropic (space e S.hat) :=
  fun _ hv => space_dual_le e S.hat ⟨S.hat_le_dual hv.1, hv.2⟩

variable [DecidableEq ν]

private def checkZ (j : ν) : Symp ν F2 := Symp.mk 0 (Pi.single j 1)

private theorem form_checkZ (j : ν) (v : Symp ν F2) :
    Symp.form (checkZ j) v = v (.inl j) := by
  simp [checkZ, Symp.form_apply, single_dotProduct]

omit [Fintype ι] [Fintype ν] in
private theorem checkZ_mem (V : Submodule F2 (Symp ι F2)) {j : ν} (hj : j ∉ Set.range e) :
    checkZ j ∈ space e V := by
  have h : cut e (checkZ j) = 0 := by
    funext s
    cases s with
    | inl => rfl
    | inr i =>
      change (Pi.single j 1 : ν → F2) (e i) = 0
      exact Pi.single_eq_of_ne (fun he => hj ⟨i, he⟩) _
  exact ⟨by rw [h]; exact V.zero_mem, fun _ _ => rfl⟩

omit [DecidableEq ν] in
private theorem dual_space (V : Submodule F2 (Symp ι F2)) :
    Symp.dual (space e V) = space e (Symp.dual V) := by
  classical
  refine le_antisymm ?_ (space_dual_le e V)
  intro v hv
  have h := Symp.mem_dual.mp hv
  refine ⟨Symp.mem_dual.mpr fun u hu => ?_, fun j hj => ?_⟩
  · rw [← form_put e]
    exact h _ (put_mem e hu)
  rw [← form_checkZ j v]
  exact h _ (checkZ_mem e _ hj)

omit [DecidableEq ν] [Fintype ι] [Fintype ν] in
private theorem image_supported (V : Submodule F2 (Symp ι F2)) (E : Finset ν) :
    (space e V ⊓ Symp.supported (E : Set ν) : Submodule F2 (Symp ν F2)).map (cut e) =
      V ⊓ Symp.supported ((E.preimage e e.injective.injOn : Finset ι) : Set ι) := by
  ext v
  constructor
  · rintro ⟨u, ⟨hu, hs⟩, rfl⟩
    exact ⟨hu.1, Symp.mem_supported.mpr fun i hi =>
      (Symp.mem_supported.mp hs (e i) fun h => hi (mem_preimage.mpr h))⟩
  rintro ⟨hv, hs⟩
  refine ⟨put e v, ⟨put_mem e hv, Symp.mem_supported.mpr ?_⟩, cut_put e v⟩
  intro j hj
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    have hi := Symp.mem_supported.mp hs i fun h => hj (mem_preimage.mp h)
    rw [← cut_put e v] at hi
    exact hi
  exact put_out e v j h

omit [DecidableEq ν] [Fintype ι] [Fintype ν] in
private theorem rank_supported [Finite ν] (V : Submodule F2 (Symp ι F2)) (E : Finset ν) :
    finrank F2 (space e V ⊓ Symp.supported (E : Set ν) : Submodule F2 (Symp ν F2)) =
      finrank F2 (V ⊓ Symp.supported ((E.preimage e e.injective.injOn : Finset ι) : Set ι) :
        Submodule F2 (Symp ι F2)) +
      finrank F2 (space e ⊥ ⊓ Symp.supported (E : Set ν) : Submodule F2 (Symp ν F2)) := by
  rw [← Submodule.finrank_map_add_finrank_inf_ker (cut e), image_supported]
  have he : (space e V ⊓ Symp.supported (E : Set ν)) ⊓ LinearMap.ker (cut e) =
      space e ⊥ ⊓ Symp.supported (E : Set ν) := by
    ext v
    simp only [Submodule.mem_inf, LinearMap.mem_ker]
    change ((cut e v ∈ V ∧ Fixed e v) ∧ _) ∧ cut e v = 0 ↔
      (cut e v ∈ (⊥ : Submodule F2 (Symp ι F2)) ∧ Fixed e v) ∧ _
    rw [Submodule.mem_bot]
    by_cases h : cut e v = 0 <;> simp [h]
  rw [he]

variable [DecidableEq ι] {S : StabCode ι} {T : StabCode ν}

omit [DecidableEq ι] [DecidableEq ν] in
private theorem logicalCount_eq (h : T.hat = space e S.hat) (E : Finset ν) :
    T.logicalCount E = S.logicalCount (E.preimage e e.injective.injOn) := by
  rw [logicalCount, logicalCount, h, dual_space, rank_supported, rank_supported e S.hat]
  omega

omit [DecidableEq ι] [DecidableEq ν] in
private theorem support_put (v : Symp ι F2) :
    (put e v).support = v.support.map e := by
  ext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    rw [mem_map', Symp.mem_support, Symp.mem_support]
    change (cut e (put e v) (.inl i) ≠ 0 ∨ cut e (put e v) (.inr i) ≠ 0) ↔ _
    rw [cut_put]
  have ht := put_out e v j h
  have hn : j ∉ v.support.map e := by
    rintro hj
    obtain ⟨i, _, h'⟩ := Finset.mem_map.mp hj
    exact h ⟨i, h'⟩
  simp [hn, ht.1, ht.2]

omit [DecidableEq ι] [Fintype ι] in
private theorem support_checkZ (j : ν) : (checkZ j).support = {j} := by
  ext i
  by_cases hij : i = j
  · subst i
    simp [checkZ]
  simp [checkZ, hij]

private theorem boundedChecks {w l : ℕ} (h : T.hat = space e S.hat)
    (hs : S.HasBoundedChecks w l) :
    T.HasBoundedChecks (max w 1) (max l 1) := by
  classical
  obtain ⟨α, _, g, hg, hr, hc⟩ := hs
  let J := {j : ν // j ∉ Set.range e}
  choose f hf hf' using fun i => mem_hat.mp (show put e (g i).toSymp ∈ T.hat by
    rw [h]
    exact put_mem e (toSymp_mem_hat (hg.mem i)))
  choose z hz hz' using fun j : J => mem_hat.mp (show checkZ j.val ∈ T.hat by
    rw [h]
    exact checkZ_mem e S.hat j.property)
  have hF (i : α) : (f i).support = (g i).support.map e := by
    rw [GenPauli.support_def, hf', support_put, ← GenPauli.support_def]
  have hZ (j : J) : (z j).support = {j.val} := by
    rw [GenPauli.support_def, hz', support_checkZ]
  refine ⟨α ⊕ J, inferInstance, Sum.elim f z, ?_, ?_, ?_⟩
  · apply isGeneratedBy_of_normalizer
    · rintro (i | j)
      · exact hf i
      · exact hz j
    intro P hP
    rw [mem_normalizer_iff_toSymp, h, dual_space]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hg.hat_eq, Symp.mem_dual_span, Set.forall_mem_range]
      intro i
      have hi := Pauli.commute_iff.mp (hP (.inl i))
      rwa [Sum.elim_inl, hf', form_put] at hi
    have hj' := Pauli.commute_iff.mp (hP (.inr ⟨j, hj⟩))
    rwa [Sum.elim_inr, hz', form_checkZ] at hj'
  · rintro (i | j)
    · rw [Sum.elim_inl, GenPauli.weight_eq_card_support, hF, card_map,
        ← GenPauli.weight_eq_card_support]
      exact (hr i).trans (le_max_left _ _)
    rw [Sum.elim_inr, GenPauli.weight_eq_card_support, hZ, card_singleton]
    exact le_max_right _ _
  intro j
  rw [checkDegree_sum]
  change checkDegree f j + checkDegree z j ≤ _
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    have hz0 : checkDegree z (e i) = 0 := by
      refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun a ha => ?_)
      have hm := (mem_filter.mp ha).2
      rw [hZ, mem_singleton] at hm
      exact a.property ⟨i, hm⟩
    rw [hz0, add_zero]
    refine le_trans ?_ ((hc i).trans (le_max_left _ _))
    simp only [checkDegree, hF, mem_map', le_refl]
  have hf0 : checkDegree f j = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun a ha => ?_)
    have hm := (mem_filter.mp ha).2
    rw [hF, Finset.mem_map] at hm
    obtain ⟨i, _, hi⟩ := hm
    exact hj ⟨i, hi⟩
  rw [hf0, zero_add]
  refine le_trans ?_ (le_max_right _ _)
  refine card_le_one.mpr fun a ha b hb => Subtype.ext ?_
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  rw [hZ, mem_singleton] at ha' hb'
  exact ha'.symm.trans hb'

/-- Extend a code to an arbitrary larger array, with single-qubit checks
on the spare sites. This preserves the logical dimension, the distance
lower bound and the exact number of logical classes on each erasure. -/
theorem exists_placement {w l d : ℕ} (hs : S.HasBoundedChecks w l) (hd : S.DistGE d) :
    ∃ T : StabCode ν, T.HasBoundedChecks (max w 1) (max l 1) ∧ T.DistGE d ∧
      T.numLogical = S.numLogical ∧
      ∀ E : Finset ν, T.logicalCount E = S.logicalCount (E.preimage e e.injective.injOn) := by
  obtain ⟨T, h⟩ := exists_hat_eq (isotropic e S)
  refine ⟨T, boundedChecks e h hs, ?_, ?_, logicalCount_eq e h⟩
  · rw [distGE_iff_symp, h, dual_space]
    exact fun v hv hw => ⟨distGE_iff_symp.mp hd _ hv.1 ((weight_cut_le e v).trans_lt hw), hv.2⟩
  have h₁ := T.logicalCount_add_logicalCount_compl ∅
  have h₂ := S.logicalCount_add_logicalCount_compl ∅
  have he : (∅ : Finset ν).preimage e e.injective.injOn = ∅ := by ext; simp
  have hu : (∅ : Finset ν)ᶜ.preimage e e.injective.injOn = (∅ : Finset ι)ᶜ := by ext; simp
  rw [logicalCount_eq e h, logicalCount_eq e h, he, hu, h₂] at h₁
  omega

end StabCode.Padding
