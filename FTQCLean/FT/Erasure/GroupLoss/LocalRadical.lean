/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.Commutation

/-!
# The radical of a local stabilizer projection

The local part of the commutator map forgets exactly the radical of the
projected checks. Every radical dimension costs two dimensions of the local
commutator image. Over disjoint loss groups the radicals add directly.
-/

open Finset Module Submodule

namespace GroupLoss

variable {ι β κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
  (b : ι → β) (S : StabCode ι)

/-- Projected checks that commute with the entire stabilizer. -/
def radical (j : β) : Submodule F2 (Symp ι F2) :=
  S.hat.map (project b {j}) ⊓ Symp.dual S.hat

theorem radical_supported (j : β) : radical b S j ≤ Symp.supported (Fintype.preimage b {j} : Set ι)
    := by
  rintro _ ⟨⟨v, _, rfl⟩, _⟩
  exact Symp.restrict_mem_supported _ _

/-- Sum of the local radicals in the selected groups. -/
def radicals (E : Finset β) : Submodule F2 (Symp ι F2) := E.sup (radical b S)

theorem radicals_le_dual (E : Finset β) : radicals b S E ≤ Symp.dual S.hat :=
  Finset.sup_le_iff.2 fun _ _ => inf_le_right

theorem radicals_supported (E : Finset β) :
    radicals b S E ≤ Symp.supported (Fintype.preimage b E : Set ι) :=
  Finset.sup_le_iff.2 fun j hj => (radical_supported b S j).trans
    (Symp.supported_mono (sites_mono b (singleton_subset_iff.2 hj)))

/-- Every element of a local radical is supported on its group's own sites.
The dimensions therefore add over any selection of groups. -/
theorem finrank_radicals (E : Finset β) :
    finrank F2 (radicals b S E) = ∑ j ∈ E, finrank F2 (radical b S j) := by
  induction E using Finset.induction_on with
  | empty => rw [radicals, Finset.sup_empty, finrank_bot, sum_empty]
  | @insert j E hj ih =>
    have h0 : radical b S j ⊓ radicals b S E = ⊥ := by
      refine eq_bot_iff.2 fun v hv => (Submodule.mem_bot F2).2 ?_
      exact (project_eq_self b (radical_supported b S j hv.1)).symm.trans
        (project_zero_of_support b (radicals_supported b S E hv.2) hj)
    have he := Submodule.finrank_sup_add_finrank_inf_eq (radical b S j) (radicals b S E)
    rw [h0, finrank_bot, add_zero, ih] at he
    rw [sum_insert hj]
    rw [radicals, Finset.sup_insert]
    exact he

private theorem projection_le (j : β) :
    finrank F2 (S.hat.map (project b {j})) + finrank F2 (radical b S j) ≤
      2 * (Fintype.preimage b {j}).card := by
  let R := radical b S j
  let A := Fintype.preimage b {j}
  have hR : R ≤ Symp.supported (A : Set ι) := radical_supported b S j
  have h0 : R ⊓ Symp.supported (↑Aᶜ : Set ι) = ⊥ := by
    refine eq_bot_iff.2 fun v hv => (Submodule.mem_bot F2).2 ?_
    have hn := hv.2
    rw [coe_compl] at hn
    exact (Symp.restrict_eq_self_iff.2 (hR hv.1)).symm.trans
      (Symp.restrict_eq_zero_of_mem_supported_compl hn)
  have h : S.hat.map (project b {j}) ≤ Symp.dual R ⊓ Symp.supported (A : Set ι) := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨Symp.mem_dual'.2 fun u hu => ?_, Symp.restrict_mem_supported _ _⟩
    change Symp.form (Symp.restrict _ v) u = 0
    rw [Symp.form_restrict_left, Symp.restrict_eq_self_iff.2 (hR hu)]
    exact Symp.mem_dual.1 hu.2 v hv
  have hd := Symp.finrank_dual_inf_supported R A
  rw [h0, finrank_bot] at hd
  change _ + finrank F2 R ≤ 2 * A.card
  linarith only [hd, Submodule.finrank_mono h, card_add_card_compl A]

variable (g : κ → Symp ι F2)

/-- Restriction of the local commutation code to one flag. -/
def localBits (j : β) : (β × κ → F2) →ₗ[F2] (κ → F2) :=
  LinearMap.funLeft F2 F2 (fun k => (j, k))

theorem localBits_comp (j : β) :
    (localBits j).comp (commBits b g) = (CheckWeight.syndrome g).comp (project b {j}) := rfl

theorem mem_radical_iff (he : span F2 (Set.range g) = S.hat)
    {v : Symp ι F2} (hv : v ∈ S.hat) (j : β) :
    project b {j} v ∈ radical b S j ↔ ∀ k, commBits b g v (j, k) = 0 := by
  have hu : project b {j} v ∈ S.hat.map (project b {j}) := ⟨_, hv, rfl⟩
  rw [radical, Submodule.mem_inf, and_iff_right hu, ← he,
    ← CheckWeight.syndrome_eq_zero, funext_iff]
  rfl

/-- **Local dimension tradeoff.** Each dimension in the radical reduces
the available rank of the commutation bits by at least two. -/
theorem localBits_rank (he : span F2 (Set.range g) = S.hat) (j : β) :
    finrank F2 ((commCode b g S).map (localBits j)) + 2 * finrank F2 (radical b S j) ≤
      2 * (Fintype.preimage b {j}).card := by
  have hker : LinearMap.ker (CheckWeight.syndrome g) = Symp.dual S.hat := by
    ext v
    rw [LinearMap.mem_ker, CheckWeight.syndrome_eq_zero, he]
  have h := Submodule.finrank_map_add_finrank_inf_ker (CheckWeight.syndrome g)
    (S.hat.map (project b {j}))
  rw [hker] at h
  rw [commCode, ← Submodule.map_comp, localBits_comp, Submodule.map_comp]
  unfold radical
  have hh := projection_le b S j
  unfold radical at hh
  omega

theorem radicals_le_ker (hg : ∀ k, g k ∈ S.hat) (E : Finset β) :
    radicals b S E ≤ LinearMap.ker (commBits b g) := by
  refine Finset.sup_le_iff.2 fun j _ v hv => LinearMap.mem_ker.2 ?_
  funext ⟨i, k⟩
  rw [commBits_apply]
  by_cases hij : i = j
  · subst i
    rw [project_eq_self b (radical_supported b S _ hv)]
    exact Symp.mem_dual.1 hv.2 _ (hg k)
  rw [project_zero_of_support b (radical_supported b S j hv) (by simpa), map_zero]
  rfl

theorem project_mem_radicals (he : span F2 (Set.range g) = S.hat)
    {v : Symp ι F2} (hv : v ∈ S.hat) {E : Finset β}
    (h : ∀ j ∈ E, ∀ k, commBits b g v (j, k) = 0) :
    project b E v ∈ radicals b S E := by
  rw [← sum_project]
  exact sum_mem fun j hj =>
    (Finset.le_sup (f := radical b S) hj) ((mem_radical_iff b S g he hv j).2 (h j hj))

end GroupLoss
