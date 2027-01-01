/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.DoubleSites
import FTQCLean.Stabilizer.CheckCost.Corners.Moment

/-!
# Retaining only checks visible away from the light sites

Choose a basis of the restrictions of the checks to the sites
touched at least three times. Keep the corresponding original
rows, so the commutation test still holds everywhere. Separation
survives on the intersection with a free information register.
-/

open Finset Module Symp Symp.Checks Symp.Checks.Corners

namespace Symp.Checks

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι]

theorem siteLoad_rows (g : κ → Symp ι F2) (e : τ ↪ κ) (i : ι) :
    siteLoad (g ∘ e) i ≤ siteLoad g i := by
  classical
  unfold siteLoad
  exact card_le_card_of_injOn e (fun j hj =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩) e.injective.injOn

end Symp.Checks

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {S : StabCode ι} {M : κ → Pauli ι}

private theorem free_outside (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    {D : Finset ι} (hs : singles M ⊆ D) :
    ∃ I : Finset ι, I ⊆ Dᶜ ∧ S.FreeSites I ∧ S.numLogical + #(singles M) ≤ #I + #D := by
  obtain ⟨J, hj, hf⟩ := S.exists_freeSites
  have hn : Disjoint J (singles M) := by
    apply disjoint_left.mpr
    intro i hi hh
    obtain ⟨t, ht⟩ := hm.fixed_of_once hd (mem_filter.mp hh).2
    have hz := hf _ ht (by simpa only [support_letter, singleton_subset_iff] using hi)
    have h := weight_letter (i, t)
    rw [hz, weight_zero] at h
    contradiction
  refine ⟨J \ D, fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2,
    fun v hv h => hf v hv (h.trans sdiff_subset), ?_⟩
  have hu : J ∪ singles M ⊆ J ∪ D := union_subset_union (Subset.refl _) hs
  have he := card_le_card hu
  rw [card_union_of_disjoint hn, ← card_sdiff_add_card] at he
  omega

omit [Fintype κ] in
/-- Project onto an independent list on the complement of `D`. -/
private theorem projected [Finite κ] (hm : S.IsGeneratedBy M) (D : Finset ι) :
    ∃ (q : ℕ) (e : Fin q ↪ κ),
      q = finrank F2 (S.hat.map (comap (fun i : ↥(Dᶜ) => i.val))) ∧
      ∀ I : Finset ι, I ⊆ Dᶜ →
        Submodule.span F2 (Set.range fun j => comap (fun i : ↥I => i.val) (M (e j)).toSymp) =
        Submodule.span F2 (Set.range fun j => comap (fun i : ↥I => i.val) (M j).toSymp) := by
  classical
  let := Fintype.ofFinite κ
  let g (j : κ) := comap (fun i : ↥(Dᶜ) => i.val) (M j).toSymp
  obtain ⟨τ, a, ha, he, hl⟩ := exists_linearIndependent' F2 g
  let := Fintype.ofInjective a ha
  let f := (Fintype.equivFin τ).symm
  refine ⟨Fintype.card τ, ⟨a ∘ f, ha.comp f.injective⟩, ?_, fun I hi => ?_⟩
  · rw [hm.hat_eq, Submodule.map_span, ← Set.range_comp, ← finrank_span_eq_card hl, he]
    rfl
  let b : ↥I → ↥(Dᶜ) := fun i => ⟨i.val, hi i.property⟩
  have hh : Submodule.span F2 (Set.range ((g ∘ a) ∘ f)) =
      Submodule.span F2 (Set.range g) := by rw [f.surjective.range_comp, he]
  have h := congrArg (Submodule.map (comap b)) hh
  rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp] at h
  have he' (v : Symp ι F2) : comap b (comap (fun i : ↥(Dᶜ) => i.val) v) =
      comap (fun i : ↥I => i.val) v := by ext (j | j) <;> rfl
  simp only [Function.comp_def, g, he'] at h
  exact h

/-- **The visible check list.** On the retained rows the number
of clean sites still differs from the payload by at most the
number of removed nonfixed sites and the visible rank. -/
theorem IsGeneratedBy.visible_register (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (D : Finset ι) (hs : singles M ⊆ D) :
    ∃ (q : ℕ) (e : Fin q ↪ κ) (U : Finset ι),
      q + #(singles M) ≤ S.rank ∧
      q = finrank F2 (S.hat.map (comap (fun i : ↥(Dᶜ) => i.val))) ∧
      Clean (fun j => (M (e j)).toSymp) U ∧ S.numLogical + #(singles M) ≤ #U + #D + q := by
  obtain ⟨I, hi, hI, hh⟩ := free_outside hm hd hs
  obtain ⟨q, e, hq, he⟩ := projected hm D
  let f : ↥I ↪ ι := Function.Embedding.subtype _
  let g (j : Fin q) := (M (e j)).toSymp
  have hsep : Separate (fun j => comap f (g j)) := by
    rw [separate_iff]
    change ∀ v ∈ dual (Submodule.span F2
      (Set.range fun j => comap (fun i : ↥I => i.val) (M (e j)).toSymp)), weight v < 3 → v = 0
    rw [he I hi]
    refine hm.free_restriction hd f fun v hv hu => hI v hv ?_
    intro i hit
    obtain ⟨j, rfl⟩ := hu hit
    exact j.property
  obtain ⟨U, hu, hc⟩ := clean_of_restriction (g := g) f hsep
  rw [Fintype.card_coe, Fintype.card_fin] at hc
  refine ⟨q, e, U, ?_, hq, hu, by omega⟩
  let a : ↥(Dᶜ) ↪ ι := Function.Embedding.subtype _
  have h₁ (i : ι) (h : i ∈ singles M) (j : ↥(Dᶜ)) : a j ≠ i :=
    fun hx => mem_compl.mp j.property (show a j ∈ D from hx.symm ▸ hs h)
  have h₂ (i : ι) (h : i ∈ singles M) := hm.fixed_of_once hd (mem_filter.mp h).2
  have hx := (Nat.add_le_add_left (fixed_kernel a h₁ h₂) _).trans_eq
    (LinearMap.finrank_range_add_finrank_ker _)
  rw [LinearMap.range_domRestrict] at hx
  rw [hq]
  exact hx

/-- **The visible check list.** On the retained rows the number
of clean sites still differs from the payload by at most the
number of doubly touched sites and the visible rank. -/
theorem IsGeneratedBy.visible_corners (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (D : Finset ι) (hs : singles M ⊆ D) (hl : ∀ i ∈ D, siteLoad (fun j => (M j).toSymp) i ≤ 2)
    (hf : ∀ i ∈ D, ∀ t, letter (i, t) ∈ S.hat → i ∈ singles M) :
    ∃ (q : ℕ) (e : Fin q ↪ κ) (U : Finset ι),
      q + #(singles M) ≤ S.rank ∧ q + 2 * #D ≤ S.rank + Fintype.card κ ∧
      Clean (fun j => (M (e j)).toSymp) U ∧ S.numLogical + #(singles M) ≤ #U + #D + q := by
  obtain ⟨q, e, U, hr, hq, hu, hk⟩ := hm.visible_register hd D hs
  exact ⟨q, e, U, hr, hq.symm ▸ hm.double_rank hd D hl hf, hu, hk⟩

end StabCode
