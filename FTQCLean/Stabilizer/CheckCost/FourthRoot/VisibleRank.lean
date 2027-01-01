/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Common
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Imbalance

/-!
# A visible basis can miss at most one row at a concentrated peak

A basis for the restrictions outside the low sites must still
distinguish any two labels there that differ on the full list.
If two rows at the peak were absent, a common neighbor would
give indistinguishable labels on that basis.
-/

open Module

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}

omit [DecidableEq κ] [DecidableEq ι] [Fintype ι] in
private theorem recover [Finite ι] {τ : Type*} [Fintype τ] (a : τ → Symp ι F2)
    (b : κ → Symp ι F2) (hs : Submodule.span F2 (Set.range a) = Submodule.span F2 (Set.range b))
    (x y : ι × Fin 3) (hh : labels a x = labels a y) : labels b x = labels b y := by
  classical
  let := Fintype.ofFinite ι
  have h : letter x - letter y ∈ dual (Submodule.span F2 (Set.range b)) := by
    rw [← hs, mem_dual_iff, map_sub, readout_letter, readout_letter, labels_injective hh, sub_self]
  rw [mem_dual_iff, map_sub, readout_letter, readout_letter, sub_eq_zero] at h
  simp only [labels, h]

omit [Fintype ι] [DecidableEq ι] in
private theorem visible_labels {τ : Type*} [Finite τ] {V : Finset ι} (e : τ → κ)
    (hs : Submodule.span F2 (Set.range fun a => comap (fun i : ↥V => i.val) (g (e a))) =
      Submodule.span F2 (Set.range fun j => comap (fun i : ↥V => i.val) (g j)))
    {j k u : κ} (hj : ∀ a, e a ≠ j) (hk : ∀ a, e a ≠ k)
    (hj' : ∃ i ∈ V, ∃ t, labels g (i, t) = {j, u})
    (hk' : ∃ i ∈ V, ∃ t, labels g (i, t) = {k, u}) : j = k := by
  classical
  let := Fintype.ofFinite τ
  obtain ⟨i, hi, t, ht⟩ := hj'
  obtain ⟨r, hr, s, hs'⟩ := hk'
  let b := fun j => comap (fun i : ↥V => i.val) (g j)
  let x : ↥V × Fin 3 := (⟨i, hi⟩, t)
  let y : ↥V × Fin 3 := (⟨r, hr⟩, s)
  have hx : labels b x = {j, u} := by
    have he : labels b x = labels g (i, t) := by unfold x; fin_cases t <;> rfl
    exact he.trans ht
  have hy : labels b y = {k, u} := by
    have he : labels b y = labels g (r, s) := by unfold y; fin_cases s <;> rfl
    exact he.trans hs'
  have he (p : ↥V × Fin 3) (a : τ) : a ∈ labels (b ∘ e) p ↔ e a ∈ labels b p := by
    obtain ⟨i, v⟩ := p
    simp only [labels, mem_filter, mem_univ, true_and]
    fin_cases v <;> rfl
  have hv : labels (b ∘ e) x = labels (b ∘ e) y := by
    ext a
    simp [he, hx, hy, hj, hk]
  have hw := recover (b ∘ e) b hs x y hv
  rw [hx, hy] at hw
  have hl : j ∈ ({k, u} : Finset κ) := hw ▸ mem_insert_self _ _
  have hr' : k ∈ ({j, u} : Finset κ) := hw.symm ▸ mem_insert_self _ _
  simp only [mem_insert, mem_singleton] at hl hr'
  grind

/-- All but one of the active checks at the peak are visible
in the rank after deleting doubles and stars. -/
theorem SitePartition.visible_rank (h : SitePartition g p D T S E)
    (hh : #S + (∑ i ∈ E, siteLoad g i) + 6 < narrow g p) :
    let V := (lowSites g)ᶜ
    siteLoad g p ≤ finrank F2 (Submodule.span F2 (Set.range fun j =>
      comap (fun i : ↥V => i.val) (g j))) + 1 := by
  intro V
  let b := fun j => comap (fun i : ↥V => i.val) (g j)
  obtain ⟨τ, e, he, hs, hl⟩ := exists_linearIndependent' F2 b
  let := Fintype.ofInjective e he
  let W := univ.image e
  have ht : #(active g p \ W) ≤ 1 := by
    refine card_le_one.mpr fun j hj k hk => ?_
    obtain ⟨hj, hj'⟩ := mem_sdiff.mp hj
    obtain ⟨hk, hk'⟩ := mem_sdiff.mp hk
    obtain ⟨u, hu, hv⟩ := h.common_pairs hj hk hh
    exact visible_labels e hs (fun a ha => hj' (mem_image.mpr ⟨a, mem_univ _, ha⟩))
      (fun a ha => hk' (mem_image.mpr ⟨a, mem_univ _, ha⟩)) hu hv
  change #(active g p) ≤ finrank F2 (Submodule.span F2 (Set.range b)) + 1
  rw [← hs, finrank_span_eq_card hl]
  have hw : #W = Fintype.card τ := (card_image_of_injective univ he).trans (card_univ)
  have := card_le_card_sdiff_add_card (s := active g p) (t := W)
  omega

theorem ImbalanceData.neighbors {t d L z B J l m r x y H u : ℕ}
    (w : ImbalanceData t d L z B J l m r x y H u) : y + H + 6 < z := by
  obtain ⟨hd, ht, hp, hc, hl, hm, hr, hj, hb, hu, hx, hy, hh⟩ := w
  omega

end Symp.Checks.Corners
