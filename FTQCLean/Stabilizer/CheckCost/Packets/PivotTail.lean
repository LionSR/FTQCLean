/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.PivotArray

/-!
# Counting the busiest sites in the eight-site expansion

At a site which can skip only one check, the missing row must
be a common row or be at the pivot. If the first tag is nonzero
the whole word is then determined by its support. If it is zero,
the word has full support, with its first letter prescribed.
-/

open Finset Function QuaternaryTail

namespace Symp.Checks.Pivot

variable {s : ℕ} {x : Word s} {i : Fin 8}

def busy (s : ℕ) (i : Fin 8) :=
  (univ : Finset (Word s)).filter fun x =>
    Fintype.card (Index s) - 1 ≤ siteLoad checks (x, i)

theorem unique_skip (hx : x ∈ busy s i) {j k : Index s}
    (hj : entry j (x, i) = 0) (hk : entry k (x, i) = 0) : j = k := by
  let R := univ.filter fun j : Index s => (x, i) ∈ support (checks j)
  have hh : #Rᶜ ≤ 1 := by
    rw [card_compl]
    have hh : Fintype.card (Index s) - 1 ≤ #R := (mem_filter.mp hx).2
    omega
  apply card_le_one.mp hh
  · simp [R, checks, hj]
  simp [R, checks, hk]

theorem full (ht : tag i 0 = 0) (hx : x ∈ busy s i) (j : Fin s) : x.val j ≠ 0 := by
  intro he
  have hh : entry (.inr (j, false)) (x, i) = 0 := by
    change tag i 0 + symbol (x.val j) false = 0
    rw [he, ht, zero_add]
    decide +kernel
  exact Sum.inl_ne_inr (unique_skip hx ((anchor _ _ 0).trans ht) hh)

theorem first {x : Word (s + 1)} (ht : tag i 0 = 0) (hx : x ∈ busy (s + 1) i) :
    x.val 0 = (0, 1) := by
  obtain ⟨j, hj, hp⟩ := pivot x
  have : j = 0 := by
    by_contra hh
    exact full ht hx 0 (hp _ (Fin.pos_of_ne_zero hh))
  rwa [← this]

theorem busy_zero (s : ℕ) (ht : tag i 0 = 0) : #(busy (s + 1) i) ≤ 3 ^ s := by
  let L := univ.erase (0 : Letter)
  let f : ↥(busy (s + 1) i) → Fin s → ↥L :=
    fun x j => ⟨x.val.val j.succ, mem_erase.mpr ⟨full ht x.property _, mem_univ _⟩⟩
  have hf : Injective f := by
    intro x y he
    refine Subtype.ext (Subtype.ext (funext ?_))
    intro j
    cases j using Fin.cases with
    | zero => exact (first ht x.property).trans (first ht y.property).symm
    | succ l => exact congrArg Subtype.val (congrFun he l)
  have hh := Fintype.card_le_of_injective _ hf
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
    show #L = 3 from by decide +kernel] at hh
  exact hh

theorem after (hx : x ∈ busy s i) {p : Fin s} (hp : x.val p = (0, 1)) (j : Fin s)
    (hj : p ≠ j) (b : Bool) : tag i 0 + symbol (x.val j) b ≠ 0 := by
  intro he
  have he' : entry (.inr (j, b)) (x, i) = 0 := he
  rcases miss i with ⟨k, hk⟩ | ⟨a, ha⟩
  · exact Sum.inl_ne_inr (unique_skip hx ((anchor _ _ k).trans hk) he')
  rw [← hp] at ha
  have hh := unique_skip hx (j := .inr (p, a)) ha he'
  exact hj (Prod.mk.inj (Sum.inr.inj hh)).1

theorem fixed : ∀ t : Letter, t ≠ 0 → ∀ u v : Letter, u ≠ 0 → v ≠ 0 →
    (∀ b, t + symbol u b ≠ 0) → (∀ b, t + symbol v b ≠ 0) → u = v := by
  decide +kernel

def mask (x : Word s) : Fin s → Bool := fun j => decide (x.val j ≠ 0)

theorem mask_ne (x : Word s) : mask x ≠ fun _ => false := by
  obtain ⟨p, hp, _⟩ := pivot x
  intro he
  have hh := congrFun he p
  simp [mask, hp] at hh

theorem mask_inj (ht : tag i 0 ≠ 0) : Set.InjOn (mask (s := s)) (busy s i) := by
  intro x hx y hy he
  have hh (j : Fin s) : x.val j = 0 ↔ y.val j = 0 := by
    simpa [mask] using congrFun he j
  obtain ⟨p, hp, hp'⟩ := pivot x
  obtain ⟨q, hq, hq'⟩ := pivot y
  have hpq : p = q := by
    rcases lt_trichotomy p q with h | h | h
    · exact False.elim (by simpa [hp] using (hh p).mpr (hq' p h))
    · exact h
    exact False.elim (by simpa [hq] using (hh q).mp (hp' q h))
  subst q
  refine Subtype.ext (funext fun j => ?_)
  by_cases hj : p = j
  · rw [← hj, hp, hq]
  by_cases hz : x.val j = 0
  · exact hz.trans ((hh j).mp hz).symm
  exact fixed _ ht _ _ hz (mt (hh j).mpr hz) (after hx hp j hj) (after hy hq j hj)

theorem busy_ne (s : ℕ) (ht : tag i 0 ≠ 0) : #(busy s i) ≤ 2 ^ s - 1 := by
  have hh : (busy s i).image mask ⊆ univ.erase (fun _ => false) := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    exact mem_erase.mpr ⟨mask_ne _, mem_univ _⟩
  have he := card_le_card hh
  rw [card_image_of_injOn (mask_inj ht), card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at he
  exact he

/-- At tag zero the three common rows are all missing. -/
theorem none_busy (s : ℕ) : #(busy s 0) = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have := unique_skip hx (j := .inl 0) (k := .inl 1) (anchor _ _ 0) (anchor _ _ 1)
  exact (by decide : (0 : Fin 3) ≠ 1) (Sum.inl.inj this)

/-- An exponentially small fraction of sites have the maximum
load. There are six nonzero first tags and one remaining group. -/
theorem tail (s : ℕ) :
    #{y : Site (s + 1) | Fintype.card (Index (s + 1)) - 1 ≤ siteLoad checks y} ≤
      3 ^ s + 6 * (2 ^ (s + 1) - 1) := by
  have he : #{y : Site (s + 1) | Fintype.card (Index (s + 1)) - 1 ≤ siteLoad checks y} =
      ∑ i, #(busy (s + 1) i) := by
    rw [card_filter, Fintype.sum_prod_type, sum_comm]
    simp only [busy, card_filter]
  rw [he, Fin.sum_univ_eight, none_busy]
  have h₁ := busy_ne (s + 1) (i := 1) (by decide +kernel)
  have h₂ := busy_ne (s + 1) (i := 2) (by decide +kernel)
  have h₃ := busy_ne (s + 1) (i := 3) (by decide +kernel)
  have h₄ := busy_zero s (i := 4) (by decide +kernel)
  have h₅ := busy_ne (s + 1) (i := 5) (by decide +kernel)
  have h₆ := busy_ne (s + 1) (i := 6) (by decide +kernel)
  have h₇ := busy_ne (s + 1) (i := 7) (by decide +kernel)
  omega

end Symp.Checks.Pivot
