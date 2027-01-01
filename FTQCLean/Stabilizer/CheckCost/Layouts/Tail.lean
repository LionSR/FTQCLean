/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.Packing

/-!
# Short remainders with a four-interaction ceiling

Five sites can use the perfect code. Six sites have a simple
incidence layout on the six edges of a tetrahedron. Combining the
two leaves all site loads at most four and row loads at most six.
-/

open Finset FTQCLean.Cert.SyndromeColumns

namespace Symp.Checks

variable {n r d v w s q l t z : ℕ}

theorem Tile.of_load {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {g : κ → Symp ι F2} (hs : Separate g) (ho : ∀ j k, form (g j) (g k) = 0)
    (hc : ∀ p, s ≤ #(labels g p)) (hi : ∀ i, siteLoad g i ≤ d) :
    Tile g s d (d * Fintype.card ι) := by
  refine ⟨hs, ho, hc, hi, ?_⟩
  rw [← sum_siteLoad, mul_comm]
  simpa only [card_univ, smul_eq_mul] using
    sum_le_card_nsmul univ (siteLoad g) d (fun i _ => hi i)

/-- Add rows of zero weight. -/
theorem Layout.pad (h : Layout n q d w v) (hr : q ≤ r) : Layout n r d w v := by
  obtain ⟨g, hs, ho, hi, hj, hg⟩ := h
  let e := Fin.castLEEmb hr
  refine ⟨_, hs.place_rows e, place_orthogonal ho e, fun i => by rw [siteLoad_place]; exact hi i,
    fun j => ?_, (sum_weight_place g e).le.trans hg⟩
  by_cases hx : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := hx
    rw [place_apply]
    exact hj _
  rw [place_zero _ _ _ hx, weight_zero]
  exact Nat.zero_le _

/-- Concatenating independent layouts adds total work but
preserves both peak constraints. -/
theorem Layout.concat (h₁ : Layout n r d w v) (h₂ : Layout l q d w z) :
    Layout (n + l) (r + q) d w (v + z) := by
  obtain ⟨g, hs, ho, hi, hj, hg⟩ := h₁
  obtain ⟨f, ht, hp, hu, hk, hf⟩ := h₂
  let e : Fin r ↪ Fin (r + q) := Fin.castAddEmb q
  let a : Fin q ↪ Fin (r + q) := Fin.natAddEmb r
  have hne (i : Fin r) (j : Fin q) : e i ≠ a j := by
    intro hh
    have : i.val = r + j.val := congrArg Fin.val hh
    omega
  have ha (p y) : labels (place g e) p ≠ labels (place f a) y := by
    rw [labels_place, labels_place]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hs.1 p)
    intro he
    have hh : e i ∈ (labels g p).map e :=
      mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
    obtain ⟨j, _, hj⟩ := mem_map.mp (he ▸ hh : e i ∈ (labels f y).map a)
    exact hne i j hj.symm
  have hn : Fintype.card (Fin n ⊕ Fin l) = n + l := by simp
  apply Layout.of_rows hn ((hs.place_rows e).join (ht.place_rows a) ha)
  · intro j k
    rw [form_sumElim, place_orthogonal ho, place_orthogonal hp, add_zero]
  · rintro (i | i)
    · rw [siteLoad_left, siteLoad_place]
      exact hi _
    rw [siteLoad_right, siteLoad_place]
    exact hu _
  · intro j
    rw [weight_sumElim]
    by_cases hh : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hh
      rw [place_apply, place_zero _ a _ (by rintro ⟨i, he⟩; exact hne k i he.symm),
        weight_zero, add_zero]
      exact hj _
    rw [place_zero _ _ _ hh, weight_zero, zero_add]
    by_cases h : ∃ k, a k = j
    · obtain ⟨k, rfl⟩ := h
      rw [place_apply]
      exact hk _
    rw [place_zero _ _ _ h, weight_zero]
    exact Nat.zero_le _
  simp only [weight_sumElim, sum_add_distrib, sum_weight_place]
  exact Nat.add_le_add hg hf

/-- Six edges. Each edge has two X checks indexed by its ends
and two Z checks indexed by the opposite ends. -/
def tetrahedron : Fin 8 → Symp (Fin 6) F2 :=
  matrix 8 [(3, 192), (5, 160), (9, 96), (6, 144), (10, 80), (12, 48)]

theorem tetrahedron_ok : Tile tetrahedron 2 4 (4 * 6) := by
  have h := check_sound (r := 8)
    (L := [(3, 192), (5, 160), (9, 96), (6, 144), (10, 80), (12, 48)]) (by decide +kernel)
  exact Tile.of_load (g := tetrahedron) h.1 h.2 (by decide +kernel) (by decide +kernel)

namespace Layout

theorem five : Layout 5 4 4 6 (4 * 5) := by
  obtain ⟨g, hs, ho⟩ := (Presented.of_table (r := 4)
    (L := [(3, 13), (2, 5), (6, 9), (1, 10), (4, 8)]) (by decide +kernel) : Presented 5 4)
  have hh (i : Fin 5) : siteLoad g i ≤ 4 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  refine ⟨g, hs, ho, hh, fun j => (weight_le_card _).trans (by simp), ?_⟩
  rw [← sum_siteLoad]
  simpa using sum_le_card_nsmul univ (siteLoad g) 4 (fun i _ => hh i)

theorem six : Layout 6 8 4 6 (4 * 6) :=
  ⟨_, tetrahedron_ok.separate, tetrahedron_ok.orthogonal, tetrahedron_ok.load,
    fun _ => (weight_le_card _).trans_eq (Fintype.card_fin _), tetrahedron_ok.total⟩

/-- All lengths at least twenty at peak degree four. The row
count may be wasteful here since the application only needs
bounded remainders. -/
theorem tail (hn : 20 ≤ n) (hr : 2 * n ≤ r) : Layout n r 4 6 (4 * n) := by
  suffices ∀ a b : ℕ, Layout (a * 5 + b * 6) (a * 4 + b * 8) 4 6 (4 * (a * 5 + b * 6)) by
    have ht : n % 5 ≤ n / 5 := by omega
    have he : (n / 5 - n % 5) * 5 + n % 5 * 6 = n := by omega
    have h := this (n / 5 - n % 5) (n % 5)
    rw [he] at h
    exact h.pad (by omega)
  intro a b
  induction b with
  | zero =>
    simp only [zero_mul, add_zero]
    induction a with
    | zero => simpa using empty 0 4 6
    | succ a ih =>
      rw [Nat.succ_mul a, Nat.succ_mul a, Nat.mul_add]
      exact ih.concat five
  | succ b ih =>
    rw [Nat.succ_mul b, Nat.succ_mul b, ← add_assoc, ← add_assoc, Nat.mul_add]
    exact ih.concat six

end Layout
end Symp.Checks
