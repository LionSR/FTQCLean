/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.SparseLayout

/-!
# Greedy packing with a reserve of available rows

Instead of first satisfying all column constraints and trying to
balance loads afterwards, restrict each placement to rows that
have room for an entire new block. This gives balanced rows even
when the redundancy grows as a power of the length.
-/

open Finset

namespace Symp.Checks

variable {n r d v w s q l t m z : ℕ} {ι κ : Type*}
  [Fintype ι] [Fintype κ] [DecidableEq ι] {g : κ → Symp ι F2}

private theorem available {u : Fin r → ℕ} (hq : q ≤ r) (hv : ∑ j, u j ≤ (r - q) * w) :
    q ≤ #(univ.filter fun j => u j ≤ w) := by
  let B := univ.filter fun j => ¬u j ≤ w
  have h₁ : #(univ.filter fun j => u j ≤ w) + #B = r := by
    rw [show B = _ from rfl, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  by_contra! h
  have h₂ : r - q < #B := by omega
  have hh := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0 < #B))
    (f := fun _ => w) (g := u) fun j hj => lt_of_not_ge (mem_filter.mp hj).2
  rw [sum_const, smul_eq_mul] at hh
  exact (Nat.mul_le_mul_right w h₂.le).not_gt
    ((hh.trans_le (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))).trans_le hv)

theorem siteLoad_left (g : Fin r → Symp ι F2) (h : Fin r → Symp (Fin n) F2) (i : ι) :
    siteLoad (fun j => sumElim (g j) (h j)) (.inl i) = siteLoad g i := by
  simp only [siteLoad, mem_support]
  rfl

theorem siteLoad_right (g : Fin r → Symp ι F2) (h : Fin r → Symp (Fin n) F2) (i : Fin n) :
    siteLoad (fun j => sumElim (g j) (h j)) (.inr i) = siteLoad h i := by
  simp only [siteLoad, mem_support]
  rfl

/-- One step. All old row weights are at most `w+l`. As long
as `q` of them remain below or at `w`, the new block can be
added within the same ceiling. -/
theorem Tile.add (hg : Tile g s d z) (hl : Fintype.card ι = l)
    (hr : 2 * Fintype.card κ ≤ q) (hq : q ≤ r)
    (h : Layout n r d (w + l) v) (hv : v ≤ (r - q) * w)
    (hc : 9 * l * n < q.choose s) : Layout (n + l) r d (w + l) (v + z) := by
  obtain ⟨f, hs, ho, hi, hj, hw⟩ := h
  let U := univ.filter fun j => weight (f j) ≤ w
  have hu : q ≤ #U := available hq (hw.trans hv)
  have hh : Fintype.card (ι × Fin 3) * Fintype.card (Fin n × Fin 3) < q.choose s := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hl]
    linarith
  obtain ⟨e, he, ha⟩ := Equiv.Perm.avoid_into (labels g) (labels f) U hu (by omega) hg.layer
    (fun _ => (card_le_univ _).trans (by omega)) hh
  have hs' := (hg.separate.place_rows e).join hs
    (fun p j => by rw [labels_place]; exact ha p j)
  have hn : Fintype.card (ι ⊕ Fin n) = n + l := by
    rw [Fintype.card_sum, Fintype.card_fin, hl, add_comm]
  apply Layout.of_rows hn hs'
  · intro j k
    rw [form_sumElim, place_orthogonal hg.orthogonal, ho, add_zero]
  · rintro (i | i)
    · rw [siteLoad_left, siteLoad_place]
      exact hg.load _
    rw [siteLoad_right]
    exact hi _
  · intro j
    rw [weight_sumElim]
    by_cases ht : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := ht
      have := (mem_filter.mp (he k)).2
      have hi := (weight_le_card (place g e (e k))).trans_eq hl
      omega
    rw [place_zero g e j ht, weight_zero, zero_add]
    exact hj j
  simp only [weight_sumElim, sum_add_distrib, sum_weight_place]
  rw [add_comm]
  exact Nat.add_le_add hw hg.total

/-- **Balanced packing from a single tile.** The same argument
handles different label sizes and different row weights in the
tile. A pre-existing layout handles arbitrary remainders. -/
theorem Tile.fill (hg : Tile g s d z) (hl : Fintype.card ι = l)
    (hr : 2 * Fintype.card κ ≤ q) (hq : q ≤ r)
    (h : Layout t r d (w + l) v) (hn : t + m * l = n) (hl₀ : 0 < l)
    (hv : v + m * z ≤ (r - q) * w) (hc : 9 * l * n ≤ q.choose s) :
    Layout n r d (w + l) (v + m * z) := by
  subst n
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Nat.succ_mul, ← add_assoc] at hv
    rw [Nat.succ_mul m l, ← add_assoc] at hc
    have hv' : v + m * z ≤ (r - q) * w := by omega
    have hc' : 9 * l * (t + m * l) < q.choose s :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) hc
    rw [Nat.succ_mul m l, Nat.succ_mul m z, ← add_assoc, ← add_assoc]
    exact hg.add hl hr hq (ih hv' hc'.le) hv' hc'

end Symp.Checks
