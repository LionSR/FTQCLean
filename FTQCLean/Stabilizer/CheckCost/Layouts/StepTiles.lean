/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.Tail

/-!
# Small layouts at every syndrome threshold

At threshold `s` a site needs at least `⌈3s/2⌉` interactions.
Every level from three onwards can realize this integer price
exactly on a small block. Odd levels use one fewer row than the
next even level. The two-bit level uses a tetrahedron.
-/

open Finset

namespace Symp.Checks

variable {s b l : ℕ}

/-- The integer incidence charge on a site with three columns
of weight at least `s`. -/
def unitCost (s : ℕ) := (3 * s + 1) / 2

/-- Minimum peak load predicted away from critical polynomial
boundaries. At level two, commutation costs one extra interaction
at the busiest site. -/
def peakCost (s : ℕ) := max 4 (unitCost s)

theorem peakCost_eq (hs : 3 ≤ s) : peakCost s = unitCost s := by
  unfold peakCost unitCost
  omega

private theorem tail_weight (x : Fin (b + 1) → F2) :
    hammingNorm x = (if x 0 ≠ 0 then 1 else 0) + hammingNorm (x ∘ Fin.succ) := by
  simp only [hammingNorm, card_filter, Fin.sum_univ_succ, Function.comp_apply]

/-- Deleting a coordinate from a binary constant-weight layer
is injective. The total weight determines the missing bit. -/
theorem tail_inj {x y : Fin (b + 1) → F2} (hh : hammingNorm x = hammingNorm y)
    (he : x ∘ Fin.succ = y ∘ Fin.succ) : x = y := by
  rw [tail_weight x, tail_weight y, he, Nat.add_right_cancel_iff] at hh
  funext i
  refine Fin.cases ?_ (fun j => congrFun he j) i
  rcases F2.eq_zero_or_eq_one (x 0) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (y 0) with hy | hy <;> simp_all

/-- Puncture the first row. Separation of the shortened columns
is where the constant-weight hypothesis is used. -/
theorem Packet.drop {g : Fin (b + 1) → Symp (Fin l) F2} (h : Packet g (s + 1))
    (hs : 0 < s) : Tile (g ∘ Fin.succ) s b (b * l) := by
  have hi (p : Fin l × Fin 3) : s ≤ hammingNorm (columns (g ∘ Fin.succ) p) := by
    rw [columns_comp]
    have ht := h.uniform p
    rw [tail_weight] at ht
    split at ht <;> omega
  have hu : Separate (g ∘ Fin.succ) := by
    constructor
    · intro p he
      have hh := hi p
      rw [he, hammingNorm_zero] at hh
      omega
    intro p q he
    rw [columns_comp, columns_comp] at he
    exact h.separate.2 (tail_inj ((h.uniform p).trans (h.uniform q).symm) he)
  simpa only [Fintype.card_fin] using Tile.of_load hu (fun i j => h.orthogonal _ _) hi
    (d := b) (fun _ => (card_le_univ _).trans_eq (Fintype.card_fin _))

private theorem basic {u : ℕ} (hu : 2 ≤ u) :
    ∃ l, 5 ≤ l ∧ l ≤ 6 ∧ ∃ g : Fin (3 * u) → Symp (Fin l) F2, Packet g (2 * u) := by
  rcases hu.eq_or_lt with rfl | hu
  · exact ⟨_, le_rfl, by decide, Packet.pentad, Packet.pentad_ok⟩
  exact ⟨_, by decide, le_rfl, Packet.general hu⟩

/-- A tile on five or six sites for every integer step. -/
theorem step_tile (hs : 2 ≤ s) :
    ∃ l b, 5 ≤ l ∧ l ≤ 6 ∧ b ≤ 3 * s + 2 ∧
      ∃ g : Fin b → Symp (Fin l) F2, Tile g s (peakCost s) (peakCost s * l) := by
  rcases hs.eq_or_lt with rfl | hs
  · exact ⟨6, 8, by decide, le_rfl, by decide, tetrahedron, tetrahedron_ok⟩
  rw [peakCost_eq hs]
  let u := (s + 1) / 2
  obtain ⟨l, hl, hl', H⟩ := basic (show 2 ≤ u by unfold u; omega)
  refine ⟨l, unitCost s, hl, hl', by unfold unitCost; omega, ?_⟩
  rcases (show 2 * u = s ∨ 2 * u = s + 1 by unfold u; omega) with he | he
  · have hw : 3 * u = unitCost s := by unfold unitCost; omega
    rw [hw, he] at H
    obtain ⟨g, hg⟩ := H
    refine ⟨g, ?_⟩
    simpa only [Fintype.card_fin] using Tile.of_load hg.separate hg.orthogonal
      (s := s) (d := unitCost s) (fun p => (hg.uniform p).ge)
      (fun _ => (card_le_univ _).trans_eq (Fintype.card_fin _))
  have hw : 3 * u = unitCost s + 1 := by unfold unitCost; omega
  rw [hw, he] at H
  obtain ⟨g, hg⟩ := H
  exact ⟨_, hg.drop (by omega)⟩

/-- **All sufficiently large lengths with a balanced row budget.**
The reserve of `q` rows can be any size meeting the layer bound.
The construction needs no finite field of a specified size. -/
theorem step_layout {n r q w : ℕ} (hs : 2 ≤ s) (hn : 20 ≤ n)
    (hr : 50 ≤ r) (hq : 6 * s + 4 ≤ q) (hq' : q ≤ r) (hw : 0 < w)
    (hv : peakCost s * n ≤ (r - q) * w) (hc : 54 * n ≤ q.choose s) :
    Layout n r (peakCost s) (w + 6) (peakCost s * n) := by
  obtain ⟨l, b, hl, hl', hb, g, hg⟩ := step_tile hs
  let m := (n - 20) / l
  let t := (n - 20) % l + 20
  have ht : 20 ≤ t := by unfold t; omega
  have ht' : t ≤ 25 := by
    unfold t
    have := Nat.mod_lt (n - 20) (show 0 < l by omega)
    omega
  have he : t + m * l = n := by
    unfold t m
    rw [mul_comm _ l, add_right_comm, add_comm _ (l * _), Nat.div_add_mod, Nat.sub_add_cancel hn]
  have hv' : peakCost s * t + m * (peakCost s * l) = peakCost s * n := by
    rw [← he]
    ring
  have hd : 4 ≤ peakCost s := le_max_left _ _
  have ht₀ : Layout t r (peakCost s) (w + l) (peakCost s * t) :=
    (Layout.tail ht (by omega)).mono hd (by omega) (Nat.mul_le_mul_right _ hd)
  have h := hg.fill (Fintype.card_fin _) (q := q) (by rw [Fintype.card_fin]; omega) hq'
    ht₀ he (by omega) (hv'.le.trans hv)
    ((Nat.mul_le_mul_right n (show 9 * l ≤ 54 by omega)).trans hc)
  exact h.mono le_rfl (by omega) hv'.le

end Symp.Checks
