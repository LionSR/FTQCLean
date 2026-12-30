/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Preparation
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Parallel clocks for the possible crossing signs

A pair of rows needs at most one CZ, which can use any one physical
copy in each group. The uniform construction below uses ceiling
division of the number of rows by the number of copies per row.
When every group has at least `r-1` wires we need only one layer
for all signs together. This layer can occur after data extraction,
just before the final product measurement.
-/

open Finset

namespace PauliReadout

variable {r D c : ℕ} {a : Fin r → ℕ}

/-- Dedicated endpoints for a correction on every unordered pair.
The diagonal entries are unused. The two endpoints agree on the tick. -/
structure PairClock (a : Fin r → ℕ) (D : ℕ) where
  link : ∀ j, Fin r → Fin (a j) × Fin D
  unique : ∀ j, Set.InjOn (link j) {k | k ≠ j}
  sync : ∀ j k, (link j k).2 = (link k j).2

namespace PairClock

/-- Group the `r` colours `j + k mod r` by available physical ports. -/
theorem exists_of_width (hc : ∀ j, c ≤ a j) (hd : r ≤ D * c) :
    Nonempty (PairClock a D) := by
  have he : Nonempty (Fin r ↪ Fin c × Fin D) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact hd
  obtain ⟨f⟩ := he
  refine ⟨⟨fun j k => (Fin.castLE (hc j) (f (j + k)).1, (f (j + k)).2), ?_, ?_⟩⟩
  · intro j k _ l _ hh
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hh
    exact add_left_cancel (f.injective (Prod.ext (Fin.castLE_injective (hc j) h₁) h₂))
  intro j k
  rw [add_comm]

theorem ceil_depth (hc : 0 < c) (ha : ∀ j, c ≤ a j) :
    Nonempty (PairClock a (r ⌈/⌉ c)) := by
  apply exists_of_width ha
  rw [mul_comm]
  exact (ceilDiv_le_iff_le_mul hc).mp le_rfl

/-- The complete pair layer fits if and only if there is one physical
port per other row. The condition is stricter than necessary when
some pairs have zero corrections. -/
theorem one_layer (ha : ∀ j, 0 < a j) :
    Nonempty (PairClock a 1) ↔ ∀ j, r - 1 ≤ a j := by
  constructor
  · rintro ⟨g⟩ j
    have hi : Set.InjOn (g.link j) ↑(univ.erase j) :=
      (g.unique j).mono fun _ hu => (mem_erase.mp hu).1
    have hh := card_le_card_of_injOn _ (fun _ _ => mem_univ _) hi
    rwa [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_one] at hh
  intro hh
  let pos := fun j k : Fin r => if k.val < j.val then k.val else k.val - 1
  have hb (j k : Fin r) : pos j k < a j := by
    have := ha j
    have := hh j
    unfold pos
    split <;> omega
  refine ⟨⟨fun j k => (⟨pos j k, hb j k⟩, 0), ?_, fun _ _ => rfl⟩⟩
  intro j k hk l hl he
  have hke : k ≠ j := hk
  have hle : l ≠ j := hl
  have hp : pos j k = pos j l := congrArg Fin.val (Prod.mk.inj he).1
  unfold pos at hp
  split_ifs at hp <;> omega

/-- A correction on `j,k` uses this physical wire of group `j`. -/
def wire (g : PairClock a D) (j k : Fin r) : Wires a := ⟨j, (g.link j k).1⟩

/-- No pair can reuse a physical wire in the same tick as a distinct
pair, regardless of whether the wire is the first or second endpoint. -/
theorem exclusive (g : PairClock a D) {j k l m : Fin r} (hj : k ≠ j) (hl : m ≠ l)
    (ht : (g.link j k).2 = (g.link l m).2)
    (hw : g.wire j k = g.wire l m) : j = l ∧ k = m := by
  have h : j = l := congrArg Sigma.fst hw
  subst l
  have he : (g.link j k).1 = (g.link j m).1 := by simpa [wire] using hw
  exact ⟨rfl, g.unique j hj hl (Prod.ext he ht)⟩

/-- The number of candidate signs is `r(r-1)/2`. -/
theorem pair_count (r : ℕ) : ∑ j : Fin r, #(univ.filter fun k => j < k) = r.choose 2 := by
  have he (j : Fin r) : #(univ.filter fun k => j < k) = r - 1 - j.val := by
    rw [show univ.filter (fun k => j < k) = Ioi j from by ext; simp, Fin.card_Ioi]
  simp_rw [he]
  clear he
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    simpa [Fin.val_succ, Nat.sub_sub, add_comm] using congrArg (r + ·) ih

end PairClock
end PauliReadout
