/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# The Sprague–Grundy theory of impartial games and Bouton's theorem on Nim

An impartial game is given by a move relation on positions (`moves x` is the finite set of
positions reachable in one move) together with a rank that strictly decreases along moves, so
every play is finite. Under the normal play convention a player who cannot move loses.

* `Impartial.win_iff` (**Sprague–Grundy**): the player to move wins from `x` iff its Grundy
  value `g x = mex {g y | y ∈ moves x}` is nonzero.
* `Impartial.grundy_sum` (**Sprague–Grundy**): the Grundy value of a disjunctive sum of two games
  is the bitwise XOR of the Grundy values.
* `Impartial.grundy_nim`: a Nim heap of size `n` has Grundy value `n`.
* `Impartial.bouton2`, `Impartial.bouton3` (**Bouton 1901**): in Nim the player to move wins iff
  the XOR of the heap sizes is nonzero.

## References

* C. L. Bouton, *Nim, a game with a complete mathematical theory*, Ann. of Math. 3 (1901).
* R. P. Sprague, *Über mathematische Kampfspiele*, Tôhoku Math. J. 41 (1935).
* P. M. Grundy, *Mathematics and games*, Eureka 2 (1939).
-/

open Finset

/-- A finite impartial game. -/
structure Impartial (α : Type*) where
  /-- The positions reachable in one move. -/
  moves : α → Finset α
  /-- A rank decreasing along moves. -/
  rank : α → ℕ
  rank_lt : ∀ {x y}, y ∈ moves x → rank y < rank x

namespace Impartial

/-- The minimum excluded value. -/
def mex (S : Finset ℕ) : ℕ :=
  Nat.find (⟨S.sup id + 1, fun h => by
    have := le_sup (f := id) h
    simp only [id] at this
    omega⟩ : ∃ n, n ∉ S)

theorem mex_not_mem (S : Finset ℕ) : mex S ∉ S :=
  Nat.find_spec (⟨S.sup id + 1, fun h => by
    have := le_sup (f := id) h
    simp only [id] at this
    omega⟩ : ∃ n, n ∉ S)

theorem mem_of_lt_mex {S : Finset ℕ} {n : ℕ} (h : n < mex S) : n ∈ S := by
  by_contra hn
  exact absurd (Nat.find_min' _ hn) (not_le.2 h)

theorem mex_eq_of {S : Finset ℕ} {m : ℕ} (h1 : m ∉ S) (h2 : ∀ n < m, n ∈ S) : mex S = m := by
  apply le_antisymm
  · exact Nat.find_min' _ h1
  · by_contra h
    push Not at h
    exact mex_not_mem S (h2 _ h)

theorem mex_range (n : ℕ) : mex (range n) = n :=
  mex_eq_of (by simp) fun m hm => mem_range.2 hm

variable {α β : Type*} (G : Impartial α)

/-- The Grundy value. -/
def grundy (x : α) : ℕ :=
  mex ((G.moves x).attach.image fun y => grundy y.val)
termination_by G.rank x
decreasing_by exact G.rank_lt y.property

theorem grundy_eq (x : α) :
    G.grundy x = mex ((G.moves x).image G.grundy) := by
  rw [grundy]
  congr 1
  ext n
  simp

/-- The player to move wins. -/
def Win (x : α) : Prop := ∃ y : G.moves x, ¬Win y.val
termination_by G.rank x
decreasing_by exact G.rank_lt y.property

theorem win_def (x : α) : G.Win x ↔ ∃ y ∈ G.moves x, ¬G.Win y := by
  rw [Win]
  exact ⟨fun ⟨y, hy⟩ => ⟨y.val, y.property, hy⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩

/-- **The player to move wins iff the Grundy value is nonzero.** -/
theorem win_iff (x : α) : G.Win x ↔ G.grundy x ≠ 0 := by
  classical
  induction hr : G.rank x using Nat.strong_induction_on generalizing x with
  | _ r ih =>
    rw [win_def, grundy_eq]
    constructor
    · rintro ⟨y, hy, hw⟩ h0
      have hy0 : G.grundy y = 0 := by
        by_contra hne
        exact hw ((ih (G.rank y) (hr ▸ G.rank_lt hy) y rfl).2 hne)
      exact mex_not_mem _ (h0 ▸ mem_image.2 ⟨y, hy, hy0⟩)
    · intro h0
      obtain ⟨y, hy, hy0⟩ := mem_image.1 (mem_of_lt_mex (Nat.pos_of_ne_zero h0))
      refine ⟨y, hy, fun hw => ?_⟩
      exact (ih (G.rank y) (hr ▸ G.rank_lt hy) y rfl).1 hw hy0

/-- The disjunctive sum of two games: move in exactly one component. -/
def sum [DecidableEq α] [DecidableEq β] (G : Impartial α) (H : Impartial β) :
    Impartial (α × β) where
  moves p := (G.moves p.1).image (fun x => (x, p.2)) ∪ (H.moves p.2).image (fun y => (p.1, y))
  rank p := G.rank p.1 + H.rank p.2
  rank_lt {p q} h := by
    rcases mem_union.1 h with h | h
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      have := G.rank_lt hx
      simp only
      omega
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      have := H.rank_lt hy
      simp only
      omega

theorem xor_cancel {a b c : ℕ} (h : a ^^^ c = b ^^^ c) : a = b := by
  have := congrArg (· ^^^ c) h
  simpa [Nat.xor_assoc] using this

/-- **Sprague–Grundy theorem.** -/
theorem grundy_sum [DecidableEq α] [DecidableEq β] (H : Impartial β) (x : α) (y : β) :
    (G.sum H).grundy (x, y) = G.grundy x ^^^ H.grundy y := by
  induction hr : G.rank x + H.rank y using Nat.strong_induction_on generalizing x y with
  | _ r ih =>
    rw [grundy_eq]
    have hmoves : (G.sum H).moves (x, y) =
        (G.moves x).image (fun x' => (x', y)) ∪ (H.moves y).image (fun y' => (x, y')) := rfl
    -- Grundy values of the options, by induction
    have hx : ∀ x' ∈ G.moves x, (G.sum H).grundy (x', y) = G.grundy x' ^^^ H.grundy y :=
      fun x' hx' => ih _ (hr ▸ by have := G.rank_lt hx'; omega) x' y rfl
    have hy : ∀ y' ∈ H.moves y, (G.sum H).grundy (x, y') = G.grundy x ^^^ H.grundy y' :=
      fun y' hy' => ih _ (hr ▸ by have := H.rank_lt hy'; omega) x y' rfl
    apply mex_eq_of
    · rw [hmoves, image_union, image_image, image_image]
      simp only [mem_union, mem_image, Function.comp]
      rintro (⟨x', hx', he⟩ | ⟨y', hy', he⟩)
      · rw [hx x' hx'] at he
        have := xor_cancel he
        rw [G.grundy_eq x] at this
        have hm : G.grundy x' ∈ (G.moves x).image G.grundy := mem_image_of_mem _ hx'
        rw [this] at hm
        exact mex_not_mem _ hm
      · rw [hy y' hy', Nat.xor_comm, Nat.xor_comm (G.grundy x)] at he
        have := xor_cancel he
        rw [H.grundy_eq y] at this
        have hm : H.grundy y' ∈ (H.moves y).image H.grundy := mem_image_of_mem _ hy'
        rw [this] at hm
        exact mex_not_mem _ hm
    · intro n hn
      rw [hmoves, image_union, image_image, image_image]
      simp only [mem_union, mem_image, Function.comp]
      rcases Nat.lt_xor_cases hn with h | h
      · rw [G.grundy_eq x] at h
        obtain ⟨x', hx', he⟩ := mem_image.1 (mem_of_lt_mex h)
        refine Or.inl ⟨x', hx', ?_⟩
        rw [hx x' hx', he, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · rw [H.grundy_eq y] at h
        obtain ⟨y', hy', he⟩ := mem_image.1 (mem_of_lt_mex h)
        refine Or.inr ⟨y', hy', ?_⟩
        rw [hy y' hy', he, Nat.xor_comm n, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- A single Nim heap. -/
def nim : Impartial ℕ where
  moves n := range n
  rank := id
  rank_lt h := mem_range.1 h

theorem grundy_nim (n : ℕ) : nim.grundy n = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [grundy_eq]
    have : (nim.moves n).image nim.grundy = range n := by
      ext m
      simp only [mem_image, nim, mem_range]
      exact ⟨fun ⟨k, hk, hkm⟩ => hkm ▸ (ih k hk).symm ▸ hk, fun hm => ⟨m, hm, ih m hm⟩⟩
    rw [this, mex_range]

/-- **Bouton's theorem**, two heaps. -/
theorem bouton2 (a b : ℕ) : (nim.sum nim).Win (a, b) ↔ a ^^^ b ≠ 0 := by
  rw [win_iff, grundy_sum, grundy_nim, grundy_nim]

/-- **Bouton's theorem**, three heaps. -/
theorem bouton3 (a b c : ℕ) : ((nim.sum nim).sum nim).Win ((a, b), c) ↔ a ^^^ b ^^^ c ≠ 0 := by
  rw [win_iff, grundy_sum, grundy_sum, grundy_nim, grundy_nim, grundy_nim]

end Impartial
