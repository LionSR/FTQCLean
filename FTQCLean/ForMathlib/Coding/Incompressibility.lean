/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.Basic

/-!
# The incompressibility method

Fix any decoder `D : List Bool → Option (List Bool)` (a description method; e.g. a universal
Turing machine). A string `x` is `c`-compressible if it has a description `p` with
`D p = some x` and `|p| < |x| - c`. Counting descriptions shows that compressible strings are
rare:

* `Incompressibility.card_compressible_lt`: fewer than `2 ^ (n - c)` strings of length `n` are
  `c`-compressible;
* `Incompressibility.card_incompressible`: more than `2 ^ n - 2 ^ (n - c)` strings of length `n`
  are not;
* `Incompressibility.exists_incompressible`: for every `n` some string of length `n` has no
  description shorter than itself;
* `Incompressibility.exists_not_shortened`: no injective compressor shortens every string.
-/

namespace Incompressibility

open Finset

/-- The binary words of length `k`. -/
def words (k : ℕ) : Finset (List Bool) := univ.image fun v : Fin k → Bool => List.ofFn v

theorem mem_words {k : ℕ} {l : List Bool} : l ∈ words k ↔ l.length = k := by
  constructor
  · rintro hl
    obtain ⟨v, -, rfl⟩ := mem_image.mp hl
    simp
  · rintro rfl
    exact mem_image.mpr ⟨fun i => l[i], mem_univ _, List.ofFn_getElem⟩

theorem card_words (k : ℕ) : (words k).card = 2 ^ k := by
  rw [words, card_image_of_injective _ List.ofFn_injective, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- The binary words of length less than `m`. -/
def short (m : ℕ) : Finset (List Bool) := (range m).biUnion words

theorem mem_short {m : ℕ} {l : List Bool} : l ∈ short m ↔ l.length < m := by
  simp [short, mem_words]

theorem sum_pow_two (m : ℕ) : ∑ k ∈ range m, 2 ^ k + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, pow_succ]; omega

theorem card_short_lt (m : ℕ) : (short m).card < 2 ^ m := by
  calc (short m).card ≤ ∑ k ∈ range m, (words k).card := card_biUnion_le
    _ = ∑ k ∈ range m, 2 ^ k := by simp [card_words]
    _ < 2 ^ m := by have := sum_pow_two m; omega

variable (D : List Bool → Option (List Bool))

/-- The strings with a description of length less than `m`. -/
theorem card_describable_le (m : ℕ) (S : Finset (List Bool))
    (hS : ∀ x ∈ S, ∃ p, p.length < m ∧ D p = some x) : S.card < 2 ^ m := by
  calc S.card = (S.map ⟨some, Option.some_injective _⟩).card := (card_map _).symm
    _ ≤ ((short m).image D).card := by
      apply card_le_card
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      obtain ⟨p, hp, hpx⟩ := hS x hx
      exact mem_image.mpr ⟨p, mem_short.mpr hp, hpx⟩
    _ ≤ (short m).card := card_image_le
    _ < 2 ^ m := card_short_lt m

/-- `x` is `c`-compressible for `D` if it has a description of length less than `|x| - c`. -/
def Compressible (c : ℕ) (x : List Bool) : Prop := ∃ p, p.length < x.length - c ∧ D p = some x

/-- The `c`-compressible strings of length `n`. -/
noncomputable def compressible (n c : ℕ) : Finset (List Bool) := by
  classical exact (words n).filter (Compressible D c)

theorem card_compressible_lt (n c : ℕ) : (compressible D n c).card < 2 ^ (n - c) := by
  classical
  apply card_describable_le D
  intro x hx
  simp only [compressible, mem_filter, mem_words] at hx
  obtain ⟨hlen, p, hp, hpx⟩ := hx
  exact ⟨p, hlen ▸ hp, hpx⟩

open Classical in
/-- Most strings are incompressible: more than `2 ^ n - 2 ^ (n - c)` strings of length `n`
have no description shorter than `n - c`. -/
theorem card_incompressible (n c : ℕ) :
    2 ^ n - 2 ^ (n - c) < ((words n).filter fun x => ¬ Compressible D c x).card := by
  have h := card_filter_add_card_filter_not (s := words n) (Compressible D c)
  have h2 := card_compressible_lt D n c
  have h3 : 2 ^ (n - c) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [compressible] at h2
  rw [card_words] at h
  convert (show 2 ^ n - 2 ^ (n - c) < 2 ^ n - (filter (Compressible D c) (words n)).card by
    omega) using 1
  omega

/-- For every length there is a string with no description shorter than itself. -/
theorem exists_incompressible (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ ∀ p, D p = some x → n ≤ p.length := by
  classical
  have h := card_incompressible D n 0
  simp only [Nat.sub_zero, Nat.sub_self] at h
  obtain ⟨x, hx⟩ := card_pos.mp (by omega)
  simp only [mem_filter, mem_words, Compressible, not_exists, not_and, Nat.sub_zero] at hx
  refine ⟨x, hx.1, fun p hp => ?_⟩
  by_contra hlt
  exact hx.2 p (by omega) hp

/-- No lossless (injective) compressor shortens every string: for each `n` some string of
length `n` is mapped to a string of length at least `n`. -/
theorem exists_not_shortened (C : List Bool → List Bool) (hC : C.Injective) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ n ≤ (C x).length := by
  classical
  obtain ⟨x, hx, h⟩ := exists_incompressible (Function.partialInv C) n
  exact ⟨x, hx, h _ (Function.partialInv_left hC x)⟩

/-- An injective compressor shortens fewer than `2 ^ (n - c)` strings of length `n` by more
than `c` bits. -/
theorem card_shortened_lt (C : List Bool → List Bool) (hC : C.Injective) (n c : ℕ) :
    ((words n).filter fun x => (C x).length < n - c).card < 2 ^ (n - c) := by
  classical
  apply card_describable_le (Function.partialInv C)
  intro x hx
  simp only [mem_filter] at hx
  exact ⟨C x, hx.2, Function.partialInv_left hC x⟩

end Incompressibility
