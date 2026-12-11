/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Varshamov–Tenengolts codes correct a single deletion

For a binary word `x = x₁ … xₙ` let `cs x = ∑ i xᵢ` (positions counted from `1`). The
**Varshamov–Tenengolts code** `VT_a(n)` is the set of words of length `n` with
`cs x ≡ a (mod n + 1)`.

* `VTCodes.cs_delete`: deleting a `0` lowers `cs` by the number of `1`s to its right, deleting a
  `1` lowers it by (position) + (number of `1`s to its right); in both cases by at most `n`, and
  the two cases are separated by the weight.
* `VTCodes.unique` (Levenshtein 1966): two words of `VT_a(n)` that have a common subword after
  deleting one symbol each are equal; so `VT_a(n)` corrects one deletion
  (`VTCodes.unique_eraseIdx`).
* `VTCodes.exists_large`: some `VT_a(n)` has at least `2ⁿ / (n + 1)` words.
* `VTCodes.super_of_sub`, `VTCodes.sub_of_super` (Levenshtein): two words have a common
  one-deletion subword iff they have a common one-insertion superword; so `VT_a(n)` also corrects
  one insertion (`VTCodes.unique_insertion`).

## References

* R. R. Varshamov, G. M. Tenengolts, *Codes which correct single asymmetric errors*, Avtomat. i
  Telemeh. 26 (1965).
* V. I. Levenshtein, *Binary codes capable of correcting deletions, insertions, and reversals*,
  Soviet Physics Dokl. 10 (1966).
-/

namespace VTCodes

open Finset

/-- The weight (number of `1`s). -/
def wt : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + wt l

/-- The number of `0`s. -/
def zeros : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 0 else 1) + zeros l

/-- The VT checksum `∑ i xᵢ`. -/
def cs : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + cs l + wt l

theorem wt_append (l₁ l₂ : List Bool) : wt (l₁ ++ l₂) = wt l₁ + wt l₂ := by
  induction l₁ with
  | nil => simp [wt]
  | cons b l ih => simp only [List.cons_append, wt, ih]; omega

theorem zeros_append (l₁ l₂ : List Bool) : zeros (l₁ ++ l₂) = zeros l₁ + zeros l₂ := by
  induction l₁ with
  | nil => simp [zeros]
  | cons b l ih => simp only [List.cons_append, zeros, ih]; omega

theorem wt_add_zeros (l : List Bool) : wt l + zeros l = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp only [wt, zeros, List.length_cons] <;> simp <;> omega

theorem wt_le (l : List Bool) : wt l ≤ l.length := by
  have := wt_add_zeros l; omega

theorem cs_append (l₁ l₂ : List Bool) : cs (l₁ ++ l₂) = cs l₁ + cs l₂ + l₁.length * wt l₂ := by
  induction l₁ with
  | nil => simp [cs]
  | cons b l ih =>
    simp only [List.cons_append, cs, ih, wt_append, List.length_cons]
    ring

/-- **The checksum drop under a deletion.** -/
theorem cs_delete (l₁ l₂ : List Bool) (b : Bool) :
    cs (l₁ ++ b :: l₂) = cs (l₁ ++ l₂) + if b then l₁.length + 1 + wt l₂ else wt l₂ := by
  rw [cs_append, cs_append, cs]
  simp only [wt]
  cases b <;> simp <;> ring

theorem cons_false_eq (m : List Bool) (h : wt m = 0) : false :: m = m ++ [false] := by
  induction m with
  | nil => rfl
  | cons b m ih =>
    cases b
    · simp only [wt, Bool.false_eq_true, ↓reduceIte, zero_add] at h
      rw [List.cons_append, ih h]
    · simp [wt] at h

theorem cons_true_eq (m : List Bool) (h : zeros m = 0) : true :: m = m ++ [true] := by
  induction m with
  | nil => rfl
  | cons b m ih =>
    cases b
    · simp [zeros] at h
    · simp only [zeros, ↓reduceIte, zero_add] at h
      rw [List.cons_append, ih h]

/-- Moving an inserted `0` across `0`s. -/
theorem insert_false {l₁ l₂ l₁' l₂' : List Bool} (h : l₁ ++ l₂ = l₁' ++ l₂')
    (hw : wt l₂ = wt l₂') : l₁ ++ false :: l₂ = l₁' ++ false :: l₂' := by
  rcases List.append_eq_append_iff.1 h with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · rw [wt_append] at hw
    have hm : wt m = 0 := by omega
    rw [List.append_assoc, ← List.cons_append, cons_false_eq m hm]; simp
  · rw [wt_append] at hw
    have hm : wt m = 0 := by omega
    rw [List.append_assoc, ← List.cons_append, cons_false_eq m hm]; simp

/-- Moving an inserted `1` across `1`s. -/
theorem insert_true {l₁ l₂ l₁' l₂' : List Bool} (h : l₁ ++ l₂ = l₁' ++ l₂')
    (hz : zeros l₁ = zeros l₁') : l₁ ++ true :: l₂ = l₁' ++ true :: l₂' := by
  rcases List.append_eq_append_iff.1 h with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · rw [zeros_append] at hz
    have hm : zeros m = 0 := by omega
    rw [List.append_assoc, ← List.cons_append, cons_true_eq m hm]; simp
  · rw [zeros_append] at hz
    have hm : zeros m = 0 := by omega
    rw [List.append_assoc, ← List.cons_append, cons_true_eq m hm]; simp

/-- **Levenshtein's theorem.** Two words of `VT_a(n)` with a common subword obtained by deleting
one symbol from each are equal. -/
theorem unique {n : ℕ} {l₁ l₂ l₁' l₂' : List Bool} {b b' : Bool}
    (hn : (l₁ ++ b :: l₂).length = n)
    (hcs : cs (l₁ ++ b :: l₂) % (n + 1) = cs (l₁' ++ b' :: l₂') % (n + 1))
    (hy : l₁ ++ l₂ = l₁' ++ l₂') : l₁ ++ b :: l₂ = l₁' ++ b' :: l₂' := by
  have hlen : l₁.length + l₂.length = l₁'.length + l₂'.length := by
    rw [← List.length_append, ← List.length_append, hy]
  simp only [List.length_append, List.length_cons] at hn
  rw [cs_delete, cs_delete, hy] at hcs
  set D := if b then l₁.length + 1 + wt l₂ else wt l₂
  set D' := if b' then l₁'.length + 1 + wt l₂' else wt l₂'
  have hD : D ≤ n := by
    have := wt_le l₂; simp only [D]; split_ifs <;> omega
  have hD' : D' ≤ n := by
    have := wt_le l₂'; simp only [D']; split_ifs <;> omega
  have hDD : D = D' := by
    have h1 : D % (n + 1) = D' % (n + 1) := Nat.ModEq.add_left_cancel' _ hcs
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  have hwy : wt l₁ + wt l₂ = wt l₁' + wt l₂' := by rw [← wt_append, ← wt_append, hy]
  have h1 := wt_add_zeros l₁
  have h1' := wt_add_zeros l₁'
  have h2 := wt_le l₁
  have h2' := wt_le l₁'
  cases b <;> cases b' <;> simp only [D, D', Bool.false_eq_true, ↓reduceIte] at hDD
  · exact insert_false hy hDD
  · omega
  · omega
  · exact insert_true hy (by omega)

/-- **Single-deletion correction**, with deletions as `List.eraseIdx`. -/
theorem unique_eraseIdx {n : ℕ} {x x' : List Bool} (hx : x.length = n) (hx' : x'.length = n)
    (hcs : cs x % (n + 1) = cs x' % (n + 1)) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : x.eraseIdx i = x'.eraseIdx j) : x = x' := by
  have ex : x = x.take i ++ x[i] :: x.drop (i + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have ex' : x' = x'.take j ++ x'[j] :: x'.drop (j + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ] at h
  have hcs2 : cs (x.take i ++ x[i] :: x.drop (i + 1)) % (n + 1) =
      cs (x'.take j ++ x'[j] :: x'.drop (j + 1)) % (n + 1) := by
    rw [← ex, ← ex']; exact hcs
  calc x = _ := ex
    _ = _ := unique (by rw [← ex, hx]) hcs2 h
    _ = x' := ex'.symm

/-- **Size.** Some VT code of length `n` has at least `2ⁿ / (n + 1)` words. -/
theorem exists_large (n : ℕ) :
    ∃ a < n + 1, 2 ^ n ≤ (n + 1) *
      (univ.filter fun f : Fin n → Bool => cs (List.ofFn f) % (n + 1) = a).card := by
  by_contra h
  push Not at h
  have hsum := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n → Bool)))
    (t := range (n + 1)) (f := fun f => cs (List.ofFn f) % (n + 1))
    (fun f _ => by simp only [coe_range, Set.mem_Iio]; exact Nat.mod_lt _ (by omega))
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
  have : (n + 1) * 2 ^ n < (n + 1) * 2 ^ n := by
    calc (n + 1) * 2 ^ n
        = ∑ a ∈ range (n + 1), (n + 1) *
            (univ.filter fun f : Fin n → Bool => cs (List.ofFn f) % (n + 1) = a).card := by
          rw [← mul_sum, ← hsum]
      _ < ∑ a ∈ range (n + 1), 2 ^ n :=
          sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun a ha => h a (mem_range.1 ha)
      _ = (n + 1) * 2 ^ n := by simp
  exact lt_irrefl _ this

section InsDel

variable {α : Type*}

/-- `y` is obtained from `x` by deleting one symbol. -/
def Del (x y : List α) : Prop := ∃ l₁ b l₂, x = l₁ ++ b :: l₂ ∧ y = l₁ ++ l₂

/-- A common subword gives a common superword. -/
theorem super_of_sub {x x' y : List α} (h : Del x y) (h' : Del x' y) :
    ∃ z, Del z x ∧ Del z x' := by
  obtain ⟨l₁, b, l₂, rfl, rfl⟩ := h
  obtain ⟨l₁', b', l₂', rfl, hy⟩ := h'
  rcases List.append_eq_append_iff.1 hy with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · exact ⟨l₁ ++ b :: m ++ b' :: l₂', ⟨l₁ ++ b :: m, b', l₂', by simp, by simp⟩,
      ⟨l₁, b, m ++ b' :: l₂', by simp, by simp⟩⟩
  · exact ⟨l₁' ++ b' :: m ++ b :: l₂, ⟨l₁', b', m ++ b :: l₂, by simp, by simp⟩,
      ⟨l₁' ++ b' :: m, b, l₂, by simp, by simp⟩⟩

/-- A common superword gives a common subword (or the words are equal). -/
theorem sub_of_super {x x' z : List α} (h : Del z x) (h' : Del z x') :
    x = x' ∨ ∃ y, Del x y ∧ Del x' y := by
  obtain ⟨p₁, c, p₂, rfl, rfl⟩ := h
  obtain ⟨q₁, d, q₂, hz, rfl⟩ := h'
  rcases List.append_eq_append_iff.1 hz with ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
  · cases m with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hm
      left; simp [hm.2]
    | cons e m =>
      simp only [List.cons_append, List.cons.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      right
      exact ⟨p₁ ++ m ++ q₂, ⟨p₁ ++ m, d, q₂, by simp, by simp⟩,
        ⟨p₁, c, m ++ q₂, by simp, by simp⟩⟩
  · cases m with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hm
      left; simp [hm.2]
    | cons e m =>
      simp only [List.cons_append, List.cons.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      right
      exact ⟨q₁ ++ m ++ p₂, ⟨q₁, d, m ++ p₂, by simp, by simp⟩,
        ⟨q₁ ++ m, c, p₂, by simp, by simp⟩⟩

end InsDel

/-- **VT codes correct a single insertion.** -/
theorem unique_insertion {n : ℕ} {x x' z : List Bool} (hx : x.length = n)
    (hcs : cs x % (n + 1) = cs x' % (n + 1)) (h : Del z x) (h' : Del z x') : x = x' := by
  rcases sub_of_super h h' with e | ⟨y, ⟨l₁, b, l₂, rfl, rfl⟩, ⟨l₁', b', l₂', rfl, hy⟩⟩
  · exact e
  · exact unique hx hcs hy

end VTCodes
