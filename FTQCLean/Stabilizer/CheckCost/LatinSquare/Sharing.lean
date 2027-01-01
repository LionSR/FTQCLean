/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.LatinSquare.Corner

/-!
# Sharing checks between augmented Latin squares

There are `3z` slopes, each with `3z` or `3z+1` translates. The three row
classes of a square with slope `s` and translate `i` are placed
at `i, i+s, i+2s` modulo the least odd integer at least `3z`. Any two
addresses recover the square, since doubling is injective modulo an
odd number. Each row participates in one square of each slope. Use
any subset of these squares to tune the payload. This reduces the
number of independent checks while retaining pure distance three.
-/

open Finset Function

namespace Symp.Checks.Latin.Sharing

abbrev Slope (z : ℕ) := Fin 3 × Fin z
/-- The least odd integer at least `3z`. -/
def period (z : ℕ) := 2 * (3 * z / 2) + 1

instance (z : ℕ) : NeZero (period z) := ⟨by unfold period; omega⟩

theorem period_le (z : ℕ) : period z ≤ 3 * z + 1 := by unfold period; omega
theorem le_period (z : ℕ) : 3 * z ≤ period z := by unfold period; omega

abbrev Band (z : ℕ) := Fin (period z)
abbrev Square (z : ℕ) := Slope z × Band z
abbrev Sites (l : ℕ) (X : Type*) := Fin l × (Site 1 X ⊕ Unit)
abbrev Rows (z : ℕ) (X : Type*) := Row 1 X × Band z

variable {z : ℕ}

def offset (s : Slope z) : Band z :=
  ⟨(finProdFinEquiv s).val, (finProdFinEquiv s).isLt.trans_le (le_period z)⟩

theorem offset_injective : Injective (offset (z := z)) :=
  fun _ _ h => finProdFinEquiv.injective (Fin.ext (congrArg (fun i : Band z => i.val) h))

theorem double_injective : Injective (fun s : Slope z => offset s + offset s) := by
  have hh (s : Slope z) : (offset s + offset s).val = 2 * (offset s).val ∨
      (offset s + offset s).val + period z = 2 * (offset s).val := by
    have ht := (offset s).isLt
    rw [Fin.val_add]
    by_cases h : (offset s).val + (offset s).val < period z
    · rw [Nat.mod_eq_of_lt h]
      omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  intro a b h
  have he := congrArg Fin.val h
  apply offset_injective
  apply Fin.ext
  have ha := hh a
  have hb := hh b
  change (offset a + offset a).val = (offset b + offset b).val at he
  rw [← he] at hb
  have h : period z % 2 = 1 := by unfold period; omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

def shift (s : Slope z) : Fin 3 → Band z := ![0, offset s, offset s + offset s]

def key (u : Square z) (c : Fin 3) := u.2 + shift u.1 c

theorem key_pair {u v : Square z} {c d : Fin 3} (h : c ≠ d)
    (hc : key u c = key v c) (hd : key u d = key v d) : u = v := by
  have hs : u.1 = v.1 := by
    have h₀ (u : Square z) : key u ⟨0, by decide⟩ = u.2 :=
      add_zero _
    have h₁ (u : Square z) : key u ⟨1, by decide⟩ = u.2 + offset u.1 := rfl
    have h₂ (u : Square z) : key u ⟨2, by decide⟩ = u.2 + offset u.1 + offset u.1 :=
      (add_assoc _ _ _).symm
    fin_cases c <;> fin_cases d <;> try contradiction
    all_goals simp only [h₀, h₁, h₂] at hc hd
    · rw [hc] at hd
      exact offset_injective (add_left_cancel hd)
    · rw [hc, add_assoc, add_assoc] at hd
      exact double_injective (add_left_cancel hd)
    · rw [hd] at hc
      exact offset_injective (add_left_cancel hc)
    · rw [hc] at hd
      exact offset_injective (add_left_cancel hd)
    · rw [hd, add_assoc, add_assoc] at hc
      exact double_injective (add_left_cancel hc)
    rw [hd] at hc
    exact offset_injective (add_left_cancel hc)
  unfold key at hc
  rw [hs] at hc
  exact Prod.ext hs (add_right_cancel hc)

variable {X : Type*}

/-- Global row address of a row in a particular square. -/
def index (u : Square z) : Row 1 X ↪ Rows z X :=
  ⟨fun j => (j, key u j.1.2), fun _ _ h => (Prod.mk.inj h).1⟩

theorem index_iff (j : Rows z X) (u : Square z) :
    (∃ k, index u k = j) ↔ key u j.1.1.2 = j.2 := by
  constructor
  · rintro ⟨k, rfl⟩
    rfl
  exact fun h => ⟨j.1, Prod.ext rfl h⟩

variable [AddCommGroup X] [DecidableEq X]

variable {l : ℕ} (p : Fin l ↪ Square z)

/-- Read the local square on the assigned global rows and use
identities on the others. -/
noncomputable def checks (j : Rows z X) : Symp (Sites l X) F2 :=
  mk (fun i => place square (index (p i.1)) j (.inl i.2))
    (fun i => place square (index (p i.1)) j (.inr i.2))

theorem block_eq (u : Fin l) (j : Rows z X) :
    block u (checks p j) = place square (index (p u)) j := by ext (i | i) <;> rfl

theorem columns_eq (u : Fin l) (i : Site 1 X ⊕ Unit) (t : Fin 3) :
    columns (checks p) ((u, i), t) = columns (place square (index (p u))) (i, t) := by
  fin_cases t <;> rfl

theorem visible (i : Site 1 X ⊕ Unit) {c t : Fin 3} (hc : color c t = 1) :
    ∃ j : Row 1 X, j.1.2 = c ∧ columns square (i, t) j = 1 := by
  rcases i with w | ⟨⟩
  · let j : Row 1 X := ((0, c), label (0, c) w)
    have he : columns square (.inl w, t) j = columns Latin.checks (w, t) j := by
      fin_cases t <;> rfl
    exact ⟨j, rfl, he.trans ((entry w t j).trans (by simp [j, hc]))⟩
  let j : Row 1 X := ((0, c), 0)
  have he : columns square (.inr (), t) j = columns corner ((), t) j := by
    fin_cases t <;> rfl
  exact ⟨j, rfl, he.trans ((corner_entry _ _).trans hc)⟩

theorem separate [Finite X] [Nontrivial X] : Separate (checks (X := X) p) := by
  have hs := square_separate (X := X)
  constructor
  · rintro ⟨⟨u, i⟩, t⟩
    rw [columns_eq]
    exact (hs.place_rows _).1 _
  rintro ⟨⟨u, i⟩, t⟩ ⟨⟨v, j⟩, a⟩ he
  rw [columns_eq, columns_eq] at he
  have hx (c : Fin 3) (hc : color c t = 1) : key (p u) c = key (p v) c := by
    obtain ⟨l, hl, hv⟩ := visible i hc
    have ht := congrFun he (index (p u) l)
    rw [columns_place, hv] at ht
    by_contra hh
    have hm : ¬∃ m, index (p v) m = index (p u) l := by
      rw [index_iff]
      change key (p v) l.1.2 ≠ key (p u) l.1.2
      rw [hl]
      exact Ne.symm hh
    exact one_ne_zero (ht.trans (columns_zero _ _ _ (place_zero _ _ _ hm)))
  have ht : ∀ s, ∃ c d : Fin 3, c ≠ d ∧ color c s = 1 ∧ color d s = 1 := by
    decide +kernel
  obtain ⟨c, d, hcd, hc, hd⟩ := ht t
  have h : u = v := p.injective (key_pair hcd (hx _ hc) (hx _ hd))
  subst v
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hs.place_rows _).2 he)
  rfl

variable [Fintype X]

theorem commute (j k : Rows z X) : form (checks p j) (checks p k) = 0 := by
  rw [form_eq_sum_block]
  exact sum_eq_zero fun u _ => by
    rw [block_eq, block_eq, place_orthogonal square_commute]

theorem work :
    ∑ j : Rows z X, weight (checks p j) =
      l * (3 * Fintype.card X * (Fintype.card X + 1)) := by
  simp_rw [weight_eq_sum_block, block_eq]
  rw [sum_comm]
  simp only [sum_weight_place, square_weight, sum_const, card_univ, smul_eq_mul,
    row_card, mul_one, Fintype.card_fin]

end Symp.Checks.Latin.Sharing
