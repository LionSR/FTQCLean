/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.InformationTheory.Coding.PrefixFree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# The converse of Kraft's inequality

**Theorem** (`KraftConverse.exists_prefixFree`; Kraft 1949). If lengths `l i` satisfy
`∑ D^(-l i) ≤ 1`, there is a prefix-free code over a `D`-letter alphabet with codeword lengths
`l i`. Together with Mathlib's Kraft inequality
(`IsPrefixFree.finsetSum_one_div_card_pow_length_le_one`) this characterises the lengths of
prefix-free codes.

**Proof** (the canonical code). Order the symbols by length, ties broken arbitrarily, and let
`a i = ∑_{j ≺ i} D^(l i - l j)`, so that `a i / D^(l i)` is the Kraft sum of the earlier symbols.
Kraft's condition gives `a i < D^(l i)` (`KraftConverse.a_lt`); the codeword of `i` is the
`l i`-digit expansion of `a i` in base `D` (`KraftConverse.enc`). For `j ≺ i` one has
`D^(l i - l j) (a j + 1) ≤ a i` (`KraftConverse.pow_mul_le_a`): the first `l j` digits of `a i`
form a number larger than `a j`, so the codeword of `j` is not a prefix of that of `i`.

## References

* L. G. Kraft, *A device for quantizing, grouping, and coding amplitude-modulated pulses*,
  M.S. thesis, MIT (1949).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, §5.2.
-/

open Finset

namespace KraftConverse

variable {D : ℕ} [NeZero D]

/-- The `l`-digit base-`D` expansion of `a`, most significant digit first. -/
def enc : ℕ → ℕ → List (Fin D)
  | 0, _ => []
  | l + 1, a => enc l (a / D) ++ [⟨a % D, Nat.mod_lt _ (NeZero.pos D)⟩]

theorem length_enc (l a : ℕ) : (enc (D := D) l a).length = l := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih => simp [enc, ih]

theorem enc_add (l k a : ℕ) : enc (D := D) (l + k) a = enc l (a / D ^ k) ++ enc k a := by
  induction k generalizing a with
  | zero => simp [enc]
  | succ k ih =>
    rw [← add_assoc, enc, ih, enc, List.append_assoc, Nat.div_div_eq_div_mul, ← pow_succ']

theorem enc_inj {l a b : ℕ} (ha : a < D ^ l) (hb : b < D ^ l) (h : enc (D := D) l a = enc l b) :
    a = b := by
  induction l generalizing a b with
  | zero => simp at ha hb; omega
  | succ l ih =>
    simp only [enc] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [length_enc])
    simp only [List.cons.injEq, Fin.mk.injEq, and_true] at h2
    have hD := NeZero.pos D
    have := ih (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at ha))
      (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hb)) h1
    rw [← Nat.div_add_mod a D, ← Nat.div_add_mod b D, this, h2]

/-- A prefix of an expansion is the expansion of the leading part. -/
theorem div_eq_of_prefix {l₁ l₂ a₁ a₂ : ℕ} (ha₁ : a₁ < D ^ l₁) (ha₂ : a₂ < D ^ l₂)
    (h : enc (D := D) l₁ a₁ <+: enc l₂ a₂) : l₁ ≤ l₂ ∧ a₂ / D ^ (l₂ - l₁) = a₁ := by
  have hle : l₁ ≤ l₂ := by simpa [length_enc] using h.length_le
  refine ⟨hle, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [enc_add] at h
  have hpre : enc (D := D) l₁ a₁ = enc l₁ (a₂ / D ^ k) :=
    (List.prefix_of_prefix_length_le h (List.prefix_append _ _) (by simp [length_enc])).eq_of_length
      (by simp [length_enc])
  rw [Nat.add_sub_cancel_left]
  refine (enc_inj ha₁ ?_ hpre).symm
  rw [Nat.div_lt_iff_lt_mul (pow_pos (NeZero.pos D) _), ← pow_add]
  exact ha₂

variable {ι : Type*} [Fintype ι] (l : ι → ℕ)

/-- The order of the canonical code: by length, ties broken by an enumeration. -/
def Prec (j i : ι) : Prop :=
  l j < l i ∨ (l j = l i ∧ Fintype.equivFin ι j < Fintype.equivFin ι i)

variable {l}

theorem prec_trans {i j m : ι} (h₁ : Prec l m j) (h₂ : Prec l j i) : Prec l m i := by
  unfold Prec at *
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂'⟩
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inl (h₂ ▸ h₁)
  · exact Or.inl (h₁ ▸ h₂)
  · exact Or.inr ⟨h₁.trans h₂, h₁'.trans h₂'⟩

theorem prec_irrefl (i : ι) : ¬ Prec l i i := by
  unfold Prec; simp

theorem prec_total {i j : ι} (hij : i ≠ j) : Prec l i j ∨ Prec l j i := by
  unfold Prec
  have : Fintype.equivFin ι i ≠ Fintype.equivFin ι j := fun h =>
    hij ((Fintype.equivFin ι).injective h)
  rcases lt_trichotomy (l i) (l j) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne this with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

theorem le_of_prec {i j : ι} (h : Prec l j i) : l j ≤ l i := by
  rcases h with h | ⟨h, -⟩ <;> omega

variable (D l) in
open Classical in
/-- The numerator of the canonical code: `a i = ∑_{j ≺ i} D^(l i - l j)`. -/
noncomputable def a (i : ι) : ℕ := ∑ j ∈ univ.filter (Prec l · i), D ^ (l i - l j)

/-- **Kraft's condition** forces `a i < D^(l i)`. -/
theorem a_lt {L : ℕ} (hL : ∀ i, l i ≤ L) (hK : ∑ i, D ^ (L - l i) ≤ D ^ L) (i : ι) :
    a D l i < D ^ l i := by
  classical
  have hD := NeZero.pos D
  have hmul : a D l i * D ^ (L - l i) = ∑ j ∈ univ.filter (Prec l · i), D ^ (L - l j) := by
    rw [a, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have := le_of_prec (mem_filter.1 hj).2
    rw [← pow_add]
    congr 1
    have := hL i
    omega
  have hsub : insert i (univ.filter (Prec l · i)) ⊆ univ := subset_univ _
  have hnot : i ∉ univ.filter (Prec l · i) := fun h => prec_irrefl i (mem_filter.1 h).2
  have := sum_le_sum_of_subset (f := fun j => D ^ (L - l j)) hsub
  rw [sum_insert hnot] at this
  have h2 : (a D l i + 1) * D ^ (L - l i) ≤ D ^ l i * D ^ (L - l i) := by
    rw [← pow_add, Nat.add_sub_cancel' (hL i), add_mul, one_mul, hmul]
    omega
  have := Nat.le_of_mul_le_mul_right h2 (pow_pos hD _)
  omega

omit [NeZero D] in
/-- For `j ≺ i`, the leading `l j` digits of `a i` exceed `a j`. -/
theorem pow_mul_le_a {i j : ι} (h : Prec l j i) : D ^ (l i - l j) * (a D l j + 1) ≤ a D l i := by
  classical
  have hsub : insert j (univ.filter (Prec l · j)) ⊆ univ.filter (Prec l · i) := by
    intro m hm
    rcases mem_insert.1 hm with rfl | hm
    · exact mem_filter.2 ⟨mem_univ _, h⟩
    · exact mem_filter.2 ⟨mem_univ _, prec_trans (mem_filter.1 hm).2 h⟩
  have hnot : j ∉ univ.filter (Prec l · j) := fun h' => prec_irrefl j (mem_filter.1 h').2
  have := sum_le_sum_of_subset (f := fun m => D ^ (l i - l m)) hsub
  rw [sum_insert hnot] at this
  have hrest : ∑ m ∈ univ.filter (Prec l · j), D ^ (l i - l m) = D ^ (l i - l j) * a D l j := by
    rw [a, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have h1 := le_of_prec (mem_filter.1 hm).2
    have h2 := le_of_prec h
    rw [← pow_add]
    congr 1
    omega
  rw [hrest] at this
  calc D ^ (l i - l j) * (a D l j + 1) = D ^ (l i - l j) + D ^ (l i - l j) * a D l j := by
        rw [mul_add, mul_one, add_comm]
    _ ≤ a D l i := this

variable (D l) in
/-- The canonical code. -/
noncomputable def code (i : ι) : List (Fin D) := enc (l i) (a D l i)

/-- **Kraft's converse** (natural-number form). If `l i ≤ L` and `∑ D^(L - l i) ≤ D^L`, the
canonical code is prefix-free, injective, with lengths `l i`. -/
theorem code_spec {L : ℕ} (hL : ∀ i, l i ≤ L) (hK : ∑ i, D ^ (L - l i) ≤ D ^ L) :
    Function.Injective (code D l) ∧ (∀ i, (code D l i).length = l i) ∧
      ∀ i j, code D l i <+: code D l j → i = j := by
  have hpre : ∀ i j, code D l i <+: code D l j → i = j := by
    intro i j hij
    by_contra hne
    obtain ⟨hle, hdiv⟩ := div_eq_of_prefix (a_lt hL hK i) (a_lt hL hK j) hij
    rcases prec_total hne with h | h
    · have := pow_mul_le_a (D := D) h
      have hpos : 0 < D ^ (l j - l i) := pow_pos (NeZero.pos D) _
      have : a D l i + 1 ≤ a D l j / D ^ (l j - l i) := by
        rw [Nat.le_div_iff_mul_le hpos, mul_comm]; exact this
      omega
    · have hl : l i = l j := le_antisymm hle (le_of_prec h)
      have := pow_mul_le_a (D := D) h
      rw [hl, Nat.sub_self, pow_zero, one_mul] at this
      rw [hl, Nat.sub_self, pow_zero, Nat.div_one] at hdiv
      omega
  exact ⟨fun i j h => hpre i j (h ▸ List.prefix_refl _), fun i => length_enc _ _, hpre⟩

end KraftConverse
