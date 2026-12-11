/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.List.Count
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Bool.Count
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Varshamov–Tenengolts codes correct a single deletion

For a binary word `x = x₁ … xₙ` let `cs x = ∑ᵢ i xᵢ` (`VTCodes.cs`). The
**Varshamov–Tenengolts code** `VT_a(n)` consists of the words of length `n` with
`cs x ≡ a (mod n + 1)`.

`VTCodes.vt_single_deletion` (Levenshtein 1965): **a word of `VT_a(n)` is determined by any of
its subwords of length `n - 1`**: if `x, x' ∈ VT_a(n)` both become `y` after deleting one
symbol, then `x = x'`. So `VT_a(n)` corrects one deletion.

**Proof.** Inserting the bit `b` at position `p` of `y` raises the checksum by
`d = #1(y after p)` if `b = 0`, which lies in `[0, w]` (`w` the weight of `y`), and by
`d = w + 1 + #0(y before p)` if `b = 1`, which lies in `[w + 1, n]` (`VTCodes.cs_ins`). So `d`
is determined mod `n + 1`, hence exactly; it determines `b` and the number of ones after
(resp. zeros before) the insertion point, and all such insertion points give the same word —
they differ only within a run of equal bits (`VTCodes.ins_false_eq`, `VTCodes.ins_true_eq`).

`VTCodes.exists_large`: some `VT_a(n)` has at least `2ⁿ / (n + 1)` words (pigeonhole), against
the upper bound `≈ 2ⁿ / n` for any single-deletion-correcting code: VT codes are asymptotically
optimal.

## References

* R. R. Varshamov and G. M. Tenengolts, *Codes which correct single asymmetric errors*,
  Avtomat. i Telemekh. 26 (1965).
* V. I. Levenshtein, *Binary codes capable of correcting deletions, insertions, and reversals*,
  Soviet Physics Dokl. 10 (1966).
-/

open Finset

namespace VTCodes

/-- The checksum `∑ᵢ i xᵢ` (positions counted from `1`). -/
def cs : List Bool → ℕ
  | [] => 0
  | b :: x => (if b then 1 else 0) + cs x + x.count true

/-- Insert the bit `b` at position `p`. -/
def ins : ℕ → Bool → List Bool → List Bool
  | 0, b, y => b :: y
  | _ + 1, b, [] => [b]
  | p + 1, b, c :: y => c :: ins p b y

lemma count_ins (p : ℕ) (b : Bool) (y : List Bool) (c : Bool) :
    (ins p b y).count c = y.count c + if b = c then 1 else 0 := by
  induction y generalizing p with
  | nil => cases p <;> simp [ins, List.count_cons]
  | cons d y ih =>
    cases p with
    | zero => simp [ins, List.count_cons]
    | succ p => simp only [ins, List.count_cons, ih]; omega

lemma length_ins (p : ℕ) (b : Bool) (y : List Bool) : (ins p b y).length = y.length + 1 := by
  induction y generalizing p with
  | nil => cases p <;> simp [ins]
  | cons d y ih => cases p <;> simp [ins, ih]

lemma count_add_count (y : List Bool) : y.count true + y.count false = y.length := by
  have := List.count_false_add_count_true y
  omega

/-- **The checksum of an insertion.** -/
lemma cs_ins {p : ℕ} (b : Bool) {y : List Bool} (hp : p ≤ y.length) :
    cs (ins p b y) = cs y + (y.drop p).count true + if b then p + 1 else 0 := by
  induction y generalizing p with
  | nil =>
    obtain rfl : p = 0 := by simpa using hp
    cases b <;> simp [ins, cs]
  | cons c y ih =>
    cases p with
    | zero =>
      cases b
      · simp [ins, cs]
      · simp [ins, cs]; omega
    | succ p =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hp
      simp only [ins, cs, ih hp, count_ins, List.drop_succ_cons]
      cases b <;> simp <;> omega

/-- `#1(y after p) + p = w + #0(y before p)`. -/
lemma count_drop_add (y : List Bool) {p : ℕ} (hp : p ≤ y.length) :
    (y.drop p).count true + p = y.count true + (y.take p).count false := by
  have h1 := count_add_count (y.take p)
  rw [List.length_take, Nat.min_eq_left hp] at h1
  have h2 : y.count true = (y.take p).count true + (y.drop p).count true := by
    conv_lhs => rw [← List.take_append_drop p y]
    rw [List.count_append]
  omega

/-- Inserting `0` at positions with the same number of ones to the right gives the same
word. -/
lemma ins_false_eq {y : List Bool} {p p' : ℕ} (hp : p ≤ y.length) (hp' : p' ≤ y.length)
    (h : (y.drop p).count true = (y.drop p').count true) : ins p false y = ins p' false y := by
  induction y generalizing p p' with
  | nil =>
    obtain rfl : p = 0 := by simpa using hp
    obtain rfl : p' = 0 := by simpa using hp'
    rfl
  | cons c y ih =>
    simp only [List.length_cons] at hp hp'
    have hle : ∀ q, (y.drop q).count true ≤ y.count true := fun q =>
      (List.Sublist.count_le _ (List.drop_sublist q y))
    cases p with
    | zero =>
      cases p' with
      | zero => rfl
      | succ p' =>
        simp only [List.drop_zero, List.drop_succ_cons, List.count_cons] at h
        have hc : c = false := by
          cases c
          · rfl
          · have := hle p'; simp at h; omega
        subst hc
        simp only [ins]
        congr 1
        have := ih (p := 0) (p' := p') (Nat.zero_le _) (by omega) (by simpa using h)
        simpa [ins] using this
    | succ p =>
      cases p' with
      | zero =>
        simp only [List.drop_zero, List.drop_succ_cons, List.count_cons] at h
        have hc : c = false := by
          cases c
          · rfl
          · have := hle p; simp at h; omega
        subst hc
        simp only [ins]
        congr 1
        have := ih (p := p) (p' := 0) (by omega) (Nat.zero_le _) (by simpa using h)
        simpa [ins] using this
      | succ p' =>
        simp only [List.drop_succ_cons] at h
        simp only [ins]
        rw [ih (by omega) (by omega) h]

/-- Inserting `1` at positions with the same number of zeros to the left gives the same
word. -/
lemma ins_true_eq {y : List Bool} {p p' : ℕ} (hp : p ≤ y.length) (hp' : p' ≤ y.length)
    (h : (y.take p).count false = (y.take p').count false) : ins p true y = ins p' true y := by
  induction y generalizing p p' with
  | nil =>
    obtain rfl : p = 0 := by simpa using hp
    obtain rfl : p' = 0 := by simpa using hp'
    rfl
  | cons c y ih =>
    simp only [List.length_cons] at hp hp'
    cases p with
    | zero =>
      cases p' with
      | zero => rfl
      | succ p' =>
        simp only [List.take_zero, List.take_succ_cons, List.count_cons, List.count_nil] at h
        have hc : c = true := by
          cases c
          · simp at h
          · rfl
        subst hc
        simp only [ins]
        congr 1
        have := ih (p := 0) (p' := p') (Nat.zero_le _) (by omega) (by simpa using h)
        simpa [ins] using this
    | succ p =>
      cases p' with
      | zero =>
        simp only [List.take_zero, List.take_succ_cons, List.count_cons, List.count_nil] at h
        have hc : c = true := by
          cases c
          · simp at h
          · rfl
        subst hc
        simp only [ins]
        congr 1
        have := ih (p := p) (p' := 0) (by omega) (Nat.zero_le _) (by simpa using h)
        simpa [ins] using this
      | succ p' =>
        simp only [List.take_succ_cons, List.count_cons] at h
        simp only [ins]
        rw [ih (p := p) (p' := p') (by omega) (by omega) (by omega)]

/-- **Levenshtein.** Two words of the same Varshamov–Tenengolts code (same length `n`,
checksums congruent mod `n + 1`) obtained from the same `y` by inserting one bit are equal. -/
theorem vt_single_deletion {y : List Bool} {p p' : ℕ} {b b' : Bool} (hp : p ≤ y.length)
    (hp' : p' ≤ y.length)
    (hcs : cs (ins p b y) % (y.length + 2) = cs (ins p' b' y) % (y.length + 2)) :
    ins p b y = ins p' b' y := by
  rw [cs_ins b hp, cs_ins b' hp'] at hcs
  have e := count_drop_add y hp
  have e' := count_drop_add y hp'
  have hw := count_add_count y
  have hf := List.Sublist.count_le false (List.take_sublist p y)
  have hf' := List.Sublist.count_le false (List.take_sublist p' y)
  have hd := List.Sublist.count_le true (List.drop_sublist p y)
  have hd' := List.Sublist.count_le true (List.drop_sublist p' y)
  set d := (y.drop p).count true + if b then p + 1 else 0
  set d' := (y.drop p').count true + if b' then p' + 1 else 0
  have hdlt : d < y.length + 2 := by simp only [d]; split_ifs <;> omega
  have hdlt' : d' < y.length + 2 := by simp only [d']; split_ifs <;> omega
  have hdd : d = d' := by
    have : d ≡ d' [MOD y.length + 2] := by
      have h0 : cs y + d ≡ cs y + d' [MOD y.length + 2] := by
        unfold Nat.ModEq
        simpa only [d, d', add_assoc] using hcs
      exact Nat.ModEq.add_left_cancel' _ h0
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hdlt, Nat.mod_eq_of_lt hdlt'] at this
  cases b <;> cases b'
  · exact ins_false_eq hp hp' (by simpa [d, d'] using hdd)
  · simp only [d, d', Bool.false_eq_true, ite_false, ite_true, add_zero] at hdd; omega
  · simp only [d, d', Bool.false_eq_true, ite_false, ite_true, add_zero] at hdd; omega
  · simp only [d, d', ite_true] at hdd
    exact ins_true_eq hp hp' (by omega)

/-- **VT codes are large.** Some residue class `a` contains at least `2ⁿ / (n + 1)` of the
binary words of length `n`. -/
theorem exists_large (n : ℕ) : ∃ a < n + 1,
    2 ^ n ≤ (n + 1) * #(univ.filter fun x : Fin n → Bool => cs (List.ofFn x) % (n + 1) = a) := by
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  have hsum := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n → Bool)))
    (t := range (n + 1)) (f := fun x => cs (List.ofFn x) % (n + 1))
    (fun x _ => mem_range.2 (Nat.mod_lt _ (Nat.succ_pos n)))
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
  have : (n + 1) * 2 ^ n < (n + 1) * 2 ^ n := by
    calc (n + 1) * 2 ^ n = ∑ a ∈ range (n + 1),
          (n + 1) * #(univ.filter fun x : Fin n → Bool => cs (List.ofFn x) % (n + 1) = a) := by
          rw [← mul_sum, ← hsum]
      _ < ∑ _a ∈ range (n + 1), 2 ^ n :=
          sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun a ha => hno a (mem_range.1 ha)
      _ = (n + 1) * 2 ^ n := by simp
  exact lt_irrefl _ this

end VTCodes
