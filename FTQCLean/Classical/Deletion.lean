/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Varshamov–Tenengolts codes correct a single deletion

For `N = n + 1` and `a ∈ ℤ/(N + 1)`, the **Varshamov–Tenengolts code**
`VT_a(N) = {x ∈ 𝔽₂^N : ∑_k k x_k ≡ a (mod N + 1)}` (positions numbered `1, …, N`) is a
single-deletion-correcting code:

**Theorem** (`Deletion.eq_of_removeNth_eq`). If two words of `VT_a(N)` become equal after deleting
one symbol from each, they are equal. So the word sent can be recovered from any one deletion.
The same holds for one insertion (`Deletion.eq_of_insert`) and for one asymmetric error `1 → 0`
(`Deletion.eq_of_update_eq`, `Deletion.update_notMem`), where the checksum drops by the position
`k + 1 ∈ [1, N]`.

**Proof.** Say position `i ≤ j` (counted from `0`) is deleted from `x` and `j` from `x'`, with the
same result `y`. Then `x` and `x'` agree outside `[i, j]`, and `x'_m = x_{m+1}` for `i ≤ m < j`.
Comparing checksums,

`Σ(x) - Σ(x') = (i + 1) x_i - (j + 1) x'_j + s`, with `s = ∑_{i < m ≤ j} x_m ∈ [0, j - i]`

(`Deletion.core`). This lies in `[-N, N]`, so it vanishes. For `(x_i, x'_j) = (1, 0)` it is
`≥ 1`, for `(0, 1)` it is `≤ -1`; for `(0, 0)` it forces `s = 0` and for `(1, 1)` it forces
`s = j - i`. In both remaining cases `x` and `x'` are constant on `[i, j]` with the same value,
hence equal.

**Size** (`Deletion.exists_card`). The `N + 1` codes `VT_a(N)` partition `𝔽₂^N`, so one of them
has at least `2^N / (N + 1)` words. Levenshtein showed this is asymptotically optimal.

## References

* R. R. Varshamov and G. M. Tenengolts, *Codes which correct single asymmetric errors*,
  Avtomat. i Telemekh. 26 (1965).
* V. I. Levenshtein, *Binary codes capable of correcting deletions, insertions, and reversals*,
  Soviet Physics Dokl. 10 (1966).
* N. J. A. Sloane, *On single-deletion-correcting codes*, in Codes and Designs (2002).
-/

open Finset

namespace Deletion

/-! ### The core computation on sequences -/

/-- The checksum `∑_{m < N} (m + 1) X_m` of a sequence. -/
def T (N : ℕ) (X : ℕ → ℕ) : ℕ := ∑ m ∈ range N, (m + 1) * X m

/-- **The core of the Varshamov–Tenengolts argument**, for `0/1` sequences of length `n + 1`. -/
theorem core {n i j : ℕ} {X X' : ℕ → ℕ} (hij : i ≤ j) (hjn : j ≤ n)
    (hX : ∀ m, X m ≤ 1) (hX' : ∀ m, X' m ≤ 1)
    (hlo : ∀ m < i, X m = X' m) (hhi : ∀ m, j < m → m ≤ n → X m = X' m)
    (hmid : ∀ m, i ≤ m → m < j → X (m + 1) = X' m)
    (hS : ((n + 2 : ℕ) : ℤ) ∣ (T (n + 1) X : ℤ) - T (n + 1) X') :
    ∀ m ≤ n, X m = X' m := by
  -- split both checksums at `i` and `j`
  set s := ∑ m ∈ Ico (i + 1) (j + 1), X m with hs_def
  set M := ∑ m ∈ Ico (i + 1) (j + 1), m * X m with hM_def
  have hL : ∑ m ∈ range i, (m + 1) * X m = ∑ m ∈ range i, (m + 1) * X' m :=
    sum_congr rfl fun m hm => by rw [hlo m (mem_range.1 hm)]
  have hR : ∑ m ∈ Ico (j + 1) (n + 1), (m + 1) * X m =
      ∑ m ∈ Ico (j + 1) (n + 1), (m + 1) * X' m :=
    sum_congr rfl fun m hm => by
      obtain ⟨h1, h2⟩ := mem_Ico.1 hm
      rw [hhi m (by omega) (by omega)]
  have hsplit : ∀ Y : ℕ → ℕ, T (n + 1) Y = ∑ m ∈ range i, (m + 1) * Y m +
      ∑ m ∈ Ico i (j + 1), (m + 1) * Y m + ∑ m ∈ Ico (j + 1) (n + 1), (m + 1) * Y m := by
    intro Y
    rw [T, ← sum_range_add_sum_Ico _ (show i ≤ n + 1 by omega),
      ← sum_Ico_consecutive _ (show i ≤ j + 1 by omega) (show j + 1 ≤ n + 1 by omega),
      add_assoc]
  have hT : T (n + 1) X = ∑ m ∈ range i, (m + 1) * X m + ((i + 1) * X i + (M + s)) +
      ∑ m ∈ Ico (j + 1) (n + 1), (m + 1) * X m := by
    have hmid : ∑ m ∈ Ico (i + 1) (j + 1), (m + 1) * X m = M + s := by
      rw [hs_def, hM_def, ← sum_add_distrib]
      exact sum_congr rfl fun m _ => by ring
    rw [hsplit, sum_eq_sum_Ico_succ_bot (show i < j + 1 by omega), hmid]
  have hT' : T (n + 1) X' = ∑ m ∈ range i, (m + 1) * X' m + (M + (j + 1) * X' j) +
      ∑ m ∈ Ico (j + 1) (n + 1), (m + 1) * X' m := by
    have hmid : ∑ m ∈ Ico i j, (m + 1) * X' m = M := by
      have : ∑ m ∈ Ico i j, (m + 1) * X' m = ∑ m ∈ Ico i j, (m + 1) * X (m + 1) :=
        sum_congr rfl fun m hm => by
          obtain ⟨h1, h2⟩ := mem_Ico.1 hm
          rw [hmid m h1 h2]
      rw [this, hM_def, ← sum_Ico_add' (fun m => m * X m) i j 1]
    rw [hsplit, sum_Ico_succ_top hij, hmid]
  have hsle : s ≤ j - i := by
    have := sum_le_card_nsmul (Ico (i + 1) (j + 1)) X 1 fun m _ => hX m
    rw [Nat.card_Ico, smul_eq_mul, mul_one, ← hs_def] at this
    omega
  -- the difference of checksums is small, hence zero
  have hD : ((i + 1) * X i + s : ℤ) - (j + 1) * X' j = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (m := ((n + 2 : ℕ) : ℤ)) ?_ ?_
    · convert hS using 1
      rw [hT, hT', hL, hR]
      push_cast
      ring
    · have ha : (X i : ℤ) ≤ 1 := by exact_mod_cast hX i
      have hb : (X' j : ℤ) ≤ 1 := by exact_mod_cast hX' j
      have ha0 : (0 : ℤ) ≤ X i := by positivity
      have hb0 : (0 : ℤ) ≤ X' j := by positivity
      have e1 : ((i : ℤ) + 1) * X i ≤ i + 1 := by nlinarith
      have e2 : ((j : ℤ) + 1) * X' j ≤ j + 1 := by nlinarith
      have e3 : (0 : ℤ) ≤ ((i : ℤ) + 1) * X i := by positivity
      have e4 : (0 : ℤ) ≤ ((j : ℤ) + 1) * X' j := by positivity
      have hs : (s : ℤ) ≤ j - i := by omega
      have hs0 : (0 : ℤ) ≤ s := by positivity
      have hjn' : (j : ℤ) ≤ n := by exact_mod_cast hjn
      rw [abs_lt]
      constructor <;> push_cast <;> linarith
  -- the common value on `[i, j]`
  obtain ⟨c, hc1, hXc, hX'c⟩ : ∃ c, c ≤ 1 ∧ (∀ m, i ≤ m → m ≤ j → X m = c) ∧
      ∀ m, i ≤ m → m ≤ j → X' m = c := by
    have hwin : ∀ c, X i = c → X' j = c → (∀ m ∈ Ico (i + 1) (j + 1), X m = c) →
        ∃ c, c ≤ 1 ∧ (∀ m, i ≤ m → m ≤ j → X m = c) ∧ ∀ m, i ≤ m → m ≤ j → X' m = c := by
      intro c ha hb hw
      refine ⟨c, ha ▸ hX i, fun m h1 h2 => ?_, fun m h1 h2 => ?_⟩
      · rcases Nat.eq_or_lt_of_le h1 with rfl | h
        · exact ha
        · exact hw m (mem_Ico.2 ⟨h, by omega⟩)
      · rcases Nat.eq_or_lt_of_le h2 with rfl | h
        · exact hb
        · rw [← hmid m h1 h]
          exact hw (m + 1) (mem_Ico.2 ⟨by omega, by omega⟩)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hX i) with ha | ha <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hX' j) with hb | hb <;>
      rw [ha, hb] at hD <;> push_cast at hD
    · -- `(0, 0)`: `s = 0`
      have hs0 : s = 0 := by omega
      exact hwin 0 ha hb fun m hm => (sum_eq_zero_iff.1 hs0) m hm
    · omega
    · omega
    · -- `(1, 1)`: `s = j - i`
      have hsj : s = j - i := by omega
      have hcomp : ∑ m ∈ Ico (i + 1) (j + 1), (1 - X m) = 0 := by
        have h1 : ∑ m ∈ Ico (i + 1) (j + 1), (1 - X m) + s = j - i := by
          rw [hs_def, ← sum_add_distrib, sum_congr rfl fun m _ =>
            (show 1 - X m + X m = 1 by have := hX m; omega), sum_const, Nat.card_Ico,
            smul_eq_mul, mul_one]
          omega
        omega
      exact hwin 1 ha hb fun m hm => by
        have := (sum_eq_zero_iff.1 hcomp) m hm
        have := hX m
        omega
  intro m hm
  by_cases h1 : m < i
  · exact hlo m h1
  by_cases h2 : j < m
  · exact hhi m h2 hm
  rw [hXc m (by omega) (by omega), hX'c m (by omega) (by omega)]

/-! ### Words -/

/-- The Varshamov–Tenengolts checksum `∑_k (k + 1) x_k`. -/
def checksum {N : ℕ} (x : Fin N → ZMod 2) : ℕ := ∑ k : Fin N, (k.val + 1) * (x k).val

/-- The Varshamov–Tenengolts code `VT_a(n + 1)`. -/
def vt (n : ℕ) (a : ZMod (n + 2)) : Finset (Fin (n + 1) → ZMod 2) :=
  univ.filter fun x => (checksum x : ZMod (n + 2)) = a

/-- A word as a `0/1` sequence. -/
def toSeq {N : ℕ} (x : Fin N → ZMod 2) : ℕ → ℕ := fun m => if h : m < N then (x ⟨m, h⟩).val else 0

theorem toSeq_val {N : ℕ} (x : Fin N → ZMod 2) (k : Fin N) : toSeq x k.val = (x k).val := by
  simp [toSeq, k.isLt]

theorem toSeq_le {N : ℕ} (x : Fin N → ZMod 2) (m : ℕ) : toSeq x m ≤ 1 := by
  unfold toSeq
  split_ifs
  · exact Nat.lt_succ_iff.1 (ZMod.val_lt _)
  · exact zero_le_one

theorem checksum_eq {N : ℕ} (x : Fin N → ZMod 2) : checksum x = T N (toSeq x) := by
  rw [checksum, T, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun k _ => by rw [toSeq_val]

theorem val_succAbove {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    (i.succAbove k).val = if k.val < i.val then k.val else k.val + 1 := by
  by_cases h : k.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp only [Fin.val_castSucc]
    rw [Fin.lt_def, Fin.val_castSucc] at h
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h)]
    rw [Fin.lt_def, Fin.val_castSucc] at h
    simp [h]

/-- The case `i ≤ j`. -/
theorem eq_of_removeNth_eq_of_le {n : ℕ} {x x' : Fin (n + 1) → ZMod 2}
    (hS : ((n + 2 : ℕ) : ℤ) ∣ (checksum x : ℤ) - checksum x') {i j : Fin (n + 1)} (hij : i ≤ j)
    (hy : Fin.removeNth i x = Fin.removeNth j x') : x = x' := by
  have hshift : ∀ k (hk : k < n), toSeq x (if k < i.val then k else k + 1) =
      toSeq x' (if k < j.val then k else k + 1) := by
    intro k hk
    have := congrFun hy ⟨k, hk⟩
    simp only [Fin.removeNth] at this
    have e1 := toSeq_val x (i.succAbove ⟨k, hk⟩)
    have e2 := toSeq_val x' (j.succAbove ⟨k, hk⟩)
    rw [val_succAbove] at e1 e2
    rw [e1, e2, this]
  have hi := i.isLt
  have hj := j.isLt
  have hij' : i.val ≤ j.val := hij
  have key := core (n := n) (X := toSeq x) (X' := toSeq x') hij' (by omega) (toSeq_le x)
    (toSeq_le x')
    (fun m hm => by
      have := hshift m (by omega)
      simp only [hm, show m < j.val by omega, ite_true] at this
      exact this)
    (fun m h1 h2 => by
      have := hshift (m - 1) (by omega)
      simp only [show ¬ m - 1 < i.val by omega, show ¬ m - 1 < j.val by omega, ite_false,
        show m - 1 + 1 = m by omega] at this
      exact this)
    (fun m h1 h2 => by
      have := hshift m (by omega)
      simp only [show ¬ m < i.val by omega, h2, ite_true, ite_false] at this
      exact this)
    (by rwa [← checksum_eq, ← checksum_eq])
  funext k
  apply ZMod.val_injective
  rw [← toSeq_val, ← toSeq_val]
  exact key k.val (Nat.lt_succ_iff.1 k.isLt)

/-- **Varshamov–Tenengolts codes correct a single deletion.** -/
theorem eq_of_removeNth_eq {n : ℕ} {a : ZMod (n + 2)} {x x' : Fin (n + 1) → ZMod 2}
    (hx : x ∈ vt n a) (hx' : x' ∈ vt n a) {i j : Fin (n + 1)}
    (hy : Fin.removeNth i x = Fin.removeNth j x') : x = x' := by
  have hc : (checksum x : ZMod (n + 2)) = checksum x' := by
    rw [(mem_filter.1 hx).2, (mem_filter.1 hx').2]
  have hS : ((n + 2 : ℕ) : ℤ) ∣ (checksum x : ℤ) - checksum x' := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    exact hc.symm
  rcases le_total i j with h | h
  · exact eq_of_removeNth_eq_of_le hS h hy
  · refine (eq_of_removeNth_eq_of_le ?_ h hy.symm).symm
    rw [← neg_sub]
    exact (dvd_neg).2 hS

/-! ### Insertions and asymmetric errors -/

/-- **Varshamov–Tenengolts codes correct a single insertion** (Levenshtein): if inserting one
symbol into each of two codewords gives the same word `y`, the codewords are equal. Deleting the
other insertion point gives a common single deletion. -/
theorem eq_of_insert {n : ℕ} {a : ZMod (n + 2)} {x x' : Fin (n + 1) → ZMod 2}
    (hx : x ∈ vt n a) (hx' : x' ∈ vt n a) {y : Fin (n + 2) → ZMod 2} {j k : Fin (n + 2)}
    (hy : Fin.removeNth j y = x) (hy' : Fin.removeNth k y = x') : x = x' := by
  by_cases hjk : k = j
  · rw [← hy, ← hy', hjk]
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
  refine eq_of_removeNth_eq hx hx' (i := i) (j := i.predAbove j) ?_
  rw [← hy, ← hy', Fin.removeNth_removeNth_eq_swap]

theorem checksum_update {N : ℕ} {x : Fin N → ZMod 2} {k : Fin N} (hk : x k = 1) :
    checksum (Function.update x k 0) + (k.val + 1) = checksum x := by
  unfold checksum
  rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ _ (mem_univ k),
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]]
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp only [Function.update_self, hk, ZMod.val_zero, h1, mul_zero, mul_one, zero_add]
  ring

/-- **Varshamov–Tenengolts codes correct a single asymmetric error** (a `1` read as `0`): two
codewords cannot both decay to the same word by one `1 → 0` flip each, unless they are equal. -/
theorem eq_of_update_eq {n : ℕ} {a : ZMod (n + 2)} {x x' : Fin (n + 1) → ZMod 2}
    (hx : x ∈ vt n a) (hx' : x' ∈ vt n a) {k k' : Fin (n + 1)} (hk : x k = 1) (hk' : x' k' = 1)
    (hy : Function.update x k 0 = Function.update x' k' 0) : x = x' := by
  have hc : (checksum x : ZMod (n + 2)) = checksum x' := by
    rw [(mem_filter.1 hx).2, (mem_filter.1 hx').2]
  rw [← checksum_update hk, ← checksum_update hk', hy] at hc
  push_cast at hc
  have hkk : ((k.val : ℕ) : ZMod (n + 2)) = (k'.val : ℕ) := by
    linear_combination hc
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    at hkk
  have hkk' : k = k' := Fin.ext hkk
  subst hkk'
  funext i
  by_cases hi : i = k
  · rw [hi, hk, hk']
  · have := congrFun hy i
    rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this

/-- A single asymmetric error never turns a Varshamov–Tenengolts codeword into another one. -/
theorem update_notMem {n : ℕ} {a : ZMod (n + 2)} {x : Fin (n + 1) → ZMod 2}
    (hx : x ∈ vt n a) {k : Fin (n + 1)} (hk : x k = 1) : Function.update x k 0 ∉ vt n a := by
  intro hy
  have hc : (checksum (Function.update x k 0) : ZMod (n + 2)) = checksum x := by
    rw [(mem_filter.1 hx).2, (mem_filter.1 hy).2]
  rw [← checksum_update hk] at hc
  push_cast at hc
  have h0 : (((k.val + 1 : ℕ)) : ZMod (n + 2)) = ((0 : ℕ) : ZMod (n + 2)) := by
    push_cast
    linear_combination -hc
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega)] at h0
  simp at h0

/-- **Some Varshamov–Tenengolts code has at least `2^N / (N + 1)` words.** -/
theorem exists_card (n : ℕ) : ∃ a : ZMod (n + 2), 2 ^ (n + 1) ≤ (n + 2) * #(vt n a) := by
  have hsum : ∑ a : ZMod (n + 2), #(vt n a) = 2 ^ (n + 1) := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (n + 1) → ZMod 2)))
      (t := univ) (f := fun x => (checksum x : ZMod (n + 2))) fun _ _ => mem_univ _
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    exact this.symm
  obtain ⟨a, -, ha⟩ := exists_le_of_sum_le (s := (univ : Finset (ZMod (n + 2))))
    (f := fun _ => 2 ^ (n + 1)) (g := fun a => (n + 2) * #(vt n a)) univ_nonempty (by
      rw [← Finset.mul_sum, hsum, sum_const, card_univ, ZMod.card, smul_eq_mul])
  exact ⟨a, ha⟩

end Deletion
