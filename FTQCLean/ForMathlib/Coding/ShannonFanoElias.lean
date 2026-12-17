/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Shannon–Fano–Elias coding

Order the symbols `Fin n` and let `F i = ∑_{j<i} p j`. Symbol `i` is encoded by the first `l i`
bits of the midpoint `F i + p i / 2`, i.e. by the pair `(l i, c i)` with
`c i = ⌊(F i + p i / 2) 2 ^ (l i)⌋`.

* `ShannonFanoElias.interval_sub`: when `2 / 2 ^ (l i) ≤ p i`, the dyadic interval
  `[c i / 2^(l i), (c i + 1) / 2^(l i))` lies inside `[F i, F i + p i)`;
* `ShannonFanoElias.prefix_free`: hence no codeword is a prefix of another (`IsPrefix` reads the
  codeword `(l, c)` as the binary expansion of `c` with `l` digits);
* `ShannonFanoElias.len_spec`: the lengths `l i = ⌈log₂ (1 / p i)⌉ + 1` qualify;
* `ShannonFanoElias.expected_length_lt`: and give expected length `< H₂(p) + 2`.

## References

* T. M. Cover, J. A. Thomas, *Elements of Information Theory*, §5.9.
-/

open Finset Real

namespace ShannonFanoElias

variable {n : ℕ} {p : Fin n → ℝ}

/-- Cumulative probability strictly before `i`. -/
noncomputable def F (p : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j ∈ univ.filter (· < i), p j

/-- The codeword integer. -/
noncomputable def code (p : Fin n → ℝ) (l : Fin n → ℕ) (i : Fin n) : ℕ :=
  ⌊(F p i + p i / 2) * 2 ^ l i⌋₊

/-- `(l, c)` is a prefix of `(l', c')`: the first `l` of the `l'` binary digits of `c'` are
those of `c`. -/
def IsPrefix (l c l' c' : ℕ) : Prop := l ≤ l' ∧ c' / 2 ^ (l' - l) = c

theorem F_nonneg (hp : ∀ i, 0 < p i) (i : Fin n) : 0 ≤ F p i :=
  sum_nonneg fun j _ => (hp j).le

theorem F_add_le (hp : ∀ i, 0 < p i) {i j : Fin n} (hij : i < j) : F p i + p i ≤ F p j := by
  unfold F
  rw [add_comm, ← sum_insert (by simp : i ∉ univ.filter (· < i))]
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => (hp k).le
  simp only [mem_insert, mem_filter, mem_univ, true_and] at hk ⊢
  rcases hk with rfl | hk
  · exact hij
  · exact hk.trans hij

/-- The codeword's dyadic interval lies in the symbol's interval. -/
theorem interval_sub (hp : ∀ i, 0 < p i) {l : Fin n → ℕ} (i : Fin n)
    (hl : 2 / (2 : ℝ) ^ l i ≤ p i) :
    F p i ≤ code p l i / 2 ^ l i ∧ ((code p l i : ℝ) + 1) / 2 ^ l i ≤ F p i + p i := by
  have h2 : (0 : ℝ) < 2 ^ l i := by positivity
  have hx : 0 ≤ (F p i + p i / 2) * 2 ^ l i :=
    mul_nonneg (add_nonneg (F_nonneg hp i) (by linarith [hp i])) h2.le
  have hfl := Nat.floor_le hx
  have hlt := Nat.lt_floor_add_one ((F p i + p i / 2) * 2 ^ l i)
  have hl' : 1 / (2 : ℝ) ^ l i ≤ p i / 2 := by
    rw [div_le_iff₀ h2] at hl ⊢; linarith
  constructor
  · rw [le_div_iff₀ h2]
    have : F p i * 2 ^ l i ≤ (F p i + p i / 2) * 2 ^ l i - 1 := by
      rw [div_le_iff₀ h2] at hl'; nlinarith
    unfold code; linarith
  · rw [div_le_iff₀ h2]
    have : (F p i + p i / 2) * 2 ^ l i + 1 ≤ (F p i + p i) * 2 ^ l i := by
      rw [div_le_iff₀ h2] at hl'; nlinarith
    unfold code; linarith

/-- A prefix's dyadic interval contains the extension's left end. -/
theorem prefix_mem {l c l' c' : ℕ} (h : IsPrefix l c l' c') :
    (c : ℝ) / 2 ^ l ≤ c' / 2 ^ l' ∧ (c' : ℝ) / 2 ^ l' < (c + 1) / 2 ^ l := by
  obtain ⟨hll, hc⟩ := h
  set d := l' - l
  have hl' : l' = l + d := by omega
  have h1 : 2 ^ d * c ≤ c' := by rw [← hc]; exact Nat.mul_div_le c' (2 ^ d)
  have h2 : c' < 2 ^ d * (c + 1) := by
    rw [← hc]; exact Nat.lt_mul_div_succ c' (by positivity)
  have hd : (0 : ℝ) < 2 ^ d := by positivity
  have hl0 : (0 : ℝ) < 2 ^ l := by positivity
  rw [hl', pow_add]
  have h1' : (2 : ℝ) ^ d * c ≤ c' := by exact_mod_cast h1
  have h2' : (c' : ℝ) < 2 ^ d * (c + 1) := by exact_mod_cast h2
  constructor
  · rw [div_le_div_iff₀ hl0 (by positivity)]; nlinarith
  · rw [div_lt_div_iff₀ (by positivity) hl0]; nlinarith

/-- **Shannon–Fano–Elias codes are prefix-free.** -/
theorem prefix_free (hp : ∀ i, 0 < p i) {l : Fin n → ℕ} (hl : ∀ i, 2 / (2 : ℝ) ^ l i ≤ p i)
    {i j : Fin n} (hij : i ≠ j) : ¬ IsPrefix (l i) (code p l i) (l j) (code p l j) := by
  intro h
  obtain ⟨a1, a2⟩ := prefix_mem h
  obtain ⟨bi1, bi2⟩ := interval_sub hp i (hl i)
  obtain ⟨bj1, bj2⟩ := interval_sub hp j (hl j)
  have hj2 : (code p l j : ℝ) / 2 ^ l j < F p j + p j := by
    have : (code p l j : ℝ) / 2 ^ l j < ((code p l j : ℝ) + 1) / 2 ^ l j :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    linarith
  rcases lt_or_gt_of_ne hij with h' | h'
  · have := F_add_le hp h'; linarith
  · have := F_add_le hp h'; linarith

/-- The Shannon–Fano–Elias lengths `⌈log₂ (1 / p i)⌉ + 1`. -/
noncomputable def len (p : Fin n → ℝ) (i : Fin n) : ℕ := ⌈logb 2 (1 / p i)⌉₊ + 1

theorem len_spec (hp : ∀ i, 0 < p i) (i : Fin n) : 2 / (2 : ℝ) ^ len p i ≤ p i := by
  have hpi := hp i
  have h1 : (1 / p i) ≤ (2 : ℝ) ^ (⌈logb 2 (1 / p i)⌉₊ : ℝ) := by
    calc 1 / p i = (2 : ℝ) ^ logb 2 (1 / p i) := (rpow_logb (by norm_num) (by norm_num)
          (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (⌈logb 2 (1 / p i)⌉₊ : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [rpow_natCast] at h1
  rw [len, pow_succ, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hpi] at h1
  nlinarith

theorem len_lt (hp : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) (i : Fin n) :
    (len p i : ℝ) < logb 2 (1 / p i) + 2 := by
  have h0 : 0 ≤ logb 2 (1 / p i) :=
    logb_nonneg (by norm_num) (by rw [le_div_iff₀ (hp i)]; linarith [hp1 i])
  have := Nat.ceil_lt_add_one h0
  simp only [len, Nat.cast_add, Nat.cast_one]
  linarith

/-- **Expected length** `< H₂(p) + 2`. -/
theorem expected_length_lt [NeZero n] (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) :
    ∑ i, p i * len p i < ∑ i, p i * logb 2 (1 / p i) + 2 := by
  have hp1 : ∀ i, p i ≤ 1 := fun i => by
    rw [← hsum]; exact single_le_sum (fun j _ => (hp j).le) (mem_univ i)
  calc ∑ i, p i * len p i < ∑ i, p i * (logb 2 (1 / p i) + 2) :=
        sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
          mul_lt_mul_of_pos_left (len_lt hp hp1 i) (hp i)
    _ = ∑ i, p i * logb 2 (1 / p i) + 2 := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul]

end ShannonFanoElias
