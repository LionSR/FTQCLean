/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.QHBStage2

/-!
# Stage 5: a computable `E(s)` and its kernel check

For fixed `t, n, s` the quantity `QHBStage2.E t n s` of Stage 2 (§13 of
`docs/research/qhb_crude_route.md`) is a rational number. `EQ` computes it in `ℚ`:

* binomials are computed as `n (n-1) ⋯ (n-k+1) / k!`, because `Nat.choose` is slow in the kernel;
* sums and products are taken over lists.

`EQ_cast` proves `(EQ t n s : ℝ) = E t n s`. `check t` tests `EQ t (6t - 1) s < 1` for every
`1 ≤ s ≤ 2t`. It is run by `decide +kernel`: here for `2 ≤ t ≤ 30`, one `t` at a time in
`QHBStage5A`, `QHBStage5B` and `QHBStage5C` for `31 ≤ t ≤ 59`. `QHBStage5Final` collects the
results.
-/

namespace QHBStage5

/-- `(n choose k)`, computed as `n (n-1) ⋯ (n-k+1) / k!`. -/
def chooseF (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- A list sum over `0, …, m - 1`. -/
def lsum (m : ℕ) (f : ℕ → ℚ) : ℚ := ((List.range m).map f).sum

/-- A list product over `a, …, b - 1`. -/
def lprod (a b : ℕ) (f : ℕ → ℚ) : ℚ := ((List.range' a (b - a)).map f).prod

/-- `w_k(N) = 3^k (N choose k)` in `ℚ`. -/
def wq (N k : ℕ) : ℚ := 3 ^ k * chooseF N k

/-- The rational `E(s)`. -/
def EQ (t n s : ℕ) : ℚ :=
  let R : ℚ := 3 * (n - s - t + 1 : ℕ)
  let R0 : ℚ := 3 * (n - t + 1 : ℕ)
  let b := (s + 1) / 2
  let q : ℚ := (t - b : ℕ) / R
  let P := lsum (s + 1) fun r => (chooseF s r : ℚ) * q ^ ((s + r + 1) / 2 - b)
  let Bb := 2 ^ s * wq (n - s) t * (R / (R - t)) * ((t.descFactorial b : ℚ) / R ^ b) * P
  let Λ := lprod 1 s fun σ => 1 - 4 * t / (3 * (n : ℚ) - 5 * σ + 2)
  wq n t * (R0 / (R0 - t)) * Bb / (wq (n - 1) t * Λ) ^ 2

/-- `EQ t (6t - 1) s < 1` for every `1 ≤ s ≤ 2t`. -/
def check (t : ℕ) : Bool :=
  (List.range' 1 (2 * t)).all fun s => decide (EQ t (6 * t - 1) s < 1)

theorem chooseF_eq (n k : ℕ) : chooseF n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

theorem lsum_eq (m : ℕ) (f : ℕ → ℚ) : lsum m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp [lsum]
  | succ m ih => rw [Finset.sum_range_succ, ← ih, lsum, lsum, List.range_succ]; simp

theorem lprod_eq (a b : ℕ) (f : ℕ → ℚ) : lprod a b f = ∏ σ ∈ Finset.Ico a b, f σ := by
  rw [lprod, Finset.prod_Ico_eq_prod_range, List.range'_eq_map_range, List.map_map]
  induction b - a with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ← ih, List.range_succ]; simp

/-- The rational `E` is the real `E` of Stage 2. -/
theorem EQ_cast (t n s : ℕ) : (EQ t n s : ℝ) = QHBStage2.E t n s := by
  simp only [EQ, QHBStage2.E, QHBStage2.Bb, QHBStage2.P, QHBStage2.F, QHBStage2.w,
    QHBCrude.Λ, QHBCrude.fac, wq, lsum_eq, lprod_eq, chooseF_eq]
  push_cast
  rfl

/-- What `check t = true` says. -/
theorem EQ_lt_one_of_check {t : ℕ} (h : check t = true) {s : ℕ} (h1 : 1 ≤ s)
    (hs : s ≤ 2 * t) : EQ t (6 * t - 1) s < 1 := by
  have := List.all_eq_true.mp h s (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simpa using this

/-- The kernel check for `2 ≤ t ≤ 30`. -/
theorem check_2_30 : ∀ t, 2 ≤ t → t ≤ 30 → check t = true := by
  have h : ∀ t ∈ List.range' 2 29, check t = true := by decide +kernel
  exact fun t h1 h2 => h t (List.mem_range'_1.mpr ⟨h1, by omega⟩)

end QHBStage5
