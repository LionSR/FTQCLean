/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Softmax
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Softmax attention

An attention head with scores `s : ι → ℝ` over positions and values `V : ι → κ → ℝ` outputs
`attn s V = ∑ᵢ softmax(s)ᵢ Vᵢ`.

* `Attention.attn_mem_hull`: each output coordinate lies between the smallest and the largest
  value coordinate: attention averages and cannot extrapolate.
* `Attention.attn_add_const`: adding a constant to all scores changes nothing.
* `Attention.attn_const_scores`: with equal scores, attention is mean pooling.
* `Attention.softmax_le_exp_gap`, `Attention.abs_attn_sub_le` (**hard-attention limit**): at
  inverse temperature `β`, a position whose score falls short of the maximum by `g` gets weight at
  most `e^{-β g}`; so if the maximum is attained at a unique position `i*` with gap `g` to every
  other score, the output is within `(n - 1) e^{-β g} · 2B` of `V_{i*}` when all values are
  bounded by `B`.
* `Attention.selfAttn_perm` (**permutation equivariance**): dot-product self-attention
  `SA(X)ₐ = ∑_b softmax_b(⟨X_a W_Q, X_b W_K⟩ / √d) X_b W_V` commutes with permuting the tokens.

## References

* D. Bahdanau, K. Cho, Y. Bengio, *Neural machine translation by jointly learning to align and
  translate*, ICLR (2015).
* A. Vaswani et al., *Attention is all you need*, NeurIPS 30 (2017).
-/

open Finset Real Softmax

namespace Attention

variable {ι : Type*} [Fintype ι] [Nonempty ι] {κ : Type*}

/-- The attention output. -/
noncomputable def attn (s : ι → ℝ) (V : ι → κ → ℝ) (j : κ) : ℝ := ∑ i, softmax s i * V i j

/-- **Attention outputs are convex combinations of the values.** -/
theorem attn_mem_hull (s : ι → ℝ) (V : ι → κ → ℝ) (j : κ) {lo hi : ℝ}
    (hlo : ∀ i, lo ≤ V i j) (hhi : ∀ i, V i j ≤ hi) : lo ≤ attn s V j ∧ attn s V j ≤ hi := by
  constructor
  · calc lo = ∑ i, softmax s i * lo := by rw [← sum_mul, sum_softmax, one_mul]
      _ ≤ attn s V j := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hlo i) (softmax_pos s i).le
  · calc attn s V j ≤ ∑ i, softmax s i * hi := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hhi i) (softmax_pos s i).le
      _ = hi := by rw [← sum_mul, sum_softmax, one_mul]

omit [Nonempty ι] in
theorem attn_add_const (s : ι → ℝ) (c : ℝ) (V : ι → κ → ℝ) :
    attn (fun i => s i + c) V = attn s V := by
  funext j
  simp only [attn, softmax_add_const]

/-- **Equal scores give mean pooling.** -/
theorem attn_const_scores (c : ℝ) (V : ι → κ → ℝ) (j : κ) :
    attn (fun _ => c) V j = (∑ i, V i j) / Fintype.card ι := by
  simp only [attn, softmax_apply, sum_const, card_univ, nsmul_eq_mul]
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  have : exp c ≠ 0 := (exp_pos c).ne'
  field_simp

/-- **Low-scoring positions are exponentially suppressed.** -/
theorem softmax_le_exp_gap (s : ι → ℝ) (β : ℝ) (hβ : 0 ≤ β) {i k : ι} {g : ℝ}
    (hg : s i + g ≤ s k) : softmax (fun l => β * s l) i ≤ exp (-(β * g)) := by
  rw [softmax_apply, div_le_iff₀ (sum_exp_pos _)]
  calc exp (β * s i) = exp (-(β * g)) * exp (β * (s i + g)) := by
        rw [← exp_add]; ring_nf
    _ ≤ exp (-(β * g)) * exp (β * s k) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left hg hβ))
          (exp_pos _).le
    _ ≤ exp (-(β * g)) * ∑ l, exp (β * s l) :=
        mul_le_mul_of_nonneg_left
          (single_le_sum (f := fun l => exp (β * s l)) (fun l _ => (exp_pos _).le) (mem_univ k))
          (exp_pos _).le

/-- **The hard-attention limit, quantitatively.** -/
theorem abs_attn_sub_le (s : ι → ℝ) (V : ι → κ → ℝ) (j : κ) {β : ℝ}
    (hβ : 0 ≤ β) {k : ι} {g : ℝ} (hg : ∀ i, i ≠ k → s i + g ≤ s k) {B : ℝ}
    (hB : ∀ i, |V i j| ≤ B) :
    |attn (fun l => β * s l) V j - V k j| ≤
      (Fintype.card ι - 1) * exp (-(β * g)) * (2 * B) := by
  classical
  set w := softmax fun l => β * s l
  have hw : ∑ i, w i = 1 := sum_softmax _
  have hsplit : attn (fun l => β * s l) V j - V k j =
      ∑ i ∈ univ.erase k, w i * (V i j - V k j) := by
    have h1 : attn (fun l => β * s l) V j - V k j = ∑ i, w i * (V i j - V k j) := by
      simp only [attn, mul_sub, sum_sub_distrib, ← sum_mul, w, sum_softmax, one_mul]
    rw [h1, ← sum_erase_add _ _ (mem_univ k), sub_self, mul_zero, add_zero]
  rw [hsplit]
  calc |∑ i ∈ univ.erase k, w i * (V i j - V k j)|
      ≤ ∑ i ∈ univ.erase k, |w i * (V i j - V k j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ univ.erase k, exp (-(β * g)) * (2 * B) := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_of_pos (softmax_pos _ i)]
        have h1 := softmax_le_exp_gap s β hβ (hg i (ne_of_mem_erase hi))
        have h2 : |V i j - V k j| ≤ 2 * B := by
          have := abs_sub (V i j) (V k j)
          linarith [hB i, hB k]
        exact mul_le_mul h1 h2 (abs_nonneg _) (exp_pos _).le
    _ = (Fintype.card ι - 1) * exp (-(β * g)) * (2 * B) := by
        rw [sum_const, card_erase_of_mem (mem_univ k), card_univ, nsmul_eq_mul,
          Nat.cast_sub Fintype.card_pos]
        push_cast
        ring

omit [Nonempty ι] in
/-- Attention commutes with relabelling the positions. -/
theorem attn_perm (s : ι → ℝ) (V : ι → κ → ℝ) (σ : Equiv.Perm ι) :
    attn (fun i => s (σ i)) (fun i => V (σ i)) = attn s V := by
  funext j
  simp only [attn, softmax_apply]
  rw [Equiv.sum_comp σ (fun i => exp (s i))]
  exact Equiv.sum_comp σ (fun i => exp (s i) / (∑ l, exp (s l)) * V i j)

section SelfAttention

variable {d e : ℕ}

/-- Dot-product self-attention with query, key and value maps on token features. -/
noncomputable def selfAttn (WQ WK : Fin d → Fin e → ℝ) (WV : Fin d → κ → ℝ)
    (X : ι → Fin d → ℝ) (a : ι) (j : κ) : ℝ :=
  attn (fun b => (∑ r, (∑ c, X a c * WQ c r) * (∑ c, X b c * WK c r)) / Real.sqrt e)
    (fun b j => ∑ c, X b c * WV c j) j

omit [Nonempty ι] in
/-- **Self-attention is permutation equivariant.** -/
theorem selfAttn_perm (WQ WK : Fin d → Fin e → ℝ) (WV : Fin d → κ → ℝ) (X : ι → Fin d → ℝ)
    (σ : Equiv.Perm ι) (a : ι) (j : κ) :
    selfAttn WQ WK WV (fun b => X (σ b)) a j = selfAttn WQ WK WV X (σ a) j :=
  congrFun (attn_perm (fun b => (∑ r, (∑ c, X (σ a) c * WQ c r) * (∑ c, X b c * WK c r)) /
    Real.sqrt e) (fun b j => ∑ c, X b c * WV c j) σ) j

end SelfAttention

end Attention
