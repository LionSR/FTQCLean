/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Cuts.PhaseWords

/-!
# A phase test on a cut chosen during the experiment

A history has its own set of available strings of inserted Paulis.
The choice of this set can depend on previous observations. In the
finite experiment the probability of choosing a prescribed prefix
of length `j + 1` is determined before position `j`, with positions
numbered from zero. The lemma `mass` uses just this condition and the
normalization for fixed words.

The theorem `average` permits a random choice of such a rule. The
factorization through the cut on each fixed history is a hypothesis.
-/

open Matrix Capacity Finset

namespace Reliability.Causal

noncomputable section

variable {H A : Type} [Fintype H] {n : ℕ}

/-- The first j choices, with a fixed continuation. -/
def initial (a : A) (j : ℕ) (w : Fin n → A) : Fin n → A :=
  fun i ↦ if i.val < j then w i else a

theorem initial_initial (a : A) {i j : ℕ} (h : i ≤ j) (w : Fin n → A) :
    initial a i (initial a j w) = initial a i w := by
  ext x
  by_cases hx : x.val < i
  · simp [initial, hx, lt_of_lt_of_le hx h]
  · simp [initial, hx]

variable [Fintype A] [DecidableEq A]

/-- On the experiment with any fixed word, the mean probability that
the rule chooses a specified prefix through position j depends only
on the inserted Paulis strictly before j. -/
def Predictable (a : A) (q d : H → (Fin n → A) → ℝ) : Prop :=
  ∀ j < n, ∀ u v p, initial a j u = initial a j v →
     (∑ h, (∑ w ∈ univ with initial a (j + 1) w = p, d h w) * q h u) =
      ∑ h, (∑ w ∈ univ with initial a (j + 1) w = p, d h w) * q h v

variable {q d : H → (Fin n → A) → ℝ} {a : A}

theorem extend (hp : Predictable a q d) {j : ℕ} (hj : j < n) :
    (∑ h, ∑ w, d h w * q h (initial a (j + 1) w)) =
      ∑ h, ∑ w, d h w * q h (initial a j w) := by
  let f := initial (n := n) a (j + 1)
  have he (h : H) (i : ℕ) (hi : i ≤ j + 1) :
      (∑ w, d h w * q h (initial a i w)) =
      ∑ p, (∑ w ∈ univ with f w = p, d h w) * q h (initial a i p) := by
    conv_lhs => rw [← sum_fiberwise univ f]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun w hw ↦ ?_
    rw [← (mem_filter.mp hw).2, initial_initial a hi w]
  simp_rw [fun h ↦ he h (j + 1) le_rfl, fun h ↦ he h j (Nat.le_succ j)]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun p _ ↦ hp j hj _ _ p (by simp [initial_initial a (Nat.le_succ j),
    initial_initial a le_rfl])

/-- Total mass for a causally selected distribution on words. -/
theorem mass (hp : Predictable a q d) (hd : ∀ h, ∑ w, d h w = 1)
    {k : ℝ} (hq : ∀ w, ∑ h, q h w = k) :
    (∑ h, ∑ w, d h w * q h w) = k := by
  have he (j : ℕ) (hj : j ≤ n) :
      (∑ h, ∑ w, d h w * q h (initial a j w)) = k := by
    induction j with
    | zero =>
      have hz (w : Fin n → A) : initial a 0 w = fun _ ↦ a := by ext i; simp [initial]
      simp_rw [hz, ← sum_mul, hd, one_mul]
      exact hq _
    | succ j ih =>
      rw [extend hp hj, ih (by omega)]
  have hn (w : Fin n → A) : initial a n w = w := by
    ext i
    simp [initial, i.isLt]
  simpa only [hn] using he n le_rfl


variable {K W : Type} [Fintype W] [DecidableEq W]

/-- A set of binary insertions on the crossing wires of one history.
The label can name a whole word of insertions in the full circuit. -/
structure Cut (C : W → Matrix K K ℂ) (D : ℕ) where
  bits : ℕ
  label : (Fin bits → F2) → W
  coeff : (Fin bits → F2) → Matrix K K ℂ
  other : ℕ
  rank_le (x) : (coeff x).rank ≤ other
  size : other * 2 ^ bits ≤ D
  expand (z) : C (label z) = ∑ x, PhaseCut.sign z x • coeff x

variable {C : W → Matrix K K ℂ} {D : ℕ}

namespace Cut

/-- Count a word each time it occurs in the phase expansion. -/
def count (c : Cut C D) (w : W) : ℝ :=
  ∑ z, if c.label z = w then (1 : ℝ) else 0

def law (c : Cut C D) (w : W) : ℝ := c.count w / 2 ^ c.bits

theorem count_sum (c : Cut C D) (f : W → ℝ) :
    (∑ w, c.count w * f w) = ∑ z, f (c.label z) := by
  simp only [count, sum_mul]
  rw [sum_comm]
  simp

theorem law_sum (c : Cut C D) : ∑ w, c.law w = 1 := by
  have hc := count_sum c (fun _ ↦ 1)
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hc
  simp only [law, ← sum_div, hc, div_self (by positivity : (2 : ℝ) ^ c.bits ≠ 0)]

theorem estimate [Fintype K] (c : Cut C D) :
    ∑ w, c.count w * Complex.normSq (C w).trace ≤
      D * ∑ w, c.law w * hsNormSq (C w) := by
  have he := PhaseCut.one_transcript PhaseCut.orthogonal_sign c.coeff c.rank_le
  have hs : (c.other : ℝ) * 2 ^ c.bits ≤ D := by exact_mod_cast c.size
  simp only [law, div_mul_eq_mul_div, ← sum_div]
  rw [c.count_sum (fun w ↦ Complex.normSq (C w).trace), c.count_sum (fun w ↦ hsNormSq (C w))]
  simp_rw [c.expand]
  refine he.trans ?_
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ c.bits), mul_right_comm]
  exact mul_le_mul_of_nonneg_right hs (sum_nonneg fun _ _ ↦ hsNormSq_nonneg _)

end Cut

variable [Fintype K] [DecidableEq K]
variable (B : H → (Fin n → A) → Matrix K K ℂ)

/-- Summation over a variable set of crossing wires. Trace preservation
is required for fixed insertion words. The cuts need not have equal sizes. -/
theorem sum_count (c : ∀ h, Cut (B h) D)
    (htp : ∀ w, (KrausFamily.mk H (fun h ↦ B h w)).IsTP)
    (hp : Predictable a (fun h w ↦ hsNormSq (B h w)) (fun h ↦ (c h).law)) :
    ∑ h, ∑ w, (c h).count w * Complex.normSq (B h w).trace ≤
      (D : ℝ) * Fintype.card K := by
  have he := mass hp (fun h ↦ (c h).law_sum) (k := (Fintype.card K : ℝ))
    (fun w ↦ sum_hsNormSq_op (htp w))
  refine (sum_le_sum (s := univ) (fun h _ ↦ (c h).estimate)).trans_eq ?_
  rw [← mul_sum, he]

variable {Ω : Type} [Fintype Ω]

/-- Average the trace inequality over the coins choosing the available words.
The weight may be any lower bound for the mean number of occurrences.
After division by the square of the input dimension, the left side is
a sum of contributions to entanglement fidelity. -/
theorem average (c : Ω → ∀ h, Cut (B h) D)
    (htp : ∀ w, (KrausFamily.mk H (fun h ↦ B h w)).IsTP)
    (hp : ∀ o, Predictable a (fun h w ↦ hsNormSq (B h w)) (fun h ↦ (c o h).law))
    (p : Ω → ℝ) (hp₀ : ∀ o, 0 ≤ p o) (hp₁ : ∑ o, p o = 1)
    (weight : H → (Fin n → A) → ℝ)
    (hw : ∀ h w, weight h w ≤ ∑ o, p o * (c o h).count w) :
    ∑ h, ∑ w, weight h w * Complex.normSq (B h w).trace ≤
      (D : ℝ) * Fintype.card K := by
  calc
    _ ≤ ∑ h, ∑ w, (∑ o, p o * (c o h).count w) * Complex.normSq (B h w).trace :=
      sum_le_sum fun h _ ↦ sum_le_sum fun w _ ↦
        mul_le_mul_of_nonneg_right (hw h w) (Complex.normSq_nonneg _)
    _ = ∑ o, p o * ∑ h, ∑ w, (c o h).count w * Complex.normSq (B h w).trace := by
      simp only [sum_mul, mul_sum, mul_assoc]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ o, p o * ((D : ℝ) * Fintype.card K) :=
      sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (sum_count B (c o) htp (hp o)) (hp₀ o)
    _ = _ := by rw [← sum_mul, hp₁, one_mul]

end

end Reliability.Causal
