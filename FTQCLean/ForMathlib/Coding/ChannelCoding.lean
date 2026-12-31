/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ChannelConverse

/-!
# The channel coding theorem: achievability

For a discrete memoryless channel `W : α → β → ℝ` and an input distribution `P`, every rate below
`I(P; W)` is achievable: block codes of length `n` with `K ≤ exp (n (I(P; W) - 2δ))` messages
have average error probability at most `V / (n δ²) + exp (-n δ)`. Here `V` is the variance of the
information density `log (W(a, b) / (P W)(b))` under `P(a) W(a, b)`.

Together with `DiscreteEntropy.weak_converse` this identifies the capacity of a discrete
memoryless channel as `max_P I(P; W)`.

**One-shot bound (random coding with a threshold decoder).** Draw the codewords independently
from `P`. On receiving `y`, the decoder outputs a message `m` whose codeword `x` passes the test
`e^θ (P W)(y) < W(x, y)`. It errs only if the sent codeword fails the test or another codeword
passes it. A fixed codeword `x'` passes for an output `y` drawn independently of `x'` with
probability at most `e^{-θ}`, because `(P W)(y) < e^{-θ} W(x', y)` on the passing set. Averaging
over codebooks gives

`E[Pₑ] ≤ Pr_{P W}[test fails] + (K - 1) e^{-θ}`,

so some codebook does at least this well (`DiscreteEntropy.exists_code_oneShot`).

**Many uses.** For the product channel the test is `∑ᵢ L(xᵢ, yᵢ) > θ`, where `L` is the
information density. Its mean is `n I(P; W)` and its variance `n V`, so Chebyshev bounds the first
term by `V / (n δ²)` for `θ = n (I - δ)` (`DiscreteEntropy.iid_chebyshev`).

## Main results

* `DiscreteEntropy.sum_iid_mul_one`, `DiscreteEntropy.sum_iid_mul_two`: marginals of i.i.d. laws.
* `DiscreteEntropy.iid_chebyshev`: Chebyshev's inequality for i.i.d. sums.
* `DiscreteEntropy.exists_code_oneShot`: the one-shot random coding bound.
* `DiscreteEntropy.exists_code`: the channel coding theorem with explicit error bound.

## References

* C. E. Shannon, *A mathematical theory of communication*, Bell Syst. Tech. J. 27 (1948).
* A. Feinstein, *A new basic theorem of information theory*, IRE Trans. Inf. Theory 4 (1954).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, §7.7.
-/

open Finset Real

namespace DiscreteEntropy

section IID

variable {M γ : Type*} [Fintype M] [DecidableEq M] [Fintype γ] {r : γ → ℝ}

/-- The i.i.d. law: `c` has probability `∏ⱼ r (c j)`. -/
def iid (r : γ → ℝ) (c : M → γ) : ℝ := ∏ j, r (c j)

omit [DecidableEq M] [Fintype γ] in
theorem iid_nonneg (hr0 : ∀ a, 0 ≤ r a) (c : M → γ) : 0 ≤ iid r c :=
  prod_nonneg fun _ _ => hr0 _

omit [DecidableEq M] [Fintype γ] in
theorem iid_pos (hr0 : ∀ a, 0 < r a) (c : M → γ) : 0 < iid r c :=
  prod_pos fun _ _ => hr0 _

/-- Integrating a product function against an i.i.d. law factorizes. -/
theorem sum_iid_mul_prod (r : γ → ℝ) (F : M → γ → ℝ) :
    ∑ c, iid r c * ∏ j, F j (c j) = ∏ j, ∑ a, r a * F j a := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun c _ => by rw [iid, ← prod_mul_distrib]

theorem sum_iid (hr1 : ∑ a, r a = 1) : ∑ c : M → γ, iid r c = 1 := by
  change ∑ c : M → γ, ∏ j, r (c j) = 1
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun _ _ => hr1

theorem sum_iid_mul_ind [DecidableEq γ] (hr1 : ∑ a, r a = 1) (S : Finset M) (x : M → γ) :
    ∑ c, iid r c * ∏ j ∈ S, (if c j = x j then (1 : ℝ) else 0) = ∏ j ∈ S, r (x j) := by
  set Q : M → γ → ℝ := fun j b => r b * if j ∈ S then (if b = x j then 1 else 0) else 1 with hQ
  have h1 : ∀ c : M → γ,
      iid r c * ∏ j ∈ S, (if c j = x j then (1 : ℝ) else 0) = ∏ j, Q j (c j) := by
    intro c
    simp only [hQ, prod_mul_distrib, iid]
    rw [Fintype.prod_ite_mem]
  have h2 : ∀ j, ∑ b, Q j b = if j ∈ S then r (x j) else 1 := by
    intro j
    by_cases hj : j ∈ S
    · simp [hQ, hj]
    · simp [hQ, hj, hr1]
  rw [sum_congr rfl fun c _ => h1 c, ← Fintype.prod_sum]
  simp only [h2]
  rw [Fintype.prod_ite_mem]

/-- The law of one coordinate. -/
theorem sum_iid_mul_one (hr1 : ∑ a, r a = 1) (m : M) (G : γ → ℝ) :
    ∑ c, iid r c * G (c m) = ∑ a, r a * G a := by
  classical
  have h : ∀ c : M → γ, iid r c * G (c m) =
      ∑ a, G a * (iid r c * ∏ j ∈ {m}, if c j = (fun _ => a) j then (1 : ℝ) else 0) := by
    intro c
    simp only [prod_singleton, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    ring
  rw [sum_congr rfl fun c _ => h c, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum, sum_iid_mul_ind hr1, prod_singleton, mul_comm]

/-- The joint law of two distinct coordinates. -/
theorem sum_iid_mul_two (hr1 : ∑ a, r a = 1) {m m' : M} (hmm : m ≠ m') (G : γ → γ → ℝ) :
    ∑ c, iid r c * G (c m) (c m') = ∑ a, ∑ b, r a * r b * G a b := by
  classical
  have h : ∀ c : M → γ, iid r c * G (c m) (c m') =
      ∑ a, ∑ b, G a b * (iid r c * ∏ j ∈ {m, m'},
        if c j = (fun j => if j = m then a else b) j then (1 : ℝ) else 0) := by
    intro c
    simp only [prod_pair hmm, ↓reduceIte, hmm.symm, mul_ite, mul_one, mul_zero,
      sum_ite_eq, mem_univ]
    ring
  rw [sum_congr rfl fun c _ => h c, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum, sum_iid_mul_ind hr1, prod_pair hmm]
  simp only [↓reduceIte, hmm.symm]
  ring

/-- The variance of an i.i.d. sum is `|M|` times the variance of one term. -/
theorem sum_iid_sq (hr1 : ∑ a, r a = 1) (f : γ → ℝ) :
    ∑ c : M → γ, iid r c * (∑ j, (f (c j) - ∑ a, r a * f a)) ^ 2 =
      Fintype.card M * ∑ a, r a * (f a - ∑ a, r a * f a) ^ 2 := by
  set μ := ∑ a, r a * f a
  have hg0 : ∑ a, r a * (f a - μ) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hr1, one_mul]
    exact sub_self _
  have hjk : ∀ j k : M, ∑ c : M → γ, iid r c * ((f (c j) - μ) * (f (c k) - μ)) =
      if j = k then ∑ a, r a * (f a - μ) ^ 2 else 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      refine (sum_congr rfl fun c _ => ?_).trans (sum_iid_mul_one hr1 j fun a => (f a - μ) ^ 2)
      ring
    · simp only [hjk, ↓reduceIte]
      rw [sum_iid_mul_two hr1 hjk (fun a b => (f a - μ) * (f b - μ))]
      have : ∑ a, ∑ b, r a * r b * ((f a - μ) * (f b - μ)) =
          (∑ a, r a * (f a - μ)) * ∑ b, r b * (f b - μ) := by
        rw [sum_mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      rw [this, hg0, zero_mul]
  calc ∑ c : M → γ, iid r c * (∑ j, (f (c j) - μ)) ^ 2
      = ∑ j, ∑ k, ∑ c : M → γ, iid r c * ((f (c j) - μ) * (f (c k) - μ)) := by
        simp only [sq]
        simp only [sum_mul_sum]
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
    _ = Fintype.card M * ∑ a, r a * (f a - μ) ^ 2 := by
        simp only [hjk, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]

/-- **Chebyshev's inequality** for i.i.d. sums: the probability that `∑ⱼ f (c j)` falls `t` below
its mean is at most `|M| Var(f) / t²`. -/
theorem iid_chebyshev (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) (f : γ → ℝ) {t : ℝ}
    (ht : 0 < t) :
    ∑ c : M → γ, iid r c * (if ∑ j, f (c j) ≤ Fintype.card M * (∑ a, r a * f a) - t then 1 else 0) ≤
      Fintype.card M * (∑ a, r a * (f a - ∑ a, r a * f a) ^ 2) / t ^ 2 := by
  set μ := ∑ a, r a * f a
  rw [← sum_iid_sq hr1 f, sum_div]
  refine sum_le_sum fun c _ => ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (iid_nonneg hr0 c)
  have hsum : ∑ j, (f (c j) - μ) = ∑ j, f (c j) - Fintype.card M * μ := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  split_ifs with h
  · rw [le_div_iff₀ (by positivity), one_mul, hsum]
    have h' : t ≤ -(∑ j, f (c j) - Fintype.card M * μ) := by linarith
    nlinarith
  · positivity

end IID

/-- If a weighted average is at most `B`, some term is at most `B`. -/
theorem exists_le_of_sum_le {ι : Type*} [Fintype ι] {w F : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {B : ℝ} (h : ∑ i, w i * F i ≤ B) : ∃ i, F i ≤ B := by
  by_contra hc
  push Not at hc
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < w i := by
    by_contra h0
    push Not at h0
    have : ∑ i, w i = 0 := sum_eq_zero fun i hi => le_antisymm (h0 i hi) (hw0 i)
    linarith
  have : ∑ i, w i * B < ∑ i, w i * F i :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hc j).le (hw0 j))
      ⟨i, mem_univ _, mul_lt_mul_of_pos_left (hc i) hi⟩
  rw [← sum_mul, hw1, one_mul] at this
  linarith

section OneShot

variable {α β M : Type*} [Fintype α] [Fintype β] [Fintype M] [DecidableEq M]
  {W : α → β → ℝ} {P : α → ℝ}

/-- The average error probability of the encoder `c` and decoder `g` over the channel `W`. -/
noncomputable def avgErr (W : α → β → ℝ) (c : M → α) (g : β → M) : ℝ :=
  (Fintype.card M : ℝ)⁻¹ * ∑ m, ∑ y, W (c m) y * if g y ≠ m then 1 else 0

/-- The threshold test `e^θ (P W)(y) < W(x, y)`. -/
def pass (W : α → β → ℝ) (P : α → ℝ) (θ : ℝ) (x : α) (y : β) : Prop :=
  exp θ * out W P y < W x y

noncomputable instance (θ : ℝ) (x : α) (y : β) : Decidable (pass W P θ x y) := by
  unfold pass
  infer_instance

/-- The threshold decoder: output a message whose codeword passes the test. -/
noncomputable def thrDec (W : α → β → ℝ) (P : α → ℝ) (θ : ℝ) (c : M → α) (m₀ : M) (y : β) : M :=
  open scoped Classical in if h : ∃ m, pass W P θ (c m) y then h.choose else m₀

omit [Fintype β] in
theorem ind_thrDec_le (θ : ℝ) (c : M → α) (m₀ : M) (y : β) (m : M) :
    (if thrDec W P θ c m₀ y ≠ m then (1 : ℝ) else 0) ≤
      (if pass W P θ (c m) y then 0 else 1) +
        ∑ m' ∈ univ.erase m, (if pass W P θ (c m') y then 1 else 0) := by
  have hS : 0 ≤ ∑ m' ∈ univ.erase m, (if pass W P θ (c m') y then (1 : ℝ) else 0) :=
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hL : (if thrDec W P θ c m₀ y ≠ m then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  by_cases hm : pass W P θ (c m) y
  · by_cases hother : ∃ m' ∈ univ.erase m, pass W P θ (c m') y
    · obtain ⟨m', hm', hp⟩ := hother
      have h1 : (1 : ℝ) = if pass W P θ (c m') y then 1 else 0 := by simp [hp]
      have : 1 ≤ ∑ m' ∈ univ.erase m, (if pass W P θ (c m') y then (1 : ℝ) else 0) :=
        h1.le.trans (single_le_sum (f := fun m' => if pass W P θ (c m') y then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hm')
      simp only [hm, ↓reduceIte, zero_add]
      linarith
    · push Not at hother
      have hex : ∃ m, pass W P θ (c m) y := ⟨m, hm⟩
      have hdec : thrDec W P θ c m₀ y = m := by
        unfold thrDec
        split_ifs
        by_contra hne
        exact hother _ (mem_erase.2 ⟨hne, mem_univ _⟩) hex.choose_spec
      simp only [hdec, ne_eq, not_true_eq_false, ↓reduceIte, hm]
      convert hS using 1
      simp
  · simp only [hm, ↓reduceIte]
    convert add_le_add hL hS using 1
    simp

/-- **One-shot random coding bound.** Some code with message set `M` has average error at most
`Pr_{P W}[e^θ (P W)(y) ≥ W(x, y)] + (|M| - 1) e^{-θ}`. -/
theorem exists_code_oneShot (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1)
    (hP0 : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) (θ : ℝ) [Nonempty M] :
    ∃ c : M → α, ∃ g : β → M, avgErr W c g ≤
      ∑ x, P x * ∑ y, W x y * (if pass W P θ x y then 0 else 1) +
        (Fintype.card M - 1) * exp (-θ) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  set ε₁ := ∑ x, P x * ∑ y, W x y * (if pass W P θ x y then 0 else 1) with hε₁
  have hcard : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set T1 : M → (M → α) → ℝ := fun m c => ∑ y, W (c m) y * (if pass W P θ (c m) y then 0 else 1)
  set T2 : M → M → (M → α) → ℝ := fun m m' c =>
    ∑ y, W (c m) y * (if pass W P θ (c m') y then 1 else 0)
  have hT1 : ∀ m, ∑ c : M → α, iid P c * T1 m c = ε₁ := fun m =>
    sum_iid_mul_one hP1 m (fun x => ∑ y, W x y * (if pass W P θ x y then 0 else 1))
  have hT2 : ∀ m m', m ≠ m' → ∑ c : M → α, iid P c * T2 m m' c ≤ exp (-θ) := by
    intro m m' hmm
    rw [sum_iid_mul_two hP1 hmm (fun a b => ∑ y, W a y * (if pass W P θ b y then 1 else 0))]
    have : ∑ a, ∑ b, P a * P b * ∑ y, W a y * (if pass W P θ b y then 1 else 0) =
        ∑ b, P b * ∑ y, out W P y * (if pass W P θ b y then 1 else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      simp only [out, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun a _ => by ring
    rw [this]
    calc ∑ b, P b * ∑ y, out W P y * (if pass W P θ b y then 1 else 0)
        ≤ ∑ b, P b * ∑ y, exp (-θ) * W b y := by
          refine sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (hP0 b)
          split_ifs with h
          · rw [mul_one, exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos θ)]
            unfold pass at h
            linarith
          · rw [mul_zero]
            exact mul_nonneg (exp_pos _).le (hW0 b y)
      _ = exp (-θ) := by simp only [← mul_sum, hW1, mul_one, ← sum_mul, hP1, one_mul]
  -- the error of each codebook is bounded by a sum of the two kinds of terms
  have hstep : ∀ c : M → α, avgErr W c (thrDec W P θ c m₀) ≤
      (Fintype.card M : ℝ)⁻¹ * ∑ m, (T1 m c + ∑ m' ∈ univ.erase m, T2 m m' c) := by
    intro c
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_) (inv_nonneg.2 (Nat.cast_nonneg _))
    have : T1 m c + ∑ m' ∈ univ.erase m, T2 m m' c = ∑ y, W (c m) y *
        ((if pass W P θ (c m) y then 0 else 1) +
          ∑ m' ∈ univ.erase m, (if pass W P θ (c m') y then 1 else 0)) := by
      simp only [T1, T2, mul_add, sum_add_distrib, mul_sum]
      congr 1
      exact sum_comm
    rw [this]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ind_thrDec_le θ c m₀ y m) (hW0 _ _)
  have havg : ∑ c : M → α, iid P c * avgErr W c (thrDec W P θ c m₀) ≤
      ε₁ + (Fintype.card M - 1) * exp (-θ) := by
    calc ∑ c : M → α, iid P c * avgErr W c (thrDec W P θ c m₀)
        ≤ ∑ c : M → α, iid P c * ((Fintype.card M : ℝ)⁻¹ *
            ∑ m, (T1 m c + ∑ m' ∈ univ.erase m, T2 m m' c)) :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hstep c) (iid_nonneg hP0 c)
      _ = (Fintype.card M : ℝ)⁻¹ * ∑ m, (∑ c : M → α, iid P c * T1 m c +
            ∑ m' ∈ univ.erase m, ∑ c : M → α, iid P c * T2 m m' c) := by
          have e1 : ∀ c : M → α, iid P c * ((Fintype.card M : ℝ)⁻¹ *
              ∑ m, (T1 m c + ∑ m' ∈ univ.erase m, T2 m m' c)) = (Fintype.card M : ℝ)⁻¹ *
              ∑ m, (iid P c * T1 m c + ∑ m' ∈ univ.erase m, iid P c * T2 m m' c) := fun c => by
            rw [mul_left_comm, mul_sum]
            simp only [mul_add, mul_sum]
          rw [sum_congr rfl fun c _ => e1 c, ← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun m _ => ?_
          rw [sum_add_distrib]
          congr 1
          rw [sum_comm]
      _ ≤ (Fintype.card M : ℝ)⁻¹ * ∑ _m : M, (ε₁ + ∑ _m' ∈ univ.erase _m, exp (-θ)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_)
            (inv_nonneg.2 (Nat.cast_nonneg _))
          rw [hT1 m]
          exact add_le_add le_rfl (sum_le_sum fun m' hm' =>
            hT2 m m' (ne_of_mem_erase hm').symm)
      _ = ε₁ + (Fintype.card M - 1) * exp (-θ) := by
          simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
          have h1 : 1 ≤ Fintype.card M := Fintype.card_pos
          rw [Nat.cast_sub h1, Nat.cast_one]
          field_simp
  obtain ⟨c, hc⟩ := exists_le_of_sum_le (iid_nonneg hP0) (sum_iid hP1) havg
  exact ⟨c, thrDec W P θ c m₀, hc⟩

end OneShot

section Block

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]
  {W : α → β → ℝ} {P : α → ℝ}

/-- The channel `W` used `|ι|` times independently. -/
def blockW (W : α → β → ℝ) (x : ι → α) (y : ι → β) : ℝ := ∏ i, W (x i) (y i)

/-- The information density `log (W(a, b) / (P W)(b))`. -/
noncomputable def dens (W : α → β → ℝ) (P : α → ℝ) (a : α) (b : β) : ℝ :=
  log (W a b) - log (out W P b)

/-- The variance of the information density under `P(a) W(a, b)`. -/
noncomputable def varDens (W : α → β → ℝ) (P : α → ℝ) : ℝ :=
  ∑ z : α × β, P z.1 * W z.1 z.2 * (dens W P z.1 z.2 - info W P) ^ 2

omit [Fintype α] [Fintype β] [DecidableEq ι] in
theorem blockW_nonneg (hW0 : ∀ a b, 0 ≤ W a b) (x : ι → α) (y : ι → β) : 0 ≤ blockW W x y :=
  prod_nonneg fun _ _ => hW0 _ _

omit [Fintype β] in
theorem out_blockW (y : ι → β) : out (blockW W) (iid P) y = ∏ i, out W P (y i) := by
  simp only [out, blockW, iid, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => P a * W a (y i))).symm

omit [DecidableEq ι] in
/-- The mean of the information density is the mutual information. -/
theorem sum_dens (W : α → β → ℝ) (P : α → ℝ) :
    ∑ z : α × β, P z.1 * W z.1 z.2 * dens W P z.1 z.2 = info W P := by
  rw [Fintype.sum_prod_type]
  simp only [dens, info, H, negMulLog, out, mul_sub, sum_sub_distrib]
  have h1 : ∑ a, ∑ b, P a * W a b * log (W a b) = -∑ a, P a * ∑ b, -W a b * log (W a b) := by
    simp only [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have h2 : ∑ a, ∑ b, P a * W a b * log (∑ a, P a * W a b) =
      -∑ b, -(∑ a, P a * W a b) * log (∑ a, P a * W a b) := by
    rw [sum_comm]
    simp only [neg_mul, sum_mul, sum_neg_distrib, neg_neg]
  rw [h1, h2]
  ring

omit [Fintype β] in
/-- On the support, the threshold test compares `θ` with the information density of the blocks. -/
theorem pass_blockW_iff (hW0 : ∀ a b, 0 ≤ W a b) (hP0 : ∀ a, 0 ≤ P a) (θ : ℝ) {x : ι → α}
    {y : ι → β} (h : 0 < iid P x * blockW W x y) :
    pass (blockW W) (iid P) θ x y ↔ θ < ∑ i, dens W P (x i) (y i) := by
  have hpos : ∀ i, 0 < P (x i) ∧ 0 < W (x i) (y i) := by
    intro i
    by_contra hc
    have : P (x i) * W (x i) (y i) = 0 := by
      rcases not_and_or.1 hc with hc | hc
      · rw [le_antisymm (not_lt.1 hc) (hP0 _), zero_mul]
      · rw [le_antisymm (not_lt.1 hc) (hW0 _ _), mul_zero]
    have h0 : iid P x * blockW W x y = 0 := by
      rw [iid, blockW, ← prod_mul_distrib]
      exact prod_eq_zero (mem_univ i) this
    linarith
  have hout : ∀ i, 0 < out W P (y i) := fun i =>
    lt_of_lt_of_le (mul_pos (hpos i).1 (hpos i).2)
      (single_le_sum (f := fun a => P a * W a (y i))
        (fun a _ => mul_nonneg (hP0 a) (hW0 a _)) (mem_univ (x i)))
  have hb : 0 < blockW W x y := prod_pos fun i _ => (hpos i).2
  have ho : 0 < ∏ i, out W P (y i) := prod_pos fun i _ => hout i
  rw [pass, out_blockW, ← log_lt_log_iff (mul_pos (exp_pos θ) ho) hb,
    log_mul (exp_pos θ).ne' ho.ne', log_exp, blockW, log_prod (fun i _ => (hpos i).2.ne'),
    log_prod (fun i _ => (hout i).ne')]
  simp only [dens, sum_sub_distrib]
  exact lt_sub_iff_add_lt.symm

omit [Fintype β] in
/-- On the support, failing the threshold test means a small information density. -/
theorem ind_not_pass_le (hW0 : ∀ a b, 0 ≤ W a b) (hP0 : ∀ a, 0 ≤ P a) (θ : ℝ) (x : ι → α)
    (y : ι → β) :
    iid P x * blockW W x y * (if pass (blockW W) (iid P) θ x y then 0 else 1) ≤
      iid P x * blockW W x y * (if ∑ i, dens W P (x i) (y i) ≤ θ then 1 else 0) := by
  have hw0 : 0 ≤ iid P x * blockW W x y := mul_nonneg (iid_nonneg hP0 x) (blockW_nonneg hW0 x y)
  rcases hw0.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ hw0
  simp only [pass_blockW_iff hW0 hP0 θ h, ← not_lt, ite_not]
  exact lt_irrefl _

omit [Fintype α] in
/-- The error of a block code, written as an average over messages. -/
theorem err_joint_eq {M : Type*} [Fintype M] [DecidableEq M] (f : M → ι → α)
    (g : (ι → β) → M) : err (joint W f) g = avgErr (blockW W) f g := by
  rw [err, avgErr, sum_filter, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [joint, blockW, ne_eq, eq_comm (a := m)]
  split_ifs <;> ring

/-- **The channel coding theorem (achievability).** For `δ > 0` and a message set with
`|M| ≤ exp (n (I(P; W) - 2δ))`, where `n = |ι|`, some block code has error probability at most
`V / (n δ²) + exp (-n δ)`, with `V` the variance of the information density. -/
theorem exists_code (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1) (hP0 : ∀ a, 0 ≤ P a)
    (hP1 : ∑ a, P a = 1) {δ : ℝ} (hδ : 0 < δ) (hn : 0 < Fintype.card ι) {M : Type*}
    [Fintype M] [DecidableEq M] [Nonempty M]
    (hM : (Fintype.card M : ℝ) ≤ exp (Fintype.card ι * (info W P - 2 * δ))) :
    ∃ f : M → ι → α, ∃ g : (ι → β) → M,
      err (joint W f) g ≤ varDens W P / (Fintype.card ι * δ ^ 2) +
        exp (-(Fintype.card ι * δ)) := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn0 : 0 < n := by rw [hn_def]; exact_mod_cast hn
  set θ := n * (info W P - δ) with hθ
  obtain ⟨c, g, hc⟩ := exists_code_oneShot (W := blockW (ι := ι) W) (P := iid (M := ι) P) (M := M)
    (fun x y => blockW_nonneg hW0 x y) (fun x => sum_prod_channel hW1 x)
    (fun x => iid_nonneg hP0 x) (sum_iid hP1) θ
  refine ⟨c, g, ?_⟩
  rw [err_joint_eq]
  refine hc.trans (add_le_add ?_ ?_)
  · -- the atypical event
    set r : α × β → ℝ := fun z => P z.1 * W z.1 z.2 with hr
    have hr0 : ∀ z, 0 ≤ r z := fun z => mul_nonneg (hP0 _) (hW0 _ _)
    have hr1 : ∑ z, r z = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [hr, ← mul_sum, hW1, mul_one, hP1]
    have hμ : ∑ z, r z * dens W P z.1 z.2 = info W P := sum_dens W P
    calc ∑ x, iid P x * ∑ y, blockW W x y * (if pass (blockW W) (iid P) θ x y then 0 else 1)
        ≤ ∑ x, ∑ y, iid P x * blockW W x y *
            (if ∑ i, dens W P (x i) (y i) ≤ θ then 1 else 0) := by
          refine sum_le_sum fun x _ => ?_
          rw [mul_sum]
          refine sum_le_sum fun y _ => ?_
          rw [← mul_assoc]
          exact ind_not_pass_le hW0 hP0 θ x y
      _ = ∑ z : ι → α × β, iid r z *
            (if ∑ i, dens W P (z i).1 (z i).2 ≤ n * (∑ z, r z * dens W P z.1 z.2) - n * δ
              then 1 else 0) := by
          rw [← Fintype.sum_prod_type',
            ← (Equiv.arrowProdEquivProdArrow ι (fun _ => α) (fun _ => β)).sum_comp]
          refine sum_congr rfl fun z _ => ?_
          simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, iid, blockW, hr,
            prod_mul_distrib, sum_dens, hθ]
          congr 2
          ring_nf
      _ ≤ n * (∑ z, r z * (dens W P z.1 z.2 - ∑ z, r z * dens W P z.1 z.2) ^ 2) /
            (n * δ) ^ 2 :=
          iid_chebyshev hr0 hr1 (fun z => dens W P z.1 z.2) (mul_pos hn0 hδ)
      _ = varDens W P / (n * δ ^ 2) := by
          rw [hμ, varDens]
          field_simp
          rfl
  · -- the confusion with other codewords
    have h1 : (Fintype.card M : ℝ) - 1 ≤ exp (n * (info W P - 2 * δ)) := by linarith
    calc ((Fintype.card M : ℝ) - 1) * exp (-θ)
        ≤ exp (n * (info W P - 2 * δ)) * exp (-θ) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = exp (-(n * δ)) := by
          rw [← exp_add, hθ]
          congr 1
          ring

end Block

end DiscreteEntropy
