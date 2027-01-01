/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.FiniteWeight
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two-state automata with two neighbours forget their initial state

A site of `ℤ` has a state in `Bool`. In every step the site `i` gets the state `true` with
probability `p a b`, where `a` and `b` are the states of the sites `i` and `i + 1`, independently
for all sites. It is an old question whether such an automaton forgets its initial state if all four
probabilities are strictly between `0` and `1` (positive rates). For `p false true = p true false`
A. Toom, N. Vasilyev, O. Stavskaya, L. Mityushin, G. Kurdyumov and S. Pirogov (Stochastic Cellular
Systems, 1990) conjectured that it does; we know the conjecture only from the quotation of
M. Gluchowski and G. Menz, arXiv:2312.06935, Section 1. J. Casse, arXiv:2212.02176, says that the
question for all four parameters is open for about 10 % of them.

* `expect p W t f η`: the expectation of `f` after `t` steps from `η`, for a function `f` of the
  sites in the finite set `W`.
* `Forgets p`: for every such `f` the expectations from any two initial states differ by at most
  `K r^t`, `r < 1`, with `K` and `r` independent of the initial states.
* `forgets_of_dual`: a criterion in the manner of Leontovitch and Vaserstein: if in a suitable basis
  `1, χ` the coefficients of the update have absolute sum less than `1`, the automaton forgets.
* `forgets_of_monotone`: monotone automata with positive noise forget, also for
  `p false true ≠ p true false`.
* `forgets_of_additive`: **for `p false true = p true false` and positive rates the automaton
  forgets if `p false false ≤ p true true`**, with no lower bound on the noise. This is half of the
  conjecture.

## Limits

The case `p true true < p false false` is not settled. There `forgets_of_dual` still applies to a
part of the parameters, but not to all: for example not near `p true true = 0`,
`p false true = p true false = 1` with `p false false` in between. The method is the known one.
L. Gray (1987) is quoted in arXiv:2306.13226 for the ergodicity of all monotone two-state
nearest-neighbour rules in one dimension, so `forgets_of_monotone` is a simple proof of a known
case. We did not find the region of `forgets_of_additive` stated, but we have not seen the book of
1990, which has partial results.
-/

open Finset

namespace SimpleAutomaton

/-- A state of the sites in `W`, extended by `false`. -/
def extend (W : Finset ℤ) (σ : W → Bool) : ℤ → Bool := fun i =>
  if h : i ∈ W then σ ⟨i, h⟩ else false

/-- **One step**: the expectation of `f`, a function of the sites in `W`, after one step from
`η`. -/
def step (p : Bool → Bool → ℝ) (W : Finset ℤ) (f : (ℤ → Bool) → ℝ) (η : ℤ → Bool) : ℝ :=
  ∑ σ : W → Bool, (∏ i : W, bernoulliWeight (p (η i) (η (i + 1))) (σ i)) * f (extend W σ)

/-- The sites that influence the sites in `W` in one step. -/
def cone (W : Finset ℤ) : Finset ℤ := W ∪ W.image (· + 1)

/-- **The expectation of `f` after `t` steps** from `η`, for a function `f` of the sites in `W`. -/
def expect (p : Bool → Bool → ℝ) : Finset ℤ → ℕ → ((ℤ → Bool) → ℝ) → (ℤ → Bool) → ℝ
  | _, 0, f => f
  | W, t + 1, f => expect p (cone W) t (step p W f)

/-- The function depends only on the sites in `W`. -/
def DependsOn (W : Finset ℤ) (f : (ℤ → Bool) → ℝ) : Prop :=
  ∀ η η' : ℤ → Bool, (∀ i ∈ W, η i = η' i) → f η = f η'

/-- **The automaton forgets its initial state**, exponentially fast and uniformly. -/
def Forgets (p : Bool → Bool → ℝ) : Prop :=
  ∃ r < 1, 0 ≤ r ∧ ∀ (W : Finset ℤ) (f : (ℤ → Bool) → ℝ), DependsOn W f →
    ∃ K, ∀ t η η', |expect p W t f η - expect p W t f η'| ≤ K * r ^ t

/-! ### Combinations of products -/

variable {χ : Bool → ℝ}

/-- `f` is a combination of products of `χ (η i)`, `i ∈ S ⊆ W`, with absolute sum of the
coefficients at most `c`. -/
def Rep (χ : Bool → ℝ) (W : Finset ℤ) (c : ℝ) (f : (ℤ → Bool) → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ) (S : ι → Finset ℤ), (∀ k, S k ⊆ W) ∧
    (∀ η, f η = ∑ k, a k * ∏ i ∈ S k, χ (η i)) ∧ ∑ k, |a k| ≤ c

variable {W W' : Finset ℤ} {c c' : ℝ} {f g : (ℤ → Bool) → ℝ}

theorem Rep.mono (h : Rep χ W c f) (hW : W ⊆ W') (hc : c ≤ c') : Rep χ W' c' f := by
  obtain ⟨ι, _, a, S, h1, h2, h3⟩ := h
  exact ⟨ι, inferInstance, a, S, fun k => (h1 k).trans hW, h2, h3.trans hc⟩

theorem rep_prod {S : Finset ℤ} (h : S ⊆ W) : Rep χ W 1 fun η => ∏ i ∈ S, χ (η i) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => S, fun _ => h, fun _ => by simp, by simp⟩

/-- Combinations of combinations. -/
theorem rep_sum {κ : Type} [Fintype κ] {b : κ → ℝ} {F : κ → (ℤ → Bool) → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ k, Rep χ W d (F k)) (hb : ∑ k, |b k| ≤ c) :
    Rep χ W (c * d) fun η => ∑ k, b k * F k η := by
  choose ι hι a S h1 h2 h3 using h
  refine ⟨Σ k, ι k, inferInstance, fun x => b x.1 * a x.1 x.2, fun x => S x.1 x.2,
    fun x => h1 _ _, fun η => ?_, ?_⟩
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun k _ => ?_
    rw [h2, mul_sum]
    exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  · rw [Fintype.sum_sigma]
    calc ∑ k, ∑ j, |b k * a k j| = ∑ k, |b k| * ∑ j, |a k j| := by
          refine sum_congr rfl fun k _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ k, |b k| * d := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h3 k) (abs_nonneg _)
      _ ≤ c * d := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hb hd

/-- The basis `1, χ`: `χ` is bounded by `1`, takes two values, and its square is a combination of
`1` and `χ` with absolute sum of the coefficients at most `1`. -/
structure IsBasis (χ : Bool → ℝ) : Prop where
  bound : ∀ s, |χ s| ≤ 1
  ne : χ false ≠ χ true
  sq : ∃ α β : ℝ, |α| + |β| ≤ 1 ∧ ∀ s, χ s * χ s = α * χ s + β

theorem rep_prod_mul (hχ : IsBasis χ) {S : Finset ℤ} (hS : S ⊆ W) (T : Finset ℤ) (hT : T ⊆ W) :
    Rep χ W 1 fun η => (∏ i ∈ S, χ (η i)) * ∏ i ∈ T, χ (η i) := by
  obtain ⟨α, β, hαβ, hsq⟩ := hχ.sq
  induction T using Finset.induction_on generalizing S with
  | empty => simpa using rep_prod hS
  | insert j T hj ih =>
    have hT' : T ⊆ W := (subset_insert j T).trans hT
    have hjW : j ∈ W := hT (mem_insert_self j T)
    by_cases h : j ∈ S
    · have h1 := rep_sum (b := ![α, β]) (c := 1) zero_le_one
        (F := ![fun η => (∏ i ∈ S, χ (η i)) * ∏ i ∈ T, χ (η i),
          fun η => (∏ i ∈ S.erase j, χ (η i)) * ∏ i ∈ T, χ (η i)]) (χ := χ) (W := W)
        (fun k => by
          fin_cases k
          · exact ih hS hT'
          · exact ih ((erase_subset j S).trans hS) hT')
        (by simpa [Fin.sum_univ_two] using hαβ)
      rw [mul_one] at h1
      have e : (fun η : ℤ → Bool => (∏ i ∈ S, χ (η i)) * ∏ i ∈ insert j T, χ (η i)) =
          fun η => ∑ k : Fin 2, (![α, β] : Fin 2 → ℝ) k *
            (![fun η => (∏ i ∈ S, χ (η i)) * ∏ i ∈ T, χ (η i),
              fun η => (∏ i ∈ S.erase j, χ (η i)) * ∏ i ∈ T, χ (η i)] :
                Fin 2 → (ℤ → Bool) → ℝ) k η := by
        funext η
        rw [Fin.sum_univ_two, prod_insert hj]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← mul_prod_erase S (fun i => χ (η i)) h]
        linear_combination (∏ i ∈ S.erase j, χ (η i)) * (∏ i ∈ T, χ (η i)) * hsq (η j)
      rw [e]; exact h1
    · have h1 := ih (insert_subset hjW hS) hT'
      have e : (fun η : ℤ → Bool => (∏ i ∈ S, χ (η i)) * ∏ i ∈ insert j T, χ (η i)) =
          fun η => (∏ i ∈ insert j S, χ (η i)) * ∏ i ∈ T, χ (η i) := by
        funext η
        rw [prod_insert hj, prod_insert h]; ring
      rw [e]; exact h1

theorem Rep.mul (hχ : IsBasis χ) (hf : Rep χ W c f) (hg : Rep χ W c' g) :
    Rep χ W (c * c') fun η => f η * g η := by
  obtain ⟨ι, _, a, S, h1, h2, h3⟩ := hf
  obtain ⟨κ, _, b, T, k1, k2, k3⟩ := hg
  have h4 := rep_sum (b := fun x : ι × κ => a x.1 * b x.2) (c := c * c') zero_le_one
    (fun x : ι × κ => rep_prod_mul hχ (h1 x.1) (T x.2) (k1 x.2)) (by
      rw [Fintype.sum_prod_type]
      calc ∑ i, ∑ j, |a i * b j| = (∑ i, |a i|) * ∑ j, |b j| := by
            rw [sum_mul_sum]
            exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ c * c' := mul_le_mul h3 k3 (sum_nonneg fun _ _ => abs_nonneg _)
            ((sum_nonneg fun _ _ => abs_nonneg _).trans h3))
  rw [mul_one] at h4
  have e : (fun η => f η * g η) = fun η => ∑ x : ι × κ, a x.1 * b x.2 *
      ((∏ i ∈ S x.1, χ (η i)) * ∏ i ∈ T x.2, χ (η i)) := by
    funext η
    rw [h2, k2, sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]; exact h4

/-- Products of combinations. -/
theorem rep_finset_prod (hχ : IsBasis χ) {T : Finset ℤ} {F : ℤ → (ℤ → Bool) → ℝ}
    (h : ∀ i ∈ T, Rep χ W c (F i)) : Rep χ W (c ^ #T) fun η => ∏ i ∈ T, F i η := by
  induction T using Finset.induction_on with
  | empty => simpa using rep_prod (χ := χ) (empty_subset W)
  | insert j T hj ih =>
    have h1 := (h j (mem_insert_self j T)).mul hχ (ih fun i hi => h i (mem_insert_of_mem hi))
    rw [card_insert_of_notMem hj, pow_succ, mul_comm]
    simpa only [prod_insert hj] using h1

/-- **Every function of the sites in `W` is such a combination.** -/
theorem exists_rep (hχ : IsBasis χ) (hf : DependsOn W f) : ∃ c, 0 ≤ c ∧ Rep χ W c f := by
  have hd : χ true - χ false ≠ 0 := sub_ne_zero.2 hχ.ne.symm
  -- the indicator of a state at one site
  let u : Bool → ℝ := fun s => if s then -χ false / (χ true - χ false) else
    χ true / (χ true - χ false)
  let v : Bool → ℝ := fun s => if s then 1 / (χ true - χ false) else -1 / (χ true - χ false)
  have huv : ∀ s s', u s + v s * χ s' = if s' = s then 1 else 0 := by
    intro s s'
    cases s <;> cases s' <;> simp [u, v] <;> field_simp <;> ring
  obtain ⟨m, hm0, hm⟩ : ∃ m, 0 ≤ m ∧ ∀ s, |u s| + |v s| ≤ m :=
    ⟨(|u true| + |v true|) + (|u false| + |v false|), by positivity, fun s => by
      cases s
      · exact le_add_of_nonneg_left (by positivity)
      · exact le_add_of_nonneg_right (by positivity)⟩
  have h1 : ∀ i ∈ W, ∀ s, Rep χ W m fun η => u s + v s * χ (η i) := by
    intro i hi s
    refine ⟨Fin 2, inferInstance, ![u s, v s], ![∅, {i}], ?_, fun η => ?_, ?_⟩
    · intro k; fin_cases k
      · exact empty_subset W
      · exact singleton_subset_iff.2 hi
    · simp [Fin.sum_univ_two]
    · simpa [Fin.sum_univ_two] using hm s
  have h2 := rep_sum (κ := W → Bool) (b := fun σ => f (extend W σ))
    (c := ∑ σ : W → Bool, |f (extend W σ)|) (d := m ^ #W) (by positivity)
    (fun σ => rep_finset_prod hχ fun i hi => h1 i hi (extend W σ i)) le_rfl
  suffices h4 : Rep χ W ((∑ σ : W → Bool, |f (extend W σ)|) * m ^ #W) f from
    ⟨_, mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (pow_nonneg hm0 _), h4⟩
  have e : f = fun η => ∑ σ : W → Bool, f (extend W σ) *
      ∏ i ∈ W, (u (extend W σ i) + v (extend W σ i) * χ (η i)) := by
    funext η
    simp only [huv]
    rw [Fintype.sum_eq_single fun i : W => η i]
    · have h3 : ∀ i ∈ W, extend W (fun i : W => η i) i = η i := fun i hi => dite_eq_left hi
      rw [prod_eq_one fun i hi => by rw [h3 i hi]; exact ite_eq_left rfl, mul_one]
      exact hf _ _ fun i hi => (h3 i hi).symm
    · intro σ hσ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hσ
      rw [prod_eq_zero i.property, mul_zero]
      have h3 : extend W σ i = σ i := dite_eq_left i.property
      rw [h3]
      exact ite_eq_right (Ne.symm hi)
  exact (congrArg (Rep χ W _) e).mpr h2

/-! ### The update of a product -/

/-- The expectation of a product after one step is the product of the expectations. -/
theorem step_prod (p : Bool → Bool → ℝ) (χ : Bool → ℝ) {S : Finset ℤ} (hS : S ⊆ W) :
    step p W (fun η => ∏ i ∈ S, χ (η i)) =
      fun η => ∏ i ∈ S, ∑ s, bernoulliWeight (p (η i) (η (i + 1))) s * χ s := by
  funext η
  unfold step
  have h1 : ∀ σ : W → Bool, (∏ i ∈ S, χ (extend W σ i)) =
      ∏ i : W, if (i : ℤ) ∈ S then χ (σ i) else 1 := by
    intro σ
    have h2 : ∏ i ∈ S, χ (extend W σ i) = ∏ i ∈ W, if i ∈ S then χ (extend W σ i) else 1 := by
      rw [prod_ite_mem, inter_eq_right.2 hS]
    rw [h2, ← prod_coe_sort W]
    refine prod_congr rfl fun i _ => ?_
    have h3 : extend W σ i = σ i := dite_eq_left i.property
    rw [h3]
  simp only [h1, ← prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun (i : W) s =>
    bernoulliWeight (p (η i) (η (i + 1))) s * if (i : ℤ) ∈ S then χ s else 1]
  have h4 : ∀ i : ℤ, (∑ s, bernoulliWeight (p (η i) (η (i + 1))) s * if i ∈ S then χ s else 1) =
      if i ∈ S then ∑ s, bernoulliWeight (p (η i) (η (i + 1))) s * χ s else 1 := by
    intro i
    by_cases h : i ∈ S
    · simp [h]
    · simp [h, bernoulliWeight]
  simp only [h4]
  rw [prod_coe_sort W fun i => if i ∈ S then ∑ s, bernoulliWeight (p (η i) (η (i
      + 1))) s * χ s else 1,
    prod_ite_mem, inter_eq_right.2 hS]

theorem step_sum (p : Bool → Bool → ℝ) (W : Finset ℤ) {ι : Type} [Fintype ι] (a : ι → ℝ)
    (F : ι → (ℤ → Bool) → ℝ) :
    step p W (fun η => ∑ k, a k * F k η) = fun η => ∑ k, a k * step p W (F k) η := by
  funext η
  unfold step
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun σ _ => by ring

theorem step_const_add (p : Bool → Bool → ℝ) (W : Finset ℤ) (k : ℝ) (f : (ℤ → Bool) → ℝ) :
    step p W (fun η => k + f η) = fun η => k + step p W f η := by
  have h1 := step_prod p (fun _ => (1 : ℝ)) (empty_subset W)
  simp only [prod_empty] at h1
  funext η
  have h2 := congrFun h1 η
  unfold step at h2 ⊢
  simp only [mul_add, sum_add_distrib, mul_one] at h2 ⊢
  rw [← sum_mul, h2, one_mul]

theorem expect_const_add (p : Bool → Bool → ℝ) (k : ℝ) (t : ℕ) : ∀ (W : Finset ℤ)
    (f : (ℤ → Bool) → ℝ), expect p W t (fun η => k + f η) = fun η => k + expect p W t f η := by
  induction t with
  | zero => exact fun _ _ => rfl
  | succ t ih =>
    intro W f
    change expect p (cone W) t (step p W fun η => k + f η) = _
    rw [step_const_add, ih]
    rfl

/-- The coefficients of the update of `χ` in the basis `1, χ`. -/
structure Update (p : Bool → Bool → ℝ) (χ : Bool → ℝ) (A B B' C : ℝ) : Prop where
  eq : ∀ a b, ∑ s, bernoulliWeight (p a b) s * χ s = A + B * χ a + B' * χ b + C * (χ a * χ b)

variable {p : Bool → Bool → ℝ} {A B B' C : ℝ}

/-- **One step contracts** the part of a combination that is not constant. -/
theorem rep_step (hχ : IsBasis χ) (hp : Update p χ A B B' C)
    (hN : |A| + |B| + |B'| + |C| ≤ 1) (hf : Rep χ W c f) : ∃ k g,
      Rep χ (cone W) (c * (|A| + |B| + |B'| + |C|)) g ∧ step p W f = fun η => k + g η := by
  set N := |A| + |B| + |B'| + |C| with hNdef
  have hN0 : 0 ≤ N := by positivity
  obtain ⟨ι, _, a, S, h1, h2, h3⟩ := hf
  classical
  -- one site
  have hsite : ∀ i ∈ W, Rep χ (cone W) N fun η => ∑ s, bernoulliWeight (p (η i) (η (i
      + 1))) s * χ s := by
    intro i hi
    have hi1 : i ∈ cone W := mem_union_left _ hi
    have hi2 : i + 1 ∈ cone W := mem_union_right _ (mem_image_of_mem _ hi)
    refine ⟨Fin 4, inferInstance, ![A, B, B', C], ![∅, {i}, {i + 1}, {i, i + 1}], ?_,
      fun η => ?_, ?_⟩
    · intro k; fin_cases k
      · exact empty_subset _
      · exact singleton_subset_iff.2 hi1
      · exact singleton_subset_iff.2 hi2
      · exact insert_subset hi1 (singleton_subset_iff.2 hi2)
    · dsimp only
      rw [hp.eq, Fin.sum_univ_four]
      simp
    · rw [Fin.sum_univ_four]; exact le_of_eq rfl
  let G : ι → (ℤ → Bool) → ℝ := fun k => if S k = ∅ then fun _ => 0 else
    fun η => ∏ i ∈ S k, ∑ s, bernoulliWeight (p (η i) (η (i + 1))) s * χ s
  have hG : ∀ k, Rep χ (cone W) N (G k) := by
    intro k
    by_cases h : S k = ∅
    · simp only [G, h, ite_true]
      exact ⟨Empty, inferInstance, fun _ => 0, fun _ => ∅, fun i => i.elim, fun _ => by simp,
        by simpa using hN0⟩
    · simp only [G, h, ite_false]
      refine (rep_finset_prod hχ fun i hi => hsite i (h1 k hi)).mono Subset.rfl ?_
      calc N ^ #(S k) ≤ N ^ 1 := pow_le_pow_of_le_one hN0 hN
            (card_pos.2 (ne_empty_iff_nonempty.1 h))
        _ = N := pow_one N
  refine ⟨∑ k, if S k = ∅ then a k else 0, _, rep_sum hN0 hG h3, ?_⟩
  have e : f = fun η => ∑ k, a k * ∏ i ∈ S k, χ (η i) := funext h2
  rw [e, step_sum]
  funext η
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [step_prod p χ (h1 k)]
  by_cases h : S k = ∅ <;> simp [G, h]

theorem Rep.abs_le (hχ : IsBasis χ) (hf : Rep χ W c f) (η : ℤ → Bool) : |f η| ≤ c := by
  obtain ⟨ι, _, a, S, -, h2, h3⟩ := hf
  rw [h2]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun k _ => ?_) h3)
  rw [abs_mul, abs_prod]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hχ.bound _)

theorem expect_eq (hχ : IsBasis χ) (hp : Update p χ A B B' C)
    (hN : |A| + |B| + |B'| + |C| ≤ 1) (t : ℕ) : ∀ {W : Finset ℤ} {c : ℝ} {f : (ℤ → Bool) → ℝ},
    Rep χ W c f → ∃ k, ∀ η, |expect p W t f η - k| ≤ c * (|A| + |B| + |B'| + |C|) ^ t := by
  induction t with
  | zero => exact fun hf => ⟨0, fun η => by simpa [expect] using hf.abs_le hχ η⟩
  | succ t ih =>
    intro W c f hf
    obtain ⟨k, g, hg, h1⟩ := rep_step hχ hp hN hf
    obtain ⟨k', h2⟩ := ih hg
    refine ⟨k + k', fun η => ?_⟩
    change |expect p (cone W) t (step p W f) η - _| ≤ _
    rw [h1, expect_const_add]
    calc _ = |expect p (cone W) t g η - k'| := by congr 1; ring
      _ ≤ _ := h2 η
      _ = _ := by rw [pow_succ]; ring

/-- **The dual criterion**: if the coefficients of the update in the basis `1, χ` have absolute sum
less than `1`, the automaton forgets its initial state. -/
theorem forgets_of_dual (hχ : IsBasis χ) (hp : Update p χ A B B' C)
    (hN : |A| + |B| + |B'| + |C| < 1) : Forgets p := by
  refine ⟨_, hN, by positivity, fun W f hf => ?_⟩
  obtain ⟨c, -, hc⟩ := exists_rep hχ hf
  refine ⟨2 * c, fun t η η' => ?_⟩
  obtain ⟨k, hk⟩ := expect_eq hχ hp hN.le t hc
  have h1 := hk η
  have h2 := abs_sub_comm (expect p W t f η') k ▸ hk η'
  calc _ = |(expect p W t f η - k) + (k - expect p W t f η')| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

/-! ### An explicit region -/

/-- The basis with the values `1` and `y`, `-1 ≤ y ≤ 0`; the value `1` is at the state `s₀`. -/
theorem isBasis_pair {y : ℝ} (h0 : -1 ≤ y) (h1 : y ≤ 0) (s₀ : Bool) :
    IsBasis fun s => if s = s₀ then 1 else y where
  bound s := by
    split_ifs
    · simp
    · exact abs_le.2 ⟨h0, by linarith⟩
  ne := by cases s₀ <;> simp <;> linarith
  sq := ⟨1 + y, -y, by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith,
    fun s => by split_ifs <;> ring⟩

/-- **A part of the conjecture of Toom et al.**: if `p false true = p true false = q`, the automaton
forgets its initial state, exponentially fast and uniformly, whenever
`0 < p false false ≤ p true true ≤ q < 1` or `0 < q ≤ p false false ≤ p true true < 1`. The noise
may be arbitrarily small. -/
theorem forgets_of_le {q : ℝ} (h01 : p false true = q) (h10 : p true false = q)
    (h : (0 < p false false ∧ p false false ≤ p true true ∧ p true true ≤ q ∧ q < 1) ∨
      (0 < q ∧ q ≤ p false false ∧ p false false ≤ p true true ∧ p true true < 1)) :
    Forgets p := by
  rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · obtain ⟨y, hy0, hy1, hy⟩ : ∃ y : ℝ, -1 ≤ y ∧ y ≤ 0 ∧
        y * (q - p false false) = p true true - q := by
      rcases eq_or_lt_of_le (h1.trans h2) with e | e
      · exact ⟨0, by norm_num, le_rfl, by linarith⟩
      · have hd : 0 < q - p false false := sub_pos.2 e
        refine ⟨(p true true - q) / (q - p false false), ?_, ?_, div_mul_cancel₀ _ hd.ne'⟩
        · rw [le_div_iff₀ hd]; linarith
        · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    refine forgets_of_dual (isBasis_pair hy0 hy1 false)
      (A := 1 - (1 - y) * p false false - (q - p false false)) (B := 0) (B' := 0)
      (C := q - p false false) ⟨fun a b => ?_⟩ ?_
    · cases a <;> cases b <;> simp [bernoulliWeight, h01, h10]
      · ring
      · ring
      · ring
      · linear_combination (1 - y) * hy
    · rw [abs_zero, abs_of_nonneg (show 0 ≤ q - p false false by linarith)]
      have : |1 - (1 - y) * p false false - (q - p false false)| < 1 - (q - p false false) := by
        rw [abs_lt]; constructor <;> nlinarith
      linarith
  · obtain ⟨y, hy0, hy1, hy⟩ : ∃ y : ℝ, -1 ≤ y ∧ y ≤ 0 ∧
        y * (p true true - q) = q - p false false := by
      rcases eq_or_lt_of_le (h1.trans h2) with e | e
      · exact ⟨0, by norm_num, le_rfl, by linarith⟩
      · have hd : 0 < p true true - q := sub_pos.2 e
        refine ⟨(q - p false false) / (p true true - q), ?_, ?_, div_mul_cancel₀ _ hd.ne'⟩
        · rw [le_div_iff₀ hd]; linarith
        · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    refine forgets_of_dual (isBasis_pair hy0 hy1 true)
      (A := 1 - (1 - y) * (1 - p true true) - (p true true - q)) (B := 0) (B' := 0)
      (C := p true true - q) ⟨fun a b => ?_⟩ ?_
    · cases a <;> cases b <;> simp [bernoulliWeight, h01, h10]
      · linear_combination (1 - y) * hy
      · ring
      · ring
      · ring
    · rw [abs_zero, abs_of_nonneg (show 0 ≤ p true true - q by linarith)]
      have : |1 - (1 - y) * (1 - p true true) - (p true true - q)| < 1 - (p true true - q) := by
        rw [abs_lt]; constructor <;> nlinarith
      linarith

/-- **Monotone automata forget**: if more neighbours in the state `true` do not decrease the
probability of `true`, and the noise is positive, the automaton forgets its initial state. Here
`p false true` and `p true false` may be different. -/
theorem forgets_of_monotone (h0 : 0 < p false false) (h1 : p true true < 1)
    (h01 : p false false ≤ p false true) (h01' : p false true ≤ p true true)
    (h10 : p false false ≤ p true false) (h10' : p true false ≤ p true true) : Forgets p := by
  rcases le_total (p false false + p true true) (p false true + p true false) with h | h
  · refine forgets_of_dual (isBasis_pair (y := 0) (by norm_num) le_rfl false)
      (A := 1 - p true true) (B := p true true - p false true) (B' := p true true - p true false)
      (C := p false true + p true false - p false false - p true true) ⟨fun a b => ?_⟩ ?_
    · cases a <;> cases b <;> simp [bernoulliWeight]
      ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
  · refine forgets_of_dual (isBasis_pair (y := 0) (by norm_num) le_rfl true)
      (A := p false false) (B := p true false - p false false)
      (B' := p false true - p false false)
      (C := p false false + p true true - p false true - p true false) ⟨fun a b => ?_⟩ ?_
    · cases a <;> cases b <;> simp [bernoulliWeight]
      ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith

/-- **Half of the conjecture of Toom et al.**: if `p false true = p true false`, all four
probabilities are strictly between `0` and `1`, and `p false false ≤ p true true`, the automaton
forgets its initial state, exponentially fast and uniformly. The noise may be arbitrarily small. -/
theorem forgets_of_additive (hp : ∀ a b, 0 < p a b ∧ p a b < 1)
    (hadd : p false true = p true false) (h : p false false ≤ p true true) : Forgets p := by
  rcases le_total (p true true) (p true false) with h1 | h1
  · exact forgets_of_le hadd rfl (.inl ⟨(hp _ _).1, h, h1, (hp _ _).2⟩)
  · rcases le_total (p true false) (p false false) with h2 | h2
    · exact forgets_of_le hadd rfl (.inr ⟨(hp _ _).1, h2, h, (hp _ _).2⟩)
    · exact forgets_of_monotone (hp _ _).1 (hp _ _).2 (hadd ▸ h2) (hadd ▸ h1) h2 h1

end SimpleAutomaton
