/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Weights on finite types

The elementary weights that noise models and finite distributions are built from.

## Main definitions

* `fiberWeight f w`: the push-forward of the weight `w` along `f`.
* `siteRate loss p i`: the total weight of the outcomes whose set contains `i`.
* `familyWeight p F`: the sum over the sets of the family `F` of the products of their rates.
* `productWeight q`: the product weight of the coordinate weights `q i`; with the same weight at
  every coordinate this is `DiscreteEntropy.iid`.
* `bernoulliWeight p`: the weight of one biased coin.
* `probOdds p`: the odds `p / (1 - p)`.
* `negLogit p`: the logarithm `log (1 - p) - log p` of the odds against.
-/

open Finset Real

/-! ### Push-forward of a weight -/

section Fiber

variable {Ω β : Type*} [Fintype Ω] [DecidableEq β]

/-- The push-forward of the weight `w` along `f`: the total weight of the fibre over `b`. -/
def fiberWeight (f : Ω → β) (w : Ω → ℝ) (b : β) : ℝ := ∑ ω with f ω = b, w ω

theorem fiberWeight_apply (f : Ω → β) (w : Ω → ℝ) (b : β) :
    fiberWeight f w b = ∑ ω, if f ω = b then w ω else 0 :=
  sum_filter _ _

theorem fiberWeight_nonneg {f : Ω → β} {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (b : β) :
    0 ≤ fiberWeight f w b :=
  sum_nonneg fun ω _ => hw ω

theorem fiberWeight_mono {f : Ω → β} {w w' : Ω → ℝ} (h : ∀ ω, w ω ≤ w' ω) (b : β) :
    fiberWeight f w b ≤ fiberWeight f w' b :=
  sum_le_sum fun ω _ => h ω

theorem fiberWeight_add (f : Ω → β) (w w' : Ω → ℝ) :
    fiberWeight f (w + w') = fiberWeight f w + fiberWeight f w' :=
  funext fun _ => sum_add_distrib

/-- The push-forward keeps the total weight. -/
theorem sum_fiberWeight [Fintype β] (f : Ω → β) (w : Ω → ℝ) :
    ∑ b, fiberWeight f w b = ∑ ω, w ω :=
  sum_fiberwise _ _ _

/-- Sums over a property of the value are sums over the outcomes. -/
theorem sum_fiberWeight_filter [Fintype β] (f : Ω → β) (w : Ω → ℝ) (P : β → Prop)
    [DecidablePred P] : ∑ b with P b, fiberWeight f w b = ∑ ω with P (f ω), w ω := by
  rw [sum_filter, sum_filter, ← sum_fiberwise univ f]
  refine sum_congr rfl fun b _ => ?_
  rw [fiberWeight]
  by_cases h : P b
  · rw [ite_eq_left h]
    exact sum_congr rfl fun ω hω => by rw [(mem_filter.mp hω).2, ite_eq_left h]
  · rw [ite_eq_right h]
    exact (sum_eq_zero fun ω hω => by rw [(mem_filter.mp hω).2, ite_eq_right h]).symm

/-- Push-forwards compose. -/
theorem fiberWeight_comp [Fintype β] {γ : Type*} [DecidableEq γ] (f : Ω → β) (g : β → γ)
    (w : Ω → ℝ) : fiberWeight g (fiberWeight f w) = fiberWeight (g ∘ f) w :=
  funext fun c => sum_fiberWeight_filter f w (g · = c)

/-- The integral of `g` against the push-forward is the integral of `g ∘ f`. -/
theorem sum_mul_fiberWeight [Fintype β] (f : Ω → β) (w : Ω → ℝ) (g : β → ℝ) :
    ∑ b, g b * fiberWeight f w b = ∑ ω, g (f ω) * w ω := by
  rw [← sum_fiberwise univ f fun ω => g (f ω) * w ω]
  refine sum_congr rfl fun b _ => ?_
  rw [fiberWeight, mul_sum]
  exact sum_congr rfl fun ω hω => by rw [(mem_filter.mp hω).2]

theorem sum_fiberWeight_mul [Fintype β] (f : Ω → β) (w : Ω → ℝ) (g : β → ℝ) :
    ∑ b, fiberWeight f w b * g b = ∑ ω, w ω * g (f ω) := by
  simpa only [mul_comm] using sum_mul_fiberWeight f w g

theorem sum_fiberWeight_smul [Fintype β] {M : Type*} [AddCommMonoid M] [Module ℝ M] (f : Ω → β)
    (w : Ω → ℝ) (g : β → M) : ∑ b, fiberWeight f w b • g b = ∑ ω, w ω • g (f ω) := by
  rw [← sum_fiberwise univ f fun ω => w ω • g (f ω)]
  refine sum_congr rfl fun b _ => ?_
  rw [fiberWeight, sum_smul]
  exact sum_congr rfl fun ω hω => by rw [(mem_filter.mp hω).2]

theorem fiberWeight_id [DecidableEq Ω] (w : Ω → ℝ) : fiberWeight (fun ω => ω) w = w := by
  funext ω
  rw [fiberWeight, sum_filter, sum_ite_eq' univ ω, ite_eq_left (mem_univ _)]

end Fiber

/-! ### Rates of sites -/

section Site

variable {ι α : Type*} [DecidableEq ι] [Fintype α] (loss : α → Finset ι) (p : α → ℝ)

/-- The total weight of the outcomes whose set contains `i`: for a random set this is the
marginal probability of the site `i`. -/
def siteRate (i : ι) : ℝ := ∑ a with i ∈ loss a, p a

theorem siteRate_nonneg {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (i : ι) : 0 ≤ siteRate loss p i :=
  sum_nonneg fun a _ => hp a

theorem sum_siteRate [Fintype ι] :
    ∑ a, p a * (loss a).card = ∑ i, siteRate loss p i := by
  have h (a) : ((loss a).card : ℝ) = ∑ i, if i ∈ loss a then (1 : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [h, mul_sum]
  rw [sum_comm]
  simp only [siteRate, mul_ite, mul_one, mul_zero, ← sum_filter]

end Site

/-! ### Weights of families of sets -/

section Family

variable {L : Type*}

/-- The sum over a family of sets of the products of their rates. -/
def familyWeight (p : L → ℝ) (F : Finset (Finset L)) : ℝ := ∑ M ∈ F, ∏ l ∈ M, p l

theorem familyWeight_nonneg {p : L → ℝ} (hp : ∀ l, 0 ≤ p l) (F : Finset (Finset L)) :
    0 ≤ familyWeight p F :=
  sum_nonneg fun _ _ => prod_nonneg fun l _ => hp l

theorem familyWeight_union_le [DecidableEq L] {p : L → ℝ} (hp : ∀ l, 0 ≤ p l)
    (A B : Finset (Finset L)) :
    familyWeight p (A ∪ B) ≤ familyWeight p A + familyWeight p B := by
  have h := sum_union_inter (s₁ := A) (s₂ := B) (f := fun M => ∏ l ∈ M, p l)
  have h' := familyWeight_nonneg hp (A ∩ B)
  unfold familyWeight at h' ⊢
  linarith

theorem familyWeight_biUnion_le [DecidableEq L] {p : L → ℝ} (hp : ∀ l, 0 ≤ p l) {ι : Type*}
    (s : Finset ι) (t : ι → Finset (Finset L)) :
    familyWeight p (s.biUnion t) ≤ ∑ i ∈ s, familyWeight p (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [familyWeight]
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (familyWeight_union_le hp _ _).trans (add_le_add le_rfl ih)

end Family

/-! ### Product weights -/

section Product

variable {ι : Type*} [Fintype ι] {X : ι → Type*}

/-- The product weight of the coordinate weights `q i` at the configuration `c`. -/
def productWeight (q : ∀ i, X i → ℝ) (c : ∀ i, X i) : ℝ := ∏ i, q i (c i)

theorem productWeight_nonneg {q : ∀ i, X i → ℝ} (hq : ∀ i x, 0 ≤ q i x) (c : ∀ i, X i) :
    0 ≤ productWeight q c :=
  prod_nonneg fun i _ => hq i (c i)

/-- A product of probability weights is a probability weight. -/
theorem sum_productWeight [DecidableEq ι] [∀ i, Fintype (X i)] {q : ∀ i, X i → ℝ}
    (hq : ∀ i, ∑ x, q i x = 1) : ∑ c, productWeight q c = 1 := by
  simp only [productWeight, ← Fintype.prod_sum, hq, prod_const_one]

end Product

/-! ### One biased coin -/

/-- The weight of a coin that shows `true` with probability `p`. -/
def bernoulliWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

theorem bernoulliWeight_false (p : ℝ) : bernoulliWeight p false = 1 - p := rfl

theorem sum_bernoulliWeight_ne_false (p : ℝ) :
    ∑ b ∈ univ.filter (· ≠ false), bernoulliWeight p b = p := by
  have : univ.filter (fun b : Bool => b ≠ false) = {true} := by
    ext b; cases b <;> simp
  rw [this, sum_singleton]
  rfl

/-! ### Odds -/

/-- The odds `p / (1 - p)` of a probability `p`. -/
noncomputable def probOdds (p : ℝ) : ℝ := p / (1 - p)

theorem probOdds_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) : 0 < probOdds p :=
  div_pos hp (by linarith)

theorem probOdds_lt_one {p : ℝ} (hp' : p < 1 / 2) : probOdds p < 1 :=
  (div_lt_one (by linarith : 0 < 1 - p)).mpr (by linarith)

/-- The logarithm of the odds against an event of probability `p`, the derivative of the binary
entropy. -/
noncomputable def negLogit (p : ℝ) : ℝ := log (1 - p) - log p

theorem negLogit_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) : 0 < negLogit p :=
  sub_pos.mpr (log_lt_log hp (by linarith))

theorem negLogit_anti {p q : ℝ} (hp : 0 < p) (he : p ≤ q) (hq : q < 1) :
    negLogit q ≤ negLogit p :=
  sub_le_sub (log_le_log (by linarith) (by linarith)) (log_le_log hp he)
