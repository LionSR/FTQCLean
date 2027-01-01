/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.FiniteWeight
import FTQCLean.FT.Noise.Risk.IndependentAmbiguity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Fin

/-!
# Complementary patterns on a logical string

On a row of length `d = m+1`, fix the first bit and choose exactly
`⌊d/2⌋` of the remaining `m` sites. Pair this pattern with its complement.
This supplies `m.choose ⌊d/2⌋` disjoint pairs. Under independent noise,
every event in a pair has mass at least
`p^⌈d/2⌉ (1-p)^⌊d/2⌋` for a common bit error rate `p ≤ 1/2`.
A bit value can have many underlying physical realizations.
-/

open Finset

namespace IndependentAmbiguity

variable {m : ℕ}

abbrev Patterns (m : ℕ) := ↥((univ : Finset (Fin m)).powersetCard ((m + 1) / 2))

theorem card_patterns (m : ℕ) : Fintype.card (Patterns m) = m.choose ((m + 1) / 2) := by
  simp [Patterns]

/-- The first bit distinguishes the two members of a pair, even for
an even length. -/
def mask (z : Patterns m × Bool) : Fin (m + 1) → Bool :=
  Fin.cases z.2 fun i => if i ∈ z.1.val then !z.2 else z.2

theorem mask_injective : Function.Injective (mask (m := m)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have he : b = d := congrFun h 0
  subst d
  suffices a = c by rw [this]
  apply Subtype.ext
  ext i
  have hx := congrFun h i.succ
  cases b <;> simpa [mask] using hx

theorem mask_compl (a : Patterns m) (i : Fin (m + 1)) :
    mask (a, false) i ≠ mask (a, true) i := by
  cases i using Fin.cases with
  | zero => simp [mask]
  | succ i => by_cases hi : i ∈ a.val <;> simp [mask, hi]

/-- Probability of the less likely member of any one chosen pair. -/
def pairMass (m : ℕ) (p : ℝ) : ℝ := p ^ ((m + 2) / 2) * (1 - p) ^ ((m + 1) / 2)

theorem pairMass_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    0 ≤ pairMass m p := by
  unfold pairMass
  exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)

theorem pairMass_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) (m : ℕ) :
    pairMass m p ≤ pairMass m q := by
  have h : p * (1 - p) ≤ q * (1 - q) := by nlinarith
  have h0 : 0 ≤ p * (1 - p) := mul_nonneg hp (by linarith)
  have e : (m + 2) / 2 = (m + 1) / 2 + ((m + 2) / 2 - (m + 1) / 2) := by omega
  unfold pairMass
  rw [e,pow_add,pow_add,mul_right_comm,mul_right_comm (q ^ _),← mul_pow,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ h0 h _) (pow_le_pow_left₀ hp hpq _)
    (pow_nonneg hp _) (pow_nonneg (h0.trans h) _)

theorem pairMass_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (z : Patterns m × Bool) :
    pairMass m p ≤ ∏ i, bernoulliWeight p (mask z i) := by
  rcases z with ⟨a,b⟩
  have hc : a.val.card = (m + 1) / 2 := (mem_powersetCard.mp a.property).2
  have aux : (∏ i, bernoulliWeight p (mask (a,b) i)) =
      bernoulliWeight p b ^ ((m + 2) / 2) * bernoulliWeight p (!b) ^ ((m + 1) / 2) := by
    rw [Fin.prod_univ_succ,← prod_mul_prod_compl a.val]
    rw [prod_congr rfl (g := fun _ => bernoulliWeight p (!b)) (fun i hi => by simp [mask,hi]),
      prod_congr (s₁ := a.valᶜ) rfl (g := fun _ => bernoulliWeight p b)
        (fun i hi => by simp [mask,mem_compl.mp hi])]
    rw [prod_const,prod_const,card_compl,Fintype.card_fin,hc]
    change bernoulliWeight p b * (_ * _) = _
    rw [mul_comm (_ ^ ((m + 1) / 2)),← mul_assoc,← pow_succ',
      show m - (m + 1) / 2 + 1 = (m + 2) / 2 by omega]
  rw [aux]
  cases b
  · simp only [bernoulliWeight, Bool.false_eq_true,ite_false,Bool.not_false,ite_true,pairMass]
    have e : (m + 2) / 2 = (m + 1) / 2 + ((m + 2) / 2 - (m + 1) / 2) := by omega
    have ht := pow_le_pow_left₀ hp (by linarith : p ≤ 1 - p)
      ((m + 2) / 2 - (m + 1) / 2)
    have hp' : 0 ≤ 1 - p := by linarith
    rw [e,pow_add,pow_add]
    linarith [mul_le_mul_of_nonneg_left ht
      (show 0 ≤ p ^ ((m + 1) / 2) * (1 - p) ^ ((m + 1) / 2) by positivity)]
  · exact le_rfl

section Cylinders

variable {I X K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [Fintype X]

open Classical in
/-- A condition on the choices at each selected site, with no
restriction at the other sites. -/
noncomputable def cylinder (site : K → I) (P : K → X → Prop) : Finset (I → X) :=
  univ.filter fun f => ∀ k, P k (f (site k))

theorem mem_cylinder {site : K → I} {P : K → X → Prop} {f : I → X} :
    f ∈ cylinder site P ↔ ∀ k, P k (f (site k)) := by
  classical
  simp [cylinder]

open Classical in
/-- Integrate out all unobserved locations exactly. -/
theorem cylinder_mass {site : K → I} (hinj : Function.Injective site)
    {w : I → X → ℝ} (h1 : ∀ i, ∑ x, w i x = 1) (P : K → X → Prop) :
    ∑ f ∈ cylinder site P, productWeight w f =
      ∏ k, ∑ x with P k x, w (site k) x := by
  let u (i : I) (x : X) := w i x * if ∀ k, site k = i → P k x then (1 : ℝ) else 0
  have aux (f : I → X) :
      (if ∀ k, P k (f (site k)) then productWeight w f else 0) = ∏ i, u i (f i) := by
    unfold u productWeight
    rw [prod_mul_distrib,Fintype.prod_boole]
    have eq : (∀ k, P k (f (site k))) ↔ ∀ i k, site k = i → P k (f i) :=
      ⟨fun h _ k e => e ▸ h k, fun h k => h _ k rfl⟩
    simp only [eq,mul_ite,mul_one,mul_zero]
  rw [cylinder,sum_filter]
  simp_rw [aux]
  rw [← Fintype.prod_sum,← prod_subset (subset_univ (univ.image site)) (f := fun i => ∑ x, u i x)
    (by
      intro i _ hi
      have ht (k : K) : site k ≠ i := fun e => hi (mem_image.mpr ⟨k,mem_univ _,e⟩)
      simp [u,ht,h1]),prod_image hinj.injOn]
  refine prod_congr rfl fun k _ => ?_
  simp [u,hinj.eq_iff,sum_filter]

variable {w : I → X → ℝ} {p : ℝ}

open Classical in
/-- The complementary patterns on distinct locations supply a family
of disjoint alternatives with an explicit lower mass. -/
theorem pairs_of_bits {site : Fin (m + 1) → I} (hinj : Function.Injective site)
    (h1 : ∀ i, ∑ x, w i x = 1) {ok : Fin (m + 1) → Bool → X → Prop}
    (hd : ∀ i b c x, ok i b x → ok i c x → b = c)
    (hp : 0 ≤ p) {q : ℝ} (hpq : p ≤ q) (hq : q ≤ 1 / 2)
    (hbit : ∀ i b,
      bernoulliWeight q b ≤ ∑ x with ok i b x, w (site i) x) :
    Pairs (productWeight w) (fun z : Patterns m × Bool => cylinder site (fun i => ok i (mask z i)))
      (pairMass m p) where
  disjoint a b h := by
    apply disjoint_left.mpr
    intro f ha hb
    exact h (mask_injective (funext fun i => hd i _ _ _
      (mem_cylinder.mp ha i) (mem_cylinder.mp hb i)))
  mass z := by
    classical
    rw [cylinder_mass hinj h1]
    refine (pairMass_mono hp hpq hq m).trans
      ((pairMass_le (hp.trans hpq) hq z).trans (prod_le_prod₀ ?_ (fun i _ => hbit _ _)))
    intro i _
    unfold bernoulliWeight
    split <;> linarith

end Cylinders

end IndependentAmbiguity
