/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Risk.BinaryInformation
import FTQCLean.FT.Noise.Models.FaultWeightMarginal
import Mathlib.Data.Finset.SymmDiff

/-!
# From independent binary faults to erasures for logical-bit prediction

A finite, syndrome-specific form of the binary symmetric versus erasure
comparison. For independent faults of rates `p i`, erase coordinate `i`
independently with probability `4 p i (1 - p i)`. If a set of erasures
contains a zero-syndrome pattern changing the target sign, then that
pattern pairs opposite answers within each syndrome fiber.

The original observer sees only the syndrome. In the comparison experiment
the erased set itself may be used. The bound is on *all* functions of the
syndrome, including nonlinear and unbounded-computation decoders.
-/

open Finset Function
open scoped symmDiff

namespace BinaryInformation

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y]

/-- An erasure probability for each physical bit. -/
def erasure (p : X → ℝ) (i : X) : ℝ := 4 * p i * (1 - p i)

omit [Fintype X] [DecidableEq X] in
theorem erasure_nonneg {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (i : X) :
    0 ≤ erasure p i :=
  mul_nonneg (mul_nonneg (by norm_num) (hp _)) (sub_nonneg.mpr (hp' _))

omit [Fintype X] [DecidableEq X] in
theorem erasure_le_one (p : X → ℝ) (i : X) : erasure p i ≤ 1 := by
  unfold erasure
  nlinarith [sq_nonneg (1 - 2 * p i)]

/-- Fair errors on erased locations and none elsewhere. -/
noncomputable def fair (E : Finset X) (i : X) : ℝ := if i ∈ E then 1 / 2 else 0

def toggle (A : Finset X) : Equiv.Perm (Finset X) :=
  (symmDiff_left_involutive A).toPerm

private theorem weight_at (p : X → ℝ) (i : X) (t : ℝ) (S : Finset X) :
    faultWeight (update p i t) S = (if i ∈ S then t else 1 - t) *
      ∏ j ∈ univ.erase i, if j ∈ S then p j else 1 - p j := by
  rw [faultWeight_eq_prod, ← mul_prod_erase _ _ (mem_univ i), update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

private theorem weight_mix (p : X → ℝ) (i : X) (t : ℝ) :
    faultWeight (update p i t) =
      mix t (faultWeight (update p i 0)) (faultWeight (update p i 1)) := by
  funext S
  rw [mix, weight_at, weight_at, weight_at]
  by_cases h : i ∈ S <;> simp [h]

private theorem weight_toggle (p : X → ℝ) (A : Finset X) :
    faultWeight p ∘ toggle A = faultWeight (fun j => if j ∈ A then 1 - p j else p j) := by
  funext S
  change faultWeight p (S ∆ A) = _
  rw [faultWeight_eq_prod, faultWeight_eq_prod]
  refine prod_congr rfl fun j _ => ?_
  by_cases hs : j ∈ S <;> by_cases ha : j ∈ A <;> simp [hs, ha, mem_symmDiff]

/-- An additive observation and a sign which is multiplicative under
symmetric difference. -/
structure Compatible (obs : Finset X → Y) (f : Finset X → ℝ) : Prop where
  add : ∀ A B, obs (A ∆ B) = obs A + obs B
  mul : ∀ A B, f (A ∆ B) = f A * f B
  unit : ∀ A, f A ^ 2 = 1

variable {obs : Finset X → Y} {f : Finset X → ℝ}

private theorem Compatible.reflect (h : Compatible obs f) (p : X → ℝ) (i : X) (t : ℝ) :
    score obs f (faultWeight (update p i t)) =
      score obs f (faultWeight (update p i (1 - t))) := by
  have he := score_perm obs f (faultWeight (update p i t)) (toggle {i}) (Equiv.addRight (obs {i}))
    (fun A => h.add A {i}) (h.unit {i}) (fun A => (h.mul A {i}).trans (mul_comm _ _))
  rw [weight_toggle] at he
  refine he.symm.trans ?_
  congr 2
  funext j
  by_cases hj : j = i <;> simp [hj]

omit [Fintype X] in
private theorem update_bounds {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (i : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∀ j, 0 ≤ update p i t j) ∧ ∀ j, update p i t j ≤ 1 := by
  constructor <;> intro j <;> by_cases hj : j = i <;> simp [hj, ht, ht', hp, hp']

private theorem Compatible.step (h : Compatible obs f) {p : X → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (i : X) :
    score obs f (faultWeight p) ≤
      (1 - erasure p i) * score obs f (faultWeight (update p i 0)) +
        erasure p i * score obs f (faultWeight (update p i (1 / 2))) := by
  have h₀ := update_bounds hp hp' i (le_refl 0) zero_le_one
  have h₁ := update_bounds hp hp' i zero_le_one (le_refl 1)
  have he := h.reflect p i 0
  rw [sub_zero] at he
  have hs := h.reflect p i (p i)
  rw [weight_mix p i (p i), weight_mix p i (1 - p i)] at hs
  have hb := score_mix_le obs f (faultWeight_nonneg h₀.1 h₀.2)
    (faultWeight_nonneg h₁.1 h₁.2) h.unit (hp i) (hp' i) he hs
  rw [← weight_mix, ← weight_mix, update_eq_self] at hb
  exact hb

/-- When a silent logical is supported in the erasures, no posterior bias
remains even after revealing the erasure locations. -/
theorem Compatible.score_fair_eq_zero (h : Compatible obs f)
    {A E : Finset X} (sub : A ⊆ E) (silent : obs A = 0) (logical : f A = -1) :
    score obs f (faultWeight (fair E)) = 0 := by
  have eq : faultWeight (fair E) ∘ toggle A = faultWeight (fair E) := by
    rw [weight_toggle]
    congr 1
    funext i
    by_cases hi : i ∈ A
    · norm_num [hi, fair, sub hi]
    · simp [hi]
  refine score_zero obs f _ (toggle A) ?_ ?_ (congrFun eq)
  · intro S
    exact (h.add S A).trans (by rw [silent, add_zero])
  · intro S
    exact (h.mul S A).trans (by rw [logical, mul_neg_one])

private theorem erase_step (p : X → ℝ) (i : X) (g : Finset X → ℝ) :
    ∑ E, faultWeight (erasure p) E * g E =
      (1 - erasure p i) * ∑ E, faultWeight (erasure (update p i 0)) E * g E +
      erasure p i * ∑ E, faultWeight (erasure (update p i (1 / 2))) E * g E := by
  have h₀ : erasure (update p i 0) = update (erasure p) i 0 := by
    funext j
    by_cases h : j = i <;> simp [erasure, h]
  have h₁ : erasure (update p i (1 / 2)) = update (erasure p) i 1 := by
    funext j
    by_cases h : j = i <;> norm_num [erasure, h]
  have e := weight_mix (erasure p) i (erasure p i)
  rw [update_eq_self] at e
  rw [h₀, h₁, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun E _ => ?_
  conv => lhs; rw [e, mix]
  ring

private theorem erase_pure {p : X → ℝ} (pure : ∀ i, p i = 0 ∨ p i = 1 / 2)
    (g : (X → ℝ) → ℝ) :
    ∑ E, faultWeight (erasure p) E * g (fair E) = g p := by
  conv => rhs; rw [← one_mul (g p), ← sum_faultWeight (erasure p), sum_mul]
  refine sum_congr rfl fun E _ => ?_
  by_cases h : faultWeight (erasure p) E = 0
  · rw [h, zero_mul, zero_mul]
  have eq : p = fair E := by
    funext i
    by_cases hi : i ∈ E <;> rcases pure i with hi' | hi' <;>
      simp only [hi', fair, hi, ite_false, ite_true]
    all_goals
      exfalso
      apply h
      rw [faultWeight_eq_prod]
      exact prod_eq_zero (mem_univ i) (by norm_num [hi, hi', erasure])
  rw [eq]

private theorem Compatible.compare_partial (h : Compatible obs f) (A : Finset X)
    {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (outside : ∀ i ∉ A, p i = 0 ∨ p i = 1 / 2) :
    score obs f (faultWeight p) ≤
      ∑ E, faultWeight (erasure p) E * score obs f (faultWeight (fair E)) := by
  induction A using Finset.induction_on generalizing p with
  | empty =>
    exact le_of_eq (erase_pure (fun i => outside i (notMem_empty _))
      (fun r => score obs f (faultWeight r))).symm
  | @insert i A _ ih =>
    have aux {t : ℝ} (ht : t = 0 ∨ t = 1 / 2) :
        ∀ j ∉ A, update p i t j = 0 ∨ update p i t j = 1 / 2 := by
      intro j hj
      by_cases e : j = i
      · subst j
        rwa [update_self]
      · rw [update_of_ne e]
        exact outside j (by simp [e, hj])
    have h₀ := update_bounds hp hp' i (le_refl 0) zero_le_one
    have h₁ := update_bounds hp hp' i (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [erase_step p i (fun E => score obs f (faultWeight (fair E)))]
    exact (h.step hp hp' i).trans (add_le_add
      (mul_le_mul_of_nonneg_left (ih h₀.1 h₀.2 (aux (.inl rfl)))
        (sub_nonneg.mpr (erasure_le_one p i)))
      (mul_le_mul_of_nonneg_left (ih h₁.1 h₁.2 (aux (.inr rfl)))
        (erasure_nonneg hp hp' i)))

/-- **Independent channel comparison.** Replace every physical bit with
the erasure channel at its own rate `4 p (1 - p)`. -/
theorem Compatible.compare (h : Compatible obs f)
    {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) :
    score obs f (faultWeight p) ≤
      ∑ E, faultWeight (erasure p) E * score obs f (faultWeight (fair E)) :=
  h.compare_partial univ hp hp' (fun _ hi => (hi (mem_univ _)).elim)

omit [Fintype Y] [DecidableEq Y] in
/-- **Information bound by absence of an erased logical.** Any event
`wrap` furnishing a zero-syndrome sign-changing pattern will do. The
estimate is uniform in the predictor and makes no efficiency assumption. -/
theorem Compatible.advantage_le [Finite Y] (h : Compatible obs f)
    {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (wrap : Finset X → Prop) [DecidablePred (fun E => ¬wrap E)]
    (witness : ∀ E, wrap E → ∃ A ⊆ E, obs A = 0 ∧ f A = -1)
    (predict : Y → ℝ) (hpred : ∀ d, predict d ^ 2 = 1) :
    (∑ S, predict (obs S) * f S * faultWeight p S) ^ 2 ≤
      ∑ E with ¬wrap E, faultWeight (erasure p) E := by
  classical
  let := Fintype.ofFinite Y
  refine (advantage_sq_le obs (faultWeight_nonneg hp hp') (sum_faultWeight _) h.unit
    predict hpred).trans ((h.compare hp hp').trans ?_)
  rw [sum_filter]
  refine sum_le_sum fun E _ => ?_
  split
  · exact mul_le_of_le_one_right
      (faultWeight_nonneg (erasure_nonneg hp hp') (erasure_le_one p) E)
      (score_le_one obs (faultWeight_nonneg (fun i => by unfold fair; split <;> norm_num)
        (fun i => by unfold fair; split <;> norm_num)) (sum_faultWeight _) h.unit)
  · next hE =>
    obtain ⟨A,sub,hA,hl⟩ := witness E (not_not.mp hE)
    rw [h.score_fair_eq_zero sub hA hl, mul_zero]

end BinaryInformation
