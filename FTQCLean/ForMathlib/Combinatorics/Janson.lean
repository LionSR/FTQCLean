/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The Harris inequality and Janson's inequality

Let `R` be a random subset of a finite set `V`, containing each `v` independently with
probability `p v`. We encode `R` as `x : V → Bool`.

**Harris (FKG) inequality.** The product measure is log-modular, so by the FKG inequality two
increasing functions are positively correlated, two decreasing functions are positively
correlated, and an increasing function is negatively correlated with a decreasing one.

**Independence.** A function of the coordinates in `A` and a function of the coordinates outside
`A` are independent (`Janson.ex_mul_of_indep`).

**Janson's inequality.** Let `A : I → Finset V` and let `Bᵢ` be the event `Aᵢ ⊆ R`. Write
`μ = ∑ᵢ Pr[Bᵢ]` and `Δ = ∑_{i ≠ j, Aᵢ ∩ Aⱼ ≠ ∅} Pr[Bᵢ ∧ Bⱼ]`, a sum over ordered pairs. Then

`∏ᵢ (1 - Pr[Bᵢ]) ≤ Pr[no Bᵢ holds] ≤ exp (-μ + Δ / 2)`.

The lower bound is Harris. The upper bound follows Boppana and Spencer: adding the events one at
a time, `Pr[Bᵢ | no earlier Bⱼ] ≥ Pr[Bᵢ] - ∑_{earlier j ∼ i} Pr[Bᵢ ∧ Bⱼ]`. Split the earlier
events into those that share a vertex with `Aᵢ` and those that do not. `Bᵢ` is independent of the
second group, and Harris bounds the correlation with the first.

## Main results

* `Janson.harris_mono`, `Janson.harris_anti`, `Janson.harris_mono_anti`: correlation inequalities.
* `Janson.ex_mul_of_indep`: independence of functions of disjoint sets of coordinates.
* `Janson.pr_hit`: `Pr[A ⊆ R] = ∏_{v ∈ A} p v`.
* `Janson.prod_le_pr_avoid`: the Harris lower bound.
* `Janson.janson`: Janson's inequality.

## References

* S. Janson, *Poisson approximation for large deviations*, Random Struct. Alg. 1 (1990).
* R. Boppana and J. Spencer, *A useful elementary correlation inequality*, J. Combin. Theory
  Ser. A 50 (1989).
* N. Alon and J. Spencer, *The Probabilistic Method*, Chapter 8.
-/

open Finset Real

namespace Janson

variable {V : Type*} [Fintype V] [DecidableEq V] {p : V → ℝ}

/-- The probability that the coordinate `v` takes the value `b`. -/
def q (p : V → ℝ) (v : V) (b : Bool) : ℝ := if b then p v else 1 - p v

/-- The probability of the outcome `x`. -/
def wt (p : V → ℝ) (x : V → Bool) : ℝ := ∏ v, q p v (x v)

/-- The expectation of `F`. -/
def ex (p : V → ℝ) (F : (V → Bool) → ℝ) : ℝ := ∑ x, wt p x * F x

/-- The indicator of a predicate. -/
def ind (E : (V → Bool) → Prop) [DecidablePred E] (x : V → Bool) : ℝ := if E x then 1 else 0

/-- The probability of a predicate. -/
def pr (p : V → ℝ) (E : (V → Bool) → Prop) [DecidablePred E] : ℝ := ex p (ind E)

section Basic

variable (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1)
include hp0 hp1

omit [DecidableEq V] [Fintype V] in
theorem q_nonneg (v : V) (b : Bool) : 0 ≤ q p v b := by
  unfold q
  split_ifs
  · exact hp0 v
  · linarith [hp1 v]

omit [DecidableEq V] in
theorem wt_nonneg (x : V → Bool) : 0 ≤ wt p x :=
  prod_nonneg fun v _ => q_nonneg hp0 hp1 v _

end Basic

omit [DecidableEq V] [Fintype V] in
theorem sum_q (v : V) : ∑ b, q p v b = 1 := by
  simp [q]

theorem sum_wt : ∑ x, wt p x = 1 := by
  change ∑ x : V → Bool, ∏ v, q p v (x v) = 1
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun v _ => sum_q v

omit [DecidableEq V] in
theorem wt_mul (a b : V → Bool) : wt p a * wt p b = wt p (a ⊓ b) * wt p (a ⊔ b) := by
  simp only [wt, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  simp only [Pi.inf_apply, Pi.sup_apply]
  cases a v <;> cases b v <;> simp [q, mul_comm]

theorem ex_const (c : ℝ) : ex p (fun _ => c) = c := by
  rw [ex, ← sum_mul, sum_wt, one_mul]

theorem ex_sub (F G : (V → Bool) → ℝ) : ex p (fun x => F x - G x) = ex p F - ex p G := by
  simp only [ex, mul_sub, sum_sub_distrib]

theorem ex_sum {J : Type*} (t : Finset J) (F : J → (V → Bool) → ℝ) :
    ex p (fun x => ∑ j ∈ t, F j x) = ∑ j ∈ t, ex p (F j) := by
  simp only [ex, mul_sum]
  exact sum_comm

theorem ex_le_ex (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1) {F G : (V → Bool) → ℝ}
    (h : ∀ x, F x ≤ G x) : ex p F ≤ ex p G :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (wt_nonneg hp0 hp1 x)

theorem ex_nonneg (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1) {F : (V → Bool) → ℝ}
    (h : ∀ x, 0 ≤ F x) : 0 ≤ ex p F :=
  sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp0 hp1 x) (h x)

section Harris

variable (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1)
include hp0 hp1

/-- **Harris inequality**: two nonnegative increasing functions are positively correlated. -/
theorem harris_mono {F G : (V → Bool) → ℝ} (hF0 : 0 ≤ F) (hG0 : 0 ≤ G) (hF : Monotone F)
    (hG : Monotone G) : ex p F * ex p G ≤ ex p (fun x => F x * G x) := by
  have h := fkg F G (wt p) (fun x => wt_nonneg hp0 hp1 x) hF0 hG0 hF hG
    (fun a b => (wt_mul a b).le)
  rwa [sum_wt, one_mul] at h

/-- **Harris inequality**: two nonnegative decreasing functions are positively correlated. -/
theorem harris_anti {F G : (V → Bool) → ℝ} (hF0 : 0 ≤ F) (hG0 : 0 ≤ G) (hF : Antitone F)
    (hG : Antitone G) : ex p F * ex p G ≤ ex p (fun x => F x * G x) := by
  have h := four_functions_theorem_univ (fun x => wt p x * F x) (fun x => wt p x * G x)
    (fun x => wt p x * (F x * G x)) (wt p)
    (fun x => mul_nonneg (wt_nonneg hp0 hp1 x) (hF0 x))
    (fun x => mul_nonneg (wt_nonneg hp0 hp1 x) (hG0 x))
    (fun x => mul_nonneg (wt_nonneg hp0 hp1 x) (mul_nonneg (hF0 x) (hG0 x)))
    (fun x => wt_nonneg hp0 hp1 x) fun a b => by
      have hw := wt_mul (p := p) a b
      calc wt p a * F a * (wt p b * G b) = (wt p (a ⊓ b) * wt p (a ⊔ b)) * (F a * G b) := by
            rw [← hw]
            ring
        _ ≤ (wt p (a ⊓ b) * wt p (a ⊔ b)) * (F (a ⊓ b) * G (a ⊓ b)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hF inf_le_left) (hG inf_le_right) (hG0 _) (hF0 _))
              (mul_nonneg (wt_nonneg hp0 hp1 _) (wt_nonneg hp0 hp1 _))
        _ = wt p (a ⊓ b) * (F (a ⊓ b) * G (a ⊓ b)) * wt p (a ⊔ b) := by ring
  rwa [sum_wt, mul_one] at h

/-- **Harris inequality**: an increasing function and a decreasing function with values in
`[0, 1]` are negatively correlated. -/
theorem harris_mono_anti {F G : (V → Bool) → ℝ} (hF0 : 0 ≤ F) (hG1 : ∀ x, G x ≤ 1)
    (hF : Monotone F) (hG : Antitone G) : ex p (fun x => F x * G x) ≤ ex p F * ex p G := by
  have h := harris_mono hp0 hp1 (G := fun x => 1 - G x) hF0 (fun x => by simpa using hG1 x) hF
    fun a b hab => by
      have := hG hab
      simp only
      linarith
  have e1 : ex p (fun x => 1 - G x) = 1 - ex p G := by
    rw [ex_sub, ex_const]
  have e2 : ex p (fun x => F x * (1 - G x)) = ex p F - ex p (fun x => F x * G x) := by
    rw [← ex_sub]
    congr 1
    funext x
    ring
  rw [e1, e2] at h
  linarith

end Harris

section Indep

/-- A function of the coordinates satisfying `P` and a function of the other coordinates are
independent. -/
theorem ex_mul_of_indep (P : V → Prop) {F G : (V → Bool) → ℝ}
    (hF : ∀ x y, (∀ v, P v → x v = y v) → F x = F y)
    (hG : ∀ x y, (∀ v, ¬P v → x v = y v) → G x = G y) :
    ex p (fun x => F x * G x) = ex p F * ex p G := by
  classical
  set e := Equiv.piEquivPiSubtypeProd P (fun _ => Bool) with he
  set FA : ({v // P v} → Bool) → ℝ := fun y => F (e.symm (y, fun _ => false))
  set GB : ({v // ¬P v} → Bool) → ℝ := fun z => G (e.symm (fun _ => false, z))
  set wA : ({v // P v} → Bool) → ℝ := fun y => ∏ v : {v // P v}, q p v.val (y v) with hwA
  set wB : ({v // ¬P v} → Bool) → ℝ := fun z => ∏ v : {v // ¬P v}, q p v.val (z v) with hwB
  have hwt : ∀ y z, wt p (e.symm (y, z)) = wA y * wB z := by
    intro y z
    rw [wt, ← Fintype.prod_subtype_mul_prod_subtype P]
    rw [hwA, hwB]
    congr 1
    · exact Fintype.prod_congr _ _ fun v : {v // P v} => by simp [he, v.property]
    · exact Fintype.prod_congr _ _ fun v : {v // ¬P v} => by simp [he, v.property]
  have hFe : ∀ y z, F (e.symm (y, z)) = FA y := fun y z =>
    hF _ _ fun v hv => by simp [he, hv]
  have hGe : ∀ y z, G (e.symm (y, z)) = GB z := fun y z =>
    hG _ _ fun v hv => by simp [he, hv]
  have key : ∀ H : (V → Bool) → ℝ,
      ex p H = ∑ y, ∑ z, wt p (e.symm (y, z)) * H (e.symm (y, z)) := by
    intro H
    rw [ex, ← e.symm.sum_comp, Fintype.sum_prod_type]
  have h1 : ex p (fun x => F x * G x) = (∑ y, wA y * FA y) * ∑ z, wB z * GB z := by
    rw [key, sum_mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [hwt, hFe, hGe]
    ring
  have h2 : ex p F = (∑ y, wA y * FA y) * ∑ z, wB z := by
    rw [key, sum_mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [hwt, hFe]
    ring
  have h3 : ex p G = (∑ y, wA y) * ∑ z, wB z * GB z := by
    rw [key, sum_mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [hwt, hGe]
    ring
  have h4 : (∑ y, wA y) * ∑ z, wB z = 1 := by
    have := ex_const (p := p) 1
    rw [key] at this
    rw [sum_mul_sum, ← this]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [hwt, mul_one]
  rw [h1, h2, h3]
  calc (∑ y, wA y * FA y) * ∑ z, wB z * GB z
      = (∑ y, wA y * FA y) * (∑ z, wB z * GB z) * ((∑ y, wA y) * ∑ z, wB z) := by
        rw [h4, mul_one]
    _ = _ := by ring

end Indep

section Events

variable {I : Type*} [DecidableEq I] (A : I → Finset V)

/-- The event `Aᵢ ⊆ R`. -/
def hit (i : I) (x : V → Bool) : Prop := ∀ v ∈ A i, x v = true

instance (i : I) : DecidablePred (hit A i) := fun x => by
  unfold hit
  infer_instance

/-- The event that no `Bⱼ` with `j ∈ s` holds. -/
def avoid (s : Finset I) (x : V → Bool) : Prop := ∀ j ∈ s, ¬hit A j x

instance (s : Finset I) : DecidablePred (avoid A s) := fun x => by
  unfold avoid
  infer_instance

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem true_of_le {a b : Bool} (h : a ≤ b) (ha : a = true) : b = true := by
  revert h ha
  cases a <;> cases b <;> decide

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem hit_mono {i : I} {x y : V → Bool} (hxy : x ≤ y) (hx : hit A i x) : hit A i y :=
  fun v hv => true_of_le (hxy v) (hx v hv)

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem avoid_anti {s : Finset I} {x y : V → Bool} (hxy : x ≤ y) (hy : avoid A s y) :
    avoid A s x :=
  fun j hj hx => hy j hj (hit_mono A hxy hx)

omit [Fintype V] [DecidableEq V] in
theorem ind_nonneg (E : (V → Bool) → Prop) [DecidablePred E] (x : V → Bool) :
    0 ≤ ind E x := by
  unfold ind
  split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
theorem ind_le_one (E : (V → Bool) → Prop) [DecidablePred E] (x : V → Bool) : ind E x ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
theorem ind_and (E F : (V → Bool) → Prop) [DecidablePred E] [DecidablePred F] :
    ind (fun x => E x ∧ F x) = fun x => ind E x * ind F x := by
  funext x
  by_cases hE : E x <;> by_cases hF : F x <;> simp [ind, hE, hF]

omit [Fintype V] [DecidableEq V] in
theorem ind_mono {E : (V → Bool) → Prop} [DecidablePred E]
    (hE : ∀ x y, x ≤ y → E x → E y) : Monotone (ind E) := fun x y hxy => by
  unfold ind
  by_cases hx : E x
  · simp [hx, hE x y hxy hx]
  · simp only [hx, ↓reduceIte]
    split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
theorem ind_anti {E : (V → Bool) → Prop} [DecidablePred E]
    (hE : ∀ x y, x ≤ y → E y → E x) : Antitone (ind E) := fun x y hxy => by
  unfold ind
  by_cases hy : E y
  · simp [hy, hE x y hxy hy]
  · simp only [hy, ↓reduceIte]
    split_ifs <;> norm_num

variable (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1)

omit [DecidableEq I] in
/-- `Pr[A ⊆ R] = ∏_{v ∈ A} p v`. -/
theorem pr_hit (i : I) : pr p (hit A i) = ∏ v ∈ A i, p v := by
  set g : V → Bool → ℝ := fun v b => if v ∈ A i then (if b then 1 else 0) else 1
  have hind : ∀ x, ind (hit A i) x = ∏ v, g v (x v) := by
    intro x
    simp only [ind, hit, g]
    rw [← prod_filter]
    split_ifs with h
    · refine (prod_eq_one fun v hv => ?_).symm
      simp [h v (by simpa using hv)]
    · push Not at h
      obtain ⟨v, hv, hxv⟩ := h
      refine (prod_eq_zero (i := v) (by simpa using hv) ?_).symm
      simp [hxv]
  simp only [pr, ex, hind, wt, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v b => q p v b * g v b),
    ← prod_filter_mul_prod_filter_not univ (fun v => v ∈ A i)]
  rw [prod_eq_one (s := univ.filter fun v => v ∉ A i) fun v hv => by
    simp [g, (mem_filter.1 hv).2, q]]
  rw [mul_one, filter_mem_eq_inter, univ_inter]
  refine prod_congr rfl fun v hv => ?_
  simp [g, hv, q]

include hp0 hp1

omit [DecidableEq I] in
/-- **Harris lower bound**: `Pr[no Bᵢ] ≥ ∏ᵢ (1 - Pr[Bᵢ])`. -/
theorem prod_le_pr_avoid (s : Finset I) : ∏ i ∈ s, (1 - pr p (hit A i)) ≤ pr p (avoid A s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, pr]
    rw [show ind (avoid A ∅) = fun _ => (1 : ℝ) by funext x; simp [ind, avoid], ex_const]
  | insert i s hi ih =>
    rw [prod_insert hi]
    have hsplit : ind (avoid A (insert i s)) =
        fun x => ind (fun x => ¬hit A i x) x * ind (avoid A s) x := by
      funext x
      simp only [ind, avoid, mem_insert, forall_eq_or_imp]
      by_cases h1 : hit A i x <;> by_cases h2 : ∀ j ∈ s, ¬hit A j x <;> simp [h1, h2]
    have hc : pr p (fun x => ¬hit A i x) = 1 - pr p (hit A i) := by
      rw [pr, pr, ← ex_const (p := p) 1, ← ex_sub]
      congr 1
      funext x
      by_cases h : hit A i x <;> simp [ind, h]
    have hH := harris_anti hp0 hp1 (fun x => ind_nonneg _ x) (fun x => ind_nonneg _ x)
      (ind_anti fun x y hxy hy hx => hy (hit_mono A hxy hx))
      (ind_anti fun x y hxy hy => avoid_anti A hxy hy) (F := ind fun x => ¬hit A i x)
      (G := ind (avoid A s))
    have h0 : 0 ≤ 1 - pr p (hit A i) := by
      rw [← hc]
      exact ex_nonneg hp0 hp1 fun x => ind_nonneg _ x
    rw [show pr p (avoid A (insert i s)) = ex p (ind (avoid A (insert i s))) from rfl, hsplit]
    calc (1 - pr p (hit A i)) * ∏ i ∈ s, (1 - pr p (hit A i))
        ≤ (1 - pr p (hit A i)) * pr p (avoid A s) := mul_le_mul_of_nonneg_left ih h0
      _ = ex p (ind fun x => ¬hit A i x) * ex p (ind (avoid A s)) := by rw [← hc]; rfl
      _ ≤ _ := hH

/-- The correlation term `Pr[Bᵢ ∧ Bⱼ]` for `i ≠ j` with `Aᵢ ∩ Aⱼ ≠ ∅`, and `0` otherwise. -/
noncomputable def D (p : V → ℝ) (i j : I) : ℝ :=
  if i ≠ j ∧ ¬Disjoint (A i) (A j) then pr p (fun x => hit A i x ∧ hit A j x) else 0

omit hp0 hp1 in
theorem D_comm (i j : I) : D A p i j = D A p j i := by
  unfold D
  have hiff : (i ≠ j ∧ ¬Disjoint (A i) (A j)) ↔ (j ≠ i ∧ ¬Disjoint (A j) (A i)) := by
    rw [ne_comm, disjoint_comm]
  split_ifs with h h' h'
  · simp only [and_comm]
  · exact absurd (hiff.1 h) h'
  · exact absurd (hiff.2 h') h
  · rfl

omit hp0 hp1 in
theorem D_self (i : I) : D A p i i = 0 := by
  simp [D]

/-- One step of the Boppana–Spencer argument. -/
theorem pr_avoid_insert {i : I} {s : Finset I} (hi : i ∉ s) :
    pr p (avoid A (insert i s)) ≤
      pr p (avoid A s) * (1 - (pr p (hit A i) - ∑ j ∈ s, D A p i j)) := by
  set N := avoid A (s.filter fun j => Disjoint (A i) (A j)) with hN
  set Ds := s.filter fun j => ¬Disjoint (A i) (A j) with hDs
  set c := pr p (hit A i) - ∑ j ∈ Ds, pr p (fun x => hit A i x ∧ hit A j x) with hc
  -- the sum of correlation terms
  have hsumD : ∑ j ∈ s, D A p i j = ∑ j ∈ Ds, pr p (fun x => hit A i x ∧ hit A j x) := by
    rw [hDs, sum_filter]
    refine sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [D, hij]
  rw [hsumD, ← hc]
  -- `Pr[avoid (insert i s)] = Pr[avoid s] - Pr[Bᵢ ∧ avoid s]`
  have h1 : pr p (avoid A (insert i s)) =
      pr p (avoid A s) - pr p (fun x => hit A i x ∧ avoid A s x) := by
    simp only [pr]
    rw [← ex_sub]
    congr 1
    funext x
    simp only [ind, avoid, mem_insert, forall_eq_or_imp]
    by_cases h1 : hit A i x <;> by_cases h2 : ∀ j ∈ s, ¬hit A j x <;> simp [h1, h2]
  -- pointwise lower bound
  have h2 : ∀ x, ind (fun x => hit A i x ∧ N x) x -
      ∑ j ∈ Ds, ind (fun x => (hit A i x ∧ hit A j x) ∧ N x) x ≤
        ind (fun x => hit A i x ∧ avoid A s x) x := by
    intro x
    have hsum0 : 0 ≤ ∑ j ∈ Ds, ind (fun x => (hit A i x ∧ hit A j x) ∧ N x) x :=
      sum_nonneg fun j _ => ind_nonneg _ x
    by_cases hx : hit A i x ∧ N x
    · by_cases hav : avoid A s x
      · have : ind (fun x => hit A i x ∧ avoid A s x) x = 1 := by simp [ind, hx.1, hav]
        rw [this]
        linarith [ind_le_one (fun x => hit A i x ∧ N x) x]
      · simp only [avoid, not_forall, not_not] at hav
        obtain ⟨j, hj, hjx⟩ := hav
        have hjD : j ∈ Ds := by
          rw [hDs, mem_filter]
          refine ⟨hj, fun hd => hx.2 j (mem_filter.2 ⟨hj, hd⟩) hjx⟩
        have hone : 1 ≤ ∑ j ∈ Ds, ind (fun x => (hit A i x ∧ hit A j x) ∧ N x) x := by
          refine le_trans (le_of_eq ?_) (single_le_sum (fun j _ => ind_nonneg _ x) hjD)
          simp [ind, hx.1, hjx, hx.2]
        linarith [ind_le_one (fun x => hit A i x ∧ N x) x,
          ind_nonneg (fun x => hit A i x ∧ avoid A s x) x]
    · have : ind (fun x => hit A i x ∧ N x) x = 0 := by simp [ind, hx]
      rw [this]
      linarith [ind_nonneg (fun x => hit A i x ∧ avoid A s x) x]
  have h3 : pr p (fun x => hit A i x ∧ N x) -
      ∑ j ∈ Ds, pr p (fun x => (hit A i x ∧ hit A j x) ∧ N x) ≤
        pr p (fun x => hit A i x ∧ avoid A s x) := by
    have := ex_le_ex hp0 hp1 h2
    rwa [ex_sub, ex_sum] at this
  -- `Bᵢ` is independent of the events disjoint from it
  have h4 : pr p (fun x => hit A i x ∧ N x) = pr p (hit A i) * pr p N := by
    simp only [pr, ind_and]
    refine ex_mul_of_indep (· ∈ A i) (fun x y hxy => ?_) (fun x y hxy => ?_)
    · have : hit A i x ↔ hit A i y :=
        ⟨fun h v hv => hxy v hv ▸ h v hv, fun h v hv => (hxy v hv).symm ▸ h v hv⟩
      simp only [ind, this]
    · have : N x ↔ N y := by
        simp only [hN, avoid, hit, mem_filter]
        refine forall_congr' fun j => imp_congr_right fun hj => not_congr ?_
        refine forall_congr' fun v => imp_congr_right fun hv => ?_
        rw [hxy v (Finset.disjoint_right.1 hj.2 hv)]
      simp only [ind, this]
  -- Harris for the dependent ones
  have h5 : ∀ j ∈ Ds, pr p (fun x => (hit A i x ∧ hit A j x) ∧ N x) ≤
      pr p (fun x => hit A i x ∧ hit A j x) * pr p N := by
    intro j _
    simp only [pr, ind_and]
    refine harris_mono_anti hp0 hp1 (F := fun x => ind (hit A i) x * ind (hit A j) x)
      (fun x => mul_nonneg (ind_nonneg _ x) (ind_nonneg _ x)) (ind_le_one _) ?_ ?_
    · intro x y hxy
      have := ind_mono (E := fun x => hit A i x ∧ hit A j x)
        (fun x y hxy h => ⟨hit_mono A hxy h.1, hit_mono A hxy h.2⟩) hxy
      simpa only [ind_and] using this
    · exact ind_anti fun x y hxy hy => avoid_anti A hxy hy
  have h6 : pr p (avoid A s) ≤ pr p N := by
    refine ex_le_ex hp0 hp1 fun x => ?_
    by_cases hx : avoid A s x
    · have : N x := fun j hj => hx j (mem_filter.1 hj).1
      simp [ind, hx, this]
    · simp only [ind, hx, ↓reduceIte]
      split_ifs <;> norm_num
  have h7 : pr p N * c ≤ pr p (fun x => hit A i x ∧ avoid A s x) := by
    refine le_trans ?_ h3
    rw [h4, hc, mul_sub, mul_sum]
    have := sum_le_sum h5
    rw [mul_comm]
    refine sub_le_sub_left (le_trans this (le_of_eq (sum_congr rfl fun j _ => ?_))) _
    ring
  have hav0 : 0 ≤ pr p (avoid A s) := ex_nonneg hp0 hp1 fun x => ind_nonneg _ x
  have h8 : pr p (avoid A s) * c ≤ pr p (fun x => hit A i x ∧ avoid A s x) := by
    rcases le_or_gt 0 c with hc0 | hc0
    · exact le_trans (mul_le_mul_of_nonneg_right h6 hc0) h7
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hav0 hc0.le)
        (ex_nonneg hp0 hp1 fun x => ind_nonneg _ x)
  rw [h1]
  nlinarith

/-- Janson's inequality over a finite set `s` of events. -/
theorem pr_avoid_le (s : Finset I) :
    pr p (avoid A s) ≤
      exp (-(∑ i ∈ s, pr p (hit A i)) + (∑ i ∈ s, ∑ j ∈ s, D A p i j) / 2) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, neg_zero, zero_div, add_zero, exp_zero, pr]
    rw [show ind (avoid A ∅) = fun _ => (1 : ℝ) by funext x; simp [ind, avoid], ex_const]
  | insert i s hi ih =>
    set c := pr p (hit A i) - ∑ j ∈ s, D A p i j
    have hstep := pr_avoid_insert A hp0 hp1 hi
    have hav0 : 0 ≤ pr p (avoid A s) := ex_nonneg hp0 hp1 fun x => ind_nonneg _ x
    have hexp : 1 - c ≤ exp (-c) := by linarith [add_one_le_exp (-c)]
    have hsum : ∑ a ∈ insert i s, ∑ b ∈ insert i s, D A p a b =
        2 * ∑ j ∈ s, D A p i j + ∑ a ∈ s, ∑ b ∈ s, D A p a b := by
      rw [sum_insert hi, sum_insert hi, D_self, zero_add]
      simp_rw [sum_insert hi]
      rw [sum_add_distrib]
      simp_rw [D_comm A (p := p) _ i]
      ring
    rw [sum_insert hi, hsum]
    calc pr p (avoid A (insert i s)) ≤ pr p (avoid A s) * (1 - c) := hstep
      _ ≤ pr p (avoid A s) * exp (-c) := mul_le_mul_of_nonneg_left hexp hav0
      _ ≤ exp (-(∑ i ∈ s, pr p (hit A i)) + (∑ i ∈ s, ∑ j ∈ s, D A p i j) / 2) * exp (-c) :=
          mul_le_mul_of_nonneg_right ih (exp_pos _).le
      _ = _ := by
          rw [← exp_add]
          congr 1
          ring

/-- **Janson's inequality.** With `μ = ∑ᵢ Pr[Bᵢ]` and `Δ = ∑_{i ≠ j, Aᵢ ∩ Aⱼ ≠ ∅} Pr[Bᵢ ∧ Bⱼ]`
(ordered pairs), `Pr[no Bᵢ] ≤ exp (-μ + Δ / 2)`. -/
theorem janson [Fintype I] :
    pr p (avoid A univ) ≤ exp (-(∑ i, pr p (hit A i)) + (∑ i, ∑ j, D A p i j) / 2) :=
  pr_avoid_le A hp0 hp1 univ

end Events

end Janson
