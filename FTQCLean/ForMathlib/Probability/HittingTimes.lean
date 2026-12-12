/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.ElectricalNetworks

/-!
# Hitting times: Kac's formula and the commute-time identity

For a Markov chain `P` on a finite state space, expected hitting times of a state `b` are the
solution of the **first-step equations** `h(b) = 0`, `h(x) = 1 + ∑_y P(x, y) h(y)` for `x ≠ b`
(`IsHitting`).

* `kac` (**Kac's lemma**): if `π` is a stationary distribution, the expected return time to `b`,
  `1 + ∑_y P(b, y) h(y)`, equals `1/π(b)`.

For the random walk on a network with symmetric conductances `c`, degrees `deg x = ∑_y c(x, y)`
and total conductance `C = ∑_x deg x` (twice the number of edges for a simple graph):

* `isHitting_iff`: the first-step equations read `∑_y c(x, y)(h(x) - h(y)) = deg x`;
* `commute_time` (**Chandra–Raghavan–Ruzzo–Smolensky–Tiwari**): the commute time between `a` and
  `b` is `h_b(a) + h_a(b) = C · R_eff(a, b)`, where the effective resistance `R_eff(a, b)` is the
  voltage drop `v(a) - v(b)` of any potential driving a unit current from `a` to `b`.

## References

* M. Kac, *On the notion of recurrence in discrete stochastic processes*, Bull. AMS 53 (1947).
* A. K. Chandra, P. Raghavan, W. L. Ruzzo, R. Smolensky, P. Tiwari, *The electrical resistance
  of a graph captures its commute and cover times*, Comput. Complexity 6 (1996).
* D. A. Levin, Y. Peres, E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., AMS (2017),
  §1.5 and §10.3.
-/

open Finset ElectricalNetworks

namespace HittingTimes

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The first-step equations for expected hitting times of `b`. -/
def IsHitting (P : V → V → ℝ) (b : V) (h : V → ℝ) : Prop :=
  h b = 0 ∧ ∀ x, x ≠ b → h x = 1 + ∑ y, P x y * h y

omit [DecidableEq V] in
/-- **Kac's lemma**: the expected return time to `b` is `1/π(b)`. -/
theorem kac {P : V → V → ℝ} {π : V → ℝ} (hπ : ∀ z, ∑ y, π y * P y z = π z)
    (hπ1 : ∑ y, π y = 1) {b : V} {h : V → ℝ} (hh : IsHitting P b h) :
    π b * (1 + ∑ y, P b y * h y) = 1 := by
  have key : ∑ y, π y * (1 + ∑ z, P y z * h z - h y) = 1 := by
    have e1 : ∑ y, π y * ∑ z, P y z * h z = ∑ z, π z * h z := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => by
        rw [← hπ z, sum_mul]; exact sum_congr rfl fun y _ => by ring
    have : ∀ y, π y * (1 + ∑ z, P y z * h z - h y) =
        π y + π y * ∑ z, P y z * h z - π y * h y := fun y => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, e1, hπ1]
    ring
  rw [sum_eq_single b (fun y _ hy => by rw [hh.2 y hy, sub_self, mul_zero]) (by simp),
    hh.1, sub_zero] at key
  exact key

variable (c : V → V → ℝ)

/-- The degree (total conductance) of a vertex. -/
def deg (x : V) : ℝ := ∑ y, c x y

/-- The total conductance `C = ∑ deg`. -/
def total : ℝ := ∑ x, deg c x

/-- The random walk on the network. -/
noncomputable def walk (x y : V) : ℝ := c x y / deg c x

variable {c}

omit [DecidableEq V] in
/-- In conductance form the first-step equations read `∑_y c(x, y)(h(x) - h(y)) = deg x`, i.e.
`lap h x = -deg x`. -/
theorem isHitting_iff (hdeg : ∀ x, 0 < deg c x) (b : V) (h : V → ℝ) :
    IsHitting (walk c) b h ↔ h b = 0 ∧ ∀ x, x ≠ b → lap c h x = -deg c x := by
  refine and_congr Iff.rfl (forall_congr' fun x => imp_congr_right fun _ => ?_)
  have hd := (hdeg x).ne'
  have e : lap c h x = ∑ y, c x y * h y - deg c x * h x := by
    rw [lap, deg, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  have e2 : ∑ y, walk c x y * h y = (∑ y, c x y * h y) / deg c x := by
    rw [div_eq_mul_inv, sum_mul]; exact sum_congr rfl fun y _ => by simp only [walk]; ring
  rw [e, e2]
  constructor
  · intro h1
    rw [h1]; field_simp; ring
  · intro h1
    field_simp
    linarith

omit [DecidableEq V] in
lemma sum_lap (hsymm : ∀ x y, c x y = c y x) (f : V → ℝ) : ∑ x, lap c f x = 0 := by
  simp only [lap, mul_sub, sum_sub_distrib]
  rw [sum_comm (f := fun x y => c x y * f y)]
  rw [sub_eq_zero]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hsymm]

omit [DecidableEq V] in
lemma lap_sub (f g : V → ℝ) (x : V) : lap c (fun y => f y - g y) x = lap c f x - lap c g x := by
  simp only [lap, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring

omit [DecidableEq V] in
lemma lap_smul (a : ℝ) (f : V → ℝ) (x : V) : lap c (fun y => a * f y) x = a * lap c f x := by
  simp only [lap, mul_sum]; exact sum_congr rfl fun y _ => by ring

omit [DecidableEq V] in
lemma lap_sub_const (f : V → ℝ) (k : ℝ) (x : V) : lap c (fun y => f y - k) x = lap c f x := by
  simp only [lap]; exact sum_congr rfl fun y _ => by ring

omit [DecidableEq V] in
/-- The Laplacian of a hitting-time vector at its target. -/
lemma lap_target (hsymm : ∀ x y, c x y = c y x) {b : V} {h : V → ℝ}
    (hh : ∀ x, x ≠ b → lap c h x = -deg c x) : lap c h b = total c - deg c b := by
  classical
  have h0 := sum_lap hsymm h
  rw [← add_sum_erase _ _ (mem_univ b)] at h0
  have : ∑ x ∈ univ.erase b, lap c h x = -∑ x ∈ univ.erase b, deg c x := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun x hx => hh x (ne_of_mem_erase hx)
  have ht : total c = deg c b + ∑ x ∈ univ.erase b, deg c x := by
    rw [total, ← add_sum_erase _ _ (mem_univ b)]
  linarith

/-- **Commute-time identity**: `h_b(a) + h_a(b) = C · (v(a) - v(b))` for any potential `v` with
unit current from `a` to `b`. -/
theorem commute_time (hsymm : ∀ x y, c x y = c y x) (hc : ∀ x y, 0 ≤ c x y)
    (hdeg : ∀ x, 0 < deg c x) {a b : V} (hconn : Connected {b} c) {ha hb : V → ℝ}
    (hha : IsHitting (walk c) a ha) (hhb : IsHitting (walk c) b hb) {v : V → ℝ}
    (hv : ∀ x, lap c v x = (if x = b then 1 else 0) - (if x = a then 1 else 0)) :
    hb a + ha b = total c * (v a - v b) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [hha.1, hhb.1]; simp
  rw [isHitting_iff hdeg] at hha hhb
  have la := lap_target hsymm hha.2
  have lb := lap_target hsymm hhb.2
  -- `u = h_b - h_a - C v` is harmonic everywhere
  set u : V → ℝ := fun x => hb x - ha x - total c * v x
  have hu : ∀ x, lap c u x = 0 := by
    intro x
    have e : lap c u x = lap c hb x - lap c ha x - total c * lap c v x := by
      simp only [u]
      rw [lap_sub (fun y => hb y - ha y), lap_sub, lap_smul]
    rw [e, hv x]
    by_cases hxa : x = a
    · subst hxa
      rw [hhb.2 x hab, la]; simp only [hab, ↓reduceIte]; ring
    by_cases hxb : x = b
    · subst hxb
      rw [lb, hha.2 x (Ne.symm hab)]; simp only [hab.symm, ↓reduceIte]; ring
    · rw [hhb.2 x hxb, hha.2 x hxa]; simp only [hxa, hxb, ↓reduceIte]; ring
  have hw := eq_zero_of_harmonic (B := {b}) (h := fun x => u x - u b) hsymm hc hconn
    (fun x hx => by rw [mem_singleton.1 hx, sub_self])
    (fun x _ => by rw [lap_sub_const, hu x])
  have hua := congrFun hw a
  simp only [u, Pi.zero_apply, hha.1, hhb.1] at hua
  linarith

end HittingTimes
