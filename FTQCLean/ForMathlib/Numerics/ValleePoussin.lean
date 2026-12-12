/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# Alternation and best uniform approximation: de la Vallée Poussin and Chebyshev

Let `x₀ < x₁ < ⋯ < x_{n+1}` and let `p` be a polynomial of degree `≤ n` whose error
`e = p - f` alternates in sign on these points with `|e(xᵢ)| ≥ m`.

* `exists_root_of_mul_neg`: a polynomial changing sign on `[a, b]` has a root in `(a, b)`;
* `eq_zero_of_alternating`: a polynomial of degree `≤ n` cannot alternate in sign on `n + 2`
  points (it would have `n + 1` distinct roots);
* `vallee_poussin` (**de la Vallée Poussin 1910**): every polynomial `q` of degree `≤ n` has
  `|q(xᵢ) - f(xᵢ)| ≥ m` at some node, so its uniform error is at least `m`;
* `chebyshev_best` (**Chebyshev's equioscillation criterion**, sufficiency): if moreover
  `|p - f| ≤ m` on `[a, b] ∋ xᵢ`, then `p` is a best uniform approximation to `f` on `[a, b]`
  among polynomials of degree `≤ n`.

## References

* C. de la Vallée Poussin, *Sur les polynômes d'approximation et la représentation approchée
  d'un angle*, Bull. Acad. Roy. Belgique (1910).
* E. W. Cheney, *Introduction to Approximation Theory*, McGraw–Hill (1966), Ch. 3.
-/

open Polynomial Set

namespace ValleePoussin

/-- A polynomial with a sign change on `[a, b]` has a root in `(a, b)`. -/
lemma exists_root_of_mul_neg (d : ℝ[X]) {a b : ℝ} (hab : a ≤ b)
    (h : d.eval a * d.eval b < 0) : ∃ r ∈ Ioo a b, d.eval r = 0 := by
  have hc : ContinuousOn (fun x => d.eval x) (Icc a b) := d.continuous.continuousOn
  rcases lt_or_gt_of_ne (show d.eval a ≠ 0 by rintro h0; simp [h0] at h) with ha | ha
  · have hb : 0 < d.eval b := by
      by_contra hb; push Not at hb; nlinarith
    obtain ⟨r, hr, e⟩ := intermediate_value_Ioo hab hc ⟨ha, hb⟩
    exact ⟨r, hr, e⟩
  · have hb : d.eval b < 0 := by
      by_contra hb; push Not at hb; nlinarith
    obtain ⟨r, hr, e⟩ := intermediate_value_Ioo' hab hc ⟨hb, ha⟩
    exact ⟨r, hr, e⟩

/-- A polynomial of degree `≤ n` cannot change sign between each consecutive pair of `n + 2`
increasing points. -/
theorem not_alternating {n : ℕ} {x : Fin (n + 2) → ℝ} (hx : StrictMono x) (d : ℝ[X])
    (hd : d.natDegree ≤ n)
    (halt : ∀ i : Fin (n + 1), d.eval (x i.castSucc) * d.eval (x i.succ) < 0) :
    False := by
  have hroot : ∀ i : Fin (n + 1), ∃ r ∈ Ioo (x i.castSucc) (x i.succ), d.eval r = 0 :=
    fun i =>
    exists_root_of_mul_neg d (hx.monotone (Fin.castSucc_le_succ i)) (halt i)
  choose r hr hr0 using hroot
  have hinj : Function.Injective r := by
    have hmono : StrictMono r := by
      intro i j hij
      calc r i < x i.succ := (hr i).2
        _ ≤ x j.castSucc := hx.monotone (Fin.succ_le_castSucc_iff.2 hij)
        _ < r j := (hr j).1
    exact hmono.injective
  have h0 : d = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero d hinj hr0
    (by simp only [Fintype.card_fin]; omega)
  have := halt 0
  simp [h0] at this

/-- If `|u| < m ≤ |e|` then `e - u` has the sign of `e`. -/
lemma mul_sub_pos {e u m : ℝ} (hu : |u| < m) (he : m ≤ |e|) : 0 < e * (e - u) := by
  have h1 : e * u ≤ |e| * |u| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : e * e = |e| * |e| := by rw [← abs_mul, abs_mul_self]
  have h3 : 0 ≤ |u| := abs_nonneg u
  nlinarith

/-- **de la Vallée Poussin**: if the error of `p` alternates on `n + 2` nodes with magnitude
`≥ m`, every polynomial of degree `≤ n` has error `≥ m` at some node. -/
theorem vallee_poussin {n : ℕ} {x : Fin (n + 2) → ℝ} (hx : StrictMono x) (f : ℝ → ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) {m : ℝ}
    (halt : ∀ i : Fin (n + 1),
      (p.eval (x i.castSucc) - f (x i.castSucc)) * (p.eval (x i.succ) - f (x i.succ)) < 0)
    (hm : ∀ i, m ≤ |p.eval (x i) - f (x i)|) {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    ∃ i, m ≤ |q.eval (x i) - f (x i)| := by
  by_contra hcon
  push Not at hcon
  apply not_alternating hx (p - q)
    ((natDegree_sub_le p q).trans (max_le hp hq))
  intro i
  set e := fun j => p.eval (x j) - f (x j)
  set u := fun j => q.eval (x j) - f (x j)
  have hd : ∀ j, (p - q).eval (x j) = e j - u j := fun j => by simp only [eval_sub, e, u]; ring
  rw [hd, hd]
  have h1 := mul_sub_pos (hcon i.castSucc) (hm i.castSucc)
  have h2 := mul_sub_pos (hcon i.succ) (hm i.succ)
  have h3 := halt i
  have hp := mul_pos h1 h2
  change 0 < e i.castSucc * (e i.castSucc - u i.castSucc) * (e i.succ * (e i.succ - u i.succ))
    at hp
  change e i.castSucc * e i.succ < 0 at h3
  by_contra hc
  push Not at hc
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h3.le hc]

/-- **Chebyshev's equioscillation criterion**: an alternating error of maximal magnitude
certifies a best uniform approximation. -/
theorem chebyshev_best {n : ℕ} {x : Fin (n + 2) → ℝ} (hx : StrictMono x) (f : ℝ → ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) {m a b : ℝ}
    (halt : ∀ i : Fin (n + 1),
      (p.eval (x i.castSucc) - f (x i.castSucc)) * (p.eval (x i.succ) - f (x i.succ)) < 0)
    (hm : ∀ i, m ≤ |p.eval (x i) - f (x i)|) (hxab : ∀ i, x i ∈ Icc a b)
    (hsup : ∀ z ∈ Icc a b, |p.eval z - f z| ≤ m) {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    ∃ y ∈ Icc a b, ∀ z ∈ Icc a b, |p.eval z - f z| ≤ |q.eval y - f y| := by
  obtain ⟨i, hi⟩ := vallee_poussin hx f hp halt hm hq
  exact ⟨x i, hxab i, fun z hz => (hsup z hz).trans hi⟩

end ValleePoussin
