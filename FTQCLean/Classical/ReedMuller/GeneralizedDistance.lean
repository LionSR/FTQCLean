/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The minimum distance of generalized Reed–Muller codes

Let `K = GF(q)` and let `p ∈ K[X_0, …, X_{m-1}]` be a nonzero polynomial of total degree at most
`r` with every individual degree at most `q - 1`. Write `r = a (q - 1) + b` with `0 ≤ b < q - 1`.
Then `p` is nonzero on at least

  `GRM.dist q r m = (q - b) q^{m - a - 1}`   (`a < m`),   and `1` otherwise

points of `K^m` (`GRM.dist_le_hammingNorm`): this is the lower half of the theorem of
Kasami–Lin–Peterson and Delsarte–Goethals–MacWilliams on the minimum distance of the generalized
Reed–Muller code `RM_q(r, m)`.

The proof is by induction on `m`. Write `p = ∑_i g_i(X_1, …, X_m) X_0^i` with top degree `t ≤ q - 1`
in `X_0`. The leading coefficient `g_t` is nonzero, reduced, and of total degree at most `r - t`.
At each point `x'` where `g_t(x') ≠ 0` the univariate polynomial `p(·, x')` has degree `t`, hence
at most `t` roots, so

  `wt(p) ≥ (q - t) wt(g_t) ≥ (q - t) · dist q (r - t) (m - 1) ≥ dist q r m`,

the last step being an elementary inequality (`GRM.dist_succ_le`).

## References

* T. Kasami, S. Lin and W. W. Peterson, *New generalizations of the Reed–Muller codes. Part I:
  Primitive codes*, IEEE Trans. Inf. Theory 14 (1968).
* P. Delsarte, J.-M. Goethals and F. J. MacWilliams, *On generalized Reed–Muller codes and their
  relatives*, Inform. Control 16 (1970).
-/

open Finset MvPolynomial

namespace GRM

/-! ### The distance function -/

/-- The minimum distance of `RM_q(r, m)`: `(q - b) q^{m - a - 1}` if `r = a (q - 1) + b`,
`0 ≤ b < q - 1`, `a < m`; and `1` if `r ≥ m (q - 1)`. -/
def dist (q r m : ℕ) : ℕ :=
  if r < m * (q - 1) then (q - r % (q - 1)) * q ^ (m - r / (q - 1) - 1) else 1

theorem div_mod_eq {s A B r : ℕ} (hs : 0 < s) (h : r = s * A + B) (hB : B < s) :
    r / s = A ∧ r % s = B := by
  subst h
  constructor
  · rw [add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hB, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]

/-- The distance in terms of the decomposition `r = a (q - 1) + b`. -/
theorem dist_eq {q r m a b : ℕ} (hr : r = (q - 1) * a + b) (hb : b < q - 1) :
    dist q r m = if a < m then (q - b) * q ^ (m - a - 1) else 1 := by
  obtain ⟨h1, h2⟩ := div_mod_eq (by omega) hr hb
  unfold dist
  rw [h1, h2]
  have : r < m * (q - 1) ↔ a < m := by
    constructor
    · intro h
      by_contra h'
      push Not at h'
      have := Nat.mul_le_mul_right (q - 1) h'
      rw [hr] at h
      nlinarith
    · intro h
      have : (a + 1) * (q - 1) ≤ m * (q - 1) := Nat.mul_le_mul_right _ h
      rw [hr]
      nlinarith
  by_cases h : a < m
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (this.2 h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (this.1 h'))),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem one_le_dist {q r m : ℕ} (hq : 2 ≤ q) : 1 ≤ dist q r m := by
  unfold dist
  split_ifs
  · have h1 : r % (q - 1) < q - 1 := Nat.mod_lt _ (by omega)
    have h2 : 1 ≤ q ^ (m - r / (q - 1) - 1) := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ q - r % (q - 1) := by omega
    nlinarith
  · exact le_rfl

@[simp]
theorem dist_zero_right (q r : ℕ) : dist q r 0 = 1 := by
  simp [dist]

/-- **The key inequality**: `dist q r (m + 1) ≤ (q - t) · dist q (r - t) m` for `t ≤ r` and
`t ≤ q - 1`. -/
theorem dist_succ_le {q r m t : ℕ} (hq : 2 ≤ q) (htr : t ≤ r) (htq : t ≤ q - 1) :
    dist q r (m + 1) ≤ (q - t) * dist q (r - t) m := by
  set s := q - 1 with hs
  have hs0 : 0 < s := by omega
  have hqs : q = s + 1 := by omega
  set a := r / s
  set b := r % s
  have hr : r = s * a + b := (Nat.div_add_mod r s).symm
  have hb : b < s := Nat.mod_lt _ hs0
  rw [dist_eq hr hb]
  by_cases ham : a < m + 1
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ham)]
    have := one_le_dist (q := q) (r := r - t) (m := m) hq
    have : 1 ≤ q - t := by omega
    nlinarith
  rw [ite_eq_left_of_eq_true _ _ (eq_true ham)]
  by_cases htb : t ≤ b
  · -- `r - t = s a + (b - t)`
    have hr' : r - t = s * a + (b - t) := by omega
    rw [dist_eq hr' (by omega)]
    by_cases ham' : a < m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ham')]
      have e : q ^ (m + 1 - a - 1) = q * q ^ (m - a - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [e]
      have key : (q - b) * q ≤ (q - t) * (q - (b - t)) := by
        have hAB : q - b ≤ q - t := by omega
        calc (q - b) * q = (q - b) * (q - t) + (q - b) * t := by
              rw [← mul_add]
              congr 1
              omega
          _ ≤ (q - b) * (q - t) + (q - t) * t := Nat.add_le_add_left (Nat.mul_le_mul_right t hAB) _
          _ = (q - t) * (q - (b - t)) := by
              rw [show q - (b - t) = (q - b) + t by omega]
              ring
      calc (q - b) * (q * q ^ (m - a - 1)) = ((q - b) * q) * q ^ (m - a - 1) := by ring
        _ ≤ ((q - t) * (q - (b - t))) * q ^ (m - a - 1) := Nat.mul_le_mul_right _ key
        _ = _ := by ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ham')]
      have ha : a = m := by omega
      rw [ha, show m + 1 - m - 1 = 0 by omega, pow_zero, mul_one, mul_one]
      omega
  · -- `t > b`: `r - t = s (a - 1) + (s + b - t)`
    push Not at htb
    have ha1 : 1 ≤ a := by
      by_contra h
      push Not at h
      have : a = 0 := Nat.lt_one_iff.1 h
      rw [this, mul_zero, zero_add] at hr
      omega
    have hr' : r - t = s * (a - 1) + (s + b - t) := by
      have : s * a = s * (a - 1) + s := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      omega
    rw [dist_eq hr' (by omega), ite_eq_left_of_eq_true _ _ (eq_true (show a - 1 < m by omega))]
    have e : m + 1 - a - 1 = m - (a - 1) - 1 := by omega
    rw [e]
    have key : q - b ≤ (q - t) * (q - (s + b - t)) := by
      have h1 : q - (s + b - t) = 1 + (t - b) := by omega
      rw [h1]
      have h2 : q - b = (q - t) + (t - b) := by omega
      rw [h2]
      have h3 : 1 ≤ q - t := by omega
      nlinarith
    calc (q - b) * q ^ (m - (a - 1) - 1) ≤ ((q - t) * (q - (s + b - t))) * q ^ (m - (a - 1) - 1) :=
          Nat.mul_le_mul_right _ key
      _ = _ := by ring

/-! ### The lower bound -/

variable {K : Type} [Field K] [Fintype K]

/-- A polynomial is **reduced** if each of its individual degrees is at most `q - 1`. -/
def IsReduced {σ : Type*} (p : MvPolynomial σ K) : Prop :=
  ∀ i, degreeOf i p ≤ Fintype.card K - 1

theorem IsReduced.mem_restrictDegree {σ : Type*} {p : MvPolynomial σ K} (hp : IsReduced p) :
    p ∈ restrictDegree σ K (Fintype.card K - 1) :=
  (MvPolynomial.mem_restrictDegree _ _ _).2 fun s hs i => (degreeOf_le_iff.1 (hp i)) s hs

/-- A nonzero reduced polynomial does not vanish identically on `K^m`. -/
theorem IsReduced.exists_eval_ne_zero {σ : Type} [Finite σ] {p : MvPolynomial σ K}
    (hp : IsReduced p) (hp0 : p ≠ 0) : ∃ x : σ → K, eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp0 (eq_zero_of_eval_eq_zero _ _ p h hp.mem_restrictDegree)

/-- The weight splits over the first coordinate. -/
theorem card_filter_eval_cons [DecidableEq K] {m : ℕ} (p : MvPolynomial (Fin (m + 1)) K) :
    #{x : Fin (m + 1) → K | eval x p ≠ 0} =
      ∑ x' : Fin m → K, #{y : K | eval (Fin.cons y x' : Fin (m + 1) → K) p ≠ 0} := by
  rw [card_eq_sum_ones, sum_filter]
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => K).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  rw [card_eq_sum_ones, sum_filter]
  rfl

/-- At most `t` roots: a univariate polynomial of degree `≤ t` whose `t`-th coefficient is
nonzero vanishes at most `t` times. -/
theorem card_filter_eval_eq_zero_le [DecidableEq K] {f : Polynomial K} {t : ℕ}
    (hdeg : f.natDegree ≤ t)
    (ht : f.coeff t ≠ 0) : #{y : K | f.eval y = 0} ≤ t := by
  have hf : f ≠ 0 := fun h => ht (by rw [h, Polynomial.coeff_zero])
  calc #{y : K | f.eval y = 0} ≤ #f.roots.toFinset := by
        refine card_le_card fun y hy => ?_
        rw [mem_filter] at hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
        exact hy.2
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ t := hdeg

/-- **The generalized Reed–Muller distance bound**: a nonzero reduced polynomial of total degree
at most `r` in `m` variables over `GF(q)` is nonzero on at least `dist q r m` points. -/
theorem dist_le_hammingNorm [DecidableEq K] :
    ∀ (m r : ℕ) (p : MvPolynomial (Fin m) K), IsReduced p →
    p.totalDegree ≤ r → p ≠ 0 → dist (Fintype.card K) r m ≤ hammingNorm fun x => eval x p
  | 0, r, p, hp, _, hp0 => by
    rw [dist_zero_right, Nat.one_le_iff_ne_zero, hammingNorm_ne_zero_iff]
    intro h
    obtain ⟨x, hx⟩ := hp.exists_eval_ne_zero hp0
    exact hx (congrFun h x)
  | m + 1, r, p, hp, hr, hp0 => by
    have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
    set P := finSuccEquiv K m p with hP
    have hP0 : P ≠ 0 := fun h => hp0 ((finSuccEquiv K m).injective (by rw [← hP, h, map_zero]))
    set t := P.natDegree with ht
    set g := P.coeff t with hg
    have hg0 : g ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0
    have htq : t ≤ Fintype.card K - 1 := by
      rw [ht, hP, natDegree_finSuccEquiv]
      exact hp 0
    have hgdeg : g.totalDegree + t ≤ p.totalDegree := totalDegree_coeff_finSuccEquiv_add_le p t hg0
    have hgred : IsReduced g := fun j => (degreeOf_coeff_finSuccEquiv p j t).trans (hp j.succ)
    have IH := dist_le_hammingNorm m (r - t) g hgred (by omega) hg0
    have hstep := dist_succ_le (m := m) hq (show t ≤ r by omega) htq
    refine hstep.trans ?_
    -- count the nonzeros fibre by fibre
    change _ ≤ #{x : Fin (m + 1) → K | eval x p ≠ 0}
    rw [card_filter_eval_cons]
    have hfib : ∀ x' : Fin m → K, eval x' g ≠ 0 →
        Fintype.card K - t ≤ #{y : K | eval (Fin.cons y x' : Fin (m + 1) → K) p ≠ 0} := by
      intro x' hx'
      set f := Polynomial.map (eval x') P
      have hfdeg : f.natDegree ≤ t := Polynomial.natDegree_map_le
      have hft : f.coeff t ≠ 0 := by
        rw [Polynomial.coeff_map]
        exact hx'
      have h1 := card_filter_eval_eq_zero_le hfdeg hft
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset K))
        (fun y => f.eval y = 0)
      rw [card_univ] at h2
      have h3 : ({y : K | eval (Fin.cons y x' : Fin (m + 1) → K) p ≠ 0} : Finset K) =
          ({y : K | ¬ f.eval y = 0} : Finset K) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, f, eval_eq_eval_mv_eval', hP]
      rw [h3]
      omega
    calc (Fintype.card K - t) * dist (Fintype.card K) (r - t) m
        ≤ (Fintype.card K - t) * #{x' : Fin m → K | eval x' g ≠ 0} :=
          Nat.mul_le_mul_left _ IH
      _ = ∑ x' ∈ ({x' : Fin m → K | eval x' g ≠ 0} : Finset _), (Fintype.card K - t) := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x' ∈ ({x' : Fin m → K | eval x' g ≠ 0} : Finset _),
            #{y : K | eval (Fin.cons y x' : Fin (m + 1) → K) p ≠ 0} :=
          sum_le_sum fun x' hx' => hfib x' (mem_filter.1 hx').2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

end GRM
