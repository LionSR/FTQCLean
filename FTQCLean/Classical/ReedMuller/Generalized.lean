/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ReedMuller.GeneralizedDistance

/-!
# Generalized Reed–Muller codes and their minimum distance

The **generalized Reed–Muller code** `RM_q(r, m)` (`GRM.code`) is the space of evaluation
vectors on `K^m`, `K = GF(q)`, of reduced polynomials (individual degrees at most `q - 1`) of total
degree at most `r`.

**Minimum distance** (Kasami–Lin–Peterson, Delsarte–Goethals–MacWilliams). Write
`r = a (q - 1) + b` with `0 ≤ b < q - 1`. For `r < m (q - 1)` the minimum distance of
`RM_q(r, m)` is exactly `(q - b) q^{m - a - 1}`:

* every nonzero codeword has at least that weight (`GRM.dist_le_hammingNorm_of_mem`, from
  `GRM.dist_le_hammingNorm`);
* the codeword of `∏_{i < a} (1 - X_i^{q-1}) · ∏_{c ∈ B} (X_a - c)`, `|B| = b`, which is nonzero
  exactly when `x_0 = ⋯ = x_{a-1} = 0` and `x_a ∉ B`, attains it
  (`GRM.exists_mem_hammingNorm_eq`).

For `q = 2` this recovers the distance `2^{m - r}` of the binary Reed–Muller code; for `m = 1`
it is the Reed–Solomon distance `q - r`.

## References

* T. Kasami, S. Lin and W. W. Peterson, *New generalizations of the Reed–Muller codes. Part I:
  Primitive codes*, IEEE Trans. Inf. Theory 14 (1968).
* P. Delsarte, J.-M. Goethals and F. J. MacWilliams, *On generalized Reed–Muller codes and their
  relatives*, Inform. Control 16 (1970).
-/

open Finset MvPolynomial

namespace GRM

variable {K : Type} [Field K] [Fintype K]

/-- `1 - x^{q-1}` is the indicator of `x = 0`. -/
theorem one_sub_pow_card_sub_one [DecidableEq K] (x : K) :
    1 - x ^ (Fintype.card K - 1) = if x = 0 then 1 else 0 := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  split_ifs with h
  · rw [h, zero_pow (by omega), sub_zero]
  · rw [FiniteField.pow_card_sub_one_eq_one x h, sub_self]

/-- The `K`-linear span of the evaluation vectors of reduced polynomials of total degree at
most `r` in `m` variables: the generalized Reed–Muller code `RM_q(r, m)`. -/
noncomputable def code (K : Type) [Field K] [Fintype K] (m r : ℕ) :
    Submodule K ((Fin m → K) → K) :=
  (restrictDegree (Fin m) K (Fintype.card K - 1) ⊓ restrictTotalDegree (Fin m) K r).map
    (evalₗ K (Fin m))

theorem isReduced_of_mem {σ : Type} {p : MvPolynomial σ K}
    (hp : p ∈ restrictDegree σ K (Fintype.card K - 1)) : IsReduced p :=
  fun i => degreeOf_le_iff.2 fun s hs => (MvPolynomial.mem_restrictDegree _ _ _).1 hp s hs i

/-- **The minimum-distance lower bound for `RM_q(r, m)`.** -/
theorem dist_le_hammingNorm_of_mem [DecidableEq K] {m r : ℕ} {c : (Fin m → K) → K}
    (hc : c ∈ code K m r) (hc0 : c ≠ 0) : dist (Fintype.card K) r m ≤ hammingNorm c := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hc
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hc0 (map_zero _)
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hp
  exact dist_le_hammingNorm m r p (isReduced_of_mem h1) ((mem_restrictTotalDegree _ _ _).1 h2) hp0

/-! ### The extremal codeword -/

/-- `∏_{i < a} (1 - X_i^{q-1}) · ∏_{c ∈ B} (X_a - c)`. -/
noncomputable def extremal (m a : ℕ) (ha : a < m) (B : Finset K) : MvPolynomial (Fin m) K :=
  (∏ i ∈ ({i : Fin m | i.val < a} : Finset _), (1 - X i ^ (Fintype.card K - 1))) *
    ∏ c ∈ B, (X ⟨a, ha⟩ - C c)

variable {m a : ℕ} {ha : a < m} {B : Finset K}

theorem eval_extremal_ne_zero (x : Fin m → K) :
    eval x (extremal m a ha B) ≠ 0 ↔ (∀ i : Fin m, i.val < a → x i = 0) ∧ x ⟨a, ha⟩ ∉ B := by
  classical
  rw [extremal, map_mul, map_prod, map_prod, mul_ne_zero_iff, prod_ne_zero_iff, prod_ne_zero_iff]
  simp only [map_sub, map_one, map_pow, eval_X, eval_C, one_sub_pow_card_sub_one, mem_filter,
    mem_univ, true_and, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, sub_eq_zero]
  exact and_congr Iff.rfl ⟨fun h hm => h _ hm rfl, fun h c hc he => h (he ▸ hc)⟩

theorem card_extremal [DecidableEq K] :
    #{x : Fin m → K | eval x (extremal m a ha B) ≠ 0} =
      (Fintype.card K - #B) * Fintype.card K ^ (m - a - 1) := by
  classical
  set S : Fin m → Finset K := fun i =>
    if i.val < a then {0} else if i.val = a then univ \ B else univ
  have hset : ({x : Fin m → K | eval x (extremal m a ha B) ≠ 0} : Finset _) =
      Fintype.piFinset S := by
    ext x
    rw [mem_filter, Fintype.mem_piFinset, eval_extremal_ne_zero]
    simp only [mem_univ, true_and, S]
    constructor
    · rintro ⟨h1, h2⟩ i
      split_ifs with hi hi'
      · exact mem_singleton.2 (h1 i hi)
      · have : i = ⟨a, ha⟩ := Fin.ext hi'
        subst this
        simpa using h2
      · exact mem_univ _
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i
        rw [ite_eq_left hi] at this
        exact mem_singleton.1 this
      · have := h ⟨a, ha⟩
        simp only [lt_irrefl, ite_false, ite_true] at this
        simpa using this
  rw [hset, Fintype.card_piFinset]
  set g : ℕ → ℕ := fun k => if k < a then 1 else if k = a then Fintype.card K - #B
    else Fintype.card K
  have hg : ∀ i : Fin m, #(S i) = g i.val := by
    intro i
    simp only [S, g]
    split_ifs <;> simp [card_sdiff_of_subset (subset_univ B)]
  rw [Fintype.prod_congr _ _ hg, Fin.prod_univ_eq_prod_range g m]
  obtain ⟨k, hk⟩ : ∃ k, m = a + (k + 1) := ⟨m - a - 1, by omega⟩
  rw [hk, prod_range_add, prod_range_succ', show a + (k + 1) - a - 1 = k by omega]
  have h1 : ∏ x ∈ range a, g x = 1 := prod_eq_one fun x hx => by
    simp [g, mem_range.1 hx]
  have h2 : ∏ x ∈ range k, g (a + (x + 1)) = Fintype.card K ^ k := by
    rw [prod_congr rfl fun x _ => show g (a + (x + 1)) = Fintype.card K by
      simp only [g]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)], prod_const, card_range]
  have h3 : g (a + 0) = Fintype.card K - #B := by simp [g]
  rw [h1, h2, h3, one_mul, mul_comm]

theorem isReduced_extremal (hB : #B ≤ Fintype.card K - 1) : IsReduced (extremal m a ha B) := by
  classical
  intro j
  set n := Fintype.card K - 1
  have hA : degreeOf j (∏ i ∈ ({i : Fin m | i.val < a} : Finset _), (1 - X i ^ n) :
      MvPolynomial (Fin m) K) ≤ if j.val < a then n else 0 := by
    refine (degreeOf_prod_le _ _ _).trans ?_
    have hterm : ∀ i : Fin m, degreeOf j (1 - X i ^ n : MvPolynomial (Fin m) K) ≤
        if j = i then n else 0 := by
      intro i
      refine (degreeOf_sub_le _ _ _).trans ?_
      rw [degreeOf_one, Nat.zero_max]
      refine (degreeOf_pow_le _ _ _).trans ?_
      rw [degreeOf_X]
      split_ifs <;> simp
    refine (sum_le_sum fun i _ => hterm i).trans ?_
    rw [sum_ite_eq]
    simp only [mem_filter, mem_univ, true_and]
    exact le_rfl
  have hB' : degreeOf j (∏ c ∈ B, (X ⟨a, ha⟩ - C c) : MvPolynomial (Fin m) K) ≤
      if j = ⟨a, ha⟩ then #B else 0 := by
    refine (degreeOf_prod_le _ _ _).trans ?_
    have hterm : ∀ c : K, degreeOf j (X ⟨a, ha⟩ - C c : MvPolynomial (Fin m) K) ≤
        if j = ⟨a, ha⟩ then 1 else 0 := by
      intro c
      refine (degreeOf_sub_le _ _ _).trans ?_
      rw [degreeOf_C, Nat.max_zero, degreeOf_X]
    refine (sum_le_sum fun c _ => hterm c).trans ?_
    rw [sum_const, smul_eq_mul]
    split_ifs <;> simp
  refine (degreeOf_mul_le _ _ _).trans ?_
  refine (Nat.add_le_add hA hB').trans ?_
  by_cases hj : j.val < a
  · have : j ≠ ⟨a, ha⟩ := fun h => by rw [h] at hj; exact lt_irrefl _ hj
    rw [ite_eq_left hj, ite_eq_right this, add_zero]
  · rw [ite_eq_right hj, zero_add]
    split_ifs <;> omega

theorem totalDegree_extremal : (extremal m a ha B).totalDegree ≤
    a * (Fintype.card K - 1) + #B := by
  classical
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_finsetProd _ _).trans ?_
    have hterm : ∀ i : Fin m,
        (1 - X i ^ (Fintype.card K - 1) : MvPolynomial (Fin m) K).totalDegree ≤
          Fintype.card K - 1 := by
      intro i
      refine (totalDegree_sub _ _).trans ?_
      rw [totalDegree_one, totalDegree_X_pow, Nat.zero_max]
    refine (sum_le_sum fun i _ => hterm i).trans ?_
    rw [sum_const, smul_eq_mul, Fin.card_filter_val_lt, Nat.min_eq_right ha.le]
  · refine (totalDegree_finsetProd _ _).trans ?_
    have hterm : ∀ c : K, (X ⟨a, ha⟩ - C c : MvPolynomial (Fin m) K).totalDegree ≤ 1 := by
      intro c
      refine (totalDegree_sub_C_le _ _).trans ?_
      rw [totalDegree_X]
    refine (sum_le_sum fun c _ => hterm c).trans ?_
    rw [sum_const, smul_eq_mul, mul_one]

/-- **Sharpness**: for `r < m (q - 1)` some codeword of `RM_q(r, m)` has weight exactly
`dist q r m`. -/
theorem exists_mem_hammingNorm_eq [DecidableEq K] {m r : ℕ}
    (hr : r < m * (Fintype.card K - 1)) :
    ∃ c ∈ code K m r, c ≠ 0 ∧ hammingNorm c = dist (Fintype.card K) r m := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  set s := Fintype.card K - 1
  set a := r / s
  set b := r % s
  have hrab : r = s * a + b := (Nat.div_add_mod r s).symm
  have hb : b < s := Nat.mod_lt _ (by omega)
  have ha : a < m := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_left s h
    rw [mul_comm] at hr
    omega
  obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Finset K)) (n := b)
    (by rw [card_univ]; omega)
  set p := extremal m a ha B
  have hw : hammingNorm (fun x => eval x p) = (Fintype.card K - b) * Fintype.card K ^ (m - a - 1)
      := by
    rw [← hB]
    exact card_extremal
  have hd : dist (Fintype.card K) r m = (Fintype.card K - b) * Fintype.card K ^ (m - a - 1) := by
    rw [dist_eq hrab hb, ite_eq_left ha]
  refine ⟨fun x => eval x p, Submodule.mem_map.2 ⟨p, Submodule.mem_inf.2 ⟨?_, ?_⟩, rfl⟩,
    fun h0 => ?_, by rw [hw, hd]⟩
  · exact (isReduced_extremal (by omega)).mem_restrictDegree
  · rw [mem_restrictTotalDegree]
    refine totalDegree_extremal.trans ?_
    rw [hB, hrab, mul_comm]
  · have h1 : 0 < hammingNorm (fun x => eval x p) := by
      rw [hw]
      have : 0 < Fintype.card K ^ (m - a - 1) := pow_pos (by omega) _
      have : 0 < Fintype.card K - b := by omega
      positivity
    rw [h0, hammingNorm_zero] at h1
    exact lt_irrefl _ h1

end GRM
