/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual
import Mathlib.Algebra.Field.ZMod

/-!
# Distance-3 codes with a transversal gate of level `l` have at least `2^(l+1) - 1` qubits

Let `D` be a binary linear code of length `n` whose weights are all divisible by `2^l`, and let
`x` be a word of odd weight such that every `u ∈ D^⊥` with `x · u ≠ 0` has weight at least 3.
Then `n ≥ 2^(l+1) - 1` (`two_pow_succ_le`).

In a CSS code with a transversal gate of level `l` of the diagonal Clifford hierarchy, `D` is the
code of X stabilizers and `x` a logical X operator (`LevelHilbert.lean`). The bound is attained by
the simplex code `D` of dimension `l + 1` with `x` the all-ones word, which is the punctured
Reed–Muller code `[[2^(l+1) - 1, 1, 3]]`. Koutsioumpas, Banfield and Kay (arXiv:2210.14066) state
that this is the smallest distance-3 code with such a gate; this file proves the lower bound for
CSS codes, for every `l`, by one argument rather than by a linear program for each `l`.

## Proof

1. *`|D| > 2^l`* (`not_card_dvd`). Call coordinates `i`, `j` equivalent when the columns `i`, `j`
   of a generator matrix of `D` agree, that is `y_i = y_j` for all `y ∈ D`. If `|D|` divides
   `2^l`, every class of a nonzero column has even size (`even_card_cls`): character orthogonality
   on `D` gives `|D| · #class(i) = -2 ∑_{y ∈ D} (-1)^{y_i} wt y`, which is divisible by `2^{l+1}`.
   Since `Z` has distance 3, `x` vanishes where the column is zero (else `e_i` is a Z logical of
   weight 1) and is constant on each class (else `e_i + e_j` is one of weight 2). So `wt x` is a
   sum of even class sizes, against `wt x` odd.
2. *Plotkin's averaging bound* (`plotkin`). Every nonzero word of `D` has weight at least `2^l`,
   and each nonzero coordinate is `1` on half of `D`, so `2 (|D| - 1) 2^l ≤ n |D|`. With
   `|D| ≥ 2^{l+1}` this gives `n ≥ 2^{l+1} - 1`.

Neither the X distance nor the weights of the coset `x + D` beyond the parity of `wt x` are used.
-/

open Finset

namespace TransversalT.Level

/-- `(-1)^a` for `a ∈ 𝔽₂`. -/
def sg (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  fin_cases a <;> fin_cases b <;> decide

theorem sg_eq (a : ZMod 2) : sg a = 1 - 2 * (if a ≠ 0 then 1 else 0) := by
  fin_cases a <;> decide

theorem eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a; decide

theorem add_ne_zero_of_ne {a b : ZMod 2} (h : a ≠ b) : a + b ≠ 0 := by
  revert a b; decide

theorem add_self' (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A nonzero additive functional on a finite group of binary words is balanced. -/
theorem sum_sg_eq_zero {D : Submodule (ZMod 2) (ι → ZMod 2)} [Fintype D] (f : D → ZMod 2)
    (hf : ∀ a b, f (a + b) = f a + f b) (h : ∃ y, f y ≠ 0) : ∑ y : D, sg (f y) = 0 := by
  obtain ⟨y0, hy0⟩ := h
  have h1 := eq_one_of_ne_zero hy0
  have e := Fintype.sum_equiv (Equiv.addLeft y0) (fun y => sg (f (y0 + y))) (fun y => sg (f y))
    (fun _ => rfl)
  simp only [hf, h1, sg_add] at e
  rw [← Finset.mul_sum] at e
  have : sg 1 = -1 := by decide
  rw [this] at e
  linarith

omit [DecidableEq ι] in
theorem sum_sg_coord (y : ι → ZMod 2) :
    ∑ j, sg (y j) = Fintype.card ι - 2 * (hammingNorm y : ℤ) := by
  simp only [sg_eq, sum_sub_distrib, ← mul_sum, sum_boole, hammingNorm]
  simp

/-- The coordinates whose column in `D` equals that of `i`. -/
def cls (D : Submodule (ZMod 2) (ι → ZMod 2)) [Fintype D] (i : ι) : Finset ι :=
  {j | ∀ y : D, (y : ι → ZMod 2) j = (y : ι → ZMod 2) i}

theorem sum_sg_pair {D : Submodule (ZMod 2) (ι → ZMod 2)} [Fintype D] (i j : ι) :
    ∑ y : D, sg ((y : ι → ZMod 2) i + (y : ι → ZMod 2) j) =
      if j ∈ cls D i then (Fintype.card D : ℤ) else 0 := by
  classical
  split_ifs with hj
  · simp only [cls, mem_filter, mem_univ, true_and] at hj
    simp [hj, add_self', sg]
  · simp only [cls, mem_filter, mem_univ, true_and, not_forall] at hj
    obtain ⟨y, hy⟩ := hj
    refine sum_sg_eq_zero _ (fun a b => ?_) ⟨y, add_ne_zero_of_ne (Ne.symm hy)⟩
    simp only [Submodule.coe_add, Pi.add_apply]
    abel

omit [DecidableEq ι] in
/-- **Columns come in even classes.** If every word of `D` has weight divisible by `2^l` and
`|D|` divides `2^l`, then every nonzero column of a generator matrix of `D` occurs an even number
of times. -/
theorem even_card_cls {D : Submodule (ZMod 2) (ι → ZMod 2)} [Fintype D] {l : ℕ}
    (hdiv : ∀ y : D, 2 ^ l ∣ hammingNorm (y : ι → ZMod 2)) (hcard : Fintype.card D ∣ 2 ^ l)
    (i : ι) (hi : ∃ y : D, (y : ι → ZMod 2) i ≠ 0) : Even #(cls D i) := by
  classical
  have hbal : ∑ y : D, sg ((y : ι → ZMod 2) i) = 0 :=
    sum_sg_eq_zero _ (fun a b => by simp) hi
  have key : (Fintype.card D : ℤ) * #(cls D i) =
      -2 * ∑ y : D, sg ((y : ι → ZMod 2) i) * hammingNorm (y : ι → ZMod 2) := by
    calc (Fintype.card D : ℤ) * #(cls D i)
        = ∑ j, ∑ y : D, sg ((y : ι → ZMod 2) i + (y : ι → ZMod 2) j) := by
          simp only [sum_sg_pair, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
          ring
      _ = ∑ y : D, sg ((y : ι → ZMod 2) i) * ∑ j, sg ((y : ι → ZMod 2) j) := by
          rw [sum_comm]
          simp only [sg_add, mul_sum]
      _ = -2 * ∑ y : D, sg ((y : ι → ZMod 2) i) * hammingNorm (y : ι → ZMod 2) := by
          simp only [sum_sg_coord, mul_sub, sum_sub_distrib, ← sum_mul, hbal, mul_sum]
          ring_nf
          rw [sum_neg_distrib]
  have h1 : (2 : ℤ) ^ (l + 1) ∣ (Fintype.card D : ℤ) * #(cls D i) := by
    rw [key, pow_succ, mul_comm _ (2 : ℤ), neg_mul]
    refine (Int.dvd_neg).2 (mul_dvd_mul_left 2 (dvd_sum fun y _ => ?_))
    exact Dvd.dvd.mul_left (by exact_mod_cast hdiv y) _
  obtain ⟨t, ht⟩ := hcard
  have hpos : (Fintype.card D : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [pow_succ, ← Nat.cast_ofNat, ← Nat.cast_pow, ht, Nat.cast_mul, mul_assoc] at h1
  have h2 := (mul_dvd_mul_iff_left hpos).1 h1
  have h3 : (2 : ℤ) ∣ #(cls D i) := dvd_trans (Dvd.intro_left _ rfl) h2
  exact even_iff_two_dvd.2 (by exact_mod_cast h3)

omit [DecidableEq ι] in
/-- **The X stabilizers are large.** If every word of `D` has weight divisible by `2^l`, if `x`
has odd weight, and if every `u ∈ D^⊥` with `x · u ≠ 0` has weight at least 3, then `|D|` does
not divide `2^l`. -/
theorem not_card_dvd {D : LinearCode (ZMod 2) ι} [Fintype D] {x : ι → ZMod 2} {l : ℕ}
    (hdiv : ∀ y : D, 2 ^ l ∣ hammingNorm (y : ι → ZMod 2)) (hx : Odd (hammingNorm x))
    (hz : ∀ u ∈ D.dual, x ⬝ᵥ u ≠ 0 → 3 ≤ hammingNorm u) : ¬ Fintype.card D ∣ 2 ^ l := by
  classical
  intro hcard
  have hcol : ∀ i, x i ≠ 0 → ∃ y : D, (y : ι → ZMod 2) i ≠ 0 := by
    intro i hi
    by_contra h
    push Not at h
    have hu : Pi.single i 1 ∈ D.dual := LinearCode.mem_dual.2 fun y hy => by
      simpa [dotProduct_single] using h ⟨y, hy⟩
    have := hz _ hu (by simpa [dotProduct_single] using hi)
    simp only [hammingNorm, Pi.single_apply] at this
    exact absurd (this.trans (card_le_one.2 fun a ha b hb => by simp_all)) (by norm_num)
  have hsub : ∀ i, x i ≠ 0 → ∀ j ∈ cls D i, x j ≠ 0 := by
    intro i hi j hj hxj
    have hij : i ≠ j := fun h => hi (h ▸ hxj)
    simp only [cls, mem_filter, mem_univ, true_and] at hj
    have hu : Pi.single i 1 + Pi.single j 1 ∈ D.dual := LinearCode.mem_dual.2 fun y hy => by
      have e := hj ⟨y, hy⟩
      simp only at e
      simp [dotProduct_add, dotProduct_single, e, add_self']
    have h3 := hz _ hu (by simp [dotProduct_add, dotProduct_single, hxj, hi])
    have h2 : hammingNorm ((Pi.single i 1 : ι → ZMod 2) + Pi.single j 1) ≤ 2 := by
      unfold hammingNorm
      calc _ ≤ #({i, j} : Finset ι) := card_le_card fun k hk => by
            simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Pi.single_apply] at hk
            simp only [mem_insert, mem_singleton]
            by_contra h
            push Not at h
            simp [h.1, h.2] at hk
        _ ≤ 2 := card_le_two
    omega
  apply Nat.not_even_iff_odd.2 hx
  rw [hammingNorm, card_eq_sum_card_image (fun i (y : D) => (y : ι → ZMod 2) i)]
  refine even_sum _ fun v hv => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
  simp only [mem_filter, mem_univ, true_and] at hi
  convert even_card_cls hdiv hcard i (hcol i hi) using 2
  ext j
  simp only [cls, mem_filter, mem_univ, true_and, funext_iff]
  exact ⟨fun h => h.2, fun h => ⟨hsub i hi j (by simpa [cls] using h), h⟩⟩

omit [Fintype ι] [DecidableEq ι] in
theorem sum_sg_nonneg {D : Submodule (ZMod 2) (ι → ZMod 2)} [Fintype D] (j : ι) :
    0 ≤ ∑ y : D, sg ((y : ι → ZMod 2) j) := by
  by_cases h : ∃ y : D, (y : ι → ZMod 2) j ≠ 0
  · exact (sum_sg_eq_zero _ (fun a b => by simp) h).ge
  · push Not at h
    simp [h, sg]

omit [DecidableEq ι] in
/-- **Plotkin's averaging bound.** If every nonzero word of `D` has weight at least `w`, then
`2 (|D| - 1) w ≤ n |D|`. -/
theorem plotkin {D : Submodule (ZMod 2) (ι → ZMod 2)} [Fintype D] {w : ℕ}
    (hw : ∀ y : D, y ≠ 0 → w ≤ hammingNorm (y : ι → ZMod 2)) :
    2 * ((Fintype.card D : ℤ) - 1) * w ≤ Fintype.card ι * Fintype.card D := by
  classical
  have h1 : ((Fintype.card D : ℤ) - 1) * w ≤ ∑ y : D, (hammingNorm (y : ι → ZMod 2) : ℤ) := by
    have : ∀ y : D, (w : ℤ) - (if y = 0 then (w : ℤ) else 0) ≤ hammingNorm (y : ι → ZMod 2) := by
      intro y
      split_ifs with hy
      · simp
      · simpa using hw y hy
    calc ((Fintype.card D : ℤ) - 1) * w
        = ∑ y : D, ((w : ℤ) - (if y = 0 then (w : ℤ) else 0)) := by
          rw [sum_sub_distrib, sum_ite_eq']
          simp only [mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
          ring
      _ ≤ _ := sum_le_sum fun y _ => this y
  have h2 : 2 * ∑ y : D, (hammingNorm (y : ι → ZMod 2) : ℤ) =
      Fintype.card ι * Fintype.card D - ∑ j, ∑ y : D, sg ((y : ι → ZMod 2) j) := by
    rw [sum_comm, mul_sum]
    simp only [sum_sg_coord, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    ring
  have h3 : 0 ≤ ∑ j, ∑ y : D, sg ((y : ι → ZMod 2) j) := sum_nonneg fun j _ => sum_sg_nonneg j
  nlinarith

omit [DecidableEq ι] in
/-- **A distance-3 CSS code with a transversal gate of level `l` has at least `2^(l+1) - 1`
qubits.** Let `D` be the X stabilizers, with every weight divisible by `2^l`, let `x` be a
logical X operator of odd weight, and suppose every `u ∈ D^⊥` with `x · u ≠ 0` has weight at
least 3. Then `n ≥ 2^(l+1) - 1`. -/
theorem two_pow_succ_le {D : LinearCode (ZMod 2) ι} {x : ι → ZMod 2} {l : ℕ}
    (hdiv : ∀ y ∈ D, 2 ^ l ∣ hammingNorm y) (hx : Odd (hammingNorm x))
    (hz : ∀ u ∈ D.dual, x ⬝ᵥ u ≠ 0 → 3 ≤ hammingNorm u) :
    2 ^ (l + 1) ≤ Fintype.card ι + 1 := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  have hdiv' : ∀ y : D, 2 ^ l ∣ hammingNorm (y : ι → ZMod 2) := fun y => hdiv y y.property
  have hpow : Fintype.card D = 2 ^ Module.finrank (ZMod 2) D := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := D)
    rw [ZMod.card] at h
    convert h
  have hc : 2 ^ (l + 1) ≤ Fintype.card D := by
    by_contra h
    push Not at h
    rw [hpow] at h
    have hk : Module.finrank (ZMod 2) D ≤ l := by
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h
      omega
    exact not_card_dvd hdiv' hx hz (hpow ▸ pow_dvd_pow 2 hk)
  have hw : ∀ y : D, y ≠ 0 → 2 ^ l ≤ hammingNorm (y : ι → ZMod 2) := fun y hy =>
    Nat.le_of_dvd (hammingNorm_pos_iff.2 ((Submodule.coe_eq_zero).not.2 hy)) (hdiv' y)
  have hp := plotkin hw
  have hc' : (2 : ℤ) ^ (l + 1) ≤ Fintype.card D := by exact_mod_cast hc
  by_contra hn
  push Not at hn
  have hn' : (Fintype.card ι : ℤ) + 2 ≤ 2 ^ (l + 1) := by exact_mod_cast hn
  push_cast at hp
  rw [pow_succ] at hc' hn'
  have hP : (0 : ℤ) < 2 ^ l := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hn' (by positivity : (0 : ℤ) ≤ Fintype.card D)]

end TransversalT.Level
