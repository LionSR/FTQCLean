/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum

/-!
# Sampling a linear map on a list of independent arguments

Write the arguments as polynomials f_i. We show that testing them
at X^h for h from one to the number of arguments separates every
polynomial relation on the outputs. The coefficient field is arbitrary.
-/

open Finset Polynomial Equiv Matrix

namespace Reliability.DilatedRows

noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

/-- Exponents for the different tests. -/
def exponent (i : Fin n) : ℕ := i.val + 1

/-- Each column consists of the dilations of one polynomial. -/
def tests (f : Fin n → K[X]) : Matrix (Fin n) (Fin n) K[X] :=
  Matrix.of fun i j ↦ expand K (exponent i) (f j)

private theorem largest {d : Fin n → ℕ} (hd : StrictMono d) {σ : Perm (Fin n)}
    (hs : σ ≠ 1) : ∑ i, d i * exponent (σ i) < ∑ i, d i * exponent i := by
  have he : StrictMono (exponent (n := n)) :=
    fun _ _ h ↦ Nat.succ_lt_succ h
  apply (hd.monotone.monovary he.monotone).sum_mul_comp_perm_lt_sum_mul_iff.mpr
  intro h
  have hm : Monotone (exponent ∘ σ) := hd.trans_monovary h.symm
  have eq := Tuple.comp_sort_eq_comp_iff_monotone.mpr hm
  rw [Tuple.sort_eq_refl_iff_monotone.mpr he.monotone] at eq
  apply hs
  apply Equiv.ext
  intro i
  exact he.injective (congrFun eq i)

theorem sorted {f : Fin n → K[X]} (hf : ∀ i, f i ≠ 0)
    (hd : StrictMono fun i ↦ (f i).natDegree) : (tests f).det ≠ 0 := by
  let d := ∑ i, (f i).natDegree * exponent i
  have hn : ∀ i j, tests f i j ≠ 0 :=
    fun i j ↦ (expand_ne_zero (Nat.succ_pos i.val)).mpr (hf j)
  have he : ∀ σ : Perm (Fin n),
      (∏ i, tests f (σ i) i).natDegree = ∑ i, (f i).natDegree * exponent (σ i) := by
    intro σ
    rw [natDegree_prod _ _ (fun i _ ↦ hn _ i)]
    simp [tests, natDegree_expand]
  have hc : (tests f).det.coeff d ≠ 0 := by
    rw [Matrix.det_apply', finsetSum_coeff, Finset.sum_eq_single 1]
    · have hdeg : (∏ i, tests f i i).natDegree = d := he 1
      have hprod : ∏ i, tests f i i ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hn i i)
      simpa only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply,
        ← hdeg, coeff_natDegree] using leadingCoeff_ne_zero.mpr hprod
    · intro σ _ hs
      apply coeff_eq_zero_of_natDegree_lt
      refine lt_of_le_of_lt (natDegree_mul_le) ?_
      rw [natDegree_intCast, zero_add, he]
      exact largest hd hs
    · simp
  intro h
  exact hc (by rw [h, coeff_zero])

theorem distinct {f : Fin n → K[X]} (hf : ∀ i, f i ≠ 0)
    (hd : Function.Injective fun i ↦ (f i).natDegree) : (tests f).det ≠ 0 := by
  let σ := Tuple.sort fun i ↦ (f i).natDegree
  have hm := (Tuple.monotone_sort fun i ↦ (f i).natDegree).strictMono_of_injective
    (hd.comp σ.injective)
  have hx : ((tests f).submatrix id σ).det ≠ 0 :=
    sorted (f := f ∘ σ) (fun i ↦ hf _) hm
  rw [Matrix.det_permute'] at hx
  exact right_ne_zero_of_mul hx

private theorem lower {f : Fin n → K[X]} (hf : LinearIndependent K f) {i j : Fin n}
    (hne : i ≠ j) (he : (f i).natDegree = (f j).natDegree) :
    ∃ g : Fin n → K[X], LinearIndependent K g ∧
      (∑ l, (g l).natDegree) < (∑ l, (f l).natDegree) ∧ (tests g).det = (tests f).det := by
  let c := -(f i).leadingCoeff / (f j).leadingCoeff
  let p := f i + c • f j
  let g := Function.update f i p
  have hg : LinearIndependent K g := by
    refine hf.update i p ⟨1, one_mem _, Finsupp.single i 1 + Finsupp.single j c, ?_, ?_⟩
    · simp [hne.symm]
    · simp [p]
  have hdeg : p.natDegree < (f i).natDegree := by
    apply lt_of_le_of_ne
    · exact (natDegree_add_le _ _).trans
        (max_le le_rfl ((natDegree_smul_le _ _).trans he.ge))
    intro heq
    have hn : p ≠ 0 := by simpa [g] using hg.ne_zero i
    have hj := leadingCoeff_ne_zero.mpr (hf.ne_zero j)
    apply leadingCoeff_ne_zero.mpr hn
    rw [leadingCoeff, heq, show p = f i + c • f j from rfl, coeff_add,
      Polynomial.smul_eq_C_mul, coeff_C_mul,
      coeff_natDegree, he, coeff_natDegree, div_mul_cancel₀ _ hj, add_neg_cancel]
  refine ⟨g, hg, ?_, ?_⟩
  · apply Finset.sum_lt_sum
    · intro l _
      by_cases hl : l = i
      · simpa [g, hl] using hdeg.le
      simp [g, hl]
    · exact ⟨i, mem_univ _, by simpa [g] using hdeg⟩
  · have eq : tests g = (tests f).updateCol i (fun k ↦ tests f k i + c • tests f k j) := by
      ext k l : 1
      rw [Matrix.updateCol_apply]
      by_cases h : l = i
      · simp [tests, g, h, p]
      simp [tests, g, h]
    rw [eq]
    simpa only [smul_eq_mul, Polynomial.smul_eq_C_mul] using
      Matrix.det_updateCol_add_smul_self (tests f) hne (C c)

/-- Independent coefficient columns give a nonsingular matrix over the polynomial ring. -/
theorem determinant {f : Fin n → K[X]} (hf : LinearIndependent K f) : (tests f).det ≠ 0 := by
  generalize he : (∑ i, (f i).natDegree) = m
  induction m using Nat.strong_induction_on generalizing f with
  | ind m ih =>
    by_cases hd : Function.Injective fun i ↦ (f i).natDegree
    · exact distinct hf.ne_zero hd
    unfold Function.Injective at hd
    push Not at hd
    obtain ⟨i, j, hdeg, hne⟩ := hd
    obtain ⟨g, hg, hlt, hdet⟩ := lower hf hne hdeg
    rw [← hdet]
    exact ih _ (hlt.trans_eq he) hg rfl

/-- No nonzero polynomial relation can hold at all the indicated substitutions. -/
theorem separate {f : Fin n → K[X]} (hf : LinearIndependent K f) (g : Fin n → K[X])
    (h : ∀ i : Fin n, ∑ j, expand K (i.val + 1) (f j) * g j = 0) : g = 0 := by
  apply Matrix.mulVec_injective_of_det_ne_zero (determinant hf)
  rw [Matrix.mulVec_zero]
  exact funext h

/-- The entry at (i,j),(h,l) is the coefficient of the random bit
c_{h,l} in the jth output on the ith argument. -/
def samples (f : Fin n → K[X]) (a b : ℕ) :
    Matrix (Fin n × Fin b) (Fin n × Fin (a * n + b)) K :=
  Matrix.of fun ij hl ↦ (tests f hl.1 ij.1 * X ^ ij.2.val).coeff hl.2.val

private theorem combine (f : Fin n → K[X]) {b : ℕ} (c : Fin n × Fin b → K)
    (h : Fin n) (l : ℕ) :
    (∑ i, tests f h i * (∑ j : Fin b, C (c (i, j)) * X ^ j.val)).coeff l =
    ∑ ij : Fin n × Fin b, c ij * (tests f h ij.1 * X ^ ij.2.val).coeff l := by
  rw [Fintype.sum_prod_type, finsetSum_coeff]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, finsetSum_coeff]
  exact sum_congr rfl fun j _ ↦ by rw [mul_left_comm, coeff_C_mul]

theorem independent {f : Fin n → K[X]} (hf : LinearIndependent K f) {a : ℕ}
    (ha : ∀ i, (f i).natDegree ≤ a) (b : ℕ) :
    LinearIndependent K (samples f a b).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let g : Fin n → K[X] := fun i ↦ ∑ j : Fin b, C (c (i, j)) * X ^ j.val
  have hg : g = 0 := by
    refine separate hf g fun h ↦ ?_
    ext l
    change (∑ i, tests f h i * g i).coeff l = _
    rw [coeff_zero, show g = _ from rfl, combine]
    by_cases hl : l < a * n + b
    · have he := congrFun hc (h, ⟨l, hl⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
      exact he
    · refine sum_eq_zero fun ij _ ↦ ?_
      apply mul_eq_zero_of_right
      apply coeff_eq_zero_of_natDegree_lt
      refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [tests, Matrix.of_apply, natDegree_expand, natDegree_X_pow]
      exact lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul (ha _)
        (Nat.succ_le_iff.mpr h.isLt)) ij.2.isLt) (Nat.le_of_not_gt hl)
  rintro ⟨i, j⟩
  have he := congrArg (fun p : K[X] ↦ p.coeff j.val) (congrFun hg i)
  simpa [g, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using he

/-- All output arrays are attained. -/
theorem onto {f : Fin n → K[X]} (hf : LinearIndependent K f) {a : ℕ}
    (ha : ∀ i, (f i).natDegree ≤ a) (b : ℕ) :
    Function.Surjective (samples f a b).mulVec :=
  (independent hf ha b).mulVec_surjective

/-- Any two output arrays arise equally often from a uniform choice
of the independent coefficients over a finite field. -/
theorem uniform [Finite K] {f : Fin n → K[X]} (hf : LinearIndependent K f) {a b : ℕ}
    (ha : ∀ i, (f i).natDegree ≤ a) (x y : Fin n × Fin b → K) :
    Nat.card {c // (samples f a b).mulVec c = x} =
      Nat.card {c // (samples f a b).mulVec c = y} := by
  obtain ⟨d, hd⟩ := onto hf ha b (y - x)
  refine Nat.card_congr ((Equiv.addRight d).subtypeEquiv ?_)
  intro c
  rw [Equiv.coe_addRight, Matrix.mulVec_add, hd]
  exact ⟨fun h ↦ by rw [h, add_sub_cancel], fun h ↦
    add_right_cancel (h.trans (add_sub_cancel _ _).symm)⟩

end

end Reliability.DilatedRows
