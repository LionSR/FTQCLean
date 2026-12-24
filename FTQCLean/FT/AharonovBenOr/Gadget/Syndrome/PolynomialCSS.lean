/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ReedSolomon
import FTQCLean.Stabilizer.Qudit
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.BigOperators
import Std

/-!
# The polynomial CSS code

Interpolation, erasure and dual distance, the distance of the polynomial CSS code, and the
arithmetic of the spread budget in Lemma 9.
-/

section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace FTQCLean.AharonovBenOr

/-!
## Interpolation at zero in the Aharonov–Ben-Or polynomial code

The logical label of a polynomial word is its evaluation at zero.
Here the same Lagrange weights reconstruct products and underpin the
row-wise degree reduction in preprint §§5.2–5.3. Physical fault spread
is not implied by the algebraic identities.
-/

section

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

/-- Linear reconstruction weights for the zero evaluation, using all
the given nodes. -/
noncomputable def zeroWeight (α : I → K) (j : I) : K :=
  (Lagrange.basis Finset.univ α j).eval 0

/-- Equation (5.11) of the preprint, with the strict degree condition
and the actual interpolation nodes explicit. -/
theorem sum_zeroWeight_eval (α : I → K) (hα : Function.Injective α)
    (f : K[X]) (hf : f.degree < Fintype.card I) :
    (∑ j, zeroWeight α j * f.eval (α j)) = f.eval 0 := by
  have he := Lagrange.eq_interpolate (s := (univ : Finset I)) (v := α)
    hα.injOn (by simpa only [Finset.card_univ] using hf)
  nth_rw 2 [he]
  simp [zeroWeight, Lagrange.interpolate, eval_finsetSum, mul_comm]

/-- Logical label reconstructed from a pointwise product. The
condition on the sum of degrees must be enforced before using the
transversal multiplication identity. -/
theorem sum_zeroWeight_eval_mul (α : I → K) (hα : Function.Injective α)
    (f g : K[X]) (hfg : (f * g).degree < Fintype.card I) :
    (∑ j, zeroWeight α j * (f.eval (α j) * g.eval (α j))) = f.eval 0 * g.eval 0 := by
  simpa only [eval_mul] using sum_zeroWeight_eval α hα (f * g) hfg

/-- The weighted cubic phase is constant on each triple of polynomial
code cosets when their product stays in the reconstruction range. -/
theorem sum_zeroWeight_eval_triple (α : I → K) (hα : Function.Injective α)
    (f g h : K[X]) (hdeg : (f * g * h).degree < Fintype.card I) :
    (∑ j, zeroWeight α j * (f.eval (α j) * g.eval (α j) * h.eval (α j))) =
      f.eval 0 * g.eval 0 * h.eval 0 := by
  simpa only [eval_mul] using sum_zeroWeight_eval α hα (f * g * h) hdeg

omit [DecidableEq I] in
theorem poly_mul_in_range {d e : Nat} {f g : K[X]}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e) (hde : d + e < Fintype.card I) :
    (f * g).degree < Fintype.card I := by
  exact (degree_le_of_natDegree_le (natDegree_mul_le.trans (Nat.add_le_add hf hg))).trans_lt
    (by exact_mod_cast hde)

end

/-!
## Polynomial completion and the dual-distance step

Prescribing a logical evaluation at zero and arbitrary values on a
subset of nonzero nodes consumes at most the size of that subset in
degree. Consequently no nonzero vector supported on at most `d`
locations is orthogonal to all degree-`d` zero-label words.

This is the interpolation content in the polynomial-code distance
theorem, distinct from a fault-tolerant circuit for recovery.
-/

section

variable {K I : Type} [Field K] [DecidableEq I]

/-- Fill a specified logical label and a subset of physical coordinates. -/
noncomputable def fillZeroAnd (nodes : I → K) (s : Finset I) (label : K)
    (value : I → K) : K[X] :=
  C label + X * Lagrange.interpolate s nodes (fun i => (value i - label) / nodes i)

@[simp] theorem eval_zero_fillZeroAnd (nodes : I → K) (s : Finset I) (label : K)
    (value : I → K) : (fillZeroAnd nodes s label value).eval 0 = label := by
  simp [fillZeroAnd]

theorem eval_fillZeroAnd_at_node (nodes : I → K) {s : Finset I}
    (hnodes : Set.InjOn nodes s) {i : I} (hi : i ∈ s) (h0 : nodes i ≠ 0)
    (label : K) (value : I → K) :
    (fillZeroAnd nodes s label value).eval (nodes i) = value i := by
  rw [fillZeroAnd, eval_add, eval_C, eval_mul, eval_X,
    Lagrange.eval_interpolate_at_node _ hnodes hi]
  rw [mul_comm (nodes i), div_mul_cancel₀ _ h0]
  simp

theorem natDegree_fillZeroAnd_le (nodes : I → K) (s : Finset I)
    (hnodes : Set.InjOn nodes s) (label : K) (value : I → K) :
    (fillZeroAnd nodes s label value).natDegree ≤ s.card := by
  unfold fillZeroAnd
  refine natDegree_add_le_of_degree_le (by simp) ?_
  let g := Lagrange.interpolate s nodes (fun i => (value i - label) / nodes i)
  by_cases hg : g = 0
  · change (X * g).natDegree ≤ s.card
    simp [hg]
  · have hlt : g.natDegree < s.card :=
      (natDegree_lt_iff_degree_lt hg).mpr (Lagrange.degree_interpolate_lt _ hnodes)
    change (X * g).natDegree ≤ s.card
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    omega

omit [DecidableEq I] in
/-- A word completion can choose raw values arbitrarily on up to
`d` specified nonzero nodes while holding the logical label fixed. -/
theorem exists_polynomial_completion (nodes : I → K) (s : Finset I)
    (hnodes : Set.InjOn nodes s) (h0 : ∀ i ∈ s, nodes i ≠ 0) {d : Nat}
    (hcard : s.card ≤ d) (label : K) (value : I → K) :
    ∃ f : K[X], f.natDegree ≤ d ∧ f.eval 0 = label ∧
      ∀ i ∈ s, f.eval (nodes i) = value i := by
  classical
  exact ⟨fillZeroAnd nodes s label value, (natDegree_fillZeroAnd_le nodes s hnodes _ _).trans hcard,
    eval_zero_fillZeroAnd _ _ _ _, fun i hi => eval_fillZeroAnd_at_node _ hnodes hi (h0 i hi) _ _⟩

omit [DecidableEq I] in
/-- The dual of the zero-label evaluation code has no nonzero word of
weight at most the degree. This version does not require the index type
to be finite: the claimed word is supported on the supplied finset. -/
theorem eq_zero_of_supported_orthogonal (nodes : I → K) (s : Finset I)
    (hnodes : Set.InjOn nodes s) (h0 : ∀ i ∈ s, nodes i ≠ 0) {d : Nat}
    (hcard : s.card ≤ d) (z : I → K) (hz : ∀ i, i ∉ s → z i = 0)
    (hortho : ∀ f : K[X], f.natDegree ≤ d → f.eval 0 = 0 →
      ∑ i ∈ s, z i * f.eval (nodes i) = 0) : z = 0 := by
  classical
  funext j
  by_cases hj : j ∈ s
  · obtain ⟨f, hf, hf0, hfvals⟩ :=
      exists_polynomial_completion nodes s hnodes h0 hcard 0 (fun i => if i = j then 1 else 0)
    have h := hortho f hf hf0
    rw [show (∑ i ∈ s, z i * f.eval (nodes i)) = ∑ i ∈ s, if i = j then z i else 0 by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [hfvals i hi, mul_ite, mul_one, mul_zero]] at h
    simpa [sum_ite_eq', hj] using h
  · exact hz j hj

/-- The locator polynomial for a prescribed set of roots. -/
noncomputable def locator (nodes : I → K) (s : Finset I) : K[X] :=
  ∏ i ∈ s, (X - C (nodes i))

omit [DecidableEq I] in
theorem natDegree_locator (nodes : I → K) (s : Finset I) :
    (locator nodes s).natDegree = s.card := by
  rw [locator, natDegree_prod]
  · simp
  · intro j _
    exact X_sub_C_ne_zero _

omit [DecidableEq I] in
theorem eval_locator_eq_zero_iff (nodes : I → K) (s : Finset I) (y : K) :
    (locator nodes s).eval y = 0 ↔ ∃ i ∈ s, y = nodes i := by
  simp [locator, eval_prod, prod_eq_zero_iff, sub_eq_zero]

omit [DecidableEq I] in
/-- Every unknown coordinate outside the prescribed distinct root set
is nonzero, and the secret is nonzero if the roots exclude zero. -/
theorem locator_exact_zero_word (nodes : I → K) (hinj : Function.Injective nodes)
    (s : Finset I) (h0 : ∀ i ∈ s, nodes i ≠ 0) :
    (locator nodes s).eval 0 ≠ 0 ∧
      ∀ i, (locator nodes s).eval (nodes i) = 0 ↔ i ∈ s := by
  constructor
  · rw [ne_eq, eval_locator_eq_zero_iff]
    rintro ⟨i, hi, hh⟩
    exact h0 i hi hh.symm
  · intro i
    rw [eval_locator_eq_zero_iff]
    exact ⟨fun ⟨j, hj, he⟩ => hinj he ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

/-- The interpolation weight at zero on exactly the selected nodes. -/
noncomputable def subsetZeroWeight (nodes : I → K) (s : Finset I) (i : I) : K :=
  if i ∈ s then (Lagrange.basis s nodes i).eval 0 else 0

theorem subsetZeroWeight_nonzero (nodes : I → K) (s : Finset I)
    (hnodes : Set.InjOn nodes s) (h0 : ∀ i ∈ s, nodes i ≠ 0) {i : I} (hi : i ∈ s) :
    subsetZeroWeight nodes s i ≠ 0 := by
  rw [subsetZeroWeight, ite_eq_left hi, Lagrange.basis, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
  have hne : nodes i ≠ nodes j := fun h => hji (hnodes hi hj h).symm
  simp [Lagrange.basisDivisor, h0 j hj, sub_ne_zero.mpr hne]

theorem sum_subsetZeroWeight (nodes : I → K) (s : Finset I)
    (hnodes : Set.InjOn nodes s) (f : K[X]) (hf : f.degree < s.card) :
    (∑ i ∈ s, subsetZeroWeight nodes s i * f.eval (nodes i)) = f.eval 0 := by
  rw [show (∑ i ∈ s, subsetZeroWeight nodes s i * f.eval (nodes i)) =
    ∑ i ∈ s, (Lagrange.basis s nodes i).eval 0 * f.eval (nodes i) by
      exact Finset.sum_congr rfl (fun i hi => by rw [subsetZeroWeight, ite_eq_left hi])]
  have h := Lagrange.eq_interpolate hnodes hf
  nth_rw 2 [h]
  simp [Lagrange.interpolate, eval_finsetSum, mul_comm]

end

end FTQCLean.AharonovBenOr

end

/-!
## Distance of the Aharonov–Ben-Or polynomial CSS code

The computational labels are evaluations at zero. The `X` checks are
degree-bounded evaluations with label zero, and the `Z` checks are
dual to all degree-bounded evaluations. Nonzero evaluation nodes allow
arbitrary completion on up to `d` coordinates at fixed label.

Source: Aharonov and Ben-Or, SIAM J. Comput. 38 (2008), Section 3.6, Theorem 4.
-/

section

open Finset Matrix Module Polynomial
open scoped BigOperators Polynomial

namespace FTQCLean.AharonovBenOr

variable {K I : Type} [Field K]

/-- Multiply each coordinate by its nonzero evaluation node. -/
def scaleByNodes (α : I → K) (h0 : ∀ i, α i ≠ 0) : (I → K) ≃ₗ[K] (I → K) where
  toFun v i := α i * v i
  invFun v i := v i / α i
  left_inv v := funext fun i => by
    change (α i * v i) / α i = v i
    rw [mul_comm, mul_div_cancel_right₀ _ (h0 i)]
  right_inv v := funext fun i => by
    change α i * (v i / α i) = v i
    rw [mul_comm, div_mul_cancel₀ _ (h0 i)]
  map_add' v w := funext fun i => by simp [mul_add]
  map_smul' c v := funext fun i => by simp [mul_left_comm]

/-- The evaluations of polynomials of degree at most `d` with constant term zero.
Factoring out `X` realizes this subcode by scaling a dimension-`d` Reed–Solomon code. -/
noncomputable def zeroLabelCode (α : I → K) (h0 : ∀ i, α i ≠ 0) (d : ℕ) : LinearCode K I :=
  (reedSolomon α d).map (scaleByNodes α h0).toLinearMap

theorem mem_zeroLabelCode (α : I → K) (h0 : ∀ i, α i ≠ 0) {d : ℕ} {v : I → K} :
    v ∈ zeroLabelCode α h0 d ↔
      ∃ f : K[X], f.natDegree ≤ d ∧ f.eval 0 = 0 ∧ ∀ i, f.eval (α i) = v i := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨g, hdeg, he⟩ := mem_reedSolomon.mp hu
    refine ⟨X * g, ?_, by simp, fun i => ?_⟩
    · by_cases hg : g = 0
      · simp [hg]
      · rw [natDegree_X_mul hg]
        exact (natDegree_lt_iff_degree_lt hg).mpr hdeg
    · simp [scaleByNodes, he i]
  · rintro ⟨f, hf, hf0, he⟩
    obtain ⟨g, rfl⟩ : X ∣ f := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero f).trans hf0)
    refine ⟨fun i => g.eval (α i), mem_reedSolomon.mpr ⟨g, ?_, fun _ => rfl⟩, ?_⟩
    · by_cases hg : g = 0
      · simp [hg]
      · rw [natDegree_X_mul hg] at hf
        exact (natDegree_lt_iff_degree_lt hg).mp hf
    · funext i
      simpa [scaleByNodes] using he i

theorem zeroLabelCode_le (α : I → K) (h0 : ∀ i, α i ≠ 0) (d : ℕ) :
    zeroLabelCode α h0 d ≤ reedSolomon α (d + 1) := by
  intro v hv
  obtain ⟨f, hd, -, he⟩ := (mem_zeroLabelCode α h0).mp hv
  exact mem_reedSolomon.mpr
    ⟨f, (degree_le_of_natDegree_le hd).trans_lt (by exact_mod_cast Nat.lt_succ_self d), he⟩

theorem finrank_zeroLabelCode [Fintype I] (α : I → K) (h0 : ∀ i, α i ≠ 0)
    (hinj : Function.Injective α) {d : ℕ} (hd : d ≤ Fintype.card I) :
    finrank K (zeroLabelCode α h0 d) = d := by
  rw [zeroLabelCode, LinearEquiv.finrank_map_eq, finrank_reedSolomon hinj hd]

variable {p : ℕ} [Fact p.Prime] [Fintype I]

private theorem checks_orthogonal (α : I → ZMod p) (h0 : ∀ i, α i ≠ 0) (d : ℕ) :
    zeroLabelCode α h0 d ≤ (reedSolomon α (d + 1)).dual.dual := by
  rw [LinearCode.dual_dual]
  exact zeroLabelCode_le α h0 d

/-- The published polynomial CSS construction with one evaluation at zero as label. -/
noncomputable def polynomialCSS (α : I → ZMod p) (h0 : ∀ i, α i ≠ 0) (d : ℕ) :
    QuditStabCode p I :=
  QuditStabCode.ofCSS (checks_orthogonal α h0 d)

theorem polynomialCSS_numLogical (α : I → ZMod p) (h0 : ∀ i, α i ≠ 0)
    (hinj : Function.Injective α) {d : ℕ} (hd : d + 1 ≤ Fintype.card I) :
    (polynomialCSS α h0 d).numLogical = 1 := by
  have hC₁ := finrank_reedSolomon hinj hd
  have hC₂ := finrank_zeroLabelCode α h0 hinj (d := d) (by omega)
  have hdual := LinearCode.finrank_dual_add_finrank (reedSolomon α (d + 1))
  have hsum := QuditStabCode.numLogical_ofCSS_add (checks_orthogonal α h0 d)
  rw [hC₁] at hdual
  rw [hC₂] at hsum
  unfold polynomialCSS
  omega

private theorem zeroLabelCode_dual_eq_zero (α : I → ZMod p) (h0 : ∀ i, α i ≠ 0)
    (hinj : Function.Injective α) {d : ℕ} {z : I → ZMod p}
    (hz : z ∈ (zeroLabelCode α h0 d).dual) (hw : hammingNorm z ≤ d) : z = 0 := by
  classical
  let s : Finset I := univ.filter (fun i => z i ≠ 0)
  apply eq_zero_of_supported_orthogonal α s hinj.injOn (fun i _ => h0 i) hw z
  · intro i hi
    simpa [s] using hi
  · intro f hf hf0
    have hmem : (fun i => f.eval (α i)) ∈ zeroLabelCode α h0 d :=
      (mem_zeroLabelCode α h0).mpr ⟨f, hf, hf0, fun _ => rfl⟩
    have hdot := LinearCode.mem_dual.mp hz _ hmem
    calc
      ∑ i ∈ s, z i * f.eval (α i) = ∑ i, f.eval (α i) * z i := by
        simp only [s, sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases hi : z i = 0 <;> simp [hi, mul_comm]
      _ = 0 := hdot

/-- Every Pauli below this weight in the normalizer is a stabilizer modulo its scalar phase. -/
theorem polynomialCSS_distGE (α : I → ZMod p) (h0 : ∀ i, α i ≠ 0)
    (hinj : Function.Injective α) (d : ℕ) :
    (polynomialCSS α h0 d).DistGE (min (Fintype.card I - d) (d + 1)) := by
  apply (QuditStabCode.distGE_ofCSS_iff (checks_orthogonal α h0 d)).mpr
  constructor
  · intro x hx hw
    rw [LinearCode.dual_dual] at hx
    have small := hw.trans_le (min_le_left _ _)
    have hx0 : x = 0 := by
      by_contra h
      have := card_lt_hammingNorm_add_of_mem_reedSolomon hinj hx h
      omega
    rw [hx0]
    exact Submodule.zero_mem _
  · intro z hz hw
    have small := hw.trans_le (min_le_right _ _)
    rw [zeroLabelCode_dual_eq_zero α h0 hinj hz (by omega)]
    exact Submodule.zero_mem _

private theorem exists_X_word (α : I → ZMod p) (h0 : ∀ i, α i ≠ 0)
    (hinj : Function.Injective α) {d : ℕ} (hd : d + 1 ≤ Fintype.card I) :
    ∃ x ∈ (reedSolomon α (d + 1)).dual.dual, x ∉ zeroLabelCode α h0 d ∧
      hammingNorm x = Fintype.card I - d := by
  classical
  obtain ⟨s, _, hsize⟩ := exists_subset_card_eq (s := (univ : Finset I)) (n := d) (by
    rw [card_univ]
    omega)
  let f := locator α s
  let x : I → ZMod p := fun i => f.eval (α i)
  have hf : f.natDegree = d := (natDegree_locator α s).trans hsize
  obtain ⟨hq, hroots⟩ := locator_exact_zero_word α hinj s (fun i _ => h0 i)
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [LinearCode.dual_dual]
    exact mem_reedSolomon.mpr ⟨f, (degree_le_of_natDegree_le hf.le).trans_lt
      (by exact_mod_cast Nat.lt_succ_self d), fun _ => rfl⟩
  · intro hx
    obtain ⟨g, hg, hg0, hvals⟩ := (mem_zeroLabelCode α h0).mp hx
    have same := eq_of_natDegree_lt_card_of_eval_eq g f hinj hvals
      (max_lt (hg.trans_lt (by omega)) (hf ▸ (by omega : d < Fintype.card I)))
    rw [same] at hg0
    exact hq hg0
  · have eq : univ.filter (fun i => x i = 0) = s := by
      ext i
      simpa [x, f] using hroots i
    have h := card_eq_card_filter_eq_zero_add_hammingNorm x
    rw [eq, hsize] at h
    omega

private theorem exists_Z_word (α : I → ZMod p) (h0 : ∀ i, α i ≠ 0)
    (hinj : Function.Injective α) {d : ℕ} (hd : d + 1 ≤ Fintype.card I) :
    ∃ z ∈ (zeroLabelCode α h0 d).dual, z ∉ (reedSolomon α (d + 1)).dual ∧
      hammingNorm z = d + 1 := by
  classical
  obtain ⟨s, _, hsize⟩ := exists_subset_card_eq (s := (univ : Finset I)) (n := d + 1)
    (by rwa [card_univ])
  let z := subsetZeroWeight α s
  have support : ∀ i, z i ≠ 0 ↔ i ∈ s := by
    intro i
    refine ⟨fun hn => ?_, subsetZeroWeight_nonzero α s hinj.injOn (fun j _ => h0 j)⟩
    by_contra hi
    exact hn (by simp [z, subsetZeroWeight, hi])
  have dot (f : (ZMod p)[X]) (hf : f.degree < (d + 1 : ℕ)) :
      (fun i => f.eval (α i)) ⬝ᵥ z = f.eval 0 := by
    calc
      _ = ∑ i ∈ s, z i * f.eval (α i) := by
        rw [dotProduct, ← show univ.filter (fun i => i ∈ s) = s by simp, sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ s
        · simp [hi, mul_comm]
        · have hz : z i = 0 := not_not.mp (mt (support i).mp hi)
          simp [hi, hz]
      _ = f.eval 0 := sum_subsetZeroWeight α s hinj.injOn f (by rwa [hsize])
  refine ⟨z, LinearCode.mem_dual.mpr ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨f, hf, hf0, hvals⟩ := (mem_zeroLabelCode α h0).mp hx
    rw [← funext hvals, dot f ((degree_le_of_natDegree_le hf).trans_lt
      (by exact_mod_cast Nat.lt_succ_self d)), hf0]
  · intro hz
    have hd1 : (1 : (ZMod p)[X]).degree < (d + 1 : ℕ) := by
      rw [degree_one]
      exact_mod_cast Nat.zero_lt_succ d
    have hone : (fun _ : I => (1 : ZMod p)) ∈ reedSolomon α (d + 1) :=
      mem_reedSolomon.mpr ⟨1, hd1, fun _ => by simp⟩
    have hz' := LinearCode.mem_dual.mp hz _ hone
    have h : (fun _ : I => (1 : ZMod p)) ⬝ᵥ z = 1 := by
      simpa only [eval_one] using dot 1 hd1
    exact one_ne_zero (h.symm.trans hz')
  · have eq : univ.filter (fun i => z i ≠ 0) = s := by
      ext i
      simp [support i]
    rw [hammingNorm, eq, hsize]

/-- Exact distance, with separate pure X and pure Z logical witnesses for the upper bounds. -/
theorem polynomialCSS_distance (α : I → ZMod p) (h0 : ∀ i, α i ≠ 0)
    (hinj : Function.Injective α) {d : ℕ} (hd : d + 1 ≤ Fintype.card I) :
    (polynomialCSS α h0 d).distance = (min (Fintype.card I - d) (d + 1) : ℕ) := by
  apply le_antisymm
  · obtain ⟨x, hx, hxne, hxw⟩ := exists_X_word α h0 hinj hd
    obtain ⟨z, hz, hzne, hzw⟩ := exists_Z_word α h0 hinj hd
    rw [polynomialCSS, QuditStabCode.distance_ofCSS]
    by_cases h : Fintype.card I - d ≤ d + 1
    · rw [min_eq_left h, ← hxw]
      exact (min_le_left _ _).trans
        (iInf_le (fun x : {x : I → ZMod p //
          x ∈ (reedSolomon α (d + 1)).dual.dual ∧ x ∉ zeroLabelCode α h0 d} =>
          (hammingNorm x.val : ℕ∞)) ⟨x, hx, hxne⟩)
    · rw [min_eq_right (le_of_not_ge h)]
      refine (min_le_right _ _).trans (le_trans ?_ (Nat.cast_le.mpr hzw.le))
      exact iInf_le (fun z : {z : I → ZMod p //
        z ∈ (zeroLabelCode α h0 d).dual ∧ z ∉ (reedSolomon α (d + 1)).dual} =>
        (hammingNorm z.val : ℕ∞)) ⟨z, hz, hzne⟩
  · exact QuditStabCode.le_distance_iff.mpr (polynomialCSS_distGE α h0 hinj d)

/-- As a Hilbert-space code this corrects every error on at most `t` sites in the stated radius. -/
theorem polynomialCSS_corrects_siteErrors [DecidableEq I] (α : I → ZMod p) (h0 : ∀ i, α i ≠ 0)
    (hinj : Function.Injective α) {d t : ℕ}
    (ht : 2 * t + 1 ≤ min (Fintype.card I - d) (d + 1)) :
    QCode.Corrects (polynomialCSS α h0 d).codeSpace
      (siteErrors (fun _ : I => ZMod p) t : Set (Matrix (I → ZMod p) (I → ZMod p) ℂ)) := by
  apply QCode.corrects_siteErrors_iff_quditPauli.mpr
  apply QuditStabCode.corrects_codeSpace_iff.mpr
  apply QuditStabCode.distGE_iff_correctsPaulis.mp
  intro P hP hw
  exact polynomialCSS_distGE α h0 hinj d P hP (hw.trans_le ht)

end FTQCLean.AharonovBenOr

end

/-!
## Spread budgets in the published Aharonov–Ben-Or Lemma 9

SIAM J. Comput. 38(4), pp. 1237 and 1265. The paper's Definition 17
multiplies the already-counted bad input wires by the spread again.
The two arithmetic hypotheses are kept distinct. This module is not
a physical code-spread theorem.
-/

namespace FTQCLean.AharonovBenOr

/-- Before adding fault number `i+1` there are `i` earlier faults.
If each fault contributes at most `spread` additional disturbed wires
and the starting deviation is at most `q/2` wires, the additive accounting
leaves room for that fault under the published lemma's budget. -/
theorem additive_spread_room {q k spread i : Nat}
    (hbudget : 2 * (k * spread) ≤ q) (hi : i < k) :
    q / 2 + i * spread + spread ≤ q := by
  have hk : k * spread ≤ q / 2 := by omega
  have h := Nat.mul_le_mul_right spread (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  omega

/-- With the literal spread premise of the publication, a sufficient
budget instead counts the incoming deviation in units multiplied by
`spread`. This is strictly stronger in general. -/
theorem literal_spread_room {q f k spread i : Nat}
    (hbudget : (f + k) * spread ≤ q) (hi : i < k) :
    (f + i) * spread + spread ≤ q := by
  calc
    (f + i) * spread + spread = (f + (i + 1)) * spread := by
      rw [← Nat.succ_mul]; rfl
    _ ≤ (f + k) * spread :=
      Nat.mul_le_mul_right spread (Nat.add_le_add_left (Nat.succ_le_of_lt hi) f)
    _ ≤ q := hbudget

/-- Nondegenerate parameters where the published Lemma 9 hypothesis
does not entail the literal Definition 17 premise before the first fault. -/
theorem published_budget_not_sufficient :
    ∃ (q k spread i : Nat), 0 < k ∧ 1 < spread ∧ 2 * (k * spread) ≤ q ∧
      i < k ∧ q < (q / 2 + i) * spread + spread :=
  ⟨4, 1, 2, 0, by decide⟩

end FTQCLean.AharonovBenOr
