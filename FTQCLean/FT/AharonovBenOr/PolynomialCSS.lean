/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ReedSolomon
import FTQCLean.FT.AharonovBenOr.PolynomialErasure
import FTQCLean.Stabilizer.Qudit

/-!
# Distance of the Aharonov–Ben-Or polynomial CSS code

The computational labels are evaluations at zero. The `X` checks are
degree-bounded evaluations with label zero, and the `Z` checks are
dual to all degree-bounded evaluations. Nonzero evaluation nodes allow
arbitrary completion on up to `d` coordinates at fixed label.

Source: Aharonov and Ben-Or, SIAM J. Comput. 38 (2008), Section 3.6, Theorem 4.
-/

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

/-- The published polynomial CSS construction with one evaluation at zero as label.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/galois_polynomial> -/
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
      (ManyBody.weightAtMostOperators (fun _ : I => ZMod p) t :
        Set (Matrix (I → ZMod p) (I → ZMod p) ℂ)) := by
  apply QCode.corrects_siteErrors_iff_quditPauli.mpr
  apply QuditStabCode.corrects_codeSpace_iff.mpr
  apply QuditStabCode.distGE_iff_correctsPaulis.mp
  intro P hP hw
  exact polynomialCSS_distGE α h0 hinj d P hP (hw.trans_le ht)

end FTQCLean.AharonovBenOr
