/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ReedSolomon
import FTQCLean.Classical.Dual
import FTQCLean.Stabilizer.PrimePower
import FTQCLean.Stabilizer.EvenField
import Mathlib.LinearAlgebra.Lagrange

/-!
# Generalized Reed–Solomon codes and their duals

For distinct evaluation points `a_1, …, a_n ∈ F` and nonzero column multipliers `v_i`, the
**generalized Reed–Solomon code** is
`GRS_k(a, v) = {(v_i f(a_i))_i : deg f < k}`.
With the nodal weights `u_i = ∏_{j ≠ i} (a_i - a_j)⁻¹`, Lagrange interpolation gives
`∑_i u_i P(a_i) = 0` for `deg P ≤ n - 2`. So `GRS_k(a, v)` and `GRS_{n-k}(a, w)` are orthogonal
whenever `v_i w_i = u_i`, and comparing dimensions shows they are each other's duals
(MacWilliams–Sloane, Chapter 10, Theorem 4).

If the `u_i` are, up to a common factor `c`, squares `v_i^2`, then `GRS_{n-k}(a, v)` contains
its dual for `2k ≤ n`, and the CSS construction gives quantum MDS codes `[[n, n - 2k, k + 1]]_q`
(the Euclidean construction of Jin and Xing). Taking all points of `F` (`u_i = -1`) or the
`n`-th roots of unity recovers the families in `FTQCLean.Classical.QuantumReedSolomon` and
`FTQCLean.Classical.Cyclic.QuantumRS`.

## Main results

* `GRS.code`: the generalized Reed–Solomon code; `GRS.finrank_code`, `GRS.le_hammingNorm` (MDS
  weights).
* `GRS.sum_nodalWeight_mul_eval`: `∑_i u_i P(a_i) = 0` for `deg P + 2 ≤ n`.
* `GRS.dual_code`: `GRS_{n-k}(a, w)^⊥ = GRS_k(a, v)` when `v_i w_i = u_i`.
* `GRS.dual_le_of_sq`: `GRS_{n-k}(a, v)` is dual-containing if `v_i^2 = c u_i` and `2k ≤ n`.
* `GRS.exists_quantumMDS_field`, `GRS.exists_quantumMDS_even`: the quantum MDS codes.
-/

open Finset Function Module Polynomial

namespace GRS

variable {F : Type*} [Field F] {ι : Type*}

/-- Scaling coordinate `i` by `v i`. -/
def diag (v : ι → F) : (ι → F) →ₗ[F] (ι → F) :=
  LinearMap.pi fun i => v i • LinearMap.proj i

@[simp]
theorem diag_apply (v x : ι → F) (i : ι) : diag v x i = v i * x i := rfl

theorem diag_injective {v : ι → F} (hv : ∀ i, v i ≠ 0) : Injective (diag v) := by
  intro x y h
  funext i
  have := congrFun h i
  simp only [diag_apply] at this
  exact mul_left_cancel₀ (hv i) this

/-- The generalized Reed–Solomon code `GRS_k(a, v)`. -/
noncomputable def code (a v : ι → F) (k : ℕ) : LinearCode F ι :=
  (reedSolomon a k).map (diag v)

theorem mem_code {a v : ι → F} {k : ℕ} {x : ι → F} :
    x ∈ code a v k ↔ ∃ f : F[X], f.degree < k ∧ ∀ i, v i * f.eval (a i) = x i := by
  simp only [code, Submodule.mem_map, mem_reedSolomon]
  constructor
  · rintro ⟨y, ⟨f, hf, hfy⟩, rfl⟩
    exact ⟨f, hf, fun i => by rw [diag_apply, hfy]⟩
  · rintro ⟨f, hf, hfx⟩
    exact ⟨fun i => f.eval (a i), ⟨f, hf, fun i => rfl⟩, funext fun i => hfx i⟩

/-- Rescaling all multipliers by the same nonzero constant does not change the code. -/
theorem code_smul {a v : ι → F} {c : F} (hc : c ≠ 0) (k : ℕ) :
    code a (fun i => c * v i) k = code a v k := by
  ext x
  simp only [mem_code]
  constructor
  · rintro ⟨f, hf, hfx⟩
    refine ⟨C c * f, (degree_C_mul hc).symm ▸ hf, fun i => ?_⟩
    rw [← hfx, eval_mul, eval_C]
    ring
  · rintro ⟨f, hf, hfx⟩
    refine ⟨C c⁻¹ * f, (degree_C_mul (inv_ne_zero hc)).symm ▸ hf, fun i => ?_⟩
    rw [← hfx, eval_mul, eval_C]
    field_simp

/-- Monotonicity of GRS codes in the dimension. -/
theorem code_mono (a v : ι → F) {k k' : ℕ} (h : k ≤ k') : code a v k ≤ code a v k' :=
  Submodule.map_mono (reedSolomon_mono a h)

variable [Fintype ι]

/-- `GRS_k(a, v)` has dimension `k` for distinct points, nonzero multipliers and `k ≤ n`. -/
theorem finrank_code {a v : ι → F} (ha : Injective a) (hv : ∀ i, v i ≠ 0) {k : ℕ}
    (hk : k ≤ Fintype.card ι) : finrank F (code a v k) = k := by
  rw [code, ← (Submodule.equivMapOfInjective _ (diag_injective hv) _).finrank_eq,
    finrank_reedSolomon ha hk]

theorem hammingNorm_diag [DecidableEq F] {v : ι → F} (hv : ∀ i, v i ≠ 0) (x : ι → F) :
    hammingNorm (diag v x) = hammingNorm x := by
  simp [hammingNorm, hv]

/-- **GRS codes are MDS.** A nonzero codeword of `GRS_k(a, v)` has weight at least `n - k + 1`. -/
theorem le_hammingNorm [DecidableEq F] {a v : ι → F} (ha : Injective a) (hv : ∀ i, v i ≠ 0)
    {k : ℕ} {x : ι → F} (hx : x ∈ code a v k) (hx0 : x ≠ 0) :
    Fintype.card ι < hammingNorm x + k := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  rw [hammingNorm_diag hv]
  refine card_lt_hammingNorm_add_of_mem_reedSolomon ha hy ?_
  rintro rfl
  exact hx0 (map_zero _)

variable [DecidableEq ι]

/-- The nodal weights `u_i = ∏_{j ≠ i} (a_i - a_j)⁻¹`. -/
noncomputable abbrev u (a : ι → F) (i : ι) : F := Lagrange.nodalWeight univ a i

theorem u_ne_zero {a : ι → F} (ha : Injective a) (i : ι) : u a i ≠ 0 :=
  Lagrange.nodalWeight_ne_zero ha.injOn (mem_univ i)

/-- **The interpolation identity.** For distinct points and `deg P + 2 ≤ n`,
`∑_i u_i P(a_i) = 0`. -/
theorem sum_nodalWeight_mul_eval {a : ι → F} (ha : Injective a) {P : F[X]}
    (hP : P.natDegree + 2 ≤ Fintype.card ι) : ∑ i, u a i * P.eval (a i) = 0 := by
  have hdeg : P.degree < #(univ : Finset ι) := by
    rw [card_univ]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast (by omega : P.natDegree < _))
  have h := Lagrange.coeff_eq_sum ha.injOn hdeg
  rw [coeff_eq_zero_of_natDegree_lt (by rw [card_univ]; omega)] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [u, Lagrange.nodalWeight, prod_inv_distrib, div_eq_mul_inv, mul_comm]

/-- `GRS_k(a, v)` is orthogonal to `GRS_{n-k}(a, w)` when `v_i w_i = u_i`. -/
theorem code_le_dual {a v w : ι → F} (ha : Injective a) (hvw : ∀ i, v i * w i = u a i)
    (k : ℕ) : code a v k ≤ (code a w (Fintype.card ι - k)).dual := by
  intro x hx
  rw [LinearCode.mem_dual]
  intro y hy
  obtain ⟨f, hf, hfx⟩ := mem_code.1 hx
  obtain ⟨g, hg, hgy⟩ := mem_code.1 hy
  have hxy : y ⬝ᵥ x = ∑ i, u a i * (g * f).eval (a i) := by
    simp only [dotProduct, eval_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hfx, ← hgy, ← hvw]
    ring
  rw [hxy]
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  refine sum_nodalWeight_mul_eval ha ?_
  have h1 := (natDegree_lt_iff_degree_lt hf0).2 hf
  have h2 := (natDegree_lt_iff_degree_lt hg0).2 hg
  have := natDegree_mul_le (p := g) (q := f)
  omega

/-- **The dual of a GRS code.** If `v_i w_i = u_i` with all `v_i, w_i` nonzero and `k ≤ n`, then
`GRS_{n-k}(a, w)^⊥ = GRS_k(a, v)`. -/
theorem dual_code {a v w : ι → F} (ha : Injective a) (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hvw : ∀ i, v i * w i = u a i) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (code a w (Fintype.card ι - k)).dual = code a v k := by
  refine (Submodule.eq_of_le_of_finrank_le (code_le_dual ha hvw k) ?_).symm
  have h1 := LinearCode.finrank_dual_add_finrank (code a w (Fintype.card ι - k))
  rw [finrank_code ha hw (by omega)] at h1
  rw [finrank_code ha hv hk]
  omega

/-- **Dual-containing GRS codes.** If `v_i^2 = c u_i` for a nonzero constant `c` and `2k ≤ n`,
then `GRS_{n-k}(a, v)` contains its dual `GRS_k(a, v)`. -/
theorem dual_le_of_sq {a v : ι → F} (ha : Injective a) (hv : ∀ i, v i ≠ 0) {c : F} (hc : c ≠ 0)
    (hvu : ∀ i, v i ^ 2 = c * u a i) {k : ℕ} (hk : 2 * k ≤ Fintype.card ι) :
    (code a v (Fintype.card ι - k)).dual ≤ code a v (Fintype.card ι - k) := by
  have hw : ∀ i, c⁻¹ * v i ≠ 0 := fun i => mul_ne_zero (inv_ne_zero hc) (hv i)
  have hvw : ∀ i, v i * (c⁻¹ * v i) = u a i := fun i => by
    rw [← mul_assoc, mul_comm (v i), mul_assoc, ← sq, hvu, ← mul_assoc, inv_mul_cancel₀ hc,
      one_mul]
  have h := dual_code ha hv hw hvw (k := k) (by omega)
  rw [code_smul (inv_ne_zero hc)] at h
  rw [h]
  exact code_mono a v (by omega)

section PrimePower

variable [DecidableEq F] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [Finite F]

open FieldStabCode in
/-- **Quantum MDS codes from GRS codes** (Euclidean construction). For distinct points `a_i` in a
finite field of characteristic `p`, multipliers with `v_i^2 = c u_i` and `2k ≤ n`, there is a
`GF(q)` stabilizer code on `n` registers with `n - 2k` logical registers and distance at least
`k + 1`. -/
theorem exists_quantumMDS_field {a v : ι → F} (ha : Injective a) (hv : ∀ i, v i ≠ 0) {c : F}
    (hc : c ≠ 0) (hvu : ∀ i, v i ^ 2 = c * u a i) {k : ℕ} (hk : 2 * k ≤ Fintype.card ι) :
    ∃ (S : FieldStabCode p F ι) (hS : S.IsTrue),
      S.numLogicalF hS = Fintype.card ι - 2 * k ∧ k + 1 ≤ S.distance := by
  have h := dual_le_of_sq ha hv hc hvu hk
  have hd : ∀ x ∈ code a v (Fintype.card ι - k),
      x ∉ (code a v (Fintype.card ι - k)).dual → k + 1 ≤ hammingNorm x := fun x hx hx' => by
    have := le_hammingNorm ha hv hx fun h0 => hx' (h0 ▸ Submodule.zero_mem _)
    omega
  refine ⟨ofCSS (p := p) h, isTrue_ofCSS h, ?_, by
    exact_mod_cast le_distance_iff.2 (distGE_ofCSS h hd hd)⟩
  have h1 := numLogicalF_ofCSS_add (p := p) h
  rw [finrank_code ha hv (by omega)] at h1
  omega

end PrimePower

section Even

variable [DecidableEq F] [Algebra (ZMod 2) F] [Finite F]

open EvenFieldStabCode in
/-- **Quantum MDS codes from GRS codes over `GF(2^m)`** (Euclidean construction). -/
theorem exists_quantumMDS_even {a v : ι → F} (ha : Injective a) (hv : ∀ i, v i ≠ 0) {c : F}
    (hc : c ≠ 0) (hvu : ∀ i, v i ^ 2 = c * u a i) {k : ℕ} (hk : 2 * k ≤ Fintype.card ι) :
    ∃ (S : EvenFieldStabCode F ι) (hS : S.IsTrue),
      S.numLogicalF hS = Fintype.card ι - 2 * k ∧ k + 1 ≤ S.distance := by
  have h := dual_le_of_sq ha hv hc hvu hk
  have hd : ∀ x ∈ code a v (Fintype.card ι - k),
      x ∉ (code a v (Fintype.card ι - k)).dual → k + 1 ≤ hammingNorm x := fun x hx hx' => by
    have := le_hammingNorm ha hv hx fun h0 => hx' (h0 ▸ Submodule.zero_mem _)
    omega
  refine ⟨ofCSS h, isTrue_ofCSS h, ?_, by
    exact_mod_cast le_distance_iff.2 (distGE_ofCSS h hd hd)⟩
  have h1 := numLogicalF_ofCSS_add h
  rw [finrank_code ha hv (by omega)] at h1
  omega

end Even

end GRS
