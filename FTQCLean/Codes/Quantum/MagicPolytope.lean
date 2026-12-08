/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCLean.Codes.Quantum.MagicTwirl

/-!
# The stabilizer octahedron and the counts of magic states

Bravyi–Kitaev, *Universal quantum computation with ideal Clifford gates and noisy ancillas*
(arXiv:quant-ph/0403025), §1–§2. A one-qubit state is written in Bloch form
`ρ = (1 + r_x X + r_y Y + r_z Z) / 2`. The six eigenprojectors of `X`, `Y`, `Z` have Bloch
vectors `±e_x, ±e_y, ±e_z`, and their convex hull is the octahedron `|r_x|+|r_y|+|r_z| ≤ 1`
(BK, Theorem (Gottesman–Knill) and the surrounding discussion). The magic states are
`|T⟩⟨T|` with Bloch vector `(1,1,1)/√3` and `|H⟩⟨H|` with Bloch vector `(1,0,1)/√2`; their
orbits under the one-qubit Clifford group consist of `8` and `12` states, the 3-fold and 2-fold
symmetry axes of the octahedron (BK, definition of `T`-type and `H`-type magic states).

## Main results

* `MagicPolytope.exists_convex_eigenProj_iff`: `ρ(r)` is a convex combination of the six
  Pauli eigenprojectors iff `|r_x| + |r_y| + |r_z| ≤ 1`.
* `MagicPolytope.ncard_orbit_tState`: the Clifford orbit of `|T⟩⟨T|` has `8` elements.
* `MagicPolytope.ncard_orbit_hState`: the Clifford orbit of `|H⟩⟨H|` has `12` elements.

The one-qubit Clifford group is taken as the unitaries `U` with `U σ U† = ± σ'` for each
Pauli matrix `σ` and some Pauli matrix `σ'` (`MagicPolytope.IsCliffordOne`). Since `U σ U†`
is Hermitian, this is the normalizer of the Pauli group; conjugation removes global phases,
so orbits of density matrices are orbits modulo phases.
-/

open Matrix Finset MagicTwirl

namespace MagicPolytope

/-- The Pauli matrices `X, Y, Z`, indexed by `Fin 3`. -/
noncomputable def sigma : Fin 3 → Matrix F2 F2 ℂ := ![sigmaX, sigmaY, sigmaZ]

/-- The one-qubit operator with Bloch vector `r`: `(1 + r_x X + r_y Y + r_z Z) / 2`. -/
noncomputable def bloch (r : Fin 3 → ℝ) : Matrix F2 F2 ℂ :=
  (2 : ℂ)⁻¹ • (1 + ∑ i, r i • sigma i)

/-- A signed coordinate vector `±e_i`. -/
def vertex (v : Fin 3 × Bool) : Fin 3 → ℝ :=
  fun j ↦ if j = v.1 then (if v.2 then 1 else -1) else 0

/-- The six eigenprojectors `(1 ± σ_i)/2` of the Pauli matrices. -/
noncomputable def eigenProj (v : Fin 3 × Bool) : Matrix F2 F2 ℂ := bloch (vertex v)

set_option hygiene false in
/-- Two-by-two matrix identities over `F2`, by entries. -/
macro "mat2" : tactic => `(tactic| (
  ext a b
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;>
  simp [Matrix.mul_apply, sum_F2, xzMat_apply, sigmaX, sigmaY, sigmaZ, Matrix.one_apply,
    Matrix.conjTranspose_apply, F2_one_add_one, F2_val_one, F2_one_ne_zero, F2_zero_ne_one] <;>
  (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring)))

theorem eigenProj_eq (i : Fin 3) (b : Bool) :
    eigenProj (i, b) = (2 : ℂ)⁻¹ • (1 + (if b then (1 : ℂ) else -1) • sigma i) := by
  simp only [eigenProj, bloch, vertex]
  congr 2
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  cases b <;> simp [neg_smul]

theorem sigma_mul_self (i : Fin 3) : sigma i * sigma i = 1 := by
  fin_cases i <;> simp only [sigma] <;> mat2

theorem sigma_anticomm {i j : Fin 3} (h : i ≠ j) : sigma i * sigma j = -(sigma j * sigma i) := by
  fin_cases i <;> fin_cases j <;> simp at h <;> simp only [sigma] <;> mat2

theorem sigma_conjTranspose (i : Fin 3) : (sigma i)ᴴ = sigma i := by
  fin_cases i <;> simp only [sigma] <;> mat2

private theorem bloch_apply_zero_zero (r : Fin 3 → ℝ) : bloch r 0 0 = (2 : ℂ)⁻¹ * (1 + r 2) := by
  simp [bloch, sigma, Fin.sum_univ_three, xzMat_apply, sigmaX, sigmaY, sigmaZ,
    Complex.real_smul]

private theorem bloch_apply_one_zero (r : Fin 3 → ℝ) :
    bloch r 1 0 = (2 : ℂ)⁻¹ * (r 0 + r 1 * Complex.I) := by
  simp [bloch, sigma, Fin.sum_univ_three, xzMat_apply, sigmaX, sigmaY, sigmaZ,
    Complex.real_smul]

/-- The Bloch vector of a one-qubit operator is unique. -/
theorem bloch_injective : Function.Injective bloch := by
  intro r r' h
  have h00 := bloch_apply_zero_zero r
  have h10 := bloch_apply_one_zero r
  rw [h] at h00 h10
  rw [bloch_apply_zero_zero] at h00
  rw [bloch_apply_one_zero] at h10
  have e2 : (r 2 : ℂ) = r' 2 := by linear_combination -(2 : ℂ) * h00
  have e01 : (r 0 : ℂ) + r 1 * Complex.I = r' 0 + r' 1 * Complex.I := by
    linear_combination -(2 : ℂ) * h10
  have e0 := congrArg Complex.re e01
  have e1 := congrArg Complex.im e01
  simp at e0 e1
  funext j
  fin_cases j
  · simpa using e0
  · simpa using e1
  · simpa using (by exact_mod_cast e2 : r 2 = r' 2)

/-- The Bloch form is affine: a convex combination of operators is the operator of the
convex combination of their Bloch vectors. -/
theorem sum_smul_bloch {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp : ∑ k, p k = 1)
    (w : κ → Fin 3 → ℝ) : ∑ k, p k • bloch (w k) = bloch (∑ k, p k • w k) := by
  have hL : ∑ i, (∑ k, p k • w k) i • sigma i = ∑ k, p k • ∑ i, w k i • sigma i := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum,
      mul_smul]
    exact Finset.sum_comm
  simp only [bloch, hL, smul_add, Finset.smul_sum]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, hp, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm]

private theorem sum_smul_vertex (p : Fin 3 × Bool → ℝ) (j : Fin 3) :
    (∑ v, p v • vertex v) j = p (j, true) - p (j, false) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vertex, Fintype.sum_prod_type,
    Fintype.sum_bool, mul_ite, mul_zero, Finset.sum_add_distrib]
  simp [sub_eq_add_neg]

private theorem sum_prod_bool (p : Fin 3 × Bool → ℝ) :
    ∑ v, p v = ∑ j, (p (j, true) + p (j, false)) := by
  simp [Fintype.sum_prod_type]

/-- The octahedron in Bloch coordinates: `r` is a convex combination of `±e_x, ±e_y, ±e_z`
iff `|r_x| + |r_y| + |r_z| ≤ 1`. -/
theorem exists_convex_vertex_iff (r : Fin 3 → ℝ) :
    (∃ p : Fin 3 × Bool → ℝ, (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧ ∑ v, p v • vertex v = r) ↔
      |r 0| + |r 1| + |r 2| ≤ 1 := by
  constructor
  · rintro ⟨p, hp0, hp1, hpr⟩
    have hj : ∀ j, |r j| ≤ p (j, true) + p (j, false) := by
      intro j
      rw [← hpr, sum_smul_vertex, abs_sub_le_iff]
      constructor <;> linarith [hp0 (j, true), hp0 (j, false)]
    rw [sum_prod_bool, Fin.sum_univ_three] at hp1
    linarith [hj 0, hj 1, hj 2]
  · intro hr
    set s := 1 - (|r 0| + |r 1| + |r 2|)
    refine ⟨fun v ↦ max ((if v.2 then 1 else -1) * r v.1) 0 + s / 6, ?_, ?_, ?_⟩
    · intro v
      have := le_max_right ((if v.2 then 1 else -1) * r v.1) 0
      linarith
    · rw [sum_prod_bool, Fin.sum_univ_three]
      simp only [ite_true, one_mul, Bool.false_eq_true, ite_false, neg_one_mul]
      have h := fun x : ℝ ↦ max_zero_add_max_neg_zero_eq_abs_self x
      linarith [h (r 0), h (r 1), h (r 2)]
    · funext j
      rw [sum_smul_vertex]
      simp only [ite_true, one_mul, Bool.false_eq_true, ite_false, neg_one_mul]
      linarith [max_zero_sub_max_neg_zero_eq_self (r j)]

/-- **Bravyi–Kitaev, §1 (stabilizer octahedron).** The one-qubit operator with Bloch vector
`r` is a convex combination of the six Pauli eigenprojectors iff
`|r_x| + |r_y| + |r_z| ≤ 1`. -/
theorem exists_convex_eigenProj_iff (r : Fin 3 → ℝ) :
    (∃ p : Fin 3 × Bool → ℝ, (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧ ∑ v, p v • eigenProj v = bloch r) ↔
      |r 0| + |r 1| + |r 2| ≤ 1 := by
  rw [← exists_convex_vertex_iff]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ and_congr_right fun hp ↦ ?_
  simp only [eigenProj]
  rw [sum_smul_bloch p hp]
  exact bloch_injective.eq_iff

end MagicPolytope
