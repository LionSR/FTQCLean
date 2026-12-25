/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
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

/-- The phase gate `S = diag(1, i)`. -/
noncomputable def sGate : Matrix F2 F2 ℂ :=
  Matrix.of fun a b ↦ if a = b then (if a = 0 then 1 else Complex.I) else 0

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
  simp [Matrix.mul_apply, F2.sum_eq, xzMat_apply, sGate, sigmaX, sigmaY, sigmaZ, Matrix.one_apply,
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

/-! ### The one-qubit Clifford group and its action on Bloch vectors -/

/-- The one-qubit Clifford group: unitaries mapping each Pauli matrix to a Pauli matrix up to
sign under conjugation. Since `U σ U†` is Hermitian for Hermitian `σ`, the sign is the only
phase allowed, so this is the normalizer of the Pauli group (BK, §1, "Clifford group"). -/
def IsCliffordOne (U : Matrix F2 F2 ℂ) : Prop :=
  U * Uᴴ = 1 ∧ ∀ i, ∃ j, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ U * sigma i * Uᴴ = s • sigma j

/-- The orbit of `ρ` under conjugation by the one-qubit Clifford group. Conjugation removes
global phases, so this is the orbit modulo phases. -/
def orbit (ρ : Matrix F2 F2 ℂ) : Set (Matrix F2 F2 ℂ) :=
  {τ | ∃ U, IsCliffordOne U ∧ τ = U * ρ * Uᴴ}

theorem isCliffordOne_one : IsCliffordOne 1 :=
  ⟨by simp, fun i ↦ ⟨i, 1, Or.inl rfl, by simp⟩⟩

theorem IsCliffordOne.mul {U V : Matrix F2 F2 ℂ} (hU : IsCliffordOne U) (hV : IsCliffordOne V) :
    IsCliffordOne (U * V) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV.1,
      Matrix.one_mul, hU.1]
  · obtain ⟨j, s, hs, hj⟩ := hV.2 i
    obtain ⟨k, t, ht, hk⟩ := hU.2 j
    refine ⟨k, s * t, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
    · rw [Matrix.conjTranspose_mul, show U * V * sigma i * (Vᴴ * Uᴴ) =
        U * (V * sigma i * Vᴴ) * Uᴴ by simp only [Matrix.mul_assoc], hj, Matrix.mul_smul,
        Matrix.smul_mul, hk, smul_smul]

theorem mem_orbit_self (ρ : Matrix F2 F2 ℂ) : ρ ∈ orbit ρ :=
  ⟨1, isCliffordOne_one, by simp⟩

theorem conj_mem_orbit {ρ τ U : Matrix F2 F2 ℂ} (hU : IsCliffordOne U) (h : τ ∈ orbit ρ) :
    U * τ * Uᴴ ∈ orbit ρ := by
  obtain ⟨V, hV, rfl⟩ := h
  exact ⟨U * V, hU.mul hV, by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩

/-- A unitary permuting the Pauli matrices with signs acts on Bloch vectors by the signed
permutation. -/
theorem conj_bloch {U : Matrix F2 F2 ℂ} (hU : U * Uᴴ = 1) (e : Equiv.Perm (Fin 3))
    (s : Fin 3 → ℝ) (h : ∀ i, U * sigma i * Uᴴ = s i • sigma (e i)) (r : Fin 3 → ℝ) :
    U * bloch r * Uᴴ = bloch (fun j ↦ s (e.symm j) * r (e.symm j)) := by
  have hL : U * (∑ i, r i • sigma i) * Uᴴ = ∑ i, (s i * r i) • sigma (e i) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, h, smul_smul, mul_comm]
  simp only [bloch]
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one, hU, hL]
  congr 2
  rw [← Equiv.sum_comp e (fun j ↦ (s (e.symm j) * r (e.symm j)) • sigma j)]
  simp

/-- Every one-qubit Clifford unitary permutes the three Pauli axes with signs. -/
theorem IsCliffordOne.exists_perm {U : Matrix F2 F2 ℂ} (hU : IsCliffordOne U) :
    ∃ (e : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i, U * sigma i * Uᴴ = s i • sigma (e i) := by
  choose π s hs h using hU.2
  have hUh : Uᴴ * U = 1 := mul_eq_one_comm.mp hU.1
  have hconj : ∀ A B, U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ) := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUh, Matrix.one_mul]
  have hinj : Function.Injective π := by
    intro i j hij
    by_contra hne
    have h1 := congrArg (fun A ↦ U * A * Uᴴ) (sigma_anticomm hne)
    simp only [Matrix.mul_neg, Matrix.neg_mul] at h1
    rw [hconj, hconj, h i, h j, hij, smul_mul_smul_comm, smul_mul_smul_comm, sigma_mul_self]
      at h1
    have h00 := congrFun (congrFun h1 0) 0
    rcases hs i with hi | hi <;> rcases hs j with hj | hj <;>
      simp [hi, hj] at h00 <;> norm_num at h00
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp hinj), s, hs, h⟩

private theorem sigma_conj_sigma (k i : Fin 3) :
    sigma k * sigma i * (sigma k)ᴴ = (if i = k then (1 : ℝ) else -1) • sigma i := by
  rw [sigma_conjTranspose]
  split_ifs with h
  · subst h
    rw [sigma_mul_self, Matrix.one_mul, one_smul]
  · rw [sigma_anticomm (Ne.symm h), Matrix.neg_mul, Matrix.mul_assoc, sigma_mul_self,
      Matrix.mul_one, neg_one_smul]

theorem isCliffordOne_sigma (k : Fin 3) : IsCliffordOne (sigma k) := by
  refine ⟨by rw [sigma_conjTranspose, sigma_mul_self], fun i ↦ ⟨i, _, ?_, sigma_conj_sigma k i⟩⟩
  split_ifs <;> simp

private theorem sGate_mul_conjTranspose : sGate * sGateᴴ = 1 := by mat2

private theorem sGate_conj (i : Fin 3) :
    sGate * sigma i * sGateᴴ = ![(1 : ℝ), -1, 1] i • sigma (Equiv.swap 0 1 i) := by
  fin_cases i <;>
    simp only [sigma, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      cons_val_zero, cons_val_one, Equiv.swap_apply_left, Equiv.swap_apply_right, neg_smul,
      one_smul, Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
        (show (2 : Fin 3) ≠ 1 by decide)] <;> mat2

theorem isCliffordOne_sGate : IsCliffordOne sGate := by
  refine ⟨sGate_mul_conjTranspose, fun i ↦ ⟨_, _, ?_, sGate_conj i⟩⟩
  fin_cases i <;> simp

/-- The axis permutation `X ↦ Z ↦ Y ↦ X` of the face Clifford `R`. -/
def rPerm : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

private theorem rGate_conj (i : Fin 3) : rGate * sigma i * rGateᴴ = (1 : ℝ) • sigma (rPerm i) := by
  rw [one_smul]
  fin_cases i
  · exact rGate_conj_sigmaX
  · exact rGate_conj_sigmaY
  · exact rGate_conj_sigmaZ

private theorem rGate_mul_conjTranspose : rGate * rGateᴴ = 1 :=
  mul_eq_one_comm.mp rGate_conjTranspose_mul_self

theorem isCliffordOne_rGate : IsCliffordOne rGate :=
  ⟨rGate_mul_conjTranspose, fun i ↦ ⟨_, 1, Or.inl rfl, rGate_conj i⟩⟩

section Steps

variable {ρ : Matrix F2 F2 ℂ} {v : Fin 3 → ℝ}

private theorem mem_of_eq {w : Fin 3 → ℝ} (h : bloch v ∈ orbit ρ) (hw : w = v) :
    bloch w ∈ orbit ρ := hw ▸ h

private theorem step_sigma (k : Fin 3) (h : bloch v ∈ orbit ρ) :
    bloch (fun j ↦ (if j = k then (1 : ℝ) else -1) * v j) ∈ orbit ρ := by
  have := conj_mem_orbit (isCliffordOne_sigma k) h
  rwa [conj_bloch (isCliffordOne_sigma k).1 (Equiv.refl _) _ (sigma_conj_sigma k)] at this

private theorem step_X (h : bloch v ∈ orbit ρ) : bloch ![v 0, -v 1, -v 2] ∈ orbit ρ := by
  convert step_sigma 0 h using 2
  funext j; fin_cases j <;> simp

private theorem step_Y (h : bloch v ∈ orbit ρ) : bloch ![-v 0, v 1, -v 2] ∈ orbit ρ := by
  convert step_sigma 1 h using 2
  funext j; fin_cases j <;> simp

private theorem step_Z (h : bloch v ∈ orbit ρ) : bloch ![-v 0, -v 1, v 2] ∈ orbit ρ := by
  convert step_sigma 2 h using 2
  funext j; fin_cases j <;> simp

private theorem step_S (h : bloch v ∈ orbit ρ) : bloch ![-v 1, v 0, v 2] ∈ orbit ρ := by
  have := conj_mem_orbit isCliffordOne_sGate h
  rw [conj_bloch sGate_mul_conjTranspose _ _ sGate_conj] at this
  convert this using 2
  funext j; fin_cases j <;> simp [Equiv.swap_apply_of_ne_of_ne]

private theorem step_R (h : bloch v ∈ orbit ρ) : bloch ![v 1, v 2, v 0] ∈ orbit ρ := by
  have := conj_mem_orbit isCliffordOne_rGate h
  rw [conj_bloch rGate_mul_conjTranspose _ _ rGate_conj] at this
  convert this using 2
  funext j; fin_cases j <;> simp [rPerm]

end Steps

/-- The orbit of a Bloch operator lies among the signed permutations of its Bloch vector. -/
theorem exists_of_mem_orbit {r : Fin 3 → ℝ} {τ : Matrix F2 F2 ℂ} (h : τ ∈ orbit (bloch r)) :
    ∃ (e : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧
      τ = bloch (fun j ↦ s (e.symm j) * r (e.symm j)) := by
  obtain ⟨U, hU, rfl⟩ := h
  obtain ⟨e, s, hs, he⟩ := hU.exists_perm
  exact ⟨e, s, hs, conj_bloch hU.1 e s he r⟩

private theorem sign_mul {t : ℝ} (ht : t = 1 ∨ t = -1) (c : ℝ) :
    t * c = if decide (t = 1) then c else -c := by
  rcases ht with rfl | rfl <;> norm_num

private theorem ite_inj {a a' : Bool} {c : ℝ} (hc : c ≠ 0)
    (h : (if a then c else -c) = if a' then c else -c) : a = a' := by
  cases a <;> cases a' <;> first
    | rfl
    | (exfalso; simp only [ite_true, ite_false, Bool.false_eq_true] at h; exact hc (by linarith))

/-! ### `T`-type magic states -/

/-- The Bloch vectors `(±c, ±c, ±c)`. -/
def tVec (c : ℝ) (b : Fin 3 → Bool) : Fin 3 → ℝ := fun j ↦ if b j then c else -c

theorem tVec_injective {c : ℝ} (hc : c ≠ 0) : Function.Injective (tVec c) := by
  intro b b' h
  funext j
  exact ite_inj hc (congrFun h j)

/-- The Clifford orbit of the operator with Bloch vector `(c, c, c)` consists of the operators
with Bloch vectors `(±c, ±c, ±c)`. -/
theorem orbit_bloch_const (c : ℝ) :
    orbit (bloch fun _ ↦ c) = Set.range fun b ↦ bloch (tVec c b) := by
  ext τ
  constructor
  · intro h
    obtain ⟨e, s, hs, rfl⟩ := exists_of_mem_orbit h
    refine ⟨fun j ↦ decide (s (e.symm j) = 1), congrArg bloch (funext fun j ↦ ?_)⟩
    simp only [tVec]
    rw [sign_mul (hs _)]
  · rintro ⟨b, rfl⟩
    have h0 := mem_orbit_self (bloch fun _ ↦ c)
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2
    · exact mem_of_eq (step_X (step_S h0)) (by funext j; fin_cases j <;> simp [tVec, *])
    · exact mem_of_eq (step_Z h0) (by funext j; fin_cases j <;> simp [tVec, *])
    · exact mem_of_eq (step_Y h0) (by funext j; fin_cases j <;> simp [tVec, *])
    · exact mem_of_eq (step_S h0) (by funext j; fin_cases j <;> simp [tVec, *])
    · exact mem_of_eq (step_X h0) (by funext j; fin_cases j <;> simp [tVec, *])
    · exact mem_of_eq (step_Z (step_S h0)) (by funext j; fin_cases j <;> simp [tVec, *])
    · exact mem_of_eq (step_Y (step_S h0)) (by funext j; fin_cases j <;> simp [tVec, *])
    · exact mem_of_eq h0 (by funext j; fin_cases j <;> simp [tVec, *])

/-- `|T⟩⟨T|`, with Bloch vector `(1, 1, 1)/√3`: the `+1` eigenprojector of
`(X + Y + Z)/√3` (BK, definition of `|T⟩`). -/
noncomputable def tState : Matrix F2 F2 ℂ := bloch fun _ ↦ (√3)⁻¹

theorem tState_eq_projRPlus : tState = projRPlus := by
  simp only [tState, bloch, projRPlus, faceState, sigmaSum, invSqrt3, Fin.sum_univ_three, sigma]
  simp [← Complex.coe_smul, smul_add]

/-- **Bravyi–Kitaev, definition of `T`-type magic states.** The orbit of `|T⟩⟨T|` under the
one-qubit Clifford group (modulo phases) has eight elements. -/
theorem ncard_orbit_tState : (orbit tState).ncard = 8 := by
  have hc : (√3)⁻¹ ≠ 0 := by positivity
  rw [tState, orbit_bloch_const, Set.ncard_range_of_injective (f := fun b ↦ bloch (tVec _ b))
    fun x y h ↦ tVec_injective hc (bloch_injective h)]
  simp

/-! ### `H`-type magic states -/

/-- The Bloch vectors with one zero coordinate `k` and coordinates `±c` at `k + 1`, `k + 2`. -/
def hVec (c : ℝ) (x : Fin 3 × Bool × Bool) : Fin 3 → ℝ := fun j ↦
  if j = x.1 then 0 else if j = x.1 + 1 then (if x.2.1 then c else -c)
  else (if x.2.2 then c else -c)

private theorem fin3_ne (k : Fin 3) : k + 1 ≠ k := by
  revert k; decide

private theorem fin3_ne₂ (k : Fin 3) : k + 2 ≠ k := by
  revert k; decide

private theorem fin3_ne₃ (k : Fin 3) : k + 2 ≠ k + 1 := by
  revert k; decide

private theorem third_of_ne {j k : Fin 3} (h0 : j ≠ k) (h1 : j ≠ k + 1) : j = k + 2 := by
  revert j k; decide

theorem hVec_injective {c : ℝ} (hc : c ≠ 0) : Function.Injective (hVec c) := by
  rintro ⟨k, a, b⟩ ⟨k', a', b'⟩ h
  have hk : k = k' := by
    by_contra hne
    have := congrFun h k
    simp only [hVec, ite_true, hne, ite_false] at this
    split_ifs at this <;> [exact hc (by linarith); exact hc (by linarith);
      exact hc (by linarith); exact hc (by linarith)]
  subst hk
  have h1 := congrFun h (k + 1)
  have h2 := congrFun h (k + 2)
  have n1 := fin3_ne k
  have n2 := fin3_ne₂ k
  have n3 := fin3_ne₃ k
  simp only [hVec, n1, n2, n3, ite_true, ite_false] at h1 h2
  rw [ite_inj hc h1, ite_inj hc h2]

/-- The Clifford orbit of the operator with Bloch vector `(c, 0, c)` consists of the twelve
operators with one zero Bloch coordinate and the other two equal to `±c`. -/
theorem orbit_bloch_edge (c : ℝ) :
    orbit (bloch ![c, 0, c]) = Set.range fun x ↦ bloch (hVec c x) := by
  ext τ
  constructor
  · intro h
    obtain ⟨e, s, hs, rfl⟩ := exists_of_mem_orbit h
    refine ⟨(e 1, decide (s (e.symm (e 1 + 1)) = 1), decide (s (e.symm (e 1 + 2)) = 1)),
      congrArg bloch (funext fun j ↦ ?_)⟩
    simp only [hVec]
    by_cases hj : j = e 1
    · subst hj; simp
    · have hr : ![c, 0, c] (e.symm j) = c := by
        have : e.symm j ≠ 1 := fun h' ↦ hj (by rw [← h', Equiv.apply_symm_apply])
        generalize e.symm j = m at this
        fin_cases m <;> simp_all
      simp only [hj, ite_false, hr]
      by_cases hj1 : j = e 1 + 1
      · simp only [hj1, ite_true]
        rw [sign_mul (hs _)]
      · have hj2 : j = e 1 + 2 := third_of_ne hj hj1
        simp only [hj1, ite_false]
        rw [hj2, sign_mul (hs _)]
  · rintro ⟨⟨k, a, b⟩, rfl⟩
    have h0 := mem_orbit_self (bloch ![c, 0, c])
    have h1 := step_R h0
    have h2 := step_R h1
    fin_cases k <;> cases a <;> cases b
    · exact mem_of_eq (step_X h1) (by funext j; fin_cases j <;> simp [hVec])
    · exact mem_of_eq (step_Z h1) (by funext j; fin_cases j <;> simp [hVec])
    · exact mem_of_eq (step_Y h1) (by funext j; fin_cases j <;> simp [hVec])
    · exact mem_of_eq h1 (by funext j; fin_cases j <;> simp [hVec])
    · exact mem_of_eq (step_Y h0) (by funext j; fin_cases j <;> simp [hVec])
    · exact mem_of_eq (step_X h0) (by funext j; fin_cases j <;> simp [hVec])
    · exact mem_of_eq (step_Z h0) (by funext j; fin_cases j <;> simp [hVec])
    · exact mem_of_eq h0 (by funext j; fin_cases j <;> simp [hVec])
    · exact mem_of_eq (step_Z h2) (by funext j; fin_cases j <;> simp [hVec])
    · exact mem_of_eq (step_Y h2) (by funext j; fin_cases j <;> simp [hVec])
    · exact mem_of_eq (step_X h2) (by funext j; fin_cases j <;> simp [hVec])
    · exact mem_of_eq h2 (by funext j; fin_cases j <;> simp [hVec])

/-- `|H⟩⟨H|`, with Bloch vector `(1, 0, 1)/√2`: the `+1` eigenprojector of the Hadamard gate
`(X + Z)/√2` (BK, definition of `|H⟩`). -/
noncomputable def hState : Matrix F2 F2 ℂ := bloch ![(√2)⁻¹, 0, (√2)⁻¹]

/-- **Bravyi–Kitaev, definition of `H`-type magic states.** The orbit of `|H⟩⟨H|` under the
one-qubit Clifford group (modulo phases) has twelve elements. -/
theorem ncard_orbit_hState : (orbit hState).ncard = 12 := by
  have hc : (√2)⁻¹ ≠ 0 := by positivity
  rw [hState, orbit_bloch_edge, Set.ncard_range_of_injective (f := fun x ↦ bloch (hVec _ x))
    fun x y h ↦ hVec_injective hc (bloch_injective h)]
  simp

end MagicPolytope
