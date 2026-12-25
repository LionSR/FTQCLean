/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Maximal
import FTQCLean.FT.ClosedSubgroupTangent
import FTQCLean.FT.UniversalityPauliRotation

/-!
# Theorem 6.9: the Clifford group and any other gate are universal

Gottesman's Theorem 6.9 says that every group of gates `G` with `Ĉ_n ⊊ G` is dense. This file
proves it in `U(2^n)`, on any number of qubits (`dense_of_clifford_le`). If `G` is infinite modulo
phases, steps 1 to 3 reduce the theorem to the case of a Pauli rotation
(`FTQCLean.FT.UniversalityPauliRotation`). If `G` is finite modulo phases, it lies in the Clifford
group (Nebe, Rains and Sloane; `cliffordMaximal`, step 4).

1. **Lie algebra** (`FTQCLean.FT.ClosedSubgroupTangent`). If `G` is not finite modulo phases,
   the closure of `G` contains `exp(tX)` for all `t` and some nonzero traceless skew-Hermitian
   `X`, and the set of such `X` is a real vector space stable under conjugation by `G`.

2. **Pauli twirl** (`twirl_eq`). For the Hermitian Pauli matrices `σ_w`,
   `σ_w σ_u σ_w = (-1)^{⟨w, u⟩} σ_u`, and the character sums `∑_w (-1)^{⟨a, w⟩}` vanish for
   `a ≠ 0` (nondegeneracy of the symplectic form). Hence
   `∑_w (-1)^{⟨v, w⟩} σ_w M σ_w = 2^n tr(σ_v M) σ_v`: twirling over the Pauli group with a sign
   character projects onto one Pauli component.

3. **A Pauli rotation** (`exists_pauli_mem_lieAlgebra`). Since `X ≠ 0` is traceless, some
   `tr(σ_v X)`, `v ≠ 0`, is nonzero, and the twirl puts `i σ_v` in the Lie algebra. So
   `exp(t i σ_v) = cos t + i sin t σ_v` (`exp_smul_I_smul`, through the algebra map `ℂ → M_d`
   sending `i` to `i σ_v`) lies in the closure of `G` for every `t`; with `t = π/8` the
   Pauli-rotation case of Theorem 6.9 (`dense_of_clifford_le_of_pauliRot`) applies.

4. **Maximality of the Clifford group** (`cliffordMaximal`). If `G ⊇ C_n` is finite modulo phases,
   its elements of determinant one form a finite group that contains the Hadamard and phase gates
   up to phases, so they are Clifford unitaries (`Clifford.le_of_finite`).

5. **Statements.** `dense_of_clifford_le_of_not_finiteModPhases` is the infinite case;
   `dense_of_clifford_le_of_pow` and `dense_of_clifford_le_of_eigenvalues` cover every extra gate
   none of whose positive powers is a phase. These do not use maximality.
   `theorem69_iff_cliffordMaximal` shows that Theorem 6.9 for all groups on a register is
   equivalent to the maximality of its Clifford group.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.5, Theorem 6.9; G. Nebe, E. M. Rains and N. J. A. Sloane, *The invariants of the
Clifford groups*, Des. Codes Cryptogr. 24 (2001), Theorem 6.5 (maximality of the Clifford group).

## Main definitions

* `UniversalityInfinite.sig`: the Hermitian Pauli matrix `σ_v`.
* `UniversalityInfinite.twirl`: the signed Pauli twirl `∑_w (-1)^{⟨v, w⟩} σ_w M σ_w`.
* `UniversalityInfinite.CliffordMaximal`: maximality of the Clifford group among groups that
  are finite modulo phases.

## Main statements

* `UniversalityInfinite.twirl_eq`: the twirl projects onto a Pauli component.
* `UniversalityInfinite.exists_pauli_mem_lieAlgebra`: a Pauli direction in the Lie algebra.
* `UniversalityInfinite.dense_of_clifford_le_of_not_finiteModPhases`: **Theorem 6.9 for groups
  infinite modulo phases**.
* `UniversalityInfinite.dense_of_clifford_le_of_pow`,
  `UniversalityInfinite.dense_of_clifford_le_of_eigenvalues`,
  `UniversalityInfinite.dense_closure_clifford_sup_zpowers`: an extra gate of infinite order
  modulo phases.
* `UniversalityInfinite.theorem69_iff_cliffordMaximal`: Theorem 6.9 on a register is equivalent
  to the maximality of its Clifford group.
* `UniversalityInfinite.cliffordMaximal`: **the Clifford group is maximal** among the groups that
  are finite modulo phases.
* `UniversalityInfinite.dense_of_clifford_le`: **Theorem 6.9** in `U(2^n)`.
* `UniversalityInfinite.dense_closure_gateSet_insert`: the gate set `{H, S, CNOT, phases, U}` is
  universal for every `U` outside the Clifford group.
-/

open Matrix Filter Topology Pauli ClosedSubgroupTangent UniversalityPauliRotation
open scoped Matrix

namespace UniversalityInfinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Signed Pauli twirls -/

/-- The Hermitian Pauli matrix `σ_v` over the symplectic vector `v`. -/
noncomputable abbrev sig (v : Symp ι F2) : Matrix (ι → F2) (ι → F2) ℂ := toMatrix (herm v)

/-- The sign character `(-1)^a` of `F2`. -/
def sgn (a : F2) : ℝ := if a = 0 then 1 else -1

theorem sgn_add (a b : F2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 + 1 : F2) = 0 := by decide
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [sgn, h11]

theorem sgn_mul_self (a : F2) : sgn a * sgn a = 1 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp [sgn]

theorem sig_mul_self (v : Symp ι F2) : sig v * sig v = 1 :=
  toMatrix_mul_self_of_isHermitian (isHermitian_herm v)

theorem sig_conjTranspose (v : Symp ι F2) : (sig v)ᴴ = sig v :=
  isHermitian_toMatrix_herm v

/-- Conjugating `σ_u` by `σ_w` multiplies it by the commutation sign `(-1)^{⟨w, u⟩}`. -/
theorem sig_conj (w u : Symp ι F2) :
    sig w * sig u * sig w = (sgn (Symp.form w u) : ℂ) • sig u := by
  rcases F2.eq_zero_or_eq_one (Symp.form w u) with h | h
  · have hc : sig w * sig u = sig u * sig w :=
      toMatrix_mul_eq_iff.mpr (by rw [toSymp_herm, toSymp_herm, h])
    rw [hc, Matrix.mul_assoc, sig_mul_self, Matrix.mul_one, h]
    simp [sgn]
  · have hc : sig w * sig u = -(sig u * sig w) :=
      toMatrix_mul_eq_neg_iff.mpr (by rw [toSymp_herm, toSymp_herm, h])
    rw [hc, Matrix.neg_mul, Matrix.mul_assoc, sig_mul_self, Matrix.mul_one, h]
    simp [sgn]

omit [Fintype ι] [DecidableEq ι] in
theorem neg_symp (x : Symp ι F2) : -x = x :=
  funext fun i ↦ ZMod.neg_eq_self_mod_two (x i)

/-- **Character sums**: `∑_w (-1)^{⟨a, w⟩}` is `4^n` for `a = 0` and `0` otherwise. -/
theorem sum_sgn_form (a : Symp ι F2) :
    ∑ w : Symp ι F2, sgn (Symp.form a w) =
      if a = 0 then (Fintype.card (Symp ι F2) : ℝ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [sgn]
  · obtain ⟨w₀, hw₀⟩ : ∃ w₀, Symp.form a w₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (Symp.form_nondegenerate.1 a h)
    have hw₀' : Symp.form a w₀ = 1 := (F2.eq_zero_or_eq_one _).resolve_left hw₀
    have hshift : ∑ w : Symp ι F2, sgn (Symp.form a w) =
        ∑ w : Symp ι F2, sgn (Symp.form a (w + w₀)) :=
      (Fintype.sum_equiv (Equiv.addRight w₀) _ _ fun _ ↦ rfl).symm
    have hneg : ∑ w : Symp ι F2, sgn (Symp.form a (w + w₀)) =
        -∑ w : Symp ι F2, sgn (Symp.form a w) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_add, sgn_add, hw₀']
      simp [sgn]
    linarith

/-- Products of two commutation signs. -/
theorem sum_sgn_mul_sgn (v u : Symp ι F2) :
    ∑ w : Symp ι F2, sgn (Symp.form v w) * sgn (Symp.form w u) =
      if u = v then (Fintype.card (Symp ι F2) : ℝ) else 0 := by
  have h : ∀ w, sgn (Symp.form v w) * sgn (Symp.form w u) = sgn (Symp.form (v + u) w) :=
    fun w ↦ by rw [Symp.form_comm w u, map_add, LinearMap.add_apply, sgn_add]
  simp_rw [h]
  rw [sum_sgn_form]
  have hiff : v + u = 0 ↔ u = v := by
    rw [add_eq_zero_iff_eq_neg, neg_symp, eq_comm]
  simp only [hiff]

/-- The signed Pauli twirl `∑_w (-1)^{⟨v, w⟩} σ_w M σ_w`. -/
noncomputable def twirl (v : Symp ι F2) (M : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  ∑ w : Symp ι F2, (sgn (Symp.form v w) : ℂ) • (sig w * M * sig w)

theorem twirl_sig (v u : Symp ι F2) :
    twirl v (sig u) = if u = v then (Fintype.card (Symp ι F2) : ℂ) • sig v else 0 := by
  have h : ∀ w, (sgn (Symp.form v w) : ℂ) • (sig w * sig u * sig w) =
      ((sgn (Symp.form v w) * sgn (Symp.form w u) : ℝ) : ℂ) • sig u := fun w ↦ by
    rw [sig_conj, smul_smul]
    push_cast
    rfl
  rw [twirl]
  simp_rw [h]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, sum_sgn_mul_sgn]
  split_ifs with huv
  · subst huv
    simp
  · simp

theorem twirl_add (v : Symp ι F2) (M N : Matrix (ι → F2) (ι → F2) ℂ) :
    twirl v (M + N) = twirl v M + twirl v N := by
  simp only [twirl, Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]

theorem twirl_smul (v : Symp ι F2) (c : ℂ) (M : Matrix (ι → F2) (ι → F2) ℂ) :
    twirl v (c • M) = c • twirl v M := by
  simp only [twirl, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ smul_comm _ _ _

theorem twirl_sum (v : Symp ι F2) (f : Symp ι F2 → Matrix (ι → F2) (ι → F2) ℂ) :
    twirl v (∑ u, f u) = ∑ u, twirl v (f u) := by
  simp only [twirl, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  exact Finset.sum_comm

/-- **The twirl projects onto a Pauli component**:
`∑_w (-1)^{⟨v, w⟩} σ_w M σ_w = 2^n tr(σ_v M) σ_v`. -/
theorem twirl_eq (v : Symp ι F2) (M : Matrix (ι → F2) (ι → F2) ℂ) :
    twirl v M = ((2 : ℂ) ^ Fintype.card ι * (sig v * M).trace) • sig v := by
  conv_lhs => rw [eq_sum_trace_smul_toMatrix_herm M]
  rw [twirl_sum]
  simp_rw [twirl_smul, twirl_sig, smul_ite, smul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [smul_smul]
  congr 1
  have hcard : (Fintype.card (Symp ι F2) : ℂ) = (2 : ℂ) ^ Fintype.card ι * 2 ^ Fintype.card ι := by
    rw [← pow_add]
    simp [Symp, Fintype.card_sum, ZMod.card]
  rw [hcard]
  field_simp

/-! ### A Pauli direction in the Lie algebra -/

/-- Scalar multiplication by a real number, as a complex scalar or a real one. -/
theorem ofReal_smul_matrix {m : Type*} (r : ℝ) (M : Matrix m m ℂ) : (r : ℂ) • M = r • M := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]

theorem herm_mem_clifford (w : Symp ι F2) :
    (toUnitary (herm w) : Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι :=
  (Clifford.ofPauli (herm w)).property

/-- **A Pauli direction in the Lie algebra.** If `G` contains the Clifford group and its Lie
algebra contains a nonzero traceless `X`, it contains `i σ_v` for some `v ≠ 0`. -/
theorem exists_pauli_mem_lieAlgebra {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hCG : Clifford ι ≤ G) {X : Matrix (ι → F2) (ι → F2) ℂ} (hX : X ∈ lieAlgebra G)
    (hX0 : X ≠ 0) (htr : X.trace = 0) :
    ∃ v : Symp ι F2, v ≠ 0 ∧ Complex.I • sig v ∈ lieAlgebra G := by
  -- A nonzero Pauli coefficient.
  obtain ⟨v, hv⟩ : ∃ v : Symp ι F2, (sig v * X).trace ≠ 0 := by
    by_contra h
    push Not at h
    apply hX0
    rw [eq_sum_trace_smul_toMatrix_herm X]
    exact Finset.sum_eq_zero fun v _ ↦ by rw [h v, mul_zero, zero_smul]
  have hv0 : v ≠ 0 := by
    rintro rfl
    apply hv
    rw [sig, herm_zero, map_one, Matrix.one_mul, htr]
  refine ⟨v, hv0, ?_⟩
  -- The twirl of `X` is in the Lie algebra.
  have htw : twirl v X ∈ lieAlgebra G := by
    refine Submodule.sum_mem _ fun w _ ↦ ?_
    rw [ofReal_smul_matrix]
    refine Submodule.smul_mem _ _ ?_
    have hmem := conj_mem_lieAlgebra (G.le_topologicalClosure (hCG (herm_mem_clifford w))) hX
    rwa [coe_toUnitary, sig_conjTranspose] at hmem
  -- The coefficient is purely imaginary.
  set z := (sig v * X).trace with hz
  have hzre : z.re = 0 := by
    have h1 : star z = -z := by
      rw [hz, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, sig_conjTranspose, hX.1,
        Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
    have h2 := congrArg Complex.re h1
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h2
    linarith
  have hzim : z.im ≠ 0 := fun h ↦ hv (Complex.ext hzre h)
  have hzI : z = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hzre]
  rw [twirl_eq, ← hz, hzI] at htw
  have hr : ((2 : ℂ) ^ Fintype.card ι * ((z.im : ℂ) * Complex.I)) • sig v =
      ((2 ^ Fintype.card ι * z.im : ℝ)) • (Complex.I • sig v) := by
    rw [← ofReal_smul_matrix, smul_smul]
    congr 1
    push_cast
    ring
  rw [hr] at htw
  have hne : (2 ^ Fintype.card ι * z.im : ℝ) ≠ 0 := mul_ne_zero (by positivity) hzim
  have := Submodule.smul_mem _ (2 ^ Fintype.card ι * z.im : ℝ)⁻¹ htw
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this

/-! ### The exponential of `i A` for an involution `A` -/

/-- `exp(t i A) = cos t + i sin t A` when `A² = 1`: the real algebra map `ℂ → M_d` sending `i`
to `i A` commutes with the exponential. -/
theorem exp_smul_I_smul {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ}
    (hA : A * A = 1) (t : ℝ) :
    NormedSpace.exp (t • (Complex.I • A)) =
      (Real.cos t : ℂ) • (1 : Matrix m m ℂ) + (Complex.I * Real.sin t) • A := by
  open scoped Matrix.Norms.L2Operator in
  have hJ : (Complex.I • A) * (Complex.I • A) = -1 := by
    rw [smul_mul_smul_comm, hA, Complex.I_mul_I, neg_one_smul]
  let ψ : ℂ →ₐ[ℝ] Matrix m m ℂ := Complex.liftAux (Complex.I • A) hJ
  have hψ : ∀ z : ℂ, ψ z = z.re • (1 : Matrix m m ℂ) + z.im • (Complex.I • A) := fun z ↦ by
    rw [Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]
  have hψc : Continuous ψ := by
    have : (ψ : ℂ → Matrix m m ℂ) =
        fun z ↦ z.re • (1 : Matrix m m ℂ) + z.im • (Complex.I • A) := funext hψ
    rw [this]
    exact (Complex.continuous_re.smul continuous_const).add
      (Complex.continuous_im.smul continuous_const)
  have harg : t • (Complex.I • A) = ψ ((t : ℂ) * Complex.I) := by
    rw [hψ]
    simp
  rw [harg, ← NormedSpace.map_exp ψ hψc, ← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I, hψ,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  rw [← ofReal_smul_matrix, ← ofReal_smul_matrix, smul_smul, mul_comm (Real.sin t : ℂ)]

/-! ### Theorem 6.9 for groups that are infinite modulo phases -/

theorem pi_div_eight_ne (k : ℤ) : Real.pi / 8 ≠ k * (Real.pi / 4) := by
  intro hk
  have h1 : ((2 * k - 1 : ℤ) : ℝ) * Real.pi = 0 := by
    push_cast
    linarith
  rcases mul_eq_zero.mp h1 with h | h
  · have : (2 * k - 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  · exact Real.pi_ne_zero h

/-- **Gottesman, Theorem 6.9, for groups that are infinite modulo phases.** Every subgroup
`G ≤ U(2^n)` containing the Clifford group and not covered by finitely many phase classes
`{c • h}` is dense in `U(2^n)`, on any number of qubits. -/
theorem dense_of_clifford_le_of_not_finiteModPhases
    {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)} (hCG : Clifford ι ≤ G)
    (hG : ¬ FiniteModPhases (G : Set (Matrix.unitaryGroup (ι → F2) ℂ))) :
    Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) := by
  obtain ⟨X, hX, hX0, htr⟩ := exists_mem_lieAlgebra_of_not_finiteModPhases
    (fun g ⟨_, hc⟩ ↦ hCG (Universality.phase_mem_clifford hc)) hG
  obtain ⟨v, hv0, hv⟩ := exists_pauli_mem_lieAlgebra hCG hX hX0 htr
  obtain ⟨g, hg, hge⟩ := hv.2 (Real.pi / 8)
  have hgR : g = ⟨pauliRot (Real.pi / 8) (herm v),
      pauliRot_mem_unitaryGroup (isHermitian_herm v) _⟩ := by
    apply Subtype.ext
    rw [hge, exp_smul_I_smul (sig_mul_self v)]
    rfl
  have hdense := dense_of_clifford_le_of_pauliRot (G := G.topologicalClosure)
    (hCG.trans G.le_topologicalClosure) (isHermitian_herm v) (by rwa [toSymp_herm])
    pi_div_eight_ne (hgR ▸ hg)
  rwa [Subgroup.topologicalClosure_coe, dense_closure] at hdense

/-- **Theorem 6.9 for an extra gate of infinite order modulo phases.** If `G ≥ C_n` contains a
unitary `U` none of whose positive powers is a phase, then `G` is dense. -/
theorem dense_of_clifford_le_of_pow {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hCG : Clifford ι ≤ G) {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G)
    (hpow : ∀ m : ℕ, 0 < m → ∀ c : ℂ,
      ((U ^ m : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) ≠ c • 1) :
    Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
  dense_of_clifford_le_of_not_finiteModPhases hCG
    (not_finiteModPhases_of_pow (fun k ↦ pow_mem hU k) hpow)

theorem pow_mulVec_eigen {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix m m ℂ}
    {x : m → ℂ} {α : ℂ} (hUx : U *ᵥ x = α • x) (k : ℕ) : (U ^ k) *ᵥ x = α ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hUx, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
      mul_comm]

/-- **Theorem 6.9 for an extra gate with two eigenvalues whose ratio is not a root of unity.**
If `G ≥ C_n` contains `U` with eigenvectors `x`, `y` for eigenvalues `α`, `β` and
`α^m ≠ β^m` for all `m ≥ 1`, then `G` is dense. -/
theorem dense_of_clifford_le_of_eigenvalues {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hCG : Clifford ι ≤ G) {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G)
    {x y : (ι → F2) → ℂ} {α β : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hUx : (U : Matrix (ι → F2) (ι → F2) ℂ) *ᵥ x = α • x)
    (hUy : (U : Matrix (ι → F2) (ι → F2) ℂ) *ᵥ y = β • y)
    (hαβ : ∀ m : ℕ, 0 < m → α ^ m ≠ β ^ m) :
    Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) := by
  refine dense_of_clifford_le_of_pow hCG hU fun m hm c hc ↦ hαβ m hm ?_
  have hcoe : ((U ^ m : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      (U : Matrix (ι → F2) (ι → F2) ℂ) ^ m := by simp
  have hxm := pow_mulVec_eigen hUx m
  have hym := pow_mulVec_eigen hUy m
  rw [← hcoe, hc, Matrix.smul_mulVec, Matrix.one_mulVec] at hxm hym
  have ha : c = α ^ m := by
    have h0 : (c - α ^ m) • x = 0 := by rw [sub_smul, hxm, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hx)
  have hb : c = β ^ m := by
    have h0 : (c - β ^ m) • y = 0 := by rw [sub_smul, hym, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hy)
  rw [← ha, ← hb]

/-- **Clifford gates plus any gate of infinite order modulo phases are universal**: the group
generated by the Clifford group and a unitary `U` none of whose positive powers is a phase is
dense in `U(2^n)`. -/
theorem dense_closure_clifford_sup_zpowers {U : Matrix.unitaryGroup (ι → F2) ℂ}
    (hpow : ∀ m : ℕ, 0 < m → ∀ c : ℂ,
      ((U ^ m : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) ≠ c • 1) :
    Dense ((Clifford ι ⊔ Subgroup.zpowers U : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)) :
      Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
  dense_of_clifford_le_of_pow le_sup_left
    (le_sup_right (a := Clifford ι) (Subgroup.mem_zpowers U)) hpow

/-! ### Maximality of the Clifford group and Theorem 6.9 -/

/-- **Maximality of the Clifford group** among groups that are finite modulo phases
(Nebe–Rains–Sloane): every subgroup `C_n ≤ G ≤ U(2^n)` covered by finitely many phase classes
is contained in `C_n`. -/
def CliffordMaximal (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ), Clifford ι ≤ G →
    FiniteModPhases (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) → G ≤ Clifford ι

/-- **Theorem 6.9 from maximality.** If the Clifford group is maximal among groups that are
finite modulo phases, then every subgroup of `U(2^n)` strictly containing it is dense. -/
theorem dense_of_cliffordMaximal (hmax : CliffordMaximal ι)
    {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)} (hCG : Clifford ι ≤ G)
    (hG : ¬ G ≤ Clifford ι) : Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
  dense_of_clifford_le_of_not_finiteModPhases hCG fun hfin ↦ hG (hmax G hCG hfin)

/-- **Maximality from Theorem 6.9.** If every subgroup of `U(2^n)` strictly containing the
Clifford group is dense, then the Clifford group is maximal among groups that are finite modulo
phases: a dense group that is finite modulo phases would make all of `U(2^n)` finite modulo
phases. -/
theorem cliffordMaximal_of_dense [Nonempty ι]
    (h : ∀ G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ), Clifford ι ≤ G → ¬ G ≤ Clifford ι →
      Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ))) :
    CliffordMaximal ι := by
  intro G hCG hfin
  by_contra hG
  have hcl := hfin.closure
  rw [(h G hCG hG).closure_eq] at hcl
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine not_finiteModPhases_univ (a := (0 : ι → F2)) (b := Pi.single j 1) ?_ hcl
  intro h0
  have := congrFun h0 j
  simp at this

/-- **Theorem 6.9 is equivalent to the maximality of the Clifford group.** On a nonempty
register, every subgroup of `U(2^n)` strictly containing the Clifford group is dense exactly
when the Clifford group is maximal among the groups that are finite modulo phases. -/
theorem theorem69_iff_cliffordMaximal [Nonempty ι] :
    (∀ G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ), Clifford ι ≤ G → ¬ G ≤ Clifford ι →
      Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ))) ↔ CliffordMaximal ι :=
  ⟨cliffordMaximal_of_dense, fun hmax _ hCG hG ↦ dense_of_cliffordMaximal hmax hCG hG⟩

/-- **The Clifford group is maximal among the groups of unitaries that are finite modulo phases**,
on any number of qubits (Nebe, Rains and Sloane, Theorem 6.5). The elements of determinant one of
such a group form a finite group, to which `Clifford.le_of_finite` applies. -/
theorem cliffordMaximal (ι : Type*) [Fintype ι] [DecidableEq ι] : CliffordMaximal ι := by
  rintro G hCG ⟨F, hF⟩ U hU
  let G₀ : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ) :=
    G ⊓ (Matrix.detMonoidHom.comp (Matrix.unitaryGroup (ι → F2) ℂ).subtype).ker
  have hmem : ∀ {W}, W ∈ G₀ ↔ W ∈ G ∧ (W : Matrix (ι → F2) (ι → F2) ℂ).det = 1 := Iff.rfl
  have : Finite G₀ := by
    let R : Matrix.unitaryGroup (ι → F2) ℂ → Finset ℂ := fun h =>
      (Polynomial.nthRoots (Fintype.card (ι → F2))
        (h : Matrix (ι → F2) (ι → F2) ℂ).det⁻¹).toFinset
    refine Set.Finite.of_finite_image (f := Subtype.val) (((F.finite_toSet).biUnion fun h _ =>
      (R h).finite_toSet.image fun c : ℂ => c • (h : Matrix (ι → F2) (ι → F2) ℂ)).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨W, hW, rfl⟩
    obtain ⟨hWG, hdet⟩ := hmem.mp hW
    obtain ⟨h, hhF, c, hc⟩ := hF W hWG
    refine Set.mem_biUnion hhF ⟨c, ?_, hc.symm⟩
    rw [hc, Matrix.det_smul] at hdet
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots Fintype.card_pos]
    exact eq_inv_of_mul_eq_one_left hdet
  -- every element of `G` is a phase times an element of `G₀`
  have hroot : ∀ W ∈ G, ∃ μ : ℂ, ∃ V ∈ G₀, μ ≠ 0 ∧
      (V : Matrix (ι → F2) (ι → F2) ℂ) = μ⁻¹ • (W : Matrix (ι → F2) (ι → F2) ℂ) := by
    intro W hW
    obtain ⟨μ, hμ, hsu⟩ := Matrix.exists_phase_mem_specialUnitaryGroup W
    have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
    obtain ⟨hu, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.1 hsu
    have hph : (⟨μ⁻¹ • 1, Matrix.smul_mem_unitaryGroup (by rw [norm_inv, hμ, inv_one])
        (Matrix.unitaryGroup _ ℂ).one_mem⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈ G :=
      hCG (Universality.phase_mem_clifford rfl)
    refine ⟨μ, ⟨_, hu⟩, hmem.mpr ⟨?_, hdet⟩, hμ0, rfl⟩
    convert G.mul_mem hph hW using 1
    apply Subtype.ext
    rw [Submonoid.coe_mul, Matrix.smul_mul, Matrix.one_mul]
  have hG₀ : G₀ ≤ Clifford ι := by
    refine Clifford.le_of_finite (fun j => ?_) (fun j => ?_)
    · obtain ⟨μ, V, hV, -, h⟩ := hroot _ (hCG (Clifford.hadamard_mem_clifford j))
      exact ⟨μ⁻¹, V, hV, h⟩
    · obtain ⟨μ, V, hV, -, h⟩ := hroot _ (hCG (Clifford.phaseGate_mem_clifford j))
      exact ⟨μ⁻¹, V, hV, h⟩
  obtain ⟨μ, V, hV, hμ0, h⟩ := hroot U hU
  exact Universality.smul_mem_clifford (hG₀ hV) (μ := μ)
    (by rw [h, smul_smul, mul_inv_cancel₀ hμ0, one_smul])

/-- **Gottesman, Theorem 6.9, unitary form.** Every subgroup of `U(2^n)` that contains the
Clifford group and is not contained in it is dense, on any number of qubits. -/
theorem dense_of_clifford_le {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hCG : Clifford ι ≤ G) (hG : ¬ G ≤ Clifford ι) :
    Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
  dense_of_cliffordMaximal (cliffordMaximal ι) hCG hG

/-- **Clifford gates plus any non-Clifford gate are universal**: the subgroup of `U(2^n)` generated
by the Hadamard, phase and `CNOT` gates, the global phases, and one gate `U` outside the Clifford
group is dense in `U(2^n)`. -/
theorem dense_closure_gateSet_insert {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∉ Clifford ι) :
    Dense (Subgroup.closure (Clifford.gateSet ι ∪
        {V | ∃ μ : ℂ, (V : Matrix (ι → F2) (ι → F2) ℂ) = μ • 1} ∪ {U}) :
      Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
  dense_of_clifford_le (Universality.clifford_le_closure_gateSet_union_phases _) fun h =>
    hU (h (Subgroup.subset_closure (Or.inr rfl)))

end UniversalityInfinite
