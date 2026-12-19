/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.UniversalityToffoli
import FTQCLean.FT.UniversalityInfinite
import FTQCSkel.Clifford.DenseQuadratic

/-!
# Diagonal gates on two and three qubits in groups that are finite modulo phases

Two facts on small registers, used for Theorem 6.9 with a diagonal extra gate
(`FTQCSkel.Clifford.DenseDiagonal`).

* In a group of unitaries that is finite modulo phases every element `V` has a power that is a
  phase, so `|tr V|² = ∑ λ_i / λ_j` is a sum of roots of unity, an algebraic integer.
* Two qubits. Let `H ≥ C_2` be finite modulo phases and `diag(d) ∈ H` with edge ratios that are
  fourth roots of unity. Multiplying by phase gates brings `diag(d)` to a phase times
  `W = diag(1, 1, 1, t)` with `t⁴ = 1`, and the trace of `W (H ⊗ H) W (H ⊗ H)` is `(3 + t)² / 4`.
  For `t = ±i` its squared modulus is `25/4`, not an algebraic integer; hence `t = ±1`. (This is
  the statement that the Clifford group and the controlled-phase gate `diag(1, 1, 1, i)`
  generate a group that is infinite modulo phases.)
* Three qubits. Let `H ≥ C_3` be finite modulo phases and `diag(d) ∈ H` satisfy the edge and
  square conditions of a quadratic phase. If the cube condition failed, `diag(d) · CCZ` would be
  a quadratic phase, hence Clifford, so `CCZ ∈ H` and `H` would be dense
  (`UniversalityToffoli.dense_of_clifford_le_of_ccz`), which a group that is finite modulo
  phases is not.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.5, Theorem 6.9, p. 107 (stated without proof; these are steps of the case of a
diagonal extra gate).

## Main statements

* `CliffordDense.isIntegral_trace_mul_star_of_finiteModPhases`: integrality of `|tr V|²`.
* `CliffordDense.sq_eq_of_finiteModPhases_two`: the square condition on two qubits.
* `CliffordDense.prod_eq_of_finiteModPhases_three`: the cube condition on three qubits.
-/

open Matrix ClosedSubgroupTangent UniversalityInfinite

namespace CliffordDense

section Trace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If a power of a unitary matrix is a scalar matrix, the squared modulus of its trace is an
algebraic integer: it is a sum of roots of unity, the ratios of the eigenvalues. -/
theorem isIntegral_trace_mul_star_of_pow_eq_smul {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) {m : ℕ} (hm : 0 < m) {c : ℂ} (h : U ^ m = c • 1) :
    IsIntegral ℤ (U.trace * star U.trace) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simpa [Matrix.trace] using isIntegral_zero
  obtain ⟨i⟩ := id hn
  have hc : c * star c = 1 := by
    have h1 := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff).mp (pow_mem hU m)) i) i
    rw [h, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at h1
    simpa using h1
  have hroot : ∀ μ ∈ U.charpoly.roots, μ ^ m = c := by
    intro μ hμ
    have hsp : μ ∈ spectrum ℂ U :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ)
    have := spectrum.pow_mem_pow U m hsp
    rwa [h, ← Algebra.algebraMap_eq_smul_one, spectrum.scalar_eq] at this
  set s := U.charpoly.roots
  have hsum : s.sum * star s.sum = (s.map fun μ ↦ (s.map fun ν ↦ μ * star ν).sum).sum := by
    rw [← starRingEnd_apply, map_multiset_sum]
    simp_rw [Multiset.sum_map_mul_left, starRingEnd_apply]
    rw [Multiset.sum_map_mul_right, Multiset.map_id']
  rw [Matrix.trace_eq_sum_roots_charpoly, hsum]
  refine (integralClosure ℤ ℂ).multiset_sum_mem fun x hx ↦ ?_
  obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
  refine (integralClosure ℤ ℂ).multiset_sum_mem fun y hy ↦ ?_
  obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hy
  refine IsIntegral.of_pow hm ?_
  rw [mul_pow, ← star_pow, hroot μ hμ, hroot ν hν, hc]
  exact isIntegral_one

/-- In a group of unitaries that is finite modulo phases the squared modulus of the trace of
every element is an algebraic integer. -/
theorem isIntegral_trace_mul_star_of_finiteModPhases {H : Subgroup (Matrix.unitaryGroup n ℂ)}
    (hH : FiniteModPhases (H : Set (Matrix.unitaryGroup n ℂ))) {V : Matrix.unitaryGroup n ℂ}
    (hV : V ∈ H) :
    IsIntegral ℤ ((V : Matrix n n ℂ).trace * star (V : Matrix n n ℂ).trace) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simpa [Matrix.trace] using isIntegral_zero
  obtain ⟨m, hm, c, hc⟩ : ∃ m, 0 < m ∧ ∃ c : ℂ,
      ((V ^ m : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = c • 1 := by
    by_contra hcon
    exact not_finiteModPhases_of_pow (fun k ↦ pow_mem hV k)
      (fun m hm c hc ↦ hcon ⟨m, hm, c, hc⟩) hH
  exact isIntegral_trace_mul_star_of_pow_eq_smul V.property hm
    (by rw [← hc, SubmonoidClass.coe_pow])

/-- The diagonal entries of a unitary diagonal matrix have modulus one. -/
private theorem star_mul_self_of_eq_diagonal {V : Matrix.unitaryGroup n ℂ} {d : n → ℂ}
    (hd : (V : Matrix n n ℂ) = Matrix.diagonal d) (y : n) : star (d y) * d y = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp V.property) y) y
  rwa [hd, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h

/-- A diagonal matrix whose entries have modulus one is unitary. -/
private theorem diagonal_mem_unitaryGroup_of_star_mul_self {f : n → ℂ}
    (hf : ∀ y, star (f y) * f y = 1) : Matrix.diagonal f ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext hf)

/-- If `K x y * K y x = c` for all `x`, `y`, the trace of `diag(g) K diag(g) K` is
`c (∑ x, g x)²`. -/
private theorem trace_diagonal_mul_mul (g : n → ℂ) (K : Matrix n n ℂ) {c : ℂ}
    (hK : ∀ x y, K x y * K y x = c) :
    (Matrix.diagonal g * K * (Matrix.diagonal g * K)).trace = c * (∑ x, g x) ^ 2 := by
  calc (Matrix.diagonal g * K * (Matrix.diagonal g * K)).trace
      = ∑ x, ∑ y, g x * K x y * (g y * K y x) := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]
        simp only [Matrix.diagonal_mul]
    _ = ∑ x, ∑ y, c * (g x * g y) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← hK x y]
        ring
    _ = c * (∑ x, g x) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]

end Trace

section BitStrings

/-- A property of bit strings that holds at one bit string and is preserved by flipping any one
bit holds at every bit string. -/
private theorem forall_of_add_single {κ : Type*} [Finite κ] [DecidableEq κ]
    {P : (κ → F2) → Prop} {y₀ : κ → F2} (h0 : P y₀)
    (hstep : ∀ y j, P y → P (y + Pi.single j 1)) (y : κ → F2) : P y := by
  have key : ∀ z : κ → F2, ∀ y, P y → P (y + z) := by
    intro z
    induction z using Pi.single_induction with
    | zero => simp
    | add f g hf hg => intro y hy; rw [← add_assoc]; exact hg _ (hf _ hy)
    | single i m =>
      rcases F2.eq_zero_or_eq_one m with rfl | rfl
      · simp
      · exact fun y hy ↦ hstep y i hy
  simpa [← add_assoc, F2.vec_add_self] using key (y₀ + y) y₀ h0

/-- An element of `Fin 2` is `0` or `1`. -/
private theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

/-- An element of `Fin 3` is `0`, `1` or `2`. -/
private theorem fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j <;> simp

end BitStrings

section TwoQubits

/-- Flipping one bit exchanges the two sides of the square condition on two qubits. -/
private theorem sq_add_single_iff (g : (Fin 2 → F2) → ℂ) (y : Fin 2 → F2) (j : Fin 2) :
    (g (y + Pi.single j 1) * g (y + Pi.single j 1 + Pi.single 0 1 + Pi.single 1 1)) ^ 2 =
        (g (y + Pi.single j 1 + Pi.single 0 1) * g (y + Pi.single j 1 + Pi.single 1 1)) ^ 2 ↔
      (g y * g (y + Pi.single 0 1 + Pi.single 1 1)) ^ 2 =
        (g (y + Pi.single 0 1) * g (y + Pi.single 1 1)) ^ 2 := by
  rcases fin2_cases j with rfl | rfl <;>
  simp only [add_comm, add_left_comm, F2.vec_add_self, add_zero] <;>
  constructor <;> intro h <;> linear_combination -h

/-- A sum over the four basis states of two qubits. -/
private theorem sum_fin_two (F : (Fin 2 → F2) → ℂ) :
    ∑ y, F y = F 0 + F (Pi.single 0 1) + F (Pi.single 1 1) +
      F (Pi.single 0 1 + Pi.single 1 1) := by
  have hF2 : ∀ G : F2 → ℂ, ∑ a, G a = G 0 + G 1 := fun G ↦ Fin.sum_univ_two G
  have h : ∑ y, F y = F ![0, 0] + F ![0, 1] + F ![1, 0] + F ![1, 1] := by
    rw [← (piFinTwoEquiv fun _ ↦ F2).symm.sum_comp, Fintype.sum_prod_type]
    simp only [hF2, piFinTwoEquiv_symm_apply, add_assoc]
    rfl
  rw [h, show (![0, 0] : Fin 2 → F2) = 0 by decide,
    show (![1, 0] : Fin 2 → F2) = Pi.single 0 1 by decide,
    show (![0, 1] : Fin 2 → F2) = Pi.single 1 1 by decide,
    show (![1, 1] : Fin 2 → F2) = Pi.single 0 1 + Pi.single 1 1 by decide]
  ring

/-- The matrix `K = H ⊗ H` of the Hadamard gates on two qubits satisfies
`K x y * K y x = 1/4`. -/
private theorem hadamard_mul_hadamard_apply_mul (x y : Fin 2 → F2) :
    (Clifford.hadamard 0 * Clifford.hadamard 1 : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) x y *
      (Clifford.hadamard 0 * Clifford.hadamard 1 : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) y x =
        1 / 4 := by
  have hK : (Clifford.hadamard 0 * Clifford.hadamard 1 : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) =
      Matrix.piKron fun _ ↦ Qubit.hadamard := by
    rw [Clifford.hadamard, Clifford.hadamard, Qubit.onSite, Qubit.onSite, Matrix.piKron_mul]
    congr 1
    funext i
    fin_cases i <;> simp
  have hH : ∀ a b : F2, Qubit.hadamard a b * Qubit.hadamard b a = 1 / 2 := by
    intro a b
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    simp only [Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [mul_mul_mul_comm, h2, mul_comm b.val, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, mul_one]
  rw [hK, Matrix.piKron_apply, Matrix.piKron_apply, ← Finset.prod_mul_distrib, Fin.prod_univ_two,
    hH, hH]
  norm_num

/-- The number `25/4` is not an algebraic integer. -/
private theorem not_isIntegral_twentyFive_div_four : ¬ IsIntegral ℤ ((25 / 4 : ℂ)) := by
  intro h
  have h1 : IsIntegral ℤ ((1 / 2 : ℂ) ^ 2) := by
    have := h.sub (isIntegral_algebraMap (R := ℤ) (x := (6 : ℤ)))
    convert this using 1
    norm_num
  exact Universality.not_isIntegral_half (IsIntegral.of_pow two_pos h1)

/-- **Two qubits.** In a group that contains the two-qubit Clifford group and is finite modulo
phases, a diagonal element whose edge ratios are fourth roots of unity satisfies the square
condition of a quadratic phase. -/
theorem sq_eq_of_finiteModPhases_two {H : Subgroup (Matrix.unitaryGroup (Fin 2 → F2) ℂ)}
    (hCH : Clifford (Fin 2) ≤ H)
    (hH : FiniteModPhases (H : Set (Matrix.unitaryGroup (Fin 2 → F2) ℂ)))
    {V : Matrix.unitaryGroup (Fin 2 → F2) ℂ} (hV : V ∈ H) {d : (Fin 2 → F2) → ℂ}
    (hd : (V : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) = Matrix.diagonal d)
    (h1 : ∀ x j, d (x + Pi.single j 1) ^ 4 = d x ^ 4) (x : Fin 2 → F2) :
    (d x * d (x + Pi.single 0 1 + Pi.single 1 1)) ^ 2 =
      (d (x + Pi.single 0 1) * d (x + Pi.single 1 1)) ^ 2 := by
  refine forall_of_add_single (P := fun y ↦ (d y * d (y + Pi.single 0 1 + Pi.single 1 1)) ^ 2 =
      (d (y + Pi.single 0 1) * d (y + Pi.single 1 1)) ^ 2) (y₀ := 0) ?_
    (fun y j h ↦ (sq_add_single_iff d y j).mpr h) x
  simp only [zero_add]
  have hn := star_mul_self_of_eq_diagonal hd
  have hne : ∀ y, d y ≠ 0 := fun y h0 ↦ by simpa [h0] using hn y
  have hb4 : d (Pi.single 0 1) ^ 4 = d 0 ^ 4 := by simpa using h1 0 0
  have hc4 : d (Pi.single 1 1) ^ 4 = d 0 ^ 4 := by simpa using h1 0 1
  have he4 : d (Pi.single 0 1 + Pi.single 1 1) ^ 4 = d (Pi.single 0 1) ^ 4 := h1 _ 1
  set a := d 0 with ha
  set b := d (Pi.single 0 1) with hb
  set c := d (Pi.single 1 1) with hc
  set e := d (Pi.single 0 1 + Pi.single 1 1) with he
  have ha0 : a ≠ 0 := hne 0
  have hb0 : b ≠ 0 := hne _
  have hc0 : c ≠ 0 := hne _
  -- The ratio `t` around the square is a fourth root of unity; suppose `t² = -1`.
  set t := a * e / (b * c) with ht
  have ht4 : t ^ 4 = 1 := by
    rw [ht, div_pow, mul_pow, mul_pow, he4, hb4, hc4]
    field_simp
  suffices h : t ^ 2 = 1 by
    rwa [ht, div_pow, div_eq_one_iff_eq (pow_ne_zero _ (mul_ne_zero hb0 hc0))] at h
  by_contra ht2
  have ht2' : t ^ 2 = Complex.I ^ 2 := by
    have h0 : (t ^ 2 - 1) * (t ^ 2 + 1) = 0 := by linear_combination ht4
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (sub_eq_zero.mp h) ht2
    · rw [Complex.I_sq]; linear_combination h
  have htI : t = Complex.I ∨ t = -Complex.I := sq_eq_sq_iff_eq_or_eq_neg.mp ht2'
  -- The diagonal Clifford unitary `D` that makes the entries at `0`, `e₀`, `e₁` equal.
  have hna : star a * a = 1 := hn 0
  have hr0 : star (a / b) * (a / b) = 1 := by
    rw [star_div₀, div_mul_div_comm, hna, hn, div_one]
  have hr1 : star (a / c) * (a / c) = 1 := by
    rw [star_div₀, div_mul_div_comm, hna, hn, div_one]
  have hr04 : (a / b) ^ 4 = 1 := by rw [div_pow, hb4, div_self (pow_ne_zero _ ha0)]
  have hr14 : (a / c) ^ 4 = 1 := by rw [div_pow, hc4, div_self (pow_ne_zero _ ha0)]
  set f : (Fin 2 → F2) → ℂ := fun y ↦ (a / b) ^ (y 0).val * (a / c) ^ (y 1).val with hf
  have hfu : ∀ y, star (f y) * f y = 1 := by
    intro y
    simp only [hf, star_mul', star_pow]
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, hr0, hr1, one_pow, one_pow, mul_one]
  have hf4 : ∀ y, f y ^ 4 = 1 := by
    intro y
    simp only [hf]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 4, mul_comm _ 4, pow_mul, pow_mul, hr04, hr14,
      one_pow, one_pow, mul_one]
  have hDq : IsQuadraticPhase f := by
    refine ⟨fun y j ↦ by rw [hf4, hf4], fun y j k hjk ↦ ?_, fun y j k l hjk hjl hkl ↦ ?_⟩
    · rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases k with rfl | rfl <;>
        simp only [ne_eq, not_true_eq_false] at hjk <;>
        simp [hf] <;> ring
    · exfalso
      rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases k with rfl | rfl <;>
        rcases fin2_cases l with rfl | rfl <;> simp_all
  let D : Matrix.unitaryGroup (Fin 2 → F2) ℂ :=
    ⟨Matrix.diagonal f, diagonal_mem_unitaryGroup_of_star_mul_self hfu⟩
  have hDC : D ∈ Clifford (Fin 2) := mem_clifford_of_isQuadraticPhase rfl hDq
  -- The element `(V D K)²` of `H`, with `K = H ⊗ H`.
  let K : Matrix.unitaryGroup (Fin 2 → F2) ℂ :=
    ⟨Clifford.hadamard 0, Clifford.hadamard_mem_unitaryGroup 0⟩ *
      ⟨Clifford.hadamard 1, Clifford.hadamard_mem_unitaryGroup 1⟩
  have hKC : K ∈ Clifford (Fin 2) :=
    mul_mem (Clifford.hadamard_mem_clifford 0) (Clifford.hadamard_mem_clifford 1)
  have hVDK : V * D * K ∈ H := mul_mem (mul_mem hV (hCH hDC)) (hCH hKC)
  have hint := isIntegral_trace_mul_star_of_finiteModPhases hH (mul_mem hVDK hVDK)
  have hmat : ((V * D * K * (V * D * K) : Matrix.unitaryGroup (Fin 2 → F2) ℂ) :
      Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) =
      Matrix.diagonal (fun y ↦ d y * f y) * (Clifford.hadamard 0 * Clifford.hadamard 1) *
        (Matrix.diagonal (fun y ↦ d y * f y) * (Clifford.hadamard 0 * Clifford.hadamard 1)) := by
    change (V : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) * Matrix.diagonal f *
        (Clifford.hadamard 0 * Clifford.hadamard 1) *
      ((V : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) * Matrix.diagonal f *
        (Clifford.hadamard 0 * Clifford.hadamard 1)) = _
    rw [hd, Matrix.diagonal_mul_diagonal]
  have htr : ((V * D * K * (V * D * K) : Matrix.unitaryGroup (Fin 2 → F2) ℂ) :
      Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ).trace = a ^ 2 * (3 + t) ^ 2 / 4 := by
    rw [hmat, trace_diagonal_mul_mul _ _ hadamard_mul_hadamard_apply_mul, sum_fin_two]
    have hv1 : (1 : F2).val = 1 := rfl
    have h01 : (Pi.single 0 1 : Fin 2 → F2) 1 = 0 := by decide
    have h10 : (Pi.single 1 1 : Fin 2 → F2) 0 = 0 := by decide
    simp only [hf, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, h01, h10, add_zero, zero_add,
      ZMod.val_zero, hv1, pow_zero, pow_one, mul_one]
    rw [← ha, ← hb, ← hc, ← he, ht]
    field_simp
    ring
  -- For `t = ±i` the squared modulus of the trace is `25/4`.
  have key : (3 + t) * (3 + star t) = 10 := by
    rcases htI with h | h <;> rw [h] <;> simp [Complex.ext_iff] <;> norm_num
  have hval : a ^ 2 * (3 + t) ^ 2 / 4 * star (a ^ 2 * (3 + t) ^ 2 / 4) = 25 / 4 := by
    have h16 : a ^ 2 * (3 + t) ^ 2 / 4 * star (a ^ 2 * (3 + t) ^ 2 / 4) =
        (star a * a) ^ 2 * ((3 + t) * (3 + star t)) ^ 2 / 16 := by
      simp only [star_div₀, star_mul', star_pow, star_add, star_ofNat]
      ring
    rw [h16, hna, key]
    norm_num
  rw [htr, hval] at hint
  exact not_isIntegral_twentyFive_div_four hint

end TwoQubits

section ThreeQubits

/-- The product of the entries of `g` at the four points of even weight of the cube of basis
states of three qubits translated by `y`. -/
private def cubeL (g : (Fin 3 → F2) → ℂ) (y : Fin 3 → F2) : ℂ :=
  g y * g (y + Pi.single 0 1 + Pi.single 1 1) * g (y + Pi.single 0 1 + Pi.single 2 1) *
    g (y + Pi.single 1 1 + Pi.single 2 1)

/-- The product of the entries of `g` at the four points of odd weight of the cube of basis
states of three qubits translated by `y`. -/
private def cubeR (g : (Fin 3 → F2) → ℂ) (y : Fin 3 → F2) : ℂ :=
  g (y + Pi.single 0 1) * g (y + Pi.single 1 1) * g (y + Pi.single 2 1) *
    g (y + Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1)

/-- Flipping one bit turns the even points of the cube into the odd points. -/
private theorem cubeL_add_single (g : (Fin 3 → F2) → ℂ) (y : Fin 3 → F2) (j : Fin 3) :
    cubeL g (y + Pi.single j 1) = cubeR g y := by
  unfold cubeL cubeR
  rcases fin3_cases j with rfl | rfl | rfl <;>
  simp only [add_comm, add_left_comm, F2.vec_add_self, add_zero] <;> ring

/-- Flipping one bit turns the odd points of the cube into the even points. -/
private theorem cubeR_add_single (g : (Fin 3 → F2) → ℂ) (y : Fin 3 → F2) (j : Fin 3) :
    cubeR g (y + Pi.single j 1) = cubeL g y := by
  unfold cubeL cubeR
  rcases fin3_cases j with rfl | rfl | rfl <;>
  simp only [add_comm, add_left_comm, F2.vec_add_self, add_zero] <;> ring

/-- On three qubits the cube condition for distinct qubits `j`, `k`, `l` is the cube condition
for the qubits `0`, `1`, `2`. -/
private theorem cube_iff (g : (Fin 3 → F2) → ℂ) (x : Fin 3 → F2) {j k l : Fin 3} (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) :
    g x * g (x + Pi.single j 1 + Pi.single k 1) * g (x + Pi.single j 1 + Pi.single l 1) *
        g (x + Pi.single k 1 + Pi.single l 1) =
      g (x + Pi.single j 1) * g (x + Pi.single k 1) * g (x + Pi.single l 1) *
        g (x + Pi.single j 1 + Pi.single k 1 + Pi.single l 1) ↔ cubeL g x = cubeR g x := by
  unfold cubeL cubeR
  rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    rcases fin3_cases l with rfl | rfl | rfl <;>
    simp only [ne_eq, not_true_eq_false] at hjk hjl hkl <;>
    simp only [add_comm, add_left_comm] <;>
    constructor <;> intro h <;> linear_combination h

/-- The even product of a pointwise product is the product of the even products. -/
private theorem cubeL_mul (g h : (Fin 3 → F2) → ℂ) (y : Fin 3 → F2) :
    cubeL (fun z ↦ g z * h z) y = cubeL g y * cubeL h y := by
  unfold cubeL
  ring

/-- The odd product of a pointwise product is the product of the odd products. -/
private theorem cubeR_mul (g h : (Fin 3 → F2) → ℂ) (y : Fin 3 → F2) :
    cubeR (fun z ↦ g z * h z) y = cubeR g y * cubeR h y := by
  unfold cubeR
  ring

/-- If the even product is the negative of the odd product at one point, it is so at every
point. -/
private theorem forall_cubeL_eq_neg {g : (Fin 3 → F2) → ℂ} {x : Fin 3 → F2}
    (hx : cubeL g x = -cubeR g x) (y : Fin 3 → F2) : cubeL g y = -cubeR g y :=
  forall_of_add_single (P := fun y ↦ cubeL g y = -cubeR g y) hx
    (fun y j h ↦ by rw [cubeL_add_single, cubeR_add_single, h, neg_neg]) y

/-- **Three qubits.** In a group that contains the three-qubit Clifford group and is finite
modulo phases, a diagonal element that satisfies the edge and square conditions of a quadratic
phase satisfies the cube condition. -/
theorem prod_eq_of_finiteModPhases_three {H : Subgroup (Matrix.unitaryGroup (Fin 3 → F2) ℂ)}
    (hCH : Clifford (Fin 3) ≤ H)
    (hH : FiniteModPhases (H : Set (Matrix.unitaryGroup (Fin 3 → F2) ℂ)))
    {V : Matrix.unitaryGroup (Fin 3 → F2) ℂ} (hV : V ∈ H) {d : (Fin 3 → F2) → ℂ}
    (hd : (V : Matrix (Fin 3 → F2) (Fin 3 → F2) ℂ) = Matrix.diagonal d)
    (h1 : ∀ x j, d (x + Pi.single j 1) ^ 4 = d x ^ 4)
    (h2 : ∀ x j k, j ≠ k → (d x * d (x + Pi.single j 1 + Pi.single k 1)) ^ 2 =
      (d (x + Pi.single j 1) * d (x + Pi.single k 1)) ^ 2) (x : Fin 3 → F2) :
    d x * d (x + Pi.single 0 1 + Pi.single 1 1) * d (x + Pi.single 0 1 + Pi.single 2 1) *
        d (x + Pi.single 1 1 + Pi.single 2 1) =
      d (x + Pi.single 0 1) * d (x + Pi.single 1 1) * d (x + Pi.single 2 1) *
        d (x + Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1) := by
  change cubeL d x = cubeR d x
  by_contra hne
  -- The square condition gives `L² = R²` for the even and odd products, so `L = -R`.
  have hsq : cubeL d x ^ 2 = cubeR d x ^ 2 := by
    have ha := h2 x 0 1 (by decide)
    have hb : (d (x + Pi.single 2 1) *
          d (x + Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1)) ^ 2 =
        (d (x + Pi.single 0 1 + Pi.single 2 1) * d (x + Pi.single 1 1 + Pi.single 2 1)) ^ 2 := by
      have h := h2 (x + Pi.single 2 1) 0 1 (by decide)
      simp only [add_comm, add_left_comm] at h ⊢
      exact h
    unfold cubeL cubeR
    linear_combination
      (d (x + Pi.single 0 1 + Pi.single 2 1) * d (x + Pi.single 1 1 + Pi.single 2 1)) ^ 2 * ha -
        (d (x + Pi.single 0 1) * d (x + Pi.single 1 1)) ^ 2 * hb
  have hdall := forall_cubeL_eq_neg ((sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left hne)
  -- The signs `s` of `CCZ` have `L = -R` as well, so `d s` is a quadratic phase.
  set s : (Fin 3 → F2) → ℂ := fun y ↦ (-1) ^ ((y 0).val * (y 1).val * (y 2).val) with hs
  have hs0 : cubeL s 0 = -cubeR s 0 := by
    have hv1 : (1 : F2).val = 1 := rfl
    simp [cubeL, cubeR, hs, hv1]
  have hsall := forall_cubeL_eq_neg hs0
  have hs2 : ∀ y, s y ^ 2 = 1 := fun y ↦ by
    rw [hs, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hs4 : ∀ y, s y ^ 4 = 1 := fun y ↦ by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hs2, one_pow]
  have hq : IsQuadraticPhase fun y ↦ d y * s y := by
    refine ⟨fun y j ↦ ?_, fun y j k hjk ↦ ?_, fun y j k l hjk hjl hkl ↦ ?_⟩
    · rw [mul_pow, mul_pow, h1, hs4, hs4]
    · have h := h2 y j k hjk
      simp only [mul_pow] at h
      simp only [mul_pow, hs2, mul_one]
      exact h
    · refine (cube_iff (fun z ↦ d z * s z) y hjk hjl hkl).mpr ?_
      rw [cubeL_mul, cubeR_mul]
      linear_combination cubeL s y * hdall y - cubeR d y * hsall y
  -- Hence `V · CCZ` is Clifford, `CCZ ∈ H`, and `H` is dense.
  let C : Matrix.unitaryGroup (Fin 3 → F2) ℂ :=
    ⟨Clifford.ccz 0 1 2, Clifford.ccz_mem_unitaryGroup 0 1 2⟩
  have hVC : V * C ∈ Clifford (Fin 3) := by
    refine mem_clifford_of_isQuadraticPhase ?_ hq
    change (V : Matrix (Fin 3 → F2) (Fin 3 → F2) ℂ) * Clifford.ccz 0 1 2 = _
    rw [hd, Clifford.ccz, Matrix.diagonal_mul_diagonal]
  have hC : C ∈ H := by
    have h := mul_mem (inv_mem hV) (hCH hVC)
    rwa [inv_mul_cancel_left] at h
  have hdense := UniversalityToffoli.dense_of_clifford_le_of_ccz hCH (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide) hC
  have hcl := hH.closure
  rw [hdense.closure_eq] at hcl
  refine not_finiteModPhases_univ (a := (0 : Fin 3 → F2)) (b := Pi.single 0 1) ?_ hcl
  intro h
  simpa using congrFun h 0

end ThreeQubits

end CliffordDense
