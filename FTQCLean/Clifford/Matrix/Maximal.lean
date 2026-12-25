/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.HierarchyLevels
import FTQCLean.Clifford.Matrix.Quotient
import FTQCLean.ForMathlib.LinearAlgebra.MatrixValuation
import FTQCLean.Quantum.Register.Support
import Mathlib.GroupTheory.Nilpotent

/-!
# The Clifford group is a maximal finite group modulo phases

A finite group `G` of unitaries on `n` qubits that contains the Hadamard and phase gates of every
qubit, up to phases, consists of Clifford unitaries (`Clifford.le_of_finite`). This contains the
theorem of Nebe, Rains and Sloane that no larger finite group contains the Clifford group. It is
stronger, since the two-qubit gates are not assumed, and it holds for every `n` with one proof.

The proof does not follow the source, which descends through the subfields of a cyclotomic field
and uses P. Hall's classification of the `2`-groups without noncyclic abelian characteristic
subgroups. Let `v` be a valuation of `ℂ` with `v 2 < 1`. All congruences refer to `v` and to the
tensor power of the basis `|0⟩`, `(|0⟩ + |1⟩)/√2` of one qubit, a basis of the Barnes–Wall lattice.

1. **Integrality** (`val_bw_le_one`). Linear combinations of products of Hadamard and phase gates
   with integral coefficients give every matrix unit (`single_mem`). Let `μ` be the largest value
   of an entry `U_ij` of an element of `G`. The matrix `U |j⟩⟨i| U` is an integral combination of
   elements of `G` and has the entry `U_ij ^ 2`, so `μ ^ 2 ≤ μ` and `μ ≤ 1`.
2. **The congruence subgroup.** The elements of `G` that are congruent to the identity form a
   normal subgroup `N`, which is a `2`-group (`Valuation.matrix_eq_one_of_pow_eq_one`). Every
   Pauli matrix is congruent to the identity modulo `√2` (`val_bw_toMatrix_sub_one_le`), so `N`
   contains the Pauli matrices up to phases.
3. **The Pauli matrices are self-normalizing in `N`.** Let `U` in `N` be a Clifford unitary. The
   commutator of `U` with a Pauli matrix is a Pauli matrix congruent to the identity to a higher
   order than `√2`, hence a phase (`toSymp_eq_zero_of_val_lt`). So `U` is a Pauli matrix up to a
   phase (Gottesman, Proposition 6.2).
4. **Conclusion.** In a nilpotent group a proper subgroup is not self-normalizing. So `N` consists
   of Pauli matrices up to phases, and `G`, which normalizes `N`, consists of Clifford unitaries.

Source: G. Nebe, E. M. Rains, N. J. A. Sloane, *The invariants of the Clifford groups*,
arXiv:math/0001038, Theorem 6.5 (Theorem 5.6 is the analogue for the real Clifford group);
D. Gottesman, 2026 draft, Section 6.5.

## Main definitions

* `BarnesWall.bw`: the matrix of an operator in the Barnes–Wall basis.
* `BarnesWall.phasePauli`: the group of the Pauli matrices times phases.

## Main statements

* `BarnesWall.val_bw_le_one`: integrality in the Barnes–Wall basis.
* `Clifford.le_of_finite`: a finite group that contains the one-qubit Clifford gates of every
  qubit, up to phases, lies in the Clifford group.
-/

open Matrix Pauli

namespace BarnesWall

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The Barnes–Wall basis -/

/-- The basis `|0⟩`, `(|0⟩ + |1⟩)/√2` of one qubit, as the columns of a matrix. -/
noncomputable def bwCol : Matrix F2 F2 ℂ :=
  Matrix.of fun a b => if b = 0 then (if a = 0 then 1 else 0) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- The inverse of `bwCol`. -/
noncomputable def bwInv : Matrix F2 F2 ℂ :=
  Matrix.of fun a b => if a = 0 then (if b = 0 then 1 else -1)
    else (if b = 0 then 0 else ((Real.sqrt 2 : ℝ) : ℂ))

theorem sqrt_two_mul_self : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem sqrt_two_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have := sqrt_two_mul_self
  rw [h] at this
  norm_num at this

theorem forall_F2 {p : F2 → Prop} (h0 : p 0) (h1 : p 1) (a : F2) : p a := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> assumption

theorem ext_F2 {A B : Matrix F2 F2 ℂ} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B :=
  Matrix.ext fun a => forall_F2 (p := fun a => ∀ b, A a b = B a b) (forall_F2 h00 h01)
    (forall_F2 h10 h11) a

theorem mul_apply_F2 (A B : Matrix F2 F2 ℂ) (a b : F2) :
    (A * B) a b = A a 0 * B 0 b + A a 1 * B 1 b := by
  rw [Matrix.mul_apply]
  exact Fin.sum_univ_two _

theorem bwInv_mul_bwCol : bwInv * bwCol = 1 := by
  have h := sqrt_two_ne_zero
  apply ext_F2 <;> simp [mul_apply_F2, bwInv, bwCol, h]

theorem bwCol_mul_bwInv : bwCol * bwInv = 1 := mul_eq_one_comm.mp bwInv_mul_bwCol

/-- A one-qubit matrix in the Barnes–Wall basis. -/
noncomputable def bw₁ (K : Matrix F2 F2 ℂ) : Matrix F2 F2 ℂ := bwInv * K * bwCol

theorem bw₁_apply (K : Matrix F2 F2 ℂ) (a b : F2) : bw₁ K a b =
    (bwInv a 0 * K 0 0 + bwInv a 1 * K 1 0) * bwCol 0 b +
      (bwInv a 0 * K 0 1 + bwInv a 1 * K 1 1) * bwCol 1 b := by
  rw [bw₁, mul_apply_F2, mul_apply_F2, mul_apply_F2]

/-- The matrix of an operator on the register in the tensor power of the Barnes–Wall basis. -/
noncomputable def bw : Matrix (ι → F2) (ι → F2) ℂ →ₐ[ℂ] Matrix (ι → F2) (ι → F2) ℂ :=
  AlgHom.ofLinearMap
    ((LinearMap.mulLeft ℂ (piKronecker fun _ => bwInv)) ∘ₗ LinearMap.mulRight ℂ (piKronecker
        fun _ => bwCol))
    (by
      change piKronecker (fun _ => bwInv) * (1 * piKronecker fun _ => bwCol) =
        (1 : Matrix (ι → F2) (ι → F2) ℂ)
      rw [one_mul, piKronecker_mul, bwInv_mul_bwCol]
      exact piKronecker_one)
    (fun A B => by
      change piKronecker (fun _ => bwInv) * (A * B * piKronecker fun _ => bwCol) =
        piKronecker (fun _ => bwInv) * (A * piKronecker fun _ => bwCol) *
          (piKronecker (fun _ => bwInv) * (B * piKronecker fun _ => bwCol))
      have h : (piKronecker fun _ : ι => bwCol) * (piKronecker fun _ : ι => bwInv) = 1 := by
        rw [piKronecker_mul, bwCol_mul_bwInv]
        exact piKronecker_one
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (piKronecker fun _ : ι => bwCol) (piKronecker fun _ : ι => bwInv), h,
          one_mul])

theorem bw_apply (A : Matrix (ι → F2) (ι → F2) ℂ) :
    bw A = piKronecker (fun _ => bwInv) * A * piKronecker fun _ => bwCol :=
  (Matrix.mul_assoc _ _ _).symm

theorem bw_injective : Function.Injective (bw (ι := ι)) := by
  have h : (piKronecker fun _ : ι => bwCol) * (piKronecker fun _ : ι => bwInv) = 1 := by
    rw [piKronecker_mul, bwCol_mul_bwInv]
    exact piKronecker_one
  refine Function.LeftInverse.injective (g := fun B => piKronecker (fun _ => bwCol) * B *
    piKronecker fun _ => bwInv) fun A => ?_
  rw [bw_apply]
  calc _ = (piKronecker (fun _ : ι => bwCol) * piKronecker fun _ : ι => bwInv) * A *
        (piKronecker (fun _ : ι => bwCol) * piKronecker fun _ : ι => bwInv) := by
        simp only [Matrix.mul_assoc]
    _ = A := by rw [h, one_mul, mul_one]

theorem bw_piKron (K : ι → Matrix F2 F2 ℂ) : bw (piKronecker K) = piKronecker fun j => bw₁ (K j) :=
    by
  rw [bw_apply, piKronecker_mul, piKronecker_mul]
  rfl

theorem bw_onSite (j : ι) (K : Matrix F2 F2 ℂ) :
    bw (Qubit.onSite j K) = Qubit.onSite j (bw₁ K) := by
  rw [Qubit.onSite_eq_piKronecker, bw_piKron, Qubit.onSite_eq_piKronecker]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h, bw₁, bwInv_mul_bwCol]

theorem exp_sub_exp_neg : Complex.exp (Real.pi / 4 * Complex.I) -
    Complex.exp (-(Real.pi / 4 * Complex.I)) = ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
  have hsin : Complex.sin (Real.pi / 4) = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) Real.sin_pi_div_four
    push_cast at this
    simpa using this
  rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, hsin]
  ring

/-- The Hadamard gate exchanges the two vectors of the Barnes–Wall basis. -/
theorem bw₁_hadamard : bw₁ Qubit.hadamard = Matrix.of fun a b => if a = b then 0 else 1 := by
  have h := sqrt_two_ne_zero
  have hr : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
      1 := by
    rw [← two_mul, mul_assoc, ← mul_inv, sqrt_two_mul_self, mul_inv_cancel₀ two_ne_zero]
  apply ext_F2 <;> simp [bw₁_apply, bwInv, bwCol, Qubit.hadamard, ZMod.val_one, h, hr]

/-- The phase gate in the Barnes–Wall basis is upper triangular, with a unit off the diagonal. -/
theorem bw₁_phase : bw₁ (Qubit.rot (Real.pi / 4)) = Matrix.of fun a b =>
    if a = 0 then (if b = 0 then Complex.exp (-(Real.pi / 4 * Complex.I)) else -Complex.I)
      else (if b = 0 then 0 else Complex.exp (Real.pi / 4 * Complex.I)) := by
  have h := sqrt_two_ne_zero
  have h1 := exp_sub_exp_neg
  apply ext_F2 <;> simp [bw₁_apply, bwInv, bwCol, Qubit.rot, ZMod.val_one]
  · linear_combination (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * h1 - Complex.I * inv_mul_cancel₀ h
  · field_simp

/-! ### Pauli matrices in the Barnes–Wall basis -/

/-- The one-qubit matrix `X^a Z^b`. -/
def site (a b : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun t s => if t = s + a then (-1) ^ (b * s).val else 0

theorem toMatrix_eq_smul_piKron (P : Pauli ι) :
    toMatrix P = Complex.I ^ P.phase.val • piKronecker fun j => site (P.x j) (P.z j) := by
  ext t s
  have hdot : ((-1 : ℂ)) ^ (P.z ⬝ᵥ s).val = ∏ j, (-1 : ℂ) ^ (P.z j * s j).val := by
    simp only [← phaseChar_toPhase]
    exact map_prod (phaseChar.compAddMonoidHom F2.toPhase).toMonoidHom
      (fun j => Multiplicative.ofAdd (P.z j * s j)) Finset.univ
  rw [toMatrix_apply, Matrix.smul_apply, piKronecker_apply, hdot]
  simp only [site, Matrix.of_apply, Finset.prod_ite_zero, funext_iff, Pi.add_apply, smul_eq_mul,
    mul_ite, mul_zero, Finset.mem_univ, true_implies]

theorem bw₁_site (a b : F2) : bw₁ (site a b) = Matrix.of fun t s =>
    if t = s then (-1) ^ (a * (t + 1) + b * (a + 1) * t).val
    else if t = 1 then (if a = 1 then ((Real.sqrt 2 : ℝ) : ℂ) else 0)
    else (if b = 1 then (-1) ^ a.val * ((Real.sqrt 2 : ℝ) : ℂ) else 0) := by
  have h := sqrt_two_ne_zero
  have h2 := sqrt_two_mul_self
  have h11 : (1 + 1 : F2) = 0 := by decide
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> apply ext_F2 <;>
    simp [bw₁_apply, bwInv, bwCol, site, ZMod.val_one, h11, h]
  all_goals
    field_simp
    first | linear_combination -h2 | linear_combination h2

/-! ### Congruences of Pauli matrices -/

section Valuation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation ℂ Γ₀}

/-- The value of `√2`, the level of the congruences below. -/
local notation "ϖ" => v ((Real.sqrt 2 : ℝ) : ℂ)

theorem val_two : v 2 = ϖ * ϖ := by rw [← v.map_mul, sqrt_two_mul_self]

theorem val_sqrt_two_ne_zero : ϖ ≠ 0 := v.ne_zero_iff.mpr sqrt_two_ne_zero

theorem val_sqrt_two_lt_one (h2 : v 2 < 1) : ϖ < 1 := by
  by_contra h
  rw [not_lt] at h
  exact absurd h2 (not_lt.mpr (val_two (v := v) ▸ one_le_mul h h))

theorem val_two_le (h2 : v 2 < 1) : v 2 ≤ ϖ := by
  rw [val_two]
  exact mul_le_of_le_one_right' (val_sqrt_two_lt_one h2).le

theorem val_I : v Complex.I = 1 := v.map_eq_one_of_pow_eq_one four_ne_zero Complex.I_pow_four

theorem val_I_pow_sub_one_le (h2 : v 2 < 1) (k : ZMod 4) :
    v (Complex.I ^ k.val - 1) ≤ ϖ := by
  have h1 : v (Complex.I - 1) = ϖ := by
    have h : v (Complex.I - 1) ^ 2 = ϖ ^ 2 := by
      rw [← map_pow, show (Complex.I - 1) ^ 2 = -(2 * Complex.I) by
        linear_combination Complex.I_sq, v.map_neg, v.map_mul, val_I, mul_one, val_two, sq]
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp h
  fin_cases k
  · simp [ZMod.val]
  · simpa [ZMod.val] using h1.le
  · change v (Complex.I ^ 2 - 1) ≤ _
    rw [show Complex.I ^ 2 - 1 = -2 by linear_combination Complex.I_sq, v.map_neg]
    exact val_two_le h2
  · change v (Complex.I ^ 3 - 1) ≤ _
    rw [show Complex.I ^ 3 - 1 = Complex.I * (Complex.I - 1) by
      linear_combination (Complex.I - 1) * Complex.I_sq, v.map_mul, val_I, one_mul]
    exact h1.le

theorem val_prod_sub_prod_le {α : Type*} (s : Finset α) {a b : α → ℂ} {c : Γ₀} (hc : c ≤ 1)
    (hb : ∀ i, v (b i) ≤ 1) (hab : ∀ i, v (a i - b i) ≤ c) :
    v (∏ i ∈ s, a i - ∏ i ∈ s, b i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      show a i * ∏ i ∈ s, a i - b i * ∏ i ∈ s, b i =
        a i * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a i - b i) * ∏ i ∈ s, b i by ring]
    have ha : v (a i) ≤ 1 := by
      have h := v.map_add_le ((hab i).trans hc) (hb i)
      rwa [sub_add_cancel] at h
    refine v.map_add_le ?_ ?_
    · rw [v.map_mul]
      exact (mul_le_mul' ha ih).trans_eq (one_mul _)
    · rw [v.map_mul, map_prod]
      exact (mul_le_mul' (hab i) (Finset.prod_le_one fun j _ => hb j)).trans_eq (mul_one _)

theorem val_one_apply_le {n : Type*} [DecidableEq n] (i j : n) :
    v ((1 : Matrix n n ℂ) i j) ≤ 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

/-- Every Pauli matrix is congruent to the identity modulo `√2` in the Barnes–Wall basis. -/
theorem val_bw_toMatrix_sub_one_le (h2 : v 2 < 1) (P : Pauli ι) (x y : ι → F2) :
    v ((bw (toMatrix P) - 1) x y) ≤ ϖ := by
  have hsite : ∀ a b t s : F2, v ((bw₁ (site a b) - 1) t s) ≤ ϖ := by
    intro a b t s
    have h2' := val_two_le h2
    have h11 : (1 + 1 : F2) = 0 := by decide
    have h3 : v (-1 - 1) ≤ ϖ := by
      rw [show (-1 - 1 : ℂ) = -2 by norm_num, v.map_neg]
      exact h2'
    rw [bw₁_site]
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one t with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one s with rfl | rfl <;>
      simp [ZMod.val_one, h11, h3]
  have hker : v ((piKronecker (fun j => bw₁ (site (P.x j) (P.z j))) - 1) x y) ≤ ϖ := by
    rw [← piKronecker_one, Matrix.sub_apply, piKronecker_apply, piKronecker_apply]
    exact val_prod_sub_prod_le _ (val_sqrt_two_lt_one h2).le
      (fun j => val_one_apply_le _ _) (fun j => hsite _ _ _ _)
  rw [toMatrix_eq_smul_piKron, map_smul, bw_piKron,
    show ∀ (c : ℂ) (M : Matrix (ι → F2) (ι → F2) ℂ), c • M - 1 = c • (M - 1) + (c - 1) • 1 by
      intro c M; rw [smul_sub, sub_smul, one_smul]; abel]
  refine v.map_add_le ?_ ?_
  · rw [Matrix.smul_apply, smul_eq_mul, v.map_mul, map_pow, val_I, one_pow, one_mul]
    exact hker
  · rw [Matrix.smul_apply, smul_eq_mul, v.map_mul]
    exact (mul_le_mul' (val_I_pow_sub_one_le h2 _) (val_one_apply_le _ _)).trans_eq (mul_one _)

/-- A Pauli matrix that is congruent to the identity to a higher order than `√2` is a phase. -/
theorem toSymp_eq_zero_of_val_lt {Q : Pauli ι}
    (h : ∀ x y, v ((bw (toMatrix Q) - 1) x y) < ϖ) : Q.x = 0 ∧ Q.z = 0 := by
  have hentry : ∀ x y : ι → F2, x ≠ y →
      v ((bw (toMatrix Q) - 1) x y) = ∏ j, v (bw₁ (site (Q.x j) (Q.z j)) (x j) (y j)) := by
    intro x y hxy
    rw [Matrix.sub_apply, Matrix.one_apply_ne hxy, sub_zero, toMatrix_eq_smul_piKron, map_smul,
      bw_piKron, Matrix.smul_apply, piKronecker_apply, smul_eq_mul, v.map_mul, map_pow, val_I,
          one_pow,
      one_mul, map_prod]
  have h00 : ∀ a b : F2, v (bw₁ (site a b) 0 0) = 1 := fun a b => by simp [bw₁_site]
  have hne : ∀ j : ι, (Pi.single j 1 : ι → F2) ≠ 0 := fun j => by simp
  constructor <;> funext j <;> rcases F2.eq_zero_or_eq_one (_ : F2) with h0 | h1
  · exact h0
  · refine absurd (h (Pi.single j 1) 0) (not_lt.mpr (ge_of_eq ?_))
    rw [hentry _ _ (hne j), Finset.prod_eq_single j]
    · simp [bw₁_site, h1]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij, h00]
    · simp
  · exact h0
  · refine absurd (h 0 (Pi.single j 1)) (not_lt.mpr (ge_of_eq ?_))
    rw [hentry _ _ (hne j).symm, Finset.prod_eq_single j]
    · simp [bw₁_site, h1]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij, h00]
    · simp

end Valuation

/-! ### Integrality in the Barnes–Wall basis -/

/-- An element of a finite group of unitaries that is a phase times a matrix of finite order has
a phase of finite order. -/
theorem exists_pow_eq_one_of_eq_smul {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)} [Finite G]
    {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G) {c : ℂ} {K : Matrix (ι → F2) (ι → F2) ℂ}
    (hc : (U : Matrix (ι → F2) (ι → F2) ℂ) = c • K) {m : ℕ} (hm : m ≠ 0) (hK : K ^ m = 1) :
    ∃ k : ℕ, k ≠ 0 ∧ c ^ k = 1 := by
  obtain ⟨k, hk, hUk⟩ := (isOfFinOrder_of_finite (⟨U, hU⟩ : G)).exists_pow_eq_one
  refine ⟨m * k, mul_ne_zero hm hk.ne', ?_⟩
  have h1 : (U : Matrix (ι → F2) (ι → F2) ℂ) ^ k = 1 :=
    congrArg (fun x : G => ((x : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)) hUk
  have h2 : (U : Matrix (ι → F2) (ι → F2) ℂ) ^ (m * k) = 1 := by
    rw [mul_comm, pow_mul, h1, one_pow]
  rw [hc, smul_pow, pow_mul K, hK, one_pow] at h2
  simpa using congrFun (congrFun h2 0) 0

section Integral

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation ℂ Γ₀}

/-- An algebra of operators over the ring of integers of `v` that contains the Hadamard and
phase gates of every qubit up to a unit, in the Barnes–Wall basis, contains every matrix unit. -/
theorem single_mem {S : Subalgebra v.integer (Matrix (ι → F2) (ι → F2) ℂ)} (h2 : v 2 < 1)
    (hH : ∀ j, ∃ c : ℂ, v c = 1 ∧ c • bw (Clifford.hadamard j) ∈ S)
    (hS : ∀ j, ∃ c : ℂ, v c = 1 ∧ c • bw (Clifford.phaseGate j) ∈ S) (x y : ι → F2) :
    Matrix.single x y (1 : ℂ) ∈ S := by
  have hsmul : ∀ {c : ℂ} {M : Matrix (ι → F2) (ι → F2) ℂ}, v c ≤ 1 → M ∈ S → c • M ∈ S :=
    fun {c} {M} hc hM => S.smul_mem hM (⟨c, hc⟩ : v.integer)
  have hunit : ∀ {c : ℂ} {M : Matrix (ι → F2) (ι → F2) ℂ}, v c = 1 → c • M ∈ S → M ∈ S := by
    intro c M hc hM
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have h := hsmul (c := c⁻¹) (by rw [map_inv₀, hc, inv_one]) hM
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h
  -- the one-qubit matrices whose copies on the qubit `j` lie in `S`
  have hadd : ∀ {j : ι} {K L : Matrix F2 F2 ℂ}, Qubit.onSite j K ∈ S → Qubit.onSite j L ∈ S →
      Qubit.onSite j (K + L) ∈ S := fun {j K L} hK hL => by
    rw [Qubit.onSite, ManyBody.placeAt_add]
    exact S.add_mem hK hL
  have hsm : ∀ {j : ι} {c : ℂ} {K : Matrix F2 F2 ℂ}, v c ≤ 1 → Qubit.onSite j K ∈ S →
      Qubit.onSite j (c • K) ∈ S := fun {j c K} hc hK => by
    rw [Qubit.onSite, ManyBody.placeAt_smul]
    exact hsmul hc hK
  have hmul : ∀ {j : ι} {K L : Matrix F2 F2 ℂ}, Qubit.onSite j K ∈ S → Qubit.onSite j L ∈ S →
      Qubit.onSite j (K * L) ∈ S := fun {j K L} hK hL => by
    rw [← Qubit.onSite_mul]
    exact S.mul_mem hK hL
  have hsite : ∀ (j : ι) (a b : F2), Qubit.onSite j (Matrix.single a b (1 : ℂ)) ∈ S := by
    intro j
    have h1 : Qubit.onSite j (1 : Matrix F2 F2 ℂ) ∈ S := by
      rw [Qubit.onSite_one]
      exact S.one_mem
    have hX : Qubit.onSite j (bw₁ Qubit.hadamard) ∈ S := by
      obtain ⟨c, hc, h⟩ := hH j
      rw [← bw_onSite]
      exact hunit hc h
    have hP : Qubit.onSite j (bw₁ (Qubit.rot (Real.pi / 4))) ∈ S := by
      obtain ⟨c, hc, h⟩ := hS j
      rw [← bw_onSite]
      exact hunit hc h
    set p := Complex.exp (-(Real.pi / 4 * Complex.I)) with hp
    set q := Complex.exp (Real.pi / 4 * Complex.I) with hq
    have hvp : v (-p) = 1 := by
      rw [v.map_neg]
      refine v.map_eq_one_of_pow_eq_one (k := 8) (by norm_num) ?_
      rw [hp, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
      exact ⟨-1, by push_cast; ring⟩
    have hqp : q - p = ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I := exp_sub_exp_neg
    -- `u = i (s - p)` is `|0⟩⟨1| - √2 |1⟩⟨1|`
    have hu := hsm (j := j) val_I.le (hadd hP (hsm hvp.le h1))
    have h01 := hadd (hsm (c := -((Real.sqrt 2 : ℝ) : ℂ))
      (by rw [v.map_neg]; exact (val_sqrt_two_lt_one h2).le) (hmul hX hu))
      (hsm (c := -1) (by simp) hu)
    have hE : -((Real.sqrt 2 : ℝ) : ℂ) • (bw₁ Qubit.hadamard *
        (Complex.I • (bw₁ (Qubit.rot (Real.pi / 4)) + (-p) • (1 : Matrix F2 F2 ℂ)))) +
        (-1 : ℂ) • (Complex.I • (bw₁ (Qubit.rot (Real.pi / 4)) + (-p) • (1 : Matrix F2 F2 ℂ))) =
        Matrix.single 0 1 1 := by
      have hs := sqrt_two_mul_self
      have hI := Complex.I_mul_I
      have hI2 : Complex.I * (q + -p) = -((Real.sqrt 2 : ℝ) : ℂ) := by
        rw [← sub_eq_add_neg, hqp]
        linear_combination ((Real.sqrt 2 : ℝ) : ℂ) * hI
      rw [bw₁_hadamard, bw₁_phase]
      apply ext_F2 <;> simp [mul_apply_F2, ← hp, ← hq]
      · linear_combination -((Real.sqrt 2 : ℝ) : ℂ) * hI2 + hs
      · linear_combination -hI2
    rw [hE] at h01
    have h00 := hmul h01 hX
    have h11 := hmul hX h01
    have h10 := hmul h11 hX
    have e00 : Matrix.single 0 1 (1 : ℂ) * bw₁ Qubit.hadamard =
        Matrix.single (0 : F2) (0 : F2) 1 := by
      rw [bw₁_hadamard]; apply ext_F2 <;> simp
    have e11 : bw₁ Qubit.hadamard * Matrix.single 0 1 (1 : ℂ) =
        Matrix.single (1 : F2) (1 : F2) 1 := by
      rw [bw₁_hadamard]; apply ext_F2 <;> simp
    have e10 : Matrix.single 1 1 (1 : ℂ) * bw₁ Qubit.hadamard =
        Matrix.single (1 : F2) (0 : F2) 1 := by
      rw [bw₁_hadamard]; apply ext_F2 <;> simp
    rw [e00] at h00
    rw [e11] at h11 h10
    rw [e10] at h10
    intro a b
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> assumption
  -- the matrix units of the register are products of those of the qubits
  have hprod : ∀ s : Finset ι,
      (piKronecker fun j => if j ∈ s then Matrix.single (x j) (y j) (1 : ℂ) else 1) ∈ S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ite_false, piKronecker_one]
      exact S.one_mem
    | insert i s hi ih =>
      have h := S.mul_mem ih (hsite i (x i) (y i))
      rw [Qubit.onSite, ManyBody.placeAt_eq_piKronecker, piKronecker_mul] at h
      convert h using 2
      funext j
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [Finset.mem_insert, hj]
  simpa [Matrix.single_eq_piKronecker] using hprod Finset.univ

omit v in
theorem phaseGate_pow_eight (j : ι) : Clifford.phaseGate j ^ 8 = 1 := by
  have h : ∀ θ : ℝ, Clifford.rot θ j ^ 2 = Clifford.rot (θ + θ) j := fun θ => by
    rw [sq, Clifford.rot_mul_rot]
  rw [Clifford.phaseGate, show 8 = 2 * 2 * 2 from rfl, pow_mul, pow_mul, h, h, h, Clifford.rot,
    show Real.pi / 4 + Real.pi / 4 + (Real.pi / 4 + Real.pi / 4) +
      (Real.pi / 4 + Real.pi / 4 + (Real.pi / 4 + Real.pi / 4)) = 2 * Real.pi by ring,
    ← Qubit.onSite_one j]
  congr 1
  apply ext_F2 <;> simp [Qubit.rot, ZMod.val_one, Complex.exp_neg]

/-- **A finite group of unitaries that contains the Hadamard and phase gates of every qubit, up
to phases, has integral entries in the Barnes–Wall basis**, for every valuation with
`v 2 < 1`. -/
theorem val_bw_le_one (h2 : v 2 < 1) {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)} [Finite G]
    (hH : ∀ j, ∃ c : ℂ, ∃ U ∈ G,
      (U : Matrix (ι → F2) (ι → F2) ℂ) = c • Clifford.hadamard j)
    (hS : ∀ j, ∃ c : ℂ, ∃ U ∈ G,
      (U : Matrix (ι → F2) (ι → F2) ℂ) = c • Clifford.phaseGate j)
    {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G) (x y : ι → F2) :
    v (bw (U : Matrix (ι → F2) (ι → F2) ℂ) x y) ≤ 1 := by
  let T : Submonoid (Matrix (ι → F2) (ι → F2) ℂ) :=
    G.toSubmonoid.map ((bw (ι := ι)).toMonoidHom.comp (Matrix.unitaryGroup (ι → F2) ℂ).subtype)
  have hT : ∀ {W}, W ∈ G → bw (W : Matrix (ι → F2) (ι → F2) ℂ) ∈
      Algebra.adjoin v.integer (T : Set (Matrix (ι → F2) (ι → F2) ℂ)) :=
    fun {W} hW => Algebra.subset_adjoin ⟨W, hW, rfl⟩
  -- the largest value `μ` of an entry
  obtain ⟨⟨V, i, j⟩, hmax⟩ := Finite.exists_max
    fun p : G × (ι → F2) × (ι → F2) =>
      v (bw ((p.1 : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) p.2.1 p.2.2)
  set μ := v (bw ((V : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) i j)
  have hbound : ∀ M ∈ Algebra.adjoin v.integer (T : Set (Matrix (ι → F2) (ι → F2) ℂ)),
      ∀ x y, v (M x y) ≤ μ := by
    intro M hM
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hM
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨W, hW, rfl⟩ := hM
      exact fun x y => hmax (⟨W, hW⟩, x, y)
    | zero => simp
    | add M N _ _ hM hN => exact fun x y => v.map_add_le (hM x y) (hN x y)
    | smul a M _ hM =>
      intro x y
      change v ((a : ℂ) * M x y) ≤ μ
      rw [v.map_mul]
      exact (mul_le_mul' a.property (hM x y)).trans_eq (one_mul _)
  have hsingle := single_mem (v := v) (S := Algebra.adjoin v.integer (T : Set _)) h2
    (fun j => by
      obtain ⟨c, W, hW, hc⟩ := hH j
      obtain ⟨k, hk, hck⟩ := exists_pow_eq_one_of_eq_smul hW hc two_ne_zero
        (by rw [sq, Clifford.hadamard_mul_self])
      refine ⟨c, v.map_eq_one_of_pow_eq_one hk hck, ?_⟩
      rw [← map_smul, ← hc]
      exact hT hW)
    (fun j => by
      obtain ⟨c, W, hW, hc⟩ := hS j
      obtain ⟨k, hk, hck⟩ := exists_pow_eq_one_of_eq_smul hW hc (by norm_num)
        (phaseGate_pow_eight j)
      refine ⟨c, v.map_eq_one_of_pow_eq_one hk hck, ?_⟩
      rw [← map_smul, ← hc]
      exact hT hW) j i
  -- `V |j⟩⟨i| V` has the entry `V i j ^ 2`
  have hsq : μ * μ ≤ μ := by
    have hV := hT V.property
    have h := hbound _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hV hsingle) hV) i j
    rwa [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.mul_single_apply_same, mul_one,
      v.map_mul] at h
    · intro k _ hk
      have h0 := Matrix.mul_single_apply_of_ne (1 : ℂ) j i i k hk
        (bw ((V : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ))
      exact (congrArg (· * _) h0).trans (zero_mul _)
    · simp
  have hμ : μ ≤ 1 := by
    by_contra h
    rw [not_le] at h
    exact absurd hsq (not_le.mpr (lt_mul_of_one_lt_left (zero_lt_one.trans h) h))
  exact (hmax (⟨U, hU⟩, x, y)).trans hμ

end Integral

/-! ### Unitaries that are Pauli matrices up to phases -/

/-- The unitaries that are a Pauli matrix times a phase. -/
def phasePauli (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (Matrix.unitaryGroup (ι → F2) ℂ) where
  carrier := {U | ∃ (c : ℂ) (Q : Pauli ι),
    (U : Matrix (ι → F2) (ι → F2) ℂ) = c • toMatrix Q}
  one_mem' := ⟨1, 1, by simp⟩
  mul_mem' := by
    rintro U V ⟨c, Q, hU⟩ ⟨d, R, hV⟩
    exact ⟨c * d, Q * R, by
      rw [Submonoid.coe_mul, hU, hV, Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_mul]⟩
  inv_mem' := by
    rintro U ⟨c, Q, hU⟩
    refine ⟨star c, Q⁻¹, ?_⟩
    change (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = _
    rw [hU, Matrix.conjTranspose_smul, conjTranspose_toMatrix]

theorem mem_phasePauli {U : Matrix.unitaryGroup (ι → F2) ℂ} : U ∈ phasePauli ι ↔
    ∃ (c : ℂ) (Q : Pauli ι), (U : Matrix (ι → F2) (ι → F2) ℂ) = c • toMatrix Q := Iff.rfl

/-- A unitary that conjugates a multiple of every Hermitian Pauli matrix to a Pauli matrix up to
a phase is a Clifford unitary. -/
theorem mem_clifford_of_conj_mem_phasePauli {U : Matrix.unitaryGroup (ι → F2) ℂ}
    (h : ∀ w : Symp ι F2, ∃ (c : ℂ) (W : Matrix.unitaryGroup (ι → F2) ℂ),
      (W : Matrix (ι → F2) (ι → F2) ℂ) = c • toMatrix (herm w) ∧ U * W * U⁻¹ ∈ phasePauli ι) :
    U ∈ Clifford ι := by
  refine Clifford.mem_iff.mpr fun P => ?_
  obtain ⟨c, W, hW, d, Q, hQ⟩ := h P.toSymp
  have hU2 : (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ * (U : Matrix (ι → F2) (ι → F2) ℂ) = 1 :=
    Clifford.conjTranspose_mul_self U
  have hU1 : (U : Matrix (ι → F2) (ι → F2) ℂ) * (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = 1 :=
    Clifford.mul_conjTranspose_self U
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h1 := Clifford.mul_conjTranspose_self W
    rw [hW, zero_smul, Matrix.zero_mul] at h1
    exact zero_ne_one h1
  -- `U σ U† = e R` for a phase `e` and a Hermitian Pauli matrix `R`
  have hscal : ∀ R : Pauli ι, toMatrix R =
      Complex.I ^ (R.phase - numY R.toSymp).val • toMatrix (herm R.toSymp) := by
    intro R
    rw [← Matrix.one_mul (toMatrix (herm R.toSymp)), ← Matrix.smul_mul, ← toMatrix_scalar,
      ← map_mul]
    congr 1
    rw [GenPauli.scalar_mul_eq]
    exact GenPauli.ext rfl rfl (by simp)
  set σ := toMatrix (herm P.toSymp) with hσ
  set R := toMatrix (herm Q.toSymp) with hR
  set e := c⁻¹ * d * Complex.I ^ (Q.phase - numY Q.toSymp).val with he
  have hconj : (U : Matrix (ι → F2) (ι → F2) ℂ) * σ * (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ =
      e • R := by
    have h1 : (U : Matrix (ι → F2) (ι → F2) ℂ) * (W : Matrix (ι → F2) (ι → F2) ℂ) *
        (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = d • toMatrix Q := hQ
    rw [hW, Matrix.mul_smul, Matrix.smul_mul, hscal Q, smul_smul] at h1
    rw [(eq_inv_smul_iff₀ hc0).mpr h1, smul_smul, ← mul_assoc]
  have hσ2 : σ * σ = 1 := toMatrix_mul_self_of_isHermitian (isHermitian_herm _)
  have hR2 : R * R = 1 := toMatrix_mul_self_of_isHermitian (isHermitian_herm _)
  have hee : e * e = 1 := by
    have h1 : (e • R) * (e • R) = 1 := by
      rw [← hconj]
      calc _ = (U : Matrix (ι → F2) (ι → F2) ℂ) * σ * ((U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ *
            (U : Matrix (ι → F2) (ι → F2) ℂ)) * σ * (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU2, Matrix.mul_one, Matrix.mul_assoc _ σ σ, hσ2, Matrix.mul_one, hU1]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hR2] at h1
    simpa using congrFun (congrFun h1 0) 0
  obtain ⟨S, hS⟩ : ∃ S : Pauli ι, toMatrix S = e • R := by
    rcases mul_self_eq_one_iff.mp hee with h1 | h1
    · exact ⟨herm Q.toSymp, by rw [h1, one_smul]⟩
    · exact ⟨-herm Q.toSymp, by rw [h1, toMatrix_neg, neg_one_smul]⟩
  refine ⟨scalar (P.phase - numY P.toSymp) * S, ?_⟩
  rw [hscal P, Matrix.mul_smul, Matrix.smul_mul, hconj, map_mul, toMatrix_scalar, Matrix.smul_mul,
    Matrix.one_mul, hS]

/-- A group that contains the Hadamard and phase gates of every qubit up to phases contains
every Pauli matrix up to a phase. -/
theorem exists_mem_eq_smul_toMatrix {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hH : ∀ j, ∃ c : ℂ, ∃ U ∈ G,
      (U : Matrix (ι → F2) (ι → F2) ℂ) = c • Clifford.hadamard j)
    (hS : ∀ j, ∃ c : ℂ, ∃ U ∈ G,
      (U : Matrix (ι → F2) (ι → F2) ℂ) = c • Clifford.phaseGate j) (P : Pauli ι) :
    ∃ c : ℂ, ∃ U ∈ G, (U : Matrix (ι → F2) (ι → F2) ℂ) = c • toMatrix P := by
  have hmul : ∀ {A B : Matrix (ι → F2) (ι → F2) ℂ},
      (∃ c : ℂ, ∃ U ∈ G, (U : Matrix (ι → F2) (ι → F2) ℂ) = c • A) →
      (∃ c : ℂ, ∃ U ∈ G, (U : Matrix (ι → F2) (ι → F2) ℂ) = c • B) →
      ∃ c : ℂ, ∃ U ∈ G, (U : Matrix (ι → F2) (ι → F2) ℂ) = c • (A * B) := by
    rintro A B ⟨c, U, hU, hA⟩ ⟨d, V, hV, hB⟩
    exact ⟨c * d, U * V, G.mul_mem hU hV, by
      rw [Submonoid.coe_mul, hA, hB, Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩
  let T : Subgroup (Pauli ι) :=
    { carrier := {P | ∃ c : ℂ, ∃ U ∈ G, (U : Matrix (ι → F2) (ι → F2) ℂ) = c • toMatrix P}
      one_mem' := ⟨1, 1, G.one_mem, by simp⟩
      mul_mem' := fun {P Q} hP hQ => by
        have h := hmul hP hQ
        rwa [← map_mul] at h
      inv_mem' := by
        rintro P ⟨c, U, hU, hP⟩
        refine ⟨star c, U⁻¹, G.inv_mem hU, ?_⟩
        change (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = _
        rw [hP, Matrix.conjTranspose_smul, conjTranspose_toMatrix] }
  have hZ : ∀ j, Z j ∈ T := by
    intro j
    obtain ⟨c, U, hU, h⟩ := hmul (hS j) (hS j)
    refine ⟨-Complex.I * c, U, hU, ?_⟩
    have hZj : Clifford.phaseGate j * Clifford.phaseGate j =
        (-Complex.I) • toMatrix (Z j : Pauli ι) := by
      have h1 : toMatrix (Z j : Pauli ι) = Qubit.onSite j (site 0 1) := by
        rw [toMatrix_eq_smul_piKron, Qubit.onSite_eq_piKronecker]
        rw [show (Z j : Pauli ι).phase.val = 0 from rfl, pow_zero, one_smul]
        congr 1
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · rw [Function.update_of_ne hi]
          apply ext_F2 <;> simp [site, hi]
      rw [h1, Clifford.phaseGate, Clifford.rot_mul_rot, Clifford.rot, Qubit.onSite_eq_piKronecker,
        Qubit.onSite_eq_piKronecker, ← piKronecker_update_smul_eq_smul]
      congr 2
      have h2 : Complex.exp ((Real.pi / 4 + Real.pi / 4) * Complex.I) = Complex.I :=
        (congrArg Complex.exp (by ring)).trans Complex.exp_pi_div_two_mul_I
      have h3 : Complex.exp ((-(Real.pi / 4) + -(Real.pi / 4)) * Complex.I) = -Complex.I :=
        (congrArg Complex.exp (by ring)).trans Complex.exp_neg_pi_div_two_mul_I
      apply ext_F2 <;> simp [Qubit.rot, site, ZMod.val_one, h2, h3]
    rw [h, hZj, smul_smul, mul_comm]
  have hX : ∀ j, X j ∈ T := by
    intro j
    have h := hmul (hmul (hH j) (hZ j)) (hH j)
    rwa [Clifford.hadamard_mul_toMatrix, PauliAut.hadamard_Z, Matrix.mul_assoc,
      Clifford.hadamard_mul_self, Matrix.mul_one] at h
  have hT : T = ⊤ := by
    rw [← top_le_iff, ← closure_generators, Subgroup.closure_le]
    rintro P ((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · refine ⟨-Complex.I, 1, G.one_mem, ?_⟩
      rw [toMatrix_scalar, smul_smul, show (1 : ZMod 4).val = 1 from rfl, pow_one, neg_mul,
        Complex.I_mul_I, neg_neg, one_smul]
      rfl
    · exact hX j
    · exact hZ j
  have hP : P ∈ T := hT ▸ Subgroup.mem_top P
  exact hP

/-! ### Maximality -/

/-- **A finite group of unitaries that contains the Hadamard and phase gates of every qubit, up
to phases, consists of Clifford unitaries.** -/
theorem _root_.Clifford.le_of_finite {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)} [Finite G]
    (hH : ∀ j, ∃ c : ℂ, ∃ U ∈ G,
      (U : Matrix (ι → F2) (ι → F2) ℂ) = c • Clifford.hadamard j)
    (hS : ∀ j, ∃ c : ℂ, ∃ U ∈ G,
      (U : Matrix (ι → F2) (ι → F2) ℂ) = c • Clifford.phaseGate j) :
    G ≤ Clifford ι := by
  obtain ⟨B, h2⟩ := ValuationSubring.exists_valuation_natCast_lt_one ℂ Nat.prime_two
  set v := B.valuation
  rw [Nat.cast_ofNat] at h2
  have hint : ∀ {U}, U ∈ G → ∀ x y, v (bw (U : Matrix (ι → F2) (ι → F2) ℂ) x y) ≤ 1 :=
    fun hU => val_bw_le_one h2 hH hS hU
  have hinv : ∀ U : Matrix.unitaryGroup (ι → F2) ℂ,
      bw (U : Matrix (ι → F2) (ι → F2) ℂ) *
        bw ((U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) = 1 := fun U => by
    rw [← map_mul, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, map_one]
  have hltmul : ∀ {A B : Matrix (ι → F2) (ι → F2) ℂ}, (∀ x y, v (A x y) < 1) →
      (∀ x y, v (B x y) ≤ 1) → ∀ x y, v ((A * B) x y) < 1 := fun hA hB x y =>
    (v.matrix_mul_lt_of_lt_of_le one_ne_zero one_ne_zero hA hB x y).trans_eq (one_mul _)
  have hmullt : ∀ {A B : Matrix (ι → F2) (ι → F2) ℂ}, (∀ x y, v (A x y) ≤ 1) →
      (∀ x y, v (B x y) < 1) → ∀ x y, v ((A * B) x y) < 1 := fun hA hB x y =>
    (v.matrix_mul_lt_of_le_of_lt one_ne_zero one_ne_zero hA hB x y).trans_eq (one_mul _)
  -- the elements of `G` that are congruent to the identity
  let N : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ) :=
    { carrier := {U | U ∈ G ∧ ∀ x y, v ((bw (U : Matrix (ι → F2) (ι → F2) ℂ) - 1) x y) < 1}
      one_mem' := ⟨G.one_mem, by simp⟩
      mul_mem' := by
        rintro U V ⟨hU, hU1⟩ ⟨hV, hV1⟩
        refine ⟨G.mul_mem hU hV, fun x y => ?_⟩
        rw [Submonoid.coe_mul, map_mul, show ∀ A B : Matrix (ι → F2) (ι → F2) ℂ,
          A * B - 1 = (A - 1) * B + (B - 1) from fun A B => by rw [sub_mul, one_mul]; abel]
        exact v.map_add_lt (hltmul hU1 (hint hV) x y) (hV1 x y)
      inv_mem' := by
        rintro U ⟨hU, hU1⟩
        refine ⟨G.inv_mem hU, fun x y => ?_⟩
        have h := hltmul hU1 (hint (G.inv_mem hU)) x y
        rwa [sub_mul, hinv, one_mul, ← neg_sub, Matrix.neg_apply, v.map_neg] at h }
  have hNG : N ≤ G := fun U hU => hU.1
  have : Finite N := Finite.of_injective _ (Subgroup.inclusion_injective hNG)
  have hNconj : ∀ {U V}, U ∈ G → V ∈ N → U * V * U⁻¹ ∈ N := by
    rintro U V hU ⟨hV, hV1⟩
    refine ⟨G.mul_mem (G.mul_mem hU hV) (G.inv_mem hU), ?_⟩
    have h := hltmul (hmullt (hint hU) hV1) (hint (G.inv_mem hU))
    rw [mul_sub, mul_one, sub_mul, hinv] at h
    rwa [Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul]
  -- `N` is a `2`-group
  have hodd : ∀ U ∈ N, ∀ q : ℕ, Odd q → U ^ q = 1 → U = 1 := by
    rintro U ⟨-, hU1⟩ q hq hpow
    refine Subtype.ext (bw_injective ?_)
    rw [Submonoid.coe_one, map_one]
    refine v.matrix_eq_one_of_pow_eq_one h2 hU1 hq ?_
    rw [← map_pow, ← SubmonoidClass.coe_pow, hpow, Submonoid.coe_one, map_one]
  have hpgroup : IsPGroup 2 N := by
    intro U
    obtain ⟨k, q, hq, hk⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos U).ne'
    refine ⟨k, Subtype.ext (hodd _ (U ^ 2 ^ k).property q hq ?_)⟩
    rw [← Subgroup.coe_pow, ← pow_mul, ← hk, pow_orderOf_eq_one, Subgroup.coe_one]
  have : Group.IsNilpotent N := hpgroup.isNilpotent
  -- `N` contains every Hermitian Pauli matrix up to a phase
  have hpauli : ∀ w : Symp ι F2, ∃ c : ℂ, ∃ W ∈ N,
      (W : Matrix (ι → F2) (ι → F2) ℂ) = c • toMatrix (herm w) := by
    intro w
    obtain ⟨c, W, hW, hc⟩ := exists_mem_eq_smul_toMatrix hH hS (herm w)
    have hsq : toMatrix (herm w) ^ 2 = 1 := by
      rw [sq]
      exact toMatrix_mul_self_of_isHermitian (isHermitian_herm w)
    obtain ⟨k, hk, hck⟩ := exists_pow_eq_one_of_eq_smul hW hc two_ne_zero hsq
    obtain ⟨a, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk
    have hqpow : toMatrix (herm w) ^ q = toMatrix (herm w) := by
      obtain ⟨m, rfl⟩ := hq
      rw [pow_succ, pow_mul, hsq, one_pow, one_mul]
    have hWq : ((W ^ q : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
        c ^ q • toMatrix (herm w) := by
      rw [SubmonoidClass.coe_pow, hc, smul_pow, hqpow]
    -- the phase `c ^ q` has order a power of two, so it is congruent to one
    have hcq : v (c ^ q - 1) < 1 :=
      v.map_sub_one_lt_of_pow_two_pow_eq_one h2 a (by rw [← pow_mul, mul_comm, hck])
    have hcq1 : v (c ^ q) = 1 :=
      v.map_eq_one_of_pow_eq_one (pow_ne_zero a two_ne_zero) (by rw [← pow_mul, mul_comm, hck])
    refine ⟨c ^ q, W ^ q, ⟨G.pow_mem hW q, fun x y => ?_⟩, hWq⟩
    rw [hWq, map_smul, show ∀ (c : ℂ) (M : Matrix (ι → F2) (ι → F2) ℂ),
      c • M - 1 = c • (M - 1) + (c - 1) • 1 by
        intro c M; rw [smul_sub, sub_smul, one_smul]; abel]
    refine v.map_add_lt ?_ ?_
    · rw [Matrix.smul_apply, smul_eq_mul, v.map_mul, hcq1, one_mul]
      exact (val_bw_toMatrix_sub_one_le h2 _ _ _).trans_lt (val_sqrt_two_lt_one h2)
    · rw [Matrix.smul_apply, smul_eq_mul, v.map_mul]
      exact (mul_le_mul' le_rfl (val_one_apply_le _ _)).trans_lt (by rwa [mul_one])
  -- a Clifford unitary in `N` is a Pauli matrix up to a phase
  have hNC : ∀ U ∈ N, U ∈ Clifford ι → U ∈ phasePauli ι := by
    rintro U ⟨hU, hU1⟩ hUC
    refine (Clifford.mem_ker_toSymplectic (U := ⟨U, hUC⟩)).mp ?_
    rw [MonoidHom.mem_ker, Clifford.toSymplectic, MonoidHom.comp_apply,
      PauliAut.toSymplectic_eq_one_iff]
    intro P
    set Q := Clifford.conjAut ⟨U, hUC⟩ P with hQ
    have hQm : toMatrix Q = (U : Matrix (ι → F2) (ι → F2) ℂ) * toMatrix P *
        (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ := Clifford.toMatrix_conjAut _ _
    have hle : ∀ (R : Pauli ι) x y, v (bw (toMatrix R) x y) ≤ 1 := fun R x y => by
      have h := v.map_add_le ((val_bw_toMatrix_sub_one_le h2 R x y).trans
        (val_sqrt_two_lt_one h2).le) (val_one_apply_le (v := v) x y)
      rwa [← Matrix.add_apply, sub_add_cancel] at h
    have hcomm : bw (toMatrix (Q * P⁻¹)) - 1 =
        ((bw (U : Matrix (ι → F2) (ι → F2) ℂ) - 1) * (bw (toMatrix P) - 1) -
          (bw (toMatrix P) - 1) * (bw (U : Matrix (ι → F2) (ι → F2) ℂ) - 1)) *
        (bw ((U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) *
          bw (toMatrix P⁻¹)) := by
      have hPP : bw (toMatrix P) * bw (toMatrix P⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
      have h3 : bw (toMatrix (Q * P⁻¹)) = bw (U : Matrix (ι → F2) (ι → F2) ℂ) *
          bw (toMatrix P) *
          bw ((U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) *
          bw (toMatrix P⁻¹) := by
        rw [map_mul toMatrix, hQm, map_mul, map_mul, map_mul]
        rfl
      have h4 : bw (toMatrix P) * bw (U : Matrix (ι → F2) (ι → F2) ℂ) *
          (bw ((U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) *
            bw (toMatrix P⁻¹)) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (bw (toMatrix P⁻¹)), hinv, one_mul, hPP]
      rw [show ∀ A B : Matrix (ι → F2) (ι → F2) ℂ,
        (A - 1) * (B - 1) - (B - 1) * (A - 1) = A * B - B * A from fun A B => by
          simp only [sub_mul, mul_sub, one_mul, mul_one]; abel, sub_mul, h4, h3]
      simp only [Matrix.mul_assoc]
    have h0 := val_sqrt_two_ne_zero (v := v)
    have hlt : ∀ x y, v ((bw (toMatrix (Q * P⁻¹)) - 1) x y) < v ((Real.sqrt 2 : ℝ) : ℂ) := by
      intro x y
      rw [hcomm]
      refine (v.matrix_mul_lt_of_lt_of_le h0 one_ne_zero (fun x y => ?_)
        (fun x y => (v.matrix_mul_le (hint (G.inv_mem hU)) (hle P⁻¹) x y).trans_eq (one_mul 1))
        x y).trans_eq (mul_one _)
      refine v.map_sub_lt ?_ ?_
      · exact (v.matrix_mul_lt_of_lt_of_le one_ne_zero h0 hU1
          (val_bw_toMatrix_sub_one_le h2 P) x y).trans_eq (one_mul _)
      · exact (v.matrix_mul_lt_of_le_of_lt h0 one_ne_zero
          (val_bw_toMatrix_sub_one_le h2 P) hU1 x y).trans_eq (mul_one _)
    obtain ⟨hx, hz⟩ := toSymp_eq_zero_of_val_lt hlt
    have hQP : (Q * P⁻¹).toSymp = 0 := by
      rw [GenPauli.toSymp, hx, hz, Symp.mk_zero]
    rwa [GenPauli.toSymp_mul, GenPauli.toSymp_inv, ← sub_eq_add_neg, sub_eq_zero] at hQP
  -- the Pauli matrices are self-normalizing in the nilpotent group `N`, so they are all of `N`
  have hNP : ∀ U ∈ N, U ∈ phasePauli ι := by
    have htop : (phasePauli ι).subgroupOf N = ⊤ := by
      refine normalizerCondition_iff_only_full_group_self_normalizing.mp
        Group.normalizerCondition_of_isNilpotent _ (le_antisymm ?_ Subgroup.le_normalizer)
      intro U hU
      rw [Subgroup.mem_subgroupOf]
      refine hNC U U.property (mem_clifford_of_conj_mem_phasePauli fun w => ?_)
      obtain ⟨c, W, hW, hc⟩ := hpauli w
      exact ⟨c, W, hc, (Subgroup.mem_normalizer_iff.mp hU ⟨W, hW⟩).mp
        (Subgroup.mem_subgroupOf.mpr ⟨c, _, hc⟩)⟩
    intro U hU
    have h : (⟨U, hU⟩ : N) ∈ (phasePauli ι).subgroupOf N := htop ▸ Subgroup.mem_top _
    exact h
  -- `G` normalizes `N`
  intro U hU
  refine mem_clifford_of_conj_mem_phasePauli fun w => ?_
  obtain ⟨c, W, hW, hc⟩ := hpauli w
  exact ⟨c, W, hc, hNP _ (hNconj hU hW)⟩

end BarnesWall
