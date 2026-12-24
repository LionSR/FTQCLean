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

open Matrix Pauli

namespace CliffordMaximal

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
    ((LinearMap.mulLeft ℂ (piKron fun _ => bwInv)) ∘ₗ LinearMap.mulRight ℂ (piKron fun _ => bwCol))
    (by
      change piKron (fun _ => bwInv) * (1 * piKron fun _ => bwCol) =
        (1 : Matrix (ι → F2) (ι → F2) ℂ)
      rw [one_mul, piKron_mul, bwInv_mul_bwCol]
      exact piKron_one)
    (fun A B => by
      change piKron (fun _ => bwInv) * (A * B * piKron fun _ => bwCol) =
        piKron (fun _ => bwInv) * (A * piKron fun _ => bwCol) *
          (piKron (fun _ => bwInv) * (B * piKron fun _ => bwCol))
      have h : (piKron fun _ : ι => bwCol) * (piKron fun _ : ι => bwInv) = 1 := by
        rw [piKron_mul, bwCol_mul_bwInv]
        exact piKron_one
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (piKron fun _ : ι => bwCol) (piKron fun _ : ι => bwInv), h, one_mul])

theorem bw_apply (A : Matrix (ι → F2) (ι → F2) ℂ) :
    bw A = piKron (fun _ => bwInv) * A * piKron fun _ => bwCol :=
  (Matrix.mul_assoc _ _ _).symm

theorem bw_injective : Function.Injective (bw (ι := ι)) := by
  have h : (piKron fun _ : ι => bwCol) * (piKron fun _ : ι => bwInv) = 1 := by
    rw [piKron_mul, bwCol_mul_bwInv]
    exact piKron_one
  refine Function.LeftInverse.injective (g := fun B => piKron (fun _ => bwCol) * B *
    piKron fun _ => bwInv) fun A => ?_
  rw [bw_apply]
  calc _ = (piKron (fun _ : ι => bwCol) * piKron fun _ : ι => bwInv) * A *
        (piKron (fun _ : ι => bwCol) * piKron fun _ : ι => bwInv) := by
        simp only [Matrix.mul_assoc]
    _ = A := by rw [h, one_mul, mul_one]

theorem bw_piKron (K : ι → Matrix F2 F2 ℂ) : bw (piKron K) = piKron fun j => bw₁ (K j) := by
  rw [bw_apply, piKron_mul, piKron_mul]
  rfl

theorem bw_onSite (j : ι) (K : Matrix F2 F2 ℂ) :
    bw (Qubit.onSite j K) = Qubit.onSite j (bw₁ K) := by
  rw [Qubit.onSite, bw_piKron, Qubit.onSite]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h, bw₁, bwInv_mul_bwCol]

theorem sin_pi_div_four' : Complex.sin (Real.pi / 4) = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  have := congrArg (fun x : ℝ => (x : ℂ)) Real.sin_pi_div_four
  push_cast at this
  simpa using this

/-- The Hadamard gate exchanges the two vectors of the Barnes–Wall basis. -/
theorem bw₁_hadamard : bw₁ Qubit.hadamard = Matrix.of fun a b => if a = b then 0 else 1 := by
  have h := sqrt_two_ne_zero
  have h2 := sqrt_two_mul_self
  apply ext_F2 <;>
    simp [bw₁_apply, bwInv, bwCol, Qubit.hadamard, ZMod.val_one]
  rw [← two_mul, mul_assoc, ← mul_inv, h2, mul_inv_cancel₀ two_ne_zero]

/-- The phase gate in the Barnes–Wall basis is upper triangular, with a unit off the diagonal. -/
theorem bw₁_phase : bw₁ (Qubit.rot (Real.pi / 4)) =
    Matrix.of fun a b => if a = 0 then (if b = 0 then Complex.exp (-(Real.pi / 4 * Complex.I)) else -Complex.I)
      else (if b = 0 then 0 else Complex.exp (Real.pi / 4 * Complex.I)) := by
  have h := sqrt_two_ne_zero
  apply ext_F2 <;>
    simp [bw₁_apply, bwInv, bwCol, Qubit.rot, ZMod.val_one]
  · have h1 : Complex.exp (Real.pi / 4 * Complex.I) - Complex.exp (-(Real.pi / 4 * Complex.I)) =
        ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      rw [sin_pi_div_four']
      ring
    linear_combination (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * h1 - Complex.I * inv_mul_cancel₀ h
  · field_simp

/-! ### Pauli matrices in the Barnes–Wall basis -/

/-- The one-qubit matrix `X^a Z^b`. -/
def site (a b : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun t s => if t = s + a then (-1) ^ (b * s).val else 0

theorem toMatrix_eq_smul_piKron (P : Pauli ι) :
    toMatrix P = Complex.I ^ P.phase.val • piKron fun j => site (P.x j) (P.z j) := by
  ext t s
  have hdot : ((-1 : ℂ)) ^ (P.z ⬝ᵥ s).val = ∏ j, (-1 : ℂ) ^ (P.z j * s j).val := by
    simp only [← phaseChar_toPhase]
    exact map_prod (phaseChar.compAddMonoidHom F2.toPhase).toMonoidHom
      (fun j => Multiplicative.ofAdd (P.z j * s j)) Finset.univ
  rw [toMatrix_apply, Matrix.smul_apply, piKron_apply, hdot]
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
  have hker : v ((piKron (fun j => bw₁ (site (P.x j) (P.z j))) - 1) x y) ≤ ϖ := by
    rw [← piKron_one, Matrix.sub_apply, piKron_apply, piKron_apply]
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
      bw_piKron, Matrix.smul_apply, piKron_apply, smul_eq_mul, v.map_mul, map_pow, val_I, one_pow,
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
    rw [Qubit.onSite, piKron_update_add]
    exact S.add_mem hK hL
  have hsm : ∀ {j : ι} {c : ℂ} {K : Matrix F2 F2 ℂ}, v c ≤ 1 → Qubit.onSite j K ∈ S →
      Qubit.onSite j (c • K) ∈ S := fun {j c K} hc hK => by
    rw [Qubit.onSite, piKron_update_smul]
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
    have hqp : q - p = ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
      rw [hp, hq, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        sin_pi_div_four']
      ring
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
    have e00 : Matrix.single 0 1 (1 : ℂ) * bw₁ Qubit.hadamard = Matrix.single (0 : F2) (0 : F2) 1 := by
      rw [bw₁_hadamard]; apply ext_F2 <;> simp
    have e11 : bw₁ Qubit.hadamard * Matrix.single 0 1 (1 : ℂ) = Matrix.single (1 : F2) (1 : F2) 1 := by
      rw [bw₁_hadamard]; apply ext_F2 <;> simp
    have e10 : Matrix.single 1 1 (1 : ℂ) * bw₁ Qubit.hadamard = Matrix.single (1 : F2) (0 : F2) 1 := by
      rw [bw₁_hadamard]; apply ext_F2 <;> simp
    rw [e00] at h00
    rw [e11] at h11 h10
    rw [e10] at h10
    intro a b
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> assumption
  -- the matrix units of the register are products of those of the qubits
  have hprod : ∀ s : Finset ι,
      (piKron fun j => if j ∈ s then Matrix.single (x j) (y j) (1 : ℂ) else 1) ∈ S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ite_false, piKron_one]
      exact S.one_mem
    | insert i s hi ih =>
      have h := S.mul_mem ih (hsite i (x i) (y i))
      rw [Qubit.onSite, piKron_mul] at h
      convert h using 2
      funext j
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [Finset.mem_insert, hj]
  simpa [single_one_eq_piKron] using hprod Finset.univ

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
      exact (mul_le_mul' a.2 (hM x y)).trans_eq (one_mul _)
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
    have h := hbound _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hT V.2) hsingle) (hT V.2)) i j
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

end CliffordMaximal
