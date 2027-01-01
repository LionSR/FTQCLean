/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.InjectedWaits

/-!
# Branches of a pure output

Let the outputs of a circuit, summed over some records, be a multiple of one pure state. Every
record contributes a positive operator, so on each of these records the output is a multiple of the
same state. This holds for every fixed choice of the faults. So it also holds if the faults are
chosen on the record.

## Main statements

* `MTower.eq_smul_of_sum_eq`: positive matrices whose sum is a multiple of a pure state are
  multiples of it.
* `MTower.exists_reduced`: the state of some of the qubits.
* `MTower.recState`: the state of all qubits of a circuit on a record.
* `MTower.branch_of_sum`: the statement above, for the values on the Pauli operators.
-/

open Matrix Finset
open scoped ComplexOrder

namespace MTower

open CSSTower HTower STower ATower DistillTower

section Pure

variable {n : Type} [Fintype n]

/-- **Positive matrices whose sum is a multiple of a pure state are multiples of it.** -/
theorem eq_smul_of_sum_eq {κ : Type} {s : Finset κ} {A : κ → Matrix n n ℂ}
    (hA : ∀ j ∈ s, (A j).PosSemidef) {φ : n → ℂ} (hφ : star φ ⬝ᵥ φ = 1) {c : ℂ}
    (h : ∑ j ∈ s, A j = c • vecMulVec φ (star φ)) {j : κ} (hj : j ∈ s) :
    A j = trace (A j) • vecMulVec φ (star φ) := by
  classical
  have h1 : ∀ x : n → ℂ, star φ ⬝ᵥ x = 0 → A j *ᵥ x = 0 := fun x hx => by
    have h2 : ∑ i ∈ s, star x ⬝ᵥ (A i *ᵥ x) = 0 := by
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, h, Matrix.smul_mulVec, vecMulVec_mulVec, hx]
      simp
    have h3 := (sum_eq_zero_iff_of_nonneg fun i hi =>
      (hA i hi).dotProduct_mulVec_nonneg x).1 h2 j hj
    exact ((hA j hj).dotProduct_mulVec_zero_iff).1 h3
  have h4 : ∀ x : n → ℂ, A j *ᵥ x = (star φ ⬝ᵥ x) • (A j *ᵥ φ) := fun x => by
    have h5 := h1 (x - (star φ ⬝ᵥ x) • φ) (by
      rw [dotProduct_sub, dotProduct_smul, hφ, smul_eq_mul, mul_one, sub_self])
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at h5
    exact h5
  have h6 : A j = vecMulVec (A j *ᵥ φ) (star φ) := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [h4, vecMulVec_mulVec]
    ext x
    simp [mul_comm]
  have h7 : A j = vecMulVec φ (star (A j *ᵥ φ)) := by
    have h8 := congrArg conjTranspose h6
    rwa [(hA j hj).isHermitian.eq, conjTranspose_vecMulVec, star_star] at h8
  have h9 : A j *ᵥ φ = (star (A j *ᵥ φ) ⬝ᵥ φ) • φ := by
    conv_lhs => rw [h7]
    rw [vecMulVec_mulVec]
    ext x
    simp [mul_comm]
  have h10 : A j = (star (A j *ᵥ φ) ⬝ᵥ φ) • vecMulVec φ (star φ) := by
    conv_lhs => rw [h6, h9]
    rw [smul_vecMulVec]
  have h11 : trace (A j) = star (A j *ᵥ φ) ⬝ᵥ φ := by
    conv_lhs => rw [h10]
    rw [trace_smul, trace_vecMulVec, dotProduct_comm φ (star φ), hφ, smul_eq_mul, mul_one]
  rw [h11]
  exact h10

end Pure

section Reduced

variable {Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] {o : I → Q}

omit [DecidableEq I] in
theorem conjTranspose_liftM (M : Matrix (I → F2) (I → F2) ℂ) :
    (DistillTower.liftM o M)ᴴ = DistillTower.liftM o Mᴴ := by
  ext s t
  simp only [conjTranspose_apply, DistillTower.liftM, Matrix.of_apply]
  by_cases h : F2.EqOffRange o s t
  · rw [ite_eq_left h, ite_eq_left (F2.eqOffRange_symm h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (F2.eqOffRange_symm h'), star_zero]

/-- **The state of the qubits `o i`** (a partial trace). -/
theorem exists_reduced (ho : Function.Injective o) {ρ : Matrix (Q → F2) (Q → F2) ℂ}
    (hρ : ρ.PosSemidef) : ∃ A : Matrix (I → F2) (I → F2) ℂ, A.PosSemidef ∧
      ∀ M, trace (ρ * DistillTower.liftM o M) = trace (A * M) := by
  let f : Matrix (I → F2) (I → F2) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => trace (ρ * DistillTower.liftM o M)
      map_add' := fun M N => by rw [liftM_add, Matrix.mul_add, trace_add]
      map_smul' := fun c M => by
        rw [liftM_smul, Matrix.mul_smul, trace_smul]
        rfl }
  let A : Matrix (I → F2) (I → F2) ℂ := Matrix.of fun s t => f (Matrix.single t s 1)
  have h1 : ∀ M, f M = trace (A * M) := fun M => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum, trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    have h2 : Matrix.single t s (M t s) = M t s • Matrix.single t s (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h2, map_smul, smul_eq_mul, mul_comm]
    rfl
  have h3 : ∀ M, f Mᴴ = star (f M) := fun M => by
    change trace (ρ * DistillTower.liftM o Mᴴ) = star (trace (ρ * DistillTower.liftM o M))
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_liftM, hρ.isHermitian.eq,
      trace_mul_comm]
  have h4 : ∀ N, 0 ≤ f (N * Nᴴ) := fun N => by
    change 0 ≤ trace (ρ * DistillTower.liftM o (N * Nᴴ))
    rw [liftM_mul ho, ← conjTranspose_liftM, ← Matrix.mul_assoc, trace_mul_comm,
      ← Matrix.mul_assoc]
    exact (hρ.conjTranspose_mul_mul_same _).trace_nonneg
  refine ⟨A, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_, h1⟩
  · ext s t
    change star (f (Matrix.single s t 1)) = f (Matrix.single t s 1)
    rw [← h3, conjTranspose_single, star_one]
  · have h5 : vecMulVec x (Pi.single 0 1) * (vecMulVec x (Pi.single 0 1))ᴴ =
        vecMulVec x (star x) := by
      rw [conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec]
      simp
    have h6 := h4 (vecMulVec x (Pi.single 0 1))
    rwa [h5, h1, Matrix.mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at h6

end Reduced

section Words

variable {I : Type} [Fintype I] [DecidableEq I]

/-- **The Pauli operators separate the matrices.** -/
theorem eq_of_trace_pmat {A B : Matrix (I → F2) (I → F2) ℂ}
    (h : ∀ a a' : I → Bool, trace (A * pmat (toF a) (toF a')) =
      trace (B * pmat (toF a) (toF a'))) :
    A = B := by
  have key : ∀ a : I → Bool, (fun s : I → Bool => A (toF s) (toF s + toF a)) =
      fun s => B (toF s) (toF s + toF a) := fun a => by
    refine eq_of_sum_chiR_eq fun a' => ?_
    have h1 : ∀ D : Matrix (I → F2) (I → F2) ℂ, trace (D * pmat (toF a) (toF a')) =
        ∑ s : I → Bool, (chiR a' s : ℂ) * D (toF s) (toF s + toF a) := fun D => by
      rw [trace_mul_pmat]
      refine (Fintype.sum_equiv ⟨toF, fun s i => F2.toBool (s i), fun s => funext fun i =>
          F2.toBool_ofBool _,
        fun s => funext fun i => F2.ofBool_decide _⟩ _ _ fun s => ?_).symm
      rw [chiR_eq_sg, bf_dot, mul_comm]
      rfl
    rw [← h1, ← h1, h]
  ext s t
  have h2 := congrFun (key fun i => F2.toBool (s i + t i)) fun i => F2.toBool (s i)
  have h3 : toF (fun i => F2.toBool (s i)) = s := funext fun i => F2.ofBool_decide _
  have h4 : s + toF (fun i => F2.toBool (s i + t i)) = t := funext fun i => by
    rw [Pi.add_apply, toF_apply, F2.ofBool_decide, ← add_assoc, F2.add_self, zero_add]
  simp only [h3, h4] at h2
  exact h2

/-- **A Pauli correction** changes the values on the Pauli operators by signs. -/
theorem exists_corrected (e : (I → Bool) × (I → Bool)) {A : Matrix (I → F2) (I → F2) ℂ}
    (hA : A.PosSemidef) : ∃ B : Matrix (I → F2) (I → F2) ℂ, B.PosSemidef ∧
      ∀ a a' : I → Bool, trace (B * pmat (toF a) (toF a')) =
        F2.sign ℂ (F2.ofBool (sgnI e a a')) * trace (A * pmat (toF a) (toF a')) := by
  refine ⟨pmat (toF e.1) (toF e.2) * A * (pmat (toF e.1) (toF e.2))ᴴ,
    hA.mul_mul_conjTranspose_same _, fun a a' => ?_⟩
  have h1 := pmat_conj (toF e.1) (toF e.2) (toF a) (toF a') 0
  rw [F2.sign_zero, one_smul, zero_add] at h1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_smul,
    trace_smul, smul_eq_mul, sgnI, bf_add, bf_dot, bf_dot, add_comm, dotProduct_comm (toF a')]

/-- The values of a pure state on the Pauli operators. -/
theorem trace_pure_pmat (φ : (I → F2) → ℂ) (a a' : I → F2) :
    trace (vecMulVec φ (star φ) * pmat a a') = star φ ⬝ᵥ (pmat a a' *ᵥ φ) := by
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]

/-- **Branches of a pure state.** The functions `v j` are the values on the Pauli operators of
positive operators, up to signs `e j`. If the signed sum is a multiple of a pure state with a Pauli
error `e₀`, then so is every term, with a nonnegative factor. -/
theorem branch_of_sum {κ : Type} {s : Finset κ} {A : κ → Matrix (I → F2) (I → F2) ℂ}
    (hA : ∀ j, (A j).PosSemidef) (e : κ → (I → Bool) × (I → Bool)) (e₀ : (I → Bool) × (I → Bool))
    {φ : (I → F2) → ℂ} (hφ : star φ ⬝ᵥ φ = 1) {c : ℂ}
    (h : ∀ a a' : I → Bool, ∑ j ∈ s, F2.sign ℂ (F2.ofBool (sgnI (e j) a a')) *
      trace (A j * pmat (toF a) (toF a')) =
        c * (F2.sign ℂ (F2.ofBool (sgnI e₀ a a')) * (star φ ⬝ᵥ (pmat (toF a) (toF a') *ᵥ φ))))
    {j : κ} (hj : j ∈ s) : ∃ w : ℝ, 0 ≤ w ∧ ∀ a a' : I → Bool,
      F2.sign ℂ (F2.ofBool (sgnI (e j) a a')) * trace (A j * pmat (toF a) (toF a')) =
        w * (F2.sign ℂ (F2.ofBool (sgnI e₀ a a')) * (star φ ⬝ᵥ (pmat (toF a) (toF a') *ᵥ φ))) := by
  choose B h1 h2 using fun j => exists_corrected (e₀ + e j) (hA j)
  have hs : ∀ (e₁ : (I → Bool) × (I → Bool)) (a a' : I → Bool),
      F2.sign ℂ (F2.ofBool (sgnI (e₀ + e₁) a a')) = F2.sign ℂ (F2.ofBool (sgnI e₀ a a')) * F2.sign ℂ
        (F2.ofBool (sgnI e₁ a a')) :=
    fun e₁ a a' => by rw [sgnI_add, bf_add, F2.sign_add]
  have h3 : ∑ j ∈ s, B j = c • vecMulVec φ (star φ) := eq_of_trace_pmat fun a a' => by
    rw [Matrix.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, trace_pure_pmat, smul_eq_mul]
    simp only [h2, hs, mul_assoc]
    rw [← mul_sum, h, mul_left_comm, ← mul_assoc (F2.sign ℂ _) (F2.sign ℂ _), F2.sign_mul_self,
      one_mul]
  have h4 := eq_smul_of_sum_eq (fun j _ => h1 j) hφ h3 hj
  have h5 := Complex.nonneg_iff.1 (h1 j).trace_nonneg
  have h6 : trace (B j) = ((trace (B j)).re : ℂ) := Complex.ext rfl h5.2.symm
  refine ⟨(trace (B j)).re, h5.1, fun a a' => ?_⟩
  have h7 := h2 j a a'
  rw [h4, Matrix.smul_mul, trace_smul, trace_pure_pmat, smul_eq_mul, hs, mul_assoc, h6] at h7
  rw [mul_left_comm, h7, ← mul_assoc, F2.sign_mul_self, one_mul]

end Words

/-! ### The output of a circuit -/

section Output

variable {Out : Type} (C : STower.Circuit Out) {I : Type} [Fintype I] [DecidableEq I] {o : I → C.Q}

/-- **The unnormalized state of a circuit on the record `r`**, for the input `ρ` and the Pauli
faults `F`: the sum of `K_m ρ K_mᴴ` over the branches `m` with this record. Its trace is the
probability of the record. -/
noncomputable def recState (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault)
    (r : C.L → Bool) : Matrix (C.Q → F2) (C.Q → F2) ℂ :=
  ∑ m, if C.qrecord F m = r then C.krausOf F m * ρ * (C.krausOf F m)ᴴ else 0

theorem recState_posSemidef {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hρ : ρ.PosSemidef)
    (F : C.L → Fault) (r : C.L → Bool) : (recState C ρ F r).PosSemidef :=
  posSemidef_sum _ fun m _ => by
    split_ifs
    · exact hρ.mul_mul_conjTranspose_same _
    · exact PosSemidef.zero

/-- The values on the Pauli operators of the outputs are expectation values in `recState`. -/
theorem outValI_eq_trace_recState (ho : Function.Injective o)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) (r : C.L → Bool) (a a' : I → Bool) :
    C.outValI ρ F (opI o a a') r =
      trace (recState C ρ F r * DistillTower.liftM o (pmat (toF a) (toF a'))) := by
  have h4 : ∀ a : I → Bool, toF (Function.extend o a fun _ => false) =
      Function.extend o (toF a) 0 := fun a => funext fun q => by
    by_cases hq : ∃ i, o i = q
    · obtain ⟨i, rfl⟩ := hq
      rw [toF_apply, ho.extend_apply, ho.extend_apply]
      rfl
    · rw [toF_apply, Function.extend_apply' _ _ _ hq, Function.extend_apply' _ _ _ hq]
      rfl
  have h5 : pmat4 (opI o a a') = DistillTower.liftM o (pmat (toF a) (toF a')) := by
    rw [liftM_pmat ho, ← h4, ← h4]
    simp [pmat4, opI]
  rw [← h5, recState, Matrix.sum_mul, trace_sum]
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.zero_mul, trace_zero]

/-- **The state of the outputs on a record.** -/
theorem exists_output (ho : Function.Injective o) {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}
    (hρ : ρ.PosSemidef) (F : C.L → Fault) (r : C.L → Bool) :
    ∃ A : Matrix (I → F2) (I → F2) ℂ, A.PosSemidef ∧ ∀ a a' : I → Bool,
      C.outValI ρ F (opI o a a') r = trace (A * pmat (toF a) (toF a')) := by
  obtain ⟨A, h1, h2⟩ := exists_reduced ho (recState_posSemidef C hρ F r)
  exact ⟨A, h1, fun a a' => (outValI_eq_trace_recState C ho ρ F r a a').trans (h2 _)⟩

end Output

end MTower
