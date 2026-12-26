/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.Flag
import Mathlib.NumberTheory.Real.Irrational

/-!
# An explicit bound magic state on every odd number of qubits

Kitzinger–Eisert–Kunjwal (arXiv:2611.34872), main text (*Bound magic exists for `n ≥ 3`
qubits*) and End Matter (*Details on the three-qubit example*, Proposition
`rho_b_nonstab`, and *Bound magic states for any odd qubit number*). With `|u⟩ = |0…0⟩`,
`|v⟩ = |+…+⟩`, `t = ⟨u|v⟩ = 2^{-n/2}` and `|φ_±⟩ ∝ |u⟩ ± |v⟩`, the state
`ρ_B = F(|φ_+⟩⟨φ_+|)` of the flag channel `F` lies in `B_n` (the flag channel is PPT) and, for
odd `n`, outside the stabilizer polytope `STAB_n`.

The proof of `ρ_B ∉ STAB_n` is the paper's: every Pauli operator in the support of `F`
satisfies `⟨φ_-|P|φ_+⟩ = 0`, so `⟨φ_-|ρ_B|φ_-⟩ = 0`, while `⟨φ_+|ρ_B|φ_+⟩ > 0`. For a pure
stabilizer state `s`, the numbers `4^n ⟨φ_∓|s|φ_∓⟩ (2 ∓ 2t)` are `C ∓ √(2^n) M` with Gaussian
integers `C` and `M`, because `2^n s` is a sum of signed Pauli matrices; since `√(2^n)` is
irrational for odd `n`, `⟨φ_-|s|φ_-⟩ = 0` forces `⟨φ_+|s|φ_+⟩ = 0`. A convex combination of
pure stabilizer states orthogonal to `φ_-` is then orthogonal to `φ_+`.

The vectors are left unnormalized (`ψ_± = |u⟩ ± |v⟩`), which changes nothing in the argument.

## Main definitions

* `BoundMagic.psiPlus`, `BoundMagic.psiMinus`: the vectors `|0…0⟩ ± |+…+⟩`.
* `BoundMagic.rhoB`: the state `F(|φ_+⟩⟨φ_+|)`.

## Main statements

* `BoundMagic.rhoB_mem_boundSet`: `ρ_B ∈ B_n` for every `n ≥ 2`.
* `BoundMagic.rhoB_not_mem_stabSet`: `ρ_B ∉ STAB_n` for every odd `n ≥ 3`.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Matrix elements -/

/-- The matrix element `⟨φ|X|ψ⟩`. -/
def braket (φ : (ι → F2) → ℂ) (X : Op ι) (ψ : (ι → F2) → ℂ) : ℂ := star φ ⬝ᵥ (X *ᵥ ψ)


theorem braket_vecMulVec (φ a : (ι → F2) → ℂ) :
    braket φ (vecMulVec a (star a)) φ = (star φ ⬝ᵥ a) * star (star φ ⬝ᵥ a) := by
  simp only [braket, dotProduct, mulVec, vecMulVec_apply, star_sum, star_mul', star_star,
    Pi.star_apply]
  rw [Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring


/-- `⟨φ|A |ψ⟩⟨ψ| A†|φ⟩ = |⟨φ|A|ψ⟩|²`. -/
theorem braket_conj_vecMulVec (φ ψ : (ι → F2) → ℂ) (A : Op ι) :
    braket φ (A * vecMulVec ψ (star ψ) * Aᴴ) φ = braket φ A ψ * star (braket φ A ψ) := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_conjTranspose, star_star, braket_vecMulVec]
  rfl

theorem braket_add_left (φ φ' : (ι → F2) → ℂ) (X : Op ι) (ψ : (ι → F2) → ℂ) :
    braket (φ + φ') X ψ = braket φ X ψ + braket φ' X ψ := by
  simp [braket, add_dotProduct]

theorem braket_sub_left (φ φ' : (ι → F2) → ℂ) (X : Op ι) (ψ : (ι → F2) → ℂ) :
    braket (φ - φ') X ψ = braket φ X ψ - braket φ' X ψ := by
  simp [braket, sub_dotProduct]

theorem braket_add_right (φ : (ι → F2) → ℂ) (X : Op ι) (ψ ψ' : (ι → F2) → ℂ) :
    braket φ X (ψ + ψ') = braket φ X ψ + braket φ X ψ' := by
  simp [braket, mulVec_add, dotProduct_add]

theorem braket_sub_right (φ : (ι → F2) → ℂ) (X : Op ι) (ψ ψ' : (ι → F2) → ℂ) :
    braket φ X (ψ - ψ') = braket φ X ψ - braket φ X ψ' := by
  simp [braket, mulVec_sub, dotProduct_sub]

theorem braket_smul (φ : (ι → F2) → ℂ) (c : ℂ) (X : Op ι) (ψ : (ι → F2) → ℂ) :
    braket φ (c • X) ψ = c * braket φ X ψ := by
  simp [braket, smul_mulVec, dotProduct_smul]

theorem braket_sum {α : Type*} (φ : (ι → F2) → ℂ) (s : Finset α) (X : α → Op ι)
    (ψ : (ι → F2) → ℂ) : braket φ (∑ a ∈ s, X a) ψ = ∑ a ∈ s, braket φ (X a) ψ := by
  simp [braket, sum_mulVec, dotProduct_sum]

/-! ### The vectors `|0…0⟩` and `|+…+⟩` -/

variable (ι) in
/-- `√(2^n)`. -/
noncomputable def sqrtDim : ℝ := Real.sqrt (2 ^ Fintype.card ι)

omit [DecidableEq ι] in
theorem sqrtDim_pos : 0 < sqrtDim ι := Real.sqrt_pos.2 (by positivity)

omit [DecidableEq ι] in
theorem sqrtDim_sq : sqrtDim ι * sqrtDim ι = 2 ^ Fintype.card ι :=
  Real.mul_self_sqrt (by positivity)

variable (ι) in
/-- `t = ⟨0…0|+…+⟩ = 2^{-n/2}`. -/
noncomputable def overlapT : ℝ := (sqrtDim ι)⁻¹

omit [DecidableEq ι] in
theorem overlapT_sq_mul : (overlapT ι : ℂ) * overlapT ι * 2 ^ Fintype.card ι = 1 := by
  have h := sqrtDim_sq (ι := ι)
  have hr := (sqrtDim_pos (ι := ι)).ne'
  rw [overlapT]
  have : ((sqrtDim ι)⁻¹ * (sqrtDim ι)⁻¹ * 2 ^ Fintype.card ι : ℝ) = 1 := by
    rw [← h]; field_simp
  exact_mod_cast this

variable (ι) in
/-- `|0…0⟩`. -/
noncomputable def ketZero : (ι → F2) → ℂ := Pi.single 0 1

variable (ι) in
/-- `|+…+⟩ = t ∑_s |s⟩`. -/
noncomputable def ketPlus : (ι → F2) → ℂ := fun _ => (overlapT ι : ℂ)

variable (ι) in
/-- `|0…0⟩ + |+…+⟩`. -/
noncomputable def psiPlus : (ι → F2) → ℂ := ketZero ι + ketPlus ι

variable (ι) in
/-- `|0…0⟩ - |+…+⟩`. -/
noncomputable def psiMinus : (ι → F2) → ℂ := ketZero ι - ketPlus ι

theorem braket_zero_zero (X : Op ι) : braket (ketZero ι) X (ketZero ι) = X 0 0 := by
  simp [braket, ketZero, mulVec, dotProduct, Pi.single_apply]

theorem braket_zero_plus (X : Op ι) :
    braket (ketZero ι) X (ketPlus ι) = overlapT ι * ∑ b, X 0 b := by
  simp [braket, ketZero, ketPlus, mulVec, dotProduct, Pi.single_apply, Finset.mul_sum, mul_comm]

theorem braket_plus_zero (X : Op ι) :
    braket (ketPlus ι) X (ketZero ι) = overlapT ι * ∑ a, X a 0 := by
  simp [braket, ketZero, ketPlus, mulVec, dotProduct, Pi.single_apply, Finset.mul_sum]

theorem braket_plus_plus (X : Op ι) :
    braket (ketPlus ι) X (ketPlus ι) = overlapT ι * overlapT ι * ∑ a, ∑ b, X a b := by
  simp only [braket, dotProduct, Pi.star_apply, ketPlus, RCLike.star_def, Complex.conj_ofReal,
    mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- `⟨ψ_∓|X|ψ_∓⟩ = X₀₀ ∓ t (∑_b X₀b + ∑_a Xₐ₀) + t² ∑ X`. -/
theorem braket_psiMinus (X : Op ι) :
    braket (psiMinus ι) X (psiMinus ι) = X 0 0 - overlapT ι * (∑ b, X 0 b + ∑ a, X a 0) +
      overlapT ι * overlapT ι * ∑ a, ∑ b, X a b := by
  simp only [psiMinus, braket_sub_left, braket_sub_right, braket_zero_zero, braket_zero_plus,
    braket_plus_zero, braket_plus_plus]
  ring

theorem braket_psiPlus (X : Op ι) :
    braket (psiPlus ι) X (psiPlus ι) = X 0 0 + overlapT ι * (∑ b, X 0 b + ∑ a, X a 0) +
      overlapT ι * overlapT ι * ∑ a, ∑ b, X a b := by
  simp only [psiPlus, braket_add_left, braket_add_right, braket_zero_zero, braket_zero_plus,
    braket_plus_zero, braket_plus_plus]
  ring

theorem braket_psiMinus_psiPlus (X : Op ι) :
    braket (psiMinus ι) X (psiPlus ι) = X 0 0 + overlapT ι * (∑ b, X 0 b - ∑ a, X a 0) -
      overlapT ι * overlapT ι * ∑ a, ∑ b, X a b := by
  simp only [psiMinus, psiPlus, braket_sub_left, braket_add_right, braket_zero_zero,
    braket_zero_plus, braket_plus_zero, braket_plus_plus]
  ring

/-! ### Matrix elements of Pauli matrices -/

theorem ite_pos' {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Type*} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

omit [Fintype ι] [DecidableEq ι] in
theorem self_add_F2 (x : ι → F2) : x + x = 0 := by
  funext i; simp [CharTwo.add_self_eq_zero]

/-- The phase `i^(#Y)` of `σ_v`. -/
noncomputable def phaseY (v : Symp ι F2) : ℂ := Complex.I ^ ((Pauli.numY v : ℕ) : ZMod 4).val

theorem pauli_zero_zero (v : Symp ι F2) :
    pauli v 0 0 = if Symp.x v = 0 then phaseY v else 0 := by
  rw [pauli_apply]
  by_cases h : Symp.x v = 0
  · simp [h, phaseY]
  · rw [ite_neg' (fun h' => h (by rw [zero_add] at h'; exact h'.symm)), ite_neg' h]

theorem sum_pauli_row (v : Symp ι F2) :
    ∑ b, pauli v 0 b = phaseY v * (-1) ^ (Symp.z v ⬝ᵥ Symp.x v).val := by
  rw [Finset.sum_eq_single (Symp.x v)]
  · rw [pauli_apply, ite_pos' (self_add_F2 _).symm, phaseY]
  · intro b _ hb
    rw [pauli_apply, ite_neg']
    intro h; apply hb; rw [eq_add_comm, zero_add] at h; exact h
  · simp

theorem sum_pauli_col (v : Symp ι F2) : ∑ a, pauli v a 0 = phaseY v := by
  rw [Finset.sum_eq_single (Symp.x v)]
  · rw [pauli_apply, ite_pos' (zero_add _).symm, phaseY]; simp
  · intro a _ ha
    rw [pauli_apply, ite_neg']
    intro h; exact ha (by rw [h, zero_add])
  · simp

theorem sum_pauli_all (v : Symp ι F2) :
    ∑ a, ∑ b, pauli v a b = if Symp.z v = 0 then phaseY v * 2 ^ Fintype.card ι else 0 := by
  refine Finset.sum_comm.trans ?_
  have h : ∀ b, ∑ a, pauli v a b = phaseY v * (-1) ^ (Symp.z v ⬝ᵥ b).val := by
    intro b
    rw [Finset.sum_eq_single (b + Symp.x v)]
    · rw [pauli_apply, ite_pos' rfl, phaseY]
    · intro a _ ha; rw [pauli_apply, ite_neg' ha]
    · simp
  simp only [h, ← Finset.mul_sum]
  have h2 : ∑ b : ι → F2, (-1 : ℂ) ^ (Symp.z v ⬝ᵥ b).val =
      ∑ b : ι → F2, (-1 : ℂ) ^ (b ⬝ᵥ Symp.z v).val :=
    Finset.sum_congr rfl fun b _ => by rw [dotProduct_comm]
  rw [h2, sum_neg_one_pow_dotProduct]
  split_ifs <;> simp

omit [DecidableEq ι] in
theorem numY_zero : Pauli.numY (0 : Symp ι F2) = 0 := by simp [Pauli.numY]

/-- Every Pauli operator in the support of the flag channel satisfies
`⟨ψ_-|σ_v|ψ_+⟩ = 0` (the paper's proof of Proposition `rho_b_nonstab`). -/
theorem braket_psiMinus_pauli_psiPlus {v : Symp ι F2} (hv : v = 0 ∨ flagInd v = 1) :
    braket (psiMinus ι) (pauli v) (psiPlus ι) = 0 := by
  rw [braket_psiMinus_psiPlus, pauli_zero_zero, sum_pauli_row, sum_pauli_col, sum_pauli_all]
  rcases hv with rfl | hv
  · simp only [map_zero, dotProduct_zero, ZMod.val_zero, pow_zero, mul_one, ite_true, phaseY,
      numY_zero, Nat.cast_zero]
    have := overlapT_sq_mul (ι := ι)
    simp only [one_mul, sub_self, mul_zero, add_zero]
    linear_combination -this
  · have hf : Symp.z v ⬝ᵥ Symp.x v = 0 ∧ Symp.x v ≠ 0 ∧ Symp.z v ≠ 0 := by
      by_contra h; simp [flagInd, h] at hv
    rw [ite_neg' hf.2.1, ite_neg' hf.2.2, hf.1]
    simp

theorem pauli_zero : pauli (0 : Symp ι F2) = 1 := by
  rw [pauli, show Pauli.herm (0 : Symp ι F2) = 1 from
    GenPauli.ext rfl rfl (by simp [Pauli.herm_phase, numY_zero]), map_one]

/-! ### The state `ρ_B` -/

omit [DecidableEq ι] in
theorem overlapT_pos : 0 < overlapT ι := inv_pos.2 sqrtDim_pos

variable (ι) in
/-- `|φ_+⟩⟨φ_+|` with `φ_+ = ψ_+ / ‖ψ_+‖`, `‖ψ_+‖² = 2 + 2t`. -/
noncomputable def omegaB : Op ι :=
  (((2 + 2 * overlapT ι)⁻¹ : ℝ) : ℂ) • vecMulVec (psiPlus ι) (star (psiPlus ι))

theorem braket_one_psiPlus : braket (psiPlus ι) 1 (psiPlus ι) = 2 + 2 * overlapT ι := by
  rw [braket_psiPlus]
  have h := overlapT_sq_mul (ι := ι)
  have h1 : ∀ a : ι → F2, ∑ b, (1 : Op ι) a b = 1 := fun a => by
    rw [Finset.sum_eq_single a] <;> simp (config := { contextual := true }) [eq_comm]
  have h2 : ∑ a : ι → F2, (1 : Op ι) a 0 = 1 := by
    rw [Finset.sum_eq_single 0] <;> simp (config := { contextual := true })
  have h00 : (1 : Op ι) 0 0 = 1 := Matrix.one_apply_eq 0
  rw [h00, h1, h2]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
    mul_one]
  push_cast
  linear_combination h

theorem isState_omegaB : IsState (omegaB ι) := by
  have ht := overlapT_pos (ι := ι)
  refine ⟨(posSemidef_vecMulVec_self_star _).smul (by exact_mod_cast (by positivity :
    (0 : ℝ) ≤ (2 + 2 * overlapT ι)⁻¹)), ?_⟩
  have htr : (vecMulVec (psiPlus ι) (star (psiPlus ι))).trace =
      braket (psiPlus ι) 1 (psiPlus ι) := by
    simp [Matrix.trace, braket, vecMulVec_apply, dotProduct, mul_comm]
  rw [omegaB, trace_smul, htr, braket_one_psiPlus, smul_eq_mul]
  have : (2 + 2 * (overlapT ι : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (2 + 2 * overlapT ι) ≠ 0)
  push_cast
  field_simp

variable (ι) in
/-- The bound magic state `ρ_B = F(|φ_+⟩⟨φ_+|)` of arXiv:2611.34872. -/
noncomputable def rhoB : Op ι := pauliChannel (flagRates ι) (omegaB ι)

/-- `ρ_B ∈ B_n` for every `n ≥ 2` (arXiv:2611.34872: "holds by construction"). -/
theorem rhoB_mem_boundSet (hn : 2 ≤ Fintype.card ι) : rhoB ι ∈ boundSet ι :=
  subset_boundSet ⟨_, _, isPPTPauli_flagRates hn, isState_omegaB, rfl⟩

/-- `⟨φ|ρ_B|φ⟩ = ∑_v p_v |⟨φ|σ_v|φ_+⟩|²`, as a real number. -/
theorem braket_rhoB (φ : (ι → F2) → ℂ) :
    braket φ (rhoB ι) φ = ((∑ v, flagRates ι v * (2 + 2 * overlapT ι)⁻¹ *
      Complex.normSq (braket φ (pauli v) (psiPlus ι)) : ℝ) : ℂ) := by
  rw [rhoB, pauliChannel, braket_sum]
  push_cast
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [braket_smul, omegaB, Matrix.mul_smul, Matrix.smul_mul, braket_smul]
  rw [show pauli v * vecMulVec (psiPlus ι) (star (psiPlus ι)) * pauli v =
    pauli v * vecMulVec (psiPlus ι) (star (psiPlus ι)) * (pauli v)ᴴ by rw [conjTranspose_pauli],
    braket_conj_vecMulVec, Complex.star_def, Complex.mul_conj]
  push_cast
  ring

omit [DecidableEq ι] in
theorem flagRates_support {v : Symp ι F2} (hv : flagRates ι v ≠ 0) : v = 0 ∨ flagInd v = 1 := by
  by_contra h
  push Not at h
  have : flagInd v = 0 := by unfold flagInd at h ⊢; split_ifs at h ⊢ <;> simp_all
  exact hv (by simp [flagRates, h.1, this])

/-- `⟨φ_-|ρ_B|φ_-⟩ = 0`. -/
theorem braket_psiMinus_rhoB : braket (psiMinus ι) (rhoB ι) (psiMinus ι) = 0 := by
  rw [braket_rhoB]
  norm_cast
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv : flagRates ι v = 0
  · simp [hv]
  · rw [braket_psiMinus_pauli_psiPlus (flagRates_support hv)]; simp

/-- `⟨φ_+|ρ_B|φ_+⟩ > 0`: the identity term of the flag channel alone contributes. -/
theorem re_braket_psiPlus_rhoB (hn : 2 ≤ Fintype.card ι) :
    0 < (braket (psiPlus ι) (rhoB ι) (psiPlus ι)).re := by
  rw [braket_rhoB, Complex.ofReal_re]
  have ht := overlapT_pos (ι := ι)
  have hterm : ∀ v, 0 ≤ flagRates ι v * (2 + 2 * overlapT ι)⁻¹ *
      Complex.normSq (braket (psiPlus ι) (pauli v) (psiPlus ι)) := fun v =>
    mul_nonneg (mul_nonneg (flagRates_nonneg hn v) (by positivity)) (Complex.normSq_nonneg _)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun v _ => hterm v) (Finset.mem_univ 0))
  rw [pauli_zero, braket_one_psiPlus]
  have h0 : flagRates ι 0 = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
    simp [flagRates, flagInd]
  rw [h0]
  have : Complex.normSq (2 + 2 * (overlapT ι : ℂ)) = (2 + 2 * overlapT ι) ^ 2 := by
    rw [show (2 + 2 * (overlapT ι : ℂ)) = ((2 + 2 * overlapT ι : ℝ) : ℂ) by push_cast; rfl,
      Complex.normSq_ofReal]; ring
  rw [this]
  positivity

/-! ### Gaussian integers -/

/-- `z` is a Gaussian integer `m + n i`. -/
def IsGI (z : ℂ) : Prop := ∃ m n : ℤ, z = m + n * Complex.I

theorem isGI_zero : IsGI 0 := ⟨0, 0, by simp⟩

theorem isGI_one : IsGI 1 := ⟨1, 0, by simp⟩

theorem IsGI.add {z w : ℂ} (hz : IsGI z) (hw : IsGI w) : IsGI (z + w) := by
  obtain ⟨a, b, rfl⟩ := hz; obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a + c, b + d, by push_cast; ring⟩

theorem IsGI.neg {z : ℂ} (hz : IsGI z) : IsGI (-z) := by
  obtain ⟨a, b, rfl⟩ := hz
  exact ⟨-a, -b, by push_cast; ring⟩

theorem IsGI.mul {z w : ℂ} (hz : IsGI z) (hw : IsGI w) : IsGI (z * w) := by
  obtain ⟨a, b, rfl⟩ := hz; obtain ⟨c, d, rfl⟩ := hw
  refine ⟨a * c - b * d, a * d + b * c, ?_⟩
  push_cast
  linear_combination (↑b * ↑d : ℂ) * Complex.I_sq

theorem IsGI.sum {α : Type*} (s : Finset α) {f : α → ℂ} (hf : ∀ a ∈ s, IsGI (f a)) :
    IsGI (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isGI_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem isGI_I_pow (k : ℕ) : IsGI (Complex.I ^ k) := by
  induction k with
  | zero => simpa using isGI_one
  | succ k ih => rw [pow_succ]; exact ih.mul ⟨0, 1, by simp⟩

theorem isGI_neg_one_pow (k : ℕ) : IsGI ((-1 : ℂ) ^ k) := by
  induction k with
  | zero => simpa using isGI_one
  | succ k ih => rw [pow_succ]; exact ih.mul ⟨-1, 0, by simp⟩

theorem isGI_pauli_apply (v : Symp ι F2) (a b : ι → F2) : IsGI (pauli v a b) := by
  rw [pauli_apply]
  split_ifs
  · exact (isGI_I_pow _).mul (isGI_neg_one_pow _)
  · exact isGI_zero

/-- If `C - r M = 0` for Gaussian integers `C`, `M` and an irrational real `r`, then
`M = 0` and `C = 0`. -/
theorem IsGI.eq_zero_of_sub_mul {C M : ℂ} {r : ℝ} (hC : IsGI C) (hM : IsGI M)
    (hr : Irrational r) (h : C - r * M = 0) : C = 0 ∧ M = 0 := by
  obtain ⟨a, b, rfl⟩ := hC; obtain ⟨c, d, rfl⟩ := hM
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  have hc : c = 0 := by
    by_contra hc
    exact hr.ne_rational a c (by field_simp; linarith)
  have hd : d = 0 := by
    by_contra hd
    exact hr.ne_rational b d (by field_simp; linarith)
  subst hc hd
  simp at hre him
  simp [hre, him]

/-! ### Pure stabilizer states have Gaussian-integer entries up to `2^{-n}` -/

/-- `2^n |0…0⟩⟨0…0| = ∑_z Z^z`. -/
theorem two_pow_smul_zeroState :
    ((2 : ℂ) ^ Fintype.card ι) • zeroState ι = ∑ z : ι → F2, pauli (Symp.mk 0 z) := by
  simp only [pauli_of_x_eq_zero]
  ext a b
  rw [Matrix.sum_apply, Matrix.smul_apply, zeroState, Matrix.single_apply]
  simp only [diagonal_apply]
  by_cases h : a = b
  · subst h
    rw [Finset.sum_congr rfl fun z _ => ite_pos' rfl _ _]
    have : ∑ z : ι → F2, (-1 : ℂ) ^ (z ⬝ᵥ a).val = if a = 0 then 2 ^ Fintype.card ι else 0 :=
      sum_neg_one_pow_dotProduct a
    rw [this]
    by_cases ha : a = 0 <;> simp [ha, eq_comm]
  · simp only [eq_comm, smul_eq_mul, mul_ite, mul_one, mul_zero, h, ↓reduceIte,
      Finset.sum_const_zero, right_eq_ite_iff, and_imp]
    intro h1 h2; exact absurd (h1.trans h2.symm) h

/-- For a pure stabilizer state `s`, every entry of `2^n s` is a Gaussian integer. -/
theorem isGI_of_mem_pureStab {s : Op ι} (hs : s ∈ pureStab ι) (a b : ι → F2) :
    IsGI ((((2 : ℂ) ^ Fintype.card ι) • s) a b) := by
  obtain ⟨U, hU, rfl⟩ := hs
  have e : ((2 : ℂ) ^ Fintype.card ι) • (U * zeroState ι * Uᴴ) =
      ∑ z : ι → F2, U * pauli (Symp.mk 0 z) * Uᴴ := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, two_pow_smul_zeroState, Matrix.mul_sum,
      Matrix.sum_mul]
  rw [e, Matrix.sum_apply]
  refine IsGI.sum _ fun z _ => ?_
  obtain ⟨w, h | h⟩ := hU.conj_pauli (Symp.mk 0 z) <;> rw [h]
  · exact isGI_pauli_apply _ a b
  · exact (isGI_pauli_apply _ a b).neg

/-! ### `ρ_B` is not a stabilizer mixture for odd `n` -/

omit [DecidableEq ι] in
/-- For odd `n`, `√(2^n)` is irrational. -/
theorem irrational_sqrtDim (hodd : Odd (Fintype.card ι)) : Irrational (sqrtDim ι) := by
  obtain ⟨k, hk⟩ := hodd
  have h : sqrtDim ι = ((2 ^ k : ℕ) : ℝ) * √2 := by
    rw [sqrtDim, hk, pow_succ, pow_mul, show ((2 : ℝ) ^ 2) ^ k = ((2 : ℝ) ^ k) ^ 2 by
      rw [← pow_mul, ← pow_mul, mul_comm],
      Real.sqrt_mul' _ (by norm_num), Real.sqrt_sq (by positivity)]
    push_cast; ring
  rw [h]
  exact irrational_sqrt_two.natCast_mul (by positivity)

/-- If every entry of `2^n X` is a Gaussian integer and `√(2^n)` is irrational, then
`⟨ψ_-|X|ψ_-⟩ = 0` implies `⟨ψ_+|X|ψ_+⟩ = 0`. -/
theorem braket_psiPlus_eq_zero (hr : Irrational (sqrtDim ι)) {X : Op ι}
    (hX : ∀ a b, IsGI ((((2 : ℂ) ^ Fintype.card ι) • X) a b))
    (h : braket (psiMinus ι) X (psiMinus ι) = 0) : braket (psiPlus ι) X (psiPlus ι) = 0 := by
  set D : ℂ := (2 : ℂ) ^ Fintype.card ι with hD
  have hY : ∀ a b, IsGI (D * X a b) := fun a b => by simpa using hX a b
  have hDGI : IsGI D := ⟨2 ^ Fintype.card ι, 0, by simp [hD]⟩
  set C : ℂ := D * (D * X 0 0) + ∑ a, ∑ b, D * X a b
  set M : ℂ := ∑ b, D * X 0 b + ∑ a, D * X a 0
  have hC : IsGI C := (hDGI.mul (hY 0 0)).add
    (IsGI.sum _ fun a _ => IsGI.sum _ fun b _ => hY a b)
  have hM : IsGI M := (IsGI.sum _ fun b _ => hY 0 b).add (IsGI.sum _ fun a _ => hY a 0)
  have hr0 : (sqrtDim ι : ℂ) ≠ 0 := by exact_mod_cast (sqrtDim_pos (ι := ι)).ne'
  have hrr : (sqrtDim ι : ℂ) * sqrtDim ι = D := by
    rw [hD]; exact_mod_cast sqrtDim_sq (ι := ι)
  have ht : (overlapT ι : ℂ) = (sqrtDim ι : ℂ)⁻¹ := by simp [overlapT]
  have hD0 : D ≠ 0 := pow_ne_zero _ two_ne_zero
  have em : D * D * braket (psiMinus ι) X (psiMinus ι) = C - sqrtDim ι * M := by
    rw [braket_psiMinus]
    simp only [C, M, ← Finset.mul_sum, ht, ← hrr]
    field_simp
    ring
  have ep : D * D * braket (psiPlus ι) X (psiPlus ι) = C + sqrtDim ι * M := by
    rw [braket_psiPlus]
    simp only [C, M, ← Finset.mul_sum, ht, ← hrr]
    field_simp
    ring
  rw [h, mul_zero] at em
  obtain ⟨hC0, hM0⟩ := hC.eq_zero_of_sub_mul hM hr em.symm
  have : D * D * braket (psiPlus ι) X (psiPlus ι) = 0 := by rw [ep, hC0, hM0]; ring
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hD0 hD0)

/-- **The bound magic state** (arXiv:2611.34872, Proposition `rho_b_nonstab` for `n = 3` and
End Matter for odd `n`): for every odd number `n ≥ 3` of qubits, `ρ_B ∈ B_n` but
`ρ_B ∉ STAB_n`. -/
theorem rhoB_not_mem_stabSet (hn : 3 ≤ Fintype.card ι) (hodd : Odd (Fintype.card ι)) :
    rhoB ι ∉ stabSet ι := by
  intro hmem
  rw [stabSet, convexHull_eq] at hmem
  obtain ⟨κ, T, w, z, hw0, hw1, hz, hc⟩ := hmem
  have hsum : rhoB ι = ∑ i ∈ T, (w i : ℂ) • z i := by
    rw [← hc, Finset.centerMass, hw1, inv_one, one_smul]
    exact Finset.sum_congr rfl fun i _ => (Complex.coe_smul _ _).symm
  have hb : ∀ φ, braket φ (rhoB ι) φ = ∑ i ∈ T, (w i : ℂ) * braket φ (z i) φ := fun φ => by
    rw [hsum, braket_sum]; simp only [braket_smul]
  have hpsd : ∀ i ∈ T, ∀ φ, 0 ≤ braket φ (z i) φ := fun i hi φ => by
    obtain ⟨U, hU, he⟩ := hz i hi
    rw [he]
    exact (isState_zeroState.1.mul_mul_conjTranspose_same U).dotProduct_mulVec_nonneg φ
  -- every component with positive weight is orthogonal to `ψ_-`, hence to `ψ_+`
  have hzero : ∀ i ∈ T, (w i : ℂ) * braket (psiPlus ι) (z i) (psiPlus ι) = 0 := by
    have h0 := braket_psiMinus_rhoB (ι := ι)
    rw [hb] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] at hre
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg (hw0 i hi) (Complex.nonneg_iff.1 (hpsd i hi _)).1).1 hre
    intro i hi
    rcases mul_eq_zero.1 (hterm i hi) with hw | hre'
    · simp [hw]
    · have hzi : braket (psiMinus ι) (z i) (psiMinus ι) = 0 :=
        Complex.ext hre' (Complex.nonneg_iff.1 (hpsd i hi _)).2.symm
      rw [braket_psiPlus_eq_zero (irrational_sqrtDim hodd) (isGI_of_mem_pureStab (hz i hi))
        hzi, mul_zero]
  have := re_braket_psiPlus_rhoB (ι := ι) (by omega)
  rw [hb, Finset.sum_eq_zero hzero] at this
  simp at this

end BoundMagic
