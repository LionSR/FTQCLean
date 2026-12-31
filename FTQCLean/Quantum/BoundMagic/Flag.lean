/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.Register

/-!
# The flag channel is a PPT Pauli channel

Kitzinger–Eisert–Kunjwal (arXiv:2611.34872) build their bound magic states with the *flag
channel* `F` on `n` qubits: it does nothing with probability `2^{-n}` and otherwise applies a
uniformly random Pauli operator from the set `P_flag` of Pauli operators with an even number
of `Y` factors that are neither of `X` type nor of `Z` type. For `n = 3` these are the 21
Pauli operators of the paper's equation for `P_flag` (main text), for general `n` there are
`(2^n - 1)(2^{n-1} - 1)` of them (End Matter, *Bound magic states for any odd qubit number*).

The paper asserts that the Pauli eigenvalues of `F` are `1` on the identity, `1/(2^{n-1} - 1)`
on `P_flag` and zero elsewhere. We prove what the PPT property needs: the eigenvalue vanishes
on every Pauli operator with an odd number of `Y` factors. Hence `F` commutes with the
transposition in the strong sense `F(Xᵀ) = F(X)`, so `T ∘ F = F` is completely positive.

The proof is a character-sum computation: with `χ_a(v) = (-1)^{[v, a]}`,
`∑_v χ_a(v) = 4^n [a = 0]`, `∑_v (-1)^{z·x} χ_a(v) = 2^n θ_a`, and the sums over the `X`-type
and `Z`-type operators are `2^n [z_a = 0]` and `2^n [x_a = 0]`.

## Main definitions

* `BoundMagic.flagInd`: the indicator of `P_flag`.
* `BoundMagic.flagRates`: the error rates of the flag channel.

## Main statements

* `BoundMagic.pauli_mul_pauli_mul_pauli`: `σ_v σ_a σ_v = (-1)^{[v, a]} σ_a`.
* `BoundMagic.pauliChannel_pauli`: Pauli matrices are eigenvectors of Pauli channels.
* `BoundMagic.isPPTPauli_flagRates`: the flag channel is a PPT Pauli channel, on any number
  `n ≥ 2` of qubits.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Conjugating Pauli matrices -/

/-- The character `χ_a(v) = (-1)^{[v, a]}` of the symplectic form. -/
noncomputable def chi (v a : Symp ι F2) : ℂ := (-1) ^ (Symp.form v a).val

/-- `σ_v σ_a σ_v = (-1)^{[v, a]} σ_a`. -/
theorem pauli_mul_pauli_mul_pauli (v a : Symp ι F2) :
    pauli v * pauli a * pauli v = chi v a • pauli a := by
  rcases F2.eq_zero_or_eq_one (Symp.form v a) with h | h
  · have hc : pauli v * pauli a = pauli a * pauli v := by
      rw [pauli, pauli, Pauli.toMatrix_mul_eq_iff, Pauli.toSymp_herm, Pauli.toSymp_herm, h]
    rw [hc, Matrix.mul_assoc, pauli_mul_self, Matrix.mul_one, chi, h]
    simp
  · have hc : pauli v * pauli a = -(pauli a * pauli v) := by
      rw [pauli, pauli, Pauli.toMatrix_mul_eq_neg_iff, Pauli.toSymp_herm, Pauli.toSymp_herm, h]
    rw [hc, Matrix.neg_mul, Matrix.mul_assoc, pauli_mul_self, Matrix.mul_one, chi, h]
    simp [show (1 : F2).val = 1 from rfl]

/-- The Pauli eigenvalue `λ_a = ∑_v p_v (-1)^{[v, a]}` of the Pauli channel with rates `p`. -/
noncomputable def eigenvalue (p : Symp ι F2 → ℝ) (a : Symp ι F2) : ℂ :=
  ∑ v, (p v : ℂ) * chi v a

/-- Pauli matrices are eigenvectors of Pauli channels: `E_p(σ_a) = λ_a σ_a`. -/
theorem pauliChannel_pauli (p : Symp ι F2 → ℝ) (a : Symp ι F2) :
    pauliChannel p (pauli a) = eigenvalue p a • pauli a := by
  simp only [pauliChannel, pauli_mul_pauli_mul_pauli, smul_smul, eigenvalue, Finset.sum_smul]

/-- A Pauli channel with nonnegative rates is completely positive. -/
theorem isKraus_pauliChannel {p : Symp ι F2 → ℝ} (hp : ∀ v, 0 ≤ p v) :
    IsKraus (pauliChannel p) := by
  refine IsKraus.of_fintype (fun v => ((Real.sqrt (p v) : ℝ) : ℂ) • pauli v) fun X => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [conjTranspose_smul, conjTranspose_pauli, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hp v)]

/-- If the Pauli eigenvalues of `E` vanish on every Pauli operator with an odd number of `Y`
factors, then `E(Xᵀ) = E(X)`. -/
theorem pauliChannel_transpose_of_eigenvalue (p : Symp ι F2 → ℝ)
    (h : ∀ a, theta a = -1 → eigenvalue p a = 0) (X : QubitOp ι) :
    pauliChannel p Xᵀ = pauliChannel p X := by
  conv_lhs => rw [Pauli.eq_sum_trace_smul_toMatrix_herm X]
  conv_rhs => rw [Pauli.eq_sum_trace_smul_toMatrix_herm X]
  simp only [transpose_sum, transpose_smul, pauliChannel_sum, pauliChannel_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ • pauliChannel p (pauli a)ᵀ = _ • pauliChannel p (pauli a)
  rw [transpose_pauli, pauliChannel_smul]
  simp only [pauliChannel_pauli, smul_smul]
  congr 1
  have : theta a = 1 ∨ theta a = -1 := by
    unfold theta
    rcases F2.eq_zero_or_eq_one (Symp.z a ⬝ᵥ Symp.x a) with h' | h' <;> rw [h'] <;>
      simp [show (1 : F2).val = 1 from rfl]
  rcases this with h1 | h1
  · rw [h1, one_mul]
  · rw [h a h1]; ring

/-! ### Character sums -/

theorem neg_one_pow_val_sub (a b : F2) :
    ((-1 : ℂ) ^ (a - b).val) = (-1) ^ a.val * (-1) ^ b.val := by
  have : a - b = a + b := by revert a b; decide
  rw [this, F2.neg_one_pow_val_add]

omit [DecidableEq ι] in
theorem chi_mk (x z : ι → F2) (a : Symp ι F2) :
    chi (Symp.mk x z) a = (-1) ^ (z ⬝ᵥ Symp.x a).val * (-1) ^ (x ⬝ᵥ Symp.z a).val := by
  rw [chi, Symp.form_apply, Symp.x_mk, Symp.z_mk, neg_one_pow_val_sub]

/-- Splitting the sum `∑_v χ_a(v) g(v)` along `v = (x, z)`. -/
theorem sum_chi_mul {g : Symp ι F2 → ℂ} (a : Symp ι F2) :
    ∑ v, chi v a * g v = ∑ x : ι → F2, ∑ z : ι → F2,
      (-1) ^ (x ⬝ᵥ Symp.z a).val * ((-1) ^ (z ⬝ᵥ Symp.x a).val * g (Symp.mk x z)) := by
  rw [sum_symp]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  rw [chi_mk]; ring

/-- `∑_v χ_a(v) = 4^n [a = 0]`. -/
theorem sum_chi (a : Symp ι F2) :
    ∑ v, chi v a = if a = 0 then (2 : ℂ) ^ Fintype.card ι * 2 ^ Fintype.card ι else 0 := by
  have := sum_chi_mul (g := fun _ => 1) a
  simp only [mul_one] at this
  rw [this]
  simp only [← Finset.mul_sum, F2.sum_neg_one_pow_dotProduct, ← Finset.sum_mul]
  by_cases hx : Symp.x a = 0 <;> by_cases hz : Symp.z a = 0
  · simp [Symp.eq_zero_iff.2 ⟨hx, hz⟩]
  · have : a ≠ 0 := fun h => hz (by rw [h]; rfl)
    simp [hx, hz, this]
  · have : a ≠ 0 := fun h => hx (by rw [h]; rfl)
    simp [hx, hz, this]
  · have : a ≠ 0 := fun h => hx (by rw [h]; rfl)
    simp [hx, hz, this]

/-- `∑_v (-1)^{z · x} χ_a(v) = 2^n θ_a`. -/
theorem sum_theta_chi (a : Symp ι F2) :
    ∑ v, chi v a * theta v = (2 : ℂ) ^ Fintype.card ι * theta a := by
  rw [sum_chi_mul]
  have h : ∀ x : ι → F2, ∑ z : ι → F2,
      (-1 : ℂ) ^ (z ⬝ᵥ Symp.x a).val * theta (Symp.mk x z : Symp ι F2) =
      if x + Symp.x a = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
    intro x
    rw [← F2.sum_neg_one_pow_dotProduct (ι := ι) (x + Symp.x a)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [theta, Symp.x_mk, Symp.z_mk, ← F2.neg_one_pow_val_add, dotProduct_add, add_comm]
  simp only [← Finset.mul_sum, h, mul_ite, mul_zero]
  have hx : ∀ x : ι → F2, x + Symp.x a = 0 ↔ x = Symp.x a := by
    intro x; constructor
    · intro h'; funext i; have := congrFun h' i
      simp only [Pi.add_apply, Pi.zero_apply] at this
      revert this; generalize x i = b; generalize Symp.x a i = c; revert b c; decide
    · rintro rfl; funext i; simp [CharTwo.add_self_eq_zero]
  simp only [hx, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, theta]
  rw [dotProduct_comm]; ring

/-- `∑_{v of X type} χ_a(v) = 2^n [z_a = 0]`. -/
theorem sum_xType_chi (a : Symp ι F2) :
    ∑ x : ι → F2, chi (Symp.mk x 0) a =
      if Symp.z a = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  simp only [chi_mk, zero_dotProduct]
  simp [F2.sum_neg_one_pow_dotProduct]

/-- `∑_{v of Z type} χ_a(v) = 2^n [x_a = 0]`. -/
theorem sum_zType_chi (a : Symp ι F2) :
    ∑ z : ι → F2, chi (Symp.mk 0 z) a =
      if Symp.x a = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  simp only [chi_mk, zero_dotProduct]
  simp [F2.sum_neg_one_pow_dotProduct]

/-! ### The flag channel -/

/-- The indicator of `P_flag`: Pauli operators with an even number of `Y` factors that are
neither of `X` type (`z = 0`) nor of `Z` type (`x = 0`). -/
noncomputable def flagInd (v : Symp ι F2) : ℝ :=
  if Symp.z v ⬝ᵥ Symp.x v = 0 ∧ Symp.x v ≠ 0 ∧ Symp.z v ≠ 0 then 1 else 0

omit [DecidableEq ι] in
theorem theta_of_x_eq_zero {v : Symp ι F2} (h : Symp.x v = 0) : theta v = 1 := by
  simp [theta, h]

omit [DecidableEq ι] in
theorem theta_of_z_eq_zero {v : Symp ι F2} (h : Symp.z v = 0) : theta v = 1 := by
  simp [theta, h]

omit [DecidableEq ι] in
theorem theta_eq_neg_one_iff {v : Symp ι F2} : theta v = -1 ↔ Symp.z v ⬝ᵥ Symp.x v = 1 := by
  unfold theta
  rcases F2.eq_zero_or_eq_one (Symp.z v ⬝ᵥ Symp.x v) with h | h <;> rw [h] <;>
    norm_num [show (1 : F2).val = 1 from rfl]

omit [DecidableEq ι] in
/-- The indicator of `P_flag` in terms of `θ` and the indicators of the `X`-type and `Z`-type
operators and of the identity. -/
theorem flagInd_eq (v : Symp ι F2) :
    (flagInd v : ℂ) = (1 + theta v) / 2 - (if Symp.z v = 0 then 1 else 0) -
      (if Symp.x v = 0 then 1 else 0) + (if v = 0 then 1 else 0) := by
  by_cases hx : Symp.x v = 0 <;> by_cases hz : Symp.z v = 0
  · have : v = 0 := Symp.eq_zero_iff.2 ⟨hx, hz⟩
    subst this
    simp [flagInd, theta]
  · have : v ≠ 0 := fun h => hz (by rw [h]; rfl)
    simp [flagInd, hx, hz, this, theta_of_x_eq_zero hx]
  · have : v ≠ 0 := fun h => hx (by rw [h]; rfl)
    simp [flagInd, hx, hz, this, theta_of_z_eq_zero hz]
  · have : v ≠ 0 := fun h => hx (by rw [h]; rfl)
    rcases F2.eq_zero_or_eq_one (Symp.z v ⬝ᵥ Symp.x v) with h | h
    · have ht : theta v = 1 := by simp [theta, h]
      simp [flagInd, hx, hz, this, h, ht]
    · have ht : theta v = -1 := theta_eq_neg_one_iff.2 h
      simp [flagInd, hx, hz, this, h, ht]

/-- `∑_v [P_v ∈ P_flag] χ_a(v)`. -/
theorem sum_flagInd_chi (a : Symp ι F2) :
    ∑ v, (flagInd v : ℂ) * chi v a =
      ((if a = 0 then (2 : ℂ) ^ Fintype.card ι * 2 ^ Fintype.card ι else 0) +
        (2 : ℂ) ^ Fintype.card ι * theta a) / 2 -
      (if Symp.z a = 0 then (2 : ℂ) ^ Fintype.card ι else 0) -
      (if Symp.x a = 0 then (2 : ℂ) ^ Fintype.card ι else 0) + 1 := by
  have hX : ∑ v : Symp ι F2, (if Symp.z v = 0 then (1 : ℂ) else 0) * chi v a =
      ∑ x : ι → F2, chi (Symp.mk x 0) a := by
    rw [sum_symp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single 0] <;> simp (config := { contextual := true })
  have hZ : ∑ v : Symp ι F2, (if Symp.x v = 0 then (1 : ℂ) else 0) * chi v a =
      ∑ z : ι → F2, chi (Symp.mk 0 z) a := by
    rw [sum_symp, Finset.sum_eq_single 0]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  have hI : ∑ v : Symp ι F2, (if v = 0 then (1 : ℂ) else 0) * chi v a = 1 := by
    rw [Finset.sum_eq_single 0] <;> simp (config := { contextual := true }) [chi]
  have e : ∀ v, (flagInd v : ℂ) * chi v a = (chi v a + chi v a * theta v) / 2 -
      (if Symp.z v = 0 then (1 : ℂ) else 0) * chi v a -
      (if Symp.x v = 0 then (1 : ℂ) else 0) * chi v a +
      (if v = 0 then (1 : ℂ) else 0) * chi v a := by
    intro v; rw [flagInd_eq]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [hX, hZ, hI, sum_xType_chi, sum_zType_chi, sum_chi, sum_theta_chi]

variable (ι) in
/-- The error rates of the flag channel `F`: the identity with probability `2^{-n}`, and each
element of `P_flag` with probability `2^{-n} / (2^{n-1} - 1)`. Since `P_flag` has
`(2^n - 1)(2^{n-1} - 1)` elements (`sum_flagRates` checks the normalization), this is the
paper's channel that otherwise applies a uniformly random element of `P_flag`. -/
noncomputable def flagRates (v : Symp ι F2) : ℝ :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (if v = 0 then 1 else 0) +
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ / ((2 : ℝ) ^ (Fintype.card ι - 1) - 1) * flagInd v

/-- The Pauli eigenvalues of the flag channel. -/
theorem eigenvalue_flagRates (a : Symp ι F2) :
    eigenvalue (flagRates ι) a = ((2 : ℂ) ^ Fintype.card ι)⁻¹ +
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ / ((2 : ℂ) ^ (Fintype.card ι - 1) - 1) *
        ∑ v, (flagInd v : ℂ) * chi v a := by
  simp only [eigenvalue, flagRates]
  push_cast
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single 0] <;> simp (config := { contextual := true }) [chi]

variable (hn : 2 ≤ Fintype.card ι)
include hn

omit [DecidableEq ι] in
theorem two_pow_card_eq : (2 : ℂ) ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
  rw [← pow_succ']; congr 1; omega

omit [DecidableEq ι] in
theorem two_pow_pred_sub_one_ne_zero : (2 : ℂ) ^ (Fintype.card ι - 1) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ 2 ^ (Fintype.card ι - 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h : ((2 : ℝ) ^ (Fintype.card ι - 1) - 1 : ℝ) ≠ 0 := by linarith
  exact_mod_cast h

/-- The Pauli eigenvalues of the flag channel vanish on the Pauli operators with an odd number
of `Y` factors. -/
theorem eigenvalue_flagRates_of_theta (a : Symp ι F2) (ha : theta a = -1) :
    eigenvalue (flagRates ι) a = 0 := by
  have hdot := theta_eq_neg_one_iff.1 ha
  have hx : Symp.x a ≠ 0 := fun h => by rw [h, dotProduct_zero] at hdot; exact zero_ne_one hdot
  have hz : Symp.z a ≠ 0 := fun h => by rw [h, zero_dotProduct] at hdot; exact zero_ne_one hdot
  have ha0 : a ≠ 0 := fun h => hx (by rw [h]; rfl)
  rw [eigenvalue_flagRates, sum_flagInd_chi]
  simp only [ha0, hx, hz, ↓reduceIte, ha]
  have hD := two_pow_pred_sub_one_ne_zero hn
  rw [two_pow_card_eq hn]
  have h2 : (2 : ℂ) ^ (Fintype.card ι - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  ring

/-- The flag channel is trace preserving: `∑_v p_v = 1`. -/
theorem sum_flagRates : ∑ v, flagRates ι v = 1 := by
  have h : ((∑ v, flagRates ι v : ℝ) : ℂ) = eigenvalue (flagRates ι) 0 := by
    simp [eigenvalue, chi]
  have hD := two_pow_pred_sub_one_ne_zero hn
  have h2 : (2 : ℂ) ^ (Fintype.card ι - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [eigenvalue_flagRates, sum_flagInd_chi] at h
  simp only [↓reduceIte, theta, map_zero, dotProduct_zero, ZMod.val_zero, pow_zero] at h
  rw [two_pow_card_eq hn] at h
  have h1 : ((∑ v, flagRates ι v : ℝ) : ℂ) = 1 := by
    rw [h]; field_simp; ring
  exact_mod_cast h1

omit [DecidableEq ι] in
theorem flagRates_nonneg (v : Symp ι F2) : 0 ≤ flagRates ι v := by
  have hD : (0 : ℝ) < 2 ^ (Fintype.card ι - 1) - 1 := by
    have : (2 : ℝ) ≤ 2 ^ (Fintype.card ι - 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  unfold flagRates flagInd
  refine add_nonneg (mul_nonneg (by positivity) (by split_ifs <;> norm_num))
    (mul_nonneg (div_nonneg (by positivity) hD.le) (by split_ifs <;> norm_num))

/-- The flag channel commutes with the transposition in the strong sense `F(Xᵀ) = F(X)`. -/
theorem pauliChannel_flagRates_transpose (X : QubitOp ι) :
    pauliChannel (flagRates ι) Xᵀ = pauliChannel (flagRates ι) X :=
  pauliChannel_transpose_of_eigenvalue _ (eigenvalue_flagRates_of_theta hn) X

/-- The flag channel is a PPT Pauli channel on any number `n ≥ 2` of qubits: `T ∘ F = F` is
completely positive (arXiv:2611.34872, main text for `n = 3` and End Matter for odd `n`; the
paper's claim holds for every `n ≥ 2`). -/
theorem isPPTPauli_flagRates : IsPPTPauli (flagRates ι) where
  nonneg := flagRates_nonneg hn
  sum_eq_one := sum_flagRates hn
  ppt := by
    have : (fun X : QubitOp ι => (pauliChannel (flagRates ι) X)ᵀ) = pauliChannel (flagRates ι) :=
      funext fun X => by rw [transpose_pauliChannel, pauliChannel_flagRates_transpose hn]
    rw [this]
    exact isKraus_pauliChannel (flagRates_nonneg hn)

end BoundMagic
