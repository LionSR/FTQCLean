/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PauliProductInjection

/-!
# Arbitrary-angle Pauli product rotations and the correction cascade

Litinski (arXiv:1808.02892v3, §5, "Clifford+φ") performs a rotation `P_φ = exp(−iφP)` of a
Pauli product `P` by consuming a resource state `|φ⟩ = (|0⟩ + e^{2iφ}|1⟩)/√2`. With probability
`1/2` the rotation `P_{−φ}` is performed instead; the correction is then `P_{2φ}`, consumed from
`|2φ⟩`, and if that fails the next correction is `P_{4φ}`, and so on. The probability that `n`
measurement steps are needed is `2^{−n}`, and on average two steps are needed.

The consumption is the one of `PauliProductInjection.piEight_injection` with the angle `π/8`
replaced by `φ`: measure `P ⊗ Z` on the data and the resource qubit, then the resource qubit in
the `X` basis. All statements hold for an arbitrary operator `P` with `P² = 1` on an arbitrary
finite register (and `Pᴴ = P` for the probabilities); a Hermitian Pauli product is the case of
interest.

## Main statements

* `phi_injection`: measuring `P ⊗ Z` (outcome `a`) and then `X` on the resource qubit
  (outcome `b`) maps `|ψ⟩|φ⟩` to `((−1)^{ab} e^{iφ}/2) · P^b P_{±φ}|ψ⟩ ⊗ |b_X⟩`, with the sign
  `+` for `a = 0` and `−` for `a = 1`.
* `phi_injection_prob`: every branch has probability `1/4`, so each outcome `a` has
  probability `1/2`.
* `failedRot_eq`: after `k` failed steps (angles `φ, 2φ, …, 2^{k−1}φ`, each performed with the
  opposite sign) the accumulated rotation is `P_{−(2^k−1)φ}`.
* `rot_two_pow_mul_failedRot`: a success at step `k` (angle `2^kφ`) leaves `P_φ`.
* `tsum_succ_mul_half_pow`: the expected number of steps, `∑_{n ≥ 1} n 2^{−n}`, is `2`.

The resource state is normalized here; the source writes it unnormalized.
-/

open Matrix OperatorQEC Kronecker PauliRotationCalculus

namespace PauliProductInjection

/-- The one-qubit Pauli matrices of `FTQCLean.FT.Universality`. -/
local notation "σX" => Universality.pauliX
local notation "σZ" => Universality.pauliZ

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The resource state `|φ⟩ = (|0⟩ + e^{2iφ}|1⟩)/√2` for a rotation by `φ` (Litinski,
arXiv:1808.02892v3, §5); `magicKet` is the case `φ = π/8`. -/
noncomputable def phiKet (φ : ℝ) : F2 → ℂ :=
  fun c ↦ ((√2 / 2 : ℝ) : ℂ) * Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) ^ c.val

private theorem F2_cases' (c : F2) : c = 0 ∨ c = 1 := F2.eq_zero_or_eq_one c

private theorem val_one' : (1 : F2).val = 1 := rfl

private theorem one_add_one' : (1 : F2) + 1 = 0 := rfl

private theorem ofReal_cos_eq' (x : ℝ) :
    ((Real.cos x : ℝ) : ℂ) =
      (Complex.exp ((x : ℂ) * Complex.I) + (Complex.exp ((x : ℂ) * Complex.I))⁻¹) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg, neg_mul]

private theorem I_mul_ofReal_sin_eq' (x : ℝ) :
    Complex.I * ((Real.sin x : ℝ) : ℂ) =
      (Complex.exp ((x : ℂ) * Complex.I) - (Complex.exp ((x : ℂ) * Complex.I))⁻¹) / 2 := by
  rw [Complex.ofReal_sin, Complex.sin, ← Complex.exp_neg, neg_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Consumption of `|φ⟩` for a Pauli product rotation** (Litinski, arXiv:1808.02892v3, §5,
with the measurement pattern of §2, Fig. 3). For an involution `P`, measuring `P ⊗ Z` on
`|ψ⟩ ⊗ |φ⟩` with outcome `(−1)^a`, then `X` on the resource qubit with outcome `(−1)^b`, leaves
`P^b P_{±φ}|ψ⟩ ⊗ |b_X⟩` times `(−1)^{ab} e^{iφ}/2`: the rotation `P_φ` for `a = 0` and `P_{−φ}`
for `a = 1`, up to the Pauli correction `P^b`. -/
theorem phi_injection (φ : ℝ) (P : Matrix n n ℂ) (hP : P * P = 1) (ψ : n → ℂ) (a b : F2) :
    eigProj (1 ⊗ₖ σX) b *ᵥ (eigProj (P ⊗ₖ σZ) a *ᵥ tensorVec ψ (phiKet φ)) =
      ((-1 : ℂ) ^ (a.val * b.val) * Complex.exp ((φ : ℂ) * Complex.I) / 2) •
        tensorVec ((P ^ b.val * rot (if a = 0 then φ else -φ) P) *ᵥ ψ) (xKet b) := by
  have hPP : ∀ v : n → ℂ, P *ᵥ (P *ᵥ v) = v := fun v ↦ by
    rw [mulVec_mulVec, hP, one_mulVec]
  set ζ := Complex.exp ((φ : ℂ) * Complex.I) with hζ
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hR1 : ∀ θ : ℝ, ∀ i, (P *ᵥ (rot θ P *ᵥ ψ)) i =
      (Real.cos θ : ℂ) * (P *ᵥ ψ) i - Complex.I * Real.sin θ * ψ i := by
    intro θ i
    simp only [rot, sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul, hPP,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hcos := ofReal_cos_eq' φ
  have hsin := I_mul_ofReal_sin_eq' φ
  have hcosn := ofReal_cos_eq' (-φ)
  have hsinn := I_mul_ofReal_sin_eq' (-φ)
  have hneg : Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) = ζ⁻¹ := by
    rw [hζ, ← Complex.exp_neg]; congr 1; push_cast; ring
  have h2 : Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) = ζ ^ 2 := by
    rw [hζ, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rw [hneg, inv_inv] at hcosn hsinn
  rw [← hζ] at hcos hsin
  rw [eigProj_kronecker_mulVec P σZ a, kronecker_mulVec_tensorVec,
    eigProj_kronecker_mulVec, mulVec_smul, mulVec_add, mulVec_smul, kronecker_mulVec_tensorVec,
    kronecker_mulVec_tensorVec, one_mulVec, one_mulVec]
  ext ⟨i, c⟩
  simp only [Pi.smul_apply, Pi.add_apply, tensorVec_apply, pauliX_mulVec, pauliZ_mulVec,
    smul_eq_mul, phiKet, xKet, h2]
  rcases F2_cases' a with rfl | rfl <;> rcases F2_cases' b with rfl | rfl <;>
    rcases F2_cases' c with rfl | rfl <;>
    simp only [val_one', one_add_one', zero_add, ZMod.val_zero, ↓reduceIte,
      show (1 : F2) ≠ 0 from by decide, pow_zero, pow_one, one_mul, mul_one, mul_zero,
      ← mulVec_mulVec, hR1, rot_mulVec_apply, hcos, hsin, hcosn, hsinn] <;>
    field_simp <;> ring

/-- **Each branch of the `φ` consumption has probability `1/4`** (Litinski,
arXiv:1808.02892v3, §5: "there is a 50% chance that a `P_{−φ}` rotation is performed instead"):
for a Hermitian involution `P`, the squared norm of every post-measurement vector is a quarter
of that of `|ψ⟩`, so each outcome `a` of the `P ⊗ Z` measurement has probability `1/2`. -/
theorem phi_injection_prob {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P) (φ : ℝ)
    (ψ : n → ℂ) (a b : F2) :
    let v := eigProj (1 ⊗ₖ σX) b *ᵥ (eigProj (P ⊗ₖ σZ) a *ᵥ tensorVec ψ (phiKet φ))
    star v ⬝ᵥ v = (1 / 4 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  intro v
  have hv : v = _ := phi_injection φ P hP ψ a b
  have hM : star ((P ^ b.val * rot (if a = 0 then φ else -φ) P) *ᵥ ψ) ⬝ᵥ
      ((P ^ b.val * rot (if a = 0 then φ else -φ) P) *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
    rcases F2_cases' b with rfl | rfl <;>
      simp only [val_one', ZMod.val_zero, pow_zero, pow_one, one_mul, ← mulVec_mulVec,
        star_rot_mulVec_dotProduct hP hPh, star_mulVec_dotProduct_self hP hPh]
  set z := (-1 : ℂ) ^ (a.val * b.val) * Complex.exp ((φ : ℂ) * Complex.I) with hzdef
  have hz : star z * z = 1 := by
    rw [hzdef, star_mul', show ∀ x y u w : ℂ, x * y * (u * w) = (x * u) * (y * w) from
      fun _ _ _ _ ↦ by ring, star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, one_mul,
      one_pow, one_mul, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_add_cancel, Complex.exp_zero]
  rw [hv, star_smul, smul_dotProduct, dotProduct_smul, star_tensorVec_dotProduct,
    star_xKet_dotProduct, mul_one, smul_eq_mul, smul_eq_mul, hM, star_div₀,
    show star (2 : ℂ) = 2 from by simp]
  linear_combination ((star ψ ⬝ᵥ ψ) / 4) * hz

/-! ### The correction cascade -/

/-- The rotation accumulated after `k` failed steps of the cascade: step `j` attempts `P_{2^jφ}`
and performs `P_{−2^jφ}` (Litinski, arXiv:1808.02892v3, §5). -/
noncomputable def failedRot (φ : ℝ) (P : Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => 1
  | k + 1 => rot (-(2 ^ k * φ)) P * failedRot φ P k

/-- After `k` failed steps the accumulated rotation is `P_{−(2^k − 1)φ}`. -/
theorem failedRot_eq {P : Matrix n n ℂ} (hP : P * P = 1) (φ : ℝ) (k : ℕ) :
    failedRot φ P k = rot (-((2 ^ k - 1) * φ)) P := by
  induction k with
  | zero => simp [failedRot, rot_zero]
  | succ k ih =>
    rw [failedRot, ih, rot_mul_rot hP]
    congr 1
    rw [pow_succ]
    ring

/-- **The correction cascade succeeds at every step** (Litinski, arXiv:1808.02892v3, §5): if the
first `k` steps fail and step `k` (angle `2^kφ`) succeeds, the data have undergone `P_φ`. -/
theorem rot_two_pow_mul_failedRot {P : Matrix n n ℂ} (hP : P * P = 1) (φ : ℝ) (k : ℕ) :
    rot (2 ^ k * φ) P * failedRot φ P k = rot φ P := by
  rw [failedRot_eq hP, rot_mul_rot hP]
  congr 1
  ring

/-- **The cascade needs two steps on average** (Litinski, arXiv:1808.02892v3, §5: "on average,
it takes `2 t_m`"): the number of steps is `n ≥ 1` with probability `2^{−n}`, and
`∑_{n ≥ 1} n 2^{−n} = 2`. -/
theorem tsum_succ_mul_half_pow :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1) = 2 := by
  have h1 : ∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k = 2 := by
    rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num [Real.norm_eq_abs, abs_of_pos])]
    norm_num
  have hs : Summable fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k :=
    (summable_pow_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) 1
      (by norm_num [Real.norm_eq_abs, abs_of_pos])).congr fun k ↦ by simp
  have h := hs.tsum_eq_zero_add
  rw [h1] at h
  simpa using h.symm

end PauliProductInjection
