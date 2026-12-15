/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MagicM
import FTQCLean.Quantum.Code.OperatorQEC

/-!
# The angle gadgets of Bravyi and Kitaev

Bravyi and Kitaev (§3) turn their two kinds of magic states into resource states
`|A_θ⟩ = (|0⟩ + e^{iθ}|1⟩)/√2` for the phase gate `Λ(e^{iθ})`, which is then teleported by a
`ZZ` measurement (`FT.Magic.zz_teleportation_zero`, `FT.Magic.zz_teleportation_one`):

* from the `H`-type state `|H⟩ = cos(π/8)|0⟩ + sin(π/8)|1⟩`, the Clifford `HK` gives
  `e^{iπ/8}|A_{−π/4}⟩` (`hadamard_sGate_hKet`);
* from two `T`-type states `|T⟩ = cos β|0⟩ + e^{iπ/4} sin β|1⟩`, `cos 2β = 1/√3`, measuring
  `Z ⊗ Z` gives the outcome `+1` with probability `2/3` (`zzPlus_tKet_prob`), the post-measurement
  state becomes `(cos γ|0⟩ + i sin γ|1⟩) ⊗ |0⟩` (up to the factor `√(2/3)`, `γ = π/12`) after an
  `XOR` of the first qubit into the second (`xor_zzPlus_tKet`), and the Hadamard gate turns it
  into `e^{iπ/12}|A_{−π/6}⟩` (`hadamard_gammaKet`).

Registers: one qubit is indexed by `F2`; two qubits by `F2 × F2`, product vectors being
`OperatorQEC.tensorVec`. `K` is the phase gate `FT.Magic.sGate = diag(1, i)` and `H` is
`Qubit.hadamard`; `FT.Magic.aState θ = |0⟩ + e^{iθ}|1⟩` is unnormalized, so BK's `|A_θ⟩` is
`(1/√2) aState θ`.

**Local fix (BK §3, the `T`-type gadget):** the paper writes
`H|Ψ₂⟩ = 2^{−1/2} e^{iγ}(|0⟩ + e^{−2iγ}|1⟩) = |A_{−π/6}⟩`; the last equality holds only up to
the global phase `e^{iγ}`, which is harmless. We state `e^{iπ/12}|A_{−π/6}⟩`. Documented in
`docs/paper-gaps/bravyi_kitaev_t_gadget_phase.tex`.

The random-walk part of BK §3 (repeating the `ZZ` gadget until the accumulated angle is `θ`, with
the tail `c N^{−1/2}`, exponential for `θ ∈ 2πℚ`) is not formalized here.

Source: S. Bravyi, A. Kitaev, *Universal quantum computation with ideal Clifford gates and noisy
ancillas*, PRA 71 (2005) 022316, arXiv:quant-ph/0403025v2, §3 (eqs. `H-state`, `T-state` and
the text after them).
-/

open Matrix OperatorQEC

namespace BravyiKitaevAngles

open FT.Magic

private theorem F2_cases (a : F2) : a = 0 ∨ a = 1 := F2.eq_zero_or_eq_one a

private theorem sum_F2 (f : F2 → ℂ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

private theorem val_one : (1 : F2).val = 1 := rfl

private theorem hadamard_mulVec (v : F2 → ℂ) (a : F2) :
    (Qubit.hadamard *ᵥ v) a = ((√2 : ℝ) : ℂ)⁻¹ * (v 0 + (-1 : ℂ) ^ a.val * v 1) := by
  simp only [Qubit.hadamard, mulVec, dotProduct, sum_F2]
  rcases F2_cases a with rfl | rfl <;> simp [val_one] <;> ring

private theorem exp_ofReal_mul_I (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-! ### The `H`-type gadget -/

/-- The magic state `|H⟩ = cos(π/8)|0⟩ + sin(π/8)|1⟩` (BK, arXiv:quant-ph/0403025v2, eq.
`H-state`). -/
noncomputable def hKet : F2 → ℂ := fun a ↦ if a = 0 then (Real.cos (Real.pi / 8) : ℂ)
  else (Real.sin (Real.pi / 8) : ℂ)

/-- **`HK|H⟩ = e^{iπ/8}|A_{−π/4}⟩`** (BK, arXiv:quant-ph/0403025v2, §3): with
`|A_θ⟩ = (1/√2)(|0⟩ + e^{iθ}|1⟩)`. -/
theorem hadamard_sGate_hKet :
    Qubit.hadamard *ᵥ (sGate *ᵥ hKet) =
      (Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) * ((√2 : ℝ) : ℂ)⁻¹) •
        aState (-(Real.pi / 4)) := by
  have hc2 : (Real.cos (Real.pi / 8) : ℂ) ^ 2 + (Real.sin (Real.pi / 8) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi / 8)
  have hexp : Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      ((Real.cos (Real.pi / 8) : ℂ) - (Real.sin (Real.pi / 8) : ℂ) * Complex.I) ^ 2 := by
    rw [show -((Real.pi / 4 : ℝ) : ℂ) * Complex.I =
        ((2 : ℕ) : ℂ) * (((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_natCast_mul, exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  ext a
  rw [hadamard_mulVec]
  simp only [sGate, mulVec_diagonal, hKet, Pi.smul_apply, smul_eq_mul, aState,
    Complex.ofReal_neg]
  rw [hexp]
  rcases F2_cases a with rfl | rfl
  · simp only [ZMod.val_zero, pow_zero, one_mul, mul_one, ite_true,
      show (1 : F2) ≠ 0 from by decide, ite_false, val_one, pow_one]
    rw [exp_ofReal_mul_I]
    ring
  · simp only [val_one, pow_one, ite_true, show (1 : F2) ≠ 0 from by decide, ite_false,
      ZMod.val_zero, pow_zero, one_mul]
    rw [exp_ofReal_mul_I]
    linear_combination (-(((√2 : ℝ) : ℂ)⁻¹ * ((Real.cos (Real.pi / 8) : ℂ) -
      (Real.sin (Real.pi / 8) : ℂ) * Complex.I))) * hc2 +
      (((√2 : ℝ) : ℂ)⁻¹ * (Real.cos (Real.pi / 8) : ℂ) * (Real.sin (Real.pi / 8) : ℂ) ^ 2 -
        ((√2 : ℝ) : ℂ)⁻¹ * Complex.I * (Real.sin (Real.pi / 8) : ℂ) ^ 3) * Complex.I_sq

/-! ### The `T`-type gadget -/

/-- The angle `β` of the `T`-type magic state: `cos 2β = 1/√3`. -/
noncomputable def beta : ℝ := Real.arccos (√3)⁻¹ / 2

/-- The magic state `|T⟩ = cos β|0⟩ + e^{iπ/4} sin β|1⟩` (BK, arXiv:quant-ph/0403025v2, eq.
`T-state`). -/
noncomputable def tKet : F2 → ℂ := fun a ↦ if a = 0 then (Real.cos beta : ℂ)
  else Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * (Real.sin beta : ℂ)

/-- The projection onto the `+1` eigenspace of `Z ⊗ Z`: keep the components with equal bits. -/
def zzPlus (v : F2 × F2 → ℂ) : F2 × F2 → ℂ := fun x ↦ if x.1 = x.2 then v x else 0

/-- The `XOR` (CNOT) of the first qubit into the second: `|a, b⟩ ↦ |a, a + b⟩`. -/
def xor12 (v : F2 × F2 → ℂ) : F2 × F2 → ℂ := fun x ↦ v (x.1, x.1 + x.2)

private theorem sqrt3_ne : (√3 : ℝ) ≠ 0 := by positivity

private theorem inv_sqrt3_mem : -1 ≤ (√3 : ℝ)⁻¹ ∧ (√3 : ℝ)⁻¹ ≤ 1 := by
  have h3 : (1 : ℝ) ≤ √3 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  constructor
  · have : 0 ≤ (√3 : ℝ)⁻¹ := by positivity
    linarith
  · exact inv_le_one_of_one_le₀ h3

theorem cos_beta_sq : Real.cos beta ^ 2 = (1 + (√3)⁻¹) / 2 := by
  rw [Real.cos_sq, beta, show 2 * (Real.arccos (√3)⁻¹ / 2) = Real.arccos (√3)⁻¹ by ring,
    Real.cos_arccos inv_sqrt3_mem.1 inv_sqrt3_mem.2]
  ring

theorem sin_beta_sq : Real.sin beta ^ 2 = (1 - (√3)⁻¹) / 2 := by
  rw [Real.sin_sq, cos_beta_sq]
  ring

private theorem exp_pi_div_four_sq :
    Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) ^ 2 = Complex.I := by
  rw [← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
    (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]

/-- **The `Z ⊗ Z` measurement on `|T⟩ ⊗ |T⟩` followed by `XOR`** (BK, arXiv:quant-ph/0403025v2,
§3): with outcome `+1`, the state becomes `(cos²β|0⟩ + i sin²β|1⟩) ⊗ |0⟩`. -/
theorem xor_zzPlus_tKet :
    xor12 (zzPlus (tensorVec tKet tKet)) =
      tensorVec (fun a ↦ if a = 0 then ((Real.cos beta ^ 2 : ℝ) : ℂ)
        else Complex.I * ((Real.sin beta ^ 2 : ℝ) : ℂ)) (fun b ↦ if b = 0 then 1 else 0) := by
  ext ⟨a, b⟩
  simp only [xor12, zzPlus, tensorVec, tKet]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;>
    simp only [zero_add, add_zero, show (1 : F2) + 1 = 0 from rfl, ite_true,
      show (1 : F2) ≠ 0 from by decide, show (0 : F2) ≠ 1 from by decide, ite_false, mul_one,
      mul_zero, Complex.ofReal_pow] <;>
    first
    | ring1
    | linear_combination (Real.sin beta : ℂ) ^ 2 * exp_pi_div_four_sq

/-- **The outcome `+1` has probability `2/3`** (BK, arXiv:quant-ph/0403025v2, §3:
`p₊ = cos⁴β + sin⁴β = 2/3`). -/
theorem zzPlus_tKet_prob :
    star (zzPlus (tensorVec tKet tKet)) ⬝ᵥ zzPlus (tensorVec tKet tKet) = 2 / 3 := by
  have hz : star (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_add_cancel, Complex.exp_zero]
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have h3' : ((√3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt3_ne
  have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) cos_beta_sq
  have hs := congrArg (fun x : ℝ ↦ (x : ℂ)) sin_beta_sq
  simp only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_ofNat] at hc hs
  simp only [dotProduct, Fintype.sum_prod_type, sum_F2, zzPlus, tensorVec, tKet, Pi.star_apply,
    ite_true, show (1 : F2) ≠ 0 from by decide, show (0 : F2) ≠ 1 from by decide, ite_false,
    mul_zero, add_zero, zero_add, Complex.star_def]
  generalize Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = z at hz ⊢
  simp only [Complex.star_def] at hz
  simp only [map_mul, Complex.conj_ofReal]
  have hr : (((√3 : ℝ) : ℂ)⁻¹) ^ 2 = 1 / 3 := by rw [inv_pow, h3]; norm_num
  linear_combination ((Real.cos beta : ℂ) ^ 2 + (1 + ((√3 : ℝ) : ℂ)⁻¹) / 2) * hc +
    ((starRingEnd ℂ) z * z + 1) * (Real.sin beta : ℂ) ^ 4 * hz +
    ((Real.sin beta : ℂ) ^ 2 + (1 - ((√3 : ℝ) : ℂ)⁻¹) / 2) * hs + (1 / 2 : ℂ) * hr

/-- The state `cos γ|0⟩ + i sin γ|1⟩` with `γ = π/12`, written through `cos²β` and `sin²β`:
`(cos γ, sin γ) = (cos²β, sin²β)/√(2/3)` (BK, §3). -/
theorem sqrt_two_thirds_mul_cos_pi_div_twelve :
    √(2 / 3) * Real.cos (Real.pi / 12) = Real.cos beta ^ 2 := by
  rw [cos_beta_sq, show Real.pi / 12 = Real.pi / 4 - Real.pi / 6 by ring, Real.cos_sub,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six,
    Real.sqrt_div (by norm_num)]
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  field_simp
  linear_combination h2

theorem sqrt_two_thirds_mul_sin_pi_div_twelve :
    √(2 / 3) * Real.sin (Real.pi / 12) = Real.sin beta ^ 2 := by
  rw [sin_beta_sq, show Real.pi / 12 = Real.pi / 4 - Real.pi / 6 by ring, Real.sin_sub,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six,
    Real.sqrt_div (by norm_num)]
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  field_simp
  linear_combination (√3 - 1) * h2

/-- **`H(cos²β|0⟩ + i sin²β|1⟩) = √(2/3) e^{iπ/12} |A_{−π/6}⟩`** (BK, arXiv:quant-ph/0403025v2,
§3, `|Ψ₃⟩ = H|Ψ₂⟩`), with `|A_θ⟩ = (1/√2)(|0⟩ + e^{iθ}|1⟩)`; the factor `√(2/3)` is the
amplitude of the outcome `+1`. -/
theorem hadamard_gammaKet :
    Qubit.hadamard *ᵥ (fun a ↦ if a = 0 then ((Real.cos beta ^ 2 : ℝ) : ℂ)
        else Complex.I * ((Real.sin beta ^ 2 : ℝ) : ℂ)) =
      ((√(2 / 3) : ℝ) * Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) *
        ((√2 : ℝ) : ℂ)⁻¹) • aState (-(Real.pi / 6)) := by
  have hexp : Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(Real.pi / 12) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) sqrt_two_thirds_mul_cos_pi_div_twelve
  have hs := congrArg (fun x : ℝ ↦ (x : ℂ)) sqrt_two_thirds_mul_sin_pi_div_twelve
  simp only [Complex.ofReal_mul] at hc hs
  ext a
  rw [hadamard_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, aState, ite_true,
    show (1 : F2) ≠ 0 from by decide, ite_false]
  rcases F2_cases a with rfl | rfl
  · simp only [ZMod.val_zero, pow_zero, mul_one, one_mul, exp_ofReal_mul_I]
    rw [← hc, ← hs]
    ring_nf
  · simp only [val_one, pow_one]
    rw [show ((√(2 / 3) : ℝ) : ℂ) * Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) *
        ((√2 : ℝ) : ℂ)⁻¹ * Complex.exp (((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I) =
        ((√(2 / 3) : ℝ) : ℂ) * ((√2 : ℝ) : ℂ)⁻¹ *
          (Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I)) by ring, hexp,
      exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, ← hc, ← hs]
    push_cast
    ring

end BravyiKitaevAngles
