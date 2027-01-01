/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Teleportation.PauliProductInjection

/-!
# Branch probabilities of the auto-corrected and post-corrected π/8 rotations

The auto-corrected π/8 rotation (Litinski, arXiv:1808.02892v3, §3.4, Fig. 12b) and the
post-corrected π/8 rotation (§5) consume the resource state `|ψ⟩|m⟩|0⟩` with four
measurements, of outcomes `a, a', e, b`. For a Hermitian involution `P`, every one of the
sixteen branches has squared norm `|ψ|²/16`, so the branch probabilities are `1/16` and they
sum to `1`.

## Main statements

* `correctedBranch_Z_prob`, `correctedBranch_X_prob`, `autoCorrected_prob`: every branch has
  squared norm `|ψ|²/16`.
* `sum_correctedBranch_Z_prob`, `sum_correctedBranch_X_prob`, `sum_autoCorrected_prob`: the
  squared norms of the sixteen branches sum to `|ψ|²`.

Source: D. Litinski, *A Game of Surface Codes*, Quantum 3 (2019) 128, arXiv:1808.02892v3,
§3.4, Fig. 12b, and §5.
-/

open Matrix OperatorQEC Kronecker PauliRotationCalculus

namespace PauliProductInjection

local notation "σX" => Universality.pauliX
local notation "σZ" => Universality.pauliZ

section Prob

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Powers of a Hermitian involution preserve the norm (Litinski, arXiv:1808.02892v3, §2: the
Pauli corrections are unitary). -/
theorem star_pow_mulVec_dotProduct {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (k : ℕ) (ψ : n → ℂ) : star (P ^ k *ᵥ ψ) ⬝ᵥ (P ^ k *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
  induction k with
  | zero => rw [pow_zero, one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, star_mulVec_dotProduct_self hP hPh, ih]

/-- The data operator of a corrected branch, `P^j P^k P_θ`, preserves the norm (Litinski,
arXiv:1808.02892v3, §3.4 and §5). -/
theorem star_corrOp_mulVec_dotProduct {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (j k : ℕ) (θ : ℝ) (ψ : n → ℂ) :
    star ((P ^ j * P ^ k * rot θ P) *ᵥ ψ) ⬝ᵥ ((P ^ j * P ^ k * rot θ P) *ᵥ ψ) =
      star ψ ⬝ᵥ ψ := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, star_pow_mulVec_dotProduct hP hPh,
    star_pow_mulVec_dotProduct hP hPh, star_rot_mulVec_dotProduct hP hPh]

omit [DecidableEq n] in
/-- The squared norm of a scaled product vector `κ (Uψ ⊗ |b_X⟩ ⊗ φ)` (Litinski,
arXiv:1808.02892v3, §2: the probability of a branch is its squared norm). -/
theorem star_branch_dotProduct (κ : ℂ) (v : n → ℂ) (b : F2) (φ : F2 → ℂ) :
    star (κ • Matrix.kronVec (Matrix.kronVec v (xKet b)) φ) ⬝ᵥ (κ
      • Matrix.kronVec (Matrix.kronVec v (xKet b)) φ) =
      (star κ * κ) * ((star v ⬝ᵥ v) * (star φ ⬝ᵥ φ)) := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, Matrix.dotProduct_kronVec,
    Matrix.dotProduct_kronVec, star_xKet_dotProduct, mul_one, smul_eq_mul, smul_eq_mul]
  ring

private theorem star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']
  push_cast; rfl

private theorem star_single_dotProduct (e : F2) :
    star (Pi.single e (1 : ℂ) : F2 → ℂ) ⬝ᵥ Pi.single e 1 = 1 := by
  rw [dotProduct_single, Pi.star_apply, Pi.single_eq_same, star_one, one_mul]

private theorem norm_exp_piEight : ‖Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- **Each branch of the post-corrected π/8 rotation with the correction qubit measured in `Z`
has probability `1/16`** (Litinski, arXiv:1808.02892v3, §5): for a Hermitian involution `P`,
the squared norm of every branch is `|ψ|²/16`. -/
theorem correctedBranch_Z_prob {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (a a' e b : F2) (ψ : n → ℂ) :
    star (correctedBranch P σZ a a' e b ψ) ⬝ᵥ correctedBranch P σZ a a' e b ψ =
      (1 / 16 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  rw [correctedBranch_Z hP, star_branch_dotProduct, star_corrOp_mulVec_dotProduct hP hPh,
    star_single_dotProduct, mul_one, star_mul_self_eq_norm_sq]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, Complex.norm_I, one_pow,
    norm_exp_piEight, Complex.norm_ofNat, mul_one]
  push_cast; ring

/-- **Each branch of the post-corrected π/8 rotation with the correction qubit measured in `X`
has probability `1/16`** (Litinski, arXiv:1808.02892v3, §5). -/
theorem correctedBranch_X_prob {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (a a' e b : F2) (ψ : n → ℂ) :
    star (correctedBranch P σX a a' e b ψ) ⬝ᵥ correctedBranch P σX a a' e b ψ =
      (1 / 16 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  rw [correctedBranch_X hP, star_branch_dotProduct, star_corrOp_mulVec_dotProduct hP hPh,
    star_xKet_dotProduct, mul_one, star_mul_self_eq_norm_sq]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, Complex.norm_I, one_pow,
    norm_exp_piEight, Complex.norm_ofNat, mul_one]
  push_cast; ring

/-- **Each branch of the auto-corrected π/8 rotation has probability `1/16`** (Litinski,
arXiv:1808.02892v3, §3.4, Fig. 12b). -/
theorem autoCorrected_prob {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (a a' e b : F2) (ψ : n → ℂ) :
    star (autoCorrected P a a' e b ψ) ⬝ᵥ autoCorrected P a a' e b ψ =
      (1 / 16 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  unfold autoCorrected
  split_ifs
  exacts [correctedBranch_Z_prob hP hPh .., correctedBranch_X_prob hP hPh ..]

private theorem sum_sixteen (c : ℂ) : ∑ _a : F2, ∑ _a' : F2, ∑ _e : F2, ∑ _b : F2,
    (1 / 16 : ℂ) * c = c := by
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  push_cast; ring

/-- **The branch probabilities of the post-corrected rotation (`Z` basis) sum to `1`**
(Litinski, arXiv:1808.02892v3, §5): the squared norms of the sixteen branches sum to `|ψ|²`. -/
theorem sum_correctedBranch_Z_prob {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (ψ : n → ℂ) : ∑ a : F2, ∑ a' : F2, ∑ e : F2, ∑ b : F2,
      star (correctedBranch P σZ a a' e b ψ) ⬝ᵥ correctedBranch P σZ a a' e b ψ =
        star ψ ⬝ᵥ ψ := by
  simp only [correctedBranch_Z_prob hP hPh]
  exact sum_sixteen _

/-- **The branch probabilities of the post-corrected rotation (`X` basis) sum to `1`**
(Litinski, arXiv:1808.02892v3, §5). -/
theorem sum_correctedBranch_X_prob {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (ψ : n → ℂ) : ∑ a : F2, ∑ a' : F2, ∑ e : F2, ∑ b : F2,
      star (correctedBranch P σX a a' e b ψ) ⬝ᵥ correctedBranch P σX a a' e b ψ =
        star ψ ⬝ᵥ ψ := by
  simp only [correctedBranch_X_prob hP hPh]
  exact sum_sixteen _

/-- **The branch probabilities of the auto-corrected rotation sum to `1`** (Litinski,
arXiv:1808.02892v3, §3.4, Fig. 12b). -/
theorem sum_autoCorrected_prob {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (ψ : n → ℂ) : ∑ a : F2, ∑ a' : F2, ∑ e : F2, ∑ b : F2,
      star (autoCorrected P a a' e b ψ) ⬝ᵥ autoCorrected P a a' e b ψ = star ψ ⬝ᵥ ψ := by
  simp only [autoCorrected_prob hP hPh]
  exact sum_sixteen _

end Prob

end PauliProductInjection
