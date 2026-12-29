/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.LocalCommutant
import FTQCLean.Quantum.Code.HammingFilter

/-!
# A variation inequality for protected subspaces

Suppose the backward image of a band under a preparing unitary
protects one qubit against single-site transitions. Every vector
in the band then has input Hamming energy at least its squared norm.
For each input site we may compare the vector with any other vector
which passes the test of that site. The total squared variation is
at least the norm squared. More protected dimensions amplify the gap.
-/

open Matrix Finset

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {Q : QCode (ι → X)} {s t K r : ℕ} {U : Matrix (ι → X) (ι → X) ℂ}
    {v : (ι → X) → ℂ}

/-- Excluding a Hamming ball by logical dimension gives a spectral
lower bound for input Hamming distance on the *entire* band. -/
theorem Protects.hamming_energy (hp : Q.Protects s K) (h : Spread U s t)
    (hk : hammingBallCard (Fintype.card X) (Fintype.card ι) r < K)
    (x : ι → X) (hv : v ∈ Q) :
    (r + 1 : ℝ) * ‖WithLp.toLp 2 v‖ ^ 2 ≤
      ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * (hammingDist x y : ℝ) := by
  let p : Polynomial ℝ := Polynomial.C (r + 1 : ℝ) - Polynomial.X
  have hd : p.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hf (j : ℕ) (hj : r < j) (_ : j ≤ (univ : Finset ι).card) :
      p.eval (j : ℝ) ≤ 0 := by
    simp only [p, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_nonpos]
    exact_mod_cast Nat.succ_le_of_lt hj
  have hb := hp.sum_hamming_nonpos h (isSupportedOn_univ _) (fun _ _ => isSupportedOn_univ _)
    (by rwa [card_univ] : hammingBallCard (Fintype.card X) (univ : Finset ι).card r < K) p
    (fun E he _ hB => hB E (he.trans (by simpa using Nat.mul_le_mul_left s hd))) hf x v hv
  simp only [p, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, hammingOn_univ,
    mul_sub, sum_sub_distrib, ← sum_mul, sub_nonpos] at hb
  have he : ‖WithLp.toLp 2 (Uᴴ *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ :=
    Matrix.norm_eq_of_mulVec_eq (Unitary.star_mem h.unitary) rfl
  rw [← he, EuclideanSpace.norm_sq_eq, mul_comm]
  exact hb

private theorem vanishes_of_pass (hu : U ∈ unitaryGroup (ι → X) ℂ)
    {x y : ι → X} {i : ι} (hxy : x i ≠ y i)
    (hv : (inputTests hu x).joint {i} *ᵥ v = v) : (Uᴴ *ᵥ v) y = 0 := by
  have he := congrArg (fun w => (Uᴴ *ᵥ w) y) hv
  have hU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hu
  change (Uᴴ *ᵥ ((U * basisProjector x {i} * Uᴴ) *ᵥ v)) y = _ at he
  rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    ← mulVec_mulVec, basisProjector, mulVec_diagonal] at he
  simpa [Ne.symm hxy] using he.symm

/-- **Variation bound.** Compare with a different vector at each
site. The comparison vectors need not belong to the band. -/
theorem Protects.variation (hp : Q.Protects s K) (h : Spread U s t)
    (hk : hammingBallCard (Fintype.card X) (Fintype.card ι) r < K)
    (x : ι → X) (hv : v ∈ Q) (w : ι → (ι → X) → ℂ)
    (hw : ∀ i, (inputTests h.unitary x).joint {i} *ᵥ w i = w i) :
    (r + 1 : ℝ) * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ∑ i, ‖WithLp.toLp 2 (v - w i)‖ ^ 2 := by
  refine (hp.hamming_energy h hk x hv).trans ?_
  have he (i) : ‖WithLp.toLp 2 (Uᴴ *ᵥ (v - w i))‖ = ‖WithLp.toLp 2 (v - w i)‖ :=
    Matrix.norm_eq_of_mulVec_eq (Unitary.star_mem h.unitary) rfl
  simp_rw [← he, EuclideanSpace.norm_sq_eq]
  rw [sum_comm (s := univ) (t := univ) (f := fun i y => ‖(Uᴴ *ᵥ (v - w i)) y‖ ^ 2)]
  refine sum_le_sum fun y _ => ?_
  rw [hammingDist, ← sum_boole, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_sub, Pi.sub_apply]
  by_cases hi : x i = y i
  · simp [hi]
  · simp [hi, vanishes_of_pass h.unitary hi (hw i)]

end QCode
