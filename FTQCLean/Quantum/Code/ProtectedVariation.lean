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

/-- A lower bound on input Hamming energy, uniform over the output
subspace and the reference product word. -/
def InputGap (Q : QCode (ι → X)) (U : Matrix (ι → X) (ι → X) ℂ) (g : ℝ) : Prop :=
  ∀ (x : ι → X) (v : (ι → X) → ℂ), v ∈ Q →
    g * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * (hammingDist x y : ℝ)

/-- Excluding a Hamming ball by logical dimension gives a spectral
lower bound for input Hamming distance on the *entire* band. Only
inputs supporting the projector and logical actions count. -/
theorem LogicalDimensionGE.hamming_energy {L : Set (Matrix (ι → X) (ι → X) ℂ)} {A : Finset ι}
    (hp : Q.LogicalDimensionGE L K) (h : Spread U s t)
    (hq : (Uᴴ * Q.projMatrix * U).IsSupportedOn A)
    (ha : ∀ B ∈ L, (Uᴴ * B * U).IsSupportedOn A)
    (hc : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (hk : hammingBallCard (Fintype.card X) A.card r < K) :
    Q.InputGap U (r + 1) := by
  intro x v hv
  let p : Polynomial ℝ := Polynomial.C (r + 1 : ℝ) - Polynomial.X
  have hd : p.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hf (j : ℕ) (hj : r < j) (_ : j ≤ A.card) :
      p.eval (j : ℝ) ≤ 0 := by
    simp only [p, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_nonpos]
    exact_mod_cast Nat.succ_le_of_lt hj
  have hb := hp.sum_hamming_nonpos h hq ha hk p
    (fun E he => hc E (he.trans (by simpa using Nat.mul_le_mul_left s hd))) hf x v hv
  simp only [p, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    mul_sub, sum_sub_distrib, ← sum_mul, sub_nonpos] at hb
  have he : ‖WithLp.toLp 2 (Uᴴ *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ :=
    Matrix.norm_eq_of_mulVec_eq (Unitary.star_mem h.unitary) rfl
  rw [← he, EuclideanSpace.norm_sq_eq, mul_comm]
  exact hb.trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.2 (hammingOn_le_dist A x y)) (sq_nonneg _))

/-- Discarded qubits enter the volume bound only through the smaller
of the total input width and `t` times the number of data sites. -/
theorem Protects.workspace_gap {η : Type*} [Fintype η] [DecidableEq η]
    {W : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ}
    (hp : Q.Protects s K) (h : Spread W s t)
    (hk : hammingBallCard (Fintype.card X) (activeWidth ι η t) r < K) :
    (Q.withWorkspace η).InputGap W (r + 1) := by
  obtain ⟨V, hv, hq, ha⟩ := h.data_support Q (Q.localCommutant s)
  exact hp.withWorkspace.hamming_energy h hq ha
    (commute_dataOp_compress (fun E he _ hB => hB E he))
    ((LinearCode.hammingBallCard_mono_length _ _ hv).trans_lt hk)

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
theorem InputGap.variation {g : ℝ} (hp : Q.InputGap U g) (hu : U ∈ unitaryGroup (ι → X) ℂ)
    (x : ι → X) (hv : v ∈ Q) (w : ι → (ι → X) → ℂ)
    (hw : ∀ i, (inputTests hu x).joint {i} *ᵥ w i = w i) :
    g * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ∑ i, ‖WithLp.toLp 2 (v - w i)‖ ^ 2 := by
  refine (hp x v hv).trans ?_
  have he (i) : ‖WithLp.toLp 2 (Uᴴ *ᵥ (v - w i))‖ = ‖WithLp.toLp 2 (v - w i)‖ :=
    Matrix.norm_eq_of_mulVec_eq (Unitary.star_mem hu) rfl
  simp_rw [← he, EuclideanSpace.norm_sq_eq]
  rw [sum_comm (s := univ) (t := univ) (f := fun i y => ‖(Uᴴ *ᵥ (v - w i)) y‖ ^ 2)]
  refine sum_le_sum fun y _ => ?_
  rw [hammingDist, ← sum_boole, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_sub, Pi.sub_apply]
  by_cases hi : x i = y i
  · simp [hi]
  · simp [hi, vanishes_of_pass hu hi (hw i)]

end QCode
