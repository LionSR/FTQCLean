/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.FaultyChannel

/-!
# Circuits that measure `Z₁ Z₂` of two encoded qubits

The general form of the theorems of `LogicalChannel.lean`, for every timed circuit with data on
checks, logical operators and outcomes (`JointGadget`). It is applied to the circuit with separate
rounds, merge, and separate rounds in `SeamGadget.lean`.

* `JointGadget.decode`: the noisy circuit with the faults `E`, ideal measurements of the final
  checks, and the decoding, as a linear map.
* `JointGadget.decode_comp_encoder`: if the operators at the end move through the circuit with signs
  that depend only on the outcomes and the faults, then with an encoder this is the ideal
  measurement of `Z₁ Z₂` followed by logical flips.
* `isFaulty_of_flips`, `diamondNorm_flips_sub_le`: an ideal measurement followed by random flips.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT IndependentNoise LogicalQubits
  FaultyOperation
open scoped ComplexOrder

/-- **A circuit for a joint measurement**, with the operators of the final checks (`chk`), the
outcomes in every check (`par`) and in the joint outcome (`out`), the logical operators at the end,
and the corrections that are computed from the syndrome: flips of `Z₁`, `Z₂`, `X₁ X₂` and of the
outcome. -/
structure JointGadget (ι : Type) [DecidableEq ι] [Fintype ι] (D : Type) where
  /-- The circuit. -/
  C : TimedCircuit ι
  /-- The final checks. -/
  chk : D → Pauli ι
  /-- The outcomes in a check. -/
  par : D → Fin C.flat.numMeas → F2
  /-- The outcomes in the joint outcome. -/
  out : Fin C.flat.numMeas → F2
  /-- `Z₁` at the end. -/
  L₁ : Matrix (ι → F2) (ι → F2) ℂ
  /-- `Z₂` at the end. -/
  L₂ : Matrix (ι → F2) (ι → F2) ℂ
  /-- `X₁ X₂` at the end. -/
  L : Matrix (ι → F2) (ι → F2) ℂ
  /-- The corrections. -/
  corr : (D → F2) → Fin 4 → F2

namespace JointGadget

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : Type} [Fintype D] [DecidableEq D]
  (G : JointGadget ι D)

/-- **The noisy circuit with the faults `E` and the decoding**: the sum over the branches `p` and
the results `t` of the final checks. -/
noncomputable def decode (E : Finset G.C.Mech) :
    Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ :=
  ∑ p, ∑ t, let c := G.corr fun d => G.par d ⬝ᵥ G.C.outcomes E p + t d
    let K := measureAll (fun d => Pauli.toMatrix (G.chk d)) t * G.C.noisyKraus E p
    flipMap (c 0) (c 1) (c 2) (c 3) ∘ₗ placeMap (G.out ⬝ᵥ G.C.outcomes E p) ∘ₗ
      logicalMap G.L₁ G.L₂ G.L ∘ₗ sandwich K K

variable {G} {E : Finset G.C.Mech} {V : Matrix (ι → F2) (F2 × F2) ℂ}
  {A₁ A₂ B S : Matrix (ι → F2) (ι → F2) ℂ} {σ : D → F2} {r : Fin 4 → F2}

/-- **The noisy circuit is the ideal measurement followed by logical flips**: those of the faults
(`r`) and those of the correction for the syndrome `σ`. -/
theorem decode_comp_encoder (hV : IsLogicalBasis A₁ A₂ B V)
    (hchk : ∀ φ : F2 × F2 → ℂ, star φ ⬝ᵥ φ = 1 → ∀ p d, Pauli.toMatrix (G.chk d) *ᵥ
      (G.C.noisyKraus E p *ᵥ (V *ᵥ φ)) = F2.sign ℂ (G.par d ⬝ᵥ G.C.outcomes E p + σ d) •
        (G.C.noisyKraus E p *ᵥ (V *ᵥ φ)))
    (h₁ : ∀ p, G.L₁ * G.C.noisyKraus E p = F2.sign ℂ (r 0) • (G.C.noisyKraus E p * A₁))
    (h₂ : ∀ p, G.L₂ * G.C.noisyKraus E p = F2.sign ℂ (r 1) • (G.C.noisyKraus E p * A₂))
    (hL : ∀ p, G.L * G.C.noisyKraus E p = F2.sign ℂ (r 2) • (G.C.noisyKraus E p * B))
    (hS : ∀ p, G.C.noisyKraus E p * S =
      F2.sign ℂ (G.out ⬝ᵥ G.C.outcomes E p + r 3) • G.C.noisyKraus E p)
    (sB : IsSign B) (sS : IsSign S) (c₁ : A₁ * S = S * A₁) (c₂ : A₂ * S = S * A₂)
    (cB : B * S = S * B)
    (hSV : ∀ φ : F2 × F2 → ℂ, star φ ⬝ᵥ φ = 1 →
      S *ᵥ (V *ᵥ φ) = (A₁ * A₂) *ᵥ (V *ᵥ φ)) :
    G.decode E ∘ₗ sandwich V V =
      flipMap ((G.corr σ + r) 0) ((G.corr σ + r) 1) ((G.corr σ + r) 2) ((G.corr σ + r) 3) ∘ₗ
        measureZZ := by
  refine eq_of_pure fun φ hφ => ?_
  have hA : ∀ φ : F2 × F2 → ℂ, (A₁ * A₂) *ᵥ (V *ᵥ φ) = V *ᵥ fun x => F2.sign ℂ (x.1 + x.2) * φ x :=
    by
    intro φ
    rw [← mulVec_mulVec, hV.z₂, hV.z₁]
    refine congrArg (V *ᵥ ·) (funext fun x => ?_)
    rw [F2.sign_add, mul_assoc]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sandwich_apply, mul_vecMulVec, vecMulVec_mul,
    ← star_mulVec, ← registerState_idealState_encoded hV hA φ, flipMap_registerState,
    ← idealState_congr (hSV φ hφ)]
  set ψ := V *ᵥ φ with hψ
  -- only one result of the final checks occurs
  have hbranch : ∀ p, ∑ t, (let c := G.corr fun d => G.par d ⬝ᵥ G.C.outcomes E p + t d
      let K := measureAll (fun d => Pauli.toMatrix (G.chk d)) t * G.C.noisyKraus E p
      flipMap (c 0) (c 1) (c 2) (c 3) ∘ₗ placeMap (G.out ⬝ᵥ G.C.outcomes E p) ∘ₗ
        logicalMap G.L₁ G.L₂ G.L ∘ₗ sandwich K K) (vecMulVec ψ (star ψ)) =
      flipMap (G.corr σ 0) (G.corr σ 1) (G.corr σ 2) (G.corr σ 3)
        (placeMap (G.out ⬝ᵥ G.C.outcomes E p)
          (logicalState G.L₁ G.L₂ G.L (G.C.noisyKraus E p *ᵥ ψ))) := by
    intro p
    have hm := measureAll_mulVec_of_eigen (hchk φ hφ p)
    have hK : ∀ t, sandwich
        (measureAll (fun d => Pauli.toMatrix (G.chk d)) t * G.C.noisyKraus E p)
        (measureAll (fun d => Pauli.toMatrix (G.chk d)) t * G.C.noisyKraus E p)
        (vecMulVec ψ (star ψ)) = if t = fun d => G.par d ⬝ᵥ G.C.outcomes E p + σ d then
          vecMulVec (G.C.noisyKraus E p *ᵥ ψ) (star (G.C.noisyKraus E p *ᵥ ψ)) else 0 := by
      intro t
      rw [sandwich_apply, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, ← mulVec_mulVec, hm]
      split_ifs
      · rfl
      · rw [zero_vecMulVec]
    simp only [LinearMap.comp_apply, hK]
    rw [sum_eq_single fun d => G.par d ⬝ᵥ G.C.outcomes E p + σ d]
    · rw [ite_eq_left rfl, logicalMap_pure]
      have hs : (fun d => G.par d ⬝ᵥ G.C.outcomes E p +
          (G.par d ⬝ᵥ G.C.outcomes E p + σ d)) = σ := funext fun d => by
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [hs]
    · intro t _ ht
      rw [ite_eq_right ht, map_zero, map_zero, map_zero]
    · exact fun h => absurd (mem_univ _) h
  unfold decode
  simp only [LinearMap.sum_apply]
  refine (sum_congr rfl fun p _ => hbranch p).trans ?_
  rw [← map_sum]
  simp only [placeMap_eq]
  rw [registerState_sum, flipMap_registerState]
  unfold shiftState
  refine congrArg registerState (funext fun o => ?_)
  have key := sum_logicalState (y := fun p => G.out ⬝ᵥ G.C.outcomes E p) (G.C.sum_noisyKraus E)
    h₁ h₂ hL hS sB sS c₁ c₂ cB ψ (o + G.corr σ 3)
  rw [sum_filter] at key
  refine (congrArg (flipState (G.corr σ 0) (G.corr σ 1) (G.corr σ 2)) key).trans ?_
  rw [flipState_flipState, add_assoc]
  rfl

end JointGadget

/-! ### Random flips after the ideal measurement -/

section Flips

variable {κ : Type} [Fintype κ] {w : κ → ℝ} {r : κ → Fin 4 → F2}

/-- **The ideal measurement followed by random logical flips.** -/
noncomputable def flippedMeasurement (w : κ → ℝ) (r : κ → Fin 4 → F2) :
    Matrix (F2 × F2) (F2 × F2) ℂ →ₗ[ℂ] Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ :=
  ∑ E, (w E : ℂ) • (flipMap (r E 0) (r E 1) (r E 2) (r E 3) ∘ₗ measureZZ)

/-- The parts without flips give the ideal measurement. -/
theorem flippedMeasurement_eq (hw1 : ∑ E, w E = 1) :
    flippedMeasurement w r = ((1 - ∑ E with r E ≠ 0, w E : ℝ) : ℂ) • measureZZ +
      ∑ E with r E ≠ 0, (w E : ℂ) • (flipMap (r E 0) (r E 1) (r E 2) (r E 3) ∘ₗ measureZZ) := by
  classical
  unfold flippedMeasurement
  rw [← sum_filter_add_sum_filter_not univ fun E => r E ≠ 0, add_comm]
  refine congrArg (· + _) ?_
  have h1 : ∀ E ∈ univ.filter fun E => ¬ r E ≠ 0,
      (w E : ℂ) • (flipMap (r E 0) (r E 1) (r E 2) (r E 3) ∘ₗ measureZZ) =
        (w E : ℂ) • measureZZ := by
    intro E hE
    rw [not_not.1 (mem_filter.1 hE).2]
    exact congrArg _ (by rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply,
      flipMap_zero, LinearMap.id_comp])
  rw [sum_congr rfl h1, ← sum_smul, ← Complex.ofReal_sum]
  refine congrArg (fun c : ℝ => (c : ℂ) • measureZZ) ?_
  rw [← hw1, ← sum_filter_add_sum_filter_not univ fun E => r E ≠ 0, add_sub_cancel_left]

/-- **An ideal measurement followed by random flips is faulty** with the probability of a flip. -/
theorem isFaulty_of_flips (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1) :
    IsFaulty (∑ E with r E ≠ 0, w E) (flippedMeasurement w r) measureZZ := by
  refine ⟨_, IsCP.sum _ fun E _ => ((FowlerCircuit.isCP_flipMap _ _ _ _).comp
    FowlerCircuit.isCP_measureZZ).smul (hw0 E), fun X => ?_, flippedMeasurement_eq hw1⟩
  rw [LinearMap.sum_apply, trace_sum, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun E _ => ?_
  rw [LinearMap.smul_apply, trace_smul, smul_eq_mul, LinearMap.comp_apply,
    FowlerCircuit.trace_flipMap, trace_measureZZ]

/-- **The distance to the ideal measurement in the diamond norm** is at most twice the probability
of a flip. -/
theorem diamondNorm_flips_sub_le (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1) :
    diamondNorm (flippedMeasurement w r - measureZZ) ≤ 2 * ∑ E with r E ≠ 0, w E := by
  set P := ∑ E with r E ≠ 0, w E with hP
  have hP0 : 0 ≤ P := sum_nonneg fun E _ => hw0 E
  have hmeas : diamondNorm measureZZ ≤ 1 := diamondNorm_map_le_one isTP_measureZZKraus
  have hflip : ∀ a b c d, diamondNorm (flipMap a b c d ∘ₗ measureZZ) ≤ 1 := fun a b c d => by
    refine (diamondNorm_comp_le _ _).trans ?_
    rw [flipMap_eq]
    exact (mul_le_mul (diamondNorm_map_le_one (isTP_flipOp a b c d)) hmeas (diamondNorm_nonneg _)
      one_pos.le).trans_eq (one_mul 1)
  have h1 : flippedMeasurement w r - measureZZ =
      ∑ E with r E ≠ 0, (w E : ℂ) • (flipMap (r E 0) (r E 1) (r E 2) (r E 3) ∘ₗ measureZZ) -
        (P : ℂ) • measureZZ := by
    rw [flippedMeasurement_eq hw1, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  rw [h1]
  refine (diamondNorm_sub_le _ _).trans ?_
  have h2 : diamondNorm (∑ E with r E ≠ 0,
      (w E : ℂ) • (flipMap (r E 0) (r E 1) (r E 2) (r E 3) ∘ₗ measureZZ)) ≤ P := by
    refine (diamondNorm_sum_le _ _).trans (sum_le_sum fun E _ => ?_)
    rw [diamondNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hw0 E)]
    exact mul_le_of_le_one_right (hw0 E) (hflip _ _ _ _)
  have h3 : diamondNorm ((P : ℂ) • measureZZ) ≤ P := by
    rw [diamondNorm_smul, Complex.norm_real, Real.norm_of_nonneg hP0]
    exact mul_le_of_le_one_right hP0 hmeas
  linarith

end Flips
