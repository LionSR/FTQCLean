/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.ParityMeasurement

/-!
# Circuits that measure parities of encoded qubits

The theorems of `JointGadget.lean` for any number of logical qubits and any number of measured
parities `∏ q, Z q ^ δ j q` in one circuit.

* `ParityGadget.decode`: the noisy circuit with the faults `E`, ideal measurements of the final
  checks, and the decoding, as a linear map.
* `ParityGadget.decode_comp_encoder`: **if the logical operators move through the circuit with signs
  that depend only on the faults, then with an encoder the circuit is the ideal measurement of all
  parities followed by logical flips**.
* `isFaulty_of_logicalFlips`, `diamondNorm_logicalFlips_sub_le`: an ideal measurement followed by
  random flips.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT IndependentNoise LogicalQubits
  FaultyOperation ParityMeasurement
open scoped ComplexOrder

/-- **A circuit for the measurement of parities**, with the operators of the final checks (`chk`),
the outcomes in every check (`par`) and in every parity (`out`), the logical operators at the end,
and the corrections that are computed from the syndrome: flips of the outcomes, of the values of the
operators `Z`, and of the values of the operators `X`. -/
structure ParityGadget (ι : Type) [DecidableEq ι] [Fintype ι] (P S D : Type) where
  /-- The circuit. -/
  C : TimedCircuit ι
  /-- The final checks. -/
  chk : D → Pauli ι
  /-- The outcomes in a check. -/
  par : D → Fin C.flat.numMeas → F2
  /-- The outcomes in a parity. -/
  out : S → Fin C.flat.numMeas → F2
  /-- The products of the logical operators `Z` at the end. -/
  Z : (P → F2) → Matrix (ι → F2) (ι → F2) ℂ
  /-- The products of the logical operators `X` at the end. -/
  X : (P → F2) → Matrix (ι → F2) (ι → F2) ℂ
  /-- The corrections of the outcomes. -/
  corrOut : (D → F2) → S → F2
  /-- The corrections of the operators `Z`. -/
  corrZ : (D → F2) → P → F2
  /-- The corrections of the operators `X`. -/
  corrX : (D → F2) → P → F2

namespace ParityGadget

variable {ι : Type} [DecidableEq ι] [Fintype ι] {P S D : Type} [Fintype P] [DecidableEq P]
  [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D] (G : ParityGadget ι P S D)

/-- The outcomes of the parities in the branch `p`. -/
noncomputable def outcome (E : Finset G.C.Mech) (p : G.C.Branch E) (j : S) : F2 :=
  G.out j ⬝ᵥ G.C.outcomes E p

/-- **The noisy circuit with the faults `E` and the decoding**: the sum over the branches `p` and
the results `t` of the final checks. -/
noncomputable def decode (δ : Matrix S P F2) (E : Finset G.C.Mech) :
    Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix ((S → F2) × (P → F2)) ((S → F2) × (P → F2)) ℂ :=
  ∑ p, ∑ t, let s := fun d => G.par d ⬝ᵥ G.C.outcomes E p + t d
    let K := measureAll (fun d => Pauli.toMatrix (G.chk d)) t * G.C.noisyKraus E p
    logicalFlip (G.corrOut s) (G.corrZ s) (G.corrX s) ∘ₗ readMap δ G.Z G.X (G.outcome E p) ∘ₗ
      sandwich K K

/-- The shift of the basis states by `w`, which is the operator `∏ q, X q ^ w q`. -/
def shift (w : P → F2) : Matrix (P → F2) (P → F2) ℂ := of fun i j => if i = j + w then 1 else 0

/-- **An encoder for the measurement of the parities `δ`**: an isometry through which `Z u`, `X w`
and `M v` act as `∏ q, Z q ^ u q`, as `∏ q, X q ^ w q` (for `δ w = 0`), and as the product of the
measured parities in `v`. -/
structure IsParityEncoder (δ : Matrix S P F2) (Z X : (P → F2) → Matrix (ι → F2) (ι → F2) ℂ)
    (M : (S → F2) → Matrix (ι → F2) (ι → F2) ℂ) (V : Matrix (ι → F2) (P → F2) ℂ) : Prop where
  /-- It is an isometry. -/
  isometry : Vᴴ * V = 1
  /-- The logical operators `Z`. -/
  z : ∀ u, Z u * V = V * diagonal fun x => F2.sign ℂ (u ⬝ᵥ x)
  /-- The logical operators `X`. -/
  x : ∀ w, δ *ᵥ w = 0 → X w * V = V * shift w
  /-- The measured parities. -/
  m : ∀ v, M v * V = V * diagonal fun x => F2.sign ℂ (v ⬝ᵥ δ *ᵥ x)

variable {G} {δ : Matrix S P F2} {E : Finset G.C.Mech} {V : Matrix (ι → F2) (P → F2) ℂ}
  {Z X : (P → F2) → Matrix (ι → F2) (ι → F2) ℂ} {M : (S → F2) → Matrix (ι → F2) (ι → F2) ℂ}
  {σ : D → F2} {d : S → F2} {e g : P → F2}

omit [Fintype D] [DecidableEq D] in
/-- **The noisy circuit reads the state of the ideal measurement**, up to the flips by the
faults. -/
theorem sum_readMap (hV : IsParityEncoder δ Z X M V)
    (hZ : ∀ p u, G.Z u * G.C.noisyKraus E p = F2.sign ℂ (u ⬝ᵥ e) • (G.C.noisyKraus E p * Z u))
    (hX : ∀ p w, δ *ᵥ w = 0 →
      G.X w * G.C.noisyKraus E p = F2.sign ℂ (g ⬝ᵥ w) • (G.C.noisyKraus E p * X w))
    (hM : ∀ p v, G.C.noisyKraus E p * M v =
      F2.sign ℂ (v ⬝ᵥ (G.outcome E p + d)) • G.C.noisyKraus E p) (ρ : Matrix (P → F2) (P → F2) ℂ) :
    ∑ p, readMap δ G.Z G.X (G.outcome E p)
      ((G.C.noisyKraus E p * V) * ρ * (G.C.noisyKraus E p * V)ᴴ) =
        logicalFlip d e g (parityMeasure δ ρ) := by
  ext i j
  rw [Matrix.sum_apply, logicalFlip_apply, parityMeasure_apply]
  simp only [readMap_apply, Prod.fst_add, Prod.snd_add, add_left_inj]
  set w := i.2 + j.2 with hw
  have hwe : δ *ᵥ (i.2 + e) + δ *ᵥ (j.2 + e) = δ *ᵥ w := by
    rw [← mulVec_add, add_add_add_comm, F2.vec_add_self, add_zero]
  by_cases h1 : i.1 = j.1
  swap
  · rw [ite_eq_right fun h => h1 h.1, mul_zero]
    exact sum_eq_zero fun p _ => ite_eq_right fun h => h1 (h.1.1.trans h.1.2.symm)
  by_cases h2 : δ *ᵥ w = 0
  swap
  · rw [ite_eq_right fun h => h2 ?_, mul_zero]
    · exact sum_eq_zero fun p _ => ite_eq_right fun h => h2 h.2
    · rw [← hwe, h.2.1, h.2.2, h1, F2.vec_add_self]
  -- the operators in front of the encoder
  set A : Matrix (P → F2) (P → F2) ℂ :=
    shift w * diagonal (fun z => if z = i.2 + e then 1 else 0) with hA
  set B : Matrix (P → F2) (P → F2) ℂ :=
    diagonal (fun z => if δ *ᵥ z = i.1 + d then 1 else 0) with hB
  have hterm : ∀ p, (if (i.1 = G.outcome E p ∧ j.1 = G.outcome E p) ∧ δ *ᵥ w = 0 then
      (G.X w * jointProj G.Z i.2 *
        ((G.C.noisyKraus E p * V) * ρ * (G.C.noisyKraus E p * V)ᴴ)).trace else 0) =
      F2.sign ℂ (g ⬝ᵥ w) * (((G.C.noisyKraus E p)ᴴ * G.C.noisyKraus E p) *
        (V * (B * A * ρ) * Vᴴ)).trace := by
    intro p
    set K := G.C.noisyKraus E p with hK
    have h3 : G.X w * jointProj G.Z i.2 * (K * V) = F2.sign ℂ (g ⬝ᵥ w) • (K * (V * A)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ K, jointProj_mul_of_move (hZ p),
        Matrix.mul_assoc K, ← Matrix.mul_assoc (G.X w), hX p w h2, Matrix.smul_mul,
        Matrix.mul_assoc K,
        jointProj_mul_encoder hV.z, ← Matrix.mul_assoc (X w), hV.x w h2, Matrix.mul_assoc V]
    have h4 : K * jointProj M (i.1 + d) = if G.outcome E p = i.1 then K else 0 := by
      rw [mul_jointProj_of_value (hM p)]
      exact if_congr (add_left_inj d) rfl rfl
    have h5 : jointProj M (i.1 + d) * V = V * B := jointProj_mul_encoder hV.m _
    have h6 : K * (V * (B * A)) = if G.outcome E p = i.1 then K * (V * A) else 0 := by
      rw [← Matrix.mul_assoc V, ← h5, Matrix.mul_assoc _ V, ← Matrix.mul_assoc K, h4]
      split_ifs
      · rfl
      · rw [Matrix.zero_mul]
    have h7 : (Kᴴ * K * (V * (B * A * ρ) * Vᴴ)).trace =
        (K * (V * (B * A)) * ρ * (K * V)ᴴ).trace := by
      rw [conjTranspose_mul, ← Matrix.mul_assoc _ Vᴴ, trace_mul_comm _ Kᴴ]
      simp only [Matrix.mul_assoc]
    rw [h7, h6]
    by_cases h8 : G.outcome E p = i.1
    · rw [ite_eq_left ⟨⟨h8.symm, h1.symm.trans h8.symm⟩, h2⟩, ite_eq_left h8, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, h3, Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    · rw [ite_eq_right fun h => h8 h.1.1.symm, ite_eq_right h8, Matrix.zero_mul, Matrix.zero_mul,
        trace_zero, mul_zero]
  rw [sum_congr rfl fun p _ => hterm p, ← mul_sum, ← trace_sum, ← Matrix.sum_mul,
    G.C.sum_noisyKraus E, Matrix.one_mul, trace_mul_comm, ← Matrix.mul_assoc, hV.isometry,
    Matrix.one_mul]
  refine congrArg _ ?_
  -- the trace on the logical qubits
  have h9 : ∀ z, (B * A * ρ) z z = if z = j.2 + e then
      (if δ *ᵥ (j.2 + e) = i.1 + d then ρ (i.2 + e) (j.2 + e) else 0) else 0 := by
    intro z
    have h10 : z = i.2 + e + w ↔ z = j.2 + e := by
      rw [hw, show i.2 + e + (i.2 + j.2) = (i.2 + i.2) + (j.2 + e) by abel, F2.vec_add_self,
        zero_add]
    rw [Matrix.mul_assoc, hB, diagonal_mul, hA, Matrix.mul_assoc, Matrix.mul_apply,
      sum_eq_single (i.2 + e)]
    · rw [diagonal_mul, ite_eq_left rfl, one_mul]
      simp only [shift, of_apply, h10]
      by_cases h11 : z = j.2 + e
      · subst h11
        simp
      · simp [h11]
    · intro x _ hx
      rw [diagonal_mul, ite_eq_right hx, zero_mul, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  rw [Matrix.trace]
  simp only [diag_apply, h9, sum_ite_eq', mem_univ, ite_true]
  refine if_congr ⟨fun h => ⟨h1, ?_, h1 ▸ h⟩, fun h => h1 ▸ h.2.2⟩ rfl rfl
  rw [← h]
  have h12 : δ *ᵥ (i.2 + e) + δ *ᵥ (j.2 + e) = 0 := hwe.trans h2
  rw [← add_zero (δ *ᵥ (j.2 + e)), ← h12, add_left_comm, F2.vec_add_self, add_zero]

theorem sandwich_sandwich {k l n : Type} [Fintype k] [Fintype l] (K : Matrix n l ℂ)
    (V : Matrix l k ℂ) (ρ : Matrix k k ℂ) :
    sandwich K K (sandwich V V ρ) = (K * V) * ρ * (K * V)ᴴ := by
  rw [sandwich_apply, sandwich_apply, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **The noisy circuit is the ideal measurement of the parities followed by logical flips**: those
of the faults (`d`, `e`, `g`) and those of the correction for the syndrome `σ`. -/
theorem decode_comp_encoder (hV : IsParityEncoder δ Z X M V)
    (hchk : ∀ p c, Pauli.toMatrix (G.chk c) * (G.C.noisyKraus E p * V) =
      F2.sign ℂ (G.par c ⬝ᵥ G.C.outcomes E p + σ c) • (G.C.noisyKraus E p * V))
    (hZ : ∀ p u, G.Z u * G.C.noisyKraus E p = F2.sign ℂ (u ⬝ᵥ e) • (G.C.noisyKraus E p * Z u))
    (hX : ∀ p w, δ *ᵥ w = 0 →
      G.X w * G.C.noisyKraus E p = F2.sign ℂ (g ⬝ᵥ w) • (G.C.noisyKraus E p * X w))
    (hM : ∀ p v, G.C.noisyKraus E p * M v =
      F2.sign ℂ (v ⬝ᵥ (G.outcome E p + d)) • G.C.noisyKraus E p) :
    G.decode δ E ∘ₗ sandwich V V =
      logicalFlip (G.corrOut σ + d) (G.corrZ σ + e) (G.corrX σ + g) ∘ₗ parityMeasure δ := by
  refine LinearMap.ext fun ρ => ?_
  -- only one result of the final checks occurs
  have hm : ∀ p t, measureAll (fun c => Pauli.toMatrix (G.chk c)) t * (G.C.noisyKraus E p * V) =
      if t = fun c => G.par c ⬝ᵥ G.C.outcomes E p + σ c then G.C.noisyKraus E p * V else 0 := by
    intro p t
    refine ext_of_mulVec_single fun z => ?_
    rw [← mulVec_mulVec, measureAll_mulVec_of_eigen (e := fun c =>
      G.par c ⬝ᵥ G.C.outcomes E p + σ c) fun c => by rw [mulVec_mulVec, hchk, smul_mulVec]]
    split_ifs
    · rfl
    · rw [zero_mulVec]
  rw [← logicalFlip_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, ← sum_readMap hV hZ hX hM, map_sum]
  unfold decode
  simp only [LinearMap.sum_apply]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single fun c => G.par c ⬝ᵥ G.C.outcomes E p + σ c]
  · have hs : (fun c => G.par c ⬝ᵥ G.C.outcomes E p +
        (G.par c ⬝ᵥ G.C.outcomes E p + σ c)) = σ := funext fun c => by
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    simp only [LinearMap.comp_apply, hs]
    refine congrArg _ (congrArg _ ?_)
    rw [sandwich_sandwich, Matrix.mul_assoc _ _ V, hm, ite_eq_left rfl]
  · intro t _ ht
    simp only [LinearMap.comp_apply]
    rw [sandwich_sandwich, Matrix.mul_assoc _ _ V, hm, ite_eq_right ht, Matrix.zero_mul,
      Matrix.zero_mul, map_zero, map_zero]
  · exact fun h => absurd (mem_univ _) h

end ParityGadget

/-! ### Random flips after the ideal measurement -/

section Flips

variable {κ P S : Type} [Fintype κ] [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S]
  {δ : Matrix S P F2} {w : κ → ℝ} {r : κ → (S → F2) × (P → F2) × (P → F2)}

/-- **The ideal measurement of parities followed by random logical flips.** -/
noncomputable def flippedParities (δ : Matrix S P F2) (w : κ → ℝ)
    (r : κ → (S → F2) × (P → F2) × (P → F2)) : Matrix (P → F2) (P → F2) ℂ →ₗ[ℂ]
      Matrix ((S → F2) × (P → F2)) ((S → F2) × (P → F2)) ℂ :=
  ∑ E, (w E : ℂ) • (logicalFlip (r E).1 (r E).2.1 (r E).2.2 ∘ₗ parityMeasure δ)

/-- The parts without flips give the ideal measurement. -/
theorem flippedParities_eq (hw1 : ∑ E, w E = 1) :
    flippedParities δ w r = ((1 - ∑ E with r E ≠ 0, w E : ℝ) : ℂ) • parityMeasure δ +
      ∑ E with r E ≠ 0,
        (w E : ℂ) • (logicalFlip (r E).1 (r E).2.1 (r E).2.2 ∘ₗ parityMeasure δ) := by
  classical
  unfold flippedParities
  rw [← sum_filter_add_sum_filter_not univ fun E => r E ≠ 0, add_comm]
  refine congrArg (· + _) ?_
  have h1 : ∀ E ∈ univ.filter fun E => ¬ r E ≠ 0,
      (w E : ℂ) • (logicalFlip (r E).1 (r E).2.1 (r E).2.2 ∘ₗ parityMeasure δ) =
        (w E : ℂ) • parityMeasure δ := by
    intro E hE
    rw [not_not.1 (mem_filter.1 hE).2]
    exact congrArg _ (by rw [Prod.fst_zero, Prod.snd_zero, Prod.fst_zero, Prod.snd_zero,
      logicalFlip_zero, LinearMap.id_comp])
  rw [sum_congr rfl h1, ← sum_smul, ← Complex.ofReal_sum]
  refine congrArg (fun c : ℝ => (c : ℂ) • parityMeasure δ) ?_
  rw [← hw1, ← sum_filter_add_sum_filter_not univ fun E => r E ≠ 0, add_sub_cancel_left]

/-- **An ideal measurement followed by random flips is faulty** with the probability of a flip. -/
theorem isFaulty_of_logicalFlips (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1) :
    IsFaulty (∑ E with r E ≠ 0, w E) (flippedParities δ w r) (parityMeasure δ) := by
  refine ⟨_, IsCP.sum _ fun E _ => ((isCP_logicalFlip _ _ _).comp
    (isCP_parityMeasure δ)).smul (hw0 E), fun X => ?_, flippedParities_eq hw1⟩
  rw [LinearMap.sum_apply, trace_sum, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun E _ => ?_
  rw [LinearMap.smul_apply, trace_smul, smul_eq_mul, LinearMap.comp_apply, trace_logicalFlip,
    trace_parityMeasure]

/-- **The distance to the ideal measurement in the diamond norm** is at most twice the probability
of a flip. -/
theorem diamondNorm_logicalFlips_sub_le (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1) :
    diamondNorm (flippedParities δ w r - parityMeasure δ) ≤ 2 * ∑ E with r E ≠ 0, w E := by
  set p := ∑ E with r E ≠ 0, w E with hp
  have hp0 : 0 ≤ p := sum_nonneg fun E _ => hw0 E
  have hmeas : diamondNorm (parityMeasure δ) ≤ 1 := diamondNorm_map_le_one (isTP_parityKraus δ)
  have hflip : ∀ d e g, diamondNorm (logicalFlip d e g ∘ₗ parityMeasure δ) ≤ 1 := fun d e g => by
    refine (diamondNorm_comp_le _ _).trans ?_
    rw [logicalFlip_eq]
    exact (mul_le_mul (diamondNorm_map_le_one (isTP_flipMatrix d e g)) hmeas (diamondNorm_nonneg _)
      one_pos.le).trans_eq (one_mul 1)
  have h1 : flippedParities δ w r - parityMeasure δ = ∑ E with r E ≠ 0,
      (w E : ℂ) • (logicalFlip (r E).1 (r E).2.1 (r E).2.2 ∘ₗ parityMeasure δ) -
        (p : ℂ) • parityMeasure δ := by
    rw [flippedParities_eq hw1, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  rw [h1]
  refine (diamondNorm_sub_le _ _).trans ?_
  have h2 : diamondNorm (∑ E with r E ≠ 0,
      (w E : ℂ) • (logicalFlip (r E).1 (r E).2.1 (r E).2.2 ∘ₗ parityMeasure δ)) ≤ p := by
    refine (diamondNorm_sum_le _ _).trans (sum_le_sum fun E _ => ?_)
    rw [diamondNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hw0 E)]
    exact mul_le_of_le_one_right (hw0 E) (hflip _ _ _)
  have h3 : diamondNorm ((p : ℂ) • parityMeasure δ) ≤ p := by
    rw [diamondNorm_smul, Complex.norm_real, Real.norm_of_nonneg hp0]
    exact mul_le_of_le_one_right hp0 hmeas
  linarith

end Flips
