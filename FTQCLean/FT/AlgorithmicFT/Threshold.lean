/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Degree
import FTQCLean.FT.AlgorithmicFT.Propagation
import FTQCLean.FT.Counting.Peierls.ActiveFaults

/-!
# The threshold theorem of algorithmic fault tolerance for transversal circuits

Let `L` be a logical circuit of transversal gates on blocks of a CSS code with sparse checks. In the
physical circuit `L.withExtraction` every step of `L` is followed by one round of syndrome
extraction with noisy gates, noisy ancillas and noisy measurements. All detectors of the circuit are
decoded together. We prove that the law of the decoded logical outputs is close to the law without
noise: below a threshold that depends only on the row weight `r` and the column weight `c` of the
checks and on the number `D` of gate steps, the total variation distance is at most the spacetime
volume times a number that decays exponentially with the distance `d` of the code. The number of
rounds per logical step is one and does not grow with `d`.

Source: Zhou et al. (`2406.17653v2`), Theorem 1 and Supplementary Theorems 10 and 11.

* **Noise.** The theorem holds for every local stochastic noise on the faults of the physical
  circuit, and hence for circuit-level depolarizing noise.
* **Outputs.** The output of a single logical measurement can be random, and then a decoder cannot
  protect it. The theorem compares the joint laws of all outputs.
* **Scope restriction (gates).** The logical circuit consists of preparations and measurements in
  the `X` and the `Z` basis, idle steps and transversal `CNOT` gates. The source also treats the
  transversal gates `H` and `S`, magic states at the input and operations that depend on earlier
  outcomes.

## Main definitions

* `TimedCircuit.decodingDegree`, `TimedCircuit.aftThreshold`, `TimedCircuit.spacetimeVolume`: the
  constants.
* `TimedCircuit.outputParities`: the reliable parities of the logical outputs.

## Main statements

* `TimedCircuit.failProb_withExtraction_le`: the probability that a reliable parity is wrong.
* `TimedCircuit.tvDist_withExtraction_le`: the distance of the output laws, for local stochastic
  noise.
* `TimedCircuit.tvDist_withExtraction_depolarizing_le`: for circuit-level depolarizing noise.
-/

open Matrix Finset FlatCircuit QuantumCircuit ComposableFT

namespace TimedCircuit

instance instDecidableEqMech {ι : Type} [DecidableEq ι] (C : TimedCircuit ι) : DecidableEq C.Mech :=
  inferInstance

section Volume

variable {ι : Type} [DecidableEq ι] [Fintype ι] (C : TimedCircuit ι)

/-- The faults at the operations of the circuit. -/
def activeFaults : Finset C.Mech := {μ | μ.2.1 ∈ C.ops μ.1}

/-- If every step has at most `M` operations, the number of faults at the operations of the circuit
is at most `16` times the number of steps times `M`. -/
theorem card_activeFaults_le {M : ℕ} (hM : ∀ n, #(C.ops n) ≤ M) :
    #C.activeFaults ≤ 16 * (C.N * M) := by
  classical
  have hcard : Fintype.card ((F2 × F2) × (F2 × F2)) = 16 := by decide
  have h1 : C.activeFaults = univ.biUnion fun n : Fin C.N =>
      {n} ×ˢ C.ops n ×ˢ (univ : Finset ((F2 × F2) × (F2 × F2))) := by
    ext ⟨n, op, P⟩
    simp [activeFaults]
  rw [h1]
  refine (card_biUnion_le_card_mul _ _ (M * 16) fun n _ => ?_).trans_eq ?_
  · rw [card_product, card_product, card_singleton, one_mul, card_univ, hcard]
    exact Nat.mul_le_mul_right _ (hM n)
  · rw [card_univ, Fintype.card_fin]
    ring

variable {C} {D O R : Type} [Fintype D] [Fintype O] [Fintype R]

/-- A fault at an operation that the circuit does not contain flips nothing. -/
theorem flipVec_eq_zero_of_notMem_activeFaults {μ : C.Mech} (hμ : μ ∉ C.activeFaults) :
    C.faultModel.flipVec μ = 0 := by
  have h : μ.2.1 ∉ C.ops μ.1 := fun h => hμ (mem_filter.2 ⟨mem_univ _, h⟩)
  have h1 : C.faultModel.pauli μ = 1 := ite_eq_right h
  change C.flat.pauliFlipVec _ (C.faultModel.pauli μ) + 0 = 0
  rw [h1, pauliFlipVec_one, add_zero]

/-- The columns of the decoding problem at a fault that flips nothing are zero. -/
theorem mapObs_dem_eq_zero_of_flipVec_eq_zero (k : FlatCircuit ι) (δ : DetectorData k D O)
    (Λ : FaultModel k) (A : Matrix R O F2) {μ : Λ.Mech} (hμ : Λ.flipVec μ = 0) :
    (∀ d, ((dem k δ Λ).mapObs A).H d μ = 0) ∧ ∀ o, ((dem k δ Λ).mapObs A).L o μ = 0 := by
  have h1 : ∀ d, (dem k δ Λ).H d μ = 0 := fun d => by
    rw [dem_H_apply, hμ, mulVec_zero, Pi.zero_apply]
  have h2 : ∀ o, (dem k δ Λ).L o μ = 0 := fun o => by
    rw [dem_L_apply, hμ, mulVec_zero, Pi.zero_apply]
  refine ⟨h1, fun o => ?_⟩
  change ∑ o', A o o' * (dem k δ Λ).L o' μ = 0
  exact sum_eq_zero fun o' _ => mul_eq_zero_of_right _ (h2 o')

omit [Fintype ι] in
/-- The rate of a fault is at most the strength of the noise. -/
theorem faultRate_le_of_le {q : ℕ → ℝ} {p : ℝ} (hq0 : ∀ n, 0 ≤ q n) (hqp : ∀ n, q n ≤ p)
    (μ : C.Mech) : C.faultRate q μ ≤ p := by
  have hp0 := (hq0 0).trans (hqp 0)
  unfold faultRate
  split_ifs
  · refine (mul_le_of_le_one_right (hq0 _) ?_).trans (hqp _)
    cases μ.2.1 <;> simp only [TimedOp.errorProb] <;> split_ifs <;> norm_num
  · exact hp0

/-- Circuit-level depolarizing noise of strength at most `p` is local stochastic noise of rate
`p`. -/
theorem isLocalStochastic_depolWeight_of_le {q : ℕ → ℝ} {p : ℝ} (hq0 : ∀ n, 0 ≤ q n)
    (hqp : ∀ n, q n ≤ p) (hp1 : p ≤ 1) : IsLocalStochastic (C.depolWeight q) fun _ => p :=
  (isLocalStochastic_depolWeight _ hq0 fun n => (hqp n).trans hp1).mono fun μ =>
    faultRate_le_of_le hq0 hqp μ

end Volume

section Threshold

/-- A bound for the number of faults that share a detector with a fault. -/
def decodingDegree (D r c : ℕ) : ℕ :=
  (4 * D + 5) * (2 * r + 4 * (1 + r * c)) * 32 * (12 * (1 + c + r * c))

theorem decodingDegree_pos (D r c : ℕ) : 1 ≤ decodingDegree D r c :=
  Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    (by omega))

/-- **The threshold** `(2 e Δ)⁻²`, where `Δ` is the bound `decodingDegree D r c`. It does not depend
on the size of the code and of the circuit. -/
noncomputable def aftThreshold (D r c : ℕ) : ℝ :=
  ((2 * Real.exp 1 * (decodingDegree D r c : ℝ)) ^ 2)⁻¹

theorem aftThreshold_pos (D r c : ℕ) : 0 < aftThreshold D r c := by
  have : (0 : ℝ) < decodingDegree D r c := Nat.cast_pos.2 (decodingDegree_pos D r c)
  unfold aftThreshold
  positivity

variable {β ι K Λ : Type} [DecidableEq β] [DecidableEq ι] [DecidableEq K] [Fintype β] [Fintype ι]
  [Fintype K] [Fintype Λ] [DecidableEq Λ] {L : TimedCircuit β} {pb mb : β → CheckBasis}
  {τ : K → CheckBasis} {H : Matrix K ι F2} {D : ℕ} {col : K → ι → Fin D}
  {G : CheckBasis → Matrix Λ ι F2} {r c d : ℕ}

/-- **The spacetime volume** of the physical circuit: `2 D + 2` steps for each step of the logical
circuit, and in each step one place for every data qubit and every check of every block. -/
def spacetimeVolume (L : TimedCircuit β) (ι K : Type) [Fintype ι] [Fintype K] (D : ℕ) : ℕ :=
  (2 * D + 2) * L.N * (Fintype.card β * (Fintype.card ι + Fintype.card K))

omit [Fintype Λ] [DecidableEq Λ] in
/-- Each step has at most one operation per data qubit and per check. -/
theorem card_withExtraction_ops_le (hcol : IsSchedule τ H col) (n : ℕ) :
    #((L.withExtraction τ H col hcol).ops n) ≤
      Fintype.card β * (Fintype.card ι + Fintype.card K) := by
  have hcard : Fintype.card ((β × ι) ⊕ (β × K)) =
      Fintype.card β * (Fintype.card ι + Fintype.card K) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, mul_add]
  have hne : ∀ op : TimedOp (L.PhysicalQubit ι K), op.support.Nonempty := fun op => by
    cases op <;> simp [TimedOp.support]
  choose g hg using hne
  rw [← hcard]
  refine card_le_card_of_injOn (fun op => (g op).map _root_.id Prod.snd) (fun _ _ => mem_univ _)
    fun op hop op' hop' h => ?_
  by_contra hne
  refine disjoint_left.1 ((L.withExtraction τ H col hcol).disjoint n op hop op' hop' hne) (hg op) ?_
  suffices h1 : g op = g op' from h1 ▸ hg op'
  have h1 := hg op
  have h2 := hg op'
  have h3 := (mem_withExtraction_ops.1 hop)
  have h4 := (mem_withExtraction_ops.1 hop')
  simp only at h
  generalize g op = q at h h1 ⊢
  generalize g op' = q' at h h2 ⊢
  rcases q with q | ⟨k, b, j⟩ <;> rcases q' with q' | ⟨k', b', j'⟩ <;>
    simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, id_eq,
      Prod.mk.injEq] at h ⊢
  · exact h
  · exact ⟨Fin.ext ((eq_and_live_of_mem_support h3 h1).1.symm.trans
      (eq_and_live_of_mem_support h4 h2).1), h⟩

/-- The parities of the logical outputs that are determined by the logical circuit. -/
noncomputable def outputParities (L : TimedCircuit β) (pb mb : β → CheckBasis) (τ : K → CheckBasis)
    (H : Matrix K ι F2) (col : K → ι → Fin D) (G : CheckBasis → Matrix Λ ι F2) :
    Matrix (CheckBasis × (β × Λ → F2)) (β × Λ) F2 :=
  reliableParities (fun o => mb o.1) (L.outputRegion mb τ H col G) (L.physicalBasis pb τ)

/-- The state of the physical qubits before the first step: every data qubit in the basis state in
which its block is prepared, every ancilla in the basis state of its check. -/
noncomputable def physicalInput (L : TimedCircuit β) (pb : β → CheckBasis) (τ : K → CheckBasis) :
    Matrix (L.PhysicalQubit ι K → F2) (L.PhysicalQubit ι K → F2) ℂ :=
  vecMulVec (productKet (L.physicalBasis pb τ)) (star (productKet (L.physicalBasis pb τ)))

/-- **The probability that a reliable parity of the outputs is wrong after decoding.** -/
theorem failProb_withExtraction_le (hcol : IsSchedule τ H col) (hL : L.IsTransversal pb mb)
    (hG : ∀ t, LinearIndependent F2 (G t)) (hGH : ∀ t l j, τ j ≠ t → H j ⬝ᵥ G t l = 0)
    (hcss : ∀ j j', τ j ≠ τ j' → H j ⬝ᵥ H j' = 0) (hr : ∀ j, hammingNorm (H j) ≤ r)
    (hc : ∀ i, #{j | H j i ≠ 0} ≤ c) (hd0 : 0 < d)
    (hd : ∀ t l (e : ι → F2), (∀ j, τ j = t → e ⬝ᵥ H j = 0) → e ⬝ᵥ G t l ≠ 0 → d ≤ hammingNorm e)
    {dec : Decoder (dem _ (L.detectorData pb mb τ H col hcol G)
      (L.withExtraction τ H col hcol).faultModel)} (hdec : dec.IsClusterHalving)
    {w : Finset (L.withExtraction τ H col hcol).Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (hp : p < aftThreshold D r c) :
    failProb (dec.mapObs (L.outputParities pb mb τ H col G)) w ≤
      16 * L.spacetimeVolume ι K D /
        (1 - √(p / aftThreshold D r c)) *
          (p / aftThreshold D r c) ^ ((d : ℝ) / (2 * (max 1 (r / 2) : ℕ))) := by
  set M := AFT.AFTModel.ofLDPC ((dem _ (L.detectorData pb mb τ H col hcol G)
    (L.withExtraction τ H col hcol).faultModel).mapObs (L.outputParities pb mb τ H col G)) hd0
      (t := max 1 (r / 2)) (by omega)
      (fun f hf => le_mul_hammingNorm_of_isLogical hcol hL hG hGH hcss hr hd hf)
      (hammingNorm_row_le hcol hL hr hc) (hammingNorm_col_le hcol hL hr hc)
      (decodingDegree_pos D r c) (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) le_rfl with hM
  have hthr : aftThreshold D r c = M.threshold := rfl
  rw [hthr] at hp ⊢
  have hx := (M.decay_lt_one_iff hp0).2 hp
  have h1 := Decoder.IsClusterHalving.prob_logicalFail_le_of_active
    (dec := dec.mapObs (L.outputParities pb mb τ H col G)) (A := activeFaults _) hdec
      M.degree_le M.hΔ_pos M.distGE_effDist M.effDist_pos
      (fun μ hμ => mapObs_dem_eq_zero_of_flipVec_eq_zero _ _ _ _
        (flipVec_eq_zero_of_notMem_activeFaults hμ)) hw hx
  rw [← M.sqrt_div_threshold hp0] at h1 hx
  set y := p / M.threshold
  have hy0 : 0 ≤ y := div_nonneg hp0 M.threshold_pos.le
  have hy1 : y ≤ 1 := (div_le_one M.threshold_pos).2 hp.le
  have hpow : √y ^ M.effDist ≤ y ^ ((d : ℝ) / (2 * (max 1 (r / 2) : ℕ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy0]
    refine Real.rpow_le_rpow_of_exponent_ge_of_imp hy0 hy1
      (M.cast_div_two_mul_le_effDist_div_two.trans_eq (by ring)) fun _ h => absurd h ?_
    have : (0 : ℝ) < M.effDist := Nat.cast_pos.2 M.effDist_pos
    positivity
  have hΔ : (1 : ℝ) ≤ Real.exp 1 * M.Δ :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (Nat.one_le_cast.2 M.hΔ_pos)
  have hA : (#(activeFaults (L.withExtraction τ H col hcol)) : ℝ) / (Real.exp 1 * M.Δ) ≤
      16 * L.spacetimeVolume ι K D :=
    (div_le_self (Nat.cast_nonneg _) hΔ).trans (by
      exact_mod_cast card_activeFaults_le (L.withExtraction τ H col hcol)
        (card_withExtraction_ops_le hcol))
  have h2 : 0 < 1 - √y := sub_pos.2 hx
  refine h1.trans ?_
  rw [mul_div_right_comm]
  refine mul_le_mul (div_le_div_of_nonneg_right hA h2.le) hpow (by positivity) ?_
  exact div_nonneg (by positivity) h2.le

/-- **The threshold theorem of algorithmic fault tolerance for transversal circuits.** Let a
logical circuit of transversal gates act on blocks of a CSS code with check weights at most `r`, at
most `c` checks on each qubit and distance at least `d`, with one round of noisy syndrome extraction
after each step. Let the noise be local stochastic with rate `p` below `aftThreshold D r c`. If all
syndromes are decoded together by a decoder of least weight, or by any cluster-halving decoder, the
joint law of the corrected logical outputs differs from the law without noise by at most the
spacetime volume times `16 (p / p₀) ^ (d / (2 max 1 (r / 2))) / (1 - √(p / p₀))` in total
variation. -/
theorem tvDist_withExtraction_le (hcol : IsSchedule τ H col) (hL : L.IsTransversal pb mb)
    (hG : ∀ t, LinearIndependent F2 (G t)) (hGH : ∀ t l j, τ j ≠ t → H j ⬝ᵥ G t l = 0)
    (hcss : ∀ j j', τ j ≠ τ j' → H j ⬝ᵥ H j' = 0) (hr : ∀ j, hammingNorm (H j) ≤ r)
    (hc : ∀ i, #{j | H j i ≠ 0} ≤ c) (hd0 : 0 < d)
    (hd : ∀ t l (e : ι → F2), (∀ j, τ j = t → e ⬝ᵥ H j = 0) → e ⬝ᵥ G t l ≠ 0 → d ≤ hammingNorm e)
    {dec : Decoder (dem _ (L.detectorData pb mb τ H col hcol G)
      (L.withExtraction τ H col hcol).faultModel)} (hdec : dec.IsClusterHalving)
    {w : Finset (L.withExtraction τ H col hcol).Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (hp : p < aftThreshold D r c) :
    tvDist (mixedDecodedOutLaw _ (L.detectorData pb mb τ H col hcol G)
        (L.withExtraction τ H col hcol).faultModel dec 0 (L.physicalInput pb τ) w)
      (liftIdeal (cleanObsLawAt _ (L.detectorData pb mb τ H col hcol G) (L.physicalInput pb τ) 0)) ≤
      16 * L.spacetimeVolume ι K D /
        (1 - √(p / aftThreshold D r c)) *
          (p / aftThreshold D r c) ^ ((d : ℝ) / (2 * (max 1 (r / 2) : ℕ))) := by
  have hbd := fun (d : Fin L.N × β × K) q => eq_of_detectorRegion_ne_zero (col := col) hL hcss d q
  have h1 := isRegion_detector (H := H) hcol hL
  have h2 := isRegion_output (H := H) (G := G) hcol hL
  exact (tvDist_mixedDecodedOutLaw_le_reliable _ _ _ hdec.1 _ 0
    (fun d o hne => cleanDetObsProb_eq_zero_of_typed (fun _ => rfl) (fun _ => rfl) h1 h2 hbd d o
      hne)
    (isProbDist_cleanObsLaw_of_typed (fun _ => rfl) (fun _ => rfl) h1 h2 hbd)
    (L.outputParities pb mb τ H col G)
    (cleanObsLaw_add_of_typed (fun _ => rfl) (fun _ => rfl) h1 h2 hbd) hw.nonneg
    hw.sum_eq_one).trans
      (failProb_withExtraction_le hcol hL hG hGH hcss hr hc hd0 hd hdec hw hp0 hp)

/-- **The threshold theorem for circuit-level depolarizing noise**: as in
`tvDist_withExtraction_le`, for independent errors of strength at most `p` after each preparation,
gate and idle step and before each measurement. -/
theorem tvDist_withExtraction_depolarizing_le (hcol : IsSchedule τ H col)
    (hL : L.IsTransversal pb mb) (hG : ∀ t, LinearIndependent F2 (G t))
    (hGH : ∀ t l j, τ j ≠ t → H j ⬝ᵥ G t l = 0) (hcss : ∀ j j', τ j ≠ τ j' → H j ⬝ᵥ H j' = 0)
    (hr : ∀ j, hammingNorm (H j) ≤ r) (hc : ∀ i, #{j | H j i ≠ 0} ≤ c) (hd0 : 0 < d)
    (hd : ∀ t l (e : ι → F2), (∀ j, τ j = t → e ⬝ᵥ H j = 0) → e ⬝ᵥ G t l ≠ 0 → d ≤ hammingNorm e)
    {dec : Decoder (dem _ (L.detectorData pb mb τ H col hcol G)
      (L.withExtraction τ H col hcol).faultModel)} (hdec : dec.IsClusterHalving)
    {q : ℕ → ℝ} {p : ℝ} (hq0 : ∀ n, 0 ≤ q n) (hqp : ∀ n, q n ≤ p) (hp1 : p ≤ 1)
    (hp : p < aftThreshold D r c) :
    tvDist (mixedDecodedOutLaw _ (L.detectorData pb mb τ H col hcol G)
        (L.withExtraction τ H col hcol).faultModel dec 0 (L.physicalInput pb τ)
          ((L.withExtraction τ H col hcol).depolWeight q))
      (liftIdeal (cleanObsLawAt _ (L.detectorData pb mb τ H col hcol G) (L.physicalInput pb τ) 0)) ≤
      16 * L.spacetimeVolume ι K D /
        (1 - √(p / aftThreshold D r c)) *
          (p / aftThreshold D r c) ^ ((d : ℝ) / (2 * (max 1 (r / 2) : ℕ))) :=
  tvDist_withExtraction_le hcol hL hG hGH hcss hr hc hd0 hd hdec
    (isLocalStochastic_depolWeight_of_le hq0 hqp hp1) ((hq0 0).trans (hqp 0)) hp

end Threshold

end TimedCircuit
