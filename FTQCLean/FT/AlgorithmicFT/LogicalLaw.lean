/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Threshold

/-!
# The output law of the physical circuit without noise

Let `L.withExtraction` be the physical circuit of a logical circuit `L` of transversal gates on
blocks of a CSS code with the logical qubits `Λ`. Without noise, the logical outputs of the blocks
have the law of `|Λ|` independent runs of the circuit `L`: the outputs of the logical qubits with
different labels `ℓ` are independent, and the outputs with the label `ℓ` have the law of the
outcomes of `L`. With the threshold theorem this gives the statement of algorithmic fault tolerance:
the decoded outputs of the noisy physical circuit have almost the law of the outcomes of the
logical circuit.

Source: Zhou et al. (`2406.17653v2`), Theorem 1.

## Main definitions

* `TimedCircuit.outcomeLaw`: the law of the outcomes of the blocks in the logical circuit.

## Main statements

* `TimedCircuit.outputParities_mulVec_eq_zero_iff`: the reliable parities of the physical circuit
  are the reliable parities of the logical circuit, separately for each logical qubit.
* `TimedCircuit.cleanObsLaw_withExtraction`: the law of the outputs without noise.
* `TimedCircuit.tvDist_withExtraction_outcomeLaw_le`: the threshold theorem.
-/

open Matrix Finset FlatCircuit QuantumCircuit ComposableFT

namespace TimedCircuit

variable {β ι K Λ : Type} [DecidableEq β] [DecidableEq ι] [DecidableEq K] [Fintype β] [Fintype ι]
  [Fintype K] [Fintype Λ] [DecidableEq Λ] {L : TimedCircuit β} {pb mb : β → CheckBasis}
  {τ : K → CheckBasis} {H : Matrix K ι F2} {D : ℕ} {col : K → ι → Fin D}
  {G : CheckBasis → Matrix Λ ι F2} {r c d : ℕ}

section Logical

/-- The outcomes of the blocks in the logical circuit. The outcome of a block that is not measured
is `0`. -/
noncomputable def outcomeData (L : TimedCircuit β) : DetectorData L.flat Empty β where
  det d := d.elim
  obs b := parityMask (Pi.single b 1) L.flat

/-- **The law of the outcomes of the logical circuit** without noise, for blocks prepared in the
bases `pb`. -/
noncomputable def outcomeLaw (L : TimedCircuit β) (pb : β → CheckBasis) : (β → F2) → ℝ :=
  cleanObsLawAt L.flat L.outcomeData (vecMulVec (productKet pb) (star (productKet pb))) 0

/-- The parities of the outcomes that the logical circuit determines. -/
noncomputable def outcomeParities (L : TimedCircuit β) (pb mb : β → CheckBasis) :
    Matrix (CheckBasis × (β → F2)) β F2 :=
  reliableParities mb (fun b => L.logicalRegion (mb b) (Pi.single b 1)) pb

omit [Fintype β] in
/-- The regions of the logical circuit. -/
theorem isRegion_logicalRegion (hL : L.IsTransversal pb mb) {t : CheckBasis} {v : β → F2}
    (hv : ∀ b, v b ≠ 0 → mb b = t) :
    L.IsRegion (fun _ _ => t) v (L.logicalRegion t v) where
  last := logicalRegion_last
  pull := (isLogicalRegion_logicalRegion hL hv).pull
  stay n hn b h := ⟨rfl, (isLogicalRegion_logicalRegion hL hv).stay n hn b h⟩

omit [Fintype β] in
theorem isRegion_outcome (hL : L.IsTransversal pb mb) (b : β) :
    L.IsRegion (fun _ _ => mb b) (Pi.single b 1) (L.logicalRegion (mb b) (Pi.single b 1)) := by
  refine isRegion_logicalRegion hL fun b' hb' => ?_
  by_contra h
  exact hb' (Pi.single_eq_of_ne (fun h' => h (by rw [h'])) _)

theorem isProbDist_outcomeLaw (hL : L.IsTransversal pb mb) : IsProbDist (L.outcomeLaw pb) :=
  isProbDist_cleanObsLaw_of_typed (σd := nofun) (Ud := nofun) (Rd := nofun) (fun d => d.elim)
    (fun _ => rfl) (fun d => d.elim) (isRegion_outcome hL) fun d => d.elim

theorem outcomeLaw_add (hL : L.IsTransversal pb mb) {v : β → F2}
    (hv : L.outcomeParities pb mb *ᵥ v = 0) (o : β → F2) :
    L.outcomeLaw pb (o + v) = L.outcomeLaw pb o :=
  cleanObsLaw_add_of_typed (σd := nofun) (Ud := nofun) (Rd := nofun) (fun d => d.elim)
    (fun _ => rfl) (fun d => d.elim) (isRegion_outcome hL) (fun d => d.elim) v hv o

theorem outcomeLaw_eq_zero (hL : L.IsTransversal pb mb) {o : β → F2}
    (ho : L.outcomeParities pb mb *ᵥ o ≠ 0) : L.outcomeLaw pb o = 0 :=
  cleanDetObsProb_eq_zero_of_not_reliable (σd := nofun) (Ud := nofun) (Rd := nofun)
    (fun d => d.elim) (fun _ => rfl) (fun d => d.elim) (isRegion_outcome hL) 0 o ho

/-- Reliable parities of the logical circuit. -/
theorem isReliable_outcome_iff {t : CheckBasis} {a : β → F2} :
    IsReliable mb (fun b => L.logicalRegion (mb b) (Pi.single b 1)) pb t a ↔
      (∀ b, a b ≠ 0 → mb b = t) ∧ ∀ b, L.logicalRegion t a 0 b ≠ 0 → pb b = t := by
  refine and_congr_right fun ha => ?_
  rw [sum_smul_logicalRegion ha (Nat.zero_le _)]

end Logical

omit [DecidableEq ι] [DecidableEq K] [Fintype β] [Fintype Λ] [DecidableEq Λ] in
/-- At the start, the region of a logical output does not touch the ancillas of the checks of the
other type. -/
theorem outputRegion_zero_inr (hGH : ∀ t l j, τ j ≠ t → H j ⬝ᵥ G t l = 0) (o : β × Λ)
    {k : Fin L.N} {b : β} {j : K} (hj : τ j ≠ mb o.1) :
    L.outputRegion mb τ H col G o 0 (.inr (k, b, j)) = 0 := by
  have h1 : (∑ i, if 0 < (k : ℕ) ∨ 0 = (k : ℕ) ∧ 0 ≤ slot τ col j i then
      H j i * G (mb o.1) o.2 i else 0) = 0 := by
    rw [← hGH (mb o.1) o.2 j hj]
    exact sum_congr rfl fun i _ => ite_eq_left (by omega)
  simp only [outputRegion, blockRegion, region, Nat.zero_div, Nat.zero_mod, hj, ite_false, h1,
    mul_zero, ite_self]

omit [DecidableEq ι] [DecidableEq K] [DecidableEq Λ] in
/-- **The reliable parities of the physical circuit** are the reliable parities of the logical
circuit, separately for each logical qubit. -/
theorem outputParities_mulVec_eq_zero_iff (hG : ∀ t, LinearIndependent F2 (G t))
    (hGH : ∀ t l j, τ j ≠ t → H j ⬝ᵥ G t l = 0) {o : β × Λ → F2} :
    L.outputParities pb mb τ H col G *ᵥ o = 0 ↔
      ∀ l, L.outcomeParities pb mb *ᵥ (fun b => o (b, l)) = 0 := by
  classical
  simp only [outputParities, outcomeParities, reliableParities_mulVec_eq_zero_iff]
  constructor
  · intro h l t a ha
    obtain ⟨ha1, ha2⟩ := isReliable_outcome_iff.1 ha
    have hsum : ∀ V : β × Λ → F2, ∑ o, (if o.2 = l then a o.1 else 0) * V o =
        ∑ b, a b * V (b, l) := fun V => by
      simp [Fintype.sum_prod_type, ite_mul]
    refine (hsum o).symm.trans (h t (fun o => if o.2 = l then a o.1 else 0)
      ⟨fun o ho => ha1 o.1 fun h0 => ho (by simp [h0]), fun q hq => ?_⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hq
    rw [hsum fun o => L.outputRegion mb τ H col G o 0 q] at hq
    rcases q with ⟨b, i⟩ | ⟨k, b, j⟩
    · refine ha2 b fun h0 => hq ?_
      rw [← sum_smul_logicalRegion ha1 (Nat.zero_le _), Finset.sum_apply] at h0
      rw [← zero_mul (G t l i), ← h0, sum_mul]
      refine sum_congr rfl fun b' _ => ?_
      by_cases hb' : a b' = 0
      · simp [hb']
      · simp [outputRegion, blockRegion, region, ha1 b' hb', mul_assoc]
    · by_contra hj
      refine hq (sum_eq_zero fun b' _ => ?_)
      by_cases hb' : a b' = 0
      · rw [hb', zero_mul]
      · rw [outputRegion_zero_inr hGH, mul_zero]
        exact fun h0 => hj (h0.trans (ha1 b' hb'))
  · intro h t a ha
    rw [dotProduct, Fintype.sum_prod_type, sum_comm]
    exact sum_eq_zero fun l _ => h l t (fun b => a (b, l)) (isReliable_outcome_iff.2
      ⟨fun b hb => ha.1 (b, l) hb, fun b hb => eq_of_logicalRegion_ne_zero (hG t) ha l hb⟩)

/-- **Without noise, the logical outputs are independent runs of the logical circuit**, one for each
logical qubit of the code. -/
theorem cleanObsLaw_withExtraction (hcol : IsSchedule τ H col) (hL : L.IsTransversal pb mb)
    (hG : ∀ t, LinearIndependent F2 (G t)) (hGH : ∀ t l j, τ j ≠ t → H j ⬝ᵥ G t l = 0)
    (hcss : ∀ j j', τ j ≠ τ j' → H j ⬝ᵥ H j' = 0) :
    cleanObsLawAt _ (L.detectorData pb mb τ H col hcol G) (L.physicalInput pb τ) 0 =
      fun o => ∏ l, L.outcomeLaw pb fun b => o (b, l) := by
  classical
  have hbd := fun (d : Fin L.N × β × K) q => eq_of_detectorRegion_ne_zero (col := col) hL hcss d q
  have h1 := isRegion_detector (H := H) hcol hL
  have h2 := isRegion_output (H := H) (G := G) hcol hL
  have hπ : IsProbDist fun o : β × Λ → F2 => ∏ l, L.outcomeLaw pb fun b => o (b, l) := by
    refine ⟨fun o => prod_nonneg fun l _ => (isProbDist_outcomeLaw hL).nonneg _, ?_⟩
    let e : (β × Λ → F2) ≃ (Λ → β → F2) :=
      { toFun := fun o l b => o (b, l)
        invFun := fun o p => o p.2 p.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine (e.sum_comp fun o => ∏ l, L.outcomeLaw pb (o l)).trans ?_
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun l _ => (isProbDist_outcomeLaw hL).sum_eq_one
  funext o
  have h3 := (isProbDist_cleanObsLaw_of_typed
    (δ := L.detectorData pb mb τ H col hcol G) (fun _ => rfl) (fun _ => rfl) h1 h2
      hbd).eq_uniform_of_invariant (L.outputParities pb mb τ H col G)
      (cleanObsLaw_add_of_typed (fun _ => rfl) (fun _ => rfl) h1 h2 hbd)
      (fun o => cleanDetObsProb_eq_zero_of_not_reliable (fun _ => rfl) (fun _ => rfl) h1 h2 0 o)
      o
  refine h3.trans (hπ.eq_uniform_of_invariant (L.outputParities pb mb τ H col G) (fun v hv o => ?_)
    (fun o ho => ?_) o).symm
  · rw [outputParities_mulVec_eq_zero_iff hG hGH] at hv
    exact prod_congr rfl fun l _ => outcomeLaw_add hL (hv l) _
  · rw [ne_eq, outputParities_mulVec_eq_zero_iff hG hGH] at ho
    push Not at ho
    obtain ⟨l, hl⟩ := ho
    exact prod_eq_zero (mem_univ l) (outcomeLaw_eq_zero hL hl)

/-- **Algorithmic fault tolerance of transversal circuits.** Under the conditions of
`tvDist_withExtraction_le`, the joint law of the decoded logical outputs of the noisy physical
circuit is close to the law of independent runs of the logical circuit, one for each logical qubit
of the code. -/
theorem tvDist_withExtraction_outcomeLaw_le (hcol : IsSchedule τ H col) (hL : L.IsTransversal pb mb)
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
      (liftIdeal fun o => ∏ l, L.outcomeLaw pb fun b => o (b, l)) ≤
      16 * L.spacetimeVolume ι K D /
        (1 - √(p / aftThreshold D r c)) *
          (p / aftThreshold D r c) ^ ((d : ℝ) / (2 * (max 1 (r / 2) : ℕ))) := by
  rw [← cleanObsLaw_withExtraction hcol hL hG hGH hcss]
  exact tvDist_withExtraction_le hcol hL hG hGH hcss hr hc hd0 hd hdec hw hp0 hp

end TimedCircuit
