/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Detectors
import FTQCLean.FT.Noise.Models.TimedDepolarizing

/-!
# The distance of a transversal circuit with one round of syndrome extraction per step

Zhou et al. (`2406.17653v2`) prove that transversal circuits keep the distance of the code, although
each step has only one round of syndrome extraction. This file proves this for circuit-level noise:
if a set of faults triggers no detector and flips a reliable parity of the logical outputs, it has
at least `d / max 1 (r / 2)` faults, where `d` is the distance of the code and `r` the largest
weight of a check. The factor is the size of the error that one faulty ancilla can spread to the
data qubits.

**The proof.** Fix a reliable parity `a` of the outputs, of type `t`. For a vector `w` over the
qubits of a block, let `flip w` be the flip of the parity in which each outcome of the measured
blocks `a` has the coefficients `w`.

* Each fault flips this parity by `c ⬝ᵥ w`, where the vector `c` has weight at most
  `max 1 (r / 2)`, if `w` is orthogonal to the checks of the other type. So `flip w = E ⬝ᵥ w` for a
  vector `E` whose weight is at most the number of faults times this factor.
* If `w` is a check of type `t`, the parity is a sum of detectors, so `E ⬝ᵥ w = 0`.
* So `E` commutes with all checks of type `t`. If it flips a logical operator of type `t`, its
  weight is at least `d`.

## Main statements

* `TimedCircuit.exists_forall_flip_eq_dotProduct`: the vector `E`.
* `TimedCircuit.sum_detector_syndrome_eq_zero`: the sum of detectors.
* `TimedCircuit.le_mul_hammingNorm_of_isLogical`: the distance.
-/

open Matrix Finset FlatCircuit QuantumCircuit

namespace TimedCircuit

section Flip

variable {ι : Type} [DecidableEq ι] [Fintype ι] {C : TimedCircuit ι}

/-- The change of the outcomes in a set of faults. -/
noncomputable def totalFlip (C : TimedCircuit ι) (f : C.Mech → F2) : Fin C.flat.numMeas → F2 :=
  ∑ μ, f μ • C.faultModel.flipVec μ

theorem mulVec_dem_H {D O : Type} [Fintype D] [Fintype O] (δ : DetectorData C.flat D O)
    (f : C.Mech → F2) (d : D) :
    ((dem C.flat δ C.faultModel).H *ᵥ f) d = δ.det d ⬝ᵥ C.totalFlip f := by
  rw [totalFlip, dotProduct_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_comm]
  rfl

theorem mulVec_dem_L {D O : Type} [Fintype D] [Fintype O] (δ : DetectorData C.flat D O)
    (f : C.Mech → F2) (o : O) :
    ((dem C.flat δ C.faultModel).L *ᵥ f) o = δ.obs o ⬝ᵥ C.totalFlip f := by
  rw [totalFlip, dotProduct_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_comm]
  rfl

/-- A set of faults is an undetected logical error for the parities `A` of the observables iff it
flips no detector and flips one of the parities. -/
theorem isLogical_mapObs_dem_iff {D O R : Type} [Fintype D] [Fintype O] [Fintype R]
    (δ : DetectorData C.flat D O) (A : Matrix R O F2) (f : C.Mech → F2) :
    ((dem C.flat δ C.faultModel).mapObs A).IsLogical f ↔
      (∀ d, δ.det d ⬝ᵥ C.totalFlip f = 0) ∧ A *ᵥ (fun o => δ.obs o ⬝ᵥ C.totalFlip f) ≠ 0 := by
  have h1 : ((dem C.flat δ C.faultModel).mapObs A).H *ᵥ f = 0 ↔
      ∀ d, δ.det d ⬝ᵥ C.totalFlip f = 0 := by
    rw [funext_iff]
    exact forall_congr' fun d => by rw [← mulVec_dem_H]; rfl
  have h2 : ((dem C.flat δ C.faultModel).mapObs A).L *ᵥ f =
      A *ᵥ (fun o => δ.obs o ⬝ᵥ C.totalFlip f) :=
    (mulVec_mulVec f A (dem C.flat δ C.faultModel).L).symm.trans
      (congrArg _ (funext fun o => mulVec_dem_L δ f o))
  exact and_congr h1 (by rw [ne_eq, ne_eq, h2])

omit [DecidableEq ι] in
/-- The flip of a sum of parities. -/
theorem parityMask_sum_dotProduct {κ : Type} [Fintype κ] (s : κ → F2) (u : κ → ι → F2)
    (c : FlatCircuit ι) (F : Fin c.numMeas → F2) :
    parityMask (∑ k, s k • u k) c ⬝ᵥ F = ∑ k, s k * (parityMask (u k) c ⬝ᵥ F) := by
  have h1 : parityMask (∑ k, s k • u k) c = ∑ k, s k • parityMask (u k) c := by
    funext m
    simp only [parityMask, sum_dotProduct, smul_dotProduct, Finset.sum_apply, Pi.smul_apply]
  rw [h1, sum_dotProduct]
  exact sum_congr rfl fun k _ => by rw [smul_dotProduct, smul_eq_mul]

/-- The flip of a parity by a set of faults is the sum of its region over the wires of the faults.
-/
theorem IsRegion.dotProduct_totalFlip {φ : ℕ → ι → CheckBasis} {u : ι → F2} {R : ℕ → ι → F2}
    (h : C.IsRegion φ u R) (f : C.Mech → F2) : parityMask u C.flat ⬝ᵥ C.totalFlip f =
      ∑ μ, f μ * (C.wire φ μ).elim 0 fun w => R w.1 w.2 := by
  rw [totalFlip, dotProduct_sum]
  exact sum_congr rfl fun μ _ => by
    rw [dotProduct_smul, smul_eq_mul, h.parityMask_dotProduct_flipVec μ]

/-- A parity that contains no measured qubit is never flipped. -/
theorem dotProduct_totalFlip_eq_zero {u : ι → F2}
    (h : ∀ n < C.N, ∀ b q, .meas b q ∈ C.ops n → u q = 0) (f : C.Mech → F2) :
    parityMask u C.flat ⬝ᵥ C.totalFlip f = 0 := by
  have hR : C.IsRegion (fun _ _ => .Z) u 0 := by
    refine ⟨rfl, fun n hn op hop => ?_, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
    cases op with
    | meas b q => simp [TimedOp.Pull, h n hn b q hop]
    | _ => simp [TimedOp.Pull]
  rw [hR.dotProduct_totalFlip]
  refine sum_eq_zero fun μ _ => ?_
  cases C.wire (fun _ _ => .Z) μ <;> exact mul_zero _

end Flip

section Weight

/-- Half of a check is enough: the part of the sum `∑ i, x i * w i` on a set of qubits is, up to the
whole sum, the sum over at most half of the qubits. -/
theorem exists_half_dotProduct {ι : Type} [Fintype ι] (x : ι → F2) (P : ι → Prop)
    [DecidablePred P] {r : ℕ} (hr : hammingNorm x ≤ r) : ∃ c : ι → F2, hammingNorm c ≤ r / 2 ∧
      ∀ w : ι → F2, x ⬝ᵥ w = 0 → ∑ i, (if P i then x i * w i else 0) = c ⬝ᵥ w := by
  classical
  set c₁ : ι → F2 := fun i => if P i then x i else 0
  set c₂ : ι → F2 := fun i => if P i then 0 else x i
  have hcard : hammingNorm c₁ + hammingNorm c₂ = hammingNorm x := by
    unfold hammingNorm
    rw [← card_union_of_disjoint]
    · congr 1
      ext i
      by_cases h : P i <;> simp [c₁, c₂, h]
    · rw [disjoint_left]
      intro i
      by_cases h : P i <;> simp [c₁, c₂, h]
  have h1 : ∀ w : ι → F2, ∑ i, (if P i then x i * w i else 0) = c₁ ⬝ᵥ w := fun w =>
    sum_congr rfl fun i _ => by simp only [c₁, ite_mul, zero_mul]
  by_cases h : hammingNorm c₁ ≤ r / 2
  · exact ⟨c₁, h, fun w _ => h1 w⟩
  · refine ⟨c₂, by omega, fun w hw => ?_⟩
    have h2 : c₁ ⬝ᵥ w + c₂ ⬝ᵥ w = 0 := by
      rw [← add_dotProduct, ← hw]
      congr 1
      funext i
      by_cases h : P i <;> simp [c₁, c₂, h]
    rw [h1, ← add_zero (c₁ ⬝ᵥ w), ← F2.add_self (c₂ ⬝ᵥ w), ← add_assoc, h2, zero_add]

/-- The weight of a sum of `k` vectors of weight at most `s` is at most `k s`. -/
theorem hammingNorm_sum_smul_le {ι κ : Type} [Fintype ι] [Fintype κ] (f : κ → F2) (c : κ → ι → F2)
    {s : ℕ} (hc : ∀ k, hammingNorm (c k) ≤ s) :
    hammingNorm (∑ k, f k • c k) ≤ s * hammingNorm f := by
  classical
  calc hammingNorm (∑ k, f k • c k)
      ≤ (({k | f k ≠ 0} : Finset κ).biUnion fun k => {i | c k i ≠ 0}).card := by
        refine card_le_card fun i hi => ?_
        rw [mem_filter, Finset.sum_apply] at hi
        obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hi.2
        rw [Pi.smul_apply, smul_eq_mul] at hk
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩
    _ ≤ ∑ k with f k ≠ 0, hammingNorm (c k) := card_biUnion_le
    _ ≤ ∑ k with f k ≠ 0, s := sum_le_sum fun k _ => hc k
    _ = s * hammingNorm f := by rw [sum_const, smul_eq_mul, mul_comm]; rfl

end Weight

variable {β ι K Λ : Type} [DecidableEq β] [DecidableEq ι] [DecidableEq K] [Fintype β] [Fintype ι]
  [Fintype K] {L : TimedCircuit β} {pb mb : β → CheckBasis} {τ : K → CheckBasis}
  {H : Matrix K ι F2} {D : ℕ} {col : K → ι → Fin D} {G : CheckBasis → Matrix Λ ι F2}
  {t : CheckBasis} {v : β → F2}

omit [DecidableEq ι] [Fintype β] [DecidableEq K] in
/-- **The error that one wire sees** in the parity of the measured blocks `v`: a vector over the
qubits of a block of weight at most `max 1 (r / 2)`. -/
theorem exists_blockRegion_eq_dotProduct {r : ℕ} (hr : ∀ j, hammingNorm (H j) ≤ r) (m : ℕ)
    (q : L.PhysicalQubit ι K) : ∃ c : ι → F2, hammingNorm c ≤ max 1 (r / 2) ∧
      ∀ w : ι → F2, (∀ j, τ j ≠ t → H j ⬝ᵥ w = 0) →
        L.blockRegion τ H col t v w m q = c ⬝ᵥ w := by
  classical
  rcases q with ⟨b, i⟩ | ⟨k, b, j⟩
  · have hc : ∀ x : F2, hammingNorm (Pi.single i x : ι → F2) ≤ max 1 (r / 2) := fun x => by
      refine (card_le_card (t := {i}) fun i' hi' => ?_).trans (by simp)
      by_contra h
      rw [mem_singleton] at h
      simp [h] at hi'
    by_cases ho : m % (2 * D + 2) = 0
    · exact ⟨Pi.single i (L.logicalRegion t v (m / (2 * D + 2)) b), hc _, fun w _ => by
        simp [blockRegion, region, ho]⟩
    · exact ⟨Pi.single i (L.logicalRegion t v (m / (2 * D + 2) + 1) b), hc _, fun w _ => by
        simp [blockRegion, region, ho]⟩
  · by_cases hj : τ j = t
    · exact ⟨0, by simp, fun w _ => by simp [blockRegion, region, hj]⟩
    by_cases hl : L.Live (k + 1) b
    swap
    · exact ⟨0, by simp, fun w _ => by simp [blockRegion, region, hj, hl]⟩
    obtain ⟨c, hc, hcw⟩ := exists_half_dotProduct (H j) (fun i => m / (2 * D + 2) < k ∨
      m / (2 * D + 2) = k ∧ m % (2 * D + 2) ≤ slot τ col j i) (hr j)
    rcases F2.eq_zero_or_eq_one (L.logicalRegion t v (k + 1) b) with h0 | h0
    · exact ⟨0, by simp, fun w _ => by simp [blockRegion, region, hj, hl, h0]⟩
    · refine ⟨c, hc.trans (le_max_right _ _), fun w hw => ?_⟩
      rw [← hcw w (hw j hj)]
      simp only [blockRegion, region, hj, hl, h0, ite_false, ite_true, ite_self, one_mul]

/-- **The flips of all parities of the measured blocks `v`** by a set of faults are given by one
vector `E` over the qubits of a block, whose weight is at most `max 1 (r / 2)` times the number of
faults. -/
theorem exists_forall_flip_eq_dotProduct (hcol : IsSchedule τ H col) (hL : L.IsTransversal pb mb)
    (hv : ∀ b, v b ≠ 0 → mb b = t) {r : ℕ} (hr : ∀ j, hammingNorm (H j) ≤ r)
    (f : (L.withExtraction τ H col hcol).Mech → F2) : ∃ E : ι → F2,
      hammingNorm E ≤ max 1 (r / 2) * hammingNorm f ∧
        ∀ w : ι → F2, (∀ j, τ j ≠ t → H j ⬝ᵥ w = 0) →
          parityMask (L.blockMask t v w) (L.withExtraction τ H col hcol).flat ⬝ᵥ
            (L.withExtraction τ H col hcol).totalFlip f = E ⬝ᵥ w := by
  have h : ∀ μ : (L.withExtraction τ H col hcol).Mech, ∃ c : ι → F2, hammingNorm c ≤ max 1 (r / 2) ∧
      ∀ w : ι → F2, (∀ j, τ j ≠ t → H j ⬝ᵥ w = 0) →
        (((L.withExtraction τ H col hcol).wire (fun _ _ => t) μ).elim 0 fun p =>
          L.blockRegion τ H col t v w p.1 p.2) = c ⬝ᵥ w := by
    intro μ
    cases (L.withExtraction τ H col hcol).wire (fun _ _ => t) μ with
    | none => exact ⟨0, by simp, fun w _ => (zero_dotProduct w).symm⟩
    | some p => exact exists_blockRegion_eq_dotProduct hr p.1 p.2
  choose c hc hcw using h
  refine ⟨∑ μ, f μ • c μ, hammingNorm_sum_smul_le f c hc, fun w hw => ?_⟩
  rw [(isRegion_block hcol hL hv w).dotProduct_totalFlip, sum_dotProduct]
  exact sum_congr rfl fun μ _ => by rw [hcw μ w hw, smul_dotProduct, smul_eq_mul]

section Telescope

variable {n : ℕ} {b : β}

omit [DecidableEq ι] [DecidableEq K] [Fintype β] [Fintype ι] [Fintype K] in
/-- The syndromes of round `k` in the detector `(n₀, b₀)`. -/
theorem detectorY_add_detectorX (hL : L.IsTransversal pb mb) (n₀ : ℕ) (b₀ : β) (k : ℕ) (b : β) :
    L.detectorY pb t n₀ b₀ k b + L.detectorX pb t n₀ b₀ (k + 1) b =
      (if n₀ = k then L.detectorJump pb t n₀ b₀ b else 0) +
        if n₀ = k + 1 ∧ L.Live (k + 1) b then
          L.back t (L.detectorMeas t n₀ b₀) n₀ (L.detectorJump pb t n₀ b₀) b else 0 := by
  by_cases h1 : n₀ = k
  · subst h1
    simp [detectorX, detectorY]
  by_cases h2 : n₀ = k + 1
  · subst h2
    simp only [detectorX, detectorY, h1, Ne.symm h1, k.lt_succ_self, false_or, true_and, ite_true,
      ite_false, zero_add]
    by_cases hl : L.Live (k + 1) b₀
    · rw [ite_eq_right (not_not.2 hl), Pi.zero_apply, zero_add]
      split_ifs with hb
      · rfl
      · by_contra h
        exact hb (live_of_back_ne_zero hL hl h)
    · rw [ite_eq_left hl, back_detector_of_not_live hL hl, F2.add_self]
      split_ifs with hb
      · by_contra h
        exact hl ((eq_of_detectorJump_ne_zero (Ne.symm h)).1 ▸ hb)
      · rfl
  · have h3 : k < n₀ ↔ k + 1 < n₀ := by omega
    have h4 : ¬ (k + 1 = n₀) := fun h => h2 h.symm
    simp only [detectorX, detectorY, h1, h2, h4, Ne.symm h1, h3, false_or, false_and, ite_false,
      add_zero]
    split_ifs
    · exact F2.add_self _
    · exact add_zero _

/-- The coefficient of the detector `(n, b)` in the parity of the measured blocks `v`. -/
def detectorCoeff (L : TimedCircuit β) (t : CheckBasis) (v : β → F2) (n : ℕ) (b : β) : F2 :=
  if L.Live (n + 1) b then L.logicalRegion t v (n + 1) b
  else if .meas t b ∈ L.ops n then v b else 0

omit [DecidableEq ι] [DecidableEq K] [Fintype β] [Fintype ι] [Fintype K] in
/-- The region of a block that was just prepared. -/
theorem logicalRegion_eq_zero_of_not_live (hL : L.IsTransversal pb mb)
    (hrel : ∀ b, L.logicalRegion t v 0 b ≠ 0 → pb b = t) (hn : n < L.N) (h : L.Live (n + 1) b)
    (hb : ¬ (L.Live n b ∨ pb b = t)) : L.logicalRegion t v (n + 1) b = 0 := by
  push Not at hb
  obtain ⟨s, hs⟩ := exists_prep_of_not_live hb.1 h
  by_contra h0
  refine hb.2 (hrel b ?_)
  rw [logicalRegion_eq_of_forall_notMem (Nat.zero_le n) hn.le fun k _ hk op hop =>
    hL.notMem_support_of_prep hs hk hop, logicalRegion_of_lt hn,
    back_eq_of_mem hs (by simp [TimedOp.support])]
  simpa [TimedOp.back] using h0

omit [DecidableEq ι] [DecidableEq K] [Fintype ι] [Fintype K] in
/-- The jumps of the detectors of round `n` add up to the region on the live blocks. -/
theorem sum_coeff_mul_detectorJump (hL : L.IsTransversal pb mb)
    (hrel : ∀ b, L.logicalRegion t v 0 b ≠ 0 → pb b = t) (hn : n < L.N) (b : β) :
    ∑ b₀, L.detectorCoeff t v n b₀ * L.detectorJump pb t n b₀ b =
      if L.Live (n + 1) b then L.logicalRegion t v (n + 1) b else 0 := by
  rw [sum_eq_single b (fun b₀ _ hne => ?_) (by simp)]
  · by_cases h : L.Live (n + 1) b
    · by_cases h' : L.Live n b ∨ pb b = t
      · simp [detectorCoeff, detectorJump, h, h']
      · simp [detectorCoeff, detectorJump, h, h', logicalRegion_eq_zero_of_not_live hL hrel hn h h']
    · simp [detectorJump, h]
  · by_contra h
    exact hne (eq_of_detectorJump_ne_zero (right_ne_zero_of_mul h)).1.symm

omit [DecidableEq ι] [DecidableEq K] [Fintype ι] [Fintype K] in
/-- The detectors of round `n` followed back through step `n` add up to the region. -/
theorem sum_coeff_mul_back (hL : L.IsTransversal pb mb) (hv : ∀ b, v b ≠ 0 → mb b = t)
    (hrel : ∀ b, L.logicalRegion t v 0 b ≠ 0 → pb b = t) (hn : n < L.N) (hb : L.Live n b) :
    ∑ b₀, L.detectorCoeff t v n b₀ *
        L.back t (L.detectorMeas t n b₀) n (L.detectorJump pb t n b₀) b =
      L.logicalRegion t v n b := by
  have h1 := congrFun (back_sum (L := L) (t := t) (n := n) (L.detectorCoeff t v n)
    (L.detectorMeas t n) (L.detectorJump pb t n)) b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
  rw [← h1, logicalRegion_of_lt hn]
  have hr : ∀ c, L.Live n c → (∑ b₀, L.detectorCoeff t v n b₀ • L.detectorJump pb t n b₀) c =
      L.logicalRegion t v (n + 1) c := fun c hc => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_coeff_mul_detectorJump hL hrel hn]
    split_ifs with h
    · rfl
    · by_cases hm : ∃ s, .meas s c ∈ L.ops n
      · obtain ⟨s, hs⟩ := hm
        exact (logicalRegion_eq_zero_of_meas hL hs n.lt_succ_self hn).symm
      · push Not at hm
        exact absurd (hc.succ hm) h
  refine back_congr (hr b hb) fun op hop hbo => ⟨?_, ?_⟩
  · rintro c d rfl
    exact ⟨hr c (hL.live n _ hop (by simp) c (by simp [TimedOp.support])),
      hr d (hL.live n _ hop (by simp) d (by simp [TimedOp.support]))⟩
  · rintro s rfl
    have hlive : ¬ L.Live (n + 1) b := fun h => h.2 n n.lt_succ_self s hop
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single b (fun b₀ _ hne => ?_) (by simp)]
    · by_cases hs : .meas t b ∈ L.ops n
      · simp [detectorCoeff, detectorMeas, hs, hlive]
      · have h0 : v b = 0 := by
          by_contra h
          exact hs ((hv b h).symm.trans (hL.meas_eq n s b hop).symm ▸ hop)
        simp [detectorCoeff, detectorMeas, hs, h0]
    · by_contra h
      exact hne (eq_of_detectorMeas_ne_zero (right_ne_zero_of_mul h)).1.symm

omit [DecidableEq ι] [DecidableEq K] [Fintype ι] [Fintype K] in
/-- **The syndromes cancel**: in the sum of the detectors with the coefficients `detectorCoeff`,
every syndrome occurs an even number of times. -/
theorem sum_detector_syndrome_eq_zero (hL : L.IsTransversal pb mb) (hv : ∀ b, v b ≠ 0 → mb b = t)
    (hrel : ∀ b, L.logicalRegion t v 0 b ≠ 0 → pb b = t) (k : Fin L.N) (b : β) :
    ∑ p : Fin L.N × β, L.detectorCoeff t v p.1 p.2 *
      (L.detectorY pb t p.1 p.2 k b + L.detectorX pb t p.1 p.2 (k + 1) b) = 0 := by
  simp only [detectorY_add_detectorX hL, mul_add, sum_add_distrib, Fintype.sum_prod_type]
  have h1 : ∑ n : Fin L.N, ∑ b₀, L.detectorCoeff t v n b₀ *
      (if (n : ℕ) = k then L.detectorJump pb t n b₀ b else 0) =
        if L.Live (k + 1) b then L.logicalRegion t v (k + 1) b else 0 := by
    rw [sum_eq_single k (fun n _ hne => ?_) (by simp)]
    · simp only [ite_true]
      exact sum_coeff_mul_detectorJump hL hrel k.isLt b
    · have : (n : ℕ) ≠ k := fun h => hne (Fin.ext h)
      simp [this]
  have h2 : ∑ n : Fin L.N, ∑ b₀, L.detectorCoeff t v n b₀ *
      (if (n : ℕ) = k + 1 ∧ L.Live (k + 1) b then
        L.back t (L.detectorMeas t n b₀) n (L.detectorJump pb t n b₀) b else 0) =
        if L.Live (k + 1) b then L.logicalRegion t v (k + 1) b else 0 := by
    by_cases hl : L.Live (k + 1) b
    swap
    · simp [hl]
    by_cases hk : (k : ℕ) + 1 < L.N
    · rw [sum_eq_single ⟨k + 1, hk⟩ (fun n _ hne => ?_) (by simp)]
      · simp only [hl, and_self, ite_true]
        exact sum_coeff_mul_back hL hv hrel hk hl
      · have : (n : ℕ) ≠ k + 1 := fun h => hne (Fin.ext h)
        simp [this]
    · have hk : (k : ℕ) + 1 = L.N := by omega
      rw [ite_eq_left hl, hk, logicalRegion_last]
      refine sum_eq_zero fun n _ => sum_eq_zero fun b₀ _ => ?_
      rw [ite_eq_right fun h => n.isLt.ne h.1, mul_zero]
  rw [h1, h2, F2.add_self]

/-- **The parity of the measured blocks on a check is a sum of detectors**, so it is not flipped if
no detector is. -/
theorem blockMask_check_dotProduct_eq_zero (hcol : IsSchedule τ H col)
    (hL : L.IsTransversal pb mb) (hv : ∀ b, v b ≠ 0 → mb b = t)
    (hrel : ∀ b, L.logicalRegion t v 0 b ≠ 0 → pb b = t) {j : K} (hj : τ j = t)
    {f : (L.withExtraction τ H col hcol).Mech → F2}
    (hf : ∀ d, parityMask (L.detectorMask pb τ H d) (L.withExtraction τ H col hcol).flat ⬝ᵥ
      (L.withExtraction τ H col hcol).totalFlip f = 0) :
    parityMask (L.blockMask t v (H j)) (L.withExtraction τ H col hcol).flat ⬝ᵥ
      (L.withExtraction τ H col hcol).totalFlip f = 0 := by
  subst hj
  set S : L.PhysicalQubit ι K → F2 := ∑ p : Fin L.N × β,
    L.detectorCoeff (τ j) v p.1 p.2 • L.detectorMask pb τ H (p.1, p.2, j) with hS
  have hinr : ∀ q, S (.inr q) = 0 := by
    rintro ⟨k, b, j'⟩
    have h1 := sum_detector_syndrome_eq_zero hL hv hrel k b
    simp only [hS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, detectorMask, regionMask,
      ← mul_assoc, ← sum_mul]
    rw [h1, zero_mul]
  have hinl : ∀ b i, S (.inl (b, i)) =
      (∑ n : Fin L.N, if .meas (τ j) b ∈ L.ops n then v b else 0) * H j i := by
    intro b i
    simp only [hS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, detectorMask, regionMask,
      ← mul_assoc, ← sum_mul, Fintype.sum_prod_type]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [sum_eq_single b (fun b₀ _ hne => ?_) (by simp)]
    · by_cases h : .meas (τ j) b ∈ L.ops n
      · have h1 : ¬ L.Live (n + 1) b := fun h' => h'.2 n (Nat.lt_succ_self _) _ h
        simp [detectorCoeff, detectorMeas, h, h1]
      · simp [detectorMeas, h]
    · by_contra h
      exact hne (eq_of_detectorMeas_ne_zero (right_ne_zero_of_mul h)).1.symm
  have hSf : parityMask S (L.withExtraction τ H col hcol).flat ⬝ᵥ
      (L.withExtraction τ H col hcol).totalFlip f = 0 := by
    rw [hS, parityMask_sum_dotProduct]
    exact sum_eq_zero fun p _ => by rw [hf, mul_zero]
  have hdiff := dotProduct_totalFlip_eq_zero (C := L.withExtraction τ H col hcol)
    (u := L.blockMask (τ j) v (H j) + S) (fun m _ s q hq => ?_) f
  · rwa [parityMask_add, add_dotProduct, hSf, add_zero] at hdiff
  rw [Pi.add_apply]
  rcases q with ⟨b, i⟩ | q
  · rcases mem_withExtraction_ops.1 hq with h | ⟨q, h, -⟩
    swap
    · simp at h
    obtain ⟨n, hn, hm⟩ : ∃ n : Fin L.N, (n : ℕ) = m / (2 * D + 2) ∧ .meas s b ∈ L.ops n := by
      rcases h.of_mem_data (b := b) (i := i) (by simp [TimedOp.support]) with
        ⟨-, op, hop, -, h1⟩ | ⟨k, j', -, -, -, -, h1⟩
      · refine ⟨⟨m / (2 * D + 2), Nat.div_lt_of_lt_mul ‹_›⟩, rfl, ?_⟩
        cases op <;> simp only [TimedOp.map, reduceCtorEq, TimedOp.meas.injEq, Sum.inl.injEq,
          Prod.mk.injEq, and_true] at h1
        rw [h1.1, h1.2]
        exact hop
      · unfold checkGate at h1
        split_ifs at h1
    rw [blockMask_inl, hinl, ← add_mul]
    have h2 : (∑ n : Fin L.N, if .meas (τ j) b ∈ L.ops n then v b else 0) = v b := by
      by_cases hvb : v b = 0
      · simp [hvb]
      have hs : s = τ j := (hL.meas_eq _ _ _ hm).trans (hv b hvb)
      subst hs
      rw [sum_eq_single n (fun n' _ hne => ?_) (by simp), ite_eq_left hm]
      refine ite_eq_right fun h => ?_
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact hL.notMem_support_of_meas h h1 hm (by simp [TimedOp.support])
      · exact hL.notMem_support_of_meas hm h1 h (by simp [TimedOp.support])
    rw [h2, F2.add_self, zero_mul]
  · rw [blockMask_inr, hinr, add_zero]

end Telescope

/-- **The distance of a transversal circuit with one round of syndrome extraction per step.** The
checks have weight at most `r`. If an error on the qubits of a block commutes with all checks of a
type and flips a logical operator of this type, its weight is at least `d`. Then every set of faults
that flips no detector and flips a reliable parity of the logical outputs has at least
`d / max 1 (r / 2)` faults. -/
theorem le_mul_hammingNorm_of_isLogical [Fintype Λ] [DecidableEq Λ] (hcol : IsSchedule τ H col)
    (hL : L.IsTransversal pb mb) (hG : ∀ t, LinearIndependent F2 (G t))
    (hGH : ∀ t l j, τ j ≠ t → H j ⬝ᵥ G t l = 0)
    (hcss : ∀ j j', τ j ≠ τ j' → H j ⬝ᵥ H j' = 0) {r : ℕ} (hr : ∀ j, hammingNorm (H j) ≤ r) {d : ℕ}
    (hd : ∀ t l (e : ι → F2), (∀ j, τ j = t → e ⬝ᵥ H j = 0) → e ⬝ᵥ G t l ≠ 0 → d ≤ hammingNorm e)
    {f : (L.withExtraction τ H col hcol).Mech → F2}
    (hf : ((dem _ (L.detectorData pb mb τ H col hcol G)
      (L.withExtraction τ H col hcol).faultModel).mapObs
        (reliableParities (fun o => mb o.1) (L.outputRegion mb τ H col G)
          (L.physicalBasis pb τ))).IsLogical f) :
    d ≤ max 1 (r / 2) * hammingNorm f := by
  obtain ⟨hdet, h2⟩ := (isLogical_mapObs_dem_iff _ _ f).1 hf
  rw [ne_eq, reliableParities_mulVec_eq_zero_iff] at h2
  push Not at h2
  obtain ⟨t, a, ha, h2⟩ := h2
  rw [dotProduct, Fintype.sum_prod_type, sum_comm] at h2
  obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero h2
  set v : β → F2 := fun b => a (b, l) with hvdef
  have hv : ∀ b, v b ≠ 0 → mb b = t := fun b hb => ha.1 (b, l) hb
  have hrel : ∀ b, L.logicalRegion t v 0 b ≠ 0 → pb b = t := fun b hb =>
    eq_of_logicalRegion_ne_zero (hG t) ha l hb
  have hmask : ∑ b, a (b, l) • L.blockMask (K := K) (mb b) (Pi.single b 1) (G (mb b) l) =
      L.blockMask t v (G t l) := by
    funext q
    rw [Finset.sum_apply]
    rcases q with ⟨b, i⟩ | q
    · rw [sum_eq_single b (fun b' _ hne => ?_) (by simp)]
      · rw [Pi.smul_apply, blockMask_inl, blockMask_inl, Pi.single_eq_same, one_mul, smul_eq_mul]
        by_cases h : a (b, l) = 0
        · simp [h, hvdef]
        · rw [hv b h]
      · rw [Pi.smul_apply, blockMask_inl, Pi.single_eq_of_ne hne.symm, zero_mul, smul_zero]
    · rw [blockMask_inr]
      exact sum_eq_zero fun b _ => by rw [Pi.smul_apply, blockMask_inr, smul_zero]
  have h4 : parityMask (L.blockMask t v (G t l)) (L.withExtraction τ H col hcol).flat ⬝ᵥ
      (L.withExtraction τ H col hcol).totalFlip f ≠ 0 := by
    rw [← hmask, parityMask_sum_dotProduct]
    exact hl
  obtain ⟨E, hE, hEw⟩ := exists_forall_flip_eq_dotProduct hcol hL hv hr f
  refine (hd t l E (fun j hj => ?_) ?_).trans hE
  · rw [← hEw _ fun j' hj' => hcss j' j (hj ▸ hj')]
    exact blockMask_check_dotProduct_eq_zero hcol hL hv hrel hj hdet
  · rwa [← hEw _ (hGH t l)]

end TimedCircuit
