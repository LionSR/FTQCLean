/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.TimeVarying.ChainLogical
import FTQCLean.FT.CircuitMemory.TimeVarying.ErrorBounds

/-!
# The decoded error of lattice surgery

The simultaneous measurement of the products `Z_j ⊗ Z_{j+1}` and of the logical operators `Z_j` of
`k + 1` distance-`d` rotated surface-code patches by lattice surgery, seam `j` being merged in the
rounds `m0 j, …, m1 j` with at least `M` of them (`FT/CircuitMemory/TimeVarying/Chain.lean`). For
`k = 1` this is the `Z ⊗ Z` measurement of two patches, for `k = 0` the memory of one patch. The
decoded error `chainErr b` is the distance of the decoded outcomes from the joint Born law of these
operators on the input. For `b = X` the circuit is the Hadamard dual, which measures the products of
the logical `X`.

Minimum-weight decoding has an error of order `p^⌈min(d, M)/2⌉`, on every input and under every
local-stochastic noise. No decoder does better:

* the *spacelike* logical, idle faults on a column of `d` qubits, can happen in every round without
  a seam at the first patch, so the error is at least of order `n p^⌈d/2⌉` for the number `n` of
  these rounds;
* the *timelike* logical, the readout errors of one seam check during a merge of `L` rounds, gives
  the order `p^⌈L/2⌉`. A short merge window caps the exponent, however large the distance is.

## Main definitions

* `TVChain.patchCode`: the inputs, every logical state of the patches and any state of the seams.
* `TVChain.chainErr`: the decoded error.

## Main results

* `TVChain.chainErr_le_clusterBound`: **the threshold bound for lattice surgery**.
* `TVChain.spacelike_le_chainErr`, `TVChain.timelike_le_chainErr`: the lower bounds.
* `TVChain.depolTerm_min_le_chainErr`: **the exponent `⌈min(d, M)/2⌉` is exact**.
* `TVChain.chain_theta`: the decoded error is `Θ(n p^⌈d/2⌉)` for merge windows of `d` rounds.
* `TVChain.chain_error_sandwich`: explicit exponential bounds in `d`.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut

namespace TVChain

variable {d k T : ℕ} {m0 m1 : ℕ → ℕ} {M : ℕ}

/-- The input code of the patches: the data in any state on which the `Z`-checks of the patches
are `+1` (every logical state of the patches, any state of the seams), the `X`-check ancillas in
`|+⟩` and the `Z`-check ancillas in `|0⟩`; and the Hadamard dual for `b = X`. -/
noncomputable abbrev patchCode (b : CheckBasis) (d k T : ℕ) :
    StabCode (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T) :=
  inputCode (rectSched (chainR d k) d) T b (patchZ d k)

/-- **The decoded error of the chain surgery** in the basis `b`, on the input `ψ` and under the
noise `wt`: the distance of the decoded outcomes from the joint Born law of the operators
`chainLog d k` (`dReg_chainW_zero`). -/
noncomputable def chainErr (b : CheckBasis) (d k T : ℕ) (m0 m1 : ℕ → ℕ)
    (dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1)))
    (ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ)
    (wt : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
      (rectSched (chainR d k) d).nZ 4 T) → ℝ) : ℝ :=
  bornErr (chainSched d k T m0 m1) b (chainE d k T m0 m1) (chainW d k T m0 m1) dec ψ wt

/-- The chain surgery is a logical experiment on the patches. -/
theorem isExperiment (hd : 1 ≤ d) (hM : Windows k T m0 m1 M) :
    IsExperiment (chainSched d k T m0 m1) (patchZ d k) (chainE d k T m0 m1)
      (chainW d k T m0 m1) 4 4 :=
  ⟨cut_isSub, cut_constAt, chainE_detCond, chainW_detCond_bot hd hM, card_sX_le, card_sZ_le⟩

section Upper

variable (b : CheckBasis) (hd : 1 ≤ d) (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M)
  {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ}
  (hψ : ψ ∈ (patchCode b d k T).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1)
  {wt : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
    (rectSched (chainR d k) d).nZ 4 T) → ℝ} {p : ℝ}
  (hw : IsLocalStochastic wt fun _ => p) (hp0 : 0 ≤ p)
include hd hM hM1 hψ hnorm hw hp0

/-- **The threshold bound for lattice surgery**, with at most `140 (k + 1) (T + 1) (d + 1)²` fault
mechanisms and the circuit distance `min(d, M)`. It holds for minimum-weight decoding, on every
input of the patches and for every local-stochastic noise of strength `p` below threshold. -/
theorem chainErr_le_clusterBound
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    chainErr b d k T m0 m1 (DistProblem.minWeightDecoder _) ψ wt ≤
      clusterBound (140 * ((k : ℝ) + 1) * ((T : ℝ) + 1) * ((d : ℝ) + 1) ^ 2) (memDelta 4 4 4)
        (min d M) p :=
  ((isExperiment hd hM).bornErr_le_clusterBound b (le_min hd hM1) (distGE_chainJoint hd hM)
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving hψ hnorm hw hp0 hp).trans
    (clusterBound_mono (card_mech_chain_le d k T) (one_le_memDelta 4 4 4) _ hp0 hp)

/-- The union bound for minimum-weight decoding, for every strength `p`. -/
theorem chainErr_le_choose :
    chainErr b d k T m0 m1 (DistProblem.minWeightDecoder _) ψ wt ≤
      ((Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
        (rectSched (chainR d k) d).nZ 4 T)).choose ((min d M + 1) / 2) : ℝ) *
        p ^ ((min d M + 1) / 2) :=
  (isExperiment hd hM).bornErr_le_choose b (le_min hd hM1) (distGE_chainJoint hd hM)
    (DistProblem.isMinWeight_minWeightDecoder _) hψ hnorm hw hp0

end Upper

/-- The number of rounds in which the spacelike logical triggers no detector: all of them without
seams, else the rounds after the merge of the first seam, and at least round `0`. -/
def freeRounds (k T : ℕ) (m1 : ℕ → ℕ) : ℕ := if k = 0 then T + 1 else max 1 (T - m1 1)

theorem one_le_freeRounds (k T : ℕ) (m1 : ℕ → ℕ) : 1 ≤ freeRounds k T m1 := by
  unfold freeRounds
  split_ifs <;> omega

section Lower

variable (b : CheckBasis) (hd : 1 ≤ d) (hM : Windows k T m0 m1 M)
  (dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1)))
  {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
include hd hM hp0 hp1

/-- **The spacelike lower bound for every decoder**: idle faults on the first column of the first
patch, in one of the `freeRounds k T m1` rounds. -/
theorem spacelike_le_chainErr (i : ℕ) :
    (1 - (1 - depolTerm d i p) ^ freeRounds k T m1) / 2 ≤
      chainErr b d k T m0 m1 dec (basisInput (rectSched (chainR d k) d) T b)
        (depolWeight (rectSched (chainR d k) d) T p) := by
  have hcard : ∀ r, (faultSetAt (chainSched d k T m0 m1) r ∅ (patchCol d k)).card = d := fun r => by
    rw [card_faultSetAt, card_empty, zero_add, card_patchCol d k hd]
  by_cases hr : k = 0 ∨ m1 1 < T
  · have h := (isExperiment hd hM).rounds_le_bornErr dec b
      (faultSetAt (chainSched d k T m0 m1) · ∅ (patchCol d k))
      (univ.filter fun r : Fin (T + 1) => k = 0 ∨ m1 1 < r.val)
      (fun r _ => mechLoc_injOn_faultSetAt r ∅ _) (fun _ _ _ _ hne => disjoint_faultSetAt hne ∅ _)
      (colOverlap_ne_zero hd) (fun r hr => H_patchCol_after (mem_filter.1 hr).2)
      (fun r hr => (L_patchCol hd hM r).trans
        (funext fun o => dReg_chainW_dot_after hd hM (mem_filter.1 hr).2 o))
      (fun r _ => hcard r) i hp0 hp1
    have hn : (univ.filter fun r : Fin (T + 1) => k = 0 ∨ m1 1 < r.val).card =
        freeRounds k T m1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [freeRounds]
      · have hk0 : k ≠ 0 := by omega
        have h1 := hr.resolve_left hk0
        simp only [hk0, false_or]
        rw [card_rounds_after h1.le, freeRounds, ite_eq_right hk0]
        omega
    rwa [hn] at h
  · have hn : freeRounds k T m1 = 1 := by
      have : k ≠ 0 := fun h => hr (Or.inl h)
      have : ¬ m1 1 < T := fun h => hr (Or.inr h)
      rw [freeRounds, ite_eq_right ‹k ≠ 0›]
      omega
    have h := (isExperiment hd hM).depolTerm_le_bornErr dec b
      (mechLoc_injOn_faultSetAt 0 ∅ (patchCol d k)) ⟨H_patchCol_zero, L_patchCol_zero_ne hd hM⟩
      i hp0 hp1
    rw [hn, pow_one, sub_sub_cancel]
    rwa [hcard] at h

/-- The spacelike lower bound of one round. -/
theorem depolTerm_le_chainErr (i : ℕ) :
    depolTerm d i p / 2 ≤
      chainErr b d k T m0 m1 dec (basisInput (rectSched (chainR d k) d) T b)
        (depolWeight (rectSched (chainR d k) d) T p) := by
  refine le_trans ?_ (spacelike_le_chainErr b hd hM dec hp0 hp1 i)
  have h0 := depolTerm_nonneg d i hp0 hp1
  have h1 := depolTerm_le_one d i hp0 hp1
  have := pow_le_pow_of_le_one (sub_nonneg.2 h1) (sub_le_self 1 h0) (one_le_freeRounds k T m1)
  rw [pow_one] at this
  linarith

/-- **The timelike lower bound for every decoder**: the readout errors of one check of a seam that
is merged during `L` rounds, after round `0` and before round `T`. A short merge window caps the
exponent at `⌈L/2⌉`. -/
theorem timelike_le_chainErr (j : Fin k) (hj0 : 1 ≤ m0 (j.val + 1)) (hj1 : m1 (j.val + 1) < T)
    (i : ℕ) :
    depolTerm (m1 (j.val + 1) + 1 - m0 (j.val + 1)) i p / 2 ≤
      chainErr b d k T m0 m1 dec (basisInput (rectSched (chainR d k) d) T b)
        (depolWeight (rectSched (chainR d k) d) T p) := by
  have h := (isExperiment hd hM).depolTerm_le_bornErr dec b (mechLoc_injOn_roZSet _ _)
    (isLogical_roZSet_seamCheck hd hM j hj0 hj1) i hp0 hp1
  rwa [card_roZSet_window _ hj1.le] at h

/-- **The exponent `⌈min(d, M)/2⌉` of the threshold bound is exact**, if the merge windows have at
least `d` rounds, or if one of them has exactly `M` rounds and lies strictly inside the
experiment. -/
theorem depolTerm_min_le_chainErr
    (h : d ≤ M ∨ ∃ j : Fin k, 1 ≤ m0 (j.val + 1) ∧ m1 (j.val + 1) < T ∧
      m1 (j.val + 1) + 1 - m0 (j.val + 1) = M) (i : ℕ) :
    depolTerm (min d M) i p / 2 ≤
      chainErr b d k T m0 m1 dec (basisInput (rectSched (chainR d k) d) T b)
        (depolWeight (rectSched (chainR d k) d) T p) := by
  rcases le_total d M with hdM | hdM
  · rw [min_eq_left hdM]
    exact depolTerm_le_chainErr b hd hM dec hp0 hp1 i
  · rw [min_eq_right hdM]
    rcases h with h | ⟨j, hj0, hj1, hj⟩
    · rw [hdM.antisymm h]
      exact depolTerm_le_chainErr b hd hM dec hp0 hp1 i
    · rw [← hj]
      exact timelike_le_chainErr b hd hM dec hp0 hp1 j hj0 hj1 i

/-- The spacelike lower bound is linear in the number `n` of free rounds, while `n p^⌈d/2⌉` is
small. -/
theorem frac_le_chainErr (i : ℕ) :
    freeRounds k T m1 * depolTerm d i p / (2 * (1 + freeRounds k T m1 * depolTerm d i p)) ≤
      chainErr b d k T m0 m1 dec (basisInput (rectSched (chainR d k) d) T b)
        (depolWeight (rectSched (chainR d k) d) T p) := by
  refine le_trans ?_ (spacelike_le_chainErr b hd hM dec hp0 hp1 i)
  rw [mul_comm 2, ← div_div]
  exact div_le_div_of_nonneg_right
    (frac_le_one_sub_pow (depolTerm_nonneg _ _ hp0 hp1) (depolTerm_le_one _ _ hp0 hp1) _)
    zero_le_two

end Lower

/-- **The decoded error of lattice surgery is `Θ(n p^⌈d/2⌉)`** for merge windows of at least `d`
rounds and `n` free rounds, on the product input under depolarizing noise below threshold: the lower
bound holds for every decoder, the upper bound for minimum-weight decoding. For `k = 0`, the memory,
`n = T + 1`. -/
theorem chain_theta (b : CheckBasis) (hd : 1 ≤ d) (hM : Windows k T m0 m1 M) (hdM : d ≤ M) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    (∀ dec (i : ℕ),
      freeRounds k T m1 * depolTerm d i p / (2 * (1 + freeRounds k T m1 * depolTerm d i p)) ≤
        chainErr b d k T m0 m1 dec (basisInput (rectSched (chainR d k) d) T b)
          (depolWeight (rectSched (chainR d k) d) T p)) ∧
    chainErr b d k T m0 m1 (DistProblem.minWeightDecoder _)
        (basisInput (rectSched (chainR d k) d) T b) (depolWeight (rectSched (chainR d k) d) T p) ≤
      clusterBound (140 * ((k : ℝ) + 1) * ((T : ℝ) + 1) * ((d : ℝ) + 1) ^ 2) (memDelta 4 4 4)
        d p := by
  have hp1 : p ≤ 1 := hp.le.trans (threshold_le_one_memDelta _ _ _)
  refine ⟨fun dec i => frac_le_chainErr b hd hM dec hp0 hp1 i, ?_⟩
  have h := chainErr_le_clusterBound b hd hM (hd.trans hdM) (basisInput_mem b _)
    (basisInput_norm b) (isLocalStochastic_depolWeight hp0 hp1) hp0 hp
  rwa [min_eq_left hdM] at h

/-- **The decoded error of lattice surgery decays exponentially in `d`**, at a rate between
`√(p (1 - p) / 16)` and `2 e Δ √p` per unit of distance: for merge windows of at least `d` rounds,
on the product input under depolarizing noise below threshold, no decoder is closer to the Born law
than `(p (1 - p) / 16)^(⌊d/2⌋ + 1)`, and minimum-weight decoding is within
`140 (k + 1) (T + 1) (d + 1)² / (e Δ) (2 e Δ √p)^d / (1 - 2 e Δ √p)`. -/
theorem chain_error_sandwich (b : CheckBasis) (hd : 1 ≤ d) (hM : Windows k T m0 m1 M) (hdM : d ≤ M)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    (∀ dec, (p * (1 - p) / 16) ^ (d / 2 + 1) ≤
      chainErr b d k T m0 m1 dec (basisInput (rectSched (chainR d k) d) T b)
        (depolWeight (rectSched (chainR d k) d) T p)) ∧
    chainErr b d k T m0 m1 (DistProblem.minWeightDecoder _)
        (basisInput (rectSched (chainR d k) d) T b) (depolWeight (rectSched (chainR d k) d) T p) ≤
      140 * ((k : ℝ) + 1) * ((T : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 /
          (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
        (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans (threshold_le_one_memDelta _ _ _)
  refine ⟨fun dec => le_trans ?_ (depolTerm_le_chainErr b hd hM dec hp0 hp1 (d / 2 + 1)),
    (chain_theta b hd hM hdM hp0 hp).2.trans
      (clusterBound_le_sqrt (by positivity) (one_le_memDelta 4 4 4) d hp0 hp)⟩
  have h := pow_le_depolTerm (N := d) (k := d / 2 + 1) (by omega) (by omega) hp0 hp1
  rw [ite_eq_left (by omega)] at h
  linarith

end TVChain
