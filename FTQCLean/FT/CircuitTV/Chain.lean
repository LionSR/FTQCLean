/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.RowCut
import FTQCLean.FT.CircuitMemory.Depolarizing

/-!
# Lattice surgery on a chain of surface-code patches

A chain of `k + 1` distance-`d` rotated surface-code patches, stacked on the
`(k (d + 1) + d) × d` grid: patch `j` occupies the data rows `j (d + 1), …, j (d + 1) + d - 1`,
and the seam `j` (`1 ≤ j ≤ k`) between the patches `j - 1` and `j` is the data row
`sRow d j = j (d + 1) - 1`. Every seam has its own merge window: seam `j` is merged in the rounds
`m0 j, …, m1 j` and cut off otherwise (a row-cut schedule, `FT/CircuitTV/RowCut.lean`). Any
pattern of windows is allowed: sequential merges of neighbours, simultaneous merges of all seams
(the multi-patch `Z ⊗ Z ⊗ ⋯` measurement used to prepare logical GHZ states), or overlapping
ones. All data qubits are read out in the `Z` basis at the end.

The logical outcomes are, for every seam `j`, the in-flight `Z_{j-1} ⊗ Z_j` outcome (the parity of
the seam checks in the first merged round) and, for every patch `j`, the final readout of its
logical `Z` (its first data row). Below threshold, the decoded tuple has the ideal joint law up to
the cluster bound with distance `min(d, M)`, where every merge window lasts at least `M` rounds:
the seam outcomes are certified by nested round cuts around their seam, which never reach
another seam, and the patch readouts by the rows of the patch.

## Main results

* `TVChain.chainSched`: the schedule.
* `TVChain.distGE_chain_seam`, `TVChain.distGE_chain_patch`, `TVChain.distGE_chainJoint`: the
  circuit-level distances.
* `TVChain.chain_decoded_tv_le`: **the threshold bound for the joint law** from every input on
  which the checks off the seams, the seam products and the patch logicals are deterministic.
* `TVChain.chain_threshold`: **the threshold theorem** for the simultaneous merge of all `k + 1`
  patches of a chain, from the seam input (patches in `|0…0⟩`, seams in `|+⟩`), and
  `TVChain.chain_threshold_depol` under circuit-level depolarizing noise.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut

namespace TVChain

/-- The number of data rows of a chain of `k + 1` patches of distance `d`. -/
abbrev chainR (d k : ℕ) : ℕ := k * (d + 1) + d

/-- Whether the data row `x` is a seam. -/
def seamOff (d x : ℕ) : Bool := decide ((x + 1) % (d + 1) = 0)

/-- The cut-off rows of round `ρ`: the seams outside their merge windows. -/
def chainOff (d : ℕ) (m0 m1 : ℕ → ℕ) (ρ x : ℕ) : Bool :=
  seamOff d x && !decide (m0 ((x + 1) / (d + 1)) ≤ ρ ∧ ρ ≤ m1 ((x + 1) / (d + 1)))

/-- **The chain schedule**: seam `j` is merged in the rounds `m0 j, …, m1 j`. -/
abbrev chainSched (d k T : ℕ) (m0 m1 : ℕ → ℕ) : TSched (RQ (chainR d k) d) T :=
  cutSched (chainR d k) d T (chainOff d m0 m1)

/-- The checks touching a seam: their first outcomes may be random. -/
def chainRnd (d k : ℕ) : Finset (Fin (rectSched (chainR d k) d).nZ) :=
  univ.filter fun b => zOff (seamOff d) b = true

/-- The excluded comparisons of the chain. -/
abbrev chainE (d k T : ℕ) (m0 m1 : ℕ → ℕ) :
    Finset (Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ) :=
  chgE (chainR d k) d T (chainOff d m0 m1) (chainRnd d k)

/-- The data row of seam `j`. -/
def sRow (d j : ℕ) : ℕ := j * (d + 1) - 1

/-- The checks of seam `j`: their product is `Z_{j-1} ⊗ Z_j`. -/
def seamBand (d k j : ℕ) : Finset (Fin (rectSched (chainR d k) d).nZ) :=
  band (chainR d k) d (sRow d j - 1) (sRow d j + 1)

variable {d k T : ℕ} {m0 m1 : ℕ → ℕ}

/-! ### Seam arithmetic -/

theorem chainOff_false {ρ x : ℕ} (h : seamOff d x = false) : chainOff d m0 m1 ρ x = false := by
  simp [chainOff, h]

theorem zOff_chain {b : Fin (rectSched (chainR d k) d).nZ} (hb : zOff (seamOff d) b = false)
    (ρ : ℕ) : zOff (chainOff d m0 m1 ρ) b = false := by
  simp only [zOff, Bool.or_eq_false_iff] at hb ⊢
  exact ⟨chainOff_false hb.1, chainOff_false hb.2⟩

theorem sRow_succ {j : ℕ} (hj : 1 ≤ j) : sRow d j + 1 = j * (d + 1) := by
  have : d + 1 ≤ j * (d + 1) := Nat.le_mul_of_pos_left _ hj
  unfold sRow
  omega

theorem seam_eq {x j : ℕ} (hx : (x + 1) % (d + 1) = 0) (hj : 1 ≤ j) (h1 : x ≤ sRow d j + d)
    (h2 : sRow d j ≤ x + d) : x = sRow d j := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hx
  have hs := sRow_succ (d := d) hj
  rw [mul_comm] at hs
  have e1 : (d + 1) * q < (d + 1) * (j + 1) := by rw [mul_add, mul_one]; omega
  have e2 : (d + 1) * j < (d + 1) * (q + 1) := by rw [mul_add, mul_one]; omega
  have := Nat.lt_of_mul_lt_mul_left e1
  have := Nat.lt_of_mul_lt_mul_left e2
  have hqj : q = j := by omega
  rw [hqj] at hq
  omega

theorem seam_idx {j : ℕ} (hj : 1 ≤ j) : (sRow d j + 1) / (d + 1) = j := by
  rw [sRow_succ hj, Nat.mul_div_cancel _ (Nat.succ_pos d)]

/-- The rows near seam `j` are on while seam `j` is merged. -/
theorem chain_on {j : ℕ} (hj : 1 ≤ j) {ρ : ℕ} (hρ : m0 j ≤ ρ ∧ ρ ≤ m1 j) {x : ℕ}
    (h1 : x ≤ sRow d j + d) (h2 : sRow d j ≤ x + d) : chainOff d m0 m1 ρ x = false := by
  by_cases hx : (x + 1) % (d + 1) = 0
  · obtain rfl := seam_eq hx hj h1 h2
    simp [chainOff, seam_idx hj, hρ.1, hρ.2]
  · exact chainOff_false (by simp [seamOff, hx])

/-- The rows near seam `j`, other than the seam, are not seams. -/
theorem not_seam {j : ℕ} (hj : 1 ≤ j) {x : ℕ} (hne : x ≠ sRow d j) (h1 : x ≤ sRow d j + d)
    (h2 : sRow d j ≤ x + d) : seamOff d x = false := by
  by_contra h
  exact hne (seam_eq (by simpa [seamOff] using h) hj h1 h2)

/-- The rows of a patch are not seams. -/
theorem patch_row {j t : ℕ} (ht : t < d) : seamOff d (j * (d + 1) + t) = false := by
  simp only [seamOff, decide_eq_false_iff_not]
  rw [show j * (d + 1) + t + 1 = (t + 1) + (d + 1) * j by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem le_sRow {j : ℕ} (hj : 1 ≤ j) : d ≤ sRow d j := by
  have := sRow_succ (d := d) hj
  have : d + 1 ≤ j * (d + 1) := Nat.le_mul_of_pos_left _ hj
  omega

theorem sRow_lt {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : sRow d j + 1 ≤ k * (d + 1) := by
  rw [sRow_succ hj]
  exact Nat.mul_le_mul_right _ hjk

/-! ### Distances -/

/-- **The in-flight outcome of seam `j` has distance `min(d, m1 j - m0 j + 1)`.** -/
theorem distGE_chain_seam (hd : 1 ≤ d) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (h01 : m0 j ≤ m1 j)
    (h1T : m1 j ≤ T) :
    (memDemT (chainSched d k T m0 m1) (chainE d k T m0 m1)
      (rMask ⟨m0 j, by omega⟩ (seamBand d k j))).DistGE (min d (m1 j - m0 j + 1)) := by
  have hsd := le_sRow (d := d) hj1
  have hsk := sRow_lt (d := d) hj1 hjk
  have hDd : min d (m1 j - m0 j + 1) ≤ d := min_le_left _ _
  have hDM : min d (m1 j - m0 j + 1) ≤ m1 j - m0 j + 1 := min_le_right _ _
  have hon : ∀ i : Fin (min d (m1 j - m0 j + 1)), ∀ x, sRow d j - 1 - i.val ≤ x →
      x ≤ sRow d j + 1 + i.val → chainOff d m0 m1 (m0 j + i.val) x = false := by
    intro i x h1 h2
    have := i.isLt
    exact chain_on hj1 ⟨by omega, by omega⟩ (by omega) (by omega)
  refine distGE_cutSched (chainE d k T m0 m1) _
    (fun i => TVSurgery.cutCoef (S := chainSched d k T m0 m1) (seamBand d k j)
      (band (chainR d k) d (sRow d j - 1 - i.val) (sRow d j + 1 + i.val)) (m0 j) (m0 j + i.val))
    (fun i => ⟨m0 j + i.val, by have := i.isLt; omega⟩)
    (fun i => sRow d j - 1 - i.val) (fun i => sRow d j + 1 + i.val)
    (fun i => by omega) (fun i => by have := i.isLt; change _ < k * (d + 1) + d; omega)
    hon
    (fun i => ?_) (fun i i' h => ?_) (fun i i' h => ?_) (fun i i' h => ?_)
  · have := i.isLt
    refine cut_identity_on (fun b hb => ?_) (by omega) (by omega) (fun b hb t ht1 ht2 => ?_)
      (fun b hb hbB => ?_)
    · simp only [seamBand, band, mem_filter, mem_univ, true_and] at hb ⊢
      omega
    · exact zOff_band (fun x h1 h2 => chain_on hj1 ⟨ht1, by omega⟩ (by omega) (by omega)) hb
    · simp only [seamBand, band, mem_filter, mem_univ, true_and] at hb hbB
      have hz : zOff (seamOff d) b = false := by
        simp only [zOff, Bool.or_eq_false_iff]
        exact ⟨not_seam hj1 (by omega) (by omega) (by omega),
          not_seam hj1 (by omega) (by omega) (by omega)⟩
      exact ⟨by simp [chainRnd, hz], fun t _ => zOff_chain hz t⟩
  · have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by omega)
  · have := i.isLt
    have := i'.isLt
    exact Fin.ext (by omega)
  · have := Fin.lt_def.1 h
    simp only at this
    have := i'.isLt
    constructor <;> omega

/-- **The final readout of patch `j` has distance `d`.** -/
theorem distGE_chain_patch (hd : 1 ≤ d) {j : ℕ} (hjk : j ≤ k) :
    (memDemT (chainSched d k T m0 m1) (chainE d k T m0 m1)
      (TVExtraction.obsRow (zrow (chainR d k) d (j * (d + 1))))).DistGE d := by
  have hjR : j * (d + 1) ≤ k * (d + 1) := Nat.mul_le_mul_right _ hjk
  refine distGE_cutSched_readout (j * (d + 1)) (by change _ < k * (d + 1) + d; omega)
    (fun i : Fin d => j * (d + 1) + i.val)
    (fun i => by have := i.isLt; change _ < k * (d + 1) + d; omega)
    (fun i i' h => Fin.ext (by simpa using h)) (fun i b hb => ?_)
  have := i.isLt
  rw [min_eq_left (by omega), max_eq_right (by omega)] at hb
  simp only [band, mem_filter, mem_univ, true_and] at hb
  have hz : zOff (seamOff d) b = false := by
    simp only [zOff, Bool.or_eq_false_iff]
    constructor
    · rw [show (coordR b).1.val - 1 = j * (d + 1) + ((coordR b).1.val - 1 - j * (d + 1)) by
        omega]
      exact patch_row (by omega)
    · rw [show (coordR b).1.val = j * (d + 1) + ((coordR b).1.val - j * (d + 1)) by omega]
      exact patch_row (by omega)
  exact ⟨by simp [chainRnd, hz], fun t _ => zOff_chain hz t⟩

/-- The logical observables of the chain: the in-flight outcome of every seam and the final
readout of every patch. -/
noncomputable def chainW (d k T : ℕ) (m0 m1 : ℕ → ℕ) :
    Fin k ⊕ Fin (k + 1) → Fin (circT (chainSched d k T m0 m1)).numMeas → F2
  | .inl j => rMask ⟨min (m0 (j.val + 1)) T, Nat.lt_succ_of_le (min_le_right _ _)⟩
      (seamBand d k (j.val + 1))
  | .inr j => TVExtraction.obsRow (zrow (chainR d k) d (j.val * (d + 1)))

/-- The merge windows: seam `j` is merged in at least `M` rounds, all before the end. -/
def Windows (k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → m0 j ≤ m1 j ∧ m1 j ≤ T ∧ M ≤ m1 j - m0 j + 1

theorem chainW_inl {M : ℕ} (hM : Windows k T m0 m1 M) (j : Fin k) :
    chainW d k T m0 m1 (.inl j) =
      rMask ⟨m0 (j.val + 1), by have := hM (j.val + 1) (by omega) (by omega); omega⟩
        (seamBand d k (j.val + 1)) := by
  have h := hM (j.val + 1) (by omega) (by omega)
  simp only [chainW]
  congr 2
  exact min_eq_left (by omega)

/-- **The distance of the joint law of the chain** is `min(d, M)`. -/
theorem distGE_chainJoint (hd : 1 ≤ d) {M : ℕ} (hM : Windows k T m0 m1 M) :
    (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
      (chainW d k T m0 m1)).DistGE (min d M) := by
  refine distGE_memDemTM _ _ fun o => ?_
  rcases o with j | j
  · have h := hM (j.val + 1) (by omega) (by omega)
    rw [chainW_inl hM]
    exact TVSurgery.dist_mono (distGE_chain_seam hd (by omega) (by omega) h.1 h.2.1)
      (min_le_min_left d h.2.2)
  · exact TVSurgery.dist_mono (distGE_chain_patch hd (by omega)) (min_le_left _ _)

/-- The observables of the chain are deterministic. -/
theorem chainW_detCond (hd : 1 ≤ d) {M : ℕ} (hM : Windows k T m0 m1 M)
    (A : LinearCode F2 (RQ (chainR d k) d))
    (hzS : ∀ j, 1 ≤ j → j ≤ k →
      zrow (chainR d k) d (sRow d j - 1) + zrow (chainR d k) d (sRow d j + 1) ∈ A.dual)
    (hzP : ∀ j ≤ k, zrow (chainR d k) d (j * (d + 1)) ∈ A.dual)
    (o : Fin k ⊕ Fin (k + 1)) :
    DetCond (S := chainSched d k T m0 m1) A (chainW d k T m0 m1 o) := by
  rcases o with j | j
  · have h := hM (j.val + 1) (by omega) (by omega)
    have hsd := le_sRow (d := d) (j := j.val + 1) (by omega)
    have hsk := sRow_lt (d := d) (k := k) (j := j.val + 1) (by omega) (by omega)
    rw [chainW_inl hM]
    have hz : zU (S := chainSched d k T m0 m1) ⟨m0 (j.val + 1), by omega⟩
        (seamBand d k (j.val + 1)) =
        zrow (chainR d k) d (sRow d (j.val + 1) - 1) +
          zrow (chainR d k) d (sRow d (j.val + 1) + 1) :=
      zU_band (fun x h1 h2 => chain_on (by omega) ⟨le_rfl, h.1⟩ (by omega) (by omega))
        (by omega) (by change _ < k * (d + 1) + d; omega)
    refine detCond_rMask A _ _ (by rw [hz]; exact hzS _ (by omega) (by omega)) fun r a _ => ?_
    rw [hz, dotProduct_add, cut_hX_dot_zrow, cut_hX_dot_zrow, add_zero]
  · exact detCond_obsRow A _ (hzP _ (by omega)) fun r a => cut_hX_dot_zrow r a _

/-! ### The threshold bound -/

/-- **The circuit-level threshold bound for lattice surgery on a chain of patches.** A chain of
`k + 1` distance-`d` rotated surface-code patches, each seam merged in a window of at least `M`
rounds, read out transversally. The decoded tuple of logical outcomes (the in-flight
`Z_{j-1} ⊗ Z_j` outcome of every seam and the final logical `Z` of every patch) has the ideal
law up to the cluster bound with distance `min(d, M)`, from every input on which the checks off
the seams, the seam products and the patch logicals are deterministic, under local stochastic
circuit noise below threshold. -/
theorem chain_decoded_tv_le (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (hM : Windows k T m0 m1 M) (A : LinearCode F2 (RQ (chainR d k) d))
    (hZA : ∀ b ∉ chainRnd d k, (rectSched (chainR d k) d).hZ b ∈ A.dual)
    (hzS : ∀ j, 1 ≤ j → j ≤ k →
      zrow (chainR d k) d (sRow d j - 1) + zrow (chainR d k) d (sRow d j + 1) ∈ A.dual)
    (hzP : ∀ j ≤ k, zrow (chainR d k) d (j * (d + 1)) ∈ A.dual)
    {dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
      (chainW d k T m0 m1))} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2)
      (o₀ : Fin k ⊕ Fin (k + 1) → F2),
      ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (stateCode (S := rectSched (chainR d k) d) (T := T) A).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
            (rectSched (chainR d k) d).nZ 4 T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelT (chainSched d k T m0 m1)) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w) (liftIdeal (delta o₀)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d M /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  tvM_decoded_tv_le A cut_isSub (chainE d k T m0 m1) cut_constAt
    (cut_detCond A fun b hb _ => hZA b hb) _ (chainW_detCond hd hM A hzS hzP) card_sX_le
    card_sZ_le (le_min hd hM1) (distGE_chainJoint hd hM) hdec

/-! ### The seam input -/

/-- The `X`-stabilizer space of the seam input: the vectors on the seams. The input state has the
seam qubits in `|+⟩` and all other data qubits in `|0⟩`. -/
def chainCode (d k : ℕ) : LinearCode F2 (RQ (chainR d k) d) where
  carrier := {x | ∀ q : RQ (chainR d k) d, seamOff d q.1.val = false → x q = 0}
  add_mem' := by
    intro x y hx hy q hq
    simp [hx q hq, hy q hq]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c x hx q hq
    simp [hx q hq]

theorem mem_dual_chainCode {v : RQ (chainR d k) d → F2}
    (hv : ∀ q : RQ (chainR d k) d, seamOff d q.1.val = true → v q = 0) :
    v ∈ (chainCode d k).dual := by
  refine LinearCode.mem_dual.2 fun x hx => ?_
  rw [dotProduct]
  refine Finset.sum_eq_zero fun q _ => ?_
  cases h : seamOff d q.1.val
  · rw [hx q h, zero_mul]
  · rw [hv q h, mul_zero]

/-- The seam input: the patches in `|0…0⟩`, the seams in `|+⟩`. -/
noncomputable abbrev chainState (d k T : ℕ) :
    (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ :=
  cssZeroState (inputCSS (S := rectSched (chainR d k) d) (T := T) (chainCode d k))

theorem zrow_mem_chainCode {x : ℕ} (hx : seamOff d x = false) :
    zrow (chainR d k) d x ∈ (chainCode d k).dual :=
  mem_dual_chainCode fun q hq => by
    simp only [zrow]
    exact ite_eq_right fun h => by rw [h] at hq; rw [hq] at hx; exact absurd hx (by simp)

theorem chainCode_hZA :
    ∀ b ∉ chainRnd d k, (rectSched (chainR d k) d).hZ b ∈ (chainCode d k).dual :=
  fun b hb => mem_dual_chainCode fun q hq =>
    hZ_off (Bool.eq_false_iff.2 fun h' => hb (by simp [chainRnd, h'])) q hq

theorem chainCode_hzS (hd : 1 ≤ d) : ∀ j, 1 ≤ j → j ≤ k →
    zrow (chainR d k) d (sRow d j - 1) + zrow (chainR d k) d (sRow d j + 1) ∈
      (chainCode d k).dual := fun j hj1 _ => by
  have hsd := le_sRow (d := d) hj1
  exact Submodule.add_mem _
    (zrow_mem_chainCode (not_seam hj1 (by omega) (by omega) (by omega)))
    (zrow_mem_chainCode (not_seam hj1 (by omega) (by omega) (by omega)))

theorem chainCode_hzP (hd : 1 ≤ d) :
    ∀ j ≤ k, zrow (chainR d k) d (j * (d + 1)) ∈ (chainCode d k).dual :=
  fun j _ => zrow_mem_chainCode (by simpa using patch_row (d := d) (j := j) hd)

/-- **Lattice surgery on a chain from the seam input, decoded by minimum weight.** -/
theorem chain_seam_minWeight_tv_le (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM1 : 1 ≤ M) (hM : Windows k T m0 m1 M) :
    ∃ (d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2)
      (o₀ : Fin k ⊕ Fin (k + 1) → F2),
      ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
          (rectSched (chainR d k) d).nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        tvDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
            (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
            (faultModelT (chainSched d k T m0 m1))
            (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
              (chainW d k T m0 m1)).minWeightDecoder d₀
            (Matrix.vecMulVec (chainState d k T) (star (chainState d k T))) w)
            (liftIdeal (delta o₀)) ≤
          (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
              (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d M /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  obtain ⟨d₀, o₀, h⟩ := chain_decoded_tv_le d k T m0 m1 M hd hM1 hM (chainCode d k)
    chainCode_hZA (chainCode_hzS hd) (chainCode_hzP hd)
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving
  exact ⟨d₀, o₀, fun hw hp hpt =>
    h (cssZeroState_mem_zeroCodeSpace _) (cssZeroState_norm _) hw hp hpt⟩

/-! ### The threshold theorem -/

/-- The number of fault mechanisms of `3d + 1` rounds on a chain of `k + 1` patches is cubic in
`d`. -/
theorem card_mech_chain_le (d k : ℕ) :
    (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
      (rectSched (chainR d k) d).nZ 4 (3 * d)) : ℝ) ≤
      (420 * ((k : ℝ) + 1)) * ((d : ℝ) + 1) ^ 3 := by
  have h : Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
      (rectSched (chainR d k) d).nZ 4 (3 * d)) =
      (3 * d + 1) * (3 * ((k * (d + 1) + d) * d) +
        16 * 4 * ((k * (d + 1) + d + 1) * (d + 1)) +
        16 * 4 * ((k * (d + 1) + d + 1) * (d + 1)) + 3 * ((k * (d + 1) + d + 1) * (d + 1)) +
        4 * ((k * (d + 1) + d + 1) * (d + 1))) + (k * (d + 1) + d) * d := by
    refine (card_mech (S := rectSched (chainR d k) d) (T := 3 * d)).trans ?_
    simp only [rectSched, Fintype.card_prod, Fintype.card_fin]
  have hn : Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
      (rectSched (chainR d k) d).nZ 4 (3 * d)) ≤ 420 * (k + 1) * (d + 1) ^ 3 := by
    rw [h]
    set N := (k + 1) * ((d + 1) * (d + 1)) with hN
    have e : (k * (d + 1) + d + 1) * (d + 1) = N := by rw [hN]; ring
    have h1 : (k * (d + 1) + d) * d ≤ N := by rw [hN]; nlinarith
    have h2 : 3 * ((k * (d + 1) + d) * d) + 16 * 4 * ((k * (d + 1) + d + 1) * (d + 1)) +
        16 * 4 * ((k * (d + 1) + d + 1) * (d + 1)) + 3 * ((k * (d + 1) + d + 1) * (d + 1)) +
        4 * ((k * (d + 1) + d + 1) * (d + 1)) ≤ 138 * N := by
      rw [e]; omega
    have h3 : (3 * d + 1) * (138 * N) ≤ 414 * (k + 1) * (d + 1) ^ 3 := by
      have : 3 * d + 1 ≤ 3 * (d + 1) := by omega
      calc (3 * d + 1) * (138 * N) ≤ (3 * (d + 1)) * (138 * N) := Nat.mul_le_mul_right _ this
        _ = 414 * (k + 1) * (d + 1) ^ 3 := by rw [hN]; ring
    have h4 : (k * (d + 1) + d) * d ≤ 6 * (k + 1) * (d + 1) ^ 3 := by
      refine h1.trans ?_
      rw [hN]
      have : (k + 1) * ((d + 1) * (d + 1)) * 1 ≤ (k + 1) * ((d + 1) * (d + 1)) * (6 * (d + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      calc (k + 1) * ((d + 1) * (d + 1)) = (k + 1) * ((d + 1) * (d + 1)) * 1 := by ring
        _ ≤ _ := this
        _ = 6 * (k + 1) * (d + 1) ^ 3 := by ring
    calc _ ≤ (3 * d + 1) * (138 * N) + (k * (d + 1) + d) * d :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _
      _ ≤ 414 * (k + 1) * (d + 1) ^ 3 + 6 * (k + 1) * (d + 1) ^ 3 := Nat.add_le_add h3 h4
      _ = 420 * (k + 1) * (d + 1) ^ 3 := by ring
  exact_mod_cast hn

/-- The simultaneous merge of all seams in the rounds `d, …, 2d` of `3d + 1` rounds. -/
theorem windows_ghz (d k : ℕ) : Windows k (3 * d) (fun _ => d) (fun _ => 2 * d) (d + 1) :=
  fun _ _ _ => by
    change d ≤ 2 * d ∧ 2 * d ≤ 3 * d ∧ d + 1 ≤ 2 * d - d + 1
    exact ⟨by omega, by omega, by omega⟩

/-- **The threshold theorem for multi-patch lattice surgery.** For every number `k + 1` of
patches, every physical error rate `p` below the threshold `(2 e Δ)⁻²` and every `ε > 0`, there is
a distance beyond which the simultaneous `Z`-merge of a chain of `k + 1` distance-`d` rotated
surface-code patches (from the seam input; `d` rounds on the separate patches, `d + 1` merged
rounds, `d` rounds after the split; decoded by minimum weight) outputs all `k` seam outcomes
`Z_{j-1} ⊗ Z_j` and all `k + 1` final patch logicals with the ideal joint law up to
total-variation error `ε`, under every local stochastic circuit noise of strength `p`. -/
theorem chain_threshold (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ (d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2)
        (o₀ : Fin k ⊕ Fin (k + 1) → F2),
        ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
            (rectSched (chainR d k) d).nZ 4 (3 * d)) → ℝ},
          IsLocalStochastic w (fun _ => p) →
          tvDist (mixedDecodedOutLaw (circT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
              (detectorsTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
              (faultModelT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
              (memDemTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d))).minWeightDecoder d₀
              (Matrix.vecMulVec (chainState d k (3 * d)) (star (chainState d k (3 * d)))) w)
              (liftIdeal (delta o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := RotatedMemory.eventually_cubic_bound_le' (K := 420 * ((k : ℝ) + 1))
    (by positivity) hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, o₀, h⟩ := chain_seam_minWeight_tv_le d k (3 * d) (fun _ => d) (fun _ => 2 * d)
    (d + 1) hd1 (by omega) (windows_ghz d k)
  refine ⟨d₀, o₀, fun hw => ?_⟩
  have h' := h hw hp0 hp
  rw [show min d (d + 1) = d by omega] at h'
  exact h'.trans (hN _ (card_mech_chain_le d k))

/-- **The threshold theorem for multi-patch lattice surgery under circuit-level depolarizing
noise.** -/
theorem chain_threshold_depol (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ (d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2)
        (o₀ : Fin k ⊕ Fin (k + 1) → F2),
          tvDist (mixedDecodedOutLaw (circT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
              (detectorsTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
              (faultModelT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
              (memDemTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d))).minWeightDecoder d₀
              (Matrix.vecMulVec (chainState d k (3 * d)) (star (chainState d k (3 * d))))
              (depolWeight (rectSched (chainR d k) d) (3 * d) p))
              (liftIdeal (delta o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := chain_threshold k hp0 hp hε
  exact ⟨D, fun d hd => let ⟨d₀, o₀, h⟩ := hD d hd
    ⟨d₀, o₀, h (isLocalStochastic_depolWeight hp0
      (hp.le.trans RotatedMemory.threshold_le_one))⟩⟩

end TVChain
