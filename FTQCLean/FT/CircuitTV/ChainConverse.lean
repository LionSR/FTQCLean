/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.MemoryConverse

/-!
# The two-sided threshold bound for multi-patch lattice surgery

The chain surgery of `FT/CircuitTV/Chain.lean` (`k + 1` patches of distance `d`, `3d` rounds,
minimum-weight decoding) satisfies the same two-sided bound as the memory of
`FT/CircuitTV/MemoryConverse.lean`. The logical `X` used for the lower bound is the first column
of the first patch (`d` qubits): it commutes with every `Z`-check off the seams, since the checks
straddling the first patch and the first seam row touch a seam.

## Main definitions

* `TVChain.xcolLow`: the part of a column below a given row.
* `TVChain.patchCol`: the first column of the first patch.

## Main results

* `TVChain.chainR_born_two_sided`: **the two-sided threshold bound for chain lattice surgery**.
* `TVChain.chainR_two_sided_depol`: the two-sided bound under depolarizing noise, with the
  explicit lower bound `C(d, ⌊d/2⌋ + 1) (p/16)^(⌊d/2⌋+1) (1 - p)^L`.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open FTQCLean.Semantics

namespace TVChain

/-- The part of column `j` below row `D`. -/
def xcolLow (R C D j : ℕ) : RQ R C → F2 := fun q => if q.2.val = j ∧ q.1.val < D then 1 else 0

/-- A `Z`-check not on row `D` (or with `D ≥ R`) meets the part of a column below row `D`
evenly. -/
theorem hZ_dotProduct_xcolLow {R C D : ℕ} (r : Fin (R + 1)) (c : Fin (C + 1)) (j : ℕ)
    (hr : r.val ≠ D ∨ R ≤ D) :
    (rectSched R C).hZ (finProdFinEquiv (r, c)) ⬝ᵥ xcolLow R C D j = 0 := by
  rw [hZ_dot_eq, Fin.sum_univ_four]
  simp only [rotZ, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_two_iff, zero_le,
    ↓reduceIte, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, Nat.reduceMod,
    lt_self_iff_false, Nat.mod_self, Nat.not_ofNat_le_one, RotatedMemory.zAt_ite_none, zAt_qAt,
    xcolLow]
  split_ifs <;> first | rfl | omega

/-- The checks off the seams do not touch the first seam row `d`. -/
theorem coordR_ne_of_not_mem_chainRnd {d k : ℕ} {b : Fin (rectSched (chainR d k) d).nZ}
    (hb : b ∉ chainRnd d k) : (coordR b).1.val ≠ d := by
  intro h
  apply hb
  rw [chainRnd, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp [zOff, seamOff, h]

/-- **The first column of the first patch commutes with the `Z`-checks of the patches.** -/
theorem xcolLow_mem_dual_patchZ (d k : ℕ) :
    xcolLow (chainR d k) d d 0 ∈ (patchZ d k).dual := by
  refine LinearCode.mem_dual.2 fun y hy => ?_
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective b
    have h := coordR_ne_of_not_mem_chainRnd hb
    rw [coordR_apply] at h
    exact hZ_dotProduct_xcolLow r c 0 (Or.inl h)
  | zero => exact zero_dotProduct _
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

theorem zrow_dotProduct_xcolLow {R C D : ℕ} (hR : 0 < R) (hD : 0 < D) (hC : 0 < C) :
    zrow R C 0 ⬝ᵥ xcolLow R C D 0 = 1 := by
  have h : ∀ q : RQ R C, zrow R C 0 q * xcolLow R C D 0 q =
      if q = ((⟨0, hR⟩ : Fin R), (⟨0, hC⟩ : Fin C)) then 1 else 0 := by
    rintro ⟨x, y⟩
    simp only [zrow, xcolLow, Prod.mk.injEq, Fin.ext_iff]
    split_ifs <;> simp_all
  simp only [dotProduct, h, sum_ite_eq', mem_univ, ite_true]

/-- The first column of the first patch: a logical `X` of weight `d`. -/
def patchCol (d k : ℕ) : Finset (RQ (chainR d k) d) :=
  univ.filter fun q => q.2.val = 0 ∧ q.1.val < d

theorem indicator_patchCol (d k : ℕ) :
    F2.indicator (patchCol d k) = xcolLow (chainR d k) d d 0 := by
  funext q
  simp [patchCol, xcolLow, F2.indicator_apply]

theorem card_patchCol (d k : ℕ) (hd : 1 ≤ d) : (patchCol d k).card = d := by
  have hle : d ≤ chainR d k := by simp only [chainR]; omega
  have e : patchCol d k = ((univ : Finset (Fin d)).map ⟨fun x => (⟨x.val, by omega⟩ :
      Fin (chainR d k)), fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩) ×ˢ
      {(⟨0, hd⟩ : Fin d)} := by
    ext ⟨x, y⟩
    simp only [patchCol, mem_filter, mem_univ, true_and, mem_product, mem_map,
      mem_singleton, Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨x.val, h2⟩, rfl⟩, h1⟩
    · rintro ⟨⟨a, ha⟩, h1⟩
      exact ⟨h1, by rw [← ha]; exact a.isLt⟩
  rw [e, card_product, card_map, card_univ, Fintype.card_fin, card_singleton, mul_one]

theorem indicator_patchCol_mem_dual (d k : ℕ) :
    F2.indicator (patchCol d k) ∈ (patchZ d k).dual := by
  rw [indicator_patchCol]; exact xcolLow_mem_dual_patchZ d k

/-- The first column of the first patch flips the logical `Z` of that patch. -/
theorem dReg_chainW_dot_patchCol {d k T : ℕ} {m0 m1 : ℕ → ℕ} (hd : 1 ≤ d) {M : ℕ}
    (hM : Windows k T m0 m1 M) :
    dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 (.inr 0)) 0 ⬝ᵥ
      F2.indicator (patchCol d k) ≠ 0 := by
  rw [indicator_patchCol, dReg_chainW_zero hd hM]
  simp only [chainLog, Fin.val_zero, zero_mul]
  rw [zrow_dotProduct_xcolLow (by change 0 < k * (d + 1) + d; omega) (by omega) (by omega)]
  exact one_ne_zero

/-- **The spacelike logical of the chain**: idle `X` faults on the first column of the first patch
trigger no detector and flip the logical `Z` of that patch. -/
theorem isLogical_idleSet_patchCol {d k T : ℕ} {m0 m1 : ℕ → ℕ} (hd : 1 ≤ d) {M : ℕ}
    (hM : Windows k T m0 m1 M) :
    (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1)).IsLogical
      (F2.indicator (idleSet (chainSched d k T m0 m1) (patchCol d k))) :=
  isLogical_idleSet (patchZ d k) _ chainE_detCond _ (fun o => (chainW_detCond_bot hd hM o).1)
    (indicator_patchCol_mem_dual d k) (dReg_chainW_dot_patchCol hd hM)

/-- The chain schedule with the standard windows. -/
abbrev chS (d k : ℕ) : TSched (RQ (chainR d k) d) (3 * d) :=
  chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)

/-- The excluded comparisons of the chain with the standard windows. -/
abbrev chE (d k : ℕ) : Finset (Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ) :=
  chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d)

/-- The observables of the chain with the standard windows. -/
noncomputable abbrev chW (d k : ℕ) :
    Fin k ⊕ Fin (k + 1) → Fin (circT (chS d k)).numMeas → F2 :=
  chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)

/-- **The two-sided threshold bound for chain lattice surgery.** For the chain surgery of `k + 1`
distance-`d` patches with minimum-weight decoding there is a reference syndrome `d₀` such that:
* on every input `ψ` of the patches, the decoded law is the Born law of `Z_j ⊗ Z_{j+1}` and
  `Z_j` up to `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`, for every local stochastic
  noise of strength `p` below threshold;
* on the logical `|0⟩` input, for every local stochastic noise `w`, the decoded law is at least
  `∑ w(idle X faults on Y)` away from the Born law, the sum over the subsets `Y` of the first
  column of the first patch with `2 |column \ Y| < d`. -/
theorem chainR_born_two_sided (d k : ℕ) (hd : 1 ≤ d) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
            (rectSched (chainR d k) d).nZ 4 (3 * d)) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
              (faultModelT (chS d k)) (memDemTM (chS d k) (chE d k) (chW d k)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) w)
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 (3 * d)) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
          (rectSched (chainR d k) d).nZ 4 (3 * d)) → ℝ}
        {q : Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
          (rectSched (chainR d k) d).nZ 4 (3 * d) → ℝ},
        IsLocalStochastic w q →
        ∑ Y ∈ (patchCol d k).powerset with 2 * (patchCol d k \ Y).card < d,
            w (idleSet (chS d k) Y) ≤
          tvDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
              (faultModelT (chS d k)) (memDemTM (chS d k) (chE d k) (chW d k)).minWeightDecoder d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                  (patchZ_le_dual_bot d k))
                (star (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                  (patchZ_le_dual_bot d k)))) w)
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d)
                (patchZ d k) (patchZ_le_dual_bot d k)))) := by
  have hM := windows_ghz d k
  have hW := chainW_detCond_bot hd hM
  have hdist : (memDemTM (chS d k) (chE d k) (chW d k)).DistGE d := by
    have h := distGE_chainJoint hd hM
    rwa [show min d (d + 1) = d by omega] at h
  have e := dataZ_dReg_chainW hd hM
  obtain ⟨d₀, hup, hlow⟩ := tvR_born_two_sided (patchZ d k) (patchZ_le_dual_bot d k) cut_isSub
    (chE d k) cut_constAt
    chainE_detCond _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le hd hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm {w p} hw hp0 hp => ?_, fun {w q} hw => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · have ho := dReg_chainW_dot_patchCol hd hM
    have h := hlow (X := patchCol d k)
      (indicator_patchCol_mem_dual d k) ho hw
    rwa [e] at h

/-- **The two-sided threshold bound for chain lattice surgery under depolarizing noise.** For the
chain surgery of `k + 1` distance-`d` patches with minimum-weight decoding, under location-wise
depolarizing noise of strength `p`, there is one reference syndrome `d₀` for which:
* on every input `ψ` of the patches, if `p` is below threshold, the decoded law is the Born law
  of `Z_j ⊗ Z_{j+1}` and `Z_j` up to `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`;
* on the logical `|0⟩` input, the decoded law is at least
  `C(d, ⌊d/2⌋ + 1) (p/16)^(⌊d/2⌋ + 1) (1 - p)^L` away from the Born law (`L` the number of
  locations): the error really is of order `p^(d/2)`, no smaller. -/
theorem chainR_two_sided_depol (d k : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
              (faultModelT (chS d k)) (memDemTM (chS d k) (chE d k) (chW d k)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 (3 * d)) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
          (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
            Loc (RQ (chainR d k) d) (rectSched (chainR d k) d))) ≤
        tvDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
            (faultModelT (chS d k)) (memDemTM (chS d k) (chE d k) (chW d k)).minWeightDecoder d₀
            (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                (patchZ_le_dual_bot d k))
              (star (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                (patchZ_le_dual_bot d k))))
            (depolWeight (rectSched (chainR d k) d) (3 * d) p))
          (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
            (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d)
              (patchZ d k) (patchZ_le_dual_bot d k)))) := by
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d k) d) (T := 3 * d) hp0 hp1
  obtain ⟨d₀, hup, hlow⟩ := chainR_born_two_sided d k hd
  refine ⟨d₀, fun hψ hnorm hp => hup hψ hnorm hw hp0 hp, le_trans ?_ (hlow hw)⟩
  have hsub : (patchCol d k).powersetCard (d / 2 + 1) ⊆
      (patchCol d k).powerset.filter fun Y => 2 * (patchCol d k \ Y).card < d := by
    intro Y hY
    obtain ⟨hYX, hYc⟩ := mem_powersetCard.1 hY
    refine mem_filter.2 ⟨mem_powerset.2 hYX, ?_⟩
    rw [card_sdiff_of_subset hYX, card_patchCol d k hd, hYc]
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun Y _ _ => hw.nonneg _)
  calc ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
        (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
          Loc (RQ (chainR d k) d) (rectSched (chainR d k) d))) =
      ∑ Y ∈ (patchCol d k).powersetCard (d / 2 + 1), (p / 16) ^ Y.card *
        (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
          Loc (RQ (chainR d k) d) (rectSched (chainR d k) d)) := by
        rw [sum_congr rfl fun Y hY => by rw [(mem_powersetCard.1 hY).2], sum_const,
          card_powersetCard, card_patchCol d k hd, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun Y _ => le_depolWeight_idleSet (S := chS d k) hp0 hp1 Y

end TVChain
