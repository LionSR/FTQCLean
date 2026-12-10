/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainBorn
import FTQCLean.FT.CircuitTV.Converse
import FTQCLean.FT.CircuitMemory.SurgeryX

/-!
# The two-sided threshold bound for surface-code memory

For the distance-`d` rotated surface-code memory (`3d` rounds) with minimum-weight decoding, one
reference syndrome gives both bounds.
* Upper bound: on every input state, the decoded outcome has the Born law of logical `Z` up to
  the cluster bound of order `(c √p)^d`.
* Lower bound: on the logical `|0⟩` input, the decoded law is, away from the Born law, at least
  the noise weight of the fault paths that put idle `X` faults on more than half of the first
  column (a weight-`d` logical `X`) at the start.

So the decoded error falls exactly as fast as the exclusive noise weight of `⌈d/2⌉` faults allows.

## Main definitions

* `TVChain.memCol`: the first column of data qubits, a logical `X` of weight `d`.

## Main results

* `TVChain.xcol_mem_dual_patchZ`: every column commutes with the `Z`-checks of the patches.
* `TVChain.memoryR_born_two_sided`: **the two-sided threshold bound for surface-code memory**.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open FTQCLean.Semantics

namespace TVChain

/-- The first column of data qubits of the single patch: a logical `X` of weight `d`. -/
def memCol (d : ℕ) : Finset (RQ (chainR d 0) d) :=
  univ.filter fun q => q.2.val = 0

theorem indicator_memCol (d : ℕ) : F2.indicator (memCol d) = xcol (chainR d 0) d 0 := by
  funext q
  simp [memCol, xcol, F2.indicator_apply]

theorem card_memCol (d : ℕ) (hd : 1 ≤ d) : (memCol d).card = d := by
  have e : memCol d = (univ : Finset (Fin (chainR d 0))) ×ˢ {(⟨0, hd⟩ : Fin d)} := by
    ext ⟨x, y⟩
    simp [memCol, Fin.ext_iff, eq_comm]
  rw [e, card_product, card_univ, Fintype.card_fin, card_singleton, mul_one]
  simp [chainR]

/-- **Every column commutes with the `Z`-checks of the patches.** -/
theorem xcol_mem_dual_patchZ (d k j : ℕ) : xcol (chainR d k) d j ∈ (patchZ d k).dual := by
  refine LinearCode.mem_dual.2 fun y hy => ?_
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, _, rfl⟩ := hx
    exact hZ_dotProduct_xcol b j
  | zero => exact zero_dotProduct _
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

theorem zrow_dotProduct_xcol {R C : ℕ} (hR : 0 < R) (hC : 0 < C) :
    zrow R C 0 ⬝ᵥ xcol R C 0 = 1 := by
  have h : ∀ q : RQ R C, zrow R C 0 q * xcol R C 0 q =
      if q = ((⟨0, hR⟩ : Fin R), (⟨0, hC⟩ : Fin C)) then 1 else 0 := by
    rintro ⟨x, y⟩
    simp only [zrow, xcol, Prod.mk.injEq, Fin.ext_iff]
    split_ifs <;> simp_all
  simp only [dotProduct, h, sum_ite_eq', mem_univ, ite_true]

/-- The memory schedule: a single patch, `3d` rounds. -/
abbrev memS (d : ℕ) : TSched (RQ (chainR d 0) d) (3 * d) :=
  chainSched d 0 (3 * d) (fun _ => d) (fun _ => 2 * d)

/-- The excluded comparisons of the memory experiment. -/
abbrev memE (d : ℕ) : Finset (Fin (3 * d + 2) × Fin (rectSched (chainR d 0) d).nZ) :=
  chainE d 0 (3 * d) (fun _ => d) (fun _ => 2 * d)

/-- The observable of the memory experiment: the logical `Z` (first row) at the end. -/
noncomputable abbrev memW (d : ℕ) : Fin 0 ⊕ Fin 1 → Fin (circT (memS d)).numMeas → F2 :=
  chainW d 0 (3 * d) (fun _ => d) (fun _ => 2 * d)

/-- **The two-sided threshold bound for surface-code memory.** For the distance-`d` rotated
surface-code memory with minimum-weight decoding there is a reference syndrome `d₀` such that:
* on every input `ψ` of the patch, the decoded law is the Born law of the logical `Z` up to
  `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`, for every local stochastic noise of
  strength `p` below threshold;
* on the logical `|0⟩` input, for every local stochastic noise `w`, the decoded law is at least
  `∑ w(idle X faults on Y)` away from the Born law, the sum over the subsets `Y` of the first
  column with `2 |column \ Y| < d`. -/
theorem memoryR_born_two_sided (d : ℕ) (hd : 1 ≤ d) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchCode d 0 (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
            (rectSched (chainR d 0) d).nZ 4 (3 * d)) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (memS d)) (detectorsTM (memS d) (memE d) (memW d))
              (faultModelT (memS d)) (memDemTM (memS d) (memE d) (memW d)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) w)
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := 3 * d)
              (chainLog d 0 o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
                (rectSched (chainR d 0) d).nZ 4 (3 * d)) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ {w : Finset (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
          (rectSched (chainR d 0) d).nZ 4 (3 * d)) → ℝ}
        {q : Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
          (rectSched (chainR d 0) d).nZ 4 (3 * d) → ℝ},
        IsLocalStochastic w q →
        ∑ Y ∈ (memCol d).powerset with 2 * (memCol d \ Y).card < d, w (idleSet (memS d) Y) ≤
          tvDist (mixedDecodedOutLaw (circT (memS d)) (detectorsTM (memS d) (memE d) (memW d))
              (faultModelT (memS d)) (memDemTM (memS d) (memE d) (memW d)).minWeightDecoder d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))
                (star (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d) (patchZ d 0)
                  (patchZ_le_dual_bot d 0)))) w)
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := 3 * d)
              (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d)
                (patchZ d 0) (patchZ_le_dual_bot d 0)))) := by
  have hM := windows_ghz d 0
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have hdist : (memDemTM (memS d) (memE d) (memW d)).DistGE d := by
    have h := distGE_chainJoint hd hM
    rwa [show min d (d + 1) = d by omega] at h
  have e : (fun o => dataZ (S := rectSched (chainR d 0) d) (T := 3 * d)
      (dReg (S := memS d) (memW d o) 0)) = fun o => dataZ (chainLog d 0 o) :=
    funext fun o => by rw [dReg_chainW_zero hd hM]
  obtain ⟨d₀, hup, hlow⟩ := tvR_born_two_sided (patchZ d 0) (patchZ_le_dual_bot d 0) cut_isSub
    (memE d) cut_constAt
    (cut_detCond (patchZ d 0).dual fun b hb _ => by
      rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩) _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le hd hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm {w p} hw hp0 hp => ?_, fun {w q} hw => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · have ho : dReg (S := memS d) (memW d (.inr 0)) 0 ⬝ᵥ F2.indicator (memCol d) ≠ 0 := by
      rw [indicator_memCol, dReg_chainW_zero hd hM]
      simp only [chainLog, Fin.val_zero, zero_mul]
      rw [zrow_dotProduct_xcol (by simp [chainR]; omega) (by omega)]
      exact one_ne_zero
    have h := hlow (X := memCol d) (by rw [indicator_memCol]; exact xcol_mem_dual_patchZ d 0 0)
      ho hw
    rwa [e] at h

end TVChain
