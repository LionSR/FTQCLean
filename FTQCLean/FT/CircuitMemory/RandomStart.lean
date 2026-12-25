/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Threshold

/-!
# Circuit-level `Z`-memory from an arbitrary CSS input state

The `Z`-memory threshold of `FT/CircuitMemory/Threshold.lean` starts from a stabilizer state in
which every `Z`-check has a deterministic value, so the first outcome of every check is a
detector. Here a set `B` of `Z`-checks may be random on the input: their first outcomes are not
detectors, and only the changes of their outcomes are. This is what happens when a code is
*grown* or two codes are *merged* by lattice surgery: the new checks across the seam start with
random outcomes, while their product, a logical operator of the old codes, is deterministic.

The detectors are those of the time-varying extraction circuit of the constant schedule with the
first comparisons of the checks of `B` excluded (`FT/CircuitTV/Memory.lean`), so determinism,
locality and degree are those of `FT/CircuitTV/`; the cut certificates carry over from the
memory, with certificates that do not use the random checks.

## Main definitions

* `CSSExtraction.detectorsR`, `CSSExtraction.memDemR`: the detectors and the detector error model
  with random-start checks `B`.

## Main results

* `CSSExtraction.detectorsR_isStateDeterministic`, `CSSExtraction.degree_memDemR_le`,
  `CSSExtraction.distGE_memDemR_hook`.
* `CSSExtraction.memoryR_decoded_tv_le_hook`: **the circuit-level threshold bound from an
  arbitrary CSS input state**.
-/

open Finset Matrix FlatCircuit ComposableFT TVExtraction

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

variable (S T) in
/-- The detectors and the logical observable with random-start checks `B`: the first outcome of a
check of `B` is not a detector (its row is zero); all other detectors are those of the memory. -/
noncomputable abbrev detectorsR (zL : V → F2) (B : Finset (Fin S.nZ)) :
    DetectorData (circ S T) (Fin (T + 2) × Fin S.nZ) Unit :=
  detectorsT (.ofSched S T) ({0} ×ˢ B) (obsRow zL)

variable (S T) in
/-- The detector error model with random-start checks `B`. -/
noncomputable abbrev memDemR (zL : V → F2) (B : Finset (Fin S.nZ)) :
    DistProblem (Fin (T + 2) × Fin S.nZ) Unit (Mech V S.nX S.nZ S.W T) :=
  memDemT (.ofSched S T) ({0} ×ˢ B) (obsRow zL)

/-- **The detectors and the observable are deterministic** on the input state `stateCode A` if
every `Z`-check outside `B` and the logical `zL` lie in `A^⊥`. -/
theorem detectorsR_isStateDeterministic (A : LinearCode F2 V) (zL : V → F2)
    (B : Finset (Fin S.nZ)) (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0)
    (hZA : ∀ b ∉ B, S.hZ b ∈ A.dual) (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) (hzLA : zL ∈ A.dual) :
    (detectorsR S T zL B).IsStateDeterministic (stateCode A) :=
  detectorsTM_isStateDeterministic A _ _
    (fun d hd => detCond_detRow A horth d fun h0 => hZA _ fun hB =>
      hd (mem_product.2 ⟨mem_singleton.2 h0, hB⟩))
    fun _ => TVExtraction.detCond_obsRow (S := .ofSched S T) A zL hzLA fun _ => hzL

theorem isCommutingCheck_detR (zL : V → F2) (B : Finset (Fin S.nZ))
    (d : Fin (T + 2) × Fin S.nZ) :
    IsCommutingCheck (circ S T) ((detectorsR S T zL B).det.row d) :=
  isCommutingCheck_of_zSupp (S := .ofSched S T)
    (zSupp_detRowE (S := .ofSched S T) ({0} ×ˢ B) d)

theorem isCommutingCheck_obsR (zL : V → F2) (B : Finset (Fin S.nZ)) (o : Unit) :
    IsCommutingCheck (circ S T) ((detectorsR S T zL B).obs.row o) :=
  isCommutingCheck_of_zSupp (S := .ofSched S T) (zSupp_obsRow zL)

/-- **The degree bound** with random-start checks: removing detectors does not increase it. -/
theorem degree_memDemR_le (zL : V → F2) (B : Finset (Fin S.nZ)) {cX cZ : ℕ}
    (hX : ∀ q, (univ.filter fun p : Fin S.nX × Fin S.W => S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (univ.filter fun p : Fin S.nZ × Fin S.W => S.sZ p.1 p.2 = some q).card ≤ cZ)
    (μ : Mech V S.nX S.nZ S.W T) :
    ((memDemR S T zL B).adjGraph.neighborFinset μ).card ≤ memDelta S.W cX cZ :=
  degree_memDemTM_le (S := .ofSched S T) (isSub_ofSched S T) _ (fun d _ => constAt_ofSched S T d) _
    hX hZ μ

/-! ### Distance -/

/-- **The circuit-level distance with random-start checks**: cut certificates whose coefficients
vanish on `B` carry over from the memory. -/
theorem distGE_memDemR_hook {d : ℕ} (zL : V → F2) (B : Finset (Fin S.nZ)) (z : Fin d → V → F2)
    (lam : Fin d → Fin S.nZ → F2) (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b)
    (hlam : ∀ i, ∀ b ∈ B, lam i b = 0)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k u v i j, hookFlip S (z i) a k u v ≠ 0 → hookFlip S (z j) a k u v ≠ 0 → i = j)
    (hXz : ∀ i a, S.hX a ⬝ᵥ z i = 0) : (memDemR S T zL B).DistGE d :=
  distGE_memDemT_readout (S := .ofSched S T) _ zL z lam hz
    (fun i c hc => hlam i c.2 (mem_product.1 hc).2) hdisj (fun _ => hhook) fun i _ => hXz i

/-! ### The threshold bound -/

/-- **Circuit-level threshold for CSS `Z`-memory from an arbitrary CSS input state.** As
`memory_decoded_tv_le_hook`, except that the `Z`-checks of `B` need not be deterministic on the
input (`hZ b ∈ A^⊥` only for `b ∉ B`): their first outcomes are not detectors, and the cut
certificates do not use them. -/
theorem memoryR_decoded_tv_le_hook (A : LinearCode F2 V) (zL : V → F2) (B : Finset (Fin S.nZ))
    (horth : ∀ a b, S.hX a ⬝ᵥ S.hZ b = 0) (hZA : ∀ b ∉ B, S.hZ b ∈ A.dual)
    (hzL : ∀ a, S.hX a ⬝ᵥ zL = 0) (hzLA : zL ∈ A.dual) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.nX × Fin S.W =>
      S.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.nZ × Fin S.W =>
      S.sZ p.1 p.2 = some q).card ≤ cZ)
    {d : ℕ} (hd1 : 1 ≤ d) (z : Fin d → V → F2) (lam : Fin d → Fin S.nZ → F2)
    (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ b) (hlam : ∀ i, ∀ b ∈ B, lam i b = 0)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ a k u v i j, hookFlip S (z i) a k u v ≠ 0 → hookFlip S (z j) a k u v ≠ 0 → i = j)
    {dec : Decoder (memDemR S T zL B)} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin S.nZ → F2) (o₀ : Unit → F2),
      ∀ {ψ : (Qb V S T → F2) → ℂ}, ψ ∈ (stateCode A).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech V S.nX S.nZ S.W T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circ S T) (detectorsR S T zL B) (faultModel S T) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w) (liftIdeal (delta o₀)) ≤
            (Fintype.card (Mech V S.nX S.nZ S.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta S.W cX cZ : ℝ) * Real.sqrt p) :=
  qicCircuit_decoded_tv_le_of_isStateDeterministic (circ S T) measHermitian_circ
    (detectorsR S T zL B) (faultModel S T) (stateCode A)
    (detectorsR_isStateDeterministic A zL B horth hZA hzL hzLA)
    (isCommutingCheck_detR zL B) (isCommutingCheck_obsR zL B) hdec
    (degree_memDemR_le zL B hX hZ) (one_le_memDelta _ _ _)
    (distGE_memDemR_hook zL B z lam hz hlam hdisj hhook
      fun i a => by rw [hz]; exact hX_dotProduct_rep zL (lam i) horth hzL a) hd1

end CSSExtraction
