/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.RotatedBadOrder

/-!
# The right `CNOT` order: the full circuit distance of the rotated surface code

The rotated surface code on an `R × C` rectangle with its `X`-checks measured row by row and its
`Z`-checks column by column (`RotRect.rectSched`) has, as a fixed schedule of the extraction
circuit, the circuit distance `R` in the `Z`-memory and `C` in the `X`-memory, the code distances:
every hook flips the parity of one row (of one column, in the `X`-memory), and the rows (columns)
are disjoint representatives of the logical operator. The decoded errors are therefore
`Θ((T + 1) p^⌈R/2⌉)` and `Θ((T + 1) p^⌈C/2⌉)`. In the other order the distance is halved
(`FT/CircuitTV/RotatedBadOrder.lean`).

## Main results

* `TVRotatedGood.rotated_good_distance`, `TVRotatedGood.rotated_good_distanceX`: the circuit
  distance of the `Z`-memory is exactly `R` and that of the `X`-memory exactly `C`.
* `TVRotatedGood.rotated_good_theta`, `TVRotatedGood.rotated_good_thetaX`: the decoded errors.
* `TVRotatedGood.rotated_order_distance`: `d` against `⌈d/2⌉` on the square.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRotatedBad

namespace TVRotatedGood

variable {R C : ℕ}

/-- **The circuit distance of the `Z`-memory with the row-by-row order is exactly `R`.** -/
theorem rotated_good_distance (R C T : ℕ) (hR : 1 ≤ R) (hC : 1 ≤ C) :
    (memDemTM (TSched.ofSched (rectSched R C) T) ∅ fun _ : Unit => obsRow (zrow R C 0)).DistGE R ∧
      ¬ (memDemTM (TSched.ofSched (rectSched R C) T) ∅
        fun _ : Unit => obsRow (zrow R C 0)).DistGE (R + 1) := by
  refine ⟨distGE_ofSched_cuts _ T _ horth (fun a => hX_dotProduct_zrow a 0)
    (fun i : Fin R => zrow R C i.val) (fun i => lamR R C i.val) (fun i => zrow_eq i.val i.isLt)
    zrow_disj (fun a k u v i j hi hj => ?_), ?_⟩
  · obtain ⟨ρ, hρ⟩ := exists_hook_row a k
    exact Fin.ext ((hρ u v _ hi).trans (hρ u v _ hj).symm)
  · have h := ofSched_not_distGE_logical (rectSched R C) T (zrow R C 0) (xcol R C 0)
      (fun b => hZ_dotProduct_xcol b 0) (by rw [zrow_dotProduct_xcol hR hC]; exact one_ne_zero)
    rwa [hammingNorm_xcol hC] at h

/-- **The circuit distance of the `X`-memory with the column-by-column order is exactly `C`.** The
detector error model of the `X`-memory is the one of the `Z`-memory of the exchanged schedule. -/
theorem rotated_good_distanceX (R C T : ℕ) (hR : 1 ≤ R) (hC : 1 ≤ C) :
    (memDemTM (TSched.ofSched (rectSched R C).swap T) ∅
        fun _ : Unit => obsRow (xcol R C 0)).DistGE C ∧
      ¬ (memDemTM (TSched.ofSched (rectSched R C).swap T) ∅
        fun _ : Unit => obsRow (xcol R C 0)).DistGE (C + 1) := by
  refine ⟨distGE_ofSched_cuts _ T _ (Sched.swap_orth horth) (fun b => hZ_dotProduct_xcol b 0)
    (fun j : Fin C => xcol R C j.val) (fun j => lamC R C j.val) (fun j => xcol_eq j.val j.isLt)
    xcol_disj (fun b k u v i j hi hj => ?_), ?_⟩
  · obtain ⟨ρ, hρ⟩ := exists_hook_col b k
    exact Fin.ext ((hρ u v _ hi).trans (hρ u v _ hj).symm)
  · have h := ofSched_not_distGE_logical (rectSched R C).swap T (xcol R C 0) (zrow R C 0)
      (fun a => hX_dotProduct_zrow a 0)
      (by rw [dotProduct_comm, zrow_dotProduct_xcol hR hC]; exact one_ne_zero)
    rwa [hammingNorm_zrow hR] at h

/-- **The decoded error of the rotated surface-code `Z`-memory is `Θ((T + 1) p^⌈R/2⌉)`.** Under
depolarizing noise of strength `p` below the threshold `(2 e Δ)^-2` with `Δ = memDelta 4 4 4`, there
is one reference syndrome `d₀` for which, on the logical `|0⟩` input, no decoder is closer to the
Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with `a = C(R, k) (p/16)^k (1 - p)^k` and
`R ≤ 2k ≤ 2R`, while minimum-weight decoding is within
`|faults| / (e Δ) · (2 e Δ)^R p^⌈R/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. -/
theorem rotated_good_theta (R C T : ℕ) (hR : 1 ≤ R) (hC : 1 ≤ C) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched R C).nZ → F2,
      (∀ (dec : Decoder (memDemTM (TSched.ofSched (rectSched R C) T) ∅
          fun _ : Unit => obsRow (zrow R C 0))) {k : ℕ},
        R ≤ 2 * k → k ≤ R →
        (T + 1 : ℕ) * depolTerm R k p / (2 * (1 + (T + 1 : ℕ) * depolTerm R k p)) ≤
          memErr (rectSched R C) T (fun _ : Unit => zrow R C 0) dec d₀ (zeroIn (rectSched R C) T)
            (depolWeight (rectSched R C) T p)) ∧
      memErr (rectSched R C) T (fun _ : Unit => zrow R C 0) (DistProblem.minWeightDecoder _) d₀
          (zeroIn (rectSched R C) T) (depolWeight (rectSched R C) T p) ≤
        clusterBound
          (Fintype.card (Mech (RQ R C) (rectSched R C).nX (rectSched R C).nZ
            (rectSched R C).W T)) (memDelta 4 4 4) R p :=
  ofSched_theta_logical (rectSched R C) T (zrow R C 0) horth (fun a => hX_dotProduct_zrow a 0)
    card_sX_le card_sZ_le hR (rotated_good_distance R C T hR hC).1 (xcol R C 0)
    (fun b => hZ_dotProduct_xcol b 0) (by rw [zrow_dotProduct_xcol hR hC]; exact one_ne_zero)
    (hammingNorm_xcol hC) hp0 hp

/-- **The decoded error of the rotated surface-code `X`-memory is `Θ((T + 1) p^⌈C/2⌉)`.** Under
depolarizing noise of strength `p` below the threshold `(2 e Δ)^-2` with `Δ = memDelta 4 4 4`, there
is one reference syndrome `d₀` for which, on the logical `|+⟩` input, no decoder is closer to the
Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with `a = C(C, k) (p/16)^k (1 - p)^k` and
`C ≤ 2k ≤ 2C`, while minimum-weight decoding is within
`|faults| / (e Δ) · (2 e Δ)^C p^⌈C/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. -/
theorem rotated_good_thetaX (R C T : ℕ) (hR : 1 ≤ R) (hC : 1 ≤ C) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched R C).swap.nZ → F2,
      (∀ (dec : Decoder (dem (circHT (TSched.ofSched (rectSched R C).swap T))
          (detectorsHTM (TSched.ofSched (rectSched R C).swap T) ∅
            fun _ : Unit => obsRow (xcol R C 0))
          (faultModelHT (TSched.ofSched (rectSched R C).swap T)))) {k : ℕ},
        C ≤ 2 * k → k ≤ C →
        (T + 1 : ℕ) * depolTerm C k p / (2 * (1 + (T + 1 : ℕ) * depolTerm C k p)) ≤
          memErrX (rectSched R C).swap T (fun _ : Unit => xcol R C 0) dec d₀
            (plusInput (rectSched R C).swap T) (depolWeight (rectSched R C).swap T p)) ∧
      memErrX (rectSched R C).swap T (fun _ : Unit => xcol R C 0) (DistProblem.minWeightDecoder _)
          d₀ (plusInput (rectSched R C).swap T) (depolWeight (rectSched R C).swap T p) ≤
        clusterBound
          (Fintype.card (Mech (RQ R C) (rectSched R C).swap.nX (rectSched R C).swap.nZ
            (rectSched R C).swap.W T)) (memDelta 4 4 4) C p :=
  ofSchedX_theta_logical (rectSched R C).swap T (xcol R C 0) (Sched.swap_orth horth)
    (fun b => hZ_dotProduct_xcol b 0) card_sZ_le card_sX_le hC
    (rotated_good_distanceX R C T hR hC).1 (zrow R C 0) (fun a => hX_dotProduct_zrow a 0)
    (by rw [dotProduct_comm, zrow_dotProduct_xcol hR hC]; exact one_ne_zero)
    (hammingNorm_zrow hR) hp0 hp

/-- **The `CNOT` order decides the circuit distance of the rotated surface code.** With the
`X`-checks measured row by row the circuit distance is exactly `d`; with the same checks measured
column by column it is exactly `⌈d/2⌉`. -/
theorem rotated_order_distance (d T : ℕ) (hd : 2 ≤ d) :
    ((memDemTM (TSched.ofSched (rectSched d d) T) ∅
        fun _ : Unit => obsRow (zrow d d 0)).DistGE d ∧
      ¬ (memDemTM (TSched.ofSched (rectSched d d) T) ∅
        fun _ : Unit => obsRow (zrow d d 0)).DistGE (d + 1)) ∧
    ((memDemTM (TSched.ofSched (badSched d) T) ∅ fun _ : Unit => obsRow (zrow d d 0)).DistGE
        ((d + 1) / 2) ∧
      ¬ (memDemTM (TSched.ofSched (badSched d) T) ∅ fun _ : Unit => obsRow (zrow d d 0)).DistGE
        ((d + 1) / 2 + 1)) :=
  ⟨rotated_good_distance d d T (by omega) (by omega), rotated_bad_distance d T hd⟩

end TVRotatedGood
