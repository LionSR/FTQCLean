import FTQCLean.FT.Counting.Toric.PauliFailure
import Mathlib.Analysis.Complex.ExponentialBounds

open Toric Toric.Spacetime Toric.Spacetime.PauliRun

/- Every labelled spatial fault is retained even when two edges have the same endpoints.
In the one-round size-two torus each initial detector has four data edges and one readout
edge. Its closing detector only sees that readout edge. -/
#guard
  let degree (t : Fin 2) (u : Site 2) :=
    ((Finset.univ : Finset (Location 2 1)).filter fun i =>
      chainBoundary (ofSet {i}) t u ≠ 0).card
  decide (∀ u, degree 0 u = 5 ∧ degree 1 u = 1)

/- Sample all eight one-qubit Y faults on the size-two torus. The same physical fault
feeds both decoders. Four samples fail each marginal, two fail both, and six fail jointly. -/
#guard
  let samples := (List.finRange 8).map fun i =>
    let q : Edge 2 := (if i.val < 4 then Sum.inl else Sum.inr)
      (Fin.ofNat 2 (i.val / 2), Fin.ofNat 2 i.val)
    let f : PauliRun 2 1 := ⟨![Pauli.Y q], 0⟩
    let S := f.sectorSupports
    (logicalFailure (0, 0) 1 2 S.1, logicalFailure (0, 0) 1 2 S.2,
      jointFailure (0, 0) (0, 0) ⟨1, 2⟩ ⟨1, 2⟩ f)
  samples.countP (fun s => s.1) == 4 && samples.countP (fun s => s.2.1) == 4 &&
    samples.countP (fun s => s.1 && s.2.1) == 2 && samples.countP (fun s => s.2.2) == 6

/- No mechanism is present when the reference is followed by the perfect terminal readout. -/
example (L : ℕ) (u : ℝ) : clusterTail L 0 u = 0 := by simp [clusterTail]

/- Unequal positive data and readout rates satisfying the actual two-sector theorem's
moment and convergence hypotheses, uniformly in side length and duration. -/
example (L T : ℕ) :
    (Weights.mk 1 2).BoundsRate (L := L) (T := T)
      (Sum.elim (fun _ => 1 / 16385) (fun _ => 1 / 268435457)) (1 / 32) ∧
    Real.exp 1 * 10 * (1 / 32) < 1 := by
  constructor
  · refine ⟨128, by norm_num, ?_⟩
    rintro (i | i) <;> norm_num [momentFactor, edgeCost]
  · linarith [Real.exp_one_lt_three]
