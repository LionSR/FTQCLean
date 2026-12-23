import FTQCLean.FT.AharonovBenOr.Gadget.Native.ObservationCut

/-! Regression checks for Fourier weights and two-word physical Pauli support. -/
open Matrix
open scoped Matrix BigOperators
open FTQCLean.AharonovBenOr
open NativeCutPauli TwoBlockSumBoundary RepeatedExtraction CleanPhaseRange

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private def weights : Fin 2 → (ZMod 5)ˣ := fun i =>
  if i = 0 then ⟨2, 3, by decide, by decide⟩ else ⟨3, 2, by decide, by decide⟩

-- The Fourier-frame entries change, but the physical exponents do not.
example : rotated weights (fun _ => 1) 0 = 3 := by decide
example : rotated weights (fun _ => 1) 1 = 2 := by decide

private def mixed : QuditPauli 5 (Wire (Fin 2)) where
  x t := if t = (none, 0) then 1 else 0
  z t := if t = (some (), 0) then 2 else 0
  phase := 0

example : mixed.support ⊆ region ({0} : Finset (Fin 2)) := by decide

example : hammingNorm (fun i => mixed.x (none, i)) ≤ 1 ∧
    hammingNorm (-rotated weights (fun i => mixed.z (none, i))) ≤ 1 := by
  exact restricted_radii {0} mixed (by decide) weights none

example (ψ : Bool × WordPair (Fin 2) 5 → ℂ) :
    onPair (QuditPauli.toMatrix mixed) ψ
      (true, wordBasis.symm ((fun _ => 1), fun _ _ => 2)) =
    (QuditPauli.phaseChar 5 mixed.phase *
      (QuditPauli.phaseChar 5 (weightedPair weights
        (rotated weights (fun i => mixed.z (none, i))) ((fun _ => 1) -
          (fun i => mixed.x (none, i)))) *
      QuditPauli.phaseChar 5 (weightedPair weights
        (rotated weights (fun i => mixed.z (some (), i))) ((fun _ => 2) -
          (fun i => mixed.x (some (), i)))))) *
      ψ (true, wordBasis.symm (((fun _ => 1) - (fun i => mixed.x (none, i))),
        fun _ => (fun _ => 2) - (fun i => mixed.x (some (), i)))) :=
  onPair_pauli_word weights mixed ψ true (fun _ => 1) (fun _ => 2)

