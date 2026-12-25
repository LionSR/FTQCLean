/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ForcedAmplitudes
import FTQCLean.FT.PeriodHamiltonian

/-!
# Noise periods with large terms at a few locations

`PeriodHamiltonian.amplitudes_hamiltonian`: a noise period whose one-location terms have norm at
most `η` has locally bounded fault-path amplitudes with the rate `η`. Here the terms at a set `F`
of locations may be of any size. For noise that acts on single qubits without an environment, such
as the coherent kicks `exp(-i φ(l) Z_l)` of a classical field, the terms at different locations
commute, and the period is the product of a period on `F` and a period on the other locations.

## Main statements

* `forcedAmplitudes_of_periods`: **a period with terms of any size at the locations `F`, followed by
  a period with terms of norm at most `η` at the locations `A`, disjoint from `F`, has fault-path
  amplitudes with forced faults at `F` and the rate `η` on `A`.**
* `ForcedAmplitudes.nsq_le`: the bound in the form used by
  `BathAmplitudes.traceDistance_le_of_amplitudes_on`: for every input vector `x`, the outputs of the
  fault paths that contain a set `Q ⊆ A` have a squared norm at most `(η ^ #Q) ^ 2 ‖x‖²`.

The splitting of a period into the two products is a statement about the model: it holds exactly
when the terms at `F` commute with those at `A`, as for one-qubit kicks without an environment. It
is not proved here for a general Hamiltonian.
-/

open Finset Matrix LocalFamilies BathAmplitudes BathFamilies PeriodAmplitudes NonMarkovianModel
  PeriodHamiltonian
open scoped Kronecker Matrix.Norms.L2Operator

namespace PeriodAmplitudes

section Periods

variable {S X ι E : Type} [Finite S] [DecidableEq S] [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] [Nonempty S] [Nonempty E]
  {P : S → X → Pauli ι} {ls : List S}

/-- **A period with large terms at `F`, followed by a period with small terms at `A`.** The
locations `F` and `A` are given as the elements of the list `ls` with the properties `qF` and
`qA`, which exclude each other. -/
theorem forcedAmplitudes_of_periods (hP : IsLabelling P) (hl : ls.Nodup)
    {qF qA : S → Prop} [DecidablePred qF] [DecidablePred qA] (hq : ∀ s, qF s → ¬ qA s)
    {HF HA : ℝ → Matrix E E ℂ} {hF hA : S → ℝ → X → Matrix E E ℂ} {ηF η : ℝ}
    (hpF : IsPeriod P (ls.toFinset.filter qF) HF hF ηF)
    (hpA : IsPeriod P (ls.toFinset.filter qA) HA hA η) :
    ∃ K : Finset S → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ,
      ForcedAmplitudes (R := Unit × Unit) (ls.toFinset.filter qA) (ls.toFinset.filter qF) η
        (fun Φ _ => timeOrderedExp (hamiltonian P (ls.toFinset.filter qF) HF hF) 1 * K Φ)
        (fun _ => timeOrderedExp (hamiltonian P (ls.toFinset.filter qF) HF hF) 1 *
          timeOrderedExp (hamiltonian P (ls.toFinset.filter qA) HA hA) 1)
        fun _ v => listOp P qF ls v * listOp P qA ls v := by
  obtain ⟨KF, hKF⟩ := amplitudes_hamiltonian hP hl hpF
  obtain ⟨KA, hKA⟩ := amplitudes_hamiltonian hP hl hpA
  have hd : Disjoint (ls.toFinset.filter qF) (ls.toFinset.filter qA) :=
    disjoint_filter.2 fun s _ h => hq s h
  -- the instances of the two statements agree only up to unfolding, which `convert` handles
  exact ⟨KA, by convert ForcedAmplitudes.sumOut hd hKF hKA⟩

end Periods

section Norms

variable {S X E : Type} [Fintype S] [DecidableEq S] [Zero X] [DecidableEq X] [Fintype E]
  [DecidableEq E] {n m : Type} [Fintype n] [Fintype m] {R : Type} [Fintype R]

omit [Fintype S] [DecidableEq E] in
/-- **The bound on the vectors.** For an input `x`, the outputs of the fault paths that contain a
set `Q ⊆ A`, for all outcomes `r`, have a squared norm at most `(p ^ #Q) ^ 2` times that of `x`. -/
theorem ForcedAmplitudes.nsq_le {A F : Finset S} {p : ℝ}
    {K : Finset S → R → Matrix (n × E) (m × E) ℂ} {W : R → Matrix (n × E) (m × E) ℂ}
    {f : R → (S → X → ℂ) → Matrix n m ℂ} (h : ForcedAmplitudes A F p K W f)
    {Q : Finset S} (hQ : Q ⊆ A) (x : m × E → ℂ) :
    nsq (fun r => (∑ Φ ∈ A.powerset with Q ⊆ Φ, K Φ r) *ᵥ x) ≤
      (p ^ #Q) ^ 2 * (star x ⬝ᵥ x).re :=
  (h.bounded Q hQ).2 x

end Norms

end PeriodAmplitudes
