/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCSkel.FT.Universal.Program

/-!
# Noise confined to a set of locations, and the ideal tail of a realization

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.3 (eq. (14.59):
two circuits differ only when a location is faulty) and Section 13.5 (the faults that matter at
the logical level are those of the injections).

Adversarial noise is replaced, at the cost of the rates of the locations outside a set `S`, by
noise whose fault paths lie in `S`. A realization whose faults all occur before the time `t₀`
runs ideally from `t₀` on: its outcome distribution is the ideal run of the remaining locations
on its reduced state at `t₀`.

## Main statements

* `AdvNoise.exists_confined`: confinement of the fault paths to `S`.
* `HilbertStrip.CMCircuit.Realization.sum_ptr_state_tail`: the ideal tail of a realization.
* `HilbertMB.MemTower.QSpec.out_ofList_of_tail`: the same for the circuit of a list.
-/

open Finset Matrix
open scoped Kronecker

namespace AdvNoise

universe u v w

variable {Loc : Type u} [Fintype Loc] [DecidableEq Loc] {Out : Type v} [Fintype Out]
  {N : NoisyCircuit.{u, v, w} Loc Out} {I : Type*} [Fintype I]

-- SKEL unit=g10.cp_ideal_tail size=S route=path' i = path i if path i ⊆ S else ∅ (r₀ there)
/-- **Confinement of the noise to a set of locations** (Gottesman, eq. (14.59)): given a
fault-free realization, adversarial noise `ν` is within `∑_{L ∉ S} rate L` in statistical distance
of noise with the same rates whose fault paths lie in `S`. -/
theorem exists_confined (ν : AdvNoise N I) (S : Finset Loc) (r₀ : N.Real ∅) :
    ∃ ν' : AdvNoise N I, (∀ i, ν'.path i ⊆ S) ∧ ν'.rate = ν.rate ∧
      statDist ν.out ν'.out ≤ ∑ L ∈ Sᶜ, ν.rate L := by
  sorry

end AdvNoise

namespace HilbertStrip

namespace CMCircuit

namespace Realization

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
  {C : CMCircuit n L M Out} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

-- SKEL unit=g10.cp_ideal_tail size=S route=induction on s as in ptr_state_of_empty, sum_ptr_step
/-- **The ideal tail of a realization**: if every fault occurs before the time `t₀`, the reduced
states on the register evolve from `t₀` on by the ideal locations. -/
theorem sum_ptr_state_tail (r : C.Realization R F) (t₀ : ℕ) (hF : ∀ j ∈ F, (j : ℕ) < t₀)
    (s : ℕ) (m : M) :
    ∑ mr with r.proj mr = m, partialTraceRight (r.state (t₀ + s) mr) =
      (CKFam.chain C.idealN t₀ s).step
        (fun m' => ∑ mr with r.proj mr = m', partialTraceRight (r.state t₀ mr)) m := by
  sorry

end Realization

end CMCircuit

end HilbertStrip

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type} [DecidableEq Out]

-- SKEL unit=g10.cp_ideal_tail size=M route=sum_ptr_state_tail; chain idealN t₀ = runK of drop
/-- **The outcome distribution of a realization of the circuit of a list whose faults all occur
before the time `t₀`**: the ideal run of the locations from `t₀` on, on the reduced
classical-quantum state at `t₀`. -/
theorem QSpec.out_ofList_of_tail (q₀ : Q) (ks : List (QK Q)) (hv : ∀ a ∈ ks, a.Valid)
    (read : (Q → F2) → (Q → F2) → Out) {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin (ks.length + 2))}
    (r : (QSpec.ofList q₀ ks hv read).circuit.ViewRealization R F) (t₀ : ℕ)
    (hF : ∀ j ∈ F, (j : ℕ) < t₀) :
    r.out = lawK read (runK (ks.drop t₀)
      fun m => partialTraceRight (r.toRealization.state t₀ m)) := by
  sorry

end MemTower

end HilbertMB
