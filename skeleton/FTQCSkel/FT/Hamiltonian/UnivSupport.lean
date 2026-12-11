/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicThreshold
import FTQCSkel.FT.Hamiltonian.UnivTower

/-!
# Level reduction of one logical record of the scheduled tower with injected magic states

The support side of Lemma 15.7 for the tower `QHam.jlevelW`. For one logical record, the
circuit of the record at a level with its waits, with Pauli faults, has the outcome distribution
of the circuit without the waits with the faults attributed to the locations
(`QHam.exists_bornLawI_fillW`); with `QHam.exists_bornLawI_jbad` this gives the reduction of
every level, down to the circuit. A Hamiltonian model on a level then gives an outcome of
ideal-probability zero only through fault paths whose bad set in the circuit is not good.

## Main statements

* `QHam.exists_bornLawI_fillW`: the waits of a level, removed.
* `QHam.exists_bornLawI_jbadToW`, `QHam.exists_level0_of_recDistI_posW`: level reduction of one
  record, down the tower.
* `QHam.wrongProbFF_le_of_badW`: the probability of an impossible outcome is at most the squared
  norm of the fault paths with a bad set in the circuit that is not good.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5, Theorem 14.6, and the proof of Theorem 15.5 (p. 309).
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

-- SKEL unit=g15.univ_support size=M route=as recDist_wfill, on the input embed ι σ, then readout
/-- **The waits of a level, removed.** The circuit of the record `κ` at a scheduled level filled
with waits, with Pauli faults `G`, has the outcome distribution of the circuit of `κ` at the
level with Pauli faults that vanish at the locations to which no fault of `G` is attributed. -/
theorem exists_bornLawI_fillW (lv : JLevel A R) {τ : lv.B.L → ℕ} (hτ : IsSched lv.B.prog τ)
    {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ) (κ : A.C.L → Bool)
    (G : (lv.fillW τ).B.L → Fault) :
    ∃ G₀ : lv.B.L → Fault, (∀ l, (∀ x, wattr lv.B.prog τ x = l → G x = 0) → G₀ l = 0) ∧
      bornLawI ((lv.toI σ).slice κ) (lv.toI σ).inp G₀ =
        bornLawI (((lv.fillW τ).toI σ).slice κ) ((lv.fillW τ).toI σ).inp G := by
  sorry

-- SKEL unit=g15.univ_support size=M route=induction; exists_bornLawI_fillW, exists_bornLawI_jbad
/-- **Level reduction of one logical record, down the scheduled tower**: the circuit of the
record `κ` at the level `n` with Pauli faults confined to `Φ` has the outcome distribution of
the circuit of `κ` with Pauli faults confined to `jbadToW M n Φ`. -/
theorem exists_bornLawI_jbadToW (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (κ : A.C.L → Bool) (n : ℕ) {Φ : Finset (jlevelW M n).B.L}
    {F : (jlevelW M n).B.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : (jlevel M 0).B.L → Fault, (∀ l, l ∉ jbadToW M n Φ → G l = 0) ∧
      bornLawI (((jlevel M 0).toI σ).slice κ) ((jlevel M 0).toI σ).inp G =
        bornLawI (((jlevelW M n).toI σ).slice κ) ((jlevelW M n).toI σ).inp F := by
  sorry

-- SKEL unit=g15.univ_support size=M route=as exists_level0_of_recDistI_pos, with jgood_levelW
/-- **From a record of the level `n` to the circuit.** If the circuit of the logical record
decoded from a physical record `ρ` gives `ρ` positive probability with Pauli faults confined to
`Φ`, then the circuit of this logical record, with Pauli faults confined to `jbadToW M n Φ`,
gives the logical record positive probability. -/
theorem exists_level0_of_recDistI_posW (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (n : ℕ) {Φ : Finset (jlevelW M n).B.L} {F : (jlevelW M n).B.L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) (ρ : (jlevelW M n).B.L → Bool)
    (h : 0 < recDistI (((jlevelW M n).toI σ).slice (((jlevelW M n).toI σ).dec ρ))
      ((jlevelW M n).toI σ).inp F ρ) :
    ∃ G : (jlevel M 0).B.L → Fault, (∀ l, l ∉ jbadToW M n Φ → G l = 0) ∧
      0 < bornLawI (((jlevel M 0).toI σ).slice (((jlevelW M n).toI σ).dec ρ))
        ((jlevel M 0).toI σ).inp G (((jlevelW M n).toI σ).dec ρ) := by
  sorry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- SKEL unit=g15.univ_support size=M route=as wrongProbFF_le_of_good and wrongProbFF_le_of_bad
/-- **The impossible outcomes come from the fault paths with a bad set that is not good.** Let
the register of magic states be in a unit vector `ψ`, and let `q` be a property of the sets of
locations of the circuit such that Pauli faults confined to a set without `q` give a logical
record positive probability in its own circuit only when its outcome has nonzero probability in
`ideal`. If the grouped fault-path operators with a bad set in `q` sum to an operator of norm at
most `b`, the probability of an outcome of `ideal`-probability zero is at most `(b ‖h₀‖) ^ 2`. -/
theorem wrongProbFF_le_of_badW (M : MagicIn A R) (n : ℕ) {ψ : (R → F2) → ℂ}
    (hψ : ∑ τ, ‖ψ τ‖ ^ 2 = 1) {r : ℕ}
    (Mh : FFHamModel ((jlevelW M n).toI (vecMulVec ψ (star ψ))) H r) (ideal : Out → ℝ)
    (q : Finset (jlevel M 0).B.L → Prop) [DecidablePred q]
    (hgood : ∀ (κ : A.C.L → Bool) (Ω₀ : Finset (jlevel M 0).B.L)
      (G : (jlevel M 0).B.L → Fault), ¬ q Ω₀ → (∀ l, l ∉ Ω₀ → G l = 0) →
      0 < bornLawI (((jlevel M 0).toI (vecMulVec ψ (star ψ))).slice κ)
        ((jlevel M 0).toI (vecMulVec ψ (star ψ))).inp G κ → ideal (A.C.readout κ) ≠ 0)
    (h₀ : H) {b : ℝ} (hb : ‖∑ Ω₀ with q Ω₀, jpushW M n Mh.W Ω₀‖ ≤ b) :
    wrongProbFF ideal ((jlevelW M n).toI (vecMulVec ψ (star ψ)))
        (Mh.evolution (vec 0 (isoM (jlevelW M n).ι *ᵥ ψ) h₀)) ≤ (b * ‖h₀‖) ^ 2 := by
  sorry

end QHam
