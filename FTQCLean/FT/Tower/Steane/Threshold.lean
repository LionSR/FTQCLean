/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Tableau.Threshold
import FTQCLean.FT.Tower.Steane.FrameLogical
import FTQCLean.FT.Tower.Steane.WellFormed
import FTQCLean.FT.Tower.Steane.CertFactor

/-!
# The threshold theorem for the Steane code

**Model.**
* Circuits are non-adaptive stabilizer circuits (`Circ`): preparations of `|0⟩` and `|+⟩`, the
  gates `H`, `S`, `CNOT` and the identity (wait), and measurements of `Z` and `X`; the classical
  output is any function of the whole measurement record, computed after the circuit. A circuit
  is well formed (`Frag.WellFormed`): every qubit is prepared before it is used, never prepared
  twice, and not used after it is measured.
* Noise is adversarial local stochastic Pauli noise with classical correlations (`pauliModel`,
  `AdvNoise`): every location fails with an arbitrary Pauli fault on its qubits (a flipped
  outcome for a measurement), the faults may be correlated through a classical hidden variable,
  and for every set of locations the probability that all of them fail is at most the product of
  their rates.
* One level of encoding (`Gadgets.compile`) replaces every location by its rectangle in the
  Steane `[[7, 1, 3]]` code, which corrects `t = 1` error: the gate fragment of its kind
  (`Steane.gateFrag`: transversal gates and measurements, verified preparations of `|0̄⟩` and
  `|+̄⟩`) followed by the error correction `Steane.ecFrag` of every block it leaves; a classical
  decoder tracks a Pauli frame per block (`Steane.steane`).

**Scope.** The largest extended rectangle has `607` locations (`Steane.steane_exRecBound`), so
the counting argument gives the threshold `1 / C(607, 2) = 1 / 183921`.

The fault tolerance, frame logic, tracking and well-formedness of the gadgets are proved
(`Steane.steane_isFT`, `Steane.steane_isFrameLogical`, `Steane.steane_isTracked`,
`Steane.steane_isWellFormed`). The fault-free action of the fragments on encoded blocks enters
through certificates per fragment at frame `0` (`Gadgets.TableauCert0`) whose
detector-consistent records have trivial syndromes (`Steane.Certified`), proved by finite checks
(`Steane.steane_certified`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its
proof in Section 14.3, Sections 12.3 and 13.1 (the Steane code); Aliferis–Gottesman–Preskill,
quant-ph/0504218, §3–§5.

## Main definitions

* `FTQCLean.Tower.Steane.Certified`: certificates of the fault-free fragments of the Steane
  gadgets.

## Main statements

* `FTQCLean.Tower.Steane.steane_certified`: the certificates exist.
* `FTQCLean.Tower.Steane.steane_toleratesRate`: the threshold theorem for the Steane code.
* `FTQCLean.Tower.Steane.totalVariationDistance_out_ideal_le`: the accuracy at level `l`.
-/

open Finset

namespace FTQCLean.Tower.Steane

/-- **Certificates of the fault-free fragments of the Steane gadgets**: certificates per fragment
at frame `0` (`Gadgets.TableauCert0`) whose detector-consistent records have trivial syndromes
(`Steane.recR`, `Steane.recEC`). -/
def Certified : Prop :=
  ∃ Θ : steane.TableauCert0, (∀ k, Θ.R k ⊆ recR k) ∧ Θ.Rec ⊆ recEC

/-- **The fault-free fragments of the Steane gadgets are certified** (`Steane.steaneCert`). -/
theorem steane_certified : Certified := ⟨steaneCert, steaneCert_R, steaneCert_Rec⟩

theorem cast_choose_exRecBound : (steane.exRecBound.choose 2 : ℝ) = 183921 := by
  rw [steane_exRecBound, Nat.choose_two_right]
  norm_num

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The threshold theorem for the Steane code** (Gottesman, Theorem 10.4, `t = 1`): for every
well-formed circuit `C₀`, the tower `k ↦ pauliModel (steane.compile^[k] C₀)` tolerates every
rate `0 ≤ p < 1 / 183921` of adversarial local stochastic Pauli noise. -/
theorem steane_toleratesRate (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed)
    {p : ℝ} (hp : 0 ≤ p) (hθ : (183921 : ℝ) * p < 1) :
    ToleratesRate I (fun k => pauliModel (steane.compile^[k] C₀)) p := by
  obtain ⟨Θ, hR, hRec⟩ := steane_certified
  exact Gadgets.toleratesRate_iterate_of_tableauCert0 steane_isWellFormed steane_isFT
    steane_isFrameLogical steane_isTracked Θ hR hRec C₀ hC₀ hp
    (by rwa [cast_choose_exRecBound])

/-- **The accuracy of the level `l` of the Steane tower** (Gottesman, Theorem 10.4 and
eq. (14.57), `t = 1`): for `0 ≤ p` with `183921 p ≤ 1`, any adversarial local stochastic Pauli
noise of rates at most `p` on the level `l` circuit gives an output distribution within
`|C₀| p (183921 p) ^ (2 ^ l - 1)` of the ideal output distribution of `C₀`. -/
theorem totalVariationDistance_out_ideal_le (C₀ : Circ Out)
    (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p) (hθ : (183921 : ℝ) * p ≤ 1) (l : ℕ)
    (ν : AdvNoise (pauliModel (steane.compile^[l] C₀)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.frag.Loc * (p * ((183921 : ℝ) * p) ^ (2 ^ l - 1)) := by
  obtain ⟨Θ, hR, hRec⟩ := steane_certified
  have h := Gadgets.totalVariationDistance_out_ideal_le_iterate_of_tableauCert0
    steane_isWellFormed steane_isFT steane_isFrameLogical steane_isTracked Θ hR hRec C₀ hC₀ hp
    (by rwa [cast_choose_exRecBound]) l ν hν
  rwa [cast_choose_exRecBound] at h

end FTQCLean.Tower.Steane
