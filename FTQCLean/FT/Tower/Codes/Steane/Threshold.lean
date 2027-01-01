/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Steane.WellFormed
import FTQCLean.FT.Tower.Codes.Steane.Cert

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
  (transversal gates and measurements, verified preparations of `|0̄⟩` and `|+̄⟩`) followed by
  the error correction `Steane.ecFrag` of every block it leaves; a classical decoder tracks a
  Pauli frame per block (`Steane.steane`, the gadgets `CSS.gadgets` of the
  code-specific data `Steane.steaneData`).

**Scope.** The largest extended rectangle has `607` locations (`Steane.steane_exRecBound`), so
the counting argument gives the threshold `1 / C(607, 2) = 1 / 183921`.

The gadgets carry a certificate (`Gadgets.Certificate`, `Steane.steaneCertificate`), the generic
certificate `CSS.certificate` of a self-dual CSS code built from the code-specific checks
`Steane.steaneChecks` (`CSS.Checks`): well-formedness of the preparations and of error
correction, the logical vector `1111111`, the Hamming decoder of the measurements, the syndrome
rules, the single faults of the preparations and of error correction, and the finite checks of the
fault-free fragments, whose certificate is the generic one with the CSS encoder. The threshold
theorem is then the generic `Gadgets.Certificate.toleratesRate`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its
proof in Section 14.3, Sections 12.3 and 13.1 (the Steane code); Aliferis–Gottesman–Preskill,
quant-ph/0504218, §3–§5.

## Main definitions

* `FTQCLean.Tower.Steane.steaneChecks`: the code-specific checks.
* `FTQCLean.Tower.Steane.steaneCertificate`: the certificate of the gadgets.

## Main statements

* `FTQCLean.Tower.Steane.steane_toleratesRate`: the threshold theorem for the Steane code.
* `FTQCLean.Tower.Steane.totalVariationDistance_out_ideal_le`: the accuracy at level `l`.
-/

open Finset

namespace FTQCLean.Tower.Steane

/-- **The code-specific checks of the gadgets of the Steane code** (`CSS.Checks`): the
well-formedness of the preparations and of error correction (`Steane.prepWF_prep0`,
`Steane.prepWF_prepPlus`, `Steane.ecWF`), the logical vector `1111111`, the distance of the
code, the Hamming decoder `Steane.logicalValue` of both measurements with its rule
`Steane.decRule`, the rules of the preparations and of error correction (`Steane.gateRule`,
`Steane.ecRule`), the error correction reduced to its syndrome representatives and single faults
(`Steane.ec_rp0`, `Steane.ec_rp1`, `Steane.ec_cp0`, `Steane.ec_cp1`), the single faults of the
preparations (`Steane.prepZero_single`, `Steane.prepPlus_single`), and the data and kernel checks
of the fault-free fragments (`Steane.steaneNum`, `Steane.kindOK_steane`,
`Steane.ecOK_steane`). -/
noncomputable def steaneChecks : CSS.Checks steaneData Steane713.css where
  prepZeroWF := prepWF_prep0
  prepPlusWF := prepWF_prepPlus
  ecWF := ecWF
  L := 1
  L_mem := Steane713.css_C_X ▸ ones_mem_dual
  dist := Steane713.distGE_code
  sPow_odd := rfl
  decZ_V c hc u := logicalValue_add_C3 c (Steane713.css_C_X ▸ hc) u
  decX_V c hc u := logicalValue_add_C3 c (Steane713.css_C_Z ▸ hc) u
  decZ_dual l hl d hd := logicalValue_add_small l (Steane713.css_C_Z ▸ hl) d hd
  decX_dual l hl d hd := logicalValue_add_small l (Steane713.css_C_X ▸ hl) d hd
  decZ_logical l hl := logicalValue_eq_dotL l (Steane713.css_C_Z ▸ hl)
  decX_logical l hl := logicalValue_eq_dotL l (Steane713.css_C_X ▸ hl)
  SZero := (Fin 4 → F2) × (Fin 4 → F2)
  SPlus := (Fin 4 → F2) × (Fin 4 → F2)
  SEC := (Fin 3 → F2) × (Fin 4 → F2) × (Fin 3 → F2) × (Fin 4 → F2) × (Fin 4 → F2)
  SDecZ := Fin 3 → F2
  SDecX := Fin 3 → F2
  ruleZero := gateRule .prep0
  rulePlus := gateRule .prepPlus
  ruleEC := ecRule
  ruleDecZ := decRule
  ruleDecX := decRule
  trackZero_eq := gateTrack_eq .prep0
  trackPlus_eq := gateTrack_eq .prepPlus
  ecTrack_eq := ecTrack_eq
  decZ_eq := logicalValue_eq_eval
  decX_eq := logicalValue_eq_eval
  ec_in e := (ec_input e).1
  ec_shift _ hn ρ := ecTrack_flip_dual hn ρ
  S := Fin 8 × Fin 8
  rep := rep
  rep_spec := exists_rep
  ec_rp0 := ec_rp0
  ec_rp1 s l p _ hs := ec_rp1 s l p hs
  ec_cp0 := ec_cp0
  ec_cp1 l p _ hs := ec_cp1 l p hs
  prepZero_single := prepZero_single
  prepPlus_single := prepPlus_single
  L_dot := by decide
  checks := stChecks
  lg := stLg
  enc_checks := enc_checks
  N := steaneNum
  dZero := dPrepS
  dPlus := dPrepS
  dEC := dECS
  zero_syn := gateRule_syn .prep0
  zero_lin _ _ := rfl
  plus_syn := gateRule_syn .prepPlus
  plus_lin _ _ := rfl
  ec_syn := ecRule_syn
  ec_lin _ _ := rfl
  decZ_syn := synVec_eq_zero
  decX_syn := synVec_eq_zero
  chk := kindOK_steane
  chk_ec := ecOK_steane

/-- **The certificate of the gadgets of the Steane code** (`Gadgets.Certificate`): the generic
certificate of the gadgets of a self-dual CSS code (`CSS.certificate`) from the checks
`Steane.steaneChecks`. -/
noncomputable def steaneCertificate : steane.Certificate :=
  CSS.certificate Steane713.isSelfDual steaneChecks

theorem cast_choose_exRecBound : (steane.exRecBound.choose 2 : ℝ) = 183921 := by
  rw [steane_exRecBound, Nat.choose_two_right]
  norm_num

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The threshold theorem for the Steane code** (Gottesman, Theorem 10.4, `t = 1`): for every
well-formed circuit `C₀`, the tower `k ↦ pauliModel (steane.compile^[k] C₀)` tolerates every
rate `0 ≤ p < 1 / 183921` of adversarial local stochastic Pauli noise. -/
theorem steane_toleratesRate (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed)
    {p : ℝ} (hp : 0 ≤ p) (hθ : (183921 : ℝ) * p < 1) :
    ToleratesRate I (fun k => pauliModel (steane.compile^[k] C₀)) p :=
  steaneCertificate.toleratesRate C₀ hC₀ hp (by rwa [cast_choose_exRecBound])

/-- **The accuracy of the level `l` of the Steane tower** (Gottesman, Theorem 10.4 and
eq. (14.57), `t = 1`): for `0 ≤ p` with `183921 p ≤ 1`, any adversarial local stochastic Pauli
noise of rates at most `p` on the level `l` circuit gives an output distribution within
`|C₀| p (183921 p) ^ (2 ^ l - 1)` of the ideal output distribution of `C₀`. -/
theorem totalVariationDistance_out_ideal_le (C₀ : Circ Out)
    (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p) (hθ : (183921 : ℝ) * p ≤ 1) (l : ℕ)
    (ν : AdvNoise (pauliModel (steane.compile^[l] C₀)) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.frag.Loc * (p * ((183921 : ℝ) * p) ^ (2 ^ l - 1)) := by
  have h := steaneCertificate.totalVariationDistance_out_ideal_le C₀ hC₀ hp
    (by rwa [cast_choose_exRecBound]) l ν hν
  rwa [cast_choose_exRecBound] at h

end FTQCLean.Tower.Steane
