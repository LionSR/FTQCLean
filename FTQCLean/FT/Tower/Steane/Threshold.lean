/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Certificate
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

The gadgets carry a certificate (`Gadgets.Certificate`, `Steane.steaneCertificate`): the data
of the code and its gadgets, and the checks to which the generic layer reduces fault tolerance,
frame logic, tracking, well-formedness and the fault-free action of the fragments on encoded
blocks. The threshold theorem is then the generic `Gadgets.Certificate.toleratesRate`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its
proof in Section 14.3, Sections 12.3 and 13.1 (the Steane code); Aliferis–Gottesman–Preskill,
quant-ph/0504218, §3–§5.

## Main definitions

* `FTQCLean.Tower.Steane.steaneCertificate`: the certificate of the gadgets.

## Main statements

* `FTQCLean.Tower.Steane.steane_toleratesRate`: the threshold theorem for the Steane code.
* `FTQCLean.Tower.Steane.totalVariationDistance_out_ideal_le`: the accuracy at level `l`.
-/

open Finset

namespace FTQCLean.Tower.Steane

/-- **The certificate of the gadgets of the Steane code** (`Gadgets.Certificate`): the
stabilizer space `Steane.V`, the logical action `Steane.wAct` of the gates, the targets
`Steane.prepT` of the preparations, the logical operators `Steane.lx`, `Steane.lz`, and the
records `Steane.recR`, `Steane.recEC` with trivial syndromes. The checks are the finite checks of
the Steane fragments: the error correction reduced to its syndrome representatives and single
faults (`Steane.ec_rp0`, `Steane.ec_rp1`, `Steane.ec_cp0`, `Steane.ec_cp1`), the transversal
gates (`Steane.isTransversal_gate`, `Steane.gate_action`), the Hamming decoder of the
measurements (`Steane.logicalValue`, `Steane.meas_single`), and the certificates of the
fault-free fragments (`Steane.steaneCert`). -/
noncomputable def steaneCertificate : steane.Certificate where
  V := V
  w := wActHom
  T := prepT
  lx := lx
  lz := lz
  R := recR
  Rec := recEC
  wellFormed := steane_isWellFormed
  iso := Steane713.code.hat_le_dual
  ec_in e := (ec_input e).1
  ec_shift _ hn ρ := ecTrack_flip_dual hn ρ
  S := Fin 8 × Fin 8
  rep := rep
  rep_spec := exists_rep
  ec_rp0 := ec_rp0
  ec_rp1 s l p _ hs := ec_rp1 s l p hs
  ec_cp0 := ec_cp0
  ec_cp1 l p _ hs := ec_cp1 l p hs
  gate_transversal := isTransversal_gate
  gate_track := gateTrack_zero_of_gate
  gate_action k hk hk' e := by
    change restrictInl ((gateFrag k).outFrame (extendInl e) 0) = wAct k e
    rw [(gate_action k hk hk' e).1, restrictInl_extendInl]
  w_V k _ _ _ he j := blockFrame_wAct_mem_V k he j
  w_dual k _ _ _ he j := blockFrame_wAct_mem_dual k he j
  prep := steane_prep
  str k := strGHom k 0
  part k := (part k).toAddMonoidHom
  dec _ := logicalValue
  meas_read := readout_eq
  meas_flip k hk e := (congrArg (strG k · 0) (meas_flip k hk e)).trans (strG_measFlip k hk e)
  part_le k _ := hammingNorm_part_le k
  dec_V k _ _ hn := logicalValue_part_add k hn
  dec_dual k _ _ hl := logicalValue_part_add_small k hl
  meas_single := meas_single
  frameLogical := steane_isFrameLogical
  tracked := steane_isTracked
  cert := steaneCert
  cert_R := steaneCert_R
  cert_Rec := steaneCert_Rec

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
    totalVariationDistance ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.frag.Loc * (p * ((183921 : ℝ) * p) ^ (2 ^ l - 1)) := by
  have h := steaneCertificate.totalVariationDistance_out_ideal_le C₀ hC₀ hp
    (by rwa [cast_choose_exRecBound]) l ν hν
  rwa [cast_choose_exRecBound] at h

end FTQCLean.Tower.Steane
