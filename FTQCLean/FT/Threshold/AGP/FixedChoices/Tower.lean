/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.Level
import FTQCLean.FT.Threshold.AGP.FixedChoices.Tape
import FTQCLean.FT.Threshold.AGP.Attempts.Count
import FTQCLean.FT.Threshold.CSSCircuit.FreshMeas
import FTQCLean.FT.Threshold.ThresholdValue

/-!
# The threshold of the concatenated `[[7, 1, 3]]` simulation with verified ancillas

The tower of a CSS circuit `C` whose qubits begin with a preparation and end with a destructive
measurement (the circuits of P. Aliferis, D. Gottesman and J. Preskill, §2) is built as follows
(`AGP.Compile.towerSel`): level `0` is `C` with a fresh qubit after every measurement
(`CSSTower.Circuit.freshMeas`), which has the noisy circuit of `C` (`AGP.Compile.tower_zero`),
and level `k + 1` is the simulation `FT(D_k)` of level `k` with three attempts per verified
ancilla. Every level has the shape of the tower and choices that do not depend on the tape
(`AGP.Compile.isShaped_towerSel`, `AGP.Compile.tapeFree_towerSel`), so that it reduces adversarial
local stochastic noise of rate `q ≤ 1 / 38925` to such noise of rate `38 925 q²` on the level
below (`AGP.Compile.levelReduces_towerSel`), with at most `1128` locations per location of the
level below (`AGP.Compile.card_ftN_L_le`). The family of these towers therefore has threshold at
least `1 / 38925` (`AGP.Compile.threshold_ge`), with no hypothesis on the levels. The noise is
adversarial local stochastic Pauli noise (`CSSTower.SelectCircuit.noisy`: a faulty location
applies a Pauli operator and may flip its record), not yet the noise of Definition 14.1, where a
faulty location may apply any operation together with a persistent environment.

## Main definitions

* `AGP.Compile.towerSel`: the tower of simulations of a CSS circuit.
* `AGP.Compile.cssFamily`: the family of these towers, in the sense of Definition 14.10.

## Main statements

* `CSSTower.Circuit.noisy_toSelect`: a circuit without choices has the noisy circuit of the plain
  circuit.
* `AGP.Compile.tower_zero`: level `0` of the tower of `C` is the noisy circuit of `C`.
* `AGP.Compile.levelReduces_towerSel`: one level of the tower.
* `AGP.Compile.threshold_ge`: **the threshold is at least `1 / 38925`**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§2, 5, 8.3 and
Theorem 3; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.10, Theorem 14.6 and eq. (14.33).
-/

namespace CSSTower

namespace Circuit

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **A circuit without choices has the noisy circuit of the plain circuit.** -/
theorem noisy_toSelect (C : Circuit Out) : C.toSelect.noisy = CSSTower.noisy C := by
  have h : C.toSelect.outcome = C.outcome :=
    funext fun F => funext fun ω => C.outcome_toSelect F ω
  unfold SelectCircuit.noisy CSSTower.noisy
  simp only [h]
  rfl

end Circuit

end CSSTower

namespace AGP

namespace Compile

open CSSTower (SelectCircuit)

variable {Out : Type}

/-- **The tower of simulations of a CSS circuit** (P. Aliferis, D. Gottesman and J. Preskill,
§§5, 8.3): level `0` is `C` with a fresh qubit after every measurement, level `k + 1` the
simulation `FT(D_k)` of level `k` with three attempts per verified ancilla. -/
noncomputable def towerSel (C : CSSTower.Circuit Out) : ℕ → SelectCircuit Out
  | 0 => C.freshMeas.toSelect
  | k + 1 => ftN (towerSel C k) (fun _ => true) 2

variable (C : CSSTower.Circuit Out) (hPI : C.IsPrepInit) (hMF : C.IsMeasFinal)
  (hMD : C.IsMeasDestructive)

/-- Level `k + 1` of the tower is the simulation of level `k`. -/
theorem towerSel_succ (k : ℕ) : towerSel C (k + 1) = ftN (towerSel C k) (fun _ => true) 2 :=
  rfl

include hPI hMF hMD in
/-- **Every level of the tower has the shape of the tower**, with three attempts per choice. -/
theorem isShaped_towerSel : ∀ k, (towerSel C k).IsShaped 2
  | 0 => isShaped_toSelect 2 C.freshMeas
      (CSSTower.Circuit.isPrepInit_freshMeas (C := C) hPI hMD)
      (CSSTower.Circuit.isMeasFinal_freshMeas (C := C) hMF)
      fun _ _ hj hq => CSSTower.Circuit.nextUse_freshMeas_of_isMeasAt (C := C) hj hq
  | k + 1 => isShaped_ftN _ _ 2 (isShaped_towerSel k)

include hPI hMF hMD in
/-- **The choices of every level of the tower do not depend on the tape.** -/
theorem tapeFree_towerSel : ∀ k, (towerSel C k).TapeFree
  | 0 => SelectCircuit.tapeFree_toSelect C.freshMeas
  | k + 1 => by
    obtain ⟨hS, hCB, hG, -, -, -, hML, -⟩ := isShaped_towerSel C hPI hMF hMD k
    rw [towerSel_succ]
    exact tapeFree_ftN (tapeFree_ftS hS hG hML hCB (tapeFree_towerSel k))

variable [Fintype Out] [DecidableEq Out]

include hMD in
/-- **Level `0` of the tower of `C` is the noisy circuit of `C`.** -/
theorem noisy_towerSel_zero :
    (towerSel C 0).noisy = CSSTower.noisy C :=
  (CSSTower.Circuit.noisy_toSelect C.freshMeas).trans (C.noisy_freshMeas hMD)

include hPI hMF hMD in
/-- **One level of the tower** (Gottesman, Theorem 14.6 with eq. (14.33); P. Aliferis,
D. Gottesman and J. Preskill, §8.3): adversarial local stochastic noise of rate `q ≤ 1 / 38925`
on level `k + 1` has the outcome distribution of adversarial local stochastic noise of rate
`38 925 q²` on level `k`, with the same hidden variable. -/
theorem levelReduces_towerSel (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 38925) (I : Type*)
    [Fintype I] :
    LevelReduces I (towerSel C (k + 1)).noisy (towerSel C k).noisy q (38925 * q ^ 2) :=
  levelReduces_ftN_sel (isShaped_towerSel C hPI hMF hMD k) (tapeFree_towerSel C hPI hMF hMD k)
    le_rfl hq0 hq I

variable (Out) in
/-- **The family of towers of CSS circuits** (Gottesman, Definition 14.10): the circuits are the
CSS circuits whose qubits begin with a preparation and end with a destructive measurement
(P. Aliferis, D. Gottesman and J. Preskill, §2), and the tower of such a circuit is
`AGP.Compile.towerSel`. -/
noncomputable def cssFamily : ProtocolFamily.{0, 0, 0, 1} where
  Circ := {C : CSSTower.Circuit Out // C.IsPrepInit ∧ C.IsMeasFinal ∧ C.IsMeasDestructive}
  Out _ := Out
  Loc C k := (towerSel C.val k).L
  tower C k := (towerSel C.val k).noisy
  nonempty_real _ _ := ⟨⟨0, fun _ _ => rfl⟩⟩

/-- **Level `0` of the tower of a circuit of the family is the noisy circuit of the circuit.** -/
theorem tower_zero (C : (cssFamily Out).Circ) :
    (cssFamily Out).tower C 0 = CSSTower.noisy C.val :=
  noisy_towerSel_zero C.val C.property.2.2

/-- **The threshold of the concatenated `[[7, 1, 3]]` simulation with verified ancillas is at
least `1 / 38925`** (Gottesman, Definition 14.10 and Theorem 14.6 with eq. (14.33);
P. Aliferis, D. Gottesman and J. Preskill, §8.3 and Theorem 3), for adversarial local stochastic
noise and with no hypothesis on the levels of the towers. The value `1 / 38925 ≈ 2.57 × 10⁻⁵`
improves the book's `3.6 × 10⁻⁶` and stays below the `2.7 × 10⁻⁵` cited from AGP: AGP count the
`35 235` malignant pairs of a `CNOT` exRec whose target block runs its EC gadgets in the mirrored
order (Fig. 11), which the exRecs of a circuit sharing their EC gadgets cannot all have, while one
order of the EC gadgets throughout gives the aligned `CNOT` exRec, with `37 689`
(`AGP.SwitchRates.rate_exSpec_le`). The noise is adversarial local stochastic Pauli noise
(`CSSTower.SelectCircuit.noisy`: a faulty location applies a Pauli operator and may flip its
record), not yet the noise of Definition 14.1, where a faulty location may apply any operation
together with a persistent environment. -/
theorem threshold_ge : 1 / 38925 ≤ (cssFamily Out).threshold := by
  have h := (cssFamily Out).min_one_inv_le_threshold (c := 38925) (by norm_num)
    (fun I _ C k _ hq hq' => levelReduces_towerSel C.val C.property.1 C.property.2.1
      C.property.2.2 k hq hq'.le I) (B := 1128) (by norm_num) fun C k => by
      have h := card_ftN_L_le (towerSel C.val k) (fun _ => true) 2
      norm_num at h
      exact h
  rwa [min_eq_right (by norm_num)] at h

end Compile

end AGP
