/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.SwitchOneBlockReduction
import FTQCLean.FT.Threshold.AGP.CNOTSwitchCount

/-!
# Level reduction of the `CNOT` exRec with switch locations

The level reduction of the `CNOT` exRec of AGP's gadgets with a switch location after every
verification (`AGP.OneBlock.cnotSSpec`, two data blocks: `14` data bits), with `N ≥ 3` attempts per
verified ancilla, in the Pauli-frame model under adversarial local stochastic noise, by the
certificate `AGP.OneBlock.Cert` of the one-block exRecs. The outcome of the exRec records whether
its rectangle is incorrect in each picture, which is AGP's incorrectness of the `CNOT` rectangle
(`AGP.OneBlock.cnotS_fails_iff`): the decoded outputs are not the `CNOT` of the decoded inputs.

For `q ≤ 1 / 47010` the rate is at most `47 010 q²` (`AGP.OneBlock.levelReduces_cnotS`), the
largest of the exRecs of the gadgets with switch locations (`AGP/SwitchRates`).

**Scope restriction (switch location):** this is the `CNOT` exRec of AGP's gadgets with a switch
location after every verification, not AGP's circuit; the level reduction is for one exRec and the
one location it simulates, in the attempt model of `AGP.OneBlock.Cert.toPS`, with no tower.

## Main statements

* `AGP.OneBlock.levelReduces_cnotS`: **level reduction for the `CNOT` exRec with switch
  locations**.
* `AGP.SwitchRates.rate_cnotS_le`: the rate expression of the `CNOT` exRec with switch locations,
  with its certified count, is at most `47 010 q²`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5 (Theorem 2),
§§8.1–8.3; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 14.5.2 (eq. (14.33)), Lemma 14.5, Theorem 14.6, Definition 14.7.
-/

namespace AGP

open Finset FrameCircuit

namespace OneBlock

/-! ### The `CNOT` exRec with switch locations -/

/-- The EC gadget of a location of the `CNOT` exRec with switch locations, with its position in
the gadget: the leading gadgets start at `0` and `156`, the trailing ones at `319` and `475`. -/
def ecOfS (l : ℕ) : Option (Fin 4 × ℕ) :=
  if l < 156 then some (0, l) else if l < 312 then some (1, l - 156)
  else if l < 319 then none else if l < 475 then some (2, l - 319)
  else if l < 631 then some (3, l - 475) else none

/-- **The ancilla of a location** of the `CNOT` exRec with switch locations, if any: `(p, k)` for
the ancilla of the EC gadget `k` checked in the picture `p`. -/
def cnotSSlot (l : ℕ) : Option (Pic × Fin 4) :=
  (ecOfS l).bind fun ko => (kindOf ko.2).map fun p => (p, ko.1)

/-- The verifier fields of the `CNOT` exRec with switch locations depend only on the locations of
their ancillas (kernel computation on the sweeps). -/
theorem cnotS_isLocal (a : Pic × Fin 4) :
    cnotSSpec.localOK a.1 a.2.val (fun l => decide (cnotSSlot l = some a)) = true := by
  rcases a with ⟨_ | _, k⟩
  · rw [Spec.localOK, CNOTS.sweepX_eq]
    revert k
    decide +kernel
  · rw [Spec.localOK, CNOTS.sweepZ_eq]
    revert k
    decide +kernel

/-- **The certificate of the `CNOT` exRec with switch locations**: its eight ancillas, two per EC
gadget. -/
def cnotSCert : Cert cnotSSpec (Pic × Fin 4) where
  anc a := (a.1, a.2.val)
  slot := cnotSSlot
  KX := cnotSSigsX
  KZ := cnotSSigsZ
  K := 45701
  struct := struct_cnotS
  check := check_cnotS
  slot_lt l a h := by
    rw [n_cnotSSpec]
    by_contra hl
    have he : ecOfS l = none := by
      unfold ecOfS
      split_ifs <;> first | rfl | omega
    simp [cnotSSlot, he] at h
  anc_surj p i hi := ⟨(p, ⟨i, hi⟩), rfl⟩
  isLocal := cnotS_isLocal

/-- Each ancilla of the `CNOT` exRec with switch locations has at most `50` locations (kernel
computation). -/
theorem slots_cnotS (a : Pic × Fin 4) :
    #(univ.filter fun l : Fin cnotSSpec.n => cnotSCert.slot l = some a) ≤ 50 := by
  change #(univ.filter fun l : Fin cnotSSpec.n => cnotSSlot l = some a) ≤ 50
  revert a
  decide +kernel

/-- **Level reduction for the `CNOT` exRec with switch locations** with `N ≥ 3` attempts per
ancilla: for `0 ≤ q ≤ 1 / 47010` the rate `q` becomes at most `47 010 q²` on the simulated
`CNOT`. -/
theorem levelReduces_cnotS (I : Type*) [Fintype I] {N : ℕ} [NeZero N] (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 47010) :
    LevelReduces I (cnotSCert.toPS.toNoisy N) (PostSelect.ExRec.logical cnotSCert.toPS.ideal) q
      (47010 * q ^ 2) := by
  have h := cnotSCert.levelReduces I N hq0 slots_cnotS (by linarith)
  refine h.mono_right ?_
  have hK : cnotSCert.K = 45701 := rfl
  have hα : Fintype.card (Pic × Fin 4) = 8 := rfl
  rw [hK, n_cnotSSpec, SwitchRates.choose_631_three, hα]
  exact SwitchRates.rate_le_of hN hq0 hq (by norm_num) (by norm_num) (by positivity)
    (by positivity) (by norm_num)

end OneBlock

namespace SwitchRates

open OneBlock

open scoped Classical in
/-- **The rate of the `CNOT` exRec with switch locations** (`631` locations, `8` ancillas) is at
most `47 010 q²` for `N ≥ 3` and `q ≤ 1 / 47010`. -/
theorem rate_cnotS_le {N : ℕ} (hN : 3 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 47010) :
    ((((range 631 ×ˢ range 631).filter fun x =>
      x.1 < x.2 ∧ cnotSSpec.IsMalignant {x.1, x.2}).card : ℝ) * q ^ 2 +
      (Nat.choose 631 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 8 + 8 * (50 * q) ^ N ≤ 47010 * q ^ 2 := by
  rw [card_cnotS, choose_631_three]
  have h := rate_le_of (m := 8) (K := 45701) (Cn := 41674395) (B := 47010) hN hq0 hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h

end SwitchRates

end AGP
