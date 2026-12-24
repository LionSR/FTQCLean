/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.SwitchRates

/-!
# Level reduction of the one-block exRecs with switch locations

The level reduction of the rest, measurement and preparation exRecs of AGP's gadgets with a switch
location after every verification (`AGP.OneBlock.restSSpec`, `AGP.OneBlock.measSSpec`,
`AGP.OneBlock.prepSSpec`), with `N ≥ 3` attempts per verified ancilla, in the Pauli-frame model
under adversarial local stochastic noise (`AGP.OneBlock.Cert.levelReduces`): the outcome of the
exRec records whether its rectangle is incorrect in each picture, that is whether the decoded
output differs from the ideal operation on the decoded input (`AGP.OneBlock.restSSpec_fails`, …).
The certificates of the ancillas are those of AGP's exRecs (`AGP.OneBlock.restCert`, …) with the
locations after the switch locations shifted; the locality of the verifier fields is checked on
the sweeps of the count certificates.

For `q ≤ 1 / 47010` the rates are at most `14 900 q²` (rest), `450 q²` and `600 q²`
(measurements), `4 300 q²` and `3 800 q²` (preparations), below the `47 010 q²` of the `CNOT`
exRec (`AGP/CNOTSwitchReduction`).

**Scope restriction (switch location):** these are exRecs of AGP's gadgets with a switch location
after every verification, not AGP's circuit; each level reduction is for one exRec and the one
location it simulates, in the attempt model of `AGP.OneBlock.Cert.toPS`, with no tower.

## Main statements

* `AGP.OneBlock.levelReduces_restS`, `AGP.OneBlock.levelReduces_measSZ`,
  `AGP.OneBlock.levelReduces_measSX`, `AGP.OneBlock.levelReduces_prepS0`,
  `AGP.OneBlock.levelReduces_prepSP`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5 (Theorem 2),
§§8.1–8.3; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 14.5.2 (eq. (14.33)), Lemma 14.5, Theorem 14.6, Definition 14.7.
-/

namespace AGP

open Finset FrameCircuit

namespace OneBlock

/-! ### The rest exRec -/

/-- The ancilla of a location of the rest exRec with switch locations, if any: `(p, k)` for the
ancilla of the EC gadget `k` checked in the picture `p` (the gadgets start at `0` and `163`). -/
def restSSlot (l : ℕ) : Option (Pic × Fin 2) :=
  if l < 156 then (kindOf l).map fun p => (p, 0)
  else if 163 ≤ l ∧ l < 319 then (kindOf (l - 163)).map fun p => (p, 1) else none

/-- The verifier fields of the rest exRec with switch locations depend only on the locations of
their ancillas (kernel computation on the sweeps). -/
theorem restS_isLocal (a : Pic × Fin 2) :
    restSSpec.localOK a.1 a.2.val (fun l => decide (restSSlot l = some a)) = true := by
  rcases a with ⟨_ | _, k⟩
  · rw [Spec.localOK, RestS.sweepX_eq]
    revert k
    decide +kernel
  · rw [Spec.localOK, RestS.sweepZ_eq]
    revert k
    decide +kernel

/-- **The certificate of the rest exRec with switch locations**: its four ancillas. -/
def restSCert : Cert restSSpec (Pic × Fin 2) where
  anc a := (a.1, a.2.val)
  slot := restSSlot
  KX := restSigsX
  KZ := restSigsZ
  K := 14617
  struct := struct_restS
  check := check_restS
  slot_lt l a h := by
    rw [n_restSSpec.1]
    unfold restSSlot at h
    split_ifs at h with h1 h2 <;> omega
  anc_surj p i hi := ⟨(p, ⟨i, hi⟩), rfl⟩
  isLocal := restS_isLocal

/-- **Level reduction for the rest exRec with switch locations** with `N ≥ 3` attempts per
ancilla: for `0 ≤ q ≤ 1 / 47010` the rate `q` becomes at most `14 900 q²` on the simulated rest. -/
theorem levelReduces_restS (I : Type*) [Fintype I] {N : ℕ} [NeZero N] (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 47010) :
    LevelReduces I (restSCert.toPS.toNoisy N) (PostSelect.ExRec.logical restSCert.toPS.ideal) q
      (14900 * q ^ 2) := by
  have h := restSCert.levelReduces I N hq0 (by decide +kernel) (by linarith)
  refine h.mono_right ?_
  have hK : restSCert.K = 14617 := rfl
  have hα : Fintype.card (Pic × Fin 2) = 4 := rfl
  rw [hK, n_restSSpec.1, SwitchRates.choose_319_three, hα]
  exact SwitchRates.rate_le_of hN hq0 hq (by norm_num) (by norm_num) (by positivity)
    (by positivity) (by norm_num)

/-! ### The measurement exRecs -/

/-- The ancilla of a location of a measurement exRec with switch locations, if any: the ancilla
of the leading EC gadget checked in the picture `p`. -/
def measSSlot (l : ℕ) : Option Pic :=
  if l < 156 then kindOf l else none

/-- The verifier fields of the measurement exRecs with switch locations depend only on the
locations of their ancillas (kernel computation on the sweeps). -/
theorem measS_isLocal (x : Bool) (p : Pic) :
    (measSSpec x).localOK p 0 (fun l => decide (measSSlot l = some p)) = true := by
  cases x <;> cases p
  · rw [Spec.localOK, MeasSZ.sweepX_eq]
    decide +kernel
  · rw [Spec.localOK, MeasSZ.sweepZ_eq]
    decide +kernel
  · rw [Spec.localOK, MeasSX.sweepX_eq]
    decide +kernel
  · rw [Spec.localOK, MeasSX.sweepZ_eq]
    decide +kernel

/-- **The certificate of a measurement exRec with switch locations**: the two ancillas of its
leading EC gadget. -/
def measSCert (x : Bool) {KX KZ : List ℕ} {K : ℕ} (hc : (measSSpec x).check KX KZ K = true) :
    Cert (measSSpec x) Pic where
  anc p := (p, 0)
  slot := measSSlot
  KX := KX
  KZ := KZ
  K := K
  struct := struct_measS x
  check := hc
  slot_lt l a h := by
    rw [n_measSSpec]
    unfold measSSlot at h
    split_ifs at h with h1
    omega
  anc_surj p i hi := ⟨p, by rw [Nat.lt_one_iff.mp hi]⟩
  isLocal := measS_isLocal x

/-- Each ancilla of a measurement exRec with switch locations has `50` locations (kernel
computation). -/
theorem slots_measS (x : Bool) {KX KZ : List ℕ} {K : ℕ} (hc : (measSSpec x).check KX KZ K = true)
    (a : Pic) : #(univ.filter fun l : Fin (measSSpec x).n => (measSCert x hc).slot l = some a) ≤
      50 := by
  change #(univ.filter fun l : Fin (measSSpec x).n => measSSlot l = some a) ≤ 50
  cases x <;> revert a <;> decide +kernel

/-- **Level reduction for the `Z`-measurement exRec with switch locations** with `N ≥ 3` attempts
per ancilla: for `0 ≤ q ≤ 1 / 47010` the rate `q` becomes at most `450 q²`. -/
theorem levelReduces_measSZ (I : Type*) [Fintype I] {N : ℕ} [NeZero N] (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 47010) :
    LevelReduces I ((measSCert false check_measSZ).toPS.toNoisy N)
      (PostSelect.ExRec.logical (measSCert false check_measSZ).toPS.ideal) q (450 * q ^ 2) := by
  have h := (measSCert false check_measSZ).levelReduces I N hq0 (slots_measS false check_measSZ)
    (by linarith)
  refine h.mono_right ?_
  have hK : (measSCert false check_measSZ).K = 409 := rfl
  have hα : Fintype.card Pic = 2 := rfl
  rw [hK, n_measSSpec, SwitchRates.choose_163_three, hα]
  exact SwitchRates.rate_le_of hN hq0 hq (by norm_num) (by norm_num) (by positivity)
    (by positivity) (by norm_num)

/-- **Level reduction for the `X`-measurement exRec with switch locations** with `N ≥ 3` attempts
per ancilla: for `0 ≤ q ≤ 1 / 47010` the rate `q` becomes at most `600 q²`. -/
theorem levelReduces_measSX (I : Type*) [Fintype I] {N : ℕ} [NeZero N] (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 47010) :
    LevelReduces I ((measSCert true check_measSX).toPS.toNoisy N)
      (PostSelect.ExRec.logical (measSCert true check_measSX).toPS.ideal) q (600 * q ^ 2) := by
  have h := (measSCert true check_measSX).levelReduces I N hq0 (slots_measS true check_measSX)
    (by linarith)
  refine h.mono_right ?_
  have hK : (measSCert true check_measSX).K = 577 := rfl
  have hα : Fintype.card Pic = 2 := rfl
  rw [hK, n_measSSpec, SwitchRates.choose_163_three, hα]
  exact SwitchRates.rate_le_of hN hq0 hq (by norm_num) (by norm_num) (by positivity)
    (by positivity) (by norm_num)

/-! ### The preparation exRecs -/

/-- The ancilla of a location of a preparation exRec with switch locations, if any: the prepared
block for the encoders, the verifying `CNOT`s and the measurement of the verifier (locations
`0, …, 49`), and the ancillas of the trailing EC gadget (from location `64`). -/
def prepSSlot (plus : Bool) (l : ℕ) : Option (Fin 3) :=
  if l < 50 then some 0
  else if 64 ≤ l ∧ l < 220 then (kindOf (l - 64)).map fun p => if p = ownPic plus then 1 else 2
  else none

/-- The verifier fields of the preparation exRecs with switch locations depend only on the
locations of their ancillas (kernel computation on the sweeps). -/
theorem prepS_isLocal (plus : Bool) (a : Fin 3) :
    (prepSSpec plus).localOK (prepAnc plus a).1 (prepAnc plus a).2
      (fun l => decide (prepSSlot plus l = some a)) = true := by
  cases plus
  · have h : ∀ a : Fin 3, (prepAnc false a).1 = .X ∨ (prepAnc false a).1 = .Z := by decide
    rcases h a with h | h <;> rw [Spec.localOK, h]
    · rw [PrepS0.sweepX_eq]
      revert a
      decide +kernel
    · rw [PrepS0.sweepZ_eq]
      revert a
      decide +kernel
  · have h : ∀ a : Fin 3, (prepAnc true a).1 = .X ∨ (prepAnc true a).1 = .Z := by decide
    rcases h a with h | h <;> rw [Spec.localOK, h]
    · rw [PrepSP.sweepX_eq]
      revert a
      decide +kernel
    · rw [PrepSP.sweepZ_eq]
      revert a
      decide +kernel

/-- **The certificate of a preparation exRec with switch locations**. -/
def prepSCert (plus : Bool) {KX KZ : List ℕ} {K : ℕ}
    (hc : (prepSSpec plus).check KX KZ K = true) : Cert (prepSSpec plus) (Fin 3) where
  anc := prepAnc plus
  slot := prepSSlot plus
  KX := KX
  KZ := KZ
  K := K
  struct := struct_prepS plus
  check := hc
  slot_lt l a h := by
    rw [n_prepSSpec]
    unfold prepSSlot at h
    split_ifs at h with h1 h2 <;> omega
  anc_surj := by cases plus <;> decide +kernel
  isLocal := prepS_isLocal plus

/-- Each ancilla of a preparation exRec with switch locations has at most `50` locations (kernel
computation). -/
theorem slots_prepS (plus : Bool) {KX KZ : List ℕ} {K : ℕ}
    (hc : (prepSSpec plus).check KX KZ K = true) (a : Fin 3) :
    #(univ.filter fun l : Fin (prepSSpec plus).n => (prepSCert plus hc).slot l = some a) ≤ 50 := by
  change #(univ.filter fun l : Fin (prepSSpec plus).n => prepSSlot plus l = some a) ≤ 50
  cases plus <;> revert a <;> decide +kernel

/-- **Level reduction for the `|0̄⟩`-preparation exRec with switch locations** with `N ≥ 3`
attempts per ancilla: for `0 ≤ q ≤ 1 / 47010` the rate `q` becomes at most `4 300 q²`. -/
theorem levelReduces_prepS0 (I : Type*) [Fintype I] {N : ℕ} [NeZero N] (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 47010) :
    LevelReduces I ((prepSCert false check_prepS0).toPS.toNoisy N)
      (PostSelect.ExRec.logical (prepSCert false check_prepS0).toPS.ideal) q (4300 * q ^ 2) := by
  have h := (prepSCert false check_prepS0).levelReduces I N hq0
    (slots_prepS false check_prepS0) (by linarith)
  refine h.mono_right ?_
  have hK : (prepSCert false check_prepS0).K = 4152 := rfl
  have hα : Fintype.card (Fin 3) = 3 := rfl
  rw [hK, n_prepSSpec, SwitchRates.choose_220_three, hα]
  exact SwitchRates.rate_le_of hN hq0 hq (by norm_num) (by norm_num) (by positivity)
    (by positivity) (by norm_num)

/-- **Level reduction for the `|+̄⟩`-preparation exRec with switch locations** with `N ≥ 3`
attempts per ancilla: for `0 ≤ q ≤ 1 / 47010` the rate `q` becomes at most `3 800 q²`. -/
theorem levelReduces_prepSP (I : Type*) [Fintype I] {N : ℕ} [NeZero N] (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 47010) :
    LevelReduces I ((prepSCert true check_prepSP).toPS.toNoisy N)
      (PostSelect.ExRec.logical (prepSCert true check_prepSP).toPS.ideal) q (3800 * q ^ 2) := by
  have h := (prepSCert true check_prepSP).levelReduces I N hq0
    (slots_prepS true check_prepSP) (by linarith)
  refine h.mono_right ?_
  have hK : (prepSCert true check_prepSP).K = 3648 := rfl
  have hα : Fintype.card (Fin 3) = 3 := rfl
  rw [hK, n_prepSSpec, SwitchRates.choose_220_three, hα]
  exact SwitchRates.rate_le_of hN hq0 hq (by norm_num) (by norm_num) (by positivity)
    (by positivity) (by norm_num)

end OneBlock

end AGP
