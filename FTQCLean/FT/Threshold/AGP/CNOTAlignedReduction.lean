/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CNOTSwitchReduction
import FTQCLean.FT.Threshold.AGP.CNOTAlignedCount

/-!
# Level reduction of the aligned `CNOT` exRec

The level reduction of the aligned `CNOT` exRec (`AGP.OneBlock.cnotASpec`: the `CNOT` exRec with
switch locations whose four EC gadgets all couple their data block to the `|0̄⟩` ancilla first),
with `N ≥ 3` attempts per verified ancilla, in the Pauli-frame model under adversarial local
stochastic noise, by the certificate `AGP.OneBlock.Cert` of the one-block exRecs. Its locations
and ancillas sit where those of `AGP.OneBlock.cnotSSpec` do, so it uses the same slots
(`AGP.OneBlock.cnotSSlot`).

For `q ≤ 1 / 50720` the rate is at most `50 720 q²` (`AGP.OneBlock.levelReduces_cnotA`).

**Scope restriction (switch location):** this is the `CNOT` exRec of AGP's gadgets with a switch
location after every verification, not AGP's circuit; the level reduction is for one exRec and the
one location it simulates, in the attempt model of `AGP.OneBlock.Cert.toPS`, with no tower.

## Main statements

* `AGP.OneBlock.levelReduces_cnotA`: **level reduction for the aligned `CNOT` exRec**.
* `AGP.SwitchRates.rate_cnotA_le`: the rate expression of the aligned `CNOT` exRec, with its
  certified count, is at most `50 720 q²`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5 (Theorem 2),
§§8.1–8.3; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 14.5.2 (eq. (14.33)), Lemma 14.5, Theorem 14.6, Definition 14.7.
-/

namespace AGP

open Finset FrameCircuit

namespace OneBlock

/-- The verifier fields of the aligned `CNOT` exRec depend only on the locations of their ancillas
(kernel computation on the sweeps). -/
theorem cnotA_isLocal (a : Pic × Fin 4) :
    cnotASpec.localOK a.1 a.2.val (fun l => decide (cnotSSlot l = some a)) = true := by
  rcases a with ⟨_ | _, k⟩
  · rw [Spec.localOK, CNOTA.sweepX_eq]
    revert k
    decide +kernel
  · rw [Spec.localOK, CNOTA.sweepZ_eq]
    revert k
    decide +kernel

/-- **The certificate of the aligned `CNOT` exRec**: its eight ancillas, two per EC gadget. -/
def cnotACert : Cert cnotASpec (Pic × Fin 4) where
  anc a := (a.1, a.2.val)
  slot := cnotSSlot
  KX := cnotASigsX
  KZ := cnotASigsZ
  K := 49477
  struct := struct_cnotA
  check := check_cnotA
  slot_lt l a h := by
    rw [n_cnotASpec]
    by_contra hl
    have he : ecOfS l = none := by
      unfold ecOfS
      split_ifs <;> first | rfl | omega
    simp [cnotSSlot, he] at h
  anc_surj p i hi := ⟨(p, ⟨i, hi⟩), rfl⟩
  isLocal := cnotA_isLocal

/-- Each ancilla of the aligned `CNOT` exRec has at most `50` locations (kernel computation). -/
theorem slots_cnotA (a : Pic × Fin 4) :
    #(univ.filter fun l : Fin cnotASpec.n => cnotACert.slot l = some a) ≤ 50 := by
  change #(univ.filter fun l : Fin cnotASpec.n => cnotSSlot l = some a) ≤ 50
  revert a
  decide +kernel

/-- **Level reduction for the aligned `CNOT` exRec** with `N ≥ 3` attempts per ancilla: for
`0 ≤ q ≤ 1 / 50720` the rate `q` becomes at most `50 720 q²` on the simulated `CNOT`. -/
theorem levelReduces_cnotA (I : Type*) [Fintype I] {N : ℕ} [NeZero N] (hN : 3 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / 50720) :
    LevelReduces I (cnotACert.toPS.toNoisy N) (PostSelect.ExRec.logical cnotACert.toPS.ideal) q
      (50720 * q ^ 2) := by
  have h := cnotACert.levelReduces I N hq0 slots_cnotA (by linarith)
  refine h.mono_right ?_
  have hK : cnotACert.K = 49477 := rfl
  have hα : Fintype.card (Pic × Fin 4) = 8 := rfl
  rw [hK, n_cnotASpec, SwitchRates.choose_631_three, hα]
  exact SwitchRates.rate_le_of hN hq0 hq (by norm_num) (by norm_num) (by positivity)
    (by positivity) (by norm_num)

end OneBlock

namespace SwitchRates

open OneBlock

open scoped Classical in
/-- **The rate of the aligned `CNOT` exRec** (`631` locations, `8` ancillas) is at most
`50 720 q²` for `N ≥ 3` and `q ≤ 1 / 50720`. -/
theorem rate_cnotA_le {N : ℕ} (hN : 3 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 50720) :
    ((((range 631 ×ˢ range 631).filter fun x =>
      x.1 < x.2 ∧ cnotASpec.IsMalignant {x.1, x.2}).card : ℝ) * q ^ 2 +
      (Nat.choose 631 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 8 + 8 * (50 * q) ^ N ≤ 50720 * q ^ 2 := by
  rw [card_cnotA, choose_631_three]
  have h := rate_le_of (m := 8) (K := 49477) (Cn := 41674395) (B := 50720) hN hq0 hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h

end SwitchRates

end AGP
