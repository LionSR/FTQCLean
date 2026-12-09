/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.D5.SelAncDetectors
import FTQCLean.FT.Tower.Post.SelLevelSimBad

/-!
# Every step of the `[[17, 1, 5]]` tower with selection at every level

For the `[[17, 1, 5]]` gadgets with three attempts of every verified ancilla, the selection data
`D5.selRules` (the verification rules read on records) satisfy the hypotheses of
`Gadgets.CertificatePE.levelReduces_selLevel_succ`: the record rules read parities vanishing on
the fault-free records (`D5.acc_add_of_recLaw_ne_zero`, `D5.ecAccFlip_add_of_recLaw_ne_zero`), and
the selected locations of error correction act on ancillas only and come first (`D5.ecSel_anc`,
`D5.ecSel_first`). Hence the level `k + 1` model reduces to the level `k` model at the rate
`C(3 ^ (k + 1) · 2737, 3) q ^ 3` for every `k` (`D5.levelReduces_selLevel_succ`); at `k = 0` this
is the rate `92231275465 q ^ 3` of `D5.levelReduces_selLevel_one_zero`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 14.6 and
eq. (14.54) with Sections 13.1 and 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7
and §9.

**Scope restriction (selection at every level; rate depending on `k`):** the rate grows with `k`
through the size `3 ^ (k + 1) · 2737` of the extended rectangles of copies; the uniform size
bound is not proved. See `docs/paper-gaps/agp_postselected_preparation.tex`.

## Main statements

* `FTQCLean.Tower.D5.levelReduces_selLevel_succ`: the step from level `k + 1` to level `k`.
-/

namespace FTQCLean.Tower.D5

open Tower.CSS

/-- **The step from level `k + 1` to level `k` of the `[[17, 1, 5]]` tower with
repeat-until-success ancillas at every level** (Gottesman, Theorem 14.6 and eq. (14.54) with
Sections 13.1 and 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9): with three
attempts of every verified ancilla, noise of rate `q` on the level `k + 1` model reduces to noise
of rate `C(3 ^ (k + 1) · 2737, 3) q ^ 3` on the level `k` model. -/
theorem levelReduces_selLevel_succ {Out : Type} [Fintype Out] [DecidableEq Out]
    {I : Type*} [Fintype I] (k : ℕ) (C : Circ Out) (hC : C.frag.WellFormed) {q : ℝ}
    (hq : 0 ≤ q) :
    LevelReduces I (Gadgets.selLevel (gadgets (data ecFrag ecTrack)) selRules 2 (k + 1) C)
      (Gadgets.selLevel (gadgets (data ecFrag ecTrack)) selRules 2 k C) q
      ((((3 ^ (k + 1) * 2737).choose 3 : ℕ) : ℝ) * q ^ 3) := by
  have hprep : ∀ k, k.IsPrep → ∀ s f, ((gadgets (data ecFrag ecTrack)).gate k).recLaw s ≠ 0 →
      selRules.accRec k (s + f) = selRules.acc k f :=
    fun k hk s f hs => acc_add_of_recLaw_ne_zero k hk s f hs
  have hec0 := ecAccRec_add_flip ecAccFlip fun s f hs => ecAccFlip_add_of_recLaw_ne_zero s f hs
  have hec : ∀ s (φ : {e // selRules.sel e} → Symp (Fin 17 ⊕ Fin 136) F2),
      ((gadgets (data ecFrag ecTrack)).selAnc selRules.sel ecSel_anc).recLaw s ≠ 0 →
      (∀ a, Symp.support (φ a) ⊆ ((gadgets (data ecFrag ecTrack)).ec.op a.1).support) →
      selRules.ecAccRec (s + ((gadgets (data ecFrag ecTrack)).selAnc selRules.sel ecSel_anc).flip
        fun a => Symp.comap Sum.inr (φ a)) = selRules.ecAcc φ := by
    rw [selRules_ecAccRec, selRules_ecAcc]
    exact hec0
  have h := certPE.levelReduces_selLevel_succ I (acc ecFrag ecTrack) ecAccFlip rfl hprep
    ecSel_anc ecSel_first hec le_rfl k hC hq
  rw [exRecBound_ecFrag] at h
  exact h

end FTQCLean.Tower.D5
