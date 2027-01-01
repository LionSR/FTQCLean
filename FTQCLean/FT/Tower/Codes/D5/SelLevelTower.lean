/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.SelAncDetectors
import FTQCLean.FT.Tower.Post.SelLevelUniform

/-!
# Every step of the `[[17, 1, 5]]` tower with selection at every level

For the `[[17, 1, 5]]` gadgets with three attempts of every verified ancilla, the selection data
`D5.selRules` (the verification rules read on records) satisfy the hypotheses of
`Gadgets.CertificatePE.levelReduces_selLevel_succ`: the record rules read parities vanishing on
the fault-free records (`D5.acc_add_of_recLaw_ne_zero`, `D5.ecAccFlip_add_of_recLaw_ne_zero`), and
the selected locations of error correction act on ancillas only and come first (`D5.ecSel_anc`,
`D5.ecSel_first`). Hence the level `k + 1` model reduces to the level `k` model at the rate
`C(3 ^ (k + 1) · 2737, 3) q ^ 3` for every `k` (`D5.levelReduces_selLevel_succ`); at `k = 0` this
is the rate `92231275465 q ^ 3` of `D5.levelReduces_selLevel_one_zero`. Every data qubit of a
block is acted on by the first `CNOT` of its column of Steane error correction (`D5.ec_cover`),
so the extended rectangles of copies have at most `9 · 2737 = 24633` elements at every level, and
the step reduces at the rate `C(24633, 3) q ^ 3 = 2490851156556 q ^ 3`, uniform in `k`
(`D5.levelReduces_selLevel_succ_uniform`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 14.6 and
eq. (14.54) with Sections 13.1 and 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7
and §9.

**Scope restriction (selection at every level):** the models are those of
`Gadgets.selLevel`, with the verified ancillas of every level repeated until success; see
`docs/paper-gaps/agp05_postselected_preparation.tex`.

## Main statements

* `FTQCLean.Tower.D5.ec_cover`: error correction acts on every data qubit of its block.
* `FTQCLean.Tower.D5.levelReduces_selLevel_succ`: the step from level `k + 1` to level `k`.
* `FTQCLean.Tower.D5.levelReduces_selLevel_succ_uniform`: the step at the uniform rate
  `2490851156556 q ^ 3`.
-/

namespace FTQCLean.Tower.D5

open Tower.CSS

/-- The record rules of the preparations read parities vanishing on the fault-free records. -/
theorem selRules_accRec_add : ∀ k, k.IsPrep → ∀ s f,
    ((gadgets (data ecFrag ecTrack)).gate k).recLaw s ≠ 0 →
      selRules.accRec k (s + f) = selRules.acc k f :=
  fun k hk s f hs => acc_add_of_recLaw_ne_zero k hk s f hs

/-- The record rule of the verified ancillas of error correction reads parities vanishing on
the fault-free records. -/
theorem selRules_ecAccRec_add_flip : ∀ s (φ : {e // selRules.sel e} → Symp (Fin 17 ⊕ Fin 136) F2),
    ((gadgets (data ecFrag ecTrack)).selAnc selRules.sel ecSel_anc).recLaw s ≠ 0 →
    (∀ a, Symp.support (φ a) ⊆ ((gadgets (data ecFrag ecTrack)).ec.op a.val).support) →
    selRules.ecAccRec (s + ((gadgets (data ecFrag ecTrack)).selAnc selRules.sel ecSel_anc).flip
      fun a => Symp.comap Sum.inr (φ a)) = selRules.ecAcc φ := by
  rw [selRules_ecAccRec, selRules_ecAcc]
  exact ecAccRec_add_flip ecAccFlip fun s f hs => ecAccFlip_add_of_recLaw_ne_zero s f hs

/-- **Error correction acts on every data qubit of its block** (Gottesman, Section 12.3.1,
Table 12.1): the data qubit `b` is the target of the first `CNOT` of the column `b`. -/
theorem ec_cover : ∀ b : (gadgets (data ecFrag ecTrack)).B,
    ∃ e, Sum.inl b ∈ ((gadgets (data ecFrag ecTrack)).ec.op e).support := fun b =>
  ⟨tl b 0, Finset.mem_map.2 ⟨(1 : Fin 2), Finset.mem_univ _, rfl⟩⟩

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
  have h := certPE.levelReduces_selLevel_succ I (acc ecFrag ecTrack) ecAccFlip rfl
    selRules_accRec_add ecSel_anc ecSel_first selRules_ecAccRec_add_flip le_rfl k hC hq
  rw [exRecBound_ecFrag] at h
  exact h

/-- **The step from level `k + 1` to level `k` of the `[[17, 1, 5]]` tower at a rate uniform in
`k`** (Gottesman, Theorem 14.6 and eq. (14.54) with Sections 13.1 and 14.5.2;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9): with three attempts of every verified
ancilla, noise of rate `q` on the level `k + 1` model reduces to noise of rate
`C(24633, 3) q ^ 3 = 2490851156556 q ^ 3` on the level `k` model, for every `k`. -/
theorem levelReduces_selLevel_succ_uniform {Out : Type} [Fintype Out] [DecidableEq Out]
    {I : Type*} [Fintype I] (k : ℕ) (C : Circ Out) (hC : C.frag.WellFormed) {q : ℝ}
    (hq : 0 ≤ q) :
    LevelReduces I (Gadgets.selLevel (gadgets (data ecFrag ecTrack)) selRules 2 (k + 1) C)
      (Gadgets.selLevel (gadgets (data ecFrag ecTrack)) selRules 2 k C) q
      (2490851156556 * q ^ 3) := by
  have h := certPE.levelReduces_selLevel_succ_uniform I (acc ecFrag ecTrack) ecAccFlip rfl
    selRules_accRec_add ecSel_anc ecSel_first selRules_ecAccRec_add_flip ec_cover le_rfl k hC hq
  rw [exRecBound_ecFrag] at h
  have hc : ((((2 + 1) ^ 2 * 2737).choose (2 + 1) : ℕ) : ℝ) = 2490851156556 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  rwa [hc] at h

end FTQCLean.Tower.D5
