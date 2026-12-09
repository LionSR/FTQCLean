/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Hamming.Q15ECSeg1
import FTQCLean.FT.Tower.Hamming.Q15ECSeg2
import FTQCLean.FT.Tower.Hamming.Q15ECSeg3
import FTQCLean.FT.Tower.Hamming.Q15ECSeg4
import FTQCLean.FT.Tower.Hamming.Q15ECSeg5
import FTQCLean.FT.Tower.Hamming.Q15ECSeg6

/-!
# Error correction of `Q_4` with an input error and at most one fault

The single-fault properties of Steane's error correction of the `[[15, 7, 3]]` quantum Hamming
code `Q_4` with verified ancillas (Gottesman, *Surviving as a Quantum Computer in a Classical
World*, Section 12.4 and Definitions 10.16–10.18 for one fault; Yamasaki–Koashi,
arXiv:2207.08826v3, Section "Gadgets"), the error-correction fields of `CSS.RChecks`.

Without faults the fragment leaves its input error `e` on the data block unchanged, and the
outcomes read by the rule `Q15.ruleEC` see only the syndrome of the `X` part of `e` on the first
syndrome block and the syndrome of its `Z` part on the second (`Q15.ec_in`,
`Q15.ruleEC_syn_flipIn`); both are additive, so they are checked by the kernel on the `30`
basis errors. By linearity of propagation the output with the faults `F` is therefore
`e + D + T(s(e) + σ)`, with `D` and `σ` the residual error and the outcomes of the faults alone
and `T = Q15.ecCorr` (`Q15.ecOut_eq`). The syndromes of the output do not depend on `e`, so ECRP
reduces to the input error `0`, where it follows from ECCP; ECCP with one fault and no input
error is `Q15.ecFault_single`, and without fault it is the correction of an error of weight at
most one by the Hamming decoder.

## Main statements

* `FTQCLean.Tower.Hamming.Q15.ec_in`, `FTQCLean.Tower.Hamming.Q15.ec_shift`,
  `FTQCLean.Tower.Hamming.Q15.ec_rp0`, `FTQCLean.Tower.Hamming.Q15.ec_rp1`,
  `FTQCLean.Tower.Hamming.Q15.ec_cp0`, `FTQCLean.Tower.Hamming.Q15.ec_cp1`: the
  error-correction fields of the code-specific checks.
-/

set_option Elab.async false

open Matrix PauliFrame

namespace FTQCLean.Tower.Hamming.Q15

open Reflect FTQCLean.Tower.CSS _root_.FTQCLean.Tower.Hamming.Gadgets

/-! ### One fault without input error -/

/-- **The test of the single faults of error correction**, from the kernel tests of its six
segments. -/
theorem ecSigs_good : (sweepSigs ecFs (ecList 4)).all goodEC = true := by
  have hL : (ecList 4).length = 438 := length_four.2.2
  have h6 := tailOK_length ecFs goodEC (ecList 4)
  rw [hL] at h6
  exact all_sweepSigs_of_tailOK (tailOK_of_segOK (by omega) (by omega) ecSeg1
    (tailOK_of_segOK (by omega) (by omega) ecSeg2 (tailOK_of_segOK (by omega) (by omega) ecSeg3
      (tailOK_of_segOK (by omega) (by omega) ecSeg4 (tailOK_of_segOK (by omega) (by omega)
        ecSeg5 (tailOK_of_segOK (by omega) (by omega) ecSeg6 h6))))))

theorem ecFix_sigE (F : (ecFrag 4 hn).Loc → Symp (Fin (blockLen 4) ⊕ Fin (6 * blockLen 4)) F2) :
    ecFix (sigE F) = restrictInl ((ecFrag 4 hn).outFrame 0 F) +
      ecCorr (ruleEC.syn ((ecFrag 4 hn).flipIn 0 F)) := by
  rw [sigEL_apply, ruleEC_syn_eq, ecFix]

/-- **ECCP of error correction of `Q_4` with one fault and no input error**: the output
`D + T(σ)` of a single fault is at most one error away from a stabilizer. -/
theorem ecFault_single (l : (ecFrag 4 hn).Loc)
    (p : Symp (Fin (blockLen 4) ⊕ Fin (6 * blockLen 4)) F2) (hp : p ≠ 0)
    (hs : Symp.support p ⊆ ((ecFrag 4 hn).op l).support) :
    ∃ g, Symp.weight g ≤ 1 ∧ restrictInl ((ecFrag 4 hn).outFrame 0 (Pi.single l p)) +
      ecCorr (ruleEC.syn ((ecFrag 4 hn).flipIn 0 (Pi.single l p))) + g ∈
        code.toStabCode.hat := by
  have hmem := (ecNum 4 hn).mem_sweepSigs (ecList 4) (valid_ecList 4 hn) enum_ecNum sigE encEC
    ecFs encEC_sig _ ⟨l, p, hp, hs, rfl⟩
  obtain ⟨j, hx, hz⟩ := goodEC_sound _ (List.all_eq_true.1 ecSigs_good _ hmem)
  rw [ecFix_sigE] at hx hz
  exact exists_hat_of_cls j hx hz

/-! ### The input error -/

/-- The outcomes read by the rule from an input error `e` without faults: the syndrome of its
`X` part on the first syndrome block and the syndrome of its `Z` part on the second. -/
def synIn (e : Symp (Fin (blockLen 4)) F2) : ECSyn := (hmat *ᵥ Symp.x e, 0, 0, hmat *ᵥ Symp.z e, 0, 0)

/-- `Q15.synIn` as an additive map. -/
def synInHom : Symp (Fin (blockLen 4)) F2 →+ ECSyn where
  toFun := synIn
  map_zero' := by simp [synIn]
  map_add' e e' := by simp [synIn, mulVec_add]

/-- The numbers of the basis errors of the input block. -/
def encI : Fin (blockLen 4) ⊕ Fin (blockLen 4) → ℕ × ℕ
  | .inl j => (2 ^ j.val, 0)
  | .inr j => (0, 2 ^ j.val)

/-- The fault-free run of error correction from a basis error of the input block. -/
def runI (i : Fin (blockLen 4) ⊕ Fin (blockLen 4)) : (ℕ × ℕ) × List Bool :=
  run (pairs (ecList 4) fun _ => (0, 0)) (encI i)

theorem extendInl_single : ∀ i : Fin (blockLen 4) ⊕ Fin (blockLen 4),
    (extendInl (Pi.single i 1 : Symp (Fin (blockLen 4)) F2) :
      Symp (Fin (blockLen 4) ⊕ Fin (6 * blockLen 4)) F2) = (ecNum 4 hn).dec (encI i) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **The kernel check of the basis errors of the input block**: the fault-free run leaves the
data error unchanged, and the outcomes read by the rule are the syndromes of the error. -/
theorem input_basis : ∀ i : Fin (blockLen 4) ⊕ Fin (blockLen 4),
    restrictInl ((ecNum 4 hn).dec (runI i).1) = (Pi.single i 1 : Symp (Fin (blockLen 4)) F2) ∧
      ruleEC.syn (fun m : Fin (ecList 4).length => b2f ((runI i).2.reverse.getD m.val false)) =
        synIn (Pi.single i 1) := by
  decide +kernel

theorem zero_eq_dec : ∀ k : Fin (ecList 4).length,
    (0 : (ecFrag 4 hn).Loc → Symp (Fin (blockLen 4) ⊕ Fin (6 * blockLen 4)) F2) k =
      (ecNum 4 hn).dec ((fun _ => ((0 : ℕ), (0 : ℕ))) k.val) :=
  fun _ => (ecNum 4 hn).dec_zero.symm

/-- The fault-free fragment on an input error, as an additive map. -/
def inFrameHom : Symp (Fin (blockLen 4)) F2 →+ Symp (Fin (blockLen 4)) F2 where
  toFun e := restrictInl ((ecFrag 4 hn).outFrame (extendInl e) 0)
  map_zero' := by
    simp only [extendInl_zero, Frag.outFrame_zero_zero]
    exact restrictInl_zero
  map_add' e e' := by
    have := (ecFrag 4 hn).outFrame_add (extendInl e) (extendInl e') 0 0
    rw [add_zero] at this
    simp only [extendInl_add, this, restrictInl_add]

/-- The flips of the outcomes caused by an input error, as an additive map. -/
def inFlipHom : Symp (Fin (blockLen 4)) F2 →+ ((ecFrag 4 hn).Loc → F2) where
  toFun e := (ecFrag 4 hn).flipIn (extendInl e) 0
  map_zero' := by
    simp only [extendInl_zero]
    exact Frag.flipIn_zero_zero _
  map_add' e e' := by
    have := (ecFrag 4 hn).flipIn_add (extendInl e) (extendInl e') 0 0
    rw [add_zero] at this
    change (ecFrag 4 hn).flipIn (extendInl (e + e')) 0 = _
    rw [extendInl_add, this]

theorem inFrameHom_single (i : Fin (blockLen 4) ⊕ Fin (blockLen 4)) :
    inFrameHom (Pi.single i 1) = Pi.single i 1 := by
  change restrictInl ((ecFrag 4 hn).outFrame (extendInl (Pi.single i 1 : Symp (Fin (blockLen 4)) F2)) 0) = _
  rw [extendInl_single]
  exact (congrArg restrictInl ((ecNum 4 hn).outFrame_frag (ecList 4) (valid_ecList 4 hn) _ 0
    zero_eq_dec (encI i))).trans (input_basis i).1

theorem syn_inFlipHom_single (i : Fin (blockLen 4) ⊕ Fin (blockLen 4)) :
    ruleEC.syn (inFlipHom (Pi.single i 1)) = synIn (Pi.single i 1) := by
  change ruleEC.syn ((ecFrag 4 hn).flipIn (extendInl (Pi.single i 1 : Symp (Fin (blockLen 4)) F2)) 0) = _
  rw [extendInl_single]
  have h : (ecFrag 4 hn).flipIn ((ecNum 4 hn).dec (encI i)) 0 =
      fun m : Fin (ecList 4).length => b2f ((runI i).2.reverse.getD m.val false) :=
    funext fun m => (ecNum 4 hn).flipIn_frag (ecList 4) (valid_ecList 4 hn) _ 0 zero_eq_dec _ m
  exact (congrArg ruleEC.syn h).trans (input_basis i).2

/-- **Error correction of `Q_4` leaves its input unchanged without faults** (the field `ec_in`
of `CSS.RChecks`; Gottesman, Section 12.4). -/
theorem ec_in (e : Symp (Fin (blockLen 4)) F2) :
    restrictInl ((ecFrag 4 hn).outFrame (extendInl e) 0) = e := by
  have h : inFrameHom = AddMonoidHom.id _ := by
    refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
    rcases F2.eq_zero_or_eq_one x with rfl | rfl
    · simp only [Pi.single_zero, map_zero]
    · exact inFrameHom_single i
  exact DFunLike.congr_fun h e

/-- **The rule of error correction reads the syndromes of the input error** (Gottesman,
Section 12.4): without faults, the outcomes read by `Q15.ruleEC` are `Q15.synIn e`. -/
theorem ruleEC_syn_flipIn (e : Symp (Fin (blockLen 4)) F2) :
    ruleEC.syn ((ecFrag 4 hn).flipIn (extendInl e) 0) = synIn e := by
  have h : ruleEC.syn.comp inFlipHom = synInHom := by
    refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
    rcases F2.eq_zero_or_eq_one x with rfl | rfl
    · simp only [Pi.single_zero, map_zero]
    · exact syn_inFlipHom_single i
  exact DFunLike.congr_fun h e

/-! ### The output -/

theorem add_self_symp (v : Symp (Fin (blockLen 4)) F2) : v + v = 0 := by
  rw [← two_smul F2, show (2 : F2) = 0 by decide, zero_smul]

theorem ecCorr_zero : ecCorr 0 = 0 := ruleEC.corr_zero

theorem ecCorr_eq (u : ECSyn) : ecCorr u = corr15 u := rfl

/-- The rule of error correction tracked from the frame `0` is the correction of the outcomes
read by `Q15.ruleEC`. -/
theorem ecTrack_zero (ρ : (ecFrag 4 hn).Loc → F2) :
    (gadgets data).ecTrack 0 ρ = ecCorr (ruleEC.syn ρ) := by
  change restrictInl ((ecFrag 4 hn).outFrame (extendInl 0) 0) +
    ruleEC.eval (ρ + (ecFrag 4 hn).flipIn (extendInl 0) 0) = _
  simp only [extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero, restrictInl_zero,
    add_zero, zero_add, SynRule.eval]
  change (0 : _ →+ _) _ + _ = _
  rw [AddMonoidHom.zero_apply, zero_add]
  rfl

/-- **The output of error correction of `Q_4`** with the input error `e` and the faults `F`:
`e + D + T(s(e) + σ)`. -/
theorem ecOut_eq (e : Symp (Fin (blockLen 4)) F2)
    (F : (ecFrag 4 hn).Loc → Symp (Fin (blockLen 4) ⊕ Fin (6 * blockLen 4)) F2) :
    (gadgets data).ec.ecOut ((gadgets data).ecTrack 0) e F =
      e + (restrictInl ((ecFrag 4 hn).outFrame 0 F) +
        ecCorr (synIn e + ruleEC.syn ((ecFrag 4 hn).flipIn 0 F))) := by
  have h1 := (ecFrag 4 hn).outFrame_add (extendInl e) 0 0 F
  have h2 := (ecFrag 4 hn).flipIn_add (extendInl e) 0 0 F
  rw [add_zero, zero_add] at h1 h2
  change restrictInl ((ecFrag 4 hn).outFrame (extendInl e) F) +
    (gadgets data).ecTrack 0 ((ecFrag 4 hn).flipIn (extendInl e) F) = _
  rw [h1, h2, restrictInl_add, ec_in, ecTrack_zero, map_add, ruleEC_syn_flipIn, add_assoc]

theorem synIn_eq_zero {n : Symp (Fin (blockLen 4)) F2} (hn : n ∈ Symp.dual code.toStabCode.hat) :
    synIn n = 0 := by
  obtain ⟨hx, hz⟩ := CSSCode.mem_dual_hat_toStabCode.1 hn
  rw [C_Z_eq] at hx
  simp [synIn, hmat_mulVec_of_mem_dual hx, hmat_mulVec_of_mem_dual hz]

/-- **The syndromes of the output do not depend on the input error**: the outputs with the
input errors `e` and `0` differ by an element of the normalizer. -/
theorem ecOut_add_ecOut_zero (e : Symp (Fin (blockLen 4)) F2)
    (F : (ecFrag 4 hn).Loc → Symp (Fin (blockLen 4) ⊕ Fin (6 * blockLen 4)) F2) :
    (gadgets data).ec.ecOut ((gadgets data).ecTrack 0) e F +
        (gadgets data).ec.ecOut ((gadgets data).ecTrack 0) 0 F ∈
      Symp.dual code.toStabCode.hat := by
  rw [ecOut_eq, ecOut_eq, map_zero, zero_add, zero_add]
  refine CSSCode.mem_dual_hat_toStabCode.2 ⟨?_, ?_⟩
  · rw [C_Z_eq]
    refine mem_dual_of_hmat_mulVec ?_
    simp only [map_add, mulVec_add, ecCorr_eq, hmat_x_ecCorr, synIn, Prod.fst_add, Prod.snd_add, zero_add]
    f2_abel
  · refine mem_dual_of_hmat_mulVec ?_
    simp only [map_add, mulVec_add, ecCorr_eq, hmat_z_ecCorr, synIn, Prod.fst_add, Prod.snd_add, zero_add]
    f2_abel

/-! ### The fields of the code-specific checks -/

/-- **The rule of error correction does not see the flip of an element of the normalizer**
(the field `ec_shift` of `CSS.RChecks`). -/
theorem ec_shift : ∀ n ∈ Symp.dual code.toStabCode.hat, ∀ ρ,
    (gadgets data).ecTrack 0 ((gadgets data).ec.flipIn (extendInl n) 0 + ρ) =
      (gadgets data).ecTrack 0 ρ := by
  intro n hn ρ
  rw [ecTrack_zero, ecTrack_zero, map_add]
  change ecCorr (ruleEC.syn ((ecFrag 4 hn).flipIn (extendInl n) 0) + _) = _
  rw [ruleEC_syn_flipIn, synIn_eq_zero hn, zero_add]

/-- **ECCP of error correction of `Q_4` with one fault and no input error** (the field `ec_cp1`
of `CSS.RChecks`; Gottesman, Definition 10.18). -/
theorem ec_cp1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ ((gadgets data).ec.op l).support → ∃ g,
    Symp.weight g ≤ 1 ∧
      (gadgets data).ec.ecOut ((gadgets data).ecTrack 0) 0 (Pi.single l p) + g ∈
        code.toStabCode.hat := by
  intro l p hp hs
  rw [ecOut_eq, map_zero, zero_add, zero_add]
  exact ecFault_single l p hp hs

/-- **ECRP of error correction of `Q_4` with one fault** (the field `ec_rp1` of `CSS.RChecks`;
Gottesman, Definition 10.17), for every input error. -/
theorem ec_rp1 (e : Symp (Fin (blockLen 4)) F2) : ∀ l p, p ≠ 0 →
    Symp.support p ⊆ ((gadgets data).ec.op l).support →
    PassesFilter code.toStabCode.hat 1
      ((gadgets data).ec.ecOut ((gadgets data).ecTrack 0) e (Pi.single l p)) := by
  intro l p hp hs
  obtain ⟨g, hg, hm⟩ := ec_cp1 l p hp hs
  have h0 : PassesFilter code.toStabCode.hat 1
      ((gadgets data).ec.ecOut ((gadgets data).ecTrack 0) 0 (Pi.single l p)) :=
    ⟨g, hg, code.toStabCode.hat_le_dual hm⟩
  have h := h0.add_mem_dual (ecOut_add_ecOut_zero e (Pi.single l p))
  rwa [← add_assoc, add_comm ((gadgets data).ec.ecOut _ 0 _), add_assoc, add_self_symp,
    add_zero] at h

/-- **ECRP of error correction of `Q_4` without fault** (the field `ec_rp0` of `CSS.RChecks`;
Gottesman, Definition 10.17), for every input error. -/
theorem ec_rp0 (e : Symp (Fin (blockLen 4)) F2) :
    PassesFilter code.toStabCode.hat 0 ((gadgets data).ec.ecOut ((gadgets data).ecTrack 0) e 0) := by
  have h0 : (gadgets data).ec.ecOut ((gadgets data).ecTrack 0) 0 0 = 0 := by
    rw [ecOut_eq, map_zero, zero_add, Frag.flipIn_zero_zero, map_zero, map_zero, ecCorr_zero,
      Frag.outFrame_zero_zero, restrictInl_zero, add_zero, zero_add]
  have h := ecOut_add_ecOut_zero e 0
  rw [h0, add_zero] at h
  exact ⟨0, by simp, by rwa [add_zero]⟩

theorem rep1_hmat_of_hammingNorm_le_one {d : Fin 15 → F2} (hd : hammingNorm d ≤ 1) :
    rep1 (hmat *ᵥ d) = d := by
  rcases eq_zero_or_exists_eq_single_of_hammingNorm_le_one hd with rfl | ⟨j, b, rfl⟩
  · rw [mulVec_zero, rep1_zero]
  · exact rep1_single j b

/-- **ECCP of error correction of `Q_4` without fault** (the field `ec_cp0` of `CSS.RChecks`;
Gottesman, Definition 10.18): an input error of weight at most one is corrected exactly. -/
theorem ec_cp0 : ∀ f, Symp.weight f ≤ 1 → ∃ g, Symp.weight g ≤ 1 ∧
    (gadgets data).ec.ecOut ((gadgets data).ecTrack 0) f 0 + g ∈ code.toStabCode.hat := by
  intro f hf
  refine ⟨0, by simp, ?_⟩
  have hc : ecCorr (synIn f) = f := by
    refine Symp.ext_xz ?_ ?_
    · rw [ecCorr_eq, x_ecCorr]
      simp only [synIn, ↓reduceIte, repc_zero, add_zero]
      exact rep1_hmat_of_hammingNorm_le_one ((hammingNorm_x_le_weight f).trans hf)
    · rw [ecCorr_eq, z_ecCorr]
      simp only [synIn, ↓reduceIte, repc_zero, add_zero]
      have : synOf (0 : Fin 11 → F2) = 0 := rfl
      rw [this, add_zero]
      exact rep1_hmat_of_hammingNorm_le_one ((hammingNorm_z_le_weight f).trans hf)
  rw [ecOut_eq, Frag.flipIn_zero_zero, map_zero, add_zero, Frag.outFrame_zero_zero,
    restrictInl_zero, zero_add, hc, add_self_symp, add_zero]
  exact Submodule.zero_mem _

end FTQCLean.Tower.Hamming.Q15
