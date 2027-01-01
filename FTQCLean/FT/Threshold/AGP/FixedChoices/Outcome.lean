/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.Choices
import FTQCLean.FT.Threshold.AGP.FixedChoices.IsoDecode
import FTQCLean.FT.Threshold.AGP.FixedChoices.IsoRecord
import FTQCLean.FT.Threshold.AGP.ExRec.Level

/-!
# The outcome of the simulation of a circuit with selected attempts at fixed choices

Let `D` be a circuit with selected attempts whose choices do not depend on the tape
(`CSSTower.SelectCircuit.TapeFree`), and `ψ` faults of its simulation `FT(D)`. Its choices made on
the record decoded from `FT(D)` without tape are fixed choices `c`; with them `FT(D)` is the
simulation `FT(D^c)` of the circuit `D^c = D.fix c` without choices, sites relabelled. A run of
`D^c` with faults `G` whose records are the decoded records of `FT(D^c)` (as Procedure 14.1
produces) is then a run of `D` at the choices `c` at every tape, and the outcome distribution of
`D` with the faults `G` is that of `FT(D)` with the faults `ψ`
(`AGP.Compile.lawOf_outcome_of_fix`): at every tape the decoded record of `FT(D)` is a record of
`D` with the faults `G` on a shifted tape, so the encoded choices of `FT(D)` are the choices `c`
too, and the shift does not change the law of the uniform tape.

## Main statements

* `AGP.Compile.decR_eq_record`: the decoded record of `FT(C)` at a tape is a record of `C` with
  faults on a shifted tape.
* `AGP.Compile.record_eq_fix_of_fix`: the run of `D` with the faults `G` is at the choices `c` at
  every tape.
* `AGP.Compile.lawOf_outcome_of_fix`: `D` with the faults `G` and `FT(D)` with the faults `ψ` have
  one outcome distribution.
* `AGP.Compile.tapeFree_ftS`: the choices of `FT(D)` do not depend on the tape.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Lemma 14.5, Procedure 14.1, Theorem 14.6.
-/

open Finset

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit Choice Fault lawOf)

/-! ### The decoded record of a circuit at a tape -/

section Plain

variable {Out : Type} {C : CSSTower.Circuit Out}

/-- **The decoded record of `FT(C)` at a tape is a record of `C`**: with faults `G` of `C` whose
records without tape are the decoded records (`AGP.Compile.psDecR`), the decoded record of `FT(C)`
at the tape `ω` is the record of `C` with the faults `G` at the flips of the preparations plus the
decoded tape. -/
theorem decR_eq_record (hMD : C.IsMeasDestructive) {ψ : Site C.prog → Fault} {G : C.L → Fault}
    (hG : ∀ l, C.isMeasAt l = true → C.record G 0 l = psDecR C ψ l) (ω : Site C.prog → Bool) :
    decR C (fun _ => true) ψ ω = C.record G (prepFlip C ψ + tapeC C ω) := by
  funext l
  cases hm : C.isMeasAt l
  · rw [decR_of_isMeasAt ψ ω hm, CSSTower.Circuit.record_eq_false _ _ hm]
  · have h0 : ∀ w : (ft C fun _ => true).L → Bool, 0 + w = w := fun w => by
      funext a
      change false + w a = w a
      cases w a <;> rfl
    have h1 : decR C (fun _ => true) ψ ω l =
        decR C (fun _ => true) ψ 0 l + decR C (fun _ => true) 0 ω l :=
      (congrArg (fun t => decR C (fun _ => true) ψ t l) (h0 ω)).symm.trans
        (decR_add_tape_ft hMD ψ 0 ω l)
    have hz : decR C (fun _ => true) ψ (0 : Site C.prog → Bool) l =
        decR C (fun _ => true) ψ 0 l := rfl
    have e : C.record G (prepFlip C ψ) = C.record G 0 + C.record 0 (prepFlip C ψ) := by
      simpa using C.record_add_tape G 0 (prepFlip C ψ)
    rw [h1, decR_zero_ft hMD ω hm, C.record_add_tape, Pi.add_apply, e, Pi.add_apply, hG l hm,
      psDecR, res_flipVal, hz]
    generalize decR C (fun _ => true) ψ 0 l = a
    generalize C.record 0 (prepFlip C ψ) l = b
    generalize C.record 0 (tapeC C ω) l = d
    revert a b d
    decide

/-- **Any records at the measurements**: some faults of `C` give it, without tape, any records at
its measurements. -/
theorem exists_fault_record (b : C.L → Bool) :
    ∃ G : C.L → Fault, ∀ l, C.isMeasAt l = true → C.record G 0 l = b l := by
  obtain ⟨G, -, hG⟩ := exists_fault_of_real (C := C) (B := univ)
    ⟨((dagRec C).ideal, b), fun _ hk => absurd (mem_univ _) hk, fun _ hj => absurd (mem_univ _) hj⟩
  exact ⟨G, hG⟩

end Plain

/-! ### Choices free of the tape -/

section Choices

variable {Out : Type} {D : SelectCircuit Out} (hS : D.IsSwitched) (hG : D.ChoiceGap)
  (hCB : D.ChecksBefore) (hT : D.TapeFree)

include hS hG hCB hT in
/-- **The choices of `D` with the faults `G` are the choices `c` at every tape** when `D^c` with
the faults `G` makes them at one tape, and the choices of `D` do not depend on the tape. -/
theorem choice_record_of_fix {c : Choice D.Q D.L} {G : D.L → Fault} {τ₀ : D.L → Bool}
    (h : ∀ x ∈ D.prog, ∀ g ∈ D.sel x.1, g.choice ((D.fix c).record G τ₀) = c g)
    (τ : D.L → Bool) : ∀ x ∈ D.prog, ∀ g ∈ D.sel x.1, g.choice (D.record G τ) = c g := by
  have hc : ∀ x ∈ D.prog, ∀ g ∈ D.sel x.1, g.choice (D.recordWith c G τ₀) = c g := by
    intro x hx g hg
    rw [SelectCircuit.recordWith_eq_fix D c (SelectCircuit.moveShape hS hG)]
    exact h x hx g hg
  have h0 : D.record G τ₀ = D.recordWith c G τ₀ := by
    unfold SelectCircuit.record SelectCircuit.recordWith
    rw [SelectCircuit.run_eq_runWith_of_choice D hCB c G τ₀ hc]
  intro x hx g hg
  rw [hT G τ x hx g hg, ← hT G τ₀ x hx g hg, h0]
  exact hc x hx g hg

include hS hG hCB hT in
/-- **The run of `D` with the faults `G` is the run of `D^c`** at every tape, when `D^c` with the
faults `G` makes the choices `c` at one tape. -/
theorem record_eq_fix_of_fix {c : Choice D.Q D.L} {G : D.L → Fault} {τ₀ : D.L → Bool}
    (h : ∀ x ∈ D.prog, ∀ g ∈ D.sel x.1, g.choice ((D.fix c).record G τ₀) = c g)
    (τ : D.L → Bool) : D.record G τ = (D.fix c).record G τ := by
  have e : D.run G τ = D.runWith c G τ := by
    rw [SelectCircuit.run_eq_runWith D hCB G τ]
    exact SelectCircuit.runWith_congr D
      (fun x hx g hg => choice_record_of_fix hS hG hCB hT h τ x hx g hg) G τ
  unfold SelectCircuit.record
  rw [e]
  exact SelectCircuit.recordWith_eq_fix D c (SelectCircuit.moveShape hS hG) G τ

end Choices

/-! ### The outcome of `FT(D)` -/

section Outcome

variable {Out : Type} {D : SelectCircuit Out} (hS : D.IsSwitched) (hG : D.ChoiceGap)
  (hML : D.MeasLast) (hCB : D.ChecksBefore) (hT : D.TapeFree)

/-- **The decoded record of `FT(D)` at the encoded choices** is the decoded record of `FT(D^c)`,
faults and tape moved along the sites. -/
theorem decRSWith_recordWith {c : Choice D.Q D.L} {c' : Choice (FQ D.prog) (Site D.prog)}
    (hc : EncCompat c (fun _ => true) c') (ψ : Site D.prog → Fault) (ω : Site D.prog → Bool) :
    decRSWith D.prog D.sel D.basis c ((ftS D fun _ => true).recordWith c' ψ ω) =
      decR (D.fix c) (fun _ => true) (ψ ∘ (fixSiteEquiv c hS hG).symm)
        (ω ∘ (fixSiteEquiv c hS hG).symm) := by
  have e : (fun s' => (ftS D fun _ => true).recordWith c' ψ ω ((fixSiteEquiv c hS hG).symm s')) =
      (ft (D.fix c) fun _ => true).record (ψ ∘ (fixSiteEquiv c hS hG).symm)
        (ω ∘ (fixSiteEquiv c hS hG).symm) := by
    funext s'
    have h := recordWith_ftS hS hG (fun _ => true) hc ψ ω ((fixSiteEquiv c hS hG).symm s')
    rw [Equiv.apply_symm_apply] at h
    exact h
  refine (decRSWith_eq c hS hG _).trans ?_
  exact congrArg (fun r : Site (D.fix c).prog → Bool =>
    regOf D.basis (track (D.fix c).prog .X D.basis r) (track (D.fix c).prog .Z D.basis r)) e

include hML hCB hT in
/-- **At fixed choices `FT(D)` is `FT(D^c)` at every tape**: when `c` are the choices of `D` on
the record decoded from `FT(D)` without tape, and `D^c` with the faults `G` has the decoded records
of `FT(D^c)`, the run of `D` with the faults `G` is that of `D^c` at every tape, and the outcome of
`FT(D)` at every tape is that of `FT(D^c)`; the choices of `FT(D)` are those without tape. -/
theorem outcome_ftS_of_fix (ψ : Site D.prog → Fault) {c : Choice D.Q D.L}
    (hc : c = D.choicesOn (decRS D.prog D.sel D.basis ((ftS D fun _ => true).record ψ 0)))
    {G : D.L → Fault}
    (hGr : ∀ l, (D.fix c).isMeasAt l = true →
      (D.fix c).record G 0 l = psDecR (D.fix c) (ψ ∘ (fixSiteEquiv c hS hG).symm) l) :
    (∀ τ, D.record G τ = (D.fix c).record G τ) ∧
      (∀ ω, (ftS D fun _ => true).outcome ψ ω = (ft (D.fix c) fun _ => true).outcome
        (ψ ∘ (fixSiteEquiv c hS hG).symm) (ω ∘ (fixSiteEquiv c hS hG).symm)) ∧
      ∀ ω, ∀ x ∈ (ftS D fun _ => true).prog, ∀ g ∈ (ftS D fun _ => true).sel x.1,
        g.choice ((ftS D fun _ => true).record ψ ω) =
          g.choice ((ftS D fun _ => true).record ψ 0) := by
  obtain ⟨c', hc'def⟩ : ∃ c', c' = (ftS D fun _ => true).choicesOn
      ((ftS D fun _ => true).record ψ 0) := ⟨_, rfl⟩
  have hc' : EncCompat c (fun _ => true) c' := by
    have h := encCompat_choicesOn (fun _ => true) hCB ((ftS D fun _ => true).record ψ 0)
    subst hc hc'def
    exact h
  have hMD := SelectCircuit.isMeasDestructive_fix c hS hG hML
  have hrec := decR_eq_record hMD hGr
  have hdec := decRSWith_recordWith hS hG hc' ψ
  have hr₀ : (ftS D fun _ => true).record ψ 0 = (ftS D fun _ => true).recordWith c' ψ 0 := by
    subst hc'def
    exact congrArg (ftS D fun _ => true).recOf
      ((ftS D fun _ => true).run_eq_runWith (checksBefore_ftS D _) ψ 0)
  have hd₀ : decRS D.prog D.sel D.basis ((ftS D fun _ => true).record ψ 0) =
      decR (D.fix c) (fun _ => true) (ψ ∘ (fixSiteEquiv c hS hG).symm) 0 :=
    (decRS_eq_decRSWith_self hCB _).trans
      ((congrArg₂ (decRSWith D.prog D.sel D.basis) hc.symm hr₀).trans (hdec 0))
  have hch : ∀ x ∈ D.prog, ∀ g ∈ D.sel x.1, g.choice ((D.fix c).record G
      (prepFlip (D.fix c) (ψ ∘ (fixSiteEquiv c hS hG).symm) + tapeC (D.fix c) 0)) = c g := by
    intro x hx g hg
    have e : (D.fix c).record G
        (prepFlip (D.fix c) (ψ ∘ (fixSiteEquiv c hS hG).symm) + tapeC (D.fix c) 0) =
        decRS D.prog D.sel D.basis ((ftS D fun _ => true).record ψ 0) :=
      (hrec 0).symm.trans hd₀.symm
    rw [e]
    exact (congrFun hc g).symm
  have hrun := record_eq_fix_of_fix hS hG hCB hT hch
  have hchτ := choice_record_of_fix hS hG hCB hT hch
  have hω : ∀ ω, decRS D.prog D.sel D.basis ((ftS D fun _ => true).recordWith c' ψ ω) =
      decR (D.fix c) (fun _ => true) (ψ ∘ (fixSiteEquiv c hS hG).symm)
        (ω ∘ (fixSiteEquiv c hS hG).symm) := by
    intro ω
    refine (decRS_eq_decRSWith hCB c _ fun x hx g hg => ?_).trans (hdec ω)
    exact (congrArg g.choice ((hdec ω).trans ((hrec _).trans (hrun _).symm))).trans
      (hchτ _ x hx g hg)
  have hcho : ∀ ω, ∀ x ∈ (ftS D fun _ => true).prog, ∀ g ∈ (ftS D fun _ => true).sel x.1,
      g.choice ((ftS D fun _ => true).recordWith c' ψ ω) = c' g := by
    intro ω x _ g hg
    obtain ⟨y, hy, g₀, hg₀, rfl⟩ := mem_ftSel.mp hg
    refine Fin.ext ((choice_encSel (fun _ => true) hCB hy.1 hg₀ _).trans ?_)
    exact (congrArg Fin.val ((congrArg g₀.choice ((hω ω).trans ((hrec _).trans
      (hrun _).symm))).trans (hchτ _ y hy.1 g₀ hg₀))).trans (hc' y hy.1 g₀ hg₀).symm
  have hrunS : ∀ ω, (ftS D fun _ => true).record ψ ω =
      (ftS D fun _ => true).recordWith c' ψ ω := fun ω =>
    congrArg (ftS D fun _ => true).recOf ((ftS D fun _ => true).run_eq_runWith_of_choice
      (checksBefore_ftS D _) c' ψ ω (hcho ω))
  refine ⟨hrun, fun ω => ?_, fun ω x hx g hg => ?_⟩
  swap
  · rw [hrunS ω, hrunS 0, hcho ω x hx g hg, hcho 0 x hx g hg]
  have h1 : (ftS D fun _ => true).outcome ψ ω = D.readout (decR (D.fix c) (fun _ => true)
      (ψ ∘ (fixSiteEquiv c hS hG).symm) (ω ∘ (fixSiteEquiv c hS hG).symm)) := by
    change D.readout (decRS D.prog D.sel D.basis ((ftS D fun _ => true).record ψ ω)) = _
    rw [hrunS ω]
    exact congrArg D.readout (hω ω)
  refine h1.trans (Eq.trans ?_ (outcome_ft (C := D.fix c) (zf := fun _ => true)
    (F := ψ ∘ (fixSiteEquiv c hS hG).symm) (ω := ω ∘ (fixSiteEquiv c hS hG).symm)).symm)
  change D.readout _ = D.readout _
  congr 1
  funext l
  cases hm : (D.fix c).isMeasAt l
  · exact decR_of_isMeasAt _ _ hm
  · rfl

include hML hCB hT in
/-- **`D` with the faults `G` and `FT(D)` with the faults `ψ` have one outcome distribution**,
when `c` are the choices of `D` on the record decoded from `FT(D)` without tape and `D^c` with the
faults `G` has the decoded records of `FT(D^c)` (P. Aliferis, D. Gottesman and J. Preskill, §8.3;
Gottesman, Lemma 14.5). -/
theorem lawOf_outcome_of_fix [DecidableEq Out] (ψ : Site D.prog → Fault)
    {c : Choice D.Q D.L}
    (hc : c = D.choicesOn (decRS D.prog D.sel D.basis ((ftS D fun _ => true).record ψ 0)))
    {G : D.L → Fault}
    (hGr : ∀ l, (D.fix c).isMeasAt l = true →
      (D.fix c).record G 0 l = psDecR (D.fix c) (ψ ∘ (fixSiteEquiv c hS hG).symm) l) :
    lawOf (D.outcome G) = lawOf ((ftS D fun _ => true).outcome ψ) := by
  obtain ⟨hrun, hout, -⟩ := outcome_ftS_of_fix hS hG hML hCB hT ψ hc hGr
  have h1 : D.outcome G = (D.fix c).outcome G := by
    funext τ
    change D.readout (D.record G τ) = D.readout ((D.fix c).record G τ)
    rw [hrun τ]
  let π : (Site D.prog → Bool) →+ (Site (D.fix c).prog → Bool) :=
    { toFun := fun ω => ω ∘ (fixSiteEquiv c hS hG).symm
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hπ : Function.Surjective π := fun ω =>
    ⟨ω ∘ fixSiteEquiv c hS hG, funext fun s => by
      change ω (fixSiteEquiv c hS hG ((fixSiteEquiv c hS hG).symm s)) = ω s
      rw [Equiv.apply_symm_apply]⟩
  calc lawOf (D.outcome G) = lawOf ((D.fix c).outcome G) := congrArg lawOf h1
    _ = lawOf ((ft (D.fix c) fun _ => true).outcome (ψ ∘ (fixSiteEquiv c hS hG).symm)) :=
        lawOf_outcome_of_record (SelectCircuit.isMeasDestructive_fix c hS hG hML) hGr
    _ = lawOf (fun ω' => (ft (D.fix c) fun _ => true).outcome (ψ ∘ (fixSiteEquiv c hS hG).symm)
          (π ω' + (0 : Site (D.fix c).prog → Bool))) :=
        (CSSTower.lawOf_comp_add π hπ 0 _).symm
    _ = lawOf ((ftS D fun _ => true).outcome ψ) := congrArg lawOf (funext fun ω => by
        rw [add_zero]
        exact (hout ω).symm)

include hS hG hML hCB hT in
/-- **The choices of `FT(D)` do not depend on the tape** when those of `D` do not
(P. Aliferis, D. Gottesman and J. Preskill, §8.3). -/
theorem tapeFree_ftS : (ftS D fun _ => true).TapeFree := by
  intro ψ ω x hx g hg
  obtain ⟨c, hc⟩ : ∃ c : Choice D.Q D.L,
      c = D.choicesOn (decRS D.prog D.sel D.basis ((ftS D fun _ => true).record ψ 0)) :=
    ⟨_, rfl⟩
  obtain ⟨G, hGr⟩ := exists_fault_record (C := D.fix c)
    (psDecR (D.fix c) (ψ ∘ (fixSiteEquiv c hS hG).symm))
  exact (outcome_ftS_of_fix hS hG hML hCB hT ψ hc hGr).2.2 ω x hx g hg

end Outcome

end Compile

end AGP
