/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.Outcome
import FTQCLean.FT.Threshold.AGP.FixedChoices.Count
import FTQCLean.FT.Threshold.AGP.FixedChoices.Acc

/-!
# One level of the threshold theorem for a circuit with selected attempts

Let `D` be a circuit with selected attempts of the shape of the tower
(`CSSTower.SelectCircuit.IsShaped`) whose choices do not depend on the tape. Its simulation
`FT(D)` with `M + 1 ≥ 3` attempts per verified ancilla reduces adversarial local stochastic noise
of rate `q ≤ 1 / 38925` to adversarial local stochastic noise of rate `38 925 q²` on `D`
(`AGP.Compile.levelReduces_ftN_sel`; P. Aliferis, D. Gottesman and J. Preskill, §8.3).

The proof fixes, for every realization, the choices `c` that `D` makes on the record decoded from
`FT(D)`. The decoded semantics of the simulation of `D^c = D.fix c` with verified ancillas
(`AGP.Compile.psftFix`), read on the wiring of the switches along the bijection of links
(`AGP.Compile.psftSel`), have the malignant sets `AGP.Compile.malU`, which do not depend on `c`.
Procedure 14.1 on this wiring therefore marks bad locations independent of `c`
(`AGP.Compile.levelReductionSel`), a realization of `D^c` with faults on them has the decoded
records, and `D` with these faults has the outcome distribution of `FT(D)`
(`AGP.Compile.lawOf_outcome_of_fix`). The enumerator of the malignant sets is at most
`38 925 q²` (`AGP.Compile.enumerator_malU_le`).

## Main definitions

* `AGP.Compile.psftSel`: the decoded semantics at fixed choices on the wiring of the switches.
* `AGP.Compile.ftLawS`: the simulation `FT(D)` with attempts, on the locations of its attempts.
* `AGP.Compile.levelReductionSel`: the level reduction from `FT(D)` with attempts to `D`.

## Main statements

* `AGP.Compile.levelReduces_ftN_sel`: **one level of the threshold theorem for a circuit with
  selected attempts**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Lemma 14.5, Procedure 14.1, Theorem 14.6 and eq. (14.33).
-/

open Finset

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit Choice Fault lawOf isProbDist_lawOf)

/-! ### The decoded semantics at fixed choices on the wiring of the switches -/

section Transport

variable {Out : Type} {D : SelectCircuit Out} (c : Choice D.Q D.L) (hS : D.IsSwitched)
  (hG : D.ChoiceGap)

/-- **A location of `D` at fixed choices reads only links entering it on the wiring of the
switches, or is idle**: a location that is not a placeholder reads at fixed choices links that
enter it on the wiring of the switches; a placeholder puts nothing on a link and its decoded record
is its fixed record. -/
theorem fixIn_or_idle (j : D.L) :
    (∀ k' : (D.fix c).Link, (D.fix c).wiring.cons k' = j →
        D.wiringS.cons ((SelectCircuit.fixLink c hS hG).symm k') = j) ∨
      ((∀ k : D.Link, D.wiringS.prod k ≠ j) ∧
        ∀ (ψ : Site (D.fix c).prog → Fault) (x : (D.fix c).Link → Bool × Bool),
          psDecR (D.fix c) ψ j = (dagRec (D.fix c)).res j x) := by
  cases hj : D.isPlaceholder j
  · exact Or.inl fun k' hk' => SelectCircuit.consS_symm_fixLink c hS hG hj k' hk'
  · obtain ⟨hm, hk⟩ := SelectCircuit.idle_fix c hS hG hj
    have h0 : ∀ y, ((D.fix c).dagAt 0).res j y = false := fun y =>
      res_dagWith_of_isMeasAt 0 hm y
    refine Or.inr ⟨fun k => SelectCircuit.prod_ne_of_isPlaceholder hS hj k, fun ψ x => ?_⟩
    exact ((correct_psDec_of_idle ⟨hm, hk⟩ (fun _ => false) ψ).2.trans (h0 _)).trans (h0 x).symm

/-- Every location of `D^c` reads, on the wiring of the switches, only links entering it, or puts
nothing on a link and has a fixed record. -/
theorem admissible_fix :
    (dagRec (D.fix c)).Admissible D.wiringS (SelectCircuit.fixLink c hS hG) := fun j =>
  (fixIn_or_idle c hS hG j).imp id fun h =>
    ⟨h.1, fun x x' => (h.2 0 x).symm.trans (h.2 0 x')⟩

variable (hU : D.AttemptsUsed) (hPO : D.PrepInitOrSlot) (hMP : D.MeasFinalOrPlaceholder)
  (hML : D.MeasLast)

/-- **The decoded semantics of `D` at the fixed choices `c`, on the wiring of the switches**: the
simulation of `D^c` with verified ancillas (`AGP.Compile.psftFix`) read along the bijection of
links, with the acceptance of `FT(D)` and the malignant sets `AGP.Compile.malU` of `D`
(P. Aliferis, D. Gottesman and J. Preskill, §8.3). -/
noncomputable def psftSel :
    PSDag.PSFT D.wiringS ecAnc (gadAnc D.prog)
      ((dagRec (D.fix c)).transport D.wiringS (SelectCircuit.fixLink c hS hG) fun _ => rfl)
      Fault :=
  (psftFix c hS hG hU hPO hMP hML).transport ecAnc (fun _ => rfl)
    (accS D.prog D.basis fun _ => true) (acc_fix c hS hG) (malU hS hG hU hPO hMP hML)
    (empty_notMem_malU hS hG hU hPO hMP hML)
    (fun _ _ hM => map_mem_malU c hS hG hU hPO hMP hML hM) (fixIn_or_idle c hS hG)

end Transport

/-! ### The level reduction -/

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out] {D : SelectCircuit Out}

variable (D) in
/-- **The simulation `FT(D)` with `M + 1` attempts per ancilla, on the locations of its
attempts**: a realization is a fault at every location of an attempt, and its outcome
distribution is that of `FT(D)` with one attempt per ancilla at the faults of the attempts used,
the first accepted attempt of every ancilla, else its last one (P. Aliferis, D. Gottesman and
J. Preskill, §8.3). -/
noncomputable def ftLawS (M : ℕ) : NoisyCircuit (SiteN D.prog M) Out where
  Real Φ := {φ : SiteN D.prog M → Fault // ∀ s ∉ Φ, φ s = 0}
  out φ := lawOf ((ftS D fun _ => true).outcome
    (PSWiring.Acc.pull φ.val ((accS D.prog D.basis fun _ => true).used φ.val)))
  ideal := lawOf ((ftS D fun _ => true).outcome 0)
  isProbDist_out _ := isProbDist_lawOf _
  isProbDist_ideal := isProbDist_lawOf _
  out_empty φ := by
    have h0 : φ.val = 0 := funext fun s => φ.property s (notMem_empty _)
    have hp : PSWiring.Acc.pull φ.val ((accS D.prog D.basis fun _ => true).used φ.val) = 0 := by
      funext s
      change φ.val _ = 0
      rw [h0]
      rfl
    simp only [hp]
    rfl

section Fixed

variable (hS : D.IsSwitched) (hG : D.ChoiceGap) (hU : D.AttemptsUsed) (hPO : D.PrepInitOrSlot)
  (hMP : D.MeasFinalOrPlaceholder) (hML : D.MeasLast) (hCB : D.ChecksBefore) (hT : D.TapeFree)

/-- **Lemma 14.5 and Procedure 14.1 for the simulation `FT(D)` of a circuit with selected
attempts**: the bad locations of `D` and the malignant sets are those of the decoded semantics on
the wiring of the switches, which do not depend on the fixed choices; a realization of `FT(D)` on
a fault path has the outcome distribution of a run of `D` with faults on its bad locations. -/
noncomputable def levelReductionSel (M : ℕ) : LevelReduction (ftLawS D M) D.noisy where
  bad := ((psftSel (fun _ => 0) hS hG hU hPO hMP hML).levelReduction (M + 1)).bad
  malignant := ((psftSel (fun _ => 0) hS hG hU hPO hMP hML).levelReduction (M + 1)).malignant
  sim {Φ} φ := by
    set ψ : Site D.prog → Fault :=
      PSWiring.Acc.pull φ.val ((accS D.prog D.basis fun _ => true).used φ.val) with hψ
    obtain ⟨c, hc⟩ : ∃ c : Choice D.Q D.L,
        c = D.choicesOn (decRS D.prog D.sel D.basis ((ftS D fun _ => true).record ψ 0)) :=
      ⟨_, rfl⟩
    obtain ⟨r', hr'⟩ :=
      ((psftSel c hS hG hU hPO hMP hML).levelReduction (M + 1)).sim (Φ := Φ) φ
    change pointDistOn (fun l => (D.fix c).isMeasAt l && r'.val.2 l) =
      pointDistOn (fun l => (D.fix c).isMeasAt l &&
        psDecR (D.fix c) (ψ ∘ (fixSiteEquiv c hS hG).symm) l) at hr'
    have e := eq_of_dirac_eq hr'
    obtain ⟨G, hG0, hGr⟩ := exists_fault_of_real
      ((dagRec (D.fix c)).realOfTransport (fun _ => rfl) (admissible_fix c hS hG) r')
    refine ⟨⟨G, hG0⟩, ?_⟩
    change lawOf (D.outcome G) = lawOf ((ftS D fun _ => true).outcome ψ)
    refine lawOf_outcome_of_fix hS hG hML hCB hT ψ hc fun l hm => ?_
    have el := congrFun e l
    simp only [hm, Bool.true_and] at el
    exact (hGr l hm).trans el
  exists_disjoint_witness :=
    ((psftSel (fun _ => 0) hS hG hU hPO hMP hML).levelReduction (M + 1)).exists_disjoint_witness

include hS hG hU hPO hMP hML hCB hT in
/-- **One level for `FT(D)` with attempts, on the locations of its attempts**: noise of rate
`q ≤ 1 / 38925` reduces to noise of rate `38 925 q²` on `D` with at least `3` attempts per
ancilla (Gottesman, Theorem 14.6 and eq. (14.33)). -/
theorem levelReduces_ftLawS (hCN : D.ChoicesN 2) {M : ℕ} (hM : 2 ≤ M) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 38925) (I : Type*) [Fintype I] :
    LevelReduces I (ftLawS D M) D.noisy q (38925 * q ^ 2) :=
  (levelReductionSel hS hG hU hPO hMP hML hCB hT M).levelReduces fun j =>
    enumerator_malU_le hS hG hU hPO hMP hML hCN hM hq0 hq j

end Fixed

/-- **One level of the threshold theorem for a circuit with selected attempts** (Gottesman,
Theorem 14.6 with eq. (14.33); P. Aliferis, D. Gottesman and J. Preskill, §8.3): adversarial
local stochastic noise of rate `q ≤ 1 / 38925` on `FT(D)` with `M + 1 ≥ 3` attempts per verified
ancilla has the outcome distribution of adversarial local stochastic noise of rate `38 925 q²` on
`D`, with the same hidden variable, when `D` has the shape of the tower and its choices do not
depend on the tape. -/
theorem levelReduces_ftN_sel (hD : D.IsShaped 2) (hT : D.TapeFree) {M : ℕ} (hM : 2 ≤ M)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 38925) (I : Type*) [Fintype I] :
    LevelReduces I (ftN D (fun _ => true) M).noisy D.noisy q (38925 * q ^ 2) := by
  obtain ⟨hS, hCB, hG, hU, hPO, hMP, hML, hCN⟩ := hD
  intro ν hν
  let res : ∀ {Φ : Finset (ftN D (fun _ => true) M).L},
      (ftN D (fun _ => true) M).noisy.Real Φ → (ftLawS D M).Real Φ.toLeft := fun {_} F =>
    ⟨fun s => F.val (Sum.inl s), fun s hs => F.property (Sum.inl s) fun h =>
      hs (Finset.mem_toLeft.mpr h)⟩
  have hres : ∀ {Φ : Finset (ftN D (fun _ => true) M).L}
      (F : (ftN D (fun _ => true) M).noisy.Real Φ),
      (ftLawS D M).out (res F) = (ftN D (fun _ => true) M).noisy.out F := by
    intro Φ F
    rw [noisy_out_ftN]
    rfl
  obtain ⟨ν', h1, h2⟩ := levelReduces_ftLawS hS hG hU hPO hMP hML hCB hT hCN hM hq0 hq I
    (ν.toLeft res) fun a => (AdvNoise.rate_toLeft res ν a).trans_le (hν _)
  exact ⟨ν', h1.trans (AdvNoise.out_toLeft res hres ν), h2⟩

end Level

end Compile

end AGP
