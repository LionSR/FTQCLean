/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.BaconShor.BaconShor5Causal
import FTQCLean.FT.Tower.CSS.Inputs.AdaptiveFault

/-!
# The physical law of a level under causal faults, and input errors as faults at the first waits

The levels of the universal tower with injected magic states (`BS5Inj.JLevel`) have noisy circuits
with causal faults (`BS5Causal.cnoisyJ`), whose realizations contain the condition that the outcome
law `BS5Tower.ULevel.lawG` is a probability distribution. This file proves that the condition always
holds: the law under causal faults is the Born law of a controller that decodes in time order and of
an adversary that chooses Pauli faults from the earlier outcomes
(`CSSInput.isProbDist_causalFault`).
It also shows that a Pauli error on the input of a register qubit is a fault at the first wait of
this qubit, so that an input state given in the phase-point expansion enters a circuit through
faults of its first waits.

## Main statements

* `BS5Causal.isProbDist_lawG`: **the law of causal faults is a probability distribution.**
* `BS5Causal.bornLawI_eq_lawOf`: the Born law on an input as a combination of laws of the two-bit
  model.
* `BS5Causal.startF`, `BS5Causal.grecord_startF`: **the start bits as faults at the first waits.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.4, 14.2 and 15.5.
-/

open Finset

namespace BS5Causal

open CSSTower BS5Tower BS5Inj CSSInput

/-! ### The law of causal faults -/

section Law

variable {Out : Type} {A : UCirc Out} {X : JLevel A} [DecidableEq Out]

/-- **The law of faults that depend on the logical record**: the physical record `ρ` has its Born
probability with the bases and the faults chosen on the decoded logical record. -/
theorem lawG_eq (hg : UGood A X.lv) (G : (A.C.L → Bool) → X.lv.B.L → Fault) (x : Out) :
    X.lv.lawG G x = ∑ ρ, if A.C.readout (X.lv.dec ρ) = x then
      recDistI (X.lv.slice (X.lv.dec ρ)) X.lv.inp (G (X.lv.dec ρ)) ρ else 0 := by
  have e : ∀ κ, (if A.C.readout κ = x then bornLawI (X.lv.slice κ) X.lv.inp (G κ) κ else 0) =
      ∑ ρ, if κ = X.lv.dec ρ then
        (if A.C.readout κ = x then recDistI (X.lv.slice κ) X.lv.inp (G κ) ρ else 0) else 0 := by
    intro κ
    unfold bornLawI
    split_ifs with hx
    · refine sum_congr rfl fun ρ _ => ?_
      by_cases hk : κ = X.lv.dec ρ
      · have h1 : X.lv.roK κ ρ = κ := (ULevel.roK_eq_iff hg ρ κ).mpr hk
        rw [ite_eq_left h1, ite_eq_left hk]
      · have h1 : ¬X.lv.roK κ ρ = κ := fun h => hk ((ULevel.roK_eq_iff hg ρ κ).mp h)
        rw [ite_eq_right h1, ite_eq_right hk]
    · simp
  rw [ULevel.lawG, sum_congr rfl fun κ _ => e κ, sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [sum_ite_eq' univ (X.lv.dec ρ), ite_eq_left (mem_univ _)]

/-- **The law of causal faults is a probability distribution.** -/
theorem isProbDist_lawG [Fintype Out] (hg : UGood A X.lv) {G : (A.C.L → Bool) → X.lv.B.L → Fault}
    (hG : CausalG X G) : IsProbDist (X.lv.lawG G) := by
  have hc : CausalF X.lv.B (fun ρ => X.lv.basK (X.lv.dec ρ)) (fun ρ => G (X.lv.dec ρ))
      fun s => A.rk (X.lv.own s) :=
    { ULevel.causal_dec hg with
      fault := fun _ _ s h => hG _ _ s fun i hi => ULevel.dec_congr hg i fun t ht =>
        h t (lt_of_le_of_lt ht hi) }
  have hp := isProbDist_causalFault hc hg.inp
  refine ⟨fun x => ?_, ?_⟩
  · rw [lawG_eq hg]
    refine sum_nonneg fun ρ _ => ?_
    split_ifs
    · exact hp.nonneg ρ
    · exact le_rfl
  · rw [sum_congr rfl fun x _ => lawG_eq hg G x, sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    exact hp.sum_eq_one

/-- **The Born law on an input** is the combination, with the coefficients of the phase-point
expansion of the input, of the laws of the outcome of the two-bit model from the points. -/
theorem bornLawI_eq_lawOf (C : Circuit Out) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (F : C.L → Fault) (x : Out) :
    bornLawI C ρ F x = (∑ x₀ : C.Q → Bool, ∑ z₀ : C.Q → Bool, ppCoef ρ x₀ z₀ *
      (lawOf (fun ω => C.readout (grecord C x₀ z₀ F ω)) x : ℂ)).re := by
  rw [bornLawI_eq_wtr]
  conv_lhs => rw [← sum_ppCoef_smul ρ]
  congr 1
  rw [wtr_finsum]
  refine sum_congr rfl fun x₀ _ => ?_
  rw [wtr_sum]
  refine sum_congr rfl fun z₀ _ => congrArg _ ?_
  rw [wtr_ppoB, lawOf_eq_avg]

end Law

/-! ### Start bits as faults at the first waits -/

section Start

variable {Out : Type} (C : Circuit Out) (R : Finset C.Q) (wl : C.Q → C.L)

/-- **The faults at the first waits** of the register that carry the start bits `(x, z)`. -/
def startF (x z : C.Q → Bool) (l : C.L) : Fault :=
  (((∑ r ∈ R, if wl r = l then x r else 0, 0), 0), ((∑ r ∈ R, if wl r = l then z r else 0, 0), 0))

variable {C R wl}

/-- A start bit of one register qubit is a fault at its first wait. -/
theorem run_start_wait (hok : InjOK C R wl) (β : C.L → Bool) {r : C.Q} (hr : r ∈ R) (b : Bool) :
    run β C.prog 0 0 ⟨fun q => if q = r then b else 0, 0⟩ =
      run β C.prog (fun l => ((if wl r = l then b else 0, 0), 0)) 0 0 := by
  obtain ⟨pre, post, h, hpre⟩ := hok.wait r hr
  have hn := C.nodup
  rw [h, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn
  have h1 : ∀ x ∈ pre, wl r ≠ x.1 := fun x hx he =>
    hn.2.2 x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩) (wl r) List.mem_cons_self he.symm
  have h2 : ∀ x ∈ post, wl r ≠ x.1 := fun x hx he =>
    hn.2.1.1 (he ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
  have h3 : run β pre 0 0 ⟨fun q => if q = r then b else 0, 0⟩ =
      ⟨fun q => if q = r then b else 0, 0⟩ :=
    run_frame_notMem β pre _ fun x hx q hq => ite_eq_right fun he : q = r => hpre x hx (he ▸ hq)
  rw [h, run_append, run_append, run_cons, run_cons, h3,
    run_congr (P := pre) (F' := 0) (ω' := 0) (β' := β) fun x hx => ⟨rfl, by
      rw [ite_eq_right (h1 x hx)]
      rfl, rfl⟩, run_zero]
  rw [run_congr (P := post) (F := fun l => ((if wl r = l then b else 0, 0), 0)) (F' := 0) (ω' := 0)
    (β' := β) fun x hx => ⟨rfl, by
      rw [ite_eq_right (h2 x hx)]
      rfl, rfl⟩]
  refine congrArg (run β post 0 0) ?_
  ext q
  · by_cases hq : q = r
    · subst hq
      simp [step]
    · simp [step, hq]
  · rfl

/-- The record is additive in the faults and the tape. -/
theorem record_add (F F' : C.L → Fault) (ω ω' : C.L → Bool) :
    C.record (F + F') (ω + ω') = C.record F ω + C.record F' ω' := by
  have h1 : ∀ (β : C.L → Bool) (G G' : C.L → PF), (run β C.prog (G + G') (ω + ω') 0).r =
      (run β C.prog G ω 0).r + (run β C.prog G' ω' 0).r := fun β G G' =>
    congrArg PSt.r ((congrArg (run β C.prog (G + G') (ω + ω')) (by ext <;> simp)).trans
      (run_add β C.prog G G' ω ω' 0 0))
  funext l
  simp only [Circuit.record, Circuit.xRun, Circuit.zRun, Pi.add_apply]
  split_ifs
  · exact congrFun (h1 _ (fun l => (F l).2) fun l => (F' l).2) l
  · exact congrFun (h1 _ (fun l => (F l).1) fun l => (F' l).1) l

/-- **The start bits of the register are faults at its first waits.** -/
theorem grecord_startF (hok : InjOK C R wl) (x z : C.Q → Bool) (F : C.L → Fault)
    (ω : C.L → Bool) : grecord C x z F ω = C.record (F + startF C R wl x z) ω := by
  have h0 : ∀ (x : C.Q → Bool), ∀ r ∈ R, x r = (∑ r ∈ R, fun q => if q = r then x r else 0) r := by
    intro x r hr
    rw [Finset.sum_apply, sum_ite_eq R r, ite_eq_left hr]
  have h1 := fun (β : C.L → Bool) (x : C.Q → Bool) => run_sum β C.prog R
    (fun r l => ((if wl r = l then x r else 0, 0), 0)) (fun r q => if q = r then x r else 0)
      fun r hr => run_start_wait hok β hr (x r)
  have h2 : ∀ (x : C.Q → Bool), (∑ r ∈ R, fun l => (((if wl r = l then x r else 0, 0), 0) : PF)) =
      fun l => ((∑ r ∈ R, if wl r = l then x r else 0, 0), 0) := fun x => by
    funext l
    rw [Finset.sum_apply]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · rw [Prod.fst_sum, Prod.fst_sum]
    · rw [Prod.fst_sum, Prod.snd_sum]
      exact sum_const_zero
    · rw [Prod.snd_sum]
      exact sum_const_zero
  rw [grecord_split, grecord_fresh C R hok 0 0 (h0 x) (h0 z)]
  have h3 : C.record (F + startF C R wl x z) ω = C.record F ω + C.record (startF C R wl x z) 0 := by
    have := record_add F (startF C R wl x z) ω 0
    rwa [add_zero] at this
  rw [h3]
  refine congrArg (C.record F ω + ·) (funext fun l => ?_)
  change (if C.basis l then (run (fun l => !C.basis l) C.prog 0 0 _).r l
    else (run C.basis C.prog 0 0 _).r l) = (if C.basis l then
      (run (fun l => !C.basis l) C.prog (fun l => (startF C R wl x z l).2) 0 0).r l
        else (run C.basis C.prog (fun l => (startF C R wl x z l).1) 0 0).r l)
  rw [h1, h1, h2, h2]
  rfl

end Start

end BS5Causal
