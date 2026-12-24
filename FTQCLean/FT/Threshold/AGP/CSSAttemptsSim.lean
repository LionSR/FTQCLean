/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSAttemptsPrep

/-!
# `FT(D)` with attempts is `FT(D)` with the faults of the attempts used

In the simulation of Aliferis, Gottesman and Preskill (arXiv:quant-ph/0504218, §8.3) every verified
ancilla is prepared by up to `M + 1` attempts and the first accepted attempt is used, the last one
if none is accepted. This file proves that the simulation with attempts (`AGP.Compile.ftN`) has,
at every fault path and tape, the outcome of the simulation with one attempt per ancilla
(`AGP.Compile.ftS`) at the faults and the tape of the attempts used: the attempts not used, and
the placeholders at the end of the program, are never read.

## Main definitions

* `AGP.Compile.UnitOK`: a part of `FT(D)` that, run with attempts, keeps the relation of the
  states.

## Main statements

* `AGP.Compile.outcome_ftN`: **the outcome of `FT(D)` with attempts is the outcome of `FT(D)` at
  the faults and the tape of the attempts used**.
* `AGP.Compile.outcome_ftN_congr`: the outcome does not depend on the faults and the tape at the
  placeholders.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Section 14.5.2.
-/

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit PSt)

variable {Out : Type} {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ}

variable (zf M) in
/-- **A part `ys` of `FT(D)` simulated with attempts**: if its sites are distinct, then run with
attempts from states related with the attempts used, with nothing recorded yet at its sites, it
leads to related states. -/
def UnitOK (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool)
    (ys : List (Site D.prog × CSSTower.Op (FQ D.prog))) : Prop :=
  (ys.map Prod.fst).Nodup → ∀ d : FQ D.prog → Bool, (∀ q, d q = true → isData D.prog q = false) →
    ∀ (st : PSt (FQ D.prog) (Site D.prog) × PSt (FQ D.prog) (Site D.prog))
      (st' : PSt (QN D.prog M) (LN D.prog M) × PSt (QN D.prog M) (LN D.prog M)),
      SimRel D M (usedU zf M F) d st st' →
      (∀ a l, l ∈ ys.map Prod.fst →
        st'.1.r (Sum.inl (embA M a l)) = false ∧ st'.2.r (Sum.inl (embA M a l)) = false) →
      ∃ d', (∀ q, d' q = true → isData D.prog q = false) ∧ SimRel D M (usedU zf M F) d'
        (ys.foldl ((ftS D zf).stepBoth (pullU (D := D) (usedU zf M F) F)
          (pullU (D := D) (usedU zf M F) ω)) st)
        ((ys.flatMap (expand M)).foldl ((ftN D zf M).stepBoth F ω) st')

theorem UnitOK.nil (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool) :
    UnitOK zf M F ω [] :=
  fun _ d hd _ _ h _ => ⟨d, hd, h⟩

/-- A copy of a site of one part is no copy of a site of another part. -/
theorem notMem_flatMap_expand {ys : List (Site D.prog × CSSTower.Op (FQ D.prog))}
    {l : Site D.prog} (hl : l ∉ ys.map Prod.fst) (a : Fin (M + 1)) :
    (Sum.inl (embA M a l) : LN D.prog M) ∉ (ys.flatMap (expand M)).map Prod.fst := by
  intro hm
  rw [List.map_flatMap] at hm
  obtain ⟨y, hy, hm'⟩ := List.mem_flatMap.mp hm
  obtain ⟨a', e, -⟩ := mem_expand_fst hm'
  have e' : embA M a l = embA M a' y.1 := Sum.inl_injective e
  exact hl (eq_of_embA_eq e' ▸ List.mem_map_of_mem hy)

theorem UnitOK.append {F : LN D.prog M → CSSTower.Fault} {ω : LN D.prog M → Bool}
    {ys₁ ys₂ : List (Site D.prog × CSSTower.Op (FQ D.prog))} (h₁ : UnitOK zf M F ω ys₁)
    (h₂ : UnitOK zf M F ω ys₂) : UnitOK zf M F ω (ys₁ ++ ys₂) := by
  intro hnd d hd st st' h hz
  rw [List.map_append, List.nodup_append] at hnd
  obtain ⟨d₁, hd₁, h₁'⟩ := h₁ hnd.1 d hd st st' h fun a l hl =>
    hz a l (by rw [List.map_append]; exact List.mem_append_left _ hl)
  have hz₂ : ∀ a l, l ∈ ys₂.map Prod.fst →
      ((ys₁.flatMap (expand M)).foldl ((ftN D zf M).stepBoth F ω) st').1.r
        (Sum.inl (embA M a l)) = false ∧
      ((ys₁.flatMap (expand M)).foldl ((ftN D zf M).stepBoth F ω) st').2.r
        (Sum.inl (embA M a l)) = false := fun a l hl => by
    have hnl : l ∉ ys₁.map Prod.fst := fun h' => hnd.2.2 l h' l hl rfl
    obtain ⟨e1, e2⟩ := SelectCircuit.foldl_stepBoth_fst_r (ftN D zf M) F ω _ st'
      (notMem_flatMap_expand hnl a)
    rw [e1, e2]
    exact hz a l (by rw [List.map_append]; exact List.mem_append_right _ hl)
  obtain ⟨d₂, hd₂, h₂'⟩ := h₂ hnd.2.1 d₁ hd₁ _ _ h₁' hz₂
  refine ⟨d₂, hd₂, SimRel.of_eq h₂' List.foldl_append.symm ?_⟩
  have e := List.flatMap_append (f := expand M) (xs := ys₁) (ys := ys₂)
  rw [e]
  exact List.foldl_append.symm

theorem UnitOK.flatMap {F : LN D.prog M → CSSTower.Fault} {ω : LN D.prog M → Bool} {ι : Type}
    (f : ι → List (Site D.prog × CSSTower.Op (FQ D.prog))) :
    ∀ xs : List ι, (∀ i ∈ xs, UnitOK zf M F ω (f i)) → UnitOK zf M F ω (xs.flatMap f)
  | [], _ => UnitOK.nil F ω
  | i :: xs, h => by
    rw [List.flatMap_cons]
    exact (h i List.mem_cons_self).append
      (UnitOK.flatMap f xs fun i' hi' => h i' (List.mem_cons_of_mem _ hi'))

/-- **A part outside the ancillas on data qubits** keeps the relation of the states. -/
theorem unitOK_plain (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool)
    {ys : List (Site D.prog × CSSTower.Op (FQ D.prog))}
    (hB : ∀ y ∈ ys, instOf D.prog y.1 = none)
    (hD : ∀ y ∈ ys, ∀ q ∈ y.2.supp, isData D.prog q = true) : UnitOK zf M F ω ys := by
  intro _ d hd st st' h _
  refine ⟨CSSTower.deadAfter ys d, fun q hq => hd q ?_,
    simRel_plain (zf := zf) F ω ys hd hB (deadOK_of_data ys hd hD) h⟩
  simp only [CSSTower.deadAfter, Bool.and_eq_true] at hq
  exact hq.1

/-- The blocks of the gadget of a location that is not a preparation are data blocks. -/
theorem isLeft_gadBlkAt {j : D.L} {op : CSSTower.Op D.Q} (hl : D.prog.lookup j = some op)
    (hop : ∀ q, op ≠ .prep q) (m : ℕ) : (gadBlkAt D.prog D.basis j m).isLeft = true := by
  unfold gadBlkAt
  rw [hl]
  cases op with
  | prep q => exact absurd rfl (hop q)
  | cnot a c h => simp [gadBlk]
  | meas q => simp [gadBlk]
  | wait q => simp [gadBlk]

/-- **The gadget of a location with attempts keeps the relation of the states.** -/
theorem unitOK_gadProg (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool) (j : D.L) :
    UnitOK zf M F ω (gadProg D.prog D.basis zf j) := by
  rcases hl : D.prog.lookup j with _ | op
  · refine unitOK_plain F ω (fun y hy => ?_) fun y hy => ?_ <;>
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
      have h0 : gadLen (D.prog.lookup j) = 0 := by rw [hl]; rfl
      exact absurd g.isLt (by omega)
  · by_cases hp : ∃ qd, op = .prep qd
    · obtain ⟨qd, rfl⟩ := hp
      have u : PrepAt D.prog j := ⟨(), by simp [isPrepAt, hl]⟩
      intro _ d hd st st' h hz
      exact simRel_prepGad F ω u hl hd h hz
    · push Not at hp
      have hnp : isPrepAt D.prog j = false := by
        unfold isPrepAt
        rw [hl]
        cases op with
        | prep q => exact absurd rfl (hp q)
        | _ => rfl
      refine unitOK_plain F ω (fun y hy => ?_) fun y hy q hq => ?_
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
        have hg : gadAnc D.prog j g = none := by
          simp [gadAnc, hnp]
        simp [instOf, PSWiring.inst1, DagExRec.Site.gad, hg]
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
        obtain ⟨n, -, rfl⟩ := (mem_supp_place _ _).mp hq
        exact isLeft_gadBlkAt hl hp (n / 7)

/-- **The trailing EC gadgets of a location with attempts keep the relation of the states.** -/
theorem unitOK_trailingECs (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool)
    (x : D.L × CSSTower.Op D.Q) :
    UnitOK zf M F ω (DagExRec.trailingECs (ecProg D.prog D.basis zf) x.1 x.2.supp) := by
  unfold DagExRec.trailingECs
  refine UnitOK.flatMap _ _ fun q _ => ?_
  split
  · intro _ d hd st st' h hz
    exact simRel_ecProg F ω _ hd h hz
  · exact UnitOK.nil F ω

/-- **`FT(D)` with attempts keeps the relation of the states.** -/
theorem unitOK_ftProg (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool) :
    UnitOK zf M F ω (ftProg D.prog D.basis zf) :=
  UnitOK.flatMap _ _ fun x _ => (unitOK_gadProg F ω x.1).append (unitOK_trailingECs F ω x)

/-- **The run of `FT(D)` with attempts, before its placeholders, is related to the run of
`FT(D)` with the faults and the tape of the attempts used.** -/
theorem simRel_run (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool) :
    ∃ d, SimRel D M (usedU zf M F) d
      ((ftS D zf).run (pullU (D := D) (usedU zf M F) F) (pullU (D := D) (usedU zf M F) ω))
      (((ftProg D.prog D.basis zf).flatMap (expand M)).foldl ((ftN D zf M).stepBoth F ω)
        (0, 0)) := by
  obtain ⟨d, -, h⟩ := unitOK_ftProg (zf := zf) F ω (nodup_ftProg D.basis zf D.nodup)
    (fun _ => false) (fun _ h => absurd h (by simp)) (0, 0) (0, 0)
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
    fun _ _ _ => ⟨rfl, rfl⟩
  exact ⟨d, h⟩

/-- **The outcome of `FT(D)` with attempts is the outcome of `FT(D)` at the faults and the tape
of the attempts used** (AGP §8.3): the attempt used of every ancilla is the first accepted one,
the last one if none is accepted. -/
theorem outcome_ftN (F : LN D.prog M → CSSTower.Fault) (ω : LN D.prog M → Bool) :
    (ftN D zf M).outcome F ω = (ftS D zf).outcome (pullU (D := D) (usedU zf M F) F)
      (pullU (D := D) (usedU zf M F) ω) := by
  obtain ⟨d, h⟩ := simRel_run (zf := zf) F ω
  have hag := recOf_agreeOff (zf := zf) h
  set st' := ((ftProg D.prog D.basis zf).flatMap (expand M)).foldl
    ((ftN D zf M).stepBoth F ω) (0, 0)
  have hrun : (ftN D zf M).run F ω = ((ftProg D.prog D.basis zf).flatMap fun y =>
      (chInst y.1).flatMap (phOf M D.basis)).foldl ((ftN D zf M).stepBoth F ω) st' :=
    List.foldl_append
  have hrec : ∀ s, (ftN D zf M).record F ω (Sum.inl (embA M 0 s)) =
      (ftN D zf M).recOf st' (Sum.inl (embA M 0 s)) := fun s => by
    have hnm : (Sum.inl (embA M 0 s) : LN D.prog M) ∉ ((ftProg D.prog D.basis zf).flatMap
        fun y => (chInst y.1).flatMap (phOf M D.basis)).map Prod.fst := by
      intro hm
      simp only [List.map_flatMap, List.mem_flatMap] at hm
      obtain ⟨y, -, x, -, hx⟩ := hm
      obtain ⟨a, i, e⟩ := mem_phOf_fst D.basis hx
      cases e
    obtain ⟨e1, e2⟩ := SelectCircuit.foldl_stepBoth_fst_r (ftN D zf M) F ω _ st' hnm
    unfold SelectCircuit.record SelectCircuit.recOf
    rw [hrun, e1, e2]
  change D.readout (decRS D.prog D.sel D.basis
      fun s => (ftN D zf M).record F ω (Sum.inl (embA M 0 s))) =
    D.readout (decRS D.prog D.sel D.basis ((ftS D zf).recOf ((ftS D zf).run _ _)))
  rw [decRS_congr D.prog D.nodup D.sel D.basis hag]
  congr 2
  funext s
  exact hrec s

/-- **The outcome of `FT(D)` with attempts does not depend on the faults and the tape at the
placeholders**: they act on qubits of attempts after the choices, and nothing reads them. -/
theorem outcome_ftN_congr {F F' : LN D.prog M → CSSTower.Fault} {ω ω' : LN D.prog M → Bool}
    (hF : ∀ t, F (Sum.inl t) = F' (Sum.inl t)) (hω : ∀ t, ω (Sum.inl t) = ω' (Sum.inl t)) :
    (ftN D zf M).outcome F ω = (ftN D zf M).outcome F' ω' := by
  have hu : usedU zf M F = usedU zf M F' := by
    unfold usedU
    congr 1
    funext t
    exact hF t
  rw [outcome_ftN, outcome_ftN, hu]
  congr 1
  · funext s
    exact hF _
  · funext s
    exact hω _

end Compile

end AGP
