/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Attempts.ShapeCopies
import FTQCLean.FT.Threshold.AGP.Compiled.SelectCompile

/-!
# The simulation with attempts of a shaped circuit is shaped

The concatenated simulation applies `D ↦ FT(D)` with `M + 1` attempts per verified ancilla
(`AGP.Compile.ftN`) at every level, and the analysis of a level uses the wiring of the circuit
below it: `CSSTower.SelectCircuit.IsShaped`. This file proves that `AGP.Compile.ftN` keeps the
shape, condition by condition, and that a circuit without choices has it, if every qubit begins
with a preparation and ends with a measurement, after which it is not used.

The reasons are those of AGP's circuits. A verified ancilla is chosen after all its attempts, its
attempts are then left alone, and the block that it fills passes through its switch, a wait,
before it is used. A block of an ancilla begins with its encoder and ends with its measurement. An
encoded choice of `D` is made after the last site of a block of `FT(D)`; the encoded placeholder
of an attempt is a wait gadget, without EC gadget since its qubit is not used again.

## Main statements

* `AGP.Compile.isSwitched_ftN`, `AGP.Compile.checksBefore_ftN`, `AGP.Compile.choiceGap_ftN`,
  `AGP.Compile.attemptsUsed_ftN`, `AGP.Compile.prepInitOrSlot_ftN`,
  `AGP.Compile.measFinalOrPlaceholder_ftN`, `AGP.Compile.measLast_ftN`,
  `AGP.Compile.choicesN_ftN`: the conditions.
* `AGP.Compile.isShaped_ftN`: **the simulation with attempts of a shaped circuit is shaped**.
* `AGP.Compile.isShaped_toSelect`: a circuit without choices is shaped.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§1, 2, 5, 8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Section 14.5.2.
-/

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit Select)
open CSSTower.Circuit (nextUse_eq_some_iff nextUse_eq_none_iff eq_of_time_eq)

variable {Out : Type} (D : SelectCircuit Out) (zf : Lnk D.prog → Bool) (M : ℕ)

/-- The operation of `FT(D)` at a site. -/
local notation "opAt" => siteLoc D.prog D.basis zf

variable {D zf} in
/-- A qubit of the data block of an attempt or of a slot of `D` is acted on, after the encoded
choice, first by the wait gadget of its next use in `D`. -/
theorem nextUse_lift {x : D.L × CSSTower.Op D.Q} {s : Site D.prog} (h : IsLast zf x s) {a : D.Q}
    {j : D.L} (hj : BitTower.nextUse (CSSTower.skel D.prog) x.1 a = some j)
    (hjw : (j, CSSTower.Op.wait a) ∈ D.prog) (i : Fin 7) :
    ∃ w : Site D.prog, parent w = j ∧ instOf D.prog w = none ∧ opAt w = .wait (Sum.inl a, i) ∧
      siteTime zf s < siteTime zf w ∧
      (∀ s', instOf D.prog s' = none → (Sum.inl a, i) ∈ (opAt s').supp →
        siteTime zf s < siteTime zf s' → siteTime zf w ≤ siteTime zf s') ∧
      (BitTower.nextUse (CSSTower.skel D.prog) j a = none → ∀ s', instOf D.prog s' = none →
        (Sum.inl a, i) ∈ (opAt s').supp → siteTime zf s' ≤ siteTime zf w) := by
  obtain ⟨hlt, -, hmin⟩ := nextUse_eq_some_iff.mp hj
  obtain ⟨w, hw, hwi, -, hww, -, hcov⟩ := exists_cover (zf := zf) hjw (a := a)
    (by simp [CSSTower.Op.supp]) i
  refine ⟨w, hw, hwi, hww (Or.inr rfl), h.lt_iff.mpr (by rwa [hw]), fun s' hs' hq hs => ?_,
    fun hn s' hs' hq => ?_⟩
  · obtain ⟨op, hop, ha⟩ := plain_data hs' hq
    rcases (hmin _ hop ha (h.lt_iff.mp hs)).lt_or_eq with h1 | h1
    · exact (siteTime_lt_of_parent (by rwa [hw])).le
    · exact (hcov s' hs' (eq_of_time_eq h1).symm hq).1
  · obtain ⟨op, hop, ha⟩ := plain_data hs' hq
    rcases (nextUse_eq_none_iff.mp hn _ hop ha).lt_or_eq with h1 | h1
    · exact (siteTime_lt_of_parent (by rwa [hw])).le
    · rw [(hcov s' hs' (eq_of_time_eq h1) hq).2 rfl hn]

/-- **The choices of the simulation with attempts are followed by placeholders and switches**, if
those of `D` are. -/
theorem isSwitched_ftN (hD : D.IsSwitched) : (ftN D zf M).IsSwitched := by
  rintro ⟨l, op⟩ hz g hg
  rcases sel_cases hg with ⟨x, rfl, rfl⟩ | ⟨x, s, hs, rfl, g₀, h₀, rfl⟩
  · refine ⟨length_blk_attSel x, nodup_attSel x, fun a t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨i, rfl⟩ := mem_blk_attSel.mp ht
      refine ⟨Sum.inr (x, a, i), nextUse_eq_some_iff.mpr ⟨time_lt_placeholder _ _ _,
        ⟨_, mem_placeholder x a i, List.mem_singleton_self _⟩, fun z hz hq hlt => ?_⟩,
        mem_placeholder x a i, nextUse_eq_none_iff.mpr fun z hz hq => ?_⟩
      · rcases use_attQ hz hq with ⟨s', hs', -, rfl⟩ | ⟨i', hi', rfl⟩
        · exact absurd (time_le_last (siteTime_le_chSite hs') a) (not_le.mpr hlt)
        · have : i' = i := by
            rcases x with ⟨k, h⟩ | ⟨j, u⟩ <;> exact ((Prod.mk.inj hi').2).symm
          rw [this]
      · rcases use_attQ hz hq with ⟨s', hs', -, rfl⟩ | ⟨i', hi', rfl⟩
        · exact (time_lt_placeholder _ _ _).le
        · have : i' = i := by
            rcases x with ⟨k, h⟩ | ⟨j, u⟩ <;> exact ((Prod.mk.inj hi').2).symm
          rw [this]
    · obtain ⟨i, rfl⟩ := mem_slot_attSel.mp ht
      obtain ⟨w, hw, hww, -, hlt, hmin⟩ := exists_slot (zf := zf) x i
      have hm := mem_plain (zf := zf) (M := M) hw
      rw [hww] at hm
      refine ⟨_, nextUse_eq_some_iff.mpr ⟨time_lt_of_site hlt _ _,
        ⟨_, hm, mem_supp_inl.mpr (List.mem_singleton_self _)⟩, fun z hz hq hz' => ?_⟩, hm⟩
      obtain ⟨s', hs', hq', rfl⟩ := use_inl hz hq
      refine time_le_of_site (hmin s' hs' hq' ?_) _
      refine lt_of_le_of_ne (site_le_of_time hz'.le) fun e => ?_
      rw [← eq_of_siteTime_eq e] at hs'
      exact instOf_ne_none_of_mem_chInst (mem_chInst_chSite x) hs'
  · obtain ⟨h1, h2, h3, h4⟩ := hD x hs.1 g₀ h₀
    refine ⟨length_blk_liftSel h1, nodup_liftSel h2, fun a t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨q, hq, i, rfl⟩ := mem_blk_liftSel.mp ht
      obtain ⟨j, hj, hjw, hn⟩ := h3 a q hq
      obtain ⟨w, -, hw, hww, hlt, hmin, hmax⟩ := nextUse_lift hs hj hjw i
      have hm := mem_plain (zf := zf) (M := M) hw
      rw [hww] at hm
      refine ⟨_, nextUse_eq_some_iff.mpr ⟨time_lt_of_site hlt _ _,
        ⟨_, hm, mem_supp_inl.mpr (List.mem_singleton_self _)⟩, fun z hz hq hz' => ?_⟩, hm,
        nextUse_eq_none_iff.mpr fun z hz hq => ?_⟩
      · obtain ⟨s', hs', hq', rfl⟩ := use_inl hz hq
        refine time_le_of_site (hmin s' hs' hq' ?_) _
        by_contra hle
        exact absurd (time_le_of_site (M := M) (not_lt.mp hle) 0) (not_le.mpr hz')
      · obtain ⟨s', hs', hq', rfl⟩ := use_inl hz hq
        exact time_le_of_site (hmax hn s' hs' hq') _
    · obtain ⟨q, hq, i, rfl⟩ := mem_slot_liftSel.mp ht
      obtain ⟨j, hj, hjw⟩ := h4 q hq
      obtain ⟨w, -, hw, hww, hlt, hmin, -⟩ := nextUse_lift hs hj hjw i
      have hm := mem_plain (zf := zf) (M := M) hw
      rw [hww] at hm
      refine ⟨_, nextUse_eq_some_iff.mpr ⟨time_lt_of_site hlt _ _,
        ⟨_, hm, mem_supp_inl.mpr (List.mem_singleton_self _)⟩, fun z hz hq hz' => ?_⟩, hm⟩
      obtain ⟨s', hs', hq', rfl⟩ := use_inl hz hq
      refine time_le_of_site (hmin s' hs' hq' ?_) _
      by_contra hle
      exact absurd (time_le_of_site (M := M) (not_lt.mp hle) 0) (not_le.mpr hz')

/-- **The choices of the simulation with attempts read earlier records.** -/
theorem checksBefore_ftN : (ftN D zf M).ChecksBefore := by
  refine CSSTower.SelectCircuit.checksBefore_iff.mpr ?_
  rintro ⟨l, op⟩ hz g hg l' hl'
  rcases sel_cases hg with ⟨x, rfl, rfl⟩ | ⟨x, s, hs, rfl, g₀, h₀, rfl⟩
  · obtain ⟨a, -, h⟩ := List.mem_flatMap.mp hl'
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    exact time_le_last (siteTime_le_chSite (instOf_verSite D.prog x i)) a
  · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hl'
    have h := CSSTower.SelectCircuit.checksBefore_iff.mp (checksBefore_ftS D zf) _
      (mem_ftProgD (zf := zf) s) _ (mem_ftSel.mpr ⟨x, hs, g₀, h₀, rfl⟩) s' hs'
    refine time_le_of_site ?_ 0
    have e : ∀ s₁ : Site D.prog, (ftS D zf).time s₁ = siteTime zf s₁ :=
      fun s₁ => BitTower.lpos_map (ftProg D.prog D.basis zf) (fun y => y.2.toBit) s₁
    rwa [e, e] at h

/-- The qubits of the choice of an instance. -/
theorem mem_qubits_attSel {x : AInst D.prog} {t : QN D.prog M} :
    t ∈ (attSel M D.basis x).qubits ↔ (∃ i, t = Sum.inl (mvQ D.basis x i)) ∨
      ∃ (a : Fin (M + 1)) (i : Fin 7), t = attQ x a (mvQ D.basis x i) := by
  rw [Select.qubits, List.mem_append, mem_slot_attSel, mem_blocks_attSel]

omit zf in
/-- Two instances chosen after one site fill different blocks. -/
theorem mvQ_ne {x y : AInst D.prog} (hne : x ≠ y) (h : chSite x = chSite y) (i i' : Fin 7) :
    mvQ D.basis x i ≠ mvQ D.basis y i' := by
  rcases x with ⟨k, b⟩ | ⟨j, u⟩ <;> rcases y with ⟨k', b'⟩ | ⟨j', u'⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inl_injective h)
    intro e
    have e1 := (Prod.mk.inj e).1
    simp only [CSSTower.eb, Sum.inr.injEq, Prod.mk.injEq, true_and, and_true] at e1
    exact hne (by rw [e1])
  · cases h
  · cases h
  · obtain rfl : j = j' := congrArg parent h
    exact absurd (by rw [Subsingleton.elim u u']) hne

/-- **The choices after one location of the simulation with attempts have disjoint qubits**, if
those after one location of `D` do. -/
theorem pairwise_selN (hD : D.ChoiceGap) (l : LN D.prog M) :
    (selN M D.basis (ftSel D.prog D.sel D.basis zf) l).Pairwise fun g g' =>
      List.Disjoint g.qubits g'.qubits := by
  rcases l with t | p
  swap
  · exact List.Pairwise.nil
  obtain ⟨a, s, rfl⟩ : ∃ a s, t = embA M a s := ⟨_, _, (embA_proj t).symm⟩
  cases hs : instOf D.prog s with
  | none =>
    rw [embA_of_none hs, selN_of_none D.basis _ hs, List.pairwise_map, ftSel,
      List.pairwise_flatMap]
    refine ⟨fun x hx => ?_, (List.pairwise_map.mp D.nodup).imp_of_mem
      fun {x y} hx hy hne g hg g' hg' => ?_⟩
    · split_ifs
      · rw [List.pairwise_map]
        refine ((CSSTower.SelectCircuit.choiceGap_iff.mp hD).1 x hx).imp fun {g g'} hd t h h' => ?_
        obtain ⟨q, hq, i, rfl⟩ := mem_qubits_liftSel.mp h
        obtain ⟨q', hq', i', e⟩ := mem_qubits_liftSel.mp h'
        simp only [Sum.inl.injEq, Prod.mk.injEq] at e
        exact hd hq (e.1 ▸ hq')
      · exact List.Pairwise.nil
    · exfalso
      split_ifs at hg with h1
      · split_ifs at hg' with h2
        · have e1 := (IsLast.spec (zf := zf) ⟨hx, h1⟩).1
          have e2 := (IsLast.spec (zf := zf) ⟨hy, h2⟩).1
          exact hne (e1.symm.trans e2)
        · cases hg'
      · cases hg
  | some x' =>
    by_cases ha : a.val = M
    · obtain rfl : a = Fin.last M := Fin.ext ha
      have h0 : ftSel D.prog D.sel D.basis zf s = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun g hg => ?_
        obtain ⟨x, hx, -⟩ := mem_ftSel.mp hg
        exact absurd (hs.symm.trans hx.spec.2.1) (by simp)
      rw [selN_of_some_last D.basis _ hs, h0, List.map_nil, List.append_nil, List.pairwise_map]
      refine (nodup_chInst s).imp_of_mem fun {x y} hx hy hne t h h' => ?_
      have hch := (eq_chSite_of_mem_chInst hx).symm.trans (eq_chSite_of_mem_chInst hy)
      rcases (mem_qubits_attSel D M).mp h with ⟨i, rfl⟩ | ⟨a, i, rfl⟩ <;>
        rcases (mem_qubits_attSel D M).mp h' with ⟨i', e⟩ | ⟨a', i', e⟩
      · exact mvQ_ne D hne hch i i' (Sum.inl_injective e)
      · cases e
      · cases e
      · simp only [attQ, Sum.inr.injEq, Prod.mk.injEq] at e
        exact hne e.1
    · rw [selN_of_some_ne D.basis _ hs ha]
      exact List.Pairwise.nil

/-- **A qubit of a choice of the simulation with attempts is in no other choice until it is
used**, if it is so in `D`. -/
theorem choiceGap_ftN (hS : D.IsSwitched) (hD : D.ChoiceGap) : (ftN D zf M).ChoiceGap := by
  refine CSSTower.SelectCircuit.choiceGap_iff.mpr ⟨fun z _ => pairwise_selN D zf M hD z.1, ?_⟩
  have key : ∀ {w s s' : Site D.prog} {q : FQ D.prog} {a : Fin (M + 1)},
      instOf D.prog w = none → q ∈ (opAt w).supp → siteTime zf s < siteTime zf w →
      siteTime zf w ≤ siteTime zf s' → ∃ z ∈ (ftN D zf M).prog, Sum.inl q ∈ z.2.supp ∧
        (ftN D zf M).time (Sum.inl (embA M a s) : LN D.prog M) < (ftN D zf M).time z.1 ∧
        (ftN D zf M).time z.1 ≤ (ftN D zf M).time (Sum.inl (embA M 0 s') : LN D.prog M) ∧
        (ftN D zf M).time z.1 ≤
          (ftN D zf M).time (Sum.inl (embA M (Fin.last M) s') : LN D.prog M) := by
    intro w s s' q a hw hq h1 h2
    exact ⟨_, mem_plain hw, mem_supp_inl.mpr hq, time_lt_of_site h1 _ _,
      time_le_of_site h2 _, time_le_last h2 _⟩
  rintro ⟨l, op⟩ hz ⟨l', op'⟩ hz' hlt g hg g' hg' t ht ht'
  rcases sel_cases hg with ⟨x, rfl, rfl⟩ | ⟨x, s, hs, rfl, g₀, h₀, rfl⟩
  · rcases (mem_qubits_attSel D M).mp ht with ⟨i, rfl⟩ | ⟨a, i, rfl⟩
    · obtain ⟨w, hw, hww, hwp, hxw, hmin⟩ := exists_slot (zf := zf) x i
      have hwq : mvQ D.basis x i ∈ (opAt w).supp := by simp [hww, CSSTower.Op.supp]
      rcases sel_cases hg' with ⟨y, rfl, rfl⟩ | ⟨y, s, hs, rfl, g₀, h₀, rfl⟩
      · have hle : siteTime zf w ≤ siteTime zf (chSite y) := by
          have h1 := site_le_of_time hlt.le
          have h2 : siteTime zf (chSite x) < siteTime zf (chSite y) := by
            refine lt_of_le_of_ne h1 fun e => ?_
            rw [eq_of_siteTime_eq e] at hlt
            exact lt_irrefl _ hlt
          rcases (mem_qubits_attSel D M).mp ht' with ⟨i', e⟩ | ⟨a, i', e⟩
          swap
          · cases e
          have e' := Sum.inl_injective e
          rcases x with ⟨k, b⟩ | ⟨j, u⟩ <;> rcases y with ⟨k', b'⟩ | ⟨j', u'⟩
          · have e1 := (Prod.mk.inj e').1
            simp only [CSSTower.eb, Sum.inr.injEq, Prod.mk.injEq, and_true] at e1
            obtain ⟨rfl, -⟩ := e1
            exact absurd h2 (lt_irrefl _)
          · obtain ⟨q', hq'⟩ := exists_prep D.prog u'
            simp [mvQ, gadBlkAt, hq', gadBlk, CSSTower.eb] at e'
          · obtain ⟨q', hq'⟩ := exists_prep D.prog u
            simp [mvQ, gadBlkAt, hq', gadBlk, CSSTower.eb] at e'
          · have h3 : D.time j ≤ D.time j' := parent_le_of_siteTime h2.le
            rcases h3.lt_or_eq with h3 | h3
            · exact (siteTime_lt_of_parent (by rw [hwp]; exact h3)).le
            · obtain rfl := eq_of_time_eq h3
              rw [Subsingleton.elim u u'] at h2
              exact absurd h2 (lt_irrefl _)
        obtain ⟨z, h1, h2, h3, -, h4⟩ := key (a := Fin.last M) hw hwq hxw hle
        exact ⟨z, h1, h2, h3, h4⟩
      · have hle : siteTime zf w ≤ siteTime zf s := by
          by_contra hlt'
          have h1 := hs.lt_iff.mp (not_le.mp hlt')
          have h2 := parent_le_of_siteTime (site_le_of_time hlt.le)
          rw [hs.spec.1, ← hwp] at h2
          omega
        obtain ⟨z, h1, h2, h3, h4, -⟩ := key (a := Fin.last M) hw hwq hxw hle
        exact ⟨z, h1, h2, h3, h4⟩
    · exfalso
      rcases sel_cases hg' with ⟨y, rfl, rfl⟩ | ⟨y, s, hs, rfl, g₀, h₀, rfl⟩
      · rcases (mem_qubits_attSel D M).mp ht' with ⟨i', e⟩ | ⟨a', i', e⟩
        · cases e
        · simp only [attQ, Sum.inr.injEq, Prod.mk.injEq] at e
          rw [e.1] at hlt
          exact lt_irrefl _ hlt
      · obtain ⟨q, -, i', e⟩ := mem_qubits_liftSel.mp ht'
        cases e
  · obtain ⟨q, hq, i, rfl⟩ := mem_qubits_liftSel.mp ht
    rcases sel_cases hg' with ⟨y, rfl, rfl⟩ | ⟨y, s', hs', rfl, g₀', h₀', rfl⟩
    · rcases (mem_qubits_attSel D M).mp ht' with ⟨i', e⟩ | ⟨a, i', e⟩
      swap
      · cases e
      have e' := Sum.inl_injective e
      rcases y with ⟨k', b'⟩ | ⟨j', u'⟩
      · cases (Prod.mk.inj e').1
      obtain ⟨q', hq'⟩ := exists_prep D.prog u'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (D.complete j')
      have hy2 : y.2 = .prep q' :=
        Option.some_inj.mp ((lookup_eq_of_mem D.nodup hy).symm.trans hq')
      have hqq : q = q' := by simpa [mvQ, gadBlkAt, hq', gadBlk] using (Prod.mk.inj e').1
      obtain ⟨j, hj, hjw⟩ : ∃ j, BitTower.nextUse (CSSTower.skel D.prog) x.1 q = some j ∧
          (j, CSSTower.Op.wait q) ∈ D.prog := by
        rcases List.mem_append.mp hq with hq | hq
        · exact (hS x hs.1 g₀ h₀).2.2.2 q hq
        · obtain ⟨m, -, hm⟩ := List.mem_flatMap.mp hq
          obtain ⟨j, h1, h2, -⟩ := (hS x hs.1 g₀ h₀).2.2.1 m q hm
          exact ⟨j, h1, h2⟩
      obtain ⟨w, hwp, hw, hww, hxw, -⟩ := nextUse_lift hs hj hjw i
      have hle : siteTime zf w ≤ siteTime zf (chSite (Sum.inr ⟨y.1, u'⟩ : AInst D.prog)) := by
        have h1 : siteTime zf s < siteTime zf (chSite (Sum.inr ⟨y.1, u'⟩ : AInst D.prog)) := by
          refine lt_of_le_of_ne (site_le_of_time hlt.le) fun e1 => ?_
          have h1 := hs.spec.2.1
          rw [eq_of_siteTime_eq e1] at h1
          exact instOf_ne_none_of_mem_chInst (mem_chInst_chSite _) h1
        have h2 : D.time x.1 < D.time y.1 := hs.lt_iff.mp h1
        have h3 := (nextUse_eq_some_iff.mp hj).2.2 y hy
          (by simp [hy2, hqq, CSSTower.Op.supp]) h2
        rcases h3.lt_or_eq with h3 | h3
        · exact (siteTime_lt_of_parent (by rw [hwp]; exact h3)).le
        · exfalso
          rw [eq_of_time_eq h3] at hjw
          have h4 := CSSTower.Circuit.op_eq_of_mem hjw hy
          rw [hy2] at h4
          cases h4
      obtain ⟨z, h1, h2, h3, -, h4⟩ := key (a := 0) (q := (Sum.inl q, i)) hw
        (by simp [hww, CSSTower.Op.supp]) hxw hle
      exact ⟨z, h1, h2, h3, h4⟩
    · obtain ⟨q', hq', i', e⟩ := mem_qubits_liftSel.mp ht'
      obtain ⟨rfl, rfl⟩ : q = q' ∧ i = i' := by
        simpa only [Sum.inl.injEq, Prod.mk.injEq] using e
      have hxy : D.time x.1 < D.time y.1 := by
        have h1 : siteTime zf s < siteTime zf s' := by
          refine lt_of_le_of_ne (site_le_of_time hlt.le) fun e1 => ?_
          rw [eq_of_siteTime_eq e1] at hlt
          exact lt_irrefl _ hlt
        rw [← hs'.spec.1]
        exact hs.lt_iff.mp h1
      obtain ⟨z, hz, hqz, hxz, hzy⟩ := (CSSTower.SelectCircuit.choiceGap_iff.mp hD).2 x hs.1 y
        hs'.1 hxy g₀ h₀ g₀' h₀' q hq hq'
      obtain ⟨w, hwp, hw, hwq, -⟩ := exists_cover (zf := zf) (j := z.1) (op := z.2) hz hqz i
      have hle : siteTime zf w ≤ siteTime zf s' := by
        by_contra hlt'
        have h1 := hs'.lt_iff.mp (not_le.mp hlt')
        rw [hwp] at h1
        omega
      obtain ⟨z, h1, h2, h3, h4, -⟩ := key (a := 0) hw hwq (hs.lt_iff.mpr (by rwa [hwp])) hle
      exact ⟨z, h1, h2, h3, h4⟩

/-- **The attempts of the simulation with attempts are used before their choice**, if those of `D`
are. -/
theorem attemptsUsed_ftN (hD : D.AttemptsUsed) : (ftN D zf M).AttemptsUsed := by
  refine CSSTower.SelectCircuit.attemptsUsed_iff.mpr ?_
  rintro ⟨l, op⟩ hz g hg t ht
  rcases sel_cases hg with ⟨x, rfl, rfl⟩ | ⟨x, s, hs, rfl, g₀, h₀, rfl⟩
  · obtain ⟨a, i, rfl⟩ := mem_blocks_attSel.mp ht
    obtain ⟨s, hs, hq⟩ := attempt_uses (β := D.basis) (zf := zf) x i
    exact ⟨_, mem_copy hs a, mem_supp_attQ.mpr hq, time_le_last (siteTime_le_chSite hs) a⟩
  · obtain ⟨q, hq, i, rfl⟩ := mem_blocks_liftSel.mp ht
    obtain ⟨y, hy, hqy, hle⟩ :=
      CSSTower.SelectCircuit.attemptsUsed_iff.mp hD x hs.1 g₀ h₀ q hq
    obtain ⟨w, hwp, hw, hwq, -⟩ := exists_cover (zf := zf) (j := y.1) (op := y.2) hy hqy i
    refine ⟨_, mem_plain hw, mem_supp_inl.mpr hwq, time_le_of_site ?_ 0⟩
    by_contra hlt
    have := hs.lt_iff.mp (not_le.mp hlt)
    rw [hwp] at this
    omega

/-- **Every qubit of the simulation with attempts begins with a preparation or as a fresh slot**,
if it is so in `D`. -/
theorem prepInitOrSlot_ftN (hD : D.PrepInitOrSlot) : (ftN D zf M).PrepInitOrSlot := by
  refine CSSTower.SelectCircuit.prepInitOrSlot_iff.mpr ?_
  rintro y hy (q | ⟨x, a, q⟩) hq hmin
  · right
    obtain ⟨s, hs, hqs, rfl⟩ := use_inl hy hq
    rcases plain_first hD hs hqs (fun s' hs' hq' =>
      site_le_of_time (hmin _ (mem_plain hs') (mem_supp_inl.mpr hq'))) with
      ⟨x, i, rfl, hlt⟩ | ⟨x, hx, g, hg, a, ha, i, rfl, hlt⟩
    · obtain ⟨op, hop⟩ := exists_mem_chSite (zf := zf) (M := M) x
      refine ⟨_, hop, ⟨_, mem_sel_attSel x, mem_slot_attSel.mpr ⟨i, rfl⟩⟩, fun z hz hqz => ?_⟩
      obtain ⟨s', hs', hq', rfl⟩ := use_inl hz hqz
      exact time_lt_of_site (hlt s' hs' hq') _ _
    · obtain ⟨s₀, h₀, -⟩ := exists_last (zf := zf) hx
      have hl : IsLast zf x s₀ := ⟨hx, h₀⟩
      refine ⟨_, mem_plain hl.spec.2.1, ⟨_, mem_sel_liftSel hl hg,
        mem_slot_liftSel.mpr ⟨a, ha, i, rfl⟩⟩, fun z hz hqz => ?_⟩
      obtain ⟨s', hs', hq', rfl⟩ := use_inl hz hqz
      exact time_lt_of_site (hl.lt_iff.mpr (hlt s' hs' hq')) _ _
  · left
    rcases use_attQ hy hq with ⟨s, hs, hqs, rfl⟩ | ⟨i, rfl, rfl⟩
    · rcases attempt_prep hs hqs with h | ⟨s', hs', hq', hlt⟩
      · exact (CSSTower.Op.isPrep_map (attQ x a) (attQ_injective x a) _).trans h
      · exact absurd (hmin _ (mem_copy hs' a) (mem_supp_attQ.mpr hq'))
          (not_le.mpr (time_lt_of_site (siteTime_lt_of_inst hs' hs hlt) _ _))
    · obtain ⟨s, hs, hqs⟩ := attempt_uses (β := D.basis) (zf := zf) x i
      exact absurd (hmin _ (mem_copy hs a) (mem_supp_attQ.mpr hqs))
        (not_le.mpr (time_lt_placeholder _ _ _))

/-- **Every qubit of the simulation with attempts ends with a measurement or a placeholder**, if
it is so in `D`. -/
theorem measFinalOrPlaceholder_ftN (hS : D.IsSwitched) (hD : D.MeasFinalOrPlaceholder) :
    (ftN D zf M).MeasFinalOrPlaceholder := by
  refine CSSTower.SelectCircuit.measFinalOrPlaceholder_iff.mpr ?_
  rintro y hy (q | ⟨x, a, q⟩) hq hmax
  · obtain ⟨s, hs, hqs, rfl⟩ := use_inl hy hq
    rcases plain_last hS hD hs hqs (fun s' hs' hq' =>
      site_le_of_time (hmax _ (mem_plain hs') (mem_supp_inl.mpr hq'))) with
      h | ⟨x, hx, g, hg, a, ha, i, rfl, -⟩
    · exact Or.inl ((CSSTower.Op.isMeas_map Sum.inl Sum.inl_injective _).trans h)
    · right
      obtain ⟨s₀, h₀, -⟩ := exists_last (zf := zf) hx
      have hl : IsLast zf x s₀ := ⟨hx, h₀⟩
      exact CSSTower.SelectCircuit.isPlaceholder_of_last (isSwitched_ftN D zf M hS)
        (mem_plain hl.spec.2.1) (mem_sel_liftSel hl hg) (mem_blocks_liftSel.mpr ⟨a, ha, i, rfl⟩)
        hy hq hmax
  · rcases use_attQ hy hq with ⟨s, hs, hqs, rfl⟩ | ⟨i, rfl, rfl⟩
    · rcases attempt_last hs hqs with h | ⟨i, rfl⟩ | ⟨s', hs', hq', hlt⟩
      · exact Or.inl ((CSSTower.Op.isMeas_map (attQ x a) (attQ_injective x a) _).trans h)
      · exact absurd (hmax _ (mem_placeholder x a i) (List.mem_singleton_self _))
          (not_le.mpr (time_lt_placeholder _ _ _))
      · exact absurd (hmax _ (mem_copy hs' a) (mem_supp_attQ.mpr hq'))
          (not_le.mpr (time_lt_of_site (siteTime_lt_of_inst hs hs' hlt) _ _))
    · right
      obtain ⟨op, hop⟩ := exists_mem_chSite (zf := zf) (M := M) x
      exact CSSTower.SelectCircuit.isPlaceholder_of_last (isSwitched_ftN D zf M hS) hop
        (mem_sel_attSel x) (mem_blocks_attSel.mpr ⟨a, i, rfl⟩) hy hq hmax

/-- **A measured qubit of the simulation with attempts is not used again**, if it is so in `D`. -/
theorem measLast_ftN (hD : D.MeasLast) : (ftN D zf M).MeasLast := by
  refine CSSTower.SelectCircuit.measLast_iff.mpr ?_
  rintro y hy hm (q | ⟨x, a, q⟩) hq z hz hqz
  · obtain ⟨s, hs, hqs, rfl⟩ := use_inl hy hq
    obtain ⟨s', hs', hqs', rfl⟩ := use_inl hz hqz
    replace hm := (CSSTower.Op.isMeas_map Sum.inl Sum.inl_injective _).symm.trans hm
    exact time_le_of_site (plain_measLast hD hs hm hqs hs' hqs') 0
  · rcases use_attQ hy hq with ⟨s, hs, hqs, rfl⟩ | ⟨i, rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := attempt_meas hs hqs
        ((CSSTower.Op.isMeas_map (attQ x a) (attQ_injective x a) _).symm.trans hm)
      rcases use_attQ hz hqz with ⟨s', hs', hqs', rfl⟩ | ⟨i, rfl, rfl⟩
      · exact time_le_of_site (siteTime_le_of_inst hs' hs (h2 s' hs' hqs')) a
      · exact absurd rfl (h1 i)
    · cases hm

/-- **Every choice of the simulation with `M + 1` attempts has `M + 1` attempts**, if it is so in
`D`. -/
theorem choicesN_ftN (hD : D.ChoicesN M) : (ftN D zf M).ChoicesN M := by
  rintro ⟨l, op⟩ hz g hg
  rcases sel_cases hg with ⟨x, rfl, rfl⟩ | ⟨x, s, hs, rfl, g₀, h₀, rfl⟩
  · rfl
  · exact hD x hs.1 g₀ h₀

/-- **The simulation with `M + 1` attempts per verified ancilla of a shaped circuit is shaped**
(arXiv:quant-ph/0504218, §§5, 8.3), so that the simulation can be repeated. -/
theorem isShaped_ftN (hD : D.IsShaped M) : (ftN D zf M).IsShaped M := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8⟩ := hD
  exact ⟨isSwitched_ftN D zf M h1, checksBefore_ftN D zf M, choiceGap_ftN D zf M h1 h3,
    attemptsUsed_ftN D zf M h4, prepInitOrSlot_ftN D zf M h5,
    measFinalOrPlaceholder_ftN D zf M h1 h6, measLast_ftN D zf M h7, choicesN_ftN D zf M h8⟩

/-! ### Circuits without choices -/

/-- **A circuit without choices is shaped**, if every qubit begins with a preparation and ends with
a measurement (AGP's circuit model, arXiv:quant-ph/0504218, §2), and no measured qubit is used
again. -/
theorem isShaped_toSelect (C : CSSTower.Circuit Out) (hPI : C.IsPrepInit) (hMF : C.IsMeasFinal)
    (hML : ∀ j q, C.isMeasAt j = true → q ∈ BitTower.outs (CSSTower.skel C.prog) j →
      BitTower.nextUse (CSSTower.skel C.prog) j q = none) : C.toSelect.IsShaped M := by
  refine ⟨C.isSwitched_toSelect, C.checksBefore_toSelect, fun pre x rest h => ?_,
    fun pre x rest h g hg => ?_, fun q j h => Or.inl (hPI q j h),
    fun j q h h' => Or.inl (hMF j q h h'), hML, fun x hx g hg => ?_⟩
  · exact ⟨List.Pairwise.nil, fun g hg => by cases hg⟩
  · cases hg
  · cases hg

end Compile

end AGP
