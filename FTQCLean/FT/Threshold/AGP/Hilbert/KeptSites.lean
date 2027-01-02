/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.Layout
import FTQCLean.FT.Threshold.AGP.Attempts.Shape
import FTQCLean.FT.Threshold.AGP.ExRec.LeadingEC

/-!
# The locations of the level `k + 1` kept by the compiled level `k`

The level `k + 1` of the AGP tower, `FT(D)` with attempts for `D` the level `k`, is compared with
the level `k`, truncated before its placeholders (`AGP.Compile.towerCut`), as a compiled level
(Definition 10.6). The first `keepStart D zf M a` locations of `FT(D)` with attempts replace the
first `a` locations of `D`: they are copies of the sites of the gadgets of these locations and
of the EC gadgets of their outgoing links (`AGP.Compile.exists_kept`). Each goes to a site of the
compiled level (`AGP.Compile.eKeep`). A site of the EC gadget of a link of `D` goes to the EC
gadget of the link of the layout of the blocks `cutBlk` carrying it (`AGP.Compile.linkOf`). A
site of the gadget of a location goes to the gadget of that location. The attempt becomes part of
the local location.

Every link of `D` leaving one of the first `a` locations is carried by a link of the layout,
because its qubit is used again by one of them over all the attempts (`AGP.Compile.CutLinks`).
At the level `0` every location is kept (`AGP.Compile.cutLinks_length`). At the level `k + 1` a
link entering a placeholder leaves an attempt of a verified ancilla. The switch routes its qubit
into the next use of the slot, which is no placeholder (`AGP.Compile.cutLinks_ftN`).

## Main definitions

* `AGP.Compile.linkOf`, `AGP.Compile.eLab`, `AGP.Compile.eKeep`, `AGP.Compile.CutLinks`.

## Main statements

* `AGP.Compile.exists_kept`, `AGP.Compile.eLab_inj`, `AGP.Compile.cutLinks_length`,
  `AGP.Compile.cutLinks_ftN`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.1, Section 14.4.2; P. Aliferis, D. Gottesman and
J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3.
-/

open Finset

namespace AGP

namespace Compile

open CSSTower (SelectCircuit FQ Lnk)
open HilbertStrip HilbertMB

variable {Out : Type}

/-! ### The kept part of `FT(D)` with attempts -/

section Kept

variable {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ}

/-- A location among the first `a` of `D` comes before the time `a`. -/
theorem time_lt_of_mem_take {a : ℕ} {w : D.L × CSSTower.Op D.Q} (hw : w ∈ D.prog.take a) :
    D.time w.1 < a := by
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
  rw [List.getElem_take]
  have hm' : m < D.prog.length := by
    have := List.length_take_le' a D.prog
    omega
  change BitTower.lpos (CSSTower.skel D.prog) _ < a
  rw [lpos_skel, lpos_getElem D.nodup hm']
  simp only [List.length_take] at hm
  omega

/-- **The sites of the part of `FT(D)` replacing the first `a` locations** lie in the blocks of
locations before the time `a`. -/
theorem time_parent_lt_of_mem_prefixProg {a : ℕ}
    {y : Site D.prog × CSSTower.Op (FQ D.prog)} (hy : y ∈ prefixProg D.prog D.basis zf a) :
    D.time (parent y.1) < a := by
  obtain ⟨w, hw, hyw⟩ := List.mem_flatMap.mp hy
  rw [(mem_blockProg_fst (List.mem_of_mem_take hw)).mp (List.mem_map_of_mem hyw)]
  exact time_lt_of_mem_take hw

variable (zf M) in
/-- The program of `FT(D)` with attempts begins with the part replacing the first `a` locations of
`D`. -/
theorem ftN_prog_eq_append (a : ℕ) : ∃ rest : List (LN D.prog M × CSSTower.Op (QN D.prog M)),
    ((ftN D zf M).prog : List (LN D.prog M × CSSTower.Op (QN D.prog M))) =
      (prefixProg D.prog D.basis zf a).flatMap (expand M) ++ rest := by
  refine ⟨((D.prog.drop a).flatMap (blockProg D.prog D.basis zf)).flatMap (expand M) ++
    (ftProg D.prog D.basis zf).flatMap fun y => (chInst y.1).flatMap (phOf M D.basis), ?_⟩
  rw [ftN_prog, progN, ftProg_eq_prefixProg_append D zf a, List.flatMap_append,
    List.append_assoc]

/-- **A location of `FT(D)` with attempts before `keepStart D zf M a`** is a copy of a site of the
part replacing the first `a` locations of `D`. -/
theorem exists_mem_prefixProg {a x : ℕ} (hx : x < keepStart D zf M a)
    (hx' : x < (ftN D zf M).prog.length) :
    ∃ y ∈ prefixProg D.prog D.basis zf a, ∃ i : Fin (M + 1),
      ((ftN D zf M).prog[x]'hx').1 = Sum.inl (embA M i y.1) := by
  obtain ⟨rest, hr⟩ := ftN_prog_eq_append zf M (D := D) a
  have e : ((ftN D zf M).prog[x]'hx' : LN D.prog M × CSSTower.Op (QN D.prog M)) =
      ((prefixProg D.prog D.basis zf a).flatMap (expand M))[x]'hx := by
    simp only [hr]
    exact List.getElem_append_left hx
  rw [e]
  obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp (List.getElem_mem hx)
  obtain ⟨i, hi, -⟩ := mem_expand_fst (List.mem_map_of_mem hz)
  exact ⟨y, hy, i, hi⟩

end Kept

/-! ### Positions of the locations of a level -/

section Positions

variable {D : SelectCircuit Out}

/-- The location at the time step of a label is the location of the label. -/
theorem exists_getElem_time (l : D.L) :
    ∃ h : D.time l < D.prog.length, (D.prog[D.time l]'h).1 = l := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
  obtain ⟨m, hm, e⟩ := List.getElem_of_mem hx
  have ht : D.time x.1 = m := by
    rw [← e]
    change BitTower.lpos (CSSTower.skel D.prog) _ = m
    rw [lpos_skel, lpos_getElem D.nodup hm]
  subst ht
  exact ⟨hm, by rw [e]⟩

theorem time_lt_length (l : D.L) : D.time l < D.prog.length :=
  (exists_getElem_time l).1

theorem getElem_time (l : D.L) : (D.prog[D.time l]'(time_lt_length l)).1 = l :=
  (exists_getElem_time l).2

/-- The time step of the location at position `m` is `m`. -/
theorem time_getElem {m : ℕ} (hm : m < D.prog.length) : D.time (D.prog[m]'hm).1 = m := by
  change BitTower.lpos (CSSTower.skel D.prog) _ = m
  rw [lpos_skel, lpos_getElem D.nodup hm]

end Positions

/-! ### The cut blocks of a level and its links -/

section Cut

variable (D : SelectCircuit Out) (h2 : 2 ≤ D.prog.length) {B : Type} [DecidableEq B]
  (ι : D.Q ↪ B) {a : ℕ} (ha : a - 2 ≤ D.prog.length - 2)

open Classical in
/-- **The link of the layout of the blocks `cutBlk` carrying a link of `D`**, if there is one:
the link of the location of the producer and the block of the qubit. -/
noncomputable def linkOf (k : Lnk D.prog) : Option (Layout.ULink (cutBlk D h2 ι ha)) :=
  if h : ∃ hl : D.time k.val.1 < a - 2 + 2,
      ι k.val.2 ∈ cutBlk D h2 ι ha ⟨_, hl⟩ ∧
        Layout.HasNext (cutBlk D h2 ι ha) (D.time k.val.1) (ι k.val.2) then
    some ⟨(⟨_, h.choose⟩, ι k.val.2), h.choose_spec⟩
  else none

variable {D h2 ι ha}

theorem linkOf_eq_some {k : Lnk D.prog} {κ : Layout.ULink (cutBlk D h2 ι ha)}
    (h : linkOf D h2 ι ha k = some κ) :
    κ.val.1.val = D.time k.val.1 ∧ κ.val.2 = ι k.val.2 := by
  unfold linkOf at h
  split_ifs at h with h'
  cases h
  exact ⟨rfl, rfl⟩

/-- **Two links of `D` carried by one link of the layout are equal.** -/
theorem linkOf_injective {k k' : Lnk D.prog} {κ : Layout.ULink (cutBlk D h2 ι ha)}
    (h : linkOf D h2 ι ha k = some κ) (h' : linkOf D h2 ι ha k' = some κ) : k = k' := by
  obtain ⟨h1, h2⟩ := linkOf_eq_some h
  obtain ⟨h1', h2'⟩ := linkOf_eq_some h'
  have e1 : k.val.1 = k'.val.1 := CSSTower.Circuit.eq_of_time_eq (h1.symm.trans h1')
  have e2 : k.val.2 = k'.val.2 := ι.injective (h2.symm.trans h2')
  exact Subtype.ext (Prod.ext e1 e2)

/-- **A link of `D` is carried by a link of the layout** when its producer is among the first `a`
locations and its block is used again by them. -/
theorem linkOf_isSome {k : Lnk D.prog} (hk : D.time k.val.1 < a - 2 + 2)
    (hn : Layout.HasNext (cutBlk D h2 ι ha) (D.time k.val.1) (ι k.val.2)) :
    (linkOf D h2 ι ha k).isSome := by
  have hmem : ι k.val.2 ∈ cutBlk D h2 ι ha ⟨_, hk⟩ := by
    refine mem_map_of_mem ι ((D.mem_candBlk h2).2 (Or.inl ?_))
    have hx : (D.locAt h2 (CMCircuit.truncEmb ha ⟨_, hk⟩)) = D.prog[D.time k.val.1]'
        (time_lt_length _) := rfl
    obtain ⟨op, hop, hq⟩ := CSSTower.Circuit.mem_outs_iff.mp k.property.1
    rw [hx]
    have e : (k.val.1, (D.prog[D.time k.val.1]'(time_lt_length _)).2) =
        D.prog[D.time k.val.1]'(time_lt_length _) := Prod.ext (getElem_time _).symm rfl
    have hmem : (k.val.1, (D.prog[D.time k.val.1]'(time_lt_length _)).2) ∈ D.prog := by
      rw [e]
      exact List.getElem_mem _
    rw [← CSSTower.Circuit.op_eq_of_mem hop hmem]
    exact hq
  unfold linkOf
  split_ifs with h
  · rfl
  · exact absurd ⟨hk, hmem, hn⟩ h

end Cut

/-! ### The locations of `FT(D)` with attempts as sites of the compiled level -/

section Embed

variable (D : SelectCircuit Out) (zf : Lnk D.prog → Bool) (M : ℕ) (h2 : 2 ≤ D.prog.length)
  {B : Type} [DecidableEq B] (ι : D.Q ↪ B) {a : ℕ} (ha : a - 2 ≤ D.prog.length - 2)

/-- The sites of the compiled level `k` with `M + 1` attempts: the EC gadgets of the links of the
layout of `cutBlk`, with `142` locations per attempt, and the gadgets of the first `a` locations
of `D`, with `57` locations per attempt. -/
abbrev CutSite : Type :=
  HilbertMB.Site (a - 2) (Layout.ULink (cutBlk D h2 ι ha)) (Fin (M + 1) × Fin 142)
    (Fin (M + 1) × Fin 57)

/-- **The site of the compiled level of a location of `FT(D)` with attempts**: the location `e`
of the attempt `i` of the EC gadget of the link `k` of `D` is the location `(i, e)` of the EC
gadget of the link of the layout carrying `k`; the location `g` of the attempt `i` of the gadget
of `j` is the location `(i, g)` of the gadget of the location of `j`. The placeholders and the
locations outside the first `a` locations of `D`, which the compiled level does not keep, go to a
fixed site. -/
noncomputable def eLab : LN D.prog M → CutSite D M h2 ι ha
  | Sum.inl (Sum.inl (k, p)) =>
    match linkOf D h2 ι ha k with
    | some κ => DagExRec.Site.ec κ (p.val.2, p.val.1)
    | none => DagExRec.Site.gad 0 (0, 0)
  | Sum.inl (Sum.inr ⟨j, p⟩) =>
    if h : D.time j < a - 2 + 2 then
      DagExRec.Site.gad ⟨_, h⟩ (p.val.2, Fin.castLE (gadLen_le _) p.val.1)
    else DagExRec.Site.gad 0 (0, 0)
  | Sum.inr _ => DagExRec.Site.gad 0 (0, 0)

/-- A site of `FT(D)` with attempts kept by the compiled level: an EC location of a link carried
by the layout, or a location of the gadget of one of the first `a` locations of `D`. -/
def KeptT : SiteN D.prog M → Prop
  | Sum.inl (k, _) => (linkOf D h2 ι ha k).isSome
  | Sum.inr ⟨j, _⟩ => D.time j < a - 2 + 2

variable {D zf M h2 ι ha}

/-- **The kept sites go to distinct sites of the compiled level.** -/
theorem eLab_inj {t t' : SiteN D.prog M} (ht : KeptT D M h2 ι ha t) (ht' : KeptT D M h2 ι ha t')
    (h : eLab D M h2 ι ha (Sum.inl t) = eLab D M h2 ι ha (Sum.inl t')) : t = t' := by
  rcases t with ⟨k, p⟩ | ⟨j, p⟩ <;> rcases t' with ⟨k', p'⟩ | ⟨j', p'⟩
  · obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨κ', hκ'⟩ := Option.isSome_iff_exists.mp ht'
    simp only [eLab, hκ, hκ'] at h
    obtain ⟨rfl, h2⟩ := DagExRec.Site.ec_injective2 h
    obtain rfl := linkOf_injective hκ hκ'
    simp only [Prod.mk.injEq] at h2
    exact congrArg _ (Prod.ext rfl (Subtype.ext (Prod.ext h2.2 h2.1)))
  · obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.mp ht
    simp only [eLab, hκ, KeptT] at h ht'
    rw [dite_eq_left ht'] at h
    exact absurd h (DagExRec.Site.ec_ne_gad _ _ _ _)
  · obtain ⟨κ', hκ'⟩ := Option.isSome_iff_exists.mp ht'
    simp only [eLab, hκ', KeptT] at h ht
    rw [dite_eq_left ht] at h
    exact absurd h.symm (DagExRec.Site.ec_ne_gad _ _ _ _)
  · simp only [KeptT] at ht ht'
    simp only [eLab, dite_eq_left ht, dite_eq_left ht', DagExRec.Site.gad, Sum.inr.injEq,
      Sigma.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨hjj, hp⟩ := h
    obtain rfl := CSSTower.Circuit.eq_of_time_eq hjj
    have hp' := eq_of_heq hp
    simp only [Prod.mk.injEq] at hp'
    have hpp : p = p' := Subtype.ext (Prod.ext (Fin.castLE_injective _ hp'.2) hp'.1)
    rw [hpp]

end Embed

/-! ### The links of the first locations of a level -/

section CutLinks

variable (D : SelectCircuit Out) (h2 : 2 ≤ D.prog.length) {a : ℕ}
  (ha : a - 2 ≤ D.prog.length - 2)

/-- **Every link leaving one of the first `a` locations of `D` enters a later one of them**, over
all the attempts: its qubit is a qubit of a later one of the first `a` locations, or is routed
into it. -/
def CutLinks : Prop :=
  ∀ k : Lnk D.prog, D.time k.val.1 < a - 2 + 2 →
    ∃ u : Fin (a - 2 + 2), D.time k.val.1 < u.val ∧
      k.val.2 ∈ D.candBlk h2 (CMCircuit.truncEmb ha u)

variable {D h2 ha}

/-- A qubit of one of the first `a` locations of `D` is a qubit of it over all the attempts. -/
theorem mem_candBlk_time {l : D.L} (hl : D.time l < a - 2 + 2) {q : D.Q}
    (hq : (∃ op, (l, op) ∈ D.prog ∧ q ∈ op.supp) ∨
      ∃ p ∈ D.candMoves l, q = p.1 ∨ q = p.2) :
    q ∈ D.candBlk h2 (CMCircuit.truncEmb ha ⟨_, hl⟩) := by
  have hx : D.locAt h2 (CMCircuit.truncEmb ha ⟨_, hl⟩) =
      D.prog[D.time l]'(time_lt_length l) := rfl
  have e : (l, (D.prog[D.time l]'(time_lt_length l)).2) = D.prog[D.time l]'(time_lt_length l) :=
    Prod.ext (getElem_time l).symm rfl
  refine (D.mem_candBlk h2).2 ?_
  rw [hx, ← e]
  rcases hq with ⟨op, hop, hq⟩ | hq
  · left
    have hmem : (l, (D.prog[D.time l]'(time_lt_length l)).2) ∈ D.prog := by
      rw [e]
      exact List.getElem_mem _
    rwa [← CSSTower.Circuit.op_eq_of_mem hop hmem]
  · exact Or.inr hq

/-- **The links of all the locations of `D`.** -/
theorem cutLinks_length (ha' : D.prog.length ≤ a) : CutLinks D h2 ha := by
  intro k hk
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp k.property.2
  obtain ⟨hlt, hop, -⟩ := CSSTower.Circuit.nextUse_eq_some_iff.mp hc
  have hc' : D.time c < a - 2 + 2 := by
    have := time_lt_length c
    omega
  exact ⟨⟨_, hc'⟩, hlt, mem_candBlk_time hc' (Or.inl hop)⟩

end CutLinks

section CutLinksN

variable {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ}

/-- **The copies of the sites come before the placeholders.** -/
theorem time_inl_lt_phStart (t : SiteN D.prog M) :
    (ftN D zf M).time (Sum.inl t) < phStart D zf M := by
  obtain ⟨hm, e⟩ := exists_getElem_time (D := ftN D zf M) (Sum.inl t)
  by_contra hge
  have hx : (ftN D zf M).prog[(ftN D zf M).time (Sum.inl t)]'hm ∈
      (ftN D zf M).prog.drop (phStart D zf M) := by
    rw [List.mem_iff_getElem]
    refine ⟨(ftN D zf M).time (Sum.inl t) - phStart D zf M, by simp; omega, ?_⟩
    rw [List.getElem_drop]
    congr 1
    omega
  have hx' : ((ftN D zf M).prog[(ftN D zf M).time (Sum.inl t)]'hm :
      LN D.prog M × CSSTower.Op (QN D.prog M)) ∈
        (progN M D.basis (ftProg D.prog D.basis zf)).drop (phStart D zf M) := hx
  rw [progN, phStart, List.drop_left] at hx'
  obtain ⟨x', a, i, h⟩ := eq_of_mem_placeholders hx'
  have e' := congrArg Prod.fst h
  rw [e] at e'
  cases e'

/-- A location of `FT(D)` with attempts acting on a qubit of `FT(D)` with a wait is a copy of a
site. -/
theorem exists_inl_of_wait {j : LN D.prog M} {q : FQ D.prog}
    (h : (j, CSSTower.Op.wait (Sum.inl q)) ∈ (ftN D zf M).prog) : ∃ t, j = Sum.inl t := by
  rcases mem_ftN_prog.mp h with ⟨s, -, h'⟩ | ⟨s, x, a, -, h'⟩ | ⟨x, a, i, h'⟩
  · exact ⟨_, (Prod.mk.inj h').1⟩
  · exact ⟨_, (Prod.mk.inj h').1⟩
  · cases CSSTower.Op.wait.inj (Prod.mk.inj h').2

variable (hS : D.IsSwitched) (h2 : 2 ≤ (ftN D zf M).prog.length)
  (ha : phStart D zf M - 2 ≤ (ftN D zf M).prog.length - 2)

include hS in
/-- **The links of the locations of `FT(D)` with attempts before its placeholders**: a link
entering a placeholder leaves an attempt, whose qubit is routed into the next use of its slot
after the switch. -/
theorem cutLinks_ftN (hp : 2 ≤ phStart D zf M) : CutLinks (ftN D zf M) h2 ha := by
  intro k hk
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp k.property.2
  obtain ⟨hlt, ⟨opc, hopc, hqc⟩, -⟩ := CSSTower.Circuit.nextUse_eq_some_iff.mp hc
  by_cases hc' : (ftN D zf M).time c < phStart D zf M - 2 + 2
  · exact ⟨⟨_, hc'⟩, hlt, mem_candBlk_time hc' (Or.inl ⟨opc, hopc, hqc⟩)⟩
  rcases mem_ftN_prog.mp hopc with ⟨s, -, h⟩ | ⟨s, x, a, -, h⟩ | ⟨x, a, i, h⟩
  · exact absurd (time_inl_lt_phStart (zf := zf) (M := M) _) (by rw [← (Prod.mk.inj h).1]; omega)
  · exact absurd (time_inl_lt_phStart (zf := zf) (M := M) _) (by rw [← (Prod.mk.inj h).1]; omega)
  obtain ⟨-, rfl⟩ := Prod.mk.inj h
  have hk2 : k.val.2 = attQ x a (mvQ D.basis x i) := List.mem_singleton.mp hqc
  obtain ⟨opp, hopp, hqp⟩ := CSSTower.Circuit.mem_outs_iff.mp k.property.1
  rw [hk2] at hqp
  rcases use_attQ hopp hqp with ⟨s', hs', -, hz⟩ | ⟨i', hi', hz⟩
  swap
  · have hn := nextUse_placeholder (zf := zf) x a i'
    rw [← hi', ← (Prod.mk.inj hz).1, ← hk2] at hn
    exact absurd (hc.symm.trans hn) (Option.some_ne_none c)
  set ls : LN D.prog M := Sum.inl (embA M (Fin.last M) (chSite x))
  have hle : (ftN D zf M).time k.val.1 ≤ (ftN D zf M).time ls := by
    rw [(Prod.mk.inj hz).1]
    exact time_le_last (siteTime_le_chSite hs') a
  obtain ⟨y, hy, hyl⟩ := (ftN D zf M).exists_mem_prog ls
  have hsel : attSel M D.basis x ∈ (ftN D zf M).sel y.1 := by
    rw [hyl]
    exact mem_sel_attSel x
  obtain ⟨j, hj, hjw⟩ := (isSwitched_ftN D zf M hS y hy _ hsel).2.2.2 _
    (mem_slot_attSel.mpr ⟨i, rfl⟩)
  obtain ⟨t, rfl⟩ := exists_inl_of_wait hjw
  have hu : (ftN D zf M).time (Sum.inl t) < phStart D zf M - 2 + 2 := by
    have := time_inl_lt_phStart (zf := zf) (M := M) t
    omega
  refine ⟨⟨_, hu⟩, ?_, mem_candBlk_time hu (Or.inr ⟨(Sum.inl (mvQ D.basis x i),
    attQ x a (mvQ D.basis x i)), (SelectCircuit.mem_candMoves _).2 ⟨y, hy,
      (SelectCircuit.mem_allMovesAt _).2 ⟨_, hsel, a, ?_⟩, hj⟩, Or.inr hk2⟩)⟩
  · have := (CSSTower.Circuit.nextUse_eq_some_iff.mp hj).1
    rw [hyl] at this
    exact lt_of_le_of_lt hle this
  · change _ ∈ ((List.finRange 7).map fun i => (Sum.inl (mvQ D.basis x i) : QN D.prog M)).zip
      ((List.finRange 7).map fun i => attQ x a (mvQ D.basis x i))
    rw [List.zip_map']
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

end CutLinksN

/-! ### The embedding of the kept locations of `FT(D)` with attempts -/

section EmbedKept

variable {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ} {h2 : 2 ≤ D.prog.length}
  {B : Type} [DecidableEq B] {ι : D.Q ↪ B} {a : ℕ} {ha : a - 2 ≤ D.prog.length - 2}

variable (D M h2 ι ha) in
/-- A site of `FT(D)` kept by the compiled level: a site of an EC gadget of a link carried by
the layout, or a site of the gadget of one of the first `a` locations of `D`. -/
def KeptS : Site D.prog → Prop
  | Sum.inl (k, _) => (linkOf D h2 ι ha k).isSome
  | Sum.inr ⟨j, _⟩ => D.time j < a - 2 + 2

theorem keptT_iff (t : SiteN D.prog M) :
    KeptT D M h2 ι ha t ↔ KeptS D h2 ι ha (PSWiring.proj ecAnc (gadAnc D.prog) t) := by
  rcases t with ⟨k, p⟩ | ⟨j, p⟩ <;> rfl

/-- **The sites of the first `a` locations of `D` are kept**, when the links leaving them enter
later ones. -/
theorem keptS_of_time (hc : CutLinks D h2 ha) {s : Site D.prog}
    (hs : D.time (parent s) < a - 2 + 2) : KeptS D h2 ι ha s := by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · obtain ⟨u, hu, hk⟩ := hc k hs
    exact linkOf_isSome hs ⟨u, hu, Finset.mem_map_of_mem ι hk⟩
  · exact hs

/-- **A location of `FT(D)` with attempts before `keepStart D zf M a`** is a copy of a kept site
of the part replacing the first `a` locations of `D`. -/
theorem exists_kept (hc : CutLinks D h2 ha) (ha2 : 2 ≤ a) {x : ℕ}
    (hx : x < keepStart D zf M a) (hx' : x < (ftN D zf M).prog.length) :
    ∃ t, ((ftN D zf M).prog[x]'hx').1 = Sum.inl t ∧ KeptT D M h2 ι ha t ∧
      D.time (parent (PSWiring.proj ecAnc (gadAnc D.prog) t)) < a := by
  obtain ⟨y, hy, i, hi⟩ := exists_mem_prefixProg hx hx'
  have ht := time_parent_lt_of_mem_prefixProg hy
  refine ⟨_, hi, ?_, by rwa [proj_embA]⟩
  rw [keptT_iff, proj_embA]
  exact keptS_of_time hc (by omega)

theorem lt_length_of_lt_keepStart {x : ℕ} (h : x < keepStart D zf M a - 2 + 2)
    (hK : 2 ≤ keepStart D zf M a) : x < (ftN D zf M).prog.length :=
  lt_of_lt_of_le (by omega) ((keepStart_le_phStart a).trans phStart_le_length)

variable (zf) in
/-- The label of the kept location `x` of `FT(D)` with attempts. -/
noncomputable def labK (hK : 2 ≤ keepStart D zf M a) (x : Fin (keepStart D zf M a - 2 + 2)) :
    LN D.prog M :=
  ((ftN D zf M).prog[x.val]'(lt_length_of_lt_keepStart x.isLt hK)).1

theorem time_labK (hK : 2 ≤ keepStart D zf M a) (x : Fin (keepStart D zf M a - 2 + 2)) :
    (ftN D zf M).time (labK zf hK x) = x.val :=
  time_getElem _

variable (D zf M h2 ι ha) in
/-- **The site of the compiled level of each kept location of `FT(D)` with attempts.** -/
noncomputable def eKeep (hc : CutLinks D h2 ha) (ha2 : 2 ≤ a) (hK : 2 ≤ keepStart D zf M a) :
    Fin (keepStart D zf M a - 2 + 2) ↪ CutSite D M h2 ι ha where
  toFun x := eLab D M h2 ι ha (labK zf hK x)
  inj' x y h := by
    obtain ⟨t, ht, hkt, -⟩ := exists_kept (zf := zf) (ι := ι) hc ha2 (x := x.val) (by omega)
      (lt_length_of_lt_keepStart x.isLt hK)
    obtain ⟨t', ht', hkt', -⟩ := exists_kept (zf := zf) (ι := ι) hc ha2 (x := y.val) (by omega)
      (lt_length_of_lt_keepStart y.isLt hK)
    change eLab D M h2 ι ha (labK zf hK x) = eLab D M h2 ι ha (labK zf hK y) at h
    have hx : labK zf hK x = Sum.inl t := ht
    have hy : labK zf hK y = Sum.inl t' := ht'
    rw [hx, hy] at h
    have e := eLab_inj hkt hkt' h
    subst e
    have := (time_labK hK x).symm.trans (congrArg (ftN D zf M).time (hx.trans hy.symm))
    exact Fin.ext (this.trans (time_labK hK y))

theorem eKeep_apply (hc : CutLinks D h2 ha) (ha2 : 2 ≤ a) (hK : 2 ≤ keepStart D zf M a)
    (x : Fin (keepStart D zf M a - 2 + 2)) :
    eKeep D zf M h2 ι ha hc ha2 hK x = eLab D M h2 ι ha (labK zf hK x) :=
  rfl

end EmbedKept

end Compile

end AGP
