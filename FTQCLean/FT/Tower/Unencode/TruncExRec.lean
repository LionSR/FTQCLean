/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.CompileWellFormed
import FTQCLean.FT.Tower.Gadgets.Locality

/-!
# Good truncated extended rectangles

For a fault path `Φ` of the encoded circuit `compile C`, the locations of `C` whose truncated
exRec has more than `t` faults are `FT.truncBad (G.exRec C) t C.frag.order Φ`. This file
extracts what a good location `L` gives: the faults in its leading error corrections, its gate
fragment and those of its trailing error corrections whose next location is good number at most
`t` (`Gadgets.count_le`; `Gadgets.count_le_one` for `t = 1`). This is the count of the
truncated exRec of Aliferis, Gottesman and Preskill: a trailing error correction is counted in
the exRec of `L` unless the next exRec on its block is bad, in which case it belongs to that
one.

The argument uses the order of the locations of `C` on each qubit: the previous location on a
qubit (`Frag.prev`) determines the next one (`Frag.prev_inj`), and in a well-formed circuit the
first location on a qubit is its only preparation and no location follows a measurement.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218, §§3–5 (truncated exRecs); Gottesman,
*Surviving as a Quantum Computer in a Classical World*, Section 10.1.3 (Definition 10.5) and
Section 14.3; Trivedi, NAT3045 (2026), Part 3, §1.3.

## Main statements

* `FTQCLean.Tower.Frag.prev_inj`: two locations on a qubit with the same previous location are
  equal.
* `FTQCLean.Tower.Gadgets.count_le`: the fault count of a good truncated exRec.
-/

open Finset

namespace FTQCLean.Tower

/-! ### Membership in the bad truncated exRecs -/

namespace FT

variable {Loc₁ Loc₀ : Type*} [DecidableEq Loc₁] [DecidableEq Loc₀]

theorem mem_truncBad_cons {E : Loc₀ → Finset Loc₁} {t : ℕ} {L y : Loc₀} {l : List Loc₀}
    {Φ : Finset Loc₁} : y ∈ _root_.FT.truncBad E t (L :: l) Φ ↔
      (y = L ∧ t + 1 ≤ #(Φ ∩ (E L \ (_root_.FT.truncBad E t l Φ).biUnion E))) ∨
        y ∈ _root_.FT.truncBad E t l Φ := by
  simp only [_root_.FT.truncBad]
  split_ifs with h <;> simp [h]

theorem mem_truncBad_append {E : Loc₀ → Finset Loc₁} {t : ℕ} {y : Loc₀} {l₁ l₂ : List Loc₀}
    {Φ : Finset Loc₁} (hy : y ∉ l₁) :
    y ∈ _root_.FT.truncBad E t (l₁ ++ l₂) Φ ↔ y ∈ _root_.FT.truncBad E t l₂ Φ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append, mem_truncBad_cons, ih fun h => hy (List.mem_cons_of_mem _ h)]
    exact ⟨fun h => h.resolve_left fun h' => hy (h'.1 ▸ List.mem_cons_self), Or.inr⟩

end FT

/-! ### The order of the locations on a qubit -/

namespace Frag

variable {Q : Type} [DecidableEq Q] (P : Frag Q)

/-- The locations before `L`. -/
abbrev pre (L : P.Loc) : List P.Loc := P.order.takeWhile fun x => decide (x ≠ L)

omit [DecidableEq Q] in
theorem order_eq_pre (L : P.Loc) : ∃ B, P.order = P.pre L ++ L :: B :=
  List.eq_takeWhile_append_cons (P.mem_order L)

omit [DecidableEq Q] in
theorem not_mem_pre (L : P.Loc) : L ∉ P.pre L := List.not_mem_takeWhile_ne _ _

omit [DecidableEq Q] in
/-- The locations before `L` determine those before a location `L₁` before `L`. -/
theorem pre_eq_of_mem {L L₁ : P.Loc} (h : L₁ ∈ P.pre L) :
    ∃ Y, P.pre L = P.pre L₁ ++ L₁ :: Y := by
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem h
  obtain ⟨B, hB⟩ := P.order_eq_pre L
  have hord : P.order = X ++ L₁ :: (Y ++ L :: B) := by rw [hB, hXY]; simp
  have hX : L₁ ∉ X := fun hm => by
    have hnd := hord ▸ P.nodup
    exact (List.nodup_append.1 hnd).2.2 _ hm _ List.mem_cons_self rfl
  exact ⟨Y, by rw [hXY, show P.pre L₁ = X from List.takeWhile_ne_of_eq_append hord hX]⟩

omit [DecidableEq Q] in
theorem mem_pre_or {L₁ L₂ : P.Loc} (h : L₁ ≠ L₂) : L₁ ∈ P.pre L₂ ∨ L₂ ∈ P.pre L₁ := by
  obtain ⟨B, hB⟩ := P.order_eq_pre L₂
  have h1 := P.mem_order L₁
  rw [hB, List.mem_append, List.mem_cons] at h1
  rcases h1 with h1 | h1 | h1
  · exact Or.inl h1
  · exact absurd h1 h
  · right
    obtain ⟨B₁, B₂, hB₁⟩ := List.append_of_mem h1
    have hord : P.order = (P.pre L₂ ++ L₂ :: B₁) ++ L₁ :: B₂ := by rw [hB, hB₁]; simp
    have hL : L₁ ∉ P.pre L₂ ++ L₂ :: B₁ := fun hm => by
      have hnd := hord ▸ P.nodup
      exact (List.nodup_append.1 hnd).2.2 _ hm _ List.mem_cons_self rfl
    rw [show P.pre L₁ = _ from List.takeWhile_ne_of_eq_append hord hL]
    exact List.mem_append_right _ List.mem_cons_self

omit [DecidableEq Q] in
theorem pairwise_of_mem_pre {R : P.Loc → P.Loc → Prop} (hR : P.order.Pairwise R) {L L₀ : P.Loc}
    (h : L₀ ∈ P.pre L) : R L₀ L := by
  obtain ⟨B, hB⟩ := P.order_eq_pre L
  rw [hB] at hR
  exact (List.pairwise_append.1 hR).2.2 _ h _ List.mem_cons_self

theorem prev_eq_some {L L₀ : P.Loc} {q : Q} (h : P.prev L q = some L₀) :
    L₀ ∈ P.pre L ∧ q ∈ (P.op L₀).support := by
  have := List.mem_of_getLast? h
  rw [List.mem_filter, decide_eq_true_eq] at this
  exact this

theorem prev_eq_none {L : P.Loc} {q : Q} (h : P.prev L q = none) :
    ∀ L₀ ∈ P.pre L, q ∉ (P.op L₀).support := by
  intro L₀ hL₀ hq
  have := List.getLast?_eq_none_iff.1 h
  have hm : L₀ ∈ (P.pre L).filter fun L' => decide (q ∈ (P.op L').support) :=
    List.mem_filter.2 ⟨hL₀, decide_eq_true hq⟩
  rw [show (P.pre L).filter (fun L' => decide (q ∈ (P.op L').support)) = [] from this] at hm
  exact List.not_mem_nil hm

theorem prev_eq_some_of_mem_pre {L L₁ : P.Loc} {q : Q} (h : L₁ ∈ P.pre L)
    (hq : q ∈ (P.op L₁).support) : ∃ Y L₀, P.pre L = P.pre L₁ ++ L₁ :: Y ∧
      P.prev L q = some L₀ ∧ L₀ ∈ L₁ :: Y := by
  obtain ⟨Y, hY⟩ := P.pre_eq_of_mem h
  have : ((L₁ :: Y).filter fun L' => decide (q ∈ (P.op L').support)) ≠ [] := by
    simp [hq]
  obtain ⟨L₀, hL₀⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 this)
  refine ⟨Y, L₀, hY, ?_, List.mem_filter.1 (List.mem_of_getLast? hL₀) |>.1⟩
  rw [prev, show P.order.takeWhile (· ≠ L) = P.pre L from rfl, hY, List.filter_append,
    List.getLast?_append, hL₀]
  rfl

/-- **The previous location on a qubit determines the next one**: two locations on `q` with
the same previous location on `q` are equal. -/
theorem prev_inj {L₁ L₂ L₀ : P.Loc} {q : Q} (h₁ : q ∈ (P.op L₁).support)
    (h₂ : q ∈ (P.op L₂).support) (e₁ : P.prev L₁ q = some L₀) (e₂ : P.prev L₂ q = some L₀) :
    L₁ = L₂ := by
  have key : ∀ {L₁ L₂ : P.Loc}, L₁ ∈ P.pre L₂ → q ∈ (P.op L₁).support →
      P.prev L₁ q = some L₀ → P.prev L₂ q = some L₀ → False := by
    intro L₁ L₂ hm hq e₁ e₂
    obtain ⟨Y, L₀', hY, e, hmem⟩ := P.prev_eq_some_of_mem_pre hm hq
    rw [e₂, Option.some_inj] at e
    subst e
    have hnd : (P.pre L₂).Nodup := P.nodup.sublist (List.takeWhile_sublist _)
    rw [hY] at hnd
    exact (List.nodup_append.1 hnd).2.2 _ (P.prev_eq_some e₁).1 _ hmem rfl
  by_contra hne
  rcases P.mem_pre_or hne with h | h
  · exact key h h₁ e₁ e₂
  · exact key h h₂ e₂ e₁

/-! ### Well-formed fragments -/

variable {P}

/-- In a well-formed fragment a location that is not a preparation has a previous location on
each of its qubits. -/
theorem QubitWF.prev_ne_none {q : Q} (hq : P.QubitWF q) {L : P.Loc}
    (hL : ¬(P.op L).kind.IsPrep) (hqL : q ∈ (P.op L).support) : P.prev L q ≠ none := by
  intro h
  refine hL (hq.1 L ?_)
  obtain ⟨B, hB⟩ := P.order_eq_pre L
  rw [hB, List.find?_append, List.find?_eq_none.2 fun L₀ hL₀ => by
    simpa using P.prev_eq_none h L₀ hL₀, Option.none_or,
    List.find?_cons_of_pos (by simpa using hqL)]

/-- In a well-formed fragment a preparation has no previous location on its qubits. -/
theorem QubitWF.prev_eq_none_of_isPrep {q : Q} (hq : P.QubitWF q) {L : P.Loc}
    (hL : (P.op L).kind.IsPrep) (hqL : q ∈ (P.op L).support) : P.prev L q = none := by
  by_contra h
  obtain ⟨L₀, hL₀⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨hm, hq₀⟩ := P.prev_eq_some hL₀
  exact (P.pairwise_of_mem_pre hq.2 hm hq₀ hqL).1 hL

/-- In a well-formed fragment no location follows a measurement on a qubit. -/
theorem QubitWF.not_isMeas_of_prev {q : Q} (hq : P.QubitWF q) {L L₀ : P.Loc}
    (hqL : q ∈ (P.op L).support) (h : P.prev L q = some L₀) : ¬(P.op L₀).kind.IsMeas := by
  obtain ⟨hm, hq₀⟩ := P.prev_eq_some h
  exact (P.pairwise_of_mem_pre hq.2 hm hq₀ hqL).2

/-- In a well-formed fragment every qubit has at most one preparation. -/
theorem QubitWF.eq_of_isPrep {q : Q} (hq : P.QubitWF q) {L L' : P.Loc}
    (hL : (P.op L).kind.IsPrep) (hL' : (P.op L').kind.IsPrep) (hqL : q ∈ (P.op L).support)
    (hqL' : q ∈ (P.op L').support) : L = L' := by
  by_contra hne
  rcases P.mem_pre_or hne with h | h
  · exact (P.pairwise_of_mem_pre hq.2 h hqL hqL').1 hL'
  · exact (P.pairwise_of_mem_pre hq.2 h hqL' hqL).1 hL

end Frag

/-! ### The fault count of a good truncated exRec -/

namespace Gadgets

variable {G : Gadgets} {Out : Type} {C : Circ Out}

/-- The number of faulty locations of `F₁` in a set of locations of the encoded circuit. -/
def cnt (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) (S : Finset (G.EncLoc C)) : ℕ :=
  #(S.filter fun x => F₁ x ≠ 0)

/-- The locations of the gate fragment of `L`. -/
def gateSet (L : C.Loc) : Finset (G.EncLoc C) := univ.image fun g => ⟨L, .inl g⟩

/-- The qubit of `C` of the block of the `j`-th error correction of `L`. -/
abbrev ecQ (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) : C.Q :=
  (C.frag.op L).qubit (Fin.castLE (Kind.outArity_le_arity _) j)

/-- The next location on the block of the `j`-th error correction of `L` exists and is not in
`Bad`. -/
def NextGood (Bad : Finset C.Loc) (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) : Prop :=
  ∃ L', L' ∉ Bad ∧ ecQ L j ∈ (C.frag.op L').support ∧ C.frag.prev L' (ecQ L j) = some L

theorem mem_ecOn {L' : C.Loc} {q : C.Q} {x : G.EncLoc C} :
    x ∈ G.ecOn C L' q ↔ ∃ p : Fin (C.frag.op L').kind.outArity × G.ec.Loc,
      ecQ L' p.1 = q ∧ x = ⟨L', .inr p⟩ := by
  simp only [ecOn, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨p, hp, hx⟩ => ⟨p, hp, hx.symm⟩, fun ⟨p, hp, hx⟩ => ⟨p, hp, hx.symm⟩⟩

theorem mem_lead {L : C.Loc} {q : C.Q} {x : G.EncLoc C} :
    x ∈ G.lead C L q ↔ ∃ L₀, C.frag.prev L q = some L₀ ∧ x ∈ G.ecOn C L₀ q := by
  unfold lead
  split
  · simp_all
  · simp_all

/-- The block of an error-correction location. -/
theorem block_eq_of_mem_ecOn {L₀ L₁ : C.Loc} {q q' : C.Q} {x : G.EncLoc C}
    (h : x ∈ G.ecOn C L₀ q) (h' : x ∈ G.ecOn C L₁ q') : L₀ = L₁ ∧ q = q' := by
  obtain ⟨p, hp, rfl⟩ := mem_ecOn.1 h
  obtain ⟨p', hp', he⟩ := mem_ecOn.1 h'
  obtain ⟨rfl, he'⟩ := Sigma.mk.inj_iff.1 he
  rw [heq_eq_eq, Sum.inr.injEq] at he'
  subst he'
  exact ⟨rfl, hp.symm.trans hp'⟩

theorem isRight_of_mem_ecOn {L₀ : C.Loc} {q : C.Q} {x : G.EncLoc C} (h : x ∈ G.ecOn C L₀ q) :
    x.2.isRight := by
  obtain ⟨p, -, rfl⟩ := mem_ecOn.1 h; rfl

theorem fst_of_mem_ecOn {L₀ : C.Loc} {q : C.Q} {x : G.EncLoc C} (h : x ∈ G.ecOn C L₀ q) :
    x.1 = L₀ := by
  obtain ⟨p, -, rfl⟩ := mem_ecOn.1 h; rfl

variable (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) {Φ : Finset (G.EncLoc C)}

open Classical in
/-- **The fault count of a good truncated exRec** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §5 for `t = 1` and §9 for general `t`; Gottesman, Procedure 14.1): if the
truncated exRec of `L` has at most `t` faults, the faults of `F₁` in its leading error
corrections, its gate fragment and the trailing error corrections whose next location is good
number at most `t`. -/
theorem count_le {t : ℕ} (hΦ : ∀ x ∉ Φ, F₁ x = 0) {L : C.Loc}
    (hL : L ∉ _root_.FT.truncBad (G.exRec C) t C.frag.order Φ) :
    ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) + cnt F₁ (gateSet L) +
      ∑ j ∈ univ.filter (NextGood (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) L),
        cnt F₁ (G.ecOn C L (ecQ L j)) ≤ t := by
  set Bad := _root_.FT.truncBad (G.exRec C) t C.frag.order Φ
  obtain ⟨B, hB⟩ := C.frag.order_eq_pre L
  have hnd : (C.frag.pre L ++ L :: B).Nodup := hB ▸ C.frag.nodup
  have hLB : L ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hAB : ∀ x ∈ C.frag.pre L, x ∉ B := fun x hx hxB =>
    (List.nodup_append.1 hnd).2.2 _ hx _ (List.mem_cons_of_mem _ hxB) rfl
  -- the bad locations after `L`
  have hBad : ∀ L' ∈ _root_.FT.truncBad (G.exRec C) t B Φ, L' ∈ B ∧ L' ∈ Bad := by
    intro L' hL'
    have hmB : L' ∈ B := List.mem_toFinset.1 (_root_.FT.truncBad_subset _ _ _ _ hL')
    refine ⟨hmB, ?_⟩
    have hL'A : L' ∉ C.frag.pre L := fun h => hAB _ h hmB
    change L' ∈ _root_.FT.truncBad _ _ C.frag.order Φ
    rw [hB, FT.mem_truncBad_append hL'A, FT.mem_truncBad_cons]
    exact Or.inr hL'
  have hD : #(Φ ∩ (G.exRec C L \ (_root_.FT.truncBad (G.exRec C) t B Φ).biUnion (G.exRec C)))
      ≤ t := by
    have h : L ∉ _root_.FT.truncBad (G.exRec C) t (L :: B) Φ := by
      have := hL
      change L ∉ _root_.FT.truncBad _ _ C.frag.order Φ at this
      rwa [hB, FT.mem_truncBad_append (C.frag.not_mem_pre L)] at this
    rw [FT.mem_truncBad_cons] at h
    push Not at h
    have := h.1 rfl
    omega
  -- the three parts
  set S₁ := univ.biUnion fun i => (G.lead C L ((C.frag.op L).qubit i)).filter (F₁ · ≠ 0)
  set S₂ := (gateSet (G := G) L).filter (F₁ · ≠ 0)
  set S₃ := (univ.filter (NextGood Bad L)).biUnion
    fun j => (G.ecOn C L (ecQ L j)).filter (F₁ · ≠ 0)
  have h₁ : ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) = #S₁ := by
    rw [card_biUnion]
    · rfl
    intro i _ i' _ hii'
    refine disjoint_left.2 fun x hx hx' => hii' ?_
    obtain ⟨L₀, -, hx⟩ := mem_lead.1 (mem_filter.1 hx).1
    obtain ⟨L₀', -, hx'⟩ := mem_lead.1 (mem_filter.1 hx').1
    exact (C.frag.op L).qubit.injective (block_eq_of_mem_ecOn hx hx').2
  have h₃ : ∑ j ∈ univ.filter (NextGood Bad L), cnt F₁ (G.ecOn C L (ecQ L j)) = #S₃ := by
    rw [card_biUnion]
    · rfl
    intro j _ j' _ hjj'
    refine disjoint_left.2 fun x hx hx' => hjj' ?_
    exact Fin.castLE_injective _ ((C.frag.op L).qubit.injective
      (block_eq_of_mem_ecOn (mem_filter.1 hx).1 (mem_filter.1 hx').1).2)
  have hfst₁ : ∀ x ∈ S₁, x.1 ∈ C.frag.pre L := by
    intro x hx
    obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨L₀, hL₀, hx⟩ := mem_lead.1 (mem_filter.1 hx).1
    rw [fst_of_mem_ecOn hx]
    exact (C.frag.prev_eq_some hL₀).1
  have hS₂ : ∀ x ∈ S₂, x.1 = L ∧ ¬x.2.isRight := by
    intro x hx
    obtain ⟨g, -, rfl⟩ := mem_image.1 (mem_filter.1 hx).1
    exact ⟨rfl, by simp⟩
  have hS₃ : ∀ x ∈ S₃, ∃ j, NextGood Bad L j ∧ x ∈ G.ecOn C L (ecQ L j) := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := mem_biUnion.1 hx
    exact ⟨j, (mem_filter.1 hj).2, (mem_filter.1 hx).1⟩
  have hd₁₂ : Disjoint S₁ S₂ := disjoint_left.2 fun x hx hx' =>
    C.frag.not_mem_pre L ((hS₂ x hx').1 ▸ hfst₁ x hx)
  have hd₁₃ : Disjoint S₁ S₃ := disjoint_left.2 fun x hx hx' => by
    obtain ⟨j, -, hj⟩ := hS₃ x hx'
    exact C.frag.not_mem_pre L (fst_of_mem_ecOn hj ▸ hfst₁ x hx)
  have hd₂₃ : Disjoint S₂ S₃ := disjoint_left.2 fun x hx hx' => by
    obtain ⟨j, -, hj⟩ := hS₃ x hx'
    exact (hS₂ x hx).2 (isRight_of_mem_ecOn hj)
  -- the parts lie in the truncated exRec
  have hsub : S₁ ∪ S₂ ∪ S₃ ⊆
      Φ ∩ (G.exRec C L \ (_root_.FT.truncBad (G.exRec C) t B Φ).biUnion (G.exRec C)) := by
    intro x hx
    have hF : F₁ x ≠ 0 := by
      rcases mem_union.1 hx with hx | hx
      · rcases mem_union.1 hx with hx | hx
        · obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx; exact (mem_filter.1 hx).2
        · exact (mem_filter.1 hx).2
      · obtain ⟨j, -, hx⟩ := mem_biUnion.1 hx; exact (mem_filter.1 hx).2
    refine mem_inter.2 ⟨by_contra fun h => hF (hΦ x h), mem_sdiff.2 ⟨?_, fun hm => ?_⟩⟩
    · rcases mem_union.1 hx with hx | hx
      · rcases mem_union.1 hx with hx | hx
        · obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx
          exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, (mem_filter.1 hx).1⟩)
        · obtain ⟨g, -, rfl⟩ := mem_image.1 (mem_filter.1 hx).1
          exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
      · obtain ⟨j, -, hj⟩ := hS₃ x hx
        obtain ⟨p, -, rfl⟩ := mem_ecOn.1 hj
        exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · obtain ⟨L', hL', hx'⟩ := mem_biUnion.1 hm
      obtain ⟨hL'B, hL'Bad⟩ := hBad L' hL'
      have hLL' : L ≠ L' := fun h => hLB (h ▸ hL'B)
      rcases mem_union.1 hx' with hx' | hx'
      · -- `x` is in the rectangle of `L'`
        obtain ⟨r, -, rfl⟩ := mem_image.1 hx'
        rcases mem_union.1 hx with hx | hx
        · rcases mem_union.1 hx with hx | hx
          · exact hAB _ (hfst₁ _ hx) hL'B
          · exact hLL' (hS₂ _ hx).1.symm
        · obtain ⟨j, -, hj⟩ := hS₃ _ hx
          exact hLL' (fst_of_mem_ecOn hj).symm
      · -- `x` is in a leading error correction of `L'`
        obtain ⟨i', -, hx'⟩ := mem_biUnion.1 hx'
        obtain ⟨L₀', hL₀', hx'⟩ := mem_lead.1 hx'
        have hq' : (C.frag.op L').qubit i' ∈ (C.frag.op L').support :=
          mem_map_of_mem _ (mem_univ _)
        rcases mem_union.1 hx with hx | hx
        · rcases mem_union.1 hx with hx | hx
          · obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx
            obtain ⟨L₀, hL₀, hx⟩ := mem_lead.1 (mem_filter.1 hx).1
            obtain ⟨rfl, hqq⟩ := block_eq_of_mem_ecOn hx hx'
            rw [← hqq] at hL₀' hq'
            exact hLL' (C.frag.prev_inj (mem_map_of_mem _ (mem_univ _)) hq' hL₀ hL₀')
          · exact (hS₂ x hx).2 (isRight_of_mem_ecOn hx')
        · obtain ⟨j, ⟨L'', hL'', hq'', hp''⟩, hj⟩ := hS₃ x hx
          obtain ⟨rfl, hqq⟩ := block_eq_of_mem_ecOn hj hx'
          rw [← hqq] at hL₀' hq'
          exact hL'' (C.frag.prev_inj hq'' hq' hp'' hL₀' ▸ hL'Bad)
  calc ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) + cnt F₁ (gateSet L) +
        ∑ j ∈ univ.filter (NextGood Bad L), cnt F₁ (G.ecOn C L (ecQ L j))
      = #(S₁ ∪ S₂ ∪ S₃) := by
        rw [h₁, h₃, card_union_of_disjoint (disjoint_union_left.2 ⟨hd₁₃, hd₂₃⟩),
          card_union_of_disjoint hd₁₂]
        rfl
    _ ≤ t := (card_le_card hsub).trans hD

open Classical in
/-- `Gadgets.count_le` for `t = 1`: a good truncated exRec has at most one fault. -/
theorem count_le_one (hΦ : ∀ x ∉ Φ, F₁ x = 0) {L : C.Loc}
    (hL : L ∉ _root_.FT.truncBad (G.exRec C) 1 C.frag.order Φ) :
    ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) + cnt F₁ (gateSet L) +
      ∑ j ∈ univ.filter (NextGood (_root_.FT.truncBad (G.exRec C) 1 C.frag.order Φ) L),
        cnt F₁ (G.ecOn C L (ecQ L j)) ≤ 1 :=
  count_le F₁ hΦ hL

end Gadgets

end FTQCLean.Tower
