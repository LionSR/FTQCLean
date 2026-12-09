/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.CertificatePE

/-!
# One level of encoding with repeat-until-success ancillas in preparations and error correction

The analogue of `FTQCLean.FT.Tower.Post.Select` when error correction also prepares verified
ancillas (Steane error correction with verified ancillas; Gottesman, Section 13.1 and Section
14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7).

**The model** (`Gadgets.selModelE`). The *selected slots* of `G.compile C` are the locations of
the preparation fragments of the preparations of `C`, and the locations `e` with `sel e` of every
error correction (the verified ancilla preparations inside error correction). A *site* is the
preparation fragment of a preparation, or the selected locations of one error correction. Every
selected slot has `m + 1` attempts (attempt `0` is the slot itself, attempts `1, …, m` are spare
locations, `Gadgets.SpareE`); at every site the first accepted attempt is used, or the last one if
all are rejected (`PrepGadget.select`), with the rule `acc` at a preparation and `ecAcc` at an
error correction. The outcome distribution of a realization is the one of `G.compile C` with the
*effective fault* (`Gadgets.effFaultE`): at a selected slot the fault of the used attempt, the
given fault elsewhere.

**Scope restriction (deterministic acceptance):** as in `Gadgets.selModel`, the acceptance is a
function of the faults of an attempt, and the discarded attempts do not act on the rest of the
circuit. Documented in `docs/paper-gaps/agp_postselected_preparation.tex`.

**The reduction.** The projected path (`Gadgets.selPathE`) contains a selected slot if some
attempt is faulty there, or if every attempt of its site is faulty (the site is *exhausted*) and,
for an error correction, a next location exists on its block. An exhausted site is *owned* by one
location of `C` (`Gadgets.Owns`): the preparation itself, or the next location on the block of the
error correction. That location is bad (`mem_truncBad_of_siteEx`), so at the good locations, and
at the error corrections followed by a good location, the used attempt is accepted and
`Gadgets.hframe_of_isFTPostE` applies. The malignant sets of `L` are the sets of `t + 1`
locations of its *extended exRec with attempts* `Gadgets.selExRecE`, which has at most
`(m + 1) exRecBound` locations; the witnesses are disjoint because the later bad locations are
removed from a truncated exRec (`FT.exists_disjoint_witness_truncBad_later`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1, Section
14.5.2, Theorems 14.6 and 10.4; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3, §7 and §9.

## Main statements

* `FTQCLean.Tower.Gadgets.selModelE`: the compiled circuit with repeat-until-success ancillas.
* `FTQCLean.Tower.Gadgets.CertificatePE.levelReduces_selModelE`: level reduction of
  `selModelE` to `pauliModel C`, at rate `C((m + 1) exRecBound, t + 1) q ^ (t + 1)`.
-/

open Finset PauliFrame

namespace FT

variable {Loc₁ Loc₀ : Type*} [DecidableEq Loc₁] [DecidableEq Loc₀]

/-- `L''` comes after `L` in the list `l`. -/
def After (l : List Loc₀) (L L'' : Loc₀) : Prop := ∃ a b, l = a ++ L :: b ∧ L'' ∈ b

/-- A location is bad if a set of `t + 1` locations of `Φ` lies in its exRec and in the exRec of
no later location (Trivedi, NAT3045 (2026), Part 3, §1.3). -/
theorem mem_truncBad_of_later (E : Loc₀ → Finset Loc₁) (t : ℕ) {l : List Loc₀} (hl : l.Nodup)
    {Φ : Finset Loc₁} {L : Loc₀} (hL : L ∈ l) {S : Finset Loc₁} (hS : S ⊆ Φ ∩ E L)
    (hdisj : ∀ L'', After l L L'' → Disjoint S (E L'')) (hcard : t + 1 ≤ #S) :
    L ∈ truncBad E t l Φ := by
  induction l with
  | nil => simp at hL
  | cons L' l ih =>
    obtain ⟨hL'l, hl'⟩ := List.nodup_cons.1 hl
    simp only [truncBad]
    by_cases he : L' = L
    · subst he
      have hsub : S ⊆ Φ ∩ (E L' \ (truncBad E t l Φ).biUnion E) := by
        intro x hx
        refine mem_inter.2 ⟨(mem_inter.1 (hS hx)).1, mem_sdiff.2 ⟨(mem_inter.1 (hS hx)).2, ?_⟩⟩
        intro hb
        obtain ⟨L'', hL'', hxL''⟩ := mem_biUnion.1 hb
        have hm : L'' ∈ l := by simpa using truncBad_subset E t l Φ hL''
        exact disjoint_left.1 (hdisj L'' ⟨[], l, rfl, hm⟩) hx hxL''
      rw [ite_eq_left_iff.2 fun h => absurd (hcard.trans (card_le_card hsub)) h]
      exact mem_insert_self _ _
    · have hLl : L ∈ l := by
        rcases List.mem_cons.1 hL with h | h
        · exact absurd h.symm he
        · exact h
      have := ih hl' hLl fun L'' ⟨a, b, hab, hb⟩ => hdisj L'' ⟨L' :: a, b, by simp [hab], hb⟩
      split_ifs
      · exact mem_insert_of_mem this
      · exact this

/-- **Disjoint witnesses of bad truncated exRecs, avoiding the later bad exRecs** (Trivedi,
NAT3045 (2026), Part 3, §1.3): `FT.exists_disjoint_witness_truncBad`, with the witness of a bad
location disjoint from the exRecs of the later bad locations. -/
theorem exists_disjoint_witness_truncBad_later (E : Loc₀ → Finset Loc₁) (t : ℕ) (l : List Loc₀)
    (hl : l.Nodup) (Φ : Finset Loc₁) : ∃ g : Loc₀ → Finset Loc₁,
      (∀ L ∈ truncBad E t l Φ, g L ∈ (E L).powersetCard (t + 1) ∧ g L ⊆ Φ) ∧
        (∀ L ∈ truncBad E t l Φ, ∀ L' ∈ truncBad E t l Φ, L ≠ L' → Disjoint (g L) (g L')) ∧
        ∀ L ∈ truncBad E t l Φ, ∀ L' ∈ truncBad E t l Φ, After l L L' → Disjoint (g L) (E L') := by
  induction l with
  | nil => exact ⟨fun _ => ∅, by simp [truncBad], by simp [truncBad], by simp [truncBad]⟩
  | cons L l ih =>
    obtain ⟨hL, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨g, hg, hd, ha⟩ := ih hl'
    have hLB : L ∉ truncBad E t l Φ := fun h => hL (by simpa using truncBad_subset E t l Φ h)
    have hne' : ∀ L' ∈ truncBad E t l Φ, L' ≠ L := fun L' hL' h => hLB (by rw [← h]; exact hL')
    have hafter : ∀ L₁ L₂, After (L :: l) L₁ L₂ → L₁ ≠ L → L₂ ∈ l ∧ After l L₁ L₂ := by
      rintro L₁ L₂ ⟨a, b, hab, hb⟩ hne
      cases a with
      | nil => exact absurd (List.cons.inj hab).1.symm hne
      | cons x a =>
        obtain ⟨-, hab⟩ := List.cons.inj hab
        exact ⟨by rw [hab]; simp [hb], a, b, hab, hb⟩
    have hhead : ∀ L₂, After (L :: l) L L₂ → L₂ ∈ l := by
      rintro L₂ ⟨a, b, hab, hb⟩
      cases a with
      | nil => exact (List.cons.inj hab).2 ▸ hb
      | cons x a =>
        obtain ⟨-, hab⟩ := List.cons.inj hab
        exact absurd (by rw [hab]; simp) hL
    simp only [truncBad]
    split_ifs with hbad
    · obtain ⟨w, hw, hwc⟩ := exists_subset_card_eq hbad
      have key : ∀ L' ∈ truncBad E t l Φ, Disjoint w (E L') := fun L' hL' => by
        refine disjoint_left.mpr fun x hxw hxg => ?_
        exact (mem_sdiff.mp (mem_inter.mp (hw hxw)).2).2 (mem_biUnion.mpr ⟨L', hL', hxg⟩)
      refine ⟨Function.update g L w, fun L' hL' => ?_, fun L₁ h₁ L₂ h₂ hne => ?_,
        fun L₁ h₁ L₂ h₂ h12 => ?_⟩
      · rcases mem_insert.mp hL' with e | hL'
        · rw [e, Function.update_self]
          refine ⟨mem_powersetCard.mpr ⟨fun x hx => ?_, hwc⟩, fun x hx => (mem_inter.mp (hw hx)).1⟩
          exact (mem_sdiff.mp (mem_inter.mp (hw hx)).2).1
        · rw [Function.update_of_ne (hne' _ hL')]
          exact hg L' hL'
      · have key' : ∀ L' ∈ truncBad E t l Φ, Disjoint w (g L') := fun L' hL' =>
          (key L' hL').mono_right (mem_powersetCard.mp (hg L' hL').1).1
        rcases mem_insert.mp h₁ with e₁ | h₁' <;> rcases mem_insert.mp h₂ with e₂ | h₂'
        · exact absurd (e₁.trans e₂.symm) hne
        · rw [e₁, Function.update_self, Function.update_of_ne (hne' _ h₂')]
          exact key' _ h₂'
        · rw [e₂, Function.update_self, Function.update_of_ne (hne' _ h₁')]
          exact (key' _ h₁').symm
        · rw [Function.update_of_ne (hne' _ h₁'), Function.update_of_ne (hne' _ h₂')]
          exact hd L₁ h₁' L₂ h₂' hne
      · rcases mem_insert.mp h₁ with e₁ | h₁'
        · subst e₁
          rw [Function.update_self]
          have hm := hhead L₂ h12
          rcases mem_insert.mp h₂ with e₂ | h₂'
          · exact absurd (e₂ ▸ hm) hL
          · exact key _ h₂'
        · rw [Function.update_of_ne (hne' _ h₁')]
          obtain ⟨hm, h12'⟩ := hafter L₁ L₂ h12 (hne' _ h₁')
          rcases mem_insert.mp h₂ with e₂ | h₂'
          · exact absurd (e₂ ▸ hm) hL
          · exact ha L₁ h₁' L₂ h₂' h12'
    · refine ⟨g, hg, hd, fun L₁ h₁ L₂ h₂ h12 => ?_⟩
      have hne : L₁ ≠ L := hne' _ h₁
      exact ha L₁ h₁ L₂ h₂ (hafter L₁ L₂ h12 hne).2

end FT

namespace FTQCLean.Tower

namespace Frag

variable {Q : Type} [DecidableEq Q] (P : Frag Q)

omit [DecidableEq Q] in
/-- A location before `L''` comes before `L''` in the time order. -/
theorem after_of_mem_pre {L L'' : P.Loc} (h : L ∈ P.pre L'') : _root_.FT.After P.order L L'' := by
  obtain ⟨B, hB⟩ := P.order_eq_pre L''
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem h
  exact ⟨X, Y ++ L'' :: B, by rw [hB, hXY]; simp, by simp⟩

omit [DecidableEq Q] in
/-- A location after `L'` is neither `L'` nor before it. -/
theorem not_mem_pre_of_after {L' L'' : P.Loc} (h : _root_.FT.After P.order L' L'') :
    L'' ≠ L' ∧ L'' ∉ P.pre L' := by
  obtain ⟨a, b, hab, hb⟩ := h
  have hnd := hab ▸ P.nodup
  have hL'a : L' ∉ a := fun hm => (List.nodup_append.1 hnd).2.2 _ hm _ List.mem_cons_self rfl
  rw [show P.pre L' = a from List.takeWhile_ne_of_eq_append hab hL'a]
  refine ⟨fun he => ?_, fun hm => (List.nodup_append.1 hnd).2.2 _ hm _
    (List.mem_cons_of_mem _ hb) rfl⟩
  subst he
  exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 hb

end Frag

namespace Gadgets

variable (G : Gadgets) {Out : Type} (C : Circ Out) (m : ℕ) (sel : G.ec.Loc → Prop)
  [DecidablePred sel]

/-- **The selected slots** of `G.compile C`: the locations of the preparation fragments of the
preparations of `C`, and the selected locations `sel e` of every error correction (Gottesman,
Section 13.1 and Section 14.5.2). -/
def IsSelSlot : G.EncLoc C → Prop
  | ⟨L, .inl _⟩ => (C.frag.op L).kind.IsPrep
  | ⟨_, .inr p⟩ => sel p.2

instance : DecidablePred (IsSelSlot G C sel) := fun x =>
  match x with
  | ⟨L, .inl _⟩ => inferInstanceAs (Decidable (C.frag.op L).kind.IsPrep)
  | ⟨_, .inr p⟩ => inferInstanceAs (Decidable (sel p.2))

/-- The spare attempts: attempts `1, …, m` of every selected slot (Gottesman, Section 14.5.2). -/
abbrev SpareE : Type := {x : G.EncLoc C // IsSelSlot G C sel x} × Fin m

/-- The locations of the compiled circuit with repeat-until-success ancillas: the locations of
`G.compile C` (attempt `0`) and the spare attempts. -/
abbrev SelLocE : Type := G.EncLoc C ⊕ G.SpareE C m sel

/-- The location of `G.compile C` a location of the model stands for. -/
def selProjE : G.SelLocE C m sel → G.EncLoc C
  | .inl x => x
  | .inr s => s.1.1

/-- The attempt of a location of the model. -/
def attIdx : G.SelLocE C m sel → Fin (m + 1)
  | .inl _ => 0
  | .inr s => s.2.succ

/-- The attempt `j` of the selected slot `x`. -/
def attE (x : G.EncLoc C) (hx : IsSelSlot G C sel x) (j : Fin (m + 1)) : G.SelLocE C m sel :=
  Fin.cases (motive := fun _ => G.SelLocE C m sel) (.inl x) (fun i => .inr (⟨x, hx⟩, i)) j

/-- The operation at a location of the model: that of the location it stands for. -/
def selOpE (y : G.SelLocE C m sel) : Op (G.EncQ C) := G.encOp C (G.selProjE C m sel y)

variable {G C m sel}

omit [DecidablePred sel] in
@[simp] theorem selProjE_attE (x : G.EncLoc C) (hx : IsSelSlot G C sel x) (j : Fin (m + 1)) :
    G.selProjE C m sel (attE G C m sel x hx j) = x := by
  cases j using Fin.cases <;> rfl

omit [DecidablePred sel] in
@[simp] theorem attIdx_attE (x : G.EncLoc C) (hx : IsSelSlot G C sel x) (j : Fin (m + 1)) :
    G.attIdx C m sel (attE G C m sel x hx j) = j := by
  cases j using Fin.cases <;> rfl

omit [DecidablePred sel] in
theorem selProjE_attIdx_injective :
    Function.Injective fun y : G.SelLocE C m sel => (G.selProjE C m sel y, G.attIdx C m sel y) := by
  rintro (x | ⟨⟨x, hx⟩, i⟩) (x' | ⟨⟨x', hx'⟩, i'⟩) h <;>
    simp only [selProjE, attIdx, Prod.mk.injEq] at h
  · rw [h.1]
  · exact absurd h.2.symm (Fin.succ_ne_zero _)
  · exact absurd h.2 (Fin.succ_ne_zero _)
  · obtain ⟨rfl, h2⟩ := h
    rw [Fin.succ_inj.1 h2]

variable (acc : (k : Kind) → ((G.gate k).Loc → F2) → Bool)
  (ecAcc : ({e // sel e} → Symp (G.B ⊕ G.EAnc) F2) → Bool)

/-- The acceptance of a family of faults on the selected locations of the `j`-th error
correction of `L`: the rule `ecAcc` on these faults (Gottesman, Section 13.1). -/
def ECSlotAcc (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity)
    (φ : {e // sel e} → Symp (G.EncQ C) F2) : Prop :=
  ecAcc (fun a => Symp.comap (G.embEC C L j) (φ a)) = true

instance (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) :
    DecidablePred (ECSlotAcc ecAcc L j) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

/-- The attempt used at the site of a selected slot under the fault `F` (Gottesman,
Section 14.5.2): the first accepted attempt of the site, or the last one. -/
def useIdx (F : G.SelLocE C m sel → Symp (G.EncQ C) F2) :
    (x : G.EncLoc C) → IsSelSlot G C sel x → Fin (m + 1)
  | ⟨L, .inl _⟩, h => PrepGadget.select (SlotAcc acc ⟨L, h⟩)
      fun i g => F (attE G C m sel ⟨L, .inl g⟩ h i)
  | ⟨L, .inr (j, _)⟩, _ => PrepGadget.select (ECSlotAcc ecAcc L j)
      fun i a => F (attE G C m sel ⟨L, .inr (j, a.1)⟩ a.2 i)

/-- **The effective fault** on `G.compile C`: at a selected slot, the fault of the used attempt;
elsewhere, the given fault. -/
def effFaultE (F : G.SelLocE C m sel → Symp (G.EncQ C) F2) (x : G.EncLoc C) :
    Symp (G.EncQ C) F2 :=
  if h : IsSelSlot G C sel x then F (attE G C m sel x h (useIdx acc ecAcc F x h))
  else F (.inl x)

theorem effFaultE_zero : effFaultE acc ecAcc (0 : G.SelLocE C m sel → Symp (G.EncQ C) F2) = 0 := by
  funext x
  simp only [effFaultE]
  split_ifs <;> rfl

section Model

variable [Fintype Out] [DecidableEq Out]
variable (G C m sel)

/-- **The compiled circuit with repeat-until-success ancillas in preparations and error
correction** (Gottesman, Section 13.1 and Section 14.5.2; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7): realizations are Pauli faults on the locations of `G.compile C` and of
the spare attempts, confined to the fault path and acting on the qubits of their locations; the
outcome distribution is the one of `G.compile C` with the effective fault.

**Scope restriction (deterministic acceptance):** see the module docstring and
`docs/paper-gaps/agp_postselected_preparation.tex`. -/
noncomputable def selModelE : NoisyCircuit (G.SelLocE C m sel) Out where
  Real Φ := {F : G.SelLocE C m sel → Symp (G.EncQ C) F2 //
    (∀ x ∉ Φ, F x = 0) ∧ ∀ x, Symp.support (F x) ⊆ (G.selOpE C m sel x).support}
  out r := (G.compile C).out (effFaultE acc ecAcc r.1)
  ideal := (G.compile C).out 0
  isProbDist_out r := (G.compile C).isProbDist_out _
  isProbDist_ideal := (G.compile C).isProbDist_out 0
  out_empty r := by
    have h0 : r.1 = 0 := funext fun x => r.2.1 x (notMem_empty x)
    change (G.compile C).out (effFaultE acc ecAcc r.1) = (G.compile C).out 0
    rw [h0, effFaultE_zero]
    rfl

end Model

/-! ### Sites, exhaustion and ownership -/

/-- The location `L'` is the next location on the block of the `j`-th error correction of
`L`. -/
def IsNext (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) (L' : C.Loc) : Prop :=
  ecQ L j ∈ (C.frag.op L').support ∧ C.frag.prev L' (ecQ L j) = some L

/-- **The site of a location is exhausted**: every attempt of the site has a faulty location in
`Φ`, and, for an error correction, a next location exists on its block. -/
def SiteEx (Φ : Finset (G.SelLocE C m sel)) : G.EncLoc C → Prop
  | ⟨L, .inl _⟩ => ∃ h : (C.frag.op L).kind.IsPrep, ∀ i, ∃ g, attE G C m sel ⟨L, .inl g⟩ h i ∈ Φ
  | ⟨L, .inr (j, _)⟩ => (∀ i, ∃ a : {e // sel e}, attE G C m sel ⟨L, .inr (j, a.1)⟩ a.2 i ∈ Φ) ∧
      ∃ L', IsNext L j L'

/-- **The owner of the site of a location**: the preparation itself, or the next location on the
block of an error correction. -/
def Owns (L₁ : C.Loc) : G.EncLoc C → Prop
  | ⟨L, .inl _⟩ => L = L₁
  | ⟨L, .inr (j, _)⟩ => IsNext L j L₁

/-- The locations of the site of a location. -/
def siteSlots : G.EncLoc C → Finset (G.EncLoc C)
  | ⟨L, .inl _⟩ => univ.image fun g => ⟨L, .inl g⟩
  | ⟨L, .inr (j, _)⟩ =>
    (univ : Finset {e // sel e}).image fun a => (⟨L, .inr (j, a.1)⟩ : G.EncLoc C)

/-- Some attempt of the selected slot is faulty, or, at another location, the location is. -/
def Hit (Φ : Finset (G.SelLocE C m sel)) (x : G.EncLoc C) : Prop :=
  if h : IsSelSlot G C sel x then ∃ i, attE G C m sel x h i ∈ Φ else .inl x ∈ Φ

open Classical in
/-- **The projected fault path** on `G.compile C`: the selected slots of exhausted sites, the
selected slots with a faulty attempt, and the other locations of `Φ`. -/
noncomputable def selPathE (Φ : Finset (G.SelLocE C m sel)) : Finset (G.EncLoc C) :=
  univ.filter fun x => (IsSelSlot G C sel x ∧ SiteEx Φ x) ∨ Hit Φ x

theorem mem_selPathE {Φ : Finset (G.SelLocE C m sel)} {x : G.EncLoc C} :
    x ∈ selPathE Φ ↔ (IsSelSlot G C sel x ∧ SiteEx Φ x) ∨ Hit Φ x := by
  classical
  simp [selPathE]

theorem effFaultE_eq_zero_of_notMem {Φ : Finset (G.SelLocE C m sel)}
    {F : G.SelLocE C m sel → Symp (G.EncQ C) F2} (hF : ∀ x ∉ Φ, F x = 0) {x : G.EncLoc C}
    (hx : x ∉ selPathE Φ) : effFaultE acc ecAcc F x = 0 := by
  rw [mem_selPathE, not_or] at hx
  have hh := hx.2
  simp only [Hit] at hh
  simp only [effFaultE]
  split_ifs with h
  · simp only [h, ↓reduceDIte, not_exists] at hh
    exact hF _ (hh _)
  · simp only [h, ↓reduceDIte] at hh
    exact hF _ hh

theorem support_effFaultE {F : G.SelLocE C m sel → Symp (G.EncQ C) F2}
    (hF : ∀ x, Symp.support (F x) ⊆ (G.selOpE C m sel x).support) (x : G.EncLoc C) :
    Symp.support (effFaultE acc ecAcc F x) ⊆ (G.encOp C x).support := by
  simp only [effFaultE]
  split_ifs with h
  · have := hF (attE G C m sel x h (useIdx acc ecAcc F x h))
    rwa [selOpE, selProjE_attE] at this
  · exact hF _

theorem mem_support_qubit (L : C.Loc) (i : Fin (C.frag.op L).kind.arity) :
    (C.frag.op L).qubit i ∈ (C.frag.op L).support :=
  mem_map_of_mem _ (mem_univ i)

/-- A location owned by `L₁` lies in the exRec of `L₁`. -/
theorem owns_mem_exRec {L₁ : C.Loc} {x : G.EncLoc C} (h : Owns L₁ x) :
    x ∈ G.exRec C L₁ := by
  rcases x with ⟨L, g | ⟨j, e⟩⟩
  · obtain rfl : L = L₁ := h
    exact inl_mem_exRec L g
  · obtain ⟨hq, hprev⟩ := h
    obtain ⟨i, -, hi⟩ := mem_map.1 hq
    refine mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, mem_lead.2 ⟨L, ?_, ?_⟩⟩)
    · simp only [Function.Embedding.coeFn_mk] at hi
      rw [show (C.frag.op L₁).qubit i = ecQ L j from hi]
      exact hprev
    · exact mem_ecOn.2 ⟨(j, e), hi.symm, rfl⟩

/-- An exRec containing a location owned by `L₂` is the one of `L₂` or of an earlier
location. -/
theorem eq_or_mem_pre_of_owns {L₁ L₂ : C.Loc} {x : G.EncLoc C} (hx : x ∈ G.exRec C L₁)
    (h : Owns L₂ x) : L₁ = L₂ ∨ L₁ ∈ C.frag.pre L₂ := by
  rcases x with ⟨L, g | ⟨j, e⟩⟩
  · obtain rfl : L = L₂ := h
    exact Or.inl (eq_of_inl_mem_exRec hx).symm
  · obtain ⟨hq, hprev⟩ := h
    simp only [exRec, mem_union, mem_image, mem_univ, true_and, mem_biUnion] at hx
    rcases hx with ⟨y, hy⟩ | ⟨i, hi⟩
    · obtain rfl : L₁ = L := congrArg Sigma.fst hy
      exact Or.inr (C.frag.prev_eq_some hprev).1
    · obtain ⟨L₀, hL₀, hx₀⟩ := mem_lead.1 hi
      have hx' : (⟨L, .inr (j, e)⟩ : G.EncLoc C) ∈ G.ecOn C L (ecQ L j) :=
        mem_ecOn.2 ⟨(j, e), rfl, rfl⟩
      obtain ⟨rfl, hqq⟩ := block_eq_of_mem_ecOn hx' hx₀
      rw [← hqq] at hL₀
      exact Or.inl (C.frag.prev_inj (hqq ▸ mem_support_qubit L₁ i) hq hL₀ hprev)

/-- A site has one owner. -/
theorem owns_unique {L₁ L₂ : C.Loc} {x : G.EncLoc C} (h₁ : Owns L₁ x)
    (h₂ : Owns L₂ x) : L₁ = L₂ := by
  rcases x with ⟨L, g | ⟨j, e⟩⟩
  · exact (show L = L₁ from h₁).symm.trans h₂
  · exact C.frag.prev_inj h₁.1 h₂.1 h₁.2 h₂.2

theorem exists_owns_of_siteEx {Φ : Finset (G.SelLocE C m sel)} {x : G.EncLoc C}
    (h : SiteEx Φ x) : ∃ L', Owns L' x := by
  rcases x with ⟨L, g | ⟨j, e⟩⟩
  · exact ⟨L, rfl⟩
  · exact h.2

/-- An exhausted site has a faulty location in each attempt, owned by the owner of the site. -/
theorem exists_attempts_of_siteEx {Φ : Finset (G.SelLocE C m sel)} {x : G.EncLoc C}
    (h : SiteEx Φ x) : ∃ f : Fin (m + 1) → G.SelLocE C m sel, (∀ i, f i ∈ Φ) ∧
      (∀ i, G.attIdx C m sel (f i) = i) ∧
      ∀ i L', Owns L' x → Owns L' (G.selProjE C m sel (f i)) := by
  rcases x with ⟨L, g | ⟨j, e⟩⟩
  · obtain ⟨hp, hex⟩ := h
    choose gi hgi using hex
    exact ⟨fun i => attE G C m sel ⟨L, .inl (gi i)⟩ hp i, hgi, fun i => attIdx_attE _ _ _,
      fun i L' hL' => by simpa [Owns] using hL'⟩
  · obtain ⟨hex, -⟩ := h
    choose a ha using hex
    exact ⟨fun i => attE G C m sel ⟨L, .inr (j, (a i).1)⟩ (a i).2 i, ha,
      fun i => attIdx_attE _ _ _, fun i L' hL' => by simpa [Owns] using hL'⟩

/-- The locations of the site of an exhausted selected slot are exhausted selected slots of the
same owner. -/
theorem siteSlots_spec {Φ : Finset (G.SelLocE C m sel)} {x : G.EncLoc C}
    (hs : IsSelSlot G C sel x) (h : SiteEx Φ x) {z : G.EncLoc C} (hz : z ∈ siteSlots x) :
    IsSelSlot G C sel z ∧ SiteEx Φ z ∧ ∀ L', Owns L' x → Owns L' z := by
  rcases x with ⟨L, g | ⟨j, e⟩⟩
  · obtain ⟨g', -, rfl⟩ := mem_image.1 hz
    exact ⟨hs, h, fun L' hL' => hL'⟩
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hz
    exact ⟨a.2, h, fun L' hL' => hL'⟩

theorem card_siteSlots {x : G.EncLoc C} : #(siteSlots (sel := sel) x) =
    match x with
    | ⟨L, .inl _⟩ => Fintype.card (G.gate (C.frag.op L).kind).Loc
    | ⟨_, .inr _⟩ => Fintype.card {e // sel e} := by
  rcases x with ⟨L, g | ⟨j, e⟩⟩
  · simp only [siteSlots]
    rw [card_image_of_injective _ (fun g g' h => by simpa using h), card_univ]
  · simp only [siteSlots]
    rw [card_image_of_injective _ (fun a a' h => Subtype.ext (by simpa using h)), card_univ]

/-- **The owner of an exhausted site is bad**, when every preparation fragment and the selected
locations of error correction have at least `t + 1` locations: the locations of the site are in
the projected path, in the exRec of the owner and in no exRec of a later location. -/
theorem mem_truncBad_of_siteEx {t : ℕ}
    (hsizeG : ∀ k, k.IsPrep → t + 1 ≤ Fintype.card (G.gate k).Loc)
    (hsizeE : t + 1 ≤ Fintype.card {e // sel e}) {Φ : Finset (G.SelLocE C m sel)}
    {x : G.EncLoc C} (hs : IsSelSlot G C sel x) (h : SiteEx Φ x) {L' : C.Loc}
    (hL' : Owns L' x) :
    L' ∈ _root_.FT.truncBad (G.exRec C) t C.frag.order (selPathE Φ) := by
  refine _root_.FT.mem_truncBad_of_later (G.exRec C) t C.frag.nodup (C.frag.mem_order L')
    (S := siteSlots x) (fun z hz => ?_) (fun L'' hL'' => ?_) ?_
  · obtain ⟨hzs, hze, hzo⟩ := siteSlots_spec hs h hz
    exact mem_inter.2 ⟨mem_selPathE.2 (Or.inl ⟨hzs, hze⟩), owns_mem_exRec (hzo L' hL')⟩
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨-, -, hzo⟩ := siteSlots_spec hs h hz
    obtain ⟨hne, hpre⟩ := C.frag.not_mem_pre_of_after hL''
    rcases eq_or_mem_pre_of_owns hz' (hzo L' hL') with he | he
    · exact hne he
    · exact hpre he
  · rw [card_siteSlots]
    rcases x with ⟨L, g | ⟨j, e⟩⟩
    · exact hsizeG _ hs
    · exact hsizeE
