/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.Certificate
import FTQCLean.FT.Tower.Threshold
import FTQCLean.FT.Tower.Tableau.Threshold

/-!
# One level of encoding with repeat-until-success preparations

This file gives the compiled circuit `G.compile C` a selection operation at its encoded
preparations, and proves level reduction for it from a postselected certificate.

**The model** (`Gadgets.selModel`). Every preparation location `L` of `C` is encoded by `m + 1`
attempts of the preparation fragment of its kind, run on disjoint qubits: attempt `0` is the
rectangle's own preparation fragment in `G.compile C`, attempts `1, …, m` are spare copies
(`Gadgets.Spare`). The verification rule `acc` reads each attempt; the first accepted attempt is
used and the others are discarded, and if all are rejected the last one is used (Gottesman,
Section 14.5.2). The locations of the model are those of `G.compile C` and the spare locations
(`Gadgets.SelLoc`); a realization is a Pauli fault at each of them. A fault at a spare location
is written on the qubits of the corresponding location of attempt `0`: the attempts are copies
of one fragment on disjoint qubits, and the used attempt is relabelled onto those qubits. The
outcome distribution of a realization is the one of `G.compile C` with the *effective fault*
(`Gadgets.effFault`): the faults of the used attempt at the preparation fragment, and the given
faults elsewhere.

**Scope restriction (deterministic acceptance):** the acceptance rule reads the flip of the
record of an attempt (`Gadgets.BranchAcc`), so the selection is a function of the fault; this is
the case when the verification detectors are parities that vanish on the ideal records
(Gottesman, Section 13.1). The discarded attempts do not act on the rest of the circuit.
Documented in `docs/paper-gaps/agp05_postselected_preparation.tex`.

**The reduction.** For a fault path `Φ` of the model, the *projected path* `Gadgets.selPath`
puts on every slot of the preparation fragment of `L` the faulty locations of all attempts at
that slot, and all slots when every attempt of `L` has a fault (exhaustion). The bad locations
are those whose truncated exRec in `G.compile C` (`FT.truncBad`) contains `t + 1` locations of
the projected path. A rejected attempt has a fault (`acc_zero`), so if the used attempt of a
preparation is rejected, all attempts have faults and its truncated exRec is bad, as soon as the
preparation fragment has at least `t + 1` locations; at the good ones the used attempt is
accepted, and `Gadgets.hframe_of_isFTPost` applies. The malignant sets of `L` are the sets of
`t + 1` locations of its *extended exRec with attempts* `Gadgets.selExRec` (the exRec of `L` in
`G.compile C` and, if `L` is a preparation, all its spare attempts): a bad exRec has `t + 1`
faulty locations there, taken from the attempts at the faulty slots, or one in each of `t + 1`
attempts when every attempt is faulty.

**The constant.** `selExRec` has at most `exRecBound + m * gateBound` locations, with
`gateBound` the size of the largest gate fragment, so the rate after one level is
`C(exRecBound + m * gateBound, t + 1) q ^ (t + 1)` (`CertificateP.levelReduces_selModel`). This is
the crude count of Gottesman, eq. (14.54) and AGP §3, with all attempts in the exRec; it does
not reach the constant `postConst` of `FTQCLean.FT.Tower.Post.Threshold`, whose malignant sets
use only the attempts up to the used one: the bad locations of a level reduction are a function
of the fault path, while the used attempt is a function of the fault.

**Scope restriction (one level):** the selection acts at the preparations of the outermost
level of encoding; the circuit `C` below is an ordinary circuit. A tower with selection at every
level needs `Gadgets.compile` on circuits with selection, which is not done.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1, Section
14.5.2, Procedure 14.1, Theorems 14.6 and 10.4, eq. (14.54); Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §3, §7 and §9.

## Main statements

* `FTQCLean.Tower.Gadgets.selModel`: the compiled circuit with repeat-until-success preparations.
* `FTQCLean.Tower.Gadgets.CertificateP.levelReduces_selModel`: level reduction of
  `selModel` to `pauliModel C`.
* `FTQCLean.Tower.Gadgets.CertificateP.totalVariationDistance_selModel_le`: the accuracy of one
  level of encoding.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

/-- The preparation locations of a circuit. -/
abbrev PrepSite {Out : Type} (C : Circ Out) : Type :=
  {L : C.Loc // (C.frag.op L).kind.IsPrep}

namespace Gadgets

variable (G : Gadgets) {Out : Type} (C : Circ Out) (m : ℕ)

/-- The size of the largest gate fragment. -/
def gateBound : ℕ := univ.sup fun k => Fintype.card (G.gate k).Loc

/-- The spare attempts: for a preparation location `L` of `C`, attempts `1, …, m` of its
preparation fragment (Gottesman, Section 14.5.2). -/
abbrev Spare : Type := Σ L : PrepSite C, Fin m × (G.gate (C.frag.op L.val).kind).Loc

/-- The locations of the compiled circuit with repeat-until-success preparations: the locations
of `G.compile C` (attempt `0` of every preparation) and the spare attempts. -/
abbrev SelLoc : Type := G.EncLoc C ⊕ G.Spare C m

/-- The location of the slot `g` of the attempt `j` of the preparation `L`. -/
def attLoc (L : PrepSite C) (j : Fin (m + 1)) (g : (G.gate (C.frag.op L.val).kind).Loc) :
    G.SelLoc C m :=
  Fin.cases (motive := fun _ => G.SelLoc C m) (.inl ⟨L.val, .inl g⟩) (fun i => .inr ⟨L, i, g⟩) j

/-- The location of `G.compile C` a location of the model stands for: a spare location stands
for its slot in attempt `0`. -/
def selProj : G.SelLoc C m → G.EncLoc C
  | .inl x => x
  | .inr s => ⟨s.1.val, .inl s.2.2⟩

/-- The operation at a location of the model: that of the location it stands for. -/
def selOp (x : G.SelLoc C m) : Op (G.EncQ C) := G.encOp C (G.selProj C m x)

@[simp] theorem selProj_attLoc (L : PrepSite C) (j : Fin (m + 1))
    (g : (G.gate (C.frag.op L.val).kind).Loc) :
    G.selProj C m (G.attLoc C m L j g) = ⟨L.val, .inl g⟩ := by
  cases j using Fin.cases <;> rfl

theorem attLoc_injective (L : PrepSite C) :
    Function.Injective fun p : Fin (m + 1) × (G.gate (C.frag.op L.val).kind).Loc =>
      G.attLoc C m L p.1 p.2 := by
  rintro ⟨j, g⟩ ⟨j', g'⟩ h
  cases j using Fin.cases <;> cases j' using Fin.cases <;>
    simp_all [attLoc]

variable {G C m}
variable (acc : (k : Kind) → ((G.gate k).Loc → F2) → Bool)

/-- The acceptance of a family of faults on the slots of the preparation fragment of `L`: the
rule `acc` on the flip of its record (Gottesman, Section 13.1). -/
def SlotAcc (L : PrepSite C) (φ : (G.gate (C.frag.op L.val).kind).Loc → Symp (G.EncQ C) F2) :
    Prop :=
  acc _ ((G.gate _).flipIn 0 fun g => Symp.comap (G.embGate C L.val) (φ g)) = true

instance (L : PrepSite C) : DecidablePred (SlotAcc acc L) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

/-- The attempt used at the preparation `L` under the fault `F` (Gottesman, Section 14.5.2). -/
def selAttempt (F : G.SelLoc C m → Symp (G.EncQ C) F2) (L : PrepSite C) : Fin (m + 1) :=
  PrepGadget.select (SlotAcc acc L) fun j g => F (G.attLoc C m L j g)

/-- **The effective fault** on `G.compile C`: at the preparation fragment of a preparation, the
faults of the used attempt; elsewhere, the given faults. -/
def effFault (F : G.SelLoc C m → Symp (G.EncQ C) F2) : G.EncLoc C → Symp (G.EncQ C) F2
  | ⟨L, .inl g⟩ =>
    if h : (C.frag.op L).kind.IsPrep then F (G.attLoc C m ⟨L, h⟩ (selAttempt acc F ⟨L, h⟩) g)
    else F (.inl ⟨L, .inl g⟩)
  | ⟨L, .inr e⟩ => F (.inl ⟨L, .inr e⟩)

theorem effFault_zero : effFault acc (0 : G.SelLoc C m → Symp (G.EncQ C) F2) = 0 := by
  funext x
  rcases x with ⟨L, g | e⟩
  · simp only [effFault]; split_ifs <;> rfl
  · rfl

section Model

variable [Fintype Out] [DecidableEq Out]
variable (G C m)

/-- **The compiled circuit with repeat-until-success preparations** (Gottesman, Section 14.5.2;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7): realizations are Pauli faults on the
locations of `G.compile C` and of the spare attempts, confined to the fault path and acting on
the qubits of their locations; the outcome distribution is the one of `G.compile C` with the
effective fault.

**Scope restriction (deterministic acceptance):** see the module docstring and
`docs/paper-gaps/agp05_postselected_preparation.tex`. -/
noncomputable def selModel : NoisyCircuit (G.SelLoc C m) Out where
  Real Φ := {F : G.SelLoc C m → Symp (G.EncQ C) F2 //
    (∀ x ∉ Φ, F x = 0) ∧ ∀ x, Symp.support (F x) ⊆ (G.selOp C m x).support}
  out r := (G.compile C).out (effFault acc r.val)
  ideal := (G.compile C).out 0
  isProbDist_out r := (G.compile C).isProbDist_out _
  isProbDist_ideal := (G.compile C).isProbDist_out 0
  out_empty r := by
    have h0 : r.val = 0 := funext fun x => r.property.1 x (notMem_empty x)
    change (G.compile C).out (effFault acc r.val) = (G.compile C).out 0
    rw [h0, effFault_zero]
    rfl

end Model

/-! ### The projected fault path -/

open Classical in
/-- Every attempt of the preparation `L` has a faulty location in `Φ`. -/
def Exhausted (Φ : Finset (G.SelLoc C m)) (L : PrepSite C) : Prop :=
  ∀ j, ∃ g, G.attLoc C m L j g ∈ Φ

open Classical in
/-- Membership in the projected path (`selPath`). -/
def InSelPath (Φ : Finset (G.SelLoc C m)) : G.EncLoc C → Prop
  | ⟨L, .inl g⟩ =>
    if h : (C.frag.op L).kind.IsPrep then
      Exhausted Φ ⟨L, h⟩ ∨ ∃ j, G.attLoc C m ⟨L, h⟩ j g ∈ Φ
    else .inl ⟨L, .inl g⟩ ∈ Φ
  | ⟨L, .inr e⟩ => .inl ⟨L, .inr e⟩ ∈ Φ

open Classical in
/-- **The projected fault path** on `G.compile C`: a slot of the preparation fragment of a
preparation is in it if some attempt is faulty at that slot, or if every attempt is faulty;
another location is in it if it is in `Φ`. -/
noncomputable def selPath (Φ : Finset (G.SelLoc C m)) : Finset (G.EncLoc C) :=
  univ.filter (InSelPath Φ)

theorem effFault_eq_zero_of_notMem {Φ : Finset (G.SelLoc C m)}
    {F : G.SelLoc C m → Symp (G.EncQ C) F2} (hF : ∀ x ∉ Φ, F x = 0) {x : G.EncLoc C}
    (hx : x ∉ selPath Φ) : effFault acc F x = 0 := by
  classical
  simp only [selPath, mem_filter, mem_univ, true_and] at hx
  rcases x with ⟨L, g | e⟩
  · simp only [InSelPath] at hx
    simp only [effFault]
    split_ifs with h
    · simp only [h, ↓reduceDIte, not_or, not_exists] at hx
      exact hF _ (hx.2 _)
    · simp only [h, ↓reduceDIte] at hx
      exact hF _ hx
  · exact hF _ hx

theorem support_effFault {F : G.SelLoc C m → Symp (G.EncQ C) F2}
    (hF : ∀ x, Symp.support (F x) ⊆ (G.selOp C m x).support) (x : G.EncLoc C) :
    Symp.support (effFault acc F x) ⊆ (G.encOp C x).support := by
  rcases x with ⟨L, g | e⟩
  · simp only [effFault]
    split_ifs with h
    · have := hF (G.attLoc C m ⟨L, h⟩ (selAttempt acc F ⟨L, h⟩) g)
      rwa [selOp, selProj_attLoc] at this
    · exact hF _
  · exact hF _

/-! ### Locations of extended rectangles -/

/-- A slot of the preparation fragment of `L` lies only in the exRec of `L`. -/
theorem eq_of_inl_mem_exRec {L L' : C.Loc} {g : (G.gate (C.frag.op L).kind).Loc}
    (h : (⟨L, .inl g⟩ : G.EncLoc C) ∈ G.exRec C L') : L = L' := by
  simp only [exRec, mem_union, mem_image, mem_univ, true_and, mem_biUnion] at h
  rcases h with ⟨y, hy⟩ | ⟨i, hi⟩
  · exact (congrArg Sigma.fst hy).symm
  · obtain ⟨L₀, -, hx⟩ := mem_lead.1 hi
    exact absurd (isRight_of_mem_ecOn hx) (by simp)

theorem inl_mem_exRec (L : C.Loc) (g : (G.gate (C.frag.op L).kind).Loc) :
    (⟨L, .inl g⟩ : G.EncLoc C) ∈ G.exRec C L :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ _))

/-- A location of `C` is bad if a set of `t + 1` locations of `Φ` lies in its exRec and in no
other exRec. -/
theorem _root_.FT.mem_truncBad_of_private {Loc₁ Loc₀ : Type*} [DecidableEq Loc₁]
    [DecidableEq Loc₀] (E : Loc₀ → Finset Loc₁) (t : ℕ) {l : List Loc₀} (hl : l.Nodup)
    {Φ : Finset Loc₁} {L : Loc₀} (hL : L ∈ l) {S : Finset Loc₁} (hS : S ⊆ Φ ∩ E L)
    (hdisj : ∀ L', L' ≠ L → Disjoint S (E L')) (hcard : t + 1 ≤ #S) :
    L ∈ FT.truncBad E t l Φ := by
  induction l with
  | nil => simp at hL
  | cons L' l ih =>
    obtain ⟨hL'l, hl'⟩ := List.nodup_cons.1 hl
    simp only [FT.truncBad]
    by_cases he : L' = L
    · subst he
      have hsub : S ⊆ Φ ∩ (E L' \ (FT.truncBad E t l Φ).biUnion E) := by
        intro x hx
        refine mem_inter.2 ⟨(mem_inter.1 (hS hx)).1, mem_sdiff.2 ⟨(mem_inter.1 (hS hx)).2, ?_⟩⟩
        intro hb
        obtain ⟨L'', hL'', hxL''⟩ := mem_biUnion.1 hb
        have hne : L'' ≠ L' := fun h => hL'l (by
          have := FT.truncBad_subset E t l Φ hL''
          rw [h] at this; simpa using this)
        exact disjoint_left.1 (hdisj L'' hne) hx hxL''
      rw [ite_eq_left_iff.2 fun h => absurd (hcard.trans (card_le_card hsub)) h]
      exact mem_insert_self _ _
    · have hLl : L ∈ l := by
        rcases List.mem_cons.1 hL with h | h
        · exact absurd h.symm he
        · exact h
      have := ih hl' hLl
      split_ifs
      · exact mem_insert_of_mem this
      · exact this

/-- **A preparation whose attempts are all faulty is bad** when its preparation fragment has at
least `t + 1` locations: all its slots are in the projected path and in no other exRec. -/
theorem mem_truncBad_of_exhausted {t : ℕ} {Φ : Finset (G.SelLoc C m)} {L : PrepSite C}
    (hex : Exhausted Φ L) (hsize : t + 1 ≤ Fintype.card (G.gate (C.frag.op L.val).kind).Loc) :
    L.val ∈ FT.truncBad (G.exRec C) t C.frag.order (selPath Φ) := by
  classical
  refine FT.mem_truncBad_of_private (G.exRec C) t C.frag.nodup (C.frag.mem_order L.val)
    (S := univ.image fun g => (⟨L.val, .inl g⟩ : G.EncLoc C)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨g, -, rfl⟩ := mem_image.1 hx
    refine mem_inter.2 ⟨?_, inl_mem_exRec L.val g⟩
    simp only [selPath, mem_filter, mem_univ, true_and, InSelPath, L.property, ↓reduceDIte]
    exact Or.inl hex
  · intro L' hne
    refine disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨g, -, rfl⟩ := mem_image.1 hx
    exact (eq_of_inl_mem_exRec hx').symm
  · rw [card_image_of_injective _ (fun g g' h => by simpa using h), card_univ]
    exact hsize

/-! ### Acceptance at the good preparations -/

/-- **A rejected used attempt exhausts the preparation** (Gottesman, Section 14.5.2): if the used
attempt is rejected, every attempt is rejected, and a rejected attempt has a faulty location since
the fault-free fragment is accepted. -/
theorem exhausted_of_not_slotAcc (hacc0 : ∀ k, k.IsPrep → acc k 0 = true)
    {Φ : Finset (G.SelLoc C m)} {F : G.SelLoc C m → Symp (G.EncQ C) F2}
    (hF : ∀ x ∉ Φ, F x = 0) {L : PrepSite C}
    (h : ¬ SlotAcc acc L fun g => F (G.attLoc C m L (selAttempt acc F L) g)) :
    Exhausted Φ L := by
  intro j
  rcases PrepGadget.acc_select_or (SlotAcc acc L) (fun j g => F (G.attLoc C m L j g)) with
    ha | ha
  · exact absurd ha h
  · by_contra hj
    simp only [not_exists] at hj
    apply ha j
    have hz : (fun g => Symp.comap (G.embGate C L.val) (F (G.attLoc C m L j g))) = 0 := by
      funext g
      rw [hF _ (hj g), map_zero]
      rfl
    simp only [SlotAcc, hz, Frag.flipIn_zero_zero]
    exact hacc0 _ L.property

/-- The acceptance of the preparation branch of the effective fault at a preparation is the
acceptance of the used attempt. -/
theorem branchAcc_effFault {F : G.SelLoc C m → Symp (G.EncQ C) F2} {L : C.Loc}
    (hp : (C.frag.op L).kind.IsPrep) (φ : (G.gate (C.frag.op L).kind).Branch)
    (hφ : φ.val = gateFaults (effFault acc F) L) :
    G.BranchAcc acc _ φ ↔
      SlotAcc acc ⟨L, hp⟩ fun g => F (G.attLoc C m ⟨L, hp⟩ (selAttempt acc F ⟨L, hp⟩) g) := by
  have he : gateFaults (effFault acc F) L = fun g =>
      Symp.comap (G.embGate C L) (F (G.attLoc C m ⟨L, hp⟩ (selAttempt acc F ⟨L, hp⟩) g)) := by
    funext g
    simp only [gateFaults, effFault, hp, ↓reduceDIte]
  rw [BranchAcc, SlotAcc, hφ, he]

/-! ### Malignant sets -/

variable (G C m) in
/-- **The extended rectangle with attempts** of `L`: the locations of the model standing for a
location of the exRec of `L` in `G.compile C`, that is the exRec and, for a preparation, its
spare attempts (Gottesman, Definition 10.5 with Section 14.5.2). -/
noncomputable def selExRec (L : C.Loc) : Finset (G.SelLoc C m) :=
  univ.filter fun y => G.selProj C m y ∈ G.exRec C L

open Classical in
/-- The location of the model standing for a location of the projected path: an attempt faulty
at that slot, or the location itself. -/
noncomputable def selLift (Φ : Finset (G.SelLoc C m)) : G.EncLoc C → G.SelLoc C m
  | ⟨L, .inl g⟩ =>
    if h : (C.frag.op L).kind.IsPrep then
      if h' : ∃ j, G.attLoc C m ⟨L, h⟩ j g ∈ Φ then G.attLoc C m ⟨L, h⟩ h'.choose g
      else .inl ⟨L, .inl g⟩
    else .inl ⟨L, .inl g⟩
  | ⟨L, .inr e⟩ => .inl ⟨L, .inr e⟩

theorem selProj_selLift (Φ : Finset (G.SelLoc C m)) (x : G.EncLoc C) :
    G.selProj C m (selLift Φ x) = x := by
  rcases x with ⟨L, g | e⟩
  · simp only [selLift]
    split_ifs
    · exact selProj_attLoc G C m _ _ _
    · rfl
    · rfl
  · rfl

/-- A bad location has a witness of `t + 1` faulty locations in its extended rectangle with
attempts, standing for locations of a given witness in `G.compile C` or for slots of its own
preparation fragment. -/
theorem exists_selWitness {t : ℕ} (htm : t ≤ m) {Φ : Finset (G.SelLoc C m)} {L : C.Loc}
    {w : Finset (G.EncLoc C)} (hw : w ∈ (G.exRec C L).powersetCard (t + 1))
    (hwΦ : w ⊆ selPath Φ) :
    ∃ W : Finset (G.SelLoc C m), W ∈ (selExRec G C m L).powersetCard (t + 1) ∧ W ⊆ Φ ∧
      ∀ y ∈ W, G.selProj C m y ∈ w ∨ ∃ g, G.selProj C m y = ⟨L, .inl g⟩ := by
  classical
  obtain ⟨hwE, hwc⟩ := mem_powersetCard.1 hw
  by_cases hex : ∃ h : (C.frag.op L).kind.IsPrep, Exhausted Φ ⟨L, h⟩
  · obtain ⟨hp, hex⟩ := hex
    choose gj hgj using hex
    set W₀ : Finset (G.SelLoc C m) := univ.image fun j => G.attLoc C m ⟨L, hp⟩ j (gj j)
    have hW₀ : #W₀ = m + 1 := by
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro j j' h
      exact (Prod.ext_iff.1 (attLoc_injective G C m ⟨L, hp⟩ (a₁ := (j, gj j)) (a₂ := (j', gj j'))
        h)).1
    obtain ⟨W, hW, hWc⟩ := exists_subset_card_eq (s := W₀) (n := t + 1) (by omega)
    refine ⟨W, mem_powersetCard.2 ⟨fun y hy => ?_, hWc⟩, fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨j, -, rfl⟩ := mem_image.1 (hW hy)
      simp only [selExRec, mem_filter, mem_univ, true_and, selProj_attLoc]
      exact inl_mem_exRec L _
    · obtain ⟨j, -, rfl⟩ := mem_image.1 (hW hy)
      exact hgj j
    · obtain ⟨j, -, rfl⟩ := mem_image.1 (hW hy)
      exact Or.inr ⟨gj j, selProj_attLoc G C m _ _ _⟩
  · refine ⟨w.image (selLift Φ), mem_powersetCard.2 ⟨fun y hy => ?_, ?_⟩, fun y hy => ?_,
      fun y hy => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      simp only [selExRec, mem_filter, mem_univ, true_and, selProj_selLift]
      exact hwE hx
    · rw [card_image_of_injective _ fun x x' h => by
        simpa [selProj_selLift] using congrArg (G.selProj C m) h]
      exact hwc
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      have hxP := hwΦ hx
      simp only [selPath, mem_filter, mem_univ, true_and] at hxP
      rcases x with ⟨L', g | e⟩
      · obtain rfl := eq_of_inl_mem_exRec (hwE hx)
        simp only [InSelPath] at hxP
        simp only [selLift]
        by_cases hp : (C.frag.op L').kind.IsPrep
        · simp only [hp, ↓reduceDIte] at hxP ⊢
          rcases hxP with hx' | hx'
          · exact absurd ⟨hp, hx'⟩ hex
          · simp only [hx', ↓reduceDIte]
            exact hx'.choose_spec
        · simp only [hp, ↓reduceDIte] at hxP ⊢
          exact hxP
      · exact hxP
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      rw [selProj_selLift]
      exact Or.inl hx

/-- The witnesses of `exists_selWitness` of distinct bad locations are disjoint. -/
theorem disjoint_selWitness {L L' : C.Loc} (hne : L ≠ L') {w w' : Finset (G.EncLoc C)}
    (hw : w ⊆ G.exRec C L) (hw' : w' ⊆ G.exRec C L') (hd : Disjoint w w')
    {W W' : Finset (G.SelLoc C m)}
    (hW : ∀ y ∈ W, G.selProj C m y ∈ w ∨ ∃ g, G.selProj C m y = ⟨L, .inl g⟩)
    (hW' : ∀ y ∈ W', G.selProj C m y ∈ w' ∨ ∃ g, G.selProj C m y = ⟨L', .inl g⟩) :
    Disjoint W W' := by
  refine disjoint_left.2 fun y hy hy' => ?_
  rcases hW y hy with h | ⟨g, hg⟩ <;> rcases hW' y hy' with h' | ⟨g', hg'⟩
  · exact disjoint_left.1 hd h h'
  · rw [hg'] at h
    exact hne (eq_of_inl_mem_exRec (hw h)).symm
  · rw [hg] at h'
    exact hne (eq_of_inl_mem_exRec (hw' h'))
  · rw [hg] at hg'
    exact hne (congrArg Sigma.fst hg')

/-- The size of the extended rectangle with attempts: at most the bound on exRecs plus `m`
copies of the largest gate fragment. -/
theorem card_selExRec_le (L : C.Loc) :
    #(selExRec G C m L) ≤ G.exRecBound + m * G.gateBound := by
  classical
  have hsub : selExRec G C m L ⊆ (G.exRec C L).map Function.Embedding.inl ∪
      (univ.filter fun s : G.Spare C m => s.1.val = L).map Function.Embedding.inr := by
    intro y hy
    simp only [selExRec, mem_filter, mem_univ, true_and] at hy
    rcases y with x | s
    · exact mem_union_left _ (mem_map_of_mem _ hy)
    · refine mem_union_right _ (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, ?_⟩))
      exact eq_of_inl_mem_exRec hy
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_map, card_map]
  refine Nat.add_le_add (G.card_exRec_le C L) ?_
  by_cases hp : (C.frag.op L).kind.IsPrep
  · have himg : (univ.filter fun s : G.Spare C m => s.1.val = L) ⊆
        (univ : Finset (Fin m × (G.gate (C.frag.op L).kind).Loc)).image
          fun p => (⟨⟨L, hp⟩, p⟩ : G.Spare C m) := by
      rintro ⟨⟨L', hp'⟩, p⟩ hs
      obtain rfl : L' = L := (mem_filter.1 hs).2
      exact mem_image_of_mem _ (mem_univ p)
    refine (card_le_card himg).trans (card_image_le.trans ?_)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _
      (le_sup (f := fun k => Fintype.card (G.gate k).Loc) (mem_univ _))
  · have : (univ.filter fun s : G.Spare C m => s.1.val = L) = ∅ :=
      filter_eq_empty_iff.2 fun s _ h => hp (h ▸ s.1.property)
    rw [this, card_empty]
    exact Nat.zero_le _

/-! ### Level reduction -/

section Reduction

variable [Fintype Out] [DecidableEq Out] {t : ℕ}

namespace CertificateP

variable (Γ : G.CertificateP t)

/-- The gadgets of a postselected certificate are fault tolerant with postselected preparations
(Gottesman, Definitions 10.10–10.18 with Section 13.1). -/
theorem isFTPost :
    G.IsFTPost t Γ.V (fun k => ⇑(Γ.w k)) Γ.T (fun k ρ l => G.readout k l ρ)
      (G.BranchAcc Γ.acc) where
  ec := Γ.ec
  gate k hm hp := G.isBlockGPP_GCP_of_transversal k Γ.V t (Γ.gate_transversal k hm hp)
    (Γ.gate_track k hm hp) (Γ.w k) (Γ.gate_action k hm hp) (Γ.w_V k hm hp) (Γ.w_dual k hm hp)
  prepPost := Γ.prepPost
  meas k hk := G.meas_of_decoder Γ.V t k (Γ.str k) (Γ.part k) (Γ.dec k) (Γ.meas_read k hk)
    (Γ.meas_flip k hk) (Γ.part_le k hk) (Γ.dec_V k hk) (Γ.dec_dual k hk) (Γ.meas_single k hk)

/-- **The simulation property with repeat until success** (Gottesman, Lemma 14.5 with Section
14.5.2): a realization of `selModel` on `Φ` has the outcome distribution of a fault of `C` on
the truncated exRecs with `t + 1` locations of the projected path. -/
theorem sim_selModel (hsize : ∀ k, k.IsPrep → t + 1 ≤ Fintype.card (G.gate k).Loc)
    (hC : C.frag.WellFormed) {Φ : Finset (G.SelLoc C m)} (r : (G.selModel C m Γ.acc).Real Φ) :
    ∃ r' : (pauliModel C).Real (FT.truncBad (G.exRec C) t C.frag.order (selPath Φ)),
      (pauliModel C).out r' = (G.selModel C m Γ.acc).out r := by
  have hS := Γ.cert.supportedIn_of Γ.tracked Γ.R Γ.Rec Γ.cert_R Γ.cert_Rec
  have hadm : (G.compile C).frag.Adm (selPath Φ) (effFault Γ.acc r.val) :=
    ⟨fun x hx => effFault_eq_zero_of_notMem Γ.acc r.property.1 hx,
      support_effFault Γ.acc r.property.2⟩
  obtain ⟨F₀, v, hF₀, hv, hcov⟩ := hframe_of_isFTPost Γ.isFTPost Γ.dist Γ.frameLogical
    Γ.tracked hC (fun s hs => hS.recordsIdeal _ hC s hs) (selPath Φ) (effFault Γ.acc r.val) hadm
    (fun L hL hp => by
      rw [branchAcc_effFault Γ.acc hp _ rfl]
      by_contra hna
      exact hL (mem_truncBad_of_exhausted
        (exhausted_of_not_slotAcc Γ.acc Γ.acc_zero r.property.1 hna) (hsize _ hp)))
  exact ⟨⟨F₀, hF₀⟩, (Circ.out_eq_of_frame (G.decode C) (fun _ => rfl)
    ((Γ.cert.isLogical Γ.tracked).simRel hC).sum_decode_recLaw hv hcov).symm⟩

/-- **The level reduction of one level of encoding with repeat-until-success preparations**
(Gottesman, Theorem 14.6 with Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3,
§5, §7 and §9): bad locations are the truncated exRecs with `t + 1` locations of the projected
path, and the malignant sets of `L` are the sets of `t + 1` locations of its extended rectangle
with attempts. -/
noncomputable def selReduction (htm : t ≤ m)
    (hsize : ∀ k, k.IsPrep → t + 1 ≤ Fintype.card (G.gate k).Loc) (hC : C.frag.WellFormed) :
    LevelReduction (G.selModel C m Γ.acc) (pauliModel C) where
  bad Φ := FT.truncBad (G.exRec C) t C.frag.order (selPath Φ)
  malignant L := (selExRec G C m L).powersetCard (t + 1)
  sim r := Γ.sim_selModel hsize hC r
  exists_disjoint_witness Φ := by
    classical
    obtain ⟨g, hg, hd⟩ := FT.exists_disjoint_witness_truncBad (G.exRec C) t C.frag.order
      C.frag.nodup (selPath Φ)
    have hex : ∀ L ∈ FT.truncBad (G.exRec C) t C.frag.order (selPath Φ),
        ∃ W : Finset (G.SelLoc C m), W ∈ (selExRec G C m L).powersetCard (t + 1) ∧ W ⊆ Φ ∧
          ∀ y ∈ W, G.selProj C m y ∈ g L ∨ ∃ g', G.selProj C m y = ⟨L, .inl g'⟩ :=
      fun L hL => exists_selWitness htm (hg L hL).1 (hg L hL).2
    choose! W hW using hex
    refine ⟨W, fun L hL => ⟨(hW L hL).1, (hW L hL).2.1⟩, fun L hL L' hL' hne => ?_⟩
    exact disjoint_selWitness hne (mem_powersetCard.1 (hg L hL).1).1
      (mem_powersetCard.1 (hg L' hL').1).1 (hd L hL L' hL' hne) (hW L hL).2.2 (hW L' hL').2.2

variable {I : Type*} [Fintype I]

/-- **Level reduction with repeat-until-success preparations** (Gottesman, Theorem 14.6 with
Section 14.5.2 and eq. (14.54); Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3, §7 and §9).
For a postselected certificate for `t` errors, `m + 1 ≥ t + 1` attempts per preparation, and
preparation fragments with at least `t + 1` locations, adversarial noise of rate `q` on the
compiled circuit with repeat-until-success preparations is simulated by adversarial noise of
rate `C(exRecBound + m * gateBound, t + 1) q ^ (t + 1)` on `C`.

**Scope restriction (deterministic acceptance; one level):** see the module docstring and
`docs/paper-gaps/agp05_postselected_preparation.tex`. -/
theorem levelReduces_selModel (htm : t ≤ m)
    (hsize : ∀ k, k.IsPrep → t + 1 ≤ Fintype.card (G.gate k).Loc) (hC : C.frag.WellFormed)
    {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (G.selModel C m Γ.acc) (pauliModel C) q
      ((G.exRecBound + m * G.gateBound).choose (t + 1) * q ^ (t + 1)) :=
  (Γ.selReduction htm hsize hC).levelReduces_choose (selExRec G C m) (fun _ => subset_rfl)
    (card_selExRec_le) hq

/-- **The accuracy of one level of encoding with repeat-until-success preparations** (Gottesman,
Theorem 10.4 and eq. (14.57) at level one): noise of rates at most `p` on the compiled circuit
with repeat-until-success preparations gives an output distribution within
`|C| c p ^ (t + 1)` of the ideal output distribution of `C`, with
`c = C(exRecBound + m * gateBound, t + 1)`.

**Scope restriction (deterministic acceptance; one level):** see the module docstring and
`docs/paper-gaps/agp05_postselected_preparation.tex`. -/
theorem totalVariationDistance_selModel_le (htm : t ≤ m)
    (hsize : ∀ k, k.IsPrep → t + 1 ≤ Fintype.card (G.gate k).Loc) (hC : C.frag.WellFormed)
    {p : ℝ} (hp : 0 ≤ p) (ν : AdvNoise (G.selModel C m Γ.acc) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (pauliModel C).ideal ≤
      Fintype.card C.Loc * ((G.exRecBound + m * G.gateBound).choose (t + 1) * p ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := Γ.levelReduces_selModel htm hsize hC hp ν hν
  rw [← hout]
  refine ν'.totalVariationDistance_out_ideal_le_sum_rate.trans ?_
  calc ∑ L, ν'.rate L ≤ ∑ _L : C.Loc, ((G.exRecBound + m * G.gateBound).choose (t + 1) *
        p ^ (t + 1) : ℝ) := sum_le_sum fun L _ => hrate L
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end CertificateP

end Reduction

end Gadgets

end FTQCLean.Tower
