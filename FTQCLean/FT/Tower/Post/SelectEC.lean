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
