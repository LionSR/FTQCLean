/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelPrev
import FTQCLean.FT.Tower.Post.SelLevelSite

/-!
# Acceptance at a site depends only on the faults below the site

The acceptance of an attempt at a site `s` of `C`, judged on an effective fault `E` of
`G.compile C` encoded `d` more times (`Gadgets.SiteAcc`), depends only on the faults of the
locations whose slot of `G.compile C` is a selected slot of `s`. At depth `0` the rule reads the
faults of the selected slots of `s`. At depth `d + 1` the record rule reads the decoded record at
the selected slots of `s`,
which is the decoded record of the attempt block encoded `d + 1` times
(`Gadgets.recRule_prep_eq`, `Gadgets.recRule_ec_eq`); on a block on fresh qubits the record
flip is the flip of the faults of the block (`FTQCLean.Tower.Frag.Block.flip_loc`), and the
locations of the encoded block are the locations below its slots
(`Gadgets.Block.exists_iter_loc_iff`).

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9 (an ancilla is accepted or
rejected on its own verification record); Gottesman, *Surviving as a Quantum Computer in a
Classical World*, Section 13.1 and Section 14.5.2.

**Scope restriction (ancilla-only verified preparation):** at error-correction sites the
selected locations act on ancillas only (`hanc`) and come first (`hfirst`); see
`docs/paper-gaps/agp05_postselected_preparation.tex`.

## Main statements

* `FTQCLean.Tower.Gadgets.siteAcc_congr`: acceptance at `s` depends only on the faults below the
  selected slots of `s`.
-/

open Finset

namespace FTQCLean.Tower

namespace Gadgets

variable (G : Gadgets) {Out Out' : Type}

/-- **A record on an encoded block depends only on the faults of the block**: two faults that
agree on the locations of a block encoded `n` times, on the qubits of their locations, shift a
record equally on the block. -/
theorem Block.add_flip_comp_iter_loc (n : ℕ) {X : Circ Out} {Y : Circ Out'}
    (H : X.frag.Block Y.frag) (r : (G.compile^[n] X).Loc → F2)
    (E E' : (G.compile^[n] X).Loc → Symp (G.compile^[n] X).Q F2)
    (hE : ∀ l, Symp.support (E l) ⊆ ((G.compile^[n] X).frag.op l).support)
    (hE' : ∀ l, Symp.support (E' l) ⊆ ((G.compile^[n] X).frag.op l).support)
    (h : ∀ w, E ((Block.iter G n H).loc w) = E' ((Block.iter G n H).loc w)) :
    (r + (G.compile^[n] X).frag.flip E) ∘ (Block.iter G n H).loc =
      (r + (G.compile^[n] X).frag.flip E') ∘ (Block.iter G n H).loc := by
  funext b
  simp only [Function.comp_apply, Pi.add_apply, (Block.iter G n H).flip_loc E hE,
    (Block.iter G n H).flip_loc E' hE', h]

variable (R : G.SelRules) {C : Circ Out}

/-- **Acceptance at a site depends only on the faults below the site** (Aliferis–Gottesman–
Preskill, quant-ph/0504218v3, §7; Gottesman, Section 14.5.2): two effective faults that agree
at every location whose slot of `G.compile C` is a selected slot of `s` are accepted at `s`
together. -/
theorem siteAcc_congr (hC : C.frag.WellFormed)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e) :
    ∀ (d : ℕ) (s : Site C)
      (E E' : (G.compile^[d] (G.compile C)).Loc → Symp (G.compile^[d] (G.compile C)).Q F2),
      (∀ l, Symp.support (E l) ⊆ ((G.compile^[d] (G.compile C)).frag.op l).support) →
      (∀ l, Symp.support (E' l) ⊆ ((G.compile^[d] (G.compile C)).frag.op l).support) →
      (∀ z, IsSelSlot G C R.sel (slotAt G d C z) → siteOf G C (slotAt G d C z) = s →
        E z = E' z) →
      (SiteAcc G R C d s E ↔ SiteAcc G R C d s E')
  | 0, .inl L, E, E', _, _, h => by
    refine forall_congr' fun hL => ?_
    have he : (fun g => E ⟨L, .inl g⟩) = fun g => E' ⟨L, .inl g⟩ :=
      funext fun g => h _ hL rfl
    rw [he]
  | 0, .inr ⟨L, j⟩, E, E', _, _, h => by
    have he : (fun a : {e // R.sel e} => E ⟨L, .inr (j, a.val)⟩) =
        fun a => E' ⟨L, .inr (j, a.val)⟩ :=
      funext fun a => h _ a.property rfl
    simp only [SiteAcc, he]
  | d + 1, .inl L, E, E', hE, hE', h => by
    refine forall_congr' fun r => imp_congr_right fun _ => forall_congr' fun hL => ?_
    have hb : ∀ w, E ((Block.iter G (d + 1) (G.prepBlock hC L hL)).loc w) =
        E' ((Block.iter G (d + 1) (G.prepBlock hC L hL)).loc w) := fun w => by
      obtain ⟨y, hy⟩ := (Block.exists_iter_loc_iff G (d + 1) (G.prepBlock hC L hL) _).1 ⟨w, rfl⟩
      refine h _ ?_ ?_ <;> rw [slotAt, ← hy]
      · exact hL
      · rfl
    have e₁ := recRule_prep_eq G d hC L hL (r + (G.compile^[d + 1] (G.compile C)).frag.flip E)
    have e₂ := recRule_prep_eq G d hC L hL (r + (G.compile^[d + 1] (G.compile C)).frag.flip E')
    rw [Block.add_flip_comp_iter_loc G (d + 1) _ r E E' hE hE' hb, ← e₂] at e₁
    exact iff_of_eq (congrArg (fun ρ => R.accRec _ ρ = true) e₁)
  | d + 1, .inr ⟨L, j⟩, E, E', hE, hE', h => by
    refine forall_congr' fun r => imp_congr_right fun _ => ?_
    have hb : ∀ w, E ((G.ecBlockIter R.sel hanc hfirst L j (d + 1)).loc w) =
        E' ((G.ecBlockIter R.sel hanc hfirst L j (d + 1)).loc w) := fun w => by
      obtain ⟨y, hy⟩ := (Block.exists_iter_loc_iff G (d + 1)
        (Y := (G.selAnc R.sel hanc).circ) (G.ecBlock R.sel hanc hfirst L j) _).1 ⟨w, rfl⟩
      refine h _ ?_ ?_ <;> rw [slotAt, ← hy]
      · exact y.property
      · rfl
    have e₁ := recRule_ec_eq G R d hanc hfirst L j
      (r + (G.compile^[d + 1] (G.compile C)).frag.flip E)
    have e₂ := recRule_ec_eq G R d hanc hfirst L j
      (r + (G.compile^[d + 1] (G.compile C)).frag.flip E')
    rw [Block.add_flip_comp_iter_loc G (d + 1) _ r E E' hE hE' hb, ← e₂] at e₁
    exact iff_of_eq (congrArg (fun ρ => R.ecAccRec ρ = true) e₁)

end Gadgets

end FTQCLean.Tower
