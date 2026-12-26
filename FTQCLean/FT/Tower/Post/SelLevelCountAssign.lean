/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelCopyBad

/-!
# The count of a good extended rectangle in an arbitrary placement of copies

`Gadgets.countGood_usedBad` bounds the faults of a good extended rectangle for the used
attempts. The same holds in every placement of copies `α` (`Gadgets.IsCopyAssign`): for a fault
on the innermost encoding of `X` encoded `k` times whose faulty locations come from copies, in the
placement `α`, in the fault path `Φ`, the locations whose copy `(L, α L)` is not bad satisfy the
count of a good truncated extended rectangle (`Gadgets.countGood_copyBad`). This is the hypothesis
of the frame simulation `Gadgets.hframe_of_isFTPostE_bad` in the placement `α`; with
`Gadgets.mem_selCopyBad_of_siteEx` it confines the simulated fault of the placement to the bad
copies.

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`, through
`Gadgets.selBelow_of_prev`; documented in `docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9; Gottesman, *Surviving as a
Quantum Computer in a Classical World*, Procedure 14.1 with Section 14.5.2.

## Main statements

* `FTQCLean.Tower.Gadgets.IsCopyAssign.bad`: the locations whose copy in the placement is bad.
* `FTQCLean.Tower.Gadgets.countGood_copyBad`: the count of a good extended rectangle in the
  placement.
-/

open Finset

namespace FTQCLean.Tower

namespace Gadgets

variable {G : Gadgets} {Out : Type} {R : G.SelRules} {m : ℕ} {k : ℕ} {X : Circ Out}
  {α : (G.compile^[k] X).Loc → Fin k → Fin (m + 1)}

open Classical in
/-- **The locations whose copy is bad** in the placement `α`, for the fault path `Φ`. -/
noncomputable def IsCopyAssign.bad (hα : IsCopyAssign G R m k X α) (t : ℕ)
    (Φ : Finset (G.SLoc R m (k + 1) X)) : Finset (G.compile^[k] X).Loc :=
  univ.filter fun L => hα.copy L ∈ G.selCopyBad m R t k X Φ

/-- **The count of a good extended rectangle in a placement** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7 and §9; Gottesman, Procedure 14.1 with Section 14.5.2). Let `c` send every
location of the innermost encoding to a copy of it in the placement `α`, and let `F₁` be a fault
whose faulty locations have their copies in the fault path `Φ`. At every location whose copy is
not bad, the faults of the leading error corrections, the gate fragment and the trailing error
corrections followed by a location whose copy is not bad number at most `t`.

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`; see the module
docstring. -/
theorem countGood_copyBad (hG : G.IsWellFormed)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e) (hX : X.frag.WellFormed)
    (hα : IsCopyAssign G R m k X α) {t : ℕ} {Φ : Finset (G.SLoc R m (k + 1) X)}
    (c : G.EncLoc (G.compile^[k] X) → G.SLoc R m (k + 1) X)
    (hc₁ : ∀ x, (c x).val.1 = G.outerEnc k X x) (hc₂ : ∀ x, Fin.init (c x).val.2 = α x.1)
    (F₁ : G.EncLoc (G.compile^[k] X) → Symp (G.EncQ (G.compile^[k] X)) F2)
    (hF₁ : ∀ x, F₁ x ≠ 0 → c x ∈ Φ) :
    CountGood t F₁ (hα.bad t Φ) := by
  classical
  have hprev := G.selBelow_of_prev R hG hanc hfirst k X hX
  intro L hL
  have hy : hα.copy L ∉ G.selCopyBad m R t k X Φ := by
    simpa [IsCopyAssign.bad] using hL
  obtain ⟨B, hB⟩ := (G.compile^[k] X).frag.order_eq_pre L
  let cL : (G.compile^[k] X).Loc → List (G.SLoc R m k X) := fun L' =>
    (univ.filter fun y : G.SLoc R m k X => y.val.1 = L').toList
  have hcm : ∀ L' y, y ∈ cL L' → y.val.1 = L' := fun L' y h => by
    simpa [cL] using h
  have hyc : hα.copy L ∈ cL L := by simp [cL, IsCopyAssign.copy]
  obtain ⟨c₁, c₂, hc⟩ := List.append_of_mem hyc
  have hord : G.copyOrder m R k X =
      (((G.compile^[k] X).frag.pre L).flatMap cL ++ c₁) ++ hα.copy L :: (c₂ ++ B.flatMap cL) := by
    rw [copyOrder, hB, List.flatMap_append, List.flatMap_cons]
    change _ ++ (cL L ++ _) = _
    rw [hc]
    simp only [List.append_assoc, List.cons_append]
    rfl
  have hnd := hord ▸ G.copyOrder_nodup m R k X
  have hyA : hα.copy L ∉ (((G.compile^[k] X).frag.pre L).flatMap cL ++ c₁) := fun h =>
    (List.nodup_append.1 hnd).2.2 _ h _ List.mem_cons_self rfl
  have hcount : #(Φ ∩ (G.selCopyExRec m R k X (hα.copy L) \
      (_root_.FT.truncBad (G.selCopyExRec m R k X) t (c₂ ++ B.flatMap cL) Φ).biUnion
        (G.selCopyExRec m R k X))) ≤ t := by
    have h := hy
    rw [selCopyBad, hord, FT.mem_truncBad_append hyA, FT.mem_truncBad_cons] at h
    push Not at h
    have := h.1 rfl
    omega
  have hlater : ∀ y' ∈ _root_.FT.truncBad (G.selCopyExRec m R k X) t (c₂ ++ B.flatMap cL) Φ,
      y' ∈ G.selCopyBad m R t k X Φ ∧ y' ≠ hα.copy L ∧ (y'.val.1 = L ∨ y'.val.1 ∈ B) := by
    intro y' hy'
    have hm : y' ∈ c₂ ++ B.flatMap cL :=
      List.mem_toFinset.1 (_root_.FT.truncBad_subset _ _ _ _ hy')
    have hA : y' ∉ (((G.compile^[k] X).frag.pre L).flatMap cL ++ c₁) := fun h =>
      (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_cons_of_mem _ hm) rfl
    have hne : y' ≠ hα.copy L := fun h =>
      (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 (h ▸ hm)
    refine ⟨?_, hne, ?_⟩
    · rw [selCopyBad, hord, FT.mem_truncBad_append hA, FT.mem_truncBad_cons]
      exact Or.inr hy'
    · rcases List.mem_append.1 hm with h | h
      · exact Or.inl (hcm L y' (hc ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h)))
      · obtain ⟨L'', hL'', h⟩ := List.mem_flatMap.1 h
        exact Or.inr (hcm L'' y' h ▸ hL'')
  let D := B.toFinset.filter (· ∈ hα.bad t Φ)
  refine count_le_of_later F₁ (Φ := univ.filter fun x => F₁ x ≠ 0)
    (fun x hx => by simpa using hx) hB (D := D)
    (fun L' h => by
      rw [mem_filter, List.mem_toFinset] at h
      exact h) ?_
  refine le_trans ?_ hcount
  refine card_le_card_of_injOn c ?_ ?_
  · intro x hx
    rw [mem_coe, mem_inter, mem_filter, mem_sdiff] at hx
    obtain ⟨⟨-, hF⟩, hxE, hxD⟩ := hx
    have hxz : G.innerEnc k X (c x).val.1 = x := by rw [hc₁]; exact G.innerEnc_outerEnc k X x
    have hcomp : ∀ y' : G.SLoc R m k X, c x ∈ G.selCopyExRec m R k X y' ↔
        x ∈ G.exRec (G.compile^[k] X) y'.val.1 ∧
          SelCompat G m R k X x.1 y'.val.1 (α x.1) y'.val.2 := by
      intro y'
      rw [selCopyExRec, mem_filter, hxz, hc₂]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    refine mem_coe.2 (mem_inter.2 ⟨hF₁ _ hF, mem_sdiff.2
      ⟨(hcomp _).2 ⟨hxE, hα.compat x.1 L⟩, fun hm => ?_⟩⟩)
    obtain ⟨y', hy', hxy'⟩ := mem_biUnion.1 hm
    obtain ⟨hbad', hne', hL'⟩ := hlater y' hy'
    obtain ⟨hxE', hc'⟩ := (hcomp y').1 hxy'
    have heq : y'.val.2 = α y'.val.1 :=
      eq_of_selCompat G R m k X x.1 y'.val.1 (α x.1) _ _ y'.property (hα.attOK _)
        (selBelow_of_mem_exRec hprev hxE') hc' (hα.compat x.1 y'.val.1)
    have hy'eq : y' = hα.copy y'.val.1 := Subtype.ext (Prod.ext rfl heq)
    rcases hL' with h | h
    · exact hne' (by rw [hy'eq, h])
    · refine hxD (mem_biUnion.2 ⟨y'.val.1, mem_filter.2 ⟨List.mem_toFinset.2 h, ?_⟩, hxE'⟩)
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [← hy'eq]
      exact hbad'
  · intro x _ x' _ h
    have h1 : (c x).val.1 = (c x').val.1 := congrArg (fun w => w.val.1) h
    rw [hc₁, hc₁] at h1
    rw [← G.innerEnc_outerEnc k X x, ← G.innerEnc_outerEnc k X x', h1]

end Gadgets

end FTQCLean.Tower
