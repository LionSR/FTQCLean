/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.AttemptBlock
import FTQCLean.FT.Tower.Post.AttemptFrameEC

/-!
# The attempt of an error-correction site is a block on fresh qubits

The analogue of `FTQCLean.FT.Tower.Post.AttemptBlock` for the verified ancillas of error
correction (Gottesman, Section 13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7). The
attempt of the `j`-th error correction of a location `L` consists of the selected locations `sel`
of the error-correction fragment. Two conditions on the selected locations make it a block on
fresh qubits of the encoded circuit (`Gadgets.ecBlock`):

* every selected location acts on ancillas of the error correction only (the verified ancillas
  are prepared in fresh qubits, AGP §7);
* every selected location comes before every other location of the error correction (the
  condition under which the selected locations form a well-formed fragment,
  `Frag.restrict_wellFormed`).

The selected locations then form a fragment on the ancillas (`Gadgets.selAnc`), which is also a
block of the fragment `G.ec.restrict sel` of the selected locations on all qubits of error
correction (`Gadgets.selAncBlock`), and the records decoded through any number of levels on the
attempt are those of the attempt circuit (`Gadgets.ecBlock_decN`).

**Scope restriction (ancilla-only verified preparation):** the first condition is not part of
the interface `Gadgets.ECSelRec`; it is a hypothesis here. It holds when the verified ancillas
are prepared and checked on ancillas of their own, as in AGP §7 and Gottesman, Section 13.1.
Documented in `docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1 and
Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7.

## Main definitions

* `FTQCLean.Tower.Gadgets.selAnc`: the selected locations of error correction, on its ancillas.
* `FTQCLean.Tower.Gadgets.ecBlock`: the attempt of an error-correction site as a block.

## Main statements

* `FTQCLean.Tower.Gadgets.ecBlock_decN`: records decoded through `n` levels on the attempt.
* `FTQCLean.Tower.Gadgets.ecBlock_restrict`: fault-free records and flips on the attempt.
-/

open Finset

/-- Pairs of a product of lists with equal first coordinates are pairs of the second list. -/
theorem List.pairwise_product_of {α β : Type*} (R : β → β → Prop) {l₁ : List α} (hl₁ : l₁.Nodup)
    {l₂ : List β} (h : l₂.Pairwise R) :
    (l₁ ×ˢ l₂).Pairwise fun p p' => p.1 = p'.1 → R p.2 p'.2 := by
  induction l₁ with
  | nil => exact List.Pairwise.nil
  | cons a l₁ ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl₁
    rw [List.product_cons, List.pairwise_append, List.pairwise_map]
    refine ⟨List.Pairwise.imp (S := fun b b' => (a, b).1 = (a, b').1 → R (a, b).2 (a, b').2)
      (fun hr _ => hr) h, ih hl, fun p hp p' hp' he => ?_⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hp
    exact (ha (by rw [show a = p'.1 from he]; exact (List.mem_product.1 hp').1)).elim

/-- Selecting a first coordinate and a property of the second in a product of lists. -/
theorem List.filter_product_eq {α β : Type*} [DecidableEq α] (S : β → Bool) {l₁ : List α}
    (hl₁ : l₁.Nodup) {j : α} (hj : j ∈ l₁) (l₂ : List β) :
    (l₁ ×ˢ l₂).filter (fun p => decide (p.1 = j) && S p.2) = (l₂.filter S).map (j, ·) := by
  induction l₁ with
  | nil => simp at hj
  | cons a l₁ ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl₁
    rw [List.product_cons, List.filter_append, List.filter_map]
    by_cases haj : a = j
    · subst haj
      have hrest : (l₁ ×ˢ l₂).filter (fun p => decide (p.1 = a) && S p.2) = [] := by
        refine List.filter_eq_nil_iff.2 fun p hp h => ?_
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ha (h.1 ▸ (List.mem_product.1 hp).1)
      rw [hrest, List.append_nil]
      congr 1
      exact List.filter_congr fun b _ => by simp
    · rw [ih hl ((List.mem_cons.1 hj).resolve_left (Ne.symm haj)),
        List.filter_eq_nil_iff.2 fun b _ h => ?_, List.map_nil, List.nil_append]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq] at h
      exact haj h.1

namespace FTQCLean.Tower

namespace Gadgets

variable (G : Gadgets) (sel : G.ec.Loc → Prop) [DecidablePred sel]

/-- An operation on the ancillas of error correction, from one acting on ancillas only. -/
def ancOf (o : Op (G.B ⊕ G.EAnc)) (h : ∀ j, (o.qubit j).isRight) : Op G.EAnc where
  kind := o.kind
  qubit := ⟨fun j => (o.qubit j).getRight (h j), fun j j' hjj => o.qubit.injective (by
    have := congrArg (Sum.inr (α := G.B)) hjj
    simpa using this)⟩

theorem ancOf_map (o : Op (G.B ⊕ G.EAnc)) (h : ∀ j, (o.qubit j).isRight) :
    (G.ancOf o h).map ⟨Sum.inr, Sum.inr_injective⟩ = o := by
  rcases o with ⟨k, q⟩
  change (⟨k, ((G.ancOf ⟨k, q⟩ h).qubit).trans ⟨Sum.inr, Sum.inr_injective⟩⟩ : Op _) = ⟨k, q⟩
  congr 1
  ext j
  exact Sum.inr_getRight _ _

variable (hanc : ∀ e, sel e → ∀ j, ((G.ec.op e).qubit j).isRight)

/-- **The selected locations of error correction, on its ancillas.** -/
def selAnc : Frag G.EAnc where
  Loc := {e // sel e}
  op e := G.ancOf (G.ec.op e.val) (hanc e.val e.property)
  order := (G.ec.restrict sel).order
  nodup := (G.ec.restrict sel).nodup
  mem_order := (G.ec.restrict sel).mem_order

/-- The selected locations on the ancillas are a block of the selected locations on all the
qubits of error correction. -/
def selAncBlock : (G.ec.restrict sel).Block (G.selAnc sel hanc) where
  loc := Function.Embedding.refl _
  qubit := ⟨Sum.inr, Sum.inr_injective⟩
  op_loc e := (G.ancOf_map _ _).symm
  order_filter := by
    rw [List.filter_eq_self.2 fun l _ => decide_eq_true ⟨l, rfl⟩]
    exact (List.map_id _).symm
  fresh := List.Pairwise.imp (fun _ hl => absurd rfl (hl _)) (G.ec.restrict sel).nodup

variable {Out : Type} {C : Circ Out}

/-- The selected locations of the `j`-th error correction of `L` in the encoded circuit. -/
def selECLoc (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) :
    (G.selAnc sel hanc).Loc ↪ G.EncLoc C where
  toFun e := ⟨L, .inr (j, e.val)⟩
  inj' _ _ h := Subtype.ext (Prod.ext_iff.1 (Sum.inr_injective
    (eq_of_heq (Sigma.mk.inj_iff.1 h).2))).2

/-- The ancillas of the `j`-th error correction of `L` in the encoded circuit. -/
def selECQubit (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) : G.EAnc ↪ G.EncQ C :=
  (⟨Sum.inr, Sum.inr_injective⟩ : G.EAnc ↪ G.B ⊕ G.EAnc).trans (G.embEC C L j)

theorem order_filter_selECLoc (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) :
    (G.compile C).frag.order.filter (fun z => decide (∃ e, G.selECLoc sel hanc L j e = z)) =
      (G.selAnc sel hanc).order.map (G.selECLoc sel hanc L j) := by
  change (C.frag.order.sigma fun L => G.rectOrder (C.frag.op L).kind).filter _ = _
  obtain ⟨R, hR⟩ := List.eq_takeWhile_append_cons (C.frag.mem_order L)
  have hnd := C.frag.nodup
  rw [hR] at hnd
  have hA := (List.nodup_append.1 hnd).2.2
  have hB := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  rw [hR, List.sigma_append, List.sigma_cons, List.filter_append, List.filter_append]
  have hnone : ∀ l : List C.Loc, L ∉ l →
      (l.sigma fun L => G.rectOrder (C.frag.op L).kind).filter
        (fun z => decide (∃ e, G.selECLoc sel hanc L j e = z)) = [] := by
    intro l hl
    refine List.filter_eq_nil_iff.2 fun z hz h => ?_
    obtain ⟨e, rfl⟩ := of_decide_eq_true h
    exact hl (List.mem_sigma.1 hz).1
  rw [hnone _ (fun h => hA L h L List.mem_cons_self rfl), hnone _ hB, List.nil_append,
    List.append_nil, List.filter_map, rectOrder, List.filter_append, List.map_append,
    List.filter_map, List.filter_map]
  have e1 : List.filter (((fun z => decide (∃ e, G.selECLoc sel hanc L j e = z)) ∘ Sigma.mk L) ∘
      Sum.inl) (G.gate (C.frag.op L).kind).order = [] := by
    refine List.filter_eq_nil_iff.2 fun g _ h => ?_
    obtain ⟨e, he⟩ := of_decide_eq_true h
    exact absurd (eq_of_heq (Sigma.mk.inj_iff.1 he).2) Sum.inr_ne_inl
  have e2 : List.filter (((fun z => decide (∃ e, G.selECLoc sel hanc L j e = z)) ∘ Sigma.mk L) ∘
      Sum.inr) (List.finRange (C.frag.op L).kind.outArity ×ˢ G.ec.order) =
      (G.ec.order.filter fun e => decide (sel e)).map (j, ·) := by
    rw [← List.filter_product_eq (fun e => decide (sel e)) (List.nodup_finRange _)
      (List.mem_finRange j)]
    refine List.filter_congr fun p _ => ?_
    rcases p with ⟨j', e⟩
    apply Bool.eq_iff_iff.2
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨e', he'⟩
      have := Prod.ext_iff.1 (Sum.inr_injective (eq_of_heq (Sigma.mk.inj_iff.1 he').2))
      simp only at this
      exact ⟨this.1.symm, this.2 ▸ e'.property⟩
    · rintro ⟨rfl, hs⟩
      exact ⟨⟨e, hs⟩, rfl⟩
  rw [e1, e2, List.map_nil, List.map_nil, List.nil_append, List.map_map, List.map_map,
    ← Frag.restrict_order_map_val, List.map_map]
  rfl

theorem fresh_selECLoc (hfirst : G.ec.order.Pairwise fun e e' => sel e' → sel e) (L : C.Loc)
    (j : Fin (C.frag.op L).kind.outArity) :
    (G.compile C).frag.order.Pairwise fun l l' => (∀ b, G.selECLoc sel hanc L j b ≠ l) →
      (∃ b, G.selECLoc sel hanc L j b = l') →
      Disjoint ((G.compile C).frag.op l).support (univ.map (G.selECQubit L j)) := by
  have hanc' : ∀ {L' : C.Loc} {x : G.RectLoc (C.frag.op L').kind} {q : G.EncQ C},
      q ∈ (G.encOp C ⟨L', x⟩).support → q ∈ univ.map (G.selECQubit L j) →
      ∃ e, (⟨L, .inr (j, e)⟩ : G.EncLoc C) = ⟨L', x⟩ := by
    intro L' x q hq hq'
    obtain ⟨a, -, rfl⟩ := mem_map.1 hq'
    rcases x with g | ⟨j', e⟩
    · change _ ∈ (((G.gate _).op g).map (G.embGate C L')).support at hq
      rw [Op.support_map] at hq
      obtain ⟨p, -, hp⟩ := mem_map.1 hq
      rcases p with ⟨i, b⟩ | a'
      · exact absurd hp Sum.inl_ne_inr
      · change Sum.inr (L', Sum.inl a') = Sum.inr (L, Sum.inr _) at hp
        simp at hp
    · change _ ∈ ((G.ec.op e).map (G.embEC C L' j')).support at hq
      rw [Op.support_map] at hq
      obtain ⟨p, -, hp⟩ := mem_map.1 hq
      rcases p with b | a'
      · exact absurd hp Sum.inl_ne_inr
      · change Sum.inr (L', Sum.inr (Fin.castLE _ j', a')) =
          Sum.inr (L, Sum.inr (Fin.castLE _ j, a)) at hp
        simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, hj, -⟩ := hp
        rw [Fin.castLE_inj] at hj
        exact ⟨e, by rw [hj]⟩
  change (C.frag.order.sigma fun L => G.rectOrder (C.frag.op L).kind).Pairwise _
  refine List.pairwise_sigma _ _ _ (fun L' _ => ?_) (C.frag.nodup.imp ?_)
  · rw [rectOrder, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨(G.gate _).nodup.imp fun {g g'} _ _ hz' => ?_, ?_, ?_⟩
    · obtain ⟨e, he⟩ := hz'
      have h1 : L = L' := congrArg Sigma.fst he
      subst h1
      exact absurd (eq_of_heq (Sigma.mk.inj_iff.1 he).2) Sum.inr_ne_inl
    · refine (List.pairwise_product_of _ (List.nodup_finRange _) hfirst).imp ?_
      rintro ⟨j₁, e₁⟩ ⟨j₂, e₂⟩ hp hz hz'
      obtain ⟨e', he'⟩ := hz'
      have h1 : L = L' := congrArg Sigma.fst he'
      subst h1
      have h2 := Prod.ext_iff.1 (Sum.inr_injective (eq_of_heq (Sigma.mk.inj_iff.1 he').2))
      rw [Finset.disjoint_left]
      intro q hq hq'
      obtain ⟨e, he⟩ := hanc' hq hq'
      have h3 := Prod.ext_iff.1 (Sum.inr_injective (eq_of_heq (Sigma.mk.inj_iff.1 he).2))
      simp only at h2 h3
      have hs : sel e₁ := hp (h3.1.symm.trans h2.1) (h2.2 ▸ e'.property)
      obtain ⟨rfl, rfl⟩ := h3
      exact hz ⟨e, hs⟩ rfl
    · intro z hz z' _ hn _
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hz
      rw [Finset.disjoint_left]
      intro q hq hq'
      obtain ⟨e, he⟩ := hanc' hq hq'
      have h1 : L = L' := congrArg Sigma.fst he
      subst h1
      exact Sum.inr_ne_inl (eq_of_heq (Sigma.mk.inj_iff.1 he).2)
  · rintro L₁ L₂ hne x _ x' _ _ hz'
    obtain ⟨e, he⟩ := hz'
    have h1 : L = L₂ := congrArg Sigma.fst he
    subst h1
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨e', he'⟩ := hanc' hq hq'
    exact hne (congrArg Sigma.fst he').symm

/-- **The attempt of an error-correction site is a block on fresh qubits** of the encoded
circuit (Gottesman, Section 13.1; AGP §7). -/
def ecBlock (hfirst : G.ec.order.Pairwise fun e e' => sel e' → sel e) (L : C.Loc)
    (j : Fin (C.frag.op L).kind.outArity) : (G.compile C).frag.Block (G.selAnc sel hanc) where
  loc := G.selECLoc sel hanc L j
  qubit := G.selECQubit L j
  op_loc e := by
    change (G.ec.op e.val).map (G.embEC C L j) = _
    conv_lhs => rw [← G.ancOf_map (G.ec.op e.val) (hanc e.val e.property)]
    rfl
  order_filter := G.order_filter_selECLoc sel hanc L j
  fresh := G.fresh_selECLoc sel hanc hfirst L j

/-- The attempt of the `j`-th error correction of `L` compiled `n` more times. -/
noncomputable abbrev ecBlockIter (hfirst : G.ec.order.Pairwise fun e e' => sel e' → sel e)
    (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) (n : ℕ) :
    (G.compile^[n] (G.compile C)).frag.Block (G.compile^[n] (G.selAnc sel hanc).circ).frag :=
  Block.iter G n (Y := (G.selAnc sel hanc).circ) (G.ecBlock sel hanc hfirst L j)

/-- **The records decoded on the attempt of an error-correction site.** -/
theorem ecBlock_decN (hfirst : G.ec.order.Pairwise fun e e' => sel e' → sel e) (L : C.Loc)
    (j : Fin (C.frag.op L).kind.outArity) (n : ℕ) (r : (G.compile^[n] (G.compile C)).Loc → F2) :
    G.decN n (G.compile C) r ∘ G.selECLoc sel hanc L j =
      G.decN n (G.selAnc sel hanc).circ (r ∘ (G.ecBlockIter sel hanc hfirst L j n).loc) :=
  Block.decN_loc G n (Y := (G.selAnc sel hanc).circ) (G.ecBlock sel hanc hfirst L j) r

/-- **Fault-free records on the attempt of an error-correction site.** -/
theorem ecBlock_restrict (hfirst : G.ec.order.Pairwise fun e e' => sel e' → sel e) (L : C.Loc)
    (j : Fin (C.frag.op L).kind.outArity) (n : ℕ)
    (F : (G.compile^[n] (G.compile C)).Loc → Symp (G.compile^[n] (G.compile C)).Q F2)
    (hF : ∀ l, Symp.support (F l) ⊆ ((G.compile^[n] (G.compile C)).frag.op l).support)
    {s : (G.compile^[n] (G.compile C)).Loc → F2}
    (hs : (G.compile^[n] (G.compile C)).frag.recLaw s ≠ 0) :
    ∃ s' : (G.compile^[n] (G.selAnc sel hanc).circ).Loc → F2,
      (G.compile^[n] (G.selAnc sel hanc).circ).frag.recLaw s' ≠ 0 ∧
      (s + (G.compile^[n] (G.compile C)).frag.flip F) ∘
          (G.ecBlockIter sel hanc hfirst L j n).loc =
        s' + (G.compile^[n] (G.selAnc sel hanc).circ).frag.flip
          (fun y => Symp.comap (G.ecBlockIter sel hanc hfirst L j n).qubit
            (F ((G.ecBlockIter sel hanc hfirst L j n).loc y))) :=
  (G.ecBlockIter sel hanc hfirst L j n).restrict_add_flip F hF hs

end Gadgets

end FTQCLean.Tower
