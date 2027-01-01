/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.BlockCompile
import FTQCLean.FT.Tower.Post.AttemptFrame
import FTQCLean.FT.Tower.Gadgets.CompileWellFormed

/-!
# The attempt of a preparation is a block on fresh qubits

Let `L` be a preparation of a well-formed circuit `C`. In the encoded circuit `G.compile C` the
gate fragment of the rectangle of `L` (the preparation of an encoded block, Gottesman,
Section 13.1) is the fragment `G.gate k` on the blocks of the qubit of `L` and on the ancillas of
`L`. It is a block on fresh qubits of `G.compile C` (`Gadgets.prepBlock`):

* its locations come first in the rectangle of `L`, in their own time order;
* a location of `G.compile C` before it belongs to a rectangle of an earlier location of `C`,
  which does not act on the qubit of `L` since `L` prepares it (Gottesman, Definition 10.1), and
  which has ancillas of its own.

With the encoding of blocks (`Gadgets.Block.iter`) this identifies the rectangles of the attempt
inside the main circuit compiled `n` more times with those of the standalone attempt circuit
`(G.gate k).circ` compiled `n` times, and the records decoded through `n` levels agree there
(`Gadgets.prepBlock_decN`). A fault-free record of the main circuit restricts to a fault-free
record of the compiled attempt, and the flips of faults agree (`Gadgets.prepBlock_restrict`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1,
Section 10.1.3 and Section 13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9.

## Main definitions

* `FTQCLean.Tower.Gadgets.prepBlock`: the attempt of a preparation as a block.

## Main statements

* `FTQCLean.Tower.Gadgets.prepBlock_decN`: records decoded through `n` levels on the attempt.
* `FTQCLean.Tower.Gadgets.prepBlock_restrict`: fault-free records and flips on the attempt.
-/

open Finset

namespace FTQCLean.Tower

namespace Frag

variable {Q : Type} [DecidableEq Q] {P : Frag Q}

/-- In a well-formed fragment, no location before a preparation acts on its qubits. -/
theorem WellFormed.pairwise_prep (hP : P.WellFormed) (L : P.Loc) (hL : (P.op L).kind.IsPrep) :
    P.order.Pairwise fun L' L'' => L' ≠ L'' ∧ (L'' = L → ∀ q ∈ (P.op L).support,
      q ∉ (P.op L').support) := by
  have hwf := (P.wellFormed_iff).1 hP
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  refine ⟨(List.pairwise_iff_getElem.1 P.nodup) i j hi hj hij, ?_⟩
  rintro rfl q hq hq'
  exact ((List.pairwise_iff_getElem.1 (hwf q).2) i j hi hj hij hq' hq).1 hL

end Frag

namespace Gadgets

variable (G : Gadgets) {Out : Type} (C : Circ Out)

/-- The locations of the gate fragment of `L` in the encoded circuit. -/
def gateLoc (L : C.Loc) : (G.gate (C.frag.op L).kind).Loc ↪ G.EncLoc C where
  toFun g := ⟨L, .inl g⟩
  inj' _ _ h := Sum.inl_injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2)

theorem exists_gateLoc_iff (L : C.Loc) (z : G.EncLoc C) :
    (∃ g, G.gateLoc C L g = z) ↔ z.1 = L ∧ ∀ y, ⟨L, .inr y⟩ ≠ z := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨rfl, fun y h => ?_⟩
    exact Sum.inr_ne_inl (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  · rcases z with ⟨L', x⟩
    rintro ⟨rfl, h⟩
    rcases x with g | y
    · exact ⟨g, rfl⟩
    · exact absurd rfl (h y)

variable {C}

theorem order_filter_gateLoc (L : C.Loc) :
    (G.compile C).frag.order.filter (fun z => decide (∃ g, G.gateLoc C L g = z)) =
      (G.gate (C.frag.op L).kind).order.map (G.gateLoc C L) := by
  change (C.frag.order.sigma fun L => G.rectOrder (C.frag.op L).kind).filter _ = _
  obtain ⟨R, hR⟩ := List.eq_takeWhile_append_cons (C.frag.mem_order L)
  have hnd := C.frag.nodup
  rw [hR] at hnd
  have hA := (List.nodup_append.1 hnd).2.2
  have hB := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  rw [hR, List.sigma_append, List.sigma_cons, List.filter_append, List.filter_append]
  have hnone : ∀ l : List C.Loc, L ∉ l →
      (l.sigma fun L => G.rectOrder (C.frag.op L).kind).filter
        (fun z => decide (∃ g, G.gateLoc C L g = z)) = [] := by
    intro l hl
    refine List.filter_eq_nil_iff.2 fun z hz h => ?_
    obtain ⟨g, rfl⟩ := of_decide_eq_true h
    exact hl (List.mem_sigma.1 hz).1
  rw [hnone _ (fun h => hA L h L List.mem_cons_self rfl), hnone _ hB, List.nil_append,
    List.append_nil, List.filter_map, rectOrder, List.filter_append, List.map_append,
    List.filter_map, List.filter_map]
  have e1 : List.filter (((fun z => decide (∃ g, G.gateLoc C L g = z)) ∘ Sigma.mk L) ∘
      Sum.inl) (G.gate (C.frag.op L).kind).order = (G.gate (C.frag.op L).kind).order :=
    List.filter_eq_self.2 fun g _ => decide_eq_true ⟨g, rfl⟩
  have e2 : List.filter (((fun z => decide (∃ g, G.gateLoc C L g = z)) ∘ Sigma.mk L) ∘
      Sum.inr) (List.finRange (C.frag.op L).kind.outArity ×ˢ G.ec.order) = [] := by
    refine List.filter_eq_nil_iff.2 fun y _ h => ?_
    obtain ⟨g, hg⟩ := of_decide_eq_true h
    exact absurd (eq_of_heq (Sigma.mk.inj_iff.1 hg).2) Sum.inl_ne_inr
  rw [e1, e2, List.map_nil, List.map_nil, List.append_nil, List.map_map]
  rfl

theorem fresh_gateLoc (hC : C.frag.WellFormed) (L : C.Loc) (hL : (C.frag.op L).kind.IsPrep) :
    (G.compile C).frag.order.Pairwise fun l l' => (∀ b, G.gateLoc C L b ≠ l) →
      (∃ b, G.gateLoc C L b = l') →
      Disjoint ((G.compile C).frag.op l).support (univ.map (G.embGate C L)) := by
  change (C.frag.order.sigma fun L => G.rectOrder (C.frag.op L).kind).Pairwise _
  refine List.pairwise_sigma _ _ _ (fun L' _ => ?_) ((hC.pairwise_prep L hL).imp ?_)
  · rw [rectOrder, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨(G.gate _).nodup.imp fun {g g'} _ hz hz' => ?_, ?_, ?_⟩
    · obtain ⟨g'', hg''⟩ := hz'
      have h1 : L = L' := congrArg Sigma.fst hg''
      subst h1
      exact absurd rfl (hz g)
    · refine List.Pairwise.imp (fun {y y'} _ _ hz' => ?_) ((List.nodup_finRange _).product
        G.ec.nodup)
      obtain ⟨g, hg⟩ := hz'
      have h1 : L = L' := congrArg Sigma.fst hg
      subst h1
      exact absurd (eq_of_heq (Sigma.mk.inj_iff.1 hg).2) Sum.inl_ne_inr
    · intro z hz z' hz' hn hz''
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hz
      obtain ⟨g', hg'⟩ := hz''
      have h1 := congrArg Sigma.fst hg'
      subst h1
      exact absurd rfl (hn g)
  · rintro L' L'' ⟨hne, hprep⟩ x _ x' _ _ hz'
    obtain ⟨g, hg⟩ := hz'
    have h1 : L = L'' := congrArg Sigma.fst hg
    subst h1
    rw [Finset.disjoint_left]
    intro q hq hq'
    change q ∈ (G.encOp C ⟨L', x⟩).support at hq
    rw [encOp_eq_rectOpOf] at hq
    obtain ⟨u, -, rfl⟩ := mem_map.1 hq'
    rcases G.mem_support_rectOpOf C hq with ⟨q₀, hq₀, b, hb⟩ | ⟨a, ha⟩
    · rcases u with ⟨j, b'⟩ | a
      · change Sum.inl ((C.frag.op L).qubit j, b') = Sum.inl (q₀, b) at hb
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hb
        exact hprep rfl _ (mem_map_of_mem _ (mem_univ j)) (hb.1 ▸ hq₀)
      · change Sum.inr (L, Sum.inl a) = Sum.inl (q₀, b) at hb
        exact absurd hb Sum.inr_ne_inl
    · rcases u with ⟨j, b'⟩ | a'
      · change Sum.inl ((C.frag.op L).qubit j, b') = Sum.inr (L', a) at ha
        exact absurd ha Sum.inl_ne_inr
      · change Sum.inr (L, Sum.inl a') = Sum.inr (L', a) at ha
        simp only [Sum.inr.injEq, Prod.mk.injEq] at ha
        exact hne ha.1.symm

/-- **The attempt of a preparation is a block on fresh qubits** of the encoded circuit
(Gottesman, Definition 10.1 and Section 13.1). -/
def prepBlock (hC : C.frag.WellFormed) (L : C.Loc) (hL : (C.frag.op L).kind.IsPrep) :
    (G.compile C).frag.Block (G.gate (C.frag.op L).kind).circ.frag where
  loc := G.gateLoc C L
  qubit := G.embGate C L
  op_loc _ := rfl
  order_filter := G.order_filter_gateLoc L
  fresh := G.fresh_gateLoc hC L hL

/-- **The records decoded on the attempt** (Aliferis–Gottesman–Preskill, §7): the record of the
main circuit encoded `n` more times, decoded through `n` levels, on the attempt of the
preparation `L` is the restricted record of the attempt circuit encoded `n` times, decoded
through `n` levels. -/
theorem prepBlock_decN (hC : C.frag.WellFormed) (L : C.Loc) (hL : (C.frag.op L).kind.IsPrep)
    (n : ℕ) (r : (G.compile^[n] (G.compile C)).Loc → F2) :
    G.decN n (G.compile C) r ∘ G.gateLoc C L =
      G.decN n (G.gate (C.frag.op L).kind).circ (r ∘ (Block.iter G n (G.prepBlock hC L hL)).loc) :=
  Block.decN_loc G n (G.prepBlock hC L hL) r

/-- **Fault-free records on the attempt** (Aliferis–Gottesman–Preskill, §3 and §7): a record of
nonzero probability of the main circuit encoded `n` more times, shifted by the flip of faults on
the qubits of their locations, restricts on the attempt to a record of nonzero probability of
the attempt circuit encoded `n` times, shifted by the flip of the restricted faults. -/
theorem prepBlock_restrict (hC : C.frag.WellFormed) (L : C.Loc) (hL : (C.frag.op L).kind.IsPrep)
    (n : ℕ) (F : (G.compile^[n] (G.compile C)).Loc → Symp (G.compile^[n] (G.compile C)).Q F2)
    (hF : ∀ l, Symp.support (F l) ⊆ ((G.compile^[n] (G.compile C)).frag.op l).support)
    {s : (G.compile^[n] (G.compile C)).Loc → F2}
    (hs : (G.compile^[n] (G.compile C)).frag.recLaw s ≠ 0) :
    ∃ s' : (G.compile^[n] (G.gate (C.frag.op L).kind).circ).Loc → F2,
      (G.compile^[n] (G.gate (C.frag.op L).kind).circ).frag.recLaw s' ≠ 0 ∧
      (s + (G.compile^[n] (G.compile C)).frag.flip F) ∘
          (Block.iter G n (G.prepBlock hC L hL)).loc =
        s' + (G.compile^[n] (G.gate (C.frag.op L).kind).circ).frag.flip
          (fun y => Symp.comap (Block.iter G n (G.prepBlock hC L hL)).qubit
            (F ((Block.iter G n (G.prepBlock hC L hL)).loc y))) :=
  (Block.iter G n (G.prepBlock hC L hL)).restrict_add_flip F hF hs

end Gadgets

end FTQCLean.Tower
