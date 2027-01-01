/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Compile

/-!
# Well-formedness of the encoded circuit

A circuit is well formed (`Frag.WellFormed`) if every qubit is prepared once before it is used
and is not used after it is measured. `Gadgets.wellFormed_compile` shows that one level of
encoding preserves well-formedness, under conditions on the fixed fragments of one block only
(`Gadgets.IsWellFormed`): the ancillas of every fragment are well formed, the data qubits of a
fragment are prepared by the encoded preparations and only there, are measured only by the
encoded measurements and only at the end, and error correction neither prepares nor measures
its block.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1
(circuits whose qubits are prepared before use and discarded after measurement) and
Section 10.1.3 (rectangles).

## Main definitions

* `FTQCLean.Tower.Kind.MayPrecede`: an operation of one kind may be followed on the same qubit by
  an operation of the other.
* `FTQCLean.Tower.Frag.QubitWF`: well-formedness on one qubit.
* `FTQCLean.Tower.Gadgets.IsWellFormed`: the conditions on the fragments of one level.

## Main statements

* `FTQCLean.Tower.Frag.wellFormed_iff`: well-formedness qubit by qubit, through the first
  location on the qubit and the pairs of locations on it.
* `FTQCLean.Tower.Gadgets.wellFormed_compile`: one level of encoding preserves well-formedness.
-/

open Finset

namespace FTQCLean.Tower

/-- An operation of kind `k` may be followed on the same qubit by an operation of kind `k'`: the
later one is not a preparation and the earlier one is not a measurement (Gottesman,
Definition 10.1). -/
def Kind.MayPrecede (k k' : Kind) : Prop := ¬k'.IsPrep ∧ ¬k.IsMeas

namespace Frag

variable {Q : Type} [DecidableEq Q] (P : Frag Q)

/-- The fragment is well formed on the qubit `q`: the first location on `q` is a preparation,
and any two locations on `q` may follow each other in their time order. -/
def QubitWF (q : Q) : Prop :=
  (∀ l, P.order.find? (fun l => q ∈ (P.op l).support) = some l → (P.op l).kind.IsPrep) ∧
    P.order.Pairwise fun l l' => q ∈ (P.op l).support → q ∈ (P.op l').support →
      Kind.MayPrecede (P.op l).kind (P.op l').kind

/-- **Well-formedness qubit by qubit.** -/
theorem wellFormed_iff : P.WellFormed ↔ ∀ q, P.QubitWF q := by
  refine forall_congr' fun q => and_congr ⟨fun h l hl => ?_, fun h h0 => h _ ?_⟩ ?_
  · rw [← List.head?_filter, List.head?_eq_getElem?, List.getElem?_eq_some_iff] at hl
    obtain ⟨h0, rfl⟩ := hl
    exact h h0
  · rw [← List.head?_filter, List.head?_eq_getElem?, List.getElem?_eq_some_iff]
    exact ⟨h0, rfl⟩
  · refine (List.pairwise_iff_getElem (R := fun l l' =>
      Kind.MayPrecede (P.op l).kind (P.op l').kind)).symm.trans ?_
    unfold touching
    rw [List.pairwise_filter]
    simp only [decide_eq_true_eq]

end Frag

/-! ### Two facts on lists -/

/-- The first element of a list of concatenated images satisfying `p`. -/
private theorem find?_flatMap_map {α γ : Type*} {β : α → Type*} (l : List α)
    (f : (a : α) → List (β a)) (g : (a : α) → β a → γ) (p : γ → Bool) :
    (l.flatMap fun a => (f a).map (g a)).find? p =
      (l.find? fun a => (f a).any fun b => p (g a b)).bind fun a =>
        ((f a).find? fun b => p (g a b)).map (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.find?_append, ih, List.find?_map]
    by_cases h : (f a).any fun b => p (g a b)
    · rw [List.find?_cons_of_pos (l := l) (p := fun a => (f a).any fun b => p (g a b)) h]
      obtain ⟨b, hb, hp⟩ := List.any_eq_true.1 h
      obtain ⟨c, hc⟩ : ∃ c, (f a).find? (fun b => p (g a b)) = some c :=
        Option.ne_none_iff_exists'.1 fun h' => by
          rw [List.find?_eq_none] at h'
          exact h' b hb hp
      simp [hc]
    · rw [List.find?_cons_of_neg (l := l) (p := fun a => (f a).any fun b => p (g a b)) h]
      have hn : (f a).find? (fun b => p (g a b)) = none := by
        rw [List.find?_eq_none]
        intro b hb hp
        exact h (List.any_eq_true.2 ⟨b, hb, hp⟩)
      simp [hn]

/-- If `p` implies `q` on a list and the first element satisfying `q` satisfies `p`, it is also
the first element satisfying `p`. -/
private theorem find?_eq_some_of_imp {α : Type*} {l : List α} {p q : α → Bool} {a : α}
    (hpq : ∀ x ∈ l, p x → q x) (hq : l.find? q = some a) (hp : p a) : l.find? p = some a := by
  induction l with
  | nil => simp at hq
  | cons b l ih =>
    by_cases hb : q b
    · rw [List.find?_cons_of_pos hb] at hq
      cases hq
      exact List.find?_cons_of_pos hp
    · rw [List.find?_cons_of_neg hb] at hq
      rw [List.find?_cons_of_neg fun h => hb (hpq b List.mem_cons_self h)]
      exact ih (fun x hx => hpq x (List.mem_cons_of_mem _ hx)) hq

namespace Gadgets

variable (G : Gadgets)

/-- **Well-formed gadgets**: conditions on the fixed fragments of one level under which encoding
preserves well-formedness (Gottesman, Definition 10.1 and Section 10.1.3). The ancillas of every
fragment are well formed; the data qubits of the gate fragment of a preparation are first acted
on by a preparation, and those of other gate fragments are never prepared; the data qubits of
the gate fragments other than measurements are never measured; any two operations of a gate
fragment on a data qubit may follow each other; error correction neither prepares nor measures
its block. -/
structure IsWellFormed : Prop where
  /-- The ancillas of every gate fragment are well formed. -/
  gate_anc (k : Kind) (a : G.GAnc) : (G.gate k).QubitWF (.inr a)
  /-- The ancillas of the error correction are well formed. -/
  ec_anc (e : G.EAnc) : G.ec.QubitWF (.inr e)
  /-- Any two operations of a gate fragment on a data qubit may follow each other. -/
  gate_data (k : Kind) (x : Fin k.arity × G.B) :
    (G.gate k).order.Pairwise fun l l' => .inl x ∈ ((G.gate k).op l).support →
      .inl x ∈ ((G.gate k).op l').support →
        Kind.MayPrecede ((G.gate k).op l).kind ((G.gate k).op l').kind
  /-- The first operation of the gate fragment of a preparation on a data qubit is a
  preparation. -/
  gate_prep (k : Kind) (hk : k.IsPrep) (x : Fin k.arity × G.B) : ∃ l,
    (G.gate k).order.find? (fun l => .inl x ∈ ((G.gate k).op l).support) = some l ∧
      ((G.gate k).op l).kind.IsPrep
  /-- The gate fragments other than preparations do not prepare data qubits. -/
  gate_not_prep (k : Kind) (hk : ¬k.IsPrep) (l : (G.gate k).Loc) (x : Fin k.arity × G.B) :
    .inl x ∈ ((G.gate k).op l).support → ¬((G.gate k).op l).kind.IsPrep
  /-- The gate fragments other than measurements do not measure data qubits. -/
  gate_not_meas (k : Kind) (hk : ¬k.IsMeas) (l : (G.gate k).Loc) (x : Fin k.arity × G.B) :
    .inl x ∈ ((G.gate k).op l).support → ¬((G.gate k).op l).kind.IsMeas
  /-- Error correction neither prepares nor measures its block. -/
  ec_data (l : G.ec.Loc) (b : G.B) :
    .inl b ∈ (G.ec.op l).support → ¬(G.ec.op l).kind.IsPrep ∧ ¬(G.ec.op l).kind.IsMeas

variable {Out : Type} (C : Circ Out)

/-! ### The qubits of the operations of the encoded circuit -/

@[simp] theorem embGate_inl (L : C.Loc) (j : Fin (C.frag.op L).kind.arity) (b : G.B) :
    G.embGate C L (.inl (j, b)) = .inl ((C.frag.op L).qubit j, b) := rfl

@[simp] theorem embGate_inr (L : C.Loc) (a : G.GAnc) :
    G.embGate C L (.inr a) = .inr (L, .inl a) := rfl

@[simp] theorem embEC_inl (L : C.Loc) (i : Fin (C.frag.op L).kind.outArity) (b : G.B) :
    G.embEC C L i (.inl b) =
      .inl ((C.frag.op L).qubit (Fin.castLE (Kind.outArity_le_arity _) i), b) := rfl

@[simp] theorem embEC_inr (L : C.Loc) (i : Fin (C.frag.op L).kind.outArity) (e : G.EAnc) :
    G.embEC C L i (.inr e) =
      .inr (L, .inr (Fin.castLE ((Kind.outArity_le_arity _).trans (Kind.arity_le_two _)) i,
        e)) := rfl

theorem encOrder_eq : (G.encFrag C).order =
    C.frag.order.flatMap fun L => (G.rectOrder (C.frag.op L).kind).map (Sigma.mk L) := rfl

theorem encOp_inl (L : C.Loc) (g : (G.gate (C.frag.op L).kind).Loc) :
    (G.encFrag C).op ⟨L, .inl g⟩ = ((G.gate _).op g).map (G.embGate C L) := rfl

theorem encOp_inr (L : C.Loc) (p : Fin (C.frag.op L).kind.outArity × G.ec.Loc) :
    (G.encFrag C).op ⟨L, .inr p⟩ = (G.ec.op p.2).map (G.embEC C L p.1) := rfl

theorem mem_support_inl {L : C.Loc} {g : (G.gate (C.frag.op L).kind).Loc} {y : G.EncQ C} :
    y ∈ ((G.encFrag C).op ⟨L, .inl g⟩).support ↔
      ∃ x ∈ ((G.gate _).op g).support, G.embGate C L x = y := by
  rw [encOp_inl, Op.support_map, mem_map]

theorem mem_support_inr {L : C.Loc} {p : Fin (C.frag.op L).kind.outArity × G.ec.Loc}
    {y : G.EncQ C} :
    y ∈ ((G.encFrag C).op ⟨L, .inr p⟩).support ↔
      ∃ x ∈ (G.ec.op p.2).support, G.embEC C L p.1 x = y := by
  rw [encOp_inr, Op.support_map, mem_map]

theorem data_mem_inl {L : C.Loc} {g : (G.gate (C.frag.op L).kind).Loc} {q : C.Q} {b : G.B} :
    .inl (q, b) ∈ ((G.encFrag C).op ⟨L, .inl g⟩).support ↔
      ∃ j, (C.frag.op L).qubit j = q ∧ .inl (j, b) ∈ ((G.gate _).op g).support := by
  rw [mem_support_inl]
  constructor
  · rintro ⟨⟨j, b'⟩ | a, hx, he⟩
    · simp only [embGate_inl, Sum.inl.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨j, rfl, hx⟩
    · simp at he
  · rintro ⟨j, rfl, hj⟩
    exact ⟨_, hj, rfl⟩

theorem data_mem_inr {L : C.Loc} {p : Fin (C.frag.op L).kind.outArity × G.ec.Loc} {q : C.Q}
    {b : G.B} :
    .inl (q, b) ∈ ((G.encFrag C).op ⟨L, .inr p⟩).support ↔
      (C.frag.op L).qubit (Fin.castLE (Kind.outArity_le_arity _) p.1) = q ∧
        .inl b ∈ (G.ec.op p.2).support := by
  rw [mem_support_inr]
  constructor
  · rintro ⟨b' | a, hx, he⟩
    · simp only [embEC_inl, Sum.inl.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, hx⟩
    · simp at he
  · rintro ⟨rfl, hb⟩
    exact ⟨_, hb, rfl⟩

theorem gAnc_mem_inl {L L₀ : C.Loc} {g : (G.gate (C.frag.op L).kind).Loc} {a : G.GAnc} :
    .inr (L₀, .inl a) ∈ ((G.encFrag C).op ⟨L, .inl g⟩).support ↔
      L = L₀ ∧ .inr a ∈ ((G.gate _).op g).support := by
  rw [mem_support_inl]
  constructor
  · rintro ⟨⟨j, b⟩ | a', hx, he⟩
    · simp at he
    · simp only [embGate_inr, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, hx⟩
  · rintro ⟨rfl, ha⟩
    exact ⟨_, ha, rfl⟩

theorem gAnc_not_mem_inr {L L₀ : C.Loc} {p : Fin (C.frag.op L).kind.outArity × G.ec.Loc}
    {a : G.GAnc} : .inr (L₀, .inl a) ∉ ((G.encFrag C).op ⟨L, .inr p⟩).support := by
  rw [mem_support_inr]
  rintro ⟨b | e, -, he⟩ <;> simp at he

theorem eAnc_not_mem_inl {L L₀ : C.Loc} {g : (G.gate (C.frag.op L).kind).Loc} {i : Fin 2}
    {e : G.EAnc} : .inr (L₀, .inr (i, e)) ∉ ((G.encFrag C).op ⟨L, .inl g⟩).support := by
  rw [mem_support_inl]
  rintro ⟨⟨j, b⟩ | a, -, he⟩ <;> simp at he

theorem eAnc_mem_inr {L L₀ : C.Loc} {p : Fin (C.frag.op L).kind.outArity × G.ec.Loc}
    {i : Fin 2} {e : G.EAnc} :
    .inr (L₀, .inr (i, e)) ∈ ((G.encFrag C).op ⟨L, .inr p⟩).support ↔
      L = L₀ ∧ Fin.castLE ((Kind.outArity_le_arity _).trans (Kind.arity_le_two _)) p.1 = i ∧
        .inr e ∈ (G.ec.op p.2).support := by
  rw [mem_support_inr]
  constructor
  · rintro ⟨b | e', hx, he⟩
    · simp at he
    · simp only [embEC_inr, Sum.inr.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, hi, rfl⟩ := he
      exact ⟨rfl, hi, hx⟩
  · rintro ⟨rfl, rfl, he⟩
    exact ⟨_, he, rfl⟩

theorem not_isMeas_of_outArity {k : Kind} (i : Fin k.outArity) : ¬k.IsMeas := fun h => by
  have := i.isLt
  simp [Kind.outArity, h] at this

/-! ### Pairwise conditions on the encoded order -/

/-- A pairwise condition on the encoded order from one inside each rectangle and one between
rectangles. -/
theorem pairwise_encOrder {R : (G.encFrag C).Loc → (G.encFrag C).Loc → Prop}
    (hin : ∀ L, (G.rectOrder (C.frag.op L).kind).Pairwise fun r r' => R ⟨L, r⟩ ⟨L, r'⟩)
    (hout : C.frag.order.Pairwise fun L L' => ∀ r r', R ⟨L, r⟩ ⟨L', r'⟩) :
    (G.encFrag C).order.Pairwise R := by
  refine (List.pairwise_flatMap (l := C.frag.order)
    (f := fun L => (G.rectOrder (C.frag.op L).kind).map (Sigma.mk L))).2
    ⟨fun L _ => List.pairwise_map.2 (hin L), hout.imp fun h x hx y hy => ?_⟩
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨r', -, rfl⟩ := List.mem_map.1 hy
  exact h r r'

/-- A pairwise condition on a rectangle from one on its gate fragment, one on its error
corrections, and one between them. -/
theorem pairwise_rectOrder {k : Kind} {R : G.RectLoc k → G.RectLoc k → Prop}
    (hg : (G.gate k).order.Pairwise fun g g' => R (.inl g) (.inl g'))
    (he : (List.finRange k.outArity ×ˢ G.ec.order).Pairwise fun p p' => R (.inr p) (.inr p'))
    (hge : ∀ g p, R (.inl g) (.inr p)) : (G.rectOrder k).Pairwise R := by
  unfold rectOrder
  rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
  refine ⟨hg, he, fun x hx y hy => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
  exact hge g p

/-! ### First locations in the encoded order -/

theorem find?_encOrder (p : (G.encFrag C).Loc → Bool) :
    (G.encFrag C).order.find? p = (C.frag.order.find? fun L =>
      (G.rectOrder (C.frag.op L).kind).any fun r => p ⟨L, r⟩).bind fun L =>
        ((G.rectOrder (C.frag.op L).kind).find? fun r => p ⟨L, r⟩).map (Sigma.mk L) := by
  exact find?_flatMap_map (γ := (G.encFrag C).Loc) C.frag.order
    (fun L => G.rectOrder (C.frag.op L).kind) (fun L r => ⟨L, r⟩) p

theorem find?_rectOrder {k : Kind} (p : G.RectLoc k → Bool) :
    (G.rectOrder k).find? p = (((G.gate k).order.find? fun g => p (.inl g)).map Sum.inl).or
      (((List.finRange k.outArity ×ˢ G.ec.order).find? fun e => p (.inr e)).map Sum.inr) := by
  unfold rectOrder
  rw [List.find?_append, List.find?_map, List.find?_map]
  rfl

private theorem qubit_mem_support {Q : Type} [DecidableEq Q] (o : Op Q) (j : Fin o.kind.arity) :
    o.qubit j ∈ o.support :=
  mem_map_of_mem _ (mem_univ j)

private theorem exists_qubit_of_mem_support {Q : Type} [DecidableEq Q] {o : Op Q} {q : Q}
    (h : q ∈ o.support) : ∃ j, o.qubit j = q := by
  obtain ⟨j, -, hj⟩ := mem_map.1 h
  exact ⟨j, hj⟩

/-! ### Well-formedness qubit by qubit -/

variable {G}

/-- Well-formedness of the encoded circuit on a qubit of a block. -/
theorem IsWellFormed.qubitWF_data (hG : G.IsWellFormed) (hC : ∀ q, C.frag.QubitWF q) (q : C.Q)
    (b : G.B) : (G.encFrag C).QubitWF (.inl (q, b)) := by
  have touch : ∀ {L : C.Loc} {r : G.RectLoc (C.frag.op L).kind},
      .inl (q, b) ∈ ((G.encFrag C).op ⟨L, r⟩).support → q ∈ (C.frag.op L).support := by
    rintro L (g | p) h
    · obtain ⟨j, rfl, -⟩ := (G.data_mem_inl C).1 h
      exact qubit_mem_support _ j
    · rw [← ((G.data_mem_inr C).1 h).1]
      exact qubit_mem_support _ _
  have notMeas : ∀ {L : C.Loc} {r : G.RectLoc (C.frag.op L).kind}, ¬(C.frag.op L).kind.IsMeas →
      .inl (q, b) ∈ ((G.encFrag C).op ⟨L, r⟩).support →
        ¬((G.encFrag C).op ⟨L, r⟩).kind.IsMeas := by
    rintro L (g | p) hk h
    · obtain ⟨j, -, hj⟩ := (G.data_mem_inl C).1 h
      exact hG.gate_not_meas _ hk g _ hj
    · exact (hG.ec_data p.2 b ((G.data_mem_inr C).1 h).2).2
  have notPrep : ∀ {L : C.Loc} {r : G.RectLoc (C.frag.op L).kind}, ¬(C.frag.op L).kind.IsPrep →
      .inl (q, b) ∈ ((G.encFrag C).op ⟨L, r⟩).support →
        ¬((G.encFrag C).op ⟨L, r⟩).kind.IsPrep := by
    rintro L (g | p) hk h
    · obtain ⟨j, -, hj⟩ := (G.data_mem_inl C).1 h
      exact hG.gate_not_prep _ hk g _ hj
    · exact (hG.ec_data p.2 b ((G.data_mem_inr C).1 h).2).1
  refine ⟨fun x hx => ?_, G.pairwise_encOrder C (fun L => G.pairwise_rectOrder ?_ ?_ ?_)
    ((hC q).2.imp fun h r r' hr hr' => ?_)⟩
  · rw [find?_encOrder] at hx
    obtain ⟨L, hT, hs⟩ := Option.bind_eq_some_iff.1 hx
    have hT' := List.find?_some hT
    obtain ⟨r₁, -, hr₁⟩ := List.any_eq_true.1 hT'
    have hLq : q ∈ (C.frag.op L).support := touch (r := r₁) (by simpa using hr₁)
    obtain ⟨L₀, hL₀⟩ : ∃ L₀, C.frag.order.find? (fun L => decide (q ∈ (C.frag.op L).support)) =
        some L₀ := Option.ne_none_iff_exists'.1 fun h' =>
      (List.find?_eq_none.1 h') L (List.mem_of_find?_eq_some hT) (by simpa using hLq)
    have hL₀q : q ∈ (C.frag.op L₀).support := by simpa using List.find?_some hL₀
    have hk₀ := (hC q).1 L₀ hL₀
    obtain ⟨j₀, hj₀⟩ := exists_qubit_of_mem_support hL₀q
    obtain ⟨g₀, hg₀, hprep⟩ := hG.gate_prep _ hk₀ (j₀, b)
    have hpred : (fun g => decide (Sum.inl (q, b) ∈ ((G.encFrag C).op ⟨L₀, .inl g⟩).support)) =
        fun g => decide (Sum.inl (j₀, b) ∈ ((G.gate (C.frag.op L₀).kind).op g).support) := by
      funext g
      refine decide_eq_decide.2 ⟨fun h => ?_, fun h => (G.data_mem_inl C).2 ⟨j₀, hj₀, h⟩⟩
      obtain ⟨j, hj, h'⟩ := (G.data_mem_inl C).1 h
      rwa [(C.frag.op L₀).qubit.injective (hj.trans hj₀.symm)] at h'
    have hT₀ : C.frag.order.find? (fun L => (G.rectOrder (C.frag.op L).kind).any fun r =>
        decide (Sum.inl (q, b) ∈ ((G.encFrag C).op ⟨L, r⟩).support)) = some L₀ := by
      refine find?_eq_some_of_imp (fun L' _ h => ?_) hL₀ ?_
      · obtain ⟨r, -, hr⟩ := List.any_eq_true.1 h
        simpa using touch (by simpa using hr)
      · refine List.any_eq_true.2 ⟨.inl g₀, G.mem_rectOrder _, ?_⟩
        have := List.find?_some hg₀
        exact decide_eq_true ((G.data_mem_inl C).2 ⟨j₀, hj₀, of_decide_eq_true this⟩)
    obtain rfl : L = L₀ := Option.some.inj (hT.symm.trans hT₀)
    rw [find?_rectOrder, hpred, hg₀] at hs
    simp only [Option.map_some, Option.some_or] at hs
    cases Option.some.inj hs
    exact hprep
  · by_cases hq : ∃ j, (C.frag.op L).qubit j = q
    · obtain ⟨j, hj⟩ := hq
      refine (hG.gate_data _ (j, b)).imp fun h hx hy => h ?_ ?_
      · obtain ⟨j', hj', h'⟩ := (G.data_mem_inl C).1 hx
        rwa [(C.frag.op L).qubit.injective (hj'.trans hj.symm)] at h'
      · obtain ⟨j', hj', h'⟩ := (G.data_mem_inl C).1 hy
        rwa [(C.frag.op L).qubit.injective (hj'.trans hj.symm)] at h'
    · refine List.pairwise_of_forall fun g g' hx => absurd ((G.data_mem_inl C).1 hx) ?_
      rintro ⟨j, hj, -⟩
      exact hq ⟨j, hj⟩
  · exact List.pairwise_of_forall fun p p' hx hy =>
      ⟨(hG.ec_data p'.2 b ((G.data_mem_inr C).1 hy).2).1,
        (hG.ec_data p.2 b ((G.data_mem_inr C).1 hx).2).2⟩
  · exact fun g p hx hy => ⟨(hG.ec_data p.2 b ((G.data_mem_inr C).1 hy).2).1,
      notMeas (not_isMeas_of_outArity p.1) hx⟩
  · obtain ⟨hp, hm⟩ := h (touch hr) (touch hr')
    exact ⟨notPrep hp hr', notMeas hm hr⟩

/-- Well-formedness of the encoded circuit on an ancilla of a gate fragment. -/
theorem IsWellFormed.qubitWF_gAnc (hG : G.IsWellFormed) (L₀ : C.Loc) (a : G.GAnc) :
    (G.encFrag C).QubitWF (.inr (L₀, .inl a)) := by
  have loc : ∀ {L : C.Loc} {r : G.RectLoc (C.frag.op L).kind},
      .inr (L₀, .inl a) ∈ ((G.encFrag C).op ⟨L, r⟩).support → L = L₀ := by
    rintro L (g | p) h
    · exact ((G.gAnc_mem_inl C).1 h).1
    · exact absurd h (G.gAnc_not_mem_inr C)
  refine ⟨fun x hx => ?_, G.pairwise_encOrder C (fun L => G.pairwise_rectOrder ?_ ?_ ?_)
    (C.frag.nodup.imp fun hne r r' hr hr' => absurd ((loc hr).trans (loc hr').symm) hne)⟩
  · rw [find?_encOrder] at hx
    obtain ⟨L, -, hs⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hs
    rw [find?_rectOrder, List.find?_eq_none.2 fun p _ h =>
      G.gAnc_not_mem_inr C (of_decide_eq_true h)] at hr
    simp only [Option.map_none, Option.or_none] at hr
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain rfl := loc (r := .inl g) (by simpa using List.find?_some hg)
    have hpred : (fun g => decide (Sum.inr (L, Sum.inl a) ∈
        ((G.encFrag C).op ⟨L, .inl g⟩).support)) =
        fun g => decide (Sum.inr a ∈ ((G.gate (C.frag.op L).kind).op g).support) := by
      funext g
      simp [G.gAnc_mem_inl C]
    rw [hpred] at hg
    exact (hG.gate_anc _ a).1 g hg
  · exact (hG.gate_anc _ a).2.imp fun h hx hy =>
      h ((G.gAnc_mem_inl C).1 hx).2 ((G.gAnc_mem_inl C).1 hy).2
  · exact List.pairwise_of_forall fun p p' hx => absurd hx (G.gAnc_not_mem_inr C)
  · exact fun g p _ hy => absurd hy (G.gAnc_not_mem_inr C)

/-- Well-formedness of the encoded circuit on an ancilla of an error correction. -/
theorem IsWellFormed.qubitWF_eAnc (hG : G.IsWellFormed) (L₀ : C.Loc) (i₀ : Fin 2)
    (e : G.EAnc) : (G.encFrag C).QubitWF (.inr (L₀, .inr (i₀, e))) := by
  have loc : ∀ {L : C.Loc} {r : G.RectLoc (C.frag.op L).kind},
      .inr (L₀, .inr (i₀, e)) ∈ ((G.encFrag C).op ⟨L, r⟩).support → L = L₀ := by
    rintro L (g | p) h
    · exact absurd h (G.eAnc_not_mem_inl C)
    · exact ((G.eAnc_mem_inr C).1 h).1
  refine ⟨fun x hx => ?_, G.pairwise_encOrder C (fun L => G.pairwise_rectOrder ?_ ?_ ?_)
    (C.frag.nodup.imp fun hne r r' hr hr' => absurd ((loc hr).trans (loc hr').symm) hne)⟩
  · rw [find?_encOrder] at hx
    obtain ⟨L, -, hs⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hs
    rw [find?_rectOrder, List.find?_eq_none.2 fun g _ h =>
      G.eAnc_not_mem_inl C (of_decide_eq_true h)] at hr
    simp only [Option.map_none, Option.none_or] at hr
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hr
    rw [show List.finRange (C.frag.op L).kind.outArity ×ˢ G.ec.order =
      (List.finRange _).flatMap fun i => G.ec.order.map (Prod.mk i) from rfl,
      find?_flatMap_map] at hp
    obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨e₁, he₁, rfl⟩ := Option.map_eq_some_iff.1 hi
    obtain ⟨rfl, rfl, -⟩ := (G.eAnc_mem_inr C).1 (by simpa using List.find?_some he₁)
    have hpred : (fun e₁ => decide (Sum.inr (L, Sum.inr (Fin.castLE
        ((Kind.outArity_le_arity _).trans (Kind.arity_le_two _)) i, e)) ∈
        ((G.encFrag C).op ⟨L, .inr (i, e₁)⟩).support)) =
        fun e₁ => decide (Sum.inr e ∈ (G.ec.op e₁).support) := by
      funext e₁
      simp [G.eAnc_mem_inr C]
    rw [hpred] at he₁
    exact (hG.ec_anc e).1 e₁ he₁
  · exact List.pairwise_of_forall fun g g' hx => absurd hx (G.eAnc_not_mem_inl C)
  · refine (List.pairwise_flatMap (l := List.finRange _)
      (f := fun i => G.ec.order.map (Prod.mk i))).2 ⟨fun i _ => List.pairwise_map.2
        ((hG.ec_anc e).2.imp fun h hx hy =>
          h ((G.eAnc_mem_inr C).1 hx).2.2 ((G.eAnc_mem_inr C).1 hy).2.2),
      (List.nodup_finRange _).imp fun hne x hx y hy hx' hy' => absurd ?_ hne⟩
    obtain ⟨e₁, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e₂, -, rfl⟩ := List.mem_map.1 hy
    exact Fin.castLE_inj.1
      (((G.eAnc_mem_inr C).1 hx').2.1.trans ((G.eAnc_mem_inr C).1 hy').2.1.symm)
  · exact fun g p hx => absurd hx (G.eAnc_not_mem_inl C)

/-- **One level of encoding preserves well-formedness**: if the gadgets are well formed, the
encoding of a well-formed circuit is well formed (Gottesman, Definition 10.1 and
Section 10.1.3). -/
theorem IsWellFormed.wellFormed_compile (hG : G.IsWellFormed) {C : Circ Out}
    (hC : C.frag.WellFormed) : (G.compile C).frag.WellFormed := by
  rw [Frag.wellFormed_iff] at hC ⊢
  rintro (⟨q, b⟩ | ⟨L₀, a | ⟨i₀, e⟩⟩)
  · exact hG.qubitWF_data C hC q b
  · exact hG.qubitWF_gAnc C L₀ a
  · exact hG.qubitWF_eAnc C L₀ i₀ e

end Gadgets

end FTQCLean.Tower
