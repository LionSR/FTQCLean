/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Scheduling.Sched
import FTQCLean.FT.Tower.Magic.SlotMeasure

/-!
# The schedule of a circuit followed by the slot measurements

In Gottesman's basic model every location takes one time step, and a time step in which a qubit
experiences nothing is a location of its own, a wait (`arXiv:1310.2984v3`, l.95). The composite
`slotTail X'` is a circuit `X'` with output qubits `O ⊕ S` followed by the tail `tailFrag S`: a
wait on every slot (the placeholder of its measurement) and two locations on one new qubit (the
placeholder of the decoded class). While the slots are measured, the pair qubits `O` must carry
wait locations of their own. This file schedules the composite and identifies those waits.

## The schedule

A schedule of a glued pair of fragments (`Frag.Sched.glue`) runs the first fragment with its
schedule and then the second one, shifted by the depth of the first. The tail has its own schedule
(`tailSched`): every slot at time step `0`, the preparation of the new qubit at `0` and its
measurement at `1`. For a schedule `σ` of `X'` of depth `d`, the schedule of the composite
(`Frag.Sched.slotTail`) therefore has

* every location of `X'` at its time step in `σ`,
* every slot measurement at the time step `d`,
* the preparation of the placeholder at `d` and its measurement at `d + 1`,

and depth `d + 2` (`depth_slotTail`). Conventions, stated here once: all slot measurements are in
one time step; the preparation of the placeholder is in the same time step and its measurement one
step later; the schedule is data, as in `FTQCLean.Tower.Frag.Sched`.

## The waits of the pair qubits

Let `σ` be wait complete for all outputs `O ⊕ S` of `X'`, and let the outputs of the composite be
the pair qubits `O`. Then every idle slot of the composite schedule is on a pair qubit
(`wq_slotTail`) at the time step `d` or `d + 1` (`depth_le_wt_slotTail`, `wt_slotTail_lt`): these
are the wait locations of the pair qubits during the slot measurements. The owner of such a wait
acts at the time step `d - 1` or later (`depth_le_time_own_slotTail`), so it owns at most two
waits on each of its at most two qubits, and fewer than five in all (`card_own_slotTail_lt`). When
the pair qubits are never measured in `X'`, no owner is a measurement
(`not_isMeas_own_slotTail`).

## Main definitions

* `FTQCLean.Tower.Frag.Sched.glue`: the schedule of a glued pair of fragments.
* `FTQCLean.Tower.tailSched`: the schedule of the tail.
* `FTQCLean.Tower.Frag.Sched.slotTail`: the schedule of the composite.

## Main statements

* `FTQCLean.Tower.Frag.Sched.depth_glue`, `FTQCLean.Tower.depth_slotTail`: depths.
* `FTQCLean.Tower.wellFormed_slotTail`: the composite is well formed.
* `FTQCLean.Tower.wq_slotTail`, `FTQCLean.Tower.depth_le_wt_slotTail`,
  `FTQCLean.Tower.wt_slotTail_lt`: the waits are on pair qubits at the time steps `d`, `d + 1`.
* `FTQCLean.Tower.card_own_slotTail_lt`: every location owns fewer than five waits.
* `FTQCLean.Tower.not_isMeas_slotTail_out`, `FTQCLean.Tower.not_isMeas_own_slotTail`: no
  location on a pair qubit, and so no owner, is a measurement.
-/

open Finset

namespace FTQCLean.Tower

namespace Frag

section GlueSupport

variable {Q₁ Q₂ I : Type} [DecidableEq Q₁] [DecidableEq Q₂] (P₁ : Frag Q₁) (P₂ : Frag Q₂)
  (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂)

/-- A qubit `inl q` is acted on by a location of the first fragment of a glued pair exactly if
`q` is. -/
theorem inl_mem_support_glue_inl {l : P₁.Loc} {q : Q₁} :
    (Sum.inl q : Q₁ ⊕ Q₂) ∈ ((P₁.glue P₂ ι₁ ι₂).op (.inl l)).support ↔ q ∈ (P₁.op l).support := by
  have e : ((P₁.glue P₂ ι₁ ι₂).op (.inl l)).support =
      (P₁.op l).support.map Function.Embedding.inl := Op.support_map _ _
  rw [e, mem_map]
  exact ⟨fun ⟨a, ha, h⟩ => Sum.inl_injective h ▸ ha, fun h => ⟨q, h, rfl⟩⟩

/-- No location of the first fragment of a glued pair acts on a qubit `inr u`. -/
theorem inr_notMem_support_glue_inl {l : P₁.Loc} {u : Q₂} :
    (Sum.inr u : Q₁ ⊕ Q₂) ∉ ((P₁.glue P₂ ι₁ ι₂).op (.inl l)).support := by
  have e : ((P₁.glue P₂ ι₁ ι₂).op (.inl l)).support =
      (P₁.op l).support.map Function.Embedding.inl := Op.support_map _ _
  rw [e, mem_map]
  exact fun ⟨_, _, h⟩ => Sum.inl_ne_inr h

/-- The qubits of a location of the second fragment of a glued pair are the images of its
qubits. -/
theorem mem_support_glue_inr {l : P₂.Loc} {q : Q₁ ⊕ Q₂} :
    q ∈ ((P₁.glue P₂ ι₁ ι₂).op (.inr l)).support ↔
      ∃ u ∈ (P₂.op l).support, glueMap ι₁ ι₂ u = q := by
  have e : ((P₁.glue P₂ ι₁ ι₂).op (.inr l)).support =
      (P₂.op l).support.map (glueMap ι₁ ι₂) := Op.support_map _ _
  rw [e, mem_map]

end GlueSupport

namespace Sched

variable {Q₁ Q₂ I : Type} [DecidableEq Q₁] [DecidableEq Q₂] {P₁ : Frag Q₁} {P₂ : Frag Q₂}

/-- **The schedule of a glued pair** (Gottesman, `arXiv:1310.2984v3`, l.95: every location
takes one time step): the locations of the first fragment at their time steps in `σ₁`, then those
of the second fragment at their time steps in `σ₂` shifted by the depth of `σ₁`. -/
def glue (σ₁ : P₁.Sched) (σ₂ : P₂.Sched) (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂) :
    (P₁.glue P₂ ι₁ ι₂).Sched where
  time := Sum.elim σ₁.time fun l => σ₁.depth + σ₂.time l
  compat := by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 (σ₁.compat.imp fun h q hq hq' => ?_),
      List.pairwise_map.2 (σ₂.compat.imp fun h q hq hq' => ?_), ?_⟩
    · rcases q with q | u
      · exact h q ((inl_mem_support_glue_inl ..).1 hq) ((inl_mem_support_glue_inl ..).1 hq')
      · exact (inr_notMem_support_glue_inl _ _ _ _ hq).elim
    · rw [mem_support_glue_inr] at hq hq'
      obtain ⟨a, ha, rfl⟩ := hq
      obtain ⟨b, hb, hab⟩ := hq'
      obtain rfl := (glueMap ι₁ ι₂).injective hab
      exact Nat.add_lt_add_left (h b ha hb) _
    · intro x hx y hy q _ _
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨l', -, rfl⟩ := List.mem_map.1 hy
      exact (σ₁.time_lt_depth l).trans_le (Nat.le_add_right _ _)

/-- **The depth of the schedule of a glued pair** is the sum of the depths. -/
theorem depth_glue (σ₁ : P₁.Sched) (σ₂ : P₂.Sched) (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂) :
    (σ₁.glue σ₂ ι₁ ι₂).depth = σ₁.depth + σ₂.depth := by
  refine le_antisymm (Finset.sup_le fun x _ => ?_) ?_
  · rcases x with l | l
    · exact (σ₁.time_lt_depth l).trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (σ₂.time_lt_depth l) _
  · have h1 : σ₁.depth ≤ (σ₁.glue σ₂ ι₁ ι₂).depth :=
      Finset.sup_le fun l _ => (σ₁.glue σ₂ ι₁ ι₂).time_lt_depth (.inl l)
    have h2 : σ₂.depth ≤ (σ₁.glue σ₂ ι₁ ι₂).depth - σ₁.depth := Finset.sup_le fun l _ => by
      have h : σ₁.depth + σ₂.time l < (σ₁.glue σ₂ ι₁ ι₂).depth :=
        (σ₁.glue σ₂ ι₁ ι₂).time_lt_depth (.inr l)
      omega
    omega

end Sched

end Frag

/-! ### The schedule of the tail -/

section Tail

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The qubit of a location of the tail: the slot `j` for its wait, the new qubit for the two
locations of the placeholder. -/
theorem mem_support_tailOp {x : S ⊕ Fin 2} {u : S ⊕ Unit} :
    u ∈ ((tailFrag S).op x).support ↔ u = Sum.elim Sum.inl (fun _ => Sum.inr ()) x := by
  have key : ∀ v : S ⊕ Unit, u ∈ (univ : Finset (Fin 1)).map (tailQubit v) ↔ u = v := fun v =>
    ⟨fun h => by
      obtain ⟨_, _, rfl⟩ := mem_map.1 h
      rfl, fun h => mem_map.2 ⟨0, mem_univ _, h.symm⟩⟩
  rcases x with j | i
  · exact key _
  · fin_cases i <;> exact key _

variable (S) in
/-- **The schedule of the tail**: every slot measurement and the preparation of the placeholder
at the time step `0`, the measurement of the placeholder at the time step `1`. -/
def tailSched : (tailFrag S).Sched where
  time := Sum.elim (fun _ => 0) Fin.val
  compat := by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 ((nodup_toList _).imp
      fun hne u hu hu' => ?_), ?_, ?_⟩
    · rw [mem_support_tailOp] at hu hu'
      exact absurd (Sum.inl_injective (hu.symm.trans hu')) hne
    · simp
    · intro x hx y hy u hu hu'
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      rw [mem_support_tailOp] at hu hu'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> exact absurd (hu.symm.trans hu') Sum.inl_ne_inr

/-- **The depth of the schedule of the tail** is `2`. -/
theorem depth_tailSched : (tailSched S).depth = 2 := by
  refine le_antisymm (Finset.sup_le fun x _ => ?_) ?_
  · rcases x with j | i
    · exact Nat.le_succ 1
    · exact i.isLt
  · exact (tailSched S).time_lt_depth (.inr 1)

end Tail

/-! ### The schedule of the composite -/

section Composite

variable {Out O S : Type} [Fintype S] [DecidableEq S] {X' : OutCirc Out (O ⊕ S)}

/-- **The schedule of the composite** (Gottesman, `arXiv:1310.2984v3`, l.95: every location takes
one time step), for a schedule `σ` of `X'` of depth `d`: the locations of `X'` at their time steps
in `σ`, every slot measurement and the preparation of the placeholder at `d`, and the measurement
of the placeholder at `d + 1`. -/
noncomputable def Frag.Sched.slotTail (σ : X'.circ.frag.Sched) : (slotTail X').circ.frag.Sched :=
  σ.glue (tailSched S) (slotIn X') Function.Embedding.inl

variable (σ : X'.circ.frag.Sched)

/-- **The depth of the schedule of the composite** is the depth of `σ` plus `2`. -/
theorem depth_slotTail : σ.slotTail.depth = σ.depth + 2 :=
  (σ.depth_glue _ _ _).trans (congrArg _ depth_tailSched)

/-- A location of the tail acts at the depth of `σ` or later. -/
theorem depth_le_time_slotTail_inr (x : S ⊕ Fin 2) : σ.depth ≤ σ.slotTail.time (.inr x) :=
  Nat.le_add_right _ _

variable {σ}

/-- A qubit `inl q` of the composite is acted on by a location of `X'` exactly if `q` is. -/
theorem inl_mem_support_slotTail_inl {l : X'.circ.Loc} {q : X'.circ.Q} :
    (Sum.inl q : (slotTail X').circ.Q) ∈ ((slotTail X').circ.frag.op (.inl l)).support ↔
      q ∈ (X'.circ.frag.op l).support :=
  Frag.inl_mem_support_glue_inl X'.circ.frag (tailFrag S) (slotIn X') Function.Embedding.inl

/-- No location of `X'` acts on a qubit of the tail. -/
theorem inr_notMem_support_slotTail_inl {l : X'.circ.Loc} {u : S ⊕ Unit} :
    (Sum.inr u : (slotTail X').circ.Q) ∉ ((slotTail X').circ.frag.op (.inl l)).support :=
  Frag.inr_notMem_support_glue_inl X'.circ.frag (tailFrag S) (slotIn X') Function.Embedding.inl

/-- **The qubit of a location of the tail** in the composite: the slot `j` of `X'` for its wait,
the new qubit for the two locations of the placeholder. -/
theorem mem_support_slotTail_inr {x : S ⊕ Fin 2} {q : (slotTail X').circ.Q} :
    q ∈ ((slotTail X').circ.frag.op (.inr x)).support ↔
      q = Sum.elim (fun j => Sum.inl (X'.out (.inr j))) (fun _ => Sum.inr (Sum.inr ())) x := by
  have hg : Frag.glueMap (slotIn X') Function.Embedding.inl
      (Sum.elim Sum.inl (fun _ => Sum.inr ()) x) =
        Sum.elim (fun j => Sum.inl (X'.out (.inr j))) (fun _ => Sum.inr (Sum.inr ())) x := by
    rcases x with j | i
    · exact Frag.glueFun_inp _ _ j
    · exact Frag.glueFun_of_notMem _ _ fun _ => Sum.inl_ne_inr
  refine (Frag.mem_support_glue_inr X'.circ.frag (tailFrag S) (slotIn X')
    Function.Embedding.inl).trans ⟨fun ⟨u, hu, h⟩ => ?_, fun h => ⟨_, mem_support_tailOp.2 rfl,
      hg.trans h.symm⟩⟩
  obtain rfl := h
  obtain rfl := mem_support_tailOp.1 hu
  exact hg

/-- A location of the tail acting on a qubit `inl q` is the wait of a slot. -/
theorem kind_slotTail_inr_of_inl_mem {x : S ⊕ Fin 2} {q : X'.circ.Q}
    (h : (Sum.inl q : (slotTail X').circ.Q) ∈ ((slotTail X').circ.frag.op (.inr x)).support) :
    ∃ j, x = .inl j ∧ q = X'.out (.inr j) := by
  replace h := mem_support_slotTail_inr.1 h
  rcases x with j | i
  · exact ⟨j, rfl, Sum.inl_injective h⟩
  · exact absurd h Sum.inl_ne_inr

/-! ### Well-formedness -/

/-- **The composite is well formed** (Gottesman, Definition 10.1) if `X'` is well formed, every
slot is acted on in `X'`, and no slot is measured in `X'`: on a slot the wait follows the
locations of `X'`, none of which is a measurement; on the new qubit the preparation precedes the
measurement; every other qubit is that of `X'`. -/
theorem wellFormed_slotTail (hW : X'.circ.frag.WellFormed)
    (hS : ∀ j, ∃ l, X'.out (.inr j) ∈ (X'.circ.frag.op l).support)
    (hSm : ∀ j l, X'.out (.inr j) ∈ (X'.circ.frag.op l).support →
      ¬ (X'.circ.frag.op l).kind.IsMeas) :
    (slotTail X').circ.frag.WellFormed := by
  have hXq := fun q => (Frag.qubitWF_iff _ q).1 ((Frag.wellFormed_iff _).1 hW q)
  have hord : (slotTail X').circ.frag.order =
      X'.circ.frag.order.map Sum.inl ++ (tailFrag S).order.map Sum.inr := rfl
  rw [Frag.wellFormed_iff]
  intro q
  rw [Frag.qubitWF_iff, hord]
  have hX : ∀ q₁, KindListWF (fun l => ((slotTail X').circ.frag.op l).kind)
      (fun l => (Sum.inl q₁ : (slotTail X').circ.Q) ∈ ((slotTail X').circ.frag.op l).support)
      (X'.circ.frag.order.map Sum.inl) := fun q₁ =>
    KindListWF.of_map (KindListWF.congr (fun _ => rfl)
      (fun _ => inl_mem_support_slotTail_inl.symm) (hXq q₁))
  rcases q with q₁ | (j | u)
  · by_cases hj : ∃ j, X'.out (.inr j) = q₁
    · obtain ⟨j, rfl⟩ := hj
      have hwait : ∀ b ∈ (tailFrag S).order.map Sum.inr,
          (Sum.inl (X'.out (.inr j)) : (slotTail X').circ.Q) ∈
            ((slotTail X').circ.frag.op b).support →
          ((slotTail X').circ.frag.op b).kind = .wait := by
        intro b hb hm
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
        obtain ⟨j', rfl, -⟩ := kind_slotTail_inr_of_inl_mem hm
        rfl
      obtain ⟨l, hl⟩ := hS j
      refine KindListWF.append (hX _)
        ⟨.inl l, List.mem_map_of_mem (X'.circ.frag.mem_order l),
          inl_mem_support_slotTail_inl.2 hl⟩
        (List.pairwise_of_forall_mem_list fun a ha b hb hma hmb => ?_)
        fun a ha b hb hma hmb => ?_
      · rw [Kind.MayPrecede, hwait a ha hma, hwait b hb hmb]
        exact ⟨fun h => h, fun h => h⟩
      · obtain ⟨l', -, rfl⟩ := List.mem_map.1 ha
        rw [Kind.MayPrecede, hwait b hb hmb]
        exact ⟨fun h => h, hSm j l' (inl_mem_support_slotTail_inl.1 hma)⟩
    · refine KindListWF.append_right (hX q₁) fun b hb hm => ?_
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
      obtain ⟨j, -, rfl⟩ := kind_slotTail_inr_of_inl_mem hm
      exact hj ⟨j, rfl⟩
  · refine KindListWF.of_noHit fun a _ hm => ?_
    rcases a with l | x
    · exact inr_notMem_support_slotTail_inl hm
    · replace hm := mem_support_slotTail_inr.1 hm
      rcases x with j' | i
      · exact Sum.inr_ne_inl hm
      · exact Sum.inl_ne_inr (Sum.inr_injective hm)
  · refine KindListWF.append_left (fun a ha hm => ?_) ?_
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      exact inr_notMem_support_slotTail_inl hm
    rw [List.map_append]
    refine KindListWF.append_left (fun a ha hm => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact Sum.inr_ne_inl (mem_support_slotTail_inr.1 hm)
    have h0 : (Sum.inr (Sum.inr u) : (slotTail X').circ.Q) ∈
        ((slotTail X').circ.frag.op (.inr (.inr 0))).support :=
      mem_support_slotTail_inr.2 rfl
    rw [List.map_cons, List.map_cons, List.map_nil]
    refine ⟨fun l hl => ?_, List.pairwise_pair.2 fun _ _ => ⟨fun h => h, fun h => h⟩⟩
    have e := List.find?_cons_of_pos
      (p := fun x => @decide ((Sum.inr (Sum.inr u) : (slotTail X').circ.Q) ∈
        ((slotTail X').circ.frag.op x).support) (Classical.dec _))
      (l := [Sum.inr (Sum.inr 1)]) (a := Sum.inr (Sum.inr 0))
      (@decide_eq_true _ (Classical.dec _) h0)
    obtain rfl := Option.some.inj (hl.symm.trans e)
    exact trivial

/-! ### The waits of the pair qubits -/

variable [Fintype O]

/-- **No location on a pair qubit is a measurement**, if no location of `X'` on a pair qubit is:
the tail does not act on the pair qubits. -/
theorem not_isMeas_slotTail_out
    (hO : ∀ o l, X'.out (.inl o) ∈ (X'.circ.frag.op l).support →
      ¬ (X'.circ.frag.op l).kind.IsMeas) :
    ∀ q ∈ univ.map (slotTail X').out, ∀ x, q ∈ ((slotTail X').circ.frag.op x).support →
      ¬ ((slotTail X').circ.frag.op x).kind.IsMeas := by
  intro q hq x hx
  obtain ⟨o, -, rfl⟩ := mem_map.1 hq
  rcases x with l | x
  · exact hO o l (inl_mem_support_slotTail_inl.1 hx)
  · obtain ⟨j, -, h⟩ := kind_slotTail_inr_of_inl_mem hx
    exact absurd (X'.out.injective h) Sum.inl_ne_inr

variable (hσ : σ.IsWaitComplete (univ.map X'.out))
include hσ

/-- **No wait before the slot measurements** (Gottesman, `arXiv:1310.2984v3`, l.95): if `σ` is
wait complete for all outputs `O ⊕ S` of `X'`, every wait of the composite schedule for the pair
qubits is at the depth of `σ` or later. A qubit of `X'` acted on later in `X'`, measured as a slot,
or a pair qubit, already has a location at every earlier time step. -/
theorem depth_le_wt_slotTail (w : σ.slotTail.Wait (univ.map (slotTail X').out)) :
    σ.depth ≤ σ.slotTail.wt w := by
  by_contra hlt
  push Not at hlt
  have hown := σ.slotTail.wq_mem_support_own w
  have htown := σ.slotTail.time_own_lt w
  obtain ⟨l, hl⟩ : ∃ l, σ.slotTail.own w = .inl l := by
    rcases h : σ.slotTail.own w with l | x
    · exact ⟨l, rfl⟩
    · rw [h] at htown
      exact absurd (depth_le_time_slotTail_inr σ x) (by omega)
  rw [hl] at hown htown
  obtain ⟨q₁, hq₁⟩ : ∃ q₁, σ.slotTail.wq w = Sum.inl q₁ := by
    rcases h : σ.slotTail.wq w with q₁ | u
    · exact ⟨q₁, rfl⟩
    · rw [h] at hown
      exact absurd hown inr_notMem_support_slotTail_inl
  rw [hq₁] at hown
  obtain ⟨l', hl', ht'⟩ := hσ q₁ (σ.slotTail.wt w)
    ⟨l, inl_mem_support_slotTail_inl.1 hown, htown⟩ (by
      rcases σ.slotTail.alive w with ⟨y, hy, hyt⟩ | hy
      · rw [hq₁] at hy
        rcases y with l'' | x
        · exact .inl ⟨l'', inl_mem_support_slotTail_inl.1 hy, hyt⟩
        · obtain ⟨j, -, rfl⟩ := kind_slotTail_inr_of_inl_mem hy
          exact .inr ⟨mem_map_of_mem _ (mem_univ (Sum.inr j)), hlt⟩
      · rw [hq₁] at hy
        obtain ⟨o, -, ho⟩ := mem_map.1 hy
        exact .inr ⟨Sum.inl_injective ho ▸ mem_map_of_mem _ (mem_univ _), hlt⟩)
  exact σ.slotTail.time_ne_wt w (l := .inl l') (hq₁ ▸ inl_mem_support_slotTail_inl.2 hl') ht'

omit hσ in
/-- Every wait of the composite schedule is before the depth of `σ` plus `2`. -/
theorem wt_slotTail_lt (w : σ.slotTail.Wait (univ.map (slotTail X').out)) :
    σ.slotTail.wt w < σ.depth + 2 :=
  depth_slotTail σ ▸ σ.slotTail.wt_lt_depth w

/-- **The waits are on the pair qubits** (Gottesman, `arXiv:1310.2984v3`, l.95): if `σ` is wait
complete for all outputs `O ⊕ S` of `X'`, the qubit of every wait of the composite schedule is a
pair qubit. A slot has no location after its measurement, and the placeholder has locations at
the two time steps `d`, `d + 1` and none before. -/
theorem wq_slotTail (w : σ.slotTail.Wait (univ.map (slotTail X').out)) :
    ∃ o, σ.slotTail.wq w = (slotTail X').out o := by
  have hge := depth_le_wt_slotTail hσ w
  rcases σ.slotTail.alive w with ⟨y, hy, hyt⟩ | hy
  · exfalso
    rcases y with l | x
    · exact absurd ((σ.time_lt_depth l).trans_le hge) (lt_asymm hyt)
    · replace hy := mem_support_slotTail_inr.1 hy
      rcases x with j | i
      · exact absurd hyt (not_lt.2 hge)
      · have hi : σ.slotTail.time (.inr (.inr i)) = σ.depth + i := rfl
        have h0 : σ.slotTail.wq w ∈ ((slotTail X').circ.frag.op (.inr (.inr 0))).support :=
          mem_support_slotTail_inr.2 hy
        refine σ.slotTail.time_ne_wt w h0 ?_
        have hi1 := i.isLt
        have h00 : σ.slotTail.time (.inr (.inr 0)) = σ.depth := rfl
        omega
  · obtain ⟨o, -, ho⟩ := mem_map.1 hy
    exact ⟨o, ho.symm⟩

/-- **The owner of a wait acts at the time step `d - 1` or later**, for `σ` of depth `d` wait
complete for all outputs of `X'`: a pair qubit of `X'` acted on before `d - 1` has a location at
`d - 1`. -/
theorem depth_le_time_own_slotTail (w : σ.slotTail.Wait (univ.map (slotTail X').out)) :
    σ.depth ≤ σ.slotTail.time (σ.slotTail.own w) + 1 := by
  have hge := depth_le_wt_slotTail hσ w
  obtain ⟨o, ho⟩ := wq_slotTail hσ w
  have hown := σ.slotTail.wq_mem_support_own w
  rcases h : σ.slotTail.own w with l | x
  · rw [h, ho] at hown
    have hl := inl_mem_support_slotTail_inl.1 hown
    by_contra hlt
    push Not at hlt
    have htl : σ.slotTail.time (.inl l) = σ.time l := rfl
    obtain ⟨l', hl', ht'⟩ := hσ (X'.out (.inl o)) (σ.depth - 1) ⟨l, hl, by omega⟩
      (.inr ⟨mem_map_of_mem _ (mem_univ _), by omega⟩)
    have hle := σ.slotTail.time_le_time_own w (l := .inl l')
      (ho ▸ inl_mem_support_slotTail_inl.2 hl') (by
        have : σ.slotTail.time (.inl l') = σ.time l' := rfl
        omega)
    rw [h] at hle
    have : σ.slotTail.time (.inl l') = σ.time l' := rfl
    omega
  · exact (depth_le_time_slotTail_inr σ x).trans (Nat.le_succ _)

/-- **Every location owns fewer than five waits** (Gottesman, `arXiv:1310.2984v3`, l.95), for `σ`
wait complete for all outputs of `X'`: an owner acts at the time step `d - 1` or later and its
waits are at `d` or `d + 1`, so it owns at most two waits on each of its at most two qubits
(`Frag.Sched.card_own_eq_le`). -/
theorem card_own_slotTail_lt (x : (slotTail X').circ.Loc) :
    #{w : σ.slotTail.Wait (univ.map (slotTail X').out) | σ.slotTail.own w = x} < 5 := by
  have h := σ.slotTail.card_own_eq_le (univ.map (slotTail X').out) x (fun _ => 3)
    fun w hw => by
      have h1 := depth_le_time_own_slotTail hσ w
      have h2 := wt_slotTail_lt w
      rw [hw] at h1
      omega
  have hs : ∑ q ∈ ((slotTail X').circ.frag.op x).support, (3 - 1) =
      2 * ((slotTail X').circ.frag.op x).kind.arity := by
    simp [Op.support, mul_comm]
  have := ((slotTail X').circ.frag.op x).kind.arity_le_two
  omega

/-- **No owner is a measurement**, for `σ` wait complete for all outputs of `X'` and pair qubits
never measured in `X'`: the owner of a wait acts on its qubit, a pair qubit. -/
theorem not_isMeas_own_slotTail
    (hO : ∀ o l, X'.out (.inl o) ∈ (X'.circ.frag.op l).support →
      ¬ (X'.circ.frag.op l).kind.IsMeas)
    (w : σ.slotTail.Wait (univ.map (slotTail X').out)) :
    ¬ ((slotTail X').circ.frag.op (σ.slotTail.own w)).kind.IsMeas := by
  obtain ⟨o, ho⟩ := wq_slotTail hσ w
  exact not_isMeas_slotTail_out hO _ (ho ▸ mem_map_of_mem _ (mem_univ o)) _
    (σ.slotTail.wq_mem_support_own w)

end Composite

end FTQCLean.Tower
