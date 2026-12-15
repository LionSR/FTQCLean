/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Sched
import FTQCLean.FT.Tower.UnencodeWellFormed

/-!
# Schedules of one step of unencoding and the gaps of its wait completion

In Gottesman's basic model every location takes one time step and a time step in which a qubit
experiences nothing is a wait location (`arXiv:1310.2984v3`, l.95). This file schedules one step
of unencoding `U.step Y` (the encoded circuit `G.compile Y.circ` followed by one copy of the
decoding gadget per output qubit) from a schedule `σ` of `Y`, and bounds the number of waits that
the wait completion of that schedule attaches to one location by a constant of the gadgets. This
is what makes the threshold of a wait-complete tower a constant: the logical error rate per
logical location is controlled by the size of a bounded neighbourhood of it (`arXiv:1310.2984v3`,
l.585–597).

**The schedule** (`Frag.Sched.step`), for a constant `D` at least the size of every rectangle
(`G.rectBound ≤ D`): the location `x` of the rectangle of a location `L` of `Y` is at the time
step `D * σ.time L + i`, where `i` is the position of `x` in the order of the rectangle; the
location `y` of every copy of the decoding gadget is at `D * σ.depth + j`, where `j` is the
position of `y` in the order of the gadget. So the rectangles of one time step of `Y` run in
parallel in one window of `D` time steps, and the copies of the decoding gadget run in parallel
after the last window. Its depth is at most `D * σ.depth + |U|` (`Frag.Sched.depth_step_le`).

**Convention:** the schedule is sequential inside a rectangle and inside a copy of the decoding
gadget (every location has a time step of its own there). This is a choice, not a statement of
the source; it is what makes `D` the size of the largest rectangle rather than its depth.

**The gaps** (`Frag.Sched.wt_lt_time_own_step`). Let `σ` be wait complete for the outputs of
`Y`, let `Y` be well formed with outputs that are never measured, let error correction act on
every qubit of its block (`hec`), and let `|U| ≤ D`. Then every wait of the wait completion of the
step schedule (for the outputs of the step) is less than `2 * D` time steps after its owner.
The cases:

* a qubit of the block of a qubit `q` of `Y`, owned in the window of `σ.time L`: since `σ` is
  wait complete, `q` has a location `L'` at `σ.time L + 1` if it is acted on later or is an output
  before the depth; `L'` is not a measurement (a later location or the output convention forbids
  it), so its rectangle ends with error correction on the block of `q`, which touches the qubit
  within the next window. If `q` is an output in the last window, its copy of the decoding gadget
  touches the qubit within `|U|` time steps after the last window;
* an ancilla of a rectangle: all its locations are in one window;
* a qubit of a copy of the decoding gadget: all its locations, and the depth, are within `|U|`
  time steps after the last window.

With at most two qubits per location (`Kind.arity_le_two`), every location owns at most
`2 * (2 * D - 1)` waits, and every fibre of `Sum.elim id own` has at most `4 * D - 1 ≤ 4 * D`
points (`Frag.Sched.card_fibre_wc_step_le`).

## Main definitions

* `FTQCLean.Tower.Frag.Sched.step`: the schedule of one step of unencoding.

## Main statements

* `FTQCLean.Tower.Frag.Sched.depth_step_le`: its depth.
* `FTQCLean.Tower.Frag.Sched.wt_lt_time_own_step`: every wait of its wait completion is less than
  `2 * D` time steps after its owner.
* `FTQCLean.Tower.Frag.Sched.card_fibre_wc_step_le`: every location owns, with itself, at most
  `4 * D` locations of the wait completion.
* `FTQCLean.Tower.Gadgets.Unenc.not_isMeas_out_step`: the outputs of one step are never measured.
-/

open Finset

namespace FTQCLean.Tower

/-- In a list without repetition, the positions increase along the list. -/
private theorem pairwise_idxOf_lt {α : Type} [BEq α] [LawfulBEq α] {l : List α} (h : l.Nodup) :
    l.Pairwise fun a b => l.idxOf a < l.idxOf b :=
  List.pairwise_iff_getElem.2 fun i j hi hj hij => by
    rw [h.idxOf_getElem, h.idxOf_getElem]
    exact hij

/-- The position of an element of a list of distinct elements of a finite type is less than the
cardinality of the type. -/
private theorem idxOf_lt_card {α : Type} [BEq α] [LawfulBEq α] [Fintype α] {l : List α}
    (h : l.Nodup) {a : α} (ha : a ∈ l) : l.idxOf a < Fintype.card α :=
  (List.idxOf_lt_length_of_mem ha).trans_le h.length_le_card

/-- A time step in the window of `t` is before every time step in a later window. -/
private theorem window_lt {D t t' a b : ℕ} (ha : a < D) (h : t < t') : D * t + a < D * t' + b :=
  calc D * t + a < D * (t + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ D * t' + b := (Nat.mul_le_mul_left D h).trans (Nat.le_add_right _ _)

namespace Gadgets

variable (G : Gadgets) {Out : Type} (C : Circ Out)

/-- The position of a location of a rectangle is less than `rectBound`. -/
theorem idxOf_rectOrder_lt_rectBound {k : Kind} (x : G.RectLoc k) :
    (G.rectOrder k).idxOf x < G.rectBound :=
  (idxOf_lt_card (G.nodup_rectOrder k) (G.mem_rectOrder x)).trans_le
    (le_sup (f := fun k => Fintype.card (G.RectLoc k)) (mem_univ k))

variable {G C}

/-- A location of the rectangle of `L` acting on the block of `q` belongs to a location `L` acting
on `q`. -/
theorem mem_support_of_data_mem {L : C.Loc} {r : G.RectLoc (C.frag.op L).kind} {q : C.Q}
    {b : G.B} (h : (Sum.inl (q, b) : G.EncQ C) ∈ ((G.compile C).frag.op ⟨L, r⟩).support) :
    q ∈ (C.frag.op L).support := by
  rcases r with g | p
  · obtain ⟨j, rfl, -⟩ := (G.data_mem_inl C).1 h
    exact mem_map_of_mem _ (mem_univ j)
  · rw [← ((G.data_mem_inr C).1 h).1]
    exact mem_map_of_mem _ (mem_univ _)

/-- An ancilla of the rectangle of `L₀` is acted on by the rectangle of `L₀` only. -/
theorem eq_of_anc_mem {L L₀ : C.Loc} {r : G.RectLoc (C.frag.op L).kind}
    {a : G.GAnc ⊕ Fin 2 × G.EAnc}
    (h : (Sum.inr (L₀, a) : G.EncQ C) ∈ ((G.compile C).frag.op ⟨L, r⟩).support) : L = L₀ := by
  rcases r with g | p <;> rcases a with a | ⟨i, e⟩
  · exact ((G.gAnc_mem_inl C).1 h).1
  · exact absurd h (G.eAnc_not_mem_inl C)
  · exact absurd h (G.gAnc_not_mem_inr C)
  · exact ((G.eAnc_mem_inr C).1 h).1

end Gadgets

namespace Gadgets.Unenc

variable {G : Gadgets} {U : G.Unenc} {Out O : Type} [Fintype O] [DecidableEq O]
  {Y : OutCirc Out O}

/-- A copy of the decoding gadget acting on the block of `q` belongs to the output qubit `q`. -/
theorem eq_out_of_data_mem_inr {o : O} {y : U.frag.Loc} {q : Y.circ.Q} {b : G.B}
    (h : (Sum.inl (Sum.inl (q, b)) : (U.step Y).circ.Q) ∈
      ((U.step Y).circ.frag.op (Sum.inr (o, y))).support) : Y.out o = q := by
  obtain ⟨u, -, hu⟩ := mem_support_op_inr_iff.1 h
  exact (copyEmb_eq_inl_inl hu).2

/-- No copy of the decoding gadget acts on an ancilla of a rectangle. -/
theorem anc_notMem_support_op_inr {o : O} {y : U.frag.Loc}
    {a : Y.circ.Loc × (G.GAnc ⊕ Fin 2 × G.EAnc)} :
    (Sum.inl (Sum.inr a) : (U.step Y).circ.Q) ∉
      ((U.step Y).circ.frag.op (Sum.inr (o, y))).support := by
  intro h
  obtain ⟨u, -, hu⟩ := mem_support_op_inr_iff.1 h
  rcases u with b | a'
  · rw [copyEmb_inl] at hu
    exact Sum.inl_ne_inr (Sum.inl_injective hu)
  · rw [copyEmb_inr] at hu
    exact Sum.inr_ne_inl hu

variable (U Y)

/-- **The outputs of one step of unencoding are never measured**, if the output ancilla of the
decoding gadget is never measured (the step of `Gadgets.Unenc.not_isMeas_of_out_mem`, for any
circuit `Y`). -/
theorem not_isMeas_out_step
    (hUmeas : ∀ y, Sum.inr U.out ∈ (U.frag.op y).support → ¬ (U.frag.op y).kind.IsMeas)
    (o : O) (L : (U.step Y).circ.frag.Loc) (hm : (U.step Y).out o ∈
      ((U.step Y).circ.frag.op L).support) : ¬ ((U.step Y).circ.frag.op L).kind.IsMeas := by
  rcases L with x | ⟨o', y⟩
  · rw [step_out] at hm
    exact absurd hm inr_notMem_support_op_inl
  · by_cases h : o' = o
    · subst h
      obtain ⟨u, hu, he⟩ := mem_support_op_inr_iff.1 hm
      rw [out_step_eq_copyEmb] at he
      exact hUmeas y ((U.copyEmb Y o').injective he ▸ hu)
    · exact absurd hm (U.copyEmb_notMem_support Y h y (Sum.inr U.out))

end Gadgets.Unenc

namespace Frag.Sched

open Gadgets Gadgets.Unenc

variable {G : Gadgets} (U : G.Unenc) {Out O : Type} [Fintype O] [DecidableEq O]
  {Y : OutCirc Out O} (σ : Y.circ.frag.Sched) (D : ℕ) (hD : G.rectBound ≤ D)

/-- **The schedule of one step of unencoding** (Gottesman, `arXiv:1310.2984v3`, l.95: every
location takes one time step), for `D ≥ G.rectBound`: the location `x` of the rectangle of `L` at
`D * σ.time L` plus the position of `x` in the rectangle, and the location `y` of every copy of the
decoding gadget at `D * σ.depth` plus the position of `y` in the gadget. The rectangles of one time
step of `Y` share one window of `D` time steps, and are sequential inside (a convention). -/
def step : (U.step Y).circ.frag.Sched where
  time := Sum.elim (fun x : (G.compile Y.circ).frag.Loc =>
      D * σ.time x.1 + (G.rectOrder (Y.circ.frag.op x.1).kind).idxOf x.2)
    fun p : (Frag.par O U.frag).Loc => D * σ.depth + U.frag.order.idxOf p.2
  compat := by
    have hidx : ∀ {k : Kind} (x : G.RectLoc k), (G.rectOrder k).idxOf x < D :=
      fun x => (G.idxOf_rectOrder_lt_rectBound x).trans_le hD
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 (G.pairwise_encOrder Y.circ
      (fun L => (pairwise_idxOf_lt (G.nodup_rectOrder _)).imp fun h _ _ _ =>
        Nat.add_lt_add_left h _)
      ((σ.compat.and Y.circ.frag.nodup).imp fun {L L'} h r r' u hu hu' => ?_)), ?_, ?_⟩
    · rcases u with y | z
      · replace hu := mem_support_op_inl_iff.1 hu
        replace hu' := mem_support_op_inl_iff.1 hu'
        rcases y with ⟨q, b⟩ | ⟨L₀, a⟩
        · exact window_lt (hidx r) (h.1 q (mem_support_of_data_mem hu)
            (mem_support_of_data_mem hu'))
        · exact absurd ((eq_of_anc_mem hu).trans (eq_of_anc_mem hu').symm) h.2
      · exact absurd hu inr_notMem_support_op_inl
    · refine List.pairwise_map.2 ?_
      have e : (Frag.par O U.frag).order =
          (univ : Finset O).toList.flatMap fun o => U.frag.order.map (Prod.mk o) := rfl
      rw [e]
      refine List.pairwise_flatMap.2 ⟨fun o _ => List.pairwise_map.2
        ((pairwise_idxOf_lt U.frag.nodup).imp fun h _ _ _ => ?_),
        (nodup_toList _).imp fun {o o'} hne a ha b hb u hu hu' => ?_⟩
      · exact Nat.add_lt_add_left h _
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
        obtain ⟨y', -, rfl⟩ := List.mem_map.1 hb
        obtain ⟨v, -, rfl⟩ := mem_support_op_inr_iff.1 hu
        exact absurd hu' (U.copyEmb_notMem_support Y (Ne.symm hne) y' v)
    · intro a ha b hb u _ _
      obtain ⟨⟨L, r⟩, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨⟨o, y⟩, -, rfl⟩ := List.mem_map.1 hb
      exact window_lt (hidx r) (σ.time_lt_depth L)

variable {U σ D hD}

/-- The time step of a location of a rectangle in the step schedule. -/
@[simp] theorem step_time_inl (L : Y.circ.Loc) (r : G.RectLoc (Y.circ.frag.op L).kind) :
    (σ.step U D hD).time (Sum.inl ⟨L, r⟩) =
      D * σ.time L + (G.rectOrder (Y.circ.frag.op L).kind).idxOf r := rfl

/-- The time step of a location of a copy of the decoding gadget in the step schedule. -/
@[simp] theorem step_time_inr (o : O) (y : U.frag.Loc) :
    (σ.step U D hD).time (Sum.inr (o, y)) = D * σ.depth + U.frag.order.idxOf y := rfl

variable (U σ D hD)

/-- **The depth of the step schedule**: at most `D` time steps per time step of `σ`, and the
copies of the decoding gadget after them. -/
theorem depth_step_le :
    (σ.step U D hD).depth ≤ D * σ.depth + Fintype.card U.frag.Loc := by
  refine Finset.sup_le fun x _ => ?_
  rcases x with ⟨L, r⟩ | ⟨o, y⟩
  · have := window_lt (b := 0) ((G.idxOf_rectOrder_lt_rectBound r).trans_le hD)
      (σ.time_lt_depth L)
    simp only [step_time_inl]
    omega
  · have := idxOf_lt_card U.frag.nodup (U.frag.mem_order y)
    simp only [step_time_inr]
    omega

variable {U σ D hD}

/-- **Error correction on the block of the next location**: a location `L'` of `Y` acting on `q`
that is not a measurement has, in its rectangle, a location acting on the qubit `b` of the block
of `q`, in the window of `σ.time L'`, when error correction acts on every qubit of its block. -/
theorem exists_ec_step (hec : ∀ b, ∃ e, (Sum.inl b : G.B ⊕ G.EAnc) ∈ (G.ec.op e).support)
    {L' : Y.circ.Loc} {q : Y.circ.Q} (hq : q ∈ (Y.circ.frag.op L').support)
    (hm : ¬ (Y.circ.frag.op L').kind.IsMeas) (b : G.B) :
    ∃ l', (Sum.inl (Sum.inl (q, b)) : (U.step Y).circ.Q) ∈ ((U.step Y).circ.frag.op l').support ∧
      D * σ.time L' ≤ (σ.step U D hD).time l' ∧ (σ.step U D hD).time l' < D * σ.time L' + D := by
  obtain ⟨j, -, hj⟩ := mem_map.1 hq
  have hj' : j.val < (Y.circ.frag.op L').kind.outArity := by
    simp only [Kind.outArity, hm, ite_false]
    exact j.isLt
  obtain ⟨e, he⟩ := hec b
  refine ⟨Sum.inl ⟨L', .inr (⟨j, hj'⟩, e)⟩, mem_support_op_inl_iff.2
    ((G.data_mem_inr Y.circ).2 ⟨?_, he⟩), ?_, ?_⟩
  · rw [← hj]
    exact congrArg _ (Fin.ext rfl)
  · simp
  · have := (G.idxOf_rectOrder_lt_rectBound (k := (Y.circ.frag.op L').kind)
      (.inr (⟨j, hj'⟩, e))).trans_le hD
    simp only [step_time_inl]
    omega

/-- **Every wait of the wait completion of the step schedule is less than `2 * D` time steps
after its owner** (Gottesman, `arXiv:1310.2984v3`, l.95 and l.585–597), for the outputs of the
step, when `σ` is wait complete for the outputs of `Y`, `Y` is well formed with outputs that are
never measured, error correction acts on every qubit of its block, and the decoding gadget has at
most `D` locations. -/
theorem wt_lt_time_own_step (hU : Fintype.card U.frag.Loc ≤ D)
    (hec : ∀ b, ∃ e, (Sum.inl b : G.B ⊕ G.EAnc) ∈ (G.ec.op e).support)
    (hσ : σ.IsWaitComplete (univ.map Y.out)) (hW : Y.circ.frag.WellFormed)
    (hYmeas : ∀ o L, Y.out o ∈ (Y.circ.frag.op L).support → ¬ (Y.circ.frag.op L).kind.IsMeas)
    (w : (σ.step U D hD).Wait (univ.map (U.step Y).out)) :
    (σ.step U D hD).wt w < (σ.step U D hD).time ((σ.step U D hD).own w) + 2 * D := by
  have hidx : ∀ {k : Kind} (x : G.RectLoc k), (G.rectOrder k).idxOf x < D :=
    fun x => (G.idxOf_rectOrder_lt_rectBound x).trans_le hD
  have hUidx : ∀ y, U.frag.order.idxOf y < D :=
    fun y => (idxOf_lt_card U.frag.nodup (U.frag.mem_order y)).trans_le hU
  have hdepth := depth_step_le U σ D hD
  have hl := (σ.step U D hD).wq_mem_support_own w
  have ht := (σ.step U D hD).time_own_lt w
  have hnext : ∀ l', (σ.step U D hD).wq w ∈ ((U.step Y).circ.frag.op l').support →
      (σ.step U D hD).time ((σ.step U D hD).own w) < (σ.step U D hD).time l' →
        (σ.step U D hD).wt w < (σ.step U D hD).time l' :=
    fun _ h h' => (σ.step U D hD).wt_lt_time w h h'
  obtain ⟨u, hu⟩ : ∃ u, (σ.step U D hD).wq w = u := ⟨_, rfl⟩
  obtain ⟨l, hlo⟩ : ∃ l, (σ.step U D hD).own w = l := ⟨_, rfl⟩
  have halive := (σ.step U D hD).alive w
  rw [hu] at hl hnext halive
  rw [hlo] at hl ht hnext ⊢
  rcases halive with ⟨l'', hl'', hlt''⟩ | hout
  · rcases l with ⟨L, r⟩ | ⟨o, y⟩
    · rcases u with (⟨q, b⟩ | ⟨L₀, a⟩) | z
      · -- a qubit of the block of `q`
        replace hl := mem_support_op_inl_iff.1 hl
        have hqL := mem_support_of_data_mem hl
        have hown : D * σ.time L ≤ (σ.step U D hD).time (.inl ⟨L, r⟩) := by simp
        have fin : (∃ L', q ∈ (Y.circ.frag.op L').support ∧ σ.time L' = σ.time L + 1 ∧
            ¬ (Y.circ.frag.op L').kind.IsMeas) →
            (σ.step U D hD).wt w < (σ.step U D hD).time (.inl ⟨L, r⟩) + 2 * D := by
          rintro ⟨L', hq', ht', hm'⟩
          obtain ⟨l', hl', h1, h2⟩ := exists_ec_step (σ := σ) (hD := hD) hec hq' hm' b
          have h3 : (σ.step U D hD).time (.inl ⟨L, r⟩) < (σ.step U D hD).time l' := by
            have := hidx r
            simp only [step_time_inl] at h1 ⊢
            rw [ht', mul_add, mul_one] at h1
            omega
          have := hnext l' hl' h3
          rw [ht', mul_add, mul_one] at h2
          omega
        rcases l'' with ⟨L'', r''⟩ | ⟨o, y''⟩
        · replace hl'' := mem_support_op_inl_iff.1 hl''
          have hqL'' := mem_support_of_data_mem hl''
          have h'' := hidx r''
          simp only [step_time_inl] at hlt'' hown ⊢
          rcases lt_trichotomy (σ.time L'') (σ.time L + 1) with h | h | h
          · have := Nat.mul_le_mul_left D (Nat.le_of_lt_succ h)
            omega
          · rw [h, mul_add, mul_one] at hlt''
            omega
          · obtain ⟨L', hq', ht'⟩ := hσ q (σ.time L + 1) ⟨L, hqL, Nat.lt_succ_self _⟩
              (.inl ⟨L'', hqL'', h⟩)
            exact fin ⟨L', hq', ht', (mayPrecede_of_time_lt hW hq' hqL'' (ht' ▸ h)).2⟩
        · have ho := eq_out_of_data_mem_inr hl''
          by_cases hT : σ.time L + 1 < σ.depth
          · obtain ⟨L', hq', ht'⟩ := hσ q (σ.time L + 1) ⟨L, hqL, Nat.lt_succ_self _⟩
              (.inr ⟨mem_map.2 ⟨o, mem_univ _, ho⟩, hT⟩)
            exact fin ⟨L', hq', ht', hYmeas o L' (ho ▸ hq')⟩
          · have hT' := Nat.mul_le_mul_left D (not_lt.1 hT)
            have := hUidx y''
            simp only [step_time_inr] at hlt''
            rw [mul_add, mul_one] at hT'
            omega
      · -- an ancilla of a rectangle
        replace hl := mem_support_op_inl_iff.1 hl
        obtain rfl := eq_of_anc_mem hl
        rcases l'' with ⟨L'', r''⟩ | ⟨o, y''⟩
        · replace hl'' := mem_support_op_inl_iff.1 hl''
          obtain rfl := eq_of_anc_mem hl''
          have := hidx r''
          simp only [step_time_inl] at hlt'' ⊢
          omega
        · exact absurd hl'' anc_notMem_support_op_inr
      · exact absurd hl inr_notMem_support_op_inl
    · -- a location of a copy of the decoding gadget
      rcases l'' with ⟨L'', r''⟩ | ⟨o'', y''⟩
      · have := window_lt (b := U.frag.order.idxOf y) (hidx r'') (σ.time_lt_depth L'')
        simp only [step_time_inl, step_time_inr] at hlt'' ht this
        omega
      · have := hUidx y''
        simp only [step_time_inr] at hlt'' ⊢
        omega
  · -- an output qubit of the step
    obtain ⟨o, -, rfl⟩ := mem_map.1 hout
    rw [step_out] at hl
    rcases l with x | ⟨o', y⟩
    · exact absurd hl inr_notMem_support_op_inl
    · have := (σ.step U D hD).wt_lt_depth w
      simp only [step_time_inr] at this ⊢
      omega

/-- **The fibres of the wait completion of the step schedule** (Gottesman, `arXiv:1310.2984v3`,
l.95 and l.585–597): every location of one step of unencoding owns, with itself, at most
`4 * D` locations of the wait completion for the outputs of the step, under the hypotheses of
`Frag.Sched.wt_lt_time_own_step`. More precisely at most `2 * (2 * D - 1) + 1`, since a location
acts on at most two qubits. -/
theorem card_fibre_wc_step_le (hU : Fintype.card U.frag.Loc ≤ D)
    (hec : ∀ b, ∃ e, (Sum.inl b : G.B ⊕ G.EAnc) ∈ (G.ec.op e).support)
    (hσ : σ.IsWaitComplete (univ.map Y.out)) (hW : Y.circ.frag.WellFormed)
    (hYmeas : ∀ o L, Y.out o ∈ (Y.circ.frag.op L).support → ¬ (Y.circ.frag.op L).kind.IsMeas)
    (l : (U.step Y).circ.frag.Loc) :
    #{x | Sum.elim id ((σ.step U D hD).own (out := univ.map (U.step Y).out)) x = l} ≤ 4 * D := by
  classical
  have e : (univ.filter fun x =>
      Sum.elim id ((σ.step U D hD).own (out := univ.map (U.step Y).out)) x = l) =
      ({l} : Finset _).disjSum (univ.filter fun w => (σ.step U D hD).own w = l) := by
    ext x
    rcases x with x | x <;> simp
  have hw := (σ.step U D hD).card_own_eq_le (univ.map (U.step Y).out) l (fun _ => 2 * D)
    fun w hw => by
      subst hw
      exact wt_lt_time_own_step hU hec hσ hW hYmeas w
  have hs : #((U.step Y).circ.frag.op l).support ≤ 2 := by
    rw [Op.support, card_map, card_univ, Fintype.card_fin]
    exact Kind.arity_le_two _
  rw [sum_const, smul_eq_mul] at hw
  have := Nat.mul_le_mul_right (2 * D - 1) hs
  have hpos : 0 < D := by
    rcases l with ⟨L, r⟩ | ⟨o, y⟩
    · exact (Nat.zero_le _).trans_lt ((G.idxOf_rectOrder_lt_rectBound r).trans_le hD)
    · exact (Nat.zero_le _).trans_lt
        ((idxOf_lt_card U.frag.nodup (U.frag.mem_order y)).trans_le hU)
  rw [e, card_disjSum, card_singleton]
  omega

end Frag.Sched

end FTQCLean.Tower
