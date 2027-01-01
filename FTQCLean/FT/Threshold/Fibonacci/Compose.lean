/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRunLift

/-!
# Composing circuits with postselected attempts

A larger circuit is built from a finite family of circuits `S i` (`CSSTower.SelectCircuit`), each
prepared in `M + 1` attempts, and a circuit `W` on fresh qubits: the attempts run, for every `i`
the output qubits of the first accepted attempt (the last one when none is accepted) move into
*slots* of `W`, and `W` runs. The readout of `W` also reads the outcomes of the chosen attempts.

## Main definitions

* `CSSTower.firstOk`: the first accepted attempt, else the last.
* `CSSTower.SelectCircuit.compose`: the composed circuit, a `CSSTower.SelectCircuit`.

## Main statements

* `CSSTower.SelectCircuit.compose_spec`: the run of the composed circuit is the run of `W` from the
  state in which the slots hold the output qubits of the chosen attempts, each attempt having run on
  its own.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III (encoded Bell pairs prepared off line, the rejected ones being
discarded); D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.1.
-/

open Finset

namespace CSSTower

/-- **The first accepted attempt**, and the last attempt when none is accepted. -/
def firstOk {M : ℕ} (a : Fin (M + 1) → Bool) : Fin (M + 1) :=
  ((List.finRange (M + 1)).find? a).getD (Fin.last M)

/-- The attempts before the first accepted one are not accepted. -/
theorem firstOk_spec {M : ℕ} (a : Fin (M + 1) → Bool) (h : ∃ k, a k = true) :
    a (firstOk a) = true ∧ ∀ k < firstOk a, a k = false := by
  cases hf : (List.finRange (M + 1)).find? a with
  | none =>
    obtain ⟨k, hk⟩ := h
    exact absurd hk (by simpa using List.find?_eq_none.mp hf k (List.mem_finRange k))
  | some k =>
    have hk : firstOk a = k := by rw [firstOk, hf, Option.getD_some]
    obtain ⟨h1, as, bs, h2, h3⟩ := List.find?_eq_some_iff_append.mp hf
    rw [hk]
    refine ⟨h1, fun l hl => ?_⟩
    have hs := List.pairwise_lt_finRange (M + 1)
    rw [h2, List.pairwise_append] at hs
    have hl' := List.mem_finRange l
    rw [h2, List.mem_append, List.mem_cons] at hl'
    rcases hl' with hl' | hl' | hl'
    · simpa using h3 l hl'
    · exact absurd hl' hl.ne
    · exact absurd hl (not_lt.mpr ((List.pairwise_cons.mp hs.2.1).1 l hl').le)

namespace SelectCircuit

/-- The two pictures of a state, seen through maps of qubits and labels. -/
def view {Q Q' L L' : Type} (e : Q' → Q) (lab : L' → L) (st : PSt Q L × PSt Q L) :
    PSt Q' L' × PSt Q' L' :=
  ((st.1.comap e).relab lab, (st.2.comap e).relab lab)

section Compose

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : ι → Type} (S : ∀ i, SelectCircuit (O i))
  {κ : ι → Type} [∀ i, Fintype (κ i)] (out : ∀ i, κ i → (S i).Q) (ok : ∀ i, O i → Bool) (M : ℕ)
  {Out : Type} (W : Circuit ((∀ i, O i) → Out)) (slot : (Σ i, κ i) → W.Q)

/-- The qubits of the composed circuit. -/
abbrev CQ : Type := (Σ i, Fin (M + 1) × (S i).Q) ⊕ W.Q

/-- The labels of the composed circuit. -/
abbrev CL : Type := (Σ i, Fin (M + 1) × (S i).L) ⊕ W.L

variable {S M W}

/-- The qubits of the attempt `k` of the part `i`. -/
def inQ (i : ι) (k : Fin (M + 1)) (q : (S i).Q) : CQ S M W := Sum.inl ⟨i, k, q⟩

/-- The labels of the attempt `k` of the part `i`. -/
def inL (i : ι) (k : Fin (M + 1)) (l : (S i).L) : CL S M W := Sum.inl ⟨i, k, l⟩

omit [Fintype ι] [DecidableEq ι] in
theorem inQ_injective (i : ι) (k : Fin (M + 1)) :
    Function.Injective (inQ (S := S) (W := W) i k) := fun a b h => by
  simpa [inQ] using h

omit [Fintype ι] [DecidableEq ι] in
theorem inL_injective (i : ι) (k : Fin (M + 1)) :
    Function.Injective (inL (S := S) (W := W) i k) := fun a b h => by
  simpa [inL] using h

omit [Fintype ι] [DecidableEq ι] in
theorem inQ_ne {i i' : ι} {k k' : Fin (M + 1)} (h : ¬ (i = i' ∧ k = k')) (q : (S i).Q)
    (q' : (S i').Q) : inQ (W := W) i k q ≠ inQ i' k' q' := fun he => h <| by
  have := Sum.inl.inj he
  simp only [Sigma.mk.injEq] at this
  obtain ⟨rfl, h2⟩ := this
  simp only [heq_eq_eq, Prod.mk.injEq] at h2
  exact ⟨rfl, h2.1⟩

omit [Fintype ι] [DecidableEq ι] in
theorem inL_ne {i i' : ι} {k k' : Fin (M + 1)} (h : ¬ (i = i' ∧ k = k')) (l : (S i).L)
    (l' : (S i').L) : inL (W := W) i k l ≠ inL i' k' l' := fun he => h <| by
  have := Sum.inl.inj he
  simp only [Sigma.mk.injEq] at this
  obtain ⟨rfl, h2⟩ := this
  simp only [heq_eq_eq, Prod.mk.injEq] at h2
  exact ⟨rfl, h2.1⟩

/-- A location of a part, in the attempt `k`. -/
def liftLoc (i : ι) (k : Fin (M + 1)) (x : (S i).L × Op (S i).Q) : CL S M W × Op (CQ S M W) :=
  (inL i k x.1, x.2.map (inQ i k) (inQ_injective i k))

/-- A choice of a part, in the attempt `k`. -/
def liftSel (i : ι) (k : Fin (M + 1)) (g : Select (S i).Q (S i).L) :
    Select (CQ S M W) (CL S M W) where
  N := g.N
  blk a := (g.blk a).map (inQ i k)
  checks := g.checks.map (inL i k)
  acc a r := g.acc a fun l => r (inL i k l)
  acc_congr a _ _ h := g.acc_congr a _ _ fun _ hl => h _ (List.mem_map_of_mem hl)
  slot := g.slot.map (inQ i k)

/-- **The choice of the attempt** of the part `i`: the first one whose outcome is accepted; its
output qubits move into the slots. -/
noncomputable def pick (i : ι) : Select (CQ S M W) (CL S M W) where
  N := M
  blk k := (univ : Finset (κ i)).toList.map fun x => inQ i k (out i x)
  checks := (List.finRange (M + 1)).flatMap fun k =>
    (univ : Finset (S i).L).toList.map (inL i k)
  acc k r := ok i ((S i).readout fun l => r (inL i k l))
  acc_congr k r r' h := by
    congr 2
    funext l
    exact h _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
      List.mem_map_of_mem (mem_toList.mpr (mem_univ l))⟩)
  slot := (univ : Finset (κ i)).toList.map fun x => Sum.inr (slot ⟨i, x⟩)

/-- The locations of all attempts of the part `i`. -/
def partProg (i : ι) : List (CL S M W × Op (CQ S M W)) :=
  (List.finRange (M + 1)).flatMap fun k => (S i).prog.map (liftLoc i k)

variable (S W)

/-- The locations of `W` in the composed circuit. -/
def topProg : List (CL S M W × Op (CQ S M W)) :=
  W.prog.map fun x => (Sum.inr x.1, x.2.map Sum.inr Sum.inr_injective)

/-- The choices of the composed circuit: those of the parts, and the choice of the attempt after
the last location of the last attempt. -/
noncomputable def composeSel : CL S M W → List (Select (CQ S M W) (CL S M W))
  | .inl x => ((S x.1).sel x.2.2).map (liftSel x.1 x.2.1) ++
      if x.2.1 = Fin.last M ∧ (S x.1).prog.getLast?.map Prod.fst = some x.2.2 then
        [pick out ok slot x.1] else []
  | .inr _ => []

/-- **The composed circuit**: all attempts at all parts, the choice of an accepted attempt of every
part, whose output qubits move into the slots of `W`, and the locations of `W`. The readout is the
readout of `W` with the outcomes of the chosen attempts. -/
noncomputable abbrev compose (M : ℕ) : SelectCircuit Out where
  Q := CQ S M W
  L := CL S M W
  prog := (univ : Finset ι).toList.flatMap partProg ++ topProg S W
  nodup := by
    have hS : ∀ i (k : Fin (M + 1)), (((S i).prog.map (liftLoc (W := W) i k)).map Prod.fst).Nodup :=
      fun i k => by
        have : ((S i).prog.map (liftLoc (W := W) i k)).map Prod.fst =
            ((S i).prog.map Prod.fst).map (inL i k) := by
          simp only [List.map_map]
          rfl
        rw [this]
        exact (S i).nodup.map (inL_injective i k)
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun i _ => ?_, (nodup_toList _).imp fun {i i'} hii => ?_⟩
      · rw [partProg, List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun k _ => hS i k, (List.nodup_finRange _).imp fun {k k'} hkk => ?_⟩
        intro l hl hl'
        simp only [List.map_map, List.mem_map, Function.comp_apply, liftLoc] at hl hl'
        obtain ⟨x, -, rfl⟩ := hl
        obtain ⟨y, -, hy⟩ := hl'
        exact inL_ne (fun h => hkk h.2.symm) _ _ hy
      · intro l hl hl'
        simp only [partProg, List.map_flatMap, List.map_map, List.mem_flatMap, List.mem_map,
          Function.comp_apply, liftLoc] at hl hl'
        obtain ⟨k, -, x, -, rfl⟩ := hl
        obtain ⟨k', -, y, -, hy⟩ := hl'
        exact inL_ne (fun h => hii h.1.symm) _ _ hy
    · have : (topProg (M := M) S W).map Prod.fst = (W.prog.map Prod.fst).map Sum.inr := by
        simp only [topProg, List.map_map]
        rfl
      rw [this]
      exact W.nodup.map Sum.inr_injective
    · intro l hl l' hl'
      simp only [partProg, topProg, List.map_flatMap, List.map_map, List.mem_flatMap,
        List.mem_map, Function.comp_apply, liftLoc] at hl hl'
      obtain ⟨i, -, k, -, x, -, rfl⟩ := hl
      obtain ⟨y, -, rfl⟩ := hl'
      exact Sum.inl_ne_inr
  complete l := by
    rw [List.map_append, List.mem_append]
    rcases l with ⟨i, k, l⟩ | l
    · left
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((S i).complete l)
      exact List.mem_map.mpr ⟨liftLoc i k x, List.mem_flatMap.mpr ⟨i, mem_toList.mpr (mem_univ i),
        List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map_of_mem hx⟩⟩, rfl⟩
    · right
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (W.complete l)
      exact List.mem_map.mpr ⟨_, List.mem_map_of_mem hx, rfl⟩
  basis := Sum.elim (fun x => (S x.1).basis x.2.2) W.basis
  readout r := W.readout (fun l => r (Sum.inr l)) fun i =>
    (S i).readout fun l => r (inL i ((pick (W := W) out ok slot i).choice r) l)
  sel := composeSel S out ok W slot

/-! ### The run of the composed circuit -/

variable {S out ok W slot}

section Off

variable {Out' : Type} (C : SelectCircuit Out')

/-- A move keeps the bits outside its slot. -/
theorem choose_off (st : PSt C.Q C.L × PSt C.Q C.L) (g : Select C.Q C.L) {u : C.Q}
    (hu : u ∉ g.slot) : (C.choose st g).1.v u = st.1.v u ∧ (C.choose st g).2.v u = st.2.v u := by
  have h : ∀ a, u ∉ (g.slot.zip (g.blk a)).map Prod.fst := fun a hm => by
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hm
    exact hu (List.of_mem_zip hxy).1
  exact ⟨Select.moveV_of_notMem _ _ _ (h _), Select.moveV_of_notMem _ _ _ (h _)⟩

/-- Moves keep the bits outside their slots. -/
theorem foldl_choose_off (gs : List (Select C.Q C.L)) (st : PSt C.Q C.L × PSt C.Q C.L) {u : C.Q}
    (hu : ∀ g ∈ gs, u ∉ g.slot) :
    (gs.foldl C.choose st).1.v u = st.1.v u ∧ (gs.foldl C.choose st).2.v u = st.2.v u := by
  induction gs generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    obtain ⟨h1, h2⟩ := ih (C.choose st g) fun g' hg' => hu g' (List.mem_cons_of_mem _ hg')
    obtain ⟨h3, h4⟩ := C.choose_off st g (hu g List.mem_cons_self)
    exact ⟨h1.trans h3, h2.trans h4⟩

/-- Moves keep the records. -/
theorem foldl_choose_r (gs : List (Select C.Q C.L)) (st : PSt C.Q C.L × PSt C.Q C.L) :
    (gs.foldl C.choose st).1.r = st.1.r ∧ (gs.foldl C.choose st).2.r = st.2.r :=
  C.foldl_moveBoth_fst_r (fun g st => g.choice (C.recOf st)) gs st

/-- A location keeps the bits of the qubits outside it and outside the slots of its choices. -/
theorem stepBoth_off (F : C.L → Fault) (ω : C.L → Bool) (st : PSt C.Q C.L × PSt C.Q C.L)
    (x : C.L × Op C.Q) {u : C.Q} (hx : u ∉ x.2.supp) (hu : ∀ g ∈ C.sel x.1, u ∉ g.slot) :
    (C.stepBoth F ω st x).1.v u = st.1.v u ∧ (C.stepBoth F ω st x).2.v u = st.2.v u := by
  obtain ⟨h1, h2⟩ := C.foldl_choose_off (C.sel x.1) (C.stepPair F ω st x) hu
  exact ⟨h1.trans (step_v_of_notMem hx), h2.trans (step_v_of_notMem hx)⟩

end Off

local notation "𝒞" => compose S out ok W slot M

theorem view_stepPair (F : CL S M W → Fault) (ω : CL S M W → Bool)
    (st : PSt (CQ S M W) (CL S M W) × PSt (CQ S M W) (CL S M W)) (i : ι) (k : Fin (M + 1))
    (x : (S i).L × Op (S i).Q) :
    view (inQ i k) (inL i k) (stepPair 𝒞 F ω st (liftLoc i k x)) =
      (S i).stepPair (fun l => F (inL i k l)) (fun l => ω (inL i k l))
        (view (inQ i k) (inL i k) st) x := by
  refine Prod.ext ?_ ?_
  · exact (congrArg (PSt.relab (inL i k)) (step_map (inQ i k) (inQ_injective i k) _ _ x.2 _ _
      st.1)).trans (step_relab (inL i k) (inL_injective i k) _ x.1 x.2 _ _ _)
  · exact (congrArg (PSt.relab (inL i k)) (step_map (inQ i k) (inQ_injective i k) _ _ x.2 _ _
      st.2)).trans (step_relab (inL i k) (inL_injective i k) _ x.1 x.2 _ _ _)

omit [Fintype ι] in
theorem move_lift (i : ι) (k : Fin (M + 1)) (g : Select (S i).Q (S i).L) (a : Fin (g.N + 1))
    (s : PSt (CQ S M W) (CL S M W)) :
    (((liftSel i k g).move a s).comap (inQ i k)).relab (inL i k) =
      g.move a ((s.comap (inQ i k)).relab (inL i k)) := by
  refine PSt.ext (funext fun q => ?_) rfl
  have h := Select.moveV_map (inQ (W := W) i k) (inQ_injective i k) (s.v ∘ inQ i k) s.v
    (g.slot.zip (g.blk a)) (fun _ => True) (s.v ∘ inQ i k) s.v (fun _ _ => rfl)
    (fun _ _ => rfl) q (Or.inl trivial)
  change Select.moveV ((g.slot.map (inQ i k)).zip ((g.blk a).map (inQ i k))) s.v s.v (inQ i k q) = _
  rw [List.zip_map]
  exact h.symm

theorem view_choose_lift (st : PSt (CQ S M W) (CL S M W) × PSt (CQ S M W) (CL S M W)) (i : ι)
    (k : Fin (M + 1)) (g : Select (S i).Q (S i).L) :
    view (inQ i k) (inL i k) (choose 𝒞 st (liftSel i k g)) =
      (S i).choose (view (inQ i k) (inL i k) st) g :=
  Prod.ext (move_lift i k g _ st.1) (move_lift i k g _ st.2)

theorem view_foldl_choose_lift (st : PSt (CQ S M W) (CL S M W) × PSt (CQ S M W) (CL S M W))
    (i : ι) (k : Fin (M + 1)) (gs : List (Select (S i).Q (S i).L)) :
    view (inQ i k) (inL i k) ((gs.map (liftSel i k)).foldl (choose 𝒞) st) =
      gs.foldl (S i).choose (view (inQ i k) (inL i k) st) := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih =>
    exact (ih _).trans (congrArg (fun s => gs.foldl (S i).choose s) (view_choose_lift st i k g))

/-- The choice of an attempt does not change the parts. -/
theorem view_choose_pick (st : PSt (CQ S M W) (CL S M W) × PSt (CQ S M W) (CL S M W)) (i i' : ι)
    (k : Fin (M + 1)) :
    view (inQ i k) (inL i k) (choose 𝒞 st (pick out ok slot i')) =
      view (inQ i k) (inL i k) st := by
  have h : ∀ q : (S i).Q, (inQ i k q : CQ S M W) ∉ (pick (M := M) (W := W) out ok slot i').slot :=
    fun q hq => by
      obtain ⟨x, -, hx⟩ := List.mem_map.mp hq
      exact Sum.inr_ne_inl hx
  refine Prod.ext (PSt.ext (funext fun q => ?_) rfl) (PSt.ext (funext fun q => ?_) rfl)
  · exact (choose_off 𝒞 st _ (h q)).1
  · exact (choose_off 𝒞 st _ (h q)).2

/-- The choices after a location of the part `i`: its own, and possibly the choice of the
attempt. -/
theorem sel_liftLoc (i : ι) (k : Fin (M + 1)) (x : (S i).L × Op (S i).Q) :
    (compose S out ok W slot M).sel (liftLoc i k x).1 = ((S i).sel x.1).map (liftSel i k) ++
      if k = Fin.last M ∧ (S i).prog.getLast?.map Prod.fst = some x.1 then
        [pick out ok slot i] else [] := rfl

/-- **A location of an attempt acts on it as in the part.** -/
theorem view_stepBoth (F : CL S M W → Fault) (ω : CL S M W → Bool)
    (st : PSt (CQ S M W) (CL S M W) × PSt (CQ S M W) (CL S M W)) (i : ι) (k : Fin (M + 1))
    (x : (S i).L × Op (S i).Q) :
    view (inQ i k) (inL i k) (stepBoth 𝒞 F ω st (liftLoc i k x)) =
      (S i).stepBoth (fun l => F (inL i k l)) (fun l => ω (inL i k l))
        (view (inQ i k) (inL i k) st) x := by
  have h : view (inQ i k) (inL i k) ((((S i).sel x.1).map (liftSel i k)).foldl (choose 𝒞)
      (stepPair 𝒞 F ω st (liftLoc i k x))) = (S i).stepBoth (fun l => F (inL i k l))
        (fun l => ω (inL i k l)) (view (inQ i k) (inL i k) st) x := by
    rw [view_foldl_choose_lift, view_stepPair, stepBoth]
  rw [← h]
  change view (inQ i k) (inL i k) (((compose S out ok W slot M).sel (liftLoc i k x).1).foldl
    (choose 𝒞) (stepPair 𝒞 F ω st (liftLoc i k x))) = _
  rw [sel_liftLoc, List.foldl_append]
  split_ifs
  · exact view_choose_pick _ i i k
  · rfl

/-- A location of an attempt does not act on the other attempts. -/
theorem view_stepBoth_of_ne (F : CL S M W → Fault) (ω : CL S M W → Bool)
    (st : PSt (CQ S M W) (CL S M W) × PSt (CQ S M W) (CL S M W)) {i i' : ι} {k k' : Fin (M + 1)}
    (hne : ¬ (i' = i ∧ k' = k)) (x : (S i).L × Op (S i).Q) :
    view (inQ i' k') (inL i' k') (stepBoth 𝒞 F ω st (liftLoc i k x)) =
      view (inQ i' k') (inL i' k') st := by
  have h1 : ∀ q : (S i').Q, (inQ i' k' q : CQ S M W) ∉ (liftLoc (W := W) i k x).2.supp :=
    fun q hq => by
      rw [liftLoc, CSSTower.Op.supp_map] at hq
      obtain ⟨q', -, hq'⟩ := List.mem_map.mp hq
      exact inQ_ne (fun h => hne ⟨h.1.symm, h.2.symm⟩) _ _ hq'
  have h2 : ∀ q : (S i').Q, ∀ g ∈ (compose S out ok W slot M).sel (liftLoc i k x).1,
      (inQ i' k' q : CQ S M W) ∉ g.slot := fun q g hg hq => by
    rw [sel_liftLoc] at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
      obtain ⟨q', -, hq'⟩ := List.mem_map.mp hq
      exact inQ_ne (fun h => hne ⟨h.1.symm, h.2.symm⟩) _ _ hq'
    · split_ifs at hg
      · obtain rfl := List.mem_singleton.mp hg
        obtain ⟨y, -, hy⟩ := List.mem_map.mp hq
        exact Sum.inr_ne_inl hy
      · exact absurd hg List.not_mem_nil
  have h3 : ∀ l : (S i').L, (inL i' k' l : CL S M W) ≠ (liftLoc (W := W) i k x).1 :=
    fun l => inL_ne hne _ _
  obtain ⟨r1, r2⟩ := foldl_choose_r 𝒞 ((compose S out ok W slot M).sel (liftLoc i k x).1)
    (stepPair 𝒞 F ω st (liftLoc i k x))
  refine Prod.ext (PSt.ext (funext fun q => ?_) (funext fun l => ?_))
    (PSt.ext (funext fun q => ?_) (funext fun l => ?_))
  · exact (stepBoth_off 𝒞 F ω st _ (h1 q) (h2 q)).1
  · exact (congrFun r1 _).trans (step_r_of_ne (h3 l))
  · exact (stepBoth_off 𝒞 F ω st _ (h1 q) (h2 q)).2
  · exact (congrFun r2 _).trans (step_r_of_ne (h3 l))

/-- The choice of the attempt fills the slots. -/
theorem choose_pick_slot (hslot : Function.Injective slot)
    (st : PSt (CQ S M W) (CL S M W) × PSt (CQ S M W) (CL S M W)) (i : ι) (x : κ i) :
    (choose 𝒞 st (pick out ok slot i)).1.v (Sum.inr (slot ⟨i, x⟩)) =
        st.1.v (inQ i ((pick (W := W) out ok slot i).choice (recOf 𝒞 st)) (out i x)) ∧
      (choose 𝒞 st (pick out ok slot i)).2.v (Sum.inr (slot ⟨i, x⟩)) =
        st.2.v (inQ i ((pick (W := W) out ok slot i).choice (recOf 𝒞 st)) (out i x)) := by
  have key : ∀ (c : Fin (M + 1)) (v : CQ S M W → Bool),
      Select.moveV (((univ : Finset (κ i)).toList.map fun x => Sum.inr (slot ⟨i, x⟩)).zip
        ((univ : Finset (κ i)).toList.map fun x => (inQ i c (out i x) : CQ S M W))) v v
          (Sum.inr (slot ⟨i, x⟩)) = v (inQ i c (out i x)) := fun c v => by
    rw [List.zip_map']
    refine Select.moveV_of_mem _ _ _ ?_ (List.mem_map.mpr ⟨x, mem_toList.mpr (mem_univ x), rfl⟩)
    rw [List.map_map]
    refine (nodup_toList _).map fun a b hab => ?_
    have := hslot (Sum.inr.inj hab)
    simpa using this
  exact ⟨key _ st.1.v, key _ st.2.v⟩

/-- The faults or the tape of an attempt. -/
def partOf {α : Type} (F : CL S M W → α) (i : ι) (k : Fin (M + 1)) : (S i).L → α :=
  fun l => F (inL i k l)

theorem view_fold (F : CL S M W → Fault) (ω : CL S M W → Bool) (i : ι) (k : Fin (M + 1))
    (P : List ((S i).L × Op (S i).Q))
    (st : PSt (CQ S M W) (CL S M W) × PSt (CQ S M W) (CL S M W)) :
    view (inQ i k) (inL i k) ((P.map (liftLoc i k)).foldl (stepBoth 𝒞 F ω) st) =
      P.foldl ((S i).stepBoth (partOf F i k) (partOf ω i k)) (view (inQ i k) (inL i k) st) := by
  induction P generalizing st with
  | nil => rfl
  | cons x P ih =>
    exact (ih _).trans (congrArg (fun s => P.foldl ((S i).stepBoth (partOf F i k) (partOf ω i k)) s)
      (view_stepBoth F ω st i k x))

theorem view_fold_of_ne (F : CL S M W → Fault) (ω : CL S M W → Bool) {i i' : ι}
    {k k' : Fin (M + 1)} (hne : ¬ (i' = i ∧ k' = k)) (P : List ((S i).L × Op (S i).Q))
    (st : PSt (CQ S M W) (CL S M W) × PSt (CQ S M W) (CL S M W)) :
    view (inQ i' k') (inL i' k') ((P.map (liftLoc i k)).foldl (stepBoth 𝒞 F ω) st) =
      view (inQ i' k') (inL i' k') st := by
  induction P generalizing st with
  | nil => rfl
  | cons x P ih => exact (ih _).trans (view_stepBoth_of_ne F ω st hne x)

/-- Locations of an attempt after which no attempt is chosen keep the qubits of `W`. -/
theorem top_fold (F : CL S M W → Fault) (ω : CL S M W → Bool) (i : ι) (k : Fin (M + 1))
    (P : List ((S i).L × Op (S i).Q))
    (hP : ∀ x ∈ P, ¬ (k = Fin.last M ∧ (S i).prog.getLast?.map Prod.fst = some x.1))
    (st : PSt (CQ S M W) (CL S M W) × PSt (CQ S M W) (CL S M W)) (q : W.Q) :
    ((P.map (liftLoc i k)).foldl (stepBoth 𝒞 F ω) st).1.v (Sum.inr q) = st.1.v (Sum.inr q) ∧
      ((P.map (liftLoc i k)).foldl (stepBoth 𝒞 F ω) st).2.v (Sum.inr q) = st.2.v (Sum.inr q) := by
  induction P generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons x P ih =>
    obtain ⟨h1, h2⟩ := ih (fun y hy => hP y (List.mem_cons_of_mem _ hy))
      (stepBoth 𝒞 F ω st (liftLoc i k x))
    obtain ⟨h3, h4⟩ := stepBoth_off 𝒞 F ω st (liftLoc i k x) (u := Sum.inr q) (fun hq => by
      rw [liftLoc, CSSTower.Op.supp_map] at hq
      obtain ⟨q', -, hq'⟩ := List.mem_map.mp hq
      exact Sum.inl_ne_inr hq') (fun g hg hq => by
      rw [sel_liftLoc, ite_eq_right (hP x List.mem_cons_self), List.append_nil] at hg
      obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
      obtain ⟨q', -, hq'⟩ := List.mem_map.mp hq
      exact Sum.inl_ne_inr hq')
    exact ⟨h1.trans h3, h2.trans h4⟩

/-- Locations of attempts keep the records of `W`. -/
theorem top_fold_r (F : CL S M W → Fault) (ω : CL S M W → Bool) (i : ι) (k : Fin (M + 1))
    (P : List ((S i).L × Op (S i).Q))
    (st : PSt (CQ S M W) (CL S M W) × PSt (CQ S M W) (CL S M W)) (l : W.L) :
    ((P.map (liftLoc i k)).foldl (stepBoth 𝒞 F ω) st).1.r (Sum.inr l) = st.1.r (Sum.inr l) ∧
      ((P.map (liftLoc i k)).foldl (stepBoth 𝒞 F ω) st).2.r (Sum.inr l) = st.2.r (Sum.inr l) := by
  refine foldl_stepBoth_fst_r 𝒞 F ω _ st fun h => ?_
  rw [List.map_map] at h
  obtain ⟨x, -, hx⟩ := List.mem_map.mp h
  exact Sum.inl_ne_inr hx

/-- The attempts before the last one: each runs on its own, and nothing moves. -/
theorem fold_attempts (F : CL S M W → Fault) (ω : CL S M W → Bool) (i : ι)
    (K : List (Fin (M + 1))) (hK : K.Nodup) (hl : Fin.last M ∉ K)
    (st : PSt (CQ S M W) (CL S M W) × PSt (CQ S M W) (CL S M W)) :
    let st' := (K.flatMap fun k => (S i).prog.map (liftLoc i k)).foldl (stepBoth 𝒞 F ω) st
    (∀ k ∈ K, view (inQ i k) (inL i k) st' = (S i).prog.foldl
        ((S i).stepBoth (partOf F i k) (partOf ω i k)) (view (inQ i k) (inL i k) st)) ∧
      (∀ i' k', ¬ (i' = i ∧ k' ∈ K) → view (inQ i' k') (inL i' k') st' =
        view (inQ i' k') (inL i' k') st) ∧
      (∀ q, st'.1.v (Sum.inr q) = st.1.v (Sum.inr q) ∧ st'.2.v (Sum.inr q) = st.2.v (Sum.inr q)) ∧
      ∀ l, st'.1.r (Sum.inr l) = st.1.r (Sum.inr l) ∧ st'.2.r (Sum.inr l) = st.2.r (Sum.inr l) := by
  induction K generalizing st with
  | nil => exact ⟨fun k hk => absurd hk List.not_mem_nil, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
      fun _ => ⟨rfl, rfl⟩⟩
  | cons k K ih =>
    rw [List.nodup_cons] at hK
    simp only [List.mem_cons, not_or] at hl
    obtain ⟨h1, h2, h3, h4⟩ := ih hK.2 hl.2
      (((S i).prog.map (liftLoc i k)).foldl (stepBoth 𝒞 F ω) st)
    have hk : ∀ x ∈ (S i).prog, ¬ (k = Fin.last M ∧
        (S i).prog.getLast?.map Prod.fst = some x.1) := fun _ _ h => hl.1 h.1.symm
    rw [List.flatMap_cons, List.foldl_append]
    refine ⟨fun k' hk' => ?_, fun i' k' hne => ?_, fun q => ?_, fun l => ?_⟩
    · rcases List.mem_cons.mp hk' with rfl | hk'
      · exact (h2 i k' fun h => hK.1 h.2).trans (view_fold F ω i k' _ st)
      · refine (h1 k' hk').trans ?_
        have hkk : ¬ (i = i ∧ k' = k) := fun h => hK.1 (by rw [← h.2]; exact hk')
        rw [view_fold_of_ne (out := out) (ok := ok) (slot := slot) F ω hkk _ st]
    · refine (h2 i' k' fun h => hne ⟨h.1, List.mem_cons_of_mem _ h.2⟩).trans ?_
      have hkk : ¬ (i' = i ∧ k' = k) := fun h =>
        hne ⟨h.1, by rw [h.2]; exact List.mem_cons_self⟩
      exact view_fold_of_ne (out := out) (ok := ok) (slot := slot) F ω hkk _ st
    · obtain ⟨h5, h6⟩ := top_fold (out := out) (ok := ok) (slot := slot) F ω i k _ hk st q
      exact ⟨(h3 q).1.trans h5, (h3 q).2.trans h6⟩
    · obtain ⟨h5, h6⟩ := top_fold_r (out := out) (ok := ok) (slot := slot) F ω i k
        (S i).prog st l
      exact ⟨(h4 l).1.trans h5, (h4 l).2.trans h6⟩

variable (ok) in
/-- **The chosen attempt** of the part `i`, for the faults `F` and the tape `ω`. -/
def chosen (F : CL S M W → Fault) (ω : CL S M W → Bool) (i : ι) : Fin (M + 1) :=
  firstOk fun k => ok i ((S i).outcome (partOf F i k) (partOf ω i k))

/-- The choice of the attempt on a state in which every attempt has run. -/
theorem pick_choice {F : CL S M W → Fault} {ω : CL S M W → Bool} {i : ι}
    {st : PSt (CQ S M W) (CL S M W) × PSt (CQ S M W) (CL S M W)}
    (h : ∀ k, view (inQ i k) (inL i k) st = (S i).run (partOf F i k) (partOf ω i k)) :
    (pick (W := W) out ok slot i).choice (recOf 𝒞 st) = chosen ok F ω i := by
  have : (fun k => (pick (M := M) (W := W) out ok slot i).acc k (recOf 𝒞 st)) =
      fun k => ok i ((S i).outcome (partOf F i k) (partOf ω i k)) := by
    funext k
    rw [outcome, record, ← h k]
    rfl
  exact congrArg firstOk this

/-- **All attempts at one part**: each runs on its own, and the output qubits of the chosen one
move into the slots. -/
theorem fold_part (hslot : Function.Injective slot) (F : CL S M W → Fault) (ω : CL S M W → Bool)
    (i : ι) (hne : (S i).prog ≠ [])
    (st : PSt (CQ S M W) (CL S M W) × PSt (CQ S M W) (CL S M W))
    (h0 : ∀ k, view (inQ i k) (inL i k) st = (0, 0)) :
    let st' := (partProg i).foldl (stepBoth 𝒞 F ω) st
    (∀ k, view (inQ i k) (inL i k) st' = (S i).run (partOf F i k) (partOf ω i k)) ∧
      (∀ i' k', i' ≠ i → view (inQ i' k') (inL i' k') st' = view (inQ i' k') (inL i' k') st) ∧
      (∀ q, (∀ x, slot ⟨i, x⟩ ≠ q) → st'.1.v (Sum.inr q) = st.1.v (Sum.inr q) ∧
        st'.2.v (Sum.inr q) = st.2.v (Sum.inr q)) ∧
      (∀ x, st'.1.v (Sum.inr (slot ⟨i, x⟩)) = ((S i).run (partOf F i (chosen ok F ω i))
          (partOf ω i (chosen ok F ω i))).1.v (out i x) ∧
        st'.2.v (Sum.inr (slot ⟨i, x⟩)) = ((S i).run (partOf F i (chosen ok F ω i))
          (partOf ω i (chosen ok F ω i))).2.v (out i x)) ∧
      ∀ l, st'.1.r (Sum.inr l) = st.1.r (Sum.inr l) ∧ st'.2.r (Sum.inr l) = st.2.r (Sum.inr l) := by
  intro st'
  have hK : ((List.finRange M).map Fin.castSucc).Nodup :=
    (List.nodup_finRange M).map (Fin.castSucc_injective M)
  have hl : Fin.last M ∉ (List.finRange M).map Fin.castSucc := fun h => by
    obtain ⟨x, -, hx⟩ := List.mem_map.mp h
    exact Fin.castSucc_ne_last x hx
  obtain ⟨h1, h2, h3, h4⟩ := fold_attempts (out := out) (ok := ok) (slot := slot) F ω i _ hK hl st
  set st₁ := (((List.finRange M).map Fin.castSucc).flatMap fun k =>
    (S i).prog.map (liftLoc i k)).foldl (stepBoth 𝒞 F ω) st with hst₁
  have hst' : st' = ((S i).prog.map (liftLoc i (Fin.last M))).foldl (stepBoth 𝒞 F ω) st₁ := by
    change (partProg i).foldl (stepBoth 𝒞 F ω) st = _
    rw [partProg, List.finRange_succ_last, List.flatMap_append, List.foldl_append, ← hst₁]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hv : ∀ k, view (inQ i k) (inL i k) st' = (S i).run (partOf F i k) (partOf ω i k) := by
    intro k
    rw [hst']
    by_cases hk : k = Fin.last M
    · subst hk
      rw [view_fold, h2 i _ fun h => hl h.2, h0]
      rfl
    · rw [view_fold_of_ne F ω (fun h => hk h.2), h1 k ?_, h0]
      · rfl
      · exact List.mem_map.mpr ⟨k.castPred hk, List.mem_finRange _, Fin.castSucc_castPred k hk⟩
  obtain ⟨pre, z, hz⟩ : ∃ pre z, (S i).prog = pre ++ [z] :=
    ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have hlast : (S i).prog.getLast?.map Prod.fst = some z.1 := by rw [hz]; simp
  have hpre : ∀ x ∈ pre, ¬ (Fin.last M = Fin.last M ∧
      (S i).prog.getLast?.map Prod.fst = some x.1) := by
    rintro x hx ⟨-, h⟩
    rw [hlast] at h
    have hnd := (S i).nodup
    rw [hz, List.map_append, List.nodup_append] at hnd
    exact hnd.2.2 _ (List.mem_map_of_mem hx) z.1 (by simp) (Option.some.inj h).symm
  set st₂ := (pre.map (liftLoc i (Fin.last M))).foldl (stepBoth 𝒞 F ω) st₁ with hst₂
  set st₃ := (((S i).sel z.1).map (liftSel i (Fin.last M))).foldl (choose 𝒞)
    (stepPair 𝒞 F ω st₂ (liftLoc i (Fin.last M) z)) with hst₃
  have hst₄ : st' = choose 𝒞 st₃ (pick out ok slot i) := by
    rw [hst', hz, List.map_append, List.foldl_append, ← hst₂]
    change ((compose S out ok W slot M).sel (liftLoc i (Fin.last M) z).1).foldl (choose 𝒞)
      (stepPair 𝒞 F ω st₂ (liftLoc i (Fin.last M) z)) = _
    rw [sel_liftLoc, ite_eq_left ⟨rfl, hlast⟩, List.foldl_append, ← hst₃]
    rfl
  have h23 : ∀ q, st₃.1.v (Sum.inr q) = st₂.1.v (Sum.inr q) ∧
      st₃.2.v (Sum.inr q) = st₂.2.v (Sum.inr q) := fun q => by
    obtain ⟨h5, h6⟩ := foldl_choose_off 𝒞 (((S i).sel z.1).map (liftSel i (Fin.last M)))
      (stepPair 𝒞 F ω st₂ (liftLoc i (Fin.last M) z)) (u := Sum.inr q) fun g hg hq => by
        obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
        obtain ⟨q', -, hq'⟩ := List.mem_map.mp hq
        exact Sum.inl_ne_inr hq'
    have h7 : (Sum.inr q : CQ S M W) ∉ (liftLoc (W := W) i (Fin.last M) z).2.supp := fun hq => by
      rw [liftLoc, CSSTower.Op.supp_map] at hq
      obtain ⟨q', -, hq'⟩ := List.mem_map.mp hq
      exact Sum.inl_ne_inr hq'
    exact ⟨h5.trans (step_v_of_notMem h7), h6.trans (step_v_of_notMem h7)⟩
  have hv₃ : ∀ k, view (inQ i k) (inL i k) st₃ = (S i).run (partOf F i k) (partOf ω i k) :=
    fun k => by
      rw [← hv k, hst₄]
      exact (view_choose_pick st₃ i i k).symm
  refine ⟨hv, fun i' k' hi => ?_, fun q hq => ?_, fun x => ?_, fun l => ?_⟩
  · rw [hst', view_fold_of_ne F ω fun h => hi h.1]
    exact h2 i' k' fun h => hi h.1
  · have h5 : (Sum.inr q : CQ S M W) ∉ (pick (M := M) (W := W) out ok slot i).slot := fun h => by
      obtain ⟨x, -, hx⟩ := List.mem_map.mp h
      exact hq x (Sum.inr.inj hx)
    obtain ⟨h6, h7⟩ := choose_off 𝒞 st₃ _ h5
    obtain ⟨h8, h9⟩ := top_fold (out := out) (ok := ok) (slot := slot) F ω i (Fin.last M) pre
      hpre st₁ q
    rw [hst₄]
    exact ⟨h6.trans ((h23 q).1.trans (h8.trans (h3 q).1)),
      h7.trans ((h23 q).2.trans (h9.trans (h3 q).2))⟩
  · obtain ⟨h6, h7⟩ := choose_pick_slot (out := out) (ok := ok) hslot st₃ i x
    rw [pick_choice hv₃] at h6 h7
    rw [hst₄]
    exact ⟨h6.trans (congrArg (fun s => s.1.v (out i x)) (hv₃ _)),
      h7.trans (congrArg (fun s => s.2.v (out i x)) (hv₃ _))⟩
  · rw [hst']
    obtain ⟨h6, h7⟩ := top_fold_r (out := out) (ok := ok) (slot := slot) F ω i (Fin.last M)
      (S i).prog st₁ l
    exact ⟨h6.trans (h4 l).1, h7.trans (h4 l).2⟩

/-- **All parts**: every attempt runs on its own, and the slots hold the output qubits of the
chosen attempts. -/
theorem fold_parts (hslot : Function.Injective slot) (hne : ∀ i, (S i).prog ≠ [])
    (F : CL S M W → Fault) (ω : CL S M W → Bool) (is : List ι) (his : is.Nodup) :
    let st' := (is.flatMap partProg).foldl (stepBoth 𝒞 F ω) (0, 0)
    (∀ i ∈ is, ∀ k, view (inQ i k) (inL i k) st' = (S i).run (partOf F i k) (partOf ω i k)) ∧
      (∀ i ∉ is, ∀ k, view (inQ i k) (inL i k) st' = (0, 0)) ∧
      (∀ q, (∀ i ∈ is, ∀ x, slot ⟨i, x⟩ ≠ q) → st'.1.v (Sum.inr q) = 0 ∧
        st'.2.v (Sum.inr q) = 0) ∧
      (∀ i ∈ is, ∀ x, st'.1.v (Sum.inr (slot ⟨i, x⟩)) = ((S i).run (partOf F i (chosen ok F ω i))
          (partOf ω i (chosen ok F ω i))).1.v (out i x) ∧
        st'.2.v (Sum.inr (slot ⟨i, x⟩)) = ((S i).run (partOf F i (chosen ok F ω i))
          (partOf ω i (chosen ok F ω i))).2.v (out i x)) ∧
      ∀ l, st'.1.r (Sum.inr l) = 0 ∧ st'.2.r (Sum.inr l) = 0 := by
  induction is using List.reverseRecOn with
  | nil => exact ⟨fun i hi => absurd hi List.not_mem_nil, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩,
      fun i hi => absurd hi List.not_mem_nil, fun _ => ⟨rfl, rfl⟩⟩
  | append_singleton is i ih =>
    rw [List.nodup_append] at his
    have hi : i ∉ is := fun h => his.2.2 i h i (List.mem_singleton_self i) rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih his.1
    have hfold : ((is ++ [i]).flatMap partProg).foldl (stepBoth 𝒞 F ω) (0, 0) =
        (partProg i).foldl (stepBoth 𝒞 F ω)
          ((is.flatMap partProg).foldl (stepBoth 𝒞 F ω) (0, 0)) := by
      rw [List.flatMap_append, List.foldl_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    obtain ⟨g1, g2, g3, g4, g5⟩ := fold_part (ok := ok) hslot F ω i (hne i) _ (h2 i hi)
    rw [hfold]
    refine ⟨fun i' hi' k => ?_, fun i' hi' k => ?_, fun q hq => ?_, fun i' hi' x => ?_,
      fun l => ⟨(g5 l).1.trans (h5 l).1, (g5 l).2.trans (h5 l).2⟩⟩
    · rcases List.mem_append.mp hi' with hi' | hi'
      · exact (g2 i' k fun h => hi (h ▸ hi')).trans (h1 i' hi' k)
      · obtain rfl := List.mem_singleton.mp hi'
        exact g1 k
    · exact (g2 i' k fun h => hi' (h ▸ List.mem_append_right _ (List.mem_singleton_self _))).trans
        (h2 i' (fun h => hi' (List.mem_append_left _ h)) k)
    · obtain ⟨g6, g7⟩ := g3 q (hq i (List.mem_append_right _ (List.mem_singleton_self _)))
      obtain ⟨h6, h7⟩ := h3 q fun i' hi' => hq i' (List.mem_append_left _ hi')
      exact ⟨g6.trans h6, g7.trans h7⟩
    · rcases List.mem_append.mp hi' with hi' | hi'
      · obtain ⟨g6, g7⟩ := g3 (slot ⟨i', x⟩) fun y hy => by
          have := hslot hy
          simp only [Sigma.mk.injEq] at this
          exact hi (this.1 ▸ hi')
        exact ⟨g6.trans (h4 i' hi' x).1, g7.trans (h4 i' hi' x).2⟩
      · obtain rfl := List.mem_singleton.mp hi'
        exact g4 x

/-- **The run of the composed circuit**: `W` runs from states `s` whose record is zero, whose slots
hold the output qubits of the chosen attempts and whose other qubits are zero; the outcome is the
readout of `W` with the outcomes of the chosen attempts. -/
theorem compose_spec (hslot : Function.Injective slot) (hne : ∀ i, (S i).prog ≠ [])
    (F : CL S M W → Fault) (ω : CL S M W → Bool) :
    ∃ s : PSt W.Q W.L × PSt W.Q W.L, s.1.r = 0 ∧ s.2.r = 0 ∧
      (∀ i x, s.1.v (slot ⟨i, x⟩) = ((S i).run (partOf F i (chosen ok F ω i))
          (partOf ω i (chosen ok F ω i))).1.v (out i x) ∧
        s.2.v (slot ⟨i, x⟩) = ((S i).run (partOf F i (chosen ok F ω i))
          (partOf ω i (chosen ok F ω i))).2.v (out i x)) ∧
      (∀ q, (∀ p, slot p ≠ q) → s.1.v q = 0 ∧ s.2.v q = 0) ∧
      (∀ q, ((compose S out ok W slot M).run F ω).1.v (Sum.inr q) =
          (CSSTower.run W.basis W.prog (fun l => (F (Sum.inr l)).1) (fun l => ω (Sum.inr l))
            s.1).v q ∧
        ((compose S out ok W slot M).run F ω).2.v (Sum.inr q) =
          (CSSTower.run (fun l => !W.basis l) W.prog (fun l => (F (Sum.inr l)).2)
            (fun l => ω (Sum.inr l)) s.2).v q) ∧
      (compose S out ok W slot M).outcome F ω =
        W.readout (fun l => if W.basis l then
            (CSSTower.run (fun l => !W.basis l) W.prog (fun l => (F (Sum.inr l)).2)
              (fun l => ω (Sum.inr l)) s.2).r l
          else (CSSTower.run W.basis W.prog (fun l => (F (Sum.inr l)).1)
            (fun l => ω (Sum.inr l)) s.1).r l)
          fun i => (S i).outcome (partOf F i (chosen ok F ω i)) (partOf ω i (chosen ok F ω i)) := by
  obtain ⟨h1, -, h3, h4, h5⟩ := fold_parts (out := out) (ok := ok) (slot := slot) hslot hne F ω
    (univ : Finset ι).toList (nodup_toList _)
  set st := ((univ : Finset ι).toList.flatMap partProg).foldl (stepBoth 𝒞 F ω) (0, 0) with hst
  have hrun : run 𝒞 F ω = (CSSTower.run (compose S out ok W slot M).basis (topProg S W)
      (fun l => (F l).1) ω st.1, CSSTower.run (fun l => !(compose S out ok W slot M).basis l)
        (topProg S W) (fun l => (F l).2) ω st.2) := by
    change ((univ : Finset ι).toList.flatMap partProg ++ topProg S W).foldl (stepBoth 𝒞 F ω) (0, 0)
      = _
    rw [List.foldl_append, ← hst]
    refine foldl_stepBoth_of_sel_nil 𝒞 F ω _ (fun x hx => ?_) st
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    rfl
  have htop : ∀ (β : CL S M W → Bool) (G : CL S M W → PF) (s : PSt (CQ S M W) (CL S M W)),
      ((CSSTower.run β (topProg S W) G ω s).comap Sum.inr).relab Sum.inr =
        CSSTower.run (β ∘ Sum.inr) W.prog (G ∘ Sum.inr) (ω ∘ Sum.inr)
          ((s.comap Sum.inr).relab Sum.inr) := fun β G s => by
    have e : topProg (M := M) S W = (W.prog.map fun x => (Sum.inr x.1, x.2)).map
        fun x => (x.1, x.2.map Sum.inr Sum.inr_injective) := by
      simp only [topProg, List.map_map]
      rfl
    rw [e, run_map, run_relab _ Sum.inr_injective]
  have hrec : ∀ i k, view (inQ i k) (inL i k) (run 𝒞 F ω) |>.1.r =
      (((S i).run (partOf F i k) (partOf ω i k)).1.r : (S i).L → Bool) ∧
      (view (inQ i k) (inL i k) (run 𝒞 F ω)).2.r =
        ((S i).run (partOf F i k) (partOf ω i k)).2.r := fun i k => by
    have hn : ∀ l, (inL i k l : CL S M W) ∉ (topProg S W).map Prod.fst := fun l h => by
      simp only [topProg, List.map_map] at h
      obtain ⟨x, -, hx⟩ := List.mem_map.mp h
      exact Sum.inr_ne_inl hx
    rw [← h1 i (mem_toList.mpr (mem_univ i)) k, hrun]
    exact ⟨funext fun l => run_r_of_notMem (hn l) st.1, funext fun l => run_r_of_notMem (hn l) st.2⟩
  have hrec' : ∀ i k, (fun l => record 𝒞 F ω (inL i k l)) =
      (S i).record (partOf F i k) (partOf ω i k) := fun i k => by
    obtain ⟨g1, g2⟩ := hrec i k
    funext l
    change (if (S i).basis l then (run 𝒞 F ω).2.r (inL i k l) else (run 𝒞 F ω).1.r (inL i k l)) = _
    rw [record, recOf, ← g1, ← g2]
    rfl
  have hch : ∀ i, (pick (W := W) out ok slot i).choice (record 𝒞 F ω) = chosen ok F ω i :=
    fun i => by
      have : (fun k => (pick (M := M) (W := W) out ok slot i).acc k (record 𝒞 F ω)) =
          fun k => ok i ((S i).outcome (partOf F i k) (partOf ω i k)) := by
        funext k
        rw [outcome, ← hrec' i k]
        rfl
      exact congrArg firstOk this
  refine ⟨((st.1.comap Sum.inr).relab Sum.inr, (st.2.comap Sum.inr).relab Sum.inr),
    funext fun l => (h5 l).1, funext fun l => (h5 l).2,
    fun i x => h4 i (mem_toList.mpr (mem_univ i)) x, fun q hq => h3 q fun i _ x => hq ⟨i, x⟩,
    fun q => ?_, ?_⟩
  · rw [hrun]
    exact ⟨congrArg (fun s => s.v q) (htop _ _ st.1), congrArg (fun s => s.v q) (htop _ _ st.2)⟩
  · change W.readout (fun l => record 𝒞 F ω (Sum.inr l)) (fun i => (S i).readout fun l =>
      record 𝒞 F ω (inL i ((pick (W := W) out ok slot i).choice (record 𝒞 F ω)) l)) = _
    refine congrArg₂ W.readout ?_ ?_
    · funext l
      change (if W.basis l then (run 𝒞 F ω).2.r (Sum.inr l) else (run 𝒞 F ω).1.r (Sum.inr l)) = _
      rw [hrun]
      exact congrArg₂ (fun a b => if W.basis l then a else b)
        (congrArg (fun s => s.r l) (htop _ _ st.2)) (congrArg (fun s => s.r l) (htop _ _ st.1))
    · funext i
      rw [hch i, hrec']
      rfl

end Compose

end SelectCircuit

end CSSTower
