/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.Sites
import FTQCLean.FT.Threshold.AGP.Attempts.ShapeSites

/-!
# The choices of a circuit with selected attempts as fixed points of its records

A choice reads records made before it. So a run is the run at fixed choices `c` as soon as the
run at `c` makes the choices `c` on its own record
(`CSSTower.SelectCircuit.run_eq_runWith_of_choice`), and the same holds for the decoder of the
simulation `FT(D)`: the decoder with moves made on the record decoded so far is the decoder at
the fixed choices `c` when the decoder at `c` makes the choices `c` on its decoded record
(`AGP.Compile.trackS_eq_trackSWith`), and it is always the decoder at the choices made on its own
decoded record (`AGP.Compile.trackS_eq_trackSWith_self`).
The encoded choices of `FT(D)` are the choices of `D` on the decoded record
(`AGP.Compile.choice_encSel`): the part of `FT(D)` up to a location decodes the records of the
locations up to there.

A circuit with selected attempts has *choices free of the tape* (`CSSTower.SelectCircuit.TapeFree`)
when its choices do not depend on the tape: in the circuits of the tower an attempt is accepted on
the syndromes of its verification, which the outcomes of the measurements of random bits do not
change (P. Aliferis, D. Gottesman and J. Preskill, §8.3).

## Main definitions

* `CSSTower.SelectCircuit.TapeFree`: the choices do not depend on the tape.

## Main statements

* `CSSTower.SelectCircuit.run_eq_runWith_of_choice`, `CSSTower.SelectCircuit.runWith_congr`.
* `AGP.Compile.trackS_eq_trackSWith`, `AGP.Compile.trackS_eq_trackSWith_self`: the decoder with
  moves at fixed choices.
* `AGP.Compile.choice_encSel`, `AGP.Compile.encCompat_choicesOn`: the encoded choices are the
  choices of `D` on the decoded record.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6.
-/

namespace CSSTower

namespace SelectCircuit

variable {Out : Type} (C : SelectCircuit Out)

/-- **The run is the run at the fixed choices `c`** when the checks of every choice are recorded
before it and the run at `c` makes the choices `c` on its own record. -/
theorem run_eq_runWith_of_choice (hC : C.ChecksBefore) (c : Choice C.Q C.L) (F : C.L → Fault)
    (ω : C.L → Bool)
    (hc : ∀ x ∈ C.prog, ∀ g ∈ C.sel x.1, g.choice (C.recordWith c F ω) = c g) :
    C.run F ω = C.runWith c F ω := by
  refine C.foldl_stepBoth_eq_of_with c F ω _ _ fun pre x rest h g hg => ?_
  have hx : x ∈ C.prog := by rw [h]; simp
  rw [← hc x hx g hg]
  refine g.choice_congr fun l hl => ?_
  have hpre := C.recOf_foldl_moveBoth (fun g _ => c g) (C.sel x.1)
    (C.stepPair F ω (pre.foldl (C.stepWith c F ω) (0, 0)) x)
  have hfin := C.recOf_foldl_stepWith_of_notMem c F ω rest
    (C.stepWith c F ω (pre.foldl (C.stepWith c F ω) (0, 0)) x)
    (C.notMem_rest h (hC pre x rest h g hg l hl))
  rw [recordWith, runWith, h, List.foldl_append, List.foldl_cons, hfin]
  exact (congrFun hpre l).symm

/-- **The run at fixed choices reads only the choices of `C`.** -/
theorem runWith_congr {c c' : Choice C.Q C.L}
    (h : ∀ x ∈ C.prog, ∀ g ∈ C.sel x.1, c g = c' g) (F : C.L → Fault) (ω : C.L → Bool) :
    C.runWith c F ω = C.runWith c' F ω := by
  unfold runWith
  refine List.foldl_ext _ _ _ fun st x hx => ?_
  unfold stepWith
  exact List.foldl_ext _ _ _ fun st' g hg => by rw [h x hx g hg]

/-- The record at fixed choices reads only the choices of `C`. -/
theorem recordWith_congr {c c' : Choice C.Q C.L}
    (h : ∀ x ∈ C.prog, ∀ g ∈ C.sel x.1, c g = c' g) (F : C.L → Fault) (ω : C.L → Bool) :
    C.recordWith c F ω = C.recordWith c' F ω := by
  unfold recordWith
  rw [C.runWith_congr h]

/-- **The choices of `C` do not depend on the tape**: with any faults, every choice is the one made
without tape. -/
def TapeFree : Prop :=
  ∀ (F : C.L → Fault) (ω : C.L → Bool), ∀ x ∈ C.prog, ∀ g ∈ C.sel x.1,
    g.choice (C.record F ω) = g.choice (C.record F 0)

/-- A circuit without choices has choices free of the tape. -/
theorem tapeFree_toSelect {Out : Type} (C : Circuit Out) : C.toSelect.TapeFree :=
  fun _ _ _ _ _ hg => absurd hg List.not_mem_nil

/-- **With choices free of the tape the run is at the choices made without tape.** -/
theorem run_eq_runWith_of_tapeFree (hC : C.ChecksBefore) (hT : C.TapeFree) (F : C.L → Fault)
    (ω : C.L → Bool) : C.run F ω = C.runWith (C.choicesOn (C.record F 0)) F ω := by
  rw [C.run_eq_runWith hC F ω]
  exact C.runWith_congr (fun x hx g hg => hT F ω x hx g hg) F ω

end SelectCircuit

end CSSTower

namespace AGP

namespace Compile

open CSSTower (FQ Lnk SelectCircuit Select Choice TrSt)

/-! ### The registers of the decoders -/

section Regs

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))
  (sel : L → List (Select Q L)) (β : L → Bool)

/-- A gadget writes only the record of its own location. -/
theorem reg_trGad_of_ne (p : Pic) (b : Bool) {l l' : L} (hl : l' ≠ l) (r : Site P → Bool)
    (tr : TrSt Q L) (op : CSSTower.Op Q) : (trGad P p b l r tr op).reg l' = tr.reg l' := by
  cases op with
  | prep q => rfl
  | cnot a c hac =>
    simp only [trGad]
    split_ifs <;> rfl
  | meas q =>
    simp only [trGad]
    split_ifs
    · rfl
    · exact Function.update_of_ne hl _ _
  | wait q => rfl

/-- **The part of `FT(D)` replacing a location writes only the record of that location.** -/
theorem reg_trStep_of_ne (p : Pic) (r : Site P → Bool) (tr : TrSt Q L)
    (x : L × CSSTower.Op Q) {l : L} (hl : l ≠ x.1) : (trStep P p β r tr x).reg l = tr.reg l := by
  unfold trStep
  rw [trEcs_reg]
  exact reg_trGad_of_ne P p _ hl r tr x.2

/-- The registers of both decoders. -/
def regs (t : TrSt Q L × TrSt Q L) : (L → Bool) × (L → Bool) :=
  (t.1.reg, t.2.reg)

omit [DecidableEq L] in
/-- The moves keep the registers. -/
theorem regs_foldl_trMove (gs : List (Select Q L)) (t : TrSt Q L × TrSt Q L) :
    regs (gs.foldl (trMove β) t) = regs t := by
  induction gs generalizing t with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    rfl

omit [DecidableEq L] in
/-- The moves at fixed choices keep the registers. -/
theorem regs_foldl_trMoveWith (c : Choice Q L) (gs : List (Select Q L))
    (t : TrSt Q L × TrSt Q L) : regs (gs.foldl (trMoveWith c) t) = regs t := by
  induction gs generalizing t with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    rfl

/-- The decoder through the locations of `xs` keeps the registers of the other labels. -/
theorem reg_foldl_trStepS_of_notMem (r : Site P → Bool) (xs : List (L × CSSTower.Op Q))
    (t : TrSt Q L × TrSt Q L) {l : L} (hl : l ∉ xs.map Prod.fst) :
    (xs.foldl (trStepS P sel β r) t).1.reg l = t.1.reg l ∧
      (xs.foldl (trStepS P sel β r) t).2.reg l = t.2.reg l := by
  induction xs generalizing t with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (trStepS P sel β r t x) hl.2
    have e := regs_foldl_trMove β (sel x.1) (trStep P .X β r t.1 x, trStep P .Z β r t.2 x)
    simp only [regs, Prod.mk.injEq] at e
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · change ((sel x.1).foldl (trMove β) _).1.reg l = _
      rw [e.1]
      exact reg_trStep_of_ne P β .X r t.1 x hl.1
    · change ((sel x.1).foldl (trMove β) _).2.reg l = _
      rw [e.2]
      exact reg_trStep_of_ne P β .Z r t.2 x hl.1

/-- The decoder at fixed choices through the locations of `xs` keeps the registers of the other
labels. -/
theorem reg_foldl_trStepSWith_of_notMem (c : Choice Q L) (r : Site P → Bool)
    (xs : List (L × CSSTower.Op Q)) (t : TrSt Q L × TrSt Q L) {l : L}
    (hl : l ∉ xs.map Prod.fst) :
    (xs.foldl (trStepSWith P sel β c r) t).1.reg l = t.1.reg l ∧
      (xs.foldl (trStepSWith P sel β c r) t).2.reg l = t.2.reg l := by
  induction xs generalizing t with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (trStepSWith P sel β c r t x) hl.2
    have e := regs_foldl_trMoveWith c (sel x.1)
      (trStep P .X β r t.1 x, trStep P .Z β r t.2 x)
    simp only [regs, Prod.mk.injEq] at e
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · change ((sel x.1).foldl (trMoveWith c) _).1.reg l = _
      rw [e.1]
      exact reg_trStep_of_ne P β .X r t.1 x hl.1
    · change ((sel x.1).foldl (trMoveWith c) _).2.reg l = _
      rw [e.2]
      exact reg_trStep_of_ne P β .Z r t.2 x hl.1

end Regs

/-! ### The decoder at fixed choices -/

section Fixed

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))
  (sel : L → List (Select Q L)) (β : L → Bool) (c : Choice Q L)

omit [DecidableEq L] in
/-- Moves made on registers that give the fixed choices `c` are the moves of `c`. -/
theorem foldl_trMove_eq (gs : List (Select Q L)) (t : TrSt Q L × TrSt Q L)
    (h : ∀ g ∈ gs, g.choice (regOf β t.1 t.2) = c g) :
    gs.foldl (trMove β) t = gs.foldl (trMoveWith c) t := by
  induction gs generalizing t with
  | nil => rfl
  | cons g gs ih =>
    have hg : trMove β t g = trMoveWith c t g := by
      simp only [trMove, trMoveWith, h g List.mem_cons_self]
    rw [List.foldl_cons, List.foldl_cons, hg]
    exact ih _ fun g' hg' => h g' (List.mem_cons_of_mem _ hg')

/-- The decoder through `xs` with moves is the decoder at the fixed choices `c` when, after every
location, the registers so far (along the decoder at `c`) give the choices `c`. -/
theorem foldl_trStepS_eq_of_with (r : Site P → Bool) (xs : List (L × CSSTower.Op Q))
    (t : TrSt Q L × TrSt Q L)
    (hc : ∀ (pre : List (L × CSSTower.Op Q)) (x : L × CSSTower.Op Q)
      (rest : List (L × CSSTower.Op Q)), xs = pre ++ x :: rest → ∀ g ∈ sel x.1,
        g.choice (regOf β (trStep P .X β r (pre.foldl (trStepSWith P sel β c r) t).1 x)
          (trStep P .Z β r (pre.foldl (trStepSWith P sel β c r) t).2 x)) = c g) :
    xs.foldl (trStepS P sel β r) t = xs.foldl (trStepSWith P sel β c r) t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    have hx : trStepS P sel β r t x = trStepSWith P sel β c r t x :=
      foldl_trMove_eq β c (sel x.1) _ fun g hg => hc [] x xs rfl g hg
    rw [List.foldl_cons, List.foldl_cons, hx]
    refine ih _ fun pre y rest h g hg => ?_
    have := hc (x :: pre) y rest (by rw [h, List.cons_append]) g hg
    rwa [List.foldl_cons] at this

/-- The decoder through `xs` with moves is the decoder at the fixed choices `c` when, after every
location, the registers so far (along the decoder with moves) give the choices `c`. -/
theorem foldl_trStepS_eq_of_both (r : Site P → Bool) (xs : List (L × CSSTower.Op Q))
    (t : TrSt Q L × TrSt Q L)
    (hc : ∀ (pre : List (L × CSSTower.Op Q)) (x : L × CSSTower.Op Q)
      (rest : List (L × CSSTower.Op Q)), xs = pre ++ x :: rest → ∀ g ∈ sel x.1,
        g.choice (regOf β (trStep P .X β r (pre.foldl (trStepS P sel β r) t).1 x)
          (trStep P .Z β r (pre.foldl (trStepS P sel β r) t).2 x)) = c g) :
    xs.foldl (trStepS P sel β r) t = xs.foldl (trStepSWith P sel β c r) t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    have hx : trStepS P sel β r t x = trStepSWith P sel β c r t x :=
      foldl_trMove_eq β c (sel x.1) _ fun g hg => hc [] x xs rfl g hg
    rw [List.foldl_cons, List.foldl_cons, hx]
    refine ih _ fun pre y rest h g hg => ?_
    have := hc (x :: pre) y rest (by rw [h, List.cons_append]) g hg
    rwa [List.foldl_cons, hx] at this

end Fixed

section Circuit

variable {Out : Type} (D : SelectCircuit Out)

/-- The registers after a location are those of the end of the decoder, on the labels up to the
location. -/
theorem regOf_trackSWith_of_split (c : Choice D.Q D.L) (r : Site D.prog → Bool)
    {pre rest : List (D.L × CSSTower.Op D.Q)} {x : D.L × CSSTower.Op D.Q}
    (h : D.prog = pre ++ x :: rest) {l : D.L} (hl : l ∈ (pre ++ [x]).map Prod.fst) :
    regOf D.basis (trStep D.prog .X D.basis r
        (pre.foldl (trStepSWith D.prog D.sel D.basis c r) (⟨0, 0⟩, ⟨0, 0⟩)).1 x)
      (trStep D.prog .Z D.basis r
        (pre.foldl (trStepSWith D.prog D.sel D.basis c r) (⟨0, 0⟩, ⟨0, 0⟩)).2 x) l =
      decRSWith D.prog D.sel D.basis c r l := by
  have e : D.prog.foldl (trStepSWith D.prog D.sel D.basis c r) (⟨0, 0⟩, ⟨0, 0⟩) =
      rest.foldl (trStepSWith D.prog D.sel D.basis c r) (trStepSWith D.prog D.sel D.basis c r
        (pre.foldl (trStepSWith D.prog D.sel D.basis c r) (⟨0, 0⟩, ⟨0, 0⟩)) x) := by
    rw [← List.foldl_cons, ← List.foldl_append]
    exact congrArg (fun l => l.foldl (trStepSWith D.prog D.sel D.basis c r) (⟨0, 0⟩, ⟨0, 0⟩)) h
  have hfin := reg_foldl_trStepSWith_of_notMem D.prog D.sel D.basis c r rest
    (trStepSWith D.prog D.sel D.basis c r
      (pre.foldl (trStepSWith D.prog D.sel D.basis c r) (⟨0, 0⟩, ⟨0, 0⟩)) x) (D.notMem_rest h hl)
  have em := regs_foldl_trMoveWith c (D.sel x.1)
    (trStep D.prog .X D.basis r
      (pre.foldl (trStepSWith D.prog D.sel D.basis c r) (⟨0, 0⟩, ⟨0, 0⟩)).1 x,
     trStep D.prog .Z D.basis r
      (pre.foldl (trStepSWith D.prog D.sel D.basis c r) (⟨0, 0⟩, ⟨0, 0⟩)).2 x)
  simp only [regs, Prod.mk.injEq] at em
  unfold decRSWith trackSWith regOf
  rw [e, hfin.1, hfin.2]
  change _ = if D.basis l then ((D.sel x.1).foldl (trMoveWith c) _).2.reg l
    else ((D.sel x.1).foldl (trMoveWith c) _).1.reg l
  rw [em.1, em.2]

/-- The registers after a location are those of the end of the decoder with moves, on the labels
up to the location. -/
theorem regOf_trackS_of_split (r : Site D.prog → Bool)
    {pre rest : List (D.L × CSSTower.Op D.Q)} {x : D.L × CSSTower.Op D.Q}
    (h : D.prog = pre ++ x :: rest) {l : D.L} (hl : l ∈ (pre ++ [x]).map Prod.fst) :
    regOf D.basis (trStep D.prog .X D.basis r
        (pre.foldl (trStepS D.prog D.sel D.basis r) (⟨0, 0⟩, ⟨0, 0⟩)).1 x)
      (trStep D.prog .Z D.basis r
        (pre.foldl (trStepS D.prog D.sel D.basis r) (⟨0, 0⟩, ⟨0, 0⟩)).2 x) l =
      decRS D.prog D.sel D.basis r l := by
  have e : D.prog.foldl (trStepS D.prog D.sel D.basis r) (⟨0, 0⟩, ⟨0, 0⟩) =
      rest.foldl (trStepS D.prog D.sel D.basis r) (trStepS D.prog D.sel D.basis r
        (pre.foldl (trStepS D.prog D.sel D.basis r) (⟨0, 0⟩, ⟨0, 0⟩)) x) := by
    rw [← List.foldl_cons, ← List.foldl_append]
    exact congrArg (fun l => l.foldl (trStepS D.prog D.sel D.basis r) (⟨0, 0⟩, ⟨0, 0⟩)) h
  have hfin := reg_foldl_trStepS_of_notMem D.prog D.sel D.basis r rest
    (trStepS D.prog D.sel D.basis r
      (pre.foldl (trStepS D.prog D.sel D.basis r) (⟨0, 0⟩, ⟨0, 0⟩)) x) (D.notMem_rest h hl)
  have em := regs_foldl_trMove D.basis (D.sel x.1)
    (trStep D.prog .X D.basis r (pre.foldl (trStepS D.prog D.sel D.basis r) (⟨0, 0⟩, ⟨0, 0⟩)).1 x,
     trStep D.prog .Z D.basis r (pre.foldl (trStepS D.prog D.sel D.basis r) (⟨0, 0⟩, ⟨0, 0⟩)).2 x)
  simp only [regs, Prod.mk.injEq] at em
  unfold decRS trackS regOf
  rw [e, hfin.1, hfin.2]
  change _ = if D.basis l then ((D.sel x.1).foldl (trMove D.basis) _).2.reg l
    else ((D.sel x.1).foldl (trMove D.basis) _).1.reg l
  rw [em.1, em.2]

variable {D}

/-- **The decoder with moves is the decoder at the fixed choices `c`** when the checks of every
choice are recorded before it and the decoder at `c` makes the choices `c` on its decoded record. -/
theorem trackS_eq_trackSWith (hD : D.ChecksBefore) (c : Choice D.Q D.L) (r : Site D.prog → Bool)
    (hc : ∀ x ∈ D.prog, ∀ g ∈ D.sel x.1,
      g.choice (decRSWith D.prog D.sel D.basis c r) = c g) :
    trackS D.prog D.sel D.basis r = trackSWith D.prog D.sel D.basis c r := by
  refine foldl_trStepS_eq_of_with D.prog D.sel D.basis c r _ _ fun pre x rest h g hg => ?_
  have hx : x ∈ D.prog := by rw [h]; simp
  rw [← hc x hx g hg]
  exact g.choice_congr fun l hl => regOf_trackSWith_of_split D c r h (hD pre x rest h g hg l hl)

/-- The decoded record at fixed choices that the decoder at those choices reproduces. -/
theorem decRS_eq_decRSWith (hD : D.ChecksBefore) (c : Choice D.Q D.L) (r : Site D.prog → Bool)
    (hc : ∀ x ∈ D.prog, ∀ g ∈ D.sel x.1,
      g.choice (decRSWith D.prog D.sel D.basis c r) = c g) :
    decRS D.prog D.sel D.basis r = decRSWith D.prog D.sel D.basis c r :=
  congrArg (fun t : TrSt D.Q D.L × TrSt D.Q D.L => regOf D.basis t.1 t.2)
    (trackS_eq_trackSWith hD c r hc)

/-- **The decoder with moves is the decoder at the choices made on its own decoded record.** -/
theorem trackS_eq_trackSWith_self (hD : D.ChecksBefore) (r : Site D.prog → Bool) :
    trackS D.prog D.sel D.basis r =
      trackSWith D.prog D.sel D.basis (D.choicesOn (decRS D.prog D.sel D.basis r)) r := by
  refine foldl_trStepS_eq_of_both D.prog D.sel D.basis _ r _ _ fun pre x rest h g hg => ?_
  exact g.choice_congr fun l hl => regOf_trackS_of_split D r h (hD pre x rest h g hg l hl)

/-- The decoded record is the decoded record at the choices made on it. -/
theorem decRS_eq_decRSWith_self (hD : D.ChecksBefore) (r : Site D.prog → Bool) :
    decRS D.prog D.sel D.basis r =
      decRSWith D.prog D.sel D.basis (D.choicesOn (decRS D.prog D.sel D.basis r)) r :=
  congrArg (fun t : TrSt D.Q D.L × TrSt D.Q D.L => regOf D.basis t.1 t.2)
    (trackS_eq_trackSWith_self hD r)

end Circuit

/-! ### The encoded choices -/

section Encoded

variable {Out : Type} {D : SelectCircuit Out} (zf : Lnk D.prog → Bool)

/-- **The decoder through the part of `FT(D)` replacing `x` reads only the sites of its block.** -/
theorem trStep_congr_of_parent {r r' : Site D.prog → Bool} (p : Pic)
    (tr : TrSt D.Q D.L) (x : D.L × CSSTower.Op D.Q)
    (h : ∀ s : Site D.prog, parent s = x.1 → r s = r' s) :
    trStep D.prog p D.basis r tr x = trStep D.prog p D.basis r' tr x := by
  have hg : trGad D.prog p (D.basis x.1) x.1 r tr x.2 =
      trGad D.prog p (D.basis x.1) x.1 r' tr x.2 := by
    cases hop : x.2 with
    | meas q =>
      have hw : measWord r x.1 = measWord r' x.1 := by
        funext i
        simp only [measWord, gadRec]
        split
        · exact h _ rfl
        · rfl
      simp only [trGad, hw]
    | prep q => rfl
    | cnot a b hab => rfl
    | wait q => rfl
  have he : ∀ (qs : List D.Q) (t : TrSt D.Q D.L),
      trEcs D.prog p x.1 r t qs = trEcs D.prog p x.1 r' t qs := by
    intro qs t
    unfold trEcs
    refine List.foldl_ext _ _ _ fun t' q _ => ?_
    by_cases hk : BitTower.IsLink (CSSTower.skel D.prog) (x.1, q)
    · have hw : ecWord p r ⟨(x.1, q), hk⟩ = ecWord p r' ⟨(x.1, q), hk⟩ := by
        funext i
        simp only [ecWord, ecRec]
        split
        · exact h _ rfl
        · rfl
      simp only [hk, ↓reduceDIte, trEC, hw]
    · simp only [hk, ↓reduceDIte]
  unfold trStep
  rw [hg, he]

/-- **The decoded record of a location up to `x` reads only the sites of the part of `FT(D)` up
to `x`.** -/
theorem decRS_maskRec {x : D.L × CSSTower.Op D.Q} (r : Site D.prog → Bool)
    {pre rest : List (D.L × CSSTower.Op D.Q)} (h : D.prog = pre ++ x :: rest) {l : D.L}
    (hl : l ∈ (pre ++ [x]).map Prod.fst) :
    decRS D.prog D.sel D.basis (maskRec D.prog (encChecks D.prog D.basis zf x) r) l =
      decRS D.prog D.sel D.basis r l := by
  have hx1 : x.1 ∉ pre.map Prod.fst := (CSSTower.fst_notMem_of_split D.nodup h).1
  have hpos : BitTower.lpos D.prog x.1 = pre.length := by
    rw [h]
    exact CSSTower.lpos_append_cons hx1
  have htake : D.prog.take (BitTower.lpos D.prog x.1 + 1) = pre ++ [x] := by
    rw [hpos, h, show pre ++ x :: rest = (pre ++ [x]) ++ rest by simp]
    exact List.take_left' (by simp)
  have h' : D.prog = (pre ++ [x]) ++ rest := by rw [h]; simp
  have hag : ∀ y ∈ pre ++ [x], ∀ s : Site D.prog, parent s = y.1 →
      maskRec D.prog (encChecks D.prog D.basis zf x) r s = r s := by
    intro y hy s hs
    have hyD : y ∈ D.prog := by rw [h']; exact List.mem_append_left _ hy
    have hm : s ∈ encChecks D.prog D.basis zf x := by
      unfold encChecks prefixProg
      rw [htake, List.map_flatMap]
      exact List.mem_flatMap.mpr ⟨y, hy, (mem_blockProg_fst (zf := zf) hyD).mpr hs⟩
    simp only [maskRec, hm, decide_true, Bool.true_and]
  have hpre : (pre ++ [x]).foldl (trStepS D.prog D.sel D.basis
        (maskRec D.prog (encChecks D.prog D.basis zf x) r)) (⟨0, 0⟩, ⟨0, 0⟩) =
      (pre ++ [x]).foldl (trStepS D.prog D.sel D.basis r) (⟨0, 0⟩, ⟨0, 0⟩) := by
    refine List.foldl_ext _ _ _ fun t y hy => ?_
    unfold trStepS
    rw [trStep_congr_of_parent .X t.1 y (hag y hy), trStep_congr_of_parent .Z t.2 y (hag y hy)]
  have hl' : l ∉ rest.map Prod.fst := D.notMem_rest h hl
  have key : ∀ r' : Site D.prog → Bool, decRS D.prog D.sel D.basis r' l =
      regOf D.basis ((pre ++ [x]).foldl (trStepS D.prog D.sel D.basis r') (⟨0, 0⟩, ⟨0, 0⟩)).1
        ((pre ++ [x]).foldl (trStepS D.prog D.sel D.basis r') (⟨0, 0⟩, ⟨0, 0⟩)).2 l := by
    intro r'
    have e : D.prog.foldl (trStepS D.prog D.sel D.basis r') (⟨0, 0⟩, ⟨0, 0⟩) =
        rest.foldl (trStepS D.prog D.sel D.basis r')
          ((pre ++ [x]).foldl (trStepS D.prog D.sel D.basis r') (⟨0, 0⟩, ⟨0, 0⟩)) := by
      rw [← List.foldl_append]
      exact congrArg (fun l => l.foldl (trStepS D.prog D.sel D.basis r') (⟨0, 0⟩, ⟨0, 0⟩)) h'
    have hf := reg_foldl_trStepS_of_notMem D.prog D.sel D.basis r' rest
      ((pre ++ [x]).foldl (trStepS D.prog D.sel D.basis r') (⟨0, 0⟩, ⟨0, 0⟩)) hl'
    unfold decRS trackS regOf
    rw [e, hf.1, hf.2]
  rw [key, key, hpre]

/-- **The encoded choice of `g` is the choice of `g` on the decoded record**, when the checks of
the choices of `D` are recorded before them. -/
theorem choice_encSel (hD : D.ChecksBefore) {x : D.L × CSSTower.Op D.Q} (hx : x ∈ D.prog)
    {g : Select D.Q D.L} (hg : g ∈ D.sel x.1) (r : Site D.prog → Bool) :
    ((encSel D.prog D.sel D.basis zf x g).choice r).val =
      (g.choice (decRS D.prog D.sel D.basis r)).val := by
  obtain ⟨pre, rest, h⟩ := List.append_of_mem hx
  have e : g.choice (decRS D.prog D.sel D.basis
      (maskRec D.prog (encChecks D.prog D.basis zf x) r)) =
      g.choice (decRS D.prog D.sel D.basis r) :=
    g.choice_congr fun l hl => decRS_maskRec zf r h (hD pre x rest h g hg l hl)
  exact congrArg Fin.val e

/-- **The choices of `FT(D)` on a record agree with the choices of `D` on the decoded record.** -/
theorem encCompat_choicesOn (hD : D.ChecksBefore) (r : Site D.prog → Bool) :
    EncCompat (D.choicesOn (decRS D.prog D.sel D.basis r)) zf ((ftS D zf).choicesOn r) :=
  fun _ hx _ hg => choice_encSel zf hD hx hg r

end Encoded

end Compile

end AGP
