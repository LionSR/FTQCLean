/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedRep.GadgetSim

/-!
# The moves of the encoded circuit

After a gadget the fresh blocks take the place of the inputs (`BiasedRep.relabel`), and the choices
of the simulated circuit move blocks (`BiasedRep.encSel`). A move of qubits is a reading of the old
values at other qubits (`BiasedRep.moveV_eq_comp`), and a move of blocks does the same on every
qubit of the blocks. At fixed choices the run of the encoded circuit is the run of the gadgets, each
followed by the moves of its location (`BiasedRep.foldl_gad`).

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section III; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Definition 14.2.
-/

open Finset

namespace BiasedRep

open CSSTower (Op PF Fault PSt SelectCircuit Select Choice)

/-! ### Moves -/

section Moves

variable {Q Q' α : Type} [DecidableEq Q] [DecidableEq Q']

/-- **A move is a reading at other qubits.** -/
theorem moveV_eq_comp (ps : List (Q × Q)) (v : Q → α) (q : Q) :
    Select.moveV ps v v q = v (Select.moveV ps id id q) :=
  Select.moveV_comp v ps id id q

/-- A move along a row of pairs with distinct first qubits. -/
theorem moveV_row {n : ℕ} (f g : Fin n → Q') (hf : Function.Injective f) (src v : Q' → α) :
    (∀ i, Select.moveV (((List.finRange n).map f).zip ((List.finRange n).map g)) src v (f i) =
      src (g i)) ∧
    ∀ q, (∀ i, f i ≠ q) →
      Select.moveV (((List.finRange n).map f).zip ((List.finRange n).map g)) src v q = v q := by
  rw [List.zip_map']
  have h : ((List.finRange n).map fun i => (f i, g i)).map Prod.fst = (List.finRange n).map f := by
    rw [List.map_map]
    rfl
  refine ⟨fun i => Select.moveV_of_mem _ _ _ ?_ (List.mem_map_of_mem (List.mem_finRange i)),
    fun q hq => Select.moveV_of_notMem _ _ _ ?_⟩
  · rw [h]
    exact (List.nodup_finRange n).map hf
  · rw [h]
    exact fun hm => by
      obtain ⟨i, -, hi⟩ := List.mem_map.mp hm
      exact hq i hi

theorem moveV_append (ps ps' : List (Q × Q)) (src v : Q → α) :
    Select.moveV (ps ++ ps') src v = Select.moveV ps' src (Select.moveV ps src v) :=
  List.foldl_append

/-- **A move of blocks** acts on every qubit of the blocks as the move of the qubits. -/
theorem moveV_blocks {t : ℕ} (A B : List Q) (src v : Qb Q t → α) (q : Q)
    (i : Fin (2 * t + 1)) :
    Select.moveV ((A.flatMap (block t)).zip (B.flatMap (block t))) src v (.data q i) =
      Select.moveV (A.zip B) (fun q => src (.data q i)) (fun q => v (.data q i)) q := by
  induction A generalizing B v with
  | nil => rfl
  | cons a A ih =>
    cases B with
    | nil => rw [List.flatMap_nil, List.zip_nil_right, List.zip_nil_right]; rfl
    | cons b B =>
      rw [List.flatMap_cons, List.flatMap_cons, List.zip_append (by simp [block]), moveV_append,
        List.zip_cons_cons, Select.moveV_cons, ih]
      obtain ⟨h1, h2⟩ := moveV_row (fun i => (Qb.data a i : Qb Q t)) (Qb.data b)
        (fun _ _ h => by simpa using h) src v
      refine congrArg (fun w => Select.moveV (A.zip B) _ w q) (funext fun q' => ?_)
      by_cases hq : q' = a
      · subst hq
        rw [Function.update_self]
        exact h1 i
      · rw [Function.update_of_ne hq]
        exact h2 _ fun i' he => hq (by simpa using (Qb.data.inj he).1.symm)

/-- **The fresh blocks take the place of the inputs.** -/
theorem moveV_relabel {t : ℕ} (op : Op Q) (v : Qb Q t → α) (q : Q) (i : Fin (2 * t + 1)) :
    Select.moveV (((ports op).flatMap fun j => block t (op.qubit j)).zip
      ((ports op).flatMap fun j => (List.finRange (2 * t + 1)).map (.fresh j))) v v (.data q i) =
        match op.port q with
        | some j => v (.fresh j i)
        | none => v (.data q i) := by
  have hrow := fun (a : Q) (j : Bool) (w : Qb Q t → α) =>
    moveV_row (fun i => (Qb.data a i : Qb Q t)) (Qb.fresh j) (fun _ _ h => by simpa using h) v w
  have hone : ∀ a : Q, op.port q = (if q = a then some false else none) →
      ports op = [false] → op.qubit false = a →
      Select.moveV (((ports op).flatMap fun j => block t (op.qubit j)).zip
        ((ports op).flatMap fun j => (List.finRange (2 * t + 1)).map (.fresh j))) v v
          (.data q i) = match op.port q with
        | some j => v (.fresh j i)
        | none => v (.data q i) := by
    intro a h1 h2 h3
    rw [h1, h2, List.flatMap_singleton, List.flatMap_singleton, h3]
    by_cases hq : q = a
    · rw [ite_eq_left hq, hq]
      exact (hrow a false v).1 i
    · rw [ite_eq_right hq]
      exact (hrow a false v).2 _ fun i' he => hq (Qb.data.inj he).1.symm
  cases op with
  | cnot a c hac =>
    change Select.moveV ((block t a ++ (block t c ++ [])).zip
      ((List.finRange (2 * t + 1)).map (Qb.fresh false) ++
        ((List.finRange (2 * t + 1)).map (Qb.fresh true) ++ []))) v v (.data q i) =
      match (if q = a then some false else if q = c then some true else none) with
        | some j => v (.fresh j i)
        | none => v (.data q i)
    rw [List.append_nil, List.append_nil, List.zip_append (by simp [block]), moveV_append]
    by_cases h2 : q = c
    · subst h2
      rw [ite_eq_right (Ne.symm hac), ite_eq_left rfl]
      exact (hrow q true _).1 i
    · refine ((hrow c true _).2 _ fun i' he => h2 (Qb.data.inj he).1.symm).trans ?_
      by_cases h1 : q = a
      · rw [ite_eq_left h1, h1]
        exact (hrow a false v).1 i
      · rw [ite_eq_right h1, ite_eq_right h2]
        exact (hrow a false v).2 _ fun i' he => h1 (Qb.data.inj he).1.symm
  | _ a => exact hone a rfl rfl rfl

end Moves

/-! ### The run of the encoded circuit -/

variable {Out : Type} {D : SelectCircuit Out} {t u : ℕ}

/-- The run of a program without choices, in both pictures. -/
theorem foldl_stepWith_of_sel_nil {Out : Type} (C : SelectCircuit Out) (c : Choice C.Q C.L)
    (F : C.L → Fault) (ω : C.L → Bool) (P : List (C.L × Op C.Q)) (h : ∀ x ∈ P, C.sel x.1 = [])
    (st : PSt C.Q C.L × PSt C.Q C.L) :
    P.foldl (C.stepWith c F ω) st = (CSSTower.run C.basis P (fun l => (F l).1) ω st.1,
      CSSTower.run (fun l => !C.basis l) P (fun l => (F l).2) ω st.2) := by
  induction P generalizing st with
  | nil => rfl
  | cons x P ih =>
    have hx : C.stepWith c F ω st x = C.stepPair F ω st x := by
      rw [SelectCircuit.stepWith, h x List.mem_cons_self]
      rfl
    rw [List.foldl_cons, hx, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

/-- The moves after the gadget of a location at fixed choices. -/
noncomputable def movesAt (c : Choice (Qb D.Q t) (D.L × Lab t u)) (x : D.L × Op D.Q)
    (st : PSt (Qb D.Q t) (D.L × Lab t u) × PSt (Qb D.Q t) (D.L × Lab t u)) :
    PSt (Qb D.Q t) (D.L × Lab t u) × PSt (Qb D.Q t) (D.L × Lab t u) :=
  (relabel t (D.L × Lab t u) x.2 :: (D.sel x.1).map (encSel D t u x.1)).foldl
    (fun st g => (enc D t u).moveBoth g (c g) st) st

/-- **The run of the gadget of a location** is the run of the gadget in both pictures, followed by
the moves of the location. -/
theorem foldl_gad (c : Choice (Qb D.Q t) (D.L × Lab t u)) (F : D.L × Lab t u → Fault)
    (ω : D.L × Lab t u → Bool) {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    (st : PSt (Qb D.Q t) (D.L × Lab t u) × PSt (Qb D.Q t) (D.L × Lab t u)) :
    (gad D t u x).foldl ((enc D t u).stepWith c F ω) st =
      movesAt c x (gadRun st x.1 (D.basis x.1) x.2 F ω) := by
  obtain ⟨L', hL'⟩ : ∃ L', gadList t u = L' ++ [Lab.close] :=
    ⟨_, by rw [gadList, ← List.append_assoc, ← List.append_assoc]⟩
  have hclose : Lab.close ∉ L' := by
    have h := nodup_gadList (t := t) (u := u)
    rw [hL', List.nodup_append] at h
    exact fun hm => h.2.2 _ hm _ (List.mem_singleton_self _) rfl
  have h1 := foldl_stepWith_of_sel_nil (enc D t u) c F ω (gprog x.1 (D.basis x.1) x.2 L')
    (fun y hy => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
      cases g with
      | close => exact absurd hg hclose
      | _ => rfl) st
  have h2 : (gad D t u x).foldl ((enc D t u).stepWith c F ω) st =
      (enc D t u).stepWith c F ω ((gprog x.1 (D.basis x.1) x.2 L').foldl
        ((enc D t u).stepWith c F ω) st)
          ((x.1, (Lab.close : Lab t u)), gop (D.basis x.1) x.2 (.close : Lab t u)) := by
    rw [gad, hL', gprog_append]
    exact List.foldl_append
  rw [h2, h1]
  have h3 : (enc D t u).sel (x.1, Lab.close) =
      relabel t (D.L × Lab t u) x.2 :: (D.sel x.1).map (encSel D t u x.1) := by
    change relabel t (D.L × Lab t u) (D.opAt x.1) :: _ = _
    rw [D.opAt_eq hx]
  unfold SelectCircuit.stepWith movesAt
  rw [h3]
  refine congrArg (List.foldl _ · _) ?_
  unfold gadRun runX runZ
  rw [hL', gprog_append, CSSTower.run_append, CSSTower.run_append]
  rfl

/-- **The state of the encoded circuit** after the gadgets of the locations `pre`, at fixed
choices. -/
noncomputable def encRun (c : Choice (Qb D.Q t) (D.L × Lab t u)) (F : D.L × Lab t u → Fault)
    (ω : D.L × Lab t u → Bool) (pre : List (D.L × Op D.Q)) :
    PSt (Qb D.Q t) (D.L × Lab t u) × PSt (Qb D.Q t) (D.L × Lab t u) :=
  (pre.flatMap (gad D t u)).foldl ((enc D t u).stepWith c F ω) (0, 0)

theorem encRun_append (c : Choice (Qb D.Q t) (D.L × Lab t u)) (F : D.L × Lab t u → Fault)
    (ω : D.L × Lab t u → Bool) (pre pre' : List (D.L × Op D.Q)) :
    encRun c F ω (pre ++ pre') =
      (pre'.flatMap (gad D t u)).foldl ((enc D t u).stepWith c F ω) (encRun c F ω pre) := by
  unfold encRun
  rw [List.flatMap_append]
  exact List.foldl_append

/-- **The state after one more gadget.** -/
theorem encRun_snoc (c : Choice (Qb D.Q t) (D.L × Lab t u)) (F : D.L × Lab t u → Fault)
    (ω : D.L × Lab t u → Bool) (pre : List (D.L × Op D.Q)) {x : D.L × Op D.Q}
    (hx : x ∈ D.prog) : encRun c F ω (pre ++ [x]) =
      movesAt c x (gadRun (encRun c F ω pre) x.1 (D.basis x.1) x.2 F ω) := by
  rw [encRun_append, List.flatMap_singleton]
  exact foldl_gad c F ω hx _

end BiasedRep
