/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.SelectCircuit
import FTQCLean.FT.Threshold.CSSCircuit.LiftRun

/-!
# Runs of circuits with choices, piece by piece

Tools for comparing a circuit with selected attempts (`CSSTower.SelectCircuit`) with a copy of it
in a larger circuit, as in the simulation with several attempts per ancilla of Aliferis, Gottesman
and Preskill (arXiv:quant-ph/0504218, §8.3):

* a stretch of locations with no choice after them runs the two pictures separately
  (`CSSTower.SelectCircuit.foldl_stepBoth_of_sel_nil`), and keeps the records of the labels it
  does not carry (`CSSTower.SelectCircuit.foldl_stepBoth_fst_r`,
  `CSSTower.SelectCircuit.foldl_stepBoth_snd_r`);
* a move writes the source of a slot into it (`CSSTower.Select.moveV_of_mem`) and leaves the
  qubits outside its slots (`CSSTower.Select.moveV_of_notMem`); a move copied along an injective
  map of qubits copies the bits (`CSSTower.Select.moveV_map`);
* a location depends only on the map of qubits on its qubits (`CSSTower.Op.map_congr`).

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Section 10.1.
-/

namespace CSSTower

/-- A location moved along an injective map depends only on the map on its qubits. -/
theorem Op.map_congr {Q₁ Q₂ : Type} {ι ι' : Q₁ → Q₂} (hι : Function.Injective ι)
    (hι' : Function.Injective ι') (op : Op Q₁) (h : ∀ q ∈ op.supp, ι q = ι' q) :
    op.map ι hι = op.map ι' hι' := by
  cases op <;> simp_all [Op.map, Op.supp]

section Lift

variable {Q₁ Q₂ L₁ L₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq L₁]
  [DecidableEq L₂]

/-- **One location moved along injective maps keeps the relation**: from states related off the
dead qubits, when the location reads no dead qubit, the location and its moved copy give related
states, and the qubits of the location stop being dead. -/
theorem liftRel_step (ι : Q₁ → Q₂) (hι : Function.Injective ι) (lab : L₁ → L₂) (R : L₁ → Prop)
    (hlab : ∀ l l', R l → R l' → lab l = lab l' → l = l') {d : Q₁ → Bool} {l : L₁}
    {op : Op Q₁} (hrd : ∀ q ∈ op.reads, d q = false) (hR : R l) {b b' : Bool} (hb : b = b')
    (f : PF) (w : Bool) {s₁ : PSt Q₁ L₁} {s₂ : PSt Q₂ L₂} (h : LiftRel ι lab R d s₁ s₂) :
    LiftRel ι lab R (deadAfter [(l, op)] d) (step b l op f w s₁)
      (step b' (lab l) (op.map ι hι) f w s₂) := by
  subst hb
  have := liftRel_run ι hι lab R hlab [(l, op)] (fun _ => true)
    (fun _ => [(lab l, op.map ι hι)]) (fun y hy _ => ⟨[], [], by
      simp only [List.mem_singleton] at hy
      subst hy
      rfl, by simp, by simp⟩)
    (fun _ _ h => by simp at h) d ⟨hrd, trivial⟩ (fun y hy _ => by
      simp only [List.mem_singleton] at hy
      exact hy ▸ hR) (β₁ := fun _ => b) (β₂ := fun _ => b) (F₁ := fun _ => f)
    (F₂ := fun _ => f) (ω₁ := fun _ => w) (ω₂ := fun _ => w) (by simp) (by simp) (by simp) h
  exact this

omit [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq L₁] [DecidableEq L₂] in
/-- Fewer dead qubits make a weaker relation. -/
theorem LiftRel.mono {ι : Q₁ → Q₂} {lab : L₁ → L₂} {R : L₁ → Prop} {d d' : Q₁ → Bool}
    {s₁ : PSt Q₁ L₁} {s₂ : PSt Q₂ L₂} (h : LiftRel ι lab R d s₁ s₂)
    (hd : ∀ q, d q = true → d' q = true) : LiftRel ι lab R d' s₁ s₂ :=
  ⟨fun q hq => h.1 q (by cases hdq : d q <;> simp_all), h.2⟩

end Lift

namespace Select

variable {Q : Type} [DecidableEq Q] {α : Type}

/-- A move through a first slot. -/
theorem moveV_cons (x : Q × Q) (ps : List (Q × Q)) (src v : Q → α) :
    moveV (x :: ps) src v = moveV ps src (Function.update v x.1 (src x.2)) :=
  rfl

/-- A move keeps the qubits outside its slots. -/
theorem moveV_of_notMem (ps : List (Q × Q)) (src v : Q → α) {q : Q}
    (hq : q ∉ ps.map Prod.fst) : moveV ps src v q = v q := by
  induction ps generalizing v with
  | nil => rfl
  | cons x ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hq
    rw [moveV_cons, ih _ hq.2, Function.update_of_ne hq.1]

/-- A move writes the source of a slot into it, when the slots are distinct. -/
theorem moveV_of_mem (ps : List (Q × Q)) (src v : Q → α) (hnd : (ps.map Prod.fst).Nodup)
    {a b : Q} (hab : (a, b) ∈ ps) : moveV ps src v a = src b := by
  induction ps generalizing v with
  | nil => exact absurd hab List.not_mem_nil
  | cons x ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [moveV_cons]
    rcases List.mem_cons.mp hab with h | h
    · subst h
      rw [moveV_of_notMem ps src _ hnd.1, Function.update_self]
    · exact ih _ hnd.2 h

/-- **A move copied along an injective map of qubits** copies the bits, from sources and states
that agree through the map. -/
theorem moveV_map {Q' : Type} [DecidableEq Q'] (ι : Q → Q') (hι : Function.Injective ι)
    (src : Q → α) (src' : Q' → α) (ps : List (Q × Q)) :
    ∀ (A : Q → Prop) (v : Q → α) (v' : Q' → α), (∀ p ∈ ps, src p.2 = src' (ι p.2)) →
      (∀ q, A q → v q = v' (ι q)) → ∀ q, A q ∨ q ∈ ps.map Prod.fst →
        moveV ps src v q = moveV (ps.map fun p => (ι p.1, ι p.2)) src' v' (ι q) := by
  induction ps with
  | nil =>
    intro A v v' _ hv q hq
    simp only [List.map_nil, List.not_mem_nil, or_false] at hq
    exact hv q hq
  | cons x ps ih =>
    intro A v v' hsrc hv q hq
    rw [List.map_cons, moveV_cons, moveV_cons]
    refine ih (fun q => A q ∨ q = x.1) _ _ (fun p hp => hsrc p (List.mem_cons_of_mem _ hp))
      (fun q' hq' => ?_) q ?_
    · by_cases h : q' = x.1
      · subst h
        rw [Function.update_self, Function.update_self]
        exact hsrc x List.mem_cons_self
      · rw [Function.update_of_ne h, Function.update_of_ne (fun e => h (hι e))]
        exact hv q' (hq'.resolve_right h)
    · simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with hq | hq | hq
      · exact Or.inl (Or.inl hq)
      · exact Or.inl (Or.inr hq)
      · exact Or.inr hq

end Select

namespace SelectCircuit

variable {Out : Type} (C : SelectCircuit Out)

/-- **Locations with no choice after them run the two pictures separately.** -/
theorem foldl_stepBoth_of_sel_nil (F : C.L → Fault) (ω : C.L → Bool)
    (xs : List (C.L × Op C.Q)) (h : ∀ x ∈ xs, C.sel x.1 = [])
    (st : PSt C.Q C.L × PSt C.Q C.L) :
    xs.foldl (C.stepBoth F ω) st = (CSSTower.run C.basis xs (fun l => (F l).1) ω st.1,
      CSSTower.run (fun l => !C.basis l) xs (fun l => (F l).2) ω st.2) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), CSSTower.run_cons,
      CSSTower.run_cons]
    simp only [stepBoth, h x List.mem_cons_self, List.foldl_nil, stepPair]

/-- The moves of a list of choices keep the records of both pictures. -/
theorem foldl_moveBoth_fst_r (c : (g : Select C.Q C.L) → PSt C.Q C.L × PSt C.Q C.L →
    Fin (g.N + 1)) (gs : List (Select C.Q C.L)) (st : PSt C.Q C.L × PSt C.Q C.L) :
    (gs.foldl (fun st g => C.moveBoth g (c g st) st) st).1.r = st.1.r ∧
      (gs.foldl (fun st g => C.moveBoth g (c g st) st) st).2.r = st.2.r := by
  induction gs generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact ⟨(ih _).1, (ih _).2⟩

/-- **Locations keep the records of the labels they do not carry**, in both pictures. -/
theorem foldl_stepBoth_fst_r (F : C.L → Fault) (ω : C.L → Bool) (xs : List (C.L × Op C.Q))
    (st : PSt C.Q C.L × PSt C.Q C.L) {l : C.L} (hl : l ∉ xs.map Prod.fst) :
    (xs.foldl (C.stepBoth F ω) st).1.r l = st.1.r l ∧
      (xs.foldl (C.stepBoth F ω) st).2.r l = st.2.r l := by
  induction xs generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (C.stepBoth F ω st x) hl.2
    rw [h1, h2]
    have hm := C.foldl_moveBoth_fst_r (fun g st => g.choice (C.recOf st)) (C.sel x.1)
      (C.stepPair F ω st x)
    simp only [stepBoth]
    exact ⟨(congrFun hm.1 l).trans (step_r_of_ne hl.1),
      (congrFun hm.2 l).trans (step_r_of_ne hl.1)⟩


/-- **Locations with no choice after them but the last** run the two pictures separately, and the
choices after the last location follow. -/
theorem foldl_stepBoth_append_single (F : C.L → Fault) (ω : C.L → Bool)
    (xs : List (C.L × Op C.Q)) (z : C.L × Op C.Q) (h : ∀ x ∈ xs, C.sel x.1 = [])
    (st : PSt C.Q C.L × PSt C.Q C.L) :
    (xs ++ [z]).foldl (C.stepBoth F ω) st = (C.sel z.1).foldl C.choose
      (CSSTower.run C.basis (xs ++ [z]) (fun l => (F l).1) ω st.1,
        CSSTower.run (fun l => !C.basis l) (xs ++ [z]) (fun l => (F l).2) ω st.2) := by
  rw [List.foldl_append, C.foldl_stepBoth_of_sel_nil F ω xs h, List.foldl_cons, List.foldl_nil,
    CSSTower.run_append, CSSTower.run_append, CSSTower.run_cons, CSSTower.run_cons,
    CSSTower.run_nil, CSSTower.run_nil]
  rfl

/-- The moves of a list of fixed choices, read in the first picture. -/
theorem foldl_moveBoth_fst (c : Choice C.Q C.L) (gs : List (Select C.Q C.L))
    (st : PSt C.Q C.L × PSt C.Q C.L) :
    (gs.foldl (fun st g => C.moveBoth g (c g) st) st).1 =
      gs.foldl (fun s g => g.move (c g) s) st.1 := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih => exact ih _

/-- The moves of a list of fixed choices, read in the second picture. -/
theorem foldl_moveBoth_snd (c : Choice C.Q C.L) (gs : List (Select C.Q C.L))
    (st : PSt C.Q C.L × PSt C.Q C.L) :
    (gs.foldl (fun st g => C.moveBoth g (c g) st) st).2 =
      gs.foldl (fun s g => g.move (c g) s) st.2 := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih => exact ih _

end SelectCircuit

end CSSTower
