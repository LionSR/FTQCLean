/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Sigma

/-!
# A normal form for finite stack machines

One step of a machine of Mathlib's model `Turing.TM2` runs a whole statement, which can push, peek
and pop several times. A machine in normal form has finitely many states, and in one step it reads
the top symbol of one stack, does one operation on that stack, and changes its state. Every finite
machine `Turing.FinTM2` is simulated by a machine in normal form whose states are the pairs of a
substatement of its program and a value of its internal state, with a constant factor in the number
of steps. The machine in normal form does not stop: the halting state is a fixed state that changes
nothing.

## Main definitions

* `NormalMachine.Machine`, `NormalMachine.Machine.step`: machines in normal form.
* `NormalMachine.ofTM2`: the machine in normal form of a finite stack machine.

## Main statements

* `NormalMachine.exists_machine`: a function computable in polynomial time is computed by a machine
  in normal form, with the output on a stack from a polynomial number of steps on.
-/

open Function Turing StateTransition

namespace FTQCLean.NormalMachine

/-- What a state of a machine in normal form does to the stack it works on. -/
inductive Action (G : Type) : Type
  | push (g : G)
  | pop
  | keep

/-- The stack after an action. -/
def Action.apply {G : Type} : Action G → List G → List G
  | .push g, l => g :: l
  | .pop, l => l.tail
  | .keep, l => l

/-- **A stack machine in normal form** with states `Q`, stacks `K` and symbols `G`: a state works on
one stack `lane q`, does one action on it, and the next state depends on the symbol that was on the
top of this stack. -/
structure Machine (Q K G : Type) where
  /-- The stack a state works on. -/
  lane : Q → K
  /-- The action of a state on its stack. -/
  act : Q → Action G
  /-- The next state, given the top symbol of the stack before the action. -/
  next : Q → Option G → Q

/-- One step of a machine in normal form. -/
def Machine.step {Q K G : Type} [DecidableEq K] (M : Machine Q K G) (c : Q × (K → List G)) :
    Q × (K → List G) :=
  (M.next c.1 (c.2 (M.lane c.1)).head?,
    update c.2 (M.lane c.1) ((M.act c.1).apply (c.2 (M.lane c.1))))

/-! ### The normal form of a finite stack machine -/

section

variable (tm : FinTM2)

open Turing.TM2 (Stmt stmts₁ stepAux)

open scoped Classical in
/-- The substatements of the program, and the halting statement. -/
noncomputable def statements : Finset (Stmt tm.Γ tm.Λ tm.σ) :=
  letI := tm.ΛFin
  insert .halt (Finset.univ.biUnion fun l => stmts₁ (tm.m l))

/-- The symbol that a statement pushes first. -/
def pushed : Stmt tm.Γ tm.Λ tm.σ → tm.σ → Option (Σ k, tm.Γ k)
  | .push k f _, v => some ⟨k, f v⟩
  | _, _ => none

open scoped Classical in
/-- The symbols that can occur on the stacks: the symbols of the input stack and those that the
program pushes. -/
noncomputable def symbols : Finset (Σ k, tm.Γ k) :=
  letI := tm.Γk₀Fin
  letI := tm.σFin
  Finset.univ.image (Sigma.mk tm.k₀) ∪
    (statements tm ×ˢ Finset.univ).biUnion fun p => (pushed tm p.1 p.2).toFinset

variable {tm}

theorem halt_mem : (.halt : Stmt tm.Γ tm.Λ tm.σ) ∈ statements tm := by
  classical exact Finset.mem_insert_self _ _

theorem program_mem (l : tm.Λ) : tm.m l ∈ statements tm := by
  classical
  let := tm.ΛFin
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, TM2.stmts₁_self⟩)

theorem mem_of_mem_stmts₁ {q q' : Stmt tm.Γ tm.Λ tm.σ} (h : q ∈ statements tm)
    (h' : q' ∈ stmts₁ q) : q' ∈ statements tm := by
  classical
  let := tm.ΛFin
  rcases Finset.mem_insert.1 h with rfl | h
  · rw [stmts₁, Finset.mem_singleton] at h'
    exact h' ▸ halt_mem
  · obtain ⟨l, hl, hq⟩ := Finset.mem_biUnion.1 h
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨l, hl, TM2.stmts₁_trans hq h'⟩)

theorem input_mem (g : tm.Γ tm.k₀) : (⟨tm.k₀, g⟩ : Σ k, tm.Γ k) ∈ symbols tm := by
  classical
  let := tm.Γk₀Fin
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ g))

theorem pushed_mem {k : tm.K} {f : tm.σ → tm.Γ k} {q : Stmt tm.Γ tm.Λ tm.σ}
    (h : Stmt.push k f q ∈ statements tm) (v : tm.σ) :
    (⟨k, f v⟩ : Σ k, tm.Γ k) ∈ symbols tm := by
  classical
  let := tm.σFin
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(Stmt.push k f q, v),
    Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩, ?_⟩)
  simp [pushed]

open scoped Classical in
/-- A statement as a state; the statements that do not occur are never used. -/
noncomputable def state (q : Stmt tm.Γ tm.Λ tm.σ) : {q // q ∈ statements tm} :=
  if h : q ∈ statements tm then ⟨q, h⟩ else ⟨.halt, halt_mem⟩

theorem state_of_mem {q : Stmt tm.Γ tm.Λ tm.σ} (h : q ∈ statements tm) : state q = ⟨q, h⟩ :=
  dite_eq_left h

/-- A symbol as a symbol of the stack `k`. -/
def onLane (k : tm.K) (g : {g // g ∈ symbols tm}) : Option (tm.Γ k) :=
  if h : g.val.1 = k then some (h ▸ g.val.2) else none

variable (tm) in
open scoped Classical in
/-- **The normal form of a finite stack machine**: a state is a substatement of the program with a
value of the internal state. -/
noncomputable def ofTM2 :
    Machine ({q // q ∈ statements tm} × tm.σ) tm.K {g // g ∈ symbols tm} where
  lane
    | (⟨.push k _ _, _⟩, _) => k
    | (⟨.peek k _ _, _⟩, _) => k
    | (⟨.pop k _ _, _⟩, _) => k
    | _ => tm.k₀
  act
    | (⟨.push k f _, h⟩, v) => .push ⟨⟨k, f v⟩, pushed_mem h v⟩
    | (⟨.pop _ _ _, _⟩, _) => .pop
    | _ => .keep
  next
    | (⟨.push _ _ q, _⟩, v), _ => (state q, v)
    | (⟨.peek k f q, _⟩, v), o => (state q, f v (o.bind (onLane k)))
    | (⟨.pop k f q, _⟩, v), o => (state q, f v (o.bind (onLane k)))
    | (⟨.load a q, _⟩, v), _ => (state q, a v)
    | (⟨.branch p q₁ q₂, _⟩, v), _ => (state (cond (p v) q₁ q₂), v)
    | (⟨.goto l, _⟩, v), _ => (state (tm.m (l v)), v)
    | (⟨.halt, h⟩, v), _ => (⟨.halt, h⟩, v)

/-- The stacks of the machine in normal form hold the symbols of the stacks of the machine. -/
def Rel (S : ∀ k, List (tm.Γ k)) (S' : tm.K → List {g // g ∈ symbols tm}) : Prop :=
  ∀ k, (S' k).map Subtype.val = (S k).map (Sigma.mk k)

theorem Rel.head {S : ∀ k, List (tm.Γ k)} {S' : tm.K → List {g // g ∈ symbols tm}} (h : Rel S S')
    (k : tm.K) : (S' k).head?.bind (onLane k) = (S k).head? := by
  have hk := h k
  cases hS : S k with
  | nil =>
    rw [hS, List.map_nil, List.map_eq_nil_iff] at hk
    rw [hk]
    rfl
  | cons g l =>
    rw [hS, List.map_cons, List.map_eq_cons_iff] at hk
    obtain ⟨g', l', h1, h2, -⟩ := hk
    rw [h1, List.head?_cons, List.head?_cons, Option.bind_some, onLane]
    obtain ⟨g', hg⟩ := g'
    subst h2
    exact dite_eq_left rfl

theorem Rel.update {S : ∀ k, List (tm.Γ k)} {S' : tm.K → List {g // g ∈ symbols tm}} (h : Rel S S')
    {k : tm.K} {l : List (tm.Γ k)} {l' : List {g // g ∈ symbols tm}}
    (hl : l'.map Subtype.val = l.map (Sigma.mk k)) :
    Rel (update S k l) (update S' k l') := by
  intro j
  by_cases hj : j = k
  · subst hj
    rw [update_self, update_self, hl]
  · rw [update_of_ne hj, update_of_ne hj, h j]

/-- The number of steps of the normal form for a statement. -/
def cost : Stmt tm.Γ tm.Λ tm.σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => cost q + 1
  | .branch _ q₁ q₂ => cost q₁ + cost q₂ + 1
  | .goto _ => 1
  | .halt => 0

/-- The state in which the normal form starts the statement with a given label, or halts. -/
noncomputable def start : Option tm.Λ → {q // q ∈ statements tm}
  | some l => state (tm.m l)
  | none => ⟨.halt, halt_mem⟩

/-- The normal form simulates the statement `q` in the internal state `v` with the stacks `S'`. -/
def Simulates (q : Stmt tm.Γ tm.Λ tm.σ) (hq : q ∈ statements tm) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) (S' : tm.K → List {g // g ∈ symbols tm}) : Prop :=
  ∃ n ≤ cost q, ∃ S'', Rel (stepAux q v S).stk S'' ∧
    (ofTM2 tm).step^[n] ((⟨q, hq⟩, v), S') =
      ((start (stepAux q v S).l, (stepAux q v S).var), S'')

theorem Simulates.cons {q q' : Stmt tm.Γ tm.Λ tm.σ} {hq : q ∈ statements tm}
    {hq' : q' ∈ statements tm} {v v' : tm.σ} {S T : ∀ k, List (tm.Γ k)}
    {S' T' : tm.K → List {g // g ∈ symbols tm}} (h : Simulates q' hq' v' T T')
    (h1 : (ofTM2 tm).step ((⟨q, hq⟩, v), S') = ((⟨q', hq'⟩, v'), T'))
    (h2 : stepAux q v S = stepAux q' v' T) (hc : cost q' + 1 ≤ cost q) :
    Simulates q hq v S S' := by
  obtain ⟨n, hn, S'', h3, h4⟩ := h
  rw [Simulates, h2]
  exact ⟨n + 1, (Nat.succ_le_succ hn).trans hc, S'', h3, by rw [iterate_succ_apply, h1, h4]⟩

/-- **The normal form runs a statement** in at most `cost q` steps. -/
theorem simulates (q : Stmt tm.Γ tm.Λ tm.σ) (hq : q ∈ statements tm) (v : tm.σ)
    (S : ∀ k, List (tm.Γ k)) (S' : tm.K → List {g // g ∈ symbols tm}) (h : Rel S S') :
    Simulates q hq v S S' := by
  classical
  -- an action that leaves the stack as it is
  have hupd : ∀ k, update S' k (S' k) = S' := fun k => update_eq_self k S'
  induction q generalizing v S S' with
  | push k f q ih =>
    have hq' := mem_of_mem_stmts₁ hq (Finset.mem_insert_of_mem TM2.stmts₁_self)
    refine (ih hq' v _ _ (h.update (l' := ⟨⟨k, f v⟩, pushed_mem hq v⟩ :: S' k) ?_)
      fun k => update_eq_self k _).cons ?_ rfl le_rfl
    · rw [List.map_cons, List.map_cons, h k]
    · rw [← state_of_mem hq']
      rfl
  | peek k f q ih =>
    have hq' := mem_of_mem_stmts₁ hq (Finset.mem_insert_of_mem TM2.stmts₁_self)
    refine (ih hq' (f v (S k).head?) S S' h hupd).cons ?_ rfl le_rfl
    rw [← state_of_mem hq', ← h.head k]
    exact Prod.ext rfl (hupd k)
  | pop k f q ih =>
    have hq' := mem_of_mem_stmts₁ hq (Finset.mem_insert_of_mem TM2.stmts₁_self)
    refine (ih hq' (f v (S k).head?) _ _ (h.update (l' := (S' k).tail) ?_)
      fun k => update_eq_self k _).cons ?_ rfl le_rfl
    · rw [List.map_tail, List.map_tail, h k]
    · rw [← state_of_mem hq', ← h.head k]
      rfl
  | load a q ih =>
    have hq' := mem_of_mem_stmts₁ hq (Finset.mem_insert_of_mem TM2.stmts₁_self)
    refine (ih hq' (a v) S S' h hupd).cons ?_ rfl le_rfl
    rw [← state_of_mem hq']
    exact Prod.ext rfl (hupd _)
  | branch p q₁ q₂ ih₁ ih₂ =>
    cases hp : p v with
    | true =>
      have hq' := mem_of_mem_stmts₁ hq
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self))
      refine (ih₁ hq' v S S' h hupd).cons ?_ ?_ (Nat.succ_le_succ (Nat.le_add_right _ _))
      · rw [← state_of_mem hq']
        refine Prod.ext ?_ (hupd _)
        change (state (cond (p v) q₁ q₂), v) = _
        rw [hp]
        rfl
      · rw [stepAux, hp]
        rfl
    | false =>
      have hq' := mem_of_mem_stmts₁ hq
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self))
      refine (ih₂ hq' v S S' h hupd).cons ?_ ?_ (Nat.succ_le_succ (Nat.le_add_left _ _))
      · rw [← state_of_mem hq']
        refine Prod.ext ?_ (hupd _)
        change (state (cond (p v) q₁ q₂), v) = _
        rw [hp]
        rfl
      · rw [stepAux, hp]
        rfl
  | goto l => exact ⟨1, le_rfl, S', h, Prod.ext rfl (hupd _)⟩
  | halt => exact ⟨0, le_rfl, S', h, rfl⟩

/-- The halting state changes nothing. -/
theorem step_halt (v : tm.σ) (S' : tm.K → List {g // g ∈ symbols tm}) :
    (ofTM2 tm).step ((start none, v), S') = ((start none, v), S') :=
  Prod.ext rfl (update_eq_self _ _)

variable (tm) in
/-- A bound on the number of steps of the normal form for one step of the machine. -/
noncomputable def maxCost : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun l => cost (tm.m l)

/-- **The normal form simulates the machine** with a constant factor in the number of steps. -/
theorem exists_iterate_of_run (n : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[n] (some c) = some c')
    (S' : tm.K → List {g // g ∈ symbols tm}) (hS : Rel c.stk S') :
    ∃ N ≤ maxCost tm * n, ∃ S'', Rel c'.stk S'' ∧
      (ofTM2 tm).step^[N] ((start c.l, c.var), S') = ((start c'.l, c'.var), S'') := by
  induction n generalizing c S' with
  | zero =>
    obtain rfl : c = c' := Option.some.inj h
    exact ⟨0, Nat.zero_le _, S', hS, rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some c' at h
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      have hn : ∀ n, (flip bind tm.step)^[n] none = none := fun n => by
        induction n with
        | zero => rfl
        | succ n ih => rw [iterate_succ_apply]; exact ih
      rw [show tm.step ⟨none, v, S⟩ = none from rfl, hn] at h
      exact absurd h (by simp)
    | some l =>
      obtain ⟨N₁, h1, T, h2, h3⟩ := simulates (tm.m l) (program_mem l) v S S' hS
      obtain ⟨N₂, h4, S'', h5, h6⟩ := ih (stepAux (tm.m l) v S) h T h2
      refine ⟨N₂ + N₁, ?_, S'', h5, ?_⟩
      · rw [Nat.mul_succ]
        let := tm.ΛFin
        exact Nat.add_le_add h4 (h1.trans (Finset.le_sup (f := fun l => cost (tm.m l))
          (Finset.mem_univ l)))
      · rw [iterate_add_apply, show start (some l) = ⟨tm.m l, program_mem l⟩ from
          state_of_mem _, h3, h6]

end

/-- **A function computable in polynomial time is computed by a machine in normal form**: the output
is on the stack `o` after any number of steps that is at least a constant times the time bound. -/
theorem exists_machine {α β : Type} {a : α → List Bool} {b : β → List Bool} {f : α → β}
    (h : TM2ComputableInPolyTime a b f) :
    ∃ (Q K G : Type) (_ : Fintype Q) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype G)
      (M : Machine Q K G) (q : Q) (i o : K) (s : Bool → G) (r : G → Bool) (C : ℕ), ∀ x n,
        C * h.time.eval (a x).length ≤ n →
          ((M.step^[n] (q, update (fun _ => []) i ((a x).map s))).2 o).map r = b (f x) := by
  classical
  obtain ⟨⟨tm, eI, eO⟩, p, hout⟩ := h
  let := tm.kFin
  let := tm.σFin
  let r (g : {g // g ∈ symbols tm}) : Bool :=
    if hg : g.val.1 = tm.k₁ then eO (hg ▸ g.val.2) else false
  let s (v : Bool) : {g // g ∈ symbols tm} := ⟨⟨tm.k₀, eI.symm v⟩, input_mem _⟩
  refine ⟨_, tm.K, _, inferInstance, inferInstance, inferInstance, inferInstance, ofTM2 tm,
    (start (some tm.main), tm.initialState), tm.k₀, tm.k₁, s, r, maxCost tm, fun x n hn => ?_⟩
  obtain ⟨⟨m, hm⟩, hle⟩ := hout x
  obtain ⟨N, hN, S'', h1, h2⟩ := exists_iterate_of_run m _ _ hm
    (update (fun _ => []) tm.k₀ ((a x).map s)) (by
      intro k
      by_cases hk : k = tm.k₀
      · subst hk
        simp [initList, Function.comp_def, s]
      · rw [update_of_ne hk]
        simp [initList, hk])
  have h3 : N ≤ n := (hN.trans (Nat.mul_le_mul_left _ hle)).trans hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h3
  rw [iterate_add_apply]
  refine (congrArg (fun c => (((ofTM2 tm).step^[d] c).2 tm.k₁).map r) h2).trans ?_
  dsimp only
  rw [show (haltList tm _).l = none from rfl, iterate_fixed (step_halt _ _)]
  have h4 : r = (fun g : Σ k, tm.Γ k => if hg : g.1 = tm.k₁ then eO (hg ▸ g.2) else false) ∘
      Subtype.val := rfl
  rw [h4, ← List.map_map, h1 tm.k₁]
  simp [haltList, Function.comp_def]

end FTQCLean.NormalMachine
