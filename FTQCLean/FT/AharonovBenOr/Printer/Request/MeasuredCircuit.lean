/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Terminals.Programs

/-!
# Printing a measured circuit in polynomial time

The routing tokens, the size of the file, and one polynomial for the printer and for the input and
readout programs.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

namespace Concise

/-!
## Growth of the main stack during a finite instruction
-/

/-- A TM2 step may perform more than one push. This constant
accounts for the entire straight-line statement and both branches. -/
def pushes : Statement L → ℕ
  | .push _ _ q => pushes q + 1
  | .pop _ _ q | .peek _ _ q | .load _ q => pushes q
  | .branch _ p q => max (pushes p) (pushes q)
  | .goto _ | .halt => 0

theorem single_growth (p : Statement L) (x : Bool) (s : Store) (i : Lane) :
    ((TM2.stepAux p x s).stk i).length ≤ (s i).length + pushes p := by
  induction p generalizing x s with
  | push j a p hp =>
    rw [TM2.stepAux, pushes]
    apply (hp _ _).trans
    by_cases h : i = j
    · subst j
      rw [Function.update_self, List.length_cons]
      omega
    rw [Function.update_of_ne h]
    omega
  | pop j a p hp =>
    rw [TM2.stepAux, pushes]
    apply (hp _ _).trans
    by_cases h : i = j
    · subst j
      rw [Function.update_self, List.length_tail]
      omega
    rw [Function.update_of_ne h]
  | peek j a p hp | load a p hp => exact hp _ _
  | branch a p q hp hq =>
    cases hx : a x <;> simp only [TM2.stepAux, hx, Bool.cond_true, Bool.cond_false, pushes]
    · exact (hq _ _).trans (Nat.add_le_add_left (le_max_right _ _) _)
    exact (hp _ _).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto | halt => exact Nat.le_refl _

def pace [Fintype L] (P : L → Statement L) := ∑ x, pushes (P x)

def height (i : Lane) (c : Option (State L)) := c.elim 0 fun s => (s.stk i).length

theorem growth [Fintype L] (P : L → Statement L) (i : Lane) (c : Option (State L)) :
    height i (c.bind (TM2.step P)) ≤ height i c + pace P := by
  rcases c with _ | ⟨_ | l, x, s⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  exact (single_growth (P l) x s i).trans (Nat.add_le_add_left
    (Finset.single_le_sum (f := fun y => pushes (P y)) (fun _ _ => Nat.zero_le _)
      (mem_univ l)) _)

/-!
## Output bit count for a complete finished computation
-/

theorem trajectory [Fintype L] (P : L → Statement L) (i : Lane)
    (c : Option (State L)) (n : ℕ) :
    height i ((fun z : Option (State L) => z.bind (TM2.step P))^[n] c) ≤
      height i c + n * pace P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc]
    exact (growth P i _).trans (Nat.add_le_add_right ih _)

def speed (M : FinitePrecision.BitTime.Block) := pace (L := Option M.Lab) M.bundle.m

theorem emits (M : FinitePrecision.BitTime.Block) {x y : Bits}
    (h : Nonempty (TM2OutputsInTime M.bundle x (some y) n)) :
    y.length ≤ x.length + n * speed M := by
  obtain ⟨c⟩ := h
  let P : Option M.Lab → Statement (Option M.Lab) := M.bundle.m
  have he := c.evals_in_steps
  change (fun z : Option (State (Option M.Lab)) => z.bind (TM2.step P))^[c.steps]
    (some (initList M.bundle x)) = some (haltList M.bundle y) at he
  have hz := trajectory P Lane.main (some (initList M.bundle x)) c.steps
  rw [he] at hz
  exact hz.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ c.steps_le_m) _)

/-!
## Exact bit budgets for the two ordered ports of a routing token
-/

def listCost (n : ℕ) := n * (2 * n + 2) + 1

def tokenCost (n b : ℕ) := 10 + b + 3 * listCost n

theorem order_limit (f : A → ℕ) (h : Fintype.card A ≤ n) (hf : ∀ i, f i ≤ n) :
    (lists unary (order A f)).length ≤ listCost n := by
  refine (lists_bound (n := n) ?_).trans ?_
  · intro j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    rw [unary_length]
    exact hf _
  rw [order, List.length_ofFn]
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ h)

theorem map_limit (i : C ≃ A) (h : Fintype.card A ≤ n) :
    (lists unary (portMap i)).length ≤ listCost n :=
  order_limit _ ((Fintype.card_congr i).trans_le h)
    fun _ => (Fintype.equivFin A _).isLt.le.trans h

theorem sum_limit (A C : Ports) (h : Fintype.card A + Fintype.card C ≤ n) :
    (lists unary (portSum A C)).length ≤ listCost n := by
  refine order_limit _ (Fintype.card_sum.trans_le h) ?_
  rintro (a | c)
  · exact (Fintype.equivFin A a).isLt.le.trans ((Nat.le_add_right _ _).trans h)
  exact (Nat.add_le_add_left (Fintype.equivFin C c).isLt.le _).trans h

theorem route_limit (a : E → Bits) (b : ℕ) {p q : List ℕ}
    (ht : t ≤ 2) (hp : (lists unary p).length ≤ listCost n)
    (hq : (lists unary q).length ≤ listCost n) :
    (tokenCode a (.inr (t, p, q))).length ≤ tokenCost n b := by
  simp only [tokenCode, FinitePrecision.BitTime.union, routeCode, both,
    List.length_cons, unary_length, pair_length, tokenCost]
  omega

/-!
## Uniform token length and occupied width
-/

theorem token_limit (u : Net G J A B) (a : G.Symbol → Bits)
    (ha : ∀ g, (a g).length ≤ m) (h : u.space ≤ n) :
    ∀ z ∈ encode u, (tokenCode a z).length ≤ tokenCost n m := by
  induction u with
  | gate _ g =>
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    change (a g).length + 1 ≤ _
    unfold tokenCost
    have := ha g
    omega
  | thenDo u v hu hv =>
    intro z hz
    rw [encode, List.mem_append, List.mem_append, List.mem_singleton] at hz
    rcases hz with (h' | h') | rfl
    · exact hu ((le_max_left _ _).trans h) _ h'
    · exact hv ((le_max_right _ _).trans h) _ h'
    exact route_limit _ _ (by decide)
      (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  | both u v hu hv =>
    intro z hz
    rw [encode, List.mem_append, List.mem_append, List.mem_singleton] at hz
    rcases hz with (h' | h') | rfl
    · exact hu ((Nat.le_add_right _ _).trans h) _ h'
    · exact hv ((Nat.le_add_left _ _).trans h) _ h'
    exact route_limit _ _ (by decide)
      (sum_limit _ _ ((Nat.add_le_add (Entrance.input_space u) (Entrance.input_space v)).trans h))
      (sum_limit _ _ ((Nat.add_le_add u.output_space v.output_space).trans h))
  | wires u i o hu =>
    intro z hz
    rw [encode, List.mem_append, List.mem_singleton] at hz
    rcases hz with h' | rfl
    · exact hu h _ h'
    exact route_limit _ _ (by decide) (map_limit _ ((Entrance.input_space u).trans h))
      (map_limit _ (u.output_space.trans h))

theorem occupied_width (h : G.Bounded m) (u : Net G J A B) :
    u.space ≤ m * u.events.length := by
  induction u with
  | gate _ g =>
    rw [Net.events, List.length_singleton, mul_one]
    exact (h g).2
  | thenDo u v hu hv =>
    rw [Net.events, Net.space, List.length_append, mul_add]
    exact max_le (hu.trans (Nat.le_add_right _ _)) (hv.trans (Nat.le_add_left _ _))
  | both u v hu hv =>
    rw [Net.events, List.length_append, mul_add]
    exact Nat.add_le_add hu hv
  | wires _ _ _ hu => exact hu

/-!
## Eliminating redundant permutations without moving a single gate
-/

/-- The order on either end of a subtree is accumulated through
wire-only nodes. A binary node and a leaf each consume one pair of
orders, even when either order is empty. -/
def pack : {A B C D : Ports} → Net G J A B → (C ≃ A) → (D ≃ B) → Net G J C D
  | _, _, _, _, .gate j g, i, o => (Net.gate j g).wires i o
  | _, _, _, _, .thenDo u v, i, o =>
    ((pack u (.refl _) (.refl _)).thenDo (pack v (.refl _) (.refl _))).wires i o
  | _, _, _, _, .both u v, i, o =>
    ((pack u (.refl _) (.refl _)).both (pack v (.refl _) (.refl _))).wires i o
  | _, _, _, _, .wires u a b, i, o => pack u (i.trans a) (o.trans b)

def compact (u : Net G J A B) := pack u (Equiv.refl A) (Equiv.refl B)

theorem packed_cost (u : Net G J A B) (i : C ≃ A) (o : D ≃ B) :
    (pack u i o).events = u.events ∧ (pack u i o).ticks = u.ticks ∧
    (pack u i o).space = u.space ∧ ((pack u i o).Timed ↔ u.Timed) := by
  induction u generalizing C D with
  | gate => exact ⟨rfl, rfl, rfl, Iff.rfl⟩
  | thenDo u v hu hv | both u v hu hv =>
    have p := hu (.refl _) (.refl _)
    have q := hv (.refl _) (.refl _)
    simp only [pack, Net.events, Net.ticks, Net.space, Net.Timed, p.1, q.1,
      p.2.1, q.2.1, p.2.2.1, q.2.2.1, p.2.2.2, q.2.2.2, iff_self, and_self]
  | wires u a b hu => exact hu (i.trans a) (o.trans b)

theorem compact_cost (u : Net G J A B) :
    (compact u).events = u.events ∧ (compact u).ticks = u.ticks ∧
    (compact u).space = u.space ∧ ((compact u).Timed ↔ u.Timed) :=
  packed_cost u (.refl _) (.refl _)

theorem packed_length (u : Net G J A B) (i : C ≃ A) (o : D ≃ B) :
    (encode (pack u i o)).length + 2 = 4 * u.events.length := by
  induction u generalizing C D with
  | gate => rfl
  | thenDo u v hu hv | both u v hu hv =>
    have p := hu (.refl _) (.refl _)
    have q := hv (.refl _) (.refl _)
    simp only [pack, Net.events, encode, List.length_append, List.length_cons, List.length_nil]
    omega
  | wires u a b hu => exact hu (i.trans a) (o.trans b)

/-!
## Exact preservation of the graph and all gate replacements
-/

theorem packed_diagram (u : Net G J A B) (i : C ≃ A) (o : D ≃ B)
    (t : ℕ) (x : C → Tip G J E) :
    diagram (pack u i o) t x = diagram (u.wires i o) t x := by
  induction u generalizing C D t with
  | gate => rfl
  | thenDo u v hu hv =>
    simp only [pack, diagram, hu, hv, (packed_cost u (.refl _) (.refl _)).2.1,
      Equiv.refl_apply, Equiv.refl_symm]
  | both u v hu hv =>
    rw [pack, diagram, diagram, diagram, diagram, hu, hv]
    rfl
  | wires u a b hu => exact hu _ _ _ _

theorem compact_graph (u : Net G J A B) : graph (compact u) = graph u := by
  rw [graph, compact, packed_diagram]
  rfl

theorem packed_run (u : Net G J A B) (i : C ≃ A) (o : D ≃ B)
    (f : J → Bool) (z : Hardware G J) :
    (pack u i o).run f z = (u.wires i o).run f z := by
  induction u generalizing C D with
  | gate => rfl
  | thenDo u v hu hv | both u v hu hv =>
    rw [pack, Net.run, Net.run, hu, hv]
    rfl
  | wires u a b hu => exact hu _ _

theorem compact_run (u : Net G J A B) (f : J → Bool) (z : Hardware G J) :
    (compact u).run f z = u.run f z := by
  rw [compact, packed_run]
  rfl

theorem compact_ideal (u : Net G J A B) : (compact u).ideal = u.ideal :=
  compact_run _ _ _

/-!
## A cubic request bound in locations and unary precision
-/

def totalCost (w b n : ℕ) :=
  4 * n + 6 * (w * n) + (4 * n) * (2 * tokenCost (w * n) b + 2) + 6

theorem cubic (w b : ℕ) : Bound id (totalCost w b) := by
  let e := Bound.same (id : ℕ → ℕ)
  let c := Bound.const (id : ℕ → ℕ)
  have f := (c w).mul e
  have g := (f.mul (((c 2).mul f).add (c 2))).succ
  have h := (c (10 + b)).add ((c 3).mul g)
  have j := (c 4).mul e
  exact ((j.add ((c 6).mul f)).add (j.mul (((c 2).mul h).add (c 2)))).add (c 6)

theorem request_bits (u : Net G J A B) (k : ℕ) (a : G.Symbol → Bits)
    (ha : ∀ g, (a g).length ≤ m) (hg : G.Bounded w) :
    (input a (query (compact u) k)).length ≤ totalCost w m (u.events.length + k) := by
  let n := u.events.length + k
  have he : u.events.length ≤ n := Nat.le_add_right _ _
  have hk : k ≤ n := Nat.le_add_left _ _
  have hw := (occupied_width hg u).trans (Nat.mul_le_mul_left _ he)
  have hv := (compact_cost u).2.2.1.trans_le hw
  have hA := (Entrance.input_space u).trans hw
  have hB := u.output_space.trans hw
  have hl : (encode (compact u)).length ≤ 4 * n := by
    have := packed_length u (.refl _) (.refl _)
    unfold compact
    omega
  have ht := (lists_bound (token_limit (compact u) a ha hv)).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ hl))
  rw [query_length, file]
  change _ ≤ totalCost w m n
  unfold totalCost
  omega

theorem compact_length [Finite G.Symbol] (a : G.Symbol → Bits) (hg : G.Bounded w) :
    ∃ p : Polynomial ℕ, ∀ (J : Type) (A B : Ports) (u : Net G J A B) (k : ℕ),
      (input a (query (compact u) k)).length ≤ p.eval (u.events.length + k) := by
  classical
  let := Fintype.ofFinite G.Symbol
  let b := ∑ g, (a g).length
  have hb (g) : (a g).length ≤ b := Finset.single_le_sum (f := fun i => (a i).length)
    (fun _ _ => Nat.zero_le _) (mem_univ g)
  obtain ⟨p, hp⟩ := cubic w b
  exact ⟨p, fun _ _ _ u k => (request_bits u k a hb hg).trans (hp _)⟩

/-!
## One common polynomial for the output and three physical programs
-/

/-- The measured source length and the bit length of the physical
file include every permutation. The three time bounds are added. -/
def spent (M : Printer G K) (P R : Processor) (p : Request G.Symbol)
    (l : List (Token K.Symbol)) :=
  let n := (input M.read p).length
  n + (file M.write l).length + M.cost.eval n + P.cost.eval n + R.cost.eval n

theorem running_time [Finite G.Symbol] (M : Printer G K) (P R : Processor)
    (hg : G.Bounded w) :
    ∃ b : Polynomial ℕ, ∀ (J : Type) (A B : Ports) (u : Net G J A B) (k : ℕ)
      (l : List (Token K.Symbol)), M.Halts (query (compact u) k) l →
      spent M P R (query (compact u) k) l ≤ b.eval (u.events.length + k) := by
  obtain ⟨p, hp⟩ := compact_length M.read hg
  let z := Polynomial.X + (Polynomial.X + M.cost * Polynomial.C (speed M.program))
    + M.cost + P.cost + R.cost
  refine ⟨z.comp p, ?_⟩
  intro J A B u k l h
  have he := emits M.program h.2
  rw [Polynomial.eval_comp]
  apply le_trans _ (monotone_eval z (hp J A B u k))
  simp only [spent, z, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

theorem raise {M : FinitePrecision.BitTime.Block} {x y : Bits} (h : n ≤ m)
    (g : Nonempty (TM2OutputsInTime M.bundle x (some y) n)) :
    Nonempty (TM2OutputsInTime M.bundle x (some y) m) := by
  obtain ⟨c⟩ := g
  exact ⟨⟨c.toEvalsTo, c.steps_le_m.trans h⟩⟩

def RunsIn (P : Processor) (a : E → Bits) (p : Request E) (x y : List T) (n : ℕ) :=
  Nonempty (TM2OutputsInTime P.program.bundle (wordInput T a (p, x))
    (some (lists (letterCode T) y)) n)

theorem enlarge {P : Processor} {a : E → Bits} {p : Request E} {x y : List T}
    (h : P.applies (T := T) a p x y) (hn : P.cost.eval (input a p).length ≤ n) :
    RunsIn (T := T) P a p x y n := raise (M := P.program) hn h

theorem runs_unique {P : Processor} {a : E → Bits} {p : Request E} {x y z : List T}
    (h : RunsIn (T := T) P a p x y n) (g : RunsIn (T := T) P a p x z m) : y = z := by
  obtain ⟨hy⟩ := h
  obtain ⟨hz⟩ := g
  have he := terminal_unique (y := haltList P.program.bundle (lists (letterCode T) y))
    (z := haltList P.program.bundle (lists (letterCode T) z)) hy.toEvalsTo hz.toEvalsTo rfl rfl
  exact lists_inj (symbol_inj _) (congrArg (fun d : P.program.bundle.Cfg => d.stk Lane.main) he)

end Concise

/-!
## Computable descriptions of every elementary CSS and prime-field instruction
-/

section

open FinitePrecision
open PolynomialDensity

theorem printed_prime_entries (p : ℕ) [Fact p.Prime] :
    PolySource (PrimeGates.printed p) := by
  intro g
  exact (source_polynomial p).poly g.val

theorem printed_prime_finite (p : ℕ) [Fact p.Prime] :
    Finite (PrimeGates.printed p).Symbol :=
  inferInstanceAs (Finite {g // PrimeGates.listed (p := p) g})

open CSSGates

theorem css_single (s : Unary) : Algebraic (unary s).val := by
  cases s with
  | wait => exact Algebraic.one Bool
  | bitFlip => exact algebraic_perm _
  | phase => exact algebraic_axis true i_algebraic Complex.norm_I
  | hadamard => exact algebraic_hadamard

theorem css_pair (s : Binary) : Algebraic (binary s).val := by
  cases s with
  | cnot | swap => exact algebraic_perm _
  | controlledPhase =>
    exact algebraic_axis (true, true) (IsAlgebraic.neg isAlgebraic_one) (by simp)

theorem css_step {N : Type} [Fintype N] [DecidableEq N]
    (d : Layout CSSGates.bit N) (u : Matrix.unitaryGroup N ℂ)
    (h : Algebraic u.val) : Program.AlgebraicKraus (Gate.step d u) :=
  fun _ => h.reindex d.unpack

theorem printed_css_entries : PolySource CSSGates.alphabet := by
  apply Source.poly
  intro g
  refine ⟨(CSSGates.bounded g).1, ?_⟩
  change Program.AlgebraicKraus (Gate.action g)
  change CSSGates.Gate at g
  cases g with
  | single s => exact css_step cell (unary s) (css_single s)
  | pair s => exact css_step duo (binary s) (css_pair s)
  | toffoli => exact css_step triple _ (algebraic_perm CSSGates.toffoli)
  | blank => exact fun _ => load_algebraic (Q := CSSGates.bit) (A := one) (fun _ => false)
  | discard => exact trace_algebraic _ _

end

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

variable {I J O : Type} {A B : Ports} {r : ℕ} {ε μ : ℝ}

namespace Thirteen

attribute [local instance] prime
attribute [local instance] rawSites
attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single

open Turing CircuitCode PhysicalClock FinitePrecision.BitTime

variable {T : Ports} {K W : Alphabet T} {w d k : ℕ}

section

variable {M : Printer K W} {C : Entrance.Budget} {u : Net K J A B}
    {a : Adapter T (words T Q₁)} {g : Adapter Q₁ (words Q₁ T)}
    {s : ℕ} {l : List (Token W.Symbol)} {p : CircuitCode.Wiring W}
    {L R : Processor}

open CircuitCode.Concise

variable {n : ℕ}

/-!
## A polynomial clock for a measured hardware file
-/

section

/-- The printer and the two terminal programs run on the compact
description. The interpretation below concerns the original source. -/
structure Delivery (M : Printer K W) (L R : Processor) (C : Entrance.Budget)
    (u : Net K J A B) (s k n : ℕ) (l : List (Token W.Symbol))
    (p : CircuitCode.Wiring W) (μ ε : ℝ) : Prop where
  issued : ∃ r g a, QuditIssued M L R C (compact u) s k r g a l p μ ε
  total : Concise.spent M L R (query (compact u) k) l ≤ n

variable (h : Delivery M L R C u s k n l p μ ε)

include h in
theorem Delivery.printed :
    let q := query (compact u) k
    (input M.read q).length + (file M.write l).length ≤ n ∧
    Nonempty (TM2OutputsInTime M.program.bundle (input M.read q) (some (file M.write l)) n) ∧
    OnMenu M.menu l ∧ l.foldl CircuitCode.Wiring.next [] = [p] ∧
    CircuitCode.count l = p.size ∧
    ∃ (I X Y : Ports) (z : Rows W I X Y) (x : X → ℕ) (y : Y → ℕ),
      FitsTable p.table z x y := by
  obtain ⟨r, g, a, v⟩ := h.issued
  obtain ⟨I, z, hz⟩ := v.file.realized
  have hc := h.total
  dsimp only [Concise.spent] at hc
  refine ⟨?_, Concise.raise (M := M.program) ?_ v.file.printed.2, v.file.printed.1,
    v.file.parsed, v.file.volume, I, _, _, z, _, _, hz⟩ <;> omega

include h in
theorem Delivery.resources :
    (p.inputs : ℝ) ≤ s * C.space.cost u.events.length ε ∧
    (p.outputs : ℝ) ≤ s * C.space.cost u.events.length ε ∧
    (p.size : ℝ) ≤ u.events.length * C.size.cost u.events.length ε ∧
    (p.ticks : ℝ) ≤ u.ticks * C.time.cost u.events.length ε := by
  obtain ⟨_, _, _, v⟩ := h.issued
  simpa only [(compact_cost u).1, (compact_cost u).2.1, v.file.volume] using v.resources

end

/-!
## Every realized layout agrees with the uncompressed source
-/

section

variable [DecidableEq I] {X Y : Ports} {x : X → ℕ} {y : Y → ℕ} {v : Rows W I X Y}

/-- The two terminal maps are fixed by the programs on every
physical string. The allowed running time depends only on locations
and precision. The comparison and costs refer to the original net. -/
theorem Delivery.install (h : Delivery M L R C u s k n l p μ ε)
    (ht : FitsTable p.table v x y) :
    let q := query (compact u) k
    v.net.events.Nodup ∧ v.net.Timed ∧ C.Holds u v.net s ε ∧
    v.net.ticks = p.ticks ∧ v.net.events.length = p.size ∧
    (∀ z : LevelReduction.Wire A T, ∃! t : LevelReduction.Wire X T,
      RunsIn (T := T) L M.read q (rawWord z) (symbols ht.first t) n) ∧
    (∀ b : LevelReduction.Wire Y T, ∃! t : LevelReduction.Wire B T,
      RunsIn (T := T) R M.read q (symbols ht.last b) (rawWord t) n) ∧
    ∀ (z : LevelReduction.Wire A T) (t : LevelReduction.Wire X T),
    RunsIn (T := T) L M.read q (rawWord z) (symbols ht.first t) n →
    ∀ f : LevelReduction.Wire Y T → LevelReduction.Wire B T,
    (∀ b, RunsIn (T := T) R M.read q (symbols ht.last b) (rawWord (f b)) n) →
    ∀ (O : Type) [Fintype O] [DecidableEq O] (j : LevelReduction.Wire B T → O),
      physicalAccuracy v t (j ∘ f) (Entrance.expected u z j) μ ε := by
  obtain ⟨_, _, _, hv⟩ := h.issued
  have h' := hv.installed ht
  have hc : C.Holds u v.net s ε := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [(compact_cost u).1] using h'.cost.space
    · simpa only [(compact_cost u).1, (compact_cost u).2.1] using h'.cost.time
    simpa only [(compact_cost u).1] using h'.cost.size
  have hs := h.total
  dsimp only [Concise.spent] at hs
  have hl : L.cost.eval (input M.read (query (compact u) k)).length ≤ n := by omega
  have hr : R.cost.eval (input M.read (query (compact u) k)).length ≤ n := by omega
  choose i hi using h'.start
  obtain ⟨o, ho⟩ := h'.finish
  have li (z) := enlarge (hi z) hl
  have ro (b) := enlarge (ho b) hr
  refine ⟨h'.once, h'.timed, hc, h'.ticks, h'.gates, ?_, ?_, ?_⟩
  · exact fun z => ⟨i z, li z, fun _ hw => symbols_inj ht.first (runs_unique hw (li z))⟩
  · exact fun b =>
      ⟨o b, ro b, fun _ hw => symbols_inj (natural_order B) (runs_unique hw (ro b))⟩
  intro z t ht' f hf O _ _ j
  have ei : t = i z := symbols_inj ht.first (runs_unique ht' (li z))
  have eo : f = o := funext fun b => symbols_inj (natural_order B) (runs_unique (hf b) (ro b))
  rw [ei, eo]
  simpa only [Entrance.expected, compact_ideal] using h'.accurate z _ (hi z) o ho O j

end

end

section

open CircuitCode.Concise

/-!
## The output file, input and readout in polynomial time in location count
-/

theorem finite_ports [Finite K.Symbol] (h : PolySource K) :
    ∃ b, K.Bounded b := by
  classical
  let := Fintype.ofFinite K.Symbol
  let v (g) := arity (K.input g) (K.output g)
  exact ⟨∑ g, v g, fun g => ⟨(h g).1,
    Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ g)⟩⟩

/-- Two-sided measured interface, with classical cost and width
specified before the source net. The width is the peak source space
when intermediate gates can add or discard wires. -/
def CompilesMeasured (K W : Alphabet T) (μ : ℝ) :=
  ∃ (M : Printer K W) (L R : Processor) (C : Entrance.Budget) (b : Polynomial ℕ),
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B), u.Timed →
    ∀ (k : ℕ) (ε : ℝ), Precision k ε →
    ∃ l p, Delivery M L R C u u.space k (b.eval (u.events.length + k)) l p μ ε

theorem measured_of_complete (W : Alphabet T) (hn : Nontrivial T) (hw : Script.Complete W) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (K : Alphabet T) [Finite K.Symbol],
      PolySource K → CompilesMeasured K W μ := by
  let : Nonempty T := @Nontrivial.to_nonempty T hn
  obtain ⟨g, a, μ, hμ, hs⟩ := raw_of_complete W hn hw
  refine ⟨μ, hμ, ?_⟩
  intro K _ hk
  obtain ⟨M, C, c, hv⟩ := hs K hk
  obtain ⟨L, R, he⟩ := qudit_endpoints K M.read c g a
  obtain ⟨_, hw⟩ := finite_ports hk
  obtain ⟨b, hb⟩ := running_time M L R hw
  refine ⟨M, L, R, C, b, ?_⟩
  intro J A B _ _ u ht k ε hp
  have hc := compact_cost u
  obtain ⟨l, p, hl⟩ := hv J A B (compact u) (hc.2.2.2.mpr ht) k ε hp
  refine ⟨l, p, ?_, hb J A B u k l hl.printed⟩
  rw [hc.2.2.1] at hl
  exact ⟨_, g, a, hl, (he (compact u) k).1, (he (compact u) k).2⟩

/-!
## The two elementary alphabets compile their own timed circuits
-/

/-- The extra inverse-SUM instruction used internally by the
connected polynomial code is absent from both external menus. -/
theorem theorem14_prime_programs {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ∃ μ : ℝ, 0 < μ ∧
      CompilesMeasured (PrimeGates.printed p) (PrimeGates.printed p) μ ∧
      ∀ (K : Alphabet (fieldPorts p)) [Finite K.Symbol], PolySource K →
        CompilesMeasured K (PrimeGates.printed p) μ := by
  obtain ⟨μ, hμ, hs⟩ := measured_of_complete _
    (PrimeGates.valid hp).alphabet_size (PrimeGates.complete hp)
  let := printed_prime_finite p
  exact ⟨μ, hμ, hs _ (printed_prime_entries p), hs⟩

/-- All the printed CSS gates, including the two changes of width,
are valid at source and target. The threshold is chosen before
the finite source menu. -/
theorem theorem14_css_programs :
    ∃ μ : ℝ, 0 < μ ∧
      CompilesMeasured CSSGates.alphabet CSSGates.alphabet μ ∧
      ∀ (K : Alphabet CSSGates.bit) [Finite K.Symbol], PolySource K →
        CompilesMeasured K CSSGates.alphabet μ := by
  obtain ⟨μ, hμ, hs⟩ := measured_of_complete _
    CSSGates.presentation_valid.alphabet_size CSSGates.complete
  let : Finite CSSGates.alphabet.Symbol := inferInstanceAs (Finite CSSGates.Gate)
  exact ⟨μ, hμ, hs _ printed_css_entries, hs⟩

/-!
## Universal measured threshold with a polynomial in the actual locations
-/

/-- The runtime parameter is the original volume plus the unary
precision. The predicate `Delivery` supplies the main printer via
`Delivery.printed`, the quantum charges via `Delivery.resources`
and every installation of the classical programs via `Delivery.install`. -/
theorem theorem14_volume (W : Target.SetUp T) (hw : W.Valid) :
    ∃ μ : ℝ, 0 < μ ∧
    ∀ K : Target.SetUp T, K.Valid → K.letters.Finite → FinitePrecision.PolySet K.letters →
    ∃ (M : Printer (Target.source K) (Target.alphabet W)) (L R : Processor)
      (C : Entrance.Budget) (b : Polynomial ℕ),
    ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
    ∀ ε : ℝ, 0 < ε →
      let k := Program.request ε
      (k : ℝ) ≤ 20 * Entrance.logSize u.events.length ε ∧
      ∃ l p, Delivery M L R C u (Fintype.card A) k (b.eval (u.events.length + k)) l p μ ε := by
  obtain ⟨μ, hμ, hs⟩ := measured_of_complete _ hw.alphabet_size (Target.complete W hw)
  refine ⟨μ, hμ, fun K hk hf hp => ?_⟩
  let := source_finite hf
  obtain ⟨M, L, R, C, b, ht⟩ := hs _ (source_poly hk hp)
  refine ⟨M, L, R, C, b, ?_⟩
  intro J A B u hu ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  have hp := Precision.request he
  have hv := ht J A B u hu _ ε hp
  rw [(Target.source_width u).1] at hv
  exact ⟨hp.log u.events_pos, hv⟩

end

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
