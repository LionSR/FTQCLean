/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.Architecture

/-!
# Location refinements of circuits in the Pauli-frame model

`FTQCLean.FT.Assumptions.Architecture` states the threshold of a refined tower
(`toleratesRate_of_refine_of_lt`, `accuracy_of_refinement`) for an abstract
`LocationRefinement M N`, whose field `sim` (faults of `M` act as faults of their parents in `N`)
is a hypothesis. This file supplies a concrete circuit model in which such refinements can be
*constructed*, and proves a general criterion for `sim`.

**The model.** A circuit acts on a *frame* `F : Q → G`, the error relative to the ideal
computation on every wire `q : Q`, with values in an additive group `G` (for Pauli frames modulo
phases `G = ZMod 2 × ZMod 2`; classical wires fit in the same picture). Every location is an
`LocalFrame.Op`: a support `supp`, and an additive action on frames that is *local*, i.e. it
does not change the frame off `supp`, and its output on `supp` depends only on its input on
`supp` (Clifford gates propagating Pauli errors, preparations erasing them, waits, SWAPs, and
classical copies of measurement outcomes are all of this form). A fault at a location adds an
arbitrary error supported on `supp` after it, and a realization confined to a fault path `Φ` is
a choice of such errors at the locations of `Φ` (correlations between them come from the hidden
variable of `AdvNoise`). The outcome is an arbitrary function `obs` of the final frame (for
instance a decoder applied to the final measurements), so `LocalFrame.Circuit.toNoisy` is a
`NoisyCircuit` whose ideal outcome is `obs 0`.

**The refinement criterion.** Let `N` be a circuit of locations `N k` on data wires `D`, and let
`M` replace every location `N k` by a block `B k` of locations on physical wires `P` (for
instance the SWAP gates that bring the qubits of a gate together, the gate, and the SWAP gates
that take them back, or a gate followed by wait locations). Let `V : (P → G) →+ (D → G)` read
the data out of a physical frame. If

* every block implements its location: `V ∘ B k = N k ∘ V` on frames, and
* every block *absorbs* its faults into its location (`LocalFrame.Absorbs`): an error at any
  location of `B k`, propagated to the end of the block by the remaining ideal locations of the
  block, has a data part supported on `supp (N k)`,

then every realization of `M` confined to `Φ` has the outcome of a realization of `N` confined
to the parents of `Φ` (`LocalFrame.refinement`). This is the content of Gottesman's argument
in Section 15.2.1 that a fault in a SWAP gate which touches at most one data qubit can be
charged to the gate the SWAP serves: SWAP gates move errors without spreading them (eq. (15.4)),
so the error ends up on the qubits of that gate or on ancillas, whose errors never return to the
data.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.2.1 (eq. (15.4) and the safe SWAP), Sections 15.2.2–15.2.3 (local architectures and
their thresholds), Section 15.5.2 (wait locations), Definition 10.2 and Section 14.3 (fault
paths and level reductions).

## Main definitions

* `LocalFrame.SuppIn`: support of a frame.
* `LocalFrame.Op`: a location acting locally on frames; `LocalFrame.Op.prop`: the ideal action
  of a list of locations.
* `LocalFrame.Absorbs`: errors in a block end up on a given set of data wires.
* `LocalFrame.Circuit`, `LocalFrame.Circuit.run`, `LocalFrame.Circuit.toNoisy`: circuits in the
  frame model as noisy circuits.
* `LocalFrame.Circuit.ofFn`, `LocalFrame.Circuit.ofBlocks`: a circuit given by its list of
  locations, and a circuit made of blocks.
* `LocalFrame.refinement`: the location refinement of `ofFn N` by `ofBlocks B`.
* `LocalFrame.Op.wait`, `LocalFrame.Op.cnot`: examples of locations.

## Main statements

* `LocalFrame.runPairs_eq_prop_add`: errors propagate additively.
* `LocalFrame.suppIn_runPairs`: the errors of an absorbing block stay on its data wires.
* `LocalFrame.absorbs_append`: absorption for concatenated blocks.
* `LocalFrame.refinement`, `LocalFrame.fiber_refinement`, `LocalFrame.card_fiber_refinement`:
  the criterion, and the locations attributed to a location.
* `LocalFrame.ideal_ofBlocks`: the refining circuit implements the same ideal frame action.
-/

open Finset

namespace LocalFrame

variable {Q G : Type*} [AddCommGroup G]

/-! ### Frames and local locations -/

/-- The frame `F` vanishes off the set `s`. -/
def SuppIn (F : Q → G) (s : Set Q) : Prop :=
  ∀ q, q ∉ s → F q = 0

theorem suppIn_zero (s : Set Q) : SuppIn (0 : Q → G) s :=
  fun _ _ => rfl

theorem SuppIn.add {F F' : Q → G} {s : Set Q} (h : SuppIn F s) (h' : SuppIn F' s) :
    SuppIn (F + F') s :=
  fun q hq => by simp [h q hq, h' q hq]

theorem SuppIn.mono {F : Q → G} {s t : Set Q} (h : SuppIn F s) (hst : s ⊆ t) : SuppIn F t :=
  fun q hq => h q fun hs => hq (hst hs)

/-- A location acting on frames: an additive map that leaves the frame off its support `supp`
unchanged, and whose output on `supp` depends only on its input on `supp`. -/
structure Op (Q G : Type*) [AddCommGroup G] where
  /-- The wires the location acts on; a fault adds an error supported here. -/
  supp : Finset Q
  /-- The ideal action of the location on frames. -/
  act : (Q → G) →+ (Q → G)
  /-- The frame off the support is unchanged. -/
  act_of_notMem : ∀ F q, q ∉ supp → act F q = F q
  /-- The output on the support depends only on the input on the support. -/
  act_eq_zero : ∀ F, (∀ q ∈ supp, F q = 0) → ∀ q ∈ supp, act F q = 0

namespace Op

/-- A location maps frames supported in a superset of its support to such frames. -/
theorem suppIn_act (o : Op Q G) {F : Q → G} {s : Set Q} (hs : (o.supp : Set Q) ⊆ s)
    (h : SuppIn F s) : SuppIn (o.act F) s := fun q hq => by
  rw [o.act_of_notMem F q fun h' => hq (hs h')]
  exact h q hq

/-- A location does not act on frames vanishing on its support. -/
theorem act_eq_self (o : Op Q G) {F : Q → G} (h : ∀ q ∈ o.supp, F q = 0) : o.act F = F := by
  funext q
  by_cases hq : q ∈ o.supp
  · rw [o.act_eq_zero F h q hq, h q hq]
  · exact o.act_of_notMem F q hq

/-- The ideal action of a list of locations, applied in the order of the list. -/
def prop : List (Op Q G) → (Q → G) →+ (Q → G)
  | [] => AddMonoidHom.id _
  | o :: os => (prop os).comp o.act

@[simp]
theorem prop_nil : prop ([] : List (Op Q G)) = AddMonoidHom.id _ := rfl

@[simp]
theorem prop_cons (o : Op Q G) (os : List (Op Q G)) : prop (o :: os) = (prop os).comp o.act :=
  rfl

theorem prop_append (os os' : List (Op Q G)) : prop (os ++ os') = (prop os').comp (prop os) := by
  induction os with
  | nil => rfl
  | cons o os ih => rw [List.cons_append, prop_cons, ih, prop_cons, AddMonoidHom.comp_assoc]

/-- A wait location on the wire `q`: it does nothing to the frame. -/
def wait [DecidableEq Q] (q : Q) : Op Q G where
  supp := {q}
  act := AddMonoidHom.id _
  act_of_notMem _ _ _ := rfl
  act_eq_zero _ h q' hq' := h q' hq'

@[simp]
theorem wait_act [DecidableEq Q] (q : Q) : (wait q : Op Q G).act = AddMonoidHom.id _ := rfl

theorem prop_replicate_wait [DecidableEq Q] (n : ℕ) (q : Q) :
    prop (List.replicate n (wait q : Op Q G)) = AddMonoidHom.id _ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, prop_cons, ih]; rfl

end Op

/-! ### Running a list of locations with errors -/

/-- Run a list of locations, each followed by the error paired with it, from the frame `F`. -/
def runPairs : List (Op Q G × (Q → G)) → (Q → G) → (Q → G)
  | [], F => F
  | p :: ps, F => runPairs ps (p.1.act F + p.2)

@[simp]
theorem runPairs_nil (F : Q → G) : runPairs [] F = F := rfl

@[simp]
theorem runPairs_cons (p : Op Q G × (Q → G)) (ps : List (Op Q G × (Q → G))) (F : Q → G) :
    runPairs (p :: ps) F = runPairs ps (p.1.act F + p.2) := rfl

theorem runPairs_append (ps ps' : List (Op Q G × (Q → G))) (F : Q → G) :
    runPairs (ps ++ ps') F = runPairs ps' (runPairs ps F) := by
  induction ps generalizing F with
  | nil => rfl
  | cons p ps ih => exact ih _

/-- **Errors propagate additively**: running locations with errors from `F` gives the ideal
propagation of `F` plus the result of the errors alone. -/
theorem runPairs_eq_prop_add (ps : List (Op Q G × (Q → G))) (F : Q → G) :
    runPairs ps F = Op.prop (ps.map Prod.fst) F + runPairs ps 0 := by
  induction ps generalizing F with
  | nil => simp
  | cons p ps ih =>
    rw [runPairs_cons, runPairs_cons, ih, ih (p.1.act 0 + p.2), map_zero, zero_add, map_add,
      List.map_cons, Op.prop_cons, AddMonoidHom.comp_apply]
    abel

/-- Without errors, nothing happens to the zero frame. -/
theorem runPairs_zero (ps : List (Op Q G × (Q → G))) (h : ∀ p ∈ ps, p.2 = 0) :
    runPairs ps 0 = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [runPairs_cons, map_zero, zero_add, h p List.mem_cons_self]
    exact ih fun p' hp' => h p' (List.mem_cons_of_mem _ hp')

/-! ### Absorbing blocks -/

variable {D : Type*}

/-- The block of locations `os` *absorbs its faults into the data wires `s`*, as seen through
the read-out `V`: for every location of the block, every error supported on its support,
propagated by the remaining locations of the block, has a read-out supported in `s`. -/
def Absorbs (V : (Q → G) →+ (D → G)) (s : Set D) : List (Op Q G) → Prop
  | [] => True
  | o :: os => (∀ e, SuppIn e (o.supp : Set Q) → SuppIn (V (Op.prop os e)) s) ∧ Absorbs V s os

@[simp]
theorem absorbs_nil (V : (Q → G) →+ (D → G)) (s : Set D) : Absorbs V s [] := trivial

theorem absorbs_cons {V : (Q → G) →+ (D → G)} {s : Set D} {o : Op Q G} {os : List (Op Q G)} :
    Absorbs V s (o :: os) ↔
      (∀ e, SuppIn e (o.supp : Set Q) → SuppIn (V (Op.prop os e)) s) ∧ Absorbs V s os :=
  Iff.rfl

/-- Absorption for a concatenation: the first part absorbs through the read-out after the
second part. -/
theorem absorbs_append {V : (Q → G) →+ (D → G)} {s : Set D} (os os' : List (Op Q G)) :
    Absorbs V s (os ++ os') ↔ Absorbs (V.comp (Op.prop os')) s os ∧ Absorbs V s os' := by
  induction os with
  | nil => simp
  | cons o os ih =>
    rw [List.cons_append, absorbs_cons, absorbs_cons, ih, Op.prop_append, and_assoc]
    rfl

/-- **The errors of an absorbing block stay on its data wires.** -/
theorem suppIn_runPairs {V : (Q → G) →+ (D → G)} {s : Set D} (ps : List (Op Q G × (Q → G)))
    (hA : Absorbs V s (ps.map Prod.fst)) (he : ∀ p ∈ ps, SuppIn p.2 (p.1.supp : Set Q)) :
    SuppIn (V (runPairs ps 0)) s := by
  induction ps with
  | nil => simpa using suppIn_zero s
  | cons p ps ih =>
    rw [List.map_cons, absorbs_cons] at hA
    rw [runPairs_cons, map_zero, zero_add, runPairs_eq_prop_add, map_add]
    exact (hA.1 _ (he p List.mem_cons_self)).add
      (ih hA.2 fun p' hp' => he p' (List.mem_cons_of_mem _ hp'))

/-! ### Circuits in the frame model -/

/-- A circuit in the frame model: a location of type `Loc` acting on the wires `Q`, the order
in which the locations are applied (every location exactly once), and the classical outcome as
a function of the final frame. -/
structure Circuit (Loc Q G Out : Type*) [AddCommGroup G] where
  /-- The location. -/
  op : Loc → Op Q G
  /-- The time order of the locations. -/
  order : List Loc
  /-- Every location is applied once. -/
  nodup : order.Nodup
  /-- Every location is applied. -/
  mem_order : ∀ l, l ∈ order
  /-- The outcome as a function of the final frame. -/
  obs : (Q → G) → Out

namespace Circuit

variable {Loc Out : Type*} (C : Circuit Loc Q G Out)

/-- The final frame when the location `l` is followed by the error `E l`. -/
def run (E : Loc → Q → G) : Q → G :=
  runPairs (C.order.map fun l => (C.op l, E l)) 0

/-- The errors `E` are those of a realization whose faults are confined to `Φ`: the error after
a location is supported on the location, and vanishes outside `Φ`. -/
def Confined (Φ : Finset Loc) (E : Loc → Q → G) : Prop :=
  (∀ l, SuppIn (E l) ((C.op l).supp : Set Q)) ∧ ∀ l, l ∉ Φ → E l = 0

/-- The ideal action of the circuit on frames. -/
def ideal : (Q → G) →+ (Q → G) :=
  Op.prop (C.order.map C.op)

theorem run_eq_zero {E : Loc → Q → G} (h : ∀ l, E l = 0) : C.run E = 0 :=
  runPairs_zero _ fun p hp => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hp
    exact h l

end Circuit

/-- The point mass at `o`. -/
def pointMass {Out : Type*} [DecidableEq Out] (o : Out) (x : Out) : ℝ :=
  if x = o then 1 else 0

theorem isProbDist_pointMass {Out : Type*} [Fintype Out] [DecidableEq Out] (o : Out) :
    IsProbDist (pointMass o) where
  nonneg x := by unfold pointMass; split_ifs <;> norm_num
  sum_eq_one := by simp [pointMass]

namespace Circuit

variable {Loc Out : Type*} [Fintype Out] [DecidableEq Out]

/-- **A circuit in the frame model as a noisy circuit**: a realization confined to `Φ` is a
choice of errors after the locations of `Φ`, each supported on its location, and its outcome is
`obs` of the final frame. -/
def toNoisy (C : Circuit Loc Q G Out) : NoisyCircuit Loc Out where
  Real Φ := {E : Loc → Q → G // C.Confined Φ E}
  out r := pointMass (C.obs (C.run r.val))
  ideal := pointMass (C.obs 0)
  isProbDist_out _ := isProbDist_pointMass _
  isProbDist_ideal := isProbDist_pointMass _
  out_empty r := by
    change pointMass (C.obs (C.run r.val)) = _
    rw [C.run_eq_zero fun l => r.property.2 l (notMem_empty l)]

theorem toNoisy_out (C : Circuit Loc Q G Out) {Φ : Finset Loc} (r : C.toNoisy.Real Φ) :
    C.toNoisy.out r = pointMass (C.obs (C.run r.val)) := rfl

end Circuit

/-! ### Circuits given by a list of locations, and circuits made of blocks -/

namespace Circuit

variable {Out : Type*} {m : ℕ}

/-- The circuit applying the locations `N 0, N 1, …` in this order. -/
def ofFn (N : Fin m → Op Q G) (obs : (Q → G) → Out) : Circuit (Fin m) Q G Out where
  op := N
  order := List.finRange m
  nodup := List.nodup_finRange m
  mem_order := List.mem_finRange
  obs := obs

/-- The circuit made of the blocks `B 0, B 1, …`, applied in this order; its locations are the
pairs `⟨k, i⟩` of a block and a position in the block. -/
def ofBlocks (B : Fin m → List (Op Q G)) (obs : (Q → G) → Out) :
    Circuit (Σ k : Fin m, Fin (B k).length) Q G Out where
  op x := (B x.1).get x.2
  order := (List.finRange m).sigma fun k => List.finRange (B k).length
  nodup := (List.nodup_finRange m).sigma fun _ => List.nodup_finRange _
  mem_order _ := List.mem_sigma.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
  obs := obs

variable (B : Fin m → List (Op Q G))

/-- The block `k` of `ofBlocks B`, with the errors `E` after its locations. -/
def blockPairs (E : (Σ k : Fin m, Fin (B k).length) → Q → G) (k : Fin m) :
    List (Op Q G × (Q → G)) :=
  (List.finRange (B k).length).map fun i => ((B k).get i, E ⟨k, i⟩)

theorem map_fst_blockPairs (E : (Σ k : Fin m, Fin (B k).length) → Q → G) (k : Fin m) :
    (blockPairs B E k).map Prod.fst = B k := by
  rw [blockPairs, List.map_map]
  exact List.map_get_finRange (B k)

theorem run_ofBlocks (obs : (Q → G) → Out) (E : (Σ k : Fin m, Fin (B k).length) → Q → G) :
    (ofBlocks B obs).run E = runPairs ((List.finRange m).flatMap (blockPairs B E)) 0 := by
  unfold run ofBlocks
  congr 1
  simp only [List.sigma, List.map_flatMap, List.map_map]
  rfl

theorem run_ofFn (N : Fin m → Op Q G) (obs : (Q → G) → Out) (E : Fin m → Q → G) :
    (ofFn N obs).run E = runPairs ((List.finRange m).map fun k => (N k, E k)) 0 := rfl

end Circuit

/-! ### The refinement criterion -/

section Refinement

open Circuit

variable {P : Type*} {Out : Type*} [Fintype Out] [DecidableEq Out] {m : ℕ}

/-- Running the blocks `ks` of `ofBlocks B` and reading out the data is running the locations
`N k` of `ks` with the read-out errors of the blocks. -/
theorem V_runPairs_flatMap (N : Fin m → Op D G) (B : Fin m → List (Op P G))
    (V : (P → G) →+ (D → G)) (h1 : ∀ k, V.comp (Op.prop (B k)) = (N k).act.comp V)
    (E : (Σ k : Fin m, Fin (B k).length) → P → G) (ks : List (Fin m)) (F : P → G) :
    V (runPairs (ks.flatMap (blockPairs B E)) F) =
      runPairs (ks.map fun k => (N k, V (runPairs (blockPairs B E k) 0))) (V F) := by
  induction ks generalizing F with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons, runPairs_append, ih, List.map_cons, runPairs_cons]
    congr 1
    rw [runPairs_eq_prop_add, map_add, map_fst_blockPairs]
    exact congrArg (· + _) (DFunLike.congr_fun (h1 k) F)

/-- **The refinement criterion.** Let `M = ofBlocks B (obs ∘ V)` replace every location `N k`
of `N = ofFn N obs` by the block `B k`, read out by `V`. If every block implements its location
(`V ∘ B k = N k ∘ V`) and absorbs its faults into the data wires of its location, then `M` is a
location refinement of `N` in which every location of the block `B k` is attributed to `N k`:
every realization of `M` confined to `Φ` has the outcome of a realization of `N` confined to the
blocks met by `Φ`. -/
def refinement (N : Fin m → Op D G) (B : Fin m → List (Op P G)) (V : (P → G) →+ (D → G))
    (obs : (D → G) → Out) (h1 : ∀ k, V.comp (Op.prop (B k)) = (N k).act.comp V)
    (h2 : ∀ k, Absorbs V ((N k).supp : Set D) (B k)) :
    LocationRefinement (ofBlocks B (obs ∘ V)).toNoisy (ofFn N obs).toNoisy where
  parent := Sigma.fst
  sim {Φ} r := by
    classical
    let E' : Fin m → D → G := fun k => V (runPairs (blockPairs B r.val k) 0)
    have hconf : (ofFn N obs).Confined (Φ.image Sigma.fst) E' := by
      refine ⟨fun k => ?_, fun k hk => ?_⟩
      · refine suppIn_runPairs _ (by rw [map_fst_blockPairs]; exact h2 k) fun p hp => ?_
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
        exact r.property.1 ⟨k, i⟩
      · change V (runPairs (blockPairs B r.val k) 0) = 0
        rw [runPairs_zero, map_zero]
        intro p hp
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
        exact r.property.2 ⟨k, i⟩ fun h => hk (mem_image.mpr ⟨_, h, rfl⟩)
    refine ⟨⟨E', hconf⟩, ?_⟩
    change pointMass (obs _) = pointMass (obs (V _))
    congr 2
    change runPairs _ 0 = V ((ofBlocks B (obs ∘ V)).run r.val)
    rw [run_ofBlocks, V_runPairs_flatMap N B V h1, map_zero]
    rfl

theorem refinement_parent (N : Fin m → Op D G) (B : Fin m → List (Op P G))
    (V : (P → G) →+ (D → G)) (obs : (D → G) → Out)
    (h1 : ∀ k, V.comp (Op.prop (B k)) = (N k).act.comp V)
    (h2 : ∀ k, Absorbs V ((N k).supp : Set D) (B k)) (x : Σ k : Fin m, Fin (B k).length) :
    (refinement N B V obs h1 h2).parent x = x.1 := rfl

/-- The locations attributed to `N k` are the locations of the block `B k`. -/
theorem fiber_refinement (N : Fin m → Op D G) (B : Fin m → List (Op P G))
    (V : (P → G) →+ (D → G)) (obs : (D → G) → Out)
    (h1 : ∀ k, V.comp (Op.prop (B k)) = (N k).act.comp V)
    (h2 : ∀ k, Absorbs V ((N k).supp : Set D) (B k)) (k : Fin m) :
    (refinement N B V obs h1 h2).fiber k = univ.map (Function.Embedding.sigmaMk k) := by
  ext ⟨k', i⟩
  simp only [LocationRefinement.mem_fiber, refinement_parent, mem_map, mem_univ, true_and,
    Function.Embedding.sigmaMk_apply]
  constructor
  · rintro rfl
    exact ⟨i, rfl⟩
  · rintro ⟨j, h⟩
    exact (Sigma.mk.inj_iff.mp h).1.symm

/-- The number of locations attributed to `N k` is the length of the block `B k`. -/
theorem card_fiber_refinement (N : Fin m → Op D G) (B : Fin m → List (Op P G))
    (V : (P → G) →+ (D → G)) (obs : (D → G) → Out)
    (h1 : ∀ k, V.comp (Op.prop (B k)) = (N k).act.comp V)
    (h2 : ∀ k, Absorbs V ((N k).supp : Set D) (B k)) (k : Fin m) :
    #((refinement N B V obs h1 h2).fiber k) = (B k).length := by
  rw [fiber_refinement, card_map, card_univ, Fintype.card_fin]

omit [Fintype Out] [DecidableEq Out] in
/-- **The refining circuit implements the same ideal action**: reading out the data after the
ideal `ofBlocks B` is the ideal `ofFn N` applied to the read-out. -/
theorem ideal_ofBlocks (N : Fin m → Op D G) (B : Fin m → List (Op P G))
    (V : (P → G) →+ (D → G)) (obs : (D → G) → Out)
    (h1 : ∀ k, V.comp (Op.prop (B k)) = (N k).act.comp V) :
    V.comp (ofBlocks B (obs ∘ V)).ideal = (ofFn N obs).ideal.comp V := by
  have key : ∀ ks : List (Fin m), V.comp (Op.prop ((ks.sigma fun k =>
      List.finRange (B k).length).map (ofBlocks B (obs ∘ V)).op)) =
      (Op.prop (ks.map N)).comp V := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      have hk : (List.finRange (B k).length).map (fun i => (ofBlocks B (obs ∘ V)).op ⟨k, i⟩) =
          B k := List.map_get_finRange (B k)
      rw [List.sigma_cons, List.map_append, List.map_map, Op.prop_append, List.map_cons,
        Op.prop_cons, ← AddMonoidHom.comp_assoc, ih, AddMonoidHom.comp_assoc,
        AddMonoidHom.comp_assoc]
      congr 1
      rw [Function.comp_def, hk]
      exact h1 k
  exact key (List.finRange m)

end Refinement

/-! ### Examples of locations -/

namespace Op

variable [DecidableEq Q]

/-- The Pauli-frame action of a CNOT gate with control `c` and target `t`, on frames with
values `(x, z) ∈ ZMod 2 × ZMod 2`: an `X` error on the control spreads to the target, a `Z`
error on the target spreads to the control. -/
def cnot (c t : Q) (h : c ≠ t) : Op Q (ZMod 2 × ZMod 2) where
  supp := {c, t}
  act :=
    { toFun := fun F q =>
        if q = t then ((F t).1 + (F c).1, (F t).2) else
          if q = c then ((F c).1, (F c).2 + (F t).2) else F q
      map_zero' := by
        funext q
        simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero]
        split_ifs <;> rfl
      map_add' := by
        intro F F'
        funext q
        simp only [Pi.add_apply]
        split_ifs <;> ext <;> simp <;> ring }
  act_of_notMem F q hq := by
    simp only [mem_insert, mem_singleton, not_or] at hq
    simp [hq.1, hq.2]
  act_eq_zero F hF q hq := by
    have hc := hF c (by simp)
    have ht := hF t (by simp)
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · simp [h, hc, ht]
    · simp [hc, ht]

/-- The CNOT spreads an `X` error on its control to its target (the failure of eq. (15.4) for
CNOT gates, in the frame model). -/
theorem cnot_X_control (c t : Q) (h : c ≠ t) :
    (cnot c t h).act (Pi.single c (1, 0)) = Pi.single c (1, 0) + Pi.single t (1, 0) := by
  funext q
  by_cases hqt : q = t
  · subst hqt
    simp [cnot, Ne.symm h]
  · by_cases hqc : q = c
    · subst hqc
      simp [cnot, hqt]
    · simp [cnot, hqt, hqc]

end Op

end LocalFrame
