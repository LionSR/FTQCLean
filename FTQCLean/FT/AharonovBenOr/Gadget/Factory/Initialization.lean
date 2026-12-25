/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PrivateClock

/-!
# Initialization of the work registers

Allocation and initialization of the work registers and of the resource dits.
-/

/-!
## Initialization of nonseed resource dits

At positive degree each nonseed is used by a fill SUM. The ideal seed
layer is the identity on that dit. The resulting faulty preparation
is exactly a physical replacement of the first such SUM.
-/

section

open Matrix ManyBody
open FTQCLean.AddressedFaultSupport (eval)

namespace FTQCLean.AharonovBenOr.FactoryInitialization

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

open ZeroLabelEncoder PreparedFactory

/-- The relevant use of the positive-degree condition. The evaluation
word of X proves that the encoder's target is a nonzero linear form. -/
theorem nonseed_touched (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 1 ≤ d)
    (s : I) (hs : s ∉ Set.range e) :
    ∃ g ∈ schedule e (encode α ha h₀ e), s ∈ g.addressed.ports := by
  classical
  have hα : α ∈ zeroLabelCode α h₀ d := by
    apply (mem_zeroLabelCode α h₀).mpr
    exact ⟨Polynomial.X, by simpa using hd, by simp, by simp⟩
  let L := encode α ha h₀ e
  have hn : L (readSeeds e α) s ≠ 0 := by
    change encode α ha h₀ e (readSeeds e α) s ≠ 0
    rw [encode_readSeeds α ha h₀ e hα]
    exact h₀ s
  obtain ⟨j, hj⟩ : ∃ j, coeff L j s ≠ 0 := by
    by_contra h
    push Not at h
    apply hn
    rw [apply_eq_sum]
    simp [h]
  let g : FeedbackGate I p := .sum (e j) s (fun eq => hs ⟨j, eq⟩)
  refine ⟨g, ?_, g.target_mem_ports⟩
  rw [schedule, fillSchedule]
  apply List.mem_flatMap.mpr
  refine ⟨(j, ⟨s, hs⟩), by simp, ?_⟩
  have hp : (coeff L j s).val ≠ 0 := fun h => hj ((ZMod.val_eq_zero _).mp h)
  exact List.mem_replicate.mpr ⟨hp, rfl⟩

private theorem blankKet (s : I) (a : ZMod p → ℂ) :
    seedInitializationKet p s a = inputOp p s a *ᵥ (Pi.single (0 : Word I p) 1) := by
  classical
  funext x
  rw [seedInitializationKet, Matrix.mulVec_single_one, Matrix.col_apply, inputOp,
    placeAt_eq_piKronecker, piKronecker_apply]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = s
  · subst i
    simp
  · rw [Function.update_of_ne hi, ite_eq_right hi, Matrix.one_apply]
    simp [Pi.single_apply]

private theorem seed_commutes (e : Fin d ↪ I) (s : I) (hs : s ∉ Set.range e)
    (a : ZMod p → ℂ) : Commute (FifthPreparation.seedFourier p e).op (inputOp p s a) := by
  classical
  change _ * _ = _ * _
  rw [FifthPreparation.seedFourier, QuantumCircuit.UnitaryCircuit.op_onsite, inputOp,
    placeAt_eq_piKronecker, piKronecker_mul, piKronecker_mul]
  congr 1
  funext i
  by_cases hi : i = s
  · subst i
    simp [hs]
  · simp [Function.update_of_ne hi]

/-- The faulty native output ket uses the real first fill gate.
The supplied local ket can have arbitrary complex amplitudes. -/
theorem nonseed_preparation_eq (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (s : I) (hs : s ∉ Set.range e)
    (a : ZMod p → ℂ) (f : FirstTouch p FeedbackGate.addressed
      (schedule e (encode α ha h₀ e)) s) :
    ∃ K : Matrix (Ports p f.gate.ports) (Ports p f.gate.ports) ℂ,
      FifthPreparation.preparationOp p α ha h₀ e *ᵥ seedInitializationKet p s a =
        locatedPreparation p α ha h₀ e (.fill f.before f.after f.gate f.cut) K := by
  obtain ⟨K, hK⟩ := (ManyBody.isSupportedOn_iff_exists_place
    (X := fun _ : I => ZMod p)).mp
    ((ManyBody.mem_supportedOperators_iff (X := fun _ : I => ZMod p)).mp
      (f.replacement_supported a))
  refine ⟨K, ?_⟩
  rw [FifthPreparation.preparationOp, blankKet, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    (seed_commutes p e s hs a).eq, ← Matrix.mul_assoc, f.eval_replacement]
  change _ = eval (f.after.map FeedbackGate.addressed) *ᵥ
    (ManyBody.place f.gate.ports K *ᵥ (eval (f.before.map FeedbackGate.addressed) *ᵥ
      (fun y => (FifthPreparation.seedFourier p e).op y 0)))
  rw [hK, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  rfl

/-- Obtain the first fill cut and its replacement for every nonseed
site of a positive-degree resource. -/
theorem nonseed_location (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 1 ≤ d)
    (s : I) (hs : s ∉ Set.range e) (a : ZMod p → ℂ) :
    ∃ loc : NativePreparationLocation p α ha h₀ e,
      ∃ K : Matrix (loc.Local p) (loc.Local p) ℂ,
        FifthPreparation.preparationOp p α ha h₀ e *ᵥ seedInitializationKet p s a =
          locatedPreparation p α ha h₀ e loc K := by
  obtain ⟨f⟩ := FirstTouch.exists_of_mem p FeedbackGate.addressed _ _
    (nonseed_touched p α ha h₀ e hd s hs)
  obtain ⟨K, hK⟩ := nonseed_preparation_eq p α ha h₀ e s hs a f
  exact ⟨.fill f.before f.after f.gate f.cut, K, hK⟩

end FTQCLean.AharonovBenOr.FactoryInitialization

end

section

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryInitialization

/-!
## Initialized workspace of the two private compiler banks

The raw copies are already live at workspace allocation. A workspace
site excludes those wires. A local input ket on one such blank site
changes the physical evaluation of just that resident compiler lane.
-/

section

open AddressedFaultSupport (eval)
open FactoryProbes (Word)
open PreparedFactory

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

/-- Only the raw sites carrying the copied word are excluded. The
padded raw site, flag, and all compiler work sites start at zero. -/
abbrev WorkspaceSite (I : Type) [Fintype I] (p : ℕ) [NeZero p] :=
  {s : PrivateRejectionFlags.CompilerSite I p //
    ∀ i : I, s ≠ .raw (some i)}

omit [DecidableEq I] in
theorem workspace_blank (s : WorkspaceSite I p) (w : Word I p) :
    PrivateRejectionFlags.cleanLane p w s.val = 0 := by
  rcases s with ⟨s, hs⟩
  cases s with
  | raw i =>
    cases i with
    | none => rfl
    | some i => exact (hs i rfl).elim
  | data _ | product _ | factor | coefficient => rfl

private noncomputable def compilerFirstTouch {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (offset : (A → ZMod p) → A → ZMod p) (s : FeedbackCircuit.Site A
      (FeedbackCircuit.factorCount A p)) :
    FirstTouch p FeedbackGate.addressed (FeedbackCircuit.tableSchedule offset) s :=
  Classical.choice (FirstTouch.exists_of_mem p FeedbackGate.addressed _ _
    (FeedbackCircuit.tableSchedule_touches offset s))

/-- The exact preliminary gate fault introduced by one workspace
initializer, with the copied raw input held live. -/
noncomputable def preliminaryWorkspaceInitialization (C : Set (Word I p))
    (s : WorkspaceSite I p) (a : ZMod p → ℂ) : PredicateLocation p C :=
  let f := compilerFirstTouch p (PrivateRejectionFlags.predicateOffset p C) s.val
  ⟨f.before, f.gate, f.after, f.cut, f.replacement a, f.replacement_supported a⟩

/-- Exact lane operator after that workspace allocation. Applying it
to the physical clean lane keeps the originally copied raw word. -/
theorem preliminaryWorkspaceInitialization_eq (C : Set (Word I p))
    (s : WorkspaceSite I p) (a : ZMod p → ℂ) :
    let f := preliminaryWorkspaceInitialization p C s a
    eval ((PrivateRejectionFlags.laneSchedule p C).map FeedbackGate.addressed) *
      inputOp p s.val a = predicateLocationMatrix p f.before f.after f.replacement :=
  (compilerFirstTouch p (PrivateRejectionFlags.predicateOffset p C) s.val).eval_replacement a

/-- The dirty preliminary lane is installed in the full resident bank,
with all untouched lanes evaluated by their ideal gate lists. -/
theorem preliminaryWorkspaceInitialization_bank (C : Set (Word I p)) (lane : I)
    (s : WorkspaceSite I p) (a : ZMod p → ℂ) :
    let U := eval ((PrivateRejectionFlags.laneSchedule p C).map FeedbackGate.addressed)
    let f := preliminaryWorkspaceInitialization p C s a
    (Matrix.piKronecker fun i : I => if i = lane then U * inputOp p s.val a else U) =
      onePredicateLane p C lane (predicateLocationMatrix p f.before f.after f.replacement) := by
  dsimp only
  rw [preliminaryWorkspaceInitialization_eq]
  rfl

/-- The exact final predicate gate fault used by the full recorded
paired branch. -/
noncomputable def finalWorkspaceInitialization (C D : Set (Word I p))
    (s : WorkspaceSite (Bool × I) p) (a : ZMod p → ℂ) : FinalFactoryFault.PredicateCut p C D :=
  let f := compilerFirstTouch p (PairedReplacement.predicateOffset p C D) s.val
  ⟨f.before, f.gate, f.after, f.cut, f.replacement a, f.replacement_supported a⟩

/-- Exact final-lane operator, before its extension by the other
resident lanes and by the live reference. -/
theorem finalWorkspaceInitialization_eq (C D : Set (Word I p))
    (s : WorkspaceSite (Bool × I) p) (a : ZMod p → ℂ) :
    let f := finalWorkspaceInitialization p C D s a
    eval ((PairedReplacement.laneSchedule p C D).map FeedbackGate.addressed) *
      inputOp p s.val a = eval (f.after.map FeedbackGate.addressed) *
        f.replacement * eval (f.before.map FeedbackGate.addressed) :=
  (compilerFirstTouch p (PairedReplacement.predicateOffset p C D) s.val).eval_replacement a

/-- Actual final bank with one faulty initializer in its own lane.
The operator feeds the existing replacement and readout without
cleaning the output of that lane. -/
theorem finalWorkspaceInitialization_bank (C D : Set (Word I p)) (lane : I)
    (s : WorkspaceSite (Bool × I) p) (a : ZMod p → ℂ) :
    let U := eval ((PairedReplacement.laneSchedule p C D).map FeedbackGate.addressed)
    (Matrix.piKronecker fun i : I => if i = lane then U * inputOp p s.val a else U) =
      FinalFactoryFault.predicateWithFault p C D lane (finalWorkspaceInitialization p C D s a) := by
  dsimp only
  rw [finalWorkspaceInitialization_eq p C D s a]
  rfl

end

/-!
## Physical factory initializer index

Each initializer is routed to the existing fixed-record branch at its
proved physical replacement. The separate location reduction lemmas
give equality to the initialized native operations.
-/

section

open PreparedFactory

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

/-- Allocations in the factory chronology, distinguishing the two
copy banks, the two private workspaces, and the swap scratch. -/
inductive Initializer (e : Fin d ↪ I) where
  | seed (resource : SourceResource ⊕ ProbeResource) (j : Fin d)
  | nonseed (resource : SourceResource ⊕ ProbeResource) (s : I) (hs : s ∉ Set.range e)
  | preliminaryCopy (lane source : I)
  | preliminaryWorkspace (lane : I) (s : WorkspaceSite I p)
  | finalCopy (lane : I) (source : Bool × I)
  | finalWorkspace (lane : I) (s : WorkspaceSite (Bool × I) p)
  | scratch (i : I)

/-- Physical block number of one of the five resources. -/
def resourceBlock : SourceResource ⊕ ProbeResource → Fin 5
  | .inl .first => 0
  | .inl .second => 1
  | .inr .third => 2
  | .inr .fourth => 3
  | .inl .spare => 4

/-- Recover the resource of a physical block number. -/
def blockResource : Fin 5 → SourceResource ⊕ ProbeResource :=
  ![.inl .first, .inl .second, .inr .third, .inr .fourth, .inl .spare]

@[simp] theorem resourceBlock_blockResource (b : Fin 5) :
    resourceBlock (blockResource b) = b := by fin_cases b <;> rfl

/-- Hardware label of the initializer in the literal native list. -/
def Initializer.step {e : Fin d ↪ I} : Initializer p e → Schedule.Step I p
  | .seed b j => .initializeSeed (resourceBlock b) (e j)
  | .nonseed b s _ => .initializeResource (resourceBlock b) s
  | .preliminaryCopy lane source => .initializePreCopy lane source
  | .preliminaryWorkspace lane s => .initializePreWorkspace lane s.val
  | .finalCopy lane source => .initializeFinalCopy lane source
  | .finalWorkspace lane s => .initializeFinalWorkspace lane s.val
  | .scratch i => .initializeSwapScratch i

omit [DecidableEq I] in
private theorem workspace_not_copy (s : WorkspaceSite I p) : Schedule.isCopySite s.val = false := by
  rcases s with ⟨s, hs⟩
  cases s with
  | raw i =>
    cases i with
    | none => rfl
    | some i => exact (hs i rfl).elim
  | data _ | product _ | factor | coefficient => rfl

/-- Each physical initializer descriptor names an allocation in the
chronological list, with exactly the raw/workspace split used there. -/
theorem Initializer.step_mem (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (init : Initializer p e) :
    init.step p ∈ Schedule.nativeSchedule p α ha h₀ e := by
  classical
  have hc (i : I) : i ∈ ElementaryReplacement.coordinates I := by
    simp [ElementaryReplacement.coordinates]
  cases init with
  | seed b j =>
    unfold Schedule.nativeSchedule Schedule.NativeSegments.steps Schedule.nativeSegments
    repeat apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨resourceBlock b, by simp, ?_⟩
    repeat apply List.mem_append_left
    refine List.mem_map.mpr ⟨e j, hc _, ?_⟩
    simp [Initializer.step, show e j ∈ Set.range e from ⟨j, rfl⟩]
  | nonseed b s hs =>
    unfold Schedule.nativeSchedule Schedule.NativeSegments.steps Schedule.nativeSegments
    repeat apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨resourceBlock b, by simp, ?_⟩
    repeat apply List.mem_append_left
    refine List.mem_map.mpr ⟨s, hc _, ?_⟩
    simp [Initializer.step, hs]
  | preliminaryCopy lane source =>
    simp [Schedule.nativeSchedule, Schedule.NativeSegments.steps, Schedule.nativeSegments,
      Initializer.step, PrivateRejectionFlags.visits]
  | preliminaryWorkspace lane s =>
    have hw : Schedule.Step.initializePreWorkspace (p := p) lane s.val ∈
        (ElementaryReplacement.coordinates I).flatMap
          (fun i => ((Finset.univ : Finset (PrivateRejectionFlags.CompilerSite I p)).toList.filter
            (fun t => !Schedule.isCopySite t)).map (Schedule.Step.initializePreWorkspace i)) := by
      exact List.mem_flatMap.mpr ⟨lane, hc _, List.mem_map.mpr
        ⟨s.val, by simp [workspace_not_copy p s], rfl⟩⟩
    simp [Schedule.nativeSchedule, Schedule.NativeSegments.steps, Schedule.nativeSegments,
      Initializer.step, hw]
  | finalCopy lane source =>
    simp [Schedule.nativeSchedule, Schedule.NativeSegments.steps, Schedule.nativeSegments,
      Initializer.step, PairedReplacement.visits]
  | finalWorkspace lane s =>
    have hw : Schedule.Step.initializeFinalWorkspace (p := p) lane s.val ∈
        (ElementaryReplacement.coordinates I).flatMap
          (fun i => ((Finset.univ : Finset (PairedReplacement.LaneSite I p)).toList.filter
            (fun t => !Schedule.isCopySite t)).map (Schedule.Step.initializeFinalWorkspace i)) := by
      exact List.mem_flatMap.mpr ⟨lane, hc _, List.mem_map.mpr
        ⟨s.val, by simp [workspace_not_copy p s], rfl⟩⟩
    simp [Schedule.nativeSchedule, Schedule.NativeSegments.steps, Schedule.nativeSegments,
      Initializer.step, hw]
  | scratch i =>
    simp [Schedule.nativeSchedule, Schedule.NativeSegments.steps, Schedule.nativeSegments,
      Initializer.step, hc]

/-- Resolve the arbitrary fixed-environment local initialization ket
to its exact supported replacement at an existing physical location.
Nonseed resolution uses positive code degree. -/
noncomputable def Initializer.location (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 1 ≤ d)
    (init : Initializer p e) (a : ZMod p → ℂ) : LocatedFault p α ha h₀ e :=
  match init with
  | .seed b j => seedInitializationLocation p α ha h₀ e b j a
  | .nonseed b s hs =>
    let w := nonseed_location p α ha h₀ e hd s hs a
    let loc := w.choose
    let K := w.choose_spec.choose
    match b with
    | .inl source => .sourcePreparation source loc K
    | .inr probe => .probePreparation probe loc K
  | .preliminaryCopy lane source =>
    .preliminaryCopy (preliminaryCopyInitialization p (lane, source) a)
  | .preliminaryWorkspace lane s => .preliminaryPredicate lane
      (preliminaryWorkspaceInitialization p (zeroLabelCode α h₀ d) s a)
  | .finalCopy lane source => .finalCopy (finalCopyInitialization p (lane, source) a)
  | .finalWorkspace lane s => .finalTail (.predicate lane
      (finalWorkspaceInitialization p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) s a))
  | .scratch i => .finalTail (.swap (swapScratchInitialization p i a))

end

end FTQCLean.AharonovBenOr.FactoryInitialization

/-!
## Individual workspace allocation in the two private compiler banks

The actual copy outputs occupy the raw source-labelled sites of
all lanes before workspace allocation. Each initializer adds one
noncopy site in the native lane-major order. Projection of the live
prefix to a lane gives the exact partial configuration for an idle
there, even when another lane is currently being initialized.
-/

section

open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryWorkspaceClock

open AddressedFaultSupport (eval)
open FactoryInitialization (FirstTouch WorkspaceSite workspace_blank)
open PreparedFactory
open ElementaryReplacement (coordinates)

variable {A J I R : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]

variable (p : ℕ) [Fact p.Prime]

local notation "LaneSite" => PrivateRejectionFlags.CompilerSite A p
local notation "Lane" => LaneSite → ZMod p
local notation "RawWord" => A → ZMod p

/-- The copy outputs are initially resident, including in lanes whose
compiler work has not begun to allocate. -/
noncomputable def copiedSites : Finset (J × LaneSite) :=
  Finset.univ.filter (fun s => Schedule.isCopySite s.2)

/-- The exact native compiler initializer order, before any arithmetic. -/
noncomputable def allocationOrder : List (J × LaneSite) :=
  (coordinates J).flatMap fun j =>
    ((Finset.univ : Finset LaneSite).toList.filter (fun s => !Schedule.isCopySite s)).map (j, ·)

omit [DecidableEq A] [DecidableEq J] in
/-- A workspace initializer visits each lane/site at most once. -/
theorem allocationOrder_nodup : (allocationOrder (J := J) (A := A) p).Nodup := by
  unfold allocationOrder
  refine List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩
  · exact ((Finset.nodup_toList _).filter _).map
      (fun _ _ h => congrArg Prod.snd h)
  · apply (Finset.nodup_toList (s := (Finset.univ : Finset J))).imp
    intro a b hab z ha hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, he⟩ := List.mem_map.mp hb
    exact hab (congrArg Prod.fst he).symm

omit [DecidableEq A] [DecidableEq J] in
/-- Workspace initialization excludes the physical raw copy sites
that already carry the copy outputs. -/
theorem allocationOrder_noncopy {s : J × LaneSite}
    (hs : s ∈ allocationOrder (J := J) (A := A) p) : Schedule.isCopySite s.2 = false := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
  simpa using (List.mem_filter.mp hq).2

omit [DecidableEq A] [DecidableEq J] in
/-- Every noncopy lane/site is allocated by the workspace list. -/
theorem mem_allocationOrder (s : J × LaneSite) :
    s ∈ allocationOrder (J := J) (A := A) p ↔ Schedule.isCopySite s.2 = false := by
  constructor
  · exact allocationOrder_noncopy p
  · intro h
    exact List.mem_flatMap.mpr ⟨s.1, by simp [coordinates],
      List.mem_map.mpr ⟨s.2, by simp [h], by cases s; rfl⟩⟩

abbrev Slot (J A : Type) [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] :=
  BankAllocationClock.Slot (copiedSites (J := J) (A := A) p) (allocationOrder p)

/-- Projection of the actual global live prefix to the specified lane. -/
noncomputable def Slot.laneLive (s : Slot p J A) (j : J) : Finset LaneSite :=
  Finset.univ.filter fun t => (j, t) ∈ BankAllocationClock.live (copiedSites p)
    (allocationOrder p) (s.tick.val + 1)

/-- Insert the already populated raw word into its source-labelled
sites and initialize the other sites in zero. -/
def laneInput : RawWord ↪ Lane where
  toFun := PrivateRejectionFlags.cleanLane p
  inj' := by
    intro x y h
    funext i
    exact congrFun h (.raw (some i))

private theorem lane_zero_off (s : Slot p J A) (j : J) (x : RawWord) (t : LaneSite)
    (h : t ∉ s.laneLive p j) : laneInput p x t = 0 := by
  have ht : ∀ a : A, t ≠ .raw (some a) := by
    intro a he
    apply h
    simp only [Slot.laneLive, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Finset.mem_union_left
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he]; rfl⟩
  exact workspace_blank p (⟨t, ht⟩ : WorkspaceSite A p) x

/-- Populate all raw lanes and use a global addressed workspace basis. -/
def bankInput : (J → RawWord) ↪ ((J × LaneSite) → ZMod p) where
  toFun x s := laneInput p (x s.1) s.2
  inj' := by
    intro x y h
    funext j a
    exact congrFun h (j, .raw (some a))

private theorem bankInput_zero_off (n : ℕ) (x : J → RawWord) (s : J × LaneSite)
    (hs : s ∉ BankAllocationClock.live (copiedSites p) (allocationOrder p) n) :
    bankInput p x s = 0 := by
  apply workspace_blank p ⟨s.2, ?_⟩ (x s.1)
  intro a ha
  apply hs
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ha]; rfl⟩)

/-- Curry the completed workspace into its physical compiler lanes. -/
def bankBasis : ((J × LaneSite) → ZMod p) ≃ (J → Lane) where
  toFun x j s := x (j, s)
  invFun x s := x s.1 s.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Wait on a held factor during the lane-major allocation of a compiler bank. -/
noncomputable def heldColumns {H : Type} [Fintype H] [DecidableEq H]
    (t : Fin (allocationOrder (J := J) (A := A) p).length) (E : Matrix H H ℂ) :
    Matrix (H × (J → Lane)) (H × (J → RawWord)) ℂ :=
  let l := BankAllocationClock.live (copiedSites (J := J) (A := A) p)
    (allocationOrder p) (t.val + 1)
  let M := Matrix.basisInclusion (bankBasis p).toEmbedding
  (BankAllocationClock.untouchedColumns l (bankInput p) (bankInput_zero_off p (t.val + 1))
    M E).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem heldColumns_split {H : Type} [Fintype H] [DecidableEq H]
    (t : Fin (allocationOrder (J := J) (A := A) p).length) (E : Matrix H H ℂ) :
    heldColumns p t E =
      E ⊗ₖ Matrix.basisInclusion ⟨fun b j => laneInput p (b j),
        fun _ _ h => funext fun j => (laneInput p).injective (congrFun h j)⟩ := by
  rw [heldColumns]
  dsimp only
  rw [BankAllocationClock.untouchedColumns_split, Matrix.basisInclusion_mul_basisInclusion]
  ext y x
  simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, Equiv.prodComm_apply, Prod.swap]
  exact mul_comm _ _

/-- After allocation, an arithmetic suffix can only affect the bank.
The allocation embedding carries the arbitrary held basis and populated raw lanes. -/
theorem heldColumns_push {H : Type} [Fintype H] [DecidableEq H]
    (t : Fin (allocationOrder (J := J) (A := A) p).length) (E : Matrix H H ℂ)
    (B : Matrix (J → Lane) (J → Lane) ℂ) (F : (H × (J → RawWord)) ↪ (H × (J → Lane)))
    (hF : ∀ x, F x = (x.1, fun j => laneInput p (x.2 j))) :
    ((1 : Matrix H H ℂ) ⊗ₖ B) * heldColumns p t E =
      (E ⊗ₖ (1 : Matrix (J → Lane) (J → Lane) ℂ)) *
        (((1 : Matrix H H ℂ) ⊗ₖ B) * Matrix.basisInclusion F) := by
  have h : Matrix.basisInclusion F =
      (1 : Matrix H H ℂ) ⊗ₖ Matrix.basisInclusion ⟨fun b j => laneInput p (b j),
        fun _ _ h => funext fun j => (laneInput p).injective (congrFun h j)⟩ := by
    ext ⟨y, b⟩ ⟨x, a⟩
    simp only [Matrix.basisInclusion, Matrix.submatrix_apply, Matrix.kronecker_apply,
      Matrix.one_apply, id_eq, hF, Prod.mk.injEq]
    change (if y = x ∧ b = (fun j => laneInput p (a j)) then (1 : ℂ) else 0) =
      (if y = x then 1 else 0) * (if b = (fun j => laneInput p (a j)) then 1 else 0)
    by_cases he : y = x <;> simp [he]
  rw [heldColumns_split, h, ← Matrix.mul_assoc]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The bank map at an individual workspace initializer, up to and
including the lane arithmetic. The affected lane uses a rectangular
prefix and suffix from its actual partial basis. The other lanes'
blank initializers compose to their ordinary allocation. -/
noncomputable def Slot.bankColumns (s : Slot p J A) (gs : List (FeedbackGate LaneSite p))
    (K : Matrix (ZMod p) (ZMod p) ℂ) : Matrix (J → Lane) (J → RawWord) ℂ :=
  let M := eval (gs.map FeedbackGate.addressed)
  Matrix.piKronecker fun j => if j = s.site.1 then
    BankAllocationClock.columns (s.laneLive p s.site.1) (laneInput p)
      (lane_zero_off p s s.site.1) ⟨s.site.2, by simp [Slot.laneLive, s.present]⟩ K M
    else M * Matrix.basisInclusion (laneInput p)

/-- The partial lane operator reaches the exact first touching
arithmetic gate. The bank entry compares arbitrary dirty raw inputs
and returns every physical lane including dirty output work. -/
theorem Slot.bank_resolve (s : Slot p J A) (gs : List (FeedbackGate LaneSite p))
    (hgs : ∃ g ∈ gs, s.site.2 ∈ g.addressed.ports) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : AddressedIdle.Replacement FeedbackGate.addressed gs,
      (s.site.2 ∈ r.gate.addressed.ports ∧ ∀ g ∈ r.before, s.site.2 ∉ g.addressed.ports) ∧
      ∀ (y : J → Lane) (x : J → RawWord),
      s.bankColumns p gs K y x = (Matrix.piKronecker fun j => if j = s.site.1 then r.run
        else eval (gs.map FeedbackGate.addressed)) y (fun j => laneInput p (x j)) := by
  let E := ManyBody.placeAt (X := fun _ : LaneSite => ZMod p) s.site.2 K
  have hs : E ∈ ManyBody.supportedOperators (fun _ : LaneSite => ZMod p) {s.site.2} :=
    ManyBody.placeAt_mem_supportedOperators _ _
  obtain ⟨t⟩ := FirstTouch.exists_of_mem p FeedbackGate.addressed gs s.site.2 hgs
  have hr := t.eval_prepend E hs
  let r : AddressedIdle.Replacement FeedbackGate.addressed gs :=
    ⟨t.before, t.gate, t.after, t.cut, t.gate.addressed.op * E,
      mul_mem t.gate.addressed.supported (ManyBody.supportedOperators_mono
        (Finset.singleton_subset_iff.mpr t.touches) hs)⟩
  refine ⟨r, ⟨t.touches, t.untouched⟩, fun y x => ?_⟩
  simp only [Slot.bankColumns, Matrix.piKronecker_apply]
  apply Finset.prod_congr rfl
  intro j _
  by_cases he : j = s.site.1
  · subst j
    simp only [ite_true]
    rw [BankAllocationClock.columns_apply, hr]
    rfl
  · simp only [he, ite_false, Matrix.mul_basisInclusion_apply]

abbrev Preliminary (I : Type) [Fintype I] [DecidableEq I] := Slot p I I

abbrev Final (I : Type) [Fintype I] [DecidableEq I] := Slot p I (Bool × I)

variable [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

local notation "W" => I → ZMod p
local notation "Held" => PrivateRejectionFlags.LiveData (Spectators R I p) I p
local notation "Copied" => Head R I p × PrivateRejectionFlags.Raw I p
local notation "TRef" => TailReference R I p
local notation "FinalRaw" => I → PairedReplacement.Probe I p
local notation "Input" => TailInput R I p
local notation "Output" => PairedReplacement.Output TRef I p

local instance : DecidableEq (Spectators R I p) := inferInstance
local instance : DecidableEq Held := inferInstance
local instance : DecidableEq (Head R I p) := inferInstance
local instance : DecidableEq Copied := inferInstance
local instance : Fintype (Spectators R I p) := inferInstance
local instance : Fintype Held := inferInstance
local instance : Fintype (Head R I p) := inferInstance
local instance : Fintype Copied := inferInstance
local instance : Fintype (PreBank I p) := inferInstance
local instance : Fintype (WithPreBank R I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance : DecidableEq (WithPreBank R I p) := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq Input := inferInstance
local instance : DecidableEq Output := inferInstance
local instance : DecidableEq (TailOutput R I p) := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype Input := inferInstance
local instance : Fintype Output := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

/-- The preliminary workspace allocates around the complete live head. -/
noncomputable def heldPreliminary (C : Set W)
    (t : Fin (allocationOrder (J := I) (A := I) p).length)
    (E : Matrix (Head R I p) (Head R I p) ℂ) : Matrix (WithPreBank R I p) (Head R I p) ℂ :=
  ((1 : Matrix (Head R I p) (Head R I p) ℂ) ⊗ₖ PrivateRejectionFlags.predicateBank p C) *
    (heldColumns p t E * PrivateRejectionFlags.copyColumns p Held)

theorem heldPreliminary_push (C : Set W)
    (t : Fin (allocationOrder (J := I) (A := I) p).length)
    (E : Matrix (Head R I p) (Head R I p) ℂ) :
    heldPreliminary p C t E =
      (E ⊗ₖ (1 : Matrix (PreBank I p) (PreBank I p) ℂ)) *
        PrivateRejectionFlags.prepare p Held C := by
  rw [heldPreliminary, ← Matrix.mul_assoc, heldColumns_push p t E
    (PrivateRejectionFlags.predicateBank p C) (PrivateRejectionFlags.allocateBank p) (fun _ => rfl)]
  rw [PrivateRejectionFlags.prepare, Matrix.mul_assoc]

section Paired

variable {X : Type} [Fintype X] [DecidableEq X]

local notation "In" => PairedReplacement.Input X I p
local notation "Out" => PairedReplacement.Output X I p

local instance : DecidableEq (PairedReplacement.Live X I p) := inferInstance
local instance : DecidableEq In := inferInstance
local instance : DecidableEq Out := inferInstance
local instance : Fintype (PairedReplacement.Live X I p) := inferInstance
local instance : Fintype In := inferInstance
local instance : Fintype Out := inferInstance

/-- The paired workspace allocates around its original input, including
the original probe and the entire retained preliminary bank. -/
noncomputable def heldPaired (C D : Set W)
    (t : Fin (allocationOrder (J := I) (A := Bool × I) p).length)
    (E : Matrix In In ℂ) : Matrix Out In ℂ :=
  ((1 : Matrix In In ℂ) ⊗ₖ PairedReplacement.predicateBank p C D) *
    (heldColumns p t E * PairedReplacement.copyColumns p X)

theorem heldPaired_push (C D : Set W)
    (t : Fin (allocationOrder (J := I) (A := Bool × I) p).length)
    (E : Matrix In In ℂ) :
    heldPaired p C D t E =
      (E ⊗ₖ (1 : Matrix (PairedReplacement.Bank I p) (PairedReplacement.Bank I p) ℂ)) *
        PairedReplacement.prepare p X C D := by
  rw [heldPaired, ← Matrix.mul_assoc, heldColumns_push p t E
    (PairedReplacement.predicateBank p C D) (PairedReplacement.allocateBank p) (fun _ => rfl)]
  rw [PairedReplacement.prepare, Matrix.mul_assoc]

end Paired

/-- Actual preliminary workspace columns before weighted coupling. -/
noncomputable def preliminaryColumns (s : Preliminary p I) (C : Set W)
    (K : Matrix (ZMod p) (ZMod p) ℂ) : Matrix (WithPreBank R I p) Copied ℂ :=
  (1 : Matrix (Head R I p) (Head R I p) ℂ) ⊗ₖ
    s.bankColumns p (PrivateRejectionFlags.laneSchedule p C) K

/-- The preliminary compiler with dirty input raw lanes agrees with its
original allocation followed by one supported arithmetic replacement. -/
theorem preliminaryColumns_resolve [Nonempty I] (s : Preliminary p I) (C : Set W)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : PredicateLocation p C, preliminaryColumns (R := R) p s C K =
      FactoryPreliminaryChronology.compileAfterCopy p
        (onePredicateLane p C s.site.1
          (predicateLocationMatrix p r.before r.after r.replacement)) := by
  obtain ⟨t, _, ht⟩ := Slot.bank_resolve (A := I) (J := I) p s
    (PrivateRejectionFlags.laneSchedule p C)
    (FeedbackCircuit.tableSchedule_touches (PrivateRejectionFlags.predicateOffset p C) _) K
  let r : PredicateLocation p C := ⟨t.before, t.gate, t.after, t.cut, t.op, t.supported⟩
  refine ⟨r, ?_⟩
  ext y x
  rw [preliminaryColumns, FactoryPreliminaryChronology.compileAfterCopy,
    Matrix.mul_basisInclusion_apply, Matrix.kronecker_apply, Matrix.kronecker_apply]
  exact congrArg (fun z => (1 : Matrix (Head R I p) (Head R I p) ℂ) y.1 x.1 * z) (ht y.2 x.2)

/-- Final paired-workspace columns before the original scratch and selection. -/
noncomputable def finalColumns (s : Final p I) (C D : Set W) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix Output (Input × FinalRaw) ℂ :=
  (1 : Matrix Input Input ℂ) ⊗ₖ s.bankColumns p (PairedReplacement.laneSchedule p C D) K

/-- The paired predicate, including arbitrary raw inputs, shares the
same exact one-location resolution as the preliminary compiler. -/
theorem finalColumns_resolve [Nonempty I] (s : Final p I) (C D : Set W)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : FinalFactoryFault.PredicateCut p C D, finalColumns (R := R) p s C D K =
      ((1 : Matrix Input Input ℂ) ⊗ₖ FinalFactoryFault.predicateWithFault p C D s.site.1 r) *
        Matrix.basisInclusion (PairedReplacement.allocateBank p) := by
  obtain ⟨t, _, ht⟩ := Slot.bank_resolve (A := Bool × I) (J := I) p s
    (PairedReplacement.laneSchedule p C D)
    (FeedbackCircuit.tableSchedule_touches (PairedReplacement.predicateOffset p C D) _) K
  let r : FinalFactoryFault.PredicateCut p C D :=
    ⟨t.before, t.gate, t.after, t.cut, t.op, t.supported⟩
  refine ⟨r, ?_⟩
  ext y x
  rw [finalColumns, Matrix.mul_basisInclusion_apply, Matrix.kronecker_apply, Matrix.kronecker_apply]
  exact congrArg (fun z => (1 : Matrix Input Input ℂ) y.1 x.1 * z) (ht y.2 x.2)

/-- Full preliminary branch with a wait during one workspace initializer. -/
noncomputable def preliminaryBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Preliminary p I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  FactoryPreliminaryChronology.finish p α ha h₀ e
    (preliminaryColumns p s (zeroLabelCode α h₀ d) K * PrivateRejectionFlags.copyColumns p Held) f

/-- One native lane replacement represents the wait for all paired
reports, with the actual preliminary bank kept for coherent control. -/
theorem preliminaryBranch_resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Preliminary p I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : PredicateLocation p (zeroLabelCode α h₀ d : Set W), ∀ f : W,
      preliminaryBranch (R := R) p α ha h₀ e s K f =
      (LocatedFault.preliminaryPredicate (α := α) (ha := ha) (h₀ := h₀) (e := e) s.site.1 r).branch
        p f := by
  obtain ⟨r, hr⟩ := preliminaryColumns_resolve (R := R) p s (zeroLabelCode α h₀ d) K
  exact ⟨r, fun f => congrArg (fun B => FactoryPreliminaryChronology.finish p α ha h₀ e
    (B * PrivateRejectionFlags.copyColumns p Held) f) hr⟩

/-- Full final branch, with the original private predicate output,
scratch allocation, elementary selection, and flag readout. -/
noncomputable def finalBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Final p I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  let C := (zeroLabelCode α h₀ d : Set W)
  let D := (reedSolomon α (2 * d + 1) : Set W)
  FinalFactoryFault.predicateBranchWithColumns p
    (finalColumns p s C D K * PairedReplacement.copyColumns p TRef) f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- A single gate replacement accounts for the same physical output
branch for every report without cleaning any generated lane. -/
theorem finalBranch_resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Final p I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : FinalFactoryFault.PredicateCut p (zeroLabelCode α h₀ d : Set W)
        (reedSolomon α (2 * d + 1) : Set W), ∀ f : W,
      finalBranch (R := R) p α ha h₀ e s K f =
        FinalFactoryFault.factoryBranch p α ha h₀ e (.predicate s.site.1 r) f := by
  obtain ⟨r, hr⟩ := finalColumns_resolve (R := R) p s (zeroLabelCode α h₀ d)
    (reedSolomon α (2 * d + 1)) K
  refine ⟨r, fun f => ?_⟩
  dsimp only [finalBranch, FinalFactoryFault.factoryBranch]
  rw [hr, FinalFactoryFault.predicateBranchWithColumns_bank,
    FinalFactoryFault.branch_predicate_eq_program]

end FTQCLean.AharonovBenOr.FactoryWorkspaceClock

end

end
