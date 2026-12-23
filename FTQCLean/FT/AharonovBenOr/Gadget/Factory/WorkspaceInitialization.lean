/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.InitializationCut
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.FinalFault

/-!
# Initialized workspace of the two private compiler banks

The raw copies are already live at workspace allocation. A workspace
site excludes those wires. A local input ket on one such blank site
changes the physical evaluation of just that resident compiler lane.
-/

open Matrix
namespace FTQCLean.AharonovBenOr.FactoryInitialization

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

end FTQCLean.AharonovBenOr.FactoryInitialization
