/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.InitializationCut
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SingleFault

/-!
# Faulty initialization of the private copy banks

Each resident copy wire first meets the SUM for its own labelled visit.
The initialized columns include all source and resident raw outputs.
-/

open Matrix
namespace FTQCLean.AharonovBenOr.FactoryInitialization

open AddressedFaultSupport (eval)
open RepeatedExtraction (Basis Site wordBasis addressedExtraction extractionGate faultColumns)
open PreparedFactory

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (p : ℕ) [Fact p.Prime]

/-- Port assignment for the concrete visits in a broadcast list. -/
abbrev copyGate (v : J × I) : DitGate (Site I J) p :=
  (extractionGate (p := p) v).addressed

/-- The copy at a resident wire's own visit is the unique gate that
touches that resident wire, although its source port can have other uses. -/
theorem copyGate_touches (v w : J × I) :
    (some v.1, v.2) ∈ (copyGate p w).ports ↔ v = w := by
  rcases v with ⟨j, i⟩
  rcases w with ⟨k, l⟩
  simp [copyGate, extractionGate, FeedbackGate.addressed, FeedbackGate.ports]

/-- The labelled visit gives a chronological cut with no earlier use
of the resident wire. -/
noncomputable def copyFirstTouch (visits : List (J × I)) (v : J × I) (hv : v ∈ visits) :
    FirstTouch p (copyGate p) visits (some v.1, v.2) :=
  Classical.choice (FirstTouch.exists_of_mem p (copyGate p) visits _
    ⟨v, hv, (copyGate_touches p v v).mpr rfl⟩)

/-- Actual copy columns obtained by putting the supplied ket on one
fresh resident wire and zero on all other copy wires. The source is
arbitrary, so the equality also applies under a reference lift. -/
noncomputable def initializedCopyColumns (visits : List (J × I)) (v : J × I)
    (a : ZMod p → ℂ) : Matrix (Word I p × (J → Word I p)) (Word I p) ℂ :=
  let U : Op (Site I J) p := eval (addressedExtraction visits) * inputOp p (some v.1, v.2) a
  Matrix.of fun y x => U (wordBasis.symm y) (wordBasis.symm (x, 0))

/-- These are the full native faulty copy columns on the dirty input,
including every generated word after the entire scheduled broadcast. -/
theorem initializedCopyColumns_eq (visits : List (J × I)) (v : J × I)
    (a : ZMod p → ℂ) (f : FirstTouch p (copyGate p) visits (some v.1, v.2)) :
    initializedCopyColumns p visits v a = faultColumns f.before f.after (f.replacement a) := by
  ext y x
  simp only [initializedCopyColumns, faultColumns, Matrix.of_apply, addressedExtraction,
    RepeatedExtraction.extractionSchedule, List.map_map, Function.comp_def]
  exact congrArg (fun M : Op (Site I J) p => M (wordBasis.symm y) (wordBasis.symm (x, 0)))
    (f.eval_replacement a)

/-- The same preliminary cut consumed by the full factory branch,
with the original copy and predicate bank outputs retained. -/
noncomputable def preliminaryCopyInitialization (v : I × I) (a : ZMod p → ℂ) :
    PreliminaryCopyCut (I := I) p :=
  let f := copyFirstTouch p (PrivateRejectionFlags.visits I) v (PrivateRejectionFlags.visits_all v)
  ⟨f.before, f.gate, f.after, f.cut, f.replacement a, f.replacement_supported a⟩

/-- The same final paired cut consumed by the whole factory branch. -/
noncomputable def finalCopyInitialization (v : I × (Bool × I)) (a : ZMod p → ℂ) :
    FinalFactoryFault.CopyCut (I := I) p :=
  let f := copyFirstTouch p (PairedReplacement.visits I) v (by simp [PairedReplacement.visits])
  ⟨f.before, f.gate, f.after, f.cut, f.replacement a, f.replacement_supported a⟩

theorem preliminaryCopyInitialization_eq (v : I × I) (a : ZMod p → ℂ) :
    let f := preliminaryCopyInitialization p v a
    initializedCopyColumns p (PrivateRejectionFlags.visits I) v a =
      faultColumns f.before f.after f.replacement :=
  initializedCopyColumns_eq p _ _ _ _

theorem finalCopyInitialization_eq (v : I × (Bool × I)) (a : ZMod p → ℂ) :
    let f := finalCopyInitialization p v a
    initializedCopyColumns p (PairedReplacement.visits I) v a =
      faultColumns f.before f.after f.replacement :=
  initializedCopyColumns_eq p _ _ _ _

/-- The same equality for the actual preliminary factory columns
with an arbitrary live reference. The generated raw bank is retained. -/
theorem preliminaryCopyInitialization_withReference {R : Type} [DecidableEq R]
    (v : I × I) (a : ZMod p → ℂ) (y : PrivateRejectionFlags.Input R I p ×
      PrivateRejectionFlags.Raw I p) (x : PrivateRejectionFlags.Input R I p) :
    let f := preliminaryCopyInitialization p v a
    (1 : Matrix R R ℂ) y.1.1 x.1 *
      initializedCopyColumns p (PrivateRejectionFlags.visits I) v a (y.1.2, y.2) x.2 =
      PrivateRejectionFlags.replacementColumns p R f.before f.after f.replacement y x := by
  rw [preliminaryCopyInitialization_eq]
  rfl

/-- The final factory lift also retains the arbitrary reference and all
raw words from the copy columns with the initialized target. -/
theorem finalCopyInitialization_withReference {R : Type} [DecidableEq R]
    (v : I × (Bool × I)) (a : ZMod p → ℂ)
    (y : PairedReplacement.Input R I p × (I → PairedReplacement.Probe I p))
    (x : PairedReplacement.Input R I p) :
    (1 : Matrix (PairedReplacement.Live R I p) (PairedReplacement.Live R I p) ℂ) y.1.1 x.1 *
      initializedCopyColumns p (PairedReplacement.visits I) v a (y.1.2, y.2) x.2 =
      FinalFactoryFault.copyColumnsWithFault p (finalCopyInitialization p v a) y x := by
  rw [finalCopyInitialization_eq]
  rfl

end FTQCLean.AharonovBenOr.FactoryInitialization
