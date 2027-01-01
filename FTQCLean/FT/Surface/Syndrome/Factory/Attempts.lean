/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Factory.Distill
import FTQCLean.FT.Surface.Syndrome.Factory.Standby
import FTQCLean.FT.Surface.Syndrome.Factory.Seed

/-!
# Actual draws for all candidates and all levels

Every candidate waits for its children using the reserved standby
regions. A failed release erases the candidate output. Recursive calls
supply the existing reset patch on a rejected child tree. Rejection at
the root remains explicit. The weight and status of every private record
agree with the existing distribution before averaging over noise.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Physical

open LatticeSurgery.Seam.Parallel.Memory.Extraction
open SurfaceUniversal PatchRegister

variable {m K : ℕ}

noncomputable def check (D : Panel m) (s : QRM15Point → Option (Patch m)) :=
  (candidate D (fun u => (s u).getD (resetZero m))).map fun q =>
    if ∀ u, s u ≠ none then q else none

theorem check_eq (D : Panel m) : check D = Hold.check (ports D) := by
  funext s
  rw [check, Hold.check, candidate_eq]

noncomputable def prepare (D : Panel m) (C : QRM15Point → Register.Factory.Draw (Patch m))
    (u : QRM15Point) :=
  (C u).bind (release D u)

theorem prepare_eq (D : Panel m) (C : QRM15Point → Register.Factory.Draw (Patch m)) :
    prepare D C = Hold.prepare (ports D) C := by
  funext u
  rw [prepare, Hold.prepare]
  exact congrArg (C u).bind (funext (release_eq D u))

noncomputable def attempt (D : Panel m) (C : QRM15Point → Register.Factory.Draw (Patch m)) :=
  (Register.Factory.Draw.all (prepare D C)).bind (check D)

theorem attempt_eq (D : Panel m) (C : QRM15Point → Register.Factory.Draw (Patch m)) :
    attempt D C = Factory.attempt (ports D) C := by
  rw [attempt, prepare_eq, check_eq, Factory.attempt]

noncomputable def supply : (r : ℕ) → TreeDraw K r → Register.Factory.Draw (Patch (K + 1))
  | 0, s => (testedSeed s).map fun a => a.getD (resetZero (K + 1))
  | r + 1, s => (Register.Factory.Draw.all fun c =>
      attempt (fun j => s.part (panel c j))
        (fun u => supply r (s.part (Layout.child 24 K r c u)))).map Factory.first

theorem supply_eq (r : ℕ) (s : TreeDraw K r) : supply r s = Memory.Extraction.supply r s := by
  induction r with
  | zero =>
    rw [supply, Memory.Extraction.supply]
    exact congrArg (fun Q : Register.Factory.Draw (Option (Patch (K + 1))) =>
      Q.map fun a => a.getD (resetZero (K + 1))) (tested_eq s)
  | succ r ih =>
    rw [supply, Memory.Extraction.supply, retry]
    simp only [attempt_eq, ih]
    rfl

noncomputable def report : (r : ℕ) → TreeDraw K r → Register.Factory.Draw (Option (Patch (K + 1)))
  | 0, s => testedSeed s
  | r + 1, s => (Register.Factory.Draw.all fun c =>
      attempt (fun j => s.part (panel c j))
        (fun u => supply r (s.part (Layout.child 24 K r c u)))).map selected

theorem report_eq (r : ℕ) (s : TreeDraw K r) : report r s = Memory.Extraction.report r s := by
  cases r with
  | zero => rw [report, Memory.Extraction.report]; exact tested_eq s
  | succ r =>
    rw [report, Memory.Extraction.report]
    simp only [attempt_eq, supply_eq]
    rfl

end LatticeSurgery.Seam.Parallel.Register.Factory.Physical
