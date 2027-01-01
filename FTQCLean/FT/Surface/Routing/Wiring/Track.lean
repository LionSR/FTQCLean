/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Parts

/-!
# A physical wire occupying a consecutive interval

A path of length L + 1 has L links. Its initial input and last
output can be connected exactly once. This also handles
one-location wires, including a measured or discarded qubit.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace Wiring

variable {A : Type} {d : ℕ}

def chain (d : ℕ) : Matching (Fin (d + 1)) :=
  Matching.pair ⟨Fin.castSucc, Fin.castSucc_injective _⟩ ⟨Fin.succ, Fin.succ_injective _⟩

namespace chain

theorem step (i : Fin d) : (chain d).edge i.castSucc i.succ := ⟨i, rfl, rfl⟩

theorem first (d : ℕ) : (chain d).source 0 := by
  rintro _ ⟨i, _, e⟩
  exact Fin.succ_ne_zero i e

theorem last (d : ℕ) : (chain d).sink (Fin.last d) := by
  rintro _ ⟨i, e, _⟩
  exact i.isLt.ne (congrArg Fin.val e)

theorem timed (d s : ℕ) {t : Fin (d + 1) → ℕ} (h : ∀ i, t i = s + i.val) :
    (chain d).timed t := by
  rintro _ _ ⟨i, rfl, rfl⟩
  change t i.succ = t i.castSucc + 1
  rw [h, h, Fin.val_castSucc, Fin.val_succ, add_assoc]

theorem real (d : ℕ) (i : Fin (d + 1)) :
    ((chain d).source i ↔ i = 0) ∧ ((chain d).sink i ↔ i = Fin.last d) := by
  constructor
  · refine ⟨?_, fun e => e.symm ▸ first _⟩
    cases i using Fin.cases with
    | zero => exact fun _ => rfl
    | succ i => exact fun h => (h _ (step i)).elim
  refine ⟨?_, fun e => e.symm ▸ last _⟩
  cases i using Fin.lastCases with
  | last => exact fun _ => rfl
  | cast i => exact fun h => (h _ (step i)).elim

end chain

def track (f : Fin (d + 1) ↪ A) : Part A :=
  ⟨Fin (d + 1), f, chain d⟩

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
