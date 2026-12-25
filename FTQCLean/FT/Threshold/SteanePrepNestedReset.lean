/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteanePrepNested

/-! # Seven lower reset instruments followed by the outer CNOT encoder

Each lower candidate occupies fixed wires. All seven raw verifier records
are returned. A rejected batch has an explicit failure flag and retains
its actual output. The fixed outer schedule runs on either flag. -/

open Matrix Finset QuantumCircuit Steane713.Syndrome Steane713.Ancilla.FactoryHistory

namespace Steane713.Ancilla.Preparation.Nested

abbrev Batch := Wire → Seed
abbrev Old := Wire → Joint
abbrev Path (v : Batch) := ∀ j, (instrument (axis j) (v j)).Index

noncomputable def resetRows (v : Batch) (p : Path v) : Matrix Words Old ℂ :=
  piKronecker fun j => (instrument (axis j) (v j)).kraus KrausGate.ev (p j)

noncomputable def old (v : Batch) (p : Path v) : Old :=
  fun j => (records (axis j) (v j) (p j)).1

noncomputable def reports (v : Batch) (p : Path v) : Words :=
  fun j => (records (axis j) (v j) (p j)).2

noncomputable def amplitude (v : Batch) (m : Words) := ∏ j, weight (v j).history (m j)

def accepted (m : Words) : Bool := (List.finRange 7).all fun j => accepts (m j)

theorem actual_flag {v : Batch} {m : Words} (nz : amplitude v m ≠ 0) :
    accepted m = accepted (fun j => (verifierFrame (v j).history).x) := by
  have eq (j : Wire) : accepts (m j) = accepts (verifierFrame (v j).history).x :=
    actual_accept ((prod_ne_zero_iff.mp (show (∏ k, weight (v k).history (m k)) ≠ 0 from nz))
      j (mem_univ _))
  simp only [accepted,eq]

private theorem outer_smul (c : ℂ) (v : Vector) : outer (c • v) = c • outer v := by
  have all (gs : List (Wire × Wire)) (z : Vector) :
      gs.foldl (fun w g => step g w) (c • z) = c • gs.foldl (fun w g => step g w) z := by
    induction gs generalizing z with
    | nil => rfl
    | cons g tail ih => exact ih (step g z)
  exact all _ v

/-- The original phases, raw records and surviving frames of every lower
history, with no success, independence or product-input premise. -/
theorem branch (v : Batch) (p : Path v) (d : Old → ℂ) :
    outer (resetRows v p *ᵥ d) = (d (old v p) * amplitude v (reports v p)) •
      outer (fun u => ∏ j, act (frame (axis j) (v j)) (ideal (axis j)) (u j)) := by
  rw [← outer_smul]
  apply congrArg outer
  funext u
  have row (x : Old) : resetRows v p u x = if x = old v p then amplitude v (reports v p) *
      (∏ j, act (frame (axis j) (v j)) (ideal (axis j)) (u j)) else 0 := by
    simp only [resetRows,piKronecker_apply,instrument_entry,Fintype.prod_ite_zero,prod_mul_distrib]
    simp only [funext_iff (f := x) (g := old v p),old,amplitude,reports]
  simp [mulVec,dotProduct,row,mul_comm,mul_assoc]

def clean : Seed := ⟨0,1⟩

theorem clean_frame (a : Axis) : frame a clean = 1 := by cases a <;> decide +kernel

/-- In the absence of lower faults the fixed native paths prepare an actual
49-qubit encoded zero. An entangled reference retains the discarded-input
amplitude on each branch. -/
theorem clean_twice (p : Path fun _ => clean) (d : Old → ℂ) :
    outer (resetRows (fun _ => clean) p *ᵥ d) =
      (d (old _ p) * amplitude (fun _ => clean) (reports _ p)) •
        BareRead.Nested.encodeTwice.col 0 := by
  rw [branch]
  simp only [clean_frame,act,map_one,one_mulVec,twice_zero]

/-- Lower attempts run in parallel. Each of the nine outer layers uses
seven pair gates and thirty-five spectator idles. -/
def outerPair (k : Fin 9) : Wire × Wire := encoderGates[k.val]'(by simp [encoderGates])

abbrev OuterSite := (Fin 9 × Wire) ⊕
  (Σ k : Fin 9, {j : Wire // j ≠ (outerPair k).1 ∧ j ≠ (outerPair k).2} × Wire)

theorem resource_count : Fintype.card (Wire × Site) = 1736 ∧
    Fintype.card OuterSite = 378 ∧ 20 + encoderGates.length = 29 := by
  refine ⟨?_,by decide +kernel,rfl⟩
  rw [Fintype.card_prod,site_count]
  decide

end Steane713.Ancilla.Preparation.Nested
