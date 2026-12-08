/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneFactoryPhysicalSlots

/-! # Scheduled three-round EC with arbitrary signed Pauli factory histories -/

open Matrix Finset ExRecWiring Steane713.Syndrome Steane713.Syndrome.Wiring
open Steane713.Syndrome.Layout Steane713.Syndrome.Layout.ThreeRound
open Steane713.Syndrome.HadamardRect Steane713.Syndrome.PauliHistory
open Steane713.Syndrome.WaitHistory

namespace Steane713.Ancilla.FactoryHistory

abbrev Six := Position → Axis → HalfHistory

def compileEC (h : Six) : EC := fun p a => (h p a).check a

noncomputable def nativeRound (h : Axis → HalfHistory) (r : RoundRaw) (x : Ket) :=
  (h .phase).run .phase r.2 ((h .bit).run .bit r.1 x)

/-- Execute all twelve native factory circuits in the order in which their
banks are used. The final frame comes from the three actual reported rounds. -/
noncomputable def nativeEC (h : Six) (r : ECRaw) (x : Ket) :=
  frame (chosen (roundLog r.1) (roundLog r.2.1) (roundLog r.2.2))
    (nativeRound (h .last) r.2.2 (nativeRound (h .middle) r.2.1 (nativeRound (h .first) r.1 x)))

theorem ec_eq (h : Six) (r : ECRaw) (x : Ket) : nativeEC h r x = (compileEC h).branch r x := by
  simp only [nativeEC, nativeRound, HalfHistory.run_eq, EC.branch, Round.branch, compileEC,
    LinearMap.comp_apply]

theorem ec_transfer (h : Six) (r : ECRaw) (P : Pauli Wire) {x : Ket} (hx : x ∈ code.codeSpace) :
    nativeEC h r (act P x) = (compileEC h).amp P r • act ((compileEC h).out P) x := by
  rw [ec_eq, EC.transfer _ _ _ hx]

theorem ec_mass (h : Six) (P : Pauli Wire) : ∑ r, Complex.normSq ((compileEC h).amp P r) = 1 :=
  (compileEC h).mass P

/-- Algebraic input to the existing fixed-transcript program. Physical addresses
and their flag law come from `LayoutHistory.path`, before this translation. -/
def LayoutHistory.compile {E : Type*} {n : Nat} (h : LayoutHistory E n) :
    WaitHistory.History E n := ⟨h.gates,fun e => compileEC (h.ec e)⟩

variable {E I : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (s : Schedule E n) (l : Resident s)

/-- Joint mass of every complete program transcript, using the same physical
flag set throughout the existing H/CNOT fixed-transcript transfer. -/
noncomputable def recordMass (h : LayoutHistory E n) (extra : Finset (Wiring.Site E n)) : ℝ :=
  let v := WaitHistory.assembly s l h.compile
  let own := ownsOutput s l (h.path ∪ extra)
  ∑ r : WaitHistory.records v n le_rfl, Complex.normSq (amplitude v own n le_rfl r)

theorem record_mass (h : LayoutHistory E n) (extra : Finset (Wiring.Site E n)) :
    recordMass s l h extra = 1 := amplitude_mass _ _ _ _

/-- Summing the actual histories and all native factory/extraction records
preserves their preassigned stochastic weights and the disjoint-pair rate.
Logical correctness at every unflagged site is a separate obligation. -/
theorem recorded_rate [Fintype I] (h : I → LayoutHistory E n)
    (extra : I → Finset (Wiring.Site E n)) (w : I → ℝ) {q : ℝ}
    (noise : IsLocalStochastic (pathLaw h extra w) (fun _ => q)) (T : Finset (Fin n)) :
    ∑ i with T ⊆ bad s.wire ((h i).path ∪ extra i), w i * recordMass s l (h i) (extra i) ≤
      ∏ i ∈ T, ((4152 * ((s.ports i).arity + (s.kept T i).card) + 7).choose 2 : ℝ) * q ^ 2 := by
  simpa only [record_mass, mul_one] using original_rate s h extra w noise T

end Steane713.Ancilla.FactoryHistory
