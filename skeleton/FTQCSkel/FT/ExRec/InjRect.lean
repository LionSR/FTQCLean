/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCLean.FT.ExRec.HilbertMemoryThreshold
import FTQCSkel.FT.ExRec.FragileLevel

/-!
# The rectangle of a magic-state injection in the tower of Steane compilations

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.5 (a magic state
is produced by a gadget that is not fault tolerant) with Section 14.3 (Procedure 14.1,
Theorem 14.1 for the good rectangles) and Theorem 10.4.

The injection of the memory model is compiled to a 21-location encoder followed by error
correction. Its encoder locations are fragile: one fault there makes the injection bad. With
no fault in the encoder and at most one fault in the extended rectangle, the decoded rectangle
is the ideal injection.

**Scope restriction:** Steane code, `t = 1`, the memory model of the Clifford chain
(block-local CP faults seeing the selected gate, noiseless classical memory).

## Main declarations

* `HilbertMB.MemTower.QSpec.fragSites`, `injKind`, `badSetI`: the fragile locations, the two
  kinds of locations, the bad locations with injections.
* `HilbertMB.MemTower.QSpec.rect_inj`, `rectsOKI`: the good rectangles, injections included.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)

instance (a : QK Q) : Decidable a.IsInj := by
  cases a <;> simp only [QK.IsInj] <;> infer_instance

/-- The fragile gadget locations: the `21` encoder locations of an injection. -/
def fragSites (j : Fin (n + 2)) : Finset (Fin 459) :=
  if (A.kind j).IsInj then univ.filter fun a => a.val < 21 else ∅

/-- The kind of a location for the two rates: `true` for an injection. -/
def injKind (j : Fin (n + 2)) : Bool := decide (A.kind j).IsInj

/-- The bad locations with injections: those of Procedure 14.1, and the injections with a
faulty encoder location. -/
noncomputable def badSetI (F' : Finset (Fin (A.nc + 2))) : Finset (Fin (n + 2)) :=
  A.badSet F' ∪ fragBad A.siteE A.fragSites F'

/-- The correctness of the good rectangles, injections included. -/
def RectsOKI : Prop :=
  ∀ (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb) (F' : Finset (Fin (A.nc + 2)))
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') (j : Fin (n + 2)),
    j ∉ A.badSetI F' → ∃ G : CMCircuit.GoodLoc (A.decRect e₀ r (A.procCut F')) j,
      G.Pf = (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)

-- SKEL unit=g10.cp_inj_rect size=L route=see the unit file: injGad_eq, then the pattern of
-- rank_one_prep in HilbertMemoryRectsPrep with the exact encoder output
set_option synthInstance.maxSize 256 in
/-- **The rectangle of an injection** without encoder fault and with at most one fault in its
extended rectangle: decoded, it is the ideal injection on the simulated qubit. -/
theorem rect_inj {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') (e₀ : EM Eb)
    {j : Fin (n + 2)} (hj : j ∉ A.badSetI F') {q : Q} (hk : A.kind j = .inj q) (d : Q → F2)
    (p : (A.decRect e₀ r (A.procCut F')).P j) :
    ∃ (x : F2) (A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ),
      (A.decRect e₀ r (A.procCut F')).op j d p *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
        place1 q (ketAbra x) ⊗ₖ A' := by
  sorry

-- SKEL unit=g10.cp_inj_rect size=M route=cases on A.kind j: the rectsOKAt_* of the Clifford
-- chain and rectsOKAt_phase for the other kinds (j ∉ badSet), rect_inj for an injection
/-- **Theorem 14.1 for the tower with injections**: every location outside `badSetI` has a
correct rectangle. -/
theorem rectsOKI : A.RectsOKI := by
  sorry

end QSpec

end MemTower

end HilbertMB
