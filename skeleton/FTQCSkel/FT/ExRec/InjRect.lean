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

/-- **The relabelling of an injection by the bit it finds**: a location equal to the injection
on `q` has, for every bit `x`, an outcome whose gate is `|A⟩⟨x|` on `q` and whose memory update
is that of any other outcome. -/
theorem exists_inj_label {q : Q} :
    ∀ b : QK Q, b = .inj q → ∃ e : F2 → b.op.O, ∀ (m : Q → F2) (x : F2),
      b.op.gate m (e x) = place1 q (ketAbra x) ∧ ∀ o, b.op.upd m (e x) = b.op.upd m o
  | _, rfl => ⟨id, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩

/-- The gate of an injection does not depend on the memory. -/
theorem gate_inj_const {X : Type} [Fintype X] [DecidableEq X] {x : X} :
    ∀ b : QK X, b = .inj x → ∀ m m' : X → F2, b.op.gate m = b.op.gate m'
  | _, rfl, _, _ => rfl

set_option synthInstance.maxSize 256 in
open CMCircuitRelabel in
/-- **A correct good rectangle from Kraus-level correctness with relabelled outcomes**, at one
realization: if every Kraus operator of the decoded rectangle of `j` acts on the inputs passing
the leading-EC filters as the ideal Kraus operator of some outcome (with the memory update of the
rectangle's outcome) times a syndrome operator, the rectangle of `j` is a correct good
rectangle. -/
theorem exists_goodLoc_of_kraus {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb)
    {F' : Finset (Fin (A.nc + 2))}
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') (j : Fin (n + 2))
    (lab' : (A.decRect e₀ r (A.procCut F')).P j → A.circuit.O j)
    (hlab : ∀ d p, A.circuit.upd j d (lab' p) =
      A.circuit.upd j d ((A.decRect e₀ r (A.procCut F')).lab j p))
    (hK : ∀ d p, ∃ Aop : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      (A.decRect e₀ r (A.procCut F')).op j d p *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
        A.circuit.gate j d (lab' p) ⊗ₖ Aop) :
    ∃ G : CMCircuit.GoodLoc (A.decRect e₀ r (A.procCut F')) j,
      G.Pf = (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j) := by
  choose Aop hAop using hK
  refine ⟨goodLoc_of_relab (A.decRect e₀ r (A.procCut F')) j lab' hlab
    (CMCircuit.goodLoc_ofKraus (R := relab (A.decRect e₀ r (A.procCut F')) j lab') (j := j)
    (P := (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) (A := Aop) A.gateLocal
    ((cB Eb e₀).gFilt_isHermitian _ _) ((cB Eb e₀).gFilt_mul_self _ _)
    (Matrix.isSupportedOn_piKron_ite _ _) fun m p => ?_), rfl⟩
  erw [hAop m p, relab_lab]

/-- **Theorem 14.1 for the tower with injections**: every location outside `badSetI` has a
correct rectangle. -/
theorem rectsOKI : A.RectsOKI := by
  intro Eb _ _ e₀ F' r j hj
  have hj' : j ∉ A.badSet F' := fun h => hj (Finset.mem_union_left _ h)
  cases hk : A.kind j with
  | prep q => exact A.rectsOKAt_prep j ⟨q, hk⟩ Eb e₀ F' r hj'
  | measZ q => exact A.rectsOKAt_measZ j ⟨q, hk⟩ Eb e₀ F' r hj'
  | measX q => exact A.rectsOKAt_measX j ⟨q, hk⟩ Eb e₀ F' r hj'
  | had q => exact A.rectsOKAt_of_isUnitary (by rw [hk]; trivial) Eb e₀ F' r hj'
  | cx q q' => exact A.rectsOKAt_of_isUnitary (by rw [hk]; trivial) Eb e₀ F' r hj'
  | pauli q f => exact A.rectsOKAt_of_isUnitary (by rw [hk]; trivial) Eb e₀ F' r hj'
  | phase q f => exact A.rectsOKAt_of_isUnitary (by rw [hk]; trivial) Eb e₀ F' r hj'
  | inj q =>
    obtain ⟨e, he⟩ := exists_inj_label (A.kind j) hk
    choose x A' hA' using fun p => A.rect_inj r e₀ hj hk 0 p
    refine A.exists_goodLoc_of_kraus e₀ r j (fun p => e (x p)) (fun d p => (he d (x p)).2 _)
      fun d p => ⟨A' p, ?_⟩
    change _ = (A.kind j).op.gate d (e (x p)) ⊗ₖ A' p
    rw [(he d (x p)).1, congrFun ((A.decRect e₀ r (A.procCut F')).congr j d 0
      (gate_inj_const _ hk d 0)) p]
    exact hA' p

end QSpec

end MemTower

end HilbertMB
