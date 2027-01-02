/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.LayerLocations
import FTQCLean.Clifford.Matrix.GateMatrices
import FTQCLean.Quantum.Code.ErasureRecovery
import QICLean.Circuit.Core.Channel
import QICLean.Circuit.Core.Parallel

/-!
# Scheduled erasure recovery for the four-qubit CSS code

The known erased qubit is site three. From the other three sites compute
the two logical coordinates and one auxiliary coordinate using four single
CNOT layers. The auxiliary coordinate must equal the old erased bit on
encoded words before discarding it. This removes the logical-parity
information that a shorter circuit would leave in the discard record.
-/

open Finset Matrix ManyBody QuantumCircuit

namespace Code422.ErasureCircuit

abbrev Site := Fin 4
abbrev Word := Site → F2
abbrev Logical := F2 × F2
abbrev InSystem : Site → Type := fun _ => F2

def erased : Finset Site := {3}

def control : Fin 4 → Site := ![0, 0, 1, 2]
def target : Fin 4 → Site := ![1, 2, 0, 0]

theorem control_ne_target (i : Fin 4) : control i ≠ target i := by
  revert i
  decide

abbrev cell (i : Fin 4) : Finset Site := {control i, target i}

def geometry : Geometry Site where
  Cell := Fin 4
  cell := cell
  cost _ := 1

private def localCNOT (i : Fin 4) : KrausGate (cell i) InSystem InSystem :=
  .single (Clifford.cnot ⟨control i, by simp [cell]⟩ ⟨target i, by simp [cell]⟩)

def coupler (i : Fin 4) : Layer geometry KrausGate InSystem InSystem :=
  .single i (localCNOT i)

/-- Each pair of CNOT outputs shares one charged gate location. -/
theorem coupler_owns_both (i : Fin 4) :
    (coupler i).locationAt (control i) = (coupler i).locationAt (target i) := by
  let g : (coupler i).Location := .inl ⟨i, Finset.mem_singleton_self i⟩
  have hc : control i ∈ g.sites (coupler i) := by
    change control i ∈ cell i
    simp [cell]
  have ht : target i ∈ g.sites (coupler i) := by
    change target i ∈ cell i
    simp [cell]
  exact ((coupler i).locationAt_eq g _ hc).trans ((coupler i).locationAt_eq g _ ht).symm

def flip (i : Fin 4) (x : Word) : Word :=
  Function.update x (target i) (x (target i) + x (control i))

private theorem flip_involutive (i : Fin 4) : Function.Involutive (flip i) := by
  intro x
  ext w
  by_cases hw : w = target i
  · subst w
    simp [flip, Function.update_of_ne (control_ne_target i), F2.add_self, add_assoc]
  · simp [flip, Function.update_of_ne hw]

private theorem local_step_iff (i : Fin 4) (x y : Word) :
    ((∀ v ∉ cell i, y v = x v) ∧
      ((fun v : ↥(cell i) => y v) = Function.update (fun v : ↥(cell i) => x v)
        ⟨target i, by simp [cell]⟩ (x (target i) + x (control i)))) ↔ y = flip i x := by
  constructor
  · rintro ⟨hfree, hcell⟩
    funext v
    by_cases hv : v ∈ cell i
    · have h := congrFun hcell ⟨v, hv⟩
      by_cases eq : v = target i
      · subst v
        simpa [flip] using h
      · simpa [flip, Function.update_of_ne eq,
          show (⟨v, hv⟩ : ↥(cell i)) ≠ ⟨target i, by simp [cell]⟩ from
            fun he => eq (congrArg Subtype.val he)] using h
    · exact (hfree v hv).trans
        (Function.update_of_ne (fun he => hv (by simp [cell, he])) _ _).symm
  · rintro rfl
    refine ⟨fun v hv => Function.update_of_ne (fun he => hv (by simp [cell, he])) _ _, ?_⟩
    funext ⟨v,hv⟩
    by_cases eq : v = target i
    · subst v
      simp [flip]
    · simp [flip, Function.update_of_ne eq,
        show (⟨v, hv⟩ : ↥(cell i)) ≠ ⟨target i, by simp [cell]⟩ from
          fun he => eq (congrArg Subtype.val he)]

theorem coupler_kraus (i : Fin 4) (p : (coupler i).Index) :
    (coupler i).kraus KrausGate.ev p = Clifford.cnot (control i) (target i) := by
  ext y x
  change ((Layer.single (Γ := geometry) i (localCNOT i)).kraus KrausGate.ev p) y x = _
  rw [Layer.kraus_single (Γ := geometry) KrausGate.ev i (localCNOT i) p, place_apply]
  by_cases hfree : ∀ v ∉ geometry.cell i, y v = x v
  · rw [ite_eq_left hfree]
    change (Clifford.cnot (ι := ↥(cell i)) ⟨control i, by simp [cell]⟩
      ⟨target i, by simp [cell]⟩) (fun v => y v) (fun v => x v) =
        if y = flip i x then 1 else 0
    rw [Clifford.cnot, Matrix.of_apply]
    have he :
        (((fun v : ↥(cell i) => y v) = Function.update (fun v : ↥(cell i) => x v)
          ⟨target i, by simp [cell]⟩ (x (target i) + x (control i)))) ↔ y = flip i x :=
      ⟨fun hcell => (local_step_iff i x y).mp ⟨hfree, hcell⟩,
        fun hy => ((local_step_iff i x y).mpr hy).2⟩
    by_cases hy : y = flip i x
    · rw [ite_eq_left (he.mpr hy)]
      exact (ite_eq_left hy).symm
    · rw [ite_eq_right (fun h => hy (he.mp h))]
      exact (ite_eq_right hy).symm
  · have hy : y ≠ flip i x := fun hy => hfree ((local_step_iff i x y).mpr hy).1
    rw [ite_eq_right hfree]
    exact (ite_eq_right hy).symm

private abbrev unique_coupler (i : Fin 4) : Unique (coupler i).Index := by
  let u : (coupler i).Index :=
    ⟨fun b => by
        have hb : b.val = i := Finset.mem_singleton.mp b.property
        rcases b with ⟨b, hb'⟩
        change b = i at hb
        subst b
        exact (),
      fun _ => ()⟩
  refine ⟨⟨u⟩, ?_⟩
  intro p
  apply Prod.ext
  · funext b
    have hb : b.val = i := Finset.mem_singleton.mp b.property
    rcases b with ⟨b, hb'⟩
    change b = i at hb
    subst b
    change (p.1 ⟨i, hb'⟩ : Unit) = (u.1 ⟨i, hb'⟩ : Unit)
    exact Subsingleton.elim (α := Unit) _ _
  · funext b
    change (p.2 b : Unit) = (u.2 b : Unit)
    exact Subsingleton.elim (α := Unit) _ _

theorem coupler_map (i : Fin 4) (ρ : Matrix Word Word ℂ) :
    (Circuit.ofLayer (coupler i)).map KrausGate.ev ρ = ρ.submatrix (flip i) (flip i) := by
  let unique := unique_coupler i
  rw [Circuit.map_ofLayer]
  change ∑ j : (coupler i).Index,
    (coupler i).kraus KrausGate.ev j * ρ * ((coupler i).kraus KrausGate.ev j)ᴴ = _
  rw [Fintype.sum_unique, coupler_kraus]
  ext a b
  have inv (y x : Word) : (y = flip i x) ↔ (flip i y = x) := by
    constructor <;> rintro rfl <;> rw [flip_involutive]
  change (∑ x, (∑ y, (if a = flip i y then 1 else 0) * ρ y x) *
    star (if b = flip i x then (1 : ℂ) else 0)) = ρ (flip i a) (flip i b)
  simp only [inv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]


/-- The four CNOT layers, in physical time order. -/
def couplings : Circuit geometry KrausGate InSystem InSystem :=
  ((Circuit.ofLayer (coupler 0)).comp (Circuit.ofLayer (coupler 1))).comp
    ((Circuit.ofLayer (coupler 2)).comp (Circuit.ofLayer (coupler 3)))

abbrev Auxiliary := F2 × F2

/-- Input of the four CNOTs with the specified output coordinates. -/
def inputWord (j : Auxiliary) (a : Logical) : Word :=
  ![j.1 + a.1 + a.2, j.1 + a.2, j.1 + a.1, j.2]

def splitWord (x : Word) : Auxiliary × Logical :=
  ((x 0 + x 1 + x 2, x 3), (x 0 + x 1, x 0 + x 2))

def wordEquiv : Auxiliary × Logical ≃ Word where
  toFun p := inputWord p.1 p.2
  invFun := splitWord
  left_inv := by decide
  right_inv := by decide

private theorem inputWord_decode (j : Auxiliary) (a : Logical) :
    flip 0 (flip 1 (flip 2 (flip 3 (![j.1, a.1, a.2, j.2] : Word)))) = inputWord j a := by
  revert j a
  decide

theorem couplings_map (ρ : Matrix Word Word ℂ) (x y : Word) :
    couplings.map KrausGate.ev ρ x y =
      ρ (flip 0 (flip 1 (flip 2 (flip 3 x)))) (flip 0 (flip 1 (flip 2 (flip 3 y)))) := by
  simp only [couplings, Circuit.map_comp, LinearMap.comp_apply, coupler_map, submatrix_apply]

def OutSystem (i : Site) : Type := if i = 0 ∨ i = 3 then PUnit else F2

instance (i : Site) : Fintype (OutSystem i) := by
  unfold OutSystem
  split
  · exact inferInstanceAs (Fintype PUnit)
  · exact inferInstanceAs (Fintype F2)

instance (i : Site) : DecidableEq (OutSystem i) := by
  unfold OutSystem
  split
  · exact inferInstanceAs (DecidableEq PUnit)
  · exact inferInstanceAs (DecidableEq F2)

private def readSite (i : Site) : KrausFamily (InSystem i) (OutSystem i) := by
  unfold OutSystem
  split
  · exact KrausFamily.discard F2
  · exact KrausFamily.single (1 : Matrix F2 F2 ℂ)

/-- A discard on site zero and a discard on site three. The two retained
qubits each have their original onsite identity location. -/
def discardLayer : Layer geometry KrausGate InSystem OutSystem :=
  .ofOnsite readSite

def output (a : Logical) (i : Site) : OutSystem i := by
  unfold OutSystem
  split
  · exact PUnit.unit
  · exact if i = 1 then a.1 else a.2

def outputEquiv : Logical ≃ Config OutSystem where
  toFun := output
  invFun y := (y 1, y 2)
  left_inv _ := rfl
  right_inv y := by
    funext i
    fin_cases i
    · exact Subsingleton.elim (α := PUnit) _ _
    · rfl
    · rfl
    · exact Subsingleton.elim (α := PUnit) _ _

private theorem noCell (i : Site) : i ∉ discardLayer.cells.biUnion geometry.cell := by
  simp [discardLayer, Layer.ofOnsite]

def discardRecord (p : discardLayer.Index) : Auxiliary :=
  (p.2 ⟨0, noCell 0⟩, p.2 ⟨3, noCell 3⟩)

private def readIndex (j : Auxiliary) : discardLayer.Index :=
  ⟨fun b => False.elim ((Finset.notMem_empty _ : b.val ∉ (∅ : Finset (Fin 4))) b.property),
    fun v =>
      if h0 : v.val = 0 then
        (Subtype.ext h0 : v = ⟨0, noCell 0⟩).symm ▸
          (j.1 : (discardLayer.onsite ⟨0, noCell 0⟩).Index)
      else if h1 : v.val = 1 then
        (Subtype.ext h1 : v = ⟨1, noCell 1⟩).symm ▸
          (() : (discardLayer.onsite ⟨1, noCell 1⟩).Index)
      else if h2 : v.val = 2 then
        (Subtype.ext h2 : v = ⟨2, noCell 2⟩).symm ▸
          (() : (discardLayer.onsite ⟨2, noCell 2⟩).Index)
      else
        (Subtype.ext (by
          have h : ∀ i : Site, i ≠ 0 → i ≠ 1 → i ≠ 2 → i = 3 := by decide
          exact h v.val h0 h1 h2) : v = ⟨3, noCell 3⟩).symm ▸
          (j.2 : (discardLayer.onsite ⟨3, noCell 3⟩).Index)⟩

def discardRecordEquiv : discardLayer.Index ≃ Auxiliary where
  toFun := discardRecord
  invFun := readIndex
  left_inv p := by
    apply Prod.ext
    · funext c
      exact False.elim ((Finset.notMem_empty _ : c.val ∉ (∅ : Finset (Fin 4))) c.property)
    · funext ⟨i,h⟩
      fin_cases i
      · rfl
      · exact Subsingleton.elim (α := Unit) _ _
      · exact Subsingleton.elim (α := Unit) _ _
      · rfl
  right_inv _ := rfl

def gatheredWord (j : Auxiliary) (a : Logical) : Word := ![j.1, a.1, a.2, j.2]

private theorem eq_gatheredWord (x : Word) (j : Auxiliary) (a : Logical) :
    x = gatheredWord j a ↔ x 0 = j.1 ∧ x 1 = a.1 ∧ x 2 = a.2 ∧ x 3 = j.2 := by
  revert x j a
  decide

theorem discard_kraus (p : discardLayer.Index) (a : Logical) (x : Word) :
    discardLayer.kraus KrausGate.ev p (output a) x =
      if x = gatheredWord (discardRecord p) a then 1 else 0 := by
  erw [Layer.kraus_ofOnsite (Γ := geometry) (G := KrausGate) KrausGate.ev readSite p,
    piKronecker_apply, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_one]
  let j := discardRecord p
  change (Matrix.single PUnit.unit j.1 1 PUnit.unit (x 0) : ℂ) *
    ((1 : Matrix F2 F2 ℂ) a.1 (x 1) *
      ((1 : Matrix F2 F2 ℂ) a.2 (x 2) * Matrix.single PUnit.unit j.2 1 PUnit.unit (x 3))) =
    if x = gatheredWord j a then 1 else 0
  simp only [eq_gatheredWord]
  simp only [Matrix.single_apply, Matrix.one_apply, true_and,
    show a.1 = x 1 ↔ x 1 = a.1 from eq_comm, show a.2 = x 2 ↔ x 2 = a.2 from eq_comm,
    show j.1 = x 0 ↔ x 0 = j.1 from eq_comm, show j.2 = x 3 ↔ x 3 = j.2 from eq_comm]
  by_cases h0 : x 0 = j.1 <;> by_cases h1 : x 1 = a.1 <;> by_cases h2 : x 2 = a.2 <;>
    by_cases h3 : x 3 = j.2 <;>
    simp [h0, h1, h2, h3]


/-- Locations are the original QICLean layer locations, tagged by time.
In particular, duplicate cells at different times are distinct locations. -/
abbrev Location := (Σ i : Fin 4, (coupler i).Location) ⊕ discardLayer.Location

noncomputable def couplingLocation (i : Fin 4) (w : Site) : Location :=
  .inl ⟨i, (coupler i).locationAt w⟩

noncomputable def terminalLocation (w : Site) : Location :=
  .inr (discardLayer.locationAt w)

theorem couplingLocation_control_eq_target (i : Fin 4) :
    couplingLocation i (control i) = couplingLocation i (target i) := by
  rw [couplingLocation, couplingLocation, coupler_owns_both]

theorem terminalLocation_injective : Function.Injective terminalLocation := by
  intro w v h
  have onsite (u : Site) :
      discardLayer.locationAt u = .inr ⟨u, noCell u⟩ := by
    simp only [Layer.locationAt, dite_eq_right (noCell u)]
  have h' : discardLayer.locationAt w = discardLayer.locationAt v := Sum.inr.inj h
  rw [onsite, onsite] at h'
  exact congrArg Subtype.val (Sum.inr.inj h')

/-- Preserve the actual layer order and both discard outcomes. -/
def schedule : Circuit geometry KrausGate InSystem OutSystem :=
  couplings.comp (Circuit.ofLayer discardLayer)

/-- The recovery's output basis is the pair of retained logical wires. -/
def recovery : KrausFamily Word Logical :=
  (schedule.krausFamily KrausGate.ev).reindex (Equiv.refl _) outputEquiv

theorem recovery_map (ρ : Matrix Word Word ℂ) (a b : Logical) :
    recovery.map ρ a b = ∑ j : Auxiliary, ρ (inputWord j a) (inputWord j b) := by
  rw [recovery, KrausFamily.map_reindex_eq]
  change schedule.map KrausGate.ev ρ (output a) (output b) = _
  rw [schedule, Circuit.map_comp, LinearMap.comp_apply, Circuit.map_ofLayer]
  change (∑ p : discardLayer.Index, (discardLayer.kraus KrausGate.ev p *
    (couplings.map KrausGate.ev ρ) *
      (discardLayer.kraus KrausGate.ev p)ᴴ) (output a) (output b)) = _
  rw [← discardRecordEquiv.symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, discard_kraus]
  simp only [apply_ite star, star_zero, star_one, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [couplings_map]
  exact congrArg₂ (fun x y => ρ x y) (inputWord_decode j a) (inputWord_decode j b)

theorem recovery_isTP : recovery.IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro ρ
  rw [← KrausFamily.trace_map_eq_trace_effect_mul, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag, recovery_map]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact wordEquiv.sum_comp (fun x : Word => ρ x x)

end Code422.ErasureCircuit
