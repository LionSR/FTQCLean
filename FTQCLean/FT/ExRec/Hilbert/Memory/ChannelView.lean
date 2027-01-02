/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.CPTower
import FTQCLean.FT.ExRec.Hilbert.Memory.ViewClass

/-!
# Unitary and channel circuits as circuits with noiseless classical memory

A circuit of unitary gates (`HilbertStrip.StripCircuit`) or of projective instruments
(`HilbertStrip.ChCircuit`) is a circuit with noiseless classical memory (`HilbertStrip.CMCircuit`)
that never writes its memory: the memory has one value, and the outcomes of the instruments are
forgotten. Its noisy realizations are those of `CMCircuit.ViewRealization` for this circuit, with
the same fault path and the same outcome distribution. The level reductions, tolerated rates and
accuracy bounds proved for circuits with memory are therefore theorems on the two smaller classes.

## Main definitions

* `ChCircuit.toCM`, `StripCircuit.toCM`: the circuit with a one-valued memory.
* `ChCircuit.Realization.toView`, `ChCircuit.Realization.ofView`, `StripCircuit.Realization.toView`,
  `StripCircuit.Realization.ofView`: the transport of realizations, both ways; the same for the
  block-local realizations with an environment of any type.
* `HilbertMB.ChLevel.ofCM`, `HilbertMB.CMLevelV.ofCh`: one level of a tower of channel circuits is
  one level of the tower of the circuits with memory.

## Main statements

* `ChCircuit.toCM_ideal`, `StripCircuit.toCM_ideal`: the ideal outcome distribution.
* `ChCircuit.Realization.out_toView`, `ChCircuit.Realization.out_ofView`,
  `StripCircuit.Realization.out_toView`, `StripCircuit.Realization.out_ofView`.
* `ChCircuit.noisyLocalAny_realizedIn`, `ChCircuit.noisyViewAny_realizedIn`,
  `StripCircuit.noisyLocalAny_realizedIn`, `StripCircuit.noisyViewAny_realizedIn`: the noisy
  circuits have the same outcome distributions for every fault path. With
  `NoisyCircuit.RealizedIn.statDist_le`, `NoisyCircuit.RealizedIn.toleratesRate` and
  `LevelReduction.transport` the statements for the circuit with memory give those for the circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 14.1, Section 14.3.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertStrip

/-- **With a one-valued memory a memory-controlled instrument is its channel.** -/
theorem CKFam.step_unit {X : Type} [Fintype X] (F : CKFam X Unit) (ρ : Unit → Matrix X X ℂ)
    (m : Unit) : F.step ρ m = (F.fam ()).app (ρ ()) := by
  simp only [CKFam.step, KFam.app, Finset.univ_unique, Finset.sum_singleton]
  exact Finset.sum_congr rfl fun k _ => ite_eq_left trivial

/-! ### Channel circuits -/

namespace ChCircuit

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] (C : ChCircuit n L Out)

/-- **A channel circuit as a circuit with noiseless classical memory**: the memory has one value,
and the outcome of every instrument is forgotten. -/
noncomputable def toCM : CMCircuit n L Unit Out where
  O j := (C.gate j).idx
  instFintypeO j := (C.gate j).fintype
  instDecEqO _ := Classical.decEq _
  gate j _ := (C.gate j).op
  gate_proj j _ := C.gate_proj j
  upd _ _ _ := ()
  input := C.input
  input_norm := C.input_norm
  m0 := ()
  read _ := C.read

theorem toCM_gateK (j : Fin (n + 2)) (m : Unit) : C.toCM.gateK j m = C.gate j :=
  rfl

theorem toCM_idealState : ∀ (t : ℕ) (m : Unit), C.toCM.idealState t m = C.idealState t
  | 0, m => by
    change (CKFam.one : CKFam L Unit).step (Pi.single () C.inState) m = KFam.one.app C.inState
    rw [CKFam.step_unit, Pi.single_eq_same]
    rfl
  | t + 1, m => by
    rw [CMCircuit.idealState_succ, CKFam.step_unit, toCM_idealState t, idealState_succ]
    by_cases ht : t < n + 2
    · rw [CMCircuit.idealN, dite_eq_left ht, gateN, dite_eq_left ht]
      rfl
    · rw [CMCircuit.idealN, dite_eq_right ht, gateN, dite_eq_right ht]
      rfl

/-- **The circuit with memory has the ideal outcome distribution of the channel circuit.** -/
theorem toCM_ideal [DecidableEq Out] : C.toCM.ideal = C.ideal := by
  funext o
  simp only [CMCircuit.ideal, toCM_idealState, Finset.univ_unique, Finset.sum_singleton]
  rfl

/-- The ideal instruments act on the blocks of the locations when the channels do. -/
theorem toCM_gateLocal {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
    {C : ChCircuit n (B → Lb) Out} {blk : Fin (n + 2) → Finset B} (h : C.GateLocal blk) :
    C.toCM.GateLocal blk :=
  fun j _ a => h j a

/-- Every location of a channel circuit has an outcome. -/
theorem nonempty_idx (j : Fin (n + 2)) : Nonempty (C.gate j).idx := by
  have := C.shadow.nonempty_of_input
  by_contra h
  rw [not_nonempty_iff] at h
  have htp : ∑ k, ((C.gate j).op k)ᴴ * (C.gate j).op k = 1 := (C.gate_proj j).tp
  rw [Fintype.sum_empty] at htp
  exact zero_ne_one htp

/-! #### Maps at every location -/

variable {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- **Maps at every location as a realization of the circuit with memory**, every location
possibly faulty, the outcomes being reported by `lab`. -/
noncomputable def viewOfShadow (s : C.shadow.Realization R univ)
    (lab : ∀ j, (s.loc j).idx → (C.gate j).idx) : C.toCM.ViewRealization R univ where
  env := s.env
  env_psd := s.env_psd
  env_trace := s.env_trace
  I j := (s.loc j).idx
  instDecEqI _ := Classical.decEq _
  op j _ := (s.loc j).op
  outc j _ := lab j
  tp j _ := s.loc_tp j
  ideal j hj := absurd (mem_univ j) hj

/-- The maps of a realization of the circuit with memory. -/
noncomputable def shadowOfView (r : C.toCM.ViewRealization R F) : C.shadow.Realization R univ where
  env := r.env
  env_psd := r.env_psd
  env_trace := r.env_trace
  loc j := (r.loc j).fam ()
  loc_tp j := r.tp j ()
  loc_ideal j hj := absurd (mem_univ j) hj

theorem state_shadowOfView (r : C.toCM.ViewRealization R F) :
    ∀ (t : ℕ) (m : Unit), r.toRealization.state t m = (C.shadowOfView r).state t
  | 0, m => by
    change (CKFam.one : CKFam (L × R) Unit).step
        (Pi.single () (C.toCM.inState ⊗ₖ r.env)) m =
      KFam.one.app (vecMulVec C.input (star C.input) ⊗ₖ r.env)
    rw [CKFam.step_unit, Pi.single_eq_same]
    rfl
  | t + 1, m => by
    rw [CMCircuit.Realization.state_succ, StripCircuit.Realization.state_succ,
      ← state_shadowOfView r t ()]
    refine (CKFam.step_unit _ _ m).trans ?_
    by_cases ht : t < n + 2
    · rw [CMCircuit.Realization.locN, dite_eq_left ht, StripCircuit.Realization.locN,
        dite_eq_left ht]
      rfl
    · rw [CMCircuit.Realization.locN, dite_eq_right ht, StripCircuit.Realization.locN,
        dite_eq_right ht]
      rfl

/-- **The outcome distribution of a realization of the circuit with memory** is the readout of
the maps at its locations. -/
theorem out_eq_readout [DecidableEq Out] (r : C.toCM.ViewRealization R F) :
    r.out = C.shadow.readout ((C.shadowOfView r).state (n + 2)) := by
  funext o
  simp only [CMCircuit.ViewRealization.out, CMCircuit.Realization.out]
  exact (Fintype.sum_unique (ι := Unit) _).trans
    (Finset.sum_congr rfl fun x _ => by rw [state_shadowOfView C r])

theorem out_viewOfShadow [DecidableEq Out] (s : C.shadow.Realization R univ)
    (lab : ∀ j, (s.loc j).idx → (C.gate j).idx) :
    (C.viewOfShadow s lab).out = C.shadow.readout (s.state (n + 2)) :=
  C.out_eq_readout _

/-! #### Realizations -/

variable {C}

open scoped Classical in
/-- The outcomes reported by a realization of a channel circuit: the labels of an ideal location,
any outcome at a faulty one. -/
noncomputable def Realization.lab (r : C.Realization R F) (j : Fin (n + 2)) :
    (r.loc j).idx → (C.gate j).idx :=
  if h : j ∉ F then (r.loc_ideal j h).choose else fun _ => (C.nonempty_idx j).some

/-- **A realization of a channel circuit is a realization of the circuit with memory**, with the
same fault path. -/
noncomputable def Realization.toView (r : C.Realization R F) : C.toCM.ViewRealization R F :=
  { C.viewOfShadow r.toShadow r.lab with
    ideal := fun j hj m => by
      have h : r.lab j = (r.loc_ideal j hj).choose := dite_eq_left hj
      change IdealCM (C.gate j) (r.loc j) (r.lab j)
      rw [h]
      exact (r.loc_ideal j hj).choose_spec }

theorem Realization.out_toView [DecidableEq Out] (r : C.Realization R F) : r.toView.out = r.out :=
  C.out_eq_readout r.toView

/-- **A realization of the circuit with memory is a realization of the channel circuit**, with
the same fault path. -/
noncomputable def Realization.ofView (r : C.toCM.ViewRealization R F) : C.Realization R F where
  env := r.env
  env_psd := r.env_psd
  env_trace := r.env_trace
  loc j := (r.loc j).fam ()
  loc_tp j := r.tp j ()
  loc_ideal j hj := (r.ideal j hj ()).idealOn

theorem Realization.out_ofView [DecidableEq Out] (r : C.toCM.ViewRealization R F) :
    (Realization.ofView r).out = r.out :=
  (C.out_eq_readout r).symm

/-- **A statement about the outcome distributions of the realizations of the circuit with memory
is the statement about those of the channel circuit.** -/
theorem forall_realization_iff [DecidableEq Out] {p : (Out → ℝ) → Prop} :
    (∀ r : C.Realization R F, p r.out) ↔ ∀ r : C.toCM.ViewRealization R F, p r.out :=
  ⟨fun h r => Realization.out_ofView r ▸ h (Realization.ofView r),
    fun h r => r.out_toView ▸ h r.toView⟩

section Local

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C : ChCircuit n (B → Lb) Out} {blk : Fin (n + 2) → Finset B}

/-- A block-local realization of a channel circuit as one of the circuit with memory. -/
noncomputable def AnyLocalRealization.toView (r : C.AnyLocalRealization blk F) :
    C.toCM.AnyViewRealization blk F :=
  ⟨r.Eb, { r.real.toRealization.toView with loc_local := fun j _ k => r.real.loc_local j k }⟩

/-- A block-local realization of the circuit with memory as one of the channel circuit. -/
noncomputable def AnyLocalRealization.ofView (r : C.toCM.AnyViewRealization blk F) :
    C.AnyLocalRealization blk F :=
  ⟨r.Eb, { Realization.ofView r.real.toViewRealization with
    loc_local := fun j k => r.real.loc_local j () k }⟩

theorem AnyLocalRealization.out_toView [DecidableEq Out] (r : C.AnyLocalRealization blk F) :
    r.toView.real.toViewRealization.out = r.real.toRealization.out :=
  r.real.toRealization.out_toView

theorem AnyLocalRealization.out_ofView [DecidableEq Out] (r : C.toCM.AnyViewRealization blk F) :
    (AnyLocalRealization.ofView r).real.toRealization.out = r.real.toViewRealization.out :=
  Realization.out_ofView r.real.toViewRealization

variable (C blk) [Fintype Out] [DecidableEq Out]

/-- **The noisy channel circuit is realized in the noisy circuit with memory.** -/
theorem noisyLocalAny_realizedIn : (C.noisyLocalAny blk).RealizedIn (C.toCM.noisyViewAny blk) :=
  fun _ r => ⟨AnyLocalRealization.toView r, AnyLocalRealization.out_toView r⟩

/-- **The noisy circuit with memory is realized in the noisy channel circuit.** -/
theorem noisyViewAny_realizedIn : (C.toCM.noisyViewAny blk).RealizedIn (C.noisyLocalAny blk) :=
  fun _ r => ⟨AnyLocalRealization.ofView r, AnyLocalRealization.out_ofView r⟩

end Local

end ChCircuit

/-! ### Unitary circuits -/

namespace StripCircuit

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] (C : StripCircuit n L Out)

/-- **A unitary circuit as a circuit with noiseless classical memory**: every gate has a single
outcome, and the memory has one value. -/
noncomputable def toCM : CMCircuit n L Unit Out :=
  C.toCh.toCM

/-- **The circuit with memory has the ideal outcome distribution of the unitary circuit.** -/
theorem toCM_ideal [DecidableEq Out] : C.toCM.ideal = C.ideal :=
  C.toCh.toCM_ideal.trans C.toCh_ideal

variable {C} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- **A realization of a unitary circuit is a realization of the circuit with memory**, with the
same fault path. -/
noncomputable def Realization.toView (r : C.Realization R F) : C.toCM.ViewRealization R F :=
  r.toCh.toView

theorem Realization.out_toView [DecidableEq Out] (r : C.Realization R F) : r.toView.out = r.out :=
  r.toCh.out_toView

/-- **A realization of the circuit with memory is a realization of the unitary circuit**, with
the same fault path. -/
noncomputable def Realization.ofView (r : C.toCM.ViewRealization R F) : C.Realization R F :=
  (ChCircuit.Realization.ofView r).ofToCh

theorem Realization.out_ofView [DecidableEq Out] (r : C.toCM.ViewRealization R F) :
    (Realization.ofView r).out = r.out :=
  ChCircuit.Realization.out_ofView r

/-- **A statement about the outcome distributions of the realizations of the circuit with memory
is the statement about those of the unitary circuit.** -/
theorem forall_realization_iff [DecidableEq Out] {p : (Out → ℝ) → Prop} :
    (∀ r : C.Realization R F, p r.out) ↔ ∀ r : C.toCM.ViewRealization R F, p r.out :=
  ⟨fun h r => Realization.out_ofView r ▸ h (Realization.ofView r),
    fun h r => r.out_toView ▸ h r.toView⟩

section Local

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : StripCircuit n (B → Lb) Out) (blk : Fin (n + 2) → Finset B) [Fintype Out]
  [DecidableEq Out]

/-- **The noisy unitary circuit is realized in the noisy circuit with memory.** -/
theorem noisyLocalAny_realizedIn : (C.noisyLocalAny blk).RealizedIn (C.toCM.noisyViewAny blk) :=
  fun _ r => ⟨ChCircuit.AnyLocalRealization.toView (AnyLocalRealization.toCh r),
    ChCircuit.AnyLocalRealization.out_toView (AnyLocalRealization.toCh r)⟩

/-- **The noisy circuit with memory is realized in the noisy unitary circuit.** -/
theorem noisyViewAny_realizedIn : (C.toCM.noisyViewAny blk).RealizedIn (C.noisyLocalAny blk) :=
  fun _ r => ⟨ChCircuit.AnyLocalRealization.ofToCh (ChCircuit.AnyLocalRealization.ofView r),
    ChCircuit.AnyLocalRealization.out_ofView r⟩

end Local

end StripCircuit

end HilbertStrip

/-! ### Levels of a tower -/

namespace HilbertMB

open HilbertStrip

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb']
  [DecidableEq Lb'] {blk' : Fin (n' + 2) → Finset B'} {Λ : Layout n B Lk} {t : ℕ}

/-- **One level of the tower of circuits with memory is one level of the tower of channel
circuits** (Gottesman, Section 14.3), with the same locations. -/
noncomputable def ChLevel.ofCM {C' : ChCircuit n' (B' → Lb') Out} {C : ChCircuit n (B → Lb) Out}
    (H : CMLevelV C'.toCM blk' C.toCM Λ t Le Lg) : ChLevel C' blk' C Λ t Le Lg where
  e := H.e
  sim {F'} (r : C'.AnyLocalRealization blk' F') := by
    obtain ⟨r0, h⟩ := H.sim r.toView
    exact ⟨ChCircuit.AnyLocalRealization.ofView r0,
      (ChCircuit.AnyLocalRealization.out_ofView r0).trans (h.trans r.out_toView)⟩

/-- **One level of the tower of channel circuits is one level of the tower of circuits with
memory** (Gottesman, Section 14.3), with the same locations. -/
noncomputable def CMLevelV.ofCh {C' : ChCircuit n' (B' → Lb') Out} {C : ChCircuit n (B → Lb) Out}
    (H : ChLevel C' blk' C Λ t Le Lg) : CMLevelV C'.toCM blk' C.toCM Λ t Le Lg where
  e := H.e
  sim {F'} (r : C'.toCM.AnyViewRealization blk' F') := by
    obtain ⟨r0, h⟩ := H.sim (ChCircuit.AnyLocalRealization.ofView r)
    exact ⟨ChCircuit.AnyLocalRealization.toView r0,
      (ChCircuit.AnyLocalRealization.out_toView r0).trans
      (h.trans (ChCircuit.AnyLocalRealization.out_ofView r))⟩

/-- **The level reduction of a tower of circuits with memory is one of the unitary circuits**: the
statement for the circuits with memory implies that of the towers of unitary circuits
(Gottesman, Theorem 14.6), with the same bad and malignant sets. -/
noncomputable def levelReductionOfCM {C' : StripCircuit n' (B' → Lb') Out}
    {C : StripCircuit n (B → Lb) Out} (H : CMLevelV C'.toCM blk' C.toCM Λ t Le Lg) :
    LevelReduction (C'.noisyLocalAny blk') (C.noisyLocalAny Λ.blk) :=
  H.levelReduction.transport (C'.noisyLocalAny_realizedIn blk') (C.noisyViewAny_realizedIn Λ.blk)

end HilbertMB
