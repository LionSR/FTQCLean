/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.ClassicalCPTower
import FTQCLean.FT.MeasurementFree.Universal.Wires.Sound

/-!
# Bit circuits under CP faults as realizations with noiseless classical memory

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.1: the classical
processing of a measurement-free protocol is a quantum circuit acting on classical data. A bit
circuit `MFTower.MeasFreeCircuit` is read here as a circuit of projective instruments
(`MeasFreeCircuit.toCh`): its basis states are the configurations of the bits and of the output
register, and the location `j` maps every configuration as the classical gate does, `|s⟩ ↦ |g s⟩`.

The realizations with CP faults of `MeasFreeCircuit.CPReal` are realizations
`CMCircuit.ViewRealization` of the circuit `MeasFreeCircuit.toCh.toCM` in which the locations
outside the fault path are coherently ideal (`CMCircuit.cohCond`: a phase and an operator on the
environment for every configuration) and every location moves the configurations as a fault on its
own bits does (`MeasFreeCircuit.moveCond`).

## Main definitions

* `MeasFreeCircuit.locAct`, `MeasFreeCircuit.pos`: the classical action of a location, the location
  of a label.
* `MeasFreeCircuit.moveRel`, `MeasFreeCircuit.moveCond`: the transitions of a location, and the
  condition that a realization follows them.
* `MeasFreeCircuit.toCh`: the circuit of instruments. It has a classical record
  (`MeasFreeCircuit.isClassical_toCh`).
* `MeasFreeCircuit.CPReal.toView`: the transport of realizations.
* `MeasFreeCircuit.cpClass`: the class of realizations.

## Main statements

* `KFam.cohIdealOn_basisFam_iff`: the coherently ideal locations of the map `|s⟩ ↦ |g s⟩` are
  those whose Kraus operators vanish off the graph of `g`.
* `MeasFreeCircuit.CPReal.meets_toView`, `MeasFreeCircuit.CPReal.out_toView`.
* `MFTower.cpNoisy_realizedAlong`: the noise of `MFTower.cpNoisy` is noise of the class.
* `MeasFreeCircuit.toCh_ideal`: the ideal outcome distributions agree.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.2, 10.3.
-/

open Finset Matrix ClassicalCP HilbertStrip
open scoped Kronecker ComplexOrder

namespace HilbertStrip.KFam

variable {S : Type} [DecidableEq S] (g : S → S)

theorem basisOp_apply_self (a : S) : basisOp g a (g a) a = 1 :=
  ite_eq_left ⟨rfl, rfl⟩

theorem basisOp_apply_of_not {a s' s : S} (h : ¬ (s' = g a ∧ s = a)) : basisOp g a s' s = 0 :=
  ite_eq_right h

/-- Two basis states with the same image: the product `|a⟩⟨g a| |g b⟩⟨b|` is `|a⟩⟨b|`. -/
theorem basisOp_conjTranspose_mul_apply [Fintype S] {a b : S} (h : g a = g b) :
    ((basisOp g a)ᴴ * basisOp g b) a b = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (g a)]
  · rw [conjTranspose_apply, basisOp_apply_self, star_one, one_mul, h, basisOp_apply_self]
  · intro z _ hz
    rw [conjTranspose_apply, basisOp_apply_of_not g fun h => hz h.1, star_zero, zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- **The coherently ideal locations of a map of basis states**: the Kraus operators of a location
are sums `∑ₛ |g s⟩⟨s| ⊗ Aₛ` exactly when their blocks vanish off the transitions `s ↦ g s`. -/
theorem cohIdealOn_basisFam_iff [Fintype S] {E : Type} (K : KFam (S × E)) :
    CohIdealOn (basisFam g) K ↔ ∀ k, Along (fun s s' => s' = g s) (K.op k) := by
  constructor
  · intro h k s s' e e' hne
    obtain ⟨A, hA⟩ := h k
    by_contra hs
    refine hne ?_
    rw [hA, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun (a : S) _ => ?_
    change basisOp g a s' s * _ = 0
    rw [basisOp_apply_of_not g fun h => hs (h.1.trans (congrArg g h.2.symm)), zero_mul]
  · intro h k
    refine ⟨fun a => Matrix.of fun e' e => K.op k (g a, e') (a, e), ?_⟩
    ext ⟨s', e'⟩ ⟨s, e⟩
    rw [Matrix.sum_apply]
    refine ((Finset.sum_eq_single s (fun a _ ha => ?_) fun h => absurd (mem_univ _) h).trans
      ?_).symm
    · change basisOp g a s' s * _ = 0
      rw [basisOp_apply_of_not g fun h => ha h.2.symm, zero_mul]
    · change basisOp g s s' s * K.op k (g s, e') (s, e) = _
      by_cases hs : s' = g s
      · rw [hs, basisOp_apply_self, one_mul]
      · rw [basisOp_apply_of_not g fun h => hs h.1, zero_mul]
        by_contra hne
        exact hs (h k s s' e e' (Ne.symm hne))

end HilbertStrip.KFam

namespace MFTower

open BitTower (St)

variable {Out : Type}

namespace MeasFreeCircuit

/-! ### The circuit of instruments -/

/-- **The classical action of the location `j`** on the configurations; the locations after the
end of the program are idle. -/
def locAct (C : MeasFreeCircuit Out) (j : ℕ) (s : C.Cfg) : C.Cfg :=
  if h : j < C.prog.length then
    (((C.prog[j]).2.apply none (C.toSt s)).x, ((C.prog[j]).2.apply none (C.toSt s)).r)
  else s

/-- **The location of a label.** -/
def pos (C : MeasFreeCircuit Out) : C.L ↪ Fin (C.prog.length + 2) where
  toFun l := ⟨(C.prog.map Prod.fst).idxOf l, by
    have := List.idxOf_lt_length_of_mem (C.complete l)
    rw [List.length_map] at this
    omega⟩
  inj' l l' h := (List.idxOf_inj (C.complete l)).1 (Fin.mk.inj h)

/-- The label of the location `j` is the one whose location is `j`. -/
theorem pos_eq (C : MeasFreeCircuit Out) {j : ℕ} (hj : j < C.prog.length) :
    ((C.pos (C.prog[j]).1 : Fin (C.prog.length + 2)) : ℕ) = j := by
  have h : j < (C.prog.map Prod.fst).length := by rwa [List.length_map]
  have h1 := C.nodup.idxOf_getElem j h
  rwa [List.getElem_map] at h1

variable (C : MeasFreeCircuit Out) [Fintype C.K]

/-- **A bit circuit as a circuit of projective instruments**: the basis states are the
configurations, and the location `j` has the Kraus operators `|g s⟩⟨s|`, `g` the classical action
of the location. -/
noncomputable def toCh : ChCircuit C.prog.length C.Cfg Out where
  gate j := KFam.basisFam (C.locAct j)
  gate_proj j := KFam.isProj_basisFam (C.locAct j)
  input := Pi.single C.cfgInit 1
  input_norm := by
    rw [Pi.star_single, star_one, single_one_dotProduct, Pi.single_eq_same]
  read s := C.readout s.2

/-- **The configuration is a classical record of the circuit.** -/
theorem isClassical_toCh : C.toCh.IsClassical id fun _ _ => True := by
  have hop : ∀ (j : Fin (C.prog.length + 2)) (a y x : C.Cfg),
      KFam.basisOp (C.locAct j) a y x ≠ 0 → y = C.locAct j a ∧ x = a := fun j a y x h => by
    by_contra hne
    exact h (ite_eq_right hne)
  refine ⟨fun _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun j a x y x' y' h h' _ => ?_,
    fun j a b _ hab x y x' y' _ _ h h' hy => ?_⟩
  · exact (hop j a y x h).2.trans (hop j a y' x' h').2.symm
  · have h1 := (hop j a y x h).1
    have h2 := (hop j b y' x' h').1
    have h3 := KFam.basisOp_conjTranspose_mul_apply (C.locAct j) (a := a) (b := b)
      (h1.symm.trans ((show y = y' from hy).trans h2))
    have h4 := congrFun (congrFun hab a) b
    exact one_ne_zero (h3.symm.trans h4)

omit [Fintype C.K] in
/-- **The transitions of the location `j` under the fault path `Φ`**: those of the location of the
program; the locations after the end of the program are idle. -/
def moveRel (Φ : Finset C.L) (j : ℕ) (s s' : C.Cfg) : Prop :=
  if h : j < C.prog.length then C.FaultRel Φ (C.prog[j]) s s' else s' = s

variable {C} in
omit [Fintype C.K] in
theorem moveRel_of_lt {Φ : Finset C.L} {j : ℕ} (h : j < C.prog.length) (s s' : C.Cfg) :
    C.moveRel Φ j s s' ↔ C.FaultRel Φ (C.prog[j]) s s' := by
  rw [moveRel, dite_eq_left h]

variable {C} in
omit [Fintype C.K] in
theorem moveRel_of_le {Φ : Finset C.L} {j : ℕ} (h : ¬ j < C.prog.length) (s s' : C.Cfg) :
    C.moveRel Φ j s s' ↔ s' = s := by
  rw [moveRel, dite_eq_right h]

variable {C} in
omit [Fintype C.K] in
/-- Outside the fault path the transitions are those of the classical action. -/
theorem eq_locAct_of_moveRel {Φ : Finset C.L} {j : Fin (C.prog.length + 2)}
    (hj : j ∉ Φ.map C.pos) {s s' : C.Cfg} (h1 : C.moveRel Φ j s s') : s' = C.locAct j s := by
  by_cases h : (j : ℕ) < C.prog.length
  · obtain ⟨o, ho, hs⟩ := (moveRel_of_lt h s s').1 h1
    have hl : (C.prog[(j : ℕ)]).1 ∉ Φ := fun hl =>
      hj (mem_map.2 ⟨_, hl, Fin.ext (C.pos_eq h)⟩)
    rw [ho hl] at hs
    rw [locAct, dite_eq_left h, ← hs]
    rfl
  · rw [locAct, dite_eq_right h]
    exact (moveRel_of_le h s s').1 h1

variable {C} in
omit [Fintype C.K] in
/-- The transitions grow with the fault path. -/
theorem moveRel_mono {Φ Φ' : Finset C.L} (hΦ : Φ ⊆ Φ') {j : ℕ} {s s' : C.Cfg}
    (h1 : C.moveRel Φ j s s') : C.moveRel Φ' j s s' := by
  by_cases h : j < C.prog.length
  · obtain ⟨o, ho, hs⟩ := (moveRel_of_lt h s s').1 h1
    exact (moveRel_of_lt h s s').2 ⟨o, fun hl => ho fun hl' => hl (hΦ hl'), hs⟩
  · exact (moveRel_of_le h s s').2 ((moveRel_of_le h s s').1 h1)

/-- **The transitions of a location, faulty or not**: every Kraus operator moves the
configurations as the classical gate or a fault on the bits (and the cell) of the location
does. -/
def moveCond (E : Type) : C.toCh.toCM.LocCond E :=
  fun j _ K _ => ∀ k, Along (C.moveRel univ j) (K.op k)

namespace CPReal

variable {C} {Φ : Finset C.L}

/-! ### The transport of realizations -/

/-- The maps of a realization with CP faults at the locations of the circuit. -/
noncomputable def toShadow (r : C.CPReal Φ) : C.toCh.shadow.Realization r.E univ where
  env := r.ρ
  env_psd := r.posSemidef
  env_trace := r.trace_eq
  loc j := if h : (j : ℕ) < C.prog.length then ⟨r.I, r.op (C.prog[(j : ℕ)]).1⟩ else KFam.one
  loc_tp j := by
    split_ifs with h
    · exact r.tp _
    · exact KFam.isTP_one
  loc_ideal j hj := absurd (mem_univ j) hj

theorem toShadow_loc_of_lt (r : C.CPReal Φ) {j : Fin (C.prog.length + 2)}
    (h : (j : ℕ) < C.prog.length) :
    r.toShadow.loc j = ⟨r.I, r.op (C.prog[(j : ℕ)]).1⟩ :=
  dite_eq_left h

theorem toShadow_loc_of_le (r : C.CPReal Φ) {j : Fin (C.prog.length + 2)}
    (h : ¬ (j : ℕ) < C.prog.length) : r.toShadow.loc j = KFam.one :=
  dite_eq_right h

/-- **A realization with CP faults as a realization of the circuit with memory**, every location
possibly faulty. -/
noncomputable def toView (r : C.CPReal Φ) : C.toCh.toCM.ViewRealization r.E univ :=
  C.toCh.viewOfShadow r.toShadow fun j _ => (C.toCh.nonempty_idx j).some

/-- A location of a realization with CP faults moves the configurations along its transitions. -/
theorem along_toShadow (r : C.CPReal Φ) (j : Fin (C.prog.length + 2)) :
    ∀ k, Along (C.moveRel Φ j) ((r.toShadow.loc j).op k) := by
  by_cases h : (j : ℕ) < C.prog.length
  · rw [r.toShadow_loc_of_lt h]
    exact fun k s s' e e' hne =>
      (moveRel_of_lt h s s').2 (r.along _ (List.getElem_mem h) k s s' e e' hne)
  · rw [r.toShadow_loc_of_le h]
    exact fun k s s' e e' hne => (moveRel_of_le h s s').2 (along_one s s' e e' hne)

/-- **The class of the realizations with CP faults**: the locations outside the fault path are
coherently ideal, and every location moves the configurations as a fault on its bits does. -/
theorem meets_toView (r : C.CPReal Φ) :
    r.toView.Meets (Φ.map C.pos) (C.toCh.toCM.cohCond r.E) (C.moveCond r.E) :=
  ⟨fun j hj _ => (KFam.cohIdealOn_basisFam_iff (C.locAct j) (r.toShadow.loc j)).2
      fun k s s' e e' hne => eq_locAct_of_moveRel hj (r.along_toShadow j k s s' e e' hne),
    fun j _ k s s' e e' hne => moveRel_mono (subset_univ Φ) (r.along_toShadow j k s s' e e' hne)⟩

/-- The state before the location `t` is that of the first `t` locations of the program. -/
theorem state_toShadow (r : C.CPReal Φ) : ∀ t, r.toShadow.state t =
    evolve (fun x : C.L × MInstr C.Q C.K => r.op x.1) (C.prog.take t) (initState C.cfgInit r.ρ)
  | 0 => by
    refine (KFam.app_one _).trans ?_
    ext ⟨s, e⟩ ⟨s', e'⟩
    change (Pi.single C.cfgInit 1 : C.Cfg → ℂ) s *
      star ((Pi.single C.cfgInit 1 : C.Cfg → ℂ) s') * r.ρ e e' =
        if s = C.cfgInit ∧ s' = C.cfgInit then r.ρ e e' else 0
    by_cases hs : s = C.cfgInit
    · by_cases hs' : s' = C.cfgInit
      · rw [ite_eq_left ⟨hs, hs'⟩, hs, hs', Pi.single_eq_same, star_one, one_mul, one_mul]
      · rw [ite_eq_right fun h => hs' h.2, Pi.single_eq_of_ne hs', star_zero, mul_zero, zero_mul]
    · rw [ite_eq_right fun h => hs h.1, Pi.single_eq_of_ne hs, zero_mul, zero_mul]
  | t + 1 => by
    rw [StripCircuit.Realization.state_succ, state_toShadow r t]
    by_cases h : t < C.prog.length
    · rw [StripCircuit.Realization.locN, dite_eq_left (by omega),
        r.toShadow_loc_of_lt (j := ⟨t, by omega⟩) h, List.take_succ_eq_append_getElem h]
      refine Eq.trans ?_ (List.foldl_append
        (f := fun σ (x : C.L × MInstr C.Q C.K) => kstep (r.op x.1) σ)).symm
      rfl
    · have h1 : r.toShadow.locN t = KFam.one := by
        rw [StripCircuit.Realization.locN]
        split_ifs with h2
        · exact r.toShadow_loc_of_le (j := ⟨t, h2⟩) h
        · rfl
      rw [h1, KFam.app_one, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- **The transport keeps the outcome distribution.** -/
theorem out_toView [DecidableEq Out] (r : C.CPReal Φ) : r.toView.out = r.out := by
  refine (C.toCh.out_viewOfShadow r.toShadow _).trans (funext fun o => ?_)
  rw [state_toShadow, List.take_of_length_le (by omega), out, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [marg, Complex.re_sum]
  rfl

/-- **A statement about the outcome distributions of the class holds for the realizations with CP
faults.** -/
theorem forall_of_forall_view [DecidableEq Out] {p : (Out → ℝ) → Prop}
    (h : ∀ (E : Type) [Fintype E] [DecidableEq E] (r : C.toCh.toCM.ViewRealization E univ),
      r.Meets (Φ.map C.pos) (C.toCh.toCM.cohCond E) (C.moveCond E) → p r.out)
    (r : C.CPReal Φ) : p r.out :=
  r.out_toView ▸ h r.E r.toView r.meets_toView

end CPReal

/-- **The ideal outcome distribution of the circuit of instruments** is the outcome of the bit
circuit without faults. -/
theorem toCh_ideal [DecidableEq Out] :
    C.toCh.toCM.ideal = pointDistOn (C.outcome fun _ => none) := by
  obtain ⟨r⟩ := C.nonempty_cpReal ∅
  have h := r.meets_toView
  rw [map_empty] at h
  rw [← ChCircuit.out_eq_ideal_of_meets_cohCond C.isClassical_toCh r.toView h, r.out_toView,
    r.out_of_empty]

variable [Fintype Out] [DecidableEq Out]

/-- **The class of the noise with CP faults** of a bit circuit: coherently ideal locations outside
the fault path, transitions of a fault on the bits of the location everywhere. -/
noncomputable def cpClass : NoisyCircuit.{0, 0, 1} (Fin (C.prog.length + 2)) Out :=
  C.toCh.toCM.noisyMeets (fun i => i.1) (fun i => C.toCh.toCM.cohCond i.1)
    (fun i => C.moveCond i.1)
    fun _ r h => ChCircuit.out_eq_ideal_of_meets_cohCond C.isClassical_toCh r h

/-- A realization with CP faults as a realization of the class. -/
noncomputable def CPReal.toClass {C : MeasFreeCircuit Out} [Fintype C.K] {Φ : Finset C.L}
    (r : C.CPReal Φ) : C.cpClass.Real (Φ.map C.pos) :=
  ⟨⟨r.E, r.fintypeE, r.decEqE⟩, r.toView, r.meets_toView⟩

theorem CPReal.out_toClass {C : MeasFreeCircuit Out} [Fintype C.K] {Φ : Finset C.L}
    (r : C.CPReal Φ) :
    C.cpClass.out r.toClass = r.out :=
  r.out_toView

end MeasFreeCircuit

variable [Fintype Out] [DecidableEq Out]

/-- **The noise with CP faults of a bit circuit is noise of the class `MeasFreeCircuit.cpClass`**,
every label being the location of its gate. -/
theorem cpNoisy_realizedAlong (C : MeasFreeCircuit Out) [Fintype C.K] :
    (cpNoisy C).RealizedAlong C.cpClass C.pos ∅ :=
  fun Φ r => ⟨Φ.map C.pos, MeasFreeCircuit.CPReal.toClass r, by rw [empty_union],
    MeasFreeCircuit.CPReal.out_toClass r⟩

/-- **An accuracy bound for the class is one for the noise with CP faults**, at the same rate. -/
theorem cpNoisy_statDist_le (C : MeasFreeCircuit Out) [Fintype C.K] {I : Type} [Fintype I]
    {D : Out → ℝ} {p ε : ℝ} (hp : 0 ≤ p)
    (h : ∀ ν' : AdvNoise C.cpClass I, (∀ L, ν'.rate L ≤ p) → statDist ν'.out D ≤ ε)
    (ν : AdvNoise (cpNoisy C) I) (hν : ∀ L, ν.rate L ≤ p) : statDist ν.out D ≤ ε :=
  (cpNoisy_realizedAlong C).statDist_le hp (fun ν' h' => h ν' fun L => h' L (notMem_empty L)) ν hν

end MFTower
