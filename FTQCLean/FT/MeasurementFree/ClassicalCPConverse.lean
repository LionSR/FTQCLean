/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.ClassicalCPView

/-!
# The realizations with noiseless classical memory as realizations with CP faults

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.1. The realizations
with CP faults of a bit circuit (`MFTower.MeasFreeCircuit.CPReal`) are, with the same outcome
distributions, the realizations of its circuit of instruments (`MeasFreeCircuit.toCh`) which are
coherently ideal outside the fault path and move the configurations along the transitions of the
locations (`MeasFreeCircuit.cpClass`). `FTQCLean.FT.MeasurementFree.ClassicalCPView` has one
inclusion; the other is proved here.

A realization of the class may also act at the two idle locations after the program. There it keeps
every configuration, so it does not change the distribution of the configurations and can be left
out.

## Main definitions

* `MeasFreeCircuit.CPReal.ofView`: a realization of the class as a realization with CP faults.
* `MeasFreeCircuit.labels`: the labels of a set of locations.

## Main statements

* `ClassicalCP.marg_app_of_along`: a trace-preserving map that keeps every configuration keeps the
  distribution of the configurations.
* `MeasFreeCircuit.CPReal.out_ofView`, `MeasFreeCircuit.CPReal.forall_iff_forall_view`: the outcome
  distributions of the two classes agree for every fault path.
* `MFTower.exists_advNoise_of_cpClass`: adversarial noise of the class is adversarial noise with CP
  faults, with the same rates. Together with `MFTower.cpNoisy_realizedAlong` the two noise models
  have the same outcome distributions.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.2, 10.3.
-/

open Finset Matrix ClassicalCP HilbertStrip
open scoped Kronecker ComplexOrder

namespace ClassicalCP

variable {S E : Type} [Fintype S] [DecidableEq S] [Fintype E]

/-- The weight of a configuration as the trace of the state against the projection on it. -/
theorem trace_diagonal_mul (σ : Op S E) (s : S) [DecidableEq E] :
    (diagonal (fun x : S × E => if x.1 = s then (1 : ℂ) else 0) * σ).trace =
      ∑ e, σ (s, e) (s, e) := by
  rw [trace, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [diag_apply, diagonal_mul, ite_eq_left rfl, one_mul]
  · refine fun s' _ hs => Finset.sum_eq_zero fun e _ => ?_
    rw [diag_apply, diagonal_mul, ite_eq_right hs, zero_mul]
  · exact fun h => absurd (mem_univ s) h

/-- **A trace-preserving map that keeps every configuration keeps the distribution of the
configurations.** -/
theorem marg_app_of_along [DecidableEq E] {K : KFam (S × E)} (hK : K.IsTP)
    (h : ∀ k, Along (fun s s' => s' = s) (K.op k)) (σ : Op S E) (s : S) :
    marg (K.app σ) s = marg σ s := by
  set P : Op S E := diagonal fun x => if x.1 = s then (1 : ℂ) else 0 with hP
  have hcomm : ∀ k, P * K.op k = K.op k * P := fun k => by
    ext ⟨s', e'⟩ ⟨t, e⟩
    rw [hP, diagonal_mul, mul_diagonal]
    by_cases hne : K.op k (s', e') (t, e) = 0
    · rw [hne, mul_zero, zero_mul]
    · rw [show s' = t from h k t s' e e' hne, mul_comm]
  have htr : (P * K.app σ).trace = (P * σ).trace := by
    calc (P * K.app σ).trace
        = ∑ k, ((K.op k)ᴴ * K.op k * (P * σ)).trace := by
          rw [KFam.app, Finset.mul_sum, trace_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm k, trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (P * σ).trace := by
          rw [← trace_sum, ← Finset.sum_mul, show ∑ k, (K.op k)ᴴ * K.op k = 1 from hK,
            Matrix.one_mul]
  rw [marg, marg, ← trace_diagonal_mul, ← trace_diagonal_mul, htr]

end ClassicalCP

namespace MFTower

variable {Out : Type}

namespace MeasFreeCircuit

variable (C : MeasFreeCircuit Out)

/-- **The labels of a set of locations.** -/
def labels (Ψ : Finset (Fin (C.prog.length + 2))) : Finset C.L :=
  univ.filter fun l => C.pos l ∈ Ψ

theorem mem_labels {Ψ : Finset (Fin (C.prog.length + 2))} {l : C.L} :
    l ∈ C.labels Ψ ↔ C.pos l ∈ Ψ :=
  ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ l, h⟩⟩

theorem labels_map (Φ : Finset C.L) : C.labels (Φ.map C.pos) = Φ := by
  ext l
  rw [mem_labels, mem_map']

variable {C} [Fintype C.K]

/-- A location in the class moves the configurations along the transitions under the labels of the
fault path. -/
theorem along_moveRel_labels {Ψ : Finset (Fin (C.prog.length + 2))} {E : Type} [Fintype E]
    [DecidableEq E] {r : C.toCh.toCM.ViewRealization E univ}
    (hr : r.Meets Ψ (C.toCh.toCM.cohCond E) (C.moveCond E)) (j : Fin (C.prog.length + 2))
    (k : ((C.toCh.shadowOfView r).loc j).idx) :
    Along (C.moveRel (C.labels Ψ) j) (((C.toCh.shadowOfView r).loc j).op k) := by
  intro s s' e e' hne
  have h1 : C.moveRel univ j s s' := hr.2 j () k s s' e e' hne
  by_cases h : (j : ℕ) < C.prog.length
  · by_cases hj : j ∈ Ψ
    · obtain ⟨o, _, hs⟩ := (moveRel_of_lt h s s').1 h1
      refine (moveRel_of_lt h s s').2 ⟨o, fun hl => absurd (C.mem_labels.2 ?_) hl, hs⟩
      rwa [show C.pos (C.prog[(j : ℕ)]).1 = j from Fin.ext (C.pos_eq h)]
    · have h2 : s' = C.locAct j s :=
        (KFam.cohIdealOn_basisFam_iff (C.locAct j) ((C.toCh.shadowOfView r).loc j)).1
          (hr.1 j hj ()) k s s' e e' hne
      refine (moveRel_of_lt h s s').2 ⟨none, fun _ => rfl, ?_⟩
      rw [h2, locAct, dite_eq_left h]
      rfl
  · exact (moveRel_of_le h s s').2 ((moveRel_of_le h s s').1 h1)

namespace CPReal

variable {Ψ : Finset (Fin (C.prog.length + 2))} {E : Type} [Fintype E] [DecidableEq E]

/-- The Kraus operators of the location of a label, on the labels of all the locations. -/
noncomputable def ofViewOp (r : C.toCh.toCM.ViewRealization E univ) (l : C.L)
    (k : Σ j, ((C.toCh.shadowOfView r).loc j).idx) : Op C.Cfg E :=
  if k.1 = C.pos l then ((C.toCh.shadowOfView r).loc k.1).op k.2 else 0

/-- A sum over the Kraus operators of the location of a label. -/
theorem sum_ofViewOp (r : C.toCh.toCM.ViewRealization E univ) (l : C.L) {M : Type}
    [AddCommMonoid M] (f : Op C.Cfg E → M) (hf : f 0 = 0) :
    ∑ k, f (ofViewOp r l k) = ∑ k, f (((C.toCh.shadowOfView r).loc (C.pos l)).op k) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (C.pos l)]
  · exact Finset.sum_congr rfl fun k _ => congrArg f (ite_eq_left rfl)
  · exact fun j _ hj => Finset.sum_eq_zero fun k _ =>
      (congrArg f (ite_eq_right hj)).trans hf
  · exact fun h => absurd (mem_univ _) h

/-- The location of a label applies the map of its location in the circuit. -/
theorem kstep_ofViewOp (r : C.toCh.toCM.ViewRealization E univ) {l : C.L}
    {j : Fin (C.prog.length + 2)} (hj : C.pos l = j) (σ : Op C.Cfg E) :
    kstep (ofViewOp r l) σ = ((C.toCh.shadowOfView r).loc j).app σ := by
  subst hj
  exact sum_ofViewOp r l (fun K => K * σ * Kᴴ) (by simp)

/-- **A realization of the class as a realization with CP faults**, on the labels of its fault
path: the location of a label has the Kraus operators of its location in the circuit. -/
noncomputable def ofView (r : C.toCh.toCM.ViewRealization E univ)
    (hr : r.Meets Ψ (C.toCh.toCM.cohCond E) (C.moveCond E)) : C.CPReal (C.labels Ψ) where
  E := E
  ρ := r.env
  posSemidef := r.env_psd
  trace_eq := r.env_trace
  I := Σ j, ((C.toCh.shadowOfView r).loc j).idx
  op := ofViewOp r
  tp l := (sum_ofViewOp r l (fun K => Kᴴ * K) (by simp)).trans
    ((C.toCh.shadowOfView r).loc_tp (C.pos l))
  along x hx k := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    intro s s' e e' hne
    obtain ⟨j, k⟩ := k
    by_cases hj : j = C.pos (C.prog[i]).1
    · have hval : (j : ℕ) = i := (congrArg Fin.val hj).trans (C.pos_eq hi)
      subst hval
      refine (moveRel_of_lt hi s s').1 (along_moveRel_labels hr j k s s' e e' ?_)
      rwa [ofViewOp, ite_eq_left hj] at hne
    · rw [ofViewOp, ite_eq_right hj] at hne
      exact absurd rfl hne

variable (r : C.toCh.toCM.ViewRealization E univ)
  (hr : r.Meets Ψ (C.toCh.toCM.cohCond E) (C.moveCond E))

/-- The two realizations have the same states along the program. -/
theorem state_ofView : ∀ t ≤ C.prog.length,
    (ofView r hr).toShadow.state t = (C.toCh.shadowOfView r).state t
  | 0, _ => rfl
  | t + 1, ht => by
    have h : t < C.prog.length := ht
    rw [StripCircuit.Realization.state_succ, StripCircuit.Realization.state_succ,
      state_ofView t h.le, StripCircuit.Realization.locN, dite_eq_left (by omega),
      StripCircuit.Realization.locN, dite_eq_left (by omega),
      (ofView r hr).toShadow_loc_of_lt (j := ⟨t, by omega⟩) h]
    exact kstep_ofViewOp r (Fin.ext (C.pos_eq h)) _

include hr in
/-- The idle locations after the program keep the distribution of the configurations. -/
theorem marg_state_idle : ∀ i, C.prog.length + i ≤ C.prog.length + 2 → ∀ s,
    marg ((C.toCh.shadowOfView r).state (C.prog.length + i)) s =
      marg ((C.toCh.shadowOfView r).state C.prog.length) s
  | 0, _, _ => rfl
  | i + 1, hi, s => by
    rw [← marg_state_idle i (by omega) s, ← add_assoc, StripCircuit.Realization.state_succ,
      StripCircuit.Realization.locN, dite_eq_left (by omega)]
    refine marg_app_of_along ((C.toCh.shadowOfView r).loc_tp _) (fun k s s' e e' hne => ?_) _ s
    exact (moveRel_of_le (j := C.prog.length + i) (by simp) s s').1
      (along_moveRel_labels hr ⟨C.prog.length + i, by omega⟩ k s s' e e' hne)

/-- **The transport keeps the outcome distribution.** -/
theorem out_ofView [DecidableEq Out] : (ofView r hr).out = r.out := by
  refine ((C.toCh.out_eq_readout r).trans (funext fun o => ?_)).symm
  rw [out, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : (ofView r hr).state = (C.toCh.shadowOfView r).state C.prog.length := by
    rw [← state_ofView r hr _ le_rfl, state_toShadow, List.take_length]
    rfl
  rw [h1]
  exact (Complex.re_sum _ _).symm.trans (marg_state_idle r hr 2 le_rfl s)

/-- **The outcome distributions of the realizations with CP faults are those of the class**: a
statement holds for the realizations with CP faults confined to `Φ` exactly when it holds for the
realizations of the circuit of instruments that are coherently ideal outside the locations of `Φ`
and follow the transitions of the locations. -/
theorem forall_iff_forall_view [DecidableEq Out] {Φ : Finset C.L} {p : (Out → ℝ) → Prop} :
    (∀ r : C.CPReal Φ, p r.out) ↔
      ∀ (E : Type) [Fintype E] [DecidableEq E] (r : C.toCh.toCM.ViewRealization E univ),
        r.Meets (Φ.map C.pos) (C.toCh.toCM.cohCond E) (C.moveCond E) → p r.out := by
  refine ⟨fun h E _ _ r hr => ?_, fun h r => forall_of_forall_view h r⟩
  have key : ∀ Φ', Φ' = Φ → ∀ r' : C.CPReal Φ', p r'.out := fun _ hΦ => hΦ ▸ h
  exact out_ofView r hr ▸ key _ (C.labels_map Φ) (ofView r hr)

end CPReal

end MeasFreeCircuit

variable [Fintype Out] [DecidableEq Out]

/-- **Adversarial noise of the class is adversarial noise with CP faults**, with the same outcome
distribution: the rate of a label is the rate of its location. -/
theorem exists_advNoise_of_cpClass (C : MeasFreeCircuit Out) [Fintype C.K] {I : Type} [Fintype I]
    (ν : AdvNoise C.cpClass I) :
    ∃ ν' : AdvNoise (cpNoisy C) I, ν'.out = ν.out ∧ ∀ l, ν'.rate l = ν.rate (C.pos l) := by
  have key : ∀ i, ∃ r' : C.CPReal (C.labels (ν.path i)), r'.out = C.cpClass.out (ν.real i) :=
    fun i => ⟨MeasFreeCircuit.CPReal.ofView (ν.real i).2.val (ν.real i).2.property,
      MeasFreeCircuit.CPReal.out_ofView (ν.real i).2.val (ν.real i).2.property⟩
  choose rs hrs using key
  refine ⟨⟨ν.w, ν.w_nonneg, ν.w_sum, fun i => C.labels (ν.path i), rs,
    fun l => ν.rate (C.pos l), fun S => ?_⟩, funext fun o => ?_, fun _ => rfl⟩
  · refine le_trans (le_of_eq ?_) ((ν.sum_superset_le (S.map C.pos)).trans
      (le_of_eq (prod_map S C.pos _)))
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    rw [Finset.map_subset_iff_subset_preimage]
    exact ⟨fun h l hl => mem_preimage.2 (C.mem_labels.1 (h hl)),
      fun h l hl => C.mem_labels.2 (mem_preimage.1 (h hl))⟩
  · exact Finset.sum_congr rfl fun i _ => congrArg (ν.w i * ·) (congrFun (hrs i) o)

end MFTower
