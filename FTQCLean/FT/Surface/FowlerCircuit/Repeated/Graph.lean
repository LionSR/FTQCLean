/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.LineKinds
import FTQCLean.FT.Surface.FowlerCircuit.Repeated.Ancillas
import FTQCLean.FT.Noise.Models.TimedOperation

/-!
# The matching graph of the circuit with repeated measurements

The detectors of the memory experiment on the circuit of `1009.3686`, Fig. 1, whose ancillas are
measured and not reset. Every fault of the circuit, and every wrong report of a measurement, flips
the detectors at the ends of one line. The lines are those of Fowler's circuit and the *long* lines
`(t, X, Y)`, `(t + 2, X, Y)`: a report that is wrong in round `t` changes the outcome of the check
in the rounds `t` and `t + 1`, and hence flips two detectors.

The set `S` contains the measurements whose reports can be wrong. For `S = ∅` there are no long
lines.

## Main definitions

* `RepeatedReport`: the measurements of the circuit.
* `repeatedDetectors b m T`: the detectors and the logical operator.
* `repeatedProblem b m T S`: the detector error model.
* `repeatedGraph b m T S`: its matching graph.

## Main statements

* `isPatchGraph_repeatedGraph`: the lines have the kinds of `LineKinds.lean`.
* `repeated_cleanDetObsProb_eq`: without noise all detectors and the logical operator are `0`.
-/

open Finset Matrix TimedCircuit ComposableFT QuantumCircuit

namespace FowlerCircuit

variable {m T n : ℕ} {b : CheckBasis}

/-! ### Detectors and observable -/

/-- The outcomes of the detector `d`, by the roles of the qubits: the check in the rounds `t - 2`
and `t`. For `t ≥ T` the data qubits at the end replace the outcomes of later rounds: the detector
`T + 1` compares the last outcome of the check, which is the parity of the values of the rounds
`T - 1` and `T`, with the data qubits. -/
def repeatedDetParity (d : Det m T) (n : ℕ) : Qubit m 0 → F2
  | .za _ i Y => if n % 8 = 7 ∧ i = d.2.1 ∧ Y = d.2.2 ∧
      (d.1.val = n / 8 ∨ d.1.val = min (n / 8 + 2) (T + 1)) then 1 else 0
  | .h X Y => if n = 8 * T + 7 then detParity d (.h X Y : Qubit m T) else 0
  | .v i Y => if n = 8 * T + 7 then detParity d (.v i Y : Qubit m T) else 0
  | .xa _ _ _ => 0

/-- The outcomes of the observable, by the roles of the qubits. -/
def repeatedObsParity (T n : ℕ) (q : Qubit m 0) : F2 := if n = 8 * T + 7 then obsParity q else 0

open Classical in
theorem repeatedDetParity_eq (d : Det m T) (hn : n < 8 * T + 8) (q : Qubit m 0) :
    repeatedDetParity d n (q.role b) =
      repeatedWeight b T (fun v => if v ∈ ({detPos d} : Set _) then 1 else 0) n q := by
  have h2 : ∀ {p p' r : Prop} [Decidable p] [Decidable p'] [Decidable r], ¬ (p ∧ p') →
      (r ↔ p ∨ p') → (if r then (1 : F2) else 0) = (if p then 1 else 0) + if p' then 1 else 0 := by
    intro p p' r _ _ _ h h'
    by_cases hp : p <;> by_cases hp' : p' <;> simp_all
  have hr := isRead_role (T := T) (n := n) (b := b) (q := q)
  rw [repeatedWeight]
  generalize q.role b = q' at hr ⊢
  cases q' with
  | h X Y =>
    refine ite_congr (propext hr) (fun h => ?_) fun _ => rfl
    have h1 := detParity_eq (b := b) d (.h X Y)
    rw [show n = measStep (.h X Y : Qubit m T) from hr.2 h]
    exact h1
  | v i Y =>
    refine ite_congr (propext hr) (fun h => ?_) fun _ => rfl
    have h1 := detParity_eq (b := b) d (.v i Y)
    rw [show n = measStep (.v i Y : Qubit m T) from hr.2 h]
    exact h1
  | xa r X Y => rw [reportLink, Option.elim_none, ite_self]; rfl
  | za r i Y =>
    obtain ⟨t, i', Y'⟩ := d
    have hr' : n % 8 = 7 ↔ IsRead T n q := hr
    by_cases h : IsRead T n q
    · have h7 := hr'.2 h
      rw [ite_eq_left h, reportLink, Option.elim_some, endSum_mk, repeatedDetParity]
      refine h2 ?_ ?_ <;>
        simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq, Fin.ext_iff] <;> omega
    · rw [ite_eq_right h, repeatedDetParity, ite_eq_right fun h' => h (hr'.1 h'.1)]

open Classical in
theorem repeatedObsParity_eq (q : Qubit m 0) :
    repeatedObsParity T n (q.role b) =
      repeatedWeight b T (fun v => if v ∈ boundaryA then 1 else 0) n q := by
  have hr := isRead_role (T := T) (n := n) (b := b) (q := q)
  rw [repeatedWeight]
  generalize q.role b = q' at hr ⊢
  cases q' with
  | h X Y =>
    refine ite_congr (propext hr) (fun h => ?_) fun _ => rfl
    have h1 := obsParity_eq (b := b) (.h X Y : Qubit m T)
    rw [show n = measStep (.h X Y : Qubit m T) from hr.2 h]
    exact h1
  | v i Y =>
    refine ite_congr (propext hr) (fun h => ?_) fun _ => rfl
    have h1 := obsParity_eq (b := b) (.v i Y : Qubit m T)
    rw [show n = measStep (.v i Y : Qubit m T) from hr.2 h]
    exact h1
  | xa r X Y => rw [reportLink, Option.elim_none, ite_self]; exact ite_self _
  | za r i Y =>
    have h0 : ¬ ((i.val : ℤ) + 1 = 0) := by omega
    have h1 : repeatedObsParity T n (.za r i Y) = 0 := ite_self _
    rw [h1, reportLink, Option.elim_some, endSum_mk]
    simp [boundaryA, h0]

theorem _root_.TimedCircuit.IsStepRegion.congr_weight {ι : Type} [DecidableEq ι]
    {C : TimedCircuit ι} {φ : ℕ → ι → CheckBasis} {u u' R : ℕ → ι → F2}
    (h : C.IsStepRegion φ u R) (hu : ∀ n < C.N, u n = u' n) : C.IsStepRegion φ u' R :=
  ⟨h.last, fun n hn op hop => hu n hn ▸ h.pull n hn op hop, h.stay⟩

open Classical in
theorem isStepRegion_repeatedDetParity (d : Det m T) :
    (repeatedCircuit b m T).IsStepRegion (fun _ _ => b)
      (fun n q => repeatedDetParity d n (q.role b))
      (repeatedRegion b T fun v => if v ∈ ({detPos d} : Set _) then 1 else 0) := by
  have := d.2.1.isLt
  refine (isStepRegion_repeated (a := 0) (a' := 0) (fun t Y => ?_) fun t Y => ?_).congr_weight
    fun n hn => funext fun q => (repeatedDetParity_eq d hn q).symm
  all_goals
    refine ite_eq_right ?_
    simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq]
    omega

open Classical in
theorem isStepRegion_repeatedObsParity :
    (repeatedCircuit b m T).IsStepRegion (fun _ _ => b)
      (fun n q => repeatedObsParity T n (q.role b))
      (repeatedRegion b T fun v => if v ∈ boundaryA then 1 else 0) := by
  refine (isStepRegion_repeated (a := 1) (a' := 0) (fun t Y => ?_) fun t Y => ?_).congr_weight
    fun n _ => funext fun q => (repeatedObsParity_eq q).symm
  · simp [boundaryA]
  · refine ite_eq_right ?_
    simp only [boundaryA, Set.mem_ofPred_eq]
    omega

/-- **The detectors and the observable** of the memory experiment in the basis `b`. -/
noncomputable def repeatedDetectors (b : CheckBasis) (m T : ℕ) :
    DetectorData (repeatedCircuit b m T).flat (Det m T) (Fin 1) where
  det := fun d => (repeatedCircuit b m T).stepMask fun n q => repeatedDetParity d n (q.role b)
  obs := fun _ => (repeatedCircuit b m T).stepMask fun n q => repeatedObsParity T n (q.role b)

/-- The measurements of the circuit, by the step, the basis and the qubit. -/
abbrev RepeatedReport (b : CheckBasis) (m T : ℕ) : Type := (repeatedCircuit b m T).Report

variable {S : Finset (RepeatedReport b m T)}

/-- **The detector error model** of the memory experiment in the basis `b`, where the reports of the
measurements in `S` can be wrong. -/
noncomputable abbrev repeatedProblem (b : CheckBasis) (m T : ℕ)
    (S : Finset (RepeatedReport b m T)) :
    DistProblem (Det m T) (Fin 1) ((repeatedCircuit b m T).Mech ⊕ S) :=
  dem (repeatedCircuit b m T).flat (repeatedDetectors b m T) ((repeatedCircuit b m T).reportModel S)

/-! ### The matching graph -/

/-- The line of a fault. -/
noncomputable def repeatedLab (S : Finset (RepeatedReport b m T)) :
    (repeatedCircuit b m T).Mech ⊕ S → Option (Sym2 (ℤ × ℤ × ℤ)) :=
  Sum.elim (fun μ => ((repeatedCircuit b m T).wire (fun _ _ => b) μ).bind fun w =>
      wireLink b T w.1 (w.2.role b))
    fun s => if s.val.op ∈ (repeatedCircuit b m T).ops s.val.1 then
      reportLink b T s.val.1 (s.val.2.2.role b) else none

theorem mem_box_of_reportLink {q : Qubit m 0} (hn : n < 8 * T + 8) {e : Sym2 (ℤ × ℤ × ℤ)}
    (he : reportLink b T n q = some e) {x : ℤ × ℤ × ℤ} (hx : x ∈ e) :
    (0 ≤ x.1 ∧ x.1 ≤ T + 1) ∧ (0 ≤ x.2.1 ∧ x.2.1 ≤ m + 1) ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ m := by
  cases q with
  | h X Y => exact mem_box_of_link (q := (.h X Y : Qubit m T)) he hx
  | v i Y => exact mem_box_of_link (q := (.v i Y : Qubit m T)) he hx
  | xa r X Y => exact absurd he (by simp [reportLink])
  | za r i Y =>
    obtain rfl := Option.some_injective _ he
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp only <;> omega

theorem mem_box_of_repeatedLab {μ : (repeatedCircuit b m T).Mech ⊕ S} {e : Sym2 (ℤ × ℤ × ℤ)}
    (h : repeatedLab S μ = some e) {x : ℤ × ℤ × ℤ} (hx : x ∈ e) :
    (0 ≤ x.1 ∧ x.1 ≤ T + 1) ∧ (0 ≤ x.2.1 ∧ x.2.1 ≤ m + 1) ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ m := by
  rcases μ with μ | s
  · obtain ⟨w, -, he⟩ := Option.bind_eq_some_iff.1 h
    exact mem_box_of_link (Option.ite_none_right_eq_some.1 he).2 hx
  · exact mem_box_of_reportLink s.val.1.isLt (Option.ite_none_right_eq_some.1 h).2 hx

/-- **The matching graph of the circuit**: every fault flips the detectors at the ends of one line,
and it flips the observable iff exactly one end of the line lies on the boundary `X = 0`. -/
noncomputable def repeatedGraph (b : CheckBasis) (m T : ℕ) (S : Finset (RepeatedReport b m T)) :
    MatchingGraph (repeatedProblem b m T S) (ℤ × ℤ × ℤ) where
  pos := detPos
  A := boundaryA
  B := boundaryB m
  lab := repeatedLab S
  H_eq d μ := by
    refine ((isStepRegion_repeatedDetParity d).stepMask_dotProduct_flipVec S μ).trans ?_
    rcases μ with μ | s
    · simp only [Sum.elim_inl, repeatedLab]
      cases (repeatedCircuit b m T).wire (fun _ _ => b) μ with
      | none => rfl
      | some w => simp only [Option.elim_some, Option.bind_some, repeatedRegion, endSum_ite]
    · simp only [Sum.elim_inr, repeatedLab]
      split_ifs with h
      · rw [repeatedDetParity_eq d s.val.1.isLt, repeatedWeight,
          ite_eq_left (mem_repeatedCircuit_ops.1 h).2, endSum_ite]
      · rfl
  L_eq o μ := by
    refine (isStepRegion_repeatedObsParity.stepMask_dotProduct_flipVec S μ).trans ?_
    rcases μ with μ | s
    · simp only [Sum.elim_inl, repeatedLab]
      cases (repeatedCircuit b m T).wire (fun _ _ => b) μ with
      | none => rfl
      | some w => simp only [Option.elim_some, Option.bind_some, repeatedRegion, endSum_ite]
    · simp only [Sum.elim_inr, repeatedLab]
      split_ifs with h
      · rw [repeatedObsParity_eq, repeatedWeight,
          ite_eq_left (mem_repeatedCircuit_ops.1 h).2, endSum_ite]
      · rfl
  interior μ e he x hx hA hB := by
    obtain ⟨ht, hX, hY⟩ := mem_box_of_repeatedLab he hx
    exact exists_detPos ht hX hY hA hB
  pos_notMem d := by
    have := d.2.1.isLt
    simp only [detPos, boundaryA, boundaryB, Set.mem_union, Set.mem_ofPred_eq]
    omega

/-- The lines of the wires have the twelve directions of `Threshold.lean`. -/
theorem sub_mem_directions_of_link {q : Qubit m T} {u v : ℤ × ℤ × ℤ}
    (h : link b n q = some s(u, v)) : v - u ∈ directions b := by
  have key : ∀ a a' : ℤ × ℤ × ℤ, a' - a ∈ directions b → s(a, a') = s(u, v) →
      v - u ∈ directions b := by
    intro a a' hab he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact neg_sub a' a ▸ neg_mem_directions _ hab
  have hd : ∀ x ∈ ({(0, 1, 0), (1, 1, 0), (0, 0, 1), (1, 0, 1), (1, 0, 0)} : Finset (ℤ × ℤ × ℤ)),
      x ∈ directions b := by cases b <;> decide
  have hl := lag_mem b
  cases q with
  | h X Y =>
    refine key _ _ (hd _ ?_) (link_h_eq_some.1 h).2
    rcases (by omega : (n + (7 - lag b)) / 8 = (n + lag b) / 8 ∨
      (n + (7 - lag b)) / 8 = (n + lag b) / 8 + 1) with h | h <;> simp [h]
  | v i Y =>
    refine key _ _ (hd _ ?_) (link_v_eq_some.1 h).2
    rcases (by omega : (n + (2 + lag b)) / 8 = (n + (5 - lag b)) / 8 ∨
      (n + (2 + lag b)) / 8 = (n + (5 - lag b)) / 8 + 1) with h | h <;> simp [h]
  | za r i Y => exact key _ _ (hd _ (by simp [Prod.ext_iff])) (link_za_eq_some.1 h).2
  | xa r X Y =>
    cases b
    · rcases link_xa_X_eq_some.1 h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
        exact key _ _ (by simp [directions, positiveDirections, orient]) h
    · rcases link_xa_Z_eq_some.1 h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
        exact key _ _ (by simp [directions, positiveDirections, orient]) h

theorem sub_mem_lineDirections_of_reportLink (hn : n < 8 * T + 8) {q : Qubit m 0}
    {u v : ℤ × ℤ × ℤ} (h : reportLink b T n q = some s(u, v)) : v - u ∈ lineDirections b := by
  cases q with
  | h X Y =>
    exact directions_subset_lineDirections
      (sub_mem_directions_of_link (q := (.h X Y : Qubit m T)) h)
  | v i Y =>
    exact directions_subset_lineDirections
      (sub_mem_directions_of_link (q := (.v i Y : Qubit m T)) h)
  | xa r X Y => exact absurd h (by simp [reportLink])
  | za r i Y =>
    have hd : (2, 0, 0) ∈ lineDirections b ∧ (1, 0, 0) ∈ lineDirections b := by
      cases b <;> decide
    have h1 : ((((min (n / 8 + 2) (T + 1) : ℕ) : ℤ), (i : ℤ) + 1, (Y : ℤ)) : ℤ × ℤ × ℤ) -
        (((n / 8 : ℕ) : ℤ), (i : ℤ) + 1, (Y : ℤ)) ∈ lineDirections b := by
      rcases (by omega : min (n / 8 + 2) (T + 1) = n / 8 + 2 ∨
        min (n / 8 + 2) (T + 1) = n / 8 + 1) with h | h
      · rw [h]; convert hd.1 using 1; simp; rfl
      · rw [h]; convert hd.2 using 1; simp; rfl
    rcases Sym2.eq_iff.1 (Option.some_injective _ h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · have h2 := neg_mem_lineDirections _ h1
      rwa [neg_sub] at h2

/-- The lines of the circuit lie in the patch and have the kinds of `LineKinds.lean`. -/
theorem isPatchGraph_repeatedGraph : IsPatchGraph b m T (repeatedGraph b m T S) where
  A_eq := rfl
  B_eq := rfl
  dir μ u v h := by
    rcases μ with μ | s
    · obtain ⟨w, -, he⟩ := Option.bind_eq_some_iff.1 h
      exact directions_subset_lineDirections
        (sub_mem_directions_of_link (Option.ite_none_right_eq_some.1 he).2)
    · exact sub_mem_lineDirections_of_reportLink s.val.1.isLt (Option.ite_none_right_eq_some.1 h).2
  box _ _ h _ hx := ⟨(mem_box_of_repeatedLab h hx).1, (mem_box_of_repeatedLab h hx).2.2⟩

/-- Without wrong reports there are no long lines. -/
theorem sub_mem_directions_of_repeatedGraph {u v : ℤ × ℤ × ℤ}
    {μ : (repeatedCircuit b m T).Mech ⊕ (∅ : Finset (RepeatedReport b m T))}
    (h : (repeatedGraph b m T ∅).lab μ = some s(u, v)) : v - u ∈ directions b := by
  rcases μ with μ | s
  · obtain ⟨w, -, he⟩ := Option.bind_eq_some_iff.1 h
    exact sub_mem_directions_of_link (Option.ite_none_right_eq_some.1 he).2
  · exact absurd s.property (notMem_empty _)

/-! ### The noiseless circuit -/

/-- **The input state** of the memory experiment: every qubit is in the state `0` of the basis in
which it is prepared. -/
noncomputable def repeatedInput (b : CheckBasis) (m : ℕ) :
    Matrix (Qubit m 0 → F2) (Qubit m 0 → F2) ℂ :=
  vecMulVec (productKet (checkBasis b)) (star (productKet (checkBasis b)))

theorem checkBasis_eq_of_repeatedRegion_ne_zero {f : ℤ × ℤ × ℤ → F2} {q : Qubit m 0}
    (h : repeatedRegion b T f 0 q ≠ 0) : b = checkBasis b q := by
  rw [repeatedRegion_eq (by omega)] at h
  cases b <;> cases q
  case X.za r i Y =>
    exact (h (potential_xa_eq_zero f (by simp) (by simp) (by simp) _ _)).elim
  case Z.xa r X Y =>
    exact (h (potential_xa_eq_zero f (by simp) (by simp) (by simp) _ _)).elim
  all_goals rfl

/-- **Without noise, all detectors and the logical operator are `0`** with certainty. -/
theorem repeated_cleanDetObsProb_eq (x : (Det m T → F2) × (Fin 1 → F2)) :
    FlatCircuit.cleanDetObsProb (repeatedCircuit b m T).flat (repeatedDetectors b m T)
      (repeatedInput b m) x = if x = (0, 0) then 1 else 0 :=
  IsStepRegion.cleanDetObsProb_eq (repeatedDetectors b m T)
    (ud := fun d n q => repeatedDetParity d n (q.role b))
    (uo := fun _ n q => repeatedObsParity T n (q.role b)) (fun _ => rfl) (fun _ => rfl)
    isStepRegion_repeatedDetParity (fun _ => isStepRegion_repeatedObsParity)
    (fun _ _ h => checkBasis_eq_of_repeatedRegion_ne_zero h)
    (fun _ _ h => checkBasis_eq_of_repeatedRegion_ne_zero h) x

end FowlerCircuit
