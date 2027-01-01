/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Wires.FinalAdaptive
/-!
# Words that end with the measurement of every qubit (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): in a protocol without measurement the qubits are
measured at the end of the computation only. Here these measurements are written as letters of
the word: every qubit is measured into a record slot of its own, and the outcome is read from
the records only. In the circuit without measurement of the word (`MFGad.awCT`) a measurement is
a copy of the qubit onto a bit; so its noise is that of the other locations, and nothing is read
from a qubit.

## Main definitions

* `CRec.liftLet`: a letter on a larger set of record slots.
* `CRec.measWord`: an adaptive word followed by the measurement of every qubit.
* `CRec.plainWord`: a Clifford+`T` word followed by the measurement of every qubit.

## Main statements

* `CRec.awLaw_measWord`: the records of the longer word have the outcome law of the word.
* `CRec.awLaw_plainWord`: the same for a Clifford+`T` word.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definition 10.1.
-/

open Finset Matrix

namespace CRec

open HilbertMB HilbertMB.MemTower.FProg MagicRealize CSSTower

variable {Q R N : Type}

/-- **A letter on the record slots `R ⊕ N`**: the letter acts on the slots of `R`. -/
def liftLet : ALetter Q R → ALetter Q (R ⊕ N)
  | .gate a => .gate a
  | .meas q s => .meas q (Sum.inl s)
  | .sc q f => .sc q fun ρ => f fun s => ρ (Sum.inl s)

/-- The slot written by a letter on the larger set of slots. -/
theorem slot_liftLet (a : ALetter Q R) : (liftLet (N := N) a).slot = a.slot.map Sum.inl := by
  cases a <;> rfl

/-- The slots written by a word on the larger set of slots. -/
theorem filterMap_slot_map_liftLet (l : List (ALetter Q R)) :
    (l.map (liftLet (N := N))).filterMap ALetter.slot =
      (l.filterMap ALetter.slot).map Sum.inl := by
  rw [List.filterMap_map, List.map_filterMap]
  exact congrArg (List.filterMap · l) (funext slot_liftLet)

variable [Fintype Q]

/-- **An adaptive word followed by the measurement of every qubit**, the qubit `q` into the
record slot `q` (Gottesman, Section 15.3.1: the measurements at the end of the computation). -/
noncomputable def measWord (l : List (ALetter Q R)) : List (ALetter Q (R ⊕ Q)) :=
  l.map liftLet ++ (univ : Finset Q).toList.map fun q => .meas q (Sum.inr q)

/-- Every record slot is written once by the word followed by the measurements, if this holds
for the word. -/
theorem nodup_slot_measWord {l : List (ALetter Q R)}
    (h : (l.filterMap ALetter.slot).Nodup) :
    ((measWord l).filterMap ALetter.slot).Nodup := by
  have h2 : ((univ : Finset Q).toList.map fun q => (ALetter.meas q (Sum.inr q) :
      ALetter Q (R ⊕ Q))).filterMap ALetter.slot = (univ : Finset Q).toList.map Sum.inr := by
    rw [List.filterMap_map, ← List.filterMap_eq_map]
    rfl
  rw [measWord, List.filterMap_append, filterMap_slot_map_liftLet, h2, List.nodup_append]
  refine ⟨h.map Sum.inl_injective, (Finset.nodup_toList _).map Sum.inr_injective, ?_⟩
  intro a ha b hb hab
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hb
  exact Sum.inl_ne_inr hab

omit [Fintype Q] in
/-- A word whose letters write distinct record slots writes every slot at most once. -/
theorem slotsInj_get {R' : Type} {l : List (ALetter Q R')}
    (h : (l.filterMap ALetter.slot).Nodup) : SlotsInj l.get := fun i j _ hi hj =>
  Fin.ext (eq_of_nodup_filterMap h i.isLt j.isLt hi hj)

variable [DecidableEq Q]

/-- The steps of a word given as a list. -/
theorem wordB_get (l : List (ALetter Q R)) : wordB l.get = l.map ALetter.toB := by
  change (List.finRange _).map (ALetter.toB ∘ l.get) = _
  rw [← List.map_map, List.map_get_finRange]

variable [Fintype R] [DecidableEq R]

/-- **The branches of a word on a larger set of record slots**: the new slots hold `0`. -/
theorem brRun_map_liftLet [Fintype N] [DecidableEq N] (l : List (ALetter Q R)) (ρ : R ⊕ N → F2)
    (x : Q → F2) :
    brRun ((l.map liftLet).map ALetter.toB) ρ x =
      if (fun q => ρ (Sum.inr q)) = 0 then
        brRun (l.map ALetter.toB) (fun s => ρ (Sum.inl s)) x else 0 := by
  induction l using List.reverseRecOn generalizing ρ x with
  | nil =>
    have h : ρ = 0 ↔ (fun q => ρ (Sum.inr q)) = 0 ∧ (fun s => ρ (Sum.inl s)) = 0 := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        funext z
        cases z with
        | inl s => exact congrFun h2 s
        | inr q => exact congrFun h1 q
    simp only [List.map_nil, brRun, List.foldl_nil, h]
    split_ifs <;> simp_all
  | append_singleton l a ih =>
    rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      brRun_append_singleton, List.map_append, List.map_singleton, brRun_append_singleton]
    have hv : ∀ ρ : R ⊕ N → F2, brRun ((l.map liftLet).map ALetter.toB) ρ =
        if (fun q => ρ (Sum.inr q)) = 0 then
          brRun (l.map ALetter.toB) (fun s => ρ (Sum.inl s)) else 0 := by
      intro ρ
      funext x
      rw [ih]
      split_ifs <;> rfl
    cases a with
    | gate a =>
      simp only [liftLet, ALetter.toB, bStep, hv]
      split_ifs
      · rfl
      · rw [mulVec_zero, Pi.zero_apply]
    | sc q f =>
      simp only [liftLet, ALetter.toB, bStep, hv]
      by_cases h2 : (fun q => ρ (Sum.inr q)) = 0
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2, mulVec_zero, Pi.zero_apply]
    | meas q s =>
      simp only [liftLet, ALetter.toB, bStep, hv]
      have e1 : (fun q' => Function.update ρ (Sum.inl s) 0 (Sum.inr q')) =
          fun q' => ρ (Sum.inr q') := by
        funext q'
        exact Function.update_of_ne Sum.inr_ne_inl _ _
      have e2 : (fun s' => Function.update ρ (Sum.inl s) 0 (Sum.inl s')) =
          Function.update (fun s' => ρ (Sum.inl s')) s 0 := by
        funext s'
        by_cases hs : s' = s
        · subst hs
          simp
        · rw [Function.update_of_ne hs, Function.update_of_ne (Sum.inl_injective.ne hs)]
      rw [e1, e2]
      split_ifs <;> rfl

omit [Fintype R] in
/-- **The branches after the measurement of distinct qubits** into slots of their own: the
branch with the records `ρ` is supported on the register states with these outcomes. -/
theorem foldl_meas_apply (Ψ : (R ⊕ Q → F2) → (Q → F2) → ℂ) (qs : List Q) (hq : qs.Nodup)
    (ρ : R ⊕ Q → F2) (x : Q → F2) :
    (qs.map fun q => (BStep.meas q (Sum.inr q) : BStep Q (R ⊕ Q))).foldl
        (fun Ψ a => bStep a Ψ) Ψ ρ x =
      if ∀ q ∈ qs, x q = ρ (Sum.inr q) then
        Ψ (Sum.elim (fun s => ρ (Sum.inl s)) fun q => if q ∈ qs then 0 else ρ (Sum.inr q)) x
      else 0 := by
  induction qs using List.reverseRecOn generalizing ρ with
  | nil =>
    simp only [List.map_nil, List.foldl_nil, List.not_mem_nil, false_imp_iff, implies_true,
      ite_true, ite_false]
    congr 1
    funext z
    cases z <;> rfl
  | append_singleton qs q ih =>
    obtain ⟨hq1, -, hq2⟩ := List.nodup_append.1 hq
    have hqn : q ∉ qs := fun h => hq2 q h q (List.mem_singleton_self q) rfl
    rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (if x q = ρ (Sum.inr q) then _ else 0) = _
    rw [ih hq1]
    have e1 : (∀ q' ∈ qs, x q' = Function.update ρ (Sum.inr q) 0 (Sum.inr q')) ↔
        ∀ q' ∈ qs, x q' = ρ (Sum.inr q') := by
      refine forall₂_congr fun q' hq' => ?_
      rw [Function.update_of_ne (Sum.inr_injective.ne fun e : q' = q => hqn (e ▸ hq'))]
    have e2 : (Sum.elim (fun s => Function.update ρ (Sum.inr q) 0 (Sum.inl s))
        fun q' => if q' ∈ qs then 0 else Function.update ρ (Sum.inr q) 0 (Sum.inr q') :
          R ⊕ Q → F2) =
        (Sum.elim (fun s => ρ (Sum.inl s))
          fun q' => if q' ∈ qs ++ [q] then 0 else ρ (Sum.inr q') : R ⊕ Q → F2) := by
      funext z
      cases z with
      | inl s =>
        simp only [Sum.elim_inl]
        exact Function.update_of_ne Sum.inl_ne_inr _ _
      | inr q' =>
        simp only [Sum.elim_inr, List.mem_append, List.mem_singleton]
        by_cases h1 : q' = q
        · subst h1
          simp
        · rw [Function.update_of_ne (Sum.inr_injective.ne h1)]
          simp [h1]
    rw [e2]
    simp only [e1, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
    split_ifs <;> simp_all

/-- **The branches of a word followed by the measurement of every qubit**: the register is in
the basis state of the outcomes, with the amplitude of the word. -/
theorem brRun_measWord (l : List (ALetter Q R)) (ρ : R ⊕ Q → F2) (x : Q → F2) :
    brRun ((measWord l).map ALetter.toB) ρ x =
      if x = fun q => ρ (Sum.inr q) then
        brRun (l.map ALetter.toB) (fun s => ρ (Sum.inl s)) x else 0 := by
  rw [measWord, List.map_append, brRun_append, List.map_map (g := ALetter.toB)
    (f := fun q => ALetter.meas q (Sum.inr q))]
  refine (foldl_meas_apply _ (univ : Finset Q).toList (Finset.nodup_toList _) ρ x).trans ?_
  have h : (∀ q ∈ (univ : Finset Q).toList, x q = ρ (Sum.inr q)) ↔
      x = fun q => ρ (Sum.inr q) := by
    simp [funext_iff]
  have h0 : ∀ q : Q, (if q ∈ (univ : Finset Q).toList then (0 : F2) else ρ (Sum.inr q)) = 0 :=
    fun q => ite_eq_left (mem_toList.2 (mem_univ q))
  simp only [h, h0, brRun_map_liftLet, Sum.elim_inl, Sum.elim_inr]
  by_cases h1 : x = fun q => ρ (Sum.inr q)
  · rw [ite_eq_left h1, ite_eq_left h1]
    exact ite_eq_left rfl
  · rw [ite_eq_right h1, ite_eq_right h1]

/-- **The records of a word followed by the measurement of every qubit have the outcome law of
the word** (Gottesman, Section 15.3.1): the final outcomes are read from the records. -/
theorem awLaw_measWord {Out : Type} [DecidableEq Out] (l : List (ALetter Q R))
    (rd : (Q → F2) → (R → F2) → Out) :
    awLaw (measWord l).get
        (fun _ ρ => rd (fun q => ρ (Sum.inr q)) fun s => ρ (Sum.inl s)) =
      awLaw l.get rd := by
  funext o
  rw [awLaw, awLaw, brLaw, brLaw, wordB_get, wordB_get]
  rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow R Q F2).symm _ _ fun _ => rfl,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun ρ _ => sum_congr rfl fun y _ => ?_
  have h : ∀ x, brRun ((measWord l).map ALetter.toB)
      ((Equiv.sumArrowEquivProdArrow R Q F2).symm (ρ, y)) x =
        if x = y then brRun (l.map ALetter.toB) ρ x else 0 := fun x => brRun_measWord l _ x
  simp only [h]
  rw [Fintype.sum_eq_single y fun x hx => ?_]
  · simp only [ite_true]
    rfl
  · simp only [hx, ite_false, norm_zero]
    simp

/-! ### Clifford+`T` words -/

/-- The branches of a word of gates: the branch with every record `0` is the word applied to
`|0…0⟩`. -/
theorem brRun_gates (gl : List (RGate Q)) (ρ : R → F2) :
    brRun ((gl.map (ALetter.gate (R := R))).map ALetter.toB) ρ =
      if ρ = 0 then (gl.reverse.map RGate.mat).prod *ᵥ Pi.single 0 1 else 0 := by
  induction gl using List.reverseRecOn with
  | nil =>
    funext x
    simp only [List.map_nil, brRun, List.foldl_nil, List.reverse_nil, List.prod_nil, one_mulVec]
    by_cases h : ρ = 0
    · simp [h, Pi.single_apply]
    · simp [h]
  | append_singleton gl a ih =>
    rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      brRun_append_singleton]
    change a.mat *ᵥ brRun _ ρ = _
    rw [ih, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.prod_cons, ← mulVec_mulVec]
    split_ifs
    · rfl
    · exact mulVec_zero _

/-- **A Clifford+`T` word followed by the measurement of every qubit**, the qubit `q` into the
record slot `q`. -/
noncomputable def plainWord (gl : List (RGate Q)) : List (ALetter Q (Empty ⊕ Q)) :=
  measWord (gl.map ALetter.gate)

omit [DecidableEq Q] in
/-- Every record slot is written once by a word of gates followed by the measurements. -/
theorem nodup_slot_plainWord (gl : List (RGate Q)) :
    ((plainWord gl).filterMap ALetter.slot).Nodup := by
  refine nodup_slot_measWord ?_
  have h : (gl.map (ALetter.gate (R := Empty))).filterMap ALetter.slot = [] := by
    simp [List.filterMap_map, List.filterMap_eq_nil_iff, ALetter.slot]
  rw [h]
  exact List.nodup_nil

/-- **The records of a Clifford+`T` word followed by the measurement of every qubit have the
measurement distribution of the word** (Gottesman, Section 15.3.1). -/
theorem awLaw_plainWord (gl : List (RGate Q)) :
    awLaw (plainWord gl).get (fun _ ρ q => ρ (Sum.inr q)) = wordLaw gl := by
  have h := awLaw_measWord (gl.map (ALetter.gate (R := Empty)))
    (fun (x : Q → F2) (_ : Empty → F2) => x)
  refine h.trans ?_
  funext o
  rw [awLaw, brLaw, wordB_get, Fintype.sum_eq_single (0 : Empty → F2)
    fun ρ hρ => absurd (Subsingleton.elim ρ 0) hρ, Fintype.sum_eq_single o fun x hx => ?_]
  · rw [ite_eq_left rfl, brRun_gates, ite_eq_left rfl]
    simp only [wordLaw, CompilingBudget.born, CompilingBudget.circuitOut]
    congr 2
  · rw [ite_eq_right hx]

end CRec
