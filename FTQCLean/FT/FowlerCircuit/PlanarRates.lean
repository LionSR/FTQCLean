/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.PlanarLines
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The error rates of the lines of the planar surface code

The probability of a line of the matching graph is the total probability of the single errors
assigned to it (Fowler `1206.0800`, p. 3). This file computes these totals for the circuit of
`PlanarFaults.lean`, in which every operation fails with probability `p`.

The errors on one line are told apart by their *kind*: the type of the failing operation (for a gate
its layer and the type of its check) and the Pauli error. So the rate of a line is the sum of the
rates of the kinds that occur on it. For a cycle with `prep` preparation steps and `single`
single-qubit steps before and after the `CNOT` layers, the largest rate is that of the horizontal
lines at equal times,

`8 · 4 p / 15 + (prep + 2 single + 1) · 2 p / 3 = (14 / 5 + (2 prep + 4 single) / 3) p`:

eight pairs of a gate and a type of error of the gate, each with four Pauli errors of rate `p / 15`,
and two of the three Pauli errors on the idle data qubit in every other step.

## Main definitions

* `PlanarCode.Cycle.lineRate`: the constant `14 / 5 + (2 prep + 4 single) / 3`.
* `PlanarCode.Kind`, `PlanarCode.Fault.kind`: the kind of an error.

## Main results

* `PlanarCode.sum_rate_line_le`: **every line has rate at most `lineRate · p`**.
* `PlanarCode.sum_rate_line_eq`: a horizontal line in the bulk has rate exactly `lineRate · p`.
* `PlanarCode.Cycle.lineRate_nondemolition`, `PlanarCode.Cycle.lineRate_standard`: the constant is
  `14 / 5` for the circuit of `1009.3686` and `24 / 5` for the circuit drawn in `1206.0800`.
-/

open Finset

namespace PlanarCode

variable {m C T : ℕ} {cyc : Cycle}

/-- The largest rate of a line, in units of the failure probability of an operation. -/
noncomputable def Cycle.lineRate (cyc : Cycle) : ℝ := 14 / 5 + (2 * cyc.prep + 4 * cyc.single) / 3

/-- For the circuit of `1009.3686` the largest rate of a line is `14 p / 5`, the value that Fowler
(`1206.0800`, p. 4) quotes for that circuit. -/
theorem Cycle.lineRate_nondemolition : Cycle.nondemolition.lineRate = 14 / 5 := by
  norm_num [Cycle.lineRate, Cycle.nondemolition]

/-- For the circuit drawn in Fowler `1206.0800`, Fig. 2, with preparation and Hadamard steps, the
largest rate of a line is `24 p / 5`. -/
theorem Cycle.lineRate_standard : Cycle.standard.lineRate = 24 / 5 := by
  norm_num [Cycle.lineRate, Cycle.standard]

theorem Cycle.lineRate_pos (cyc : Cycle) : 0 < cyc.lineRate := by
  unfold Cycle.lineRate
  positivity

/-! ### Kinds of errors -/

/-- The kind of an error, everything that does not depend on the position in space and time: the
idle step, preparation step or single-qubit step with the Pauli error, the type of the check and the
layer of a gate with the Pauli error, and the type (ancilla or data) and layer of a resting qubit
with the Pauli error. The last two summands are the measurements of the ancillas and of the data. -/
abbrev Kind (cyc : Cycle) : Type :=
  (Fin cyc.idles × SinglePauliType) ⊕ Fin cyc.prep ⊕ (Fin cyc.single × SinglePauliType) ⊕
    ((Bool × Fin 4) × PairError) ⊕ ((Bool × Fin 4) × SinglePauliType) ⊕
    (Fin cyc.single × SinglePauliType) ⊕ Unit ⊕ Unit

/-- Whether a gate belongs to an `X`-check. -/
def Gate.isX : Gate m C → Bool
  | .xN _ _ => true
  | .xW _ _ => true
  | .xE _ _ => true
  | .xS _ _ => true
  | _ => false

/-- Whether a resting qubit is an ancilla. -/
def Rest.isAnc : Rest m C → Bool
  | .xW _ => true
  | .xE _ => true
  | .zN _ => true
  | .zS _ => true
  | _ => false

/-- The kind of an error. -/
def Fault.kind : Fault cyc m C T → Kind cyc
  | .idle _ i _ τ => .inl (i, τ)
  | .prep _ i _ => .inr (.inl i)
  | .before _ i _ τ => .inr (.inr (.inl (i, τ)))
  | .cnot _ g τ => .inr (.inr (.inr (.inl ((g.isX, g.layer), τ))))
  | .rest _ ρ τ => .inr (.inr (.inr (.inr (.inl ((ρ.isAnc, ρ.layer), τ)))))
  | .after _ i _ τ => .inr (.inr (.inr (.inr (.inr (.inl (i, τ))))))
  | .outcome _ _ => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
  | .final _ => .inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))

/-- The rate of an error in terms of its kind. -/
noncomputable def kindRate (p : ℝ) : Kind cyc → ℝ :=
  Sum.elim (fun _ => p / 3) (Sum.elim (fun _ => p) (Sum.elim (fun _ => p / 3)
    (Sum.elim (fun _ => p / 15) (Sum.elim (fun _ => p / 3) (Sum.elim (fun _ => p / 3)
      (Sum.elim (fun _ => p) (fun _ => p)))))))

theorem kindRate_kind (p : ℝ) (μ : Fault cyc m C T) : kindRate p μ.kind = μ.rate p := by
  cases μ <;> rfl

/-- The gate, given its line, the types of its check and its error, and its layer. -/
theorem Gate.eq_of_line {r r' : Fin T} {g g' : Gate m C} {x y : Bool} {e : Line m C T}
    (h : g.line r x y = some e) (h' : g'.line r' x y = some e) (hX : g.isX = g'.isX)
    (hl : g.layer = g'.layer) : r = r' ∧ g = g' := by
  cases g <;> cases g' <;> simp only [Gate.isX, Gate.layer, reduceCtorEq] at hX hl <;>
    first
    | exact absurd hl (by decide)
    | cases x <;> cases y <;>
        simp only [Gate.line, reduceCtorEq, Option.some.injEq] at h h' <;>
        (subst h; simp_all [Fin.ext_iff])

/-- The resting qubit, given its line, its type and its layer. -/
theorem Rest.eq_of_line {r r' : Fin T} {ρ ρ' : Rest m C} (h : ρ.line r = ρ'.line r')
    (hX : ρ.isAnc = ρ'.isAnc) (hl : ρ.layer = ρ'.layer) : r = r' ∧ ρ = ρ' := by
  cases ρ <;> cases ρ' <;> simp only [Rest.isAnc, Rest.layer, reduceCtorEq] at hX hl <;>
    first
    | exact absurd hl (by decide)
    | simp_all [Rest.line, Fin.ext_iff]

theorem ancLine_injective {r r' : Fin T} {a a' : Anc m C} {e : Line m C T}
    (h : ancLine r a = some e) (h' : ancLine r' a' = some e) : r = r' ∧ a = a' := by
  rcases a with a | a <;> rcases a' with a' | a' <;>
    simp only [ancLine, reduceCtorEq, Option.some.injEq] at h h'
  subst h
  simp_all [Prod.ext_iff]

theorem dataLine_injective {t t' : Fin (T + 1)} {q q' : Data m C}
    (h : dataLine t q = dataLine t' q') : t = t' ∧ q = q' := by
  rcases q with q | q <;> rcases q' with q' | q' <;> simp_all [dataLine, Prod.ext_iff]

/-- **On every line, the errors are determined by their kinds.** -/
theorem Fault.eq_of_kind {μ ν : Fault cyc m C T} {e : Line m C T} (h : μ.line = some e)
    (h' : ν.line = some e) (hk : μ.kind = ν.kind) : μ = ν := by
  cases μ <;> cases ν <;>
    simp only [Fault.kind, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at hk
  case idle.idle r i q τ r' i' q' τ' =>
    obtain ⟨rfl, rfl⟩ := hk
    simp only [Fault.line, Option.ite_none_right_eq_some, Option.some.injEq] at h h'
    obtain ⟨h1, h2⟩ := dataLine_injective (h.2.trans h'.2.symm)
    rw [Fin.castSucc_inj.1 h1, h2]
  case prep.prep r i a r' i' a' =>
    obtain ⟨h1, h2⟩ := ancLine_injective h h'
    rw [h1, h2, hk]
  case before.before r i a τ r' i' a' τ' =>
    simp only [Fault.line, Option.ite_none_right_eq_some] at h h'
    obtain ⟨h1, h2⟩ := ancLine_injective h.2 h'.2
    rw [h1, h2, hk.1, hk.2]
  case cnot.cnot r g τ r' g' τ' =>
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hk
    obtain ⟨h3, h4⟩ := Gate.eq_of_line h h' h1 h2
    rw [h3, h4]
  case rest.rest r ρ τ r' ρ' τ' =>
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hk
    simp only [Fault.line, Option.ite_none_right_eq_some, Option.some.injEq] at h h'
    obtain ⟨h3, h4⟩ := Rest.eq_of_line (h.2.trans h'.2.symm) h1 h2
    rw [h3, h4]
  case after.after r i a τ r' i' a' τ' =>
    simp only [Fault.line, Option.ite_none_right_eq_some] at h h'
    obtain ⟨h1, h2⟩ := ancLine_injective h.2 h'.2
    rw [h1, h2, hk.1, hk.2]
  case outcome.outcome r a r' a' =>
    obtain ⟨h1, h2⟩ := ancLine_injective h h'
    rw [h1, h2]
  case final.final q q' =>
    rw [(dataLine_injective ((Option.some.injEq _ _).mp (h.trans h'.symm))).2]

/-! ### The kinds that occur on a line -/

/-- The kinds of errors after a gate that occur on a line: the type of the check (`true` for an
`X`-check), the layer of the gate, and whether the error has an `X` part on the ancilla and on the
data qubit. -/
def GateOn : Line m C T → Bool → Fin 4 → Bool → Bool → Prop
  | .h i _ t, true, 0, true, false => i.val < m ∧ t.val < T
  | .h i _ t, true, 0, false, true => i.val < m ∧ t.val < T
  | .h i _ t, true, 1, true, true => i.val < m ∧ t.val < T
  | .h i _ t, true, 2, true, false => 0 < i.val ∧ 0 < t.val
  | .h i _ t, true, 3, false, true => 0 < i.val ∧ 0 < t.val
  | .h i _ t, true, 3, true, true => 0 < i.val ∧ 0 < t.val
  | .h _ _ t, false, 1, true, true => t.val < T
  | .h _ _ t, false, 2, false, true => 0 < t.val
  | .v _ _ t, false, 0, true, true => t.val < T
  | .v _ _ t, false, 3, false, true => 0 < t.val
  | .s i _ _, false, 0, true, false => 0 < i.val
  | .s _ _ _, false, 1, true, false => True
  | .s _ _ _, false, 2, true, false => True
  | .s i _ _, false, 3, true, false => i.val < m
  | .hs _ _ _, false, 1, false, true => True
  | .hs _ _ _, false, 2, true, true => True
  | .vs _ _ _, true, 1, false, true => True
  | .vs _ _ _, true, 2, false, true => True
  | .vs _ _ _, false, 0, false, true => True
  | .vs _ _ _, false, 3, true, true => True
  | .ds _ _ _, true, 1, true, false => True
  | .ds _ _ _, true, 2, true, true => True
  | _, _, _, _, _ => False

/-- The kinds of resting boundary qubits whose errors occur on a line: the type of the qubit (`true`
for an ancilla) and the layer. -/
def RestOn : Line m C T → Bool → Fin 4 → Prop
  | .h i _ t, false, 0 => i.val = m ∧ t.val < T
  | .h i _ t, false, 3 => i.val = 0 ∧ 0 < t.val
  | .s i _ _, true, 0 => i.val = 0
  | .s i _ _, true, 3 => i.val = m
  | .hs _ _ _, false, 1 => True
  | .hs _ _ _, false, 2 => True
  | .ds _ _ _, true, 1 => True
  | .ds _ _ _, true, 2 => True
  | _, _, _ => False

/-- Whether errors of idle data qubits occur on a line. -/
def IdleOn : Line m C T → Prop
  | .h _ _ t => t.val < T
  | .v _ _ t => t.val < T
  | _ => False

/-- Whether errors of ancillas in the steps other than the `CNOT` layers occur on a line. -/
def AncOn : Line m C T → Prop
  | .s _ _ _ => True
  | _ => False

/-- Whether errors of the final measurement occur on a line. -/
def FinalOn : Line m C T → Prop
  | .h _ _ t => t.val = T
  | .v _ _ t => t.val = T
  | _ => False

/-- The kinds of errors that occur on a line. -/
def KindOn (e : Line m C T) : Kind cyc → Prop :=
  Sum.elim (fun k => IdleOn e ∧ hasX (some k.2)) (Sum.elim (fun _ => AncOn e)
    (Sum.elim (fun k => AncOn e ∧ hasX (some k.2))
      (Sum.elim (fun k => GateOn e k.1.1 k.1.2 (hasX k.2.val.1) (hasX k.2.val.2))
        (Sum.elim (fun k => RestOn e k.1.1 k.1.2 ∧ hasX (some k.2))
          (Sum.elim (fun k => AncOn e ∧ hasX (some k.2))
            (Sum.elim (fun _ => AncOn e) (fun _ => FinalOn e)))))))

theorem gateOn_of_line {r : Fin T} {g : Gate m C} {x y : Bool} {e : Line m C T}
    (h : g.line r x y = some e) : GateOn e g.isX g.layer x y := by
  have hr := r.isLt
  cases g <;> cases x <;> cases y <;>
    simp only [Gate.line, reduceCtorEq, Option.some.injEq] at h <;>
    (subst h; simp [GateOn, Gate.isX, Gate.layer])

theorem restOn_of_line (r : Fin T) (ρ : Rest m C) : RestOn (ρ.line r) ρ.isAnc ρ.layer := by
  cases ρ <;> simp [RestOn, Rest.line, Rest.isAnc, Rest.layer]

theorem ancOn_of_line {r : Fin T} {a : Anc m C} {e : Line m C T} (h : ancLine r a = some e) :
    AncOn e := by
  rcases a with a | a <;> simp only [ancLine, reduceCtorEq, Option.some.injEq] at h
  subst h
  trivial

theorem kindOn_of_line {μ : Fault cyc m C T} {e : Line m C T} (h : μ.line = some e) :
    KindOn e μ.kind := by
  cases μ with
  | idle r i q τ =>
    simp only [Fault.line, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    refine ⟨?_, h1⟩
    rcases q with q | q <;> simp [dataLine, IdleOn]
  | prep r i a => exact ancOn_of_line h
  | before r i a τ =>
    simp only [Fault.line, Option.ite_none_right_eq_some] at h
    exact ⟨ancOn_of_line h.2, h.1⟩
  | cnot r g τ => exact gateOn_of_line h
  | rest r ρ τ =>
    simp only [Fault.line, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨restOn_of_line r ρ, h1⟩
  | after r i a τ =>
    simp only [Fault.line, Option.ite_none_right_eq_some] at h
    exact ⟨ancOn_of_line h.2, h.1⟩
  | outcome r a => exact ancOn_of_line h
  | final q =>
    simp only [Fault.line, Option.some.injEq] at h
    subst h
    rcases q with q | q <;> simp [dataLine, KindOn, Fault.kind, FinalOn]

/-! ### The rate of a line -/

open Classical in
/-- The total rate of the kinds that occur on a line. -/
noncomputable def kindSum (cyc : Cycle) (p : ℝ) (e : Line m C T) : ℝ :=
  ∑ k : Kind cyc, if KindOn e k then kindRate p k else 0

theorem kindRate_nonneg {p : ℝ} (hp : 0 ≤ p) (k : Kind cyc) : 0 ≤ kindRate p k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [kindRate, Sum.elim_inl, Sum.elim_inr] <;> positivity

/-- The rate of a line is at most the total rate of the kinds of errors that occur on it. -/
theorem sum_rate_line_le_kindSum {p : ℝ} (hp : 0 ≤ p) (e : Line m C T) :
    ∑ μ : Fault cyc m C T with μ.line = some e, μ.rate p ≤ kindSum cyc p e := by
  classical
  have h1 : ∑ μ : Fault cyc m C T with μ.line = some e, μ.rate p =
      ∑ k ∈ (univ.filter fun μ : Fault cyc m C T => μ.line = some e).image Fault.kind,
        kindRate p k := by
    rw [sum_image]
    · simp only [kindRate_kind]
    · intro μ hμ ν hν h
      exact Fault.eq_of_kind (mem_filter.1 hμ).2 (mem_filter.1 hν).2 h
  rw [h1, kindSum, ← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => kindRate_nonneg hp k
  intro k hk
  obtain ⟨μ, hμ, rfl⟩ := mem_image.1 hk
  exact mem_filter.2 ⟨mem_univ _, kindOn_of_line (mem_filter.1 hμ).2⟩

/-- A sum over the three Pauli errors that depends only on whether they have an `X` part. -/
theorem sum_singlePauliType (F : Bool → ℝ) :
    ∑ τ : SinglePauliType, F (hasX (some τ)) = 2 * F true + F false := by
  have h : (univ : Finset SinglePauliType) = {.X, .Z, .Y} := rfl
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [hasX]
  ring

/-- A sum over the fifteen Pauli errors after a gate that depends only on whether they have an `X`
part on the ancilla and on the data qubit. -/
theorem sum_pairError (F : Bool → Bool → ℝ) :
    ∑ τ : PairError, F (hasX τ.val.1) (hasX τ.val.2) =
      3 * F false false + 4 * F true false + 4 * F false true + 4 * F true true := by
  have h1 : ∑ τ : Option SinglePauliType × Option SinglePauliType, F (hasX τ.1) (hasX τ.2) =
      4 * F false false + 4 * F true false + 4 * F false true + 4 * F true true := by
    simp only [Fintype.sum_prod_type, Fintype.sum_option, sum_add_distrib,
      sum_singlePauliType fun x => F x (hasX none), sum_singlePauliType fun y => F (hasX none) y,
      sum_singlePauliType fun x => ∑ y : SinglePauliType, F x (hasX (some y)),
      sum_singlePauliType fun y => F true y, sum_singlePauliType fun y => F false y]
    simp only [hasX]
    ring
  have h2 : ∑ τ ∈ (univ.erase (none, none) :
      Finset (Option SinglePauliType × Option SinglePauliType)), F (hasX τ.1) (hasX τ.2) =
      ∑ τ : PairError, F (hasX τ.val.1) (hasX τ.val.2) := sum_subtype _ (by simp) _
  have h3 := sum_erase_add (s := univ) (a := (none, none))
    (fun τ : Option SinglePauliType × Option SinglePauliType => F (hasX τ.1) (hasX τ.2))
    (mem_univ _)
  rw [h1, h2] at h3
  have h4 : F (hasX none) (hasX none) = F false false := rfl
  rw [h4] at h3
  linarith

theorem not_gateOn_false (e : Line m C T) (b : Bool) (k : Fin 4) :
    ¬ GateOn e b k false false := by
  cases e <;> cases b <;> fin_cases k <;> simp [GateOn]

open Classical in
/-- The total rate of the kinds that occur on a line, with the sums over the Pauli errors carried
out. -/
theorem kindSum_eq (cyc : Cycle) (p : ℝ) (e : Line m C T) :
    kindSum cyc p e =
      (cyc.prep + 2 * cyc.single + 1) * (if IdleOn e then 2 * p / 3 else 0) +
      (cyc.prep + 4 / 3 * cyc.single + 1) * (if AncOn e then p else 0) +
      (∑ b : Bool, ∑ k : Fin 4, 4 * ((if GateOn e b k true false then p / 15 else 0) +
        (if GateOn e b k false true then p / 15 else 0) +
        if GateOn e b k true true then p / 15 else 0)) +
      (∑ b : Bool, ∑ k : Fin 4, if RestOn e b k then 2 * p / 3 else 0) +
      if FinalOn e then p else 0 := by
  have h1 : ∀ P : Prop, ∑ τ : SinglePauliType,
      (if P ∧ hasX (some τ) = true then p / 3 else 0) = if P then 2 * p / 3 else 0 := by
    intro P
    rw [sum_singlePauliType fun b => if P ∧ b = true then p / 3 else 0]
    by_cases hP : P
    · simp only [hP, and_true, ite_true, true_and, Bool.false_eq_true, ite_false, add_zero]
      ring
    · simp [hP]
  have h2 : ∀ (b : Bool) (k : Fin 4), ∑ τ : PairError,
      (if GateOn e b k (hasX τ.val.1) (hasX τ.val.2) then p / 15 else 0) =
      4 * ((if GateOn e b k true false then p / 15 else 0) +
        (if GateOn e b k false true then p / 15 else 0) +
        if GateOn e b k true true then p / 15 else 0) := by
    intro b k
    rw [sum_pairError fun x y => if GateOn e b k x y then p / 15 else 0]
    simp only [not_gateOn_false, ite_false]
    ring
  have h3 : kindSum cyc p e =
      (∑ k : Fin cyc.idles × SinglePauliType, if IdleOn e ∧ hasX (some k.2) then p / 3 else 0) +
      ((∑ _i : Fin cyc.prep, if AncOn e then p else 0) +
      ((∑ k : Fin cyc.single × SinglePauliType, if AncOn e ∧ hasX (some k.2) then p / 3 else 0) +
      ((∑ k : (Bool × Fin 4) × PairError,
        if GateOn e k.1.1 k.1.2 (hasX k.2.val.1) (hasX k.2.val.2) then p / 15 else 0) +
      ((∑ k : (Bool × Fin 4) × SinglePauliType,
        if RestOn e k.1.1 k.1.2 ∧ hasX (some k.2) then p / 3 else 0) +
      ((∑ k : Fin cyc.single × SinglePauliType, if AncOn e ∧ hasX (some k.2) then p / 3 else 0) +
      ((∑ _u : Unit, if AncOn e then p else 0) + ∑ _u : Unit, if FinalOn e then p else 0)))))) := by
    rw [kindSum]
    simp only [Fintype.sum_sum_type]
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_
      (congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)))))) <;>
      exact sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
  rw [h3]
  simp only [Fintype.sum_prod_type, h1, h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_unit]
  rw [Cycle.idles]
  by_cases h4 : AncOn e
  · simp only [h4, ite_true]
    push_cast
    ring
  · simp only [h4, ite_false]
    push_cast
    ring

/-- A row is the first one, the last one, or neither, if there are at least two rows. -/
theorem row_cases (hm : 1 ≤ m) {i : ℕ} (hi : i < m + 1) :
    ((i = 0) = True ∧ (i < m) = True ∧ (i = m) = False ∧ (0 < i) = False) ∨
      ((i = 0) = False ∧ (i < m) = True ∧ (i = m) = False ∧ (0 < i) = True) ∨
      ((i = 0) = False ∧ (i < m) = False ∧ (i = m) = True ∧ (0 < i) = True) := by
  simp only [eq_iff_iff, iff_true, iff_false]
  omega

/-- **Every line has rate at most `lineRate · p`.** There must be at least two rows of `Z`-checks:
otherwise the ancillas of the `Z`-checks rest in two of the four `CNOT` layers. -/
theorem sum_rate_line_le (hm : 1 ≤ m) {p : ℝ} (hp : 0 ≤ p) (e : Line m C T) :
    ∑ μ : Fault cyc m C T with μ.line = some e, μ.rate p ≤ cyc.lineRate * p := by
  refine (sum_rate_line_le_kindSum hp e).trans ?_
  rw [kindSum_eq]
  have h1 : 0 ≤ (cyc.prep : ℝ) * p := by positivity
  have h2 : 0 ≤ (cyc.single : ℝ) * p := by positivity
  have h3 : (cyc.prep : ℝ) * p ≤ p :=
    mul_le_of_le_one_left hp (by exact_mod_cast cyc.prep_le)
  simp only [Fintype.sum_bool, Fin.sum_univ_four, Cycle.lineRate]
  cases e with
  | h i c t =>
    have hi := i.isLt
    have ht := t.isLt
    simp only [IdleOn, AncOn, GateOn, RestOn, FinalOn]
    have hi' := row_cases hm hi
    have ht' : ((t.val < T) = True ∧ (t.val = T) = False) ∨
        ((t.val < T) = False ∧ (t.val = T) = True) := by
      simp only [eq_iff_iff, iff_true, iff_false]
      omega
    by_cases h0 : 0 < t.val <;>
      rcases hi' with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      rcases ht' with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
      simp only [a, b, c, d, a', b', h0, and_self, and_true, and_false, ↓reduceIte] <;>
      nlinarith
  | v i c t =>
    have ht := t.isLt
    simp only [IdleOn, AncOn, GateOn, RestOn, FinalOn, ↓reduceIte]
    have ht' : ((t.val < T) = True ∧ (t.val = T) = False) ∨
        ((t.val < T) = False ∧ (t.val = T) = True) := by
      simp only [eq_iff_iff, iff_true, iff_false]
      omega
    by_cases h0 : 0 < t.val <;> rcases ht' with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
      simp only [a', b', h0, ↓reduceIte] <;> nlinarith
  | s i c t =>
    have hi := i.isLt
    simp only [IdleOn, AncOn, GateOn, RestOn, FinalOn, ↓reduceIte]
    have hi' := row_cases hm hi
    rcases hi' with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      simp only [a, b, c, d, ↓reduceIte] <;> nlinarith
  | hs i c t =>
    simp only [IdleOn, AncOn, GateOn, RestOn, FinalOn, ↓reduceIte]
    nlinarith
  | vs i c t =>
    simp only [IdleOn, AncOn, GateOn, RestOn, FinalOn, ↓reduceIte]
    nlinarith
  | ds i c t =>
    simp only [IdleOn, AncOn, GateOn, RestOn, FinalOn, ↓reduceIte]
    nlinarith

/-- In the bulk, every kind of error on a horizontal line at equal times is realized. -/
theorem exists_fault_of_kindOn {i : Fin (m + 1)} {c : Fin (C + 1)} {t : Fin (T + 1)}
    (hi0 : 0 < i.val) (him : i.val < m) (hc0 : 0 < c.val) (hcC : c.val < C) (ht0 : 0 < t.val)
    (htT : t.val < T) (k : Kind cyc) (hk : KindOn (.h i c t) k) :
    ∃ μ : Fault cyc m C T, μ.line = some (.h i c t) ∧ μ.kind = k := by
  rcases k with ⟨j, τ⟩ | j | ⟨j, τ⟩ | ⟨⟨b, k⟩, τ⟩ | ⟨⟨b, k⟩, τ⟩ | ⟨j, τ⟩ | u | u
  · refine ⟨.idle ⟨t, htT⟩ j (Sum.inl (i, c)) τ, ?_, rfl⟩
    simp only [Fault.line, ite_eq_left hk.2]
    rfl
  · exact hk.elim
  · exact hk.1.elim
  · have key : ∀ (r : Fin T) (g : Gate m C), g.isX = b → g.layer = k →
        g.line r (hasX τ.val.1) (hasX τ.val.2) = some (.h i c t) →
        ∃ μ : Fault cyc m C T, μ.line = some (.h i c t) ∧
          μ.kind = .inr (.inr (.inr (.inl ((b, k), τ)))) := by
      rintro r g rfl rfl h
      exact ⟨.cnot r g τ, h, rfl⟩
    have hG : GateOn (.h i c t) b k (hasX τ.val.1) (hasX τ.val.2) := hk
    let r₀ : Fin T := ⟨t, htT⟩
    let r₁ : Fin T := ⟨t - 1, by omega⟩
    have ht1 : r₁.succ = t := Fin.ext (Nat.succ_pred_eq_of_pos ht0)
    let i₀ : Fin m := ⟨i, him⟩
    let i₁ : Fin m := ⟨i - 1, by omega⟩
    have hi1 : i₁.succ = i := Fin.ext (Nat.succ_pred_eq_of_pos hi0)
    let c₀ : Fin C := ⟨c, hcC⟩
    let c₁ : Fin C := ⟨c - 1, by omega⟩
    have hc1 : c₁.succ = c := Fin.ext (Nat.succ_pred_eq_of_pos hc0)
    generalize hasX τ.val.1 = x at hG key
    generalize hasX τ.val.2 = y at hG key
    match b, k, x, y with
    | true, 0, true, false => exact key r₀ (.xN i₀ c) rfl rfl rfl
    | true, 0, false, true => exact key r₀ (.xN i₀ c) rfl rfl rfl
    | true, 1, true, true =>
      exact key r₀ (.xW i₀ c₁) rfl rfl (congrArg (fun c => some (Line.h i c t)) hc1)
    | true, 2, true, false =>
      exact key r₁ (.xE i₁ c₀) rfl rfl (congrArg₂ (fun i t => some (Line.h i c t)) hi1 ht1)
    | true, 3, false, true =>
      exact key r₁ (.xS i₁ c) rfl rfl (congrArg₂ (fun i t => some (Line.h i c t)) hi1 ht1)
    | true, 3, true, true =>
      exact key r₁ (.xS i₁ c) rfl rfl (congrArg₂ (fun i t => some (Line.h i c t)) hi1 ht1)
    | false, 1, true, true => exact key r₀ (.zW i c₀) rfl rfl rfl
    | false, 2, false, true =>
      exact key r₁ (.zE i c₁) rfl rfl (congrArg₂ (fun c t => some (Line.h i c t)) hc1 ht1)
    | true, 0, true, true | true, 0, false, false | true, 1, true, false | true, 1, false, true
    | true, 1, false, false | true, 2, true, true | true, 2, false, true | true, 2, false, false
    | true, 3, true, false | true, 3, false, false | false, 0, _, _ | false, 1, true, false
    | false, 1, false, true | false, 1, false, false | false, 2, true, true | false, 2, true, false
    | false, 2, false, false | false, 3, _, _ => simp [GateOn] at hG
  · exfalso
    have hR : RestOn (.h i c t) b k := hk.1
    match b, k with
    | false, 0 => exact him.ne hR.1
    | false, 3 => exact hi0.ne' hR.1
    | true, _ | false, 1 | false, 2 => simp [RestOn] at hR
  · exact hk.1.elim
  · exact hk.elim
  · exact absurd hk htT.ne

/-- **A horizontal line in the bulk has rate exactly `lineRate · p`**, so the constant of
`sum_rate_line_le` cannot be improved. For the circuit drawn in Fowler `1206.0800`, Fig. 2, this is
`24 p / 5`.

The value `14 p / 5` that Fowler (`1206.0800`, p. 4) quotes belongs to the circuit of `1009.3686`,
whose rounds have neither preparation nor Hadamard steps; it is too small for the circuit drawn in
`1206.0800`. -/
theorem sum_rate_line_eq (hm : 1 ≤ m) {p : ℝ} (hp : 0 ≤ p) {i : Fin (m + 1)} {c : Fin (C + 1)}
    {t : Fin (T + 1)} (hi0 : 0 < i.val) (him : i.val < m) (hc0 : 0 < c.val) (hcC : c.val < C)
    (ht0 : 0 < t.val) (htT : t.val < T) :
    ∑ μ : Fault cyc m C T with μ.line = some (.h i c t), μ.rate p = cyc.lineRate * p := by
  classical
  refine le_antisymm (sum_rate_line_le hm hp _) ?_
  have h1 : kindSum cyc p (.h i c t : Line m C T) = cyc.lineRate * p := by
    rw [kindSum_eq]
    simp only [Fintype.sum_bool, Fin.sum_univ_four, Cycle.lineRate, IdleOn, AncOn, GateOn, RestOn,
      FinalOn, eq_true htT, eq_true ht0, eq_true him, eq_true hi0, eq_false him.ne,
      eq_false hi0.ne', eq_false htT.ne, and_self, and_true, ↓reduceIte]
    ring
  rw [← h1, kindSum, ← sum_filter]
  calc ∑ k : Kind cyc with KindOn (.h i c t : Line m C T) k, kindRate p k
      ≤ ∑ k ∈ (univ.filter fun μ : Fault cyc m C T => μ.line = some (.h i c t)).image Fault.kind,
          kindRate p k := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => kindRate_nonneg hp k
        intro k hk
        obtain ⟨μ, hμ, rfl⟩ :=
          exists_fault_of_kindOn hi0 him hc0 hcC ht0 htT k (mem_filter.1 hk).2
        exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hμ⟩)
    _ ≤ ∑ μ : Fault cyc m C T with μ.line = some (.h i c t), kindRate p μ.kind :=
        sum_image_le_of_nonneg fun k _ => kindRate_nonneg hp k
    _ = _ := by simp only [kindRate_kind]

end PlanarCode
