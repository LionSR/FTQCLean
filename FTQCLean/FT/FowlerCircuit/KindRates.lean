/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.MirrorLines
import FTQCLean.FT.FowlerCircuit.PlanarRates

/-!
# The rates of the lines of both matching graphs by their type

The largest error rate of a line decides the threshold if all lines are treated alike. The six types
of lines have very different rates, however: for the circuit of `1009.3686` the lines between two
detection events of the same check at successive times, or of neighbouring checks at the same time,
have rates up to `14 p / 5`, but the diagonal lines have rates near `8 p / 15`. This file states the
bounds for the lines of the matching graphs of the `Z`-checks and of the `X`-checks by their type,
and adds up the rates of the kinds of errors on a line. The bounds are proved in `LineRates.lean`.

## Main definitions

* `PlanarCode.LineKind`, `PlanarCode.Line.kind`: the six types of lines.
* `PlanarCode.Line.extreme`: whether a line stays in the first or in the last row.
* `PlanarCode.zRate`, `PlanarCode.xRate`: the bounds for the rates of the lines of the two graphs,
  in units of the failure probability `p` of an operation.

## Main results

* `PlanarCode.sum_rate_le_kindTotal`: the total rate of a set of errors, given the kinds of errors
  that occur in it.
-/

open Finset

namespace PlanarCode

variable {m C T : ℕ} {cyc : Cycle}

/-! ### Types of lines -/

/-- The six types of lines of a matching graph. -/
inductive LineKind : Type
  /-- Between neighbouring columns at the same time. -/
  | h
  /-- Between neighbouring rows at the same time. -/
  | v
  /-- Between successive times. -/
  | s
  /-- Between neighbouring columns at successive times. -/
  | hs
  /-- Between neighbouring rows at successive times. -/
  | vs
  /-- Between neighbouring rows and columns at successive times. -/
  | ds
  deriving DecidableEq, Fintype

/-- The type of a line. -/
def Line.kind : Line m C T → LineKind
  | .h _ _ _ => .h
  | .v _ _ _ => .v
  | .s _ _ _ => .s
  | .hs _ _ _ => .hs
  | .vs _ _ _ => .vs
  | .ds _ _ _ => .ds

/-- Whether a line stays in the first or in the last row. -/
def Line.extreme : Line m C T → Bool
  | .h r _ _ => decide (r.val = 0 ∨ r.val = m)
  | .s r _ _ => decide (r.val = 0 ∨ r.val = m)
  | .hs r _ _ => decide (r.val = 0 ∨ r.val = m)
  | _ => false

/-- The bound for the rate of a line of the matching graph of the `Z`-checks, in units of the
failure probability of an operation. The second argument tells whether the line stays in the first
or in the last row, where the ancillas of the `Z`-checks rest in one of the `CNOT` layers. -/
noncomputable def zRate (cyc : Cycle) : LineKind → Bool → ℝ
  | .h, _ => 14 / 5 + (2 * cyc.prep + 4 * cyc.single) / 3
  | .v, _ => 19 / 15 + (2 * cyc.prep + 4 * cyc.single) / 3
  | .s, false => 31 / 15 + cyc.prep + 4 / 3 * cyc.single
  | .s, true => 37 / 15 + cyc.prep + 4 / 3 * cyc.single
  | .hs, _ => 8 / 15
  | .vs, _ => 16 / 15
  | .ds, _ => 8 / 15

/-- The bound for the rate of a line of the matching graph of the `X`-checks, in units of the
failure probability of an operation. -/
noncomputable def xRate (cyc : Cycle) : LineKind → Bool → ℝ
  | .h, _ => 19 / 15 + (2 * cyc.prep + 4 * cyc.single) / 3
  | .v, _ => 14 / 5 + (2 * cyc.prep + 4 * cyc.single) / 3
  | .s, false => 31 / 15 + cyc.prep + 4 / 3 * cyc.single
  | .s, true => 37 / 15 + cyc.prep + 4 / 3 * cyc.single
  | .hs, false => 16 / 15
  | .hs, true => 22 / 15
  | .vs, _ => 8 / 15
  | .ds, _ => 8 / 15

theorem zRate_nonneg (cyc : Cycle) (k : LineKind) (x : Bool) : 0 ≤ zRate cyc k x := by
  cases k <;> cases x <;> simp only [zRate] <;> positivity

theorem xRate_nonneg (cyc : Cycle) (k : LineKind) (x : Bool) : 0 ≤ xRate cyc k x := by
  cases k <;> cases x <;> simp only [xRate] <;> positivity

/-! ### Sums over the kinds of errors -/

/-- The part of a Pauli error that counts for a matching graph: the `Z` part for the graph of the
`X`-checks, and the `X` part for the graph of the `Z`-checks. -/
def hasPart (x : Bool) (o : Option SinglePauliType) : Bool := if x then hasZ o else hasX o

/-- The kinds of errors with given conditions: `I` for idle data qubits, `A` for the steps of the
ancillas other than the `CNOT` layers, `G` for the errors after a gate, `R` for resting qubits, and
`F` for the final measurement. -/
def KindIn (x : Bool) (I A F : Prop) (G : Bool → Fin 4 → Bool → Bool → Prop)
    (R : Bool → Fin 4 → Prop) : Kind cyc → Prop :=
  Sum.elim (fun k => I ∧ hasPart x (some k.2)) (Sum.elim (fun _ => A)
    (Sum.elim (fun k => A ∧ hasPart x (some k.2))
      (Sum.elim (fun k => G k.1.1 k.1.2 (hasPart x k.2.val.1) (hasPart x k.2.val.2))
        (Sum.elim (fun k => R k.1.1 k.1.2 ∧ hasPart x (some k.2))
          (Sum.elim (fun k => A ∧ hasPart x (some k.2)) (Sum.elim (fun _ => A) (fun _ => F)))))))

open Classical in
/-- The total rate of the kinds of errors with given conditions. -/
noncomputable def kindTotal (cyc : Cycle) (p : ℝ) (I A F : Prop)
    (G : Bool → Fin 4 → Bool → Bool → Prop) (R : Bool → Fin 4 → Prop) : ℝ :=
  (cyc.prep + 2 * cyc.single + 1) * (if I then 2 * p / 3 else 0) +
    (cyc.prep + 4 / 3 * cyc.single + 1) * (if A then p else 0) +
    (∑ b : Bool, ∑ k : Fin 4, 4 * ((if G b k true false then p / 15 else 0) +
      (if G b k false true then p / 15 else 0) + if G b k true true then p / 15 else 0)) +
    (∑ b : Bool, ∑ k : Fin 4, if R b k then 2 * p / 3 else 0) +
    if F then p else 0

/-- A sum over the three Pauli errors that depends only on whether they have the part that
counts. -/
theorem sum_hasPart (x : Bool) (F : Bool → ℝ) :
    ∑ τ : SinglePauliType, F (hasPart x (some τ)) = 2 * F true + F false := by
  have h : (univ : Finset SinglePauliType) = {.X, .Z, .Y} := rfl
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  cases x <;> simp only [hasPart, hasX, hasZ, ite_true, Bool.false_eq_true, ite_false] <;> ring

/-- A sum over the fifteen Pauli errors after a gate that depends only on whether they have the part
that counts on the ancilla and on the data qubit. -/
theorem sum_pairError_hasPart (x : Bool) (F : Bool → Bool → ℝ) :
    ∑ τ : PairError, F (hasPart x τ.val.1) (hasPart x τ.val.2) =
      3 * F false false + 4 * F true false + 4 * F false true + 4 * F true true := by
  have h0 : hasPart x none = false := by cases x <;> rfl
  have h1 : ∑ τ : Option SinglePauliType × Option SinglePauliType,
      F (hasPart x τ.1) (hasPart x τ.2) =
      4 * F false false + 4 * F true false + 4 * F false true + 4 * F true true := by
    simp only [Fintype.sum_prod_type, Fintype.sum_option, sum_add_distrib, h0,
      sum_hasPart x fun a => F a false, sum_hasPart x fun b => F false b,
      sum_hasPart x fun a => ∑ b : SinglePauliType, F a (hasPart x (some b)),
      sum_hasPart x fun b => F true b]
    ring
  have h2 : ∑ τ ∈ (univ.erase (none, none) :
      Finset (Option SinglePauliType × Option SinglePauliType)),
      F (hasPart x τ.1) (hasPart x τ.2) =
      ∑ τ : PairError, F (hasPart x τ.val.1) (hasPart x τ.val.2) := sum_subtype _ (by simp) _
  have h3 := sum_erase_add (s := univ) (a := (none, none))
    (fun τ : Option SinglePauliType × Option SinglePauliType =>
      F (hasPart x τ.1) (hasPart x τ.2)) (mem_univ _)
  rw [h1, h2] at h3
  simp only [h0] at h3
  linarith

open Classical in
theorem sum_kindIn (x : Bool) (cyc : Cycle) (p : ℝ) (I A F : Prop)
    {G : Bool → Fin 4 → Bool → Bool → Prop} (R : Bool → Fin 4 → Prop)
    (hG : ∀ b k, ¬ G b k false false) :
    ∑ k : Kind cyc, (if KindIn x I A F G R k then kindRate p k else 0) =
      kindTotal cyc p I A F G R := by
  have h1 : ∀ P : Prop, ∑ τ : SinglePauliType,
      (if P ∧ hasPart x (some τ) = true then p / 3 else 0) = if P then 2 * p / 3 else 0 := by
    intro P
    rw [sum_hasPart x fun b => if P ∧ b = true then p / 3 else 0]
    by_cases hP : P
    · simp only [hP, and_true, ite_true, true_and, Bool.false_eq_true, ite_false, add_zero]
      ring
    · simp [hP]
  have h2 : ∀ (b : Bool) (k : Fin 4), ∑ τ : PairError,
      (if G b k (hasPart x τ.val.1) (hasPart x τ.val.2) then p / 15 else 0) =
      4 * ((if G b k true false then p / 15 else 0) +
        (if G b k false true then p / 15 else 0) + if G b k true true then p / 15 else 0) := by
    intro b k
    rw [sum_pairError_hasPart x fun u w => if G b k u w then p / 15 else 0]
    simp only [hG, ite_false]
    ring
  have h3 : ∑ k : Kind cyc, (if KindIn x I A F G R k then kindRate p k else 0) =
      (∑ k : Fin cyc.idles × SinglePauliType, if I ∧ hasPart x (some k.2) then p / 3 else 0) +
      ((∑ _i : Fin cyc.prep, if A then p else 0) +
      ((∑ k : Fin cyc.single × SinglePauliType, if A ∧ hasPart x (some k.2) then p / 3 else 0) +
      ((∑ k : (Bool × Fin 4) × PairError,
        if G k.1.1 k.1.2 (hasPart x k.2.val.1) (hasPart x k.2.val.2) then p / 15 else 0) +
      ((∑ k : (Bool × Fin 4) × SinglePauliType,
        if R k.1.1 k.1.2 ∧ hasPart x (some k.2) then p / 3 else 0) +
      ((∑ k : Fin cyc.single × SinglePauliType, if A ∧ hasPart x (some k.2) then p / 3 else 0) +
      ((∑ _u : Unit, if A then p else 0) + ∑ _u : Unit, if F then p else 0)))))) := by
    simp only [Fintype.sum_sum_type]
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_
      (congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)))))) <;>
      exact sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
  rw [h3, kindTotal]
  simp only [Fintype.sum_prod_type, h1, h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_unit]
  rw [Cycle.idles]
  by_cases h4 : A
  · simp only [h4, ite_true]
    push_cast
    ring
  · simp only [h4, ite_false]
    push_cast
    ring

/-- **The rate of a set of errors from their kinds**: if the errors of `S` are told apart by their
kinds, and all their kinds satisfy the given conditions, then their total rate is at most the total
rate of these kinds. -/
theorem sum_rate_le_kindTotal (x : Bool) {p : ℝ} (hp : 0 ≤ p) {S : Finset (Fault cyc m C T)}
    (hinj : ∀ μ ∈ S, ∀ ν ∈ S, μ.kind = ν.kind → μ = ν) (I A F : Prop)
    {G : Bool → Fin 4 → Bool → Bool → Prop} (R : Bool → Fin 4 → Prop)
    (hG : ∀ b k, ¬ G b k false false) (hS : ∀ μ ∈ S, KindIn x I A F G R μ.kind) :
    ∑ μ ∈ S, μ.rate p ≤ kindTotal cyc p I A F G R := by
  classical
  have h1 : ∑ μ ∈ S, μ.rate p = ∑ k ∈ S.image Fault.kind, kindRate p k := by
    rw [sum_image fun μ hμ ν hν h => hinj μ hμ ν hν h]
    simp only [kindRate_kind]
  rw [h1, ← sum_kindIn x cyc p I A F R hG, ← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => kindRate_nonneg hp k
  intro k hk
  obtain ⟨μ, hμ, rfl⟩ := mem_image.1 hk
  exact mem_filter.2 ⟨mem_univ _, hS μ hμ⟩

end PlanarCode
