/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Qubit
import FTQCLean.Pauli.Weight
import FTQCLean.ForMathlib.Combinatorics.Latin.BipartiteEdgeColoring
import Mathlib.Algebra.Order.Floor.Div

/-!
# Direct Pauli readout with several control wires per check

One interaction is required for every nonidentity factor of each
Pauli. Row `j` has `a j` dedicated controls. A data qubit or a
control can participate in at most one interaction each step.

The two obvious capacity constraints are also sufficient. Split the
stars at the check vertices, then apply König's edge colouring theorem.
This file concerns the interaction clock. A proper clock by itself
makes no assertion about phases, preparation or measurement.
-/

open Finset BipartiteEdgeColoring

namespace PauliReadout

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {M : κ → Pauli ι} {a : κ → ℕ} {d A : ℕ}

/-- Checks touching a data site. -/
def rows (M : κ → Pauli ι) (i : ι) := univ.filter fun j => i ∈ (M j).support

@[simp] theorem mem_rows {j : κ} {i : ι} : j ∈ rows M i ↔ i ∈ (M j).support := by
  simp only [rows, mem_filter, mem_univ, true_and]

/-- A dedicated control index and clock tick for each incidence.
The assignment outside the row support is unused. -/
structure Schedule (M : κ → Pauli ι) (a : κ → ℕ) (d : ℕ) where
  link : ∀ j, ι → Fin (a j) × Fin d
  control : ∀ j, Set.InjOn (link j) ↑(M j).support
  data : ∀ i, Set.InjOn (fun j => (link j i).2) ↑(rows M i)

theorem Schedule.capacities (s : Schedule M a d) :
    (∀ j, (M j).weight ≤ d * a j) ∧ ∀ i, #(rows M i) ≤ d := by
  constructor
  · intro j
    have h := card_le_card_of_injOn (s.link j) (fun _ _ => mem_univ _) (s.control j)
    rwa [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm,
      ← GenPauli.weight_eq_card_support] at h
  intro i
  have h := card_le_card_of_injOn _ (fun _ _ => mem_univ _) (s.data i)
  rwa [card_univ, Fintype.card_fin] at h

omit [Fintype κ] [DecidableEq ι] in
private theorem distribute (M : κ → Pauli ι) (ha : ∀ j, 0 < a j) (hd : 0 < d)
    (hrow : ∀ j, (M j).weight ≤ d * a j) :
    ∃ f : ∀ j, ι → Fin (a j) × Fin d, ∀ j, Set.InjOn (f j) ↑(M j).support := by
  classical
  have hh (j : κ) : Nonempty (↥(M j).support ↪ Fin (a j) × Fin d) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact hrow j
  let f := fun j => Classical.choice (hh j)
  refine ⟨fun j i => if h : i ∈ (M j).support then f j ⟨i, h⟩ else
    (⟨0, ha j⟩, ⟨0, hd⟩), ?_⟩
  intro j i hi i' hi' he
  simp only [mem_coe] at hi hi'
  simp only [hi, hi', ↓reduceDIte] at he
  exact congrArg Subtype.val ((f j).injective he)

private theorem colour (M : κ → Pauli ι) (hd : 0 < d)
    (f : ∀ j, ι → Fin (a j) × Fin d) (hf : ∀ j, Set.InjOn (f j) ↑(M j).support)
    (hcol : ∀ i, #(rows M i) ≤ d) : Nonempty (Schedule M a d) := by
  classical
  let B := Σ j, Fin (a j)
  let E : Finset (B × ι) := univ.filter fun x =>
    x.2 ∈ (M x.1.1).support ∧ (f x.1.1 x.2).1 = x.1.2
  have he (x : B × ι) :
      x ∈ E ↔ x.2 ∈ (M x.1.1).support ∧ (f x.1.1 x.2).1 = x.1.2 := by simp [E]
  have hl (v : B) : degL E v ≤ d := by
    rw [degL, ← Fintype.card_fin d, ← card_univ]
    refine card_le_card_of_injOn (fun x => (f v.1 x.2).2) (fun _ _ => mem_univ _) ?_
    rintro ⟨w, i⟩ hw ⟨w', i'⟩ hw' hv
    obtain ⟨hi, rfl : w = v⟩ := mem_filter.mp hw
    obtain ⟨hi', rfl : w' = w⟩ := mem_filter.mp hw'
    obtain ⟨hu, hp⟩ := (he _).mp hi
    obtain ⟨hu', hp'⟩ := (he _).mp hi'
    exact Prod.ext rfl (hf _ hu hu' (Prod.ext (hp.trans hp'.symm) hv))
  have hr (i : ι) : degR E i ≤ d := by
    refine le_trans ?_ (hcol i)
    refine card_le_card_of_injOn (fun x => x.1.1) ?_ ?_
    · intro x hx
      obtain ⟨hy, rfl⟩ := mem_filter.mp hx
      exact mem_rows.mpr ((he x).mp hy).1
    rintro ⟨⟨j, u⟩, q⟩ hq ⟨⟨j', v⟩, q'⟩ hq' (rfl : j = j')
    obtain ⟨hu, rfl : q = i⟩ := mem_filter.mp hq
    obtain ⟨hv, rfl : q' = q⟩ := mem_filter.mp hq'
    have heq : u = v := ((he _).mp hu).2.symm.trans ((he _).mp hv).2
    rw [heq]
  obtain ⟨c, hb, hc⟩ := exists_proper_of_degree_le E hl hr
  let edge := fun j i => ((⟨j, (f j i).1⟩ : B), i)
  let tick := fun x => if h : x ∈ E then (⟨c x, hb x h⟩ : Fin d) else ⟨0, hd⟩
  have h₁ (j : κ) (i : ι) (hi : i ∈ (M j).support) : edge j i ∈ E := (he _).mpr ⟨hi, rfl⟩
  have h₂ (x : B × ι) (hx : x ∈ E) (y : B × ι) (hy : y ∈ E)
      (hh : tick x = tick y) (hu : x.1 = y.1 ∨ x.2 = y.2) : x = y := by
    by_contra h
    apply hc x hx y hy h hu
    simpa only [tick, hx, hy, ↓reduceDIte, Fin.mk.injEq] using hh
  refine ⟨fun j i => ((f j i).1, tick (edge j i)), ?_, ?_⟩
  · intro j i hi i' hi' hh
    have hp : (f j i).1 = (f j i').1 := (Prod.mk.inj hh).1
    exact congrArg Prod.snd (h₂ _ (h₁ _ _ hi) _ (h₁ _ _ hi') (congrArg Prod.snd hh)
      (.inl (congrArg (Sigma.mk j) hp)))
  intro i j hj j' hj' hh
  exact congrArg (fun x : B × ι => x.1.1) (h₂ _ (h₁ _ _ (mem_rows.mp hj))
    _ (h₁ _ _ (mem_rows.mp hj')) hh (.inr rfl))

/-- **Exact depth criterion with a fixed allocation.** There is
no factor of two between the maximum local load and the optimal
interaction depth. -/
theorem schedule_iff (M : κ → Pauli ι) (ha : ∀ j, 0 < a j) (hd : 0 < d) :
    Nonempty (Schedule M a d) ↔
      (∀ j, (M j).weight ≤ d * a j) ∧ ∀ i, #(rows M i) ≤ d := by
  refine ⟨fun ⟨s⟩ => s.capacities, ?_⟩
  rintro ⟨hr, hc⟩
  obtain ⟨f, hf⟩ := distribute M ha hd hr
  exact colour M hd f hf hc

/-- Minimum dedicated controls per row. One wire is retained
per reported check, including any identity row. -/
def wires (M : κ → Pauli ι) (d : ℕ) (j : κ) :=
  max 1 ((M j).weight ⌈/⌉ d)

/-- Total dedicated ancilla budget with a clock of `d` ticks. -/
def demand (M : κ → Pauli ι) (d : ℕ) := ∑ j, wires M d j

/-- Existence of an interaction schedule with at most `A` controls. -/
def Fits (M : κ → Pauli ι) (A d : ℕ) : Prop :=
  ∃ a : κ → ℕ, (∀ j, 0 < a j) ∧ ∑ j, a j ≤ A ∧ Nonempty (Schedule M a d)

omit [Fintype κ] [DecidableEq ι] in
theorem wires_le (M : κ → Pauli ι) (j : κ) (hd : 0 < d) {c : ℕ} :
    wires M d j ≤ c ↔ 0 < c ∧ (M j).weight ≤ d * c := by
  rw [wires, max_le_iff, ceilDiv_le_iff_le_mul hd]
  rfl

/-- **Optimal ancilla count.** Check and site degrees are the
only obstructions in the direct interaction model. -/
theorem fits_iff (M : κ → Pauli ι) (hd : 0 < d) :
    Fits M A d ↔ demand M d ≤ A ∧ ∀ i, #(rows M i) ≤ d := by
  constructor
  · rintro ⟨a, ha, hA, ⟨s⟩⟩
    obtain ⟨hr, hc⟩ := s.capacities
    exact ⟨(sum_le_sum (fun j _ => (wires_le M j hd).mpr ⟨ha j, hr j⟩)).trans hA, hc⟩
  rintro ⟨hA, hc⟩
  have hh (j : κ) := (wires_le M j hd).mp le_rfl
  have ha := fun j => (hh j).1
  exact ⟨_, ha, hA, (schedule_iff M ha hd).mpr ⟨fun j => (hh j).2, hc⟩⟩

theorem sum_rows (M : κ → Pauli ι) : ∑ j, (M j).weight = ∑ i, #(rows M i) := by
  simp only [rows, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter, filter_mem_eq_inter, univ_inter]
  rfl

/-- The two work bounds apply even when the clock may be empty. -/
theorem Fits.work (h : Fits M A d) :
    ∑ j, (M j).weight ≤ d * A ∧ ∑ j, (M j).weight ≤ d * Fintype.card ι := by
  obtain ⟨a, _, hA, ⟨s⟩⟩ := h
  obtain ⟨hr, hc⟩ := s.capacities
  constructor
  · refine (sum_le_sum fun j _ => hr j).trans ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left d hA
  rw [sum_rows]
  refine (sum_le_sum fun i _ => hc i).trans ?_
  rw [sum_const, card_univ, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
/-- The unavoidable product lower bound on `d A` is sufficient
up to at most one extra control per check when the site bound holds. -/
theorem demand_bounds (M : κ → Pauli ι) (hd : 0 < d) :
    ∑ j, (M j).weight ≤ d * demand M d ∧
    d * demand M d ≤ ∑ j, (M j).weight + d * Fintype.card κ := by
  rw [demand, mul_sum]
  refine ⟨sum_le_sum fun j _ => ((wires_le M j hd).mp le_rfl).2, ?_⟩
  have h₁ (j : κ) : d * wires M d j ≤ (M j).weight + d := by
    rw [wires, mul_max_of_nonneg _ _ (Nat.zero_le _), max_le_iff, mul_one,
      Nat.ceilDiv_eq_add_pred_div]
    exact ⟨by omega, (Nat.mul_div_le _ _).trans (by omega)⟩
  refine (sum_le_sum fun j _ => h₁ j).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_comm d]

end PauliReadout
