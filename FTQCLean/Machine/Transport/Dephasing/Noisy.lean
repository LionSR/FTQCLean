/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.Interruption
import FTQCLean.Pauli.Lift

/-!
# Phase noise in an array schedule

After each array operation the environment applies a hidden product of Zs.
The distribution can depend on the operation and correlate atoms within
a step. Different steps are independent. No word is written into the
measurement record. The deterministic schedule checker is unchanged.
-/

open Finset FlatCircuit KrausFamily

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {M : B → Pauli δ} {C : StabCode δ}

local notation "H" => A → F2

/-- Step-dependent spatial noise, with independent draws at distinct steps. -/
structure PhaseNoise (A : Type) [Fintype A] [DecidableEq A] where
  weight : Op A → (A → F2) → ℝ
  nonneg (o x) : 0 ≤ weight o x
  total (o) : ∑ x, weight o x = 1

open Pauli Matrix in
/-- An arbitrarily large phase-flip pattern is a product of one-site
operators, even if its classical distribution is highly correlated. -/
theorem AllBranches.phase (p : A → Point) (x : A → F2) : AllBranches p p [] [kick x] := by
  have h : Acts p p [] (toMatrix (ofZ x)) := by
    refine ofZ_induction (p := fun P => Acts p p [] (toMatrix P)) ?_ ?_ x
    · rw [map_one]
      exact Acts.one p
    intro P j hP
    have hz : (toMatrix (Z j)).IsSupportedOn {j} := by
      simpa only [GenPauli.support_Z] using isSupportedOn_toMatrix (Z j)
    rw [map_mul]
    exact (Acts.single p hz (by simp)).comp hP
  intro r
  change Acts p p [] (1 * toMatrix (ofZ x))
  rwa [Matrix.one_mul]

namespace PhaseNoise

/-- Expectation of any final statistic of the noisy flat circuit.
Kraus probabilities of observed records are included in the statistic. -/
noncomputable def average (ν : PhaseNoise A) (params : Params) (c : Conf A) :
    List (Op A) → (FlatCircuit A → ℝ) → ℝ
  | [], F => F []
  | o :: os, F =>
    let E : FlatCircuit A := (Machine params A).emit c o
    ∑ x, ν.weight o x * ν.average params ((Machine params A).next c o) os
      (fun n => F (E ++ kick x :: n))

variable (ν : PhaseNoise A)

theorem max_weighted (o : Op A) (f : H → ℝ) :
    ∃ x, (∑ y, ν.weight o y * f y) ≤ f x := by
  obtain ⟨x, _, hx⟩ := exists_max_image univ f univ_nonempty
  exact ⟨x, (sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (hx y hy) (ν.nonneg o y)).trans_eq
      (by rw [← Finset.sum_mul, ν.total, one_mul])⟩

/-- One realization attains at least the mean with exactly the same
readout length and with the checked trajectory's propagation bound. -/
theorem realized_with_links (hr : Schedule.run (Machine params A) c σ = some tr)
    (F : FlatCircuit A → ℝ) :
    ∃ m, Causal m c.pos (Conf.pos tr.finalConf) (radius params c σ) ∧
      m.numMeas = tr.moments.flatten.numMeas ∧ ν.average params c σ F ≤ F m ∧
      (Function.Injective c.pos → 0 < params.minSep →
        AllBranches c.pos (Conf.pos tr.finalConf) (links params c σ) m) := by
  induction σ generalizing c tr F with
  | nil =>
    refine ⟨_, run_causal hr, rfl, ?_⟩
    simp only [Schedule.run, Option.some.injEq] at hr
    subst tr
    exact ⟨le_rfl, fun _ _ _ => Acts.one c.pos⟩
  | cons o os ih =>
    obtain ⟨hv, tr', hr', rfl⟩ := Schedule.run_cons_eq_some hr
    let E : FlatCircuit A := (Machine params A).emit c o
    let c' : Conf A := (Machine params A).next c o
    obtain ⟨x, hx⟩ := ν.max_weighted o fun x =>
      ν.average params c' os (fun n => F (E ++ kick x :: n))
    obtain ⟨n, hn, hlen, hscore, hlinks⟩ := ih hr' fun n => F (E ++ kick x :: n)
    refine ⟨E ++ kick x :: n, ?_, ?_, hx.trans hscore, ?_⟩
    · have hk := (Causal.phase (Conf.pos c') x).append hn
      rw [zero_add] at hk
      exact (causal_step hv).append hk
    · rw [numMeas_append E (kick x :: n)]
      change E.numMeas + n.numMeas = _
      rw [hlen, flatten_step, numMeas_append]
      rfl
    intro hp hs
    have hq := next_injective hp hs hv
    exact (step_spec hp hq hv).2.append
      ((AllBranches.phase (Conf.pos c') x).append (hlinks hq hs))

/-- A realization attaining at least the mean, without geometric hypotheses. -/
theorem realized (hr : Schedule.run (Machine params A) c σ = some tr) (F : FlatCircuit A → ℝ) :
    ∃ m, Causal m c.pos (Conf.pos tr.finalConf) (radius params c σ) ∧
      m.numMeas = tr.moments.flatten.numMeas ∧ ν.average params c σ F ≤ F m := by
  obtain ⟨m, h, hl, hs, _⟩ := ν.realized_with_links hr F
  exact ⟨m, h, hl, hs⟩

private theorem average_budget {d W : ℝ} (F : H → FlatCircuit A → ℝ)
    (h : ∀ m : FlatCircuit A, m.MeasHermitian → HasTestBudget d W (fun x => F x m)) :
    HasTestBudget d W (fun x => ν.average params c σ (F x)) := by
  induction σ generalizing c F with
  | nil => exact h [] (by trivial)
  | cons o os ih =>
    let E : FlatCircuit A := (Machine params A).emit c o
    let c' : Conf A := (Machine params A).next c o
    refine HasTestBudget.mix (ν.weight o) (ν.nonneg o) (ν.total o)
      (fun y x => ν.average params c' os (fun n => F x (E ++ kick y :: n))) ?_
    intro y
    refine ih (fun x n => F x (E ++ kick y :: n)) ?_
    intro n hn
    exact h _ ((measHermitian_append_iff _ _).mpr ⟨Machine.emit_measHermitian c o, hn⟩)

/-- Isolate a single step without conditioning the decoder on its hidden word.
The resulting test already averages over all earlier and later noise. -/
theorem gap {d W : ℝ} (params : Params) (c : Conf A) {o : Op A} (ho : o ∈ σ)
    (F : FlatCircuit A → ℝ)
    (h : ∀ m n : FlatCircuit A, m.MeasHermitian → n.MeasHermitian →
      HasTestBudget d W (fun x => F (m ++ kick x :: n))) :
    ∃ test : H → ℝ, HasTestBudget d W test ∧
      ν.average params c σ F = ∑ x, ν.weight o x * test x := by
  induction σ generalizing c F with
  | nil => cases ho
  | cons a os ih =>
    let E : FlatCircuit A := (Machine params A).emit c a
    let c' : Conf A := (Machine params A).next c a
    rcases List.mem_cons.mp ho with rfl | ho
    · refine ⟨_, ν.average_budget (σ := os) (params := params) (c := c')
        (fun x n => F (E ++ kick x :: n))
        (fun n hn => h E n (Machine.emit_measHermitian c _) hn), rfl⟩
    have hy (y : H) : ∃ test : H → ℝ, HasTestBudget d W test ∧
        ν.average params c' os (fun n => F (E ++ kick y :: n)) =
          ∑ x, ν.weight o x * test x := by
      refine ih c' ho (fun n => F (E ++ kick y :: n)) ?_
      intro m n hm hn
      have h' := h (E ++ kick y :: m) n
        ((measHermitian_append_iff _ _).mpr ⟨Machine.emit_measHermitian c a, hm⟩) hn
      simpa only [List.append_assoc, List.cons_append] using h'
    choose test hb he using hy
    refine ⟨_, HasTestBudget.mix (ν.weight a) (ν.nonneg a) (ν.total a) test hb, ?_⟩
    change (∑ y, ν.weight a y * ν.average params c' os (fun n => F (E ++ kick y :: n))) = _
    simp only [he, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_left_comm _ _ _

end PhaseNoise

end AtomArray.Transport
