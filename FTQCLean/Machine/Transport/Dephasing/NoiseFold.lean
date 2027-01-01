/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.BasisChanges
import FTQCLean.Machine.Transport.Dephasing.Noisy
import FTQCLean.Quantum.Channel.Phase.Clock

/-!
# Averaging a record-based test across a schedule

A phase pattern can be accumulated at a cut without fixing the
distribution of the other errors. At an uncharged step the actual
spatial noise pattern may be fixed to one attaining at least the
conditional average, as the bound holds for every surrounding circuit.
-/

open Finset Matrix Pauli FlatCircuit KrausFamily

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {F : FlatCircuit A → ℝ}
  {T₂ : ℝ} {τ : Op A → ℕ} {ν : PhaseNoise A}

local notation "H" => A → F2

/-- A statistic depending only on recorded words and branch operators
up to signs. In particular, any `wordScore` has this property. -/
def Recorded (F : FlatCircuit A → ℝ) : Prop :=
  ∀ ⦃m n⦄, SameRecord m n → F m = F n

theorem Recorded.replace (h : Recorded F) (l r : FlatCircuit A)
    {m n : FlatCircuit A} (hm : SameRecord m n) :
    F (l ++ m ++ r) = F (l ++ n ++ r) :=
  h (((SameRecord.refl l).append hm).append (SameRecord.refl r))

theorem Recorded.clock (h : Recorded F) (d : A → ℕ) (T₂ : ℝ) (l r : H → FlatCircuit A) :
    Recorded (fun m => clockAvg T₂ d (fun x => F (l x ++ m ++ r x))) := by
  intro m n hm
  exact clockAvg_congr fun x _ => h.replace (l x) (r x) hm

namespace PhaseNoise

/-- The machine's emissions are independent of placement. This concerns
only the expectation, not the validity of either run. -/
theorem average_conf (ν : PhaseNoise A) (params : Params) (c c' : Conf A) (σ : List (Op A))
    (F : FlatCircuit A → ℝ) :
    ν.average params c σ F = ν.average params c' σ F := by
  induction σ generalizing c c' F with
  | nil => rfl
  | cons o os ih =>
    rw [average, average]
    exact sum_congr rfl fun _ _ => congrArg (ν.weight o _ * ·) (ih _ _ _)

/-- Independent phase draws on a prefix and suffix, in emitted word order. -/
theorem average_append (ν : PhaseNoise A) (params : Params) (c : Conf A) (l r : List (Op A))
    (F : FlatCircuit A → ℝ) :
    ν.average params c (l ++ r) F =
      ν.average params c l (fun m => ν.average params c r (fun n => F (m ++ n))) := by
  induction l generalizing c F with
  | nil => rfl
  | cons o os ih =>
    rw [List.cons_append, average, average]
    refine sum_congr rfl fun x _ => congrArg (ν.weight o x * ·) ?_
    erw [ih]
    refine congrArg (ν.average _ _ _) (funext fun m => ?_)
    let E : FlatCircuit A := (Machine params A).emit c o
    let c' : Conf A := (Machine params A).next c o
    change ν.average params c' r (fun n => F (E ++ kick x :: (m ++ n))) =
      ν.average params c r (fun n => F (E ++ kick x :: m ++ n))
    rw [ν.average_conf params c' c]
    exact congrArg (ν.average _ _ _) (funext fun n => by rw [List.append_assoc]; rfl)

theorem average_mixture {I : Type} [Fintype I] (ν : PhaseNoise A) (params : Params) (c : Conf A)
    (σ : List (Op A)) (w : I → ℝ) (G : I → FlatCircuit A → ℝ) :
    ν.average params c σ (fun m => ∑ x, w x * G x m) =
      ∑ x, w x * ν.average params c σ (G x) := by
  induction σ generalizing c G with
  | nil => rfl
  | cons o os ih =>
    let E : FlatCircuit A := (Machine params A).emit c o
    let c' : Conf A := (Machine params A).next c o
    have h (y : H) := ih c' (fun x n => G x (E ++ kick y :: n))
    change (∑ y, ν.weight o y * ν.average params c' os
      (fun n => ∑ x, w x * G x (E ++ kick y :: n))) =
        ∑ x, w x * ∑ y, ν.weight o y * ν.average params c' os
          (fun n => G x (E ++ kick y :: n))
    simp only [h, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem average_clock (ν : PhaseNoise A) (params : Params) (c : Conf A) (σ : List (Op A))
    (d : A → ℕ) (T₂ : ℝ) (G : H → FlatCircuit A → ℝ) :
    ν.average params c σ (fun m => clockAvg T₂ d (fun x => G x m)) =
      clockAvg T₂ d (fun x => ν.average params c σ (G x)) :=
  ν.average_mixture params c σ (clockLaw T₂ d) G

theorem average_cons (ν : PhaseNoise A) (params : Params) (c : Conf A)
    (o : Op A) (σ : List (Op A)) (F : FlatCircuit A → ℝ) :
    ν.average params c (o :: σ) F =
      ν.average params c σ (fun m => ν.average params c [o] (fun n => F (n ++ m))) := by
  let E : FlatCircuit A := (Machine params A).emit c o
  let c' : Conf A := (Machine params A).next c o
  change (∑ y, ν.weight o y * ν.average params c' σ (fun n => F (E ++ kick y :: n))) =
    ν.average params c σ (fun m => ∑ y, ν.weight o y * F (E ++ [kick y] ++ m))
  rw [ν.average_mixture params c σ (ν.weight o) (fun y m => F (E ++ [kick y] ++ m))]
  refine sum_congr rfl fun y _ => congrArg (ν.weight o y * ·) ?_
  rw [average_conf ν params c' c]
  exact congrArg (ν.average _ _ _) (funext fun n => by rw [List.append_assoc]; rfl)

/-- Independent Markovian dephasing during each positively charged operation.
Other operations may carry arbitrary spatially correlated phase errors. -/
def DephasesFor (ν : PhaseNoise A) (T₂ : ℝ) (τ : Op A → ℕ) : Prop :=
  ∀ o, τ o ≠ 0 → ν.weight o = clockLaw T₂ (fun _ => τ o)

private theorem crossing_extra {B : Finset A} {m : FlatCircuit A}
    (h : ∀ x, (∀ i ∈ B, x i = 0) → SameRecord ([kick x] ++ m) (m ++ [kick x]))
    (y : H) (x : H) (hx : ∀ i ∈ B, x i = 0) :
    SameRecord ([kick x] ++ (m ++ [kick y])) (m ++ [kick y] ++ [kick x]) := by
  have hc : SameRecord [kick x, kick y] [kick y, kick x] := by
    refine SameRecord.cross (m := [kick y]) x fun _ => Or.inl ?_
    change (1 * toMatrix (ofZ y)) * toMatrix (ofZ x) =
      toMatrix (ofZ x) * (1 * toMatrix (ofZ y))
    rw [Matrix.one_mul, ← map_mul, ← map_mul, ← GenPauli.ofZ_add, ← GenPauli.ofZ_add, add_comm]
  rw [← List.append_assoc, List.append_assoc m]
  refine ((h _ hx).append (SameRecord.refl [kick y])).trans ?_
  rw [List.append_assoc]
  exact (SameRecord.refl m).append hc

theorem DephasesFor.layer (hν : ν.DephasesFor T₂ τ) (params : Params) (c : Conf A)
    (o : Op A) (hF : Recorded F) :
    ∃ E : FlatCircuit A, E.MeasHermitian ∧
      (∀ x, (∀ i ∈ changes o, x i = 0) → SameRecord ([kick x] ++ E) (E ++ [kick x])) ∧
      ν.average params c [o] F ≤ clockAvg T₂ (fun _ => τ o) (fun x => F (E ++ [kick x])) := by
  let E : FlatCircuit A := (Machine params A).emit c o
  have hh : E.MeasHermitian := Machine.emit_measHermitian c o
  have hc := fun (x : H) (hx : ∀ i ∈ changes o, x i = 0) => move_phase params c o hx
  by_cases h : τ o = 0
  · obtain ⟨y, hy⟩ := ν.max_weighted o (fun y => F (E ++ [kick y]))
    refine ⟨E ++ [kick y], (measHermitian_append_iff _ _).mpr ⟨hh, by trivial⟩,
      crossing_extra hc y, hy.trans_eq ?_⟩
    rw [h, show (fun _ : A => (0 : ℕ)) = 0 from rfl, clockAvg_zero]
    simpa only [List.append_nil] using
      (hF ((SameRecord.refl (E ++ [kick y])).append SameRecord.empty)).symm
  exact ⟨E, hh, hc, le_of_eq (by rw [average, hν o h]; rfl)⟩

end PhaseNoise

end AtomArray.Transport
