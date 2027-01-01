/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.RecordChronology
import FTQCLean.FT.Noise.Location.KrausRecordTraceNorm

/-!
# Whole-record trace-norm interfaces for signed physical schedules

The evolution acts on signed Hermitian blocks, and taking a norm never
means reading a single outcome or substituting a matrix operator norm.
When histories merge, their contributions are first added in that block.
-/

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.RecordChronology

/-- The sum gauge of a finite dependent record. -/
def Gauge.record {I : Type} [Fintype I] {V : I → Type} [∀ i, AddCommGroup (V i)]
    (g : ∀ i, Gauge (V i)) : Gauge (∀ i, V i) where
  size x := ∑ i, (g i).size (x i)
  nonneg x := sum_nonneg fun i _ => (g i).nonneg (x i)
  zero := by simp
  add_le x y := by
    change (∑ i, (g i).size (x i + y i)) ≤ _
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => (g i).add_le (x i) (y i)
  zsmul_le z x := by
    change (∑ i, (g i).size (z • x i)) ≤ _
    rw [mul_sum]
    exact sum_le_sum fun i _ => (g i).zsmul_le z (x i)

variable {I J : Type} [Fintype I] [Fintype J] {V : I → Type} {W : J → Type}
  [∀ i, AddCommGroup (V i)] [∀ j, AddCommGroup (W j)]
  [∀ i, Module ℝ (V i)] [∀ j, Module ℝ (W j)]

/-- Output record (j) gathers precisely the contributions routed to
that record. An earlier history may change both the operation and route. -/
def stream (C : ∀ j i, V i →ₗ[ℝ] W j) : (∀ i, V i) →ₗ[ℝ] (∀ j, W j) where
  toFun x j := ∑ i, C j i (x i)
  map_add' x y := by ext j; simp [sum_add_distrib]
  map_smul' c x := by ext j; simp [smul_sum]

omit [Fintype J] in
@[simp] theorem stream_apply (C : ∀ j i, V i →ₗ[ℝ] W j) (x : ∀ i, V i) (j : J) :
    stream C x j = ∑ i, C j i (x i) := rfl

/-- A local budget pays for the **whole** output column at a history,
then lifts without a history-count factor to arbitrary input blocks. -/
theorem stream_le (g : ∀ i, Gauge (V i)) (h : ∀ j, Gauge (W j))
    (C : ∀ j i, V i →ₗ[ℝ] W j) (b : ℝ)
    (hb : ∀ i x, ∑ j, (h j).size (C j i x) ≤ b * (g i).size x) (x : ∀ i, V i) :
    (Gauge.record h).size (stream C x) ≤ b * (Gauge.record g).size x := by
  change (∑ j, (h j).size (∑ i, C j i (x i))) ≤ b * ∑ i, (g i).size (x i)
  calc
    _ ≤ ∑ j, ∑ i, (h j).size (C j i (x i)) :=
      sum_le_sum fun j _ => (h j).sum_le _ _
    _ = ∑ i, ∑ j, (h j).size (C j i (x i)) := sum_comm
    _ ≤ ∑ i, b * (g i).size (x i) := sum_le_sum fun i _ => hb i (x i)
    _ = _ := (mul_sum _ _ _).symm

omit [Fintype J] in
/-- Matched actual and ideal record columns are subtracted before any
norm or coarsening is taken. -/
theorem stream_sub (A B : ∀ j i, V i →ₗ[ℝ] W j) :
    stream A - stream B = stream (fun j i => A j i - B j i) := by
  ext x j
  simp [sum_sub_distrib]

/-- Merging labels cannot increase the entire output gauge. It may
cancel signed contributions in a single reported record. -/
theorem route_le [DecidableEq J] {O : Type} [Fintype O] {X : Type} [AddCommGroup X]
    (h : Gauge X) (route : O → J) (v : O → X) :
    (∑ j : J, h.size (∑ o ∈ univ.filter (fun o => route o = j), v o)) ≤
      ∑ o, h.size (v o) := by
  classical
  calc
    _ ≤ ∑ j : J, ∑ o ∈ univ.filter (fun o => route o = j), h.size (v o) :=
      sum_le_sum fun _ _ => h.sum_le _ _
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro o _
      simp

end FTQCLean.RecordChronology

namespace FTQCLean.HermitianRecordChronology

open RecordChronology KrausRecordTraceNorm

/-- The physically relevant real vector space of signed operator blocks. -/
abbrev Hermitian (n : ℕ) := selfAdjoint (Matrix (Fin n) (Fin n) ℂ)

/-- Equip the Hermitian blocks with their actual trace-norm gauge. -/
noncomputable def traceGauge (n : ℕ) : Gauge (Hermitian n) where
  size X := traceNorm X.val
  nonneg X := traceNorm_nonneg X.val
  zero := traceNorm_zero
  add_le X Y := traceNorm_add_le X.val Y.val
  zsmul_le z X := by
    change traceNorm (z • X.val) ≤ _
    rw [← Int.cast_smul_eq_zsmul ℂ, traceNorm_smul, Complex.norm_intCast,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

variable {m n : ℕ}

/-- An individual Kraus sandwich is real-linear on signed Hermitian blocks. -/
def sandwich (K : Matrix (Fin m) (Fin n) ℂ) : Hermitian n →ₗ[ℝ] Hermitian m where
  toFun X := ⟨K * X.val * Kᴴ, (outcome_isHermitian (fun _ : Unit => K) X.val
    (isSelfAdjoint_iff.mp (selfAdjoint.isSelfAdjoint (x := X))) ()).eq⟩
  map_add' X Y := by
    apply Subtype.ext
    change K * (X.val + Y.val) * Kᴴ = _
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c X := by
    apply Subtype.ext
    change K * (c • X.val) * Kᴴ = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl

@[simp] theorem sandwich_val (K : Matrix (Fin m) (Fin n) ℂ) (X : Hermitian n) :
    (sandwich K X).val = K * X.val * Kᴴ := rfl

variable {O : Type} [Fintype O]

/-- On one input block, keep all complete physical outcomes. -/
theorem complete_column_le (K : O → Matrix (Fin m) (Fin n) ℂ)
    (hK : ∑ o, (K o)ᴴ * K o = 1) (X : Hermitian n) :
    (∑ o, (traceGauge m).size (sandwich (K o) X)) ≤ (traceGauge n).size X :=
  sum_outcome_traceNorm_le K hK X.val (isSelfAdjoint_iff.mp (selfAdjoint.isSelfAdjoint (x := X)))

/-- Sum physical outcomes whose reported transcript agrees. This does
not resample, discard probability mass, or read a hidden marker. -/
noncomputable def routedColumn {J : Type} [DecidableEq J]
    (K : O → Matrix (Fin m) (Fin n) ℂ) (route : O → J) (j : J) :
    Hermitian n →ₗ[ℝ] Hermitian m :=
  ∑ o ∈ univ.filter (fun o => route o = j), sandwich (K o)

@[simp] theorem routedColumn_apply {J : Type} [DecidableEq J]
    (K : O → Matrix (Fin m) (Fin n) ℂ) (route : O → J) (j : J) (X : Hermitian n) :
    routedColumn K route j X = ∑ o ∈ univ.filter (fun o => route o = j), sandwich (K o) X := by
  simp [routedColumn, LinearMap.sum_apply]

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-- The full physical step uses the family and route at each input
history, including any classically controlled operation. -/
noncomputable def routedStep (K : I → O → Matrix (Fin m) (Fin n) ℂ) (route : I → O → J) :
    (I → Hermitian n) →ₗ[ℝ] (J → Hermitian m) :=
  stream (fun j i => routedColumn (K i) (route i) j)

/-- If every history-selected family is complete, the actual step
contracts the full recorded trace norm on arbitrary signed input. -/
theorem routedStep_le (K : I → O → Matrix (Fin m) (Fin n) ℂ) (route : I → O → J)
    (hK : ∀ i, ∑ o, (K i o)ᴴ * K i o = 1) (x : I → Hermitian n) :
    (Gauge.record fun _ : J => traceGauge m).size (routedStep K route x) ≤
      (Gauge.record fun _ : I => traceGauge n).size x := by
  conv_rhs => rw [← one_mul ((Gauge.record fun _ : I => traceGauge n).size x)]
  apply stream_le
  intro i X
  rw [one_mul]
  simp only [routedColumn_apply]
  exact (route_le (traceGauge m) (route i) _).trans (complete_column_le (K i) (hK i) X)

/-- The aligned outcome differences may be bounded before forgetting
any label. The actual and ideal routing agrees on labels, so signed
coarsening happens only after subtraction. -/
theorem routedStep_sub_le (A B : I → O → Matrix (Fin m) (Fin n) ℂ) (route : I → O → J)
    (ε : ℝ) (hε : ∀ i (X : Hermitian n),
      ∑ o, (traceGauge m).size (sandwich (A i o) X - sandwich (B i o) X) ≤
        ε * (traceGauge n).size X) (x : I → Hermitian n) :
    (Gauge.record fun _ : J => traceGauge m).size ((routedStep A route - routedStep B route) x) ≤
      ε * (Gauge.record fun _ : I => traceGauge n).size x := by
  unfold routedStep
  rw [stream_sub]
  apply stream_le
  intro i X
  simp only [LinearMap.sub_apply, routedColumn_apply, ← sum_sub_distrib]
  exact (route_le (traceGauge m) (route i) _).trans (hε i X)

end FTQCLean.HermitianRecordChronology
