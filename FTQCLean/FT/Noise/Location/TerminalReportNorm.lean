/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.RecordColumnNorm
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-!
# Signed classical terminal-report errors with a retained reference

After destructive measurement, classical report noise alters only the record
label. It does not act on the unnormalized reference block. The probabilities
must be grouped by the decoded label before a signed norm budget is charged.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.TerminalReportNorm

variable {W P Q : Type} [Fintype W] [Fintype P] [Fintype Q] [DecidableEq Q]

/-- At fixed true word, sum the native report probabilities with the same
decoded label. The report need not be a product of independent errors. -/
def bucket (label : P → Q) (weight : W → P → ℝ) (w : W) (q : Q) : ℝ :=
  ∑ r, if label r = q then weight w r else 0

/-- The probability of changing the decoded label, not of changing any
reported symbol. -/
def wrongMass (label : P → Q) (ideal : W → Q) (weight : W → P → ℝ) (w : W) : ℝ :=
  ∑ r, if label r ≠ ideal w then weight w r else 0

omit [Fintype W] [Fintype Q] in
theorem bucket_nonneg (label : P → Q) {weight : W → P → ℝ}
    (hn : ∀ w r, 0 ≤ weight w r) (w : W) (q : Q) :
    0 ≤ bucket label weight w q := by
  apply sum_nonneg
  intro r _
  split
  · exact hn w r
  · exact le_rfl

omit [Fintype W] in
theorem sum_bucket (label : P → Q) (weight : W → P → ℝ) (w : W) :
    ∑ q, bucket label weight w q = ∑ r, weight w r := by
  unfold bucket
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp

omit [Fintype W] [Fintype Q] in
theorem bucket_add_wrongMass (label : P → Q) (ideal : W → Q)
    (weight : W → P → ℝ) (w : W) :
    bucket label weight w (ideal w) + wrongMass label ideal weight w =
      ∑ r, weight w r := by
  unfold bucket wrongMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  by_cases h : label r = ideal w <;> simp [h]

omit [Fintype W] in
/-- With the correct label fixed, the signed difference to an ideal
delta column has exact total variation twice the wrong-label mass
(in the unhalved norm convention). -/
theorem sum_abs_signed (label : P → Q) (ideal : W → Q) {weight : W → P → ℝ}
    (hn : ∀ w r, 0 ≤ weight w r) (ht : ∀ w, (∑ r, weight w r) = 1) (w : W) :
    ∑ q, |bucket label weight w q - (if ideal w = q then 1 else 0)| =
      2 * wrongMass label ideal weight w := by
  have he := bucket_add_wrongMass label ideal weight w
  rw [ht] at he
  have hw : 0 ≤ wrongMass label ideal weight w := by
    apply sum_nonneg
    intro r _
    split
    · exact hn w r
    · exact le_rfl
  have hpoint (q : Q) : |bucket label weight w q - (if ideal w = q then 1 else 0)| =
      bucket label weight w q + (if ideal w = q then 1 - 2 * bucket label weight w q else 0) := by
    by_cases h : ideal w = q
    · subst q
      simp only [eq_self, ite_true]
      rw [abs_of_nonpos (by linarith)]
      linarith
    · simp [h, abs_of_nonneg (bucket_nonneg label hn w q)]
  simp_rw [hpoint]
  rw [sum_add_distrib, sum_bucket, ht]
  have hs : (∑ q : Q, if ideal w = q then 1 - 2 * bucket label weight w q else 0) =
      1 - 2 * bucket label weight w (ideal w) := by
    rw [sum_eq_single (ideal w)]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  rw [hs]
  linarith

variable {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual decoded terminal instrument, restricted to inputs that already
carry a classical true word. The reference block is multiplied by the
bucket probability and otherwise untouched. -/
def reportColumn (label : P → Q) (weight : W → P → ℝ) (q : Q) (w : W) : V →+ V where
  toFun x := bucket label weight w q • x
  map_zero' := smul_zero _
  map_add' := smul_add _

/-- The native ideal reader deterministically emits the correct label. -/
def idealColumn (ideal : W → Q) (q : Q) (w : W) : V →+ V where
  toFun x := (if ideal w = q then (1 : ℝ) else 0) • x
  map_zero' := smul_zero _
  map_add' := smul_add _

/-- The signed native transfer error as an additive reference block map. -/
def signedColumn (label : P → Q) (ideal : W → Q) (weight : W → P → ℝ)
    (q : Q) (w : W) : V →+ V :=
  reportColumn label weight q w - idealColumn ideal q w

omit [Fintype W] in
/-- Completeness and positivity give a norm-one recorded column for every
true word, even if the reference is entangled before measurement. -/
theorem report_column_norm (label : P → Q) {weight : W → P → ℝ}
    (hn : ∀ w r, 0 ≤ weight w r) (ht : ∀ w, (∑ r, weight w r) = 1)
    (w : W) (x : V) :
    ∑ q, ‖reportColumn label weight q w x‖ = ‖x‖ := by
  simp only [reportColumn, AddMonoidHom.coe_mk, ZeroHom.coe_mk, norm_smul, Real.norm_eq_abs]
  simp_rw [abs_of_nonneg (bucket_nonneg label hn w _)]
  rw [← sum_mul, sum_bucket, ht, one_mul]

omit [Fintype W] in
/-- The signed reader identity uses only absolute homogeneity of the
reference size. In particular it can be used with the matrix trace norm
without replacing the ambient matrix norm instance. -/
theorem signed_column_size (label : P → Q) (ideal : W → Q) {weight : W → P → ℝ}
    (hn : ∀ w r, 0 ≤ weight w r) (ht : ∀ w, (∑ r, weight w r) = 1)
    (size : V → ℝ) (hs : ∀ (c : ℝ) (v : V), size (c • v) = |c| * size v) (w : W) (x : V) :
    ∑ q, size (signedColumn label ideal weight q w x) =
      (2 * wrongMass label ideal weight w) * size x := by
  simp only [signedColumn, AddMonoidHom.sub_apply, reportColumn, idealColumn,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← sub_smul, hs]
  rw [← sum_mul, sum_abs_signed label ideal hn ht]

omit [Fintype W] in
/-- The physical-to-ideal column deviation charges exactly the mass of
misdecoded reports, even for signed reference blocks. -/
theorem signed_column_norm (label : P → Q) (ideal : W → Q) {weight : W → P → ℝ}
    (hn : ∀ w r, 0 ≤ weight w r) (ht : ∀ w, (∑ r, weight w r) = 1)
    (w : W) (x : V) :
    ∑ q, ‖signedColumn label ideal weight q w x‖ =
      (2 * wrongMass label ideal weight w) * ‖x‖ :=
  signed_column_size label ideal hn ht norm (fun c v => by rw [norm_smul, Real.norm_eq_abs]) w x

omit [Fintype W] in
/-- A uniform wrong-label probability gives the required whole-record
operator bound on the signed classical terminal location. -/
theorem signed_bound (label : P → Q) (ideal : W → Q) {weight : W → P → ℝ}
    (hn : ∀ w r, 0 ≤ weight w r) (ht : ∀ w, (∑ r, weight w r) = 1)
    {ε : ℝ} (hε : ∀ w, wrongMass label ideal weight w ≤ ε) :
    RecordColumnNorm.ColumnBound
      (signedColumn label ideal weight : Q → W → V →+ V)
      (2 * ε) := by
  intro w x
  rw [signed_column_norm label ideal hn ht]
  gcongr
  exact hε w

omit [Fintype Q] in
/-- Moving from physical report weights to decoded buckets commutes with
taking the unnormalized reference marginal over raw outcomes. -/
theorem run_report_eq (label : P → Q) (weight : W → P → ℝ) (x : W → V) (q : Q) :
    RecordColumnNorm.run (reportColumn label weight) x q =
      ∑ w, ∑ r with label r = q, weight w r • x w := by
  unfold RecordColumnNorm.run
  apply sum_congr rfl
  intro w _
  simp only [reportColumn, AddMonoidHom.coe_mk, ZeroHom.coe_mk, bucket, sum_smul, sum_filter]
  apply sum_congr rfl
  intro r _
  split <;> simp_all

end FTQCLean.TerminalReportNorm
