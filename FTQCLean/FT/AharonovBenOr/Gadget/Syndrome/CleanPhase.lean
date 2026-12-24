/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanReserve

/-!
# The clean phase half

Support and translation invariance after the clean phase half, and the trace over the report
workspace.
-/

/-!
## Discarding the clean physical report workspace

Keep the first terminal word and the spectator reference. The second word
and every non-word port are traced. At fixed raw record, the report and scratch
registers agree on both sides of any surviving matrix entry.
-/

namespace FTQCLean.AharonovBenOr.CleanNativeReportTrace

open Matrix FeedbackGate
open scoped BigOperators Matrix
open CleanNativeReserve CleanReserveOutput CleanRawSyndromeInstrument PrivateReports

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p

/-- All addressed output ports other than the two words. -/
def ancillary (y : PrivateReports.Basis I p) :
    {s : PrivateReports.Site I p // ¬ wordPort s} → ZMod p :=
  fun s => y s.val

/-- The basis selection kernel for tracing all but the first output word.
Equality of the ancillary functions compares every discarded compiler port. -/
def traceMatches (u v : W) (a b : PrivateReports.Basis I p) : Prop :=
  (terminalWords a).1 = u ∧ (terminalWords b).1 = v ∧
    (terminalWords a).2 = (terminalWords b).2 ∧ ancillary a = ancillary b

open Classical in
/-- Entrywise partial trace of an embedded operator on pairs of words,
with independent reference indices. The basis map need not be surjective. -/
noncomputable def traceOnWords {R : Type*}
    (place : W × W → PrivateReports.Basis I p)
    (ρ : (W × W) × R → (W × W) × R → ℂ) :
    Matrix (W × R) (W × R) ℂ :=
  fun u v => ∑ a : W × W, ∑ b : W × W,
    if traceMatches u.1 v.1 (place a) (place b) then ρ (a, u.2) (b, v.2) else 0

/-- On a reported basis state the two physical word ports retain exactly
the word labels, regardless of report or reserve content. -/
@[simp] theorem terminalWords_reported (C : LinearCode (ZMod p) I) (q : ℕ)
    (a : W × W) (raw : I → W) :
    terminalWords (reported C q (a, raw)) = a := rfl

theorem ancillary_reported (C : LinearCode (ZMod p) I) (q : ℕ)
    (raw : I → W) (a b : W × W) :
    ancillary (reported C q (a, raw)) = ancillary (reported C q (b, raw)) := by
  funext s
  exact reported_off_words C q raw a b s.val s.property

/-- At fixed raw report, a trace over every physical garbage coordinate
reduces to equality of only the discarded second words. -/
theorem traceMatches_reported (C : LinearCode (ZMod p) I) (q : ℕ) (raw : I → W)
    (u v : W) (a b : W × W) :
    traceMatches u v (reported C q (a, raw)) (reported C q (b, raw)) ↔
      a.1 = u ∧ b.1 = v ∧ a.2 = b.2 := by
  simp [traceMatches, ancillary_reported C q raw a b]

/-- Every surviving clean branch ends in the full reported embedding
of the shifted or swapped words, not just at the correct data labels. -/
theorem placed_on_support {S : Type*} [AddCommGroup S] (check : W →+ S)
    (C : LinearCode (ZMod p) I) (hker : ∀ w, check w = 0 ↔ w ∈ C) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    (c : ℂ) (raw : I → W) (j : I) (a : W × W)
    (hx : rawMultiplier check c raw a.1 ≠ 0) :
    schedulePerm (reportAndUse C q order) (prepared (a, raw)) =
      reported C q (wireAction (decide (q < hammingNorm (correctionLeader C (raw j))))
        (correctionLeader C (raw j)) a, raw) := by
  have h := native_raw_wireAction check C hker q order hn hall c raw j a.1 a.2 hx
  calc
    _ = reported C q (terminalWords (schedulePerm (reportAndUse C q order)
        (prepared (a, raw))), raw) := reportAndUse_reported C q order hn hall a raw
    _ = _ := congrArg (fun w => reported C q (w, raw)) h

/-- Rewrite any joint operator for which the physical basis placement agrees
with the simplified placement on both indices of the nonzero support. -/
theorem traceOnWords_support_congr {R : Type*}
    (f g : W × W → PrivateReports.Basis I p)
    (ρ : (W × W) × R → (W × W) × R → ℂ)
    (h : ∀ a b, ρ a b ≠ 0 → f a.1 = g a.1 ∧ f b.1 = g b.1) :
    traceOnWords f ρ = traceOnWords g ρ := by
  classical
  ext u v
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hn : ρ (a, u.2) (b, v.2) = 0
  · simp [hn]
  · obtain ⟨ha, hb⟩ := h (a, u.2) (b, v.2) hn
    simp [ha, hb]

/-- Trace the reported embedding after the reversible word action.
There is no rank-one assumption on the input operator. -/
theorem traceOnWords_reported {R : Type*}
    (C : LinearCode (ZMod p) I) (q : ℕ) (raw : I → W)
    (reject : Bool) (l : W) (reserve : W → ℂ) (ρ : Matrix (W × R) (W × R) ℂ) :
    traceOnWords (fun a => reported C q (wireAction reject l a, raw))
      (fun a b => reserveDensity reserve a.1.2 b.1.2 * ρ (a.1.1, a.2) (b.1.1, b.2)) =
      output reject l reserve ρ := by
  classical
  ext u v
  let e := wireAction reject l
  let f (a b : W × W) := reserveDensity reserve (e.symm a).2 (e.symm b).2 *
    ρ ((e.symm a).1, u.2) ((e.symm b).1, v.2)
  calc
    _ = ∑ a : W × W, ∑ b : W × W, if
        a.1 = u.1 ∧ b.1 = v.1 ∧ a.2 = b.2 then f a b else 0 := by
      unfold traceOnWords
      apply Fintype.sum_equiv e
      intro a
      apply Fintype.sum_equiv e
      intro b
      simp only [traceMatches_reported, f, Equiv.symm_apply_apply, e]
    _ = _ := by
      simp only [Fintype.sum_prod_type, output]
      have hsum (i z : W) : (∑ j : W, ∑ k : W,
          if i = u.1 ∧ j = v.1 ∧ z = k then f (i, z) (j, k) else 0) =
          if i = u.1 then f (i, z) (v.1, z) else 0 := by
        by_cases hi : i = u.1
        · simp only [hi, true_and]
          have hk (j : W) : (∑ k : W,
              if j = v.1 ∧ z = k then f (u.1, z) (j, k) else 0) =
              if j = v.1 then f (u.1, z) (j, z) else 0 := by
            by_cases hj : j = v.1
            · simp [hj, eq_comm (a := z)]
            · simp [hj]
          simp_rw [hk]
          simp
        · simp [hi]
      simp_rw [hsum]
      change (∑ i : W, ∑ z : W, if i = u.1 then f (i, z) (v.1, z) else 0) =
        ∑ z : W, f (u.1, z) (v.1, z)
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The branch indexed by the retained raw word at each private bank.
The reserve is supplied independently of the data and reference. -/
noncomputable def physicalBranch {S R : Type*} [AddCommGroup S] (check : W →+ S)
    (C : LinearCode (ZMod p) I) (q : ℕ) (order : List I) (c : ℂ)
    (raw : I → W) (reserve : W → ℂ) (ρ : Matrix (W × R) (W × R) ℂ) :
    Matrix (W × R) (W × R) ℂ :=
  traceOnWords (fun a => schedulePerm (reportAndUse C q order) (prepared (a, raw)))
    (fun a b => reserveDensity reserve a.1.2 b.1.2 *
      branch check c raw ρ (a.1.1, a.2) (b.1.1, b.2))

/-- The physical addressed report schedule followed by the physical
garbage trace realizes the abstract accept-or-swap map at fixed raw
readout. The report is retained as a classical record, not postselected
away. The input to this stage is the joint operator from actual SUM extraction. -/
theorem native_report_trace {S R : Type*} [AddCommGroup S] (check : W →+ S)
    (C : LinearCode (ZMod p) I) (hker : ∀ w, check w = 0 ↔ w ∈ C) (q : ℕ)
    (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    (c : ℂ) (raw : I → W) (j : I) (reserve : W → ℂ)
    (ρ : Matrix (W × R) (W × R) ℂ) :
    physicalBranch check C q order c raw reserve ρ =
      output (decide (q < hammingNorm (correctionLeader C (raw j))))
        (correctionLeader C (raw j)) reserve (branch check c raw ρ) := by
  classical
  rw [physicalBranch, ← traceOnWords_reported C q raw]
  apply traceOnWords_support_congr
  intro a b hab
  have ha : rawMultiplier check c raw a.1.1 ≠ 0 := by
    intro hz
    exact hab (by simp [branch, hz])
  have hb : rawMultiplier check c raw b.1.1 ≠ 0 := by
    intro hz
    exact hab (by simp [branch, hz])
  exact ⟨placed_on_support check C hker q order hn hall c raw j a.1 ha,
    placed_on_support check C hker q order hn hall c raw j b.1 hb⟩

section Instrument

variable {S R : Type*} [AddCommGroup S] (check : (I → ZMod p) →+ S)

variable (C : LinearCode (ZMod p) I) (hker : ∀ w, check w = 0 ↔ w ∈ C)

variable (q : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order)

variable (c : ℂ) (j : I) (reserve : (I → ZMod p) → ℂ)

variable (hv : ∑ w : I → ZMod p, reserve w * star (reserve w) = 1)

include hker hn hall j hv

/-- The physical clean instrument preserves trace once summed over all
classical reports; rejecting a report does not mean discarding its weight. -/
theorem sum_physicalBranch_trace [Fintype R]
    (hc : ∑ w : W, target check c w * star (target check c w) = 1)
    (ρ : Matrix (W × R) (W × R) ℂ) :
    ∑ raw : I → W, (physicalBranch check C q order c raw reserve ρ).trace = ρ.trace := by
  simp_rw [native_report_trace check C hker q order hn hall c _ j]
  exact sum_corrected_trace check
    (fun raw => decide (q < hammingNorm (correctionLeader C (raw j))))
    (fun raw => correctionLeader C (raw j)) reserve hv c hc ρ

end Instrument

end FTQCLean.AharonovBenOr.CleanNativeReportTrace

/-!
## Support and translation invariance through the clean phase half
Separate left and right invariance is essential for code range. Invariance
under simultaneous conjugation by a translation would only give a commuting
operator and would not suffice.
-/

namespace FTQCLean.AharonovBenOr.CleanPhaseRange

open scoped BigOperators Matrix Kronecker
open CleanRawSyndromeInstrument CleanReserveOutput CleanNativeReportTrace

section Abstract

variable {W R : Type*} [AddCommGroup W]

/-- Both data indices are supported in the given set; the reference is arbitrary. -/
def Supported (E : Set W) (ρ : Matrix (W × R) (W × R) ℂ) : Prop :=
  ∀ u v, u.1 ∉ E ∨ v.1 ∉ E → ρ u v = 0

/-- Both indices are independently fixed by translations from the subgroup. -/
structure ShiftFixed (K : AddSubgroup W) (ρ : Matrix (W × R) (W × R) ℂ) : Prop where
  left : ∀ k ∈ K, ∀ u v, ρ (u.1 + k, u.2) v = ρ u v
  right : ∀ k ∈ K, ∀ u v, ρ u (v.1 + k, v.2) = ρ u v

/-- Conjugate only the data; this is the entrywise expression for
the data gate tensored with identity on the reference. -/
noncomputable def conjData [Fintype W] (U : Matrix W W ℂ)
    (ρ : Matrix (W × R) (W × R) ℂ) : Matrix (W × R) (W × R) ℂ :=
  fun u v => ∑ x : W, ∑ y : W, U u.1 x * ρ (x, u.2) (y, v.2) * star (U v.1 y)

omit [AddCommGroup W] in
/-- For finite references, the entrywise expression is the usual addressed
action by the data circuit and an identity operator on the reference. -/
theorem conjData_eq_kronecker [Fintype W] [Fintype R] [DecidableEq R]
    (U : Matrix W W ℂ) (ρ : Matrix (W × R) (W × R) ℂ) :
    conjData U ρ = (U ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (U ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  classical
  let V := U ⊗ₖ (1 : Matrix R R ℂ)
  have hleft (u v : W × R) :
      (V * ρ) u v = ∑ x : W, U u.1 x * ρ (x, u.2) v := by
    simp [V, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, mul_ite, ite_mul]
  have hright (u v : W × R) :
      (V * ρ * Vᴴ) u v = ∑ y : W, (V * ρ) u (y, v.2) * star (U v.1 y) := by
    simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fintype.sum_prod_type, ite_mul, apply_ite]
  ext u v
  change conjData U ρ u v = (V * ρ * Vᴴ) u v
  rw [hright]
  simp only [hleft, Finset.sum_mul, conjData]
  exact Finset.sum_comm

/-- If translation multiplies a finite sum by a nontrivial scalar, the
sum vanishes. The summation bijection is exact, with no counting loss. -/
theorem sum_eq_zero_of_shift [Fintype W] (f : W → ℂ) (k : W) (a : ℂ)
    (ha : a ≠ 1) (hf : ∀ x, f (x + k) = a * f x) :
    ∑ x, f x = 0 := by
  have he : (∑ x, f x) = a * ∑ x, f x := by
    calc
      _ = ∑ x, f (x + k) := Fintype.sum_equiv (Equiv.addRight k).symm _ _
        (fun x => by simp)
      _ = _ := by simp only [hf, Finset.mul_sum]
  have hz : (1 - a) * (∑ x, f x) = 0 := by
    rw [sub_mul, one_mul, ← he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (fun hn => ha (sub_eq_zero.mp hn).symm)

/-- Covariant Fourier rows kill input orbits when their character is
nontrivial. Both data indices become supported, with references untouched. -/
theorem conjData_supported [Fintype W] (E : Set W) (K : AddSubgroup W)
    (U : Matrix W W ℂ) {ρ : Matrix (W × R) (W × R) ℂ} (hρ : ShiftFixed K ρ)
    (hU : ∀ u ∉ E, ∃ k ∈ K, ∃ a : ℂ, a ≠ 1 ∧ ∀ x, U u (x + k) = a * U u x) :
    Supported E (conjData U ρ) := by
  intro u v huv
  unfold conjData
  rcases huv with hu | hv
  · obtain ⟨k, hk, a, ha, h⟩ := hU u.1 hu
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro y _
    apply sum_eq_zero_of_shift _ k a ha
    intro x
    simp only [h, hρ.left k hk (x, u.2) (y, v.2), mul_assoc]
  · obtain ⟨k, hk, a, ha, h⟩ := hU v.1 hv
    have hbar : star a ≠ 1 := by
      intro hz
      exact ha (by simpa using congrArg star hz)
    apply Finset.sum_eq_zero
    intro x _
    apply sum_eq_zero_of_shift _ k (star a) hbar
    intro y
    simp only [h, hρ.right k hk (x, u.2) (y, v.2), star_mul']
    ring

end Abstract

section Physical

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p

/-- Weighted character pairing in the Fourier matrix. -/
def weightedPair (c : I → (ZMod p)ˣ) (y x : W) : ZMod p :=
  ∑ i, y i * ((c i : ZMod p) * x i)

omit [DecidableEq I] in
theorem weightedPair_comm (c : I → (ZMod p)ˣ) (y x : W) :
    weightedPair c y x = weightedPair c x y := by
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq I] in
theorem weightedPair_add_right (c : I → (ZMod p)ˣ) (y x k : W) :
    weightedPair c y (x + k) = weightedPair c y x + weightedPair c y k := by
  simp only [weightedPair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

end Physical

end FTQCLean.AharonovBenOr.CleanPhaseRange
