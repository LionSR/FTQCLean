/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageFlags

/-!
# Leakage with incomplete reports and ordinary faults

A visible layer (false) records reported starts and a hidden layer
(true) contains unreported leakage and ordinary faults. An event in
either layer can cover a fault. A report is allowed to have no effect.
Only the OR of the visible bits within each block is used by the
decoder. The sufficient condition is local-stochastic on the two
layers jointly, without independence or exclusivity assumptions.
-/

open Finset

namespace Toric.Extraction.Leakage.Partial

variable {L T m : ℕ} {v h p : ℝ}

/-- Ordinary rate `p`, visible leak rate `v` and hidden leak rate `h`. -/
def rates (p v h : ℝ) (x : Bool × Mech L T) : ℝ :=
  if x.1 then rate p h x.2 else rate 0 v x.2

/-- All mechanisms allowed to cover a fault, whether reported or hidden. -/
def active (S : Finset (Bool × Mech L T)) := erasureSet S ∪ pauliSet S

/-- One coarse flag for every block with a report. -/
def reports (hm : 1 ≤ m) (S : Finset (Bool × Mech L T)) : Finset (Block L T m) :=
  (erasureSet S).image (blockOf hm)

private def mark (hm : 1 ≤ m) (x : Bool × Mech L T) : Bool × Block L T m :=
  (x.1, blockOf hm x.2)

/-- Both sets of marks. The decoder only sees the visible part. -/
def marked (hm : 1 ≤ m) (S : Finset (Bool × Mech L T)) : Finset (Bool × Block L T m) :=
  S.image (mark hm)

theorem visible (hm : 1 ≤ m) (S : Finset (Bool × Mech L T)) :
    erasureSet (marked hm S) = reports hm S := by
  ext b
  simp [marked, mark, reports]

theorem projection (hm : 1 ≤ m) (S : Finset (Bool × Mech L T)) :
    erasureSet (marked hm S) ∪ pauliSet (marked hm S) = (active S).image (blockOf hm) := by
  ext b
  simp [marked, mark, active, image_union]

private theorem link (hm : 1 ≤ m) (hp : 0 ≤ p) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (a : Bool × Block L T m) :
    linkRate (fun x => some (mark hm x)) (rates p v h) a ≤
      erasurePauliRate (4 * m * v) (blockRate m p h) a := by
  rcases a with ⟨b,a⟩
  cases b
  · simpa [linkRate, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, rates, mark,
      blockRate] using block_linkRate_le hm a (p := 0) le_rfl hv
  · simpa [linkRate, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, rates, mark] using
      block_linkRate_le hm a hp hh

variable {Ω : Type*} [Fintype Ω]

theorem noise (hm : 1 ≤ m) (M : Ω → Finset (Bool × Mech L T)) (w : Ω → ℝ)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hn : IsLocalStochastic (Mechanism.mechanismLaw M w) (rates p v h)) :
    IsLocalStochastic (Mechanism.mechanismLaw (fun ω => marked hm (M ω)) w)
      (erasurePauliRate (4 * m * v) (blockRate m p h)) := by
  let f := fun x : Bool × Mech L T => some (mark hm x)
  have eq (S : Finset (Bool × Mech L T)) : labelSet f S = marked hm S := by
    ext b
    simp [f, marked]
  have law : Mechanism.mechanismLaw (fun ω => marked hm (M ω)) w =
      pushWeight f (Mechanism.mechanismLaw M w) := by
    funext S
    unfold pushWeight Mechanism.mechanismLaw
    rw [sum_fiberwise_eq_sum_filter]
    simp [eq]
  rw [law]
  exact (hn.pushWeight f).mono (link hm hp hv hh)

/-- Ratio of the geometric tail with imperfect flags. -/
noncomputable def ratio (m : ℕ) (p v h : ℝ) : ℝ :=
  Real.exp 1 * 74 * (4 * m * v + 2 * Real.sqrt (blockRate m p h))

theorem ratio_nonneg (hv : 0 ≤ v) : 0 ≤ ratio m p v h := by
  unfold ratio
  positivity

theorem ratio_le (hv : 0 ≤ v) {s : ℝ} (hs : 0 ≤ s)
    (hz : (16 * m + 2) * p + 4 * m * h ≤ s ^ 2) :
    ratio m p v h ≤ 805 * m * v + 403 * s := by
  have hr : Real.sqrt (blockRate m p h) ≤ s := (Real.sqrt_le_iff).mpr ⟨hs, hz⟩
  have he : Real.exp 1 * 74 ≤ 1006 / 5 := by linarith [Real.exp_one_lt_d9]
  unfold ratio
  calc
    _ ≤ 1006 / 5 * (4 * m * v + 2 * s) := by gcongr
    _ ≤ _ := by linarith [show (0 : ℝ) ≤ m * v by positivity]

open Classical in
/-- **Coarse reports with missed leaks.** The hidden starts and
ordinary faults are both charged under the same square root. -/
theorem failure_le (hL : 2 ≤ L) (hm : 1 ≤ m)
    (A : Ω → FaultAssignment L T) (M : Ω → Finset (Bool × Mech L T)) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (he : ∀ ω, Mechanism.Explains (footprint m) (A ω) (active (M ω)))
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hn : IsLocalStochastic (Mechanism.mechanismLaw M w) (rates p v h))
    (hr : ratio m p v h < 1) :
    ∑ ω with RecordFailure hL (A ω) (Flags.recover hL (reports hm (M ω))), w ω ≤
      (L : ℝ) * ((T + m - 1) / m : ℕ) / 100 *
        ratio m p v h ^ ((L + 1) / 2) / (1 - ratio m p v h) := by
  simp_rw [← visible]
  exact Flags.blocks_le hL A (fun ω => marked hm (M ω)) w hw
    (fun ω => by rw [projection]; exact block_explains hm (he ω))
    (by positivity) (by unfold blockRate; positivity) (noise hm M w hp hv hh hn) hr

end Toric.Extraction.Leakage.Partial
