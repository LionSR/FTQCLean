/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.Reset.Bound
import FTQCLean.FT.Reliability.Storage.ControlledHistories

/-!
# The total supply and its timing

A pair (t,k) allows faults on t unknown sites followed by a control
using k fresh qubits. Zero is allowed in both positions. Count the
sum of all t, the sum of all k, and the number of positive k. Passing
to these three numbers gives bounds valid for all ways of placing the
controls and dividing the supply.

A period that returns the original code cannot use any of the initial
restriction of the gauge for a net gain. For a finite protocol allowing
a free final decoder, we account for that restriction once.
-/

open Real

noncomputable section

namespace Reliability.ExactMemory.LocalFaults.Supply

open Harper

/-- A pair of counts specifies the allowed errors and the control budget. -/
def stage (ι : Type) [Fintype ι] [DecidableEq ι] (z : ℕ × ℕ) : Round (Word ι) :=
  fresh (tp ι z.1) z.2

/-- Total number of faults, counting all the budgets. -/
def faults (s : List (ℕ × ℕ)) : ℕ := (s.map Prod.fst).sum

/-- Total cost in pure qubits. -/
def qubits (s : List (ℕ × ℕ)) : ℕ := (s.map Prod.snd).sum

/-- Number of occasions on which the controller receives pure qubits. -/
def occasions (s : List (ℕ × ℕ)) : ℕ := (s.map fun z ↦ z.2.nz).sum

/-- Largest integer strictly below half the width for positive n. -/
def midpoint (n : ℕ) : ℕ := (n - 1) / 2

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Nontrivial A]
  {s : List (ℕ × ℕ)} {g m : ℕ} {a b c p : ℝ}

/-- The radius terms at the intermediate cuts cancel. -/
theorem Bound.stores (h : Bound (Fintype.card ι) c a b)
    (hs : Stores A g (s.map (stage ι)) m) :
    c * (radius (Fintype.card ι) g + (faults s : ℝ)) ≤
      c * radius (Fintype.card ι) m + a * qubits s + b * occasions s := by
  induction s generalizing g with
  | nil =>
    simpa [faults, qubits, occasions] using mul_le_mul_of_nonneg_left
      (Nat.cast_le (α := ℝ) |>.mpr (radius_mono (Fintype.card ι) (stores_nil.mp hs).2)) h.value
  | cons z s ih =>
    obtain ⟨t, k⟩ := z
    obtain ⟨v, h₁, h₂⟩ := stores_cons.mp hs
    have hh := h.step (t := t) (k := k) h₁
    have ht := ih h₂
    simp only [faults, qubits, occasions, List.map_cons, List.sum_cons, Nat.cast_add] at ht ⊢
    linarith only [hh, ht]

theorem Bound.period (h : Bound (Fintype.card ι) c a b)
    (hs : Returns A g (s.map (stage ι))) :
    c * faults s ≤ a * qubits s + b * occasions s := by
  linarith only [h.stores (s := s) (returns_iff.mp hs)]

/-- For a protocol with a free final decoder, charge the increase
in the radius up to the midpoint just once. -/
theorem Bound.finite (h : Bound (Fintype.card ι) c a b)
    (hs : Defends A g (s.map (stage ι))) :
    c * (radius (Fintype.card ι) g + (faults s : ℝ) - midpoint (Fintype.card ι)) ≤
      a * qubits s + b * occasions s := by
  have hh := protects_iff.mp (defends_iff.mp hs)
  let B := Fintype.card (Word ι) / Fintype.card A
  have hf : Fits A (Word ι) B := ⟨hs.1.trans_le hh.fits.le_capacity, Nat.mul_div_le _ _⟩
  have hl : radius (Fintype.card ι) B ≤ midpoint (Fintype.card ι) := by
    have := radius_lt_half hf.1 (half_space hf)
    unfold midpoint
    omega
  have hr := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hl) h.value
  change Stores A g (s.map (stage ι)) B at hh
  linarith only [h.stores hh, hr]

/-- At every bias p this bounds the total duration purely in terms of
the width, the initial gauge, the total supply and the number of resets. -/
theorem duration (hs : Defends A g (s.map (stage ι))) (hp : 0 < p) (hp' : p < 1 / 2) :
    negLogit p * (radius (Fintype.card ι) g + (faults s : ℝ) - midpoint (Fintype.card ι)) ≤
      log 2 * qubits s +
        (negLogit p + (Fintype.card ι + (1 : ℝ)) * intercept p) * occasions s :=
  (Bound.entropy _ hp hp').finite hs

/-- A square root bound convenient when the resets are small
compared with the register. -/
theorem duration_sqrt (hs : Defends A g (s.map (stage ι))) :
    radius (Fintype.card ι) g + (faults s : ℝ) ≤
      midpoint (Fintype.card ι) + (occasions s : ℝ) +
      √((Fintype.card ι + (1 : ℝ)) * log 2 * qubits s * occasions s / 2) := by
  let z := radius (Fintype.card ι) g + (faults s : ℝ) - midpoint (Fintype.card ι)
  let L : ℝ := occasions s
  let E := (Fintype.card ι + (1 : ℝ)) * log 2 * qubits s
  have hl : 0 ≤ L := Nat.cast_nonneg _
  have he : 0 ≤ E := by
    have := log_pos (by norm_num : (1 : ℝ) < 2)
    unfold E
    positivity
  suffices z ≤ L + √(E * L / 2) by unfold z L E at this; linarith only [this]
  rcases le_or_gt z L with hz | hz
  · exact hz.trans (le_add_of_nonneg_right (sqrt_nonneg _))
  have hl' : 0 < L := by
    by_contra! hle
    have hz' := (Bound.half _).finite hs
    change 1 * z ≤ 0 * (qubits s : ℝ) + (midpoint (Fintype.card ι) : ℝ) * L at hz'
    rw [le_antisymm hle hl] at hz'
    linarith only [hz', hz, hl]
  let x := z / L
  have hx : 1 / 2 ≤ x := by unfold x; rw [le_div_iff₀ hl']; linarith
  have ht := (Bound.quadratic _ x hx).finite hs
  change (4 * x - 2) * z ≤ E + 2 * x ^ 2 * L at ht
  have hr : x * L = z := div_mul_cancel₀ _ hl'.ne'
  rw [← sub_le_iff_le_add', le_sqrt (by linarith) (by positivity)]
  have hu := mul_le_mul_of_nonneg_right ht hl
  rw [← hr] at hu ⊢ hz
  nlinarith only [hu, mul_le_mul_of_nonneg_right hz.le hl]

end Reliability.ExactMemory.LocalFaults.Supply

end
