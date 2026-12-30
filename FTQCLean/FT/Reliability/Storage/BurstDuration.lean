/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.BallDeficit
import FTQCLean.FT.Reliability.Storage.BurstSpacing
import FTQCLean.FT.Reliability.Storage.BurstProfile
import FTQCLean.FT.Reliability.Storage.FaultHistories
import FTQCLean.Quantum.Code.Subsystem.WindowScale

/-!
# Why a bounded number of bursts cannot attain the lifetime limit

In n physical qubits the cumulative fault budget is below n/2.
A second restriction appears if the number L of bursts is fixed.
Whenever n ≥ 512 L⁶, at least n/(L+1)³ of the quantity n minus twice
the cumulative budget remains unused. This holds regardless of the
locations of the boundaries between bursts.

At a cut use the dimension already forced by the preceding faults,
then the relative growth forced by the next burst. The two estimates
come from subspace expansion and a polynomial test respectively.
-/

open Matrix Real

namespace Reliability.ExactMemory.LocalFaults

open Harper

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Nontrivial A]
  {t g m b s k : ℕ} {ts : List ℕ}

private theorem budget (h : Step A g (round ι t) m)
    (hs : hammingBallCard 2 (Fintype.card ι) s ≤ g) :
    2 * (s + t) < Fintype.card ι ∧ m ≤ 2 ^ Fintype.card ι := by
  have hh : 2 * m ≤ 2 ^ Fintype.card ι := by
    refine (Nat.mul_le_mul_right _ (show 2 ≤ Fintype.card A from Fintype.one_lt_card)).trans ?_
    simpa [Word, ZMod.card] using h.2.1.2
  have he := step_ball h hs
  refine ⟨?_, by omega⟩
  by_contra! hle
  have := half_lt hle
  omega

private theorem scale {n r y : ℝ} (hn : 0 < n) (hy : 0 ≤ y)
    (h : 2 * y * √(y / n) ≤ 5 * r ^ 2 / (4 * n)) :
    64 * n * y ^ 3 ≤ 25 * r ^ 4 := by
  have he := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq_sqrt (by positivity)] at he
  field_simp at he
  linarith only [he]

/-- At a cut with an incoming ball of radius s, put r = n−2s.
The next burst has size at most a constant times (r⁴/n)^(1/3)
while r² ≥ 512 n. -/
theorem step_duration (h : Step A g (round ι t) m)
    (hs : hammingBallCard 2 (Fintype.card ι) s ≤ g)
    {r : ℝ} (he : 2 * (s : ℝ) + r = Fintype.card ι)
    (hh : 512 * (Fintype.card ι : ℝ) ≤ r ^ 2) :
    64 * (Fintype.card ι : ℝ) * (2 * (t : ℝ)) ^ 3 ≤ 25 * r ^ 4 := by
  obtain ⟨ht, hm⟩ := budget h hs
  have hr : 0 ≤ r := by
    have hu : 2 * (s : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (show 2 * s ≤ Fintype.card ι by omega)
    linarith only [he, hu]
  have hn : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hd : 2 * t < Fintype.card ι := by omega
  have hb := step_chebyshev (k := 0) h (Nat.le_succ (2 * t)) hd
  rw [pow_zero, mul_one] at hb
  have hg : (0 : ℝ) < g := by exact_mod_cast h.1
  have hm' : (0 : ℝ) < m := by exact_mod_cast h.2.1.1
  have hv : (0 : ℝ) < hammingBallCard 2 (Fintype.card ι) s :=
    by exact_mod_cast hammingBallCard_pos 2 (Fintype.card ι) s
  apply scale hn (by positivity)
  have ha := Window.angle_lower hd
  rw [Nat.cast_mul, Nat.cast_ofNat] at ha
  refine le_trans ?_ ((Window.log_lower hg hb).trans
    ((log_le_log (by positivity) ?_).trans (Ball.deficit hn hr he hh)))
  · linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg t)]
  gcongr
  exact_mod_cast ‹_›

private theorem iterate (h : Stores A g (ts.map (round ι)) b)
    (hn : (0 : ℝ) < Fintype.card ι) (hk : 0 < k)
    (hs : hammingBallCard 2 (Fintype.card ι) s ≤ g)
    (hi : (Fintype.card ι : ℝ) ≤ (k : ℝ) ^ 3 * (Fintype.card ι - 2 * (s : ℝ)))
    (hw : 512 * (k + ts.length - 1) ^ 6 ≤ Fintype.card ι) :
    (Fintype.card ι : ℝ) ≤ ((k + ts.length : ℕ) : ℝ) ^ 3 *
      (Fintype.card ι - 2 * ((s + ts.sum : ℕ) : ℝ)) := by
  induction ts generalizing g k s with
  | nil => simpa
  | cons t ts ih =>
    obtain ⟨m, h₁, h₂⟩ := stores_cons.mp h
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [List.length_cons] at hw ⊢
    have hlim : 512 * (k : ℝ) ^ 6 ≤ Fintype.card ι := by
      have hh : 512 * k ^ 6 ≤ Fintype.card ι := by
        refine le_trans ?_ hw
        gcongr
        omega
      exact_mod_cast hh
    have he := step_duration h₁ hs (show 2 * (s : ℝ) +
      (Fintype.card ι - 2 * (s : ℝ)) = Fintype.card ι by ring) (spacing_range hn hi hlim)
    have ht := (budget h₁ hs).1
    have hr : 2 * (s : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (show 2 * s ≤ Fintype.card ι by omega)
    have hj := spacing hn (sub_nonneg.mpr hr) (by linarith [Nat.cast_nonneg (α := ℝ) s])
      hk' hi he
    rw [List.sum_cons, ← Nat.add_assoc s t, show k + (ts.length + 1) =
      k + 1 + ts.length by omega]
    refine ih h₂ (Nat.succ_pos k) (step_ball h₁ hs) ?_ ?_
    · push_cast
      linarith only [hj]
    rwa [show k + 1 + ts.length = k + (ts.length + 1) by omega]

/-- With L bursts one must leave a gap below half the width. The
budget of a burst is the number of faults allowed before the next
intervention. No restriction is imposed on the intervening unitaries. -/
theorem Reliable.duration (h : Reliable A ι g ts) (hw : 512 * ts.length ^ 6 ≤ Fintype.card ι) :
    Fintype.card ι ≤ (ts.length + 1) ^ 3 * (Fintype.card ι - 2 * ts.sum) := by
  have ht := h.lifetime
  have hn : (0 : ℝ) < Fintype.card ι :=
    by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hh := iterate (s := 0) (protects_iff.mp h.protects) hn Nat.one_pos
    (by simpa using (show 1 ≤ g from h.1)) (by simp) (by simpa [Nat.add_comm] using hw)
  rw [Nat.add_comm 1, Nat.zero_add] at hh
  have hs : ((Fintype.card ι - 2 * ts.sum : ℕ) : ℝ) =
      (Fintype.card ι : ℝ) - 2 * ts.sum := by rw [Nat.cast_sub ht.le]; push_cast; rfl
  rw [← hs] at hh
  exact_mod_cast hh

end Reliability.ExactMemory.LocalFaults
