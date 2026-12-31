/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.ClockPrice

/-!
# Equality in the minimum positive rate bound

Let B be the largest gauge dimension and d = ⌊B/2⌋ ≥ 1. Assume there is
no unitary return. A protocol of mean cost 1/d exists if and only if
the profile satisfies e(x) = x + 1 at each of d successive gauges
starting at a, with d ≤ a ≤ B − d. In particular for B even the whole
upper half of the profile below B is forced.

In a return protocol attaining equality, every step must attain its
individual growth bound. Cut the circuit immediately after the first
use of fresh qubits and rotate it. Choosing a least possible starting
gauge among all attaining circuits then gives the full interval.
-/

open Matrix OperatorQEC

namespace Reliability.ExactMemory

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  {N : KrausFamily X X} {hn : N.IsTP} {d g b : ℕ} {ks : List ℕ}

private theorem tight_payment {m k e B : ℕ} (hd : 0 < d) (hb : B / 2 = d)
    (hm : 0 < m) (hk : 0 < k) (he : e ≤ B) (hr : e ≤ m * 2 ^ k) (ht : e = m + k * d) :
    d ≤ m ∧ m + d ≤ e := by
  have hl := Nat.mul_le_mul_right d (show 1 ≤ k from hk)
  rw [Nat.one_mul] at hl
  refine ⟨?_, by omega⟩
  have hk' : k < 3 := by
    by_contra! h
    have hu := Nat.mul_le_mul_right d h
    omega
  interval_cases k <;> norm_num at hr ht <;> omega

variable [Nonempty A]

private theorem first_payment (h : ∀ m, ¬ Returns A m [fresh hn 0])
    (hd : 0 < d) (hb : (Fintype.card X / Fintype.card A) / 2 = d)
    (s : Stores A g (ks.map (fresh hn)) b)
    (he : g + ks.length = b + ks.sum * d) (hc : 0 < ks.sum) :
    ∃ (m : ℕ) (u v : List ℕ), d ≤ m ∧ m + d ≤ Fintype.card X / Fintype.card A ∧
      ks = u ++ v ∧ Stores A g (u.map (fresh hn)) m ∧ Stores A m (v.map (fresh hn)) b ∧
      ∀ x, g ≤ x → x < m + d → profile A N x = x + 1 := by
  induction ks generalizing g with
  | nil => simp at hc
  | cons k ks ih =>
    obtain ⟨t, hs, ht⟩ := stores_cons.mp s
    obtain ⟨hf, hp, hr⟩ := fresh_step_iff.mp hs
    have hg := grows_of_no_return (h g) hp
    have hB := (imageSize_of_pos hp).output_fits.le_capacity
    have h₀ := MeasuredClock.saved_le hB hr
    have h₁ := ht.growth_bound h
    rw [hb] at h₀ h₁
    rw [List.sum_cons] at hc
    rw [List.length_cons, List.sum_cons, Nat.add_mul] at he
    have hstep : profile A N g = g + 1 := by omega
    have hpay : profile A N g = t + k * d := by omega
    by_cases hz : k = 0
    · subst k
      rw [Nat.zero_mul] at hpay
      obtain ⟨m, u, v, hdm, hmb, hks, hu, hv, hprof⟩ :=
        ih ht (by omega) (by omega)
      refine ⟨m, 0 :: u, v, hdm, hmb, by rw [hks, List.cons_append],
        stores_cons.mpr ⟨t, hs, hu⟩, hv, fun x hlo hhi ↦ ?_⟩
      rcases hlo.eq_or_lt with rfl | hl
      · exact hstep
      exact hprof x (by omega) hhi
    obtain ⟨hdt, hte⟩ := tight_payment hd hb hf.1 (Nat.pos_of_ne_zero hz) hB hr hpay
    refine ⟨t, [k], ks, hdt, hte.trans hB, rfl,
      stores_cons.mpr ⟨t, hs, stores_nil.mpr ⟨hf, le_rfl⟩⟩, ht, fun x hlo hhi ↦ ?_⟩
    rwa [show x = g by omega]

/-- Every return protocol attaining the least possible positive rate
forces a full interval of consecutive gauges with unit growth. -/
theorem rigidity (h : ∀ m, ¬ Returns A m [fresh hn 0])
    (hd : 0 < d) (hb : (Fintype.card X / Fintype.card A) / 2 = d)
    (s : Returns A g (ks.map (fresh hn))) (hl : 0 < ks.length) (hc : ks.sum * d ≤ ks.length) :
    ∃ a, d ≤ a ∧ a + d ≤ Fintype.card X / Fintype.card A ∧ UnitGrowth A N a d := by
  let S := {a | ∃ l : List ℕ, Stores A a (l.map (fresh hn)) a ∧
    0 < l.length ∧ l.sum * d ≤ l.length}
  obtain ⟨l, hs, hp, hl'⟩ :=
    Nat.sInf_mem (s := S) ⟨g, ks, returns_iff.mp s, hl, hc⟩
  have hu := hs.growth_bound h
  rw [hb] at hu
  have hpos : 0 < l.sum := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle, Nat.zero_mul] at hu
    omega
  obtain ⟨m, u, v, hm, hB, he, h₀, h₁, hw⟩ := first_payment h hd hb hs (by omega) hpos
  have hmin : sInf S ≤ m := by
    apply Nat.sInf_le
    refine ⟨v ++ u, ?_, ?_, ?_⟩
    · rw [List.map_append]
      exact h₁.append h₀
    · rwa [List.length_append, Nat.add_comm, ← List.length_append, ← he]
    · rw [he, List.sum_append, List.length_append] at hl'
      rwa [List.sum_append, List.length_append, Nat.add_comm v.sum, Nat.add_comm v.length]
  exact ⟨m, hm, hB, fun x hx ↦ hw x (hmin.trans hx)⟩

/-- Characterization at the level of arbitrary finite-horizon protocols.
There need be no prescribed periodicity or intermediate recovery. -/
theorem minimum_positive_iff (h : ∀ m, ¬ Returns A m [fresh hn 0])
    (hd : 0 < d) (hb : (Fintype.card X / Fintype.card A) / 2 = d) :
    (∀ n, Affordable A hn 1 d 0 n) ↔
      ∃ a, d ≤ a ∧ a + d ≤ Fintype.card X / Fintype.card A ∧ UnitGrowth A N a d := by
  constructor
  · intro hs
    obtain ⟨_, _, hopt, hw⟩ :=
      (affordable_iff_period (p := 1) (q := d) (c := 0) (Nat.lt_succ_self _)).mp (hs _)
    rw [Nat.one_mul, Nat.mul_comm] at hw
    exact rigidity h hd hb hopt.returns hopt.positive hw
  · rintro ⟨a, ha, _, u⟩
    exact (u.optimal h hd ha hb).affordable (by rw [sum_pulse, length_pulse hd,
      Nat.one_mul, Nat.mul_one]) 0

end Reliability.ExactMemory
