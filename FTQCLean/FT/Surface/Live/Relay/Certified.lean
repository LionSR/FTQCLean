/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Shipped

/-!
# Certifying both support points of the single-pulse experiment

Use the public witness bound on an auxiliary Bernoulli law. Choose
its entire bad budget below the smaller atom. Neither atom can then
be bad. This is a deterministic fact about two paths, so the real
single-fault experiment can use any Bernoulli parameter. No
conditional stochastic bound on a decoded history is used.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

namespace Corner

open Memory.Extraction (DeviceDraw)
open Bell.LastPulse (corner_seen)
open Sweep.Latency.Concurrent.Live (q rate small)
open Sweep.Latency.Concurrent (supplyCost)
open Sweep.Latency.Concurrent.Live (rate_pos)
open SurfaceDelivery (injWeight)
open Bell.LastPulse (coin)

theorem high : rate ≤ 1 / 2 := by unfold rate q; norm_num

theorem base_budget {K n k : ℕ} (hk : 0 < k) : rate ≤ budget K 0 n k := by
  have one : (1 : ℝ) ≤ checks K 0 n k := by
    exact_mod_cast (show 1 ≤ checks K 0 n k by unfold checks; omega)
  have raw : rate ≤ q := by unfold rate q; norm_num
  have b : q ≤ supplyCost q K 0 := by
    change q ≤ injWeight 25 q
    rw [injWeight, ← one_mul q]
    have hq : 0 ≤ q := by unfold q; positivity
    nlinarith [show 0 ≤ 3 * 384 * (2 * Real.exp 1 * 20) ^ 2 / (Real.exp 1 * 20) * q by
      positivity]
  have paying := (raw.trans b).trans (le_add_of_nonneg_left (Tree.cost_nonneg K))
  exact paying.trans (le_mul_of_one_le_left (rate_pos.le.trans paying) one)

theorem fit (n k : ℕ) (hk : 0 < k) : ∃ K r, budget K (r + 1) n k < rate := by
  obtain ⟨_, _, cap⟩ := parameters
  obtain ⟨K, r, _, _, ok⟩ := cap n k (rate / 2) (half_pos rate_pos) (by linarith [high])
  have h := ok.trans_lt (half_lt_self rate_pos)
  cases r with
  | zero => exact (h.not_ge (base_budget hk)).elim
  | succ r => exact ⟨K, r, h⟩

theorem first_probe : ∃ (i : Fin 4) (l : List (Fin 4)),
    (univ : Finset (Fin 4)).toList = i :: l := by
  have m : (0 : Fin 4) ∈ (univ : Finset (Fin 4)).toList := mem_toList.mpr (mem_univ _)
  cases h : (univ : Finset (Fin 4)).toList with
  | nil => simp [h] at m
  | cons i l => exact ⟨i, l, rfl⟩

theorem below_atom {E : Bool → Prop} [DecidablePred E]
    (h : ∑ b with E b, bernoulliWeight rate b < rate)
    (b : Bool) : ¬ E b := by
  intro hb
  have lo (c : Bool) : rate ≤ bernoulliWeight rate c := by
    cases c <;> simp [bernoulliWeight]
    linarith [high]
  exact h.not_ge ((lo b).trans (single_le_sum
    (fun c _ => rate_pos.le.trans (lo c)) (mem_filter.mpr ⟨mem_univ _, hb⟩)))

variable {K r n k : ℕ}

theorem certified (pay : budget K (r + 1) n k < rate) (j : Fin (8 * k)) (i : Fin 4)
    (b : Bool) : ¬ Bad (path K r n j i) (labels K r n k) b := by
  classical
  have hμ (u : Bool) : 0 ≤ bernoulliWeight rate u := by
    cases u <;> simp [bernoulliWeight] <;> linarith [high, rate_pos]
  have aux := coin (pulse K r n j i) rate_pos.le (by linarith [high])
  have ok := Witnessed.prob_le hμ aux (witnessed (path K r n j i) (labels K r n k)
    (fun _ => rate_pos.le) (fun _ => le_rfl))
  exact below_atom (ok.trans_lt pay) b

end Corner

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
