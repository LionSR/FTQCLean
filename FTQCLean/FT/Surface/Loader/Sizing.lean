/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Parameters
import FTQCLean.FT.Surface.Loader.UniformEstimate
import FTQCLean.FT.Surface.Loader.DataCap
import FTQCLean.FT.Surface.Loader.DataBound

/-!
# A uniform logarithmic choice of window and factory level
-/

section

/-!
## Exponential decay on a preassigned distance sequence

Factor the existing uniform register error into a polynomial
and a geometric term. Use a common ratio also covering the
raw injection component of the recursive QRM factory bound.
-/

open Finset Matrix SurfaceComputation
open PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

open SurfaceComputation.Window FrameDem

open SurfaceDelivery
open Register.Factory
open Register.Factory.Prepared
open Sweep.Latency.Concurrent (supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q small)
open LatticeSurgery.Seam.Parallel.Register (cost below)
open Filter
open scoped Topology

variable {d : ℕ}

noncomputable def spatial := 2 * Real.exp 1 * 10 * Real.sqrt (effectiveRate q)
noncomputable def overhead := 58 / (Real.exp 1 * 10) / (1 - spatial)
noncomputable def raw := injWeight 25 q
noncomputable def distill := 4 * 14865 * raw ^ 2
noncomputable def ratio := max spatial (max distill (1 / 2))

theorem spatial_lt : spatial < 1 :=
  rate_lt_one (by unfold q;positivity)
    (below (by norm_num) (by unfold q;positivity) Sweep.Latency.Concurrent.Live.small).1

theorem ratio_lt : ratio < 1 :=
  max_lt spatial_lt (max_lt
    (below (by norm_num) (by unfold q;positivity) Sweep.Latency.Concurrent.Live.small).2.2
    (by norm_num))

theorem ratio_pos : 0 < ratio :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ((le_max_right ..).trans (le_max_right ..))

theorem overhead_pos : 0 < overhead := by
  have h := sub_pos.mpr spatial_lt
  unfold overhead
  positivity

theorem raw_pos : 0 < raw := by
  unfold raw injWeight q
  positivity

theorem spatial_cost (d : ℕ) : cost q d = overhead * (d : ℝ) ^ 3 * spatial ^ d := by
  unfold cost uniformBound overhead spatial
  push_cast
  ring

theorem cost_limit : Tendsto (fun d => cost q d) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (by unfold spatial;positivity) spatial_lt).const_mul overhead
  rw [mul_zero] at h
  simp only [spatial_cost,mul_assoc]
  exact h

theorem small_cost :
    ∃ D : ℕ, ∀ d ≥ D, 21774 * cost q d ≤ 1 / 2800 := by
  have h := cost_limit.const_mul 21774
  rw [mul_zero] at h
  obtain ⟨D,v⟩ := eventually_atTop.1 (h.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2800)))
  exact ⟨D,fun d hd => (v d hd).le⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

end

section

/-!
## A factory level at every distance

Three to the number of levels lies between 2d+1 and 9d.
Then the exponent in the existing QRM15 failure estimate
is at least d, with a linear floor in the same spatial cost.
-/

open Finset Matrix SurfaceComputation
open PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

open SurfaceComputation.Window FrameDem

open SurfaceDelivery
open Register.Factory
open Register.Factory.Prepared
open Sweep.Latency.Concurrent (supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q small)
open LatticeSurgery.Seam.Parallel.Register (cost below)
open Filter
open scoped Topology

variable {K r : ℕ}

def Fits (K r : ℕ) :=
  2 * (K + 2) + 1 ≤ 3 ^ r ∧ 3 ^ r ≤ 9 * (K + 2)

theorem level (K : ℕ) : ∃ r, Fits K r := by
  let t := 2 * (K + 2) + 1
  have h : ∃ r, t ≤ 3 ^ r := ⟨t,Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (by decide) _)⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases e : Nat.find h with
  | zero => rw [pow_zero];omega
  | succ r =>
    have a := lt_of_not_ge (Nat.find_min h (show r < Nat.find h by omega))
    unfold t at a
    rw [pow_succ]
    omega

theorem perturb {δ : ℝ} (pos : 0 ≤ δ) (h : δ ≤ 1 / 2800) :
    3 * δ + 4 * δ ^ 3 ≤ 4 * δ ∧ 32 * 14865 * (3 * δ + 4 * δ ^ 3) ^ 2 ≤ 1 := by
  have s : δ ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ pos h 2).trans (by norm_num)
  have a : 3 * δ + 4 * δ ^ 3 ≤ 4 * δ := by
    linarith only [mul_le_mul_of_nonneg_left s pos]
  have c : (3 * δ + 4 * δ ^ 3) ^ 2 ≤ (4 / 2800) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  exact ⟨a,(mul_le_mul_of_nonneg_left c (by norm_num : (0 : ℝ) ≤ 32 * 14865)).trans
    (by norm_num)⟩

theorem factory (hr : Fits K r) (h : 21774 * cost q (K + 2) ≤ 1 / 2800) :
    supplyCost q K r ≤ raw * ratio ^ (K + 2) + 8 * (21774 * cost q (K + 2)) := by
  have a := Relay.Tree.cost_nonneg K
  obtain ⟨b,u⟩ := perturb (by positivity) h
  have z := factoryBound_le raw_pos.le (by positivity) u r
  have d : K + 2 ≤ (3 ^ r - 1) / 2 := by have := hr.1;omega
  have t : distill ≤ ratio := (le_max_left ..).trans (le_max_right ..)
  have e := (pow_le_pow_left₀ (by unfold distill;positivity) t _).trans
    (pow_le_pow_of_le_one ratio_pos.le ratio_lt.le d)
  exact z.trans (add_le_add (mul_le_mul_of_nonneg_left e raw_pos.le) (by linarith only [b]))

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

end

section

/-!
## One bound for the factory and register

Below the existing physical rate this estimate decays
exponentially in the chosen distance, even before varying the
lookahead. It includes all reject branches of the factory.
-/

open Finset Matrix SurfaceComputation
open PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

open SurfaceComputation.Window FrameDem

open SurfaceDelivery
open Register.Factory
open Register.Factory.Prepared
open Sweep.Latency.Concurrent (supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q small)
open LatticeSurgery.Seam.Parallel.Register (cost below)
open Filter
open scoped Topology

variable {K r : ℕ}

noncomputable def coefficient := (1 + 8 * 21774) * overhead + raw

theorem coefficient_pos : 0 < coefficient := by
  have := overhead_pos
  have := raw_pos
  unfold coefficient
  positivity

theorem combined (hr : Fits K r) (h : 21774 * cost q (K + 2) ≤ 1 / 2800) :
    cost q (K + 2) + supplyCost q K r ≤
      coefficient * ((K + 2 : ℕ) : ℝ) ^ 3 * ratio ^ (K + 2) := by
  let d := K + 2
  let e := ratio ^ d
  have a : 0 ≤ e := pow_nonneg ratio_pos.le _
  have b : 1 ≤ (d : ℝ) ^ 3 :=
    one_le_pow₀ (Nat.one_le_cast.mpr (show 1 ≤ d by unfold d;omega))
  have c : cost q d ≤ overhead * (d : ℝ) ^ 3 * e := by
    rw [spatial_cost]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by unfold spatial;positivity) (le_max_left _ _) _) (by have := overhead_pos;positivity)
  have u : raw * e ≤ raw * (d : ℝ) ^ 3 * e := by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right raw_pos.le b) a
  have f : supplyCost q K r ≤ raw * e + 8 * (21774 * cost q d) := factory hr h
  change cost q d + supplyCost q K r ≤ coefficient * (d : ℝ) ^ 3 * e
  unfold coefficient
  linarith only [c,u,f]

theorem eventual :
    ∃ D : ℕ, ∀ {K r : ℕ}, D ≤ K + 2 → Fits K r →
      cost q (K + 2) + supplyCost q K r ≤
        coefficient * ((K + 2 : ℕ) : ℝ) ^ 3 * ratio ^ (K + 2) := by
  obtain ⟨D,a⟩ := small_cost
  exact ⟨D,fun h hr => combined hr (a _ h)⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

end

section

/-!
## Polynomial size of the reservations at the chosen level

For up to n inputs and n steps, each index count is bounded by
a constant times d^8 n^2. This gives distinct estimates for
the number of supply jobs and the number of comparison tests.
-/

open Finset Matrix SurfaceComputation
open PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

open SurfaceComputation.Window FrameDem

open SurfaceDelivery
open Register.Factory
open Register.Factory.Prepared
open Sweep.Latency.Concurrent (supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q small)
open LatticeSurgery.Seam.Parallel.Register (cost below)
open Filter
open scoped Topology

variable {K r n j : ℕ}

noncomputable def scale : ℝ := 190023 * 9 ^ 8 * 24

theorem scale_pos : 0 < scale := by unfold scale;positivity

theorem index (hn : 0 < n) (hj : j ≤ n) (hr : Fits K r) :
    (Fintype.card (Relay.Index K r j n) : ℝ) ≤ scale * ((K + 2 : ℕ) : ℝ) ^ 8 * (n : ℝ) ^ 2 := by
  have hs : Sweep.steps j n ≤ 24 * n ^ 2 := by
    unfold Sweep.steps Sweep.width
    have a : j / 2 + 1 + 1 ≤ 3 * n := by omega
    exact (Nat.mul_le_mul_right (8 * n) a).trans_eq (by ring)
  have a : ((K + 2 : ℕ) : ℝ) ≤ 9 * ((K + 2 : ℕ) : ℝ) := by
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have b : (3 : ℝ) ^ r ≤ 9 * ((K + 2 : ℕ) : ℝ) := by exact_mod_cast hr.2
  refine (Relay.index_cap a b hs).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  unfold scale
  ring

theorem jobs (hn : 0 < n) (hj : j ≤ n) (hr : Fits K r) :
    (Bounds.count K r j n : ℝ) ≤ 15 * scale * ((K + 2 : ℕ) : ℝ) ^ 8 * (n : ℝ) ^ 2 := by
  have a := Nat.cast_le (α := ℝ) |>.mpr (Prepared.job_count K
    (Relay.PortIndex K r j n) (Relay.Seeds r n))
  rw [Nat.cast_mul,Nat.cast_ofNat] at a
  exact (a.trans (mul_le_mul_of_nonneg_left (index hn hj hr) (by norm_num))).trans_eq (by ring)

theorem tests (hn : 0 < n) (hj : j ≤ n) (hr : Fits K r) :
    (Relay.checks K r j n : ℝ) ≤
      64 * scale ^ 3 * ((K + 2 : ℕ) : ℝ) ^ 24 * (n : ℝ) ^ 6 := by
  have pos : 1 ≤ Fintype.card (Relay.Index K r j n) :=
    Fintype.card_pos_iff.mpr ⟨Sum.inl (Sum.inl (Basis.first K r j hn))⟩
  have a := Nat.cast_le (α := ℝ) |>.mpr
    (Relay.checks_le (K := K) (r := r) (n := j) (k := n) pos le_rfl)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at a
  refine a.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (index hn hj hr) 3) (by norm_num)).trans_eq ?_)
  ring

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

end

section

/-!
## The original full adaptive error at all sufficiently large distances

Charge the register and supply tree before any branch
selection. The comparison error has a single geometric factor
with a polynomial depending on both word length and distance.
-/

open Finset Matrix SurfaceComputation
open PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

open SurfaceComputation.Window FrameDem

open SurfaceDelivery
open Register.Factory
open Register.Factory.Prepared
open Sweep.Latency.Concurrent (supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q small)
open LatticeSurgery.Seam.Parallel.Register (cost below)
open Filter
open scoped Topology

variable {K r n : ℕ}

noncomputable def constant := 2 * 1728 * 64 * scale ^ 3 * coefficient

theorem constant_pos : 0 < constant := by
  have := coefficient_pos
  have := scale_pos
  unfold constant
  positivity

theorem bound :
    ∃ D : ℕ, ∀ {K r n j : ℕ}, D ≤ K + 2 → 0 < n → j ≤ n → Fits K r →
      Buffered.budget K r j n ≤
        constant * ((K + 2 : ℕ) : ℝ) ^ 27 * (n : ℝ) ^ 6 * ratio ^ (K + 2) := by
  obtain ⟨D,h⟩ := eventual
  refine ⟨D,?_⟩
  intro K r n j hd hn hj hr
  have a := add_nonneg (Relay.Tree.cost_nonneg K)
    (supplyCost_nonneg K r (by unfold q;positivity) Sweep.Latency.Concurrent.Live.small)
  have hs := scale_pos
  have z := mul_le_mul (tests hn hj hr) (h hd hr) a (by positivity)
  rw [Buffered.budget,Prepared.budget,Relay.budget]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left z (by norm_num : (0 : ℝ) ≤ 1728))
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  unfold constant
  ring

noncomputable def slope := (1 + ratio) / (2 * ratio)

theorem slope_gt : 1 < slope := by
  rw [slope,lt_div_iff₀ (mul_pos (by norm_num) ratio_pos)]
  linarith only [ratio_lt]

theorem final_decay :
    ∃ D : ℕ, ∀ d ≥ D, constant * (d : ℝ) ^ 27 * (slope * ratio) ^ d ≤ 1 := by
  have h : slope * ratio = (1 + ratio) / 2 := by
    unfold slope
    field_simp [ratio_pos.ne']
  have a : 0 ≤ slope * ratio := by rw [h];linarith only [ratio_pos]
  have c : slope * ratio < 1 := by rw [h];linarith only [ratio_lt]
  have t := (tendsto_pow_const_mul_const_pow_of_lt_one 27 a c).const_mul constant
  rw [mul_zero] at t
  obtain ⟨D,v⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds zero_lt_one))
  exact ⟨D,fun d hd => by rw [mul_assoc constant]; exact (v d hd).le⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

end

section

/-!
## Paying for a growing register in the same geometric bound

A fixed exponential margin absorbs the sixth power of the
register length and the inverse target error. The remaining
distance bound is uniform over both parameters.
-/

open Finset Matrix SurfaceComputation
open PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

open SurfaceComputation.Window FrameDem

open SurfaceDelivery
open Register.Factory
open Register.Factory.Prepared
open Sweep.Latency.Concurrent (supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q small)
open LatticeSurgery.Seam.Parallel.Register (cost below)
open Filter
open scoped Topology

variable {d n : ℕ} {ε : ℝ}

theorem margin (hn : 0 < n) (he : 0 < ε) (hu : ε ≤ 1)
    (h : 6 * Real.log (n / ε) ≤ d * Real.log slope) :
    (n : ℝ) ^ 6 ≤ slope ^ d * ε := by
  have s : 0 < slope := zero_lt_one.trans slope_gt
  have cap : (n / ε) ^ (6 : ℕ) ≤ slope ^ d := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat]
    exact h
  rw [div_pow,div_le_iff₀ (by positivity)] at cap
  exact cap.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one he.le hu (by decide))
    (by positivity))

theorem allowed :
    ∃ D : ℕ, ∀ {K r n j : ℕ} {ε : ℝ}, D ≤ K + 2 → 0 < n → j ≤ n → Fits K r →
      0 < ε → ε ≤ 1 → 6 * Real.log (n / ε) ≤ ((K + 2 : ℕ) : ℝ) * Real.log slope →
        Buffered.budget K r j n ≤ ε := by
  obtain ⟨D,f⟩ := bound
  obtain ⟨E,g⟩ := final_decay
  refine ⟨max D E,?_⟩
  intro K r n j ε hd hn hj hr he hu h
  have a := margin hn he hu h
  have t := f (by omega : D ≤ K + 2) hn hj hr
  have z := mul_le_mul_of_nonneg_right (g (K + 2) (by omega)) he.le
  rw [mul_pow,one_mul] at z
  have u := constant_pos
  have v := ratio_pos
  refine t.trans ?_
  calc
    _ ≤ constant * ((K + 2 : ℕ) : ℝ) ^ 27 * (slope ^ (K + 2) * ε) * ratio ^ (K + 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by positivity)) (by positivity)
    _ = constant * ((K + 2 : ℕ) : ℝ) ^ 27 *
        (slope ^ (K + 2) * ratio ^ (K + 2)) * ε := by ring
    _ ≤ _ := z

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

end

section

/-!
## A fixed slope for all sufficiently large distances

The distance bound is linear in 1 + log(n/ε). It implies
the margin for the controller, the spatial bound used on
wide windows, and any fixed threshold for the row estimate.
-/

open Finset Matrix SurfaceComputation
open PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

open SurfaceComputation.Window FrameDem

open SurfaceDelivery
open Register.Factory
open Register.Factory.Prepared
open Sweep.Latency.Concurrent (supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q small)
open LatticeSurgery.Seam.Parallel.Register (cost below)
open Filter
open scoped Topology

variable {n K : ℕ} {ε : ℝ}

theorem all_distances (N : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {K n : ℕ} {ε : ℝ}, 0 < n → 0 < ε → ε ≤ 1 →
      L * (1 + Real.log (n / ε)) ≤ ((K + 2 : ℕ) : ℝ) →
      N ≤ K ∧ Certified.distance n (ε / 2) ≤ K + 2 ∧
        ∀ r, Fits K r → ∀ j ≤ n, Buffered.budget K r j n ≤ ε := by
  obtain ⟨D,f⟩ := allowed
  let x := 2 / Real.log 2
  let y := 6 / Real.log slope
  let z := Real.log (2 * Certified.constant)
  have ax : 0 < x := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have ay : 0 < y := div_pos (by norm_num) (Real.log_pos slope_gt)
  let L := (N : ℝ) + 2 + D + x * (1 + |z|) + y
  have u : (N : ℝ) + 2 + (D : ℝ) ≤ L := by
    unfold L
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right ay.le)
  have t : 1 ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) N,Nat.cast_nonneg (α := ℝ) D]
  refine ⟨L,t,?_⟩
  intro K n ε hn he hu h
  let l := Real.log (n / ε)
  have a : 0 ≤ l := Real.log_nonneg ((one_le_div he).mpr
    (hu.trans (Nat.one_le_cast.mpr hn)))
  have b : L ≤ ((K + 2 : ℕ) : ℝ) :=
    (le_mul_of_one_le_right (by linarith) (le_add_of_nonneg_right a)).trans h
  have q : N + 2 + D ≤ K + 2 := by exact_mod_cast (u.trans b)
  refine ⟨by omega,max_le (by omega) ?_,?_⟩
  · apply Nat.ceil_le.mpr
    have g : 0 < Certified.constant := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      unfold Certified.constant
      positivity
    rw [show Certified.constant * n / (ε / 2) = 2 * Certified.constant * (n / ε) by ring,
      Real.log_mul (by positivity) (by positivity)]
    have e : x * (1 + |z|) ≤ L := by
      unfold L
      exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right ay.le)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ 1 + l)).trans h)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (show z + l ≤ (1 + |z|) * (1 + l) by nlinarith [le_abs_self z,abs_nonneg z]) ax.le
  intro r hr j hj
  refine f (by omega) hn hj hr he hu ?_
  rw [← div_le_iff₀ (Real.log_pos slope_gt),← div_mul_eq_mul_div]
  have b' : y ≤ L := by unfold L;exact le_add_of_nonneg_left (by positivity)
  exact (mul_le_mul b' (le_add_of_nonneg_left zero_le_one) a (by linarith)).trans h

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

end

section

/-!
## Explicit logarithmic upper bound including every job

A count of all QRM, Bell, initial register, work, spare and
strip reservations contributes inside the logarithm. No bound
on the number of jobs requested by a realized branch is used.
-/

open Finset Matrix SurfaceComputation
open PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

open SurfaceComputation.Window FrameDem

open SurfaceDelivery
open Register.Factory
open Register.Factory.Prepared
open Sweep.Latency.Concurrent (supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q small)
open LatticeSurgery.Seam.Parallel.Register (cost below)
open Filter
open scoped Topology

variable {K r n j : ℕ} {ε : ℝ}

noncomputable def ceiling (d n : ℕ) (ε : ℝ) :=
  max 1 ⌈Real.log (144 * 15 * scale * (d : ℝ) ^ 12 * (n : ℝ) ^ 2 / ε) / Real.log 2⌉₊

theorem upper (hn : 0 < n) (hj : j ≤ n) (hr : Fits K r) (he : 0 < ε) :
    Bounds.horizon K r j n ε ≤ ceiling (K + 2) n ε := by
  have c := Bounds.count_pos K r j hn
  have u := jobs hn hj hr
  unfold Bounds.horizon Certified.horizon ceiling
  refine max_le_max le_rfl (Nat.ceil_mono
    (div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))))
  apply Real.log_le_log (by positivity)
  apply div_le_div_of_nonneg_right _ he.le
  have a : (↑(K + 1 : ℕ) + 1 : ℝ) = ((K + 2 : ℕ) : ℝ) := by push_cast;ring
  rw [a]
  exact (mul_le_mul_of_nonneg_left u (by positivity)).trans_eq (by ring)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.Sizing

end

section

/-!
## Minimum horizons at a given distance and factory level

The data cap allows an arbitrary common stock horizon. The
single horizon is used by every job. Both minima are over
the controller serving all programs and all physical laws
at the given rate.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Lanes

variable {K r n k : ℕ} {p ε : ℝ} {B : ℕ}
    (hk : 0 < k) (fit : Timed.Fits n)

def CappedAt (K r : ℕ) (p ε : ℝ) (B : ℕ) :=
  ∃ b : Policy n, (∀ i, b.data i ≤ B) ∧ Accurate hk fit K r b p ε

def UniformAt (K r : ℕ) (p ε : ℝ) (w : ℕ) :=
  Accurate hk fit K r (uniform n w) p ε

theorem optimized (hp : 0 ≤ p) (h : p ≤ Buffered.rate) (he : 0 < ε)
    (ok : Buffered.budget K r n k ≤ ε) :
    ∃ B W, IsLeast {w | CappedAt hk fit K r p ε w} B ∧
      IsLeast {w | UniformAt hk fit K r p ε w} W ∧ B ≤ W ∧
      W ≤ min (K + 2) (Bounds.horizon K r n k ε) := by
  classical
  have a : UniformAt hk fit K r p ε (K + 2) := sufficient hk fit h ok
  have g : UniformAt hk fit K r p ε (Bounds.horizon K r n k ε) :=
    Bounds.sufficient hk fit hp h he ok le_rfl
  have c : ∃ w, UniformAt hk fit K r p ε w := ⟨_,a⟩
  have e : ∃ w, CappedAt hk fit K r p ε w :=
    ⟨Nat.find c,uniform n (Nat.find c),fun _ => le_rfl,Nat.find_spec c⟩
  exact ⟨Nat.find e,Nat.find c,
    ⟨Nat.find_spec e,fun _ v => Nat.find_min' e v⟩,
    ⟨Nat.find_spec c,fun _ v => Nat.find_min' c v⟩,
    Nat.find_min' e ⟨uniform n _,fun _ => le_rfl,Nat.find_spec c⟩,
    le_min (Nat.find_min' c a) (Nat.find_min' c g)⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## Distance, program length and accuracy in a single window bound

For n inputs and n adaptive steps, every distance above a
fixed logarithmic multiple admits matching upper and lower
orders in log(nd/ε). Each clock uses the earlier growth and
factory circuits. Necessity concerns even the initial data
slots alone. Sufficiency uses one horizon on the entire pool.

The mark assignment in the lower bound is static and varies
with the location. The upper bound allows a correlated fault
support. Neither statement restricts the controller to an
efficient classical solve, or asserts a bound on merge latency.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Lanes

theorem logarithmic_at_distance {p : ℝ} (hp : 0 < p) (h : p ≤ Buffered.rate) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {K n : ℕ} {ε : ℝ} (hn : 0 < n) (fit : Timed.Fits n),
      0 < ε → ε ≤ 1 / 4 → L * (1 + Real.log (n / ε)) ≤ ((K + 2 : ℕ) : ℝ) →
      ∃ r B W, Sizing.Fits K r ∧
        IsLeast {w | CappedAt hn fit K r p ε w} B ∧
        IsLeast {w | UniformAt hn fit K r p ε w} W ∧ B ≤ W ∧
        Real.log (n * ((K + 2 : ℕ) : ℝ) / ε) ≤
          (B + 2 : ℝ) * (-Real.log p) + Real.log (8 * (gap B : ℝ)) ∧
        W ≤ min (K + 2) (Sizing.ceiling (K + 2) n ε) := by
  obtain ⟨N,g⟩ := required_at_distance hp (h.trans Bounds.rate_small.2)
  obtain ⟨L,hL,v⟩ := Sizing.all_distances N
  refine ⟨L,hL,?_⟩
  intro K n ε hn fit he hu large
  obtain ⟨r,hr⟩ := Sizing.level K
  obtain ⟨hK,hd,ready⟩ := v hn he (by linarith) large
  obtain ⟨B,W,z,t,c,a⟩ := optimized hn fit hp.le h he (ready r hr n le_rfl)
  refine ⟨r,B,W,hr,z,t,c,?_,a.trans (min_le_min le_rfl (Sizing.upper hn le_rfl hr he))⟩
  obtain ⟨b,hb,ok⟩ := z.1
  have u := g hK hn fit he hu hd b hb ok
  rwa [show ((K + 2 : ℕ) : ℝ) = (↑(K + 1 : ℕ) + 1 : ℝ) by push_cast;ring]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end
