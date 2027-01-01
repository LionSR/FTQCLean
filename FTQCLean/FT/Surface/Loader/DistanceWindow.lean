/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.ReadoutBias
import FTQCLean.FT.Surface.Loader.Rate
import FTQCLean.FT.Surface.Trellis.RowContrast.Necessary
import FTQCLean.FT.Surface.Rolling.Lookahead.Threshold
import FTQCLean.FT.Surface.Loader.Risk

/-!
# Preparation lookahead at large prescribed distance
-/

section

/-!
## Uniform bounds on amplification inside one patch

The number of stages never exceeds d. For fixed positive p,
the chance of hitting every stage is at least one half at
all sufficiently large distances, uniformly in the lookahead.
We retain the finite-distance estimate separately.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

open Filter
open scoped Topology

variable {m b n k : ℕ} {p ε : ℝ}

theorem base (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : n + 2 * (b + 2) = m + 1) :
    0 ≤ 1 - 2 * chance p m b n ∧ 1 - 2 * chance p m b n ≤ 1 := by
  have a := Pairing.nonneg (pair 0 fit hp hu)
  rw [exact_chance 0 fit p] at a
  have u : 0 ≤ 1 - (1 - p) ^ (m + 1) :=
    sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  exact ⟨a,sub_le_self _ (by unfold chance; positivity)⟩

theorem mass_floor (hp : 0 < p) (hu : p ≤ 1 / 2) :
    ∃ N : ℕ, ∀ {m b n : ℕ}, N ≤ m → n + 2 * (b + 2) = m + 1 →
      p ^ (b + 2) ≤ 2 * chance p m b n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((Loader.limit hp (by linarith)).eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)))
  refine ⟨N,?_⟩
  intro m b n hm fit
  have u : 0 ≤ 1 - p := by linarith
  have a : 1 / 2 ≤ (1 - (1 - p) ^ (m + 1)) ^ n :=
    (hN m hm).le.trans (pow_le_pow_of_le_one
      (sub_nonneg.mpr (pow_le_one₀ u (by linarith))) (sub_le_self _ (pow_nonneg u _)) (by omega))
  unfold chance
  linarith only [mul_le_mul_of_nonneg_right a (pow_nonneg hp.le (b + 2))]

noncomputable def score (p : ℝ) (m b n : ℕ) := (1 + factor p m b n) / 2

theorem required (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : n + 2 * (b + 2) = m + 1)
    (ht : p ^ (b + 2) ≤ 2 * chance p m b n) (hk : 0 < k) (he : ε ≤ 1 / 4)
    (h : 1 - score p m b n ^ k ≤ ε) :
    k * (m + 1 : ℝ) * p ^ (b + 2) ≤ 8 * ε * gap b := by
  obtain ⟨a,c⟩ := base hp hu fit
  have u := ToggleLaw.penalty (d := population m b) a c hk he h
  rw [sub_sub_cancel] at u
  have e : (m + 1 : ℝ) ≤ (population m b : ℝ) * (gap b : ℝ) := by exact_mod_cast breadth m b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (gap b)))
  rw [mul_right_comm _ (2 * chance p m b n),mul_assoc (k : ℝ) (population m b) (gap b)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)) ht
    (pow_nonneg hp _) (by positivity)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## A single logical zero becomes a fair bit

For every fixed cap on the future reports consulted, the
actual destructive logical output on one patch converges to
the fair coin. The same estimate holds when the cap is varied
arbitrarily below that fixed bound.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

open Filter
open scoped Topology

variable {m b n k : ℕ} {p ε : ℝ}

theorem rational (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : n + 2 * (b + 2) = m + 1)
    (ht : p ^ (b + 2) ≤ 2 * chance p m b n) :
    factor p m b n * (m + 1 : ℝ) * p ^ (b + 2) ≤ gap b := by
  obtain ⟨a,c⟩ := base hp hu fit
  have pos : 0 ≤ factor p m b n := pow_nonneg a _
  have u := ToggleLaw.amplify a c (population m b)
  rw [sub_sub_cancel] at u
  have d : (m + 1 : ℝ) ≤ (population m b : ℝ) * (gap b : ℝ) := by exact_mod_cast breadth m b
  have e : factor p m b n * (population m b) * (2 * chance p m b n) ≤ 1 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) pos).trans u
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (gap b))).trans_eq
    (one_mul _))
  rw [mul_right_comm _ (2 * chance p m b n),mul_assoc (factor p m b n) (population m b) (gap b)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left d pos) ht (pow_nonneg hp _) (by positivity)

theorem bounded (hp : 0 < p) (hu : p ≤ 1 / 2) (B : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ b ≤ B,
      2 * (b + 2) ≤ m + 1 ∧ factor p m b (Row.stages m b) < η := by
  obtain ⟨N,h⟩ := mass_floor hp hu
  obtain ⟨K,t⟩ := exists_nat_gt (gap B / (η * p ^ (B + 2)))
  rw [div_lt_iff₀ (by positivity)] at t
  refine ⟨max (max N K) (2 * (B + 2)),?_⟩
  intro m hm b hb
  have fit := Row.size_of (m := m) (b := b) (by omega)
  have r := rational hp.le hu fit (h (by omega) fit)
  have c : (gap b : ℝ) ≤ gap B := by exact_mod_cast (show gap b ≤ gap B by unfold gap;omega)
  have d : (K : ℝ) ≤ m + 1 := by exact_mod_cast (show K ≤ m + 1 by omega)
  have u := pow_le_pow_of_le_one hp.le (by linarith) (Nat.add_le_add_right hb 2)
  have e : factor p m b (Row.stages m b) < η := by
    by_contra! z
    have f := mul_le_mul (mul_le_mul z d (by positivity) (by linarith))
      u (by positivity) (by have := (base hp.le hu fit).1; unfold factor; positivity)
    linarith only [t,c,r,f]
  exact ⟨by omega,e⟩

theorem fair (hp : 0 < p) (hu : p ≤ 1 / 2) (B : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ b ≤ B,
      |statDist (law p m b (Row.stages m b)) (Read.ideal m) - 1 / 2| < η := by
  obtain ⟨N,f⟩ := bounded hp hu B he
  refine ⟨N,?_⟩
  intro m hm b hb
  obtain ⟨t,e⟩ := f m hm b hb
  have a := native hp.le hu (Row.size_of t)
  rw [abs_lt]
  exact ⟨by linarith only [(abs_lt.mp (a.trans_lt e)).2,he],
    by linarith only [(abs_lt.mp (a.trans_lt e)).1,he]⟩

theorem fair_limit (hp : 0 < p) (hu : p ≤ 1 / 2) (B : ℕ) (lookahead : ℕ → ℕ)
    (bounded : ∀ m, lookahead m ≤ B) :
    Tendsto (fun m => statDist (law p m (lookahead m) (Row.stages m (lookahead m)))
      (Read.ideal m)) atTop (𝓝 (1 / 2)) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨N,a⟩ := fair hp hu B hη
  exact eventually_atTop.2 ⟨N,fun m hm => by rw [Real.dist_eq]; exact a m hm _ (bounded m)⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## The native word experiment at fixed distance

Every preparation and terminal readout receives its own
independent fault sample. The assignment of Pauli axes is
static at all locations. The same experiment is admissible
for the earlier universal accuracy specification.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

variable {m b n k : ℕ} {p ε : ℝ}

open SurfaceUniversal

noncomputable def source (m b n : ℕ) (i : Fin k) : Certified.Source (Certified.Field m k) m where
  path T := T i
  mark _ := Wiring.label (square m) (pattern m b n)
  flips T := Joint.mask (T i)
  fit T q hq := by
    by_contra a
    exact F2.mem_support.mp hq (ite_eq_right a)

theorem eligible (hp : 0 ≤ p) (hu : p ≤ 1) :
    Certified.Local (source (k := k) m b n) (Certified.iid p) p :=
  Certified.eligible hp hu m b k

noncomputable def trial (p : ℝ) (m b n k : ℕ) :=
  Certified.law (source (k := k) m b n) b (Certified.iid p)

theorem valid_trial (hp : 0 ≤ p) (hu : p ≤ 1) :
    IsProbDist (trial p m b n k) :=
  Certified.law_prob _ _ _ (Certified.iid_prob hp hu _ _)

theorem product (y : Fin k → F2) : trial p m b n k y = ∏ i, law p m b n (y i) := by
  unfold law mix
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [Certified.iid,Certified.record,← prod_mul_distrib]
  rfl

theorem word_bound (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : n + 2 * (b + 2) = m + 1) :
    1 - score p m b n ^ k ≤ statDist (trial p m b n k) (Row.ideal (fun _ => m)) := by
  have u : p ≤ 1 := by linarith
  have e : Row.ideal (fun _ : Fin k => m) = Loader.Receiver.ideal 0 :=
    funext fun y => Row.ideal_word _ y
  rw [e, Loader.Receiver.point _ _ (valid_trial hp u),product]
  simp only [Pi.zero_apply,prod_const,
    card_univ,Fintype.card_fin]
  have h := law_prob (m := m) (b := b) (n := n) hp u
  have t : law p m b n 0 + law p m b n 1 = 1 :=
    (Fin.sum_univ_two _).symm.trans h.sum_eq_one
  have a := native hp hu fit
  rw [bit_tv h] at a
  refine sub_le_sub_left (pow_le_pow_left₀ (h.nonneg 0) ?_ _) _
  unfold score
  linarith only [t,(abs_le.mp a).2]

theorem limit_on (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : n + 2 * (b + 2) = m + 1)
    (h : Certified.Accurate p k ε m b) : 1 - score p m b n ^ k ≤ ε :=
  (word_bound hp hu fit).trans
    (h (source m b n) (Certified.iid p) (Certified.iid_prob hp (by linarith) _ _)
      (eligible hp (by linarith))).2

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## The lookahead cost as a function of both distance and word size

The geometric lower bound applies while two tips still fit.
For larger lookahead, the same inequality follows arithmetically
from the chosen distance regime for the matching upper bound.
No monotonicity in the decoder lookahead is assumed.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

variable {m b n k : ℕ} {p ε : ℝ}

open SurfaceUniversal

theorem wide (hp : 0 ≤ p) (hu : p ≤ 1 / 4) (hk : 0 < k) (he : 0 < ε)
    (hd : Certified.distance k (ε / 2) ≤ m + 1) (hb : m + 1 ≤ 2 * (b + 2)) :
    k * (m + 1 : ℝ) * p ^ (b + 2) ≤ 8 * ε * gap b := by
  have a : p ^ (b + 2) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    refine le_trans ?_ (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb)
    rw [pow_mul]
    exact pow_le_pow_left₀ hp (by linarith) _
  have u := Certified.fits hk (half_pos he) _ hd
  push_cast at u
  have e : (m + 1 : ℝ) ≤ 76 * (m + 1 : ℝ) ^ 4 := by
    have z := le_self_pow₀ (show 1 ≤ (m + 1 : ℝ) by simp) (by decide : 4 ≠ 0)
    linarith only [z,show 0 ≤ (m + 1 : ℝ) by positivity]
  have c : (1 : ℝ) ≤ gap b := by exact_mod_cast (show 1 ≤ gap b by unfold gap;omega)
  refine le_trans ?_ (u.trans (by nlinarith only [he,c]))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul e a (by positivity) (by positivity))
    (Nat.cast_nonneg k)

theorem necessary (hp : 0 < p) (hu : p ≤ 1 / 4) :
    ∃ N : ℕ, ∀ {m b k : ℕ} {ε : ℝ}, N ≤ m → 0 < k → 0 < ε → ε ≤ 1 / 4 →
      Certified.distance k (ε / 2) ≤ m + 1 → Certified.Accurate p k ε m b →
        k * (m + 1 : ℝ) * p ^ (b + 2) ≤ 8 * ε * gap b := by
  have half : p ≤ 1 / 2 := by linarith
  obtain ⟨N,H⟩ := mass_floor hp half
  refine ⟨N,?_⟩
  intro m b k ε hm hk hε he hd h
  rcases le_total (m + 1) (2 * (b + 2)) with a|a
  · exact wide hp.le hu hk hε hd a
  have fit := Row.size_of a
  exact required hp.le half fit (H hm fit) hk he (limit_on hp.le half fit h)

theorem logarithm (hp : 0 < p) (hk : 0 < k) (hε : 0 < ε)
    (h : k * (m + 1 : ℝ) * p ^ (b + 2) ≤ 8 * ε * gap b) :
    Real.log (k * (m + 1 : ℝ) / ε) ≤
      (b + 2 : ℝ) * (-Real.log p) + Real.log (8 * (gap b : ℝ)) := by
  have t : (k * (m + 1 : ℝ)) / ε ≤ 8 * (gap b : ℝ) / p ^ (b + 2) := by
    rw [div_le_div_iff₀ hε (by positivity),mul_right_comm (8 : ℝ)]
    exact h
  have a := Real.log_le_log (by positivity) t
  have c : 0 < gap b := by unfold gap;omega
  rw [Real.log_div (show 8 * (gap b : ℝ) ≠ 0 by positivity) (by positivity),Real.log_pow] at a
  push_cast at a
  linarith only [a]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## Logarithmic lookahead at each sufficiently large patch distance

The least lookahead controlling all allowed preparation sources
is bounded by the earlier correlated-noise guarantee. Even
independent circuit-level faults require a logarithmic window
at fixed error and fixed number of preparations.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

variable {m b n k : ℕ} {p ε : ℝ}

open SurfaceUniversal

theorem logarithmic (hp : 0 < p) (h : p ≤ Certified.rate) :
    ∃ N : ℕ, ∀ {m k : ℕ} {ε : ℝ}, N ≤ m → 0 < k → 0 < ε → ε ≤ 1 / 4 →
      Certified.distance k (ε / 2) ≤ m + 1 →
      ∃ b, IsLeast {w | Certified.Accurate p k ε m w} b ∧
        Real.log (k * (m + 1 : ℝ) / ε) ≤
          (b + 2 : ℝ) * (-Real.log p) + Real.log (8 * (gap b : ℝ)) ∧
        b ≤ Certified.horizon m k ε := by
  classical
  have u : p ≤ 1 / 4 := h.trans ((min_le_right _ _).trans (by norm_num))
  obtain ⟨N,need⟩ := necessary hp u
  refine ⟨N,?_⟩
  intro m k ε hm hk he ht hd
  have w : Certified.Accurate p k ε m (Certified.horizon m k ε) :=
    Certified.larger_distance hp.le h hk he hd le_rfl
  have e : ∃ b, Certified.Accurate p k ε m b := ⟨_,w⟩
  have a : Certified.Accurate p k ε m (Nat.find e) := Nat.find_spec e
  exact ⟨Nat.find e,⟨a,fun _ ok => Nat.find_min' e ok⟩,
    logarithm hp hk he (need hm hk he ht hd a),Nat.find_min' e w⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end
