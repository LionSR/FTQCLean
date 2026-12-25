/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.InfGerry
import FTQCLean.FT.Lake.InfThreeParts

/-!
# The coarsened Gerrymandered pattern

Lake (arXiv:2510.08056, proof of the theorem "message passing decoders are Gerrymandered on
average") coarsens the pattern below a scale: the blocks of level `K` are replaced by solid runs.
Here the coarsened pattern is the state of `pat n l` at the start of phase `K`,
`coarse n K l = runsSet ((n-1)^(l-K)) (slo n K 0) (shi n K 0)`. Its evolution is the recursion
from phase `K` on; every anyon always has a partner within the current scale.
-/

open Finset

namespace LakeInf

variable {n : ℕ}

/-- The coarsened pattern: the runs of level `K` of `S^l(X)`. -/
def coarse (n K l : ℕ) : Finset ℤ := runsSet ((n - 1) ^ (l - K)) (slo n K 0) (shi n K 0)

theorem A_mono : ∀ {k k' : ℕ}, k ≤ k' → A n k ≤ A n k'
  | _, _, h => by
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (by rw [A_succ]; omega)

/-- From the coarsened pattern the state of phase `k` is reached after `a_k - a_K` steps. -/
theorem iter_coarse (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) :
    ∀ k, K ≤ k → k ≤ l → step^[A n k - A n K] (coarse n K l) =
      runsSet ((n - 1) ^ (l - k)) (slo n k 0) (shi n k 0)
  | k, hk, hkl => by
    induction k, hk using Nat.le_induction with
    | base => simp [coarse]
    | succ k hk ih =>
      have hmono := A_mono (n := n) hk
      rw [show A n (k + 1) - A n K = tau n k + (A n k - A n K) by rw [A_succ]; omega,
        Function.iterate_add_apply, ih (by omega), iter_phase hn (by omega) (by omega) _ le_rfl,
        merge_phase hn (by omega) (by omega)]

/-- Every anyon of a nonempty run set has a partner within the longest run. -/
theorem Runs.hasPartner {N : ℕ} {lo hi : ℕ → ℤ} (h : Runs N lo hi) {ρ : ℤ}
    (hρ : ∀ m < N, hi m - lo m ≤ ρ) : HasPartner (runsSet N lo hi) ρ := by
  intro x hx
  obtain ⟨m, hm, rfl | rfl⟩ := h.anyons_eq.1 hx
  · refine ⟨hi m, h.hi_mem hm, (h.pos m hm).ne', ?_⟩
    have := h.pos m hm; rw [abs_le]; constructor <;> linarith [hρ m hm]
  · refine ⟨lo m, h.lo_mem hm, (h.pos m hm).ne, ?_⟩
    have := h.pos m hm; rw [abs_le]; constructor <;> linarith [hρ m hm]

theorem len_le_phase (hn : 5 ≤ n) {k s : ℕ} (hk : 1 ≤ k) (hs : s < tau n k) (m : ℕ) :
    shi n k s m - slo n k s m ≤ (n : ℤ) ^ k := by
  obtain ⟨hP, hAC, hs'⟩ := phase_facts hn hk hs
  have := len_phase (n := n) (k := k) (s := s) m
  have hs0 : (0 : ℤ) ≤ s := by positivity
  split_ifs at this <;> linarith

/-- **Partners in phase `k`.** During phase `k` every anyon has a partner within `n^k`. -/
theorem hasPartner_phase (hn : 5 ≤ n) {K l k s : ℕ} (hK : 1 ≤ K) (hKk : K ≤ k) (hkl : k < l)
    (hs : s < tau n k) :
    HasPartner (step^[s + (A n k - A n K)] (coarse n K l)) ((n : ℤ) ^ k) := by
  rw [Function.iterate_add_apply, iter_coarse hn hK k hKk hkl.le,
    iter_phase hn (by omega) hkl s hs.le]
  exact (runs_phase hn (by omega) hs _).hasPartner fun m _ => len_le_phase hn (by omega) hs m

theorem HasPartner.mono {E : Finset ℤ} {ρ ρ' : ℤ} (h : HasPartner E ρ) (hρ : ρ ≤ ρ') :
    HasPartner E ρ' := fun x hx => by
  obtain ⟨y, hy, hyx, hxy⟩ := h x hx
  exact ⟨y, hy, hyx, hxy.trans hρ⟩

/-- **Partners before the last merge**: every anyon has a partner within `n^l`. -/
theorem hasPartner_coarse (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) :
    ∀ k, K ≤ k → k ≤ l → ∀ t < A n k - A n K,
      HasPartner (step^[t] (coarse n K l)) ((n : ℤ) ^ l)
  | k, hk, hkl => by
    induction k, hk using Nat.le_induction with
    | base => intro t ht; omega
    | succ k hk ih =>
      intro t ht
      have hmono := A_mono (n := n) hk
      by_cases htk : t < A n k - A n K
      · exact ih (by omega) t htk
      · rw [A_succ] at ht
        obtain ⟨s, rfl⟩ : ∃ s, t = s + (A n k - A n K) := ⟨t - (A n k - A n K), by omega⟩
        refine (hasPartner_phase hn hK hk (by omega) (by omega)).mono ?_
        exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by omega)

/-- At time `a_l - a_K` the coarsened pattern is the single run `[a_l, n^l - c_l)`. -/
theorem iter_coarse_last (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K ≤ l) :
    step^[A n l - A n K] (coarse n K l) =
      runsSet 1 (fun _ => (A n l : ℤ)) (fun _ => (n : ℤ) ^ l - C n l) := by
  rw [iter_coarse hn hK l hKl le_rfl, Nat.sub_self, pow_zero]
  apply runsSet_congr
  intro m hm
  obtain rfl : m = 0 := by omega
  unfold slo shi
  simp [spread_zero]

theorem step_empty : step (∅ : Finset ℤ) = ∅ := by
  ext e; simp [mem_step, flips, anyons]

theorem iterate_step_empty : ∀ t, step^[t] (∅ : Finset ℤ) = ∅
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply, step_empty, iterate_step_empty t]

/-- Once decoded, the configuration stays empty. -/
theorem iterate_eq_empty_of_le {E : Finset ℤ} {t t' : ℕ} (h : anyons (step^[t] E) = ∅)
    (htt : t ≤ t') : step^[t'] E = ∅ := by
  obtain ⟨u, rfl⟩ : ∃ u, t' = u + t := ⟨t' - t, by omega⟩
  rw [Function.iterate_add_apply, eq_empty_of_anyons_eq_empty h, iterate_step_empty]

end LakeInf
