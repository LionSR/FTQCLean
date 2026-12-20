/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceFactoryLatency
import FTQCLean.FT.SurfaceFactoryCapacity

/-!
# An adaptive output threshold with noisy waiting for magic states

The data register undergoes a full noisy sweep before each operation
and W additional sweeps before each T load. A single distance and
factory level works simultaneously for all W up to the full factory
size budget. In particular one can wait for as many sweeps as there
are physical addresses in the entire reserved factory tree, including
all retries. The operation count is a bound on reserved locations
in the model of `Sweep.Latency.compile`. It does not derive a timing
bound from a physical layout or assume a routing geometry.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Sweep.Latency

open SurfaceDelivery

private theorem log_bound {a b x : ℝ} (hx : 0 ≤ x) :
    a * x + b ≤ (|a| + |b| + 1) * (1 + x) := by
  have ha := le_abs_self a
  have hb := le_abs_self b
  have hax := mul_le_mul_of_nonneg_right ha hx
  have hbx := mul_nonneg (abs_nonneg b) hx
  linarith [abs_nonneg a]

private theorem count_bound {K r n W k N : ℕ} {T : ℝ}
    (hs : steps n W k ≤ (factorySize K r + 1) * N)
    (hf : ((factorySize K r + 1 : ℕ) : ℝ) ≤ 190023 * T ^ 8) :
    (Fintype.card (Locations K r n W k) : ℝ) ≤ (190023 : ℝ) ^ 2 * N * T ^ 16 := by
  have h := (locations_le K r n W k).trans (Nat.mul_le_mul hs (Nat.le_succ _))
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ 190023 * T ^ 8 * N * (190023 * T ^ 8) := by gcongr
    _ = _ := by ring

/-- A common logarithmic scale covers both the error and the time
spent waiting for on-demand preparation. Rates may vary by location.
The controller, physical draw and choice of W come after d and r. -/
theorem uniform_threshold :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hn : 0 < n) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let t := 1 + Real.log (N / ε)
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ L * t ∧ (3 : ℝ) ^ r ≤ L * t ∧
        Fintype.card (Layout.Tree 9 K r) ≤ factorySize K r ∧
        ∀ W : ℕ, W ≤ factorySize K r →
          (Fintype.card (Locations K r n W k) : ℝ) ≤ (190023 : ℝ) ^ 2 * L ^ 16 * N * t ^ 16 ∧
          ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
            [DecidableEq (Locations K r n W k)]
            (P : Logical.Circuit n Y k) (path : Ω → Finset (Locations K r n W k))
            (marks : Raw.Marks Ω (Locations K r n W k) (K + 1)) (μ : Ω → ℝ)
            (p : Locations K r n W k → ℝ),
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) p →
            (∀ l, p l ≤ 1 / (10 : ℝ) ^ 16) →
            ∀ ψ : Logical.State n, mass ψ = 1 →
              let actual := output hn P path marks μ ψ
              IsProbDist actual ∧ IsProbDist (P.law ψ) ∧ statDist actual (P.law ψ) ≤ ε := by
  obtain ⟨a, b, h⟩ := Register.choose (cR := 21774) (by norm_num : (0 : ℝ) ≤ 10)
    (by norm_num) (by norm_num) Sweep.rate_lt_cutoff
  let A := |a| + |b| + 1
  have ha : 1 ≤ A := by unfold A; linarith [abs_nonneg a, abs_nonneg b]
  obtain ⟨L, hL, budget⟩ := capacity A ha
  refine ⟨L, hL, ?_⟩
  intro n k hn ε hε he N t
  have hN : 1 ≤ N := le_max_left _ _
  obtain ⟨M, hm, hl, cap⟩ := budget N ε hN hε he
  obtain ⟨d, r, hd, hd', hr', hall⟩ := h M ε hm hε he
  obtain ⟨K, rfl⟩ : ∃ K, d = K + 2 := ⟨d - 2, by omega⟩
  have hlog : 0 ≤ Real.log (M / ε) :=
    Real.log_nonneg ((one_le_div hε).mpr (he.trans (by exact_mod_cast hm)))
  have hT := one_le_mul_of_one_le_of_one_le ha (le_add_of_nonneg_right hlog)
  have hdM := hd'.trans (log_bound hlog)
  have hrM := hr'.trans (log_bound hlog)
  have size := factorySize_le hT hdM hrM
  have finalSize := factorySize_le (hT.trans hl) (hdM.trans hl) (hrM.trans hl)
  refine ⟨K, r, hdM.trans hl, hrM.trans hl, tree_le K r, ?_⟩
  intro W hw
  have hs := (steps_le n W k).trans (Nat.mul_le_mul (Nat.succ_le_succ hw)
    (show Sweep.steps n k ≤ N from le_max_right _ _))
  refine ⟨(count_bound hs finalSize).trans (le_of_eq ?_), ?_⟩
  · change (190023 : ℝ) ^ 2 * ↑N * (L * t) ^ 16 = _
    ring
  · intro Ω Y _ _ _ _ P path marks μ p hμ noise hp ψ unit
    have hM : steps n W k ≤ M := by
      refine hs.trans (Nat.cast_le (α := ℝ) |>.mp ?_)
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_right size (by positivity)).trans cap
    obtain ⟨act, ideal, tv⟩ := output_bound (by norm_num) Sweep.rate_lt_cutoff hμ
      (noise.mono hp) hn P (Layout.grid path (Raw.values path marks)) unit
    exact ⟨act, ideal, tv.trans (hall _ hM)⟩

end Sweep.Latency

end LatticeSurgery.Seam.Parallel.Register.Factory
