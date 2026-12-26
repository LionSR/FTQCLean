/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceFactorySharedSlot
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

`Concurrent.uniform_threshold` takes W from the actual factory
schedule at register-instruction granularity. It proves on-time
availability on every branch. The data cost has fourth-power
logarithmic overhead and the factory cost has eighth-power
overhead. The bound includes all idle and unused rows. This
compiler charges 25 raw locations, covering all three spectator
wires of each CNOT tick. It evaluates the register using one private
record per reserved tree, including the outcomes of unsuccessful
attempts. The general waiting theorem above uses
the ten-location encoder with ideal raw spectator wires.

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

/-- Make the numerical choice before fixing a particular waiting
implementation, including its table, circuit or physical marks. -/
theorem parameters {N₀ : ℝ} (hN₀ : 0 ≤ N₀) (small : 1 / (10 : ℝ) ^ 16 < cutoff N₀) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let t := 1 + Real.log (N / ε)
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ L * t ∧ (3 : ℝ) ^ r ≤ L * t ∧
        Fintype.card (Layout.Tree 9 K r) ≤ factorySize K r ∧
        ∀ W : ℕ, W ≤ factorySize K r →
          (Fintype.card (Locations K r n W k) : ℝ) ≤ (190023 : ℝ) ^ 2 * L ^ 16 * N * t ^ 16 ∧
          let p := 1 / (10 : ℝ) ^ 16
          (steps n W k : ℝ) * (cost p (K + 2) +
            factoryBound 15 3 3 (injWeight N₀ p) (21774 * cost p (K + 2)) r) ≤ ε := by
  obtain ⟨a, b, h⟩ := Register.choose (cR := 21774) hN₀ (by norm_num) (by norm_num) small
  let A := |a| + |b| + 1
  have ha : 1 ≤ A := by unfold A; linarith [abs_nonneg a, abs_nonneg b]
  obtain ⟨L, hL, budget⟩ := capacity A ha
  refine ⟨L, hL, ?_⟩
  intro n k ε hε he N t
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
  · have hM : steps n W k ≤ M := by
      refine hs.trans (Nat.cast_le (α := ℝ) |>.mp ?_)
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_right size (by positivity)).trans cap
    exact hall _ hM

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
  obtain ⟨L, hL, bounds⟩ := parameters (by norm_num) Sweep.rate_lt_cutoff
  refine ⟨L, hL, ?_⟩
  intro n k hn ε hε he N t
  obtain ⟨K, r, hd, hr, tree, all⟩ := bounds n k ε hε he
  refine ⟨K, r, hd, hr, tree, fun W hw => ⟨(all W hw).1, ?_⟩⟩
  intro Ω Y _ _ _ _ P path marks μ p hμ noise hp ψ unit
  obtain ⟨act, ideal, tv⟩ := output_bound (by norm_num) Sweep.rate_lt_cutoff hμ
    (noise.mono hp) hn P (Layout.grid path (Raw.values path marks)) unit
  exact ⟨act, ideal, tv.trans (all W hw).2⟩

namespace Concurrent

private theorem level_le (r : ℕ) : r + 1 ≤ 3 ^ r := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ]; omega

theorem ticks_fit (K r : ℕ) : Timing.ticks K r ≤ factorySize K r := by
  have hk : K + 2 ≤ (K + 2) ^ 4 := Nat.le_self_pow (by decide) _
  have hr : r + 1 ≤ (3 ^ r) ^ 4 := (level_le r).trans (Nat.le_self_pow (by decide) _)
  unfold factorySize Timing.ticks
  refine le_trans (b := (r + 1) * (1146 + 2 * (K + 2))) ?_ (Nat.mul_le_mul hr (by omega))
  nlinarith

theorem ticks_le {K r : ℕ} {T : ℝ} (hd : ((K + 2 : ℕ) : ℝ) ≤ T)
    (hr : (3 : ℝ) ^ r ≤ T) : ((Timing.ticks K r + 1 : ℕ) : ℝ) ≤ 1148 * T := by
  have h : (r : ℝ) + 1 ≤ 3 ^ r := by exact_mod_cast level_le r
  unfold Timing.ticks
  push_cast at hd ⊢
  linarith

/-- The same sufficient physical rate covers the extra fifteen raw
spectators charged to each leaf of this compiler. -/
theorem rate_lt_cutoff : 1 / (10 : ℝ) ^ 16 < cutoff 25 := by
  have old := Sweep.rate_lt_cutoff
  simp only [cutoff, SurfaceComputation.thresholdRate, lt_min_iff] at old ⊢
  refine ⟨old.1, old.2.1, old.2.2.1, ?_⟩
  have he : Real.exp 1 ≤ 11 / 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have ep := Real.exp_pos 1
  have inj : injWeight 25 1 = 25 + 92160 * Real.exp 1 := by
    unfold injWeight
    field_simp
    ring
  rw [inj]
  calc
    _ < 1 / (244 * (25 + 92160 * (11 / 4 : ℝ))) := by norm_num
    _ ≤ _ := by gcongr

theorem tree_volume {K r : ℕ} {T : ℝ} (hd : ((K + 2 : ℕ) : ℝ) ≤ T)
    (hr : (3 : ℝ) ^ r ≤ T) :
    (Fintype.card (Layout.Tree 24 K r) : ℝ) ≤ 190023 * T ^ 8 := by
  have h := Layout.volume 24 K r 1 1
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum,
    one_mul, one_mul, one_mul] at h
  have h' := (Nat.le_add_left _ _).trans h
  refine (Nat.cast_le.mpr h').trans ?_
  push_cast at hd ⊢
  have ht : 2 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hv : 25 + 190012 * ((K : ℝ) + 2) ^ 4 ≤ 190023 * T ^ 4 := by
    linarith [pow_le_pow_left₀ (by norm_num) ht 4, pow_le_pow_left₀ (by positivity) hd 4]
  calc
    _ ≤ T ^ 4 * (190023 * T ^ 4) := by gcongr
    _ = _ := by ring

/-- Register rows need no distillation tree. The numbers of data
addresses and factory addresses enter the bound separately. -/
theorem volume {K r n k N : ℕ} {T : ℝ} (hd : ((K + 2 : ℕ) : ℝ) ≤ T)
    (hr : (3 : ℝ) ^ r ≤ T) (hs : Sweep.steps n k ≤ N) :
    (Fintype.card (Locations K r n k) : ℝ) ≤
      1148 * 124 * N * T ^ 4 + 190023 * ((8 * k : ℕ) : ℝ) * T ^ 8 := by
  have hT : 0 ≤ T := (show (0 : ℝ) ≤ 3 ^ r by positivity).trans hr
  have time := ticks_le hd hr
  have hb : ((Fintype.card (Layout.Instruction (K + 1))) : ℝ) ≤ 124 * T ^ 3 := by
    refine (Nat.cast_le.mpr (Layout.instruction_card K)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
  have h := (steps_le n (Timing.ticks K r) k).trans (Nat.mul_le_mul_left _ hs)
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  apply add_le_add
  · have h' := Nat.cast_le (α := ℝ) |>.mpr h
    rw [Nat.cast_mul] at h'
    calc
      _ ≤ 1148 * T * N * (124 * T ^ 3) := by
        have hs' := h'.trans (mul_le_mul_of_nonneg_right time (by positivity))
        gcongr
      _ = _ := by ring
  · have hf := tree_volume hd hr
    calc
      _ ≤ ((8 * k : ℕ) : ℝ) * (190023 * T ^ 8) := by gcongr
      _ = _ := by ring

/-- The same distance and level give a concurrent execution on every
physical seed, a bound on all reserved locations and the unconditional
output guarantee. One elapsed tick is one protected instruction in
the model, with no claim of elementary physical layer depth. -/
theorem uniform_threshold :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hn : 0 < n) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let t := 1 + Real.log (N / ε)
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ L * t ∧ (3 : ℝ) ^ r ≤ L * t ∧
        ((Timing.ticks K r + 1 : ℕ) : ℝ) ≤ 1148 * L * t ∧
        (Fintype.card (Locations K r n k) : ℝ) ≤
          1148 * 124 * N * (L * t) ^ 4 + 190023 * ((8 * k : ℕ) : ℝ) * (L * t) ^ 8 ∧
        ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          [DecidableEq (Locations K r n k)]
          (P : Logical.Circuit n Y k) (path : Ω → Finset (Locations K r n k))
          (marks : Raw.Marks Ω (Locations K r n k) (K + 1)),
          (∀ ω : Ω, Executes hn K (Timing.ticks K r) (steps n (Timing.ticks K r) k)
            (rows path marks ω) (P.compile selectSite) 0
            (run (rows path marks ω) hn (Timing.ticks K r) (P.compile selectSite) 0)) ∧
          ∀ (μ : Ω → ℝ) (p : Locations K r n k → ℝ),
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) p →
            (∀ l, p l ≤ 1 / (10 : ℝ) ^ 16) →
            ∀ ψ : Logical.State n, mass ψ = 1 →
              let actual := output path marks hn P μ ψ
              IsProbDist actual ∧ IsProbDist (P.law ψ) ∧ statDist actual (P.law ψ) ≤ ε := by
  obtain ⟨L, hL, bound⟩ := Latency.parameters (by norm_num) rate_lt_cutoff
  refine ⟨L, hL, ?_⟩
  intro n k hn ε hε he N t
  obtain ⟨K, r, hd, hr, _, all⟩ := bound n k ε hε he
  refine ⟨K, r, hd, hr, ?_, ?_, ?_⟩
  · rw [mul_assoc]
    exact ticks_le hd hr
  · exact volume hd hr (le_max_right 1 (Sweep.steps n k))
  · intro Ω Y _ _ _ _ P path marks
    refine ⟨scheduled path marks hn P, ?_⟩
    intro μ p hμ noise hp ψ unit
    obtain ⟨act, ideal, tv⟩ := output_bound path marks (by norm_num) rate_lt_cutoff hμ
      (noise.mono hp) hn P unit
    refine ⟨act, ideal, tv.trans ?_⟩
    exact (budget_le n k K r (by norm_num) rate_lt_cutoff).trans (all _ (ticks_fit K r)).2

end Concurrent

end Sweep.Latency

end LatticeSurgery.Seam.Parallel.Register.Factory
