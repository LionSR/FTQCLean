/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.Family
import FTQCLean.Stabilizer.CheckCost.PairLayer.LayerEntropy
import FTQCLean.ForMathlib.Combinatorics.BinomialEntropy

/-!
# Matching bounds from two points on the binary entropy curve

A lower test applies to every generating family at the requested
payload. An upper test gives one family controlling the total work,
the maximum site load and the maximum row weight simultaneously.
Both use the same entropy. The separation between the two tests
costs only logarithmically many nats in the number of checks.
-/

open Finset Real Symp.Checks

namespace StabCode

variable {n r u : ℕ} {x y : ℝ}

/-- Finite bounds in units of syndrome weight. Each two syndrome
bits translate to three check incidences per site. -/
structure LayerWindow (n r : ℕ) (x y : ℝ) : Prop where
  many : 6 ≤ n
  rows : 0 < r
  room : 256 * r ^ 3 ≤ n
  lower : ∀ {m : ℕ} {S : StabCode (Fin n)} {M : Fin m → Pauli (Fin n)},
    S.IsGeneratedBy M → S.DistGE 3 → n - r ≤ S.numLogical →
    3 * ((n - r : ℕ) : ℝ) * x ≤ 2 * (∑ j, (M j).weight : ℕ)
  upper : ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ 3 * y / 2 + 4 ∧ Packet.Budget n r d (d * n)

namespace LayerWindow

theorem enough (h : 256 * r ^ 3 ≤ n) : 256 * r ≤ n := by
  exact (Nat.mul_le_mul_left 256 (Nat.le_self_pow (by decide) _)).trans h

theorem balanced (hu : 2 ≤ u) (hr : 3 * u ≤ r) (h : 256 * r ^ 3 ≤ n)
    (hc : 54 * n * r ≤ r.choose (2 * u)) :
    Packet.Budget n r (3 * u + 1) ((3 * u + 1) * n) := by
  have hn := enough h
  obtain ⟨S, M, hM, hd, hp, hi, hj, hk⟩ := Packet.both_budgets (by omega) hu hr hc
  have hs : 16 * r * (n * r).sqrt ≤ n := by
    by_contra! hi
    apply not_le_of_gt (Nat.pow_lt_pow_left hi (by decide : 2 ≠ 0))
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ (Nat.sqrt_le' _)).trans (by
      linarith [Nat.mul_le_mul_right n h])
  refine ⟨S, M, hM, hd, hp, fun i => (hi i).trans (Nat.le_succ _),
    fun j => (hj j).trans ?_, hk⟩
  linarith

private theorem shell (hn : 6 ≤ n) (hr : 0 < r) (hy : 4 ≤ y)
    (hy' : 2 * (y + 2) ≤ r)
    (hc : log (54 * (n : ℝ) * r * (r + 1 : ℝ)) ≤ r * binEntropy (y / r)) :
    ∃ u : ℕ, 2 ≤ u ∧ 3 * u ≤ r ∧ 3 * (u : ℝ) ≤ 3 * y / 2 + 3 ∧
      54 * n * r ≤ r.choose (2 * u) := by
  let u := ⌈y / 2⌉₊
  have hr' : 0 < (r : ℝ) := by positivity
  have hu : y ≤ 2 * (u : ℝ) := by linarith [Nat.le_ceil (y / 2)]
  have hu' : 2 * (u : ℝ) < y + 2 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ y / 2 by linarith)]
  have hm : 4 * u ≤ r := by exact_mod_cast (show 4 * (u : ℝ) ≤ r by linarith)
  have hl : 2 ≤ u := by exact_mod_cast (show (2 : ℝ) ≤ u by linarith)
  refine ⟨u, hl, by omega, by linarith, ?_⟩
  have hi : binEntropy (y / r) ≤ binEntropy (↑(2 * u : ℕ) / r) := by
    push_cast
    apply binEntropy_strictMonoOn.monotoneOn
    · exact ⟨div_nonneg (by linarith) hr'.le,
        (div_le_iff₀ hr').mpr (by norm_num; linarith)⟩
    · exact ⟨by positivity, (div_le_iff₀ hr').mpr (by norm_num; linarith)⟩
    gcongr
  have he := hc.trans (mul_le_mul_of_nonneg_left hi hr'.le)
  have hh := (Real.log_le_iff_le_exp (by positivity)).mp he
  have hf := hh.trans (Nat.exp_binEntropy_le_succ_mul_choose (show 2 * u ≤ r by omega))
  rw [mul_comm _ ((r : ℝ) + 1)] at hf
  exact_mod_cast le_of_mul_le_mul_left hf (by positivity)

/-- New finite bounds. Here `x/r` and `y/r` are the two tested
fractions of active syndrome bits. -/
theorem of_entropy (hr : 0 < r) (h : 256 * r ^ 3 ≤ n) (hx : 0 < x)
    (hx' : 2 * x < r) (hy : 4 ≤ y) (hy' : 2 * (y + 2) ≤ r)
    (hl : r * binEntropy (x / r) ≤ log n)
    (hh : log (54 * (n : ℝ) * r * (r + 1 : ℝ)) ≤ r * binEntropy (y / r)) :
    LayerWindow n r x y := by
  have hn := enough h
  have hn' : 6 ≤ n := by omega
  obtain ⟨u, hu, hu', hw, hc⟩ := shell hn' hr hy hy' hh
  refine ⟨hn', hr, h, ?_, 3 * u + 1, by omega, by push_cast; linarith,
    balanced hu hu' h hc⟩
  intro m S M hM hD hk
  have hs : S.rank ≤ r := by
    have ht := S.rank_add_numLogical
    rw [Fintype.card_fin] at ht
    omega
  have hr' : 0 < (r : ℝ) := by positivity
  have hk' : log n ≤ log (3 * ((n - r : ℕ) : ℝ) + 1) :=
    log_le_log (by positivity) (by exact_mod_cast (show n ≤ 3 * (n - r) + 1 by omega))
  have hc' := hM.layer_lower hD hs hk (by positivity : 0 < x / r)
    ((div_lt_iff₀ hr').mpr (by linarith)) (hl.trans hk')
  rw [mul_assoc, mul_div_cancel₀ _ hr'.ne'] at hc'
  linarith

end LayerWindow
end StabCode
