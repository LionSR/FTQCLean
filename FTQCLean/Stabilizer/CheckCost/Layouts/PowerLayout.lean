/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.StepTiles
import FTQCLean.Stabilizer.CheckCost.Redundancy.PowerBand
import FTQCLean.Stabilizer.CheckCost.Corners.PeakTile

/-!
# Upper bounds between successive powers of redundancy

A fixed commuting tile can be repeated at all sufficiently large
lengths without changing its leading mean cost, even with a peak
site constraint and a matching upper bound on the heaviest row.
-/

open Filter Topology Symp.Checks

namespace Symp.Checks

variable {n r d z u s q b w : ℕ} {g : Fin b → Symp (Fin u) F2} {x : ℝ}

/-- A fixed tile and at most `u+19` remaining sites. The explicit
additive cost allows use of the same certificate at finite lengths. -/
theorem Tile.lengths (h : Tile g s d z) (hu : 0 < u) (hd : 4 ≤ d)
    (hx : 0 ≤ x) (hz : (z : ℝ) ≤ x * u)
    (hn : 20 ≤ n) (hr : 2 * (20 + u) ≤ r) (hq : 2 * b ≤ q) (hq' : q ≤ r)
    (hw : 6 ≤ w) (hc : 9 * u * n ≤ q.choose s)
    (hv : x * n + 4 * (20 + (u : ℝ)) ≤ ((r - q : ℕ) : ℝ) * w) :
    ∃ G, Layout n r d (w + u) G ∧ (G : ℝ) ≤ x * n + 4 * (20 + (u : ℝ)) := by
  let m := (n - 20) / u
  let t := (n - 20) % u + 20
  have ht : 20 ≤ t := by unfold t; omega
  have ht' : t ≤ 20 + u := by unfold t; have := Nat.mod_lt (n - 20) hu; omega
  have he : t + m * u = n := by
    unfold t m
    rw [mul_comm _ u, add_right_comm, add_comm _ (u * _), Nat.div_add_mod, Nat.sub_add_cancel hn]
  have hl : ((4 * t + m * z : ℕ) : ℝ) ≤ x * n + 4 * (20 + (u : ℝ)) := by
    have h₁ : (t : ℝ) ≤ 20 + u := by exact_mod_cast ht'
    have h₂ : (m : ℝ) * u ≤ n := by exact_mod_cast (show m * u ≤ n by omega)
    push_cast
    linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left h₂ hx]
  refine ⟨_, ?_, hl⟩
  have hh := (Layout.tail ht (show 2 * t ≤ r by omega)).mono hd
    (show 6 ≤ w + u by omega) le_rfl
  exact h.fill (Fintype.card_fin _) (by rw [Fintype.card_fin]; exact hq) hq' hh he hu
    (by exact_mod_cast hl.trans hv) hc

end Symp.Checks

namespace StabCode.PowerBand

variable {α : Type*} {l : Filter α} {N R : α → ℕ} {s d z b u : ℕ}
  {g : Fin b → Symp (Fin u) F2} {x y : ℝ}

/-- Simultaneous achievability of work per site and scaled row
weight, under a fixed ceiling on site load. -/
def Efficient (l : Filter α) (N R : α → ℕ) (d : ℕ) (x : ℝ) : Prop :=
  ∀ y : ℝ, x < y → ∀ᶠ i in l, ∃ w G, Layout (N i) (R i) d w G ∧
    (G : ℝ) ≤ y * N i ∧ (w : ℝ) * R i ≤ y * N i

private theorem row_window (h : PowerBand l N R s) (hx : 0 ≤ x)
    (hy : x < y) (u b : ℕ) :
    ∀ᶠ i in l, ∃ q w : ℕ, 2 * b ≤ q ∧ q ≤ R i ∧ 6 ≤ w ∧
      9 * u * N i ≤ q.choose s ∧
      x * N i + 4 * (20 + (u : ℝ)) ≤ ((R i - q : ℕ) : ℝ) * w ∧
      ((w + u : ℕ) : ℝ) * R i ≤ y * N i := by
  obtain ⟨v, hv, hv'⟩ := exists_between hy
  have hv₀ := hx.trans_lt hv
  let δ := (v - x) / (2 * v)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hδ' : δ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he : x < (1 - δ) * v := by unfold δ; field_simp; linarith
  have h₁ := (h.sites.const_div_atTop (4 * (20 + (u : ℝ)))).const_add x
  have h₂ := (h.negligible.const_mul (1 + u : ℝ)).const_add v
  have h₃ := h.negligible.const_mul 6
  rw [add_zero] at h₁
  rw [mul_zero, add_zero] at h₂
  rw [mul_zero] at h₃
  filter_upwards [h.reserve hδ hδ' (9 * u) (2 * b),
    h.sites.eventually (eventually_gt_atTop 0), h.checks.eventually (eventually_gt_atTop 0),
    h₁.eventually (gt_mem_nhds he), h₂.eventually (gt_mem_nhds hv'),
    h₃.eventually (gt_mem_nhds hv₀)] with i hq hn hr he hi hk
  obtain ⟨q, hq, hq', hq'', hc⟩ := hq
  let w := ⌈v * N i / R i⌉₊
  have hl : v * N i ≤ w * (R i : ℝ) := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have hu : (w : ℝ) < v * N i / R i + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [← mul_div_assoc, div_lt_iff₀ hn] at hk
  refine ⟨q, w, hq, hq', ?_, hc, ?_, ?_⟩
  · exact_mod_cast (le_of_mul_le_mul_right (hk.le.trans hl) hr)
  · have hh := mul_lt_mul_of_pos_right he hn
    rw [add_mul, div_mul_cancel₀ _ hn.ne'] at hh
    rw [Nat.cast_sub hq']
    linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hδ'.le),
      mul_le_mul_of_nonneg_right hq'' (Nat.cast_nonneg w)]
  have hh := mul_lt_mul_of_pos_right hi hn
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hn.ne'] at hh
  have ht := mul_lt_mul_of_pos_right hu hr
  rw [add_mul, div_mul_cancel₀ _ hr.ne'] at ht
  push_cast
  linarith

/-- **Transfer of a finite price.** A constant amount of spare
room at every block size suffices. No divisibility is assumed. -/
theorem tile (h : PowerBand l N R s) (hg : Tile g s d z) (hu : 0 < u)
    (hd : 4 ≤ d) (hx : 0 ≤ x) (hz : (z : ℝ) ≤ x * u) : Efficient l N R d x := by
  intro y hy
  filter_upwards [h.row_window hx hy u b, h.rows.eventually (eventually_ge_atTop (2 * (20 + u))),
    h.blocks.eventually (eventually_ge_atTop 20)] with i ht hr hn
  obtain ⟨q, w, hq, hq', hw, hc, hv, hw'⟩ := ht
  obtain ⟨G, hG, hh⟩ := hg.lengths hu hd hx hz hn hr hq hq' hw hc hv
  refine ⟨_, _, hG, hh.trans (hv.trans (le_trans ?_ hw')), hw'⟩
  rw [mul_comm _ (w : ℝ)]
  gcongr
  · omega
  exact Nat.sub_le _ _

open Symp.Checks.Corners

/-- For any fixed peak of at least four the finite corner witness
gives the limiting bound, including a row weight guarantee. -/
theorem from_witness {a b : ℕ} (h : PowerBand l N R 2) (hd : 4 ≤ d)
    (hb : 0 < b) (hw : Witness d a b) :
    Efficient l N R d (3 * ((a : ℝ) + b) / b) := by
  obtain ⟨u, r, v, hu, hv, _, g, hg⟩ := hw
  refine h.tile hg hu hd (by positivity) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (v : ℝ)]
  exact_mod_cast hv.le

/-- The cap of four is achievable as soon as the redundancy
grows faster than the square root of the length. -/
theorem four (h : PowerBand l N R 2) :
    Efficient l N R 4 (24 / 7) := h.tile cube_tile (by decide) le_rfl (by norm_num) (by norm_num)

/-- For each step above two, the rounded per-site threshold
is achievable at *all* data sites. -/
theorem higher (h : PowerBand l N R s) (hs : 3 ≤ s) :
    Efficient l N R (unitCost s) (unitCost s) := by
  obtain ⟨u, r, hu, _, _, g, hg⟩ := step_tile h.step
  rw [peakCost_eq hs] at hg
  exact h.tile hg (by omega) (by unfold unitCost; omega) (by positivity)
    (by rw [Nat.cast_mul])

end StabCode.PowerBand
