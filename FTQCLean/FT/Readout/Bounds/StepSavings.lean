/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.PowerCosts

/-!
# The sharp order of the savings below each integer step

For `s ≥ 3` use two disjoint row sets. A lower-step block on
the first set saves at least one interaction at every site in
the smaller block. The second set accommodates the rest, still
at the optimal peak. The converse charges the lightest layers
of the entire binary cube.
-/

open Filter Topology Symp.Checks StabCode

namespace PauliReadout

variable {s n r A m : ℕ}

private theorem simple_step (hs : 2 ≤ s) (hn : 20 ≤ n)
    (hr : 50 ≤ r) (hr' : 6 * s + 5 ≤ r) (hc : 54 * n ≤ (r - 1).choose s) :
    Layout n r (peakCost s) (peakCost s * n + 6) (peakCost s * n) := by
  have hp : 4 ≤ peakCost s := le_max_left _ _
  apply step_layout hs hn hr (q := r - 1) (by omega) (by omega) (by positivity) _ hc
  rw [show r - (r - 1) = 1 by omega, one_mul]

theorem peak_step (hs : 3 ≤ s) : peakCost (s - 1) + 1 ≤ unitCost s := by
  unfold peakCost unitCost
  omega

/-- A finite upper bound at optimal asymptotic peak using a
cheaper block of `m` sites. -/
theorem two_steps (hs : 3 ≤ s) (hm : 20 ≤ m) (hn : m + 20 ≤ n) (ha : r ≤ A)
    (hr : 100 ≤ r) (hr' : 12 * s + 10 ≤ r)
    (hc : 54 * m ≤ (r / 2 - 1).choose (s - 1))
    (hc' : 54 * n ≤ (r / 2 - 1).choose s) :
    ∃ w G, Capped n (n - r) A (unitCost s) w G (n + r - 1) ∧ G + m ≤ unitCost s * n := by
  have h₁ := simple_step (show 2 ≤ s - 1 by omega) hm (r := r / 2) (by omega) (by omega) hc
  have h₂ := simple_step (show 2 ≤ s by omega) (show 20 ≤ n - m by omega) (r := r / 2)
    (by omega) (by omega) ((Nat.mul_le_mul_left _ (Nat.sub_le _ m)).trans hc')
  rw [peakCost_eq hs] at h₂
  have hp := peak_step hs
  let w := peakCost (s - 1) * m + 6 + (unitCost s * (n - m) + 6)
  have hh := (h₁.mono (show peakCost (s - 1) ≤ unitCost s by omega)
    (show _ ≤ w by unfold w; omega) le_rfl).concat
    (h₂.mono le_rfl (show _ ≤ w by unfold w; omega) le_rfl)
  rw [Nat.add_sub_of_le (by omega : m ≤ n)] at hh
  refine ⟨_, _, of_layout (hh.pad (by omega)) ha, ?_⟩
  have he : unitCost s * m + unitCost s * (n - m) = unitCost s * n := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : m ≤ n)]
  linarith [Nat.mul_le_mul_right m hp]

/-- A uniform constant for each step. -/
def savingFactor (s : ℕ) := 108 * 4 ^ (s - 1) * (s - 1).factorial

private theorem rate (hr : 4 * s ≤ r)
    (hm : 0 < (r / 2 - 1).choose (s - 1) / 54) (hs : 3 ≤ s) :
    r ^ (s - 1) ≤ savingFactor s * ((r / 2 - 1).choose (s - 1) / 54) := by
  let b := r / 2 - 1
  have hh : r ≤ 4 * (b + 1 - (s - 1)) := by unfold b; omega
  have hv : b.choose (s - 1) ≤ 108 * (b.choose (s - 1) / 54) := by unfold b; omega
  have ha := Nat.pow_le_pow_left hh (s - 1)
  rw [mul_pow] at ha
  have ht := Nat.pow_sub_le_descFactorial b (s - 1)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at ht
  refine ha.trans ((Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left _ hv))).trans ?_)
  unfold savingFactor b
  exact le_of_eq (by ring)

/-- **Two-sided second term for every step from three on.**
The saving below `⌈3s/2⌉ n` has order `r^(s-1)`. The feasible
plan demonstrating it already has the smallest possible peak. -/
theorem step_savings {α : Type*} {l : Filter α} {N R A : α → ℕ}
    (h : PowerBand l N R s) (hs : 3 ≤ s) (ha : ∀ᶠ i in l, R i ≤ A i) :
    ∀ᶠ i in l,
      let n := N i
      let r := R i
      let g := leastGates n (n - r) (A i)
      let g' := cappedGates n (n - r) (A i) (unitCost s)
      leastDegree n (n - r) = unitCost s ∧ g ≤ g' ∧
        r ^ (s - 1) ≤ savingFactor s * (unitCost s * n - g') ∧
        unitCost s * n ≤ g + (unitCost s + 4) * r ^ (s - 1) := by
  have hv := h.reserve (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) 54 (1080 + s)
  filter_upwards [h.degree, hv, ha, h.rows.eventually (eventually_ge_atTop (100 + 12 * s)),
    h.scarce.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    h.sites.eventually (eventually_gt_atTop 0)] with i hi hv ha hr ht hn
  obtain ⟨q, hq, _, hq', hc⟩ := hv
  have hq₁ : 4 * q ≤ R i := by
    exact_mod_cast (show 4 * (q : ℝ) ≤ R i by linarith)
  have hq₂ : q ≤ R i / 2 - 1 := by omega
  let u := R i / 2 - 1
  let m := u.choose (s - 1) / 54
  have hm : 20 ≤ m := by
    have h₁ : 1080 ≤ u.choose (s - 1) := by
      calc
        _ ≤ u := by unfold u; omega
        _ = u.choose 1 := (Nat.choose_one_right _).symm
        _ ≤ u.choose (s - 1) := by
          have hb : s - 1 ≤ u / 2 := by unfold u; omega
          have h₀ : 1 ≤ s - 1 := by omega
          have high (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ u / 2) : u.choose 1 ≤ u.choose k := by
            induction h₁ with
            | refl => exact le_rfl
            | step _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left
                (by omega))
          exact high _ h₀ hb
    unfold m
    omega
  have hn' : m + 20 ≤ N i := by
    rw [div_lt_one hn] at ht
    have h₀ : R i ^ (s - 1) < N i := by exact_mod_cast ht
    have hh := (Nat.choose_le_pow u (s - 1)).trans
      (Nat.pow_le_pow_left (show u ≤ R i by unfold u; omega) (s - 1))
    unfold m at *
    omega
  obtain ⟨w, G, hG, hw⟩ := two_steps hs hm hn' ha (by omega) (by omega)
    (Nat.mul_div_le _ _) (hc.trans (Nat.choose_le_choose _ hq₂))
  obtain ⟨⟨_, _, hc'⟩, hcap⟩ := hG.least
  obtain ⟨hh, hg⟩ := leastGates_spec hc'.direct
  obtain ⟨S, M, hm', hd, hk, _, h₁⟩ := no_deadline_iff.mp hh
  have h₂ := S.rank_add_numLogical
  rw [Fintype.card_fin] at h₂
  have h₃ := hm'.isGeneratedBy.step_power hd (show S.rank ≤ R i by omega) h.step (by omega)
  rw [Fintype.card_fin] at h₃
  refine ⟨hi.trans (peakCost_eq hs), hg, ?_, h₃.trans (Nat.add_le_add_right h₁ _)⟩
  exact (rate (by omega : 4 * s ≤ R i) (show 0 < m by omega) hs).trans
    (Nat.mul_le_mul_left _ (by change m ≤ _; omega))

end PauliReadout
