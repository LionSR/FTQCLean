/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Density

/-!
# How much work to measure a high-rate memory?

This file states the readout converses for families of actual
stabilizer blocks, with arbitrary schedules, syndrome decoders
and generating lists. Incidences count nonidentity factors in
the measured checks. No circuit or gate-count model is imposed.
-/

open Filter Real Topology

noncomputable section

namespace StabCode.Memory

/-- Total number of check-qubit incidences in the list. -/
def incidences {ι κ : Type*} [Fintype ι] [Fintype κ] (M : κ → Pauli ι) :=
  ∑ j, (M j).weight

variable {α : Type*} {ι κ : α → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
  {l : Filter α} {S : ∀ i, StabCode (ι i)} {M : ∀ i, κ i → Pauli (ι i)} {P : α → ℝ}
  {a c δ : ℝ}

/-- Numerical consequences of reliability in the active regime.
All geometry, block lengths and types are allowed to vary. -/
structure ReadoutCost (l : Filter α) (S : ∀ i, StabCode (ι i)) (M : ∀ i, κ i → Pauli (ι i))
    (P : α → ℝ) : Prop where
  noise : Tendsto P l (𝓝 0)
  rows : ∀ᶠ i in l, RowTest (S i).numLogical (S i).rank (P i) (heavy (M i))

namespace ReadoutCost

theorem of_reliable [∀ i, DecidableEq (ι i)] {J B : α → Type*} [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] [∀ i, Nonempty (J i)] [∀ i, DecidableEq (B i)]
    {block : ∀ i, J i → B i} {E : α → ℝ} (hp : Tendsto P l (𝓝[>] 0))
    (h : ∀ᶠ i in l, (S i).IsGeneratedBy (M i) ∧ 0 < (S i).numLogical ∧
      Reliable (S i) (M i) (block i) (P i) (E i) ∧ E i < 1 ∧ E i < Fintype.card (J i) * P i) :
    ReadoutCost l S M P := by
  obtain ⟨hp₀, hp'⟩ := tendsto_nhdsWithin_iff.mp hp
  refine ⟨hp₀, ?_⟩
  filter_upwards [hp', hp₀.eventually_lt_const zero_lt_one, h] with i hi hu hh
  exact hh.2.2.1.rowTest hh.1 hh.2.1 hi hu.le hh.2.2.2.1 hh.2.2.2.2

theorem test (h : ReadoutCost l S M P) :
    ∀ᶠ i in l, LayerTest (S i).numLogical (S i).rank (P i) :=
  h.rows.mono fun _ hi => hi.toLayerTest

private theorem sites (i : α) (S : ∀ i, StabCode (ι i)) :
    ((S i).numLogical + ((S i).rank : ℝ)) = Fintype.card (ι i) := by
  rw [← Nat.cast_add, add_comm, (S i).rank_add_numLogical]

/-- Even if checks are repeated, at least a fraction `δ` of the
rank must occur at or above the indicated threshold. -/
theorem long_checks (h : ReadoutCost l S M P)
    (hr : ∀ᶠ i in l, (S i).rank * log 2 ≤ Fintype.card (ι i) * P i * (log (P i)⁻¹ + a))
    (hc : 0 ≤ c) (hc' : c < 3 / 8) (hδ : δ < 1) :
    ∀ᶠ i in l, (S i).rank * δ ≤ heavy (M i) (c * log (log (P i)⁻¹) / P i) := by
  simp_rw [← sites _ S] at hr
  have he := Efficient.of_additive h.test h.noise hr
  exact he.additive_heavy h.rows
    (Eventually.of_forall fun _ _ _ huv => heavy_anti _ huv) hr hc hc' hδ

private theorem support_bound {T : α → ℝ}
    (h : ReadoutCost l S M P)
    (he : Efficient l (fun i => (S i).numLogical) (fun i => (S i).rank) P)
    (hT : Tendsto T l atTop)
    (hh : ∀ b : ℝ, 0 ≤ b → b < 3 / 8 → ∀ d : ℝ, d < 1 →
      ∀ᶠ i in l, (S i).rank * d ≤ heavy (M i) (b * T i / P i))
    (hc : 0 ≤ c) (hc' : c < 3 / 8) :
    ∀ᶠ i in l, c * T i * (S i).rank ≤ P i * incidences (M i) ∧
      c * T i * (Fintype.card (ι i) * log (P i)⁻¹) ≤ incidences (M i) * log 2 := by
  obtain ⟨b, hb, hb'⟩ := exists_between hc'
  have hb₀ := hc.trans_lt hb
  have hr := he.physical_additive (by positivity : (0 : ℝ) < 1 + log 3)
  filter_upwards [h.test, hT.eventually (eventually_gt_atTop 0), hr,
    hh b hb₀.le hb' _ ((div_lt_one hb₀).mpr hb)] with i hi ht hv hH
  have hp := hi.positive
  have hm := (mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ b * T i / P i)).trans
    (heavy_cost _ _)
  have hu : c * T i * (S i).rank ≤ P i * incidences (M i) := by
    change _ ≤ (incidences (M i) : ℝ) at hm
    field_simp at hm
    linarith only [hm]
  refine ⟨hu, ?_⟩
  rw [sites, add_zero] at hv
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ c * T i),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ log 2 by positivity)]

/-- **Per-rank and per-site incidence lower bounds.** In units of
checks per site the latter is `(3/8−o(1)) log₂(1/p) log log(1/p)`. -/
theorem log_log (h : ReadoutCost l S M P)
    (hr : ∀ᶠ i in l, (S i).rank * log 2 ≤ Fintype.card (ι i) * P i * (log (P i)⁻¹ + a))
    (hc : 0 ≤ c) (hc' : c < 3 / 8) :
    ∀ᶠ i in l, c * log (log (P i)⁻¹) * (S i).rank ≤ P i * incidences (M i) ∧
      c * log (log (P i)⁻¹) * (Fintype.card (ι i) * log (P i)⁻¹) ≤
        incidences (M i) * log 2 := by
  refine h.support_bound (Efficient.of_additive h.test h.noise (a := a) ?_) ?_
    (fun _ hb hb' _ hd => h.long_checks hr hb hb' hd) hc hc'
  · simp_rw [sites]
    exact hr
  have hl := tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.noise, h.test.mono fun _ hi => hi.positive⟩))
  exact tendsto_log_atTop.comp hl

/-- **Leading-order optimum alone.** Both `pW/r` and
`W/(n log₂(1/p))` diverge, regardless of the speed at which the
check fraction approaches its leading term. -/
theorem diverges (h : ReadoutCost l S M P)
    (hr : Tendsto (fun i => (S i).rank * log 2 /
      (Fintype.card (ι i) * P i * log (P i)⁻¹)) l (𝓝 1)) :
    Tendsto (fun i => P i * incidences (M i) / (S i).rank) l atTop ∧
    Tendsto (fun i => incidences (M i) * log 2 /
      (Fintype.card (ι i) * log (P i)⁻¹)) l atTop := by
  simp_rw [← sites _ S] at hr
  have he := Efficient.of_limit h.test h.noise hr
  have hh := h.support_bound he he.stretch_growth
    (fun _ hb hb' _ hd => he.heavy h.rows hb hb' hd) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num)
  have hg := he.stretch_growth.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3)
  constructor
  · refine tendsto_atTop_mono' l ?_ hg
    filter_upwards [hh, h.test] with i hi ht
    exact (le_div_iff₀ (by exact_mod_cast ht.rank)).mpr hi.1
  refine tendsto_atTop_mono' l ?_ hg
  filter_upwards [hh, h.test, he.log_growth.eventually (eventually_gt_atTop 0)] with i hi ht hl
  have hn := (S i).rank_add_numLogical
  have h₀ := ht.rank
  have h₁ : 0 < Fintype.card (ι i) := by omega
  exact (le_div_iff₀ (by positivity)).mpr hi.2

end ReadoutCost

end StabCode.Memory
