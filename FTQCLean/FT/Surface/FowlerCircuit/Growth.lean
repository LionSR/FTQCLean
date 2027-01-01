/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Matching.GraphGrowth
import FTQCLean.FT.Surface.FowlerCircuit.Threshold

/-!
# The growth time of matching for Fowler's circuit

For the surface code of distance `d = m + 1` and `T + 1` rounds of the syndrome circuit of Fowler
(`1206.0800v2`, Fig. 2) with depolarizing noise on every operation, the uniform dual growth of
minimum-weight matching stops after a mean time of at most

  `2 log (1 + 6 (T + 2) (m + 2) (m + 1) / (1 - √(p / p₀)))`,

for every physical error rate `p` below the threshold `p₀` proved for the matching decoder in
`Threshold.lean`: `p₀ = 1/980` for the printed circuit and `1/760` for the circuit with six steps
in a round. The unit of time is one unit of the cost `-log (rate)`.

Compare arXiv:2609.12262, Theorem 2, whose bound on a mean parallel running time for the rotated
surface code is `exp O(log log d · log log log d)` below an unspecified threshold. Here the growth
time is bounded, not the depth of a circuit that runs the algorithm.
-/

open Finset MatchingGrowth

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-- The matching graph has at most `(T + 2) (m + 2) (m + 1)` vertices, boundary included. -/
theorem card_vertex_le :
    Fintype.card (matchingGraph b m T).Vertex ≤ (T + 2) * ((m + 2) * (m + 1)) := by
  have hbox : ∀ v ∈ (matchingGraph b m T).vertices, (0 ≤ v.1 ∧ v.1 ≤ T + 1) ∧
      (0 ≤ v.2.1 ∧ v.2.1 ≤ m + 1) ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ m := by
    intro v hv
    rcases mem_union.1 hv with h | h
    · obtain ⟨d, -, rfl⟩ := mem_image.1 h
      have h1 := d.1.isLt
      have h2 := d.2.1.isLt
      have h3 := d.2.2.isLt
      simp only [matchingGraph, detPos]
      omega
    · obtain ⟨e, he, hve⟩ := mem_biUnion.1 h
      obtain ⟨μ, hμ⟩ := MatchingGraph.mem_links.1 he
      exact mem_box_of_lab hμ (Sym2.mem_toFinset.1 hve)
  let f : (matchingGraph b m T).Vertex → Fin (T + 2) × Fin (m + 2) × Fin (m + 1) := fun v =>
    have hb := hbox _ v.property
    (⟨v.val.1.toNat, by omega⟩, ⟨v.val.2.1.toNat, by omega⟩, ⟨v.val.2.2.toNat, by omega⟩)
  have hf : Function.Injective f := by
    rintro ⟨⟨t, X, Y⟩, hv⟩ ⟨⟨t', X', Y'⟩, hv'⟩ h
    have h1 := hbox _ hv
    have h2 := hbox _ hv'
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h h1 h2
    refine Subtype.ext ?_
    simp only [Prod.mk.injEq]
    omega
  simpa using Fintype.card_le_of_injective f hf

/-- The mean growth time from numerical bounds, as in `logicalFail_le_of_bounds`. -/
theorem mean_growth_le_of_bounds {p h N W₁ W₂ W₃ W₄ W₅ : ℝ} (hN : 100 ≤ N) (hp : 0 < p)
    (hpN : p < 1 / N) (hh : 0 ≤ h) (hhp : h ≤ p) (hm : 1 ≤ m)
    (hW₀ : 0 ≤ W₁ ∧ 0 ≤ W₂ ∧ 0 ≤ W₃ ∧ 0 ≤ W₄ ∧ 0 ≤ W₅)
    (h₁ : (52 * p + 20 * h) / 15 ≤ W₁ ^ 2 / 4 * (N * p))
    (h₂ : (28 * p + 20 * h) / 15 ≤ W₂ ^ 2 / 4 * (N * p))
    (h₃ : 16 / 15 ≤ W₃ ^ 2 / 4 * N) (h₄ : 8 / 15 ≤ W₄ ^ 2 / 4 * N) (h₅ : 22 / 15 ≤ W₅ ^ 2 / 4 * N)
    (hsum : 4 * (W₁ / (1 + W₁)) + 2 * (W₂ / (1 + W₂)) + 2 * (W₃ / (1 + W₃)) +
      4 * (W₄ / (1 + W₄)) ≤ 1)
    (hsum' : 3 * (W₁ / (1 + W₁)) + 2 * (W₂ / (1 + W₂)) + 2 * (W₅ / (1 + W₅)) +
      4 * (W₄ / (1 + W₄)) ≤ 1) :
    ∑ Φ, (circuit b m T).depolWeight (strength p h) Φ *
        (matchingGraph b m T).growth (lineRate b m p h) Φ ≤
      2 * Real.log (1 + 6 * ((T + 2) * ((m + 2) * (m + 1))) / (1 - √(p * N))) := by
  have hN0 : 0 < N := by linarith
  have hpN' : p * N < 1 := (lt_div_iff₀ hN0).1 hpN
  have hp1 : p ≤ 1 / 100 := by nlinarith
  have hh1 : h ≤ 1 / 100 := hhp.trans hp1
  obtain ⟨hW₁, hW₂, hW₃, hW₄, hW₅⟩ := hW₀
  set ρ := √(p * N) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ1 : ρ < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hpN')
  have hρ2 : ρ ^ 2 = N * p := by rw [hρ, Real.sq_sqrt (by positivity), mul_comm]
  have s₁ := step_term_le hρ0 hW₁ (hρ2 ▸ h₁)
  have s₂ := step_term_le hρ0 hW₂ (hρ2 ▸ h₂)
  have s₃ := step_term_le (ε := 16 * p / 15) hρ0 hW₃ (by rw [hρ2]; nlinarith)
  have s₄ := step_term_le (ε := 8 * p / 15) hρ0 hW₄ (by rw [hρ2]; nlinarith)
  have s₅ := step_term_le (ε := 22 * p / 15) hρ0 hW₅ (by rw [hρ2]; nlinarith)
  refine ((matchingGraph b m T).mean_growth_le (fun μ u v => sub_mem_directions)
    (fun μ e he => ?_) (fun μ e he => ?_)
    ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hh) fun n => ?_)
    (κ := 2) one_le_two (rate_le hp.le hh hm) hρ0 hρ1
    (sum_lineRate_le (g := fun ε => 2 * √ε / (ρ + 2 * √ε)) (by simp) (by positivity)
      (by positivity) (by positivity) (by positivity) s₁.2 s₂.2 s₃.2 s₄.2 s₅.2 hsum hsum')
    card_vertex_le).trans_eq ?_
  · rcases lineRate_of_lab (p := p) (h := h) he with h1 | ⟨x, h1⟩ <;> rw [h1]
    · linarith
    · unfold dirRate
      split_ifs <;> linarith
  · rcases lineRate_of_lab (p := p) (h := h) he with h1 | ⟨x, h1⟩ <;> rw [h1]
    · positivity
    · unfold dirRate
      split_ifs <;> positivity
  · unfold strength
    split_ifs <;> linarith
  · push_cast
    norm_num

/-- **The growth of matching for the printed circuit stops after a mean time `O(log (T d))`** for
every rate below the threshold `1/980` of `eightStep_logicalFail_le`. -/
theorem eightStep_mean_growth_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) (hm : 1 ≤ m) :
    ∑ Φ, (circuit b m T).depolWeight (strength p p) Φ *
        (matchingGraph b m T).growth (lineRate b m p p) Φ ≤
      2 * Real.log (1 + 6 * ((T + 2) * ((m + 2) * (m + 1))) / (1 - √(p * 980))) :=
  mean_growth_le_of_bounds (W₁ := 0.13998) (W₂ := 0.11429) (W₃ := 0.06599) (W₄ := 0.04666)
    (W₅ := 0.0774) (by norm_num) hp hp0 hp.le le_rfl hm (by norm_num) (by linarith)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The mean growth time for the six-step circuit, for every rate below `1/760`. -/
theorem sixStep_mean_growth_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 760) (hm : 1 ≤ m) :
    ∑ Φ, (circuit b m T).depolWeight (strength p 0) Φ *
        (matchingGraph b m T).growth (lineRate b m p 0) Φ ≤
      2 * Real.log (1 + 6 * ((T + 2) * ((m + 2) * (m + 1))) / (1 - √(p * 760))) :=
  mean_growth_le_of_bounds (W₁ := 0.13508) (W₂ := 0.09912) (W₃ := 0.07493) (W₄ := 0.05299)
    (W₅ := 0.0879) (by norm_num) hp hp0 le_rfl hp.le hm (by norm_num) (by linarith)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end FowlerCircuit
