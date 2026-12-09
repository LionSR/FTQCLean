/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.HookPairCount
import FTQCLean.FT.Counting.ToricSpacetimeAnisotropic

/-!
# The toric memory with single errors and hooks: DKLP's region

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §7 ("Error-chain combinatorics",
toric.tex lines 1321–1402). Errors are of four kinds per round: single horizontal errors
(`p_single`), single vertical (readout) errors (`q_single`), horizontal hooks (two horizontal
links meeting at a corner of a plaquette, `p_hook`) and vertical hooks (a horizontal link and a
vertical link at one of its ends, `q_hook`). DKLP count the positions of the hooks along a chain
binomially and obtain geometric series in the ratios
`10 √p_single (1 + p_hook / (50 p_single²))` and `10 √q_single (1 + q_hook / (25 p_single q_single))`,
hence the region (eq. (final_pq_bound)) and `(p_s)_c > 1.7 × 10⁻⁴`.

* `Toric.Spacetime.prob_logicalFailure_le_hookPairs`: **the threshold theorem with hooks.** Any
  family of mechanisms flipping at most two links each, with a local stochastic law, an anchor
  link for every hook, total rate at most `θ s²` at every link, and per-link factor
  `2 θ s ∏_{hooks anchored at s} (1 + ρ / 4) ≤ m / 5`: minimum-cost decoding fails with
  probability at most `(6/5) T L² m ^ L / (1 - m)`.
* `Toric.Spacetime.DKLPHooks`: DKLP's error model on the spacetime lattice (single errors on
  every link, a horizontal hook at the corner of the two links leaving each site in each round, a
  vertical hook joining each horizontal link to the readout link at its first end), and
  `prob_logicalFailure_le_dklpModel`: failure `≤ (6/5) T L² m ^ L / (1 - m)` whenever
  `10 θ_h (1 + p_hook / (4 θ_h⁴)) ≤ m`, `10 θ_v (1 + q_hook / (4 θ_h² θ_v²))² ≤ m` and the total
  rates `p_single + p_hook + q_hook ≤ θ_h²`, `q_single + 2 q_hook ≤ θ_v²` (`θ_h = b⁻ʰ`,
  `θ_v = b⁻ᵛ` the decoder's weights).
* `Toric.Spacetime.prob_logicalFailure_le_dklpCircuit`: with DKLP's circuit rates
  `p_single = 5 p_CNOT + 7 p_s`, `p_hook = 2 p_CNOT + p_s`, `q_single = p_p + 4 p_CNOT + 6 p_s + p_m`,
  `q_hook = 3 p_CNOT + 2 p_s` (toric.tex lines 1280–1319) and a uniform decoder of weight
  `θ = 49/640`: if `3 p_CNOT + 2 p_s < 1.9 × 10⁻⁵` and `p_p + p_m ≤ 1/200`, the failure
  probability decays exponentially in `L`.
* `DKLPRegion`: the arithmetic of the printed region: a ratio
  `10 √x (1 + y / (κ x²)) < 1` iff `y < (κ / 10) x² (x^(-1/2) - 10)`; the maxima
  `27 / 256000` and `1 / 40`; DKLP's numbers `p_hook < (3/32)(9/1600)`,
  `q_hook < (1/16)(9/1600)`, `3 p_CNOT + 2 p_s < 3.5 × 10⁻⁴` and `(p_s)_c > 1.7 × 10⁻⁴` from
  their coefficients `κ = 50`, `κ' = 25`.

**Local fix (hook region constants):** the formalized count charges a hook `1/4` of the weight
of its two positions on a fixed chain; DKLP's coefficients `1/50` and `1/25` also use the
orientational entropy of the hooks (`2/25` and `4/25` of the walk choices, toric.tex
lines 1359–1363), which is not formalized, and a hook meeting the chain in one link is charged
to the total rate of that link (DKLP treat it as a single error, toric.tex line 1344). The
derived region for DKLP's circuit is `3 p_CNOT + 2 p_s < 1.9 × 10⁻⁵` (storage only:
`p_s < 9.5 × 10⁻⁶`), against the printed `3.5 × 10⁻⁴` (`p_s < 1.7 × 10⁻⁴`); the printed numbers
are derived here from the printed ratios. Documented in
`docs/paper-gaps/dklp_hook_mechanisms.tex`, section "Binomial hook count".
-/

open Finset LabelledCycles HookPairs

namespace HookPairs

/-- The law of the flipped pattern: the push-forward of a law `W` on sets of mechanisms along
`pat` (DKLP §7: the error chain `E` produced by the faults). -/
def patternLaw {M S : Type*} [Fintype M] [DecidableEq S] (pat : Finset M → Finset S)
    (W : Finset M → ℝ) (P : Finset S) : ℝ :=
  ∑ F with pat F = P, W F

/-- Events of the pattern have the same probability under the push-forward. -/
theorem sum_patternLaw {M S : Type*} [Fintype M] [Fintype S] [DecidableEq S]
    (pat : Finset M → Finset S) (W : Finset M → ℝ) (q : Finset S → Prop) [DecidablePred q] :
    ∑ P with q P, patternLaw pat W P = ∑ F with q (pat F), W F := by
  classical
  rw [sum_filter, sum_filter, ← sum_fiberwise univ pat]
  refine sum_congr rfl fun P _ => ?_
  unfold patternLaw
  split_ifs with hq
  · refine sum_congr rfl fun F hF => ?_
    rw [(mem_filter.mp hF).2, ite_eq_left hq]
  · exact (sum_eq_zero fun F hF => by rw [(mem_filter.mp hF).2, ite_eq_right hq]).symm

end HookPairs

namespace DKLPRegion

/-- DKLP's rate of a single horizontal error per round (§7, toric.tex line 1316):
`p_single = 5 p_CNOT + 7 p_s`. -/
def pSingle (pC ps : ℝ) : ℝ := 5 * pC + 7 * ps

/-- DKLP's rate of a horizontal hook per round (§7, toric.tex line 1289):
`p_hook = 2 p_CNOT + p_s`. -/
def pHook (pC ps : ℝ) : ℝ := 2 * pC + ps

/-- DKLP's rate of a single vertical (readout) error per round (§7):
`q_single = p_p + 4 p_CNOT + 6 p_s + p_m`. -/
def qSingle (pp pC ps pm : ℝ) : ℝ := pp + 4 * pC + 6 * ps + pm

/-- DKLP's rate of a vertical hook per round (§7, toric.tex line 1280):
`q_hook = 3 p_CNOT + 2 p_s`. -/
def qHook (pC ps : ℝ) : ℝ := 3 * pC + 2 * ps

/-- **The horizontal ratio and its region** (DKLP §7, eq. (final_pq_bound)). With
`s = √p_single > 0` and a hook coefficient `κ > 0`, the geometric ratio
`10 s (1 + y / (κ s⁴))` is below one iff `y < (κ / 10) s⁴ (1 / s - 10)`. DKLP's coefficient
`κ = 50` gives their `p_hook < 5 p_single² (p_single^(-1/2) - 10)`. -/
theorem ratio_lt_one_iff {s y κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    10 * s * (1 + y / (κ * s ^ 4)) < 1 ↔ y < κ / 10 * s ^ 4 * (1 / s - 10) := by
  have e1 : 10 * s * (1 + y / (κ * s ^ 4)) = (10 * κ * s ^ 4 + 10 * y) / (κ * s ^ 3) := by
    field_simp
    ring
  have e2 : κ / 10 * s ^ 4 * (1 / s - 10) = κ * s ^ 3 * (1 - 10 * s) / 10 := by
    field_simp
  rw [e1, e2, div_lt_one (by positivity), lt_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
  constructor <;> intro h <;> nlinarith

/-- **The vertical ratio and its region** (DKLP §7, eq. (final_pq_bound)). With
`t = √q_single > 0`, `p = p_single > 0` and a coefficient `κ > 0`, the ratio
`10 t (1 + y / (κ p t²))` is below one iff `y < (κ / 10) p t² (1 / t - 10)`. DKLP's coefficient
`κ = 25` gives their `q_hook < (5/2) p_single q_single (q_single^(-1/2) - 10)`. -/
theorem ratio_q_lt_one_iff {p t y κ : ℝ} (hp : 0 < p) (ht : 0 < t) (hκ : 0 < κ) :
    10 * t * (1 + y / (κ * p * t ^ 2)) < 1 ↔ y < κ / 10 * p * t ^ 2 * (1 / t - 10) := by
  have e1 : 10 * t * (1 + y / (κ * p * t ^ 2)) =
      (10 * κ * p * t ^ 2 + 10 * y) / (κ * p * t) := by
    field_simp
  have e2 : κ / 10 * p * t ^ 2 * (1 / t - 10) = κ * p * t * (1 - 10 * t) / 10 := by
    field_simp
  rw [e1, e2, div_lt_one (by positivity), lt_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
  constructor <;> intro h <;> nlinarith

/-- **The maximum of the horizontal bound** (DKLP §7, toric.tex line 1391): `s⁴ (1/s - 10)`, the
bound on `p_hook` up to the coefficient, is at most `27 / 256000`, attained at `s = 3/40`, that
is `p_single = (3/40)² = 9/1600`. -/
theorem pow_four_mul_le {s : ℝ} (hs : 0 < s) : s ^ 4 * (1 / s - 10) ≤ 27 / 256000 := by
  have e : s ^ 4 * (1 / s - 10) = s ^ 3 - 10 * s ^ 4 := by
    field_simp
  have f : 27 / 256000 - (s ^ 3 - 10 * s ^ 4) =
      (s - 3 / 40) ^ 2 * (10 * s ^ 2 + s / 2 + 3 / 160) := by ring
  rw [e]
  have : 0 ≤ (s - 3 / 40) ^ 2 * (10 * s ^ 2 + s / 2 + 3 / 160) := by positivity
  linarith

/-- The maximum `27 / 256000` is attained at `s = 3/40`. -/
theorem pow_four_mul_at : (3 / 40 : ℝ) ^ 4 * (1 / (3 / 40) - 10) = 27 / 256000 := by
  norm_num

/-- **The maximum of the vertical bound** (DKLP §7, toric.tex line 1391): `t² (1/t - 10) ≤ 1/40`,
attained at `t = 1/20`, that is `q_single = 1/400`. -/
theorem sq_mul_le {t : ℝ} (ht : 0 < t) : t ^ 2 * (1 / t - 10) ≤ 1 / 40 := by
  have e : t ^ 2 * (1 / t - 10) = t - 10 * t ^ 2 := by
    field_simp
  rw [e]
  nlinarith [sq_nonneg (t - 1 / 20)]

/-- **DKLP's printed hook bounds** (§7, toric.tex lines 1393–1396). With their coefficients
`κ = 50`, `κ' = 25` the maxima give `p_hook < (3/32)(9/1600)` at `p_single = 9/1600` and
`q_hook < (1/16)(9/1600)` at `q_single = 1/400`. -/
theorem printed_hook_bounds :
    (50 / 10 : ℝ) * (3 / 40) ^ 4 * (1 / (3 / 40) - 10) = 3 / 32 * (9 / 1600) ∧
      (25 / 10 : ℝ) * (9 / 1600) * (1 / 20) ^ 2 * (1 / (1 / 20) - 10) =
        1 / 16 * (9 / 1600) := by
  norm_num

/-- **DKLP's printed region at the optimal weights** (§7, toric.tex lines 1384–1396). At
`√p_single = 3/40` and `√q_single = 1/20`, the three geometric ratios of DKLP's count,
`10 √p_single`, `10 √p_single (1 + p_hook / (50 p_single²))` and
`10 √q_single (1 + q_hook / (25 p_single q_single))`, are below one iff
`p_hook < (3/32)(9/1600)` and `q_hook < (1/16)(9/1600)`. -/
theorem printed_region {ph qh : ℝ} :
    (10 * (3 / 40 : ℝ) < 1 ∧ 10 * (1 / 20 : ℝ) < 1) ∧
      (10 * (3 / 40) * (1 + ph / (50 * (3 / 40) ^ 4)) < 1 ↔ ph < 3 / 32 * (9 / 1600)) ∧
      (10 * (1 / 20) * (1 + qh / (25 * (3 / 40) ^ 2 * (1 / 20) ^ 2)) < 1 ↔
        qh < 1 / 16 * (9 / 1600)) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [ratio_lt_one_iff (by norm_num) (by norm_num)]
    norm_num
  · rw [ratio_q_lt_one_iff (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- **DKLP's gate accuracy** (§7, eq. (gate_accuracy)). If `3 p_CNOT + 2 p_s < 3.5 × 10⁻⁴` and
the preparation and measurement rates are small (`p_p + p_m ≤ 10⁻³`; DKLP: "unless `q_single` is
dominated by preparation or measurement errors"), then `p_single < 9/1600`, `q_single < 1/400`,
`p_hook < (3/32)(9/1600)` and `q_hook < (1/16)(9/1600)`: the printed region holds. -/
theorem printed_gate_accuracy {pp pC ps pm : ℝ} (hpC : 0 ≤ pC) (hps : 0 ≤ ps)
    (hq : qHook pC ps < 35 / 100000) (hpm : pp + pm ≤ 1 / 1000) :
    pSingle pC ps < 9 / 1600 ∧ qSingle pp pC ps pm < 1 / 400 ∧
      pHook pC ps < 3 / 32 * (9 / 1600) ∧ qHook pC ps < 1 / 16 * (9 / 1600) := by
  unfold pSingle qSingle pHook qHook at *
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **DKLP's storage threshold** (§7, toric.tex lines 1401–1403): with `p_CNOT = 0` the gate
condition is `2 p_s < 3.5 × 10⁻⁴`, which holds for `p_s < 1.75 × 10⁻⁴`; DKLP print
`(p_s)_c > 1.7 × 10⁻⁴`. -/
theorem printed_storage {ps : ℝ} (hps : ps < 175 / 1000000) : qHook 0 ps < 35 / 100000 := by
  unfold qHook
  linarith

/-- **The derived region for the formalized count** (§7, with the coefficients `κ = κ' = 4` of
`HookPairs.sum_heavy_le`). At the uniform weight `θ = 49/640` (so `10 θ = (7/8)²`), the vertical
ratio `10 θ (1 + q_hook / (4 θ⁴))²` is at most `199/200` when `q_hook < 1.9 × 10⁻⁵`, and the
horizontal ratio `10 θ (1 + p_hook / (4 θ⁴))` is at most `199/200` when `p_hook < 1.9 × 10⁻⁵`.
**Local fix (hook region constants):** DKLP's printed `3.5 × 10⁻⁴` is replaced by `1.9 × 10⁻⁵`;
see the module docstring and `docs/paper-gaps/dklp_hook_mechanisms.tex`. -/
theorem derived_ratios {ph qh : ℝ} (hph : 0 ≤ ph) (hqh : 0 ≤ qh)
    (hp : ph < 19 / 1000000) (hq : qh < 19 / 1000000) :
    10 * (49 / 640 : ℝ) * (1 + ph / (4 * (49 / 640) ^ 4)) ≤ 199 / 200 ∧
      10 * (49 / 640 : ℝ) * (1 + qh / (4 * (49 / 640) ^ 2 * (49 / 640) ^ 2)) ^ 2 ≤
        199 / 200 := by
  have hy : qh / (4 * (49 / 640 : ℝ) ^ 2 * (49 / 640) ^ 2) ≤ 2765 / 20000 := by
    rw [div_le_iff₀ (by norm_num)]
    norm_num
    linarith
  have hy0 : 0 ≤ qh / (4 * (49 / 640 : ℝ) ^ 2 * (49 / 640) ^ 2) := by positivity
  have hx : ph / (4 * (49 / 640 : ℝ) ^ 4) ≤ 2765 / 20000 := by
    rw [div_le_iff₀ (by norm_num)]
    norm_num
    linarith
  constructor
  · nlinarith
  · have h1 : (1 + qh / (4 * (49 / 640 : ℝ) ^ 2 * (49 / 640) ^ 2)) ^ 2 ≤
        (1 + 2765 / 20000) ^ 2 := by
      have : 1 + qh / (4 * (49 / 640 : ℝ) ^ 2 * (49 / 640) ^ 2) ≤ 1 + 2765 / 20000 := by
        linarith
      exact pow_le_pow_left₀ (by linarith) this 2
    nlinarith

end DKLPRegion

namespace Toric.Spacetime

variable {L T : ℕ}

/-- The fault locations have decidable equality (found directly, the instance search does not
reach it). -/
local instance : DecidableEq (Location L T) := instDecidableEqSum

/-- DKLP's mechanisms have decidable equality. -/
local instance instDecEqDKLPHooks : DecidableEq (Location L T ⊕ (Fin T × Site L) ⊕
    (Fin T × Edge L)) := instDecidableEqSum

/-- **Toric memory with hooks** (DKLP §7, with §5.2–5.3). `T` noisy rounds of the distance-`L`
toric code followed by a perfect one. Fault mechanisms `μ` flip the links `eff μ` (at most two)
under a local stochastic law of rates `r`; each hook has an anchor link `anc μ ∈ eff μ`; the
decoder minimizes the cost with integer costs `h`, `v` and weights `θ s = b ^ (- cost s)`; the
total rate of the mechanisms at every link is at most `θ s²`; and every link has
`2 θ s ∏_{hooks anchored at s} (1 + ρ / 4) ≤ m / 5`. Then the logical failure probability is at
most `(6/5) T L² m ^ L / (1 - m)`. -/
theorem prob_logicalFailure_le_hookPairs (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ}
    (hb : 1 ≤ b) {Mech : Type*} [Fintype Mech] [DecidableEq Mech]
    (eff : Mech → Finset (Location L T)) (heff : ∀ μ, (eff μ).card ≤ 2)
    (anc : Mech → Location L T) (hanc : ∀ μ, (eff μ).card = 2 → anc μ ∈ eff μ)
    (pat : Finset Mech → Finset (Location L T)) (hpat : ∀ F, pat F ⊆ F.biUnion eff)
    {W : Finset Mech → ℝ} {r : Mech → ℝ} (noise : IsLocalStochastic W r)
    (htouch : ∀ s, touchRate eff r s ≤ ((b ^ edgeCost h v s)⁻¹) ^ 2) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : m < 1)
    (hu : ∀ s, 2 * (b ^ edgeCost h v s)⁻¹ * ∏ μ ∈ pairs eff univ with anc μ = s,
      (1 + hookRatio eff r (fun t => (b ^ edgeCost h v t)⁻¹) μ / 4) ≤ m / 5) :
    ∑ F with logicalFailure cut h v (pat F) = true, W F ≤
      6 / 5 * T * L ^ 2 * m ^ L / (1 - m) := by
  set θ : Location L T → ℝ := fun t => (b ^ edgeCost h v t)⁻¹
  set u : Location L T → ℝ := fun s => 2 * θ s * ∏ μ ∈ pairs eff univ with anc μ = s,
    (1 + hookRatio eff r θ μ / 4) with hudef
  have hb0 : 0 < b := by linarith
  have hρ : ∀ μ, 0 ≤ hookRatio eff r θ μ := fun μ =>
    div_nonneg (noise.rate_nonneg μ) (prod_nonneg fun t _ => sq_nonneg _)
  have hu0 : ∀ s, 0 ≤ u s := fun s => mul_nonneg (by positivity)
    (prod_nonneg fun μ _ => by linarith [hρ μ])
  have cert : ∀ j ∈ (univ : Finset (Location L T)), ∀ x, Incident linkEnds j x →
      ∑ i ∈ univ.filter (fun i => Incident linkEnds i x ∧ i ≠ j), u i * 1 ≤ m * 1 := by
    intro j _ x hj
    have hcard : (univ.filter fun i => Incident linkEnds i x ∧ i ≠ j).card ≤ 5 := by
      have hdeg := degreeIn_le_six (T := T) hL x
      unfold degreeIn at hdeg
      have sub : (univ.filter fun i => Incident linkEnds i x ∧ i ≠ j) ⊆
          (univ.filter fun i => Incident linkEnds i x).erase j := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and, mem_erase] at hi ⊢
        exact ⟨hi.2, hi.1⟩
      have := card_le_card sub
      rw [card_erase_of_mem (by simpa using hj)] at this
      omega
    calc ∑ i ∈ univ.filter (fun i => Incident linkEnds i x ∧ i ≠ j), u i * 1
        ≤ ∑ _i ∈ univ.filter (fun i => Incident linkEnds i x ∧ i ≠ j), m / 5 :=
          sum_le_sum fun i _ => by rw [mul_one]; exact hu i
      _ = (univ.filter fun i => Incident linkEnds i x ∧ i ≠ j).card * (m / 5) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 5 * (m / 5) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = m * 1 := by ring
  have bound := sum_le_of_cycle_witness_weighted linkEnds univ (fun i _ => linkEnds_ne hL i) u
    (fun _ => 1) hu0 (fun _ _ => le_rfl) hm0 hm cert (patternLaw pat W)
    (fun P => sum_nonneg fun F _ => noise.nonneg F)
    (fun P => logicalFailure cut h v P = true)
    (fun C P => setCost h v C ≤ 2 * setCost h v (C ∩ P)) (L := L) (by omega)
    (fun F bad => by
      obtain ⟨C, cyc, _, _, long, heavy⟩ := exists_polygon_of_logicalFailure hL cut h v bad
      exact ⟨C, subset_univ C, cyc, long.trans (setCost_one_zero_le_card C), heavy⟩)
    (fun C _ => by
      rw [sum_patternLaw pat W (fun P => setCost h v C ≤ 2 * setCost h v (C ∩ P))]
      exact sum_heavy_le_cost eff heff noise (edgeCost h v) hb htouch anc hanc pat hpat C)
  rw [sum_patternLaw pat W (fun P => logicalFailure cut h v P = true)] at bound
  refine bound.trans ?_
  have hsum : ∑ i : Location L T, u i * 1 ≤ 3 * T * L ^ 2 * (m / 5) := by
    calc ∑ i : Location L T, u i * 1 ≤ ∑ _i : Location L T, m / 5 :=
          sum_le_sum fun i _ => by rw [mul_one]; exact hu i
      _ = 3 * T * L ^ 2 * (m / 5) := by
          rw [sum_const, card_univ, card_location, nsmul_eq_mul]
          push_cast
          ring
  have h1m : 0 < 1 - m := by linarith
  rw [div_le_div_iff_of_pos_right h1m]
  have hpow : m ^ (L - 1) * m = m ^ L := by
    rw [← pow_succ]
    congr 1
    omega
  calc 2 * (∑ i : Location L T, u i * 1) * m ^ (L - 1)
      ≤ 2 * (3 * T * L ^ 2 * (m / 5)) * m ^ (L - 1) := by gcongr
    _ = 6 / 5 * T * L ^ 2 * (m ^ (L - 1) * m) := by ring
    _ = _ := by rw [hpow]

/-- The site at the first end of a spatial link (`linkEnds`). -/
def edgeSite : Edge L → Site L
  | .inl w => w
  | .inr w => w

/-- DKLP's error mechanisms in one round (§7, toric.tex lines 1276–1319): a single error on every
link (`inl`), a horizontal hook at each site (`inr (inl (t, w))`, the two spatial links leaving
`w` towards decreasing first and increasing second coordinate, which meet at a right angle),
and a vertical hook at each spatial link (`inr (inr (t, e))`, the link `e` together with the
readout link at its first end). -/
abbrev DKLPHooks (L T : ℕ) := Location L T ⊕ (Fin T × Site L) ⊕ (Fin T × Edge L)

/-- The links flipped by a mechanism of DKLP's model (§7). -/
def dklpEff : DKLPHooks L T → Finset (Location L T)
  | .inl s => {s}
  | .inr (.inl (t, w)) => {.inl (t, .inl w), .inl (t, .inr w)}
  | .inr (.inr (t, e)) => {.inl (t, e), .inr (t, edgeSite e)}

/-- The anchor of a mechanism: the link to which the binomial count charges it (DKLP §7: the
north-south link of a horizontal hook, the vertical link of a vertical hook). -/
def dklpAnchor : DKLPHooks L T → Location L T
  | .inl s => s
  | .inr (.inl (t, w)) => .inl (t, .inr w)
  | .inr (.inr (t, e)) => .inr (t, edgeSite e)

/-- The rates of DKLP's mechanisms: `p_single` on spatial links, `q_single` on readout links,
`p_hook` for horizontal and `q_hook` for vertical hooks (§7, eqs. for `p_single`, `p_hook`,
`q_hook`). -/
def dklpRate (ps qs ph qh : ℝ) : DKLPHooks L T → ℝ
  | .inl (.inl _) => ps
  | .inl (.inr _) => qs
  | .inr (.inl _) => ph
  | .inr (.inr _) => qh

/-- A mechanism of DKLP's model flips at most two links. -/
theorem card_dklpEff_le (μ : DKLPHooks L T) : (dklpEff μ).card ≤ 2 := by
  rcases μ with s | ⟨t, w⟩ | ⟨t, e⟩
  · simp [dklpEff]
  · exact card_le_two
  · exact card_le_two

/-- The anchor of a hook is one of its links. -/
theorem dklpAnchor_mem (μ : DKLPHooks L T) (_ : (dklpEff μ).card = 2) :
    dklpAnchor μ ∈ dklpEff μ := by
  rcases μ with s | ⟨t, w⟩ | ⟨t, e⟩ <;> simp [dklpEff, dklpAnchor]

/-- The rates of DKLP's model are nonnegative when the four rates are. -/
theorem dklpRate_nonneg {ps qs ph qh : ℝ} (hps : 0 ≤ ps) (hqs : 0 ≤ qs) (hph : 0 ≤ ph)
    (hqh : 0 ≤ qh) (μ : DKLPHooks L T) : 0 ≤ dklpRate ps qs ph qh μ := by
  rcases μ with (_ | _) | (_ | _) <;> assumption

/-- The total rate at a link in DKLP's model: `p_single + p_hook + q_hook` at a spatial link (its
single error, the horizontal hook and the vertical hook through it), `q_single + 2 q_hook` at a
readout link (its single error and the vertical hooks of the two spatial links starting at its
site). -/
theorem touchRate_dklp_le {ps qs ph qh : ℝ} (hps : 0 ≤ ps) (hqs : 0 ≤ qs) (hph : 0 ≤ ph)
    (hqh : 0 ≤ qh) (s : Location L T) :
    touchRate dklpEff (dklpRate ps qs ph qh) s ≤
      Sum.elim (fun _ => ps + ph + qh) (fun _ => qs + 2 * qh) s := by
  have hr := dklpRate_nonneg (L := L) (T := T) hps hqs hph hqh
  unfold touchRate
  rcases s with ⟨t, w | w⟩ | ⟨t, w⟩
  · have sub : univ.filter (fun μ => (.inl (t, .inl w) : Location L T) ∈ dklpEff μ) ⊆
        {.inl (.inl (t, .inl w)), .inr (.inl (t, w)), .inr (.inr (t, .inl w))} := by
      intro μ hμ
      rcases μ with s' | ⟨t', w'⟩ | ⟨t', e'⟩ <;> simp [dklpEff] at hμ ⊢
      · exact hμ.symm
      · exact ⟨hμ.1.symm, hμ.2.symm⟩
      · exact ⟨hμ.1.symm, hμ.2.symm⟩
    refine (sum_le_sum_of_subset_of_nonneg sub fun μ _ _ => hr μ).trans (le_of_eq ?_)
    rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
    simp [dklpRate, add_assoc]
  · have sub : univ.filter (fun μ => (.inl (t, .inr w) : Location L T) ∈ dklpEff μ) ⊆
        {.inl (.inl (t, .inr w)), .inr (.inl (t, w)), .inr (.inr (t, .inr w))} := by
      intro μ hμ
      rcases μ with s' | ⟨t', w'⟩ | ⟨t', e'⟩ <;> simp [dklpEff] at hμ ⊢
      · exact hμ.symm
      · exact ⟨hμ.1.symm, hμ.2.symm⟩
      · exact ⟨hμ.1.symm, hμ.2.symm⟩
    refine (sum_le_sum_of_subset_of_nonneg sub fun μ _ _ => hr μ).trans (le_of_eq ?_)
    rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
    simp [dklpRate, add_assoc]
  · have sub : univ.filter (fun μ => (.inr (t, w) : Location L T) ∈ dklpEff μ) ⊆
        {.inl (.inr (t, w)), .inr (.inr (t, .inl w)), .inr (.inr (t, .inr w))} := by
      intro μ hμ
      rcases μ with s' | ⟨t', w'⟩ | ⟨t', e' | e'⟩ <;> simp [dklpEff, edgeSite] at hμ ⊢
      · exact hμ.symm
      · exact ⟨hμ.1.symm, hμ.2.symm⟩
      · exact ⟨hμ.1.symm, hμ.2.symm⟩
    refine (sum_le_sum_of_subset_of_nonneg sub fun μ _ _ => hr μ).trans (le_of_eq ?_)
    rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]
    simp [dklpRate]
    ring

/-- A hook of DKLP's model is a mechanism of two links. -/
theorem mem_pairs_dklp (μ : DKLPHooks L T) :
    μ ∈ pairs dklpEff univ ↔ μ.isRight := by
  rcases μ with s | ⟨t, w⟩ | ⟨t, e⟩
  · simp [pairs, dklpEff]
  · simp only [pairs, mem_filter, mem_univ, subset_univ, and_true, true_and, Sum.isRight_inr,
      iff_true, dklpEff]
    exact card_pair (by simp)
  · simp only [pairs, mem_filter, mem_univ, subset_univ, and_true, true_and, Sum.isRight_inr,
      iff_true, dklpEff]
    exact card_pair (by simp)

/-- **DKLP's model with hooks** (§7, toric.tex lines 1321–1390). Single errors of rates
`p_single` (spatial) and `q_single` (readout), horizontal hooks of rate `p_hook` and vertical
hooks of rate `q_hook`, correlated in any local stochastic way; the decoder minimizes the cost
with weights `θ_h = b⁻ʰ` on spatial and `θ_v = b⁻ᵛ` on readout links. If the total rates are
at most the weights, `p_single + p_hook + q_hook ≤ θ_h²` and `q_single + 2 q_hook ≤ θ_v²`, and
the two ratios `10 θ_h (1 + p_hook / (4 θ_h⁴))` and `10 θ_v (1 + q_hook / (4 θ_h² θ_v²))²` are at
most `m < 1`, then the logical failure probability is at most `(6/5) T L² m ^ L / (1 - m)`. -/
theorem prob_logicalFailure_le_dklpModel (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ}
    (hb : 1 ≤ b) {ps qs ph qh : ℝ} (hps : 0 ≤ ps) (hqs : 0 ≤ qs) (hph : 0 ≤ ph) (hqh : 0 ≤ qh)
    {W : Finset (DKLPHooks L T) → ℝ} (noise : IsLocalStochastic W (dklpRate ps qs ph qh))
    (pat : Finset (DKLPHooks L T) → Finset (Location L T))
    (hpat : ∀ F, pat F ⊆ F.biUnion dklpEff) (htH : ps + ph + qh ≤ ((b ^ h)⁻¹) ^ 2)
    (htV : qs + 2 * qh ≤ ((b ^ v)⁻¹) ^ 2) {m : ℝ} (hm : m < 1)
    (hNS : 10 * (b ^ h)⁻¹ * (1 + ph / (4 * ((b ^ h)⁻¹) ^ 4)) ≤ m)
    (hV : 10 * (b ^ v)⁻¹ * (1 + qh / (4 * ((b ^ h)⁻¹) ^ 2 * ((b ^ v)⁻¹) ^ 2)) ^ 2 ≤ m) :
    ∑ F with logicalFailure cut h v (pat F) = true, W F ≤
      6 / 5 * T * L ^ 2 * m ^ L / (1 - m) := by
  have hb0 : 0 < b := by linarith
  set θh : ℝ := (b ^ h)⁻¹ with hθh
  set θv : ℝ := (b ^ v)⁻¹ with hθv
  have hθh0 : 0 < θh := by positivity
  have hθv0 : 0 < θv := by positivity
  have hx : 0 ≤ ph / (4 * θh ^ 4) := by positivity
  have hy : 0 ≤ qh / (4 * θh ^ 2 * θv ^ 2) := by positivity
  have hm0 : 0 ≤ m := le_trans (by positivity) hNS
  have hr := dklpRate_nonneg (L := L) (T := T) hps hqs hph hqh
  set r := dklpRate (L := L) (T := T) ps qs ph qh
  set θ : Location L T → ℝ := fun t => (b ^ edgeCost h v t)⁻¹ with hθ
  have one_le : ∀ μ, 1 ≤ 1 + hookRatio dklpEff r θ μ / 4 := fun μ => by
    have : 0 ≤ hookRatio dklpEff r θ μ :=
      div_nonneg (hr μ) (prod_nonneg fun t _ => sq_nonneg _)
    linarith
  have nonneg : ∀ μ, 0 ≤ 1 + hookRatio dklpEff r θ μ / 4 := fun μ =>
    zero_le_one.trans (one_le μ)
  have ratio_h : ∀ t w, hookRatio dklpEff r θ (.inr (.inl (t, w))) = ph / (θh ^ 2 * θh ^ 2) := by
    intro t w
    simp only [hookRatio, dklpEff, r, dklpRate]
    rw [prod_pair (by simp)]
    simp [θ, edgeCost, θh]
  have ratio_v : ∀ t e, hookRatio dklpEff r θ (.inr (.inr (t, e))) =
      qh / (θh ^ 2 * θv ^ 2) := by
    intro t e
    simp only [hookRatio, dklpEff, r, dklpRate]
    rw [prod_pair (by simp)]
    simp [θ, edgeCost, θh, θv]
  refine prob_logicalFailure_le_hookPairs hL cut h v hb dklpEff card_dklpEff_le dklpAnchor
    dklpAnchor_mem pat hpat noise (fun s => ?_) hm0 hm (fun s => ?_)
  · refine (touchRate_dklp_le hps hqs hph hqh s).trans ?_
    rcases s with _ | _
    · simpa [edgeCost] using htH
    · simpa [edgeCost] using htV
  · rcases s with ⟨t, w | w⟩ | ⟨t, w⟩
    · have hempty : (pairs dklpEff univ).filter
          (fun μ => dklpAnchor μ = (.inl (t, .inl w) : Location L T)) = ∅ := by
        refine filter_eq_empty_iff.mpr fun μ hμ => ?_
        rw [mem_pairs_dklp] at hμ
        rcases μ with s' | ⟨t', w'⟩ | ⟨t', e'⟩ <;> simp [dklpAnchor] at hμ ⊢
      rw [hempty, prod_empty, mul_one]
      have : 10 * θh ≤ m := le_trans (le_mul_of_one_le_right (by positivity)
        (by linarith)) hNS
      simp only [θ, edgeCost, Sum.elim_inl]
      linarith
    · have sub : (pairs dklpEff univ).filter
          (fun μ => dklpAnchor μ = (.inl (t, .inr w) : Location L T)) ⊆
            {.inr (.inl (t, w))} := by
        intro μ hμ
        rw [mem_filter, mem_pairs_dklp] at hμ
        rcases μ with s' | ⟨t', w'⟩ | ⟨t', e'⟩ <;> simp [dklpAnchor] at hμ ⊢
        exact ⟨hμ.1.symm, hμ.2.symm⟩
      calc 2 * θ (.inl (t, .inr w)) * ∏ μ ∈ (pairs dklpEff univ).filter
            (fun μ => dklpAnchor μ = (.inl (t, .inr w) : Location L T)),
            (1 + hookRatio dklpEff r θ μ / 4)
          ≤ 2 * θ (.inl (t, .inr w)) * ∏ μ ∈ {(.inr (.inl (t, w)) : DKLPHooks L T)},
            (1 + hookRatio dklpEff r θ μ / 4) :=
            mul_le_mul_of_nonneg_left (prod_le_prod_of_subset_of_one_le₀ sub
              (fun μ _ => nonneg μ) fun μ _ _ => one_le μ) (by positivity)
        _ = (10 * θh * (1 + ph / (4 * θh ^ 4))) / 5 := by
            rw [prod_singleton, ratio_h]
            simp only [θ, edgeCost, Sum.elim_inl]
            field_simp
            ring
        _ ≤ m / 5 := by linarith
    · have sub : (pairs dklpEff univ).filter
          (fun μ => dklpAnchor μ = (.inr (t, w) : Location L T)) ⊆
            {.inr (.inr (t, .inl w)), .inr (.inr (t, .inr w))} := by
        intro μ hμ
        rw [mem_filter, mem_pairs_dklp] at hμ
        rcases μ with s' | ⟨t', w'⟩ | ⟨t', e' | e'⟩ <;> simp [dklpAnchor, edgeSite] at hμ ⊢
        · exact ⟨hμ.1.symm, hμ.2.symm⟩
        · exact ⟨hμ.1.symm, hμ.2.symm⟩
      calc 2 * θ (.inr (t, w)) * ∏ μ ∈ (pairs dklpEff univ).filter
            (fun μ => dklpAnchor μ = (.inr (t, w) : Location L T)),
            (1 + hookRatio dklpEff r θ μ / 4)
          ≤ 2 * θ (.inr (t, w)) * ∏ μ ∈ {(.inr (.inr (t, .inl w)) : DKLPHooks L T),
              .inr (.inr (t, .inr w))}, (1 + hookRatio dklpEff r θ μ / 4) :=
            mul_le_mul_of_nonneg_left (prod_le_prod_of_subset_of_one_le₀ sub
              (fun μ _ => nonneg μ) fun μ _ _ => one_le μ) (by positivity)
        _ = (10 * θv * (1 + qh / (4 * θh ^ 2 * θv ^ 2)) ^ 2) / 5 := by
            rw [prod_pair (by simp), ratio_v, ratio_v]
            simp only [θ, edgeCost, Sum.elim_inr]
            field_simp
            ring
        _ ≤ m / 5 := by linarith

/-- **DKLP's circuit with the derived constants** (§7, toric.tex lines 1276–1403). The rates of
DKLP's syndrome-measurement circuit, `p_single = 5 p_CNOT + 7 p_s`, `p_hook = 2 p_CNOT + p_s`,
`q_single = p_p + 4 p_CNOT + 6 p_s + p_m`, `q_hook = 3 p_CNOT + 2 p_s`, on DKLP's model of
mechanisms with any local stochastic correlation; uniform decoding (`h = v = 1`,
weight `θ = 49/640`). If `3 p_CNOT + 2 p_s < 1.9 × 10⁻⁵` and `p_p + p_m ≤ 1/200`, the logical
failure probability is at most `240 T L² (199/200) ^ L`.

**Local fix (hook region constants):** DKLP print `3 p_CNOT + 2 p_s < 3.5 × 10⁻⁴` and
`(p_s)_c > 1.7 × 10⁻⁴`; the constant proved here is `1.9 × 10⁻⁵` (storage only:
`p_s < 9.5 × 10⁻⁶`), because the orientational entropy of the hooks is not used and hooks meeting
a chain once are charged to the total link rate. See `docs/paper-gaps/dklp_hook_mechanisms.tex`,
section "Binomial hook count"; the printed numbers follow from the printed ratios
(`DKLPRegion.printed_region`, `DKLPRegion.printed_gate_accuracy`). -/
theorem prob_logicalFailure_le_dklpCircuit (hL : 2 ≤ L) (cut : Site L) {pp pC ps pm : ℝ}
    (hpp : 0 ≤ pp) (hpC : 0 ≤ pC) (hps : 0 ≤ ps) (hpm : 0 ≤ pm)
    {W : Finset (DKLPHooks L T) → ℝ}
    (noise : IsLocalStochastic W (dklpRate (DKLPRegion.pSingle pC ps)
      (DKLPRegion.qSingle pp pC ps pm) (DKLPRegion.pHook pC ps) (DKLPRegion.qHook pC ps)))
    (pat : Finset (DKLPHooks L T) → Finset (Location L T))
    (hpat : ∀ F, pat F ⊆ F.biUnion dklpEff) (hq : DKLPRegion.qHook pC ps < 19 / 1000000)
    (hprep : pp + pm ≤ 1 / 200) :
    ∑ F with logicalFailure cut 1 1 (pat F) = true, W F ≤
      240 * T * L ^ 2 * (199 / 200) ^ L := by
  have e : ((640 / 49 : ℝ) ^ 1)⁻¹ = 49 / 640 := by norm_num
  have hph : DKLPRegion.pHook pC ps < 19 / 1000000 := by
    simp only [DKLPRegion.pHook, DKLPRegion.qHook] at hq ⊢; linarith
  have hph0 : 0 ≤ DKLPRegion.pHook pC ps := by unfold DKLPRegion.pHook; positivity
  have hqh0 : 0 ≤ DKLPRegion.qHook pC ps := by unfold DKLPRegion.qHook; positivity
  obtain ⟨r1, r2⟩ := DKLPRegion.derived_ratios hph0 hqh0 hph hq
  have b := prob_logicalFailure_le_dklpModel hL cut 1 1 (b := 640 / 49) (by norm_num)
    (by unfold DKLPRegion.pSingle; positivity) (by unfold DKLPRegion.qSingle; positivity)
    hph0 hqh0 noise pat hpat
    (by
      rw [e]
      simp only [DKLPRegion.pSingle, DKLPRegion.pHook, DKLPRegion.qHook] at hq ⊢
      nlinarith)
    (by
      rw [e]
      simp only [DKLPRegion.qSingle, DKLPRegion.qHook] at hq ⊢
      nlinarith)
    (m := 199 / 200) (by norm_num) (by rw [e]; exact r1) (by rw [e]; exact r2)
  refine b.trans (le_of_eq ?_)
  ring

end Toric.Spacetime
