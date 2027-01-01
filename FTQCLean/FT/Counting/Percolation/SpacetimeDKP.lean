/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.Circuit
import FTQCLean.FT.Counting.Percolation.DumerKovalevPryadko
import FTQCLean.FT.Counting.Peierls.StabPeierlsAndDKP

/-!
# Sharp Kovalev–Pryadko & Dumer–Kovalev–Pryadko spacetime thresholds for faulty syndromes (K6)

This module lifts the sharp Kovalev–Pryadko (`arXiv:1208.2317v2`, row `K6`) and
Dumer–Kovalev–Pryadko (`arXiv:1412.6172v1` / PRL 115, 050502: *"Thresholds for correcting errors,
erasures, and faulty syndrome measurements in degenerate quantum codes"*) thresholds from
code-capacity decoding to **multi-round phenomenological noisy syndrome extraction**
(`ConstantOverheadCircuit.spacetime P T`), allowing **unequal data and syndrome error rates**
(`pD`, `pS`) as well as **heralded data erasures** (`pE`, with zero erasure probability on syndrome
bits) under cluster-halving, minimum-weight, AND full spacetime maximum-likelihood (`IsML`)
decoding.

## Main results

1. **Non-uniform per-site 3-state Chernoff–Hoeffding tilting & sharp graph percolation**:
   * `SpacetimeDKP.sum_erasurePauli_halfFaulty_tilt_le`: for any finite cluster `C : Finset V`,
     arbitrary per-site erasure rates `pE : V → ℝ` (`∈ [0, 1]`), arbitrary per-site Pauli error
     rates `pP : V → ℝ` (`∈ [0, 1]`), and any scalar tilt `u ≥ 1`,
     `Pr[|C| ≤ |C ∩ E| + 2 |(C \ E) ∩ F|] ≤ ∏ i ∈ C, (pE i + (1 - pE i) (pP i * u + (1 - pP i)/u))`.
   * `SpacetimeDKP.sum_erasurePauli_halfFaulty_nonuniform_le` &
     `SpacetimeDKP.sum_pauli_halfFaulty_nonuniform_le`:
     for `pE i ≤ pE_max ≤ 1` and `pP i ≤ pP_max ≤ 1 / 2`, every cluster tail is bounded by
     `erasurePauliChernoffRate pE_max pP_max ^ C.card` (and `(√(4 pP_max (1 - pP_max))) ^ C.card`
     when `pE = 0`).
   * `SimpleGraph.prob_exists_erasureHalfFaulty_nonuniform_le_dkp` &
     `SimpleGraph.prob_exists_halfFaulty_nonuniform_le_kp`: sharp non-uniform graph percolation
     bounds at `dkpRate z pE_max pP_max < 1` and `kpPauliRate z pP_max < 1`.
   * `ErasureDecoder.IsClusterHalving.prob_erasurePauliFail_nonuniform_le_dkp`,
     `ErasureDecoder.IsML.prob_erasurePauliFail_nonuniform_le_dkp`,
     `Decoder.IsClusterHalving.prob_logicalFail_nonuniform_le_kp`, and
     `Decoder.IsML.prob_logicalFail_nonuniform_le_kp`.

2. **Sharp Kovalev–Pryadko phenomenological faulty-syndrome threshold (`K6`)**:
   * `SpacetimeDKP.spacetimeBitRate pD pS`: assigns data rate `pD` to data bits and syndrome rate
     `pS` to syndrome bits of `Bit Q C T`.
   * `SpacetimeDKP.spacetime_prob_logicalFail_le_kp` &
     `SpacetimeDKP.spacetime_prob_logicalFail_ml_le_kp`: sharp threshold
     `4 p_max (1 - p_max) < p₀² (1 - p₀)^{2(Δ' - 2)}` (`Δ' = (r + 1) * max c 2`,
     `p₀ = (Δ' - 1)⁻¹`, `p_max = max pD pS ≤ 1 / 2`), strictly beating Peierls' `(2 e Δ')⁻²`
     (`SpacetimeDKP.peierlsThreshold_spacetime_lt_kpPauliThreshold`), for cluster-halving,
     minimum-weight, and full spacetime ML decoding.
   * `SpacetimeDKP.tendsto_spacetimeMLFail_zero_of_superlog_kp`: for any polynomial spacetime
     volume `|Bit| ≤ C_B * n_m ^ k` (in particular any polynomial number of rounds `T m`) and
     superlogarithmic distance `d m / log n_m → ∞`, logical failure `→ 0` at the exact sharp
     `kpPauliThreshold ((r + 1) * max c 2)`.

3. **Full Dumer–Kovalev–Pryadko mixed errors + erasures + faulty syndromes threshold**:
   * `SpacetimeDKP.spacetimeErasureRate pE`: assigns erasure probability `pE` to data bits and `0`
     to syndrome measurement bits of `Bit Q C T`.
   * `SpacetimeDKP.spacetime_prob_erasurePauliFail_le_dkp` &
     `SpacetimeDKP.spacetime_prob_erasurePauliFail_ml_le_dkp`:
     sharp mixed threshold `dkpRate ((r + 1) * max c 2) pE (max pD pS) < 1` (equivalently
     `pE + (1 - pE) √(4 p_max (1 - p_max)) < p₀ (1 - p₀)^{Δ' - 2}`) under cluster-halving,
     minimum-weight, and full spacetime heralded-erasure ML decoding.
   * `SpacetimeDKP.tendsto_spacetimeErasureMLFail_zero_of_superlog_dkp`: asymptotic `P_fail → 0`
     for polynomial spacetime volume and superlogarithmic distance `d m / log n_m → ∞`.

## References

* A. A. Kovalev and L. P. Pryadko, *Fault-Tolerance of "Bad" Quantum Low-Density Parity Check
  Codes*, Phys. Rev. A 87, 020304 (2013), `arXiv:1208.2317v2`, Section IV (faulty syndromes).
* I. Dumer, A. A. Kovalev, and L. P. Pryadko, *Thresholds for correcting errors, erasures, and
  faulty syndrome measurements in degenerate quantum codes*, Phys. Rev. Lett. 115, 050502 (2015),
  `arXiv:1412.6172v1`.
-/

open Finset Matrix SimpleGraph ConstantOverheadCircuit

/-! ### Part 1: Non-uniform per-site 3-state Chernoff–Hoeffding tilting -/

namespace SpacetimeDKP

section NonuniformChernoff

variable {V : Type*} [Fintype V] [DecidableEq V]

private def siteWeight (a b : ℝ) (c : Bool × Bool) : ℝ :=
  (if c.1 = true then a else 1 - a) * (if c.2 = true then b else 1 - b)

private noncomputable def siteTilt (u : ℝ) (c : Bool × Bool) : ℝ :=
  if c.1 = true then 1 else if c.2 = true then u else u⁻¹

private theorem sum_siteWeight (a b : ℝ) : ∑ c : Bool × Bool, siteWeight a b c = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, siteWeight, ↓reduceIte, Bool.false_eq_true]
  ring

private theorem sum_siteWeight_mul_tilt (a b : ℝ) {u : ℝ} (hu : 0 < u) :
    ∑ c : Bool × Bool, siteWeight a b c * siteTilt u c =
      a + (1 - a) * (b * u + (1 - b) / u) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, siteWeight, siteTilt, ↓reduceIte, Bool.false_eq_true, mul_one,
    div_eq_mul_inv]
  have _ := hu
  ring

private theorem faultWeight_eq_prod_bool (p : V → ℝ) (x : V → Bool) :
    faultWeight p (univ.filter fun i => x i = true) =
      ∏ i : V, if x i = true then p i else 1 - p i := by
  unfold faultWeight
  rw [prod_ite]
  congr 1
  refine prod_congr ?_ fun _ _ => rfl
  ext i
  simp

private theorem faultWeight_mul_eq_prod_siteWeight (pE pP : V → ℝ) (x : V → Bool × Bool) :
    faultWeight pE (univ.filter fun i => (x i).1 = true) *
        faultWeight pP (univ.filter fun i => (x i).2 = true) =
      ∏ i : V, siteWeight (pE i) (pP i) (x i) := by
  rw [faultWeight_eq_prod_bool, faultWeight_eq_prod_bool, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp [siteWeight]

private theorem sum_finset_prod_eq_pi_nonunif (f : Finset V → Finset V → ℝ) :
    ∑ q : Finset V × Finset V, f q.1 q.2 =
      ∑ x : V → Bool × Bool,
        f (univ.filter fun i => (x i).1 = true) (univ.filter fun i => (x i).2 = true) := by
  refine sum_nbij'
    (fun q i => (decide (i ∈ q.1), decide (i ∈ q.2)))
    (fun x => (univ.filter fun i => (x i).1 = true, univ.filter fun i => (x i).2 = true))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun q _ => by congr 1 <;> (ext i; simp))
    (fun x _ => by funext i; apply Prod.ext <;> simp)
    (fun q _ => by congr 1 <;> (ext i; simp))

/-- **Master non-uniform 3-state Chernoff–Hoeffding cluster bound**:
for any finite cluster `C : Finset V`, arbitrary per-site erasure rates `pE : V → ℝ` (`∈ [0, 1]`),
arbitrary per-site Pauli error rates `pP : V → ℝ` (`∈ [0, 1]`), and any scalar tilt `u ≥ 1`,
`Pr[|C| ≤ |C ∩ E| + 2 * |(C \ E) ∩ F|] ≤ ∏ i ∈ C, (pE i + (1 - pE i) * (pP i * u + (1 - pP i)/u))`.
-/
theorem sum_erasurePauli_halfFaulty_tilt_le (C : Finset V) {pE pP : V → ℝ}
    (hpE0 : ∀ i, 0 ≤ pE i) (hpE1 : ∀ i, pE i ≤ 1)
    (hpP0 : ∀ i, 0 ≤ pP i) (hpP1 : ∀ i, pP i ≤ 1) {u : ℝ} (hu : 1 ≤ u) :
    ∑ q : Finset V × Finset V with
        C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card,
        faultWeight pE q.1 * faultWeight pP q.2 ≤
      ∏ i ∈ C, (pE i + (1 - pE i) * (pP i * u + (1 - pP i) / u)) := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hstep1 :
      (∑ q : Finset V × Finset V with
          C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card,
          faultWeight pE q.1 * faultWeight pP q.2) ≤
        ∑ x : V → Bool × Bool,
          (∏ i : V, siteWeight (pE i) (pP i) (x i)) * ∏ i ∈ C, siteTilt u (x i) := by
    rw [sum_filter, sum_finset_prod_eq_pi_nonunif (f := fun E F =>
      if C.card ≤ (C ∩ E).card + 2 * ((C \ E) ∩ F).card then
        faultWeight pE E * faultWeight pP F
      else 0)]
    refine sum_le_sum fun x _ => ?_
    set E : Finset V := univ.filter fun i => (x i).1 = true
    set F : Finset V := univ.filter fun i => (x i).2 = true
    have hfw : faultWeight pE E * faultWeight pP F = ∏ i : V, siteWeight (pE i) (pP i) (x i) :=
      faultWeight_mul_eq_prod_siteWeight pE pP x
    have hfw_nonneg : 0 ≤ ∏ i : V, siteWeight (pE i) (pP i) (x i) := by
      rw [← hfw]
      exact mul_nonneg (faultWeight_nonneg hpE0 hpE1 E) (faultWeight_nonneg hpP0 hpP1 F)
    have htilt_nonneg : 0 ≤ ∏ i ∈ C, siteTilt u (x i) :=
      prod_nonneg fun i _ => by unfold siteTilt; split_ifs <;> positivity
    split_ifs with hC
    · rw [hfw]
      suffices hge1 : 1 ≤ ∏ i ∈ C, siteTilt u (x i) by
        calc (∏ i : V, siteWeight (pE i) (pP i) (x i))
            = (∏ i : V, siteWeight (pE i) (pP i) (x i)) * 1 := (mul_one _).symm
          _ ≤ (∏ i : V, siteWeight (pE i) (pP i) (x i)) * ∏ i ∈ C, siteTilt u (x i) :=
              mul_le_mul_of_nonneg_left hge1 hfw_nonneg
      have h1 : ∀ i ∈ C, siteTilt u (x i) =
          u ^ (if i ∈ E then (0 : ℤ) else if i ∈ F then 1 else -1) := fun i _ => by
        unfold siteTilt
        by_cases hE : (x i).1 = true
        · have hiE : i ∈ E := mem_filter.mpr ⟨mem_univ i, hE⟩
          simp [hE, hiE]
        · have hiE : i ∉ E := by simp [E, hE]
          by_cases hF : (x i).2 = true
          · have hiF : i ∈ F := mem_filter.mpr ⟨mem_univ i, hF⟩
            simp [hE, hF, hiE, hiF]
          · have hiF : i ∉ F := by simp [F, hF]
            simp [hE, hF, hiE, hiF]
      have hprod_zpow : ∀ (S : Finset V) (g : V → ℤ), ∏ i ∈ S, u ^ g i = u ^ (∑ i ∈ S, g i) := by
        intro S g
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ hu_pos.ne']
      rw [prod_congr rfl h1, hprod_zpow]
      have hA : ∑ i ∈ C, (if i ∈ E then (0 : ℤ) else if i ∈ F then 1 else 0) =
          (((C \ E) ∩ F).card : ℤ) := by
        have hEq : (C.filter fun i => i ∈ (C \ E) ∩ F) = (C \ E) ∩ F := by
          ext i; simp only [mem_filter, mem_inter, mem_sdiff]; tauto
        rw [← hEq, card_filter, Nat.cast_sum]
        refine sum_congr rfl fun i hi => ?_
        by_cases hiE : i ∈ E <;> by_cases hiF : i ∈ F <;> simp [hi, hiE, hiF]
      have hB : ∑ i ∈ C, (if i ∈ E then (0 : ℤ) else if i ∈ F then 0 else 1) =
          (((C \ E) \ F).card : ℤ) := by
        have hEq : (C.filter fun i => i ∈ (C \ E) \ F) = (C \ E) \ F := by
          ext i; simp only [mem_filter, mem_sdiff]; tauto
        rw [← hEq, card_filter, Nat.cast_sum]
        refine sum_congr rfl fun i hi => ?_
        by_cases hiE : i ∈ E <;> by_cases hiF : i ∈ F <;> simp [hi, hiE, hiF]
      have hsum_exp : (∑ i ∈ C, if i ∈ E then (0 : ℤ) else if i ∈ F then 1 else -1) =
          (((C \ E) ∩ F).card : ℤ) - (((C \ E) \ F).card : ℤ) := by
        rw [← hA, ← hB, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hsum_exp]
      have hdecomp : C.card = (C ∩ E).card + ((C \ E) ∩ F).card + ((C \ E) \ F).card := by
        have ha := card_inter_add_card_sdiff C E
        have hb := card_inter_add_card_sdiff (C \ E) F
        omega
      exact one_le_zpow₀ hu (by omega)
    · exact mul_nonneg hfw_nonneg htilt_nonneg
  have hstep2 :
      (∑ x : V → Bool × Bool,
          (∏ i : V, siteWeight (pE i) (pP i) (x i)) * ∏ i ∈ C, siteTilt u (x i)) =
        ∏ i ∈ C, (pE i + (1 - pE i) * (pP i * u + (1 - pP i) / u)) := by
    have hrew : ∀ x : V → Bool × Bool,
        (∏ i : V, siteWeight (pE i) (pP i) (x i)) * ∏ i ∈ C, siteTilt u (x i) =
          ∏ i : V, siteWeight (pE i) (pP i) (x i) * (if i ∈ C then siteTilt u (x i) else 1) :=
      fun x => by
        rw [prod_mul_distrib, prod_ite, prod_const_one, mul_one]
        congr 1
        refine prod_congr ?_ fun _ _ => rfl
        ext i; simp
    simp_rw [hrew]
    rw [← Fintype.prod_sum
      (fun i c => siteWeight (pE i) (pP i) c * (if i ∈ C then siteTilt u c else 1))]
    have hfac : ∀ i : V,
        (∑ c : Bool × Bool, siteWeight (pE i) (pP i) c * (if i ∈ C then siteTilt u c else 1)) =
          if i ∈ C then pE i + (1 - pE i) * (pP i * u + (1 - pP i) / u) else 1 := fun i => by
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]
        exact sum_siteWeight_mul_tilt (pE i) (pP i) hu_pos
      · simp only [hi, ↓reduceIte, mul_one]
        exact sum_siteWeight (pE i) (pP i)
    simp_rw [hfac]
    rw [prod_ite, prod_const_one, mul_one]
    refine prod_congr ?_ fun _ _ => rfl
    ext i; simp
  exact hstep1.trans_eq hstep2

/-- **Dominated non-uniform 3-state Chernoff–Hoeffding cluster tail**:
if `0 ≤ pE i ≤ pE_max ≤ 1` and `0 ≤ pP i ≤ pP_max ≤ 1 / 2` (`0 ≤ pP_max`) for
every `i : V`, then
`Pr[|C| ≤ |C ∩ E| + 2 * |(C \ E) ∩ F|] ≤ erasurePauliChernoffRate pE_max pP_max ^ C.card`. -/
theorem sum_erasurePauli_halfFaulty_nonuniform_le (C : Finset V) {pE pP : V → ℝ}
    {pE_max pP_max : ℝ}
    (hpE0 : ∀ i, 0 ≤ pE i) (hpE_le : ∀ i, pE i ≤ pE_max) (hpE1 : pE_max ≤ 1)
    (hpP0 : ∀ i, 0 ≤ pP i) (hpP_le : ∀ i, pP i ≤ pP_max) (hpP_max0 : 0 ≤ pP_max)
    (hpP2 : pP_max ≤ 1 / 2) :
    ∑ q : Finset V × Finset V with
        C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card,
        faultWeight pE q.1 * faultWeight pP q.2 ≤
      erasurePauliChernoffRate pE_max pP_max ^ C.card := by
  have hpE_i1 : ∀ i, pE i ≤ 1 := fun i => (hpE_le i).trans hpE1
  have hpP_i1 : ∀ i, pP i ≤ 1 := fun i => (hpP_le i).trans (by linarith)
  rcases eq_or_lt_of_le hpP_max0 with rfl | hpP_pos
  · rw [erasurePauliChernoffRate_zero_right]
    have hpP_eq0 : pP = fun _ => 0 := funext fun i => le_antisymm (hpP_le i) (hpP0 i)
    subst hpP_eq0
    have hzero : ∀ F : Finset V, F ≠ ∅ → faultWeight (fun _ => (0 : ℝ)) F = 0 := fun F hF => by
      rw [faultWeight_eq_pow]
      exact mul_eq_zero_of_left (zero_pow (card_ne_zero.mpr (ne_empty_iff_nonempty.mp hF))) _
    have hfilt_eq :
        (∑ q : Finset V × Finset V with
            C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card,
            faultWeight pE q.1 * faultWeight (fun _ => (0 : ℝ)) q.2) =
          ∑ E : Finset V with C ⊆ E, faultWeight pE E := by
      rw [sum_filter, Fintype.sum_prod_type]
      have hinner : ∀ E : Finset V,
          (∑ F : Finset V,
            if C.card ≤ (C ∩ E).card + 2 * ((C \ E) ∩ F).card then
              faultWeight pE E * faultWeight (fun _ => (0 : ℝ)) F
            else 0) = if C ⊆ E then faultWeight pE E else 0 := fun E => by
        rw [Finset.sum_eq_single (∅ : Finset V)]
        · have h0 : faultWeight (fun _ => (0 : ℝ)) (∅ : Finset V) = 1 := by
            rw [faultWeight_eq_pow]; simp
          have hiff : C.card ≤ (C ∩ E).card + 2 * ((C \ E) ∩ ∅).card ↔ C ⊆ E := by
            simp only [inter_empty, card_empty, mul_zero, add_zero]
            exact ⟨fun hle => (eq_of_subset_of_card_le inter_subset_left hle) ▸ inter_subset_right,
              fun hCE => by rw [inter_eq_left.mpr hCE]⟩
          rw [h0, mul_one, if_congr hiff rfl rfl]
        · intro F _ hF
          split_ifs
          · rw [hzero F hF, mul_zero]
          · rfl
        · intro h; exact absurd (mem_univ _) h
      simp_rw [hinner]
      rw [sum_filter]
    rw [hfilt_eq]
    have hls := (isLocalStochastic_faultWeight hpE0 hpE_i1).sum_superset_le C
    calc ∑ E : Finset V with C ⊆ E, faultWeight pE E
        ≤ ∏ i ∈ C, pE i := hls
      _ ≤ ∏ _i ∈ C, pE_max := prod_le_prod₀ (fun i _ => hpE0 i) (fun i _ => hpE_le i)
      _ = pE_max ^ C.card := prod_const _
  · have h1pP : 0 < 1 - pP_max := by linarith
    set u : ℝ := Real.sqrt ((1 - pP_max) / pP_max)
    have hu_ge1 : 1 ≤ u := by
      dsimp only [u]
      have hge1 : 1 ≤ (1 - pP_max) / pP_max := by rw [one_le_div hpP_pos]; linarith
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt ((1 - pP_max) / pP_max) := Real.sqrt_le_sqrt hge1
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
    have hu_sq : u ^ 2 = (1 - pP_max) / pP_max := Real.sq_sqrt (by positivity)
    have hopt : pP_max * u + (1 - pP_max) / u = Real.sqrt (4 * pP_max * (1 - pP_max)) := by
      have h1 : pP_max * u + (1 - pP_max) / u = 2 * pP_max * u := by
        field_simp [hu_pos.ne']
        have : pP_max * u ^ 2 = 1 - pP_max := by
          rw [hu_sq]; field_simp [hpP_pos.ne']
        linarith
      rw [h1]
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      calc 4 * pP_max * (1 - pP_max)
          = 4 * pP_max ^ 2 * ((1 - pP_max) / pP_max) := by field_simp [hpP_pos.ne']
        _ = 4 * pP_max ^ 2 * u ^ 2 := by rw [hu_sq]
        _ = (2 * pP_max * u) ^ 2 := by ring
    have hsqrt_le1 : Real.sqrt (4 * pP_max * (1 - pP_max)) ≤ 1 := by
      have hle : 4 * pP_max * (1 - pP_max) ≤ 1 := by nlinarith [sq_nonneg (2 * pP_max - 1)]
      simpa using Real.sqrt_le_sqrt hle
    have hfactor_le : ∀ i ∈ C,
        pE i + (1 - pE i) * (pP i * u + (1 - pP i) / u) ≤
          erasurePauliChernoffRate pE_max pP_max := fun i _ => by
      have hmono_p : pP i * u + (1 - pP i) / u ≤ pP_max * u + (1 - pP_max) / u := by
        have hdiff : (pP_max * u + (1 - pP_max) / u) - (pP i * u + (1 - pP i) / u) =
            (pP_max - pP i) * (u - 1 / u) := by ring
        have hu_sub : 0 ≤ u - 1 / u := by
          have : 1 / u ≤ 1 := (div_le_one hu_pos).mpr hu_ge1
          linarith
        have hnn : 0 ≤ (pP_max - pP i) * (u - 1 / u) :=
          mul_nonneg (sub_nonneg.mpr (hpP_le i)) hu_sub
        linarith
      have hstepA : pE i + (1 - pE i) * (pP i * u + (1 - pP i) / u) ≤
          pE i + (1 - pE i) * Real.sqrt (4 * pP_max * (1 - pP_max)) := by
        rw [← hopt]
        linarith [mul_le_mul_of_nonneg_left hmono_p (sub_nonneg.mpr (hpE_i1 i))]
      have hstepB : pE i + (1 - pE i) * Real.sqrt (4 * pP_max * (1 - pP_max)) ≤
          erasurePauliChernoffRate pE_max pP_max := by
        unfold erasurePauliChernoffRate
        have hdiff : (pE_max + (1 - pE_max) * Real.sqrt (4 * pP_max * (1 - pP_max))) -
            (pE i + (1 - pE i) * Real.sqrt (4 * pP_max * (1 - pP_max))) =
            (pE_max - pE i) * (1 - Real.sqrt (4 * pP_max * (1 - pP_max))) := by ring
        have hnn : 0 ≤ (pE_max - pE i) * (1 - Real.sqrt (4 * pP_max * (1 - pP_max))) :=
          mul_nonneg (sub_nonneg.mpr (hpE_le i)) (sub_nonneg.mpr hsqrt_le1)
        linarith
      exact hstepA.trans hstepB
    have hfactor_nonneg : ∀ i ∈ C, 0 ≤ pE i + (1 - pE i) * (pP i * u + (1 - pP i) / u) :=
      fun i _ => by
        have h1 := hpE0 i
        have h2 : 0 ≤ 1 - pE i := sub_nonneg.mpr (hpE_i1 i)
        have h3 := hpP0 i
        have h4 : 0 ≤ 1 - pP i := sub_nonneg.mpr (hpP_i1 i)
        positivity
    refine (sum_erasurePauli_halfFaulty_tilt_le C hpE0 hpE_i1 hpP0 hpP_i1 hu_ge1).trans ?_
    calc ∏ i ∈ C, (pE i + (1 - pE i) * (pP i * u + (1 - pP i) / u))
        ≤ ∏ _i ∈ C, erasurePauliChernoffRate pE_max pP_max :=
          prod_le_prod₀ hfactor_nonneg hfactor_le
      _ = erasurePauliChernoffRate pE_max pP_max ^ C.card := prod_const _

/-- Pure non-uniform Pauli cluster tail (`pE ≡ 0`):
if `0 ≤ p i ≤ p_max ≤ 1 / 2` (`0 ≤ p_max`) for every `i : V`, then
`Pr[|C| ≤ 2 * |C ∩ Φ|] ≤ (√(4 p_max (1 - p_max))) ^ |C|`. -/
theorem sum_pauli_halfFaulty_nonuniform_le (C : Finset V) {p : V → ℝ} {p_max : ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp_le : ∀ i, p i ≤ p_max) (hp_max0 : 0 ≤ p_max)
    (hp2 : p_max ≤ 1 / 2) :
    ∑ Φ : Finset V with C.card ≤ 2 * (C ∩ Φ).card, faultWeight p Φ ≤
      Real.sqrt (4 * p_max * (1 - p_max)) ^ C.card := by
  have h := sum_erasurePauli_halfFaulty_nonuniform_le C (pE := fun _ => 0) (pP := p)
    (pE_max := 0) (pP_max := p_max) (fun _ => le_rfl) (fun _ => le_rfl) zero_le_one
    hp0 hp_le hp_max0 hp2
  rw [erasurePauliChernoffRate_zero_left] at h
  have hrew : (∑ q : Finset V × Finset V with
        C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card,
        faultWeight (fun _ => (0 : ℝ)) q.1 * faultWeight p q.2) =
      ∑ Φ : Finset V with C.card ≤ 2 * (C ∩ Φ).card, faultWeight p Φ := by
    rw [sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single (∅ : Finset V)]
    · have h0 : faultWeight (fun _ => (0 : ℝ)) (∅ : Finset V) = 1 := by
        rw [faultWeight_eq_pow]; simp
      simp only [inter_empty, card_empty, zero_add, sdiff_empty, h0, one_mul, ← sum_filter]
    · intro E _ hE
      have hzero : faultWeight (fun _ => (0 : ℝ)) E = 0 := by
        rw [faultWeight_eq_pow]
        exact mul_eq_zero_of_left (zero_pow (card_ne_zero.mpr (ne_empty_iff_nonempty.mp hE))) _
      simp [hzero]
    · intro hnot; exact absurd (mem_univ _) hnot
  rwa [← hrew]

end NonuniformChernoff

end SpacetimeDKP

/-! ### Part 2: Non-uniform sharp graph percolation and decoder bounds -/

section NonuniformGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- **Non-uniform sharp Dumer–Kovalev–Pryadko graph percolation bound**:
on any finite graph `G` of max degree `≤ z` (`z ≥ 3`), under independent per-site erasures
`pE i ≤ pE_max ≤ 1` and Pauli errors `pP i ≤ pP_max ≤ 1 / 2` below `dkpRate z pE_max pP_max < 1`,
`Pr[∃ C conn, |C| ≥ d, |C| ≤ |C ∩ E| + 2 |(C \ E) ∩ F|] ≤ |V| / ((z - 2) (1 - ρ)) * ρ ^ d`. -/
theorem SimpleGraph.prob_exists_erasureHalfFaulty_nonuniform_le_dkp (G : SimpleGraph V)
    [DecidableRel G.Adj] {z d : ℕ} (hz : 3 ≤ z) (hΔ : ∀ v, (G.neighborFinset v).card ≤ z)
    {pE pP : V → ℝ} {pE_max pP_max : ℝ}
    (hpE0 : ∀ i, 0 ≤ pE i) (hpE_le : ∀ i, pE i ≤ pE_max) (hpE_max0 : 0 ≤ pE_max)
    (hpE1 : pE_max ≤ 1)
    (hpP0 : ∀ i, 0 ≤ pP i) (hpP_le : ∀ i, pP i ≤ pP_max) (hpP_max0 : 0 ≤ pP_max)
    (hpP2 : pP_max ≤ 1 / 2) (hr : dkpRate z pE_max pP_max < 1) :
    ∑ q : Finset V × Finset V with
        ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
          C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card,
        faultWeight pE q.1 * faultWeight pP q.2 ≤
      (Fintype.card V : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE_max pP_max)) *
        dkpRate z pE_max pP_max ^ d := by
  have hpE_i1 : ∀ i, pE i ≤ 1 := fun i => (hpE_le i).trans hpE1
  have hpP_i1 : ∀ i, pP i ≤ 1 := fun i => (hpP_le i).trans (by linarith)
  have hw0 : ∀ q : Finset V × Finset V, 0 ≤ faultWeight pE q.1 * faultWeight pP q.2 := fun q =>
    mul_nonneg (faultWeight_nonneg hpE0 hpE_i1 q.1) (faultWeight_nonneg hpP0 hpP_i1 q.2)
  let 𝒞 : Finset (Finset V) := univ.filter fun C : Finset V => d ≤ C.card ∧ G.IsConnectedFinset C
  have hsub : (univ.filter fun q : Finset V × Finset V =>
        ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
          C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card) ⊆
      𝒞.biUnion fun C => univ.filter fun q : Finset V × Finset V =>
        C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card := by
    intro q hq
    obtain ⟨C, hdC, hconn, hhalf⟩ := (mem_filter.mp hq).2
    exact mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨mem_univ _, hdC, hconn⟩,
      mem_filter.mpr ⟨mem_univ _, hhalf⟩⟩
  have hr_nonneg : 0 ≤ dkpRate z pE_max pP_max := dkpRate_nonneg hz hpE_max0 hpE1
  have hz2_pos : (0 : ℝ) < ((z - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < z - 2 by omega)
  have h1r_pos : 0 < 1 - dkpRate z pE_max pP_max := sub_pos.2 hr
  have hch_nonneg : 0 ≤ erasurePauliChernoffRate pE_max pP_max :=
    erasurePauliChernoffRate_nonneg hpE_max0 hpE1
  have hfib : (∑ C ∈ 𝒞, erasurePauliChernoffRate pE_max pP_max ^ C.card) =
      ∑ s ∈ Icc d (Fintype.card V),
        (#(𝒞.filter fun C => C.card = s) : ℝ) * erasurePauliChernoffRate pE_max pP_max ^ s := by
    rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc d (Fintype.card V))
      (fun C hC => mem_Icc.mpr ⟨(mem_filter.mp hC).2.1, card_le_univ C⟩)]
    refine sum_congr rfl fun s _ => ?_
    calc ∑ C ∈ 𝒞.filter (fun C => C.card = s), erasurePauliChernoffRate pE_max pP_max ^ C.card
        = ∑ _C ∈ 𝒞.filter (fun C => C.card = s), erasurePauliChernoffRate pE_max pP_max ^ s :=
          sum_congr rfl fun C hC => by rw [(mem_filter.mp hC).2]
      _ = (#(𝒞.filter fun C => C.card = s) : ℝ) * erasurePauliChernoffRate pE_max pP_max ^ s := by
          rw [sum_const, nsmul_eq_mul]
  have hcount : ∀ s ∈ Icc d (Fintype.card V),
      (#(𝒞.filter fun C => C.card = s) : ℝ) * erasurePauliChernoffRate pE_max pP_max ^ s ≤
        ((Fintype.card V : ℝ) / ((z - 2 : ℕ) : ℝ)) * dkpRate z pE_max pP_max ^ s := by
    intro s hs
    have hfilt : 𝒞.filter (fun C => C.card = s) =
        univ.filter (fun C : Finset V => C.card = s ∧ G.IsConnectedFinset C) := by
      ext C
      simp only [𝒞, mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1 ▸ (mem_Icc.mp hs).1, h.2⟩, h.1⟩⟩
    rw [hfilt]
    have hcard' := G.card_connectedFinset_le_fglK_div hz hΔ s
    calc (#(univ.filter fun C : Finset V => C.card = s ∧ G.IsConnectedFinset C) : ℝ) *
            erasurePauliChernoffRate pE_max pP_max ^ s
          ≤ ((Fintype.card V : ℝ) / ((z - 2 : ℕ) : ℝ)) * SimpleGraph.fglK z ^ s *
              erasurePauliChernoffRate pE_max pP_max ^ s :=
            mul_le_mul_of_nonneg_right hcard' (pow_nonneg hch_nonneg s)
        _ = ((Fintype.card V : ℝ) / ((z - 2 : ℕ) : ℝ)) * dkpRate z pE_max pP_max ^ s := by
            unfold dkpRate; rw [mul_assoc, ← mul_pow]
  have hgeom : ∑ s ∈ Icc d (Fintype.card V), dkpRate z pE_max pP_max ^ s ≤
      dkpRate z pE_max pP_max ^ d / (1 - dkpRate z pE_max pP_max) := by
    by_cases hdN : d ≤ Fintype.card V
    · have hEq : ∑ s ∈ Icc d (Fintype.card V), dkpRate z pE_max pP_max ^ s =
          dkpRate z pE_max pP_max ^ d *
            ∑ k ∈ range (Fintype.card V - d + 1), dkpRate z pE_max pP_max ^ k := by
        rw [mul_sum]
        refine sum_nbij' (fun s => s - d) (fun k => k + d)
          (fun s hs => mem_range.mpr (by have := mem_Icc.mp hs; omega))
          (fun k hk => mem_Icc.mpr (by have := mem_range.mp hk; omega))
          (fun s hs => by have := mem_Icc.mp hs; omega)
          (fun k _ => by omega)
          (fun s hs => by
            rw [← pow_add]
            congr 1
            have := mem_Icc.mp hs
            omega)
      rw [hEq, geom_sum_eq hr.ne]
      have hsub_le : (dkpRate z pE_max pP_max ^ (Fintype.card V - d + 1) - 1) /
            (dkpRate z pE_max pP_max - 1) ≤ 1 / (1 - dkpRate z pE_max pP_max) := by
        rw [show (dkpRate z pE_max pP_max ^ (Fintype.card V - d + 1) - 1) /
              (dkpRate z pE_max pP_max - 1) =
            (1 - dkpRate z pE_max pP_max ^ (Fintype.card V - d + 1)) /
              (1 - dkpRate z pE_max pP_max) by
          have : dkpRate z pE_max pP_max - 1 = -(1 - dkpRate z pE_max pP_max) := by ring
          rw [this, div_neg, ← neg_div]; ring]
        exact div_le_div_of_nonneg_right
          (sub_le_self 1 (pow_nonneg hr_nonneg _)) h1r_pos.le
      calc dkpRate z pE_max pP_max ^ d *
              ((dkpRate z pE_max pP_max ^ (Fintype.card V - d + 1) - 1) /
                (dkpRate z pE_max pP_max - 1))
          ≤ dkpRate z pE_max pP_max ^ d * (1 / (1 - dkpRate z pE_max pP_max)) :=
            mul_le_mul_of_nonneg_left hsub_le (pow_nonneg hr_nonneg d)
        _ = dkpRate z pE_max pP_max ^ d / (1 - dkpRate z pE_max pP_max) := by ring
    · have hempty : Icc d (Fintype.card V) = ∅ := Icc_eq_empty hdN
      rw [hempty, sum_empty]
      exact div_nonneg (pow_nonneg hr_nonneg d) h1r_pos.le
  calc ∑ q : Finset V × Finset V with
          ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
            C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card,
          faultWeight pE q.1 * faultWeight pP q.2
      ≤ ∑ q ∈ 𝒞.biUnion (fun C => univ.filter fun q : Finset V × Finset V =>
            C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card),
          faultWeight pE q.1 * faultWeight pP q.2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hw0 q
    _ ≤ ∑ C ∈ 𝒞, ∑ q : Finset V × Finset V with
            C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card,
          faultWeight pE q.1 * faultWeight pP q.2 :=
        sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ ∑ C ∈ 𝒞, erasurePauliChernoffRate pE_max pP_max ^ C.card :=
        sum_le_sum fun C _ => SpacetimeDKP.sum_erasurePauli_halfFaulty_nonuniform_le C
          hpE0 hpE_le hpE1 hpP0 hpP_le hpP_max0 hpP2
    _ = ∑ s ∈ Icc d (Fintype.card V),
          (#(𝒞.filter fun C => C.card = s) : ℝ) * erasurePauliChernoffRate pE_max pP_max ^ s :=
        hfib
    _ ≤ ∑ s ∈ Icc d (Fintype.card V),
          ((Fintype.card V : ℝ) / ((z - 2 : ℕ) : ℝ)) * dkpRate z pE_max pP_max ^ s :=
        sum_le_sum hcount
    _ = ((Fintype.card V : ℝ) / ((z - 2 : ℕ) : ℝ)) *
          ∑ s ∈ Icc d (Fintype.card V), dkpRate z pE_max pP_max ^ s := (mul_sum _ _ _).symm
    _ ≤ ((Fintype.card V : ℝ) / ((z - 2 : ℕ) : ℝ)) *
          (dkpRate z pE_max pP_max ^ d / (1 - dkpRate z pE_max pP_max)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (Fintype.card V : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE_max pP_max)) *
          dkpRate z pE_max pP_max ^ d := by
        rw [div_mul_div_comm, mul_div_right_comm]

open scoped Classical in
/-- **Non-uniform sharp Kovalev–Pryadko graph percolation bound**:
on any finite graph `G` of max degree `≤ z` (`z ≥ 3`), under independent per-site Pauli errors
`0 ≤ p i ≤ p_max ≤ 1 / 2` (`0 ≤ p_max`) below `kpPauliRate z p_max < 1`,
`Pr[∃ C conn, |C| ≥ d, |C| ≤ 2 |C ∩ Φ|]` is at most
`|V| / ((z - 2) (1 - kpPauliRate z p_max)) * kpPauliRate z p_max ^ d`. -/
theorem SimpleGraph.prob_exists_halfFaulty_nonuniform_le_kp (G : SimpleGraph V)
    [DecidableRel G.Adj] {z d : ℕ} (hz : 3 ≤ z) (hΔ : ∀ v, (G.neighborFinset v).card ≤ z)
    {p : V → ℝ} {p_max : ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp_le : ∀ i, p i ≤ p_max) (hp_max0 : 0 ≤ p_max)
    (hp2 : p_max ≤ 1 / 2) (hr : kpPauliRate z p_max < 1) :
    ∑ Φ : Finset V with
        ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ 2 * (C ∩ Φ).card,
        faultWeight p Φ ≤
      (Fintype.card V : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - kpPauliRate z p_max)) *
        kpPauliRate z p_max ^ d := by
  have hdkp := G.prob_exists_erasureHalfFaulty_nonuniform_le_dkp (d := d) hz hΔ
    (pE := fun _ => 0) (pP := p) (pE_max := 0) (pP_max := p_max)
    (fun _ => le_rfl) (fun _ => le_rfl) le_rfl zero_le_one
    hp0 hp_le hp_max0 hp2 (by rwa [dkpRate_zero_left])
  rw [dkpRate_zero_left] at hdkp
  have hrew : (∑ q : Finset V × Finset V with
        ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
          C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card,
        faultWeight (fun _ => (0 : ℝ)) q.1 * faultWeight p q.2) =
      ∑ Φ : Finset V with
        ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ 2 * (C ∩ Φ).card,
        faultWeight p Φ := by
    rw [sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single (∅ : Finset V)]
    · have h0 : faultWeight (fun _ => (0 : ℝ)) (∅ : Finset V) = 1 := by
        rw [faultWeight_eq_pow]; simp
      simp only [inter_empty, card_empty, zero_add, sdiff_empty, h0, one_mul, ← sum_filter]
    · intro E _ hE
      have hzero : faultWeight (fun _ => (0 : ℝ)) E = 0 := by
        rw [faultWeight_eq_pow]
        exact mul_eq_zero_of_left (zero_pow (card_ne_zero.mpr (ne_empty_iff_nonempty.mp hE))) _
      simp [hzero]
    · intro hnot; exact absurd (mem_univ _) hnot
  rwa [← hrew]

end NonuniformGraph

section NonuniformDecoders

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable {P : DistProblem Con Obs ι}

open scoped Classical in
theorem Decoder.IsClusterHalving.prob_logicalFail_nonuniform_le_kp {dec : Decoder P}
    (hdec : dec.IsClusterHalving) {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {p : ι → ℝ} {p_max : ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp_le : ∀ i, p i ≤ p_max) (hp_max0 : 0 ≤ p_max)
    (hp2 : p_max ≤ 1 / 2) (hr : kpPauliRate z p_max < 1) :
    ∑ Φ : Finset ι with
        P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0,
        faultWeight p Φ ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - kpPauliRate z p_max)) *
        kpPauliRate z p_max ^ d := by
  have hp1 : ∀ i, p i ≤ 1 := fun i => (hp_le i).trans (by linarith)
  have hsub : (univ.filter fun Φ : Finset ι =>
        P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) ⊆
      univ.filter fun Φ : Finset ι =>
        ∃ C : Finset ι, d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧
          C.card ≤ 2 * (C ∩ Φ).card := by
    intro Φ hΦ
    obtain ⟨C, hdC, hconn, hhalf⟩ :=
      hdec.exists_halfFaulty_cluster_of_fail hd (mem_filter.mp hΦ).2
    rw [F2.support_indicator] at hhalf
    exact mem_filter.mpr ⟨mem_univ _, C, hdC, hconn, hhalf⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub fun Φ _ _ => faultWeight_nonneg hp0 hp1 Φ).trans
    (P.adjGraph.prob_exists_halfFaulty_nonuniform_le_kp hz hΔ hp0 hp_le hp_max0 hp2 hr)

open scoped Classical in
theorem Decoder.IsML.prob_logicalFail_nonuniform_le_kp {dec : Decoder P} {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {p : ι → ℝ} {p_max : ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp_le : ∀ i, p i ≤ p_max) (hp_max0 : 0 ≤ p_max)
    (hp2 : p_max ≤ 1 / 2) (hr : kpPauliRate z p_max < 1)
    (hml : dec.IsML (faultWeight p)) :
    ∑ Φ : Finset ι with
        P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0,
        faultWeight p Φ ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - kpPauliRate z p_max)) *
        kpPauliRate z p_max ^ d :=
  (hml.prob_logicalFail_le (P.isMinWeight_minWeightDecoder).1).trans
    ((P.isMinWeight_minWeightDecoder).isClusterHalving.prob_logicalFail_nonuniform_le_kp
      hz hΔ hd hp0 hp_le hp_max0 hp2 hr)

open scoped Classical in
theorem ErasureDecoder.IsClusterHalving.prob_erasurePauliFail_nonuniform_le_dkp
    {dec : ErasureDecoder P} (hdec : dec.IsClusterHalving) {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {pE pP : ι → ℝ} {pE_max pP_max : ℝ}
    (hpE0 : ∀ i, 0 ≤ pE i) (hpE_le : ∀ i, pE i ≤ pE_max) (hpE_max0 : 0 ≤ pE_max)
    (hpE1 : pE_max ≤ 1)
    (hpP0 : ∀ i, 0 ≤ pP i) (hpP_le : ∀ i, pP i ≤ pP_max) (hpP_max0 : 0 ≤ pP_max)
    (hpP2 : pP_max ≤ 1 / 2) (hr : dkpRate z pE_max pP_max < 1) :
    ∑ q : Finset ι × Finset ι with
        P.L *ᵥ (F2.indicator q.2 + dec.decode q.1 (P.H *ᵥ F2.indicator q.2)) ≠ 0,
        faultWeight pE q.1 * faultWeight pP q.2 ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE_max pP_max)) *
        dkpRate z pE_max pP_max ^ d := by
  have hpE_i1 : ∀ i, pE i ≤ 1 := fun i => (hpE_le i).trans hpE1
  have hpP_i1 : ∀ i, pP i ≤ 1 := fun i => (hpP_le i).trans (by linarith)
  have hsub : (univ.filter fun q : Finset ι × Finset ι =>
        P.L *ᵥ (F2.indicator q.2 + dec.decode q.1 (P.H *ᵥ F2.indicator q.2)) ≠ 0) ⊆
      univ.filter fun q : Finset ι × Finset ι =>
        ∃ C : Finset ι, d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧
          C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card := by
    intro q hq
    have hcompat : F2.support (F2.indicator q.2) \ q.1 ⊆ q.2 := by
      rw [F2.support_indicator]
      exact sdiff_subset
    exact mem_filter.mpr ⟨mem_univ _,
      hdec.exists_erasureHalfFaulty_cluster_of_fail hd hcompat (mem_filter.mp hq).2⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
      mul_nonneg (faultWeight_nonneg hpE0 hpE_i1 q.1) (faultWeight_nonneg hpP0 hpP_i1 q.2)).trans
    (P.adjGraph.prob_exists_erasureHalfFaulty_nonuniform_le_dkp hz hΔ
      hpE0 hpE_le hpE_max0 hpE1 hpP0 hpP_le hpP_max0 hpP2 hr)

open scoped Classical in
theorem ErasureDecoder.IsML.prob_erasurePauliFail_nonuniform_le_dkp {dec : ErasureDecoder P}
    {z d : ℕ} (hz : 3 ≤ z) (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {pE pP : ι → ℝ} {pE_max pP_max : ℝ}
    (hpE0 : ∀ i, 0 ≤ pE i) (hpE_le : ∀ i, pE i ≤ pE_max) (hpE_max0 : 0 ≤ pE_max)
    (hpE1 : pE_max ≤ 1)
    (hpP0 : ∀ i, 0 ≤ pP i) (hpP_le : ∀ i, pP i ≤ pP_max) (hpP_max0 : 0 ≤ pP_max)
    (hpP2 : pP_max ≤ 1 / 2) (hr : dkpRate z pE_max pP_max < 1)
    (hml : dec.IsML (fun E Φ => faultWeight pE E * faultWeight pP Φ)) :
    ∑ q : Finset ι × Finset ι with
        P.L *ᵥ (F2.indicator q.2 + dec.decode q.1 (P.H *ᵥ F2.indicator q.2)) ≠ 0,
        faultWeight pE q.1 * faultWeight pP q.2 ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE_max pP_max)) *
        dkpRate z pE_max pP_max ^ d :=
  (hml.prob_erasurePauliFail_le (P.isMinWeight_minWeightErasureDecoder).1).trans
    ((P.isMinWeight_minWeightErasureDecoder).isClusterHalving
      |>.prob_erasurePauliFail_nonuniform_le_dkp hz hΔ hd
        hpE0 hpE_le hpE_max0 hpE1 hpP0 hpP_le hpP_max0 hpP2 hr)

end NonuniformDecoders

/-! ### Part 3: Sharp Kovalev–Pryadko `K6` & Full Dumer–Kovalev–Pryadko Spacetime Thresholds -/

namespace SpacetimeDKP

/-- Per-bit phenomenological error rate on `Bit Q C T`: data bits fail at rate `pD`,
syndrome measurements fail at rate `pS`. -/
def spacetimeBitRate {Q C : Type*} {T : ℕ} (pD pS : ℝ) : Bit Q C T → ℝ :=
  Sum.elim (fun _ => pD) (fun _ => pS)

/-- Per-bit heralded erasure rate on `Bit Q C T`: data bits are erased at rate `pE`,
while syndrome measurement bits have erasure rate `0` (not heralded-erased). -/
def spacetimeErasureRate {Q C : Type*} {T : ℕ} (pE : ℝ) : Bit Q C T → ℝ :=
  Sum.elim (fun _ => pE) (fun _ => 0)

/-- For every `r ≥ 1` and `c : ℕ`, the spacetime adjacency degree `(r + 1) * max c 2` is at
least `4 ≥ 3`, so the sharp Kovalev–Pryadko spacetime threshold strictly beats Gottesman's Peierls
threshold `(2 e Δ')⁻²`. -/
theorem peierlsThreshold_spacetime_lt_kpPauliThreshold {r c : ℕ} (hr1 : 1 ≤ r) :
    ConstantOverhead.peierlsThreshold ((r + 1) * max c 2) <
      kpPauliThreshold ((r + 1) * max c 2) :=
  peierlsThreshold_lt_kpPauliThreshold (by have : 2 ≤ max c 2 := le_max_right c 2; nlinarith)

section SpacetimeSingle

variable {Q C O : Type*} [Fintype Q] [Fintype C] [Fintype O] [DecidableEq Q] [DecidableEq C]

open scoped Classical in
/-- **Sharp Kovalev–Pryadko phenomenological faulty-syndrome threshold (`K6`, cluster-halving /
minimum-weight form)**:
for `T` noisy syndrome rounds followed by transversal readout on an `(r, c)`-LDPC problem `P`
(`1 ≤ r`, `P.DistGE d`, spacetime degree `Δ' = (r + 1) * max c 2 ≥ 4`), under independent data
flips (`pD`) and syndrome flips (`pS`) with `0 ≤ pD, pS ≤ 1 / 2` and
`kpPauliRate Δ' (max pD pS) < 1` (equivalently
`4 p_max (1 - p_max) < p₀² (1 - p₀)^{2(Δ' - 2)}` at `p₀ = (Δ' - 1)⁻¹`),
logical failure is at most
`|Bit Q C T| / ((Δ' - 2) (1 - kpPauliRate Δ' (max pD pS))) * kpPauliRate Δ' (max pD pS) ^ d`. -/
theorem spacetime_prob_logicalFail_le_kp (P : DistProblem C O Q) {T r c d : ℕ}
    {dec : Decoder (spacetime P T)} (hdec : dec.IsClusterHalving) (hr1 : 1 ≤ r)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    (hd : P.DistGE d) {pD pS : ℝ} (hpD0 : 0 ≤ pD) (hpS0 : 0 ≤ pS)
    (hpD2 : pD ≤ 1 / 2) (hpS2 : pS ≤ 1 / 2)
    (hr : kpPauliRate ((r + 1) * max c 2) (max pD pS) < 1) :
    ∑ Φ : Finset (Bit Q C T) with
        (spacetime P T).L *ᵥ
          (F2.indicator Φ + dec.decode ((spacetime P T).H *ᵥ F2.indicator Φ)) ≠ 0,
        faultWeight (spacetimeBitRate pD pS) Φ ≤
      (Fintype.card (Bit Q C T) : ℝ) /
          (((((r + 1) * max c 2) - 2 : ℕ) : ℝ) *
            (1 - kpPauliRate ((r + 1) * max c 2) (max pD pS))) *
        kpPauliRate ((r + 1) * max c 2) (max pD pS) ^ d := by
  have hz : 3 ≤ (r + 1) * max c 2 := by have : 2 ≤ max c 2 := le_max_right c 2; nlinarith
  have hΔ : ∀ v, ((spacetime P T).adjGraph.neighborFinset v).card ≤ (r + 1) * max c 2 := fun v => by
    simpa using (spacetime P T).degree_adjGraph_le (hammingNorm_stH_row_le hrow T)
      (hammingNorm_stH_col_le hcol T) v
  exact hdec.prob_logicalFail_nonuniform_le_kp hz hΔ (distGE_spacetime hd T)
    (fun b => by rcases b with _ | _ <;> [exact hpD0; exact hpS0])
    (fun b => by rcases b with _ | _ <;> [exact le_max_left pD pS; exact le_max_right pD pS])
    (le_max_of_le_left hpD0) (max_le hpD2 hpS2) hr

open scoped Classical in
/-- **Sharp Kovalev–Pryadko phenomenological faulty-syndrome threshold (`K6`, full spacetime ML
decoding)**. -/
theorem spacetime_prob_logicalFail_ml_le_kp (P : DistProblem C O Q) {T r c d : ℕ}
    {dec : Decoder (spacetime P T)} (hr1 : 1 ≤ r)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    (hd : P.DistGE d) {pD pS : ℝ} (hpD0 : 0 ≤ pD) (hpS0 : 0 ≤ pS)
    (hpD2 : pD ≤ 1 / 2) (hpS2 : pS ≤ 1 / 2)
    (hr : kpPauliRate ((r + 1) * max c 2) (max pD pS) < 1)
    (hml : dec.IsML (faultWeight (spacetimeBitRate pD pS))) :
    ∑ Φ : Finset (Bit Q C T) with
        (spacetime P T).L *ᵥ
          (F2.indicator Φ + dec.decode ((spacetime P T).H *ᵥ F2.indicator Φ)) ≠ 0,
        faultWeight (spacetimeBitRate pD pS) Φ ≤
      (Fintype.card (Bit Q C T) : ℝ) /
          (((((r + 1) * max c 2) - 2 : ℕ) : ℝ) *
            (1 - kpPauliRate ((r + 1) * max c 2) (max pD pS))) *
        kpPauliRate ((r + 1) * max c 2) (max pD pS) ^ d :=
  (hml.prob_logicalFail_le ((spacetime P T).isMinWeight_minWeightDecoder).1).trans
    (spacetime_prob_logicalFail_le_kp P
      ((spacetime P T).isMinWeight_minWeightDecoder).isClusterHalving
      hr1 hrow hcol hd hpD0 hpS0 hpD2 hpS2 hr)

open scoped Classical in
/-- **Full Dumer–Kovalev–Pryadko (PRL 115, 050502 / arXiv:1412.6172v1) spacetime threshold for
mixed heralded data erasures + data Pauli errors + faulty syndrome measurements (cluster-halving
/ minimum-weight form)**:
under independent heralded data erasures (`pE ∈ [0, 1]`, zero erasures on syndrome bits), data
errors (`pD`), and syndrome measurement errors (`pS`) with `0 ≤ pD, pS ≤ 1 / 2` and
`dkpRate ((r + 1) * max c 2) pE (max pD pS) < 1`, logical failure is at most
`|Bit Q C T| / ((Δ' - 2) (1 - dkpRate Δ' pE (max pD pS))) * dkpRate Δ' pE (max pD pS) ^ d`. -/
theorem spacetime_prob_erasurePauliFail_le_dkp (P : DistProblem C O Q) {T r c d : ℕ}
    {dec : ErasureDecoder (spacetime P T)} (hdec : dec.IsClusterHalving) (hr1 : 1 ≤ r)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    (hd : P.DistGE d) {pE pD pS : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1)
    (hpD0 : 0 ≤ pD) (hpS0 : 0 ≤ pS) (hpD2 : pD ≤ 1 / 2) (hpS2 : pS ≤ 1 / 2)
    (hr : dkpRate ((r + 1) * max c 2) pE (max pD pS) < 1) :
    ∑ q : Finset (Bit Q C T) × Finset (Bit Q C T) with
        (spacetime P T).L *ᵥ
          (F2.indicator q.2 + dec.decode q.1 ((spacetime P T).H *ᵥ F2.indicator q.2)) ≠ 0,
        faultWeight (spacetimeErasureRate pE) q.1 * faultWeight (spacetimeBitRate pD pS) q.2 ≤
      (Fintype.card (Bit Q C T) : ℝ) /
          (((((r + 1) * max c 2) - 2 : ℕ) : ℝ) *
            (1 - dkpRate ((r + 1) * max c 2) pE (max pD pS))) *
        dkpRate ((r + 1) * max c 2) pE (max pD pS) ^ d := by
  have hz : 3 ≤ (r + 1) * max c 2 := by have : 2 ≤ max c 2 := le_max_right c 2; nlinarith
  have hΔ : ∀ v, ((spacetime P T).adjGraph.neighborFinset v).card ≤ (r + 1) * max c 2 := fun v => by
    simpa using (spacetime P T).degree_adjGraph_le (hammingNorm_stH_row_le hrow T)
      (hammingNorm_stH_col_le hcol T) v
  exact hdec.prob_erasurePauliFail_nonuniform_le_dkp hz hΔ (distGE_spacetime hd T)
    (fun b => by rcases b with _ | _ <;> [exact hpE0; exact le_rfl])
    (fun b => by rcases b with _ | _ <;> [exact le_rfl; exact hpE0])
    hpE0 hpE1
    (fun b => by rcases b with _ | _ <;> [exact hpD0; exact hpS0])
    (fun b => by rcases b with _ | _ <;> [exact le_max_left pD pS; exact le_max_right pD pS])
    (le_max_of_le_left hpD0) (max_le hpD2 hpS2) hr

open scoped Classical in
/-- **Full Dumer–Kovalev–Pryadko spacetime threshold (full spacetime heralded-erasure ML
decoding)**. -/
theorem spacetime_prob_erasurePauliFail_ml_le_dkp (P : DistProblem C O Q) {T r c d : ℕ}
    {dec : ErasureDecoder (spacetime P T)} (hr1 : 1 ≤ r)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    (hd : P.DistGE d) {pE pD pS : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1)
    (hpD0 : 0 ≤ pD) (hpS0 : 0 ≤ pS) (hpD2 : pD ≤ 1 / 2) (hpS2 : pS ≤ 1 / 2)
    (hr : dkpRate ((r + 1) * max c 2) pE (max pD pS) < 1)
    (hml : dec.IsML (fun E Φ =>
      faultWeight (spacetimeErasureRate pE) E * faultWeight (spacetimeBitRate pD pS) Φ)) :
    ∑ q : Finset (Bit Q C T) × Finset (Bit Q C T) with
        (spacetime P T).L *ᵥ
          (F2.indicator q.2 + dec.decode q.1 ((spacetime P T).H *ᵥ F2.indicator q.2)) ≠ 0,
        faultWeight (spacetimeErasureRate pE) q.1 * faultWeight (spacetimeBitRate pD pS) q.2 ≤
      (Fintype.card (Bit Q C T) : ℝ) /
          (((((r + 1) * max c 2) - 2 : ℕ) : ℝ) *
            (1 - dkpRate ((r + 1) * max c 2) pE (max pD pS))) *
        dkpRate ((r + 1) * max c 2) pE (max pD pS) ^ d :=
  (hml.prob_erasurePauliFail_le ((spacetime P T).isMinWeight_minWeightErasureDecoder).1).trans
    (spacetime_prob_erasurePauliFail_le_dkp P
      ((spacetime P T).isMinWeight_minWeightErasureDecoder).isClusterHalving
      hr1 hrow hcol hd hpE0 hpE1 hpD0 hpS0 hpD2 hpS2 hr)

end SpacetimeSingle

/-! ### Part 4: Asymptotic polynomial-round superlogarithmic-distance convergence (`P_fail → 0`) -/

section Asymptotics

private theorem tendsto_poly_mul_pow_zero {n : ℕ → ℕ} {d : ℕ → ℕ} {C_B ρ : ℝ} {k : ℕ}
    (hn : ∀ m, 2 ≤ n m) (hd1 : ∀ m, 1 ≤ d m) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsuper : Filter.Tendsto (fun m => (d m : ℝ) / Real.log (n m : ℝ))
      Filter.atTop Filter.atTop)
    (hd_top : Filter.Tendsto (fun m => (d m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m => C_B * (n m : ℝ) ^ k * ρ ^ d m) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · have hzero : ∀ m, C_B * (n m : ℝ) ^ k * (0 : ℝ) ^ d m = 0 := fun m => by
      rw [zero_pow (by have := hd1 m; omega), mul_zero]
    simp only [hzero]
    exact tendsto_const_nhds
  · have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ1
    set α : ℝ := -Real.log ρ
    have hα_pos : 0 < α := neg_pos.2 hlogρ_neg
    have hgrow : Filter.Tendsto (fun m => (n m : ℝ) ^ k * ρ ^ d m) Filter.atTop (nhds 0) := by
      have hev : ∀ᶠ m in Filter.atTop,
          (n m : ℝ) ^ k * ρ ^ d m ≤ Real.exp (-(α / 2) * (d m : ℝ)) := by
        have h1 := hsuper.eventually (Filter.eventually_ge_atTop (2 * (k : ℝ) / α))
        filter_upwards [h1] with m hm
        have hn2 : (2 : ℝ) ≤ (n m : ℝ) := by exact_mod_cast hn m
        have hlogn_pos : 0 < Real.log (n m : ℝ) := Real.log_pos (by linarith)
        have hdm : 2 * (k : ℝ) / α * Real.log (n m : ℝ) ≤ (d m : ℝ) :=
          (le_div_iff₀ hlogn_pos).1 hm
        have hlog_le : (k : ℝ) * Real.log (n m : ℝ) ≤ (α / 2) * (d m : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hdm (by positivity : (0 : ℝ) ≤ α / 2)
          have hlhs : α / 2 * (2 * (k : ℝ) / α * Real.log (n m : ℝ)) =
              (k : ℝ) * Real.log (n m : ℝ) := by field_simp [hα_pos.ne']
          linarith
        have hpow_eq : (n m : ℝ) ^ k * ρ ^ d m =
            Real.exp ((k : ℝ) * Real.log (n m : ℝ) - α * (d m : ℝ)) := by
          rw [Real.exp_sub, Real.exp_natCast_mul, Real.exp_log (by linarith),
            show α * (d m : ℝ) = -((d m : ℝ) * Real.log ρ) by simp [α]; ring,
            Real.exp_neg, div_inv_eq_mul, Real.exp_natCast_mul, Real.exp_log hρ_pos]
        rw [hpow_eq]
        exact Real.exp_le_exp.2 (by linarith)
      have hupper : Filter.Tendsto (fun m => Real.exp (-(α / 2) * (d m : ℝ)))
          Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hd_top)
      exact squeeze_zero' (Filter.Eventually.of_forall fun m => by positivity) hev hupper
    simpa [mul_assoc] using hgrow.const_mul C_B

open scoped Classical in
/-- **Asymptotic sharp Kovalev–Pryadko `K6` threshold for polynomial rounds and superlogarithmic
distance under full spacetime ML decoding**:
for any family of `(r, c)`-LDPC distance problems `P m` (`1 ≤ r`) with distance `d m` satisfying
`d m / log n_m → ∞` and polynomial spacetime volume `|Bit| ≤ C_B * n_m ^ k`, below
`kpPauliRate ((r + 1) * max c 2) (max pD pS) < 1`, the spacetime ML logical failure probability
tends to `0`. -/
theorem tendsto_spacetimeMLFail_zero_of_superlog_kp {QF CF OF : ℕ → Type*}
    [∀ m, Fintype (QF m)] [∀ m, DecidableEq (QF m)]
    [∀ m, Fintype (CF m)] [∀ m, DecidableEq (CF m)] [∀ m, Fintype (OF m)]
    (P : ∀ m, DistProblem (CF m) (OF m) (QF m)) (T : ℕ → ℕ)
    (hn : ∀ m, 2 ≤ Fintype.card (QF m)) {r c k : ℕ} (d : ℕ → ℕ) (hr1 : 1 ≤ r)
    (hrow : ∀ m j, hammingNorm ((P m).H.row j) ≤ r)
    (hcol : ∀ m q, hammingNorm ((P m).H.col q) ≤ c)
    (hd : ∀ m, (P m).DistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    {C_B : ℝ}
    (hvol : ∀ m, (Fintype.card (Bit (QF m) (CF m) (T m)) : ℝ) ≤
      C_B * (Fintype.card (QF m) : ℝ) ^ k)
    {pD pS : ℝ} (hpD0 : 0 ≤ pD) (hpS0 : 0 ≤ pS) (hpD2 : pD ≤ 1 / 2) (hpS2 : pS ≤ 1 / 2)
    (hr : kpPauliRate ((r + 1) * max c 2) (max pD pS) < 1)
    (dec : ∀ m, Decoder (spacetime (P m) (T m)))
    (hml : ∀ m, (dec m).IsML (faultWeight (spacetimeBitRate pD pS)))
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (QF m) : ℝ)) Filter.atTop Filter.atTop)
    (hd_top : Filter.Tendsto (fun m => (d m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => ∑ Φ : Finset (Bit (QF m) (CF m) (T m)) with
          (spacetime (P m) (T m)).L *ᵥ
            (F2.indicator Φ + (dec m).decode ((spacetime (P m) (T m)).H *ᵥ F2.indicator Φ)) ≠ 0,
          faultWeight (spacetimeBitRate pD pS) Φ)
      Filter.atTop (nhds 0) := by
  have hz : 3 ≤ (r + 1) * max c 2 := by have : 2 ≤ max c 2 := le_max_right c 2; nlinarith
  set ρ : ℝ := kpPauliRate ((r + 1) * max c 2) (max pD pS)
  set K : ℝ := 1 / (((((r + 1) * max c 2) - 2 : ℕ) : ℝ) * (1 - ρ))
  have hK0 : 0 ≤ K := by
    have h1 : (0 : ℝ) < ((((r + 1) * max c 2) - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < (r + 1) * max c 2 - 2)
    have h2 : 0 < 1 - ρ := sub_pos.2 hr
    positivity
  have hupper : Filter.Tendsto (fun m => K * (C_B * (Fintype.card (QF m) : ℝ) ^ k * ρ ^ d m))
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_poly_mul_pow_zero (C_B := C_B) (k := k) hn hd1
      (kpPauliRate_nonneg hz _) hr hsuper hd_top
    simpa using h0.const_mul K
  refine squeeze_zero (fun m => sum_nonneg fun Φ _ =>
      faultWeight_nonneg
        (fun b => by rcases b with _ | _ <;> [exact hpD0; exact hpS0])
        (fun b => by rcases b with _ | _ <;> (dsimp [spacetimeBitRate]; linarith)) Φ)
    (fun m => ?_) hupper
  have h := spacetime_prob_logicalFail_ml_le_kp (P m) hr1 (hrow m) (hcol m) (hd m)
    hpD0 hpS0 hpD2 hpS2 hr (hml m)
  have hmul : (Fintype.card (Bit (QF m) (CF m) (T m)) : ℝ) /
        (((((r + 1) * max c 2) - 2 : ℕ) : ℝ) * (1 - ρ)) * ρ ^ d m ≤
      K * (C_B * (Fintype.card (QF m) : ℝ) ^ k * ρ ^ d m) := by
    have hrew : (Fintype.card (Bit (QF m) (CF m) (T m)) : ℝ) /
          (((((r + 1) * max c 2) - 2 : ℕ) : ℝ) * (1 - ρ)) * ρ ^ d m =
        K * ((Fintype.card (Bit (QF m) (CF m) (T m)) : ℝ) * ρ ^ d m) := by
      simp only [K, one_div]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hvol m) (pow_nonneg (kpPauliRate_nonneg hz _) _)) hK0
  exact h.trans hmul

open scoped Classical in
/-- **Asymptotic full Dumer–Kovalev–Pryadko (PRL 115, 050502) spacetime threshold for polynomial
rounds and superlogarithmic distance under full spacetime heralded-erasure ML decoding**:
below `dkpRate ((r + 1) * max c 2) pE (max pD pS) < 1`, logical failure tends to `0`. -/
theorem tendsto_spacetimeErasureMLFail_zero_of_superlog_dkp {QF CF OF : ℕ → Type*}
    [∀ m, Fintype (QF m)] [∀ m, DecidableEq (QF m)]
    [∀ m, Fintype (CF m)] [∀ m, DecidableEq (CF m)] [∀ m, Fintype (OF m)]
    (P : ∀ m, DistProblem (CF m) (OF m) (QF m)) (T : ℕ → ℕ)
    (hn : ∀ m, 2 ≤ Fintype.card (QF m)) {r c k : ℕ} (d : ℕ → ℕ) (hr1 : 1 ≤ r)
    (hrow : ∀ m j, hammingNorm ((P m).H.row j) ≤ r)
    (hcol : ∀ m q, hammingNorm ((P m).H.col q) ≤ c)
    (hd : ∀ m, (P m).DistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    {C_B : ℝ}
    (hvol : ∀ m, (Fintype.card (Bit (QF m) (CF m) (T m)) : ℝ) ≤
      C_B * (Fintype.card (QF m) : ℝ) ^ k)
    {pE pD pS : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1)
    (hpD0 : 0 ≤ pD) (hpS0 : 0 ≤ pS) (hpD2 : pD ≤ 1 / 2) (hpS2 : pS ≤ 1 / 2)
    (hr : dkpRate ((r + 1) * max c 2) pE (max pD pS) < 1)
    (dec : ∀ m, ErasureDecoder (spacetime (P m) (T m)))
    (hml : ∀ m, (dec m).IsML (fun E Φ =>
      faultWeight (spacetimeErasureRate pE) E * faultWeight (spacetimeBitRate pD pS) Φ))
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (QF m) : ℝ)) Filter.atTop Filter.atTop)
    (hd_top : Filter.Tendsto (fun m => (d m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => ∑ q : Finset (Bit (QF m) (CF m) (T m)) × Finset (Bit (QF m) (CF m) (T m)) with
          (spacetime (P m) (T m)).L *ᵥ
            (F2.indicator q.2 +
              (dec m).decode q.1 ((spacetime (P m) (T m)).H *ᵥ F2.indicator q.2)) ≠ 0,
          faultWeight (spacetimeErasureRate pE) q.1 * faultWeight (spacetimeBitRate pD pS) q.2)
      Filter.atTop (nhds 0) := by
  have hz : 3 ≤ (r + 1) * max c 2 := by have : 2 ≤ max c 2 := le_max_right c 2; nlinarith
  set ρ : ℝ := dkpRate ((r + 1) * max c 2) pE (max pD pS)
  set K : ℝ := 1 / (((((r + 1) * max c 2) - 2 : ℕ) : ℝ) * (1 - ρ))
  have hρ0 : 0 ≤ ρ := dkpRate_nonneg hz hpE0 hpE1
  have hK0 : 0 ≤ K := by
    have h1 : (0 : ℝ) < ((((r + 1) * max c 2) - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < (r + 1) * max c 2 - 2)
    have h2 : 0 < 1 - ρ := sub_pos.2 hr
    positivity
  have hupper : Filter.Tendsto (fun m => K * (C_B * (Fintype.card (QF m) : ℝ) ^ k * ρ ^ d m))
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_poly_mul_pow_zero (C_B := C_B) (k := k) hn hd1 hρ0 hr hsuper hd_top
    simpa using h0.const_mul K
  refine squeeze_zero (fun m => sum_nonneg fun q _ =>
      mul_nonneg
        (faultWeight_nonneg
          (fun b => by rcases b with _ | _ <;> [exact hpE0; exact le_rfl])
          (fun b => by rcases b with _ | _ <;> [exact hpE1; exact zero_le_one]) q.1)
        (faultWeight_nonneg
          (fun b => by rcases b with _ | _ <;> [exact hpD0; exact hpS0])
          (fun b => by rcases b with _ | _ <;> (dsimp [spacetimeBitRate]; linarith)) q.2))
    (fun m => ?_) hupper
  have h := spacetime_prob_erasurePauliFail_ml_le_dkp (P m) hr1 (hrow m) (hcol m) (hd m)
    hpE0 hpE1 hpD0 hpS0 hpD2 hpS2 hr (hml m)
  have hmul : (Fintype.card (Bit (QF m) (CF m) (T m)) : ℝ) /
        (((((r + 1) * max c 2) - 2 : ℕ) : ℝ) * (1 - ρ)) * ρ ^ d m ≤
      K * (C_B * (Fintype.card (QF m) : ℝ) ^ k * ρ ^ d m) := by
    have hrew : (Fintype.card (Bit (QF m) (CF m) (T m)) : ℝ) /
          (((((r + 1) * max c 2) - 2 : ℕ) : ℝ) * (1 - ρ)) * ρ ^ d m =
        K * ((Fintype.card (Bit (QF m) (CF m) (T m)) : ℝ) * ρ ^ d m) := by
      simp only [K, one_div]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hvol m) (pow_nonneg hρ0 _)) hK0
  exact h.trans hmul

end Asymptotics

end SpacetimeDKP
