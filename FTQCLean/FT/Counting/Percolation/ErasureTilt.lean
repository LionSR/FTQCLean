/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.KovalevPryadkoTheorem2

/-!
# Chernoff tilting for clusters with erasures and Pauli errors

Each site carries an independent heralded erasure and an independent Pauli error, with rates that
may depend on the site. This file bounds the probability that a cluster `C` is at least half
faulty, `|C| ≤ |C ∩ E| + 2 |(C \\ E) ∩ F|`, by tilting the joint law site by site, and deduces
cluster percolation bounds on graphs of bounded degree. The bounds for uniform rates are the
constant case.

## Main results

* `erasurePauliChernoffRate`, `dkpRate`, `dkpRate_lt_one_iff`, `dkpRate_lt_peierls`: the per-site
  factor `pE + (1 - pE) √(4 pP (1 - pP))`, the cluster rate, its threshold and the comparison with
  the Peierls rate.
* `SpacetimeDKP.sum_erasurePauli_halfFaulty_tilt_le`: the tail bound for site-dependent rates and
  any tilt `u ≥ 1`.
* `SpacetimeDKP.sum_erasurePauli_halfFaulty_nonuniform_le`,
  `SpacetimeDKP.sum_pauli_halfFaulty_nonuniform_le`, `sum_erasurePauli_halfFaulty_le`: the tail
  bound at the optimal tilt, for rates bounded by `pE_max ≤ 1` and `pP_max ≤ 1 / 2`.
* `SimpleGraph.prob_exists_erasureHalfFaulty_nonuniform_le_dkp`,
  `SimpleGraph.prob_exists_halfFaulty_nonuniform_le_kp`,
  `SimpleGraph.prob_exists_erasureHalfFaulty_iid_le_dkp`: the percolation bounds.

## References

* I. Dumer, A. A. Kovalev, and L. P. Pryadko, *Thresholds for correcting errors, erasures, and
  faulty syndrome measurements in degenerate quantum codes*, PRL 115, 050502 (2015),
  arXiv:1412.6172v1.
* A. A. Kovalev and L. P. Pryadko, *Fault-Tolerance of "Bad" Quantum Low-Density Parity Check
  Codes*, PRA 87, 020304 (2013), arXiv:1208.2317v2.
-/

open Finset Matrix SimpleGraph

/-! ### Mixed erasure + Pauli Chernoff rate and threshold identities -/

section DKPRate

/-- Exact 3-state Chernoff per-vertex decay factor `pE + (1 - pE) * √(4 pP (1 - pP))` for mixed
i.i.d. heralded erasures (rate `pE`) and Pauli errors (rate `pP`). -/
noncomputable def erasurePauliChernoffRate (pE pP : ℝ) : ℝ :=
  pE + (1 - pE) * Real.sqrt (4 * pP * (1 - pP))

/-- Per-vertex decay rate `fglK z * (pE + (1 - pE) * √(4 pP (1 - pP)))` for mixed erasure + Pauli
half-faulty connected clusters on a graph of maximum degree at most `z ≥ 3`. -/
noncomputable def dkpRate (z : ℕ) (pE pP : ℝ) : ℝ :=
  SimpleGraph.fglK z * erasurePauliChernoffRate pE pP

theorem erasurePauliChernoffRate_nonneg {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) :
    0 ≤ erasurePauliChernoffRate pE pP := by
  unfold erasurePauliChernoffRate
  have h1E : 0 ≤ 1 - pE := sub_nonneg.2 hpE1
  positivity

@[simp]
theorem erasurePauliChernoffRate_zero_left (pP : ℝ) :
    erasurePauliChernoffRate 0 pP = Real.sqrt (4 * pP * (1 - pP)) := by
  simp [erasurePauliChernoffRate]

@[simp]
theorem erasurePauliChernoffRate_zero_right (pE : ℝ) :
    erasurePauliChernoffRate pE 0 = pE := by
  simp [erasurePauliChernoffRate]

theorem dkpRate_nonneg {z : ℕ} (hz : 3 ≤ z) {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) :
    0 ≤ dkpRate z pE pP :=
  mul_nonneg (SimpleGraph.fglK_pos hz).le (erasurePauliChernoffRate_nonneg hpE0 hpE1)

@[simp]
theorem dkpRate_zero_left (z : ℕ) (pP : ℝ) : dkpRate z 0 pP = kpPauliRate z pP := by
  simp [dkpRate, kpPauliRate]

@[simp]
theorem dkpRate_zero_right (z : ℕ) (pE : ℝ) :
    dkpRate z pE 0 = SimpleGraph.fglK z * pE := by
  simp [dkpRate]

/-- Exact equivalence with the tree-perimeter threshold
`pE + (1 - pE) * √(4 pP (1 - pP)) < p₀ * (1 - p₀)^{z - 2}` at `p₀ = (z - 1)⁻¹`. -/
theorem dkpRate_lt_one_iff {z : ℕ} (hz : 3 ≤ z) (pE pP : ℝ) :
    dkpRate z pE pP < 1 ↔
      erasurePauliChernoffRate pE pP <
        (((z - 1 : ℕ) : ℝ))⁻¹ * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (z - 2) := by
  have hz1 : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hz2 : (0 : ℝ) < ((z - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hz_sub : ((z - 1 : ℕ) : ℝ) - ((z - 2 : ℕ) : ℝ) = 1 := by
    have : (z - 1 : ℕ) = (z - 2) + 1 := by omega
    rw [this]; push_cast; ring
  have h2 : (1 : ℝ) - (((z - 1 : ℕ) : ℝ))⁻¹ = ((z - 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ) := by
    field_simp [hz1.ne']; linarith [hz_sub]
  set s : ℝ := (((z - 1 : ℕ) : ℝ))⁻¹ * (1 - (((z - 1 : ℕ) : ℝ))⁻¹) ^ (z - 2)
  have hs_pos : 0 < s := by dsimp only [s]; rw [h2]; positivity
  have hK_pos : 0 < SimpleGraph.fglK z := SimpleGraph.fglK_pos hz
  have hmul : SimpleGraph.fglK z * s = 1 := fglK_mul_siteFactor hz
  unfold dkpRate
  constructor
  · intro h
    have h1 : SimpleGraph.fglK z * erasurePauliChernoffRate pE pP < SimpleGraph.fglK z * s := by
      rwa [hmul]
    exact lt_of_mul_lt_mul_left h1 hK_pos.le
  · intro h
    calc SimpleGraph.fglK z * erasurePauliChernoffRate pE pP
        < SimpleGraph.fglK z * s := mul_lt_mul_of_pos_left h hK_pos
      _ = 1 := hmul

/-- Strict improvement of `dkpRate z pE pP` over the Peierls mixed rate
`e * z * (pE + 2 * √pP)` whenever `0 < pE + pP` (`z ≥ 3`, `0 ≤ pE`, `0 ≤ pP ≤ 1`). -/
theorem dkpRate_lt_peierls {z : ℕ} (hz : 3 ≤ z) {pE pP : ℝ}
    (hpE0 : 0 ≤ pE) (hpP0 : 0 ≤ pP) (hpP1 : pP ≤ 1)
    (hpos : 0 < pE + pP) :
    dkpRate z pE pP < Real.exp 1 * (z : ℝ) * (pE + 2 * Real.sqrt pP) := by
  have hK_lt : SimpleGraph.fglK z < Real.exp 1 * (z : ℝ) := SimpleGraph.fglK_lt_exp_mul hz
  have hsqrt_le : Real.sqrt (4 * pP * (1 - pP)) ≤ 2 * Real.sqrt pP := by
    have h4 : 4 * pP * (1 - pP) ≤ 4 * pP := by nlinarith
    have h1 : Real.sqrt (4 * pP * (1 - pP)) ≤ Real.sqrt (4 * pP) := Real.sqrt_le_sqrt h4
    have h2 : Real.sqrt (4 * pP) = 2 * Real.sqrt pP := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hrate_le : erasurePauliChernoffRate pE pP ≤ pE + 2 * Real.sqrt pP := by
    unfold erasurePauliChernoffRate
    have h1 : (1 - pE) * Real.sqrt (4 * pP * (1 - pP)) ≤ 1 * Real.sqrt (4 * pP * (1 - pP)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith
  have hrate_pos : 0 < pE + 2 * Real.sqrt pP := by
    rcases eq_or_lt_of_le hpP0 with rfl | hpP_pos
    · simp only [Real.sqrt_zero, mul_zero, add_zero]; linarith
    · have : 0 < Real.sqrt pP := Real.sqrt_pos.2 hpP_pos
      linarith
  calc dkpRate z pE pP
      = SimpleGraph.fglK z * erasurePauliChernoffRate pE pP := rfl
    _ ≤ SimpleGraph.fglK z * (pE + 2 * Real.sqrt pP) :=
        mul_le_mul_of_nonneg_left hrate_le (SimpleGraph.fglK_pos hz).le
    _ < Real.exp 1 * (z : ℝ) * (pE + 2 * Real.sqrt pP) :=
        mul_lt_mul_of_pos_right hK_lt hrate_pos

end DKPRate

/-! ### The tail bound for one cluster -/

namespace SpacetimeDKP

section NonuniformChernoff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The joint weight of one site: erased with probability `a`, Pauli-faulty with probability `b`. -/
private def siteWeight (a b : ℝ) (c : Bool × Bool) : ℝ :=
  (if c.1 = true then a else 1 - a) * (if c.2 = true then b else 1 - b)

/-- The tilt of one site: `1` if erased, `u` if faulty and not erased, `u⁻¹` if clean. -/
private noncomputable def siteTilt (u : ℝ) (c : Bool × Bool) : ℝ :=
  if c.1 = true then 1 else if c.2 = true then u else u⁻¹

private theorem sum_siteWeight (a b : ℝ) : ∑ c : Bool × Bool, siteWeight a b c = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, siteWeight, ↓reduceIte, Bool.false_eq_true]
  ring

private theorem sum_siteWeight_mul_tilt (a b u : ℝ) :
    ∑ c : Bool × Bool, siteWeight a b c * siteTilt u c =
      a + (1 - a) * (b * u + (1 - b) / u) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, siteWeight, siteTilt, ↓reduceIte, Bool.false_eq_true, mul_one,
    div_eq_mul_inv]
  ring

private theorem faultWeight_mul_eq_prod_siteWeight (pE pP : V → ℝ) (x : V → Bool × Bool) :
    faultWeight pE (univ.filter fun i => (x i).1 = true) *
        faultWeight pP (univ.filter fun i => (x i).2 = true) =
      ∏ i : V, siteWeight (pE i) (pP i) (x i) := by
  rw [faultWeight_eq_prod, faultWeight_eq_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp [siteWeight]

/-- A sum over pairs of site sets is a sum over site configurations. -/
private theorem sum_finset_prod_eq_pi (f : Finset V → Finset V → ℝ) :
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

/-- At rate zero only the empty set has weight. -/
private theorem sum_ite_mul_faultWeight_zero (P : Finset V → Prop) [DecidablePred P] (c : ℝ) :
    ∑ F, (if P F then c * faultWeight (fun _ => 0) F else 0) = if P ∅ then c else 0 := by
  rw [sum_eq_single ∅ (fun F _ hF => ?_) (by simp)]
  · simp [faultWeight_eq_pow]
  · simp [faultWeight_eq_pow, zero_pow (card_ne_zero.2 (ne_empty_iff_nonempty.1 hF))]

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
    rw [sum_filter, sum_finset_prod_eq_pi (f := fun E F =>
      if C.card ≤ (C ∩ E).card + 2 * ((C \ E) ∩ F).card then
        faultWeight pE E * faultWeight pP F
      else 0)]
    refine sum_le_sum fun x _ => ?_
    set E : Finset V := univ.filter fun i => (x i).1 = true with hE
    set F : Finset V := univ.filter fun i => (x i).2 = true with hF
    have hfw : faultWeight pE E * faultWeight pP F = ∏ i : V, siteWeight (pE i) (pP i) (x i) :=
      faultWeight_mul_eq_prod_siteWeight pE pP x
    have hfw_nonneg : 0 ≤ ∏ i : V, siteWeight (pE i) (pP i) (x i) := by
      rw [← hfw]
      exact mul_nonneg (faultWeight_nonneg hpE0 hpE1 E) (faultWeight_nonneg hpP0 hpP1 F)
    have htilt_nonneg : 0 ≤ ∏ i ∈ C, siteTilt u (x i) :=
      prod_nonneg fun i _ => by unfold siteTilt; split_ifs <;> positivity
    split_ifs with hC
    swap
    · exact mul_nonneg hfw_nonneg htilt_nonneg
    rw [hfw]
    refine le_mul_of_one_le_right hfw_nonneg ?_
    have h1 : ∏ i ∈ C with i ∈ E, siteTilt u (x i) = 1 := prod_eq_one fun i hi => by
      have : (x i).1 = true := by simpa [hE] using (mem_filter.1 hi).2
      simp [siteTilt, this]
    have h2 : ∏ i ∈ (C \ E) with i ∈ F, siteTilt u (x i) = u ^ ((C \ E) ∩ F).card := by
      rw [← filter_mem_eq_inter, ← prod_const]
      refine prod_congr rfl fun i hi => ?_
      obtain ⟨hiC, hiF⟩ := mem_filter.1 hi
      have hx1 : (x i).1 = false := by simpa [hE] using (mem_sdiff.1 hiC).2
      have hx2 : (x i).2 = true := by simpa [hF] using hiF
      simp [siteTilt, hx1, hx2]
    have h3 : ∏ i ∈ (C \ E) with i ∉ F, siteTilt u (x i) = u⁻¹ ^ ((C \ E) \ F).card := by
      rw [filter_notMem_eq_sdiff, ← prod_const]
      refine prod_congr rfl fun i hi => ?_
      obtain ⟨hiC, hiF⟩ := mem_sdiff.1 hi
      have hx1 : (x i).1 = false := by simpa [hE] using (mem_sdiff.1 hiC).2
      have hx2 : (x i).2 = false := by simpa [hF] using hiF
      simp [siteTilt, hx1, hx2]
    have hcard : ((C \ E) \ F).card ≤ ((C \ E) ∩ F).card := by
      have ha := card_inter_add_card_sdiff C E
      have hb := card_inter_add_card_sdiff (C \ E) F
      omega
    rw [← prod_filter_mul_prod_filter_not C (· ∈ E), h1, one_mul, filter_notMem_eq_sdiff,
      ← prod_filter_mul_prod_filter_not (C \ E) (· ∈ F), h2, h3, inv_pow, ← div_eq_mul_inv,
      one_le_div (pow_pos hu_pos _)]
    exact pow_le_pow_right₀ hu hcard
  refine hstep1.trans_eq ?_
  calc (∑ x : V → Bool × Bool,
          (∏ i : V, siteWeight (pE i) (pP i) (x i)) * ∏ i ∈ C, siteTilt u (x i))
      = ∑ x : V → Bool × Bool,
          ∏ i : V, siteWeight (pE i) (pP i) (x i) * (if i ∈ C then siteTilt u (x i) else 1) :=
        sum_congr rfl fun x _ => by rw [prod_mul_distrib, Fintype.prod_ite_mem]
    _ = ∏ i : V, ∑ c : Bool × Bool,
          siteWeight (pE i) (pP i) c * (if i ∈ C then siteTilt u c else 1) :=
        (Fintype.prod_sum
          fun i c => siteWeight (pE i) (pP i) c * (if i ∈ C then siteTilt u c else 1)).symm
    _ = ∏ i : V, if i ∈ C then pE i + (1 - pE i) * (pP i * u + (1 - pP i) / u) else 1 :=
        prod_congr rfl fun i _ => by
          split_ifs
          · exact sum_siteWeight_mul_tilt _ _ _
          · simp [sum_siteWeight]
    _ = _ := Fintype.prod_ite_mem _ _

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
    obtain rfl : pP = fun _ => 0 := funext fun i => le_antisymm (hpP_le i) (hpP0 i)
    have hfilt_eq :
        (∑ q : Finset V × Finset V with
            C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card,
            faultWeight pE q.1 * faultWeight (fun _ => (0 : ℝ)) q.2) =
          ∑ E : Finset V with C ⊆ E, faultWeight pE E := by
      rw [sum_filter, Fintype.sum_prod_type, sum_filter]
      refine sum_congr rfl fun E _ => ?_
      dsimp only
      rw [sum_ite_mul_faultWeight_zero]
      refine if_congr ?_ rfl rfl
      simp only [inter_empty, card_empty, mul_zero, add_zero]
      exact ⟨fun h => inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left h),
        fun h => by rw [inter_eq_left.2 h]⟩
    rw [hfilt_eq]
    calc ∑ E : Finset V with C ⊆ E, faultWeight pE E
        ≤ ∏ i ∈ C, pE i := (isLocalStochastic_faultWeight hpE0 hpE_i1).sum_superset_le C
      _ ≤ ∏ _i ∈ C, pE_max := prod_le_prod₀ (fun i _ => hpE0 i) (fun i _ => hpE_le i)
      _ = pE_max ^ C.card := prod_const _
  · have h1pP : 0 < 1 - pP_max := by linarith
    set u : ℝ := Real.sqrt ((1 - pP_max) / pP_max)
    have hu_ge1 : 1 ≤ u := by
      refine Real.one_le_sqrt.2 ?_
      rw [one_le_div hpP_pos]; linarith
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
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, hu_sq]
      field_simp
      ring
    have hsqrt_le1 : Real.sqrt (4 * pP_max * (1 - pP_max)) ≤ 1 :=
      Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (2 * pP_max - 1)])
    have hfactor_le : ∀ i ∈ C,
        pE i + (1 - pE i) * (pP i * u + (1 - pP i) / u) ≤
          erasurePauliChernoffRate pE_max pP_max := fun i _ => by
      have hinv : u⁻¹ ≤ u := (inv_le_one_of_one_le₀ hu_ge1).trans hu_ge1
      have hmono : pP i * u + (1 - pP i) / u ≤ Real.sqrt (4 * pP_max * (1 - pP_max)) := by
        rw [← hopt, div_eq_mul_inv, div_eq_mul_inv]
        nlinarith [mul_le_mul_of_nonneg_left hinv (sub_nonneg.2 (hpP_le i))]
      unfold erasurePauliChernoffRate
      nlinarith [mul_le_mul_of_nonneg_left hmono (sub_nonneg.2 (hpE_i1 i)),
        mul_le_mul_of_nonneg_left hsqrt_le1 (sub_nonneg.2 (hpE_le i))]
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
    rw [sum_filter, Fintype.sum_prod_type_right, sum_filter]
    refine sum_congr rfl fun F _ => ?_
    dsimp only
    simp_rw [mul_comm (faultWeight (fun _ => (0 : ℝ)) _)]
    rw [sum_ite_mul_faultWeight_zero]
    simp only [inter_empty, card_empty, zero_add, sdiff_empty]
  rwa [← hrew]

end NonuniformChernoff

end SpacetimeDKP

/-- **Exact 3-state Chernoff–Hoeffding cluster tail for mixed heralded erasures + Pauli errors**:
for any finite cluster `C : Finset V`, `0 ≤ pE ≤ 1`, and `0 ≤ pP ≤ 1 / 2`, under independent
i.i.d. erasures `E ~ Bernoulli(pE)` and Pauli errors `F ~ Bernoulli(pP)`,
`Pr[|C| ≤ |C ∩ E| + 2 * |(C \ E) ∩ F|] ≤ (pE + (1 - pE) * √(4 pP (1 - pP))) ^ |C|`. -/
theorem sum_erasurePauli_halfFaulty_le {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2) :
    ∑ p : Finset V × Finset V with
        C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      erasurePauliChernoffRate pE pP ^ C.card :=
  SpacetimeDKP.sum_erasurePauli_halfFaulty_nonuniform_le C (fun _ => hpE0) (fun _ => le_rfl) hpE1
    (fun _ => hpP0) (fun _ => le_rfl) hpP0 hpP2

/-! ### Cluster percolation on graphs -/

section Graph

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
  have hsub : (univ.filter fun q : Finset V × Finset V =>
        ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
          C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card) ⊆
      (G.connectedClustersGE d).biUnion fun C => univ.filter fun q : Finset V × Finset V =>
        C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card := by
    intro q hq
    obtain ⟨C, hdC, hconn, hhalf⟩ := (mem_filter.mp hq).2
    exact mem_biUnion.mpr ⟨C, SimpleGraph.mem_connectedClustersGE.mpr ⟨hdC, hconn⟩,
      mem_filter.mpr ⟨mem_univ _, hhalf⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hw0 q).trans
    ((sum_biUnion_le_sum_of_nonneg _ _ _ hw0).trans ?_)
  have hr' : SimpleGraph.fglK z * erasurePauliChernoffRate pE_max pP_max < 1 := hr
  have hgeom := BadFamily.sum_cluster_le_geom (G.connectedClustersGE d)
    (erasurePauliChernoffRate_nonneg hpE_max0 hpE1) (by positivity)
    (SimpleGraph.fglK_pos hz).le hr'
    (fun C _ => SpacetimeDKP.sum_erasurePauli_halfFaulty_nonuniform_le C
      hpE0 hpE_le hpE1 hpP0 hpP_le hpP_max0 hpP2)
    (fun _ hs => G.card_connectedClustersGE_filter_card_le_fglK hz hΔ hs)
    (fun _ hC => (SimpleGraph.mem_connectedClustersGE.mp hC).1)
  refine hgeom.trans_eq ?_
  unfold dkpRate at hr ⊢
  have hz2 : (0 : ℝ) < ((z - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have h1 : 0 < 1 - SimpleGraph.fglK z * erasurePauliChernoffRate pE_max pP_max := by linarith
  field_simp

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

open scoped Classical in
/-- **Sharp mixed erasure + Pauli graph percolation bound**
(Dumer–Kovalev–Pryadko, arXiv:1412.6172v1):
on any finite graph `G` of maximum degree at most `z ≥ 3`, under independent i.i.d. heralded
erasures `E ~ Bernoulli(pE)` (`0 ≤ pE ≤ 1`) and Pauli errors `F ~ Bernoulli(pP)`
(`0 ≤ pP ≤ 1 / 2`) below `dkpRate z pE pP < 1` (equivalently
`pE + (1 - pE) * √(4 pP (1 - pP)) < p₀ * (1 - p₀)^{z - 2}` at `p₀ = (z - 1)⁻¹`), the probability
that there exists a connected cluster `C` of size `≥ d ≥ 1` with
`|C| ≤ |C ∩ E| + 2 * |(C \ E) ∩ F|` is at most
`|V| / ((z - 2) (1 - dkpRate z pE pP)) * (dkpRate z pE pP) ^ d`. -/
theorem _root_.SimpleGraph.prob_exists_erasureHalfFaulty_iid_le_dkp (G : SimpleGraph V)
    [DecidableRel G.Adj] {z d : ℕ} (hz : 3 ≤ z) (hΔ : ∀ v, (G.neighborFinset v).card ≤ z)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1)
    (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2) (hr : dkpRate z pE pP < 1) :
    ∑ p : Finset V × Finset V with
        ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
          C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      (Fintype.card V : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE pP)) *
        dkpRate z pE pP ^ d :=
  G.prob_exists_erasureHalfFaulty_nonuniform_le_dkp hz hΔ (fun _ => hpE0) (fun _ => le_rfl)
    hpE0 hpE1 (fun _ => hpP0) (fun _ => le_rfl) hpP0 hpP2 hr

end Graph
