/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.KovalevPryadkoTheorem2

/-!
# Dumer–Kovalev–Pryadko sharp mixed erasure + Pauli threshold

This file establishes the sharp unified i.i.d. mixed heralded-erasure + Pauli threshold
(Dumer–Kovalev–Pryadko, arXiv:1412.6172v1 / PRL 115, 050502 (2015)), strictly improving on the
Peierls mixed bound `e * Δ * (pE + 2 * √pP) < 1` in `FTQCLean/FT/Counting/Peierls.lean` in
all three factors simultaneously (`fglK z < e * z`, `√(4 pP (1 - pP)) ≤ 2 √pP`, and the disjoint
factor `(1 - pE)`):

1. **Exact 3-state Chernoff–Hoeffding cluster tail** (`erasurePauliChernoffRate`,
   `sum_erasurePauli_halfFaulty_le`):
   under independent i.i.d. heralded erasures `E ~ Bernoulli(pE)` (`0 ≤ pE ≤ 1`) and i.i.d. Pauli
   faults `F ~ Bernoulli(pP)` (`0 ≤ pP ≤ 1 / 2`), for every finite cluster `C`,
   `Pr[|C| ≤ |C ∩ E| + 2 * |(C \ E) ∩ F|] ≤ (pE + (1 - pE) * √(4 pP (1 - pP))) ^ |C|`.

2. **Unified sharp mixed graph percolation bound** (`dkpRate`, `dkpRate_lt_one_iff`,
   `dkpRate_lt_peierls`, `SimpleGraph.prob_exists_erasureHalfFaulty_iid_le_dkp`):
   on any finite graph of maximum degree at most `z ≥ 3`, with `p₀ = (z - 1)⁻¹`,
   `dkpRate z pE pP := fglK z * (pE + (1 - pE) * √(4 pP (1 - pP)))` satisfies
   `dkpRate z pE pP < 1 ↔ pE + (1 - pE) * √(4 pP (1 - pP)) < p₀ * (1 - p₀)^{z - 2}`,
   reduces identically to `kpPauliRate z pP` at `pE = 0`, strictly improves on
   `e * z * (pE + 2 * √pP)` whenever `0 < pE + pP`, and yields the geometric cluster tail
   `|V| / ((z - 2) (1 - dkpRate z pE pP)) * (dkpRate z pE pP) ^ d`.

3. **Sharp mixed decoding thresholds for cluster-halving, minimum-weight, and ML erasure decoders**:
   - `ErasureDecoder.IsClusterHalving.prob_erasurePauliFail_iid_le_dkp` and
     `ErasureDecoder.IsMinWeight.prob_erasurePauliFail_iid_le_dkp`.
   - `ErasureDecoder.IsML`, `DistProblem.mlErasureDecoder`, `DistProblem.isML_mlErasureDecoder`,
     `ErasureDecoder.IsML.prob_erasurePauliFail_le`, and
     `ErasureDecoder.IsML.prob_erasurePauliFail_iid_le_dkp`: exact optimality of heralded-erasure
     maximum-likelihood decoding over every consistent erasure decoder under any joint erasure-error
     law `w E Φ`, yielding the sharp DKP threshold for ML decoding.

4. **`(r, c)`-LDPC CSS codes under mixed heralded erasures and depolarizing noise**:
   - `CSSCode.prob_erasureDepolFail_le_of_ldpc_dkp`: for `0 ≤ pE ≤ 1`, `0 ≤ p ≤ 3 / 4` with
     `pE + (1 - pE) * √(4 (2p/3)(1 - 2p/3)) < p₀ * (1 - p₀)^{z - 2}` (`z = (r - 1) c ≥ 3`,
     `p₀ = (z - 1)⁻¹`), logical failure decays as `2 |ι| / ((z - 2) (1 - ρ)) * ρ ^ d`.
   - `CSSCode.tendsto_erasureDepolFail_zero_of_ldpc_dkp` and
     `CSSCode.tendsto_erasureDepolFail_zero_of_superlog_dkp`: asymptotic convergence to `0` for
     every superlogarithmic (in particular power-law) distance LDPC CSS family.

## References

* I. Dumer, A. A. Kovalev, and L. P. Pryadko, *Thresholds for correcting errors, erasures, and
  faulty syndrome measurements in degenerate quantum codes*, PRL 115, 050502 (2015),
  arXiv:1412.6172v1.
* A. A. Kovalev and L. P. Pryadko, *Fault-Tolerance of "Bad" Quantum Low-Density Parity Check
  Codes*, PRA 87, 020304 (2013), arXiv:1208.2317v2.
-/

open Finset Matrix

/-! ### Part 1: Mixed erasure + Pauli Chernoff rate and threshold identities -/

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

/-! ### Part 2: Exact 3-state Chernoff–Hoeffding cluster tail and graph percolation bound -/

section MixedPercolation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Per-site joint Bernoulli weight `(pE, pP)` on `Bool × Bool`: first coordinate indicates
erasure (`true` with prob `pE`), second coordinate indicates a Pauli error (`true` with prob `pP`).
-/
private def mixSite (pE pP : ℝ) (c : Bool × Bool) : ℝ :=
  (if c.1 then pE else 1 - pE) * (if c.2 then pP else 1 - pP)

private theorem sum_mixSite (pE pP : ℝ) : ∑ c : Bool × Bool, mixSite pE pP c = 1 := by
  simp [Fintype.sum_prod_type, mixSite]
  ring

/-- Per-site Chernoff factor for `c = (erased, pauli)` tilted by `t > 0`:
erased contributes weight `1` (`t^0 = 1`), unerased-Pauli contributes weight `2` (`t^1 = t`),
and clean contributes weight `0` (`t^{-1}`). -/
private noncomputable def mixTilt (t : ℝ) (c : Bool × Bool) : ℝ :=
  if c.1 then 1 else if c.2 then t else t⁻¹

private theorem sum_mixSite_mul_tilt {pE pP : ℝ} (hpP0 : 0 < pP) (hpP1 : pP < 1) :
    ∑ c : Bool × Bool, mixSite pE pP c * mixTilt (Real.sqrt ((1 - pP) / pP)) c =
      erasurePauliChernoffRate pE pP := by
  have h1p : 0 < 1 - pP := sub_pos.2 hpP1
  set t : ℝ := Real.sqrt ((1 - pP) / pP)
  have ht_pos : 0 < t := Real.sqrt_pos.2 (div_pos h1p hpP0)
  have hpt : pP * t = Real.sqrt (pP * (1 - pP)) := by
    calc pP * t
        = Real.sqrt (pP ^ 2) * Real.sqrt ((1 - pP) / pP) := by rw [Real.sqrt_sq hpP0.le]
      _ = Real.sqrt (pP ^ 2 * ((1 - pP) / pP)) := (Real.sqrt_mul (sq_nonneg pP) _).symm
      _ = Real.sqrt (pP * (1 - pP)) := by congr 1; field_simp [hpP0.ne']
  have h1pt : (1 - pP) * t⁻¹ = Real.sqrt (pP * (1 - pP)) := by
    calc (1 - pP) * t⁻¹
        = Real.sqrt ((1 - pP) ^ 2) * Real.sqrt (pP / (1 - pP)) := by
            rw [Real.sqrt_sq h1p.le]; dsimp only [t]; rw [← Real.sqrt_inv, inv_div]
      _ = Real.sqrt ((1 - pP) ^ 2 * (pP / (1 - pP))) :=
            (Real.sqrt_mul (sq_nonneg (1 - pP)) _).symm
      _ = Real.sqrt (pP * (1 - pP)) := by congr 1; field_simp [h1p.ne']
  have h4eq : Real.sqrt (4 * pP * (1 - pP)) = 2 * Real.sqrt (pP * (1 - pP)) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, mixSite, mixTilt,
    Bool.false_eq_true, ↓reduceIte]
  unfold erasurePauliChernoffRate
  rw [h4eq]
  linear_combination (1 - pE) * hpt + (1 - pE) * h1pt

/-- Rewriting the product sum over `Finset V × Finset V` as a sum over site configurations
`V → Bool × Bool`. -/
private theorem sum_finset_prod_eq_pi {f : Finset V → Finset V → ℝ} :
    ∑ p : Finset V × Finset V, f p.1 p.2 =
      ∑ x : V → Bool × Bool,
        f (univ.filter fun i => (x i).1 = true) (univ.filter fun i => (x i).2 = true) := by
  refine Finset.sum_bij
    (fun p _ i => (decide (i ∈ p.1), decide (i ∈ p.2)))
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro p₁ _ p₂ _ hEq
    refine Prod.ext ?_ ?_
    · ext i
      have h := congrArg Prod.fst (congrFun hEq i)
      simpa using h
    · ext i
      have h := congrArg Prod.snd (congrFun hEq i)
      simpa using h
  · intro x _
    refine ⟨(univ.filter fun i => (x i).1 = true, univ.filter fun i => (x i).2 = true),
      mem_univ _, ?_⟩
    funext i
    apply Prod.ext <;> simp
  · intro p _
    congr 1 <;> (ext i; simp)

private theorem faultWeight_mul_eq_prod_mixSite (pE pP : ℝ) (x : V → Bool × Bool) :
    faultWeight (fun _ => pE) (univ.filter fun i => (x i).1 = true) *
        faultWeight (fun _ => pP) (univ.filter fun i => (x i).2 = true) =
      ∏ i : V, mixSite pE pP (x i) := by
  rw [faultWeight_eq_prod, faultWeight_eq_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp [mixSite]

/-- **Exact 3-state Chernoff–Hoeffding cluster tail for mixed heralded erasures + Pauli errors**:
for any finite cluster `C : Finset V`, `0 ≤ pE ≤ 1`, and `0 ≤ pP ≤ 1 / 2`, under independent
i.i.d. erasures `E ~ Bernoulli(pE)` and Pauli errors `F ~ Bernoulli(pP)`,
`Pr[|C| ≤ |C ∩ E| + 2 * |(C \ E) ∩ F|] ≤ (pE + (1 - pE) * √(4 pP (1 - pP))) ^ |C|`. -/
theorem sum_erasurePauli_halfFaulty_le (C : Finset V) {pE pP : ℝ}
    (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2) :
    ∑ p : Finset V × Finset V with
        C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      erasurePauliChernoffRate pE pP ^ C.card := by
  have hpP1 : pP ≤ 1 := by linarith
  rcases eq_or_lt_of_le hpP0 with rfl | hpP_pos
  · rw [erasurePauliChernoffRate_zero_right]
    have hzero : ∀ E F : Finset V, F ≠ ∅ → faultWeight (fun _ => (0 : ℝ)) F = 0 := by
      intro _ F hF
      rw [faultWeight_eq_pow]
      have hne : F.card ≠ 0 := card_ne_zero.mpr (ne_empty_iff_nonempty.mp hF)
      rw [zero_pow hne, zero_mul]
    have hfilt_eq :
        (∑ p : Finset V × Finset V with
            C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card,
            faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => (0 : ℝ)) p.2) =
          ∑ E : Finset V with C ⊆ E, faultWeight (fun _ => pE) E := by
      rw [sum_filter, Fintype.sum_prod_type]
      have hinner : ∀ E : Finset V,
          (∑ F : Finset V,
            if C.card ≤ (C ∩ E).card + 2 * ((C \ E) ∩ F).card then
              faultWeight (fun _ => pE) E * faultWeight (fun _ => (0 : ℝ)) F
            else 0) =
            if C ⊆ E then faultWeight (fun _ => pE) E else 0 := fun E => by
        rw [Finset.sum_eq_single (∅ : Finset V)]
        · have h0 : faultWeight (fun _ => (0 : ℝ)) (∅ : Finset V) = 1 := by
            rw [faultWeight_eq_pow]; simp
          have hiff : C.card ≤ (C ∩ E).card + 2 * ((C \ E) ∩ ∅).card ↔ C ⊆ E := by
            simp only [inter_empty, card_empty, mul_zero, add_zero]
            constructor
            · intro hle
              have hEq : C ∩ E = C := eq_of_subset_of_card_le inter_subset_left hle
              exact hEq ▸ inter_subset_right
            · intro hCE
              rw [inter_eq_left.mpr hCE]
          rw [h0, mul_one, if_congr hiff rfl rfl]
        · intro F _ hF
          split_ifs
          · rw [hzero E F hF, mul_zero]
          · rfl
        · intro h; exact absurd (mem_univ _) h
      simp_rw [hinner]
      rw [sum_filter]
    rw [hfilt_eq]
    have hmarg := sum_faultWeight_filter_inter C (fun S => S = C) pE
    have hsub_eq : (univ.filter fun E : Finset V => C ⊆ E) =
        univ.filter fun E : Finset V => C ∩ E = C := by
      ext E; simp
    rw [hsub_eq, hmarg]
    have hpow_filt : C.powerset.filter (fun S => S = C) = {C} := by
      ext S
      simp only [mem_filter, mem_powerset, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ Subset.rfl, h⟩⟩
    rw [hpow_filt, sum_singleton, Nat.sub_self, pow_zero, mul_one]
  · have hpP1' : pP < 1 := by linarith
    have h1pP : 0 < 1 - pP := sub_pos.2 hpP1'
    set t : ℝ := Real.sqrt ((1 - pP) / pP)
    have ht_ge1 : 1 ≤ t := by
      dsimp only [t]
      have hge1 : 1 ≤ (1 - pP) / pP := by
        rw [one_le_div hpP_pos]; linarith
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt ((1 - pP) / pP) := Real.sqrt_le_sqrt hge1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
    have hstep1 :
        (∑ p : Finset V × Finset V with
            C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card,
            faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2) ≤
          ∑ x : V → Bool × Bool,
            (∏ i : V, mixSite pE pP (x i)) * ∏ i ∈ C, mixTilt t (x i) := by
      rw [sum_filter, sum_finset_prod_eq_pi (f := fun E F =>
        if C.card ≤ (C ∩ E).card + 2 * ((C \ E) ∩ F).card then
          faultWeight (fun _ => pE) E * faultWeight (fun _ => pP) F
        else 0)]
      refine sum_le_sum fun x _ => ?_
      set E : Finset V := univ.filter fun i => (x i).1 = true
      set F : Finset V := univ.filter fun i => (x i).2 = true
      have hfw : faultWeight (fun _ => pE) E * faultWeight (fun _ => pP) F =
          ∏ i : V, mixSite pE pP (x i) := faultWeight_mul_eq_prod_mixSite pE pP x
      have hfw_nonneg : 0 ≤ ∏ i : V, mixSite pE pP (x i) := by
        rw [← hfw]
        exact mul_nonneg (faultWeight_nonneg (fun _ => hpE0) (fun _ => hpE1) E)
          (faultWeight_nonneg (fun _ => hpP0) (fun _ => hpP1) F)
      have htilt_nonneg : 0 ≤ ∏ i ∈ C, mixTilt t (x i) :=
        prod_nonneg fun i _ => by unfold mixTilt; split_ifs <;> positivity
      split_ifs with hC
      · rw [hfw]
        suffices hge1 : 1 ≤ ∏ i ∈ C, mixTilt t (x i) by
          calc (∏ i : V, mixSite pE pP (x i))
              = (∏ i : V, mixSite pE pP (x i)) * 1 := (mul_one _).symm
            _ ≤ (∏ i : V, mixSite pE pP (x i)) * ∏ i ∈ C, mixTilt t (x i) :=
                mul_le_mul_of_nonneg_left hge1 hfw_nonneg
        have hpart : ∏ i ∈ C, mixTilt t (x i) =
            t ^ (((C \ E) ∩ F).card : ℤ) * t ^ (-(((C \ E) \ F).card : ℤ)) := by
          have h1 : ∀ i ∈ C, mixTilt t (x i) =
              t ^ (if i ∈ E then (0 : ℤ) else if i ∈ F then 1 else -1) := fun i _ => by
            unfold mixTilt
            by_cases hE : (x i).1 = true
            · have hiE : i ∈ E := mem_filter.mpr ⟨mem_univ i, hE⟩
              simp [hE, hiE]
            · have hiE : i ∉ E := by simp [E, hE]
              by_cases hF : (x i).2 = true
              · have hiF : i ∈ F := mem_filter.mpr ⟨mem_univ i, hF⟩
                simp [hE, hF, hiE, hiF]
              · have hiF : i ∉ F := by simp [F, hF]
                simp [hE, hF, hiE, hiF]
          have hprod_zpow : ∀ (S : Finset V) (g : V → ℤ),
              ∏ i ∈ S, t ^ g i = t ^ (∑ i ∈ S, g i) := by
            intro S g
            induction S using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ ht_pos.ne']
          rw [prod_congr rfl h1, hprod_zpow]
          have hsum_exp :
              (∑ i ∈ C, if i ∈ E then (0 : ℤ) else if i ∈ F then 1 else -1) =
                (((C \ E) ∩ F).card : ℤ) + -(((C \ E) \ F).card : ℤ) := by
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
            rw [← hA, ← hB, ← sub_eq_add_neg, ← sum_sub_distrib]
            refine sum_congr rfl fun i _ => ?_
            split_ifs <;> ring
          rw [hsum_exp, zpow_add₀ ht_pos.ne']
        rw [hpart, ← zpow_add₀ ht_pos.ne']
        have hdecomp : C.card = (C ∩ E).card + ((C \ E) ∩ F).card + ((C \ E) \ F).card := by
          have h1 := card_inter_add_card_sdiff C E
          have h2 := card_inter_add_card_sdiff (C \ E) F
          omega
        have hexp_nonneg : (0 : ℤ) ≤ (((C \ E) ∩ F).card : ℤ) + -(((C \ E) \ F).card : ℤ) := by
          omega
        exact one_le_zpow₀ ht_ge1 hexp_nonneg
      · exact mul_nonneg hfw_nonneg htilt_nonneg
    have hstep2 :
        (∑ x : V → Bool × Bool,
            (∏ i : V, mixSite pE pP (x i)) * ∏ i ∈ C, mixTilt t (x i)) =
          erasurePauliChernoffRate pE pP ^ C.card := by
      have hrew : ∀ x : V → Bool × Bool,
          (∏ i : V, mixSite pE pP (x i)) * ∏ i ∈ C, mixTilt t (x i) =
            ∏ i : V, mixSite pE pP (x i) * (if i ∈ C then mixTilt t (x i) else 1) := fun x => by
        rw [prod_mul_distrib, prod_ite, prod_const_one, mul_one]
        congr 1
        refine prod_congr ?_ fun _ _ => rfl
        ext i; simp
      simp_rw [hrew]
      rw [← Fintype.prod_sum
        (fun i c => mixSite pE pP c * (if i ∈ C then mixTilt t c else 1))]
      have hfac : ∀ i : V,
          (∑ c : Bool × Bool, mixSite pE pP c * (if i ∈ C then mixTilt t c else 1)) =
            if i ∈ C then erasurePauliChernoffRate pE pP else 1 := fun i => by
        by_cases hi : i ∈ C
        · simp only [hi, ↓reduceIte]
          exact sum_mixSite_mul_tilt hpP_pos hpP1'
        · simp only [hi, ↓reduceIte, mul_one]
          exact sum_mixSite pE pP
      simp_rw [hfac]
      rw [prod_ite, prod_const_one, mul_one, prod_const]
      congr 1
      have hEq : (univ.filter fun i : V => i ∈ C) = C := by ext i; simp
      rw [hEq]
    exact hstep1.trans_eq hstep2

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
        dkpRate z pE pP ^ d := by
  have hpP1 : pP ≤ 1 := by linarith
  have hw0 : ∀ p : Finset V × Finset V,
      0 ≤ faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 := fun p =>
    mul_nonneg (faultWeight_nonneg (fun _ => hpE0) (fun _ => hpE1) p.1)
      (faultWeight_nonneg (fun _ => hpP0) (fun _ => hpP1) p.2)
  have hunion :
      (∑ p : Finset V × Finset V with
          ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
            C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card,
          faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2) ≤
        ∑ C ∈ G.connectedClustersGE d,
          ∑ p : Finset V × Finset V with
            C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card,
            faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 := by
    calc _ ≤ ∑ p : Finset V × Finset V with
              ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
                C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card,
              ∑ C ∈ G.connectedClustersGE d,
                if C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card then
                  faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2
                else 0 := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨C, hCd, hCconn, hChalf⟩ := (mem_filter.mp hp).2
          calc faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2
              = if C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card then
                  faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2
                else 0 := (ite_eq_left hChalf).symm
            _ ≤ ∑ C' ∈ G.connectedClustersGE d,
                  if C'.card ≤ (C' ∩ p.1).card + 2 * ((C' \ p.1) ∩ p.2).card then
                    faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2
                  else 0 :=
                single_le_sum
                  (f := fun C' => if C'.card ≤ (C' ∩ p.1).card + 2 * ((C' \ p.1) ∩ p.2).card then
                    faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 else 0)
                  (fun _ _ => by split_ifs <;> [exact hw0 p; exact le_rfl])
                  (SimpleGraph.mem_connectedClustersGE.mpr ⟨hCd, hCconn⟩)
      _ ≤ ∑ p : Finset V × Finset V,
            ∑ C ∈ G.connectedClustersGE d,
              if C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card then
                faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2
              else 0 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
            sum_nonneg fun _ _ => by split_ifs <;> [exact hw0 p; exact le_rfl]
      _ = ∑ C ∈ G.connectedClustersGE d,
            ∑ p : Finset V × Finset V with
              C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card,
              faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 := by
          rw [sum_comm]
          refine sum_congr rfl fun C _ => ?_
          rw [sum_filter]
  have hgeom :
      (∑ C ∈ G.connectedClustersGE d,
          ∑ p : Finset V × Finset V with
            C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card,
            faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2) ≤
        (Fintype.card V : ℝ) / ((z - 2 : ℕ) : ℝ) *
          dkpRate z pE pP ^ d / (1 - dkpRate z pE pP) := by
    have hr' : SimpleGraph.fglK z * erasurePauliChernoffRate pE pP < 1 := hr
    have hK0 : 0 ≤ SimpleGraph.fglK z := (SimpleGraph.fglK_pos hz).le
    have hgeom' := BadFamily.sum_cluster_le_geom (G.connectedClustersGE d)
      (erasurePauliChernoffRate_nonneg hpE0 hpE1) (by positivity) hK0 hr'
      (fun C _ => sum_erasurePauli_halfFaulty_le C hpE0 hpE1 hpP0 hpP2)
      (fun _ hs => G.card_connectedClustersGE_filter_card_le_fglK hz hΔ hs)
      (fun _ hC => (SimpleGraph.mem_connectedClustersGE.mp hC).1)
    simpa only [dkpRate, mul_comm (SimpleGraph.fglK z)] using hgeom'
  refine (hunion.trans hgeom).trans_eq ?_
  have hz2 : (0 : ℝ) < ((z - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have h1 : 0 < 1 - dkpRate z pE pP := by linarith
  field_simp

end MixedPercolation

/-! ### Part 3: Sharp mixed decoding bounds (cluster-halving, min-weight, and heralded-erasure ML)
-/

namespace ErasureDecoder

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable {P : DistProblem Con Obs ι}

open scoped Classical in
/-- **Sharp mixed erasure + Pauli threshold for cluster-halving erasure decoders**:
under independent i.i.d. heralded erasures (`pE ∈ [0, 1]`) and Pauli faults (`pP ∈ [0, 1 / 2]`)
with `dkpRate z pE pP < 1`, the probability that there exists a fault vector supported in `E ∪ F`
causing logical failure of `dec` is at most
`|ι| / ((z - 2) (1 - dkpRate z pE pP)) * (dkpRate z pE pP) ^ d`. -/
theorem IsClusterHalving.prob_erasurePauliFail_iid_le_dkp {dec : ErasureDecoder P}
    (hdec : dec.IsClusterHalving) {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2)
    (hr : dkpRate z pE pP < 1) :
    ∑ p : Finset ι × Finset ι with
        ∃ f : ι → F2, F2.support f \ p.1 ⊆ p.2 ∧
          P.L *ᵥ (f + dec.decode p.1 (P.H *ᵥ f)) ≠ 0,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE pP)) *
        dkpRate z pE pP ^ d := by
  have hpP1 : pP ≤ 1 := by linarith
  have hsub :
      (univ.filter fun p : Finset ι × Finset ι =>
        ∃ f : ι → F2, F2.support f \ p.1 ⊆ p.2 ∧ P.L *ᵥ (f + dec.decode p.1 (P.H *ᵥ f)) ≠ 0) ⊆
      univ.filter fun p : Finset ι × Finset ι =>
        ∃ C : Finset ι, d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧
          C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card := by
    intro p hp
    obtain ⟨f, hcompat, hfail⟩ := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ p,
      hdec.exists_erasureHalfFaulty_cluster_of_fail hd hcompat hfail⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
      mul_nonneg (faultWeight_nonneg (fun _ => hpE0) (fun _ => hpE1) p.1)
        (faultWeight_nonneg (fun _ => hpP0) (fun _ => hpP1) p.2)).trans
    (P.adjGraph.prob_exists_erasureHalfFaulty_iid_le_dkp hz hΔ hpE0 hpE1 hpP0 hpP2 hr)

open scoped Classical in
/-- Minimum-weight specialization of `IsClusterHalving.prob_erasurePauliFail_iid_le_dkp`. -/
theorem IsMinWeight.prob_erasurePauliFail_iid_le_dkp {dec : ErasureDecoder P}
    (hmin : dec.IsMinWeight) {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2)
    (hr : dkpRate z pE pP < 1) :
    ∑ p : Finset ι × Finset ι with
        ∃ f : ι → F2, F2.support f \ p.1 ⊆ p.2 ∧
          P.L *ᵥ (f + dec.decode p.1 (P.H *ᵥ f)) ≠ 0,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE pP)) *
        dkpRate z pE pP ^ d :=
  hmin.isClusterHalving.prob_erasurePauliFail_iid_le_dkp hz hΔ hd hpE0 hpE1 hpP0 hpP2 hr

open scoped Classical in
/-- Exact-error form for a fixed fault vector `F2.indicator Φ` (the error is `Φ`, not worst-case
over `E`): specialized from `prob_erasurePauliFail_iid_le_dkp`. -/
theorem IsClusterHalving.prob_erasurePauliExactFail_iid_le_dkp {dec : ErasureDecoder P}
    (hdec : dec.IsClusterHalving) {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2)
    (hr : dkpRate z pE pP < 1) :
    ∑ p : Finset ι × Finset ι with
        P.L *ᵥ (F2.indicator p.2 + dec.decode p.1 (P.H *ᵥ F2.indicator p.2)) ≠ 0,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE pP)) *
        dkpRate z pE pP ^ d := by
  have hpP1 : pP ≤ 1 := by linarith
  have hsub :
      (univ.filter fun p : Finset ι × Finset ι =>
        P.L *ᵥ (F2.indicator p.2 + dec.decode p.1 (P.H *ᵥ F2.indicator p.2)) ≠ 0) ⊆
      univ.filter fun p : Finset ι × Finset ι =>
        ∃ f : ι → F2, F2.support f \ p.1 ⊆ p.2 ∧ P.L *ᵥ (f + dec.decode p.1 (P.H *ᵥ f)) ≠ 0 := by
    intro p hp
    refine mem_filter.mpr ⟨mem_univ p, F2.indicator p.2, ?_, (mem_filter.mp hp).2⟩
    rw [F2.support_indicator]
    exact sdiff_subset
  exact (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
      mul_nonneg (faultWeight_nonneg (fun _ => hpE0) (fun _ => hpE1) p.1)
        (faultWeight_nonneg (fun _ => hpP0) (fun _ => hpP1) p.2)).trans
    (hdec.prob_erasurePauliFail_iid_le_dkp hz hΔ hd hpE0 hpE1 hpP0 hpP2 hr)

/-! #### Maximum-Likelihood (ML) heralded-erasure decoding -/

open scoped Classical in
/-- An erasure decoder `dec` is **maximum-likelihood (ML)** with respect to joint erasure-fault
weights `w : Finset ι → Finset ι → ℝ` if it is consistent and, for every erasure set `E` and every
valid syndrome `s = P.H *ᵥ c`, the logical coset chosen by `dec.decode E s` maximizes total
`w E Φ`-weight among all consistent cosets. -/
def IsML (dec : ErasureDecoder P) (w : Finset ι → Finset ι → ℝ) : Prop :=
  dec.IsConsistent ∧
    ∀ (E : Finset ι) (s : Con → F2) (c : ι → F2), P.H *ᵥ c = s →
      ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧ P.L *ᵥ (F2.indicator Φ + c) = 0, w E Φ ≤
        ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧ P.L *ᵥ (F2.indicator Φ + dec.decode E s) = 0, w E Φ

/-- Canonical maximum-likelihood erasure decoder for `P` under joint weights `w E Φ`. -/
noncomputable def _root_.DistProblem.mlErasureDecoder (P : DistProblem Con Obs ι)
    (w : Finset ι → Finset ι → ℝ) : ErasureDecoder P where
  decode E s :=
    open Classical in
    if hs : (univ.filter fun c : ι → F2 => P.H *ᵥ c = s).Nonempty then
      Classical.choose <|
        Finset.exists_max_image (univ.filter fun c : ι → F2 => P.H *ᵥ c = s)
          (fun c => ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧ P.L *ᵥ (F2.indicator Φ + c) = 0, w E Φ) hs
    else
      0

/-- The canonical `P.mlErasureDecoder w` satisfies `ErasureDecoder.IsML w`. -/
theorem _root_.DistProblem.isML_mlErasureDecoder (P : DistProblem Con Obs ι)
    (w : Finset ι → Finset ι → ℝ) : (P.mlErasureDecoder w).IsML w := by
  classical
  constructor
  · intro E f
    have hs : (univ.filter fun c : ι → F2 => P.H *ᵥ c = P.H *ᵥ f).Nonempty :=
      ⟨f, mem_filter.mpr ⟨mem_univ f, rfl⟩⟩
    change P.H *ᵥ (if hs' : (univ.filter fun c : ι → F2 => P.H *ᵥ c = P.H *ᵥ f).Nonempty then
        Classical.choose (Finset.exists_max_image _ _ hs') else 0) = P.H *ᵥ f
    simp only [hs, ↓reduceDIte]
    exact (mem_filter.mp (Classical.choose_spec
      (Finset.exists_max_image (univ.filter fun c : ι → F2 => P.H *ᵥ c = P.H *ᵥ f)
        (fun c => ∑ Φ with P.H *ᵥ F2.indicator Φ = P.H *ᵥ f ∧
          P.L *ᵥ (F2.indicator Φ + c) = 0, w E Φ) hs)).1).2
  · intro E s c hc
    have hs : (univ.filter fun c' : ι → F2 => P.H *ᵥ c' = s).Nonempty :=
      ⟨c, mem_filter.mpr ⟨mem_univ c, hc⟩⟩
    have hspec := Classical.choose_spec
      (Finset.exists_max_image (univ.filter fun c' : ι → F2 => P.H *ᵥ c' = s)
        (fun c' => ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧
          P.L *ᵥ (F2.indicator Φ + c') = 0, w E Φ) hs)
    have hdec : (P.mlErasureDecoder w).decode E s = Classical.choose
        (Finset.exists_max_image (univ.filter fun c' : ι → F2 => P.H *ᵥ c' = s)
          (fun c' => ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧
            P.L *ᵥ (F2.indicator Φ + c') = 0, w E Φ) hs) := by
      change (if hs' : (univ.filter fun c' : ι → F2 => P.H *ᵥ c' = s).Nonempty then _ else 0) = _
      simp only [hs, ↓reduceDIte]
    rw [hdec]
    exact hspec.2 c (mem_filter.mpr ⟨mem_univ c, hc⟩)

open scoped Classical in
/-- **Heralded-erasure ML optimality**: under any joint weight `w : Finset ι → Finset ι → ℝ`,
any ML erasure decoder `dec` has logical failure weight at most that of every consistent erasure
decoder `dec'`. -/
theorem IsML.prob_erasurePauliFail_le {dec dec' : ErasureDecoder P}
    {w : Finset ι → Finset ι → ℝ} (hml : dec.IsML w) (hcons : dec'.IsConsistent) :
    ∑ p : Finset ι × Finset ι with
        P.L *ᵥ (F2.indicator p.2 + dec.decode p.1 (P.H *ᵥ F2.indicator p.2)) ≠ 0, w p.1 p.2 ≤
      ∑ p : Finset ι × Finset ι with
        P.L *ᵥ (F2.indicator p.2 + dec'.decode p.1 (P.H *ᵥ F2.indicator p.2)) ≠ 0, w p.1 p.2 := by
  have hrew : ∀ d : ErasureDecoder P,
      (∑ p : Finset ι × Finset ι with
          P.L *ᵥ (F2.indicator p.2 + d.decode p.1 (P.H *ᵥ F2.indicator p.2)) ≠ 0, w p.1 p.2) =
        ∑ E : Finset ι,
          ∑ Φ with P.L *ᵥ (F2.indicator Φ + d.decode E (P.H *ᵥ F2.indicator Φ)) ≠ 0, w E Φ := by
    intro d
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun E _ => ?_
    rw [sum_filter]
  rw [hrew dec, hrew dec']
  refine sum_le_sum fun E _ => ?_
  have hdE_ml : Decoder.IsML (⟨dec.decode E⟩ : Decoder P) (w E) :=
    ⟨fun f => hml.1 E f, fun s c hc => hml.2 E s c hc⟩
  have hdE'_cons : Decoder.IsConsistent (⟨dec'.decode E⟩ : Decoder P) := fun f => hcons E f
  simpa using hdE_ml.prob_logicalFail_le hdE'_cons

open scoped Classical in
/-- **Sharp mixed erasure + Pauli threshold for ML heralded-erasure decoding**:
under independent i.i.d. erasures (`pE ∈ [0, 1]`) and Pauli faults (`pP ∈ [0, 1 / 2]`) with
`dkpRate z pE pP < 1`, any ML erasure decoder has logical failure probability at most
`|ι| / ((z - 2) (1 - dkpRate z pE pP)) * (dkpRate z pE pP) ^ d`. -/
theorem IsML.prob_erasurePauliFail_iid_le_dkp {dec : ErasureDecoder P}
    {z d : ℕ} (hz : 3 ≤ z) (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z)
    (hd : P.DistGE d)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2)
    (hr : dkpRate z pE pP < 1)
    (hml : dec.IsML (fun E Φ => faultWeight (fun _ => pE) E * faultWeight (fun _ => pP) Φ)) :
    ∑ p : Finset ι × Finset ι with
        P.L *ᵥ (F2.indicator p.2 + dec.decode p.1 (P.H *ᵥ F2.indicator p.2)) ≠ 0,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE pP)) *
        dkpRate z pE pP ^ d :=
  (hml.prob_erasurePauliFail_le P.isMinWeight_minWeightErasureDecoder.1).trans
    (P.isMinWeight_minWeightErasureDecoder.isClusterHalving.prob_erasurePauliExactFail_iid_le_dkp
      hz hΔ hd hpE0 hpE1 hpP0 hpP2 hr)

end ErasureDecoder

/-! ### Part 4: `(r, c)`-LDPC CSS codes under mixed heralded erasures + depolarizing noise -/

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- Sharp `(r, c)`-LDPC CSS `X`-sector mixed erasure + Pauli threshold
(`dkpRate ((r - 1) c) pE pP < 1`) for any erasure-cluster-halving decoder. -/
theorem prob_xErasurePauliFail_iid_le_of_ldpc_dkp {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {dec : ErasureDecoder (C.xDistProblem HZ)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcol : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hd : C.XDistGE d)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2)
    (hr : dkpRate ((r - 1) * c) pE pP < 1) :
    ∑ p : Finset ι × Finset ι with
        F2.indicator p.2 + dec.decode p.1 (HZ *ᵥ F2.indicator p.2) ∉ C.C_X,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - dkpRate ((r - 1) * c) pE pP)) *
        dkpRate ((r - 1) * c) pE pP ^ d := by
  have hEq :
      (univ.filter fun p : Finset ι × Finset ι =>
        F2.indicator p.2 + dec.decode p.1 (HZ *ᵥ F2.indicator p.2) ∉ C.C_X) =
      univ.filter fun p : Finset ι × Finset ι =>
        (C.xDistProblem HZ).L *ᵥ
          (F2.indicator p.2 + dec.decode p.1 ((C.xDistProblem HZ).H *ᵥ F2.indicator p.2)) ≠ 0 := by
    ext p
    simp only [mem_filter, mem_univ, true_and, xDistProblem_H, ne_eq,
      xDistProblem_L_mulVec_eq_zero_iff]
  rw [hEq]
  exact hdec.prob_erasurePauliExactFail_iid_le_dkp hrc
    ((C.xDistProblem HZ).degree_adjGraph_le hrow hcol)
    ((C.distGE_xDistProblem_iff hZ d).2 hd) hpE0 hpE1 hpP0 hpP2 hr

open scoped Classical in
/-- Sharp `(r, c)`-LDPC CSS `Z`-sector mixed erasure + Pauli threshold
(`dkpRate ((r - 1) c) pE pP < 1`) for any erasure-cluster-halving decoder. -/
theorem prob_zErasurePauliFail_iid_le_of_ldpc_dkp {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {dec : ErasureDecoder (C.zDistProblem HX)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HX.row k) ≤ r) (hcol : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hd : C.ZDistGE d)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2)
    (hr : dkpRate ((r - 1) * c) pE pP < 1) :
    ∑ p : Finset ι × Finset ι with
        F2.indicator p.2 + dec.decode p.1 (HX *ᵥ F2.indicator p.2) ∉ C.C_Z,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - dkpRate ((r - 1) * c) pE pP)) *
        dkpRate ((r - 1) * c) pE pP ^ d :=
  C.dual.prob_xErasurePauliFail_iid_le_of_ldpc_dkp hX hdec hrow hcol hrc hd hpE0 hpE1 hpP0 hpP2 hr

private theorem sum_depolWeight_x_event' (p : ℝ) (P : (ι → F2) → Prop) [DecidablePred P] :
    ∑ e : Symp ι F2 with P (Symp.x e), depolWeight p e =
      ∑ Φ : Finset ι with P (F2.indicator Φ), faultWeight (fun _ => 2 * p / 3) Φ := by
  rw [← sum_fiberwise_of_maps_to (g := fun e : Symp ι F2 => Symp.x e)
    (t := univ.filter P) (fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩)]
  have hfib : ∀ x ∈ univ.filter P,
      (∑ e ∈ (univ.filter fun e : Symp ι F2 => P (Symp.x e)).filter (fun e => Symp.x e = x),
          depolWeight p e) =
        faultWeight (fun _ => 2 * p / 3) (F2.support x) := fun x hx => by
    have hfilt : (univ.filter fun e : Symp ι F2 => P (Symp.x e)).filter (fun e => Symp.x e = x) =
        univ.filter fun e : Symp ι F2 => Symp.x e = x := by
      ext e
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (mem_filter.mp hx).2, h⟩⟩
    rw [hfilt]
    exact sum_depolWeight_x_marginal p x
  rw [sum_congr rfl hfib]
  refine Finset.sum_bij (fun x _ => F2.support x) ?_ ?_ ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hEq : F2.indicator (F2.support x) = x := by
      funext i
      by_cases hi : x i = 0
      · simp [hi]
      · simp [F2.eq_one_of_ne_zero hi]
    rw [hEq]
    exact (mem_filter.mp hx).2
  · intro x₁ _ x₂ _ hEq
    funext i
    have hiff : i ∈ F2.support x₁ ↔ i ∈ F2.support x₂ := by rw [hEq]
    by_cases h1 : x₁ i = 0
    · have h2 : x₂ i = 0 := not_not.1 (F2.mem_support.not.1 (hiff.not.1 (by simp [h1])))
      rw [h1, h2]
    · have h2 : x₂ i ≠ 0 := F2.mem_support.1 (hiff.1 (F2.mem_support.2 h1))
      rw [F2.eq_one_of_ne_zero h1, F2.eq_one_of_ne_zero h2]
  · intro Φ hΦ
    exact ⟨F2.indicator Φ, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hΦ).2⟩,
      F2.support_indicator Φ⟩
  · intro _ _; rfl

private theorem sum_depolWeight_z_event' (p : ℝ) (P : (ι → F2) → Prop) [DecidablePred P] :
    ∑ e : Symp ι F2 with P (Symp.z e), depolWeight p e =
      ∑ Φ : Finset ι with P (F2.indicator Φ), faultWeight (fun _ => 2 * p / 3) Φ := by
  rw [← sum_fiberwise_of_maps_to (g := fun e : Symp ι F2 => Symp.z e)
    (t := univ.filter P) (fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩)]
  have hfib : ∀ z ∈ univ.filter P,
      (∑ e ∈ (univ.filter fun e : Symp ι F2 => P (Symp.z e)).filter (fun e => Symp.z e = z),
          depolWeight p e) =
        faultWeight (fun _ => 2 * p / 3) (F2.support z) := fun z hz => by
    have hfilt : (univ.filter fun e : Symp ι F2 => P (Symp.z e)).filter (fun e => Symp.z e = z) =
        univ.filter fun e : Symp ι F2 => Symp.z e = z := by
      ext e
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (mem_filter.mp hz).2, h⟩⟩
    rw [hfilt]
    exact sum_depolWeight_z_marginal p z
  rw [sum_congr rfl hfib]
  refine Finset.sum_bij (fun z _ => F2.support z) ?_ ?_ ?_ ?_
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hEq : F2.indicator (F2.support z) = z := by
      funext i
      by_cases hi : z i = 0
      · simp [hi]
      · simp [F2.eq_one_of_ne_zero hi]
    rw [hEq]
    exact (mem_filter.mp hz).2
  · intro z₁ _ z₂ _ hEq
    funext i
    have hiff : i ∈ F2.support z₁ ↔ i ∈ F2.support z₂ := by rw [hEq]
    by_cases h1 : z₁ i = 0
    · have h2 : z₂ i = 0 := not_not.1 (F2.mem_support.not.1 (hiff.not.1 (by simp [h1])))
      rw [h1, h2]
    · have h2 : z₂ i ≠ 0 := F2.mem_support.1 (hiff.1 (F2.mem_support.2 h1))
      rw [F2.eq_one_of_ne_zero h1, F2.eq_one_of_ne_zero h2]
  · intro Φ hΦ
    exact ⟨F2.indicator Φ, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hΦ).2⟩,
      F2.support_indicator Φ⟩
  · intro _ _; rfl

open scoped Classical in
/-- **Sharp mixed heralded-erasure + depolarizing threshold on `(r, c)`-LDPC CSS codes**
(Dumer–Kovalev–Pryadko, arXiv:1412.6172v1):
under independent i.i.d. heralded erasures (`pE ∈ [0, 1]`) and single-qubit depolarizing errors
(`p ∈ [0, 3 / 4]`) below `dkpRate ((r - 1) * c) pE (2 * p / 3) < 1` (equivalently
`pE + (1 - pE) * √(4 (2 p / 3) (1 - 2 p / 3)) < p₀ * (1 - p₀)^{z - 2}` with
`z = (r - 1) c ≥ 3`, `p₀ = (z - 1)⁻¹`), independent `X`/`Z` erasure-cluster-halving decoding fails
logically with probability at most
`2 |ι| / ((z - 2) (1 - ρ)) * ρ ^ d`, `ρ = dkpRate ((r - 1) * c) pE (2 * p / 3)`. -/
theorem prob_erasureDepolFail_le_of_ldpc_dkp {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {decX : ErasureDecoder (C.xDistProblem HZ)} (hdecX : decX.IsClusterHalving)
    {decZ : ErasureDecoder (C.zDistProblem HX)} (hdecZ : decZ.IsClusterHalving)
    {r c d : ℕ}
    (hrowX : ∀ k, hammingNorm (HX.row k) ≤ r) (hcolX : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrowZ : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcolZ : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hdX : C.XDistGE d) (hdZ : C.ZDistGE d)
    {pE p : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4)
    (hr : dkpRate ((r - 1) * c) pE (2 * p / 3) < 1) :
    ∑ q : Finset ι × Symp ι F2 with
        q.2 + Symp.mk (decX.decode q.1 (HZ *ᵥ Symp.x q.2))
            (decZ.decode q.1 (HX *ᵥ Symp.z q.2)) ∉ C.toStabCode.hat,
        faultWeight (fun _ => pE) q.1 * depolWeight p q.2 ≤
      2 * (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - dkpRate ((r - 1) * c) pE (2 * p / 3))) *
        dkpRate ((r - 1) * c) pE (2 * p / 3) ^ d := by
  have hp1 : p ≤ 1 := by linarith
  have hw0 : ∀ q : Finset ι × Symp ι F2,
      0 ≤ faultWeight (fun _ => pE) q.1 * depolWeight p q.2 := fun q =>
    mul_nonneg (faultWeight_nonneg (fun _ => hpE0) (fun _ => hpE1) q.1)
      (depolWeight_nonneg hp0 hp1 q.2)
  let SX := univ.filter fun q : Finset ι × Symp ι F2 =>
    Symp.x q.2 + decX.decode q.1 (HZ *ᵥ Symp.x q.2) ∉ C.C_X
  let SZ := univ.filter fun q : Finset ι × Symp ι F2 =>
    Symp.z q.2 + decZ.decode q.1 (HX *ᵥ Symp.z q.2) ∉ C.C_Z
  have hsub :
      (univ.filter fun q : Finset ι × Symp ι F2 =>
        q.2 + Symp.mk (decX.decode q.1 (HZ *ᵥ Symp.x q.2))
            (decZ.decode q.1 (HX *ᵥ Symp.z q.2)) ∉ C.toStabCode.hat) ⊆ SX ∪ SZ := by
    intro q hq
    have hnot := (mem_filter.mp hq).2
    rw [CSSCode.mem_hat_toStabCode] at hnot
    rcases not_and_or.mp hnot with hx | hz
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ q, hx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ q, hz⟩)
  have hunion :
      (∑ q ∈ SX ∪ SZ, faultWeight (fun _ => pE) q.1 * depolWeight p q.2) ≤
        (∑ q ∈ SX, faultWeight (fun _ => pE) q.1 * depolWeight p q.2) +
        (∑ q ∈ SZ, faultWeight (fun _ => pE) q.1 * depolWeight p q.2) := by
    have h0 : 0 ≤ ∑ q ∈ SX ∩ SZ, faultWeight (fun _ => pE) q.1 * depolWeight p q.2 :=
      sum_nonneg fun q _ => hw0 q
    have hui := sum_union_inter (s₁ := SX) (s₂ := SZ)
      (f := fun q : Finset ι × Symp ι F2 => faultWeight (fun _ => pE) q.1 * depolWeight p q.2)
    linarith
  have hXeq :
      (∑ q ∈ SX, faultWeight (fun _ => pE) q.1 * depolWeight p q.2) =
        ∑ q : Finset ι × Finset ι with
          F2.indicator q.2 + decX.decode q.1 (HZ *ᵥ F2.indicator q.2) ∉ C.C_X,
          faultWeight (fun _ => pE) q.1 * faultWeight (fun _ => 2 * p / 3) q.2 := by
    dsimp only [SX]
    rw [sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun E _ => ?_
    dsimp only
    rw [← sum_filter, ← sum_filter, ← mul_sum, ← mul_sum]
    congr 1
    exact sum_depolWeight_x_event' p (fun x => x + decX.decode E (HZ *ᵥ x) ∉ C.C_X)
  have hZeq :
      (∑ q ∈ SZ, faultWeight (fun _ => pE) q.1 * depolWeight p q.2) =
        ∑ q : Finset ι × Finset ι with
          F2.indicator q.2 + decZ.decode q.1 (HX *ᵥ F2.indicator q.2) ∉ C.C_Z,
          faultWeight (fun _ => pE) q.1 * faultWeight (fun _ => 2 * p / 3) q.2 := by
    dsimp only [SZ]
    rw [sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun E _ => ?_
    dsimp only
    rw [← sum_filter, ← sum_filter, ← mul_sum, ← mul_sum]
    congr 1
    exact sum_depolWeight_z_event' p (fun z => z + decZ.decode E (HX *ᵥ z) ∉ C.C_Z)
  have hXbound := C.prob_xErasurePauliFail_iid_le_of_ldpc_dkp hZ hdecX hrowZ hcolZ hrc hdX
    hpE0 hpE1 (by linarith) (by linarith) hr
  have hZbound := C.prob_zErasurePauliFail_iid_le_of_ldpc_dkp hX hdecZ hrowX hcolX hrc hdZ
    hpE0 hpE1 (by linarith) (by linarith) hr
  calc ∑ q : Finset ι × Symp ι F2 with
          q.2 + Symp.mk (decX.decode q.1 (HZ *ᵥ Symp.x q.2))
              (decZ.decode q.1 (HX *ᵥ Symp.z q.2)) ∉ C.toStabCode.hat,
          faultWeight (fun _ => pE) q.1 * depolWeight p q.2
      ≤ ∑ q ∈ SX ∪ SZ, faultWeight (fun _ => pE) q.1 * depolWeight p q.2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hw0 q
    _ ≤ (∑ q ∈ SX, faultWeight (fun _ => pE) q.1 * depolWeight p q.2) +
        (∑ q ∈ SZ, faultWeight (fun _ => pE) q.1 * depolWeight p q.2) := hunion
    _ ≤ 2 * (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - dkpRate ((r - 1) * c) pE (2 * p / 3))) *
        dkpRate ((r - 1) * c) pE (2 * p / 3) ^ d := by
        rw [hXeq, hZeq]
        refine (add_le_add hXbound hZbound).trans_eq ?_
        ring

open scoped Classical in
/-- **Asymptotic Dumer–Kovalev–Pryadko mixed erasure + depolarizing threshold**:
for any `(r, c)`-LDPC CSS family with `(r - 1) c ≥ 3` and `|ι m| * ρ ^ (d m) → 0` for all
`ρ ∈ [0, 1)`, below `dkpRate ((r - 1) * c) pE (2 * p / 3) < 1`, logical failure of any
erasure-cluster-halving decoders tends to `0`. -/
theorem tendsto_erasureDepolFail_zero_of_ldpc_dkp {ιF ρXF ρZF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)]
    [∀ m, Fintype (ρXF m)] [∀ m, Fintype (ρZF m)]
    (C : ∀ m, CSSCode (ιF m))
    (HX : ∀ m, Matrix (ρXF m) (ιF m) F2) (hX : ∀ m, LinearCode.ofGenerator (HX m) = (C m).C_X)
    (HZ : ∀ m, Matrix (ρZF m) (ιF m) F2) (hZ : ∀ m, LinearCode.ofGenerator (HZ m) = (C m).C_Z)
    (decX : ∀ m, ErasureDecoder ((C m).xDistProblem (HZ m)))
    (hdecX : ∀ m, (decX m).IsClusterHalving)
    (decZ : ∀ m, ErasureDecoder ((C m).zDistProblem (HX m)))
    (hdecZ : ∀ m, (decZ m).IsClusterHalving)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrowX : ∀ m k, hammingNorm ((HX m).row k) ≤ r)
    (hcolX : ∀ m i, hammingNorm ((HX m).col i) ≤ c)
    (hrowZ : ∀ m k, hammingNorm ((HZ m).row k) ≤ r)
    (hcolZ : ∀ m i, hammingNorm ((HZ m).col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hdX : ∀ m, (C m).XDistGE (d m)) (hdZ : ∀ m, (C m).ZDistGE (d m))
    {pE p : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4)
    (hr : dkpRate ((r - 1) * c) pE (2 * p / 3) < 1)
    (hgrow : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      Filter.Tendsto (fun m => (Fintype.card (ιF m) : ℝ) * ρ ^ d m) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun m => ∑ q : Finset (ιF m) × Symp (ιF m) F2 with
          q.2 + Symp.mk ((decX m).decode q.1 (HZ m *ᵥ Symp.x q.2))
              ((decZ m).decode q.1 (HX m *ᵥ Symp.z q.2)) ∉ (C m).toStabCode.hat,
          faultWeight (fun _ => pE) q.1 * depolWeight p q.2)
      Filter.atTop (nhds 0) := by
  let ρ : ℝ := dkpRate ((r - 1) * c) pE (2 * p / 3)
  let K : ℝ := 2 / ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - ρ))
  have hρ0 : 0 ≤ ρ := dkpRate_nonneg hrc hpE0 hpE1
  have hupper : Filter.Tendsto (fun m => K * ((Fintype.card (ιF m) : ℝ) * ρ ^ d m))
      Filter.atTop (nhds 0) := by
    simpa using (hgrow ρ hρ0 hr).const_mul K
  refine squeeze_zero (fun m => sum_nonneg fun q _ =>
      mul_nonneg (faultWeight_nonneg (fun _ => hpE0) (fun _ => hpE1) q.1)
        (depolWeight_nonneg hp0 (by linarith) q.2))
    (fun m => ?_) hupper
  have h := (C m).prob_erasureDepolFail_le_of_ldpc_dkp (hX m) (hZ m) (hdecX m) (hdecZ m)
    (hrowX m) (hcolX m) (hrowZ m) (hcolZ m) hrc (hdX m) (hdZ m) hpE0 hpE1 hp0 hp34 hr
  simpa only [K, ρ, div_mul_eq_mul_div, mul_div_assoc, mul_assoc, mul_comm, mul_left_comm] using h

open scoped Classical in
/-- **Superlogarithmic-distance specialization of `tendsto_erasureDepolFail_zero_of_ldpc_dkp`**. -/
theorem tendsto_erasureDepolFail_zero_of_superlog_dkp {ιF ρXF ρZF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)]
    [∀ m, Fintype (ρXF m)] [∀ m, Fintype (ρZF m)]
    (C : ∀ m, CSSCode (ιF m)) (hn : ∀ m, 2 ≤ Fintype.card (ιF m))
    (HX : ∀ m, Matrix (ρXF m) (ιF m) F2) (hX : ∀ m, LinearCode.ofGenerator (HX m) = (C m).C_X)
    (HZ : ∀ m, Matrix (ρZF m) (ιF m) F2) (hZ : ∀ m, LinearCode.ofGenerator (HZ m) = (C m).C_Z)
    (decX : ∀ m, ErasureDecoder ((C m).xDistProblem (HZ m)))
    (hdecX : ∀ m, (decX m).IsClusterHalving)
    (decZ : ∀ m, ErasureDecoder ((C m).zDistProblem (HX m)))
    (hdecZ : ∀ m, (decZ m).IsClusterHalving)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrowX : ∀ m k, hammingNorm ((HX m).row k) ≤ r)
    (hcolX : ∀ m i, hammingNorm ((HX m).col i) ≤ c)
    (hrowZ : ∀ m k, hammingNorm ((HZ m).row k) ≤ r)
    (hcolZ : ∀ m i, hammingNorm ((HZ m).col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hdX : ∀ m, (C m).XDistGE (d m)) (hdZ : ∀ m, (C m).ZDistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    {pE p : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4)
    (hr : dkpRate ((r - 1) * c) pE (2 * p / 3) < 1)
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (ιF m) : ℝ)) Filter.atTop Filter.atTop)
    (hd_top : Filter.Tendsto (fun m => (d m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => ∑ q : Finset (ιF m) × Symp (ιF m) F2 with
          q.2 + Symp.mk ((decX m).decode q.1 (HZ m *ᵥ Symp.x q.2))
              ((decZ m).decode q.1 (HX m *ᵥ Symp.z q.2)) ∉ (C m).toStabCode.hat,
          faultWeight (fun _ => pE) q.1 * depolWeight p q.2)
      Filter.atTop (nhds 0) := by
  refine tendsto_erasureDepolFail_zero_of_ldpc_dkp C HX hX HZ hZ decX hdecX decZ hdecZ d
    hrowX hcolX hrowZ hcolZ hrc hdX hdZ hpE0 hpE1 hp0 hp34 hr fun ρ hρ0 hρ1 => ?_
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · have hzero : ∀ m, (Fintype.card (ιF m) : ℝ) * (0 : ℝ) ^ d m = 0 := fun m => by
      rw [zero_pow (by have := hd1 m; omega), mul_zero]
    simp only [hzero]
    exact tendsto_const_nhds
  · have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ1
    set α : ℝ := -Real.log ρ
    have hα_pos : 0 < α := neg_pos.2 hlogρ_neg
    have hev : ∀ᶠ m in Filter.atTop,
        (Fintype.card (ιF m) : ℝ) * ρ ^ d m ≤ Real.exp (-(α / 2) * (d m : ℝ)) := by
      have h1 := hsuper.eventually (Filter.eventually_ge_atTop (2 / α))
      filter_upwards [h1] with m hm
      have hn_ge2 : (2 : ℝ) ≤ (Fintype.card (ιF m) : ℝ) := by exact_mod_cast hn m
      have hlogn_pos : 0 < Real.log (Fintype.card (ιF m) : ℝ) := Real.log_pos (by linarith)
      have hdm : 2 / α * Real.log (Fintype.card (ιF m) : ℝ) ≤ (d m : ℝ) :=
        (le_div_iff₀ hlogn_pos).1 hm
      have hlog_le : Real.log (Fintype.card (ιF m) : ℝ) ≤ (α / 2) * (d m : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hdm (by positivity : (0 : ℝ) ≤ α / 2)
        have hlhs : α / 2 * (2 / α * Real.log (Fintype.card (ιF m) : ℝ)) =
            Real.log (Fintype.card (ιF m) : ℝ) := by field_simp [hα_pos.ne']
        linarith
      have hpow_eq : (Fintype.card (ιF m) : ℝ) * ρ ^ d m =
          Real.exp (Real.log (Fintype.card (ιF m) : ℝ) - α * (d m : ℝ)) := by
        rw [Real.exp_sub, Real.exp_log (by linarith), show α * (d m : ℝ) = -((d m : ℝ) * Real.log ρ)
          by simp [α]; ring, Real.exp_neg, div_inv_eq_mul, Real.exp_natCast_mul,
          Real.exp_log hρ_pos]
      rw [hpow_eq]
      exact Real.exp_le_exp.2 (by linarith)
    have hupper : Filter.Tendsto (fun m => Real.exp (-(α / 2) * (d m : ℝ)))
        Filter.atTop (nhds 0) := by
      have hneg : Filter.Tendsto (fun m => -(α / 2) * (d m : ℝ)) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hd_top
      exact Real.tendsto_exp_atBot.comp hneg
    exact squeeze_zero' (Filter.Eventually.of_forall fun m => by positivity) hev hupper

end CSSCode
