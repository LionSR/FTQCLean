/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Walks.SitePercolation
import FTQCLean.FT.Counting.Peierls
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalCounting

/-!
# Kovalev–Pryadko sharp site-percolation threshold and LDPC rate bound (`K2`, `K3`, `K4`)

This module combines the sharp site-percolation cluster tail
(`FTQCLean.ForMathlib.Combinatorics.Walks.SitePercolation`) with stabilizer erasure correction
(`FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalCounting`) and Peierls cluster decoding
(`FTQCLean.FT.Counting.Peierls`) to establish:

1. **Kovalev–Pryadko Lemma 2 & Theorem 1 at the exact threshold `p < (z - 1)⁻¹`**:
   under independent heralded erasures of rate `p < (z - 1)⁻¹` (`z ≥ 3`), every
   erasure-cluster-halving (in particular, minimum-weight) decoder on a distance problem of max
   adjacency degree `≤ z` and distance `≥ d ≥ 1` fails with probability at most
   `|ι| * ((1 - p)² (z - 1) / (z - 2)²) * sitePercRate z p ^ d` with `sitePercRate z p < 1`
   (`ErasureDecoder.IsClusterHalving.prob_logicalFail_iid_le_sitePercRate`,
   `CSSCode.prob_xErasureLogicalFail_iid_le_of_ldpc_sharp`,
   `CSSCode.prob_zErasureLogicalFail_iid_le_of_ldpc_sharp`,
   `CSSCode.prob_not_correctsErasure_iid_le_of_ldpc_sharp`). This improves the erasure threshold
   on `(r, c)`-LDPC CSS codes from Peierls' `(e (r - 1) c)⁻¹` to the sharp `((r - 1) c - 1)⁻¹`.
2. **Disjoint-erasure Singleton bound and finite-`n` erasure capacity converse**:
   for every stabilizer code `S` on `ι` and any two disjoint erasure-correctable regions `E₁, E₂`,
   `S.numLogical ≤ |ι| - |E₁| - |E₂|` (`StabCode.numLogical_le_sub_card_of_disjoint_erasure`),
   yielding via a ternary disjoint coupling the non-asymptotic erasure capacity converse
   `S.numLogical / |ι| ≤ 1 - 2 p + 2 * P_fail(S, p)` for every `0 ≤ p ≤ 1 / 2`
   (`StabCode.numLogical_le_erasure_capacity`, `StabCode.rate_le_erasure_capacity`).
3. **Kovalev–Pryadko Consequence (`K4`)**:
   for any `(r, c)`-LDPC CSS code with `z = (r - 1) c ≥ 3` and distance `d ≥ 1`,
   `k / n ≤ 1 - 2 p + 4 n ((1 - p)² (z - 1) / (z - 2)²) sitePercRate z p ^ d` for every
   `0 ≤ p < (z - 1)⁻¹` (`CSSCode.rate_le_one_sub_two_mul_add_sitePercRate`); for any family with
   superlogarithmic distance (`d_m / log n_m → ∞`), `limsup (k_m / n_m) ≤ 1 - 2 / (z - 1)`
   (`CSSCode.limsup_rate_le_one_sub_two_div_pred`,
   `CSSCode.limsup_rate_le_one_sub_two_div_pred_of_superlog`), and in particular rate `→ 0` when
   `(r - 1) c ≤ 3` (`CSSCode.tendsto_rate_zero_of_adjDeg_three`).

Sources:
* A. A. Kovalev and L. P. Pryadko, *Fault-Tolerance of "Bad" Quantum Low-Density Parity Check
  Codes*, PRA 87, 020304 (2013), arXiv:1208.2317v2, Lemma 2, Theorem 1, and Consequence (rate
  bound via site percolation and quantum erasure capacity).
* N. Delfosse and G. Zémor, *Upper bounds on the rate of low density stabilizer codes for the
  quantum erasure channel*, QIC 13, 793–826 (2013), arXiv:1205.7036, §2–3.
-/

open Finset Matrix Module

/-! ### Part 1: Sharp `p < (z - 1)⁻¹` i.i.d. erasure threshold (KP Lemma 2 & Theorem 1) -/

namespace ErasureDecoder

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable {P : DistProblem Con Obs ι}

open scoped Classical in
/-- **Kovalev–Pryadko Theorem 1 at the sharp site-percolation threshold `p < (z - 1)⁻¹`**:
for any distance problem `P` of max adjacency degree `≤ z` (`3 ≤ z`) and `P.DistGE d` (`1 ≤ d`),
under pure i.i.d. heralded erasures `faultWeight (fun _ => p)` with `0 ≤ p < (z - 1)⁻¹`, any
erasure-cluster-halving decoder fails logically on some error supported in `E` with probability
at most `|ι| * ((1 - p)² (z - 1) / (z - 2)²) * sitePercRate z p ^ d`. -/
theorem IsClusterHalving.prob_logicalFail_iid_le_sitePercRate {dec : ErasureDecoder P}
    (hdec : dec.IsClusterHalving) {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < (((z - 1 : ℕ) : ℝ))⁻¹) :
    ∑ E with ∃ f : ι → F2, F2.support f ⊆ E ∧
        P.L *ᵥ (f + dec.decode E (P.H *ᵥ f)) ≠ 0, faultWeight (fun _ => p) E ≤
      (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate z p ^ d := by
  have hz1 : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hp1 : p ≤ 1 := (hp.trans_le (by
    rw [inv_le_one₀ hz1]; exact_mod_cast (show 1 ≤ z - 1 by omega))).le
  have hsub : (univ.filter fun E : Finset ι =>
        ∃ f : ι → F2, F2.support f ⊆ E ∧ P.L *ᵥ (f + dec.decode E (P.H *ᵥ f)) ≠ 0) ⊆
      univ.filter fun E : Finset ι =>
        ∃ C : Finset ι, d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧ C ⊆ E := by
    intro E hE
    obtain ⟨f, hfE, hfail⟩ := (mem_filter.mp hE).2
    have hcompat : F2.support f \ E ⊆ ∅ := by
      intro i hi
      exact absurd (hfE (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2
    obtain ⟨C, hCd, hCconn, hChalf⟩ :=
      hdec.exists_erasureHalfFaulty_cluster_of_fail hd hcompat hfail
    simp only [inter_empty, card_empty, mul_zero, add_zero] at hChalf
    have hCE : C ⊆ E := by
      have hcard_eq : (C ∩ E).card = C.card := le_antisymm (card_le_card inter_subset_left) hChalf
      have hEq : C ∩ E = C := eq_of_subset_of_card_le inter_subset_left hcard_eq.ge
      rw [← hEq]
      exact inter_subset_right
    exact mem_filter.mpr ⟨mem_univ E, C, hCd, hCconn, hCE⟩
  calc ∑ E with ∃ f : ι → F2, F2.support f ⊆ E ∧
          P.L *ᵥ (f + dec.decode E (P.H *ᵥ f)) ≠ 0, faultWeight (fun _ => p) E
      ≤ ∑ E with ∃ C : Finset ι, d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧ C ⊆ E,
          faultWeight (fun _ => p) E :=
        sum_le_sum_of_subset_of_nonneg hsub fun E _ _ =>
          faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) E
    _ = ∑ E with ∃ C : Finset ι, d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧ C ⊆ E,
          p ^ E.card * (1 - p) ^ (Fintype.card ι - E.card) := by
        refine sum_congr rfl fun E _ => faultWeight_eq_pow p E
    _ ≤ (Fintype.card ι : ℝ) *
          ((1 - p) ^ 2 * ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) ^ 2) *
          SimpleGraph.sitePercRate z p ^ d :=
        P.adjGraph.prob_exists_connectedFinset_subset_le_sitePercRate hz hd1 hΔ hp0 hp

open scoped Classical in
/-- Minimum-weight specialization of `IsClusterHalving.prob_logicalFail_iid_le_sitePercRate`. -/
theorem IsMinWeight.prob_logicalFail_iid_le_sitePercRate {dec : ErasureDecoder P}
    (hmin : dec.IsMinWeight) {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < (((z - 1 : ℕ) : ℝ))⁻¹) :
    ∑ E with ∃ f : ι → F2, F2.support f ⊆ E ∧
        P.L *ᵥ (f + dec.decode E (P.H *ᵥ f)) ≠ 0, faultWeight (fun _ => p) E ≤
      (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate z p ^ d :=
  hmin.isClusterHalving.prob_logicalFail_iid_le_sitePercRate hz hΔ hd hd1 hp0 hp

end ErasureDecoder

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- **Sharp `(r, c)`-LDPC CSS `X`-erasure threshold** (`p < ((r - 1) * c - 1)⁻¹`, Kovalev–Pryadko
Theorem 1). -/
theorem prob_xErasureLogicalFail_iid_le_of_ldpc_sharp {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {dec : ErasureDecoder (C.xDistProblem HZ)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcol : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hd : C.XDistGE d) (hd1 : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((((r - 1) * c - 1 : ℕ) : ℝ))⁻¹) :
    ∑ E with ∃ f : ι → F2, F2.support f ⊆ E ∧
        f + dec.decode E (HZ *ᵥ f) ∉ C.C_X, faultWeight (fun _ => p) E ≤
      (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * (((r - 1) * c - 1 : ℕ) : ℝ) / (((r - 1) * c - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate ((r - 1) * c) p ^ d := by
  have hEq : (univ.filter fun E : Finset ι =>
        ∃ f : ι → F2, F2.support f ⊆ E ∧ f + dec.decode E (HZ *ᵥ f) ∉ C.C_X) =
      univ.filter fun E : Finset ι =>
        ∃ f : ι → F2, F2.support f ⊆ E ∧
          (C.xDistProblem HZ).L *ᵥ (f + dec.decode E ((C.xDistProblem HZ).H *ᵥ f)) ≠ 0 := by
    ext E
    simp only [mem_filter, mem_univ, true_and, xDistProblem_H, ne_eq,
      xDistProblem_L_mulVec_eq_zero_iff]
  rw [hEq]
  exact hdec.prob_logicalFail_iid_le_sitePercRate hrc
    ((C.xDistProblem HZ).degree_adjGraph_le hrow hcol)
    ((C.distGE_xDistProblem_iff hZ d).2 hd) hd1 hp0 hp

open scoped Classical in
/-- **Sharp `(r, c)`-LDPC CSS `Z`-erasure threshold** (dual of
`prob_xErasureLogicalFail_iid_le_of_ldpc_sharp`). -/
theorem prob_zErasureLogicalFail_iid_le_of_ldpc_sharp {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {dec : ErasureDecoder (C.zDistProblem HX)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HX.row k) ≤ r) (hcol : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hd : C.ZDistGE d) (hd1 : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((((r - 1) * c - 1 : ℕ) : ℝ))⁻¹) :
    ∑ E with ∃ f : ι → F2, F2.support f ⊆ E ∧
        f + dec.decode E (HX *ᵥ f) ∉ C.C_Z, faultWeight (fun _ => p) E ≤
      (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * (((r - 1) * c - 1 : ℕ) : ℝ) / (((r - 1) * c - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate ((r - 1) * c) p ^ d :=
  C.dual.prob_xErasureLogicalFail_iid_le_of_ldpc_sharp hX hdec hrow hcol hrc hd hd1 hp0 hp

omit [DecidableEq ι] in
/-- A CSS code corrects erasures on `E` if and only if `E` supports no nontrivial `X`-logical
and no nontrivial `Z`-logical. -/
theorem correctsErasure_toStabCode_iff (C : CSSCode ι) {ρX ρZ : Type*}
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z) (E : Finset ι) :
    C.toStabCode.CorrectsErasure E ↔
      (∀ x : ι → F2, F2.support x ⊆ E → HZ *ᵥ x = 0 → x ∈ C.C_X) ∧
      (∀ z : ι → F2, F2.support z ⊆ E → HX *ᵥ z = 0 → z ∈ C.C_Z) := by
  classical
  rw [StabCode.correctsErasure_iff_symp]
  have hdual : ∀ v : Symp ι F2, v ∈ Symp.dual C.toStabCode.hat ↔
      HZ *ᵥ Symp.x v = 0 ∧ HX *ᵥ Symp.z v = 0 := fun v => by
    rw [Symp.mem_dual]
    constructor
    · intro h
      refine ⟨funext fun k => ?_, funext fun k => ?_⟩
      · have hkZ : HZ.row k ∈ C.C_Z := hZ ▸ LinearCode.row_mem_ofGenerator HZ k
        have hmem : Symp.mk (0 : ι → F2) (HZ.row k) ∈ C.toStabCode.hat :=
          CSSCode.mem_hat_toStabCode.2 ⟨C.C_X.zero_mem, hkZ⟩
        have h0 := h _ hmem
        simpa [Symp.form, Matrix.mulVec, dotProduct_comm, Matrix.row] using h0
      · have hkX : HX.row k ∈ C.C_X := hX ▸ LinearCode.row_mem_ofGenerator HX k
        have hmem : Symp.mk (HX.row k) (0 : ι → F2) ∈ C.toStabCode.hat :=
          CSSCode.mem_hat_toStabCode.2 ⟨hkX, C.C_Z.zero_mem⟩
        have h0 := h _ hmem
        simpa [Symp.form, Matrix.mulVec, dotProduct_comm, Matrix.row] using h0
    · rintro ⟨hx0, hz0⟩ u hu
      obtain ⟨huX, huZ⟩ := CSSCode.mem_hat_toStabCode.1 hu
      rw [← hX] at huX
      rw [← hZ] at huZ
      have hd1 : dotProduct (Symp.x v) (Symp.z u) = 0 := by
        refine Submodule.span_induction (p := fun w _ => dotProduct (Symp.x v) w = 0)
          (fun w hw => ?_) (by simp) (fun a b _ _ ha hb => by rw [dotProduct_add, ha, hb, add_zero])
          (fun r a _ ha => by rw [dotProduct_smul, ha, smul_zero]) huZ
        obtain ⟨k, rfl⟩ := hw
        rw [dotProduct_comm]
        exact congrFun hx0 k
      have hd2 : dotProduct (Symp.z v) (Symp.x u) = 0 := by
        refine Submodule.span_induction (p := fun w _ => dotProduct (Symp.z v) w = 0)
          (fun w hw => ?_) (by simp) (fun a b _ _ ha hb => by rw [dotProduct_add, ha, hb, add_zero])
          (fun r a _ ha => by rw [dotProduct_smul, ha, smul_zero]) huX
        obtain ⟨k, rfl⟩ := hw
        rw [dotProduct_comm]
        exact congrFun hz0 k
      change Symp.z u ⬝ᵥ Symp.x v - Symp.x u ⬝ᵥ Symp.z v = 0
      rw [dotProduct_comm (Symp.z u), dotProduct_comm (Symp.x u), hd1, hd2, sub_self]
  constructor
  · intro h
    refine ⟨fun x hxE hx0 => ?_, fun z hzE hz0 => ?_⟩
    · have hv : Symp.mk x 0 ∈ Symp.dual C.toStabCode.hat ⊓ Symp.supported (E : Set ι) := by
        refine ⟨(hdual _).2 ⟨hx0, by simp⟩, fun i hi => ?_⟩
        refine ⟨?_, rfl⟩
        by_contra hxi
        exact hi (hxE (F2.mem_support.2 hxi))
      exact (CSSCode.mem_hat_toStabCode.1 (h hv)).1
    · have hv : Symp.mk 0 z ∈ Symp.dual C.toStabCode.hat ⊓ Symp.supported (E : Set ι) := by
        refine ⟨(hdual _).2 ⟨by simp, hz0⟩, fun i hi => ?_⟩
        refine ⟨rfl, ?_⟩
        by_contra hzi
        exact hi (hzE (F2.mem_support.2 hzi))
      exact (CSSCode.mem_hat_toStabCode.1 (h hv)).2
  · rintro ⟨hEx, hEz⟩ v ⟨hvD, hvE⟩
    obtain ⟨hx0, hz0⟩ := (hdual v).1 hvD
    have hxE : F2.support (Symp.x v) ⊆ E := fun i hi => by
      by_contra hni
      exact F2.mem_support.1 hi (hvE i hni).1
    have hzE : F2.support (Symp.z v) ⊆ E := fun i hi => by
      by_contra hni
      exact F2.mem_support.1 hi (hvE i hni).2
    exact CSSCode.mem_hat_toStabCode.2 ⟨hEx _ hxE hx0, hEz _ hzE hz0⟩

open scoped Classical in
/-- **Sharp i.i.d. uncorrectable-erasure probability bound for `(r, c)`-LDPC CSS codes**:
if both `HX` and `HZ` have row weight `≤ r`, col weight `≤ c` (`z = (r - 1) c ≥ 3`), and
`C.XDistGE d`, `C.ZDistGE d` (`d ≥ 1`), then under i.i.d. erasures of rate `0 ≤ p < (z - 1)⁻¹`,
`P[¬ C.toStabCode.CorrectsErasure E] ≤ 2 |ι| ((1 - p)² (z - 1) / (z - 2)²) sitePercRate z p ^ d`. -/
theorem prob_not_correctsErasure_iid_le_of_ldpc_sharp {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {r c d : ℕ}
    (hrowX : ∀ k, hammingNorm (HX.row k) ≤ r) (hcolX : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrowZ : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcolZ : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hdX : C.XDistGE d) (hdZ : C.ZDistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((((r - 1) * c - 1 : ℕ) : ℝ))⁻¹) :
    ∑ E with ¬ C.toStabCode.CorrectsErasure E, faultWeight (fun _ => p) E ≤
      2 * (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * (((r - 1) * c - 1 : ℕ) : ℝ) / (((r - 1) * c - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate ((r - 1) * c) p ^ d := by
  have hz1 : (0 : ℝ) < (((r - 1) * c - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hp1 : p ≤ 1 := (hp.trans_le (by
    rw [inv_le_one₀ hz1]; exact_mod_cast (show 1 ≤ (r - 1) * c - 1 by omega))).le
  have hw0 : ∀ E : Finset ι, 0 ≤ faultWeight (fun _ => p) E := fun E =>
    faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) E
  let PX := C.xDistProblem HZ
  let PZ := C.zDistProblem HX
  have hsub : (univ.filter fun E : Finset ι => ¬ C.toStabCode.CorrectsErasure E) ⊆
      (univ.filter fun E : Finset ι =>
          ∃ K : Finset ι, d ≤ K.card ∧ PX.adjGraph.IsConnectedFinset K ∧ K ⊆ E) ∪
      (univ.filter fun E : Finset ι =>
          ∃ K : Finset ι, d ≤ K.card ∧ PZ.adjGraph.IsConnectedFinset K ∧ K ⊆ E) := by
    intro E hE
    have hnot := (mem_filter.mp hE).2
    rw [C.correctsErasure_toStabCode_iff hX hZ E] at hnot
    rcases not_and_or.mp hnot with hx | hz
    · push Not at hx
      obtain ⟨x, hxE, hx0, hxnot⟩ := hx
      have hlog : PX.IsLogical x := ⟨hx0, by
        simpa [PX, xDistProblem_L_mulVec_eq_zero_iff] using hxnot⟩
      obtain ⟨K, hKx, hKconn, _, hKlog⟩ := PX.exists_connected_logical_component hlog
      have hKd : d ≤ K.card := by
        have h := ((C.distGE_xDistProblem_iff hZ d).2 hdX) (F2.restrict K x) hKlog
        rwa [F2.hammingNorm_restrict_of_subset hKx] at h
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ E, K, hKd, hKconn, hKx.trans hxE⟩)
    · push Not at hz
      obtain ⟨z, hzE, hz0, hznot⟩ := hz
      have hlog : PZ.IsLogical z := ⟨hz0, by
        simpa [PZ, zDistProblem_L_mulVec_eq_zero_iff] using hznot⟩
      obtain ⟨K, hKz, hKconn, _, hKlog⟩ := PZ.exists_connected_logical_component hlog
      have hKd : d ≤ K.card := by
        have h := ((C.dual.distGE_xDistProblem_iff hX d).2 hdZ) (F2.restrict K z) hKlog
        rwa [F2.hammingNorm_restrict_of_subset hKz] at h
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ E, K, hKd, hKconn, hKz.trans hzE⟩)
  have hbX : ∑ E with ∃ K : Finset ι, d ≤ K.card ∧ PX.adjGraph.IsConnectedFinset K ∧ K ⊆ E,
        faultWeight (fun _ => p) E ≤
      (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * (((r - 1) * c - 1 : ℕ) : ℝ) / (((r - 1) * c - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate ((r - 1) * c) p ^ d := by
    have hEq : ∑ E with ∃ K : Finset ι, d ≤ K.card ∧ PX.adjGraph.IsConnectedFinset K ∧ K ⊆ E,
          faultWeight (fun _ => p) E =
        ∑ E with ∃ K : Finset ι, d ≤ K.card ∧ PX.adjGraph.IsConnectedFinset K ∧ K ⊆ E,
          p ^ E.card * (1 - p) ^ (Fintype.card ι - E.card) :=
      sum_congr rfl fun E _ => faultWeight_eq_pow p E
    rw [hEq]
    exact PX.adjGraph.prob_exists_connectedFinset_subset_le_sitePercRate hrc hd1
      (PX.degree_adjGraph_le hrowZ hcolZ) hp0 hp
  have hbZ : ∑ E with ∃ K : Finset ι, d ≤ K.card ∧ PZ.adjGraph.IsConnectedFinset K ∧ K ⊆ E,
        faultWeight (fun _ => p) E ≤
      (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * (((r - 1) * c - 1 : ℕ) : ℝ) / (((r - 1) * c - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate ((r - 1) * c) p ^ d := by
    have hEq : ∑ E with ∃ K : Finset ι, d ≤ K.card ∧ PZ.adjGraph.IsConnectedFinset K ∧ K ⊆ E,
          faultWeight (fun _ => p) E =
        ∑ E with ∃ K : Finset ι, d ≤ K.card ∧ PZ.adjGraph.IsConnectedFinset K ∧ K ⊆ E,
          p ^ E.card * (1 - p) ^ (Fintype.card ι - E.card) :=
      sum_congr rfl fun E _ => faultWeight_eq_pow p E
    rw [hEq]
    exact PZ.adjGraph.prob_exists_connectedFinset_subset_le_sitePercRate hrc hd1
      (PZ.degree_adjGraph_le hrowX hcolX) hp0 hp
  have hunion :
      ∑ E with ¬ C.toStabCode.CorrectsErasure E, faultWeight (fun _ => p) E ≤
        (∑ E with ∃ K : Finset ι, d ≤ K.card ∧ PX.adjGraph.IsConnectedFinset K ∧ K ⊆ E,
            faultWeight (fun _ => p) E) +
          ∑ E with ∃ K : Finset ι, d ≤ K.card ∧ PZ.adjGraph.IsConnectedFinset K ∧ K ⊆ E,
            faultWeight (fun _ => p) E := by
    let sX := univ.filter fun E : Finset ι =>
      ∃ K : Finset ι, d ≤ K.card ∧ PX.adjGraph.IsConnectedFinset K ∧ K ⊆ E
    let sZ := univ.filter fun E : Finset ι =>
      ∃ K : Finset ι, d ≤ K.card ∧ PZ.adjGraph.IsConnectedFinset K ∧ K ⊆ E
    calc ∑ E with ¬ C.toStabCode.CorrectsErasure E, faultWeight (fun _ => p) E
        ≤ ∑ E ∈ sX ∪ sZ, faultWeight (fun _ => p) E :=
          sum_le_sum_of_subset_of_nonneg hsub fun E _ _ => hw0 E
      _ ≤ ∑ E ∈ sX ∪ sZ, faultWeight (fun _ => p) E + ∑ E ∈ sX ∩ sZ, faultWeight (fun _ => p) E :=
          le_add_of_nonneg_right (sum_nonneg fun E _ => hw0 E)
      _ = ∑ E ∈ sX, faultWeight (fun _ => p) E + ∑ E ∈ sZ, faultWeight (fun _ => p) E :=
          sum_union_inter
  linarith

end CSSCode

/-! ### Part 2: Disjoint-erasure Singleton bound and finite-`n` erasure capacity converse -/

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Two-erasure Singleton bound**: if a stabilizer code `S` corrects heralded erasures on
two regions `E₁` and `E₂` (not necessarily disjoint), then `S.numLogical ≤ |(E₁ ∪ E₂)ᶜ|`. -/
theorem numLogical_le_card_compl_union_of_correctsErasure (S : StabCode ι)
    {E₁ E₂ : Finset ι}
    (h₁ : S.CorrectsErasure E₁) (h₂ : S.CorrectsErasure E₂) :
    S.numLogical ≤ (E₁ ∪ E₂)ᶜ.card := by
  let W : Submodule F2 (Symp ι F2) := Symp.dual S.hat ⊓ Symp.supported ((E₁ᶜ : Finset ι) : Set ι)
  let C : Finset ι := (E₁ ∪ E₂)ᶜ
  let resC : W →ₗ[F2] Symp C F2 :=
    { toFun := fun v => Symp.mk (fun i => Symp.x v.val i.val) (fun i => Symp.z v.val i.val)
      map_add' := fun u v => Symp.ext_xz rfl rfl
      map_smul' := fun a v => Symp.ext_xz (by ext i; simp) (by ext i; simp) }
  have hker_sub : ∀ v ∈ LinearMap.ker resC,
      v.val ∈ S.hat ⊓ Symp.supported ((E₁ᶜ : Finset ι) : Set ι) := by
    intro v hv
    have hvC : ∀ i ∈ C, Symp.x v.val i = 0 ∧ Symp.z v.val i = 0 := by
      intro i hi
      have h0 : resC v = 0 := LinearMap.mem_ker.mp hv
      exact ⟨by simpa [resC] using congrArg (fun w : Symp C F2 => Symp.x w ⟨i, hi⟩) h0,
        by simpa [resC] using congrArg (fun w : Symp C F2 => Symp.z w ⟨i, hi⟩) h0⟩
    have hvE2 : v.val ∈ Symp.supported (E₂ : Set ι) := by
      intro i hiE2
      have hiE2' : i ∉ E₂ := by simpa using hiE2
      by_cases hiE1 : i ∈ E₁
      · exact v.property.2 i (by simp [hiE1])
      · exact hvC i (by simp [C, hiE1, hiE2'])
    have hvS : v.val ∈ S.hat := (correctsErasure_iff_symp.mp h₂) ⟨v.property.1, hvE2⟩
    exact ⟨hvS, v.property.2⟩
  let incl : LinearMap.ker resC →ₗ[F2] (S.hat ⊓ Symp.supported ((E₁ᶜ : Finset ι) : Set ι) :
      Submodule F2 (Symp ι F2)) :=
    { toFun := fun v => ⟨v.val.val, hker_sub v.val v.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hincl_inj : Function.Injective incl := fun u v huv =>
    Subtype.ext (Subtype.ext (congrArg (fun z : (S.hat ⊓ Symp.supported ((E₁ᶜ : Finset ι) : Set ι) :
      Submodule F2 (Symp ι F2)) => z.val) huv))
  have hker_le : finrank F2 (LinearMap.ker resC) ≤
      finrank F2 (S.hat ⊓ Symp.supported ((E₁ᶜ : Finset ι) : Set ι) :
        Submodule F2 (Symp ι F2)) :=
    LinearMap.finrank_le_finrank_of_injective hincl_inj
  have hrn := LinearMap.finrank_range_add_finrank_ker resC
  have hrange_le : finrank F2 (LinearMap.range resC) ≤ 2 * C.card := by
    have h1 := Submodule.finrank_le (LinearMap.range resC)
    have h2 : finrank F2 (Symp C F2) = 2 * C.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe]
      ring
    omega
  have hlog := S.logicalCount_compl_of_correctsErasure h₁
  unfold logicalCount at hlog
  have hmono := Submodule.finrank_mono (S.hat_inf_le_dual_inf E₁ᶜ)
  have hW : finrank F2 W =
      finrank F2 (Symp.dual S.hat ⊓ Symp.supported ((E₁ᶜ : Finset ι) : Set ι) :
        Submodule F2 (Symp ι F2)) := rfl
  have hC : C.card = (E₁ ∪ E₂)ᶜ.card := rfl
  omega

omit [DecidableEq ι] in
/-- Equivalent subtraction form: `S.numLogical ≤ Fintype.card ι - E₁.card - E₂.card`. -/
theorem numLogical_le_sub_card_of_disjoint_erasure (S : StabCode ι)
    {E₁ E₂ : Finset ι} (hdisj : Disjoint E₁ E₂)
    (h₁ : S.CorrectsErasure E₁) (h₂ : S.CorrectsErasure E₂) :
    S.numLogical ≤ Fintype.card ι - E₁.card - E₂.card := by
  classical
  have h := S.numLogical_le_card_compl_union_of_correctsErasure h₁ h₂
  rw [card_compl, card_union_of_disjoint hdisj] at h
  omega

section ErasureCapacity

/-- Per-site ternary weight `(p, p, 1 - 2 p)` on `Fin 3` coupling two disjoint i.i.d.
Bernoulli(`p`) erasure sets `E₁ = {i | x i = 0}` and `E₂ = {i | x i = 1}`. -/
private def triSite (p : ℝ) (c : Fin 3) : ℝ :=
  if c = 0 then p else if c = 1 then p else 1 - 2 * p

private def triWeight (p : ℝ) (x : ι → Fin 3) : ℝ :=
  ∏ i : ι, triSite p (x i)

private theorem triSite_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (c : Fin 3) :
    0 ≤ triSite p c := by
  fin_cases c <;> simp [triSite] <;> linarith

omit [DecidableEq ι] in
private theorem triWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (x : ι → Fin 3) :
    0 ≤ triWeight p x :=
  prod_nonneg fun i _ => triSite_nonneg hp0 hp2 (x i)

private theorem sum_triSite (p : ℝ) : ∑ c : Fin 3, triSite p c = 1 := by
  simp [Fin.sum_univ_three, triSite]
  ring

private theorem sum_triWeight (p : ℝ) : ∑ x : ι → Fin 3, triWeight p x = 1 := by
  unfold triWeight
  rw [← Fintype.prod_sum (fun (_ : ι) c => triSite p c)]
  simp [sum_triSite]

private theorem sum_triWeight_filter_eq (p : ℝ) (b : Fin 3) (hb : b = 0 ∨ b = 1)
    (E : Finset ι) :
    ∑ x : ι → Fin 3 with (univ.filter fun i => x i = b) = E, triWeight p x =
      faultWeight (fun _ => p) E := by
  have hchar : ∀ i : ι,
      ∑ c : Fin 3 with (c = b ↔ i ∈ E), triSite p c = if i ∈ E then p else 1 - p := by
    intro i
    by_cases hi : i ∈ E
    · have hfilt : (univ.filter fun c : Fin 3 => (c = b ↔ i ∈ E)) = {b} := by
        ext c; simp [hi]
      rw [hfilt, sum_singleton]
      simp only [hi, ↓reduceIte]
      rcases hb with rfl | rfl <;> simp [triSite]
    · rcases hb with rfl | rfl
      · have hfilt : (univ.filter fun c : Fin 3 => (c = (0 : Fin 3) ↔ i ∈ E)) = {1, 2} := by
          ext c; fin_cases c <;> simp [hi]
        rw [hfilt, sum_pair (by decide : (1 : Fin 3) ≠ 2)]
        simp [hi, triSite]; ring
      · have hfilt : (univ.filter fun c : Fin 3 => (c = (1 : Fin 3) ↔ i ∈ E)) = {0, 2} := by
          ext c; fin_cases c <;> simp [hi]
        rw [hfilt, sum_pair (by decide : (0 : Fin 3) ≠ 2)]
        simp [hi, triSite]; ring
  have hprod : faultWeight (fun _ => p) E =
      ∏ i : ι, ∑ c : {c : Fin 3 // c ∈ univ.filter (fun c : Fin 3 => (c = b ↔ i ∈ E))},
        triSite p c.val := by
    rw [faultWeight_eq_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [← hchar i, ← sum_coe_sort]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_bij (fun x hx i => ⟨x i, ?_⟩) ?_ ?_ ?_ ?_
  · have hEq := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← hEq, mem_filter]
    simp
  · intro _ _; exact mem_univ _
  · intro x₁ _ x₂ _ h
    funext i
    exact congrArg Subtype.val (congrFun h i)
  · intro f _
    refine ⟨fun i => (f i).val, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · ext i
      simp only [mem_filter, mem_univ, true_and]
      exact (mem_filter.mp (f i).property).2
    · funext i; exact Subtype.ext rfl
  · intro _ _; rfl

private theorem sum_triWeight_indicator (p : ℝ) (i : ι) (b : Fin 3) (hb : b = 0 ∨ b = 1) :
    ∑ x : ι → Fin 3 with x i = b, triWeight p x = p := by
  have hchar : ∀ j : ι,
      ∑ c ∈ univ.filter (fun c : Fin 3 => j = i → c = b), triSite p c =
        if j = i then p else 1 := by
    intro j
    by_cases hj : j = i
    · have hfilt : (univ.filter fun c : Fin 3 => j = i → c = b) = {b} := by
        ext c; simp [hj]
      rw [hfilt, sum_singleton]
      simp only [hj, ↓reduceIte]
      rcases hb with rfl | rfl <;> simp [triSite]
    · have hfilt : (univ.filter fun c : Fin 3 => j = i → c = b) = univ := by
        ext c; simp [hj]
      rw [hfilt, sum_triSite]
      simp only [hj, ↓reduceIte]
  have hprod : p = ∏ j : ι,
      ∑ c : {c : Fin 3 // c ∈ univ.filter (fun c : Fin 3 => j = i → c = b)}, triSite p c.val := by
    calc p = ∏ j : ι, (if j = i then p else 1) := by simp
      _ = ∏ j : ι,
            ∑ c : {c : Fin 3 // c ∈ univ.filter (fun c : Fin 3 => j = i → c = b)},
              triSite p c.val := by
        refine prod_congr rfl fun j _ => ?_
        rw [← hchar j, ← sum_coe_sort]
  conv_rhs => rw [hprod, Fintype.prod_sum]
  refine Finset.sum_bij (fun x hx j => ⟨x j, ?_⟩) ?_ ?_ ?_ ?_
  · refine mem_filter.mpr ⟨mem_univ _, fun hj => ?_⟩
    subst hj; exact (mem_filter.mp hx).2
  · intro _ _; exact mem_univ _
  · intro x₁ _ x₂ _ h
    funext j
    exact congrArg Subtype.val (congrFun h j)
  · intro f _
    refine ⟨fun j => (f j).val, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (f i).property).2 rfl⟩,
      ?_⟩
    funext j; exact Subtype.ext rfl
  · intro _ _; rfl

open scoped Classical in
/-- **Finite-`n` erasure capacity converse for every stabilizer code**:
for any stabilizer code `S` on `ι` and any `0 ≤ p ≤ 1 / 2`,
`S.numLogical ≤ |ι| * (1 - 2 * p + 2 * P_fail(S, p))`
where `P_fail(S, p) = ∑ E with ¬ S.CorrectsErasure E, faultWeight (fun _ => p) E`. -/
theorem numLogical_le_erasure_capacity (S : StabCode ι) {p : ℝ} (hp0 : 0 ≤ p)
    (hp2 : p ≤ 1 / 2) :
    (S.numLogical : ℝ) ≤ (Fintype.card ι : ℝ) *
      (1 - 2 * p + 2 * ∑ E with ¬ S.CorrectsErasure E, faultWeight (fun _ => p) E) := by
  let E₁ : (ι → Fin 3) → Finset ι := fun x => univ.filter fun i => x i = 0
  let E₂ : (ι → Fin 3) → Finset ι := fun x => univ.filter fun i => x i = 1
  have hdisj : ∀ x, Disjoint (E₁ x) (E₂ x) := fun x => by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have h0 := (mem_filter.mp h1).2
    have h1' := (mem_filter.mp h2).2
    rw [h0] at h1'; exact absurd h1' (by decide)
  have hpt : ∀ x : ι → Fin 3,
      (S.numLogical : ℝ) ≤
        (Fintype.card ι : ℝ) - ((E₁ x).card : ℝ) - ((E₂ x).card : ℝ) +
        (Fintype.card ι : ℝ) * (if ¬ S.CorrectsErasure (E₁ x) then 1 else 0) +
        (Fintype.card ι : ℝ) * (if ¬ S.CorrectsErasure (E₂ x) then 1 else 0) := by
    intro x
    have hcard_sum : (E₁ x).card + (E₂ x).card ≤ Fintype.card ι := by
      rw [← card_union_of_disjoint (hdisj x)]
      exact card_le_univ _
    have hnum_le : S.numLogical ≤ Fintype.card ι := by
      have := S.rank_add_numLogical; omega
    by_cases h1 : S.CorrectsErasure (E₁ x)
    · by_cases h2 : S.CorrectsErasure (E₂ x)
      · have hsing := S.numLogical_le_sub_card_of_disjoint_erasure (hdisj x) h1 h2
        have hnat : S.numLogical + (E₁ x).card + (E₂ x).card ≤ Fintype.card ι := by omega
        have hreal : (S.numLogical : ℝ) + ((E₁ x).card : ℝ) + ((E₂ x).card : ℝ) ≤
            (Fintype.card ι : ℝ) := by exact_mod_cast hnat
        simp only [h1, h2, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
        linarith
      · simp only [h1, h2, not_true_eq_false, not_false_eq_true, ↓reduceIte, mul_zero, mul_one,
          add_zero]
        have h1r : (S.numLogical : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hnum_le
        have h2r : ((E₁ x).card : ℝ) + ((E₂ x).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
          exact_mod_cast hcard_sum
        linarith
    · by_cases h2 : S.CorrectsErasure (E₂ x)
      · simp only [h1, h2, not_true_eq_false, not_false_eq_true, ↓reduceIte, mul_zero, mul_one,
          add_zero]
        have h1r : (S.numLogical : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hnum_le
        have h2r : ((E₁ x).card : ℝ) + ((E₂ x).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
          exact_mod_cast hcard_sum
        linarith
      · simp only [h1, h2, not_false_eq_true, ↓reduceIte, mul_one]
        have h1r : (S.numLogical : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hnum_le
        have h2r : ((E₁ x).card : ℝ) + ((E₂ x).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
          exact_mod_cast hcard_sum
        have hn0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
        linarith
  have hsum_card : ∀ (b : Fin 3), b = 0 ∨ b = 1 →
      ∑ x : ι → Fin 3, triWeight p x * ((univ.filter fun i => x i = b).card : ℝ) =
        p * (Fintype.card ι : ℝ) := fun b hb => by
    have hrew : ∀ x : ι → Fin 3,
        triWeight p x * ((univ.filter fun i => x i = b).card : ℝ) =
          ∑ i : ι, if x i = b then triWeight p x else 0 := fun x => by
      rw [card_filter, Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    simp_rw [hrew]
    rw [sum_comm]
    have hinner : ∀ i : ι, (∑ x : ι → Fin 3, if x i = b then triWeight p x else 0) = p :=
      fun i => by
        rw [← sum_filter]
        exact sum_triWeight_indicator p i b hb
    simp [hinner, mul_comm]
  have hsum_fail : ∀ (b : Fin 3), b = 0 ∨ b = 1 →
      ∑ x : ι → Fin 3, triWeight p x *
          (if ¬ S.CorrectsErasure (univ.filter fun i => x i = b) then (1 : ℝ) else 0) =
        ∑ E with ¬ S.CorrectsErasure E, faultWeight (fun _ => p) E := fun b hb => by
    rw [← sum_fiberwise_of_maps_to (g := fun x : ι → Fin 3 => univ.filter fun i => x i = b)
      (s := univ) (t := univ) (fun _ _ => mem_univ _)]
    rw [sum_filter]
    refine sum_congr rfl fun E _ => ?_
    by_cases hE : ¬ S.CorrectsErasure E
    · have hEq : ∑ x ∈ univ.filter (fun x : ι → Fin 3 => (univ.filter fun i => x i = b) = E),
            triWeight p x *
              (if ¬ S.CorrectsErasure (univ.filter fun i => x i = b) then (1 : ℝ) else 0) =
          ∑ x with (univ.filter fun i => x i = b) = E, triWeight p x := by
        refine sum_congr rfl fun x hx => ?_
        have hEqE := (mem_filter.mp hx).2
        simp [hEqE, hE]
      rw [hEq, sum_triWeight_filter_eq p b hb E]
      simp [hE]
    · simp only [hE, ↓reduceIte]
      refine sum_eq_zero fun x hx => ?_
      have hEqE := (mem_filter.mp hx).2
      simp [hEqE, hE]
  have havg :
      ∑ x : ι → Fin 3, triWeight p x * (S.numLogical : ℝ) ≤
        ∑ x : ι → Fin 3, triWeight p x *
          ((Fintype.card ι : ℝ) - ((E₁ x).card : ℝ) - ((E₂ x).card : ℝ) +
          (Fintype.card ι : ℝ) * (if ¬ S.CorrectsErasure (E₁ x) then 1 else 0) +
          (Fintype.card ι : ℝ) * (if ¬ S.CorrectsErasure (E₂ x) then 1 else 0)) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (triWeight_nonneg hp0 hp2 x)
  have hlhs : ∑ x : ι → Fin 3, triWeight p x * (S.numLogical : ℝ) = (S.numLogical : ℝ) := by
    rw [← sum_mul, sum_triWeight, one_mul]
  have hrhs :
      ∑ x : ι → Fin 3, triWeight p x *
          ((Fintype.card ι : ℝ) - ((E₁ x).card : ℝ) - ((E₂ x).card : ℝ) +
          (Fintype.card ι : ℝ) * (if ¬ S.CorrectsErasure (E₁ x) then 1 else 0) +
          (Fintype.card ι : ℝ) * (if ¬ S.CorrectsErasure (E₂ x) then 1 else 0)) =
        (Fintype.card ι : ℝ) *
          (1 - 2 * p + 2 * ∑ E with ¬ S.CorrectsErasure E, faultWeight (fun _ => p) E) := by
    have hexpand : ∀ x : ι → Fin 3,
        triWeight p x *
          ((Fintype.card ι : ℝ) - ((E₁ x).card : ℝ) - ((E₂ x).card : ℝ) +
          (Fintype.card ι : ℝ) * (if ¬ S.CorrectsErasure (E₁ x) then 1 else 0) +
          (Fintype.card ι : ℝ) * (if ¬ S.CorrectsErasure (E₂ x) then 1 else 0)) =
        triWeight p x * (Fintype.card ι : ℝ) -
          triWeight p x * ((E₁ x).card : ℝ) -
          triWeight p x * ((E₂ x).card : ℝ) +
          (Fintype.card ι : ℝ) *
            (triWeight p x * (if ¬ S.CorrectsErasure (E₁ x) then 1 else 0)) +
          (Fintype.card ι : ℝ) *
            (triWeight p x * (if ¬ S.CorrectsErasure (E₂ x) then 1 else 0)) := by
      intro x; ring
    simp_rw [hexpand, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
    rw [sum_triWeight, hsum_card 0 (Or.inl rfl), hsum_card 1 (Or.inr rfl),
      hsum_fail 0 (Or.inl rfl), hsum_fail 1 (Or.inr rfl)]
    ring
  rw [hlhs, hrhs] at havg
  exact havg

open scoped Classical in
/-- Rate form of `numLogical_le_erasure_capacity`:
`k / n ≤ 1 - 2 * p + 2 * P_fail(S, p)` for every `0 ≤ p ≤ 1 / 2` and `0 < n`. -/
theorem rate_le_erasure_capacity (S : StabCode ι) (hn : 0 < Fintype.card ι)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) :
    (S.numLogical : ℝ) / (Fintype.card ι : ℝ) ≤
      1 - 2 * p + 2 * ∑ E with ¬ S.CorrectsErasure E, faultWeight (fun _ => p) E := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hn
  rw [div_le_iff₀ hn_pos, mul_comm]
  exact S.numLogical_le_erasure_capacity hp0 hp2

end ErasureCapacity

end StabCode

/-! ### Part 3: Kovalev–Pryadko Consequence (`K4`) — LDPC rate ceiling `1 - 2 / (z - 1)` -/

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- **Finite-`n` Kovalev–Pryadko rate bound**: for any `(r, c)`-LDPC CSS code with
`z = (r - 1) * c ≥ 3`, `X`- and `Z`-distances `≥ d ≥ 1`, `0 < |ι|`, and any
`0 ≤ p < (z - 1)⁻¹`,
`k / n ≤ 1 - 2 p + 4 n ((1 - p)² (z - 1) / (z - 2)²) sitePercRate z p ^ d`. -/
theorem rate_le_one_sub_two_mul_add_sitePercRate {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (C : CSSCode ι) (hn : 0 < Fintype.card ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {r c d : ℕ}
    (hrowX : ∀ k, hammingNorm (HX.row k) ≤ r) (hcolX : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrowZ : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcolZ : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hdX : C.XDistGE d) (hdZ : C.ZDistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((((r - 1) * c - 1 : ℕ) : ℝ))⁻¹) :
    (C.toStabCode.numLogical : ℝ) / (Fintype.card ι : ℝ) ≤
      1 - 2 * p + 4 * (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * (((r - 1) * c - 1 : ℕ) : ℝ) / (((r - 1) * c - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate ((r - 1) * c) p ^ d := by
  classical
  have hp2 : p ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (((r - 1) * c - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ (r - 1) * c - 1 by omega)
    have hinv : ((((r - 1) * c - 1 : ℕ) : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h2
    exact (hp.le).trans hinv
  have hcap := C.toStabCode.rate_le_erasure_capacity hn hp0 hp2
  have hfail := C.prob_not_correctsErasure_iid_le_of_ldpc_sharp hX hZ hrowX hcolX hrowZ hcolZ
    hrc hdX hdZ hd1 hp0 hp
  linarith

/-- **Kovalev–Pryadko Consequence (`K4`)**: for any family of `(r, c)`-LDPC CSS codes with
`z = (r - 1) * c ≥ 3` whose distance grows fast enough that `|ι m| * ρ ^ (d m) → 0` for every
`ρ ∈ [0, 1)`, the asymptotic code rate satisfies
`limsup (k_m / n_m) ≤ 1 - 2 / ((r - 1) * c - 1)`. -/
theorem limsup_rate_le_one_sub_two_div_pred {ιF ρXF ρZF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, Fintype (ρXF m)] [∀ m, Fintype (ρZF m)]
    (C : ∀ m, CSSCode (ιF m)) (hn : ∀ m, 0 < Fintype.card (ιF m))
    (HX : ∀ m, Matrix (ρXF m) (ιF m) F2) (hX : ∀ m, LinearCode.ofGenerator (HX m) = (C m).C_X)
    (HZ : ∀ m, Matrix (ρZF m) (ιF m) F2) (hZ : ∀ m, LinearCode.ofGenerator (HZ m) = (C m).C_Z)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrowX : ∀ m k, hammingNorm ((HX m).row k) ≤ r)
    (hcolX : ∀ m i, hammingNorm ((HX m).col i) ≤ c)
    (hrowZ : ∀ m k, hammingNorm ((HZ m).row k) ≤ r)
    (hcolZ : ∀ m i, hammingNorm ((HZ m).col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hdX : ∀ m, (C m).XDistGE (d m)) (hdZ : ∀ m, (C m).ZDistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    (hgrow : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      Filter.Tendsto (fun m => (Fintype.card (ιF m) : ℝ) * ρ ^ d m) Filter.atTop (nhds 0)) :
    Filter.limsup (fun m => ((C m).toStabCode.numLogical : ℝ) / (Fintype.card (ιF m) : ℝ))
        Filter.atTop ≤
      1 - 2 / ((((r - 1) * c - 1 : ℕ) : ℝ)) := by
  let z : ℕ := (r - 1) * c
  have hz : 3 ≤ z := hrc
  have hz1_pos : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun m => ((C m).toStabCode.numLogical : ℝ) / (Fintype.card (ιF m) : ℝ)) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0 : ℝ)) fun m => by positivity
  have hle_p : ∀ p : ℝ, 0 ≤ p → p < (((z - 1 : ℕ) : ℝ))⁻¹ →
      Filter.limsup (fun m => ((C m).toStabCode.numLogical : ℝ) / (Fintype.card (ιF m) : ℝ))
        Filter.atTop ≤ 1 - 2 * p := by
    intro p hp0 hp
    have hp1 : p ≤ 1 := (hp.trans_le (by
      rw [inv_le_one₀ hz1_pos]; exact_mod_cast (show 1 ≤ z - 1 by omega))).le
    have hρ0 : 0 ≤ SimpleGraph.sitePercRate z p := SimpleGraph.sitePercRate_nonneg hz hp0 hp1
    have hρ1 : SimpleGraph.sitePercRate z p < 1 := SimpleGraph.sitePercRate_lt_one hz hp0 hp
    let K : ℝ := 4 * ((1 - p) ^ 2 * ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) ^ 2)
    have htend : Filter.Tendsto (fun m => 1 - 2 * p +
          K * ((Fintype.card (ιF m) : ℝ) * SimpleGraph.sitePercRate z p ^ d m))
        Filter.atTop (nhds (1 - 2 * p)) := by
      have h0 : Filter.Tendsto
          (fun m => K * ((Fintype.card (ιF m) : ℝ) * SimpleGraph.sitePercRate z p ^ d m))
          Filter.atTop (nhds 0) := by
        simpa using (hgrow (SimpleGraph.sitePercRate z p) hρ0 hρ1).const_mul K
      simpa using h0.const_add (1 - 2 * p)
    have hpt : ∀ m, ((C m).toStabCode.numLogical : ℝ) / (Fintype.card (ιF m) : ℝ) ≤
        1 - 2 * p + K * ((Fintype.card (ιF m) : ℝ) * SimpleGraph.sitePercRate z p ^ d m) := by
      intro m
      have h := (C m).rate_le_one_sub_two_mul_add_sitePercRate (hn m) (hX m) (hZ m)
        (hrowX m) (hcolX m) (hrowZ m) (hcolZ m) hrc (hdX m) (hdZ m) (hd1 m) hp0 hp
      simpa only [K, z, mul_assoc, mul_left_comm, mul_comm] using h
    have hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun m => 1 - 2 * p +
          K * ((Fintype.card (ιF m) : ℝ) * SimpleGraph.sitePercRate z p ^ d m)) :=
      htend.isBoundedUnder_le
    calc Filter.limsup (fun m => ((C m).toStabCode.numLogical : ℝ) / (Fintype.card (ιF m) : ℝ))
            Filter.atTop
        ≤ Filter.limsup (fun m => 1 - 2 * p +
            K * ((Fintype.card (ιF m) : ℝ) * SimpleGraph.sitePercRate z p ^ d m))
            Filter.atTop :=
          Filter.limsup_le_limsup (Filter.Eventually.of_forall hpt) hcobdd hb
      _ = 1 - 2 * p := htend.limsup_eq
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let p : ℝ := max 0 ((((z - 1 : ℕ) : ℝ))⁻¹ - ε / 2)
  have hp0 : 0 ≤ p := le_max_left _ _
  have hp : p < (((z - 1 : ℕ) : ℝ))⁻¹ := max_lt (inv_pos.2 hz1_pos) (by linarith)
  have hp_ge : (((z - 1 : ℕ) : ℝ))⁻¹ - ε / 2 ≤ p := le_max_right _ _
  have h1 := hle_p p hp0 hp
  have h2 : 1 - 2 * p ≤ 1 - 2 / ((z - 1 : ℕ) : ℝ) + ε := by
    rw [div_eq_mul_inv]
    linarith
  exact h1.trans h2

/-- **Superlogarithmic-distance corollary of `limsup_rate_le_one_sub_two_div_pred`**:
if `d m / Real.log (Fintype.card (ιF m)) → +∞` (with `2 ≤ Fintype.card (ιF m)` eventually),
then `limsup (k_m / n_m) ≤ 1 - 2 / ((r - 1) * c - 1)`. -/
theorem limsup_rate_le_one_sub_two_div_pred_of_superlog {ιF ρXF ρZF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, Fintype (ρXF m)] [∀ m, Fintype (ρZF m)]
    (C : ∀ m, CSSCode (ιF m)) (hn : ∀ m, 2 ≤ Fintype.card (ιF m))
    (HX : ∀ m, Matrix (ρXF m) (ιF m) F2) (hX : ∀ m, LinearCode.ofGenerator (HX m) = (C m).C_X)
    (HZ : ∀ m, Matrix (ρZF m) (ιF m) F2) (hZ : ∀ m, LinearCode.ofGenerator (HZ m) = (C m).C_Z)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrowX : ∀ m k, hammingNorm ((HX m).row k) ≤ r)
    (hcolX : ∀ m i, hammingNorm ((HX m).col i) ≤ c)
    (hrowZ : ∀ m k, hammingNorm ((HZ m).row k) ≤ r)
    (hcolZ : ∀ m i, hammingNorm ((HZ m).col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hdX : ∀ m, (C m).XDistGE (d m)) (hdZ : ∀ m, (C m).ZDistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (ιF m) : ℝ)) Filter.atTop Filter.atTop)
    (hd_top : Filter.Tendsto (fun m => (d m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.limsup (fun m => ((C m).toStabCode.numLogical : ℝ) / (Fintype.card (ιF m) : ℝ))
        Filter.atTop ≤
      1 - 2 / ((((r - 1) * c - 1 : ℕ) : ℝ)) := by
  refine limsup_rate_le_one_sub_two_div_pred C (fun m => lt_of_lt_of_le (by omega) (hn m))
    HX hX HZ hZ d hrowX hcolX hrowZ hcolZ hrc hdX hdZ hd1 fun ρ hρ0 hρ1 => ?_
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
      have hlogn_pos : 0 < Real.log (Fintype.card (ιF m) : ℝ) :=
        Real.log_pos (by linarith)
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

/-- **Zero-rate corollary at adjacency degree `z = (r - 1) * c = 3`**:
since `1 - 2 / (3 - 1) = 0`, any `(r, c)`-LDPC CSS code family with `(r - 1) * c = 3` and
`n_m * ρ ^ d_m → 0` for all `ρ < 1` has asymptotic rate `k_m / n_m → 0`. -/
theorem tendsto_rate_zero_of_adjDeg_three {ιF ρXF ρZF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, Fintype (ρXF m)] [∀ m, Fintype (ρZF m)]
    (C : ∀ m, CSSCode (ιF m)) (hn : ∀ m, 0 < Fintype.card (ιF m))
    (HX : ∀ m, Matrix (ρXF m) (ιF m) F2) (hX : ∀ m, LinearCode.ofGenerator (HX m) = (C m).C_X)
    (HZ : ∀ m, Matrix (ρZF m) (ιF m) F2) (hZ : ∀ m, LinearCode.ofGenerator (HZ m) = (C m).C_Z)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrowX : ∀ m k, hammingNorm ((HX m).row k) ≤ r)
    (hcolX : ∀ m i, hammingNorm ((HX m).col i) ≤ c)
    (hrowZ : ∀ m k, hammingNorm ((HZ m).row k) ≤ r)
    (hcolZ : ∀ m i, hammingNorm ((HZ m).col i) ≤ c)
    (hrc : (r - 1) * c = 3)
    (hdX : ∀ m, (C m).XDistGE (d m)) (hdZ : ∀ m, (C m).ZDistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    (hgrow : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      Filter.Tendsto (fun m => (Fintype.card (ιF m) : ℝ) * ρ ^ d m) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => ((C m).toStabCode.numLogical : ℝ) / (Fintype.card (ιF m) : ℝ))
      Filter.atTop (nhds 0) := by
  have hls := limsup_rate_le_one_sub_two_div_pred C hn HX hX HZ hZ d hrowX hcolX hrowZ hcolZ
    (by omega) hdX hdZ hd1 hgrow
  have hzero : (1 : ℝ) - 2 / ((((r - 1) * c - 1 : ℕ) : ℝ)) = 0 := by
    rw [hrc]; norm_num
  rw [hzero] at hls
  have hnonneg : ∀ m, 0 ≤ ((C m).toStabCode.numLogical : ℝ) / (Fintype.card (ιF m) : ℝ) :=
    fun m => by positivity
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun m => ((C m).toStabCode.numLogical : ℝ) / (Fintype.card (ιF m) : ℝ)) :=
    Filter.isBoundedUnder_of ⟨1, fun m => by
      have h1 : (C m).toStabCode.numLogical ≤ Fintype.card (ιF m) := by
        have := (C m).toStabCode.rank_add_numLogical; omega
      have hn_pos : (0 : ℝ) < Fintype.card (ιF m) := Nat.cast_pos.2 (hn m)
      exact (div_le_one hn_pos).2 (by exact_mod_cast h1)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ m in Filter.atTop,
      ((C m).toStabCode.numLogical : ℝ) / (Fintype.card (ιF m) : ℝ) < ε :=
    Filter.eventually_lt_of_limsup_lt (hls.trans_lt hε) hbdd
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg m)]
  exact hN m hm

end CSSCode
