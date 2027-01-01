/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.NonMarkovian.Cut
import FTQCLean.FT.Hamiltonian.NonMarkovian.PowerLawThreshold
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

/-!
# Couplings of an environment to several locations at once

Gottesman, Section 15.8.5, remarks that the threshold theorem for non-Markovian noise can be
extended to environments coupled to several qubits at the same time, when the strength of these
couplings decays fast enough with the distance of the qubits. This file proves the bound of
Lemma 15.6 for such couplings, in the limit of continuous time.

A term of the coupling now acts during a time step `j` at a set `ev j a` of locations. The
fault-path operators `NonMarkovianLimit.cutW` for the sets as labels are those of the sets `F` of
terms that act, and the operator `W_Φ` of a fault path `Φ` is the sum of those with `⋃ F = Φ`
(`NonMarkovianLimit.collectiveW`). If a term acts on at most `m` locations and the terms that act
at a given location have the total strength `R`, the operators `W_Φ` are locally bounded with the
rate `R ^ (1 / m)`. The proof takes the limit of the bound for a finite number of events
(`PowerLawThreshold.isLocallyBounded_coverWeight`).

## Main definitions

* `NonMarkovianLimit.collectiveW`: **the fault-path operators for couplings of several locations.**

## Main statements

* `NonMarkovianModel.norm_stepExp_sub_one_le_mul`: `‖e^{-iΔh} - 1‖ ≤ Δ ‖h‖` for self-adjoint `h`.
* `NonMarkovianModel.sum_norm_fineX_sub_one_le`: the total strength of the terms of a finite number
  of steps, for terms of different norms.
* `NonMarkovianLimit.sum_collectiveW`: the fault-path operators sum to the evolution.
* `NonMarkovianLimit.isLocallyBounded_collectiveW`: **the bound of Lemma 15.6 for couplings of
  several locations.**

The statements are for terms that are continuous on each time step.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.6, eqs. (15.39)-(15.54), and Section 15.8.5; D. Aharonov, A. Kitaev,
J. Preskill, *Fault-tolerant quantum computation with long-range correlated noise*, Phys. Rev.
Lett. 96, 050504 (2006), `arXiv:quant-ph/0510231`.
-/

open Finset

namespace NonMarkovianModel

variable {A : Type*} [CStarAlgebra A]

variable {r : ℕ} (h : Fin (r + 1) → ℝ → A) {E : Type*} (ev : ℕ → Fin (r + 1) → E)

/-- **The total strength of the terms of the fine-grained steps** (eqs. (15.52)-(15.54)): over the
fine-grained locations whose label satisfies `P`, the norms `‖e^{-iΔ H_a} - 1‖` sum to at most the
sum of the strengths `η j a` of the terms `a` in the time steps `j` whose label satisfies `P`. -/
theorem sum_norm_fineX_sub_one_le {D K : ℕ} (hD : 1 ≤ D) (hK : 1 ≤ K)
    (hh : ∀ a s, IsSelfAdjoint (h a s)) {η : ℕ → Fin (r + 1) → ℝ}
    (hη : ∀ j < D, ∀ a, ∀ x ∈ Set.Ico (0 : ℝ) 1, ‖h a (j + x)‖ ≤ η j a) (P : E → Prop)
    [DecidablePred P] :
    ∑ k : Fin (D * K * (r + 1)) with P (fineLoc ev D K k), ‖fineX h D K k - 1‖ ≤
      ∑ p ∈ range D ×ˢ univ with P (ev p.1 p.2), η p.1 p.2 := by
  classical
  have hDK : 1 ≤ D * K := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  let pr : ℕ → Fin (r + 1) → ℕ × Fin (r + 1) := fun j a => (j, a)
  have hlt : ∀ k : Fin (D * K * (r + 1)), (fineLoc pr D K k).1 < D := fun k =>
    (Nat.div_lt_iff_lt_mul hK).2 (fstep_lt k hDK)
  have hterm : ∀ k : Fin (D * K * (r + 1)), ‖fineX h D K k - 1‖ ≤
      1 / K * η (fineLoc pr D K k).1 (fineLoc pr D K k).2 := fun k => by
    refine (norm_stepExp_sub_one_le_mul (hh _ _) (by rw [fineΔ_eq hD]; positivity)).trans ?_
    rw [fineΔ_eq hD]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : ftime r D K k = ((fstep r (D * K) k / K : ℕ) : ℝ) +
        ((fstep r (D * K) k % K : ℕ) : ℝ) * (1 / K) := by
      have h2 : ((fstep r (D * K) k : ℕ) : ℝ) = K * ((fstep r (D * K) k / K : ℕ) : ℝ) +
          ((fstep r (D * K) k % K : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod _ _).symm
      rw [ftime, fineΔ_eq hD, h2]
      field_simp
    rw [h1]
    exact hη _ (hlt k) _ _ (NonMarkovianLimit.mul_one_div_mem_Ico (Nat.mod_lt _ hK))
  have hmaps : ∀ k ∈ univ.filter fun k => P (fineLoc ev D K k),
      fineLoc pr D K k ∈ (range D ×ˢ univ).filter fun p => P (ev p.1 p.2) := fun k hk =>
    mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (hlt k), mem_univ _⟩, (mem_filter.1 hk).2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun p hp => ?_
  have hp1 : p.1 < D := mem_range.1 (mem_product.1 (mem_filter.1 hp).1).1
  have hη0 : 0 ≤ η p.1 p.2 := (norm_nonneg _).trans (hη p.1 hp1 p.2 0 ⟨le_rfl, one_pos⟩)
  have hcard : #((univ.filter fun k => P (fineLoc ev D K k)).filter
      fun k => fineLoc pr D K k = p) ≤ K := by
    refine (card_le_card fun k hk => Fintype.mem_fiber.2 (mem_filter.1 hk).2).trans
      ((card_block_fineLoc_le pr hDK p).trans ?_)
    have h1 : locCount pr D p ≤ 1 := card_le_one.2 fun q hq q' hq' =>
      (mem_filter.1 hq).2.trans (mem_filter.1 hq').2.symm
    simpa using Nat.mul_le_mul_left K h1
  calc _ ≤ ∑ _k ∈ (univ.filter fun k => P (fineLoc ev D K k)).filter
        fun k => fineLoc pr D K k = p, 1 / K * η p.1 p.2 :=
        sum_le_sum fun k hk => by
          have h1 := hterm k
          rwa [(mem_filter.1 hk).2] at h1
    _ ≤ K * (1 / K * η p.1 p.2) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (by positivity)
    _ = η p.1 p.2 := by field_simp

end NonMarkovianModel

namespace NonMarkovianLimit

open NonMarkovianModel FaultPathExpansion

variable {A : Type*} [CStarAlgebra A] {r : ℕ} (HS HB : ℝ → A) (h : Fin (r + 1) → ℝ → A)
  {Loc : Type*} [Fintype Loc] [DecidableEq Loc] (ev : ℕ → Fin (r + 1) → Finset Loc)

/-- **The fault-path operators for couplings of several locations**, with an operator inserted
before the time step `c`: the term `a` acts during the time step `j` at the locations `ev j a`, and
the operator of `Φ` is the sum of the operators of the sets of terms that act together at the
locations of `Φ`. -/
noncomputable def collectiveW (D c : ℕ) (Φ : Finset Loc) : A →ₗ[ℂ] A :=
  ∑ F : Finset (Finset Loc) with F.biUnion id = Φ, cutW HS HB h ev D c F

/-- **The fault-path operators sum to the evolution with the operator inserted.** -/
theorem sum_collectiveW (D c : ℕ) :
    ∑ Φ, collectiveW HS HB h ev D c Φ = cutEvolution HS HB h ev D c univ := by
  rw [← sum_cutW]
  exact sum_fiberwise_of_maps_to (g := fun F : Finset (Finset Loc) => F.biUnion id)
    (fun _ _ => mem_univ _) _

variable {HS HB h ev} {D c : ℕ}

/-- For a finite number of steps the operators are those of the events that act at a set of
locations. -/
theorem sum_fineW_eq_coverWeight (K : ℕ) (Φ : Finset Loc) :
    ∑ F : Finset (Finset Loc) with F.biUnion id = Φ, fineW HS HB h ev D K F =
      PowerLawThreshold.coverWeight (fineEvolution (r := r) HS HB D K) (fineLoc ev D K)
        (fun k => fineX h D K k) Φ := by
  unfold PowerLawThreshold.coverWeight fineW fineWeight
  rw [← sum_fiberwise_of_maps_to (g := fun G : Finset (Fin (D * K * (r + 1))) =>
    G.image (fineLoc ev D K))
    (t := univ.filter fun F : Finset (Finset Loc) => F.biUnion id = Φ) fun G hG => ?_]
  · refine sum_congr rfl fun F hF => sum_congr ?_ fun _ _ => rfl
    ext G
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hG => ⟨?_, hG⟩, fun hG => hG.2⟩
    rw [← (mem_filter.1 hF).2, ← hG, image_biUnion]
    rfl
  · rw [mem_filter, image_biUnion]
    exact ⟨mem_univ _, (mem_filter.1 hG).2⟩

/-- **The bound of Lemma 15.6 for couplings of several locations**, without an operator inserted. -/
theorem isLocallyBounded_collective_limitW [Nontrivial A] (hD : 1 ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    {η : ℕ → Fin (r + 1) → ℝ}
    (hη : ∀ j < D, ∀ a, ∀ x ∈ Set.Ico (0 : ℝ) 1, ‖h a (j + x)‖ ≤ η j a) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ j < D, ∀ a, #(ev j a) ≤ m) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hR : ∀ l, ∑ p ∈ range D ×ˢ univ with l ∈ ev p.1 p.2, η p.1 p.2 ≤ q ^ m) :
    IsLocallyBounded (fun Φ => ∑ F : Finset (Finset Loc) with F.biUnion id = Φ,
      limitW HS HB h ev D F) fun _ => q := by
  intro S
  have hf : Filter.Tendsto (fun K : ℕ => ‖∑ Φ with S ⊆ Φ, ∑ F : Finset (Finset Loc)
      with F.biUnion id = Φ, fineW HS HB h ev D (K + 1) F‖) Filter.atTop
      (nhds ‖∑ Φ with S ⊆ Φ, ∑ F : Finset (Finset Loc) with F.biUnion id = Φ,
        limitW HS HB h ev D F‖) :=
    ((tendsto_finsetSum _ fun Φ _ => tendsto_finsetSum _ fun F _ =>
      tendsto_fineW_of_stepwise hD hcS hcB hch F).comp (Filter.tendsto_add_atTop_nat 1)).norm
  refine le_of_tendsto' hf fun K => ?_
  simp only [sum_fineW_eq_coverWeight]
  have hK := Nat.succ_pos K
  exact PowerLawThreshold.isLocallyBounded_coverWeight _
    (norm_interleavedProduct_le fun k => norm_fineG_le HS HB hHS hHB k) _ _
    (fun _ => norm_stepExp_le_one (hh _ _) _) hm0
    (fun k => hm _ ((Nat.div_lt_iff_lt_mul hK).2 (fstep_lt k (Nat.mul_pos hD hK))) _)
    (pow_nonneg hq0 m)
    (fun l => (sum_norm_fineX_sub_one_le h ev hD hK hh hη (l ∈ ·)).trans (hR l)) hq0 hq1 le_rfl S

/-- **The bound of Lemma 15.6 for couplings of several locations** (Section 15.8.5): let the term
`a` have norm at most `η j a` during the time step `j`, let it act at no more than `m` locations,
and let the terms that act at any one location have the total strength at most `q ^ m`, `q ≤ 1`.
Then the fault-path operators with a unitary operator inserted are locally bounded with the rate
`q`. -/
theorem isLocallyBounded_collectiveW [Nontrivial A] (hD : 1 ≤ D) (hc : c ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    {η : ℕ → Fin (r + 1) → ℝ}
    (hη : ∀ j < D, ∀ a, ∀ x ∈ Set.Ico (0 : ℝ) 1, ‖h a (j + x)‖ ≤ η j a) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ j < D, ∀ a, #(ev j a) ≤ m) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hR : ∀ l, ∑ p ∈ range D ×ˢ univ with l ∈ ev p.1 p.2, η p.1 p.2 ≤ q ^ m) {V : A}
    (hV : V ∈ unitary A) :
    IsLocallyBounded (fun Φ => collectiveW HS HB h ev D c Φ V) fun _ => q := by
  intro S
  have h1 := isLocallyBounded_collective_limitW (ev := ev) (HS := conjFrom c V HS)
    (HB := conjFrom c V HB) (h := fun a => conjFrom c V (h a)) hD (isSelfAdjoint_conjFrom hHS V)
    (isSelfAdjoint_conjFrom hHB V) (fun a => isSelfAdjoint_conjFrom (hh a) V) (hcS.conjFrom V)
    (hcB.conjFrom V) (fun a => (hch a).conjFrom V)
    (fun j hj a x hx => (norm_conjFrom_le hV (h a) _).trans (hη j hj a x hx)) hm0 hm hq0 hq1 hR S
  simp only [collectiveW, LinearMap.sum_apply, cutW_eq_mul hc hcS hcB hch hV, ← mul_sum]
  rwa [CStarRing.norm_mem_unitary_mul _ hV]

end NonMarkovianLimit
