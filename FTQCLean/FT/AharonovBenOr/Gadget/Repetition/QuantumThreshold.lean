/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.QuantumChannel
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.Thresholds
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.ReadoutCQOutput

/-!
# Entangled trace-norm threshold for reversible affine programs

The logical encoder and decoder specify the boundary of the protected
memory and computation. Inside this boundary every primitive has a
physical address. A joint draw may select all the translation-invariant
devices, including devices that make coherent superpositions of flips.
-/

open Matrix Finset

open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

open PhysicalClock SupportedChannel TwoBlockSumBoundary

noncomputable section

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] {u : ℕ}

def joint (e : Fin u ≃ X × E) (ρ : Matrix (X × E) (X × E) ℂ) (K : KrausFamily X X) :
    Matrix (Fin u) (Fin u) ℂ := ((K.tensorRight E).map ρ).submatrix e e

omit [DecidableEq X] in
theorem joint_psd (e : Fin u ≃ X × E) {ρ : Matrix (X × E) (X × E) ℂ} (hρ : ρ.PosSemidef)
    (K : KrausFamily X X) : (joint e ρ K).PosSemidef :=
  ((K.tensorRight E).map_posSemidef hρ).submatrix e

theorem joint_trace (e : Fin u ≃ X × E) {ρ : Matrix (X × E) (X × E) ℂ} (ht : ρ.trace = 1)
    {K : KrausFamily X X} (hK : K.IsTP) : (joint e ρ K).trace = 1 := by
  exact (Equiv.sum_comp e (fun x => ((K.tensorRight E).map ρ) x x)).trans
    ((KrausFamily.trace_map (hK.tensorRight E) ρ).trans ht)

abbrev Sites (n m t r : ℕ) := (Fin t × Fin n) × Address (width m) r

variable {n m t r k : ℕ} {A Ω : Type} [Fintype A] [DecidableEq A] [Fintype Ω]

def marked (F : Finset (Sites n m t r)) (j : Fin t) (i : Fin n) : Labels (width m) r :=
  Address.faultLabels (slot _ _ (j, i)) F

theorem sparse (F : Finset (Sites n m t r)) :
    classify k F = ∅ ↔ ∀ j i, Labels.Sparse k (marked F j i) := by
  simp [classify, marked, Labels.Sparse, eq_empty_iff_forall_notMem]

variable (wire : Sites n m t r → Option A) (law : FaultRecordLaw A Ω)
  (d : Finset A × Ω → Fin t → Rack n m r) (e : Fin u ≃ Data n m × E)
  (ρ : Matrix (Data n m × E) (Data n m × E) ℂ)

def mean (hm : 0 < m) (p : Program n m t) : Matrix (Fin u) (Fin u) ℂ :=
  ∑ x : Finset A × Ω, (law.pairWeight x : ℂ) •
    joint e ρ (transfer hm p (marked (pull wire x.1)) (d x))

theorem accuracy (hm : 4 * k < m) {p : Program n m t} (hp : Reversible p)
    {μ : ℕ} (hw : ReuseLE wire μ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : ∀ a, law.rates a ≤ q ^ μ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    traceNorm (mean wire law d e ρ (by omega) p - joint e ρ (logical p)) ≤
      2 * (((t * n : ℕ) : ℝ) * bound (width m) k q r) := by
  classical
  refine (readoutCQ_traceNorm_le_event law
    (fun x => joint e ρ (transfer (by omega) p (marked (pull wire x.1)) (d x))) _
    (fun _ => joint_psd _ hρ _) (fun _ => joint_trace _ ht (transfer_tp _ _ _ _))
    (joint_psd _ hρ _) (joint_trace _ ht (logical_tp p hp))
    (fun F _ => coarse wire k F = ∅) ?_).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · intro x hx
    unfold joint
    rw [transfer_exact hm hp _ _ ((sparse _).mp hx)]
  · simpa only [FaultRecordLaw.jointEventMass, sum_filter, Fintype.sum_prod_type,
      ← Finset.ne_empty_iff_nonempty, Fintype.card_prod, Fintype.card_fin] using
      bad_mass law wire k hw hq hq1 hr

structure Budget (k : ℕ) (ε : ℝ) (r : ℕ) (p : Program n m t) : Prop where
  implementation : ∀ F d, Cost m (execute (r := r) p F d).channel
    (t * n * width m ^ r) (t * 3 ^ r) (n * (m * m) ^ r)
  volume : (Fintype.card (Sites n m t r) : ℝ) ≤ budget k (t * n) ε (t * n) (width m)
  time : ((t * 3 ^ r : ℕ) : ℝ) ≤ budget k (t * n) ε t 3
  parallelism : ((n * (m * m) ^ r : ℕ) : ℝ) ≤ budget k (t * n) ε n (m * m)
  storage : ((n * m * m ^ r : ℕ) : ℝ) ≤ budget k (t * n) ε (n * m) m

theorem resources (hk : 0 < k) (hm : 1 ≤ m) (p : Program n m t) (ε : ℝ) :
    Budget k ε (depth k (t * n) ε) p where
  implementation := execute_cost hm p
  volume := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_address]
    exact resource_at_depth _ hk _ _ _ (by rw [width_eq]; omega)
  time := resource_at_depth _ hk _ _ _ (by decide)
  parallelism := resource_at_depth _ hk _ _ _ (Nat.mul_pos hm hm)
  storage := resource_at_depth _ hk _ _ _ hm

/-- All input states and all finite references, uniformly in the
physical rates. A physical occurrence shared by up to μ virtual leaves
costs a single power-μ reduction in the certified threshold. -/
theorem stochastic_threshold (hk : 0 < k) (hm : 4 * k < m)
    {p : Program n m t} (hp : Reversible p) {ε : ℝ} (hε : 0 < ε) (μ : ℕ) :
    let r := depth k (t * n) (ε / 2)
    0 < cap (width m) k ^ μ ∧ Budget k (ε / 2) r p ∧
    ∀ (A Ω : Type) [Fintype A] [DecidableEq A] [Fintype Ω]
      (wire : Sites n m t r → Option A), ReuseLE wire μ →
      ∀ (law : FaultRecordLaw A Ω), (∀ a, law.rates a ≤ cap (width m) k ^ μ) →
      ∀ (d : Finset A × Ω → Fin t → Rack n m r)
        (E : Type) [Fintype E] [DecidableEq E] (u : ℕ) (e : Fin u ≃ Data n m × E)
        (ρ : Matrix (Data n m × E) (Data n m × E) ℂ), ρ.PosSemidef → ρ.trace = 1 →
        traceNorm (mean wire law d e ρ (by omega) p - joint e ρ (logical p)) ≤ ε := by
  intro r
  refine ⟨pow_pos (cap_pos _ _) _, resources hk (by omega) p _, ?_⟩
  intro B Ξ _ _ _ w hw L hL D S _ _ v i σ hσ ht
  exact (accuracy w L D i σ hm hp hw (cap_pos _ _).le (cap_le_one _ _) hL hσ ht).trans
    ((mul_le_mul_of_nonneg_left
      (bound_at_depth (width m) (t * n) hk (half_pos hε)) (by norm_num : (0 : ℝ) ≤ 2)).trans
        (by linarith))

end

end FTQCLean.AharonovBenOr.Repetition.Quantum
