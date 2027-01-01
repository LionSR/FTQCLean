/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.Noisy
import FTQCLean.Quantum.Channel.Phase.Contrast

/-!
# The duration of uninterrupted motion

A noisy transported syndrome has to preserve all logical qubits.
At an uninterrupted move the only quantum memory is the array itself.
Even a perfect recovery after that move cannot violate the resulting
storage bound. At fixed physical overhead the duration is bounded
independently of the block length.
-/

open Finset KrausFamily

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)}
  {M : B → Pauli δ} {C : StabCode δ} {T₂ : ℝ}

namespace PhaseNoise

/-- Only transport and waits accrue idle time in this noise model. -/
def idle : Op A → ℕ
  | .move _ τ | .wait τ => τ
  | _ => 0

/-- Independent Markovian dephasing of all atoms during moves and waits,
with perfect active gates and measurements. -/
noncomputable def storage (A : Type) [Fintype A] [DecidableEq A] (hT : 0 < T₂) :
    PhaseNoise A where
  weight o := phaseLaw (fun _ => t2DephasingParam T₂ (idle o))
  nonneg o := phaseLaw_nonneg (fun _ => t2DephasingParam_nonneg hT (by positivity))
    (fun _ => t2DephasingParam_le_one)
  total _ := sum_phaseLaw _

/-- The assumption on movement alone. All other operations can carry
arbitrary spatially correlated phase noise. -/
def MovesDephase (ν : PhaseNoise A) (T₂ : ℝ) : Prop :=
  ∀ q τ, ν.weight (.move q τ) = phaseLaw (fun _ => t2DephasingParam T₂ τ)

theorem storage_moves (hT : 0 < T₂) : (storage A hT).MovesDephase T₂ := fun _ _ => rfl

variable {ν : PhaseNoise A} {g f : δ ↪ A} {a : A → F2}
  {s : List F2 → Outside f → B → F2} {F : List F2 → Outside f → Pauli δ}

/-- For *any* operation with the stated dephasing law, the actual average
score of a complete run satisfies the finite-size dephasing converse.
A valid schedule is only needed for the later geometric constraints. -/
theorem wait_bound (hM : C.IsGeneratedBy M) {o : Op A} (ho : o ∈ σ) {τ : ℝ}
    (hν : ν.weight o = phaseLaw (fun _ => t2DephasingParam T₂ τ)) :
    2 ^ C.numLogical * (ν.average params c σ (wordScore M g f a s F)) ^ 2 ≤
      (1 + Real.exp (-(2 * τ) / T₂)) ^ Fintype.card A := by
  obtain ⟨test, hb, he⟩ := ν.gap params c ho (wordScore M g f a s F)
    (fun _ _ hm hn => phase_interruption hm hn hM g f a s F)
  rw [he, hν]
  rw [← one_mul ((2 : ℝ) ^ Fintype.card A)] at hb
  simpa only [one_mul] using hb.wait (by positivity) T₂ τ

/-- The squared visibilities of the individual atoms must collectively
cover the information demand. A perfectly shielded atom contributes one. -/
theorem visibility_bound (hM : C.IsGeneratedBy M) (hk : 0 < C.numLogical)
    {o : Op A} (ho : o ∈ σ) {p : A → ℝ} (hν : ν.weight o = phaseLaw p)
    {η : ℝ} (hη : 1 ≤ 2 ^ C.numLogical * η)
    (hs : η ≤ ν.average params c σ (wordScore M g f a s F)) :
    phaseDemand (2 ^ C.numLogical) η ≤ ∑ i, (1 - 2 * p i) ^ 2 := by
  obtain ⟨test, hb, he⟩ := ν.gap params c ho (wordScore M g f a s F)
    (fun _ _ hm hn => phase_interruption hm hn hM g f a s F)
  rw [he, hν] at hs
  exact hb.visibility (le_self_pow₀ (by norm_num) hk.ne') p hη hs

/-- A single continuous move forces exponential storage cost. This version
retains the exact advantage over random guessing even at `k = 1`. -/
theorem MovesDephase.cost (hν : ν.MovesDephase T₂) (hM : C.IsGeneratedBy M)
    (hk : 0 < C.numLogical) {q : A → Point} {τ : ℕ} (ho : .move q τ ∈ σ)
    {η : ℝ} (hη : 1 ≤ 2 ^ C.numLogical * η)
    (hs : η ≤ ν.average params c σ (wordScore M g f a s F)) :
    phaseDemand (2 ^ C.numLogical) η * Real.exp (2 * τ / T₂) ≤ Fintype.card A := by
  have h := visibility_bound hM hk ho (hν q τ) hη hs
  have he : (1 - 2 * t2DephasingParam T₂ τ) ^ 2 = Real.exp (-(2 * τ) / T₂) := by
    rw [show 1 - 2 * t2DephasingParam T₂ τ = Real.exp (-τ / T₂) by
      unfold t2DephasingParam
      ring, sq, ← Real.exp_add, show -(τ : ℝ) / T₂ + -τ / T₂ = -(2 * τ) / T₂ by ring]
  rw [sum_const, card_univ, nsmul_eq_mul, he, neg_div, Real.exp_neg, ← div_eq_mul_inv] at h
  exact (le_div_iff₀ (Real.exp_pos _)).mp h

end PhaseNoise

/-- Logical dimension in nats, allowing the collision-test loss at
success strictly above `2^(-(t+1))`. -/
noncomputable def memoryDemand (k t : ℕ) : ℝ :=
  ((k : ℝ) - 2 * (t + 1 : ℕ)) * Real.log 2

theorem memoryDemand_pos {k t : ℕ} (hk : 2 * (t + 1) < k) : 0 < memoryDemand k t := by
  unfold memoryDemand
  exact mul_pos (sub_pos.mpr (by exact_mod_cast hk)) (Real.log_pos (by norm_num))

/-- Keeping the score above a dyadic threshold across an interval `τ`
requires exponentially many atoms in `τ / T₂`. No independence between
the input and any external reference is required. -/
theorem storage_cost {k t N : ℕ} {τ S : ℝ}
    (h : 2 ^ k * S ^ 2 ≤ (1 + Real.exp (-(2 * τ) / T₂)) ^ N)
    (hs : 1 < 2 ^ (t + 1) * S) :
    memoryDemand k t * Real.exp (2 * τ / T₂) < N := by
  have ht : (2 : ℝ) ^ k <
      (2 ^ (t + 1) : ℝ) ^ 2 * (1 + Real.exp (-(2 * τ) / T₂)) ^ N := calc
    _ < 2 ^ k * (2 ^ (t + 1) * S) ^ 2 :=
      lt_mul_of_one_lt_right (by positivity) (one_lt_pow₀ hs (by decide))
    _ = (2 ^ (t + 1) : ℝ) ^ 2 * (2 ^ k * S ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hl := Real.log_lt_log (by positivity) ht
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow] at hl
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < 1 + Real.exp (-(2 * τ) / T₂) by positivity)
  have hcost : memoryDemand k t < (N : ℝ) * Real.exp (-(2 * τ) / T₂) := by
    unfold memoryDemand
    push_cast at hl ⊢
    linarith only [hl, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) N)]
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv] at hcost
  exact (lt_div_iff₀ (Real.exp_pos _)).mp hcost

/-- Maximum duration in whole clock ticks from the storage bound.
It grows only logarithmically with the atom overhead. -/
noncomputable def horizon (T₂ : ℝ) (N : ℕ) (κ : ℝ) : ℕ :=
  ⌊T₂ / 2 * Real.log (N / κ)⌋₊

theorem le_horizon {κ : ℝ} {N τ : ℕ} (hT : 0 < T₂) (hk : 0 < κ)
    (h : κ * Real.exp (2 * τ / T₂) ≤ N) :
    τ ≤ horizon T₂ N κ := by
  have he := (le_div_iff₀' hk).mpr h
  have hl := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp, div_le_iff₀ hT] at hl
  exact Nat.le_floor (by linarith)

end AtomArray.Transport
