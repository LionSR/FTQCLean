/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Duty
import FTQCLean.Quantum.Channel.Phase.Penalty

/-!
# The cost of high-rate storage

For a test of size `2^(-k)` on `N` phase bits, the allowable Rényi
entropy is at most the redundancy in nats plus a term for the
allowed error. We integrate this loss over the intervals between
Hadamards. The resulting bound keeps a logarithmic enhancement
when the redundancy is sublinear but larger than log block length.
-/

open Finset Real KrausFamily

namespace AtomArray.Transport.PhaseNoise

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {l σ r : List (Op A)} {ν : PhaseNoise A}
  {M : B → Pauli δ} {C : StabCode δ} {T₂ η q u : ℝ} {τ : Op A → ℕ}
  {g f : δ ↪ A} {a : A → F2}
  {s : List F2 → Outside f → B → F2} {F : List F2 → Outside f → Pauli δ}

/-- Redundancy in nats plus the cost of imperfect success, at order
`1 + 1/q`. The redundancy includes every spare atom. -/
noncomputable def slack (N k : ℕ) (η q : ℝ) : ℝ :=
  (N - (k : ℝ)) * log 2 - (q + 1) * log η

private theorem clock_penalty {k : ℕ} (hT : 0 < T₂) (hη : 0 < η) (hq : 1 ≤ q)
    (d : A → ℕ) (G : (A → F2) → ℝ)
    (h : HasTestBudget (2 ^ k) (2 ^ Fintype.card A) G) (hs : η ≤ clockAvg T₂ d G) :
    -slack (Fintype.card A) k η q ≤ ∑ i, -phasePenalty q (d i / T₂) := by
  have hq' : 0 < q := by linarith
  let p := fun i => t2DephasingParam T₂ (d i)
  have hb := h.phase_renyi (by positivity) p
    (fun i => t2DephasingParam_nonneg hT (by positivity))
    (fun _ => t2DephasingParam_le_one) (by positivity : 0 ≤ 1 / q) hη hs
  rw [log_pow] at hb
  have he (i : A) : phasePenalty q (d i / T₂) = log 2 - q * phaseMoment (p i) (1 / q) := by
    rw [phasePenalty, mul_sub, ← mul_assoc, mul_one_div_cancel hq'.ne', one_mul]
    simp only [p, t2DephasingParam, neg_div]
  simp only [he, sum_neg_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, slack]
  have ht := mul_le_mul_of_nonneg_left hb hq'.le
  rw [mul_add, ← mul_assoc, mul_one_div_cancel hq'.ne', one_mul, ← mul_assoc, mul_add,
    mul_one_div_cancel hq'.ne', mul_one] at ht
  linarith only [ht]

private theorem optimize {U N W T R c : ℝ} (hU : 0 < U) (hN : 0 < N) (hc : 0 < c)
    (h : T * (-U - N * -(2 * U / N)) ≤ W * (R * ((2 * U / N) ^ 2 / (4 * c)))) :
    N ^ 2 * T * c ≤ W * R * U := by
  rw [mul_neg, mul_div_cancel₀ _ hN.ne', show -U - -(2 * U) = U by ring] at h
  field_simp at h
  linarith only [h]

/-- **Near-unit-rate converse.** Write `U` for `slack N k η q` and take
`u = 6 U / N < 1/2`. The factor `lossSlope q u` is
`(1/2-u) log(1/u)/(1+log(1/u)/q)`. The order parameter `q ≥ 1` is free.
All qubits, including any extra ancillas, count toward `N`. -/
theorem DephasesFor.high_rate (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hM : C.IsGeneratedBy M) (hη : 0 < η)
    (hs : η ≤ ν.average params c (l ++ σ ++ r) (wordScore M g f a s F))
    (hq : 1 ≤ q) (hU : 0 < slack (Fintype.card A) C.numLogical η q)
    (hu : 6 * slack (Fintype.card A) C.numLogical η q ≤ Fintype.card A * u)
    (hu' : u < 1 / 2) :
    (Fintype.card A : ℝ) ^ 2 * (σ.map τ).sum * lossSlope q u ≤
      (Fintype.card A + (basisChanges σ : ℝ)) * T₂ *
        slack (Fintype.card A) C.numLogical η q := by
  let U := slack (Fintype.card A) C.numLogical η q
  have hn : 0 < (Fintype.card A : ℝ) := by
    by_contra! h
    rw [le_antisymm h (by positivity), zero_mul] at hu
    linarith
  have h0 : 0 < u := by
    by_contra! h
    linarith only [hU, hu, mul_nonpos_of_nonneg_of_nonpos hn.le h]
  have hb : 2 * U / Fintype.card A ≤ u / 3 := by
    rw [div_le_iff₀ hn]
    unfold U
    linarith only [hu]
  exact optimize hU hn (lossSlope_pos (by linarith) h0 hu')
    (hν.integrate hT hM hs (fun x => -phasePenalty q x) (clock_penalty hT hη hq)
      (fun _ hx => penalty_affine hq h0 hu' hb hx))

/-- **Optimized entropy bound.** Put `A₀ = -log η`, `R = (N-k) log 2 + A₀`
and `L = log(1/u) ≥ 1`. The order is eliminated analytically. The
denominator `(√(R/L) + √A₀)^2` covers the crossover from fixed redundancy
to growing redundancy. -/
theorem DephasesFor.crossover (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hM : C.IsGeneratedBy M) (hη : 0 < η) (hη' : η < 1)
    (hs : η ≤ ν.average params c (l ++ σ ++ r) (wordScore M g f a s F))
    (hu : 0 < u) (hL : 1 ≤ -log u)
    (hfit : let R := slack (Fintype.card A) C.numLogical η 0
      6 * (R + √(R * (-log u) * (-log η))) ≤ Fintype.card A * u) :
    (Fintype.card A : ℝ) ^ 2 * (σ.map τ).sum * (1 / 2 - u) ≤
      (Fintype.card A + (basisChanges σ : ℝ)) * T₂ *
        (√(slack (Fintype.card A) C.numLogical η 0 / (-log u)) + √(-log η)) ^ 2 := by
  let R := slack (Fintype.card A) C.numLogical η 0
  let L := -log u
  let z := √(-log η)
  let y := √(R / L)
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hk : C.numLogical ≤ Fintype.card A :=
    (Nat.sub_le _ _).trans (Fintype.card_le_of_embedding g)
  have hA := neg_pos.mpr (log_neg hη hη')
  have hR : -log η ≤ R := by
    simp only [R, slack, zero_add, one_mul]
    linarith only [mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hk : (C.numLogical : ℝ) ≤ _))
      (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  have hR' : 0 < R := hA.trans_le hR
  have hz : 0 < z := sqrt_pos.mpr hA
  have hy : 0 < y := sqrt_pos.mpr (div_pos hR' hL')
  have hz' : z ^ 2 = -log η := sq_sqrt hA.le
  have hy' : L * y ^ 2 = R := by
    rw [show y ^ 2 = R / L from sq_sqrt (by positivity)]
    exact mul_div_cancel₀ _ hL'.ne'
  let Q := L * y / z
  have hQ : 1 ≤ Q := by
    rw [show Q = L * y / z from rfl, le_div_iff₀ hz, one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [hz', mul_pow, sq L, mul_assoc, hy']
    exact hR.trans (le_mul_of_one_le_left hR'.le hL)
  have hU : slack (Fintype.card A) C.numLogical η Q = L * y * (y + z) := by
    have he : slack (Fintype.card A) C.numLogical η Q = R + Q * (-log η) := by
      unfold R slack
      ring
    rw [he, ← hy', ← hz']
    unfold Q
    field_simp
  have hfit' : 6 * slack (Fintype.card A) C.numLogical η Q ≤ Fintype.card A * u := by
    have he : √(R * L * (-log η)) = L * y * z := by
      rw [← hy', ← hz', show L * y ^ 2 * L * z ^ 2 = (L * y * z) ^ 2 by ring,
        sqrt_sq (by positivity)]
    change 6 * (R + √(R * L * (-log η))) ≤ _ at hfit
    rw [he, ← hy'] at hfit
    rw [hU]
    linarith only [hfit]
  have hu' : u < 1 / 2 := by
    apply (log_lt_log_iff hu (by norm_num : (0 : ℝ) < 1 / 2)).mp
    rw [one_div, log_inv]
    linarith only [hL, log_two_lt_d9]
  have hb := hν.high_rate hT hM hη hs hQ (by rw [hU]; positivity) hfit' hu'
  have he : lossSlope Q u = (1 / 2 - u) * (L * y / (y + z)) := by
    change (1 / 2 - u) * (L / (1 + L / (L * y / z))) = _
    field_simp
  rw [he, hU] at hb
  change _ ≤ _ * (y + z) ^ 2
  field_simp at hb
  linarith only [hb]

end AtomArray.Transport.PhaseNoise
