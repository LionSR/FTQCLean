/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Entropy.DephasingBudget
import QICLean.Channel.Entanglement.MaxEntangledOverlap
import QICLean.Entropy.MutualInformation.EffectMutualInformation

/-!
# Entropy budget with a Bell test

The binary relative entropy of Bell acceptance against the product
of the marginals gives a lower bound for coherent information when
the reference is tracial. Substituting this bound gives a cost inequality
in terms of a measured fidelity.
-/

open Matrix DephasingStorage
open scoped ComplexOrder Kronecker

namespace Reliability.Budget

noncomputable section

variable {d n r : ℕ}

/-- The tracial marginal on the reference obtained by sending half of a Bell state. -/
def mixed (r : ℕ) := ((r : ℂ))⁻¹ • (1 : Matrix (Fin r) (Fin r) ℂ)

/-- Coherent information certified by one projector on a pair of dimension r. -/
def certified (r : ℕ) (F : ℝ) : ℝ :=
  binaryRelativeEntropy F ((r : ℝ)⁻¹ / r) - Real.log r

theorem bell [NeZero r] {A : State r r} (ha : A.PosSemidef) (ht : A.trace = 1)
    (hm : partialTraceRight A = mixed r) :
    certified r (maxEntangledOverlap r A) ≤ coherentInfo A := by
  have h := binaryRelativeEntropy_le_mutualInformation ha ht
    (omegaProj_posSemidef r) (one_sub_omegaProj_posSemidef r)
  rw [← stateEntropy_eq, ← stateEntropy_eq, ← stateEntropy_eq, hm, trace_mul_comm A,
    trace_mul_comm (_ ⊗ₖ _), ← maxEntangledOverlap_def, ← maxEntangledOverlap_def,
    maxEntangledOverlap_kronecker, mixed, stateEntropy_maximallyMixed] at h
  have he : (((r : ℂ)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℂ))ᵀ * partialTraceLeft A).trace.re =
      (r : ℝ)⁻¹ := by
    rw [transpose_smul, transpose_one, smul_mul_assoc, one_mul, trace_smul,
      trace_partialTraceLeft, ht, smul_eq_mul, mul_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [he] at h
  unfold certified coherentInfo
  linarith

theorem marginal {N : ℕ → Map d d} {C : ℕ → KrausFamily (Fin d) (Fin d)}
    (hn : ∀ t, IsKrausCPTP (N t)) (hc : ∀ t, (C t).IsTP)
    (A : State r d) (T : ℕ) :
    partialTraceRight (run N C A T) = partialTraceRight A := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [run, partialTraceRight_idTensorMap (hn t).trace_map,
      partialTraceRight_idTensorMap (KrausFamily.isKrausCPTP_map (hc t)).trace_map, ih]

/-- At each step a fresh block of zeros may be attached and equally many qubits
discarded. The error appears only in the terminal Bell overlap. -/
theorem bell_supply [NeZero r] {v : ℕ → ℝ} (hv : ∀ t, 0 < v t) (hw : ∀ t, v t ≤ 1)
    {u : ℕ → ℕ} {U : ∀ t, Gate (2 ^ n) (u t)} (hu : ∀ t, (U t)ᴴ * U t = 1)
    {ρ : State r (2 ^ n)} (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hm : partialTraceRight ρ = mixed r) (T : ℕ) {D : Map (2 ^ n) r} (hd : IsKrausCPTP D) :
    let A := idTensorMap D (run (fun t ↦ dephN (v t) n) (fun t ↦ fresh (U t)) ρ T)
    (1 + ∑ t ∈ Finset.range T, price (v t)) * certified r (maxEntangledOverlap r A) ≤
      ((n : ℝ) + ∑ t ∈ Finset.range T, (u t : ℝ)) * Real.log 2 - stateEntropy ρ := by
  intro A
  have hn := fun t ↦ isKrausCPTP_dephN (by linarith [hv t] : -1 ≤ v t) (hw t) n
  have hc := fun t ↦ fresh_tp (hu t)
  obtain ⟨hs, he⟩ := states hn hc hp ht T
  have hD := idTensorMapLM_isKrausCPTP (δ := Fin r) hd
  have ha : A.PosSemidef := hD.map_posSemidef hs
  have hi : A.trace = 1 := (hD.trace_map _).trans he
  have hj : partialTraceRight A = mixed r := by
    unfold A
    rw [partialTraceRight_idTensorMap hd.trace_map, marginal hn hc, hm]
  have hpos : 0 ≤ 1 + ∑ t ∈ Finset.range T, price (v t) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun t _ ↦ price_nonneg (hv t) (hw t))
  exact (mul_le_mul_of_nonneg_left (bell ha hi hj) hpos).trans (dephasing hv hw hu hp ht T hd)

end

end Reliability.Budget
