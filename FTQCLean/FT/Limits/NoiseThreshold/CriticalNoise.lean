/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.NoiseThreshold.MajorityTree

/-!
# The critical noise of arbitrary `k`-qubit operations is `1 - Θ(1 / √k)`

`ForgetsInput k q` says that all sufficiently deep circuits of arbitrary quantum operations of
fan-in at most `k`, with depolarizing noise of strength `q` on every input of every gate, have
one-qubit outputs that are independent of the input up to `ε`. The depth depends on `ε`, `k` and `q`
only, not on the number of qubits.

**Theorem** (`critical_noise`). For `k ≥ 1` and `0 ≤ q < 1`: if `1 - q ≤ 1 / √(3 k)` all circuits
forget their input, and if `1 - q ≥ 4 / √k` some do not.

The first part replaces the condition `1 - q < 1 / k` of Razborov (arXiv:quant-ph/0310136) and
removes the restriction to mixtures of unitaries of Kempe, Regev, Unger and de Wolf
(arXiv:0802.1464, Theorem 1). The second part is von Neumann's majority tree.
-/

open Matrix Finset UpperBounds
open scoped ComplexOrder MatrixOrder

namespace ArbitraryGates

/-- Deep circuits of gates of fan-in at most `k` with noise of strength `q` forget their input,
uniformly in the number of qubits. -/
def ForgetsInput (k : ℕ) (q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (blk : ℕ → ι → β) (A : ℕ → β → Finset ι) (G : ℕ → β → KrausFamily (ι → ZMod 2) (ι → ZMod 2)),
    (∀ t b, IsGate (blockSet (blk t) b) (A t b) (G t b)) → (∀ t b, (A t b).card ≤ k) →
    ∀ ρ σ : QubitOp ι, ρ.PosSemidef → ρ.trace = 1 → σ.PosSemidef → σ.trace = 1 →
    ∀ t, T ≤ t → ∀ (i : ι) (E : QubitOp ι), IsLocal {i} E → IsEffect E →
      |(E * run (fun _ _ => q) (fun t => layer (G t) univ.toList) ρ t).trace.re -
        (E * run (fun _ _ => q) (fun t => layer (G t) univ.toList) σ t).trace.re| ≤ ε

/-- Above the threshold condition `k η (1 - q) < 1` every circuit forgets its input. -/
theorem forgetsInput_of_mul_eta_lt_one {k : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : k * eta (1 - q) < 1) : ForgetsInput k q := by
  intro ε hε
  have he := eta_nonneg (sub_nonneg.2 hq1)
  have hx : 0 ≤ k * eta (1 - q) := by positivity
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε ^ 2) h
  refine ⟨T, fun ι β _ _ _ _ blk A G hG hk ρ σ hρ hρ1 hσ hσ1 t ht i E hE hEe => ?_⟩
  refine (abs_sub_le_of_fanIn hq0 hq1 hG hk hρ hσ hρ1 hσ1 t hE hEe).trans ?_
  rw [card_singleton, Nat.cast_one, one_mul]
  exact Real.sqrt_le_iff.2 ⟨hε.le, (pow_le_pow_of_le_one hx h.le ht).trans hT.le⟩

/-- For `1 - q ≥ 4 / √k` some circuits of every depth remember a bit. -/
theorem not_forgetsInput {k : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hk : 16 ≤ k * (1 - q) ^ 2) : ¬ ForgetsInput k q := by
  intro h
  obtain ⟨T, hT⟩ := h (1 / 4) (by norm_num)
  obtain ⟨ι, _, _, blk, G, ρ, σ, E, i, hG, hcard, hρ, hρ1, hσ, hσ1, hE, hEe, hge⟩ :=
    exists_circuit_of_sixteen_le hq0 hq1 hk T
  have := hT ι ι blk (fun t b => blockSet (blk t) b) G hG hcard ρ σ hρ hρ1 hσ hσ1 T le_rfl i E hE
    hEe
  linarith

/-- **The critical noise of `k`-qubit operations is `1 - Θ(1 / √k)`.** -/
theorem critical_noise {k : ℕ} (hk : 0 < k) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (1 - q ≤ 1 / √(3 * k) → ForgetsInput k q) ∧ (4 / √k ≤ 1 - q → ¬ ForgetsInput k q) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun h => forgetsInput_of_mul_eta_lt_one hq0 hq1.le
    (mul_eta_lt_one_of_sqrt_le hk hq1.le (by linarith)), fun h => not_forgetsInput hq0 hq1 ?_⟩
  have h1 : (4 / √(k : ℝ)) ^ 2 ≤ (1 - q) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow, Real.sq_sqrt hk'.le, div_le_iff₀ hk'] at h1
  linarith

/-- **Two-qubit operations**: with noise of strength `q ≥ 0.3925` every circuit of arbitrary
two-qubit operations forgets its input. -/
theorem forgetsInput_two {q : ℝ} (hq : 0.3925 ≤ q) (hq1 : q ≤ 1) : ForgetsInput 2 q :=
  forgetsInput_of_mul_eta_lt_one (by linarith) hq1 (two_mul_eta_lt_one hq hq1)

end ArbitraryGates
