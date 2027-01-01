/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.QuantumTanner.RandomLocal
import FTQCLean.FT.ConstantOverhead.QuantumTanner.SingleShotFamily

/-!
# Single-shot quantum Tanner families from expanders alone

`SingleShotTannerFamily` adds to `QuantumTannerFamily` the hypotheses of the single-shot
decoders. The main one is product expansion of the local codes and of their duals (`hpe`, `hpe'`).
The local codes of `QuantumTannerExpanders.toFamily` are random codes, which are
`1 / (2 s²)`-product-expanding (`LinearCode.exists_good_localCodes_pe`, after Kalachev–Panteleev,
Theorem 1). The decoder constants can then be chosen explicitly: `ε = 1 / 2`,
`ρ = 1 / (2 s²)`, `α = 1 / (8192 D²)`. The size condition `hbig` reduces to
`12288 · 2³⁰ D⁴ ≤ s⁴`, which follows from `32768 D³ ≤ s`.

So the circuit-level single-shot memory (`SingleShotTannerFamily.singleShot_memory`), with a
threshold independent of the code size, holds for quantum Tanner codes built from expander data
alone (`QuantumTannerExpanders.toSingleShot`).

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641.
* G. Kalachev and P. Panteleev, *Two-sided robustly testable codes*, arXiv:2206.09973.
-/

open LinearCode

namespace QuantumTannerExpanders

variable (E : QuantumTannerExpanders)

theorem s_pos : 0 < E.s := by have := E.hregime.s_ge; omega

/-- The decoder's small-set constant `α = 1 / (8192 D²)`. -/
noncomputable def ssAlpha : ℝ := 1 / (8192 * (E.D : ℝ) ^ 2)

theorem D_pos_real : (0 : ℝ) < E.D := by exact_mod_cast E.hregime.D_pos

theorem hαL : 2048 * E.ssAlpha ≤ (1 / 2 / (E.D : ℝ)) ^ 2 := by
  have hD := E.D_pos_real
  unfold ssAlpha
  rw [div_pow, div_pow]
  field_simp
  norm_num

theorem hαδ : 8 * E.ssAlpha ≤ 1 / 2 / (E.D : ℝ) := by
  have hD := E.D_pos_real
  have hD1 : (1 : ℝ) ≤ E.D := by exact_mod_cast E.hregime.D_pos
  unfold ssAlpha
  rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem hbig : (12288 : ℝ) ≤ (1 / 2 * peRho E.s * E.ssAlpha) ^ 2 * ((E.Δ : ℕ) : ℝ) := by
  have hΔ : (E.s : ℝ) ^ 8 ≤ ((E.Δ : ℕ) : ℝ) := by exact_mod_cast E.hΔ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hΔ (sq_nonneg _))
  have hD := E.D_pos_real
  have hs0 : (0 : ℝ) < E.s := by exact_mod_cast E.s_pos
  -- `32768 D ≤ s`
  have hDs : (32768 : ℝ) * E.D ≤ E.s := by
    have h1 : E.D ≤ E.D ^ 3 := Nat.le_self_pow (by norm_num) _
    have : 32768 * E.D ≤ E.s := le_trans (Nat.mul_le_mul_left _ h1) E.hs
    exact_mod_cast this
  have h4 : ((32768 : ℝ) * E.D) ^ 4 ≤ (E.s : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hDs 4
  unfold peRho ssAlpha
  rw [show (1 / 2 * (1 / (2 * (E.s : ℝ) ^ 2)) * (1 / (8192 * (E.D : ℝ) ^ 2))) ^ 2 *
      (E.s : ℝ) ^ 8 = (E.s : ℝ) ^ 4 / (2 ^ 30 * (E.D : ℝ) ^ 4) by field_simp; ring]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_pos hD 4]

/-- **Single-shot quantum Tanner families from expanders alone.** The family `E.toFamily`, whose
random local codes are product-expanding, with decoder constants `ε = 1 / 2`,
`ρ = 1 / (2 s²)` and `α = 1 / (8192 D²)`. -/
noncomputable def toSingleShot : SingleShotTannerFamily where
  toQuantumTannerFamily := E.toFamily
  ε := 1 / 2
  ρ := peRho E.s
  α := E.ssAlpha
  hε := by norm_num
  hε1 := by norm_num
  hρ := by have := E.s_pos; unfold peRho; positivity
  hα := by have := E.D_pos_real; unfold ssAlpha; positivity
  hpe m := (E.spec m).pe
  hpe' m := (E.spec m).pe'
  hαL := E.hαL
  hαδ := E.hαδ
  hbig := E.hbig

@[simp] theorem toSingleShot_toQuantumTannerFamily :
    E.toSingleShot.toQuantumTannerFamily = E.toFamily := rfl

@[simp] theorem toSingleShot_ρ : E.toSingleShot.ρ = peRho E.s := rfl

/-- The single-shot threshold of expander families is positive, for every schedule depth. -/
theorem singleShot_threshold_pos (S : ℕ) : 0 < E.toSingleShot.threshold S :=
  E.toSingleShot.threshold_pos S

/-- **Constant space overhead**: the data qubits and the ancillas of both types of checks number
at most `20` per logical qubit, because the rate is at least `1 / 4`. -/
theorem card_circuitQubits_le_mul (m : ℕ) :
    Fintype.card (QuantumTanner.Sq (E.A m) (E.B m)) +
        Fintype.card (QuantumTanner.ZRow (E.CA m) (E.CB m)) +
        Fintype.card (QuantumTanner.XRow (E.CA m) (E.CB m)) ≤
      20 * (E.toFamily.qcode m).toStabCode.numLogical := by
  have h := E.toSingleShot.card_circuitQubits_le_blockLen m
  have h2 := E.blockLen_le_four_mul_numLogical m
  exact h.trans (by change 5 * (Fintype.card (E.G m) * E.Δ ^ 2) ≤ _; omega)

/-- **Single-shot memory from expanders alone: the three headline facts.** For quantum Tanner
codes built from expander data with random local codes:
* the circuit-level threshold is positive for every schedule depth `S`, and does not depend on the
  code size (the memory statement itself is `SingleShotTannerFamily.singleShot_memory`);
* data qubits and ancillas number at most `20` per logical qubit;
* for `T m ≤ a |G_m|^β` rounds, the failure bound `2 (T m + 1) 2^{-(k_m + 1)}` tends to `0`. -/
theorem singleShot_headline (S β : ℕ) {a : ℝ} (T : ℕ → ℕ)
    (hT : ∀ m, (T m : ℝ) + 1 ≤ a * (Fintype.card (E.G m) : ℝ) ^ β) :
    0 < E.toSingleShot.threshold S ∧
    (∀ m, Fintype.card (QuantumTanner.Sq (E.A m) (E.B m)) +
        Fintype.card (QuantumTanner.ZRow (E.CA m) (E.CB m)) +
        Fintype.card (QuantumTanner.XRow (E.CA m) (E.CB m)) ≤
      20 * (E.toFamily.qcode m).toStabCode.numLogical) ∧
    Filter.Tendsto (fun m => 2 * ((T m + 1) * (1 / 2 : ℝ) ^ (E.toSingleShot.budget m + 1)))
      Filter.atTop (nhds 0) :=
  ⟨E.toSingleShot.threshold_pos S, fun m => E.card_circuitQubits_le_mul m,
    E.toSingleShot.tendsto_failBound_poly β T hT⟩

end QuantumTannerExpanders
