/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.Crossings
import FTQCLean.FT.Readout.Parity

/-!
# Exact direct extraction with arbitrary fanout and interleaving

Prepare the control bits uniformly, with the local check phases and
the crossing graph, then fan them out within each check. Perform the
direct interactions, measure all controls in the X basis and report
one parity per check. Every raw branch is a constant multiple of
the original syndrome projector. Coarse graining recovers exactly
the original measurement instrument, on *all* input matrices.
-/

open Finset Matrix Pauli AncillaMeas

noncomputable section

namespace PauliReadout.Schedule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r d : ℕ}
  {M : Fin r → Pauli ι} {a : Fin r → ℕ}

/-- Amplitude before repeating the controls, on the original `r`
wires. Its phase is a product of one-wire phases and CZ signs. -/
def amplitude (s : Schedule M a d) (b : Fin r → F2) :=
  unit r * Complex.I ^ (s.adjust b).val

/-- Coherent repetition into the dedicated controls. -/
def prepared (s : Schedule M a d) (v : Wires a → F2) :=
  ∑ b : Fin r → F2, if copies a b = v then s.amplitude b else 0

/-- On even clocks the branches only require single-row phases
before fanout. -/
theorem Even.amplitude_eq {s : Schedule M a d} (hs : s.Even) (b : Fin r → F2) :
    s.amplitude b = unit r * Complex.I ^ (localPhase M b).val := by
  simp [amplitude, adjust, hs.graph_zero]

theorem prepared_copies (s : Schedule M a d) (ha : ∀ j, 0 < a j) (b : Fin r → F2) :
    s.prepared (copies a b) = s.amplitude b := by
  simp only [prepared, (copies_injective ha).eq_iff, Fintype.sum_ite_eq']

theorem prepared_sum (s : Schedule M a d) {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (B : (Wires a → F2) → V) :
    ∑ v, s.prepared v • B v = ∑ b, s.amplitude b • B (copies a b) := by
  simp only [prepared, sum_smul, ite_smul, zero_smul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => Fintype.sum_ite_eq (copies a b) (fun v => s.amplitude b • B v)

theorem amplitude_norm (s : Schedule M a d) (b : Fin r → F2) :
    star (s.amplitude b) * s.amplitude b = ((2 : ℂ) ^ r)⁻¹ := by
  have hh : star Complex.I * Complex.I = 1 := by simp
  rw [amplitude, star_mul', star_pow, mul_mul_mul_comm, ← mul_pow, hh, one_pow, mul_one, unit_norm]

/-- The required input resource has norm one. -/
theorem prepared_norm (s : Schedule M a d) (ha : ∀ j, 0 < a j) :
    star s.prepared ⬝ᵥ s.prepared = 1 := by
  rw [dotProduct_comm]
  change ∑ v, s.prepared v • star (s.prepared v) = (1 : ℂ)
  rw [s.prepared_sum (fun v => star (s.prepared v))]
  simp only [s.prepared_copies ha, smul_eq_mul]
  simp_rw [mul_comm (s.amplitude _), s.amplitude_norm]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]

/-- Contract the time-ordered controlled operations with the prepared
state and one raw product-X outcome. -/
def kraus (s : Schedule M a d) (x : Wires a → F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  ∑ v, s.prepared v • (walsh (Wires a) x v • toMatrix (s.run v))

private theorem summand (s : Schedule M a d) (x : Wires a → F2) (b : Fin r → F2) :
    s.amplitude b • (walsh (Wires a) x (copies a b) • toMatrix (s.run (copies a b))) =
      (unit (Fintype.card (Wires a)) * unit r) •
        (F2.sign ℂ (parity a x ⬝ᵥ b) • toMatrix (serial (fun j => select (M j) (b j)))) := by
  rw [← s.corrected b, map_mul, toMatrix_scalar, Matrix.smul_mul, one_mul,
    amplitude, walsh, Matrix.of_apply, sign_copies]
  simp only [smul_smul]
  congr 1
  ring

/-- **Exact Kraus operator** of every physical output word, without
a promised input subspace. -/
theorem kraus_eq (s : Schedule M a d) (ha : ∀ j, 0 < a j) (x : Wires a → F2) :
    s.kraus x =
      unit (Fintype.card (Wires a) - r) • synProj M (parity a x) := by
  have hh := wires_ge ha
  rw [Fintype.card_fin] at hh
  rw [kraus, s.prepared_sum (fun v => walsh (Wires a) x v • toMatrix (s.run v))]
  simp_rw [s.summand x]
  rw [← Finset.smul_sum, projector_expansion, smul_smul, unit_reduce hh]

/-- The unnormalized post-measurement data state for one reported
syndrome. Its trace gives the outcome probability on a density matrix. -/
def instrument (s : Schedule M a d) (y : Fin r → F2) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :=
  ∑ x : Wires a → F2 with parity a x = y, s.kraus x * ρ * (s.kraus x)ᴴ

/-- **Equality of instruments.** Combining raw outcomes by their
row parities gives exactly the ideal syndrome measurement including
the conditional state. Identity and redundant checks are allowed. -/
theorem instrument_eq (s : Schedule M a d) (ha : ∀ j, 0 < a j) (y : Fin r → F2)
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    s.instrument y ρ = synProj M y * ρ * (synProj M y)ᴴ := by
  let n := Fintype.card (Wires a) - r
  let T := univ.filter fun x => parity a x = y
  have ht : #T = 2 ^ n := by
    simpa only [Fintype.card_fin] using parity_card ha y
  have hh (x : Wires a → F2) (hx : x ∈ T) :
      s.kraus x * ρ * (s.kraus x)ᴴ =
        ((2 : ℂ) ^ n)⁻¹ • (synProj M y * ρ * (synProj M y)ᴴ) := by
    rw [s.kraus_eq ha, (mem_filter.mp hx).2, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, unit_norm]
  rw [instrument, sum_congr rfl hh, sum_const, ht, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity), one_smul]

/-- A definite syndrome is read nondestructively. -/
theorem definite (s : Schedule M a d) (ha : ∀ j, 0 < a j) {y : Fin r → F2} {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ syndromeSpace M y) (x : Wires a → F2) :
    s.kraus x *ᵥ ψ = if parity a x = y then unit (Fintype.card (Wires a) - r) • ψ else 0 := by
  rw [s.kraus_eq ha, Matrix.smul_mulVec, synProj_mulVec_of_mem_syndromeSpace hψ]
  split <;> simp

end PauliReadout.Schedule
