/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.PairClock

/-!
# Correcting all ordering signs after the data gates

This leaves preparation and extraction free to overlap on an arbitrary
clock. Only the final measurement must wait for the CZs. The formula
holds for every choice of the two physical copies used by each sign.
-/

open Finset Matrix Pauli AncillaMeas
open scoped Kronecker

noncomputable section

namespace PauliReadout.Schedule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r d D : ℕ}
  {M : Fin r → Pauli ι} {a : Fin r → ℕ}

/-- The parity of the negative CZ signs, on actual physical wires. -/
def flip (s : Schedule M a d) (g : PairClock a D) (v : Wires a → F2) :=
  ∑ j, ∑ k, if j < k then s.crossing j k * v (g.wire j k) * v (g.wire k j) else 0

theorem flip_eq (s : Schedule M a d) (g : PairClock a D) (b : Fin r → F2) :
    s.flip g (copies a b) = s.graph b := rfl

/-- A product of ordinary CZ entries, one per odd crossing pair. -/
theorem flip_prod (s : Schedule M a d) (g : PairClock a D) (v : Wires a → F2) :
    (-1 : ℂ) ^ (s.flip g v).val =
      ∏ j, ∏ k, if j < k ∧ s.crossing j k = 1 then
        (-1 : ℂ) ^ (v (g.wire j k) * v (g.wire k j)).val else 1 := by
  rw [← phaseChar_toPhase, flip, map_sum, AddChar.map_sum_eq_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [map_sum, AddChar.map_sum_eq_prod]
  refine prod_congr rfl fun k _ => ?_
  rcases F2.eq_zero_or_eq_one (s.crossing j k) with h | h
  · simp [h]
  by_cases hl : j < k <;> simp [h, hl, phaseChar_toPhase]

/-- The diagonal matrix of the physical sign corrections. -/
def correction (s : Schedule M a d) (g : PairClock a D) :
    Matrix (Basis ι a) (Basis ι a) ℂ :=
  diagonal fun p => (-1 : ℂ) ^ (s.flip g p.2).val

theorem correction_unitary (s : Schedule M a d) (g : PairClock a D) :
    (s.correction g)ᴴ * s.correction g = 1 := by
  rw [correction, diagonal_conjTranspose, diagonal_mul_diagonal]
  have hh (n : ℕ) : star ((-1 : ℂ) ^ n) * (-1 : ℂ) ^ n = 1 := by
    rw [star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  simp only [Pi.star_apply, hh]
  rfl

theorem correction_commute (s : Schedule M a d) (g : PairClock a D) :
    Commute (s.correction g) s.gates := by
  change _ * _ = _ * _
  rw [gates_eq]
  ext ⟨i, v⟩ ⟨j, w⟩
  rw [correction, diagonal_mul, mul_diagonal, blockDiagonal_apply]
  by_cases he : v = w
  · subst w
    simp [mul_comm]
  simp [he]

theorem amplitude_factors (s : Schedule M a d) (b : Fin r → F2) :
    s.amplitude b = (-1 : ℂ) ^ (s.graph b).val * ∏ j, seedBit (M j) (b j) := by
  rw [amplitude, ← phaseChar_apply, adjust, AddChar.map_add_eq_mul, phaseChar_toPhase,
    localPhase, AddChar.map_sum_eq_prod]
  simp only [seedBit, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, unit, pow_one]
  ring

variable {L : List (Layer (Wires a))}

theorem correct_seed (s : Schedule M a d) (g : PairClock a D)
    (hL : Fanout a L) (v : Wires a → F2) :
    (-1 : ℂ) ^ (s.flip g v).val * (Layer.matrix L *ᵥ seed M a) v = s.prepared v := by
  obtain ⟨x, rfl⟩ := (Layer.run L).surjective v
  rw [Layer.matrix_apply, seed, prepared, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases he : ramp a 1 b = x
  · subst x
    simp only [hL b, ↓reduceIte, flip_eq, amplitude_factors]
  have hh : copies a b ≠ Layer.run L x := by
    rw [← hL b]
    exact fun h => he ((Layer.run L).injective h)
  simp [he, hh]

theorem corrected_input (s : Schedule M a d) (g : PairClock a D) (ha : ∀ j, 0 < a j)
    (hL : Fanout a L) (ψ : (ι → F2) → ℂ) :
    s.correction g *ᵥ (((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Layer.matrix L) *ᵥ
      start M a ψ) = s.input ψ := by
  funext p
  obtain ⟨i, v⟩ := p
  rw [correction, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    sum_eq_single i]
  · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, start, input,
      ← seed_prod M ha, ← s.correct_seed g hL, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · intro j _ hne
    simp [Matrix.one_apply_ne (Ne.symm hne)]
  simp

/-- A chronological product. The CZ layer or layers occur after
the entire time-ordered data product, before the X-basis change. -/
def late (s : Schedule M a d) (g : PairClock a D) (L : List (Layer (Wires a))) :=
  ((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ walsh (Wires a)) *
    (s.correction g * s.gates) * ((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Layer.matrix L)

theorem late_eq (s : Schedule M a d) (g : PairClock a D) (L : List (Layer (Wires a))) :
    s.late g L = s.circuit * s.correction g *
      ((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Layer.matrix L) := by
  rw [late, (s.correction_commute g).eq, ← Matrix.mul_assoc, circuit]

theorem late_unitary (s : Schedule M a d) (g : PairClock a D) (L : List (Layer (Wires a))) :
    (s.late g L)ᴴ * s.late g L = 1 := by
  have hu : (s.circuit * s.correction g)ᴴ * (s.circuit * s.correction g) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ s.circuit,
      circuit_unitary, one_mul, correction_unitary]
  rw [late_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (s.circuit * s.correction g), hu, one_mul,
    Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Layer.matrix_unitary, one_mul, one_kronecker_one]

/-- **Extraction with final sign corrections.** The statement is
uniform over all timetables, input states and physical pair choices. -/
theorem late_extract (s : Schedule M a d) (g : PairClock a D) (ha : ∀ j, 0 < a j)
    (hL : Fanout a L) (ψ : (ι → F2) → ℂ) (i : ι → F2) (x : Wires a → F2) :
    (s.late g L *ᵥ start M a ψ) (i, x) =
      unit (Fintype.card (Wires a) - r) * (synProj M (parity a x) *ᵥ ψ) i := by
  rw [late_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    s.corrected_input g ha hL, s.extract ha]

end PauliReadout.Schedule
