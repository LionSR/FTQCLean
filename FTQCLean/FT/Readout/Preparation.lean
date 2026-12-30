/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Circuit
import FTQCLean.FT.Readout.Fanout
import FTQCLean.ForMathlib.GroupTheory.AddCharSum

/-!
# Readout from an unentangled input

When the pair signs vanish, the seed state has a simple product form.
For a Hermitian generating list we need `|+⟩` or `|-⟩` on the first
wire of each group and `|0⟩` on all additional wires. This file
composes the actual unitary fanout with the controlled interactions
and basis change, and evaluates the whole circuit.
-/

open Finset Matrix Pauli AncillaMeas
open scoped Kronecker

noncomputable section

namespace PauliReadout

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r d : ℕ}
  {M : Fin r → Pauli ι} {a : Fin r → ℕ}

/-- One input bit prepared for the requested row sign. -/
def seedBit (P : Pauli ι) (b : F2) : ℂ :=
  unit 1 * phaseChar (if b = 1 then rowPhase P else 0)

/-- Hermitian rows require only a choice of X eigenstate. -/
theorem seedBit_sign {P : Pauli ι} (hp : P.IsHermitian) :
    (∀ b, seedBit P b = unit 1) ∨
    (∀ b, seedBit P b = unit 1 * (-1 : ℂ) ^ b.val) := by
  have he : ∑ i, (letter P i).phase = (numY P.toSymp : ZMod 4) := by
    rw [numY, natCast_card_filter]
    rfl
  rw [isHermitian_iff_eq_herm, eq_herm_iff, eq_neg_herm_iff] at hp
  rcases hp with hp | hp
  · left
    have hh : rowPhase P = 0 := by rw [rowPhase, he, hp, sub_self]
    simp [seedBit, hh]
  right
  have hh : rowPhase P = 2 := by rw [rowPhase, he, hp, add_sub_cancel_left]
  intro b
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp [seedBit]
  simp [seedBit, hh, show (1 : F2).val = 1 from rfl]

/-- The unencoded state as a sum over the `r` input labels. -/
def seed (M : Fin r → Pauli ι) (a : Fin r → ℕ) (v : Wires a → F2) :=
  ∑ b : Fin r → F2, if ramp a 1 b = v then ∏ j, seedBit (M j) (b j) else 0

/-- One wire of the physical input. -/
def initial (M : Fin r → Pauli ι) (u : Wires a) (x : F2) : ℂ :=
  if u.2.val = 0 then seedBit (M u.1) x else if x = 0 then 1 else 0

theorem seed_prod (M : Fin r → Pauli ι) (ha : ∀ j, 0 < a j) (v : Wires a → F2) :
    seed M a v = ∏ u, initial M u (v u) := by
  by_cases h : ∀ u : Wires a, u.2.val ≠ 0 → v u = 0
  · let b := fun j => v ⟨j, ⟨0, ha j⟩⟩
    have he : ramp a 1 b = v := by
      funext u
      rcases u with ⟨j, k⟩
      by_cases hk : k.val = 0
      · rw [show k = ⟨0, ha j⟩ from Fin.ext hk]
        simp [ramp, b]
      have hh := h ⟨j, k⟩ hk
      simp [ramp, hk, hh]
    have hi : Function.Injective (ramp a 1) := by
      intro b b' e
      funext j
      simpa [ramp] using congrFun e ⟨j, ⟨0, ha j⟩⟩
    rw [← he, seed, Fintype.prod_sigma]
    simp only [hi.eq_iff, Fintype.sum_ite_eq']
    refine prod_congr rfl fun j _ => ?_
    rw [prod_eq_single (⟨0, ha j⟩ : Fin (a j))]
    · simp [initial, ramp]
    · intro i _ hne
      have hn : i.val ≠ 0 := fun hh => hne (Fin.ext hh)
      simp [initial, ramp, hn]
    simp
  push Not at h
  obtain ⟨u, hu, hv⟩ := h
  rw [prod_eq_zero (mem_univ u) (by simp [initial, hu, hv]), seed]
  refine sum_eq_zero fun b _ => ite_eq_right ?_
  intro he
  exact hv (by rw [← he]; simp [ramp, hu])

namespace Schedule

theorem Even.amplitude_prod {s : Schedule M a d} (hs : s.Even) (b : Fin r → F2) :
    s.amplitude b = ∏ j, seedBit (M j) (b j) := by
  rw [hs.amplitude_eq, ← phaseChar_apply, localPhase, AddChar.map_sum_eq_prod]
  simp only [seedBit, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  simp [unit]

variable {L : List (Layer (Wires a))}

/-- The unitary fanout prepares the required coherent state, including
the correct phases of all branches. -/
theorem Even.prepare {s : Schedule M a d} (hs : s.Even) (hL : Fanout a L) :
    Layer.matrix L *ᵥ seed M a = s.prepared := by
  funext v
  obtain ⟨x, rfl⟩ := (Layer.run L).surjective v
  rw [Layer.matrix_apply, seed, prepared]
  refine sum_congr rfl fun b _ => ?_
  simp only [← hL b, (Layer.run L).injective.eq_iff, hs.amplitude_prod]

/-- Complete unitary with unentangled input. -/
def complete (s : Schedule M a d) (L : List (Layer (Wires a))) :=
  s.circuit * ((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Layer.matrix L)

theorem complete_unitary (s : Schedule M a d) (L : List (Layer (Wires a))) :
    (s.complete L)ᴴ * s.complete L = 1 := by
  rw [complete, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ s.circuit,
    s.circuit_unitary, one_mul, Matrix.conjTranspose_kronecker, conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Layer.matrix_unitary, one_mul, one_kronecker_one]

/-- Initial data and physical product state. -/
def start (M : Fin r → Pauli ι) (a : Fin r → ℕ) (ψ : (ι → F2) → ℂ) (p : Basis ι a) :=
  ψ p.1 * ∏ u, initial M u (p.2 u)

theorem Even.initialize {s : Schedule M a d} (hs : s.Even) (ha : ∀ j, 0 < a j)
    (hL : Fanout a L) (ψ : (ι → F2) → ℂ) :
    ((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Layer.matrix L) *ᵥ start M a ψ = s.input ψ := by
  funext p
  obtain ⟨i, v⟩ := p
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sum_eq_single i]
  · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, start, input,
      ← seed_prod M ha, ← hs.prepare hL, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · intro j _ hne
    simp [Matrix.one_apply_ne (Ne.symm hne)]
  simp

/-- **Readout from product inputs.** This includes the preparation
CNOTs, the time-ordered controlled letters and the final Hadamards. -/
theorem Even.extract {s : Schedule M a d} (hs : s.Even) (ha : ∀ j, 0 < a j)
    (hL : Fanout a L) (ψ : (ι → F2) → ℂ) (i : ι → F2) (x : Wires a → F2) :
    (s.complete L *ᵥ start M a ψ) (i, x) =
      unit (Fintype.card (Wires a) - r) * (synProj M (parity a x) *ᵥ ψ) i := by
  rw [complete, ← Matrix.mulVec_mulVec, hs.initialize ha hL, s.extract ha]

end Schedule
end PauliReadout
