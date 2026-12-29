/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageFrameCoverage

/-!
# Transporting the frame conditions through the unitary controls

It suffices to check normalization and the reference signs before
the first layer. Only the phase-flip signs depend on the controls.
-/

open Matrix DephasingStorage EntropyFresh DephasingStorageClifford
open scoped Kronecker ComplexOrder

namespace DephasingStorageGeneral

variable {r n T : ℕ}

local notation "Word" => Fin r → F2
local notation "Mem" => Fin (2 ^ n)
local notation "State" => Matrix (Fin 2 × Mem) (Fin 2 × Mem) ℂ
local notation "Axis" => Matrix (Fin 2) (Fin 2) ℂ

variable {G : Fin r → Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ}
  {V : Matrix (Fin 2) (Fin 2) ℂ} {M : Fin n → Fin r → F2} {t tX tZ : Fin r → F2}

/-- Commuting involutions with normalized stabilizer sectors. -/
structure NormalizedFrame (G : Fin r → State) : Prop where
  invol : IsCommHermInvol G
  trace : ∀ x, (stabState r n G x).trace = 1

theorem NormalizedFrame.of_traceless (hr : r ≤ n + 1) (hG : IsCommHermInvol G)
    (ht : ∀ a : Fin r → F2, a ≠ 0 → (genProd G a).trace = 0) :
    NormalizedFrame G := by
  refine ⟨hG, fun x => ?_⟩
  rw [stabState, trace_smul, smul_eq_mul, stabProj_trace_eq_of_traceless ht x]
  have he : Fintype.card (Fin 2 × Fin (2 ^ n)) = 2 ^ r * 2 ^ (n + 1 - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr, pow_succ']
    simp
  rw [he, Nat.cast_mul, ← mul_assoc _ ((↑(2 ^ r : ℕ) : ℂ)) _,
    inv_mul_cancel₀ (by positivity), one_mul]
  push_cast
  exact inv_mul_cancel₀ (by positivity)

theorem NormalizedFrame.positive (h : NormalizedFrame G) (x : Word) :
    (stabState r n G x).PosSemidef := by
  unfold stabState
  refine (stabProj_posSemidef h.invol x).smul ?_
  rw [← Complex.ofReal_inv]
  rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by positivity, rfl⟩

theorem NormalizedFrame.conjugate (h : NormalizedFrame G)
    (W : State) (hW : Wᴴ * W = 1) :
    NormalizedFrame (fun i => W * G i * Wᴴ) := by
  have hW' : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.mem_unitaryGroup_iff'.mpr hW)
  have hm (X Y : State) : W * X * Wᴴ * (W * Y * Wᴴ) = W * (X * Y) * Wᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]
  obtain ⟨h₁, h₂, h₃⟩ := h.invol
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, h₁, Matrix.mul_assoc]
  · intro i
    rw [hm, h₂, Matrix.mul_one, hW']
  · intro i j
    rw [hm, hm, h₃ i j]
  intro x
  rw [stabState, ← stabProj_conj_unitary G x hW hW', trace_smul, trace_mul_cycle,
    hW, Matrix.one_mul, ← trace_smul]
  exact h.trace x

variable {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

theorem NormalizedFrame.evolve (h : NormalizedFrame G) (hU : ∀ τ, (U τ)ᴴ * U τ = 1)
    (T : ℕ) : NormalizedFrame (conjGens U G T) := by
  induction T with
  | zero => exact h
  | succ T ih =>
    rw [conjGens]
    refine ih.conjugate _ ?_
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, hU, one_kronecker_one]

end DephasingStorageGeneral
