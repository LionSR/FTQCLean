/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Balance

/-!
# The clean range clause of Definition 20 forces nonunitality

A single logical letter occupies a proper subspace. Testing
correction on the maximally mixed input rules out preservation of
the identity. No noisy spread property is used here.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

open scoped ComplexOrder

namespace ComputationCode

/-- A consequence of the clean correction requirement alone.
The circuit may already contain the waits of Definition 5. -/
structure RangeWitness (G : Alphabet Q) where
  sites : Ports
  longer : 1 < Fintype.card sites
  encode : Act Q sites one
  gram : encodeᴴ * encode = 1
  correction : Script G sites sites
  range : ∀ ρ : Act Q sites sites, ρ.PosSemidef → ρ.trace = 1 →
    ∃ σ : Act Q one one, correction.ideal.map ρ = encode * σ * encodeᴴ

variable (c : RangeWitness G) [Nontrivial Q]

theorem RangeWitness.proper : c.encode * c.encodeᴴ ≠ 1 := by
  intro he
  have ht := congrArg Matrix.trace he
  rw [Matrix.trace_mul_comm, c.gram, Matrix.trace_one, Matrix.trace_one] at ht
  have h : Fintype.card (Wire one Q) = Fintype.card (Wire c.sites Q) := by
    exact_mod_cast ht
  rw [Fintype.card_fun, Fintype.card_fun, show Fintype.card one = 1 by decide] at h
  exact (pow_lt_pow_right₀ (Fintype.one_lt_card (α := Q)) c.longer).ne h

theorem RangeWitness.nonunital : c.correction.ideal.map 1 ≠ 1 := by
  intro he
  let n : ℝ := Fintype.card (Wire c.sites Q)
  have hp : 0 < n := by unfold n; positivity
  let z : ℂ := ↑n⁻¹
  have hz : z ≠ 0 := by unfold z; positivity
  let ρ : Act Q c.sites c.sites := z • 1
  have hρ : ρ.PosSemidef := Matrix.PosSemidef.one.smul
    (show 0 ≤ z from Complex.zero_le_real.mpr (by positivity))
  have ht : ρ.trace = 1 := by
    rw [show ρ = z • (1 : Act Q c.sites c.sites) from rfl,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    change z * (Fintype.card (Wire c.sites Q) : ℂ) = 1
    simp only [z, n, Complex.ofReal_inv, Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (by positivity)
  obtain ⟨σ, hs⟩ := c.range ρ hρ ht
  rw [show ρ = z • (1 : Act Q c.sites c.sites) from rfl, map_smul, he] at hs
  have hh := congrArg (fun M => (c.encode * c.encodeᴴ) * M) hs
  change c.encode * c.encodeᴴ * (z • 1) =
    c.encode * c.encodeᴴ * (c.encode * σ * c.encodeᴴ) at hh
  rw [Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc c.encode, c.gram, Matrix.mul_one, ← hs] at hh
  exact c.proper (smul_right_injective _ hz hh)

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
