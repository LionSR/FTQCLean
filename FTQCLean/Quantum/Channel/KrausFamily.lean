/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Channel.KrausMap.KrausFamily

/-!
# Finite Kraus families

Re-exports `KrausFamily` and its channel-theoretic API (`single`, `adjoint`, `map`, `effect`,
`IsTP`, `IsTraceNonincreasing`, `trace_map`, `isKrausCPTP_map`) directly from `QICLean`, and adds
`KrausFamily.precomp`, a channel applied after an operator.

Source: Gottesman, Section 1.2.3, Definition 1.1 (p. 10) and the operator-sum representation;
Wolf, *Quantum Channels & Operations*, Theorem 2.1.
-/

open Matrix

namespace KrausFamily

variable {n m k : Type}

/-- The channel `N` applied after the operator `U`: the Kraus family `N_a U`. For an encoder `U`
this is the channel `F = E ∘ U` of Gottesman, p. 155, the remark after Theorem 9.5. -/
def precomp [Fintype n] (N : KrausFamily n m) (U : Matrix n k ℂ) : KrausFamily k m :=
  ⟨N.Index, fun a ↦ N.op a * U⟩

@[simp]
theorem precomp_op [Fintype n] (N : KrausFamily n m) (U : Matrix n k ℂ) (a : (N.precomp U).Index) :
    (N.precomp U).op a = N.op a * U :=
  rfl

instance [Fintype n] {N : KrausFamily n m} {U : Matrix n k ℂ} [h : DecidableEq N.Index] :
    DecidableEq (N.precomp U).Index :=
  h

theorem map_precomp [Fintype n] [Fintype k] (N : KrausFamily n m) (U : Matrix n k ℂ)
    (ρ : Matrix k k ℂ) : (N.precomp U).map ρ = N.map (U * ρ * Uᴴ) := by
  change ∑ a : N.Index, (N.op a * U) * ρ * (N.op a * U)ᴴ = ∑ a, N.op a * (U * ρ * Uᴴ) * (N.op a)ᴴ
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem effect_precomp [Fintype n] [Fintype m] (N : KrausFamily n m) (U : Matrix n k ℂ) :
    (N.precomp U).effect = Uᴴ * N.effect * U := by
  rw [KrausFamily.effect, KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (N.op a * U)ᴴ * (N.op a * U) = _
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- A quantum channel after an isometry is a quantum channel. -/
theorem IsTP.precomp [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq k] {N : KrausFamily n m}
    (hN : N.IsTP) {U : Matrix n k ℂ} (hU : Uᴴ * U = 1) : (N.precomp U).IsTP := by
  have hN' : ∑ a, (N.op a)ᴴ * N.op a = 1 := hN
  change ∑ a, (N.op a * U)ᴴ * (N.op a * U) = 1
  simp only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_sum]
  simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, hN', Matrix.mul_one, hU]

end KrausFamily
