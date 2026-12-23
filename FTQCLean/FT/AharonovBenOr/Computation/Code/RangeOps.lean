/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Clean
import FTQCLean.FT.AharonovBenOr.Network.Induction.CodedRange

/-!
# An unrestricted physical input is reset on every clean Kraus branch
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {u : Script G S S}

theorem clean_branch {v : Script G A B} {M : Act Q B A} (h : Branch v 0 M) :
    ∃ i, M = v.ideal.op i := by
  induction v with
  | gate =>
    rcases h with ⟨_, i, rfl⟩ | he
    · exact ⟨i, rfl⟩
    omega
  | thenDo u v hu hv =>
    obtain ⟨a, b, X, Y, e, hx, hy, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp e
    obtain ⟨i, rfl⟩ := hu hx
    obtain ⟨j, rfl⟩ := hv hy
    exact ⟨(j, i), rfl⟩
  | both u v hu hv =>
    obtain ⟨a, b, X, Y, e, hx, hy, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp e
    obtain ⟨i, rfl⟩ := hu hx
    obtain ⟨j, rfl⟩ := hv hy
    exact ⟨(i, j), rfl⟩
  | wires u i o hu =>
    obtain ⟨N, hN, rfl⟩ := h
    obtain ⟨a, rfl⟩ := hu hN
    exact ⟨a, rfl⟩

theorem RecoveryRange.mixed [Nonempty Q] (h : RecoveryRange c u) :
    ∃ σ : Act Q one one, u.ideal.map 1 = c.embed * σ * c.embedᴴ := by
  let n : ℝ := Fintype.card (Wire S Q)
  have hn : 0 < n := by unfold n; positivity
  let z : ℂ := ↑n⁻¹
  have hz : z ≠ 0 := by unfold z; positivity
  let ρ : Act Q S S := z • 1
  have hρ : ρ.PosSemidef :=
    Matrix.PosSemidef.one.smul (show 0 ≤ z from Complex.zero_le_real.mpr (by positivity))
  have ht : ρ.trace = 1 := by
    rw [show ρ = z • (1 : Act Q S S) from rfl, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul]
    simp only [z, n, Complex.ofReal_inv, Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (by positivity)
  obtain ⟨σ, _, _, he⟩ := h ρ hρ ht
  rw [show ρ = z • (1 : Act Q S S) from rfl, map_smul] at he
  refine ⟨z⁻¹ • σ, ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, ← he, inv_smul_smul₀ hz]

theorem RecoveryRange.branch [Nonempty Q] (h : RecoveryRange c u)
    {M : Act Q S S} (hm : Branch u 0 M) : ∃ L : Act Q one S, M = c.embed * L := by
  obtain ⟨σ, he⟩ := h.mixed
  obtain ⟨i, rfl⟩ := clean_branch hm
  exact codedRange_of_mixed (X := words S Q) (Q := words one Q) (K := u.ideal)
    (E := c.embed) (ρ := σ) he i

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
