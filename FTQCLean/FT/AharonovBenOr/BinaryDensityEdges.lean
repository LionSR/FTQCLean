/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BinaryDensityIsolation
import FTQCLean.FT.AharonovBenOr.BinaryDensityInfinite

/-!
# Density with relative phases and a rational trace

This criterion only needs a phase difference between two basis
states. It does not require a gate acting by a nonreal scalar on
a single basis state.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

variable {a b : N}

theorem relative_rotate {D : Un} {d : N → ℂ} (hd : (D : Mat) = diagonal d)
    (h : a ≠ b) (ha : d a = Complex.I) (hb : d b = 1) (w : ℂ) :
    (D : Mat) * edge a b w * (D : Mat)ᴴ = edge a b (Complex.I * w) := by
  ext i j
  rw [diag_conjugate hd]
  by_cases h₁ : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h₁
    simp [edge, h, ha, hb]
  by_cases h₂ : b = i ∧ a = j
  · obtain ⟨rfl, rfl⟩ := h₂
    simp [edge, h, ha, hb, mul_comm]
  simp [edge, h₁, h₂]

theorem RelativePhases.edges (hr : RelativePhases K) (hn : 4 < Fintype.card N)
    (hp : AllPerm K) {X : Mat} (hx : X ∈ lieAlgebra K) (ho : Off X) : AllEdges K := by
  obtain ⟨a, b, hab, h⟩ := ho
  obtain ⟨w, hw, he⟩ := hr.isolate hn hab hx h
  obtain ⟨v, ha, hb, _, _⟩ := fifth_index hn a b a b
  obtain ⟨D, hd, d, hd', h₁, h₂⟩ := hr a v ha
  have hu := conj_mem_lieAlgebra (K.le_topologicalClosure hd) he
  rw [relative_rotate hd' hab h₁ (h₂ b hab.symm hb)] at hu
  intro i j hij r
  obtain ⟨e, rfl, rfl⟩ := ordered_pair hab hij
  rw [← move_edge]
  apply conj_mem_lieAlgebra (K.le_topologicalClosure (hp e))
  obtain ⟨x, y, rfl⟩ := real_coordinates (by simp : Complex.I.im ≠ 0) hw r
  rw [edge_linear]
  exact (lieAlgebra K).add_mem ((lieAlgebra K).smul_mem _ he) ((lieAlgebra K).smul_mem _ hu)

theorem RelativePhases.dense [Nonempty N] {p : ℕ} [Fact p.Prime] {k : ℤ}
    (hr : RelativePhases K) (hn : 4 < Fintype.card N) (hp : AllPerm K)
    (hg : AllPhases K) {F : Un} (hf : F ∈ K) (hm : Mixes F) (h : a ≠ b)
    (ht : (p : ℂ) * (gap a b ((F : Mat) *ᵥ direction a b) *
      gap a b ((F : Mat)ᴴ *ᵥ direction a b) - 2) = k)
    (hk : (k : ZMod p) ≠ 0) : Dense (K : Set Un) := by
  have hc := RationalTurn.infinite_classes F h ht hk (K := K) (hp (Equiv.swap a b)) hf
  obtain ⟨X, hx, h₀, hz⟩ := exists_mem_lieAlgebra_of_not_finiteModPhases hg hc
  obtain ⟨Y, hy, hy'⟩ := offdiag hp hf hm hx h₀ hz
  exact dense_of_tangent fun _ => full_tangent hg hp (hr.edges hn hp hy hy') hf hm

end

end FTQCLean.AharonovBenOr.PolynomialDensity
