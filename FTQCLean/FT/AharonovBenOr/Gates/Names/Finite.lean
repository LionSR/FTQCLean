/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Names.Countable

/-!
# Computable precision-indexed words over a finite alphabet

A library includes its finite indexing. Thus the compiler can
hard-code the library and any of its inverse tables.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

open PolynomialDensity Filter Topology

variable {Γ : Type} {G : Γ → Matrix.unitaryGroup N ℂ}

theorem no_algorithm [Primcodable Γ]
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) (h : Universal (Set.range G)) :
    ∃ H : Γ → Un, Universal (Set.range H) ∧
      ∀ w : ℕ → List Γ, Computable w →
      ¬Approximates H (permutation (Equiv.swap i j)) w := by
  let d (a : ℕ) : List Γ := (Encodable.decode (α := List Γ) a).getD []
  obtain ⟨H, hu, hw⟩ := no_machine d hji hki hkj h
  refine ⟨H, hu, fun w hc => ?_⟩
  have he : (d ∘ fun n => Encodable.encode (w n)) = w := by
    funext n
    simp [d]
  have hs := hw _ (Computable.encode_iff.mpr hc)
  rwa [he] at hs

theorem no_finite_compiler {S : Set (Matrix.unitaryGroup N ℂ)}
    (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) (h : Universal S) (hf : S.Finite) :
    ∃ (m : ℕ) (H : Fin m → Un), Universal (Set.range H) ∧
      ∀ w : ℕ → List (Fin m), Computable w →
      ¬Approximates H (permutation (Equiv.swap i j)) w := by
  let : Fintype S := hf.fintype
  let e := Fintype.equivFin S
  let g (a : Fin (Fintype.card S)) : Un := (e.symm a).val
  have hr : Set.range g = S := by
    ext u
    constructor
    · rintro ⟨a, rfl⟩
      exact (e.symm a).property
    intro hu
    exact ⟨e ⟨u, hu⟩, congrArg Subtype.val (e.symm_apply_apply ⟨u, hu⟩)⟩
  rw [← hr] at h
  exact ⟨_, no_algorithm hji hki hkj h⟩

end

end FTQCLean.AharonovBenOr.GateNames
