/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.VerifiedCat.Pattern
import FTQCLean.FT.VerifiedCat.Invariant

/-!
# Part of the check of `M` alone is harmless

A fault on the cat state of the check of `M = ∏_q U_q X_q U_q†` that flips a set of cat qubits
before the coupling leaves the factors `U_q X_q U_q†` on the data qubits `q` of a set `P`, and none
on the others (`VerifiedCat.Check.tree_cut_state`, `VerifiedCat.comb_cut`). Whatever `P` is, such an
error alone does not spoil the magic state: the projection onto the code of `E_P ψ`,
`E_P = ∏_{q ∈ P} U_q X_q U_q†`, is a multiple of `ψ` (`VerifiedCat.cut_harmless`).

The reason is that `E_P` commutes with `M` (they are products of the same commuting factors), that
`M` is hermitian and preserves the code, and that the `+1` eigenvectors of `M` in the code form the
line of `ψ` (`VerifiedCat.exists_magic`). The general statement is
`VerifiedCat.proj_comm_line`: an operator that commutes with such an `M` maps the line of `ψ` into
itself after the projection onto the code.

Consequences for the checks of `M` by a cat grown along a tree: an attack made of growth faults and
masked parities alone, however cheap (the comb cut with `R + 1` faults, or the rectangles of a cat
on a grid with `O(R √d)` faults), passes the ideal decoder. A harmful attack must combine it with
errors that do not commute with `M`. What is not proved: a bound on the number of faults of such
combinations; the charges of `VerifiedCat.rounds_reach_few` do not see that the cut errors commute
with `M`.

## Main statements

* `VerifiedCat.proj_comm_line`.
* `VerifiedCat.cut_harmless`.
-/

open Matrix
open scoped ComplexOrder

namespace VerifiedCat

variable {β : Type} [Fintype β] [DecidableEq β]

/-- **An operator that commutes with a hermitian involution `M` preserving `V`, whose `+1`
eigenvectors in `V` are the multiples of `ψ`, keeps `ψ` on its line after the projection onto
`V`.** For every `φ ∈ V`, `⟨φ, E ψ⟩ = y ⟨φ, ψ⟩` with `y` independent of `φ`. -/
theorem proj_comm_line {V : Submodule ℂ (β → ℂ)} {M E : Matrix β β ℂ} (hMh : Mᴴ = M)
    (hM2 : M * M = 1) (hMV : ∀ v ∈ V, M *ᵥ v ∈ V)
    {ψ : β → ℂ} (hψM : M *ᵥ ψ = ψ) (hline : ∀ v ∈ V, M *ᵥ v = v → ∃ z : ℂ, v = z • ψ)
    (hEM : E * M = M * E) :
    ∃ y : ℂ, ∀ φ ∈ V, star φ ⬝ᵥ (E *ᵥ ψ) = y * (star φ ⬝ᵥ ψ) := by
  -- the component of `φ` in the `-1` eigenspace is orthogonal to the `+1` eigenvectors
  have hfix : E *ᵥ ψ = M *ᵥ (E *ᵥ ψ) := by
    rw [Matrix.mulVec_mulVec, ← hEM, ← Matrix.mulVec_mulVec, hψM]
  have hminus : ∀ φ : β → ℂ, ∀ w : β → ℂ, M *ᵥ w = w →
      star (φ - M *ᵥ φ) ⬝ᵥ w = 0 := by
    intro φ w hw
    have h1 : star (M *ᵥ φ) ⬝ᵥ w = star φ ⬝ᵥ w := by
      rw [Matrix.star_mulVec, hMh, ← Matrix.dotProduct_mulVec, hw]
    rw [star_sub, sub_dotProduct, h1, sub_self]
  -- the component in the `+1` eigenspace is a multiple of `ψ`
  have hplus : ∀ φ ∈ V, ∃ z : ℂ, φ + M *ᵥ φ = z • ψ := by
    intro φ hφ
    refine hline _ (V.add_mem hφ (hMV φ hφ)) ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hM2, Matrix.one_mulVec, add_comm]
  have hsplit : ∀ φ w : β → ℂ, (2 : ℂ) * (star φ ⬝ᵥ w) =
      star (φ + M *ᵥ φ) ⬝ᵥ w + star (φ - M *ᵥ φ) ⬝ᵥ w := by
    intro φ w
    rw [star_add, star_sub, add_dotProduct, sub_dotProduct]
    ring
  by_cases h0 : star ψ ⬝ᵥ ψ = 0
  · have hψ0 : ψ = 0 := by
      rw [dotProduct_star_self_eq_zero] at h0
      exact h0
    exact ⟨0, fun φ _ => by simp [hψ0]⟩
  refine ⟨(star ψ ⬝ᵥ (E *ᵥ ψ)) / (star ψ ⬝ᵥ ψ), fun φ hφ => ?_⟩
  obtain ⟨z, hz⟩ := hplus φ hφ
  have e1 := hsplit φ (E *ᵥ ψ)
  have e2 := hsplit φ ψ
  rw [hz, hminus φ _ hfix.symm, add_zero, star_smul, smul_dotProduct] at e1
  rw [hz, hminus φ _ hψM, add_zero, star_smul, smul_dotProduct] at e2
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have e1' : star φ ⬝ᵥ (E *ᵥ ψ) = star z * (star ψ ⬝ᵥ (E *ᵥ ψ)) / 2 := by
    rw [eq_div_iff h2, mul_comm, e1, smul_eq_mul]
  have e2' : star φ ⬝ᵥ ψ = star z * (star ψ ⬝ᵥ ψ) / 2 := by
    rw [eq_div_iff h2, mul_comm, e2, smul_eq_mul]
  rw [e1', e2']
  field_simp

section Cut

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
/-- `U X U†` is hermitian. -/
theorem patFactor_conjTranspose (D : Finset κ) (q : κ) : (patFactor D q)ᴴ = patFactor D q := by
  rw [patFactor, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_conjTranspose,
    xpow_conjTranspose, Matrix.mul_assoc]

/-- The check `M` is hermitian. -/
theorem patM_conjTranspose (D : Finset κ) : (patM D)ᴴ = patM D := by
  rw [patM, piKron_conjTranspose]
  simp only [patFactor_conjTranspose]

/-- The factors of `M` on a set `P` commute with `M`. -/
theorem prodOn_patFactor_comm (D P : Finset κ) :
    prodOn P (patFactor D) * patM D = patM D * prodOn P (patFactor D) := by
  rw [prodOn, patM, piKron_mul, piKron_mul]
  congr 1
  funext q
  split_ifs <;> simp

variable {Φ : Type} [Fintype Φ] {H : Matrix Φ κ F2} (h : H * Hᵀ = 0)

/-- **Part of the check of `M` alone is harmless.** Let `D` be a pattern of `T` and `T†` on a
self-dual CSS code with one logical qubit and an odd number of qubits. Its magic state `ψ`
(`VerifiedCat.exists_magic`) satisfies: for every set `P` of data qubits, the projection onto the
code of `E_P ψ`, `E_P = ∏_{q ∈ P} U_q X_q U_q†`, is a multiple of `ψ`. No assumption on `P`: this
covers every error left by flips of the cat state of a check of `M` before its coupling. -/
theorem cut_harmless {D : Finset κ} (hD : IsPattern H D) (hodd : Odd (Fintype.card κ))
    (hk : (CSSCode.ofCheck H H h).toStabCode.numLogical = 1) :
    ∃ ψ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace, ψ ≠ 0 ∧ patM D *ᵥ ψ = ψ ∧
      ∀ P : Finset κ, ∃ y : ℂ, ∀ φ ∈ (CSSCode.ofCheck H H h).toStabCode.codeSpace,
        star φ ⬝ᵥ (prodOn P (patFactor D) *ᵥ ψ) = y * (star φ ⬝ᵥ ψ) := by
  obtain ⟨ψ, hψ, h0, hψM, hline⟩ := exists_magic h hD hodd hk
  exact ⟨ψ, hψ, h0, hψM, fun P => proj_comm_line (patM_conjTranspose D) (patM_mul_self D)
    (fun _ hv => patM_mem h hD hv) hψM hline (prodOn_patFactor_comm D P)⟩

end Cut

end VerifiedCat
