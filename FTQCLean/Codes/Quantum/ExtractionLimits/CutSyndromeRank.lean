/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.SyndromeLocality
import FTQCLean.ForMathlib.LinearAlgebra.FinrankMap

/-!
# Independent syndrome shifts across a cut

Split a normalizer at an output cut. Its two pieces have the same syndrome. Their
possible syndromes form a vector space, including when the reported generators are
redundant. Selecting a nonzero shift and requiring future choices to commute with
the corresponding two-sided action costs at most two dimensions. If the input cut
restricts the normalizers in the same way, it costs just one.
-/

open Module Finset

namespace LocalCode

variable {ι B : Type} [Fintype ι] [DecidableEq ι]

/-- Symplectic normalizers supported in `A`. -/
abbrev normalizersOn (C : StabCode ι) (A : Finset ι) : Submodule F2 (Symp ι F2) :=
  Symp.dual C.hat ⊓ Symp.supported (A : Set ι)

/-- Syndrome of the restriction to `U`. -/
def cutShift (M : B → Pauli ι) (U : Finset ι) : Symp ι F2 →ₗ[F2] (B → F2) :=
  LinearMap.pi fun j => (Symp.form (M j).toSymp).comp (Symp.restrict (U : Set ι))

theorem cutShift_eq (M : B → Pauli ι) (U : Finset ι) (v : Symp ι F2) :
    cutShift M U v = Pauli.syndrome M (Pauli.herm (Symp.restrict (U : Set ι) v)) := by
  funext i
  rw [Pauli.syndrome_apply, Pauli.toSymp_herm]
  rfl

/-- Dimension of the syndromes shared by Pauli operators on disjoint regions. -/
noncomputable def shiftRank (C : StabCode ι) (M : B → Pauli ι) (U V : Finset ι) : ℕ :=
  finrank F2 ((normalizersOn C (U ∪ V)).map (cutShift M U))

section Rank

variable {E : Type*} [AddCommGroup E] [Module F2 E] [FiniteDimensional F2 E]

private theorem lose_one (N : Submodule F2 E) (L : E →ₗ[F2] (B → F2)) (g : E →ₗ[F2] F2) :
    finrank F2 (N.map L) ≤
      finrank F2 ((N ⊓ LinearMap.ker g : Submodule F2 E).map L) + 1 := by
  have h₁ := N.finrank_map_add_finrank_inf_ker L
  have h₂ := N.finrank_map_add_finrank_inf_ker g
  have h₃ := (N ⊓ LinearMap.ker g : Submodule F2 E).finrank_map_add_finrank_inf_ker L
  have h₄ := Submodule.finrank_mono (show
    ((N ⊓ LinearMap.ker g) ⊓ LinearMap.ker L : Submodule F2 E) ≤ N ⊓ LinearMap.ker L from
      inf_le_inf_right _ inf_le_left)
  have h₅ := (N.map g).finrank_le
  rw [finrank_self] at h₅
  omega

/-- Retain shifts independent of a chosen nonzero one, satisfying one additional
linear constraint. A vanishing constraint costs no rank. -/
theorem choose_shift (N : Submodule F2 E) (L : E →ₗ[F2] (B → F2))
    (χ : E → E →ₗ[F2] F2) {c : ℕ} (hc : 0 < c)
    (hfree : ∀ u ∈ N, χ u = 0 ∨ 2 ≤ c) (hpos : 0 < finrank F2 (N.map L)) :
    ∃ u ∈ N, L u ≠ 0 ∧ ∃ N' : Submodule F2 E, N' ≤ N ∧
      (∀ v ∈ N', L v ≠ L u ∧ χ u v = 0) ∧
      finrank F2 (N.map L) ≤ finrank F2 (N'.map L) + c := by
  obtain ⟨y, hy, hne⟩ := (N.map L).ne_bot_iff.mp (mt Submodule.finrank_eq_zero.mpr hpos.ne')
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hy
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  let g := (LinearMap.proj (φ := fun _ : B => F2) j).comp L
  let N₁ := N ⊓ LinearMap.ker g
  let N₂ := N₁ ⊓ LinearMap.ker (χ u)
  refine ⟨u, hu, hne, N₂, (inf_le_left.trans inf_le_left), ?_, ?_⟩
  · intro v hv
    have hvj : L v j = 0 := LinearMap.mem_ker.mp hv.1.2
    exact ⟨fun h => hj ((congrFun h j).symm.trans hvj), LinearMap.mem_ker.mp hv.2⟩
  · have h₁ : finrank F2 (N.map L) ≤ finrank F2 (N₁.map L) + 1 := lose_one N L g
    rcases hfree u hu with h | h
    · have he : N₂ = N₁ := by simp [N₂, h]
      rw [he]
      omega
    have h₂ : finrank F2 (N₁.map L) ≤ finrank F2 (N₂.map L) + 1 := lose_one _ _ _
    omega

end Rank

end LocalCode
