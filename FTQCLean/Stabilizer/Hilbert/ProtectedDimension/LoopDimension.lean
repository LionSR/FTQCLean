/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.PauliPairs
import FTQCLean.Stabilizer.CodeFamilies.EAQECC
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.LoopAction

/-!
# Protected dimension from the closed walks of a syndrome band

Project an invariant subspace onto one syndrome where it has nonzero
support. Its image is invariant under every Pauli in the centralizer
of the checks and the loops at that syndrome. Each symplectic pair
there doubles the required dimension. The available pairs can vary
across connected components.
-/

open Matrix Finset Module Symp

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {G : κ → Pauli ι}
    {A : Finset (κ → F2)} {q K : ℕ} {V : QCode (ι → F2)}

/-- Divisibility of the dimension of any invariant subspace for a
family of Pauli actions. The exponent is half the symplectic rank. -/
theorem two_pow_ebitNum_dvd_finrank (W : Submodule F2 (Symp ι F2))
    (hv : ∀ P : Pauli ι, P.toSymp ∈ W → ∀ v ∈ V, toMatrix P *ᵥ v ∈ V) :
    2 ^ ebitNum W ∣ finrank ℂ V := by
  obtain ⟨D⟩ := exists_darbouxBasis W
  let f (v : Symp ι F2) := toLinAlgEquiv' (toMatrix (herm v))
  have hsq (v : Symp ι F2) : f v * f v = 1 := by
    unfold f
    rw [← map_mul, toMatrix_mul_self_of_isHermitian (isHermitian_herm _), map_one]
  have hcomm {v w : Symp ι F2} (h : form v w = 0) : f v * f w = f w * f v := by
    unfold f
    rw [← map_mul toLinAlgEquiv', ← map_mul toLinAlgEquiv']
    apply congrArg toLinAlgEquiv'
    rwa [toMatrix_mul_eq_iff, toSymp_herm, toSymp_herm]
  refine End.two_pow_dvd_finrank_of_pauliPairs (fun i => f (D.hypX i)) (fun i => f (D.hypZ i))
    (fun _ => hsq _) (fun _ => hsq _) ?_ ?_ ?_ V
    (fun i => hv (herm _) (by rw [toSymp_herm]; exact D.hypX_mem i))
    (fun i => hv (herm _) (by rw [toSymp_herm]; exact D.hypZ_mem i))
  · intro i
    unfold f
    rw [← map_mul toLinAlgEquiv', ← map_mul toLinAlgEquiv', ← map_neg]
    apply congrArg toLinAlgEquiv'
    rw [toMatrix_mul_eq_neg_iff, toSymp_herm, toSymp_herm, D.form_hypX_hypZ, ite_eq_left rfl]
  · intro i j h
    exact hcomm ((D.form_hypZ_hypX i j).trans (ite_eq_right h.ne))
  · exact fun i j _ => hcomm (D.form_hypZ_hypZ i j)

/-- A nonzero vector accepted by a band has a nonzero component in an
accepted sector, even with redundant checks. -/
theorem exists_nonzero_sector (hH : ∀ i, (G i).IsHermitian)
    {v : (ι → F2) → ℂ} (hv : v ∈ syndromeBand G A) (hn : v ≠ 0) :
    ∃ s ∈ A, (syndromeSpace G s).projMatrix *ᵥ v ≠ 0 := by
  by_contra! h
  apply hn
  have he := (syndromeBand G A).projMatrix_mulVec_of_mem hv
  rwa [projMatrix_syndromeBand hH, sum_mulVec, sum_eq_zero h, eq_comm] at he

/-- **Componentwise loop criterion.** For each populated sector one may
choose a different symplectic subspace of actions commuting with the loops.
No lower bound on the step budget or connectivity hypothesis is needed. -/
theorem protects_of_loopSpace [Finite κ] (hH : ∀ i, (G i).IsHermitian)
    (hc : ∀ i j, Commute (G i) (G j))
    (h : ∀ s ∈ A, syndromeSpace G s ≠ ⊥ → ∃ W : Submodule F2 (Symp ι F2),
      (∀ P : Pauli ι, P.toSymp ∈ W → syndrome G P = 0) ∧
      W ≤ dual (loopSpace G A q s) ∧ K ≤ 2 ^ ebitNum W) :
    (syndromeBand G A).Protects q K := by
  refine ⟨fun _ hb => QCode.commute_of_mem_localCommutant hb, ?_⟩
  intro V hv hn hi
  obtain ⟨v, hV, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨s, hs, hvs⟩ := exists_nonzero_sector hH (hv hV) hne
  let R := (syndromeSpace G s).projMatrix
  let U := V.map R.mulVecLin
  have hu : U ≠ ⊥ := by
    intro hz
    have hh : R *ᵥ v ∈ U := ⟨v, hV, rfl⟩
    rw [hz, Submodule.mem_bot] at hh
    exact hvs hh
  have hq : syndromeSpace G s ≠ ⊥ := by
    intro hz
    have hmem := (syndromeSpace G s).projMatrix_mulVec_mem v
    rw [hz, Submodule.mem_bot] at hmem
    exact hvs (by rwa [hz])
  obtain ⟨W, hw, hl, hk⟩ := h s hs hq
  have hdiv : 2 ^ ebitNum W ∣ finrank ℂ U := by
    apply two_pow_ebitNum_dvd_finrank W
    rintro P hp _ ⟨u, hU, rfl⟩
    obtain ⟨B, hB, he⟩ := exists_loop_action hH hc (hw P hp) (hl hp)
    refine ⟨B *ᵥ u, hi B hB u hU, ?_⟩
    change R *ᵥ (B *ᵥ u) = toMatrix P *ᵥ (R *ᵥ u)
    rw [mulVec_mulVec, mulVec_mulVec, he]
  exact hk.trans ((Nat.le_of_dvd (Module.finrank_pos_iff.2
    (Submodule.nontrivial_iff_ne_bot.2 hu)) hdiv).trans (Submodule.finrank_map_le _ _))

end Pauli
