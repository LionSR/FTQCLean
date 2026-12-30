/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.LocalFaults
import FTQCLean.Quantum.Code.Subsystem.GaugeExpansion
import FTQCLean.Quantum.Code.Distance

/-!
# The cost of exact recovery from a burst of local faults

The gauge profile of the uniform Pauli test channel is bounded below
by polynomial extrapolation. For a register that has to go on after
the burst, the controller must either leave this many gauge states in
the register or transfer them in part to a fresh environment.
-/

open Matrix OperatorQEC
open scoped Kronecker Polynomial

namespace Reliability.ExactMemory.LocalFaults

open Harper

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  {g t m k d : ℕ}

/-- An ordinary subspace code gives a positive one-step profile on
gauge dimension one. The logical space can be any subspace of the code. -/
theorem profile_pos [Nonempty A] {Q : QCode (ι → F2)}
    (hk : Fintype.card A ≤ Module.finrank ℂ Q) (hd : Q.DistGE (2 * t + 1)) :
    0 < profile A (test ι t) 1 := by
  obtain ⟨U, hu, hr⟩ := Submodule.exists_isometry_range_eq Q
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (A × Fin 1) ≤ Fintype.card (Fin (Module.finrank ℂ Q)) by
      simpa using hk)
  let W := U * basisInclusion e
  have hw : Wᴴ * W = 1 := IsIsometry.mul _ _ hu (basisInclusion_isIsometry e)
  have hs : LinearMap.range W.mulVecLin ≤ Q := by
    rintro _ ⟨x, rfl⟩
    exact hr.le ⟨basisInclusion e *ᵥ x, by
      simp only [W, Matrix.mulVecLin_apply, mulVec_mulVec]⟩
  have he := QCode.distGE_iff_corrects_siteErrors.mp (hd.anti hs)
  refine (profile_le_rank Nat.one_pos (tp ι t) hw
    ((correctable_iff_oqec hw (tp ι t)).mpr ?_)).1
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  obtain ⟨c, hc⟩ := (QCode.corrects_range_iff hw).mp he
    _ (test_mem ι t i) _ (test_mem ι t j)
  exact ⟨c • 1, by rw [hc, kronecker_smul, one_kronecker_one]⟩

variable [Nontrivial A]

/-- Every polynomial test applies to the least outgoing gauge as soon
as the input dimension is feasible. -/
theorem profile_polynomial (h : 0 < profile A (test ι t) g)
    {p : ℝ[X]} (hp : p.natDegree ≤ t)
    (hb : ∀ j : ℕ, 2 * t + 1 ≤ j → j ≤ Fintype.card ι → |p.eval (j : ℝ)| ≤ 1) :
    p.eval 0 ^ 2 * g ≤ (profile A (test ι t) g : ℝ) := by
  obtain ⟨hg, _, W, hw, hc, hr⟩ := imageSize_of_pos h
  let : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have hh := rank_polynomial hw (tp ι t) hc (span_test ι t).ge hp hb
  rw [hr, Fintype.card_fin, Nat.cast_mul] at hh
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card A : ℝ))).mp hh

theorem profile_chebyshev (h : 0 < profile A (test ι t) g)
    (hd : d ≤ 2 * t + 1) (hn : d < Fintype.card ι) :
    Real.cosh ((t : ℝ) * Window.angle (Fintype.card ι) d) ^ 2 * g ≤
      (profile A (test ι t) g : ℝ) := by
  rw [← Window.at_zero hn]
  exact profile_polynomial h (Window.degree _ _ _) fun _ hl hu ↦
    Window.bounded hn t (by exact_mod_cast hd.trans hl) (by exact_mod_cast hu)

/-- Each of the k fresh qubits can pay at most a factor two. -/
theorem step_chebyshev (h : Step A g (fresh (tp ι t) k) m)
    (hd : d ≤ 2 * t + 1) (hn : d < Fintype.card ι) :
    Real.cosh ((t : ℝ) * Window.angle (Fintype.card ι) d) ^ 2 * g ≤
      (m : ℝ) * 2 ^ k := by
  obtain ⟨_, hp, hh⟩ := fresh_step_iff.mp h
  exact (profile_chebyshev hp hd hn).trans (by exact_mod_cast hh)

end Reliability.ExactMemory.LocalFaults
