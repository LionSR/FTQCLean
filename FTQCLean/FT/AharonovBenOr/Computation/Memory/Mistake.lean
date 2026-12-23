/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Storage
import FTQCLean.FT.AharonovBenOr.Network.Basis.Comparison
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Boundary

/-!
# Physical measurement of simultaneous wrong symbols
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

open SupportedChannel Entrance

def wrong (b : Wire S Q) (T : Finset S) (c : Wire S Q) : Bool :=
  decide (∀ i ∈ T, c i ≠ b i)

theorem load_zero (b : Wire A Q) {L : Act Q A A} (h : L b b = 0) :
    (density b * L).trace = 0 := by
  rw [density_formula, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hz : (loadWord b)ᴴ * L * loadWord b = 0 := by
    ext i j
    simp [Matrix.mul_apply, loadWord, h]
  rw [hz, Matrix.trace_zero]

theorem test_zero {U : Space Q B A} {b : Wire A Q} {f : Wire B Q → Bool}
    (hu : ∀ M ∈ U, ∀ c, M c b ≠ 0 → f c ≠ true)
    {K : Device Q A B} (hk : K.adjoint.map ∈ LevelReduction.cross U) :
    born f (K.map (density b)) true = 0 := by
  rw [born, ← trace_test, Matrix.trace_mul_comm, K.trace_map_mul]
  suffices (K.adjoint.map (test f true)) b b = 0 by rw [load_zero b this, Complex.zero_re]
  refine Submodule.span_induction
    (p := fun L _ => L (test f true) b b = 0) ?_ rfl ?_ ?_ hk
  · rintro _ ⟨M, hm, N, _, rfl⟩
    rw [sandwich_apply, Matrix.mul_apply]
    apply sum_eq_zero
    intro c _
    by_cases hc : M c b = 0
    · simp [test, hc]
    simp [test, hu M hm c hc]
  · intro L R _ _ hl hr
    rw [LinearMap.add_apply, Matrix.add_apply, hl, hr, add_zero]
  intro a L _ hl
  rw [LinearMap.smul_apply, Matrix.smul_apply, hl, smul_zero]

namespace Relay

variable (z : Relay x t) (S : Ports) [Nonempty S]

theorem report (b : Wire S Q) {F : Finset (S × z.names)}
    {h : S × z.names → Bool} (hd : Hits F h) {T : Finset S}
    (hT : ¬T ⊆ z.flags S F) {K : Device Q (grid z.pins S) S}
    (hm : K.adjoint.map ∈ LevelReduction.cross ((z.net S).path h)) :
    born (wrong b T) (K.map (density (z.coding S b))) true = 0 := by
  refine test_zero ?_ hm
  intro M hM c hc he
  exact hT fun i hi => by
    by_contra hn
    exact of_decide_eq_true he i hi (z.delivers S b hd hM hc i hn)

end Relay

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
