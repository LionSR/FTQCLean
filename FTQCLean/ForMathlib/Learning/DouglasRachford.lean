/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.KrasnoselskiiMann
import FTQCLean.ForMathlib.Learning.MonotoneOperator

/-!
# Douglas–Rachford splitting

To find a zero of a sum `A + B` of two monotone operators using only their resolvents
`J_A`, `J_B` (with a common parameter `γ > 0`), Douglas–Rachford splitting iterates the operator
`T z = (z + R_A (R_B z)) / 2`, where `R = 2 J - I` is the reflected resolvent, and reads off
the solution as `J_B z`.

* `DR.firmly`: `T` is firmly nonexpansive (reflections of resolvents are nonexpansive, and
  averaging a nonexpansive map makes it firmly nonexpansive).
* `DR.zero_of_fixed`: if `T z = z` then `0 ∈ A x + B x` for `x = J_B z`.
* `DR.fixed_of_zero`: conversely, if `a ∈ A x`, `-a ∈ B x`, then `z = x - γ a` is a fixed point
  of `T` with `J_B z = x`.
* `DR.rate`: whenever `A + B` has a zero, the Douglas–Rachford iterates satisfy
  `(K + 1) ‖z_K - T z_K‖² ≤ ‖z₀ - z*‖²`.

## References

* J. Douglas, H. H. Rachford, *On the numerical solution of heat conduction problems in two and
  three space variables*, Trans. AMS 82 (1956).
* P.-L. Lions, B. Mercier, *Splitting algorithms for the sum of two nonlinear operators*,
  SIAM J. Numer. Anal. 16 (1979).
-/

namespace DR

open MonoOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reflected resolvent `2J - I`. -/
def refl (J : E → E) (x : E) : E := (2 : ℝ) • J x - x

/-- The Douglas–Rachford operator. -/
noncomputable def T (JA JB : E → E) (z : E) : E := (1 / 2 : ℝ) • (z + refl JA (refl JB z))

variable {A B : E → Set E} {γ : ℝ} {JA JB : E → E}

theorem refl_nonexpansive {J : E → E} (hJ : FNE.Firmly J) (x y : E) :
    ‖refl J x - refl J y‖ ≤ ‖x - y‖ := KM.reflect_nonexpansive hJ x y

/-- **The Douglas–Rachford operator is firmly nonexpansive.** -/
theorem firmly (hA : MonoOp.Monotone A) (hB : MonoOp.Monotone B) (hγ : 0 ≤ γ)
    (hJA : IsResolvent A γ JA) (hJB : IsResolvent B γ JB) : FNE.Firmly (T JA JB) :=
  FNE.firmly_half fun x y =>
    (refl_nonexpansive (resolvent_firmly hA hγ hJA) _ _).trans
      (refl_nonexpansive (resolvent_firmly hB hγ hJB) x y)

theorem T_eq_iff (z : E) : T JA JB z = z ↔ refl JA (refl JB z) = z := by
  unfold T
  constructor
  · intro h
    have h2 := congrArg (fun w => (2 : ℝ) • w) h
    simp only [smul_smul, smul_add] at h2
    norm_num at h2
    rw [two_smul] at h2
    exact add_left_cancel h2
  · intro h
    rw [h, ← two_smul ℝ z, smul_smul]
    norm_num

/-- **Fixed points give zeros of `A + B`.** -/
theorem zero_of_fixed (hγ : 0 < γ) (hJA : IsResolvent A γ JA)
    (hJB : IsResolvent B γ JB) {z : E} (hz : T JA JB z = z) :
    ∃ a ∈ A (JB z), -a ∈ B (JB z) := by
  rw [T_eq_iff] at hz
  obtain ⟨b, hb, hzb⟩ := hJB z
  set x := JB z
  have hRB : refl JB z = x - γ • b := by
    change (2 : ℝ) • x - z = _
    rw [hzb]; module
  rw [hRB] at hz
  obtain ⟨a, ha, hya⟩ := hJA (x - γ • b)
  have hJx : JA (x - γ • b) = x := by
    have h1 : (2 : ℝ) • JA (x - γ • b) = z + (x - γ • b) := by
      rw [← hz]; unfold refl; abel
    rw [hzb] at h1
    have : (2 : ℝ) • JA (x - γ • b) = (2 : ℝ) • x := by rw [h1]; module
    exact smul_right_injective E (two_ne_zero) this
  rw [hJx] at ha hya
  refine ⟨a, ha, ?_⟩
  have : γ • (a + b) = 0 := by
    calc γ • (a + b) = (x + γ • a) - (x - γ • b) := by module
      _ = 0 := by rw [← hya, sub_self]
  rcases smul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hγ.ne'
  · rw [neg_eq_of_add_eq_zero_right h0]; exact hb
/-- **Zeros of `A + B` give fixed points.** -/
theorem fixed_of_zero (hA : MonoOp.Monotone A) (hB : MonoOp.Monotone B) (hγ : 0 < γ)
    (hJA : IsResolvent A γ JA) (hJB : IsResolvent B γ JB) {x a : E} (ha : a ∈ A x)
    (hb : -a ∈ B x) : T JA JB (x - γ • a) = x - γ • a ∧ JB (x - γ • a) = x := by
  obtain ⟨b, hb', hzb⟩ := hJB (x - γ • a)
  have hJB' : JB (x - γ • a) = x :=
    (resolvent_unique hB hγ hb' hb (by rw [← hzb]; module))
  refine ⟨?_, hJB'⟩
  rw [T_eq_iff]
  have hRB : refl JB (x - γ • a) = x + γ • a := by
    unfold refl; rw [hJB']; module
  rw [hRB]
  obtain ⟨a', ha', hya⟩ := hJA (x + γ • a)
  have hJA' : JA (x + γ • a) = x := resolvent_unique hA hγ ha' ha hya.symm
  unfold refl; rw [hJA']; module

/-- **Douglas–Rachford rate.** -/
theorem rate (hA : MonoOp.Monotone A) (hB : MonoOp.Monotone B) (hγ : 0 < γ)
    (hJA : IsResolvent A γ JA) (hJB : IsResolvent B γ JB) {x a : E} (ha : a ∈ A x)
    (hb : -a ∈ B x) (z₀ : E) (K : ℕ) :
    (K + 1 : ℝ) * ‖FNE.iter (T JA JB) z₀ K - T JA JB (FNE.iter (T JA JB) z₀ K)‖ ^ 2 ≤
      ‖z₀ - (x - γ • a)‖ ^ 2 :=
  FNE.last_residual_le (firmly hA hB hγ.le hJA hJB)
    (fixed_of_zero hA hB hγ hJA hJB ha hb).1 z₀ K

end DR
