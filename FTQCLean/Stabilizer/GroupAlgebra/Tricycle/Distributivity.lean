/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.Code

/-!
# The distributivity lemma of the tricycle paper fails over `𝔽₂[ℤ₂ × ℤ₂]`

Menon et al., *Magic tricycles*, arXiv:2508.10714v2, proof of Thm. `thm::dzdx`, the Lemma
"the intersection can be distributed over subspace addition": over `R = 𝔽₂[N]`, for
`T_A = A₁ ⊗_R I ⊗_R I`, `T_B = I ⊗_R B₁ ⊗_R I`, `T_C = I ⊗_R I ⊗_R C₁`,

`ker T_A ∩ (ker T_B + ker T_C) = (ker T_A ∩ ker T_B) + (ker T_A ∩ ker T_C)`.

The printed proof uses a projection `R^{l_a} → ker A₁`, which exists over a field
(`Tricycle.ker_inf_sup_eq`) but not over `𝔽₂[N]` for `|N| > 1`. This file shows that the
lemma itself is false over `𝔽₂[N]` for `N = ℤ₂ × ℤ₂`, already for `1 × 1` matrices
(`l_a = l_b = l_c = 1`): with `g, h` the generators of `N`, `x = 1 + g`, `y = 1 + h`, take
`A₁ = y`, `B₁ = x`, `C₁ = x + y = g + h`. Multiplication by `x`, `y`, `x + y` squares to zero,
`ker y = (y)`, `ker x = (x)`, `ker (x + y) = (x + y)`, and

* `y ∈ ker T_A ∩ (ker T_B + ker T_C)`, since `y = x + (x + y)`;
* `ker T_A ∩ ker T_B = ker T_A ∩ ker T_C = (xy)`, the constants, which does not contain `y`.

The `R`-module `R` is the space of functions `N → 𝔽₂` with `T_A` acting by its regular
representation `circMatrix a` (`a = y`), and sums and intersections of `R`-submodules are the
same sets as the sums and intersections of the underlying `𝔽₂`-subspaces, so the statement below
over `𝔽₂` is the source's statement over `R`.

Whether the matrices `A₁, B₁, C₁` arising in the proof of Thm. `thm::dzdx` can be of this form is
not determined here; the lemma is false at the generality at which it is stated and proved. A
random search over `𝔽₂[ℤ₂] = 𝔽₂[x]/(x²)` with matrices of size at most `3` found no
counterexample. Recorded in `docs/paper-gaps/menon25_tricycle_codes_scope.tex`.

## Main statements

* `Tricycle.Counterexample.not_ker_inf_sup_eq`: the lemma fails for `a = 1 + h`, `b = 1 + g`,
  `c = g + h` in `𝔽₂[ℤ₂ × ℤ₂]`.
-/

open Matrix

namespace Tricycle

namespace Counterexample

/-- The group `N = ℤ₂ × ℤ₂`. -/
abbrev N := ZMod 2 × ZMod 2

/-- The generator `g = (1, 0)`. -/
def g : N := (1, 0)

/-- The generator `h = (0, 1)`. -/
def h : N := (0, 1)

/-- `A₁ = y = 1 + h ∈ 𝔽₂[N]`. -/
def a : N → F2 := fun k => if k = 0 ∨ k = h then 1 else 0

/-- `B₁ = x = 1 + g ∈ 𝔽₂[N]`. -/
def b : N → F2 := fun k => if k = 0 ∨ k = g then 1 else 0

/-- `C₁ = x + y = g + h ∈ 𝔽₂[N]`. -/
def c : N → F2 := fun k => if k = g ∨ k = h then 1 else 0

/-- `ker T_A`, `T_A` multiplication by `a` on `𝔽₂[N]`. -/
abbrev KA : Submodule F2 (N → F2) := LinearMap.ker (circMatrix a).mulVecLin

/-- `ker T_B`. -/
abbrev KB : Submodule F2 (N → F2) := LinearMap.ker (circMatrix b).mulVecLin

/-- `ker T_C`. -/
abbrev KC : Submodule F2 (N → F2) := LinearMap.ker (circMatrix c).mulVecLin

/-- The witness `y = 1 + h`. -/
def yv : N → F2 := a

/-- `x = 1 + g`. -/
def xv : N → F2 := b

/-- The functional `u ↦ u(0) + u(g)`, which vanishes on `(xy)` and not on `y`. -/
def φ (u : N → F2) : F2 := u 0 + u g

theorem yv_mem_KA : yv ∈ KA := by
  rw [LinearMap.mem_ker, mulVecLin_apply]
  decide

theorem xv_mem_KB : xv ∈ KB := by
  rw [LinearMap.mem_ker, mulVecLin_apply]
  decide

theorem xv_add_yv_mem_KC : xv + yv ∈ KC := by
  rw [LinearMap.mem_ker, mulVecLin_apply]
  decide

theorem φ_yv : φ yv = 1 := by decide

theorem φ_eq_zero_of_mem_KB (u : N → F2) (hu : circMatrix b *ᵥ u = 0) : φ u = 0 := by
  revert u
  decide

theorem φ_eq_zero_of_mem_KA_KC (u : N → F2) (ha : circMatrix a *ᵥ u = 0)
    (hc : circMatrix c *ᵥ u = 0) : φ u = 0 := by
  revert u
  decide

/-- **The distributivity lemma of the proof of Thm. `thm::dzdx` is false over `𝔽₂[ℤ₂ × ℤ₂]`**
(arXiv:2508.10714, the Lemma in the proof of Thm. `thm::dzdx`): for `T_A`, `T_B`, `T_C` the
multiplications by `1 + h`, `1 + g`, `g + h`,
`ker T_A ∩ (ker T_B + ker T_C) ≠ (ker T_A ∩ ker T_B) + (ker T_A ∩ ker T_C)`. -/
theorem not_ker_inf_sup_eq : KA ⊓ (KB ⊔ KC) ≠ KA ⊓ KB ⊔ KA ⊓ KC := by
  intro heq
  have hy : yv ∈ KA ⊓ (KB ⊔ KC) := by
    refine ⟨yv_mem_KA, ?_⟩
    have : yv = xv + (xv + yv) := by decide
    rw [this]
    exact Submodule.add_mem_sup xv_mem_KB xv_add_yv_mem_KC
  rw [heq] at hy
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 hy
  have h1 : φ yv = φ s + φ t := by rw [← hst]; simp [φ]; ring
  rw [φ_yv, φ_eq_zero_of_mem_KB s hs.2,
    φ_eq_zero_of_mem_KA_KC t ht.1 ht.2] at h1
  exact one_ne_zero (h1.trans (add_zero 0))

end Counterexample

end Tricycle
