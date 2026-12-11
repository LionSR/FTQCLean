/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Schema.Law

/-!
# Outcome laws of logical CSS states under logical CNOT circuits

In Gottesman's construction (`arXiv:1310.2984v3`, Sections 4–5) the logical computation run on
the encoded blocks is a circuit of CNOT gates, started from logical CSS states and read out in
the computational basis. A logical CSS state on `k` logical qubits is the uniform superposition
`|W⟩ = |W|^{-1/2} ∑_{x ∈ W} |x⟩` over a subspace `W ⊆ F₂^k`; a CNOT circuit acts as an invertible
`F₂`-linear map `M` of the computational basis, so it sends `|W⟩` to `|M W⟩`, and the Born law of
a computational-basis measurement of `|M W⟩` is the uniform law on `M W`.

This file gives the classical side of that statement on any finite `F₂`-module `X` (for logical
qubits, `X = k → F₂`), which is what the state-level reading of the teleported-gate chain needs:
the ideal outcome of the chain is a linear image of uniformly distributed logical initial points,
and its law must be identified with the Born law of the logical circuit.

## Main statements

* `LogicalCSS.unifOn`: the uniform law on a subspace `W`, with `isProbDist_unifOn` and the
  translation invariance `unifOn_add_of_mem`.
* `LogicalCSS.pushforward_unifOn`: the image of the uniform law on `W` under **any** linear map
  `M` is the uniform law on `M W` (no injectivity is needed: all nonempty fibres of `M` on `W`
  are cosets of `ker M ⊓ W`).
* `LogicalCSS.born_permVec_cssVec`: the Born law of the CSS state vector `cssVec W` after the
  basis permutation of an invertible linear map `M` is `unifOn (W.map M)`.
* `LogicalCSS.unifOn_pi`, `LogicalCSS.cssVec_pi`: on `B` blocks, the uniform law (the CSS
  vector) of the product subspace `Submodule.pi univ W` is the product of the blockwise laws
  (the tensor product of the blockwise vectors).
-/

open Finset

namespace LogicalCSS

variable {X : Type*} [AddCommGroup X] [Module F2 X]

/-- **The uniform law on a subspace** `W`: the outcome law of a computational-basis measurement
of the logical CSS state `|W⟩`. -/
noncomputable def unifOn (W : Submodule F2 X) (x : X) : ℝ :=
  open Classical in if x ∈ W then 1 / (Nat.card W : ℝ) else 0

theorem unifOn_of_mem {W : Submodule F2 X} {x : X} (hx : x ∈ W) :
    unifOn W x = 1 / (Nat.card W : ℝ) := by
  classical
  simp [unifOn, hx]

theorem unifOn_of_notMem {W : Submodule F2 X} {x : X} (hx : x ∉ W) : unifOn W x = 0 := by
  classical
  simp [unifOn, hx]

theorem natCard_submodule_pos [Finite X] (W : Submodule F2 X) : 0 < Nat.card W :=
  Nat.card_pos

/-- A constant on a subspace and zero elsewhere sums to the constant times the size. -/
private theorem sum_ite_mem [Fintype X] (W : Submodule F2 X) [DecidablePred (· ∈ W)]
    (c : ℝ) : (∑ x : X, if x ∈ W then c else 0) = (Nat.card W : ℝ) * c := by
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem isProbDist_unifOn [Fintype X] (W : Submodule F2 X) : IsProbDist (unifOn W) where
  nonneg x := by
    classical
    unfold unifOn
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    classical
    have h : (Nat.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (natCard_submodule_pos W).ne'
    simp only [unifOn]
    rw [sum_ite_mem, mul_one_div_cancel h]

/-- The uniform law on `W` is invariant under translation by elements of `W`. -/
theorem unifOn_add_of_mem {W : Submodule F2 X} {w : X} (hw : w ∈ W) (x : X) :
    unifOn W (x + w) = unifOn W x := by
  classical
  simp only [unifOn, W.add_mem_iff_left hw]

section Pushforward

variable [Fintype X] {Y : Type*} [AddCommGroup Y] [Module F2 Y] [DecidableEq Y]

omit [AddCommGroup X] [Module F2 X] [AddCommGroup Y] [Module F2 Y] in
private theorem pushforward_eq_sum_ite (g : X → Y) (μ : X → ℝ) (y : Y) :
    ComposableFT.pushforward g μ y = ∑ x, if g x = y then μ x else 0 := by
  rw [ComposableFT.pushforward, Finset.sum_filter]

/-- **The image of a uniform law on a subspace under a linear map** is the uniform law on the
image subspace. This holds for every linear map `M`, injective or not. -/
theorem pushforward_unifOn [Finite Y] (M : X →ₗ[F2] Y) (W : Submodule F2 X) :
    ComposableFT.pushforward (⇑M) (unifOn W) = unifOn (W.map M) := by
  classical
  have := Fintype.ofFinite Y
  set μ := ComposableFT.pushforward (⇑M) (unifOn W) with hμ
  -- `μ` vanishes off the image.
  have hoff : ∀ y, y ∉ W.map M → μ y = 0 := by
    intro y hy
    rw [hμ, pushforward_eq_sum_ite]
    refine sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · refine unifOn_of_notMem fun hxW => hy ?_
      exact ⟨x, hxW, hx⟩
    · rfl
  -- `μ` is invariant under translation by the image.
  have htr : ∀ y, ∀ w ∈ W, μ (y + M w) = μ y := by
    intro y w hw
    rw [hμ, pushforward_eq_sum_ite, pushforward_eq_sum_ite]
    refine (Fintype.sum_equiv (Equiv.addRight w) _ _ fun x => ?_).symm
    simp only [Equiv.coe_addRight, map_add, add_left_inj, unifOn_add_of_mem hw]
  -- Hence `μ` is constant on the image.
  have hcon : ∀ y ∈ W.map M, μ y = μ 0 := by
    rintro y ⟨x, hx, rfl⟩
    simpa using htr 0 x hx
  have hform : ∀ y, μ y = if y ∈ W.map M then μ 0 else 0 := by
    intro y
    split_ifs with hy
    · exact hcon y hy
    · exact hoff y hy
  have hsum : ∑ y, μ y = 1 :=
    (ComposableFT.isProbDist_pushforward (⇑M) (isProbDist_unifOn W)).sum_eq_one
  rw [Fintype.sum_congr _ _ hform, sum_ite_mem] at hsum
  have hc : (Nat.card (W.map M) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (natCard_submodule_pos _).ne'
  have h0 : μ 0 = 1 / (Nat.card (W.map M) : ℝ) := by
    field_simp
    linarith
  funext y
  rw [hform y]
  unfold unifOn
  split_ifs
  · exact h0
  · rfl

end Pushforward

/-! ### The logical CSS state vector -/

/-- **The logical CSS state** `|W⟩ = |W|^{-1/2} ∑_{x ∈ W} |x⟩`, as a vector of amplitudes on the
computational basis `X`. -/
noncomputable def cssVec (W : Submodule F2 X) (x : X) : ℂ :=
  open Classical in if x ∈ W then ((1 / Real.sqrt (Nat.card W) : ℝ) : ℂ) else 0

/-- **The action of a logical CNOT circuit** on amplitudes: the circuit permutes the
computational basis by the invertible linear map `M`, `|x⟩ ↦ |M x⟩`. -/
def permVec (M : X ≃ₗ[F2] X) (ψ : X → ℂ) (y : X) : ℂ :=
  ψ (M.symm y)

/-- The Born law of the logical CSS state `|W⟩` in the computational basis is the uniform law
on `W`. -/
theorem born_cssVec (W : Submodule F2 X) :
    (fun x => ‖cssVec W x‖ ^ 2) = unifOn W := by
  classical
  funext x
  have hpos : (0 : ℝ) ≤ Nat.card W := Nat.cast_nonneg _
  unfold cssVec unifOn
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hpos, one_pow]
  · simp

/-- **The Born law of a logical CNOT circuit applied to a logical CSS state**: after the basis
permutation of `M`, the computational-basis law of `|W⟩` is the uniform law on `M W`. -/
theorem born_permVec_cssVec [Finite X] (M : X ≃ₗ[F2] X) (W : Submodule F2 X) :
    (fun y => ‖permVec M (cssVec W) y‖ ^ 2) = unifOn (W.map M.toLinearMap) := by
  classical
  have := Fintype.ofFinite X
  rw [← pushforward_unifOn, ← born_cssVec]
  funext y
  rw [ComposableFT.pushforward, Finset.sum_eq_single (M.symm y)]
  · simp [permVec]
  · intro x hx hne
    exfalso
    apply hne
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [← hx]
    simp
  · intro h
    simp at h

/-! ### Products over blocks -/

section Pi

variable {ι : Type*} [Fintype ι]

theorem natCard_pi (W : ι → Submodule F2 X) :
    Nat.card (Submodule.pi Set.univ W) = ∏ i, Nat.card (W i) := by
  rw [← Nat.card_pi]
  refine Nat.card_congr ?_
  refine (Equiv.subtypeEquivRight fun x => ?_).trans (Equiv.subtypePiEquivPi)
  simp [Submodule.mem_pi]

/-- **The uniform law on a product of subspaces is the product law**: the computational-basis law
of the product state `⊗ᵢ |W i⟩` on the blocks `ι` has independent blocks, each uniform on its
subspace. -/
theorem unifOn_pi (W : ι → Submodule F2 X) (x : ι → X) :
    unifOn (Submodule.pi Set.univ W) x = ∏ i, unifOn (W i) (x i) := by
  by_cases hx : ∀ i, x i ∈ W i
  · rw [unifOn_of_mem (by simpa [Submodule.mem_pi] using hx), natCard_pi]
    rw [Finset.prod_congr rfl fun i _ => unifOn_of_mem (hx i)]
    push_cast
    rw [Finset.prod_div_distrib, prod_const_one]
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    rw [unifOn_of_notMem (by simpa [Submodule.mem_pi] using ⟨i, hi⟩),
      Finset.prod_eq_zero (mem_univ i) (unifOn_of_notMem (W := W i) hi)]

/-- **The logical CSS state of a product of subspaces is the tensor product** of the blockwise
logical CSS states. -/
theorem cssVec_pi (W : ι → Submodule F2 X) (x : ι → X) :
    cssVec (Submodule.pi Set.univ W) x = ∏ i, cssVec (W i) (x i) := by
  classical
  by_cases hx : ∀ i, x i ∈ W i
  · have hx' : x ∈ Submodule.pi Set.univ W := by simpa [Submodule.mem_pi] using hx
    simp only [cssVec, hx', hx, ite_true]
    rw [natCard_pi]
    push_cast
    rw [Real.sqrt_prod _ fun i _ => Nat.cast_nonneg _]
    push_cast
    rw [Finset.prod_div_distrib, prod_const_one]
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    have hx' : x ∉ Submodule.pi Set.univ W := by simpa [Submodule.mem_pi] using ⟨i, hi⟩
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [cssVec, hi])]
    simp [cssVec, hx']

end Pi

end LogicalCSS
