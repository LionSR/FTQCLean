/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.DistillTower

/-!
# Distillation of magic states with coherent, correlated input errors

`FTQCLean.FT.Tower.DistillTower` (`DistillTower.comp_adaptLaw`) proves that factories of `r`
rounds of 15-to-1 distillation feeding a Clifford circuit with feed-forward `A` reproduce `A` on
perfect magic states `|T⟩` when the bad leaves of every factory contain no malignant set, the
good leaves being exactly `|T⟩`: a *stochastic* model of the raw magic states (with probability
`p` a leaf is bad). Coherent noise does not produce such states: a raw state is a superposition
`α |T⟩ + β Z|T⟩` (every single-qubit state is), possibly entangled with the other leaves.
Gottesman deals with this by twirling (Section 13.5.2, Theorem 13.6), and remarks that the
15-qubit code "can correct or detect superpositions of Pauli errors as well, so the protocol will
still work" (L12001). This file proves that remark, with no twirl: distillation tolerates
coherent, correlated errors on its raw magic states, with an error that is the *amplitude* (the
square root of the probability) of the malignant components.

## The argument

* **The leaf basis** (`QDistill.coef`, `QDistill.piB`, `QDistill.wgt`): every vector `v` is the
  sum of its components `piB ℓ v β` on the product basis `⊗_y tBasis (β y)` of the leaves `ℓ`
  (`|T⟩` where `β y = false`, `Z|T⟩` where `β y = true`; `QDistill.sum_piB`). The components are
  orthogonal, with squared norms the weights `wgt ℓ v β`, the probabilities of finding the
  leaves `β⁻¹(true)` out of `|T⟩` when measuring every leaf in the basis `|T⟩, Z|T⟩`
  (`QDistill.sum_norm_sq_sum_piB`, `QDistill.sum_norm_sq_eq_sum_wgt`).
* **The good inputs form a subspace** (`QDistill.GoodIn`): the inputs that every branch of the
  factories turns into `|T⟩` on the magic qubits of the consumer. The factories act linearly
  branch by branch, so sums of good inputs are good (`QDistill.GoodIn.sum`), and every input
  with `|T⟩` on the leaves outside a non-malignant set is good (`QDistill.goodIn_of`, from the
  per-branch correctness of the factories, `DistillTower.seq_facT`). Every good unit input gives
  exactly the outcome distribution of `A` on perfect magic states
  (`QDistill.comp_adaptLaw_goodIn`).
* **The malignant components are rare**: the component `β` is good unless the leaves
  `β⁻¹(true)` contain a malignant set of some factory (`QDistill.badSet`,
  `QDistill.goodIn_piB`). If the leaf errors are locally stochastic with infidelity `p`
  (`QDistill.LeafStoch`: the leaves of every set `S` are all out of `|T⟩` with probability at
  most `p ^ |S|`), the malignant components have total weight at most
  `|R| 105 ^ (2 ^ r - 1) p ^ (2 ^ r)` (`QDistill.sum_wgt_badSet_le_mix`).
* **Continuity** (`QDistill.sum_abs_adaptLaw_sub_le'`): the outcome weights of a circuit with
  feed-forward on the inputs `ψ` and `φ` differ by at most `‖ψ - φ‖ (‖ψ‖ + ‖φ‖)` in `ℓ¹` (the
  branches form an isometry, `QDistill.sum_brK`). The input differs from its good part by its
  malignant part `b`, and the good part, unnormalized, gives the law of `A` scaled by its squared
  norm (`QDistill.comp_adaptLaw_goodIn'`, `QDistill.sum_abs_comp_sub_le`).

## Main statements

* `QDistill.comp_statDist_le_mix` (**raw states entangled with an environment**): for a raw
  register `∑ₖ ψₖ ⊗ eₖ` (`eₖ` orthonormal) with locally stochastic leaf errors of infidelity `p`
  in the reduced state (`QDistill.LeafStochMix`), the composite is within `√X + X / 2` of `A` on
  perfect magic states, `X = |R| 105 ^ (2 ^ r - 1) p ^ (2 ^ r)`.
* `QDistill.comp_statDist_le_coh` (**distillation with coherent, correlated errors**): for every
  unit input with `|0⟩` on the qubits of the consumer that are not magic and locally stochastic
  leaf errors of infidelity `p`, the outcome distribution of the composite is within
  `2 √(|R| 105 ^ (2 ^ r - 1) p ^ (2 ^ r))` of that of `A` on perfect magic states.
* `QDistill.leafStoch_prod`, `QDistill.sum_norm_prodIn` (**products of noisy leaves**): a
  product of single-qubit leaf states, each of infidelity at most `p` with `|T⟩`, has locally
  stochastic leaf errors of infidelity `p`.
* `QDistill.aRot`, `QDistill.infid_aRot`: the over-rotated raw state `exp(-i φ Z) |T⟩` has
  infidelity `sin² φ`; with `105 sin² φ < 1` its errors are distilled away doubly exponentially in
  the number of rounds.

## Restrictions

* The Clifford part (factories and consumer) is ideal here; its coherent noise is handled by the
  feed-forward tower in `FTQCLean.FT.Tower.CoherentDistillTower`.
* The bound is in amplitude: `√(105 ^ (2 ^ r - 1) p ^ (2 ^ r))` rather than the stochastic
  `105 ^ (2 ^ r - 1) p ^ (2 ^ r)` of `DistillTower` (cross terms between the malignant and the
  good components are first order in the malignant amplitude).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 13.2 (magic states), 13.5.1 (Protocol 13.4, 15-to-1 distillation, iterated
distillation), 13.5.2 (twirling of magic states, Theorem 13.6, L12001), Theorem 2.4.
-/

open Matrix Finset

namespace QDistill

open CSSTower HTower STower ATower MTower MagicTwirl GateTeleportation DistillCircuit DistillTower

/-! ### The basis `|T⟩, Z|T⟩` on a set of leaves -/

section Basis

theorem tBasis_complete_apply (a a' : F2) :
    ∑ b, tBasis b a * star (tBasis b a') = if a = a' then 1 else 0 := by
  have h := congrFun (congrFun tBasis_complete a) a'
  simpa [Matrix.sum_apply, ketBra, vecMulVec_apply, Matrix.one_apply] using h

theorem tBasis_orth_apply (b b' : Bool) :
    ∑ a, tBasis b a * star (tBasis b' a) = if b = b' then 1 else 0 := by
  have h := tBasis_orthonormal b' b
  simp only [dotProduct, Pi.star_apply] at h
  have e : (if b = b' then (1 : ℂ) else 0) = if b' = b then 1 else 0 := by
    by_cases hb : b = b' <;> simp [hb, eq_comm]
  rw [e, ← h]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

variable {Q Y : Type} [Fintype Q] [DecidableEq Q] [Fintype Y] [DecidableEq Y]

/-- **The coordinate of `v` on the product basis of the leaves `ℓ`**: the amplitude of the leaf
basis vector `⊗_y tBasis (β y)` (`|T⟩` where `β y = false`, `Z|T⟩` where `β y = true`), the other
qubits as in `τ`. -/
noncomputable def coef (ℓ : Y → Q) (v : (Q → F2) → ℂ) (β : Y → Bool) (τ : Q → F2) : ℂ :=
  ∑ x : Y → F2, (∏ y, star (tBasis (β y) (x y))) * v (Function.extend ℓ x τ)

/-- **The component of `v` with the leaves `β⁻¹(true)` out of `|T⟩`**: the projection on the leaf
basis vector `⊗_y tBasis (β y)`. -/
noncomputable def piB (ℓ : Y → Q) (v : (Q → F2) → ℂ) (β : Y → Bool) : (Q → F2) → ℂ :=
  fun τ => (∏ y, tBasis (β y) (τ (ℓ y))) * coef ℓ v β τ

/-- **The weight of the component `β`**: the probability that measuring every leaf in the basis
`|T⟩, Z|T⟩` finds the leaves `β⁻¹(true)` out of `|T⟩` and the others in `|T⟩`. -/
noncomputable def wgt (ℓ : Y → Q) (v : (Q → F2) → ℂ) (β : Y → Bool) : ℝ :=
  ∑ σ with σ ∘ ℓ = 0, ‖coef ℓ v β σ‖ ^ 2

variable {ℓ : Y → Q} (hℓ : Function.Injective ℓ)
include hℓ

omit [Fintype Q] [DecidableEq Q] [Fintype Y] [DecidableEq Y] in
theorem extend_extend (x x' : Y → F2) (τ : Q → F2) :
    Function.extend ℓ x (Function.extend ℓ x' τ) = Function.extend ℓ x τ := by
  funext q
  by_cases hq : ∃ y, ℓ y = q
  · obtain ⟨y, rfl⟩ := hq
    rw [hℓ.extend_apply, hℓ.extend_apply]
  · rw [Function.extend_apply' _ _ _ hq, Function.extend_apply' _ _ _ hq,
      Function.extend_apply' _ _ _ hq]

omit [Fintype Q] [DecidableEq Q] [Fintype Y] [DecidableEq Y] in
theorem extend_self (τ : Q → F2) : Function.extend ℓ (τ ∘ ℓ) τ = τ := by
  funext q
  by_cases hq : ∃ y, ℓ y = q
  · obtain ⟨y, rfl⟩ := hq
    rw [hℓ.extend_apply, Function.comp_apply]
  · rw [Function.extend_apply' _ _ _ hq]

omit [Fintype Q] [DecidableEq Q] [Fintype Y] [DecidableEq Y] in
theorem extend_apply_leaf (x : Y → F2) (τ : Q → F2) (y : Y) :
    Function.extend ℓ x τ (ℓ y) = x y :=
  hℓ.extend_apply _ _ _

omit [Fintype Q] [DecidableEq Q] in
theorem coef_extend (v : (Q → F2) → ℂ) (β : Y → Bool) (x : Y → F2) (τ : Q → F2) :
    coef ℓ v β (Function.extend ℓ x τ) = coef ℓ v β τ := by
  unfold coef
  simp only [extend_extend hℓ]

omit [Fintype Q] in
theorem coef_update (v : (Q → F2) → ℂ) (β : Y → Bool) (τ : Q → F2) (y : Y) (a : F2) :
    coef ℓ v β (Function.update τ (ℓ y) a) = coef ℓ v β τ := by
  unfold coef
  simp only [DistillTower.extend_update_mem hℓ]

omit [Fintype Q] [DecidableEq Q] in
/-- **The components sum to the vector.** -/
theorem sum_piB (v : (Q → F2) → ℂ) : ∑ β, piB ℓ v β = v := by
  funext τ
  simp only [Finset.sum_apply, piB, coef, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ x : Y → F2, ∑ β : Y → Bool, (∏ y, tBasis (β y) (τ (ℓ y))) *
      ((∏ y, star (tBasis (β y) (x y))) * v (Function.extend ℓ x τ)) =
      (∏ y, if τ (ℓ y) = x y then (1 : ℂ) else 0) * v (Function.extend ℓ x τ) := by
    intro x
    have h1 : ∀ β : Y → Bool, (∏ y, tBasis (β y) (τ (ℓ y))) *
        ((∏ y, star (tBasis (β y) (x y))) * v (Function.extend ℓ x τ)) =
        (∏ y, tBasis (β y) (τ (ℓ y)) * star (tBasis (β y) (x y))) *
          v (Function.extend ℓ x τ) := fun β => by
      rw [Finset.prod_mul_distrib]; ring
    simp only [h1, ← Finset.sum_mul]
    congr 1
    rw [← Fintype.prod_sum (fun y b => tBasis b (τ (ℓ y)) * star (tBasis b (x y)))]
    exact Finset.prod_congr rfl fun y _ => tBasis_complete_apply _ _
  simp only [e]
  rw [Finset.sum_eq_single (τ ∘ ℓ)]
  · rw [Finset.prod_eq_one fun y _ => by simp, one_mul, extend_self hℓ]
  · intro x _ hx
    obtain ⟨y, hy⟩ : ∃ y, τ (ℓ y) ≠ x y := by
      by_contra h
      push Not at h
      exact hx (funext fun y => (h y).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ y) (by simp [hy]), zero_mul]
  · simp

/-- Summing over the configurations by their leaf values and the rest. -/
theorem sum_split {M : Type*} [AddCommMonoid M] (f : (Q → F2) → M) :
    ∑ τ, f τ = ∑ x : Y → F2, ∑ σ with σ ∘ ℓ = 0, f (Function.extend ℓ x σ) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun τ : Q → F2 => τ ∘ ℓ) f]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_nbij' (fun τ => Function.extend ℓ 0 τ) (fun σ => Function.extend ℓ x σ)
    ?_ ?_ ?_ ?_ ?_
  · intro τ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Function.extend_comp hℓ _ _
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Function.extend_comp hℓ _ _
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    rw [extend_extend hℓ, ← hτ, extend_self hℓ]
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [extend_extend hℓ, ← hσ, extend_self hℓ]
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    rw [extend_extend hℓ, ← hτ, extend_self hℓ]

end Basis

section Orth

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The product basis of the leaves is orthonormal.** -/
theorem orth_prod (β β' : Y → Bool) :
    ∑ x : Y → F2, (∏ y, tBasis (β y) (x y)) * star (∏ y, tBasis (β' y) (x y)) =
      if β = β' then 1 else 0 := by
  have e : ∀ x : Y → F2, (∏ y, tBasis (β y) (x y)) * star (∏ y, tBasis (β' y) (x y)) =
      ∏ y, tBasis (β y) (x y) * star (tBasis (β' y) (x y)) := fun x => by
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp only [e]
  rw [← Fintype.prod_sum (fun y a => tBasis (β y) a * star (tBasis (β' y) a))]
  simp only [tBasis_orth_apply]
  by_cases h : β = β'
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨y, hy⟩ : ∃ y, β y ≠ β' y := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ y) (ite_eq_right hy)

/-- **Parseval on the product basis of the leaves.** -/
theorem sum_norm_sq_comb (s : Finset (Y → Bool)) (c : (Y → Bool) → ℂ) :
    ∑ x : Y → F2, ‖∑ β ∈ s, (∏ y, tBasis (β y) (x y)) * c β‖ ^ 2 = ∑ β ∈ s, ‖c β‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj']
  set a : (Y → Bool) → (Y → F2) → ℂ := fun β x => (∏ y, tBasis (β y) (x y)) * c β with ha
  have h1 : ∀ x : Y → F2, (∑ β ∈ s, (∏ y, tBasis (β y) (x y)) * c β) *
      star (∑ β ∈ s, (∏ y, tBasis (β y) (x y)) * c β) =
      ∑ β ∈ s, ∑ β' ∈ s, a β x * star (a β' x) := fun x => by
    rw [star_sum, Finset.sum_mul_sum]
  simp only [e, h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [Finset.sum_comm]
  have h2 : ∀ β' ∈ s, ∑ x : Y → F2, a β x * star (a β' x) =
      c β * star (c β') * if β = β' then 1 else 0 := fun β' _ => by
    rw [← orth_prod β β', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [ha, star_mul']
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_eq_single β]
  · simp
  · intro β' _ h
    rw [ite_eq_right (Ne.symm h), mul_zero]
  · intro h
    exact absurd hβ h

end Orth

section Norm

variable {Q Y : Type} [Fintype Q] [DecidableEq Q] [Fintype Y] [DecidableEq Y]
  {ℓ : Y → Q} (hℓ : Function.Injective ℓ)
include hℓ

/-- **The components are orthogonal, with squared norms the weights.** -/
theorem sum_norm_sq_sum_piB (v : (Q → F2) → ℂ) (s : Finset (Y → Bool)) :
    ∑ τ, ‖(∑ β ∈ s, piB ℓ v β) τ‖ ^ 2 = ∑ β ∈ s, wgt ℓ v β := by
  rw [sum_split hℓ]
  have e : ∀ (x : Y → F2) (σ : Q → F2), (∑ β ∈ s, piB ℓ v β) (Function.extend ℓ x σ) =
      ∑ β ∈ s, (∏ y, tBasis (β y) (x y)) * coef ℓ v β σ := fun x σ => by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [piB, extend_apply_leaf hℓ, coef_extend hℓ]
  simp only [e]
  rw [Finset.sum_comm]
  simp only [sum_norm_sq_comb]
  unfold wgt
  rw [Finset.sum_comm]

/-- **The squared norm is the total weight.** -/
theorem sum_norm_sq_eq_sum_wgt (v : (Q → F2) → ℂ) :
    ∑ τ, ‖v τ‖ ^ 2 = ∑ β, wgt ℓ v β := by
  have h := sum_norm_sq_sum_piB hℓ v Finset.univ
  rwa [sum_piB hℓ] at h

omit hℓ in
theorem wgt_nonneg (v : (Q → F2) → ℂ) (β : Y → Bool) : 0 ≤ wgt ℓ v β :=
  Finset.sum_nonneg fun _ _ => by positivity

omit [Fintype Q] in
/-- **A component with the leaf `y` in `|T⟩` is in the state `|T⟩` on `y`.** -/
theorem facT_piB (v : (Q → F2) → ℂ) (β : Y → Bool) {y : Y} (hy : β y = false) :
    FacT (piB ℓ v β) (ℓ y) := by
  intro τ
  have hp : ∀ a, ∏ y', tBasis (β y') (Function.update τ (ℓ y) a (ℓ y')) =
      tBasis (β y) a * ∏ y' ∈ Finset.univ.erase y, tBasis (β y') (τ (ℓ y')) := fun a => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun y' hy' => ?_
    rw [Function.update_of_ne fun e => (Finset.ne_of_mem_erase hy') (hℓ e)]
  simp only [piB, hp, coef_update hℓ, hy]
  simp only [tBasis]
  ring

omit [Fintype Q] [DecidableEq Q] hℓ in
/-- **The components vanish where the vector does**, off the leaves. -/
theorem zeroAt_piB {v : (Q → F2) → ℂ} {q : Q} (hq : ∀ y, ℓ y ≠ q) (hv : ZeroAt v q)
    (β : Y → Bool) : ZeroAt (piB ℓ v β) q := by
  intro τ hτ
  simp only [piB, coef]
  rw [Finset.sum_eq_zero, mul_zero]
  intro x _
  rw [hv _ (by rwa [Function.extend_apply' _ _ _ fun ⟨y, e⟩ => hq y e]), mul_zero]

end Norm

/-! ### The adaptive Born law depends continuously on a pure input -/

section Cont

theorem norm_toLp_sq {n : Type} [Fintype n] (v : n → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ ^ 2 = ∑ τ, ‖v τ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

variable {Out : Type} (A : FCircuit Out)

/-- The Kraus operator of the branch `m` of a circuit with feed-forward, its gates chosen on the
record of the branch. -/
noncomputable def brK (m : A.C.L → Bool) : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ :=
  skprod A.C.basis (A.had (qrec A.C.basis 0 A.C.prog m)) (A.ph (qrec A.C.basis 0 A.C.prog m))
    A.C.dg 0 A.C.prog m

theorem adaptLaw_brK [DecidableEq Out] (ψ : (A.C.Q → F2) → ℂ) (x : Out) :
    A.adaptLaw (vecMulVec ψ (star ψ)) x =
      ∑ m, if A.C.readout (qrec A.C.basis 0 A.C.prog m) = x then
        ∑ τ, ‖(brK A m *ᵥ ψ) τ‖ ^ 2 else 0 :=
  adaptLaw_pure A ψ x

theorem sum_brK_of_unit [Finite Out] (ψ : (A.C.Q → F2) → ℂ) (hn : ∑ τ, ‖ψ τ‖ ^ 2 = 1) :
    ∑ m, ∑ τ, ‖(brK A m *ᵥ ψ) τ‖ ^ 2 = 1 := by
  classical
  have := Fintype.ofFinite Out
  have h := sum_adaptLaw A (isDensity_pure hn)
  simp only [adaptLaw_brK] at h
  rw [Finset.sum_comm] at h
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h

/-- **The branches of a circuit with feed-forward form an isometry.** -/
theorem sum_brK [Finite Out] (v : (A.C.Q → F2) → ℂ) :
    ∑ m, ∑ τ, ‖(brK A m *ᵥ v) τ‖ ^ 2 = ∑ τ, ‖v τ‖ ^ 2 := by
  set s := ∑ τ, ‖v τ‖ ^ 2 with hs_def
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => by positivity
  rcases hs0.lt_or_eq with hs | hs
  · set c : ℂ := (((Real.sqrt s)⁻¹ : ℝ) : ℂ) with hc
    have hcn : ‖c‖ ^ 2 = s⁻¹ := by
      rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hs.le]
    have hu : ∑ τ, ‖(c • v) τ‖ ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, hcn]
      rw [← hs_def, inv_mul_cancel₀ hs.ne']
    have h := sum_brK_of_unit A _ hu
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
      hcn] at h
    field_simp at h
    exact h
  · have hv : v = 0 := funext fun τ => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hs.symm τ
        (Finset.mem_univ _)
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    subst hv
    rw [← hs]
    simp

end Cont

/-! ### The adaptive Born law of mixtures and unnormalized inputs -/

section Mix

variable {Out : Type} [DecidableEq Out] (A : FCircuit Out)

/-- **The adaptive Born law is linear in the input.** -/
theorem adaptLaw_sum {ι : Type*} (s : Finset ι) (ρ : ι → Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ)
    (x : Out) : A.adaptLaw (∑ k ∈ s, ρ k) x = ∑ k ∈ s, A.adaptLaw (ρ k) x := by
  unfold FCircuit.adaptLaw
  simp only [recDistI_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

/-- The vector norm `√(∑ |v τ|²)`. -/
noncomputable def vn {n : Type} [Fintype n] (v : n → ℂ) : ℝ := Real.sqrt (∑ τ, ‖v τ‖ ^ 2)

theorem vn_sq {n : Type} [Fintype n] (v : n → ℂ) : vn v ^ 2 = ∑ τ, ‖v τ‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)

theorem vn_nonneg {n : Type} [Fintype n] (v : n → ℂ) : 0 ≤ vn v := Real.sqrt_nonneg _

/-- **Continuity of the adaptive Born law in an unnormalized pure input**: the `ℓ¹` distance of
the outcome weights of `ψ` and `φ` is at most `‖ψ - φ‖ (‖ψ‖ + ‖φ‖)`. -/
theorem sum_abs_adaptLaw_sub_le' [Fintype Out] (ψ φ : (A.C.Q → F2) → ℂ) :
    ∑ x, |A.adaptLaw (vecMulVec ψ (star ψ)) x - A.adaptLaw (vecMulVec φ (star φ)) x| ≤
      vn (ψ - φ) * (vn ψ + vn φ) := by
  set a : (A.C.L → Bool) → ℝ := fun m =>
    ‖(WithLp.toLp 2 (brK A m *ᵥ ψ) : EuclideanSpace ℂ (A.C.Q → F2))‖ with ha
  set b : (A.C.L → Bool) → ℝ := fun m =>
    ‖(WithLp.toLp 2 (brK A m *ᵥ φ) : EuclideanSpace ℂ (A.C.Q → F2))‖ with hb
  set d : (A.C.L → Bool) → ℝ := fun m =>
    ‖(WithLp.toLp 2 (brK A m *ᵥ (ψ - φ)) : EuclideanSpace ℂ (A.C.Q → F2))‖ with hd
  have ha2 : ∀ m, a m ^ 2 = ∑ τ, ‖(brK A m *ᵥ ψ) τ‖ ^ 2 := fun m => norm_toLp_sq _
  have hb2 : ∀ m, b m ^ 2 = ∑ τ, ‖(brK A m *ᵥ φ) τ‖ ^ 2 := fun m => norm_toLp_sq _
  have hd2 : ∀ m, d m ^ 2 = ∑ τ, ‖(brK A m *ᵥ (ψ - φ)) τ‖ ^ 2 := fun m => norm_toLp_sq _
  have hab : ∀ m, |a m ^ 2 - b m ^ 2| ≤ d m * a m + d m * b m := by
    intro m
    have h1 : d m = ‖(WithLp.toLp 2 (brK A m *ᵥ ψ) : EuclideanSpace ℂ (A.C.Q → F2)) -
        WithLp.toLp 2 (brK A m *ᵥ φ)‖ := by
      simp only [hd, mulVec_sub, WithLp.toLp_sub]
    have h2 := abs_norm_sub_norm_le (WithLp.toLp 2 (brK A m *ᵥ ψ) :
      EuclideanSpace ℂ (A.C.Q → F2)) (WithLp.toLp 2 (brK A m *ᵥ φ))
    rw [← h1] at h2
    have ha0 : 0 ≤ a m := norm_nonneg _
    have hb0 : 0 ≤ b m := norm_nonneg _
    have e : a m ^ 2 - b m ^ 2 = (a m - b m) * (a m + b m) := by ring
    rw [e, abs_mul, abs_of_nonneg (add_nonneg ha0 hb0)]
    have := mul_le_mul_of_nonneg_right h2 (add_nonneg ha0 hb0)
    linarith
  have hsa : ∑ m, a m ^ 2 = vn ψ ^ 2 := by simp only [ha2, vn_sq]; exact sum_brK A ψ
  have hsb : ∑ m, b m ^ 2 = vn φ ^ 2 := by simp only [hb2, vn_sq]; exact sum_brK A φ
  have hsd : ∑ m, d m ^ 2 = vn (ψ - φ) ^ 2 := by simp only [hd2, vn_sq]; exact sum_brK A _
  calc ∑ x, |A.adaptLaw (vecMulVec ψ (star ψ)) x - A.adaptLaw (vecMulVec φ (star φ)) x|
      ≤ ∑ x, ∑ m, (if A.C.readout (qrec A.C.basis 0 A.C.prog m) = x then
          |a m ^ 2 - b m ^ 2| else 0) := by
        refine sum_le_sum fun x _ => ?_
        rw [adaptLaw_brK, adaptLaw_brK, ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
        split_ifs
        · rw [ha2, hb2]
        · simp
    _ = ∑ m, |a m ^ 2 - b m ^ 2| := by
        rw [sum_comm]
        simp only [sum_ite_eq, mem_univ, ite_true]
    _ ≤ ∑ m, (d m * a m + d m * b m) := sum_le_sum fun m _ => hab m
    _ = ∑ m, d m * a m + ∑ m, d m * b m := sum_add_distrib
    _ ≤ Real.sqrt (∑ m, d m ^ 2) * Real.sqrt (∑ m, a m ^ 2) +
          Real.sqrt (∑ m, d m ^ 2) * Real.sqrt (∑ m, b m ^ 2) :=
        add_le_add (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
    _ = vn (ψ - φ) * (vn ψ + vn φ) := by
        rw [hsa, hsb, hsd, Real.sqrt_sq (vn_nonneg _), Real.sqrt_sq (vn_nonneg _),
          Real.sqrt_sq (vn_nonneg _)]
        ring

/-- The adaptive Born law of a pure input scales with its squared norm. -/
theorem adaptLaw_smul_pure (c : ℂ) (ψ : (A.C.Q → F2) → ℂ) (x : Out) :
    A.adaptLaw (vecMulVec (c • ψ) (star (c • ψ))) x =
      ‖c‖ ^ 2 * A.adaptLaw (vecMulVec ψ (star ψ)) x := by
  rw [adaptLaw_brK, adaptLaw_brK, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  · simp

end Mix

/-! ### Products of noisy leaf states -/

section Prod

/-- The amplitude `⟨u|v⟩` of a single-qubit vector `v` along `u`. -/
noncomputable def amp (u v : F2 → ℂ) : ℂ := ∑ a, star (u a) * v a

/-- **Parseval for one qubit in the basis `|T⟩, Z|T⟩`.** -/
theorem sum_norm_amp_tBasis (v : F2 → ℂ) :
    ∑ b, ‖amp (tBasis b) v‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj']
  simp only [e, amp, star_sum, star_mul', star_star, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∀ a', ∑ b, star (tBasis b a) * v a * (tBasis b a' * star (v a')) =
      v a * star (v a') * if a' = a then 1 else 0 := fun a' => by
    rw [← tBasis_complete_apply a' a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_comm, Finset.sum_congr rfl fun a' _ => h a', Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    rw [ite_eq_right ha', mul_zero]
  · simp

variable {Q Y : Type} [Fintype Q] [DecidableEq Q] [Fintype Y] [DecidableEq Y]

/-- **Coherent leaf errors of infidelity at most `p`, locally stochastic**: measuring every leaf
`ℓ y` of the vector `v` in the basis `|T⟩, Z|T⟩`, the leaves of every set `S` are all found out
of `|T⟩` with probability at most `p ^ |S|` (`QDistill.wgt`). The leaves may be entangled with
each other and with every other qubit. A product of leaf states each of infidelity at most `p`
with `|T⟩` is such an input (`QDistill.leafStoch_prod`). -/
def LeafStoch (ℓ : Y → Q) (v : (Q → F2) → ℂ) (p : ℝ) : Prop :=
  ∀ S : Finset Y, ∑ β with ∀ y ∈ S, β y = true, wgt ℓ v β ≤ p ^ S.card

/-- **A product input**: the single-qubit states `a y` on the leaves `ℓ y`, `|0⟩` on every other
qubit. -/
noncomputable def prodIn (ℓ : Y → Q) (a : Y → F2 → ℂ) (τ : Q → F2) : ℂ :=
  (∏ y, a y (τ (ℓ y))) * if Function.extend ℓ 0 τ = 0 then 1 else 0

variable {ℓ : Y → Q} (hℓ : Function.Injective ℓ)
include hℓ

omit [DecidableEq Q] in
theorem coef_prodIn (a : Y → F2 → ℂ) (β : Y → Bool) (τ : Q → F2) :
    coef ℓ (prodIn ℓ a) β τ =
      (∏ y, amp (tBasis (β y)) (a y)) * if Function.extend ℓ 0 τ = 0 then 1 else 0 := by
  classical
  unfold coef prodIn amp
  simp only [extend_extend hℓ, extend_apply_leaf hℓ]
  rw [Fintype.prod_sum (fun y b => star (tBasis (β y) b) * a y b), Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem wgt_prodIn (a : Y → F2 → ℂ) (β : Y → Bool) :
    wgt ℓ (prodIn ℓ a) β = ∏ y, ‖amp (tBasis (β y)) (a y)‖ ^ 2 := by
  have h00 : Function.extend ℓ (0 : Y → F2) (0 : Q → F2) = 0 := extend_self hℓ 0
  have hmem : (0 : Q → F2) ∈ Finset.univ.filter (fun σ : Q → F2 => σ ∘ ℓ = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  unfold wgt
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · rw [coef_prodIn hℓ, h00, ite_eq_left rfl, mul_one, norm_prod,
      Finset.prod_pow]
  · intro σ hσ h0
    have hσ' : σ ∘ ℓ = 0 := (Finset.mem_filter.mp hσ).2
    have e : Function.extend ℓ 0 σ = σ := by rw [← hσ', extend_self hℓ]
    rw [coef_prodIn hℓ, e, ite_eq_right h0, mul_zero, norm_zero]
    norm_num

/-- **A product of leaf states of infidelity at most `p` with `|T⟩` has locally stochastic leaf
errors of infidelity `p`.** -/
theorem leafStoch_prod {a : Y → F2 → ℂ} (ha : ∀ y, ∑ b, ‖a y b‖ ^ 2 = 1) {p : ℝ}
    (hp : ∀ y, 1 - ‖amp magicStateT (a y)‖ ^ 2 ≤ p) : LeafStoch ℓ (prodIn ℓ a) p := by
  classical
  intro S
  set c : Y → Bool → ℝ := fun y b => ‖amp (tBasis b) (a y)‖ ^ 2 with hc
  have hc1 : ∀ y, c y false + c y true = 1 := fun y => by
    have h := sum_norm_amp_tBasis (a y)
    rw [Fintype.sum_bool, ha y] at h
    rw [hc]
    linarith
  have hcp : ∀ y, c y true ≤ p := fun y => by
    have h := hc1 y
    have h' := hp y
    simp only [hc, tBasis] at h h' ⊢
    linarith
  have e : ∑ β with ∀ y ∈ S, β y = true, wgt ℓ (prodIn ℓ a) β =
      ∏ y, ∑ b, if y ∈ S then (if b = true then c y b else 0) else c y b := by
    rw [Fintype.prod_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [wgt_prodIn hℓ]
    split_ifs with h
    · refine Finset.prod_congr rfl fun y _ => ?_
      by_cases hy : y ∈ S
      · simp only [hy, h y hy, ite_true, hc]
      · simp only [hy, ite_false, hc]
    · push Not at h
      obtain ⟨y, hy, hβ⟩ := h
      refine (Finset.prod_eq_zero (Finset.mem_univ y) ?_).symm
      simp [hy, hβ]
  rw [e]
  have e2 : ∀ y, (∑ b, if y ∈ S then (if b = true then c y b else 0) else c y b) =
      if y ∈ S then c y true else 1 := fun y => by
    by_cases hy : y ∈ S
    · simp [hy]
    · simp only [hy, ite_false, Fintype.sum_bool]
      linarith [hc1 y]
  simp only [e2]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hS : (Finset.univ.filter fun y => y ∈ S) = S := by ext y; simp
  rw [hS]
  calc ∏ y ∈ S, c y true ≤ ∏ _y ∈ S, p :=
        Finset.prod_le_prod₀ (fun y _ => by positivity) fun y _ => hcp y
    _ = p ^ S.card := Finset.prod_const p

omit [DecidableEq Y] in
/-- A product of unit leaf states is a unit vector. -/
theorem sum_norm_prodIn {a : Y → F2 → ℂ} (ha : ∀ y, ∑ b, ‖a y b‖ ^ 2 = 1) :
    ∑ τ, ‖prodIn ℓ a τ‖ ^ 2 = 1 := by
  classical
  rw [sum_norm_sq_eq_sum_wgt hℓ]
  simp only [wgt_prodIn hℓ]
  rw [← Fintype.prod_sum (fun y b => ‖amp (tBasis b) (a y)‖ ^ 2)]
  exact Finset.prod_eq_one fun y _ => (sum_norm_amp_tBasis (a y)).trans (ha y)

omit [DecidableEq Q] [DecidableEq Y] hℓ in
theorem zeroAt_prodIn (a : Y → F2 → ℂ) {q : Q} (hq : ∀ y, ℓ y ≠ q) : ZeroAt (prodIn ℓ a) q := by
  intro τ hτ
  unfold prodIn
  rw [ite_eq_right fun h => hτ ?_, mul_zero]
  have := congrFun h q
  rwa [Function.extend_apply' _ _ _ fun ⟨y, e⟩ => hq y e] at this

end Prod

/-! ### Over-rotated raw magic states -/

section Rot

/-- **The raw magic state over-rotated by `φ`**: `exp(-i φ Z) |T⟩`, a coherent error on the
raw state `|T⟩`. -/
noncomputable def aRot (φ : ℝ) (b : F2) : ℂ :=
  (if b = 0 then Complex.exp (-(φ : ℂ) * Complex.I) else Complex.exp ((φ : ℂ) * Complex.I)) *
    magicStateT b

theorem star_mul_magicStateT (b : F2) : star (magicStateT b) * magicStateT b = 2⁻¹ := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [magicStateT_zero, star_mul', RCLike.star_def, map_inv₀, star_tPhase,
      star_invSqrt2, inv_inv]
    field_simp [tPhase_ne_zero]
    rw [invSqrt2_sq]
    norm_num
  · rw [magicStateT_one, star_mul', RCLike.star_def, star_tPhase, star_invSqrt2]
    field_simp [tPhase_ne_zero]
    rw [invSqrt2_sq]
    norm_num

theorem sum_norm_aRot (φ : ℝ) : ∑ b, ‖aRot φ b‖ ^ 2 = 1 := by
  have h1 : ‖Complex.exp (-(φ : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [← sum_norm_magicStateT]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold aRot
  split_ifs
  · rw [norm_mul, h1, one_mul]
  · rw [norm_mul, h2, one_mul]

/-- **The fidelity amplitude of the over-rotated state** is `cos φ`. -/
theorem amp_aRot (φ : ℝ) : amp magicStateT (aRot φ) = Real.cos φ := by
  unfold amp aRot
  rw [F2.sum_eq]
  simp only [ite_true, show (1 : F2) ≠ 0 by decide, ite_false]
  have e : ∀ (z : ℂ) (b : F2), star (magicStateT b) * (z * magicStateT b) = z * 2⁻¹ :=
    fun z b => by rw [← star_mul_magicStateT b]; ring
  rw [e, e, Complex.ofReal_cos]
  have := Complex.two_cos (φ : ℂ)
  linear_combination (-1 / 2 : ℂ) * this

/-- **The infidelity of the over-rotated state** is `sin² φ`. -/
theorem infid_aRot (φ : ℝ) : 1 - ‖amp magicStateT (aRot φ)‖ ^ 2 = Real.sin φ ^ 2 := by
  rw [amp_aRot, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith [Real.sin_sq_add_cos_sq φ]

end Rot

/-! ### Inputs that the factories turn into perfect magic states -/

section Good

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem facT_add {v w : (Q → F2) → ℂ} {q : Q} (hv : FacT v q) (hw : FacT w q) :
    FacT (v + w) q := fun τ => by
  simp only [Pi.add_apply, add_mul, hv τ, hw τ]

omit [Fintype Q] in
theorem facT_smul {v : (Q → F2) → ℂ} {q : Q} (hv : FacT v q) (c : ℂ) : FacT (c • v) q :=
  fun τ => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, hv τ]

omit [Fintype Q] [DecidableEq Q] in
theorem zeroAt_add {v w : (Q → F2) → ℂ} {q : Q} (hv : ZeroAt v q) (hw : ZeroAt w q) :
    ZeroAt (v + w) q := fun τ hτ => by simp [hv τ hτ, hw τ hτ]

omit [Fintype Q] [DecidableEq Q] in
theorem zeroAt_smul {v : (Q → F2) → ℂ} {q : Q} (hv : ZeroAt v q) (c : ℂ) :
    ZeroAt (c • v) q := fun τ hτ => by simp [hv τ hτ]

theorem foldl_mulVec_add {X : Type} (K : X → Matrix (Q → F2) (Q → F2) ℂ) :
    ∀ (l : List X) (v w : (Q → F2) → ℂ), l.foldl (fun u k => K k *ᵥ u) (v + w) =
      l.foldl (fun u k => K k *ᵥ u) v + l.foldl (fun u k => K k *ᵥ u) w
  | [], _, _ => rfl
  | k :: l, v, w => by
    simp only [List.foldl_cons, mulVec_add]
    exact foldl_mulVec_add K l _ _

theorem foldl_mulVec_smul {X : Type} (K : X → Matrix (Q → F2) (Q → F2) ℂ) (c : ℂ) :
    ∀ (l : List X) (v : (Q → F2) → ℂ), l.foldl (fun u k => K k *ᵥ u) (c • v) =
      c • l.foldl (fun u k => K k *ᵥ u) v
  | [], _ => rfl
  | k :: l, v => by
    simp only [List.foldl_cons, mulVec_smul]
    exact foldl_mulVec_smul K c l _

end Good

section Comp

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
  (M : MInj.MagicIn A Rm) (F : Fac)

theorem facState_add (mf : Rm × F.L → Bool) (v w : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) :
    facState A M F mf (v + w) = facState A M F mf v + facState A M F mf w := by
  unfold facState
  exact foldl_mulVec_add _ _ _ _

theorem facState_smul (mf : Rm × F.L → Bool) (c : ℂ) (v : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) :
    facState A M F mf (c • v) = c • facState A M F mf v := by
  unfold facState
  exact foldl_mulVec_smul _ _ _ _

/-- **An input that the factories turn into perfect magic states**: on every branch of the
factories, the magic qubits of the consumer are in `|T⟩` (in a product with the rest) and its
other qubits in `|0⟩`. These inputs form a subspace (`QDistill.GoodIn.add`,
`QDistill.GoodIn.smul`), which contains every input with `|T⟩` on the leaves outside a
non-malignant set (`QDistill.goodIn_of`). -/
def GoodIn (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) : Prop :=
  ∀ mf, (∀ r, FacT (facState A M F mf ψ) (.inl (M.ι r))) ∧
    ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt (facState A M F mf ψ) (.inl q)

variable {A M F}

theorem GoodIn.add {v w : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ} (hv : GoodIn A M F v)
    (hw : GoodIn A M F w) : GoodIn A M F (v + w) := fun mf => by
  rw [facState_add]
  exact ⟨fun r => facT_add ((hv mf).1 r) ((hw mf).1 r),
    fun q hq => zeroAt_add ((hv mf).2 q hq) ((hw mf).2 q hq)⟩

theorem GoodIn.smul {v : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ} (hv : GoodIn A M F v) (c : ℂ) :
    GoodIn A M F (c • v) := fun mf => by
  rw [facState_smul]
  exact ⟨fun r => facT_smul ((hv mf).1 r) c, fun q hq => zeroAt_smul ((hv mf).2 q hq) c⟩

theorem goodIn_zero : GoodIn A M F 0 := by
  have e : ∀ mf, facState A M F mf 0 = 0 := fun mf => by
    have := facState_smul A M F mf 0 0
    rwa [zero_smul, zero_smul] at this
  intro mf
  rw [e]
  exact ⟨fun r => facT_zero _, fun q _ τ _ => rfl⟩

theorem GoodIn.sum {ι : Type} (s : Finset ι) {v : ι → (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ}
    (hv : ∀ i ∈ s, GoodIn A M F (v i)) : GoodIn A M F (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using goodIn_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))

variable (A M F) in
/-- **The inputs of `DistillTower.comp_adaptLaw` are good**: `|T⟩` on every leaf outside a set
containing no malignant set of its factory, and `|0⟩` on the other qubits of the consumer. -/
theorem goodIn_of (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) (B : Rm → Finset F.Lv)
    (hB : ∀ r, ∀ S ∈ F.mal, ¬ S ⊆ B r) (hψ : ∀ r x, x ∉ B r → FacT ψ (leafQ A M F (r, x)))
    (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt ψ (.inl q)) : GoodIn A M F ψ :=
  facState_facT_zeroAt A M F ψ B hB hψ hz

variable [DecidableEq Out]

variable (A M F) in
/-- **The factories turn every good input into perfect magic states** (`DistillTower.comp_adaptLaw`
on the subspace of good inputs): on a good unit input, the composite has exactly the outcome
distribution of the consumer on perfect magic states `|T⟩`. -/
theorem comp_adaptLaw_goodIn [Finite Out] (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ)
    (hn : ∑ τ, ‖ψ τ‖ ^ 2 = 1) (hW : GoodIn A M F ψ) :
    (comp A M F).adaptLaw (vecMulVec ψ (star ψ)) = A.adaptLaw (MInj.embed M.ι sigmaT) :=
  comp_adaptLaw_of_facState A M F ψ hn hW

end Comp

/-! ### Distillation of magic states with coherent, correlated errors -/

section Main

variable {Q Y : Type} [Fintype Q] [DecidableEq Q] [Fintype Y] [DecidableEq Y]

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MInj.MagicIn A Rm) (F : Fac)

/-- **The malignant components**: those whose leaves out of `|T⟩` contain, for some magic qubit,
a malignant set of leaves of its factory. -/
noncomputable def badSet : Finset (Rm × F.Lv → Bool) :=
  (Finset.univ ×ˢ F.mal).biUnion fun rS =>
    Finset.univ.filter fun β : Rm × F.Lv → Bool => ∀ x ∈ rS.2, β (rS.1, x) = true

theorem mem_badSet {β : Rm × F.Lv → Bool} :
    β ∈ badSet F ↔ ∃ r, ∃ S ∈ F.mal, ∀ x ∈ S, β (r, x) = true := by
  simp only [badSet, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_filter, Prod.exists]

omit [Fintype Out] [DecidableEq Out] in
theorem goodIn_piB {ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ}
    (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt ψ (.inl q)) {β : Rm × F.Lv → Bool}
    (hβ : β ∉ badSet F) : GoodIn A M F (piB (leafQ A M F) ψ β) := by
  refine goodIn_of A M F _ (fun r => Finset.univ.filter fun x => β (r, x) = true) ?_ ?_ ?_
  · intro r S hS hSB
    exact hβ ((mem_badSet F).mpr ⟨r, S, hS, fun x hx => (Finset.mem_filter.mp (hSB hx)).2⟩)
  · intro r x hx
    exact facT_piB (leafQ_injective A M F) ψ β (by simpa using hx)
  · intro q hq
    exact zeroAt_piB (fun y e => gr_ne_inl A M F hq e) (hz q hq) β

/-- **Bath-entangled coherent leaf errors of infidelity at most `p`, locally stochastic**: for the
raw register `∑ₖ ψₖ ⊗ eₖ` entangled with the bath (`eₖ` orthonormal bath vectors), measuring
every leaf in the basis `|T⟩, Z|T⟩` finds the leaves of every set `S` all out of `|T⟩` with
probability at most `p ^ |S|`. The probability of a pattern `β` is `∑ₖ wgt ψₖ β`, the weights of
the reduced state `∑ₖ |ψₖ⟩⟨ψₖ|`. For `n = 1` this is `QDistill.LeafStoch`. -/
def LeafStochMix {Q Y : Type} [Fintype Q] [DecidableEq Q] [Fintype Y] [DecidableEq Y]
    (ℓ : Y → Q) {n : ℕ} (ψ : Fin n → (Q → F2) → ℂ) (p : ℝ) : Prop :=
  ∀ S : Finset Y, ∑ β with ∀ y ∈ S, β y = true, ∑ k, wgt ℓ (ψ k) β ≤ p ^ S.card

omit [Fintype Out] [DecidableEq Out] in
/-- **The weight of the malignant components of a bath-entangled raw register** is at most
`|R| 105 ^ (2 ^ r - 1) p ^ (2 ^ r)`. -/
theorem sum_wgt_badSet_le_mix {n : ℕ} {ψ : Fin n → (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ} {p : ℝ}
    (hp : 0 ≤ p) (hL : LeafStochMix (leafQ A M F) ψ p) :
    ∑ β ∈ badSet F, ∑ k, wgt (leafQ A M F) (ψ k) β ≤
      Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep)) := by
  refine (sum_biUnion_le_of_nonneg (fun β => sum_nonneg fun k _ => wgt_nonneg (ψ k) β) _
    _).trans ?_
  have h1 : ∀ rS ∈ (Finset.univ : Finset Rm) ×ˢ F.mal,
      ∑ β ∈ Finset.univ.filter (fun β : Rm × F.Lv → Bool => ∀ x ∈ rS.2, β (rS.1, x) = true),
        ∑ k, wgt (leafQ A M F) (ψ k) β ≤ p ^ (2 ^ F.dep) := by
    rintro ⟨r, S⟩ hrS
    have hS : S ∈ F.mal := (Finset.mem_product.mp hrS).2
    have e : Finset.univ.filter (fun β : Rm × F.Lv → Bool => ∀ x ∈ S, β (r, x) = true) =
        Finset.univ.filter (fun β : Rm × F.Lv → Bool =>
          ∀ y ∈ S.map ⟨fun x => (r, x), fun _ _ h => (Prod.mk.inj h).2⟩, β y = true) := by
      refine Finset.filter_congr fun β _ => ?_
      simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      rfl
    have h := hL (S.map ⟨fun x => (r, x), fun _ _ h => (Prod.mk.inj h).2⟩)
    rw [Finset.card_map, F.card_S S hS] at h
    change ∑ β ∈ Finset.univ.filter (fun β : Rm × F.Lv → Bool => ∀ x ∈ S, β (r, x) = true),
      ∑ k, wgt (leafQ A M F) (ψ k) β ≤ _
    rw [e]
    exact h
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_product, Finset.card_univ, nsmul_eq_mul]
  push_cast
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (Nat.cast_nonneg _)
  exact_mod_cast F.card_mal

omit [Fintype Out] in
/-- **The good inputs give the consumer's law on perfect magic states, scaled by their squared
norm** (`QDistill.comp_adaptLaw_goodIn` without normalization). -/
theorem comp_adaptLaw_goodIn' [Finite Out] (g : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) (hg : GoodIn A M F g)
    (x : Out) :
    (comp A M F).adaptLaw (vecMulVec g (star g)) x =
      vn g ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x := by
  by_cases h0 : vn g = 0
  · have hg0 : g = (0 : ℂ) • g := by
      funext τ
      have hs : ∑ τ, ‖g τ‖ ^ 2 = 0 := by rw [← vn_sq, h0]; ring
      have := (sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hs τ (mem_univ _)
      simp only [Pi.smul_apply, zero_smul]
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    conv_lhs => rw [hg0]
    rw [adaptLaw_smul_pure, h0]
    simp
  · have hpos : 0 < vn g := lt_of_le_of_ne (vn_nonneg g) (Ne.symm h0)
    set u : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ := (((vn g)⁻¹ : ℝ) : ℂ) • g with hu
    have hun : ∑ τ, ‖u τ‖ ^ 2 = 1 := by
      simp only [hu, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, ← vn_sq]
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h0)]
    have hgu : g = ((vn g : ℝ) : ℂ) • u := by
      rw [hu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul]
    conv_lhs => rw [hgu]
    rw [adaptLaw_smul_pure, comp_adaptLaw_goodIn A M F u hun (hg.smul _), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos]

/-- **One component of the reduced state**: the composite on `ψ` is within
`2 ‖b‖ ‖ψ‖ + ‖b‖²` (in `ℓ¹`) of `‖ψ‖²` times the consumer on perfect magic states, `b` the
malignant part of `ψ`. -/
theorem sum_abs_comp_sub_le (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ)
    (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt ψ (.inl q)) :
    ∑ x, |(comp A M F).adaptLaw (vecMulVec ψ (star ψ)) x -
        vn ψ ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x| ≤
      2 * vn (∑ β ∈ badSet F, piB (leafQ A M F) ψ β) * vn ψ +
        vn (∑ β ∈ badSet F, piB (leafQ A M F) ψ β) ^ 2 := by
  classical
  set ℓ := leafQ A M F with hℓdef
  have hℓ : Function.Injective ℓ := leafQ_injective A M F
  set g := ∑ β ∈ Finset.univ \ badSet F, piB ℓ ψ β with hg
  set b := ∑ β ∈ badSet F, piB ℓ ψ β with hb
  have hψgb : ψ = g + b := by
    rw [hg, hb, Finset.sum_sdiff (Finset.subset_univ _), sum_piB hℓ]
  have hgood : GoodIn A M F g := GoodIn.sum _ fun β hβ =>
    goodIn_piB A M F hz (Finset.mem_sdiff.mp hβ).2
  have hgb : vn g ^ 2 + vn b ^ 2 = vn ψ ^ 2 := by
    rw [vn_sq, vn_sq, vn_sq, hg, hb, sum_norm_sq_sum_piB hℓ, sum_norm_sq_sum_piB hℓ,
      Finset.sum_sdiff (Finset.subset_univ _), ← sum_norm_sq_eq_sum_wgt hℓ]
  have hgψ : vn g ≤ vn ψ := by
    nlinarith [vn_nonneg g, vn_nonneg ψ, vn_nonneg b]
  have hPA : ∑ x, A.adaptLaw (MInj.embed M.ι sigmaT) x = 1 :=
    sum_adaptLaw A (MInj.isDensity_embed M.inj isDensity_sigmaT)
  have hPA0 : ∀ x, 0 ≤ A.adaptLaw (MInj.embed M.ι sigmaT) x :=
    (isProbDist_adaptLaw A (MInj.isDensity_embed M.inj isDensity_sigmaT)).nonneg
  have h1 := sum_abs_adaptLaw_sub_le' (comp A M F) ψ g
  have e1 : ψ - g = b := by rw [hψgb]; abel
  rw [e1] at h1
  have h2 : ∑ x, |vn g ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x -
      vn ψ ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x| = vn b ^ 2 := by
    have e : ∀ x, |vn g ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x -
        vn ψ ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x| =
        vn b ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x := fun x => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hPA0 x), ← hgb]
      rw [show vn g ^ 2 - (vn g ^ 2 + vn b ^ 2) = -(vn b ^ 2) by ring, abs_neg,
        abs_of_nonneg (sq_nonneg _)]
    rw [sum_congr rfl fun x _ => e x, ← mul_sum, hPA, mul_one]
  calc ∑ x, |(comp A M F).adaptLaw (vecMulVec ψ (star ψ)) x -
        vn ψ ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x|
      ≤ ∑ x, (|(comp A M F).adaptLaw (vecMulVec ψ (star ψ)) x -
          (comp A M F).adaptLaw (vecMulVec g (star g)) x| +
          |vn g ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x -
            vn ψ ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x|) := by
        refine sum_le_sum fun x _ => ?_
        rw [← comp_adaptLaw_goodIn' A M F g hgood x]
        exact abs_sub_le _ _ _
    _ ≤ vn b * (vn ψ + vn g) + vn b ^ 2 := by
        rw [sum_add_distrib, h2]
        linarith
    _ ≤ 2 * vn b * vn ψ + vn b ^ 2 := by
        nlinarith [vn_nonneg b]

/-- **Distillation of bath-entangled raw magic states with coherent, correlated errors**: let
the raw register of the factories be `∑ₖ ψₖ ⊗ eₖ`, entangled with the bath through orthonormal
bath vectors `eₖ`, with `|0⟩` on the qubits of the consumer that are not magic and
bath-entangled locally stochastic leaf errors of infidelity `p`. Then the composite on the
reduced state `∑ₖ |ψₖ⟩⟨ψₖ|` is within statistical distance `√X + X / 2` of the consumer on
perfect magic states, `X = |R| 105 ^ (2 ^ r - 1) p ^ (2 ^ r)`. -/
theorem comp_statDist_le_mix {n : ℕ} (ψ : Fin n → (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ)
    (hn : ∑ k, ∑ τ, ‖ψ k τ‖ ^ 2 = 1)
    (hz : ∀ k q, (∀ r, M.ι r ≠ q) → ZeroAt (ψ k) (.inl q)) {p : ℝ} (hp : 0 ≤ p)
    (hL : LeafStochMix (leafQ A M F) ψ p) :
    statDist ((comp A M F).adaptLaw (∑ k, vecMulVec (ψ k) (star (ψ k))))
        (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      Real.sqrt (Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep))) +
        Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep)) / 2 := by
  classical
  set X := (Fintype.card Rm : ℝ) * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep)) with hX
  set bk : Fin n → ℝ := fun k => vn (∑ β ∈ badSet F, piB (leafQ A M F) (ψ k) β) with hbk
  have hbk2 : ∀ k, bk k ^ 2 = ∑ β ∈ badSet F, wgt (leafQ A M F) (ψ k) β := fun k => by
    rw [hbk, vn_sq, sum_norm_sq_sum_piB (leafQ_injective A M F)]
  have hB : ∑ k, bk k ^ 2 ≤ X := by
    simp only [hbk2]
    rw [sum_comm]
    exact sum_wgt_badSet_le_mix A M F hp hL
  have hw : ∑ k, vn (ψ k) ^ 2 = 1 := by simp only [vn_sq]; exact hn
  have hPA : ∀ x, A.adaptLaw (MInj.embed M.ι sigmaT) x =
      ∑ k, vn (ψ k) ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x := fun x => by
    rw [← sum_mul, hw, one_mul]
  have hsum : ∑ x, |(comp A M F).adaptLaw (∑ k, vecMulVec (ψ k) (star (ψ k))) x -
      A.adaptLaw (MInj.embed M.ι sigmaT) x| ≤ 2 * Real.sqrt X + X := by
    calc ∑ x, |(comp A M F).adaptLaw (∑ k, vecMulVec (ψ k) (star (ψ k))) x -
          A.adaptLaw (MInj.embed M.ι sigmaT) x|
        ≤ ∑ x, ∑ k, |(comp A M F).adaptLaw (vecMulVec (ψ k) (star (ψ k))) x -
            vn (ψ k) ^ 2 * A.adaptLaw (MInj.embed M.ι sigmaT) x| := by
          refine sum_le_sum fun x _ => ?_
          conv_lhs => rw [adaptLaw_sum, hPA x, ← sum_sub_distrib]
          exact abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, (2 * bk k * vn (ψ k) + bk k ^ 2) := by
          rw [sum_comm]
          exact sum_le_sum fun k _ => sum_abs_comp_sub_le A M F (ψ k) (hz k)
      _ = 2 * ∑ k, bk k * vn (ψ k) + ∑ k, bk k ^ 2 := by
          rw [sum_add_distrib, mul_sum]
          congr 1
          exact sum_congr rfl fun k _ => by ring
      _ ≤ 2 * (Real.sqrt (∑ k, bk k ^ 2) * Real.sqrt (∑ k, vn (ψ k) ^ 2)) + X := by
          gcongr
          exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ 2 * Real.sqrt X + X := by
          rw [hw, Real.sqrt_one, mul_one]
          gcongr
  unfold statDist
  linarith

/-- **Distillation of magic states with coherent, correlated errors** (Gottesman, Sections
13.3-13.4, with coherent input errors): let the leaves of the factories `F` of the consumer `A`
carry raw magic states with locally stochastic coherent errors of infidelity `p`
(`QDistill.LeafStoch`: any unit input, possibly entangled across leaves, with `|0⟩` on the
qubits of the consumer that are not magic). Then the outcome distribution of the composite is
within statistical distance `2 √(|R| 105 ^ (2 ^ r - 1) p ^ (2 ^ r))` of the outcome
distribution of `A` on perfect magic states `|T⟩`, `r` the number of rounds of `F`. The error
is that of the amplitude of the malignant components (the square root of their probability):
coherent errors add in amplitude. -/
theorem comp_statDist_le_coh (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) (hn : ∑ τ, ‖ψ τ‖ ^ 2 = 1)
    (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt ψ (.inl q)) {p : ℝ} (hp : 0 ≤ p)
    (hL : LeafStoch (leafQ A M F) ψ p) :
    statDist ((comp A M F).adaptLaw (vecMulVec ψ (star ψ)))
        (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      2 * Real.sqrt (Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep))) := by
  set X := (Fintype.card Rm : ℝ) * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep)) with hX
  have h := comp_statDist_le_mix A M F (n := 1) (fun _ => ψ) (by simpa using hn)
    (fun _ => hz) hp (fun S => by simpa using hL S)
  rw [Fin.sum_univ_one] at h
  have hs := Real.sqrt_nonneg X
  have hs2 : Real.sqrt X ^ 2 = X := Real.sq_sqrt (by positivity)
  rcases le_total (Real.sqrt X) 1 with h1 | h1
  · nlinarith
  · have h2 := statDist_le_one (isProbDist_adaptLaw (comp A M F) (isDensity_pure hn))
      (isProbDist_adaptLaw A (MInj.isDensity_embed M.inj isDensity_sigmaT))
    linarith

end Main

end QDistill
