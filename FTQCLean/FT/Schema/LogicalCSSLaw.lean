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
  are cosets of `ker M ⊓ W`); `LogicalCSS.pushforward_unifOn_eq_of_le`: two nested subspaces
  with the same image have the same image law.
* `LogicalCSS.born_permVec_cssVec`: the Born law of the CSS state vector `cssVec W` after the
  basis permutation of an invertible linear map `M` is `unifOn (W.map M)`.
* `LogicalCSS.unifOn_pi`, `LogicalCSS.cssVec_pi`: on `B` blocks, the uniform law (the CSS
  vector) of the product subspace `Submodule.pi univ W` is the product of the blockwise laws
  (the tensor product of the blockwise vectors).

## Measurement with some blocks in the `X` basis

A logical `X`-basis measurement of a block reads an element of a second finite `F2`-module `Y`
paired with the computational outcomes `X` of the block by a pairing `β` nondegenerate on both
sides (for a CSS code, `C_X^⊥ / C_Z` paired with `C_Z^⊥ / C_X`). Its amplitudes are those of the
partial Walsh transform `LogicalCSS.mixedAmp` on the blocks read in the `X` basis. An outcome
lists, block by block, the computational outcome in the `X` component or the `X`-basis outcome in
the `Y` component (`LogicalCSS.selLin`).

* `LogicalCSS.card_mul_card_annih`, `LogicalCSS.annih_flip_annih`: `|W| · |W^⊥| = |Y|` and
  `W^⊥⊥ = W` for the annihilator `LogicalCSS.annih` of a nondegenerate pairing.
* `LogicalCSS.norm_mixedAmp_cssVec_sq`: the Born law of `|W⟩` measured with the blocks
  `bas i = true` in the `X` basis is uniform on the read-outs of the phase-space description
  `LogicalCSS.jointSpace β W`, the pairs `(x, z)` with `x ∈ W` and `z` in the annihilator of `W`.
  The computational and the `X`-basis outcomes are independent, but each is described jointly over
  all blocks: the law is not a product over the blocks for entangled `W`.
* `LogicalCSS.permVec_cssVec`, `LogicalCSS.norm_mixedAmp_permVec_cssVec_sq`: the same after a
  logical CNOT circuit `M`, with `W` replaced by `M W`.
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

/-- **Two subspaces with the same image have the same image law**: if `J ≤ S` and every element
of `S` has the image of an element of `J` under the additive map `g`, the images under `g` of the
uniform laws on `J` and on `S` agree. -/
theorem pushforward_unifOn_eq_of_le [Finite Y] (g : X →+ Y) {J S : Submodule F2 X} (hJ : J ≤ S)
    (h : ∀ p ∈ S, ∃ q ∈ J, g p = g q) :
    ComposableFT.pushforward (⇑g) (unifOn J) = ComposableFT.pushforward (⇑g) (unifOn S) := by
  have e := pushforward_unifOn (g.toZModLinearMap 2) J
  have e' := pushforward_unifOn (g.toZModLinearMap 2) S
  rw [AddMonoidHom.coe_toZModLinearMap] at e e'
  rw [e, e']
  congr 1
  refine le_antisymm (Submodule.map_mono hJ) ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := h p hp
  exact ⟨q, hq, hpq.symm⟩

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

/-! ### Characters of `F2` and annihilators -/

section Pairing

/-- **The sign character of `F2`**: `a ↦ (-1)^a`. -/
def signF2 (a : F2) : ℝ := if a = 0 then 1 else -1

private theorem f2_cases (a : F2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem signF2_add (a b : F2) : signF2 (a + b) = signF2 a * signF2 b := by
  have h11 : (1 : F2) + 1 = 0 := rfl
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;>
    simp [signF2, h11]

private theorem add_self_f2 {V : Type*} [AddCommGroup V] [Module F2 V] (v : V) : v + v = 0 := by
  rw [← two_smul F2 v, show (2 : F2) = 0 from rfl, zero_smul]

private theorem eq_of_add_eq_zero_f2 {V : Type*} [AddCommGroup V] [Module F2 V] {a b : V}
    (h : a + b = 0) : a = b := by
  rw [← add_zero a, ← add_self_f2 b, ← add_assoc, h, zero_add]

private theorem f2_eq_one_of_ne_zero {a : F2} (h : a ≠ 0) : a = 1 := by
  revert a
  decide

variable {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]

/-- **Sums of a character over a subspace**: `∑_{v ∈ U} (-1)^{f v}` is `|U|` when the functional
`f` vanishes on `U`, and `0` otherwise. -/
theorem sum_signF2_mem (U : Submodule F2 V) [DecidablePred (· ∈ U)] (f : V →ₗ[F2] F2) :
    (∑ v, if v ∈ U then signF2 (f v) else 0) =
      open Classical in if ∀ u ∈ U, f u = 0 then (Nat.card U : ℝ) else 0 := by
  classical
  split_ifs with hf
  · rw [Fintype.sum_congr _ (fun v => if v ∈ U then (1 : ℝ) else 0) fun v => by
      split_ifs with hv
      · rw [hf v hv]; rfl
      · rfl]
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  · push Not at hf
    obtain ⟨u0, hu0, hf0⟩ := hf
    have h1 := f2_eq_one_of_ne_zero hf0
    set s := ∑ v, if v ∈ U then signF2 (f v) else 0
    have hs : s = -s := by
      calc s = ∑ v, if v + u0 ∈ U then signF2 (f (v + u0)) else 0 :=
            (Fintype.sum_equiv (Equiv.addRight u0) _ _ fun _ => rfl).symm
        _ = ∑ v, -(if v ∈ U then signF2 (f v) else 0) := by
            refine Fintype.sum_congr _ _ fun v => ?_
            simp only [U.add_mem_iff_left hu0, map_add, h1, signF2_add]
            split_ifs <;> simp [signF2]
        _ = -s := by rw [sum_neg_distrib]
    linarith

/-- **Sums of a character**: `∑_v (-1)^{f v}` is `|V|` when `f = 0` and `0` otherwise. -/
theorem sum_signF2 (f : V →ₗ[F2] F2) :
    ∑ v, signF2 (f v) = open Classical in if f = 0 then (Fintype.card V : ℝ) else 0 := by
  classical
  have h := sum_signF2_mem ⊤ f
  simp only [Submodule.mem_top, ite_true, forall_const] at h
  rw [h]
  by_cases hf : f = 0
  · simp [hf, Nat.card_eq_fintype_card]
  · have : ¬ ∀ u, f u = 0 := fun h => hf (LinearMap.ext h)
    simp [hf, this]


variable {X Y : Type*} [AddCommGroup X] [Module F2 X] [AddCommGroup Y] [Module F2 Y]

/-- **The annihilator** of a subspace `W` of `X` under a pairing `β` of `X` with `Y`: the
`y ∈ Y` with `β x y = 0` for every `x ∈ W`. -/
def annih (β : X →ₗ[F2] Y →ₗ[F2] F2) (W : Submodule F2 X) : Submodule F2 Y where
  carrier := {y | ∀ x ∈ W, β x y = 0}
  add_mem' {a b} ha hb x hx := by rw [map_add, ha x hx, hb x hx, add_zero]
  zero_mem' x _ := map_zero _
  smul_mem' c y hy x hx := by rw [map_smul, hy x hx, smul_zero]

theorem mem_annih {β : X →ₗ[F2] Y →ₗ[F2] F2} {W : Submodule F2 X} {y : Y} :
    y ∈ annih β W ↔ ∀ x ∈ W, β x y = 0 :=
  Iff.rfl

/-- A subspace lies in the annihilator of its annihilator. -/
theorem le_annih_flip_annih (β : X →ₗ[F2] Y →ₗ[F2] F2) (W : Submodule F2 X) :
    W ≤ annih β.flip (annih β W) :=
  fun x hx _ hy => hy x hx

variable [Finite X] [Finite Y]

/-- **The size of an annihilator**: for a pairing `β` with no nonzero `x` pairing to `0` with all
of `Y`, `|W| · |W^⊥| = |Y|` for every subspace `W` of `X`. -/
theorem card_mul_card_annih (β : X →ₗ[F2] Y →ₗ[F2] F2) (hl : ∀ x, (∀ y, β x y = 0) → x = 0)
    (W : Submodule F2 X) : Nat.card W * Nat.card (annih β W) = Nat.card Y := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have key : ∑ y : Y, ∑ x : X, (if x ∈ W then signF2 (β x y) else 0) =
      ((Nat.card W * Nat.card (annih β W) : ℕ) : ℝ) := by
    have h : ∀ y : Y, (∑ x : X, if x ∈ W then signF2 (β x y) else 0) =
        if y ∈ annih β W then (Nat.card W : ℝ) else 0 := fun y => by
      have := sum_signF2_mem W (β.flip y)
      simp only [LinearMap.flip_apply] at this
      rw [this]
      exact if_congr Iff.rfl rfl rfl
    rw [Fintype.sum_congr _ _ h, Finset.sum_ite, sum_const_zero, add_zero, sum_const,
      nsmul_eq_mul, Nat.cast_mul, mul_comm, Nat.card_eq_fintype_card (α := annih β W),
      Fintype.card_subtype]
  have key2 : ∑ y : Y, ∑ x : X, (if x ∈ W then signF2 (β x y) else 0) = (Nat.card Y : ℝ) := by
    rw [Finset.sum_comm]
    have h : ∀ x : X, (∑ y : Y, if x ∈ W then signF2 (β x y) else 0) =
        if x = 0 then (Nat.card Y : ℝ) else 0 := fun x => by
      by_cases hx : x = 0
      · subst hx
        simp [signF2, Nat.card_eq_fintype_card]
      · have hβ : β x ≠ 0 := fun h => hx (hl x fun y => by rw [h, LinearMap.zero_apply])
        simp only [hx, ↓reduceIte]
        split_ifs
        · rw [sum_signF2]
          simp only [hβ, ↓reduceIte]
        · simp
    rw [Fintype.sum_congr _ _ h, Finset.sum_ite_eq']
    simp
  exact_mod_cast key.symm.trans key2

/-- With a pairing nondegenerate on both sides, `X` and `Y` have the same size. -/
theorem card_eq_card_of_nondeg (β : X →ₗ[F2] Y →ₗ[F2] F2)
    (hl : ∀ x, (∀ y, β x y = 0) → x = 0) (hr : ∀ y, (∀ x, β x y = 0) → y = 0) :
    Nat.card X = Nat.card Y := by
  have h := card_mul_card_annih β hl ⊤
  have hbot : annih β ⊤ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    exact (Submodule.mem_bot F2).2 (hr y fun x => hy x Submodule.mem_top)
  rw [hbot, Nat.card_unique (α := (⊥ : Submodule F2 Y)), mul_one] at h
  rw [← h, ← Nat.card_congr (Submodule.topEquiv (R := F2) (M := X)).toEquiv]

/-- A subspace of a finite module with at least as many elements as a larger one is equal to it. -/
theorem submodule_eq_of_le_of_card_le {M : Type*} [AddCommGroup M] [Module F2 M] [Finite M]
    {U V : Submodule F2 M} (h : U ≤ V) (hc : Nat.card V ≤ Nat.card U) : U = V := by
  refine SetLike.coe_injective (Set.eq_of_subset_of_ncard_le h ?_ (Set.toFinite _))
  rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]

/-- **The annihilator of the annihilator** of a subspace is the subspace, for a pairing
nondegenerate on both sides. -/
theorem annih_flip_annih (β : X →ₗ[F2] Y →ₗ[F2] F2) (hl : ∀ x, (∀ y, β x y = 0) → x = 0)
    (hr : ∀ y, (∀ x, β x y = 0) → y = 0) (W : Submodule F2 X) :
    annih β.flip (annih β W) = W := by
  refine (submodule_eq_of_le_of_card_le (le_annih_flip_annih β W) ?_).symm
  have h1 := card_mul_card_annih β hl W
  have h2 := card_mul_card_annih β.flip (fun y hy => hr y fun x => hy x) (annih β W)
  rw [card_eq_card_of_nondeg β hl hr, ← h1, mul_comm] at h2
  have hpos : 0 < Nat.card (annih β W) := Nat.card_pos
  exact (Nat.eq_of_mul_eq_mul_right hpos h2).le

end Pairing

/-! ### Logical CSS states measured with some blocks in the `X` basis -/

section Mixed

variable {X Y : Type*} [AddCommGroup X] [Module F2 X] [AddCommGroup Y] [Module F2 Y] {ι : Type*}

/-- **The blocks of a basis choice**: `maskT bas v` keeps the blocks `i` with `bas i = true` and
clears the others. -/
def maskT {M : Type*} [AddCommGroup M] [Module F2 M] (bas : ι → Bool) :
    (ι → M) →ₗ[F2] (ι → M) where
  toFun v i := if bas i then v i else 0
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem maskT_apply {M : Type*} [AddCommGroup M] [Module F2 M] (bas : ι → Bool) (v : ι → M)
    (i : ι) : maskT bas v i = if bas i then v i else 0 :=
  rfl

/-- **The read-out of one block in basis `b`**: in the computational basis (`b = false`) the
outcome is the `X` component, in the `X` basis (`b = true`) the `Y` component. -/
def selPair (b : Bool) (p : X × Y) : X × Y :=
  if b then (0, p.2) else (p.1, 0)

/-- **The read-out of the blocks in the bases `bas`**, block by block `selPair`. -/
def selLin (bas : ι → Bool) : (ι → X × Y) →ₗ[F2] (ι → X × Y) where
  toFun p i := selPair (bas i) (p i)
  map_add' p q := by
    funext i
    simp only [selPair, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c p := by
    funext i
    simp only [selPair, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem selLin_apply (bas : ι → Bool) (p : ι → X × Y) (i : ι) :
    selLin bas p i = selPair (bas i) (p i) :=
  rfl

theorem selLin_selLin (bas : ι → Bool) (p : ι → X × Y) :
    selLin bas (selLin bas p) = selLin bas p := by
  funext i
  simp only [selLin_apply, selPair]
  split_ifs <;> rfl

/-- The `X` components of the blocks. -/
def xPart : (ι → X × Y) →ₗ[F2] (ι → X) :=
  LinearMap.pi fun i => LinearMap.fst F2 X Y ∘ₗ LinearMap.proj i

/-- The `Y` components of the blocks. -/
def zPart : (ι → X × Y) →ₗ[F2] (ι → Y) :=
  LinearMap.pi fun i => LinearMap.snd F2 X Y ∘ₗ LinearMap.proj i

theorem xPart_apply (p : ι → X × Y) (i : ι) : xPart p i = (p i).1 := rfl

theorem zPart_apply (p : ι → X × Y) (i : ι) : zPart p i = (p i).2 := rfl

theorem selLin_eq_self_iff (bas : ι → Bool) (y : ι → X × Y) :
    selLin bas y = y ↔ ∀ i, (bas i = true → (y i).1 = 0) ∧ (bas i = false → (y i).2 = 0) := by
  simp only [funext_iff, selLin_apply, selPair]
  refine forall_congr' fun i => ?_
  cases bas i <;> simp [Prod.ext_iff, eq_comm]

theorem selLin_eq_self_of_mem_map {bas : ι → Bool} {S : Submodule F2 (ι → X × Y)} {y : ι → X × Y}
    (hy : y ∈ S.map (selLin bas)) : selLin bas y = y := by
  obtain ⟨p, -, rfl⟩ := hy
  exact selLin_selLin bas p

/-- The vectors vanishing on the blocks read in the computational basis. -/
def xBlocks (bas : ι → Bool) : Submodule F2 (ι → Y) :=
  LinearMap.ker (maskT fun i => !bas i)

theorem mem_xBlocks {bas : ι → Bool} {b : ι → Y} :
    b ∈ xBlocks bas ↔ ∀ i, bas i = false → b i = 0 := by
  simp only [xBlocks, LinearMap.mem_ker, funext_iff, maskT_apply, Pi.zero_apply]
  refine forall_congr' fun i => ?_
  cases bas i <;> simp

variable [Fintype ι]

/-- **The pairing of the blocks** induced by a pairing `β` of one block:
`(x, z) ↦ ∑_i β (x i) (z i)`. -/
def piPair (β : X →ₗ[F2] Y →ₗ[F2] F2) : (ι → X) →ₗ[F2] (ι → Y) →ₗ[F2] F2 :=
  LinearMap.mk₂ F2 (fun x z => ∑ i, β (x i) (z i))
    (fun x x' z => by simp [sum_add_distrib])
    (fun c x z => by simp [mul_sum])
    (fun x z z' => by simp [sum_add_distrib])
    (fun c x z => by simp [mul_sum])

theorem piPair_apply (β : X →ₗ[F2] Y →ₗ[F2] F2) (x : ι → X) (z : ι → Y) :
    piPair β x z = ∑ i, β (x i) (z i) :=
  rfl

/-- The pairing moves a mask from one side to the other. -/
theorem piPair_maskT (β : X →ₗ[F2] Y →ₗ[F2] F2) (bas : ι → Bool) (x : ι → X) (z : ι → Y) :
    piPair β (maskT bas x) z = piPair β x (maskT bas z) := by
  simp only [piPair_apply, maskT_apply]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **The phase-space description of a logical CSS state**: the pairs `(x, z)`, block by block,
with `x ∈ W` and `z` in the annihilator of `W`. The `X` components are the outcomes of a
computational-basis measurement and the `Y` components those of an `X`-basis measurement. -/
def jointSpace (β : X →ₗ[F2] Y →ₗ[F2] F2) (W : Submodule F2 (ι → X)) :
    Submodule F2 (ι → X × Y) :=
  W.comap xPart ⊓ (annih (piPair β) W).comap zPart

theorem mem_jointSpace {β : X →ₗ[F2] Y →ₗ[F2] F2} {W : Submodule F2 (ι → X)} {p : ι → X × Y} :
    p ∈ jointSpace β W ↔ xPart p ∈ W ∧ zPart p ∈ annih (piPair β) W :=
  Iff.rfl

/-- **Two linear maps acting on the two components of the blocks**: `Lx` on the `X`
components and `Lz` on the `Y` components. -/
def pairMap (Lx : (ι → X) →ₗ[F2] (ι → X)) (Lz : (ι → Y) →ₗ[F2] (ι → Y)) :
    (ι → X × Y) →ₗ[F2] (ι → X × Y) :=
  LinearMap.pi fun i =>
    (LinearMap.proj i ∘ₗ Lx ∘ₗ xPart).prod (LinearMap.proj i ∘ₗ Lz ∘ₗ zPart)

omit [Fintype ι] in
theorem pairMap_apply (Lx : (ι → X) →ₗ[F2] (ι → X)) (Lz : (ι → Y) →ₗ[F2] (ι → Y))
    (p : ι → X × Y) (i : ι) : pairMap Lx Lz p i = (Lx (xPart p) i, Lz (zPart p) i) :=
  rfl

/-- **The phase-space description after a logical CNOT circuit.** If `Lz` is adjoint to the
inverse of `Lx` for the pairing of the blocks, the phase-space description of `Lx W` is the image
of that of `W` under `Lx` on the `X` components and `Lz` on the `Y` components: a circuit acting
on the computational basis by `Lx` acts on the `X` basis by `Lz`. -/
theorem jointSpace_map (β : X →ₗ[F2] Y →ₗ[F2] F2) (Lx : (ι → X) ≃ₗ[F2] (ι → X))
    (Lz : (ι → Y) ≃ₗ[F2] (ι → Y)) (hadj : ∀ x z, piPair β (Lx x) (Lz z) = piPair β x z)
    (W : Submodule F2 (ι → X)) :
    jointSpace β (W.map Lx.toLinearMap) =
      (jointSpace β W).map (pairMap Lx.toLinearMap Lz.toLinearMap) := by
  have hx : ∀ a : ι → X, ∀ b : ι → Y, xPart (fun i => (a i, b i)) = a := fun _ _ => rfl
  have hz : ∀ a : ι → X, ∀ b : ι → Y, zPart (fun i => (a i, b i)) = b := fun _ _ => rfl
  ext p
  constructor
  · intro hp
    refine Submodule.mem_map.2 ⟨fun i => (Lx.symm (xPart p) i, Lz.symm (zPart p) i), ?_, ?_⟩
    · rw [mem_jointSpace, hx, hz]
      refine ⟨(Submodule.mem_map_equiv W).1 hp.1, mem_annih.2 fun w hw => ?_⟩
      have h := mem_annih.1 hp.2 (Lx w) (Submodule.mem_map_of_mem hw)
      rwa [← Lz.apply_symm_apply (zPart p), hadj] at h
    · funext i
      rw [pairMap_apply, hx, hz]
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, xPart_apply,
        zPart_apply]
  · rintro ⟨q, hq, rfl⟩
    have e1 : xPart (pairMap Lx.toLinearMap Lz.toLinearMap q) = Lx (xPart q) := rfl
    have e2 : zPart (pairMap Lx.toLinearMap Lz.toLinearMap q) = Lz (zPart q) := rfl
    rw [mem_jointSpace, e1, e2]
    refine ⟨Submodule.mem_map_of_mem hq.1, mem_annih.2 fun w hw => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hw
    rw [LinearEquiv.coe_toLinearMap, hadj]
    exact mem_annih.1 hq.2 v hv

variable [DecidableEq ι]

/-- The pairing of the blocks pairs `x` with a vector supported on block `i` through block `i`. -/
theorem piPair_single (β : X →ₗ[F2] Y →ₗ[F2] F2) (x : ι → X) (i : ι) (y : Y) :
    piPair β x (Pi.single i y) = β (x i) y := by
  rw [piPair_apply, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
    (by simp)]
  simp

theorem piPair_single_left (β : X →ₗ[F2] Y →ₗ[F2] F2) (z : ι → Y) (i : ι) (x : X) :
    piPair β (Pi.single i x) z = β x (z i) := by
  rw [piPair_apply, Finset.sum_eq_single i (fun j _ hj => by
    rw [Pi.single_eq_of_ne hj, map_zero, LinearMap.zero_apply]) (by simp)]
  simp

omit [DecidableEq ι] in
theorem piPair_nondeg_left (β : X →ₗ[F2] Y →ₗ[F2] F2) (hl : ∀ x, (∀ y, β x y = 0) → x = 0)
    (x : ι → X) (h : ∀ z, piPair β x z = 0) : x = 0 := by
  classical
  exact funext fun i => hl _ fun y => by rw [← piPair_single, h]

omit [DecidableEq ι] in
theorem piPair_nondeg_right (β : X →ₗ[F2] Y →ₗ[F2] F2) (hr : ∀ y, (∀ x, β x y = 0) → y = 0)
    (z : ι → Y) (h : ∀ x, piPair β x z = 0) : z = 0 := by
  classical
  exact funext fun i => hr _ fun x => by rw [← piPair_single_left, h]

variable [Fintype X] [Fintype Y]

/-- **The amplitude of a measurement of the blocks in the bases `bas`** (`true`: the `X` basis,
`false`: the computational basis) of the state `ψ` on the computational basis `ι → X`: the
partial Walsh transform on the blocks measured in the `X` basis, with characters
`z ↦ (-1)^{β x z}` of a pairing `β`. An outcome `y` lists, block by block, the computational
outcome in the `X` component or the `X`-basis outcome in the `Y` component; the other
component is `0`, and outcomes not of this form have amplitude `0`. -/
noncomputable def mixedAmp (β : X →ₗ[F2] Y →ₗ[F2] F2) (bas : ι → Bool) (ψ : (ι → X) → ℂ)
    (y : ι → X × Y) : ℂ :=
  open Classical in
  if selLin bas y = y then
    (((Real.sqrt ((Nat.card Y : ℝ) ^ #(univ.filter fun i => bas i = true)))⁻¹ : ℝ) : ℂ) *
      ∑ x : ι → X, if ∀ i, bas i = false → x i = (y i).1 then
        (signF2 (piPair β x (zPart y)) : ℂ) * ψ x else 0
  else 0

omit [DecidableEq ι] [Fintype X] [Fintype Y] in
theorem card_xBlocks (bas : ι → Bool) :
    Nat.card (xBlocks (Y := Y) bas) = Nat.card Y ^ #(univ.filter fun i => bas i = true) := by
  classical
  have e : xBlocks (Y := Y) bas ≃ ∀ i, {y : Y // bas i = false → y = 0} :=
    (Equiv.subtypeEquivRight fun b => mem_xBlocks).trans
      (Equiv.subtypePiEquivPi (p := fun i y => bas i = false → y = 0))
  rw [Nat.card_congr e, Nat.card_pi,
    Finset.prod_congr rfl (g := fun i => if bas i = true then Nat.card Y else 1) fun i _ => ?_,
    Finset.prod_ite, prod_const, prod_const_one, mul_one]
  cases h : bas i
  · simp only [Bool.false_eq_true, ↓reduceIte, forall_const]
    exact Nat.card_unique
  · simp only [Bool.true_eq_false, IsEmpty.forall_iff, ↓reduceIte]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)

/-- The amplitude of a real state, as a real number. -/
private noncomputable def ampR (β : X →ₗ[F2] Y →ₗ[F2] F2) (bas : ι → Bool) (φ : (ι → X) → ℝ)
    (y : ι → X × Y) : ℝ :=
  open Classical in
  if selLin bas y = y then
    (Real.sqrt ((Nat.card Y : ℝ) ^ #(univ.filter fun i => bas i = true)))⁻¹ *
      ∑ x : ι → X, if ∀ i, bas i = false → x i = (y i).1 then
        signF2 (piPair β x (zPart y)) * φ x else 0
  else 0

omit [Fintype Y] in
private theorem mixedAmp_ofReal (β : X →ₗ[F2] Y →ₗ[F2] F2) (bas : ι → Bool)
    (φ : (ι → X) → ℝ) (y : ι → X × Y) :
    mixedAmp β bas (fun x => (φ x : ℂ)) y = (ampR β bas φ y : ℂ) := by
  classical
  unfold mixedAmp ampR
  split_ifs
  · push_cast
    congr 1
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  · simp

private theorem sum_slice_sign (β : X →ₗ[F2] Y →ₗ[F2] F2) (hl : ∀ x, (∀ y, β x y = 0) → x = 0)
    (bas : ι → Bool) (x x' : ι → X) :
    (∑ y : ι → X × Y, open Classical in
      if selLin bas y = y ∧ (∀ i, bas i = false → x i = (y i).1) ∧
          (∀ i, bas i = false → x' i = (y i).1) then
        signF2 (piPair β (x + x') (zPart y)) else 0) =
      open Classical in
      if x = x' then (Nat.card Y : ℝ) ^ #(univ.filter fun i => bas i = true) else 0 := by
  classical
  set e := Equiv.arrowProdEquivProdArrow ι (fun _ => X) (fun _ => Y)
  set P : Prop := ∀ i, bas i = false → x i = x' i
  set a0 := maskT (fun i => !bas i) x
  set s : (ι → Y) → ℝ := fun b => signF2 (piPair β (x + x') b)
  have step : ∀ a b, (if selLin bas (e.symm (a, b)) = e.symm (a, b) ∧
        (∀ i, bas i = false → x i = (e.symm (a, b) i).1) ∧
        (∀ i, bas i = false → x' i = (e.symm (a, b) i).1) then
        signF2 (piPair β (x + x') (zPart (e.symm (a, b)))) else 0) =
      if a = a0 then (if P ∧ b ∈ xBlocks bas then s b else 0) else 0 := fun a b => by
    have hcond : (selLin bas (e.symm (a, b)) = e.symm (a, b) ∧
        (∀ i, bas i = false → x i = (e.symm (a, b) i).1) ∧
        (∀ i, bas i = false → x' i = (e.symm (a, b) i).1)) ↔
        (a = a0 ∧ P ∧ b ∈ xBlocks bas) := by
      rw [selLin_eq_self_iff, mem_xBlocks, funext_iff]
      change (∀ i, (bas i = true → a i = 0) ∧ (bas i = false → b i = 0)) ∧
          (∀ i, bas i = false → x i = a i) ∧ (∀ i, bas i = false → x' i = a i) ↔
        (∀ i, a i = maskT (fun i => !bas i) x i) ∧ P ∧ ∀ i, bas i = false → b i = 0
      simp only [maskT_apply, P]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun i => ?_, fun i hi => (h2 i hi).trans (h3 i hi).symm, fun i hi => (h1 i).2 hi⟩
        cases hb : bas i
        · simp only [Bool.not_false, ↓reduceIte]
          exact (h2 i hb).symm
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact (h1 i).1 hb
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun i => ⟨fun hi => by simp [h1 i, hi], h3 i⟩, fun i hi => by simp [h1 i, hi],
          fun i hi => by simp [h1 i, hi, h2 i hi]⟩
    by_cases hc : a = a0 ∧ P ∧ b ∈ xBlocks bas
    · rw [ite_eq_left (hcond.2 hc), ite_eq_left hc.1, ite_eq_left hc.2]
      rfl
    · rw [ite_eq_right (fun h => hc (hcond.1 h))]
      by_cases ha : a = a0
      · rw [ite_eq_left ha, ite_eq_right fun h => hc ⟨ha, h⟩]
      · rw [ite_eq_right ha]
  rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type,
    Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun b => step a b, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  by_cases hP : P
  · simp only [hP, true_and]
    rw [sum_signF2_mem (xBlocks (Y := Y) bas) (piPair β (x + x')), card_xBlocks, Nat.cast_pow]
    by_cases hx : x = x'
    · subst hx
      have h0 : ∀ u ∈ xBlocks (Y := Y) bas, piPair β (x + x) u = 0 := fun u _ => by
        rw [add_self_f2 x, map_zero,
          LinearMap.zero_apply]
      rw [ite_eq_left h0, ite_eq_left rfl]
    · have hn : ¬ ∀ u ∈ xBlocks (Y := Y) bas, piPair β (x + x') u = 0 := by
        intro h
        apply hx
        funext i
        cases hb : bas i
        · exact hP i hb
        · have : x i + x' i = 0 := hl _ fun y => by
            have := h (Pi.single i y) (mem_xBlocks.2 fun j hj => by
              rw [Pi.single_apply]
              split_ifs with hji
              · subst hji
                rw [hb] at hj
                exact absurd hj (by decide)
              · rfl)
            rwa [piPair_single] at this
          exact eq_of_add_eq_zero_f2 this
      rw [ite_eq_right hn, ite_eq_right hx]
  · have hx : x ≠ x' := fun h => hP fun i _ => by rw [h]
    simp [hP, hx]

/-- **The measurement in the bases `bas` preserves the norm** of a real state: the sum over the
outcomes of the squared amplitudes is the squared norm of the state. -/
private theorem sum_ampR_sq (β : X →ₗ[F2] Y →ₗ[F2] F2) (hl : ∀ x, (∀ y, β x y = 0) → x = 0)
    (bas : ι → Bool) (φ : (ι → X) → ℝ) :
    ∑ y, ampR β bas φ y ^ 2 = ∑ x, φ x ^ 2 := by
  classical
  set n := #(univ.filter fun i => bas i = true)
  set N : ℝ := (Real.sqrt ((Nat.card Y : ℝ) ^ n))⁻¹
  have hpos : (0 : ℝ) < (Nat.card Y : ℝ) ^ n := pow_pos (Nat.cast_pos.2 Nat.card_pos) _
  have hN : N ^ 2 * (Nat.card Y : ℝ) ^ n = 1 := by
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hpt : ∀ y, ampR β bas φ y ^ 2 = ∑ x, ∑ x', N ^ 2 * (φ x * φ x') *
      (if selLin bas y = y ∧ (∀ i, bas i = false → x i = (y i).1) ∧
          (∀ i, bas i = false → x' i = (y i).1) then
        signF2 (piPair β (x + x') (zPart y)) else 0) := fun y => by
    unfold ampR
    by_cases hs : selLin bas y = y
    · simp only [hs, ↓reduceIte, true_and]
      rw [mul_pow, sq (∑ _, _), sum_mul_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun x' _ => ?_
      rw [map_add, LinearMap.add_apply, signF2_add]
      split_ifs <;> first | (exfalso; tauto) | ring
    · simp [hs]
  rw [Fintype.sum_congr _ _ hpt, Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [← mul_sum]
  simp only [sum_slice_sign β hl bas x]
  rw [Finset.sum_eq_single x (fun x' _ hx' => by simp [Ne.symm hx']) (by simp)]
  simp only [↓reduceIte]
  rw [mul_assoc, mul_comm, mul_assoc, mul_comm (_ ^ n), hN, mul_one, sq]

omit [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y] in
/-- The logical CSS state as a real state. -/
private theorem cssVec_eq_ofReal (W : Submodule F2 (ι → X)) :
    cssVec W = fun x => (((open Classical in
      if x ∈ W then 1 / Real.sqrt (Nat.card W) else 0 : ℝ)) : ℂ) := by
  classical
  funext x
  unfold cssVec
  split_ifs <;> simp

omit [DecidableEq ι] [Fintype X] [Fintype Y] in
/-- **The projection of the annihilator**: for a pairing nondegenerate on both sides, the
`Y` components on the blocks `bas i = true` of the annihilator of `W` are the vectors on those
blocks pairing to `0` with the elements of `W` vanishing on the other blocks. -/
private theorem exists_annih_of_annih_ker [Finite X] [Finite Y] (β : X →ₗ[F2] Y →ₗ[F2] F2)
    (hl : ∀ x, (∀ y, β x y = 0) → x = 0) (hr : ∀ y, (∀ x, β x y = 0) → y = 0) (bas : ι → Bool)
    (W : Submodule F2 (ι → X)) (b : ι → Y) (hb : ∀ i, bas i = false → b i = 0)
    (h : ∀ u ∈ W, maskT (fun i => !bas i) u = 0 → piPair β u b = 0) :
    ∃ z ∈ annih (piPair β) W, maskT bas z = b := by
  have hl' := piPair_nondeg_left (ι := ι) β hl
  have hr' := piPair_nondeg_right (ι := ι) β hr
  set U := (annih (piPair β) W).map (maskT bas)
  have hU := annih_flip_annih (piPair β (ι := ι)).flip (fun y hy => hr' y fun x => hy x)
    (fun x hx => hl' x fun y => hx y) U
  rw [LinearMap.flip_flip] at hU
  have hbm : maskT bas b = b := funext fun i => by
    rw [maskT_apply]
    cases hi : bas i
    · exact (hb i hi).symm
    · rfl
  suffices hbU : b ∈ U from hbU
  rw [← hU]
  intro x hx
  have hmW : maskT bas x ∈ W := by
    rw [← annih_flip_annih (piPair β) (fun x hx => hl' x hx) (fun y hy => hr' y hy) W]
    intro z hz
    rw [LinearMap.flip_apply, piPair_maskT]
    exact hx _ ⟨z, hz, rfl⟩
  have h0 : maskT (fun i => !bas i) (maskT bas x) = 0 := funext fun i => by
    simp only [maskT_apply, Pi.zero_apply]
    cases bas i <;> rfl
  rw [← hbm, ← piPair_maskT]
  exact h _ hmW h0

omit [Fintype Y] in
/-- **The Born law of a logical CSS state measured with the blocks `bas i = true` in the `X`
basis** (Gottesman `arXiv:1310.2984v3`, Section 7, line 519: logical measurements at the end of
the computation). Let `β` pair the computational outcomes `X` of one block with its `X`-basis
outcomes `Y`, nondegenerate on both sides. Then the outcome law of the logical CSS state `|W⟩` is
uniform on the read-outs `selLin bas` of the phase-space description `jointSpace β W`: the
computational outcomes of the blocks read in the computational basis and the `X`-basis outcomes
of the others are those of one pair `(x, z)` with `x ∈ W` and `z` in the annihilator of `W`. The
two kinds of outcome are independent, but each is jointly distributed over all the blocks: on an
encoded Bell pair the two `X`-basis outcomes agree. -/
theorem norm_mixedAmp_cssVec_sq [Finite Y] (β : X →ₗ[F2] Y →ₗ[F2] F2)
    (hl : ∀ x, (∀ y, β x y = 0) → x = 0) (hr : ∀ y, (∀ x, β x y = 0) → y = 0) (bas : ι → Bool)
    (W : Submodule F2 (ι → X)) :
    (fun y => ‖mixedAmp β bas (cssVec W) y‖ ^ 2) =
      unifOn ((jointSpace β W).map (selLin bas)) := by
  classical
  have := Fintype.ofFinite Y
  set S := (jointSpace β W).map (selLin bas)
  set W0 : Submodule F2 (ι → X) := W ⊓ LinearMap.ker (maskT fun i => !bas i)
  set n := #(univ.filter fun i => bas i = true)
  set N : ℝ := (Real.sqrt ((Nat.card Y : ℝ) ^ n))⁻¹
  set φ : (ι → X) → ℝ := fun x => if x ∈ W then 1 / Real.sqrt (Nat.card W) else 0
  set c : ℝ := N ^ 2 * (1 / Real.sqrt (Nat.card W)) ^ 2 * (Nat.card W0 : ℝ) ^ 2
  have hψ : cssVec W = fun x => (φ x : ℂ) := cssVec_eq_ofReal W
  have hnorm : ∀ y, ‖mixedAmp β bas (cssVec W) y‖ ^ 2 = ampR β bas φ y ^ 2 := fun y => by
    rw [hψ, mixedAmp_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- The amplitude on an outcome.
  have hform : ∀ y, ampR β bas φ y ^ 2 = if y ∈ S then c else 0 := fun y => by
    unfold ampR
    by_cases hs : selLin bas y = y
    · rw [ite_eq_left hs]
      have hsl := (selLin_eq_self_iff bas y).1 hs
      have hsum : (∑ x : ι → X, if ∀ i, bas i = false → x i = (y i).1 then
            signF2 (piPair β x (zPart y)) * φ x else 0) =
          1 / Real.sqrt (Nat.card W) * ∑ x : ι → X,
            if x ∈ W ∧ ∀ i, bas i = false → x i = (y i).1 then
              signF2 (piPair β x (zPart y)) else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [φ]
        split_ifs <;> first | (exfalso; tauto) | ring
      rw [hsum]
      by_cases hw : ∃ w ∈ W, ∀ i, bas i = false → w i = (y i).1
      · obtain ⟨w, hwW, hwy⟩ := hw
        -- Translate by `w`.
        have htr : (∑ x : ι → X, if x ∈ W ∧ ∀ i, bas i = false → x i = (y i).1 then
              signF2 (piPair β x (zPart y)) else 0) =
            signF2 (piPair β w (zPart y)) *
              ∑ u : ι → X, if u ∈ W0 then signF2 (piPair β u (zPart y)) else 0 := by
          rw [mul_sum, ← Fintype.sum_equiv (Equiv.addLeft w) _ _ fun _ => rfl]
          refine sum_congr rfl fun u _ => ?_
          have hc : (w + u ∈ W ∧ ∀ i, bas i = false → (w + u) i = (y i).1) ↔ u ∈ W0 := by
            rw [W.add_mem_iff_right hwW, Submodule.mem_inf]
            refine and_congr Iff.rfl ?_
            rw [LinearMap.mem_ker, funext_iff]
            refine forall_congr' fun i => ?_
            rw [maskT_apply, Pi.add_apply, Pi.zero_apply]
            cases hi : bas i
            · simp [← hwy i hi]
            · simp
          simp only [Equiv.coe_addLeft]
          rw [map_add, LinearMap.add_apply, signF2_add]
          simp only [hc]
          split_ifs <;> simp
        have hW0 := sum_signF2_mem W0 ((piPair β).flip (zPart y))
        simp only [LinearMap.flip_apply] at hW0
        rw [htr, hW0]
        -- Membership in `S`.
        have hmem : y ∈ S ↔ ∀ u ∈ W0, piPair β u (zPart y) = 0 := by
          constructor
          · rintro ⟨p, hp, rfl⟩ u hu
            have hz : zPart (selLin bas p) = maskT bas (zPart p) := funext fun i => by
              simp only [zPart_apply, selLin_apply, selPair, maskT_apply]
              cases bas i <;> rfl
            have hu' : maskT bas u = u := funext fun i => by
              have := congrFun (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hu).2) i
              simp only [maskT_apply, Pi.zero_apply] at this ⊢
              cases hi : bas i
              · rw [hi] at this
                exact this.symm
              · rfl
            rw [hz, ← piPair_maskT, hu']
            exact hp.2 u (Submodule.mem_inf.1 hu).1
          · intro h
            obtain ⟨z, hz, hzb⟩ := exists_annih_of_annih_ker β hl hr bas W (zPart y)
              (fun i hi => (hsl i).2 hi) fun u hu hu0 => h u ⟨hu, hu0⟩
            refine ⟨fun i => (w i, z i), ⟨hwW, hz⟩, funext fun i => ?_⟩
            have hzi := congrFun hzb i
            simp only [maskT_apply, zPart_apply] at hzi
            rw [selLin_apply, selPair, Prod.ext_iff]
            cases hi : bas i
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨hwy i hi, ((hsl i).2 hi).symm⟩
            · simp only [↓reduceIte]
              rw [hi] at hzi
              exact ⟨((hsl i).1 hi).symm, hzi⟩
        by_cases h0 : ∀ u ∈ W0, piPair β u (zPart y) = 0
        · simp only [eq_true h0, eq_true (hmem.2 h0), ↓reduceIte]
          have hsg : signF2 (piPair β w (zPart y)) ^ 2 = 1 := by
            unfold signF2
            split_ifs <;> norm_num
          calc (N * (1 / Real.sqrt (Nat.card W) *
                (signF2 (piPair β w (zPart y)) * (Nat.card W0 : ℝ)))) ^ 2 =
              c * signF2 (piPair β w (zPart y)) ^ 2 := by ring
            _ = c := by rw [hsg, mul_one]
        · simp only [eq_false h0, eq_false fun h => h0 (hmem.1 h), ↓reduceIte]
          ring
      · have h0 : (∑ x : ι → X, if x ∈ W ∧ ∀ i, bas i = false → x i = (y i).1 then
              signF2 (piPair β x (zPart y)) else 0) = 0 :=
          sum_eq_zero fun x _ => ite_eq_right fun h => hw ⟨x, h.1, h.2⟩
        have hyS : y ∉ S := by
          rintro ⟨p, hp, rfl⟩
          refine hw ⟨xPart p, hp.1, fun i hi => ?_⟩
          simp [xPart_apply, selLin_apply, selPair, hi]
        rw [h0, ite_eq_right hyS]
        ring
    · rw [ite_eq_right hs, ite_eq_right fun h => hs (selLin_eq_self_of_mem_map h)]
      ring
  -- The total mass is one.
  have hsum : ∑ y, ampR β bas φ y ^ 2 = 1 := by
    rw [sum_ampR_sq β hl bas φ]
    have := (isProbDist_unifOn W).sum_eq_one
    rw [← born_cssVec, hψ] at this
    simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using this
  rw [Fintype.sum_congr _ _ hform, sum_ite_mem] at hsum
  funext y
  rw [hnorm, hform]
  unfold unifOn
  split_ifs
  · have hS : (Nat.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (natCard_submodule_pos _).ne'
    field_simp
    linarith
  · rfl

/-- **A logical CNOT circuit sends a logical CSS state to a logical CSS state**: the basis
permutation of an invertible linear map `M` sends `|W⟩` to `|M W⟩`. -/
theorem permVec_cssVec {Z : Type*} [AddCommGroup Z] [Module F2 Z] (M : Z ≃ₗ[F2] Z)
    (W : Submodule F2 Z) : permVec M (cssVec W) = cssVec (W.map M.toLinearMap) := by
  classical
  funext y
  have hc : Nat.card (W.map M.toLinearMap) = Nat.card W :=
    (Nat.card_congr (Submodule.equivMapOfInjective _ M.injective W).toEquiv).symm
  have hm : M.symm y ∈ W ↔ y ∈ W.map M.toLinearMap := by
    rw [Submodule.mem_map_equiv]
  unfold permVec cssVec
  rw [hc]
  split_ifs <;> simp_all

omit [Fintype Y] in
/-- **The Born law of a logical CNOT circuit applied to a logical CSS state, measured with the
blocks `bas i = true` in the `X` basis**: the uniform law on the read-outs of the phase-space
description of `M W`. -/
theorem norm_mixedAmp_permVec_cssVec_sq [Finite Y] (β : X →ₗ[F2] Y →ₗ[F2] F2)
    (hl : ∀ x, (∀ y, β x y = 0) → x = 0) (hr : ∀ y, (∀ x, β x y = 0) → y = 0) (bas : ι → Bool)
    (M : (ι → X) ≃ₗ[F2] (ι → X)) (W : Submodule F2 (ι → X)) :
    (fun y => ‖mixedAmp β bas (permVec M (cssVec W)) y‖ ^ 2) =
      unifOn ((jointSpace β (W.map M.toLinearMap)).map (selLin bas)) := by
  rw [permVec_cssVec, norm_mixedAmp_cssVec_sq β hl hr]

end Mixed

end LogicalCSS
