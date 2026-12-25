/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.EastinKnill
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# One-parameter subgroups of closed subgroups of `U(d)`

This file proves the part of Cartan's closed-subgroup theorem needed for universality arguments
(Gottesman, Theorem 6.9): a subgroup `K` of the unitary group `U(d)` that contains the global
phases and has infinitely many elements modulo phases has a nonzero traceless skew-Hermitian
tangent direction, and the set of all directions `X` with `exp(tX)` in the closure of `K` for
every `t` is a real vector space, stable under conjugation by the closure of `K`.

1. **Tangent vectors give one-parameter subgroups** (`exists_mem_exp_of_tangent`). If `u_k ∈ K`,
   `ε_k → 0⁺` and `(u_k - 1) / ε_k → B`, then `exp(tB) = lim u_k ^ ⌊t / ε_k⌋` lies in `K` when
   `K` is closed (`UnitaryTangent.exp_smul_mem_of_tangent`).

2. **The Lie algebra** (`lieAlgebra`). The set of skew-Hermitian `X` with `exp(tX)` in the
   closure of `K` for all real `t` is a real subspace of the matrices: closure under sums is the
   Lie–Trotter product formula, obtained from step 1 applied to `exp(εX) exp(εY)`, whose
   difference quotient tends to `X + Y`. It is stable under conjugation by the closure of `K`
   (`conj_mem_lieAlgebra`).

3. **Infinitely many elements modulo phases** (`exists_mem_lieAlgebra_of_not_finiteModPhases`).
   Let `K` contain all phases. If every traceless element of `lieAlgebra K` is zero, then every
   `B ∈ lieAlgebra K` equals its scalar part `(tr B / d) • 1`, which also lies in `lieAlgebra K`.
   So the closure of `K`, a compact group, is finite modulo its closed subgroup of scalar matrices
   (`UnitaryTangent.finite_quotient_of_exp_mem`), and `K` is finite modulo phases.

4. **Elements of infinite order** (`not_finiteModPhases_of_pow`): a subgroup containing a unitary
   none of whose positive powers is scalar has infinitely many elements modulo phases;
   conversely `U(d)` itself is not finite modulo phases when `d ≥ 2`
   (`not_finiteModPhases_univ`), and finiteness modulo phases passes to the closure
   (`FiniteModPhases.closure`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.5 (Theorem 6.9, whose proof the book defers); the closed-subgroup argument is
E. Cartan's theorem (see e.g. B. Hall, *Lie Groups, Lie Algebras, and Representations*,
Theorem 3.20 and Section 2.4 for the Lie product formula).

## Main definitions

* `ClosedSubgroupTangent.FiniteModPhases S`: `S` is covered by finitely many phase classes
  `{c • h}`.
* `ClosedSubgroupTangent.lieAlgebra K`: the real Lie algebra of the closure of `K`.

## Main statements

* `ClosedSubgroupTangent.exists_mem_exp_of_tangent`: tangent vectors exponentiate into closed
  subgroups.
* `ClosedSubgroupTangent.conj_mem_lieAlgebra`: conjugation invariance.
* `ClosedSubgroupTangent.exists_mem_lieAlgebra_of_not_finiteModPhases`: a subgroup with
  infinitely many phase classes has a nonzero traceless element in its Lie algebra.
* `ClosedSubgroupTangent.not_finiteModPhases_of_pow`,
  `ClosedSubgroupTangent.not_finiteModPhases_univ`, `ClosedSubgroupTangent.FiniteModPhases.closure`.
-/

open Filter Matrix Topology
open scoped Matrix

namespace ClosedSubgroupTangent

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem conjTranspose_mul_self' {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Uᴴ * U = 1 :=
  Unitary.star_mul_self_of_mem hU

theorem mul_conjTranspose_self' {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    U * Uᴴ = 1 :=
  Unitary.mul_star_self_of_mem hU

/-- The inverse in the unitary group is the conjugate transpose. -/
theorem coe_inv' (g : Matrix.unitaryGroup n ℂ) :
    ((g⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = (g : Matrix n n ℂ)ᴴ :=
  rfl

/-! ### Tangent vectors and the Lie algebra -/

open scoped Matrix.Norms.L2Operator in
/-- **Tangent vectors exponentiate into closed subgroups.** If `K ≤ U(d)` is closed, `u_k ∈ K`,
`ε_k → 0⁺` and `(u_k - 1) / ε_k → B`, then `exp(tB) ∈ K` for every real `t`. -/
theorem exists_mem_exp_of_tangent {K : Subgroup (Matrix.unitaryGroup n ℂ)}
    (hK : IsClosed (K : Set (Matrix.unitaryGroup n ℂ))) {u : ℕ → Matrix.unitaryGroup n ℂ}
    (hu : ∀ k, u k ∈ K) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0))
    {B : Matrix n n ℂ}
    (hB : Tendsto (fun k ↦ (ε k)⁻¹ • ((u k : Matrix n n ℂ) - 1)) atTop (𝓝 B)) (t : ℝ) :
    ∃ g ∈ K, (g : Matrix n n ℂ) = NormedSpace.exp (t • B) := by
  have _ : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ _
  have _ := EastinKnill.compactSpace_unitaryGroup n
  exact UnitaryTangent.exp_smul_mem_of_tangent
    (S := K.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype)
    (hK.isCompact.image continuous_subtypeVal).isClosed
    (by rintro _ ⟨g, -, rfl⟩; exact g.property)
    (by rintro _ ⟨g, hg, rfl⟩; exact ⟨g⁻¹, K.inv_mem hg, rfl⟩)
    (fun k ↦ ⟨u k, hu k, rfl⟩) hε hε0 hB t

open scoped Matrix.Norms.L2Operator in
/-- The real Lie algebra of the closure of a subgroup `K ≤ U(d)`: the skew-Hermitian matrices
`X` with `exp(tX)` in the closure of `K` for every real `t`. Closure under addition is the
Lie–Trotter product formula. -/
noncomputable def lieAlgebra (K : Subgroup (Matrix.unitaryGroup n ℂ)) :
    Submodule ℝ (Matrix n n ℂ) where
  carrier := {X | Xᴴ = -X ∧ ∀ t : ℝ, ∃ g ∈ K.topologicalClosure,
    (g : Matrix n n ℂ) = NormedSpace.exp (t • X)}
  zero_mem' := ⟨by simp, fun t ↦ ⟨1, one_mem _, by simp [NormedSpace.exp_zero]⟩⟩
  add_mem' := by
    rintro X Y ⟨hXs, hX⟩ ⟨hYs, hY⟩
    have hs : (X + Y)ᴴ = -(X + Y) := by rw [Matrix.conjTranspose_add, hXs, hYs, neg_add]
    refine ⟨hs, fun t ↦ ?_⟩
    choose gX hgX hgXe using hX
    choose gY hgY hgYe using hY
    set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with hεdef
    have hε : ∀ k, 0 < ε k := fun k ↦ by positivity
    have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine exists_mem_exp_of_tangent K.isClosed_topologicalClosure
      (u := fun k ↦ gX (ε k) * gY (ε k)) (fun k ↦ mul_mem (hgX _) (hgY _)) hε hε0 ?_ t
    have _ : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ _
    have h := (UnitaryTangent.hasDerivAt_exp_smul_zero X).mul
      (UnitaryTangent.hasDerivAt_exp_smul_zero Y)
    simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul] at h
    refine (UnitaryTangent.tendsto_sub_one_of_hasDerivAt h (by simp [NormedSpace.exp_zero])
      hε hε0).congr fun k ↦ ?_
    rw [Submonoid.coe_mul, hgXe, hgYe]
    rfl
  smul_mem' := by
    rintro c X ⟨hXs, hX⟩
    refine ⟨by rw [Matrix.conjTranspose_smul, star_trivial, hXs, smul_neg], fun t ↦ ?_⟩
    obtain ⟨g, hg, hge⟩ := hX (t * c)
    exact ⟨g, hg, by rw [hge, smul_smul]⟩

theorem mem_lieAlgebra_iff {K : Subgroup (Matrix.unitaryGroup n ℂ)} {X : Matrix n n ℂ} :
    X ∈ lieAlgebra K ↔ Xᴴ = -X ∧ ∀ t : ℝ, ∃ g ∈ K.topologicalClosure,
      (g : Matrix n n ℂ) = NormedSpace.exp (t • X) :=
  Iff.rfl

/-- A unitary matrix is a unit of the matrix ring. -/
theorem isUnit_coe (g : Matrix.unitaryGroup n ℂ) : IsUnit (g : Matrix n n ℂ) :=
  ⟨⟨g, (g : Matrix n n ℂ)ᴴ, mul_conjTranspose_self' g.property,
    conjTranspose_mul_self' g.property⟩, rfl⟩

/-- `exp(g X g†) = g exp(X) g†` for a unitary `g`. -/
theorem exp_conj_unitary (g : Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    NormedSpace.exp ((g : Matrix n n ℂ) * X * (g : Matrix n n ℂ)ᴴ) =
      (g : Matrix n n ℂ) * NormedSpace.exp X * (g : Matrix n n ℂ)ᴴ := by
  have hinv : (g : Matrix n n ℂ)⁻¹ = (g : Matrix n n ℂ)ᴴ :=
    Matrix.inv_eq_left_inv (conjTranspose_mul_self' g.property)
  rw [← hinv]
  exact Matrix.exp_conj _ X (isUnit_coe g)

/-- **Conjugation invariance**: the Lie algebra of `K` is stable under conjugation by the
closure of `K`. -/
theorem conj_mem_lieAlgebra {K : Subgroup (Matrix.unitaryGroup n ℂ)}
    {g : Matrix.unitaryGroup n ℂ} (hg : g ∈ K.topologicalClosure) {X : Matrix n n ℂ}
    (hX : X ∈ lieAlgebra K) :
    (g : Matrix n n ℂ) * X * (g : Matrix n n ℂ)ᴴ ∈ lieAlgebra K := by
  obtain ⟨hXs, hX⟩ := hX
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hXs]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · obtain ⟨h, hh, hhe⟩ := hX t
    refine ⟨g * h * g⁻¹, mul_mem (mul_mem hg hh) (inv_mem hg), ?_⟩
    rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_inv', hhe, ← exp_conj_unitary, Matrix.mul_smul,
      Matrix.smul_mul]

/-! ### Finiteness modulo phases -/

/-- A set of unitaries is **finite modulo phases** if finitely many unitaries `h` cover it by
their phase classes `{c • h}`. A group is finite modulo phases exactly when its image in the
projective unitary group is finite. -/
def FiniteModPhases (S : Set (Matrix.unitaryGroup n ℂ)) : Prop :=
  ∃ F : Finset (Matrix.unitaryGroup n ℂ), ∀ g ∈ S, ∃ h ∈ F, ∃ c : ℂ,
    (g : Matrix n n ℂ) = c • (h : Matrix n n ℂ)

/-- The phase class of a unitary `h`, as a closed set: `W = c • h` exactly when `W h†` is a
scalar matrix. -/
theorem isClosed_phaseClass [Nonempty n] (h : Matrix.unitaryGroup n ℂ) :
    IsClosed {W : Matrix.unitaryGroup n ℂ |
      ∃ c : ℂ, (W : Matrix n n ℂ) = c • (h : Matrix n n ℂ)} := by
  obtain ⟨a⟩ := ‹Nonempty n›
  have hset : {W : Matrix.unitaryGroup n ℂ | ∃ c : ℂ,
      (W : Matrix n n ℂ) = c • (h : Matrix n n ℂ)} =
      ⋂ i, ⋂ j, {W : Matrix.unitaryGroup n ℂ |
        ((W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ) i j =
          if i = j then ((W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ) a a else 0} := by
    ext W
    simp only [Set.mem_iInter]
    constructor
    · rintro ⟨c, hc⟩ i j
      change _ = _
      rw [hc, Matrix.smul_mul, mul_conjTranspose_self' h.property]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro hW
      refine ⟨((W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ) a a, ?_⟩
      have hW' : ∀ i j, ((W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ) i j =
          if i = j then ((W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ) a a else 0 := hW
      generalize ((W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ) a a = m at hW' ⊢
      have hsc : (W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ = m • 1 := by
        ext i j
        rw [hW' i j, Matrix.smul_apply, Matrix.one_apply]
        split_ifs <;> simp
      calc (W : Matrix n n ℂ) = (W : Matrix n n ℂ) * ((h : Matrix n n ℂ)ᴴ * h) := by
            rw [conjTranspose_mul_self' h.property, Matrix.mul_one]
        _ = ((W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ) * h := (Matrix.mul_assoc _ _ _).symm
        _ = _ := by rw [hsc, Matrix.smul_mul, Matrix.one_mul]
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ ?_
  · have hc : Continuous fun W : Matrix.unitaryGroup n ℂ ↦
        (W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ :=
      continuous_subtypeVal.matrix_mul continuous_const
    exact (continuous_apply j).comp ((continuous_apply i).comp hc)
  · split_ifs
    · have hc : Continuous fun W : Matrix.unitaryGroup n ℂ ↦
          (W : Matrix n n ℂ) * (h : Matrix n n ℂ)ᴴ :=
        continuous_subtypeVal.matrix_mul continuous_const
      exact (continuous_apply a).comp ((continuous_apply a).comp hc)
    · exact continuous_const

/-- Finiteness modulo phases passes to the closure. -/
theorem FiniteModPhases.closure [Nonempty n] {S : Set (Matrix.unitaryGroup n ℂ)}
    (hS : FiniteModPhases S) : FiniteModPhases (closure S) := by
  obtain ⟨F, hF⟩ := hS
  refine ⟨F, fun g hg ↦ ?_⟩
  have hclosed : IsClosed (⋃ h ∈ F, {W : Matrix.unitaryGroup n ℂ | ∃ c : ℂ,
      (W : Matrix n n ℂ) = c • (h : Matrix n n ℂ)}) :=
    F.finite_toSet.isClosed_biUnion fun h _ ↦ isClosed_phaseClass h
  have hsub : S ⊆ ⋃ h ∈ F, {W : Matrix.unitaryGroup n ℂ | ∃ c : ℂ,
      (W : Matrix n n ℂ) = c • (h : Matrix n n ℂ)} := fun W hW ↦ by
    obtain ⟨h, hh, c, hc⟩ := hF W hW
    exact Set.mem_biUnion hh ⟨c, hc⟩
  have hg' := closure_minimal hsub hclosed hg
  obtain ⟨h, hh, c, hc⟩ := Set.mem_iUnion₂.mp hg'
  exact ⟨h, hh, c, hc⟩

/-- A unitary `U` none of whose positive powers is a scalar matrix has infinitely many powers
modulo phases. -/
theorem not_finiteModPhases_of_pow [Nonempty n] {S : Set (Matrix.unitaryGroup n ℂ)}
    {U : Matrix.unitaryGroup n ℂ} (hU : ∀ k : ℕ, U ^ k ∈ S)
    (hpow : ∀ m : ℕ, 0 < m → ∀ c : ℂ, ((U ^ m : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) ≠ c • 1) :
    ¬ FiniteModPhases S := by
  rintro ⟨F, hF⟩
  choose f hfF c hc using fun k : ℕ ↦ hF (U ^ k) (hU k)
  let f' : ℕ → F := fun k ↦ ⟨f k, hfF k⟩
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite f'
  have hfeq : f a = f b := congrArg Subtype.val heq
  -- `c k ≠ 0` since `U ^ k` is invertible.
  have hc0 : ∀ k, c k ≠ 0 := fun k h0 ↦ by
    have h1 := hc k
    rw [h0, zero_smul] at h1
    have h2 := conjTranspose_mul_self' (U ^ k).property
    rw [h1, Matrix.conjTranspose_zero, Matrix.zero_mul] at h2
    exact zero_ne_one h2
  -- Both are phase multiples of the same unitary.
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm hfeq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  have hsplit : U ^ b = U ^ (b - a) * U ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hlt.le]
  apply hpow (b - a) (Nat.sub_pos_of_lt hlt) (c b / c a)
  have hb : ((U ^ b : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
      (c b / c a) • ((U ^ a : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
    rw [hc b, hc a, ← hfeq, smul_smul, div_mul_cancel₀ _ (hc0 a)]
  have hsplit' : ((U ^ b : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
      ((U ^ (b - a) : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
        ((U ^ a : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
    rw [hsplit, Submonoid.coe_mul]
  have hUa := mul_conjTranspose_self' (U ^ a).property
  calc ((U ^ (b - a) : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)
      = ((U ^ (b - a) : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (((U ^ a : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
            ((U ^ a : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ) := by
        rw [hUa, Matrix.mul_one]
    _ = ((U ^ b : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          ((U ^ a : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ := by
        rw [hsplit', Matrix.mul_assoc]
    _ = (c b / c a) • 1 := by rw [hb, Matrix.smul_mul, hUa]

/-- The diagonal unitary with phase `e^{iθ}` on the basis state `a` and `1` elsewhere. -/
noncomputable def phaseAt (a : n) (θ : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal fun i ↦ if i = a then Complex.exp (θ * Complex.I) else 1

theorem phaseAt_mem_unitaryGroup (a : n) (θ : ℝ) :
    phaseAt a θ ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, phaseAt, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [Pi.star_apply]
  by_cases h : i = a
  · simp only [h, ↓reduceIte]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    simp
  · simp [h]

/-- **`U(d)` is not finite modulo phases** for `d ≥ 2`: the phase gates `phaseAt a (1/(k+1))`
are pairwise inequivalent. -/
theorem not_finiteModPhases_univ {a b : n} (hab : a ≠ b) :
    ¬ FiniteModPhases (Set.univ : Set (Matrix.unitaryGroup n ℂ)) := by
  rintro ⟨F, hF⟩
  let D : ℕ → Matrix.unitaryGroup n ℂ := fun k ↦
    ⟨phaseAt a (1 / ((k : ℝ) + 1)), phaseAt_mem_unitaryGroup a _⟩
  choose f hfF c hc using fun k : ℕ ↦ hF (D k) (Set.mem_univ _)
  let f' : ℕ → F := fun k ↦ ⟨f k, hfF k⟩
  obtain ⟨k, l, hkl, heq⟩ := Finite.exists_ne_map_eq_of_infinite f'
  have hfeq : f k = f l := congrArg Subtype.val heq
  have hk := hc k
  have hl := hc l
  -- The entry at `b` gives `c k (f k) b b = 1 = c l (f l) b b`.
  have hb_k := congrFun (congrFun hk b) b
  have hb_l := congrFun (congrFun hl b) b
  have ha_k := congrFun (congrFun hk a) a
  have ha_l := congrFun (congrFun hl a) a
  simp only [D, phaseAt, Matrix.diagonal_apply_eq, hab.symm, ↓reduceIte,
    Matrix.smul_apply, smul_eq_mul] at hb_k hb_l ha_k ha_l
  rw [hfeq] at hb_k ha_k
  -- `c k = c l` from the `b` entries.
  have hfb : (f l : Matrix n n ℂ) b b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hb_l; simp at hb_l
  have hckl : c k = c l := mul_right_cancel₀ hfb (hb_k.symm.trans hb_l)
  have hexp : Complex.exp (((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((1 / ((l : ℝ) + 1) : ℝ) : ℂ) * Complex.I) := by
    rw [ha_k, ha_l, hckl]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
    mul_zero, add_zero, mul_one, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, zero_mul, sub_zero, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im]
    at him
  have hk1 : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have hl1 : 0 < 1 / ((l : ℝ) + 1) := by positivity
  have hk2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hl2 : 1 / ((l : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hm0 : m = 0 := by
    by_contra hm0
    have hpi := Real.two_le_pi
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hpos
      nlinarith
  rw [hm0] at him
  simp only [Int.cast_zero, zero_mul, add_zero] at him
  have hkl' : (k : ℝ) = l := by
    have := him
    field_simp at this
    linarith
  exact hkl (by exact_mod_cast hkl')

/-! ### Infinitely many phase classes give a nonzero Lie algebra -/

open scoped Matrix.Norms.L2Operator in
/-- **A subgroup with infinitely many phase classes has a nonzero Lie algebra.** If `K ≤ U(d)`
contains all scalar unitaries and is not finite modulo phases, there is a nonzero traceless
skew-Hermitian `X` with `exp(tX)` in the closure of `K` for every real `t`. Otherwise every `B` in
the Lie algebra equals its scalar part `(tr B / d) • 1`, so the closure of `K` is finite modulo
its scalar matrices. -/
theorem exists_mem_lieAlgebra_of_not_finiteModPhases [Nonempty n]
    {K : Subgroup (Matrix.unitaryGroup n ℂ)}
    (hphase : ∀ g : Matrix.unitaryGroup n ℂ, (∃ c : ℂ, (g : Matrix n n ℂ) = c • 1) → g ∈ K)
    (hK : ¬ FiniteModPhases (K : Set (Matrix.unitaryGroup n ℂ))) :
    ∃ X ∈ lieAlgebra K, X ≠ 0 ∧ X.trace = 0 := by
  by_contra! hno
  have _ : ProperSpace (Matrix n n ℂ) := FiniteDimensional.proper ℂ (Matrix n n ℂ)
  have _ := EastinKnill.compactSpace_unitaryGroup n
  have _ : CompactSpace K.topologicalClosure :=
    isCompact_iff_compactSpace.mp K.isClosed_topologicalClosure.isCompact
  -- The exponential of a scalar matrix is scalar.
  have hexp : ∀ (c : ℂ) (t : ℝ), NormedSpace.exp (t • c • (1 : Matrix n n ℂ)) =
      NormedSpace.exp (t • c) • (1 : Matrix n n ℂ) := fun c t ↦ by
    rw [← smul_assoc, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      NormedSpace.algebraMap_exp_comm]
  let N : Subgroup K.topologicalClosure :=
    { carrier := {g | ∃ c : ℂ, (g.val : Matrix n n ℂ) = c • 1}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro g h ⟨c, hc⟩ ⟨d, hd⟩
        exact ⟨d * c, by simp [hc, hd, smul_smul]⟩
      inv_mem' := by
        rintro g ⟨c, hc⟩
        exact ⟨star c, by simp [hc]⟩ }
  have hN : IsClosed (N : Set K.topologicalClosure) :=
    (isClosed_phaseClass (1 : Matrix.unitaryGroup n ℂ)).preimage continuous_subtypeVal
  have hfin : Finite (K.topologicalClosure ⧸ N) := by
    refine UnitaryTangent.finite_quotient_of_exp_mem
      (ρ := (Matrix.unitaryGroup n ℂ).subtype.comp K.topologicalClosure.subtype)
      (continuous_subtypeVal.comp continuous_subtypeVal) (fun g ↦ g.val.property) hN
      fun B γ hB hγ t ↦ ?_
    have hBK : B ∈ lieAlgebra K := ⟨hB, fun t ↦ ⟨(γ t).val, (γ t).property, hγ t⟩⟩
    let c : ℂ := B.trace / Fintype.card n
    have hc : star c = -c := by
      rw [star_div₀, star_natCast, ← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose,
        hB, Matrix.trace_neg, neg_div]
    have hcs : (c • (1 : Matrix n n ℂ))ᴴ = -(c • 1) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hc, neg_smul]
    have hcK : c • 1 ∈ lieAlgebra K := ⟨hcs, fun t ↦
      ⟨⟨_, EastinKnill.exp_smul_mem_unitaryGroup hcs t⟩,
        K.le_topologicalClosure (hphase _ ⟨_, hexp c t⟩), rfl⟩⟩
    have hBc : B = c • 1 := by
      by_contra hne
      refine hno _ (sub_mem hBK hcK) (sub_ne_zero.mpr hne) ?_
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]
    exact ⟨_, (hγ t).trans (hBc ▸ hexp c t)⟩
  have _ := Fintype.ofFinite (K.topologicalClosure ⧸ N)
  refine hK ⟨Finset.univ.image fun q : K.topologicalClosure ⧸ N ↦ q.out.val, fun g hg ↦ ?_⟩
  let q : K.topologicalClosure ⧸ N := (⟨g, K.le_topologicalClosure hg⟩ : K.topologicalClosure)
  obtain ⟨c, hc⟩ : q.out⁻¹ * ⟨g, K.le_topologicalClosure hg⟩ ∈ N :=
    QuotientGroup.eq.mp q.out_eq'
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ q), c, ?_⟩
  rw [← mul_one (q.out.val : Matrix n n ℂ), ← mul_smul_comm, ← hc, ← Submonoid.coe_mul,
    ← Subgroup.coe_mul, mul_inv_cancel_left]

end ClosedSubgroupTangent
