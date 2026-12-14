/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity
import FTQCLean.Quantum.Channel.ErrorModels
import QICLean.Channel.KrausMap.KrausFamilyProd

/-!
# No-cloning bounds on the quantum capacity

The no-cloning theorem (Gottesman, Theorem 2.1; `no_cloning`) has a quantitative form that
bounds channel capacities. If a channel `Ω` sends a system `k` of dimension `M` into two
systems `B₁ ⊗ B₂`, and decoders `D₁`, `D₂` try to recover the input from each of them, then
the two entanglement fidelities obey

  `F_e(D₁ ∘ tr₂ ∘ Ω) + F_e(D₂ ∘ tr₁ ∘ Ω) ≤ 1 + 1/M`

(`entFidelity_add_entFidelity_le`). The bound is optimal: the universal symmetric cloner
reaches `F_e = (M + 1)/(2M)` on each side. The proof is elementary. With the Kraus vectors
`v_j(b₁, b₂, x)` of `(D₁ ⊗ D₂) ∘ Ω`, the two fidelities are `∑_{j,c} |∑_x v_j(x, c, x)|²` and
`∑_{j,c} |∑_x v_j(c, x, x)|²` over `M²`; the two inner sums share only the term
`v_j(c, c, c)`, and a weighted Cauchy–Schwarz inequality bounds their squares by `M + 1` times
the total weight `∑ |v_j|² = M`.

A channel `N` has a **symmetric extension** if some channel `Γ : α → β ⊗ β` has both
marginals equal to `N`. Then a second receiver gets exactly as good a copy of the channel
output as the first, `n` uses of `Γ` extend `n` uses of `N`, and every code for `N` has
`F_e ≤ (1 + 1/M)/2` (`CapacityCode.fidelity_le_of_isSymmExt`): **a channel with a symmetric
extension has quantum capacity zero** (`quantumCapacity_eq_zero_of_isSymmExt`). This is the
no-cloning argument of Bennett, DiVincenzo, Smolin (1997) for the erasure channel, made
quantitative.

Applications:

* **The erasure channel** with erasure probability `p ≥ 1/2` has a symmetric extension: the
  input goes to one of the two receivers, each with probability `1 - p`, and the other one
  receives the erasure flag. Hence `Q = 0` (`quantumCapacity_erasureChannel_eq_zero`).
* **The depolarizing channel** `D_p` (each of `X`, `Y`, `Z` with probability `p/3`, Gottesman,
  Definition 1.3) with `p ≥ 1/4` has a symmetric extension. At `p = 1/4` it is the universal
  symmetric cloner of Bužek–Hillery and Werner, `ρ ↦ (2/3) Π_sym (ρ ⊗ I) Π_sym`, whose
  marginals are `(2/3) ρ + (1/6) tr(ρ) I = D_{1/4}(ρ)`; at `p = 1` it is a measure-and-prepare
  channel (measure a random Pauli observable and prepare two copies of the opposite
  eigenstate); in between, a mixture of the two. Hence `Q(D_p) = 0` for `p ≥ 1/4`
  (`quantumCapacity_depolarizingChannel_eq_zero`).

**Scope:** this file proves only `Q(E_p) = 0` for `p ≥ 1/2` and monotonicity in `p`. The exact
value `Q(E_p) = max(0, 1 - 2p)` (upper bound `1 - 2p` via a coherent-information converse, lower
bound via random stabilizer codes) is proved in `FTQCLean.Quantum.Channel.ErasureConverse` and
`FTQCLean.Quantum.Channel.ErasureCapacity` (`Capacity.quantumCapacity_erasureChannel_qubit`).

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 2.1 (Theorem 2.1) and Chapter 19; C. H. Bennett, D. P. DiVincenzo, J. A. Smolin,
*Capacities of quantum erasure channels*, Phys. Rev. Lett. 78 (1997) 3217; V. Bužek,
M. Hillery, *Quantum copying: beyond the no-cloning theorem*, Phys. Rev. A 54 (1996) 1844;
R. F. Werner, *Optimal cloning of pure states*, Phys. Rev. A 58 (1998) 1827; G. Smith,
J. A. Smolin, *Additive extensions of a quantum channel*, IEEE ITW (2008) (symmetric
extensions and the depolarizing channel at `p = 1/4`); M. M. Wilde, *Quantum Information
Theory*, 2nd ed., Section 24.6 (antidegradable channels have zero capacity).

## Main definitions

* `Capacity.ptRightLM`, `Capacity.ptLeftLM`: the partial traces as linear maps.
* `Capacity.IsSymmExtOf Γ Φ`, `Capacity.IsSymmExt Γ N`: symmetric extensions.
* `Capacity.symmExtPow Γ n`: `n` uses of a symmetric extension, regrouped.
* `Capacity.mix2 t K L`: the convex combination of two Kraus families.
* `Capacity.erasureExt α p`, `Capacity.clonerExt`, `Capacity.pauliFlipExt`,
  `Capacity.depolarizingExt p`: explicit symmetric extensions.

## Main statements

* `Capacity.entFidelity_ptRight_add_ptLeft_le`, `Capacity.entFidelity_add_entFidelity_le`:
  **quantitative no-cloning**, `F₁ + F₂ ≤ 1 + 1/M`.
* `Capacity.IsSymmExt.pow`: symmetric extensions of `N` give symmetric extensions of `N^{⊗n}`;
  `Capacity.IsSymmExtOf.mix2`: symmetric extensions are convex.
* `Capacity.CapacityCode.fidelity_le_of_isSymmExt`: codes for such channels have
  `F_e ≤ (1 + 1/M)/2`.
* `Capacity.not_isAchievableQRate_of_isSymmExt`,
  `Capacity.quantumCapacity_eq_zero_of_isSymmExt`: such channels have `Q = 0`.
* `Capacity.map_erasureChannel`: `E_p(ρ) = (1 - p) ρ ⊕ p tr(ρ) |flag⟩⟨flag|`.
* `Capacity.isSymmExt_erasureExt`, `Capacity.isSymmExt_clonerExt`,
  `Capacity.isSymmExt_pauliFlipExt`, `Capacity.isSymmExt_depolarizingExt`: the extensions.
* `Capacity.quantumCapacity_erasureChannel_eq_zero`: `Q(E_p) = 0` for `1/2 ≤ p ≤ 1`.
* `Capacity.map_flagChannel_comp_erasureChannel`, `Capacity.quantumCapacity_erasureChannel_anti`:
  a noisier erasure channel is degraded from a less noisy one, so `Q(E_p)` is nonincreasing.
* `Capacity.quantumCapacity_depolarizingChannel_eq_zero`: `Q(D_p) = 0` for `1/4 ≤ p ≤ 1`.
-/

open Matrix Finset
open scoped Kronecker

namespace Capacity

/-! ### Partial traces as linear maps -/

section PartialTrace

variable {α β : Type}

/-- The partial trace over the second factor, as a linear map. -/
noncomputable def ptRightLM [Fintype β] : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix α α ℂ :=
  partialTraceRightLM

/-- The partial trace over the first factor, as a linear map. -/
noncomputable def ptLeftLM [Fintype α] : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun := partialTraceLeft
  map_add' X Y := by ext i j; simp [Finset.sum_add_distrib]
  map_smul' c X := by ext i j; simp [Finset.mul_sum]

@[simp] theorem ptRightLM_apply [Fintype β] (X : Matrix (α × β) (α × β) ℂ) :
    ptRightLM X = partialTraceRight X :=
  rfl

@[simp] theorem ptLeftLM_apply [Fintype α] (X : Matrix (α × β) (α × β) ℂ) :
    ptLeftLM X = partialTraceLeft X :=
  rfl

/-- A matrix unit of a pair is the Kronecker product of matrix units. -/
theorem single_prod_eq_kronecker [DecidableEq α] [DecidableEq β] (x x' : α) (y y' : β) :
    Matrix.single (x, y) (x', y') (1 : ℂ) = Matrix.single x x' 1 ⊗ₖ Matrix.single y y' 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.single_apply, kroneckerMap_apply, Prod.mk.injEq]
  by_cases h1 : x = a <;> by_cases h2 : y = b <;> by_cases h3 : x' = a' <;>
    by_cases h4 : y' = b' <;> simp [h1, h2, h3, h4]

/-- Tracing out the second system after a product channel `D₁ ⊗ D₂`, with `D₂` a channel, is
applying `D₁` after tracing out the second system. -/
theorem ptRight_map_prod {γ δ : Type} [Fintype α] [Fintype β] [DecidableEq β] [Fintype δ]
    (D₁ : KrausFamily α γ) {D₂ : KrausFamily β δ} (hD₂ : D₂.IsTP) :
    ptRightLM ∘ₗ (D₁.prod D₂).map = D₁.map ∘ₗ ptRightLM := by
  classical
  refine linearMap_ext_single fun ⟨x, y⟩ ⟨x', y'⟩ ↦ ?_
  simp only [LinearMap.comp_apply, ptRightLM_apply, single_prod_eq_kronecker,
    KrausFamily.map_prod, partialTraceRight_kronecker, KrausFamily.trace_map hD₂, map_smul]

/-- Tracing out the first system after a product channel `D₁ ⊗ D₂`, with `D₁` a channel, is
applying `D₂` after tracing out the first system. -/
theorem ptLeft_map_prod {γ δ : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]
    {D₁ : KrausFamily α γ} (hD₁ : D₁.IsTP) (D₂ : KrausFamily β δ) :
    ptLeftLM ∘ₗ (D₁.prod D₂).map = D₂.map ∘ₗ ptLeftLM := by
  classical
  refine linearMap_ext_single fun ⟨x, y⟩ ⟨x', y'⟩ ↦ ?_
  simp only [LinearMap.comp_apply, ptLeftLM_apply, single_prod_eq_kronecker,
    KrausFamily.map_prod, partialTraceLeft_kronecker, KrausFamily.trace_map hD₁, map_smul]

end PartialTrace

/-! ### Quantitative no-cloning -/

section Monogamy

variable {k : Type} [Fintype k] [DecidableEq k]

/-- The entanglement fidelity of a map whose diagonal matrix-unit entries have the form
`⟨x| Λ(|x⟩⟨x'|) |x'⟩ = ∑_i f_i(x) f_i(x')^*` is `∑_i |∑_x f_i(x)|² / M²`. -/
theorem entFidelity_eq_of_apply {ι : Type} [Fintype ι] (Λ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ)
    (f : ι → k → ℂ) (h : ∀ x x', Λ (Matrix.single x x' 1) x x' = ∑ i, f i x * star (f i x')) :
    entFidelity Λ = (∑ i, Complex.normSq (∑ x, f i x)) / (Fintype.card k : ℝ) ^ 2 := by
  unfold entFidelity
  simp_rw [h]
  rw [sum_sum_sum_mul_star, Complex.ofReal_re]

/-- An elementary inequality: if `w² ≤ (m - 1) t` then `(u + w)² ≤ (m + 1)/2 u² + (m + 1) t`. -/
theorem sq_add_le_of_sq_le {u w t m : ℝ} (hm : 1 ≤ m) (ht : 0 ≤ t) (hw : w ^ 2 ≤ (m - 1) * t) :
    (u + w) ^ 2 ≤ (m + 1) / 2 * u ^ 2 + (m + 1) * t := by
  rcases eq_or_lt_of_le hm with h | h
  · subst h
    have hw0 : w = 0 := by nlinarith [sq_nonneg w]
    subst hw0
    nlinarith [sq_nonneg u]
  · have hm1 : 0 < m - 1 := by linarith
    have key : 0 ≤ (m - 1) * ((m + 1) / 2 * u ^ 2 + (m + 1) * t - (u + w) ^ 2) := by
      nlinarith [sq_nonneg ((m - 1) * u - 2 * w)]
    nlinarith [(mul_nonneg_iff_of_pos_left hm1).mp key]

/-- A sum split off at one point: `∑_x f x = f c + ∑_x [x ≠ c] f x`. -/
theorem sum_eq_add_sum_ne (f : k → ℂ) (c : k) :
    ∑ x, f x = f c + ∑ x, if x = c then 0 else f x := by
  have h : f c = ∑ x, if x = c then f x else 0 := by simp
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

/-- `|∑_x [x ≠ c] f x|² ≤ (M - 1) ∑_x [x ≠ c] |f x|²`. -/
theorem normSq_sum_ne_le (f : k → ℂ) (c : k) :
    Complex.normSq (∑ x, if x = c then 0 else f x) ≤
      ((Fintype.card k : ℝ) - 1) * ∑ x, if x = c then 0 else Complex.normSq (f x) := by
  have h := normSq_sum_mul_le (fun x ↦ if x = c then (0 : ℂ) else 1)
    (fun x ↦ if x = c then 0 else f x)
  have h1 : ∑ x, Complex.normSq (if x = c then (0 : ℂ) else 1) = (Fintype.card k : ℝ) - 1 := by
    have : ∀ x, Complex.normSq (if x = c then (0 : ℂ) else 1) = 1 - if x = c then 1 else 0 :=
      fun x ↦ by split_ifs <;> simp
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Finset.sum_ite_eq', mem_univ, ite_true]
  have h2 : ∀ x, (if x = c then (0 : ℂ) else 1) * (if x = c then 0 else f x) =
      if x = c then 0 else f x := fun x ↦ by split_ifs <;> simp
  have h3 : ∀ x, Complex.normSq (if x = c then 0 else f x) =
      if x = c then 0 else Complex.normSq (f x) := fun x ↦ by split_ifs <;> simp
  simp only [h2, h3, h1] at h
  exact h

omit [DecidableEq k] in
/-- **The combinatorial core of quantitative no-cloning.** For any `v : k × k → k → ℂ`, the
"first-copy" sums `a_c = ∑_x v(x, c, x)` and the "second-copy" sums `b_c = ∑_x v(c, x, x)`
satisfy `∑_c (|a_c|² + |b_c|²) ≤ (M + 1) ∑ |v|²`. -/
theorem sum_normSq_first_add_second_le (v : k × k → k → ℂ) :
    ∑ c, Complex.normSq (∑ x, v (x, c) x) + ∑ c, Complex.normSq (∑ x, v (c, x) x) ≤
      ((Fintype.card k : ℝ) + 1) * ∑ y, ∑ x, Complex.normSq (v y x) := by
  classical
  set m : ℝ := (Fintype.card k : ℝ)
  rcases isEmpty_or_nonempty k with hk | hk
  · simp
  have hm : 1 ≤ m := by
    have : 1 ≤ Fintype.card k := Fintype.card_pos
    simp only [m]
    exact_mod_cast this
  -- the pieces of the sums
  set s : k → ℂ := fun c ↦ v (c, c) c
  set SA : k → ℝ := fun c ↦ ∑ x, if x = c then 0 else Complex.normSq (v (x, c) x)
  set SB : k → ℝ := fun c ↦ ∑ x, if x = c then 0 else Complex.normSq (v (c, x) x)
  have hSA : ∀ c, 0 ≤ SA c := fun c ↦ Finset.sum_nonneg fun x _ ↦ by
    split_ifs <;> simp [Complex.normSq_nonneg]
  have hSB : ∀ c, 0 ≤ SB c := fun c ↦ Finset.sum_nonneg fun x _ ↦ by
    split_ifs <;> simp [Complex.normSq_nonneg]
  have hone : ∀ (c : k) (f : k → ℂ) (S : ℝ), 0 ≤ S →
      Complex.normSq (∑ x, if x = c then 0 else f x) ≤ (m - 1) * S →
      Complex.normSq (f c + ∑ x, if x = c then 0 else f x) ≤
        (m + 1) / 2 * Complex.normSq (f c) + (m + 1) * S := by
    intro c f S hS hA
    set A := ∑ x, if x = c then 0 else f x
    have hn : ‖f c + A‖ ≤ ‖f c‖ + ‖A‖ := norm_add_le _ _
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at *
    calc ‖f c + A‖ ^ 2 ≤ (‖f c‖ + ‖A‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ _ := sq_add_le_of_sq_le hm hS hA
  have hper : ∀ c, Complex.normSq (∑ x, v (x, c) x) + Complex.normSq (∑ x, v (c, x) x) ≤
      (m + 1) * (Complex.normSq (s c) + SA c + SB c) := by
    intro c
    have h1 := hone c (fun x ↦ v (x, c) x) (SA c) (hSA c)
      (normSq_sum_ne_le (fun x ↦ v (x, c) x) c)
    have h2 := hone c (fun x ↦ v (c, x) x) (SB c) (hSB c)
      (normSq_sum_ne_le (fun x ↦ v (c, x) x) c)
    rw [sum_eq_add_sum_ne (fun x ↦ v (x, c) x) c, sum_eq_add_sum_ne (fun x ↦ v (c, x) x) c]
    have := h1.trans_eq rfl
    nlinarith
  -- the counting: the pieces are disjoint parts of the total weight
  have hcount : ∑ c, (Complex.normSq (s c) + SA c + SB c) ≤
      ∑ y, ∑ x, Complex.normSq (v y x) := by
    have hswapA : ∑ c, SA c = ∑ x, ∑ c, if c = x then 0 else Complex.normSq (v (x, c) x) := by
      simp only [SA]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [eq_comm]
    have hswapB : ∑ c, SB c = ∑ x, ∑ c, if c = x then 0 else Complex.normSq (v (c, x) x) := by
      simp only [SB]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [eq_comm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswapA, hswapB,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    set w : k × k → ℝ := fun y ↦ Complex.normSq (v y x)
    have hw : ∀ y, 0 ≤ w y := fun y ↦ Complex.normSq_nonneg _
    have hg : ∀ y : k × k, (if y.1 = x ∧ y.2 = x then w y else 0) +
        (if y.1 = x ∧ y.2 ≠ x then w y else 0) + (if y.2 = x ∧ y.1 ≠ x then w y else 0) ≤
        w y := fun y ↦ by
      by_cases h1 : y.1 = x <;> by_cases h2 : y.2 = x <;> simp [h1, h2, hw y]
    have e1 : ∑ y : k × k, (if y.1 = x ∧ y.2 = x then w y else 0) = Complex.normSq (s x) := by
      rw [Fintype.sum_prod_type]
      simp [ite_and, w, s]
    have e2 : ∑ y : k × k, (if y.1 = x ∧ y.2 ≠ x then w y else 0) =
        ∑ c, if c = x then 0 else Complex.normSq (v (x, c) x) := by
      rw [Fintype.sum_prod_type]
      simp [ite_and, ite_not, w]
    have e3 : ∑ y : k × k, (if y.2 = x ∧ y.1 ≠ x then w y else 0) =
        ∑ c, if c = x then 0 else Complex.normSq (v (c, x) x) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp [ite_and, ite_not, w]
    have hT := Finset.sum_le_sum fun (y : k × k) (_ : y ∈ univ) ↦ hg y
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2, e3] at hT
    exact hT
  calc ∑ c, Complex.normSq (∑ x, v (x, c) x) + ∑ c, Complex.normSq (∑ x, v (c, x) x)
      = ∑ c, (Complex.normSq (∑ x, v (x, c) x) + Complex.normSq (∑ x, v (c, x) x)) :=
        (Finset.sum_add_distrib).symm
    _ ≤ ∑ c, (m + 1) * (Complex.normSq (s c) + SA c + SB c) := Finset.sum_le_sum fun c _ ↦ hper c
    _ = (m + 1) * ∑ c, (Complex.normSq (s c) + SA c + SB c) := (Finset.mul_sum _ _ _).symm
    _ ≤ (m + 1) * ∑ y, ∑ x, Complex.normSq (v y x) :=
        mul_le_mul_of_nonneg_left hcount (by linarith)

/-- **Quantitative no-cloning.** For a channel `Ω` from a system `k` of dimension `M` into two
copies of `k`, the entanglement fidelities of its two marginals satisfy
`F_e(tr₂ ∘ Ω) + F_e(tr₁ ∘ Ω) ≤ 1 + 1/M`. -/
theorem entFidelity_ptRight_add_ptLeft_le {Ω : KrausFamily k (k × k)} (hΩ : Ω.IsTP) :
    entFidelity (ptRightLM ∘ₗ Ω.map) + entFidelity (ptLeftLM ∘ₗ Ω.map) ≤
      1 + 1 / (Fintype.card k : ℝ) := by
  have h1 : entFidelity (ptRightLM ∘ₗ Ω.map) =
      (∑ p : Ω.Index × k, Complex.normSq (∑ x, Ω.op p.1 (x, p.2) x)) /
        (Fintype.card k : ℝ) ^ 2 := by
    refine entFidelity_eq_of_apply (ι := Ω.Index × k) _ (fun p x ↦ Ω.op p.1 (x, p.2) x)
      fun x x' ↦ ?_
    rw [LinearMap.comp_apply, ptRightLM_apply, partialTraceRight_apply, Fintype.sum_prod_type,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Ω.map_matrixUnit_apply x x' (x, c) (x', c)
  have h2 : entFidelity (ptLeftLM ∘ₗ Ω.map) =
      (∑ p : Ω.Index × k, Complex.normSq (∑ x, Ω.op p.1 (p.2, x) x)) /
        (Fintype.card k : ℝ) ^ 2 := by
    refine entFidelity_eq_of_apply (ι := Ω.Index × k) _ (fun p x ↦ Ω.op p.1 (p.2, x) x)
      fun x x' ↦ ?_
    rw [LinearMap.comp_apply, ptLeftLM_apply, partialTraceLeft_apply, Fintype.sum_prod_type,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Ω.map_matrixUnit_apply x x' (c, x) (c, x')
  have hS : ∑ p : Ω.Index × k, Complex.normSq (∑ x, Ω.op p.1 (x, p.2) x) +
      ∑ p : Ω.Index × k, Complex.normSq (∑ x, Ω.op p.1 (p.2, x) x) ≤
      ((Fintype.card k : ℝ) + 1) * Fintype.card k := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ j, ((Fintype.card k : ℝ) + 1) * hsNormSq (Ω.op j) :=
          Finset.sum_le_sum fun j _ ↦ sum_normSq_first_add_second_le (Ω.op j)
      _ = ((Fintype.card k : ℝ) + 1) * Fintype.card k := by
          rw [← Finset.mul_sum, sum_hsNormSq_op hΩ]
  rw [h1, h2, ← add_div]
  rcases Nat.eq_zero_or_pos (Fintype.card k) with hk | hk
  · simp [hk]
  · have hk' : (0 : ℝ) < Fintype.card k := Nat.cast_pos.mpr hk
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ ((Fintype.card k : ℝ) + 1) * Fintype.card k := hS
      _ = (1 + 1 / (Fintype.card k : ℝ)) * (Fintype.card k : ℝ) ^ 2 := by
        field_simp

/-- **Quantitative no-cloning with decoders.** If a channel `Ω` sends a system of dimension
`M` into `B₁ ⊗ B₂` and the channels `D₁ : B₁ → k`, `D₂ : B₂ → k` try to recover the input from
either part, then `F_e(D₁ ∘ tr₂ ∘ Ω) + F_e(D₂ ∘ tr₁ ∘ Ω) ≤ 1 + 1/M`: the two receivers cannot
both recover the input well. -/
theorem entFidelity_add_entFidelity_le {B₁ B₂ : Type} [Fintype B₁] [DecidableEq B₁]
    [Fintype B₂] [DecidableEq B₂] {Ω : KrausFamily k (B₁ × B₂)} (hΩ : Ω.IsTP)
    {D₁ : KrausFamily B₁ k} {D₂ : KrausFamily B₂ k} (hD₁ : D₁.IsTP) (hD₂ : D₂.IsTP) :
    entFidelity (D₁.map ∘ₗ ptRightLM ∘ₗ Ω.map) + entFidelity (D₂.map ∘ₗ ptLeftLM ∘ₗ Ω.map) ≤
      1 + 1 / (Fintype.card k : ℝ) := by
  have h := entFidelity_ptRight_add_ptLeft_le ((hD₁.prod hD₂).comp hΩ)
  have e1 : ptRightLM ∘ₗ ((D₁.prod D₂).comp Ω).map = D₁.map ∘ₗ ptRightLM ∘ₗ Ω.map :=
    LinearMap.ext fun ρ ↦ by
      rw [LinearMap.comp_apply, KrausFamily.map_comp]
      exact congrArg (· (Ω.map ρ)) (ptRight_map_prod D₁ hD₂)
  have e2 : ptLeftLM ∘ₗ ((D₁.prod D₂).comp Ω).map = D₂.map ∘ₗ ptLeftLM ∘ₗ Ω.map :=
    LinearMap.ext fun ρ ↦ by
      rw [LinearMap.comp_apply, KrausFamily.map_comp]
      exact congrArg (· (Ω.map ρ)) (ptLeft_map_prod hD₁ D₂)
  rwa [e1, e2] at h

end Monogamy

/-! ### Symmetric extensions -/

section SymmExt

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `Γ` is a **symmetric extension** of the map `Φ`: a channel into two copies of the output
whose two marginals are both `Φ`. -/
structure IsSymmExtOf (Γ : KrausFamily α (β × β)) (Φ : Matrix α α ℂ → Matrix β β ℂ) :
    Prop where
  isTP : Γ.IsTP
  left : ∀ ρ, partialTraceRight (Γ.map ρ) = Φ ρ
  right : ∀ ρ, partialTraceLeft (Γ.map ρ) = Φ ρ

/-- `Γ` is a symmetric extension of the channel `N`. -/
def IsSymmExt (Γ : KrausFamily α (β × β)) (N : KrausFamily α β) : Prop :=
  IsSymmExtOf Γ N.map

/-- The regrouping `(β × β)^n ≃ β^n × β^n` of the outputs of `n` uses of an extension. -/
def pairsEquiv (β : Type) (n : ℕ) : (Fin n → β × β) ≃ (Fin n → β) × (Fin n → β) :=
  Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ β) (fun _ ↦ β)

/-- `n` uses of a channel `Γ : α → β × β`, with the outputs regrouped into the first copies
and the second copies. -/
def symmExtPow (Γ : KrausFamily α (β × β)) (n : ℕ) :
    KrausFamily (Fin n → α) ((Fin n → β) × (Fin n → β)) :=
  ⟨(Γ.tensorPow n).Index, fun j ↦ ((Γ.tensorPow n).op j).submatrix (pairsEquiv β n).symm id⟩

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem map_symmExtPow (Γ : KrausFamily α (β × β)) (n : ℕ) (ρ : Matrix (Fin n → α) (Fin n → α) ℂ) :
    (symmExtPow Γ n).map ρ =
      ((Γ.tensorPow n).map ρ).submatrix (pairsEquiv β n).symm (pairsEquiv β n).symm := by
  ext y y'
  simp only [KrausFamily.map_apply, Matrix.sum_apply, submatrix_apply, Matrix.mul_apply,
    conjTranspose_apply, symmExtPow, id]

omit [Fintype α] [DecidableEq β] in
theorem isTP_symmExtPow {Γ : KrausFamily α (β × β)} (hΓ : Γ.IsTP) (n : ℕ) :
    (symmExtPow Γ n).IsTP := by
  have h := KrausFamily.isTP_iff_effect_eq_one.mp (KrausFamily.isTP_tensorPow hΓ n)
  rw [KrausFamily.isTP_iff_effect_eq_one, ← h, KrausFamily.effect, KrausFamily.effect]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (((Γ.tensorPow n).op j).submatrix (pairsEquiv β n).symm id)ᴴ *
    ((Γ.tensorPow n).op j).submatrix (pairsEquiv β n).symm id = _
  rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ (pairsEquiv β n).symm.bijective]
  rfl

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
/-- The partial trace of a regrouped product operator is the product of the partial traces. -/
theorem partialTraceRight_submatrix_piKron {n : ℕ} (A : Fin n → Matrix (β × β) (β × β) ℂ) :
    partialTraceRight ((piKronecker A).submatrix (pairsEquiv β n).symm (pairsEquiv β n).symm) =
      piKronecker fun i ↦ partialTraceRight (A i) := by
  ext b b'
  simp only [partialTraceRight_apply, submatrix_apply, piKronecker_apply]
  exact (Fintype.prod_sum fun i c ↦ A i (b i, c) (b' i, c)).symm

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem partialTraceLeft_submatrix_piKron {n : ℕ} (A : Fin n → Matrix (β × β) (β × β) ℂ) :
    partialTraceLeft ((piKronecker A).submatrix (pairsEquiv β n).symm (pairsEquiv β n).symm) =
      piKronecker fun i ↦ partialTraceLeft (A i) := by
  ext b b'
  simp only [partialTraceLeft_apply, submatrix_apply, piKronecker_apply]
  exact (Fintype.prod_sum fun i c ↦ A i (c, b i) (c, b' i)).symm

omit [DecidableEq β] in
/-- **Symmetric extensions tensorize**: `n` uses of a symmetric extension of `N`, regrouped,
are a symmetric extension of `N^{⊗n}`. -/
theorem IsSymmExt.pow {Γ : KrausFamily α (β × β)} {N : KrausFamily α β} (h : IsSymmExt Γ N)
    (n : ℕ) : IsSymmExt (symmExtPow Γ n) (N.tensorPow n) := by
  classical
  refine ⟨isTP_symmExtPow h.isTP n, fun ρ ↦ ?_, fun ρ ↦ ?_⟩
  · have := linearMap_ext_single (f := ptRightLM ∘ₗ (symmExtPow Γ n).map)
      (g := (N.tensorPow n).map) fun x x' ↦ by
        rw [LinearMap.comp_apply, ptRightLM_apply, map_symmExtPow, single_eq_piKron,
          KrausFamily.tensorPow, ManyBody.map_prodFamily_piKronecker,
          partialTraceRight_submatrix_piKron, KrausFamily.tensorPow,
              ManyBody.map_prodFamily_piKronecker]
        simp only [h.left]
    exact congrArg (· ρ) this
  · have := linearMap_ext_single (f := ptLeftLM ∘ₗ (symmExtPow Γ n).map)
      (g := (N.tensorPow n).map) fun x x' ↦ by
        rw [LinearMap.comp_apply, ptLeftLM_apply, map_symmExtPow, single_eq_piKron,
          KrausFamily.tensorPow, ManyBody.map_prodFamily_piKronecker,
          partialTraceLeft_submatrix_piKron, KrausFamily.tensorPow,
              ManyBody.map_prodFamily_piKronecker]
        simp only [h.right]
    exact congrArg (· ρ) this

/-- **Codes for channels with a symmetric extension are poor**: every code of dimension `M`
for `n` uses of a channel with a symmetric extension has `F_e ≤ (1 + 1/M)/2`. Both receivers
of the extension could run the decoder, and they cannot both succeed. -/
theorem CapacityCode.fidelity_le_of_isSymmExt {N : KrausFamily α β} {Γ : KrausFamily α (β × β)}
    (hΓ : IsSymmExt Γ N) {n M : ℕ} (C : CapacityCode N n M) :
    C.fidelity ≤ (1 + 1 / (M : ℝ)) / 2 := by
  have hpow := hΓ.pow n
  have hΩ : ((symmExtPow Γ n).comp C.enc).IsTP := hpow.isTP.comp C.isTP_enc
  have h := entFidelity_add_entFidelity_le hΩ C.isTP_dec C.isTP_dec
  have e1 : C.dec.map ∘ₗ ptRightLM ∘ₗ ((symmExtPow Γ n).comp C.enc).map = C.channel :=
    LinearMap.ext fun ρ ↦ by
      simp only [LinearMap.comp_apply, KrausFamily.map_comp, ptRightLM_apply, hpow.left]
      rfl
  have e2 : C.dec.map ∘ₗ ptLeftLM ∘ₗ ((symmExtPow Γ n).comp C.enc).map = C.channel :=
    LinearMap.ext fun ρ ↦ by
      simp only [LinearMap.comp_apply, KrausFamily.map_comp, ptLeftLM_apply, hpow.right]
      rfl
  rw [e1, e2, Fintype.card_fin] at h
  unfold CapacityCode.fidelity
  linarith

/-- **A channel with a symmetric extension has quantum capacity zero** (the no-cloning argument
of Bennett, DiVincenzo and Smolin): no positive rate is achievable. -/
theorem not_isAchievableQRate_of_isSymmExt {N : KrausFamily α β} {Γ : KrausFamily α (β × β)}
    (hΓ : IsSymmExt Γ N) {R : ℝ} (hR : 0 < R) : ¬ IsAchievableQRate N R := by
  intro hach
  obtain ⟨n₀, h⟩ := hach (min (1 / 8) (R / 2)) (lt_min (by norm_num) (by linarith))
  obtain ⟨M, hrate, C, hfid⟩ := h n₀ le_rfl
  have hε := min_le_left (1 / 8 : ℝ) (R / 2)
  have hε' := min_le_right (1 / 8 : ℝ) (R / 2)
  have hpos : 0 < Real.logb 2 M / n₀ := by linarith
  have hlog : 0 < Real.logb 2 M := by
    rcases Nat.eq_zero_or_pos n₀ with hn | hn
    · simp [hn] at hpos
    · exact (div_pos_iff_of_pos_right (by exact_mod_cast hn)).mp hpos
  have hM : (2 : ℝ) ≤ M := by
    rcases M with _ | _ | M
    · simp at hlog
    · simp at hlog
    · push_cast; linarith
  have hb := C.fidelity_le_of_isSymmExt hΓ
  have : 1 / (M : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM
  linarith

/-- **A channel with a symmetric extension has quantum capacity zero.** -/
theorem quantumCapacity_eq_zero_of_isSymmExt [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP)
    {Γ : KrausFamily α (β × β)} (hΓ : IsSymmExt Γ N) : quantumCapacity N = 0 :=
  le_antisymm (csSup_le ⟨0, isAchievableQRate_zero hN⟩ fun _ hR ↦
      not_lt.mp fun hpos ↦ not_isAchievableQRate_of_isSymmExt hΓ hpos hR)
    (quantumCapacity_nonneg hN)

end SymmExt

/-! ### Mixtures of Kraus families -/

section Mixture

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [DecidableEq β] in
/-- A mixture `∑ p_i U_i ρ U_iᴴ` is trace preserving when `∑ p_i U_iᴴ U_i = 1`. -/
theorem isTP_mixture_of_sum {κ : Type} [Fintype κ] {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i)
    {U : κ → Matrix β α ℂ} (h : ∑ i, (p i : ℂ) • ((U i)ᴴ * U i) = 1) :
    (KrausFamily.mixture p U).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect, ← h]
  change ∑ i : κ, (((√(p i) : ℝ) : ℂ) • U i)ᴴ * (((√(p i) : ℝ) : ℂ) • U i) = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hp i)]

omit [DecidableEq α] [DecidableEq β] in
/-- The partial trace of the output of a mixture. -/
theorem partialTraceRight_map_mixture {κ : Type} [Fintype κ] {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (U : κ → Matrix (β × β) α ℂ) (ρ : Matrix α α ℂ) :
    partialTraceRight ((KrausFamily.mixture p U).map ρ) =
      ∑ i, (p i : ℂ) • partialTraceRight (U i * ρ * (U i)ᴴ) := by
  rw [KrausFamily.map_mixture hp, ← ptRightLM_apply, map_sum]
  simp only [map_smul, ptRightLM_apply]

omit [DecidableEq α] [DecidableEq β] in
theorem partialTraceLeft_map_mixture {κ : Type} [Fintype κ] {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (U : κ → Matrix (β × β) α ℂ) (ρ : Matrix α α ℂ) :
    partialTraceLeft ((KrausFamily.mixture p U).map ρ) =
      ∑ i, (p i : ℂ) • partialTraceLeft (U i * ρ * (U i)ᴴ) := by
  rw [KrausFamily.map_mixture hp, ← ptLeftLM_apply, map_sum]
  simp only [map_smul, ptLeftLM_apply]

/-- The convex combination `t K + (1 - t) L` of two Kraus families. -/
noncomputable def mix2 (t : ℝ) (K L : KrausFamily α β) : KrausFamily α β :=
  ⟨K.Index ⊕ L.Index, Sum.elim (fun i ↦ ((√t : ℝ) : ℂ) • K.op i)
    (fun j ↦ ((√(1 - t) : ℝ) : ℂ) • L.op j)⟩

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem map_mix2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (K L : KrausFamily α β)
    (ρ : Matrix α α ℂ) : (mix2 t K L).map ρ = (t : ℂ) • K.map ρ + ((1 - t : ℝ) : ℂ) • L.map ρ := by
  rw [KrausFamily.map_apply, KrausFamily.map_apply, KrausFamily.map_apply]
  change ∑ i : K.Index ⊕ L.Index, _ = _
  rw [Fintype.sum_sum_type, Finset.smul_sum, Finset.smul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    simp only [mix2, Sum.elim_inl, Sum.elim_inr, conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt ht0, Real.mul_self_sqrt (sub_nonneg.mpr ht1)]

omit [Fintype α] [DecidableEq β] in
theorem isTP_mix2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {K L : KrausFamily α β} (hK : K.IsTP)
    (hL : L.IsTP) : (mix2 t K L).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one] at *
  rw [KrausFamily.effect] at *
  change ∑ i : K.Index ⊕ L.Index, _ = _
  rw [Fintype.sum_sum_type]
  have h1 : ∑ i, ((mix2 t K L).op (Sum.inl i))ᴴ * (mix2 t K L).op (Sum.inl i) =
      (t : ℂ) • ∑ i, (K.op i)ᴴ * K.op i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mix2, Sum.elim_inl, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt ht0]
  have h2 : ∑ i, ((mix2 t K L).op (Sum.inr i))ᴴ * (mix2 t K L).op (Sum.inr i) =
      ((1 - t : ℝ) : ℂ) • ∑ i, (L.op i)ᴴ * L.op i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mix2, Sum.elim_inr, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr ht1)]
  rw [h1, h2, hK, hL, ← add_smul]
  push_cast
  simp

omit [DecidableEq β] in
/-- **Symmetric extensions are convex**: a mixture of symmetric extensions of `Φ₁` and `Φ₂` is
a symmetric extension of the mixture of `Φ₁` and `Φ₂`. -/
theorem IsSymmExtOf.mix2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {Γ₁ Γ₂ : KrausFamily α (β × β)}
    {Φ₁ Φ₂ : Matrix α α ℂ → Matrix β β ℂ} (h₁ : IsSymmExtOf Γ₁ Φ₁) (h₂ : IsSymmExtOf Γ₂ Φ₂) :
    IsSymmExtOf (Capacity.mix2 t Γ₁ Γ₂) fun ρ ↦ (t : ℂ) • Φ₁ ρ + ((1 - t : ℝ) : ℂ) • Φ₂ ρ := by
  refine ⟨isTP_mix2 ht0 ht1 h₁.isTP h₂.isTP, fun ρ ↦ ?_, fun ρ ↦ ?_⟩
  · rw [map_mix2 ht0 ht1, ← ptRightLM_apply, map_add, map_smul, map_smul, ptRightLM_apply,
      ptRightLM_apply, h₁.left, h₂.left]
  · rw [map_mix2 ht0 ht1, ← ptLeftLM_apply, map_add, map_smul, map_smul, ptLeftLM_apply,
      ptLeftLM_apply, h₁.right, h₂.right]

end Mixture

/-! ### The erasure channel -/

section Erasure

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The inclusion `|a⟩ ↦ |some a⟩` of a system into the system with an erasure flag. -/
def someIncl (α : Type) [DecidableEq α] : Matrix (Option α) α ℂ :=
  Matrix.of fun a b ↦ if a = some b then 1 else 0

/-- The isometry sending the input to the first receiver and the flag to the second. -/
def toFirst (α : Type) [DecidableEq α] : Matrix (Option α × Option α) α ℂ :=
  Matrix.of fun y x ↦ if y = (some x, none) then 1 else 0

/-- The isometry sending the input to the second receiver and the flag to the first. -/
def toSecond (α : Type) [DecidableEq α] : Matrix (Option α × Option α) α ℂ :=
  Matrix.of fun y x ↦ if y = (none, some x) then 1 else 0

/-- **The erasure channel in closed form**: `E_p(ρ) = (1 - p) ρ ⊕ p tr(ρ) |flag⟩⟨flag|`. -/
theorem map_erasureChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Matrix α α ℂ) :
    (erasureChannel α p).map ρ = ((1 - p : ℝ) : ℂ) • (someIncl α * ρ * (someIncl α)ᴴ) +
      ((p : ℂ) * ρ.trace) • Matrix.single none none 1 := by
  rw [KrausFamily.map_apply]
  change ∑ j : Option α, _ = _
  rw [Fintype.sum_option]
  dsimp only [erasureChannel]
  simp only [Option.elim_none, Option.elim_some, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hp, Real.mul_self_sqrt (sub_nonneg.mpr hp1)]
  congr 1
  rw [← Finset.smul_sum, mul_smul]
  congr 1
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply, Matrix.trace, ite_and]

theorem conjTranspose_toFirst_mul : (toFirst α)ᴴ * toFirst α = 1 := by
  ext x x'
  simp [toFirst, Matrix.mul_apply, Matrix.one_apply, eq_comm]

theorem conjTranspose_toSecond_mul : (toSecond α)ᴴ * toSecond α = 1 := by
  ext x x'
  simp [toSecond, Matrix.mul_apply, Matrix.one_apply, eq_comm]

theorem partialTraceRight_toFirst (ρ : Matrix α α ℂ) :
    partialTraceRight (toFirst α * ρ * (toFirst α)ᴴ) = someIncl α * ρ * (someIncl α)ᴴ := by
  ext a b
  cases a <;> cases b <;>
    simp [toFirst, someIncl, Matrix.mul_apply, Fintype.sum_option]

theorem partialTraceLeft_toFirst (ρ : Matrix α α ℂ) :
    partialTraceLeft (toFirst α * ρ * (toFirst α)ᴴ) = ρ.trace • Matrix.single none none 1 := by
  ext a b
  cases a <;> cases b <;>
    simp [toFirst, Matrix.mul_apply, Fintype.sum_option, Matrix.trace]

theorem partialTraceRight_toSecond (ρ : Matrix α α ℂ) :
    partialTraceRight (toSecond α * ρ * (toSecond α)ᴴ) = ρ.trace • Matrix.single none none 1 := by
  ext a b
  cases a <;> cases b <;>
    simp [toSecond, Matrix.mul_apply, Fintype.sum_option, Matrix.trace]

theorem partialTraceLeft_toSecond (ρ : Matrix α α ℂ) :
    partialTraceLeft (toSecond α * ρ * (toSecond α)ᴴ) = someIncl α * ρ * (someIncl α)ᴴ := by
  ext a b
  cases a <;> cases b <;>
    simp [toSecond, someIncl, Matrix.mul_apply, Fintype.sum_option]

/-- The operator `|flag, flag⟩⟨a|`, erasing both outputs. -/
def flagOp (a : α) : Matrix (Option α × Option α) α ℂ :=
  Matrix.single (none, none) a 1

theorem partialTraceRight_flagOp (a : α) (ρ : Matrix α α ℂ) :
    partialTraceRight (flagOp a * ρ * (flagOp a)ᴴ) = ρ a a • Matrix.single none none 1 := by
  ext b c
  cases b <;> cases c <;> simp [flagOp, Matrix.single_apply]

theorem partialTraceLeft_flagOp (a : α) (ρ : Matrix α α ℂ) :
    partialTraceLeft (flagOp a * ρ * (flagOp a)ᴴ) = ρ a a • Matrix.single none none 1 := by
  ext b c
  cases b <;> cases c <;> simp [flagOp, Matrix.single_apply]

/-- The weights of the symmetric extension of the erasure channel: `1 - p` for each of the two
isometries, `2p - 1` for each operator erasing both outputs. -/
noncomputable def erasureExtWeight (α : Type) (p : ℝ) : Fin 2 ⊕ α → ℝ :=
  Sum.elim (fun _ ↦ 1 - p) (fun _ ↦ 2 * p - 1)

/-- The operators of the symmetric extension of the erasure channel. -/
def erasureExtOp (α : Type) [DecidableEq α] : Fin 2 ⊕ α → Matrix (Option α × Option α) α ℂ :=
  Sum.elim ![toFirst α, toSecond α] flagOp

/-- **A symmetric extension of the erasure channel** with `1/2 ≤ p ≤ 1`: with probability
`1 - p` the input goes to the first receiver and the flag to the second, with probability
`1 - p` the other way round, and with probability `2p - 1` both receive the flag. -/
noncomputable def erasureExt (α : Type) [Fintype α] [DecidableEq α] (p : ℝ) :
    KrausFamily α (Option α × Option α) :=
  KrausFamily.mixture (erasureExtWeight α p) (erasureExtOp α)

omit [Fintype α] [DecidableEq α] in
theorem erasureExtWeight_nonneg {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (i : Fin 2 ⊕ α) :
    0 ≤ erasureExtWeight α p i := by
  rcases i with i | i <;> simp [erasureExtWeight] <;> linarith

/-- The erasure channel with `1/2 ≤ p ≤ 1` has a symmetric extension. -/
theorem isSymmExt_erasureExt {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    IsSymmExt (erasureExt α p) (erasureChannel α p) := by
  have hw := erasureExtWeight_nonneg (α := α) hp hp1
  refine ⟨?_, fun ρ ↦ ?_, fun ρ ↦ ?_⟩
  · refine isTP_mixture_of_sum hw ?_
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [erasureExtWeight, erasureExtOp, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, conjTranspose_toFirst_mul, conjTranspose_toSecond_mul, flagOp,
      conjTranspose_single, star_one, single_mul_single_same, mul_one]
    rw [← Finset.smul_sum, Matrix.sum_single_one, ← add_smul, ← add_smul]
    push_cast
    ring_nf
    exact one_smul _ _
  · rw [erasureExt, partialTraceRight_map_mixture hw, Fintype.sum_sum_type, Fin.sum_univ_two,
      map_erasureChannel (by linarith) hp1]
    simp only [erasureExtWeight, erasureExtOp, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, partialTraceRight_toFirst, partialTraceRight_toSecond,
      partialTraceRight_flagOp]
    rw [← Finset.smul_sum, ← Finset.sum_smul, smul_smul, smul_smul]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [add_assoc, ← add_smul]
    congr 2
    push_cast
    ring
  · rw [erasureExt, partialTraceLeft_map_mixture hw, Fintype.sum_sum_type, Fin.sum_univ_two,
      map_erasureChannel (by linarith) hp1]
    simp only [erasureExtWeight, erasureExtOp, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, partialTraceLeft_toFirst, partialTraceLeft_toSecond,
      partialTraceLeft_flagOp]
    rw [← Finset.smul_sum, ← Finset.sum_smul, smul_smul, smul_smul]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [add_comm (_ • Matrix.single _ _ _) (_ • (someIncl α * ρ * (someIncl α)ᴴ)), add_assoc,
      ← add_smul]
    congr 2
    push_cast
    ring

/-- The channel on the flagged system that replaces the state by the flag with probability
`r`: Kraus operators `√(1 - r) 1` and `√r |flag⟩⟨o|` for every basis state `o`. -/
noncomputable def flagChannel (α : Type) [Fintype α] [DecidableEq α] (r : ℝ) :
    KrausFamily (Option α) (Option α) :=
  ⟨Option (Option α), fun j ↦ j.elim (((√(1 - r) : ℝ) : ℂ) • 1)
    fun o ↦ ((√r : ℝ) : ℂ) • Matrix.single none o 1⟩

theorem isTP_flagChannel {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) : (flagChannel α r).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ j : Option (Option α), ((flagChannel α r).op j)ᴴ * (flagChannel α r).op j = 1
  rw [Fintype.sum_option]
  dsimp only [flagChannel]
  simp only [Option.elim_none, Option.elim_some, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hr, Real.mul_self_sqrt (sub_nonneg.mpr hr1), conjTranspose_one,
    conjTranspose_single, star_one, single_mul_single_same, mul_one,
    ← Finset.smul_sum, Matrix.sum_single_one, ← add_smul]
  rw [← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]

theorem map_flagChannel {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (σ : Matrix (Option α) (Option α) ℂ) :
    (flagChannel α r).map σ = ((1 - r : ℝ) : ℂ) • σ +
      ((r : ℂ) * σ.trace) • Matrix.single none none 1 := by
  rw [KrausFamily.map_apply]
  change ∑ j : Option (Option α), _ = _
  rw [Fintype.sum_option]
  dsimp only [flagChannel]
  simp only [Option.elim_none, Option.elim_some, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hr, Real.mul_self_sqrt (sub_nonneg.mpr hr1), conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]
  congr 1
  rw [← Finset.smul_sum, mul_smul]
  congr 1
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply, Matrix.trace, ite_and]

/-- **A more noisy erasure channel is a degraded less noisy one**: `E_q = F_r ∘ E_p` with
`1 - q = (1 - r)(1 - p)`, where `F_r` replaces the output by the flag with probability `r`. -/
theorem map_flagChannel_comp_erasureChannel {p r : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) :
    ((flagChannel α r).comp (erasureChannel α p)).map =
      (erasureChannel α (1 - (1 - r) * (1 - p))).map := by
  have hq : 0 ≤ 1 - (1 - r) * (1 - p) := by nlinarith
  have hq1 : 1 - (1 - r) * (1 - p) ≤ 1 := by nlinarith
  refine LinearMap.ext fun ρ ↦ ?_
  rw [KrausFamily.map_comp, map_flagChannel hr hr1, map_erasureChannel hp hp1,
    map_erasureChannel hq hq1]
  have htr : (someIncl α * ρ * (someIncl α)ᴴ).trace = ρ.trace := by
    rw [Matrix.trace_mul_cycle, show (someIncl α)ᴴ * someIncl α = 1 by
      ext x y; simp [someIncl, Matrix.mul_apply, Matrix.one_apply, eq_comm], Matrix.one_mul]
  simp only [trace_add, trace_smul, htr, trace_single_eq_same, smul_add, smul_smul, smul_eq_mul]
  rw [add_assoc, ← add_smul]
  congr 2 <;> push_cast <;> ring

/-- **The capacity of the erasure channel is nonincreasing in the erasure probability**, by
data processing: a more noisy erasure channel is a degraded less noisy one. -/
theorem quantumCapacity_erasureChannel_anti [Nonempty α] {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq1 : q ≤ 1) :
    quantumCapacity (erasureChannel α q) ≤ quantumCapacity (erasureChannel α p) := by
  rcases eq_or_lt_of_le hpq with rfl | hpq'
  · exact le_rfl
  set r := (q - p) / (1 - p)
  have hp1 : 0 < 1 - p := by linarith
  have hr : 0 ≤ r := div_nonneg (by linarith) hp1.le
  have hr1 : r ≤ 1 := (div_le_one hp1).mpr (by linarith)
  have hqr : 1 - (1 - r) * (1 - p) = q := by
    simp only [r]
    field_simp
    ring
  have h := quantumCapacity_comp_le_left (isTP_erasureChannel α hp (by linarith))
    (isTP_flagChannel (α := α) hr hr1)
  rwa [quantumCapacity_congr (map_flagChannel_comp_erasureChannel hp (by linarith) hr hr1),
    hqr] at h

/-- **The erasure channel with erasure probability at least one half has quantum capacity
zero** (Bennett–DiVincenzo–Smolin 1997, by no-cloning). -/
theorem quantumCapacity_erasureChannel_eq_zero [Nonempty α] {p : ℝ} (hp : 1 / 2 ≤ p)
    (hp1 : p ≤ 1) : quantumCapacity (erasureChannel α p) = 0 :=
  quantumCapacity_eq_zero_of_isSymmExt (isTP_erasureChannel α (by linarith) hp1)
    (isSymmExt_erasureExt hp hp1)

end Erasure

/-! ### The depolarizing channel -/

section Depolarizing

/-- The operators `√6 · Π_sym (1 ⊗ |a⟩)` of the universal symmetric cloner of a qubit, without
the factor: `|x⟩ ↦ |x a⟩ + |a x⟩`. -/
def clonerOp (a : ZMod 2) : Matrix (ZMod 2 × ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun y x ↦ (if y.1 = x ∧ y.2 = a then 1 else 0) + (if y.1 = a ∧ y.2 = x then 1 else 0)

/-- **The universal symmetric cloner** of a qubit (Bužek–Hillery 1996, Werner 1998):
`ρ ↦ (2/3) Π_sym (ρ ⊗ I) Π_sym`, with Kraus operators `(1/√6)(|x a⟩ + |a x⟩)⟨x|`. -/
noncomputable def clonerExt : KrausFamily (ZMod 2) (ZMod 2 × ZMod 2) :=
  KrausFamily.mixture (fun _ ↦ 1 / 6) clonerOp

/-- The universal cloner is a symmetric extension of the depolarizing channel with
`p = 1/4`: each clone is `(2/3) ρ + (1/6) tr(ρ) I`. -/
theorem isSymmExt_clonerExt : IsSymmExt clonerExt (depolarizingChannel (1 / 4)) := by
  have hw : ∀ _ : ZMod 2, (0 : ℝ) ≤ 1 / 6 := fun _ ↦ by norm_num
  refine ⟨isTP_mixture_of_sum hw ?_, fun ρ ↦ ?_, fun ρ ↦ ?_⟩
  · refine qubit_ext ?_ ?_ ?_ ?_ <;>
      simp [clonerOp, Matrix.mul_apply, F2.sum_univ_two, Fintype.sum_prod_type,
          Matrix.sum_apply] <;>
      norm_num
  all_goals
    rw [clonerExt]
    first
      | rw [partialTraceRight_map_mixture hw]
      | rw [partialTraceLeft_map_mixture hw]
    obtain ⟨h00, h01, h10, h11⟩ := map_depolarizingChannel_apply (p := 1 / 4) (by norm_num)
      (by norm_num) ρ
    refine qubit_ext ?_ ?_ ?_ ?_
    · rw [h00]
      simp [clonerOp, Matrix.mul_apply, F2.sum_univ_two, Matrix.sum_apply]
      ring
    · rw [h01]
      simp [clonerOp, Matrix.mul_apply, F2.sum_univ_two, Matrix.sum_apply]
      ring
    · rw [h10]
      simp [clonerOp, Matrix.mul_apply, F2.sum_univ_two, Matrix.sum_apply]
      ring
    · rw [h11]
      simp [clonerOp, Matrix.mul_apply, F2.sum_univ_two, Matrix.sum_apply]
      ring

/-- The qubit vector with components `a`, `b`. -/
def qvec (a b : ℂ) : ZMod 2 → ℂ :=
  fun x ↦ if x = 0 then a else b

@[simp] theorem qvec_zero (a b : ℂ) : qvec a b 0 = a := rfl
@[simp] theorem qvec_one (a b : ℂ) : qvec a b 1 = b := rfl

/-- The (unnormalized) eigenvectors measured by the Pauli measure-and-prepare channel:
`|0⟩, |1⟩, |+⟩, |-⟩, |+i⟩, |-i⟩`. -/
def pauliEig : Fin 6 → ZMod 2 → ℂ :=
  ![qvec 1 0, qvec 0 1, qvec 1 1, qvec 1 (-1), qvec 1 Complex.I, qvec 1 (-Complex.I)]

/-- The (unnormalized) eigenvectors prepared: the opposite eigenvector of the same Pauli
operator. -/
def pauliOpp : Fin 6 → ZMod 2 → ℂ :=
  ![qvec 0 1, qvec 1 0, qvec 1 (-1), qvec 1 1, qvec 1 (-Complex.I), qvec 1 Complex.I]

/-- The weights `1/3` for the `Z` basis and `1/24 = 1/(3 · 2³)` for the unnormalized `X`, `Y`
basis vectors. -/
noncomputable def pauliWeight : Fin 6 → ℝ :=
  ![1 / 3, 1 / 3, 1 / 24, 1 / 24, 1 / 24, 1 / 24]

/-- The operators `|χ χ⟩⟨φ|` of the measure-and-prepare channel. -/
def pauliFlipOp (j : Fin 6) : Matrix (ZMod 2 × ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun y x ↦ pauliOpp j y.1 * pauliOpp j y.2 * star (pauliEig j x)

/-- **A symmetric extension of the depolarizing channel with `p = 1`**: measure one of the
Pauli observables `X`, `Y`, `Z`, chosen uniformly at random, and prepare two copies of the
eigenstate opposite to the outcome. -/
noncomputable def pauliFlipExt : KrausFamily (ZMod 2) (ZMod 2 × ZMod 2) :=
  KrausFamily.mixture pauliWeight pauliFlipOp

theorem isSymmExt_pauliFlipExt : IsSymmExt pauliFlipExt (depolarizingChannel 1) := by
  have hw : ∀ j, 0 ≤ pauliWeight j := fun j ↦ by fin_cases j <;> simp [pauliWeight]
  refine ⟨isTP_mixture_of_sum hw ?_, fun ρ ↦ ?_, fun ρ ↦ ?_⟩
  · refine qubit_ext ?_ ?_ ?_ ?_ <;>
      simp [pauliFlipOp, pauliEig, pauliOpp, pauliWeight, Matrix.mul_apply, F2.sum_univ_two,
        Fintype.sum_prod_type, Matrix.sum_apply, Fin.sum_univ_succ, Complex.ext_iff] <;>
      norm_num
  all_goals
    rw [pauliFlipExt]
    first
      | rw [partialTraceRight_map_mixture hw]
      | rw [partialTraceLeft_map_mixture hw]
    obtain ⟨h00, h01, h10, h11⟩ := map_depolarizingChannel_apply (p := 1) (by norm_num)
      (by norm_num) ρ
    refine qubit_ext ?_ ?_ ?_ ?_
    · rw [h00]
      simp [pauliFlipOp, pauliEig, pauliOpp, pauliWeight, Matrix.mul_apply, F2.sum_univ_two,
        Matrix.sum_apply, Fin.sum_univ_succ]
      ring_nf
      simp only [Complex.I_sq]
      ring
    · rw [h01]
      simp [pauliFlipOp, pauliEig, pauliOpp, pauliWeight, Matrix.mul_apply, F2.sum_univ_two,
        Matrix.sum_apply, Fin.sum_univ_succ]
      ring_nf
      simp only [Complex.I_sq]
      ring
    · rw [h10]
      simp [pauliFlipOp, pauliEig, pauliOpp, pauliWeight, Matrix.mul_apply, F2.sum_univ_two,
        Matrix.sum_apply, Fin.sum_univ_succ]
      ring_nf
      simp only [Complex.I_sq]
      ring
    · rw [h11]
      simp [pauliFlipOp, pauliEig, pauliOpp, pauliWeight, Matrix.mul_apply, F2.sum_univ_two,
        Matrix.sum_apply, Fin.sum_univ_succ]
      ring_nf
      simp only [Complex.I_sq]
      ring

/-- A symmetric extension of the depolarizing channel `D_p` for `1/4 ≤ p ≤ 1`: the mixture,
with weight `t = 4(1 - p)/3`, of the universal cloner and of the Pauli measure-and-prepare
channel. -/
noncomputable def depolarizingExt (p : ℝ) : KrausFamily (ZMod 2) (ZMod 2 × ZMod 2) :=
  mix2 (4 * (1 - p) / 3) clonerExt pauliFlipExt

/-- **The depolarizing channel with `p ≥ 1/4` has a symmetric extension** (it is
antidegradable): `D_p = t D_{1/4} + (1 - t) D_1` with `t = 4(1 - p)/3`, and symmetric
extensions are convex. -/
theorem isSymmExt_depolarizingExt {p : ℝ} (hp : 1 / 4 ≤ p) (hp1 : p ≤ 1) :
    IsSymmExt (depolarizingExt p) (depolarizingChannel p) := by
  have ht0 : 0 ≤ 4 * (1 - p) / 3 := by linarith
  have ht1 : 4 * (1 - p) / 3 ≤ 1 := by linarith
  have h := IsSymmExtOf.mix2 ht0 ht1 isSymmExt_clonerExt isSymmExt_pauliFlipExt
  have hfun : (fun ρ ↦ ((4 * (1 - p) / 3 : ℝ) : ℂ) • (depolarizingChannel (1 / 4)).map ρ +
      ((1 - 4 * (1 - p) / 3 : ℝ) : ℂ) • (depolarizingChannel 1).map ρ) =
      (depolarizingChannel p).map := by
    funext ρ
    rw [map_depolarizingChannel' (by norm_num) (by norm_num),
      map_depolarizingChannel' (by norm_num) le_rfl,
      map_depolarizingChannel' (by linarith) hp1]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  unfold IsSymmExt depolarizingExt
  rwa [hfun] at h

/-- **The depolarizing channel with `p ≥ 1/4` has quantum capacity zero** (Gottesman,
Chapter 19, in the parametrization of Definition 1.3: each of `X`, `Y`, `Z` with probability
`p/3`). -/
theorem quantumCapacity_depolarizingChannel_eq_zero {p : ℝ} (hp : 1 / 4 ≤ p) (hp1 : p ≤ 1) :
    quantumCapacity (depolarizingChannel p) = 0 :=
  quantumCapacity_eq_zero_of_isSymmExt (isTP_depolarizingChannel (by linarith) hp1)
    (isSymmExt_depolarizingExt hp hp1)

end Depolarizing

end Capacity
