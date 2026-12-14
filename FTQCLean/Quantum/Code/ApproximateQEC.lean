/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity
import FTQCLean.Quantum.Code.InfoTheoretic

/-!
# Approximate quantum error correction

Theorem 9.5 of Gottesman (`KrausFamily.exists_recovery_iff_complementary`) says that a channel
`F : L → Q` can be inverted exactly when its complementary channel is constant, equivalently
when the Kraus operators satisfy the Knill–Laflamme conditions `F_bᴴ F_a = ω_{ab} 1`. Channel
capacity (Chapter 19) needs the approximate version: codes are only required to have
entanglement fidelity close to one. This file proves both directions of an approximate
Knill–Laflamme theorem with explicit constants, in the Hilbert–Schmidt (Frobenius) norm
`‖A‖₂² = ∑ |A_{yx}|²` (`Capacity.hsNormSq`). Let `M` be the dimension of `L`.

* **Necessity** (`exists_approxKL_of_entFidelity`). If some recovery `G` has
  `F_e(G ∘ F) ≥ 1 - ε`, then the Knill–Laflamme conditions hold up to
  `∑_{a,b} ‖F_bᴴ F_a - ω_{ab} 1‖₂² ≤ 3 (2 M ε + M² ε²)` for a positive semidefinite Gram matrix
  `ω_{ab} = ∑_r c_{ra} c_{rb}^*` of trace at least `1 - ε`. Consequently the complementary channel
  is close to the constant channel `ρ ↦ tr(ρ) ω`: for every input,
  `∑_{a,b} |F̂(ρ)_{ab} - tr(ρ) ω_{ab}|² ≤ 3 (2 M ε + M² ε²) ‖ρ‖₂²`
  (`exists_complementary_near_const_of_entFidelity`). The proof writes
  `G_r F_a = c_{ra} 1 + E_{ra}` with `c_{ra} = tr(G_r F_a)/M`; then
  `∑ ‖E_{ra}‖₂² = M (1 - F_e)` and `F_bᴴ F_a = ∑_r (G_r F_b)ᴴ (G_r F_a)`.
* **Sufficiency** (`exists_recovery_of_kraus_near`). If the Kraus operators `F_a` are within
  `∑_a ‖F_a - F'_a‖₂² ≤ δ` of the Kraus operators of a channel `F'` whose complementary channel
  is constant, then a single recovery channel `G` (the exact recovery of `F'`) achieves
  `√F_e(G ∘ F) ≥ 1 - √(δ / M)`. The proof is Minkowski's inequality for the vector
  `(tr (G_r F_a))_{r,a}`, whose norm is `M √F_e`, together with
  `∑_r |tr (G_r X)|² ≤ M ‖X‖₂²` for every channel `G`.

The two statements together say that a channel can be approximately inverted exactly when its
Stinespring data is close to that of an exactly correctable channel, with errors `O(√ε)`. The
Bény–Oreshkov theorem measures the closeness of the complementary channel to a constant one in
the Bures distance instead and needs Uhlmann's theorem to pass from the complementary channel
to the Kraus operators; that step is not formalized here.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 9.3 (Theorem 9.5) and Chapter 19; B. Schumacher, M. D. Westmoreland, *Approximate
quantum error correction*, Quantum Inf. Process. 1 (2002) 5; C. Bény, O. Oreshkov, *General
conditions for approximate quantum error correction and near-optimal recovery channels*,
Phys. Rev. Lett. 104 (2010) 120501; D. W. Leung, M. A. Nielsen, I. L. Chuang, Y. Yamamoto,
*Approximate quantum error correction can lead to better codes*, Phys. Rev. A 56 (1997) 2567.

## Main statements

* `ApproxQEC.hsNormSq_eq_re_trace`, `ApproxQEC.sum_hsNormSq_op_mul`,
  `ApproxQEC.sum_normSq_trace_op_mul_le`: Hilbert–Schmidt identities for channels.
* `ApproxQEC.sqrt_sum_normSq_le`: Minkowski's inequality for complex vectors.
* `ApproxQEC.exists_recovery_of_kraus_near`: **sufficiency**, `√F_e ≥ 1 - √(δ/M)`.
* `ApproxQEC.exists_approxKL_of_entFidelity`: **necessity**, approximate Knill–Laflamme
  conditions with constant `3 (2 M ε + M² ε²)`.
* `ApproxQEC.exists_complementary_near_const_of_entFidelity`: the complementary channel of an
  approximately invertible channel is close to constant.
-/

open Matrix Finset Capacity

namespace ApproxQEC

/-! ### Hilbert–Schmidt identities -/

section HilbertSchmidt

/-- `‖A‖₂² = Re tr (Aᴴ A)`. -/
theorem hsNormSq_eq_re_trace {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    hsNormSq A = ((Aᴴ * A).trace).re := by
  simp only [hsNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

variable {m k : Type} [Fintype m] [DecidableEq m] [Fintype k]

/-- A channel `G` preserves the Hilbert–Schmidt norm on average:
`∑_r ‖G_r X‖₂² = ‖X‖₂²`. -/
theorem sum_hsNormSq_op_mul {G : KrausFamily m k} (hG : G.IsTP) {n : Type} [Fintype n]
    (X : Matrix m n ℂ) : ∑ r, hsNormSq (G.op r * X) = hsNormSq X := by
  simp only [hsNormSq_eq_re_trace, ← Complex.re_sum, ← trace_sum]
  have h : ∑ r, (G.op r * X)ᴴ * (G.op r * X) = Xᴴ * (∑ r, (G.op r)ᴴ * G.op r) * X := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h, show ∑ r, (G.op r)ᴴ * G.op r = 1 from hG, Matrix.mul_one]

/-- For a channel `G` into a system of dimension `M`, `∑_r |tr (G_r X)|² ≤ M ‖X‖₂²`. -/
theorem sum_normSq_trace_op_mul_le {G : KrausFamily m k} (hG : G.IsTP) (X : Matrix m k ℂ) :
    ∑ r, Complex.normSq (G.op r * X).trace ≤ Fintype.card k * hsNormSq X := by
  rw [← sum_hsNormSq_op_mul hG X, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ ↦ normSq_trace_le _

end HilbertSchmidt

/-- **Minkowski's inequality** for complex vectors, in the form
`√(∑ |u_i|²) ≤ √(∑ |u_i - v_i|²) + √(∑ |v_i|²)`. -/
theorem sqrt_sum_normSq_le {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    √(∑ i, Complex.normSq (u i)) ≤
      √(∑ i, Complex.normSq (u i - v i)) + √(∑ i, Complex.normSq (v i)) := by
  set A := ∑ i, Complex.normSq (u i - v i)
  set B := ∑ i, Complex.normSq (v i)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i ↦ ‖u i - v i‖) (fun i ↦ ‖v i‖)
  have hsq : ∀ i, Complex.normSq (u i) ≤ ‖u i - v i‖ ^ 2 + 2 * (‖u i - v i‖ * ‖v i‖) +
      ‖v i‖ ^ 2 := fun i ↦ by
    rw [Complex.normSq_eq_norm_sq]
    have := norm_add_le (u i - v i) (v i)
    rw [sub_add_cancel] at this
    nlinarith [norm_nonneg (u i), norm_nonneg (u i - v i), norm_nonneg (v i)]
  have hsum : ∑ i, Complex.normSq (u i) ≤ (√A + √B) ^ 2 := by
    calc ∑ i, Complex.normSq (u i)
        ≤ ∑ i, (‖u i - v i‖ ^ 2 + 2 * (‖u i - v i‖ * ‖v i‖) + ‖v i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hsq i
      _ = A + 2 * ∑ i, ‖u i - v i‖ * ‖v i‖ + B := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, A, B, Complex.normSq_eq_norm_sq]
      _ ≤ A + 2 * (√A * √B) + B := by
          have e1 : ∑ i, ‖u i - v i‖ ^ 2 = A := by simp [A, Complex.normSq_eq_norm_sq]
          have e2 : ∑ i, ‖v i‖ ^ 2 = B := by simp [B, Complex.normSq_eq_norm_sq]
          rw [e1, e2] at hcs
          linarith
      _ = (√A + √B) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
          ring
  calc √(∑ i, Complex.normSq (u i)) ≤ √((√A + √B) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √A + √B := Real.sqrt_sq (by positivity)

/-! ### Sufficiency: near an exactly correctable channel -/

section Sufficiency

variable {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

omit [DecidableEq m] in
/-- The entanglement fidelity of `G ∘ F` in Kraus form: `M² F_e = ∑_{r,a} |tr (G_r F_a)|²`. -/
theorem entFidelity_comp_eq (G : KrausFamily m k) (F : KrausFamily k m) :
    entFidelity (G.map ∘ₗ F.map) =
      (∑ p : G.Index × F.Index, Complex.normSq (G.op p.1 * F.op p.2).trace) /
        (Fintype.card k : ℝ) ^ 2 := by
  have hmap : G.map ∘ₗ F.map = (G.comp F).map :=
    LinearMap.ext fun ρ ↦ (KrausFamily.map_comp G F ρ).symm
  rw [hmap, entFidelity_map]
  rfl

/-- **Approximate error correction, sufficiency.** Let `F` be a family of operators
`F_a : L → Q` within Hilbert–Schmidt distance `∑_a ‖F_a - F'_a‖₂² ≤ δ` of the Kraus operators of
a channel `F'` whose complementary channel is constant, `F̂'(ρ) = tr(ρ) ω` (an exactly
correctable channel, Theorem 9.5). Then there is a recovery channel `G` with
`√F_e(G ∘ F) ≥ 1 - √(δ / M)`, where `M` is the dimension of `L`. -/
theorem exists_recovery_of_kraus_near [Nonempty k] {ι : Type} [Fintype ι]
    (K K' : ι → Matrix m k ℂ) (hK' : (⟨ι, K'⟩ : KrausFamily k m).IsTP) {ω : Matrix ι ι ℂ}
    (hω : ∀ ρ, (⟨ι, K'⟩ : KrausFamily k m).complementary ρ = ρ.trace • ω) :
    ∃ G : KrausFamily m k, G.IsTP ∧
      1 - √((∑ a, hsNormSq (K a - K' a)) / Fintype.card k) ≤
        √(entFidelity (G.map ∘ₗ (⟨ι, K⟩ : KrausFamily k m).map)) := by
  obtain ⟨G, hG, hrec⟩ := (KrausFamily.exists_recovery_iff_complementary hK').mpr ⟨ω, hω⟩
  refine ⟨G, hG, ?_⟩
  set M : ℝ := (Fintype.card k : ℝ) with hM
  have hMpos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  set δ := ∑ a, hsNormSq (K a - K' a)
  have hδ : 0 ≤ δ := Finset.sum_nonneg fun a _ ↦ hsNormSq_nonneg _
  -- the exact recovery of `F'` has entanglement fidelity one
  have hexact : ∑ p : G.Index × ι, Complex.normSq (G.op p.1 * K' p.2).trace = M ^ 2 := by
    have h1 : G.map ∘ₗ (⟨ι, K'⟩ : KrausFamily k m).map = LinearMap.id :=
      LinearMap.ext fun ρ ↦ hrec ρ
    have h2 := entFidelity_comp_eq G (⟨ι, K'⟩ : KrausFamily k m)
    rw [h1, entFidelity_id] at h2
    have hM2 : M ^ 2 ≠ 0 := by positivity
    field_simp at h2
    linarith
  have hF := entFidelity_comp_eq G (⟨ι, K⟩ : KrausFamily k m)
  set F := entFidelity (G.map ∘ₗ (⟨ι, K⟩ : KrausFamily k m).map)
  have hF0 : 0 ≤ F := by
    rw [hF]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) (sq_nonneg _)
  have hsumF : ∑ p : G.Index × ι, Complex.normSq (G.op p.1 * K p.2).trace = M ^ 2 * F := by
    rw [hF]
    field_simp
    rfl
  -- the error term
  have herr : ∑ p : G.Index × ι, Complex.normSq (G.op p.1 * (K' p.2 - K p.2)).trace ≤
      M * δ := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have := sum_normSq_trace_op_mul_le hG (K' a - K a)
    have hsym : hsNormSq (K' a - K a) = hsNormSq (K a - K' a) := by
      simp only [hsNormSq, Matrix.sub_apply]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Complex.normSq_neg, neg_sub]
    rwa [hsym] at this
  have hmink := sqrt_sum_normSq_le (fun p : G.Index × ι ↦ (G.op p.1 * K' p.2).trace)
    (fun p ↦ (G.op p.1 * (K' p.2 - K p.2)).trace)
  have hsub : ∀ p : G.Index × ι, (G.op p.1 * K' p.2).trace -
      (G.op p.1 * (K' p.2 - K p.2)).trace = (G.op p.1 * K p.2).trace := fun p ↦ by
    rw [Matrix.mul_sub, trace_sub, sub_sub_cancel]
  simp only [hsub, hexact, hsumF] at hmink
  rw [Real.sqrt_sq hMpos.le, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hMpos.le] at hmink
  have herr' : √(∑ p : G.Index × ι, Complex.normSq (G.op p.1 * (K' p.2 - K p.2)).trace) ≤
      M * √(δ / M) := by
    calc _ ≤ √(M * δ) := Real.sqrt_le_sqrt herr
      _ = M * √(δ / M) := by
        rw [show M * δ = M ^ 2 * (δ / M) by field_simp, Real.sqrt_mul (sq_nonneg M),
          Real.sqrt_sq hMpos.le]
  have : M * 1 ≤ M * (√F + √(δ / M)) := by nlinarith
  have := le_of_mul_le_mul_left this hMpos
  linarith

end Sufficiency

/-! ### Hilbert–Schmidt inequalities -/

section HSInequalities

variable {k : Type} [Fintype k]

/-- `|u + v + w|² ≤ 3 (|u|² + |v|² + |w|²)`. -/
theorem normSq_add_add_le (u v w : ℂ) :
    Complex.normSq (u + v + w) ≤ 3 * (Complex.normSq u + Complex.normSq v + Complex.normSq w) := by
  simp only [Complex.normSq_eq_norm_sq]
  have h1 := norm_add_le (u + v) w
  have h2 := norm_add_le u v
  nlinarith [norm_nonneg (u + v + w), norm_nonneg u, norm_nonneg v, norm_nonneg w,
    sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖u‖ - ‖w‖)]

theorem hsNormSq_add_add_le {n : Type} [Fintype n] (A B C : Matrix n k ℂ) :
    hsNormSq (A + B + C) ≤ 3 * (hsNormSq A + hsNormSq B + hsNormSq C) := by
  simp only [hsNormSq, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x _ ↦ by
    simpa only [Matrix.add_apply] using normSq_add_add_le (A y x) (B y x) (C y x)

/-- A Cauchy–Schwarz bound for scalar combinations of matrices:
`‖∑_r s_r A_r‖₂² ≤ (∑_r |s_r|²) (∑_r ‖A_r‖₂²)`. -/
theorem hsNormSq_sum_smul_le {n ρι : Type} [Fintype n] [Fintype ρι] (s : ρι → ℂ)
    (A : ρι → Matrix n k ℂ) :
    hsNormSq (∑ r, s r • A r) ≤ (∑ r, Complex.normSq (s r)) * ∑ r, hsNormSq (A r) := by
  unfold hsNormSq
  calc ∑ y, ∑ x, Complex.normSq ((∑ r, s r • A r : Matrix n k ℂ) y x)
      ≤ ∑ y, ∑ x, (∑ r, Complex.normSq (s r)) * ∑ r, Complex.normSq (A r y x) :=
        Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x _ ↦ by
          simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
            normSq_sum_mul_le s (fun r ↦ A r y x)
    _ = (∑ r, Complex.normSq (s r)) * ∑ r, ∑ y, ∑ x, Complex.normSq (A r y x) := by
        simp only [← Finset.mul_sum]
        congr 1
        calc ∑ y, ∑ x, ∑ r, Complex.normSq (A r y x) = ∑ y, ∑ r, ∑ x, Complex.normSq (A r y x) :=
              Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
          _ = ∑ r, ∑ y, ∑ x, Complex.normSq (A r y x) := Finset.sum_comm

theorem hsNormSq_conjTranspose {n : Type} [Fintype n] (A : Matrix n k ℂ) :
    hsNormSq Aᴴ = hsNormSq A := by
  unfold hsNormSq
  rw [Finset.sum_comm]
  simp [conjTranspose_apply, Complex.normSq_conj]

/-- A Cauchy–Schwarz bound for sums of products: `‖∑_r B_rᴴ A_r‖₂² ≤ (∑ ‖B_r‖₂²)(∑ ‖A_r‖₂²)`. -/
theorem hsNormSq_sum_conjTranspose_mul_le {n ρι : Type} [Fintype n] [Fintype ρι]
    (A B : ρι → Matrix n k ℂ) :
    hsNormSq (∑ r, (B r)ᴴ * A r) ≤ (∑ r, hsNormSq (B r)) * ∑ r, hsNormSq (A r) := by
  have hentry : ∀ y x, Complex.normSq ((∑ r, (B r)ᴴ * A r) y x) ≤
      (∑ p : ρι × n, Complex.normSq (B p.1 p.2 y)) *
        ∑ p : ρι × n, Complex.normSq (A p.1 p.2 x) := fun y x ↦ by
    have h := normSq_sum_mul_le (fun p : ρι × n ↦ star (B p.1 p.2 y)) (fun p ↦ A p.1 p.2 x)
    simp only [Complex.star_def, Complex.normSq_conj] at h
    convert h using 2
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      Complex.star_def]
  have eB : ∑ y, ∑ p : ρι × n, Complex.normSq (B p.1 p.2 y) = ∑ r, hsNormSq (B r) := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    rfl
  have eA : ∑ x, ∑ p : ρι × n, Complex.normSq (A p.1 p.2 x) = ∑ r, hsNormSq (A r) := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    rfl
  calc hsNormSq (∑ r, (B r)ᴴ * A r)
      ≤ ∑ y, ∑ x, (∑ p : ρι × n, Complex.normSq (B p.1 p.2 y)) *
          ∑ p : ρι × n, Complex.normSq (A p.1 p.2 x) :=
        Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x _ ↦ hentry y x
    _ = (∑ r, hsNormSq (B r)) * ∑ r, hsNormSq (A r) := by
        rw [← Finset.sum_mul_sum, eB, eA]

end HSInequalities

/-! ### Necessity: approximate Knill–Laflamme conditions -/

section Necessity

variable {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- Removing the trace part: `‖X - (tr X / M) 1‖₂² = ‖X‖₂² - |tr X|² / M`. -/
theorem hsNormSq_sub_trace_smul_one (X : Matrix k k ℂ) :
    hsNormSq (X - (X.trace / (Fintype.card k : ℂ)) • (1 : Matrix k k ℂ)) =
      hsNormSq X - Complex.normSq X.trace / Fintype.card k := by
  set c : ℂ := X.trace / (Fintype.card k : ℂ)
  have hrow : ∀ y, ∑ x, Complex.normSq ((X - c • (1 : Matrix k k ℂ)) y x) =
      ∑ x, Complex.normSq (X y x) + (Complex.normSq c - 2 * (X y y * (starRingEnd ℂ) c).re) := by
    intro y
    have h : ∀ x, Complex.normSq ((X - c • (1 : Matrix k k ℂ)) y x) = Complex.normSq (X y x) +
        if x = y then Complex.normSq c - 2 * (X y x * (starRingEnd ℂ) c).re else 0 := by
      intro x
      by_cases hxy : x = y
      · subst hxy
        simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
          Complex.normSq_sub, ite_true]
        ring
      · simp [Ne.symm hxy, hxy]
    rw [Finset.sum_congr rfl fun x _ ↦ h x, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have htot : hsNormSq (X - c • (1 : Matrix k k ℂ)) = hsNormSq X +
      (Fintype.card k * Complex.normSq c - 2 * (X.trace * (starRingEnd ℂ) c).re) := by
    unfold hsNormSq
    simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul]
    rfl
  rw [htot]
  rcases Nat.eq_zero_or_pos (Fintype.card k) with hk | hk
  · have : X.trace = 0 := by
      have : IsEmpty k := Fintype.card_eq_zero_iff.mp hk
      simp [Matrix.trace]
    simp [this, hk, c]
  have hk' : (Fintype.card k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have h1 : Complex.normSq c = Complex.normSq X.trace / (Fintype.card k : ℝ) ^ 2 := by
    simp only [c, Complex.normSq_div, Complex.normSq_natCast, sq]
  have h2 : (X.trace * (starRingEnd ℂ) c).re = Complex.normSq X.trace / Fintype.card k := by
    have : X.trace * (starRingEnd ℂ) c =
        ((Complex.normSq X.trace / (Fintype.card k : ℝ) : ℝ) : ℂ) := by
      simp only [c, map_div₀, map_natCast, ← mul_div_assoc, Complex.mul_conj]
      push_cast
      ring
    rw [this, Complex.ofReal_re]
  rw [h1, h2]
  field_simp
  ring

/-- **Approximate error correction, necessity** (approximate Knill–Laflamme conditions). If a
recovery channel `G` inverts the channel `F : L → Q` with entanglement fidelity
`F_e(G ∘ F) ≥ 1 - ε`, then with `c_{ra} = tr (G_r F_a) / M` and the Gram matrix
`ω_{ab} = ∑_r c_{ra} c_{rb}^*` (positive semidefinite, of trace at least `1 - ε`),
`∑_{a,b} ‖F_bᴴ F_a - ω_{ab} 1‖₂² ≤ 3 (2 M ε + M² ε²)`.
For `ε = 0` these are the Knill–Laflamme conditions of Theorem 2.7. -/
theorem exists_approxKL_of_entFidelity {F : KrausFamily k m} (hF : F.IsTP)
    {G : KrausFamily m k} (hG : G.IsTP) {ε : ℝ} (hε : 1 - ε ≤ entFidelity (G.map ∘ₗ F.map)) :
    ∃ c : G.Index → F.Index → ℂ, 1 - ε ≤ ∑ r, ∑ a, Complex.normSq (c r a) ∧
      ∑ a, ∑ b, hsNormSq ((F.op b)ᴴ * F.op a -
          (∑ r, c r a * star (c r b)) • (1 : Matrix k k ℂ)) ≤
        3 * (2 * Fintype.card k * ε + (Fintype.card k : ℝ) ^ 2 * ε ^ 2) := by
  rcases isEmpty_or_nonempty k with hk | hk
  · refine ⟨fun _ _ ↦ 0, ?_, ?_⟩
    · have : entFidelity (G.map ∘ₗ F.map) = 0 := by simp [entFidelity]
      simp only [map_zero, Finset.sum_const_zero]
      linarith
    · simp [hsNormSq]
  set M : ℝ := (Fintype.card k : ℝ) with hM
  have hMpos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  set c : G.Index → F.Index → ℂ := fun r a ↦ (G.op r * F.op a).trace / (Fintype.card k : ℂ)
  set E : G.Index → F.Index → Matrix k k ℂ := fun r a ↦ G.op r * F.op a - c r a • 1
  have hFe := entFidelity_comp_eq G F
  set Fe := entFidelity (G.map ∘ₗ F.map) with hFe_def
  have hFe0 : 0 ≤ Fe := by
    rw [hFe]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) (sq_nonneg _)
  have hFe1 : Fe ≤ 1 := by
    have hmap : G.map ∘ₗ F.map = (G.comp F).map :=
      LinearMap.ext fun ρ ↦ (KrausFamily.map_comp G F ρ).symm
    rw [hFe_def, hmap]
    exact entFidelity_map_le_one (hG.comp hF)
  have hsumtr : ∑ r, ∑ a, Complex.normSq (G.op r * F.op a).trace = M ^ 2 * Fe := by
    rw [hFe, ← Fintype.sum_prod_type']
    field_simp
    rw [hM]
  have hc : ∑ r, ∑ a, Complex.normSq (c r a) = Fe := by
    have : ∀ r a, Complex.normSq (c r a) = Complex.normSq (G.op r * F.op a).trace / M ^ 2 :=
      fun r a ↦ by simp only [c, Complex.normSq_div, Complex.normSq_natCast, sq, hM]
    simp only [this, ← Finset.sum_div, hsumtr]
    field_simp
  refine ⟨c, hc ▸ hε, ?_⟩
  -- the total weight of the error operators
  have hS : ∑ r, ∑ a, hsNormSq (E r a) = M * (1 - Fe) := by
    have h1 : ∀ r a, hsNormSq (E r a) =
        hsNormSq (G.op r * F.op a) - Complex.normSq (G.op r * F.op a).trace / M :=
      fun r a ↦ hsNormSq_sub_trace_smul_one _
    have h2 : ∑ r, ∑ a, hsNormSq (G.op r * F.op a) = M := by
      rw [Finset.sum_comm]
      simp only [sum_hsNormSq_op_mul hG]
      exact sum_hsNormSq_op hF
    simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_div, h2, hsumtr]
    field_simp
  set S := ∑ r, ∑ a, hsNormSq (E r a)
  have hS0 : 0 ≤ S := by rw [hS]; nlinarith
  -- the decomposition of the Knill–Laflamme defect
  have hdecomp : ∀ a b, (F.op b)ᴴ * F.op a - (∑ r, c r a * star (c r b)) • (1 : Matrix k k ℂ) =
      (∑ r, star (c r b) • E r a) + (∑ r, c r a • (E r b)ᴴ) + ∑ r, (E r b)ᴴ * E r a := by
    intro a b
    have hKL : (F.op b)ᴴ * F.op a = ∑ r, (G.op r * F.op b)ᴴ * (G.op r * F.op a) := by
      have h : (F.op b)ᴴ * F.op a = (F.op b)ᴴ * (∑ r, (G.op r)ᴴ * G.op r) * F.op a := by
        rw [show ∑ r, (G.op r)ᴴ * G.op r = 1 from hG, Matrix.mul_one]
      rw [h, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    have key : ∀ r, (G.op r * F.op b)ᴴ * (G.op r * F.op a) -
        (c r a * star (c r b)) • (1 : Matrix k k ℂ) =
        star (c r b) • E r a + c r a • (E r b)ᴴ + (E r b)ᴴ * E r a := by
      intro r
      have ha : G.op r * F.op a = c r a • 1 + E r a := by simp [E]
      have hb : G.op r * F.op b = c r b • 1 + E r b := by simp [E]
      rw [ha, hb]
      simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        smul_add, smul_smul]
      abel
    rw [hKL, Finset.sum_smul, ← Finset.sum_sub_distrib]
    simp only [key, Finset.sum_add_distrib]
  -- bounding the three parts
  set w : F.Index → ℝ := fun a ↦ ∑ r, Complex.normSq (c r a)
  set e : F.Index → ℝ := fun a ↦ ∑ r, hsNormSq (E r a)
  have hw : ∑ a, w a = Fe := by rw [← hc]; exact Finset.sum_comm
  have he : ∑ a, e a = S := Finset.sum_comm
  have hbound : ∀ a b, hsNormSq ((F.op b)ᴴ * F.op a -
      (∑ r, c r a * star (c r b)) • (1 : Matrix k k ℂ)) ≤
      3 * (w b * e a + w a * e b + e b * e a) := by
    intro a b
    rw [hdecomp]
    refine (hsNormSq_add_add_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have t1 := hsNormSq_sum_smul_le (fun r ↦ star (c r b)) (fun r ↦ E r a)
    have t2 := hsNormSq_sum_smul_le (fun r ↦ c r a) (fun r ↦ (E r b)ᴴ)
    have t3 := hsNormSq_sum_conjTranspose_mul_le (fun r ↦ E r a) (fun r ↦ E r b)
    simp only [Complex.star_def, Complex.normSq_conj, hsNormSq_conjTranspose] at t1 t2
    exact add_le_add (add_le_add t1 t2) t3
  have hsum : ∑ a, ∑ b, (w b * e a + w a * e b + e b * e a) = 2 * Fe * S + S ^ 2 := by
    simp only [Finset.sum_add_distrib]
    have s1 : ∑ a, ∑ b, w b * e a = Fe * S := by
      rw [← hw, ← he, Finset.sum_mul_sum, Finset.sum_comm]
    have s2 : ∑ a, ∑ b, w a * e b = Fe * S := by
      rw [← hw, ← he, Finset.sum_mul_sum]
    have s3 : ∑ a, ∑ b, e b * e a = S ^ 2 := by
      rw [← he, sq, Finset.sum_mul_sum, Finset.sum_comm]
    rw [s1, s2, s3]
    ring
  calc ∑ a, ∑ b, hsNormSq ((F.op b)ᴴ * F.op a - (∑ r, c r a * star (c r b)) • 1)
      ≤ ∑ a, ∑ b, 3 * (w b * e a + w a * e b + e b * e a) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hbound a b
    _ = 3 * (2 * Fe * S + S ^ 2) := by rw [← hsum, Finset.mul_sum]; simp only [Finset.mul_sum]
    _ ≤ 3 * (2 * M * ε + M ^ 2 * ε ^ 2) := by
        have hSε : S ≤ M * ε := by rw [hS]; nlinarith
        have h1 : 2 * Fe * S ≤ 2 * M * ε := by nlinarith
        have h2 : S ^ 2 ≤ M ^ 2 * ε ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ hS0 hSε 2
        nlinarith

/-- **The complementary channel of an approximately invertible channel is close to constant.**
If `F_e(G ∘ F) ≥ 1 - ε` for some recovery channel `G`, there is a positive semidefinite `ω` of
trace at least `1 - ε` (a Gram matrix) such that for every input `ρ`,
`∑_{a,b} |F̂(ρ)_{ab} - tr(ρ) ω_{ab}|² ≤ 3 (2 M ε + M² ε²) ‖ρ‖₂²`: the environment learns
little about the input (the approximate converse of Theorem 9.5). -/
theorem exists_complementary_near_const_of_entFidelity {F : KrausFamily k m} (hF : F.IsTP)
    {G : KrausFamily m k} (hG : G.IsTP) {ε : ℝ} (hε : 1 - ε ≤ entFidelity (G.map ∘ₗ F.map)) :
    ∃ v : G.Index → F.Index → ℂ,
      1 - ε ≤ (Matrix.of fun a b ↦ ∑ r, v r a * star (v r b)).trace.re ∧
      ∀ ρ : Matrix k k ℂ, ∑ a, ∑ b, Complex.normSq (F.complementary ρ a b -
          ρ.trace * ∑ r, v r a * star (v r b)) ≤
        3 * (2 * Fintype.card k * ε + (Fintype.card k : ℝ) ^ 2 * ε ^ 2) * hsNormSq ρ := by
  obtain ⟨c, htr, hKL⟩ := exists_approxKL_of_entFidelity hF hG hε
  refine ⟨c, ?_, fun ρ ↦ ?_⟩
  · have : (Matrix.of fun a b ↦ ∑ r, c r a * star (c r b)).trace.re =
        ∑ r, ∑ a, Complex.normSq (c r a) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.re_sum,
        Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Finset.sum_comm
    rw [this]
    exact htr
  · have hentry : ∀ a b, F.complementary ρ a b - ρ.trace * ∑ r, c r a * star (c r b) =
        (((F.op b)ᴴ * F.op a - (∑ r, c r a * star (c r b)) • (1 : Matrix k k ℂ)) * ρ).trace := by
      intro a b
      rw [KrausFamily.complementary_apply_eq_trace_mul, Matrix.sub_mul, trace_sub,
        Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, mul_comm]
    calc ∑ a, ∑ b, Complex.normSq (F.complementary ρ a b - ρ.trace * ∑ r, c r a * star (c r b))
        ≤ ∑ a, ∑ b, hsNormSq ((F.op b)ᴴ * F.op a -
            (∑ r, c r a * star (c r b)) • (1 : Matrix k k ℂ)) * hsNormSq ρ :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
            rw [hentry]
            exact normSq_trace_mul_le _ _
      _ = (∑ a, ∑ b, hsNormSq ((F.op b)ᴴ * F.op a -
            (∑ r, c r a * star (c r b)) • (1 : Matrix k k ℂ))) * hsNormSq ρ := by
          simp only [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hKL (hsNormSq_nonneg ρ)

end Necessity

end ApproxQEC
