/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.UpperBounds

/-!
# A divergence that contracts quadratically under depolarizing noise, for every channel

Two distances have been used to prove that noisy circuits forget their input. The trace distance
decreases under every channel, but one depolarized qubit shrinks it only by the factor `λ = 1 - q`
(Razborov, arXiv:quant-ph/0310136). The Hilbert–Schmidt distance shrinks by `λ²`, but it decreases
only under unital operations (Kempe, Regev, Unger and de Wolf, arXiv:0802.1464, whose gates on
several qubits are mixtures of unitaries). This file gives a distance with both properties.

**Definition.** `ChiBound S c X M` says that `(Tr W X)² ≤ c Tr (W² M)` for every Hermitian
observable `W` on the qubits `S`. For `X = ρ - σ` and `M = ρ + σ` the least `c` is the `χ²`
divergence of the symmetric logarithmic derivative, in variational form.

**Properties.**

* Two states have the bound `2` for every number of qubits (`chiBound_two`).
* A bound `c` limits the advantage of every test by `√(c / 2)` (`ChiBound.abs_sub_le`).
* Every trace-preserving channel preserves the bound (`ChiBound.map`), by the Kadison–Schwarz
  inequality. The channel may reset qubits, measure them, or prepare new ones.
* **Noise** (`ChiBound.depolSite`). If the bound is `a` on `S` and `b` on `S \ {i}`, then after
  the qubit `i` has been depolarized the bound on `S` is `η a + (1 - η) b` with
  `η = 3 λ² / (1 + 2 λ)`. The other qubits are arbitrary quantum side information.

The noise step comes from one operator inequality. A Hermitian operator `Y` with
`twirl_i Y = 0` satisfies `Y² ≤ 3 twirl_i (Y²)` (`posSemidef_three_twirl_sub`), because `Y` is
minus the sum of its conjugates by the three Pauli matrices on the qubit `i`.

## Relation to the literature

Hirche et al., *Conditional contraction coefficients and their applications to quantum networks*,
arXiv:2608.27171, define the contraction coefficient with quantum side information for general
divergences. For the depolarizing channel they have the bound `λ`, from the Doeblin coefficient,
for every jointly convex divergence. Here the bound is quadratic in `λ`, for this `χ²` divergence.

## Not proved

* The coefficient `η` is not claimed to be optimal. No statement is made about the relative entropy
  or the mutual information.
* The identification of the least `c` with the usual formula for the `χ²` divergence is not used
  and not formalized.
-/

open Matrix Finset FreshAncilla UpperBounds
open scoped ComplexOrder MatrixOrder

namespace ArbitraryGates

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## One-qubit Pauli matrices on the register -/

section Pauli

/-- The Pauli matrix number `j` (`1, X, Y, Z`) on the qubit `i` of the register. -/
def pauliAt (i : ι) (j : Fin 4) : Op ι := siteOp i ((![1, pauliX, pauliY, pauliZ] :
  Fin 4 → Matrix (ZMod 2) (ZMod 2) ℂ) j)

theorem conjTranspose_pauliAt (i : ι) (j : Fin 4) : (pauliAt i j)ᴴ = pauliAt i j := by
  ext x y
  simp only [pauliAt, siteOp, conjTranspose_apply, of_apply]
  by_cases h : Function.update x i 0 = Function.update y i 0
  · rw [ite_eq_left h.symm, ite_eq_left h]
    generalize x i = a
    generalize y i = b
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    fin_cases j <;> rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, sum_zmod_two, h11]
  · simp [h, Ne.symm h]

theorem twirl_eq_sum_pauliAt (i : ι) (A : Op ι) :
    twirl i A = (1 / 4 : ℂ) • ∑ j, pauliAt i j * A * pauliAt i j := by
  ext x y
  rw [Matrix.smul_apply, Matrix.sum_apply]
  have h (j : Fin 4) : pauliAt i j * A * pauliAt i j = pauliAt i j * A * (pauliAt i j)ᴴ := by
    rw [conjTranspose_pauliAt]
  simp_rw [h, pauliAt, siteOp_mul_mul_conjTranspose_apply, twirl_apply, avg, Fin.sum_univ_four,
    sum_zmod_two]
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  generalize x i = a
  generalize y i = b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, sum_zmod_two, h11] <;> ring_nf

theorem pauliAt_mul_self (i : ι) (j : Fin 4) : pauliAt i j * pauliAt i j = 1 := by
  have h : pauliAt i j * pauliAt i j = pauliAt i j * 1 * (pauliAt i j)ᴴ := by
    rw [conjTranspose_pauliAt, Matrix.mul_one]
  rw [h]
  ext x y
  rw [pauliAt, siteOp_mul_mul_conjTranspose_apply]
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hu (a b : ZMod 2) : (1 : Op ι) (Function.update x i a) (Function.update y i b) =
      if a = b then (if Function.update x i 0 = Function.update y i 0 then 1 else 0) else 0 := by
    rw [Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      have : (Function.update x i a = Function.update y i a) ↔
          (Function.update x i 0 = Function.update y i 0) := by
        constructor <;> intro h <;> funext k <;> have := congrFun h k <;>
          by_cases hk : k = i <;> simp_all
      simp [this]
    · rw [ite_eq_right hab, ite_eq_right]
      intro h
      exact hab (by simpa using congrFun h i)
  have hxy : (1 : Op ι) x y =
      if x i = y i then (if Function.update x i 0 = Function.update y i 0 then 1 else 0)
        else 0 := by
    have := hu (x i) (y i)
    rwa [Function.update_eq_self, Function.update_eq_self] at this
  rw [hxy]
  simp_rw [hu]
  generalize x i = a
  generalize y i = b
  fin_cases j <;> rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, sum_zmod_two, h11]

theorem isLocal_siteOp (i : ι) (K : Matrix (ZMod 2) (ZMod 2) ℂ) : IsLocal {i} (siteOp i K) := by
  intro j hj
  have hji : j ≠ i := by simpa using hj
  rw [twirl_eq_self_iff]
  intro x y
  simp only [siteOp, of_apply, Function.update_of_ne hji.symm]
  by_cases h : x j = y j
  · rw [ite_eq_left h]
    congr 1
    refine propext ⟨fun e => ?_, fun e => ?_⟩ <;> funext k <;> have := congrFun e k <;>
      by_cases hk : k = i <;> by_cases hk' : k = j <;> simp_all
  · rw [ite_eq_right h, ite_eq_right]
    intro e
    exact h (by simpa [Function.update_of_ne hji] using congrFun e j)

/-- An operator fixed by the twirl of the qubit `i` commutes with the Pauli matrices on it. -/
theorem pauliAt_commute {i : ι} {V : Op ι} (hV : twirl i V = V) (j : Fin 4) :
    pauliAt i j * V = V * pauliAt i j := by
  have hloc : IsLocal (univ.erase i) V := by
    intro k hk
    have hk' : k = i := by simpa using hk
    subst hk'
    exact hV
  exact (isLocal_siteOp i _).commute_of_disjoint hloc (by simp)

/-- An operator fixed by the twirl of the qubit `i` factors out of the twirl. -/
theorem twirl_mul_left {i : ι} {V : Op ι} (hV : twirl i V = V) (A : Op ι) :
    twirl i (V * A) = V * twirl i A := by
  have hc := pauliAt_commute hV
  rw [twirl_eq_sum_pauliAt, twirl_eq_sum_pauliAt, Matrix.mul_smul, Matrix.mul_sum]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  rw [← Matrix.mul_assoc, hc]
  simp only [Matrix.mul_assoc]

/-- An operator fixed by the twirl of the qubit `i` factors out of the twirl. -/
theorem twirl_mul_right {i : ι} {V : Op ι} (hV : twirl i V = V) (A : Op ι) :
    twirl i (A * V) = twirl i A * V := by
  have h (j : Fin 4) : pauliAt i j * (A * V) * pauliAt i j =
      pauliAt i j * A * pauliAt i j * V := by
    have hc := pauliAt_commute hV j
    generalize pauliAt i j = P at hc ⊢
    calc P * (A * V) * P = P * A * (V * P) := by simp only [Matrix.mul_assoc]
      _ = P * A * P * V := by rw [← hc, ← Matrix.mul_assoc]
  have h2 : ∑ j, pauliAt i j * (A * V) * pauliAt i j =
      (∑ j, pauliAt i j * A * pauliAt i j) * V := by
    rw [Matrix.sum_mul]
    exact sum_congr rfl fun j _ => h j
  rw [twirl_eq_sum_pauliAt, twirl_eq_sum_pauliAt, h2, Matrix.smul_mul]

end Pauli

/-! ## The operator inequality behind the contraction -/

section OperatorInequality

omit [Fintype ι] in
/-- The twirl of a Hermitian operator is Hermitian. -/
theorem isHermitian_twirl [Finite ι] (i : ι) {W : Op ι} (hW : W.IsHermitian) :
    (twirl i W).IsHermitian := by
  have := Fintype.ofFinite ι
  rw [twirl_eq_sum_pauliAt, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sum]
  have h (j : Fin 4) : (pauliAt i j * W * pauliAt i j)ᴴ = pauliAt i j * W * pauliAt i j := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_pauliAt, hW.eq, Matrix.mul_assoc]
  have h4 : star (1 / 4 : ℂ) = 1 / 4 := by simp
  simp only [h, h4]

theorem posSemidef_mul_self {n : Type*} [Fintype n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (A * A).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self A
  rwa [hA.eq] at h

/-- **A Hermitian operator without identity component on the qubit `i`** satisfies
`Y² ≤ 3 twirl_i (Y²)`. Since `∑_j P_j Y P_j = 0`, `Y` is minus the sum of its three conjugates by
`X, Y, Z`, and the square of a sum of three Hermitian operators is at most three times the sum of
the squares. (The bound `4` instead of `3` holds for every positive operator.) -/
theorem posSemidef_three_twirl_sub {i : ι} {Y : Op ι} (hY : Y.IsHermitian)
    (h0 : twirl i Y = 0) : ((3 : ℂ) • twirl i (Y * Y) - Y * Y).PosSemidef := by
  set A : Fin 4 → Op ι := fun j => pauliAt i j * Y * pauliAt i j with hA
  have hAh (j : Fin 4) : (A j).IsHermitian := by
    rw [Matrix.IsHermitian, hA]
    simp only [conjTranspose_mul, conjTranspose_pauliAt, hY.eq, Matrix.mul_assoc]
  have hAA (j : Fin 4) : A j * A j = pauliAt i j * (Y * Y) * pauliAt i j := by
    calc A j * A j = pauliAt i j * Y * (pauliAt i j * pauliAt i j) * Y * pauliAt i j := by
          simp only [hA, Matrix.mul_assoc]
      _ = _ := by rw [pauliAt_mul_self]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have h1 : pauliAt i 0 = (1 : Op ι) := by
    ext x y
    rw [Matrix.one_apply]
    simp only [pauliAt, siteOp, of_apply, Matrix.cons_val_zero, Matrix.one_apply]
    by_cases h : x = y
    · simp [h]
    · by_cases h' : Function.update x i 0 = Function.update y i 0
      · have : x i ≠ y i := by
          intro e
          refine h (funext fun k => ?_)
          by_cases hk : k = i
          · rw [hk, e]
          · simpa [Function.update_of_ne hk] using congrFun h' k
        simp [h, this]
      · simp [h, h']
  have hA0 : A 0 = Y := by simp only [hA, h1, Matrix.one_mul, Matrix.mul_one]
  have hsum : Y = -(A 1 + A 2 + A 3) := by
    have h := h0
    rw [twirl_eq_sum_pauliAt, smul_eq_zero] at h
    have h2 := h.resolve_left (by norm_num)
    rw [Fin.sum_univ_four] at h2
    change A 0 + A 1 + A 2 + A 3 = 0 at h2
    rw [hA0] at h2
    rw [eq_neg_iff_add_eq_zero, ← h2]
    abel
  have ht : twirl i (Y * Y) =
      (1 / 4 : ℂ) • (Y * Y + A 1 * A 1 + A 2 * A 2 + A 3 * A 3) := by
    rw [twirl_eq_sum_pauliAt, Fin.sum_univ_four, ← hAA, ← hAA, ← hAA, ← hAA, hA0]
  have hYY : Y * Y = (A 1 + A 2 + A 3) * (A 1 + A 2 + A 3) := by
    conv_lhs => rw [hsum]
    rw [neg_mul_neg]
  have key : (3 : ℂ) • twirl i (Y * Y) - Y * Y =
      (1 / 4 : ℂ) • ((A 1 - A 2) * (A 1 - A 2) + (A 1 - A 3) * (A 1 - A 3) +
        (A 2 - A 3) * (A 2 - A 3)) := by
    rw [ht, hYY]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    module
  rw [key]
  refine PosSemidef.smul ?_ (by positivity)
  exact ((posSemidef_mul_self ((hAh 1).sub (hAh 2))).add
    (posSemidef_mul_self ((hAh 1).sub (hAh 3)))).add (posSemidef_mul_self ((hAh 2).sub (hAh 3)))

/-- **The contraction coefficient** `η(λ) = 3 λ² / (1 + 2 λ)` of the depolarizing channel that keeps
a qubit with probability `λ`. It is quadratic for small `λ`, while the trace distance contracts
only by `λ`. -/
noncomputable def eta (l : ℝ) : ℝ := 3 * l ^ 2 / (1 + 2 * l)

theorem eta_nonneg {l : ℝ} (h : 0 ≤ l) : 0 ≤ eta l := by unfold eta; positivity

theorem eta_le_self {l : ℝ} (h : 0 ≤ l) (h1 : l ≤ 1) : eta l ≤ l := by
  unfold eta
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem eta_le_one {l : ℝ} (h : 0 ≤ l) (h1 : l ≤ 1) : eta l ≤ 1 := (eta_le_self h h1).trans h1

/-- **The operator inequality.** Split a Hermitian test `W` on the noisy qubit as `V + Y` with
`V = twirl_i W`. The noisy test `(1 - q) W + q V` is the mixture `η W' + (1 - η) V` with
`W' = V + ((1 - q) / η) Y`, and the mixture of the squares is at most the noisy square. -/
theorem posSemidef_depolSite_sq_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (i : ι) {W : Op ι}
    (hW : W.IsHermitian) :
    (depolSite q i (W * W) -
      (((eta (1 - q) : ℝ) : ℂ) •
        ((twirl i W + (((1 - q) / eta (1 - q) : ℝ) : ℂ) • (W - twirl i W)) *
          (twirl i W + (((1 - q) / eta (1 - q) : ℝ) : ℂ) • (W - twirl i W))) +
        ((1 - eta (1 - q) : ℝ) : ℂ) • (twirl i W * twirl i W))).PosSemidef := by
  set V := twirl i W with hV
  set Y := W - V with hYdef
  have hVV : twirl i V = V := twirl_twirl i W
  have hY0 : twirl i Y = 0 := by rw [hYdef, map_sub, hVV, ← hV, sub_self]
  have hYh : Y.IsHermitian := hW.sub (isHermitian_twirl i hW)
  have hWVY : W = V + Y := by rw [hYdef]; abel
  have hP : twirl i (W * W) = V * V + twirl i (Y * Y) := by
    rw [hWVY, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, map_add, map_add, map_add,
      twirl_mul_left hVV, twirl_mul_left hVV, twirl_mul_right hVV, hVV, hY0]
    simp
  have hl : 0 < 1 - q := by linarith
  have he : 0 < eta (1 - q) := by unfold eta; positivity
  set l := 1 - q with hldef
  set c := l / eta l with hc
  have hc1 : eta l * c = l := by rw [hc]; field_simp
  have hc2 : eta l * c * c = (1 + 2 * l) / 3 := by
    rw [hc1, hc, eta]
    field_simp
  have key : depolSite q i (W * W) -
      (((eta l : ℝ) : ℂ) • ((V + (c : ℂ) • Y) * (V + (c : ℂ) • Y)) +
        ((1 - eta l : ℝ) : ℂ) • (V * V)) =
      ((q / 3 : ℝ) : ℂ) • ((3 : ℂ) • twirl i (Y * Y) - Y * Y) := by
    rw [depolSite_apply, hP, ← hldef]
    have hq : q = 1 - l := by rw [hldef]; ring
    have e1 : ((eta l : ℝ) : ℂ) * (c : ℂ) = (l : ℂ) := by exact_mod_cast hc1
    have e2 : (l : ℂ) * (c : ℂ) = (((1 + 2 * l) / 3 : ℝ) : ℂ) := by
      rw [hc1] at hc2
      exact_mod_cast hc2
    conv_lhs => rw [hWVY]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul, e1, e2, ← mul_assoc]
    rw [hq]
    push_cast
    module
  rw [key]
  exact (posSemidef_three_twirl_sub hYh hY0).smul (by exact_mod_cast (by positivity : 0 ≤ q / 3))

end OperatorInequality

/-! ## A distinguishability measure that every channel decreases -/

section ChiBound

/-- `ChiBound S c X M`: every Hermitian observable `W` on the qubits `S` satisfies
`(Tr (W X))² ≤ c Tr (W² M)`. For `X = ρ - σ` and `M = ρ + σ` the least such `c` is the
`χ²`-type divergence of the reduced states on `S` for the symmetric logarithmic derivative,
written in its variational form. No inverse of `M` is needed and the reduced states do not
appear. -/
def ChiBound (S : Finset ι) (c : ℝ) (X M : Op ι) : Prop :=
  ∀ W : Op ι, IsLocal S W → W.IsHermitian → ((W * X).trace.re) ^ 2 ≤ c * (W * W * M).trace.re

theorem re_trace_sq_mul_nonneg {W M : Op ι} (hW : W.IsHermitian) (hM : M.PosSemidef) :
    0 ≤ (W * W * M).trace.re :=
  (posSemidef_mul_self hW).re_trace_mul_nonneg hM

theorem ChiBound.mono_const {S : Finset ι} {c d : ℝ} {X M : Op ι} (h : ChiBound S c X M)
    (hcd : c ≤ d) (hM : M.PosSemidef) : ChiBound S d X M := fun W hW hWh =>
  (h W hW hWh).trans (mul_le_mul_of_nonneg_right hcd (re_trace_sq_mul_nonneg hWh hM))

theorem ChiBound.mono_set {S T : Finset ι} {c : ℝ} {X M : Op ι} (h : ChiBound T c X M)
    (hST : S ⊆ T) : ChiBound S c X M := fun W hW hWh => h W (hW.mono hST) hWh

/-- The Cauchy–Schwarz inequality for a mixture of two bounds. -/
theorem sq_mixture_le {s p v a b x y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : p ^ 2 ≤ a * x) (hv : v ^ 2 ≤ b * y) :
    (s * p + (1 - s) * v) ^ 2 ≤ (s * a + (1 - s) * b) * (s * x + (1 - s) * y) := by
  have h1 : 2 * (p * v) ≤ a * y + b * x := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h2 : p ^ 2 * v ^ 2 ≤ (a * x) * (b * y) :=
      mul_le_mul hp hv (sq_nonneg v) (by positivity)
    nlinarith [sq_nonneg (a * y - b * x)]
  have hs' : 0 ≤ 1 - s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg s),
    mul_le_mul_of_nonneg_left hv (sq_nonneg (1 - s)),
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hs0 hs')]

/-- **The noise step.** If the pair `(X, M)` has the bounds `a` on `S` and `b` on `S \ {i}`, then
after the qubit `i` has been depolarized it has the bound `η a + (1 - η) b` on `S`, with the
quadratic coefficient `η = 3 (1 - q)² / (1 + 2 (1 - q))`: for this divergence the noise is no
better than an erasure of the qubit with probability `1 - η`. The other qubits, of `S` or not,
are arbitrary quantum side information. -/
theorem ChiBound.depolSite {S : Finset ι} {a b q : ℝ} {X M : Op ι} {i : ι} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hM : M.PosSemidef) (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : ChiBound S a X M)
    (hSi : ChiBound (S.erase i) b X M) :
    ChiBound S (eta (1 - q) * a + (1 - eta (1 - q)) * b) (depolSite q i X) (depolSite q i M) := by
  intro W hW hWh
  have hVloc := hW.twirl_erase i
  have hVh := isHermitian_twirl i hWh
  rw [trace_mul_depolSite, trace_mul_depolSite]
  rcases eq_or_lt_of_le hq1 with rfl | hq
  · have h0 : eta (1 - 1) = 0 := by simp [eta]
    rw [h0, ← twirl_eq_depolSite_one, ← twirl_eq_depolSite_one]
    refine (hSi _ hVloc hVh).trans ?_
    rw [zero_mul, zero_add, sub_zero, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ hb
    have hsq := isHermitian_twirl i hWh
    have hps : (twirl i (W * W) - twirl i W * twirl i W).PosSemidef := by
      have hVV : twirl i (twirl i W) = twirl i W := twirl_twirl i W
      have h : twirl i ((W - twirl i W) * (W - twirl i W)) =
          twirl i (W * W) - twirl i W * twirl i W := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, map_sub, map_sub, map_sub,
          twirl_mul_left hVV, twirl_mul_left hVV, twirl_mul_right hVV, hVV]
        abel
      rw [← h]
      exact posSemidef_twirl i (posSemidef_mul_self (hWh.sub hsq))
    have := hps.re_trace_mul_nonneg hM
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at this
    linarith
  · set s := eta (1 - q) with hs
    have hl : 0 < 1 - q := by linarith
    have hs0 : 0 < s := by rw [hs]; unfold eta; positivity
    have hs1 : s ≤ 1 := eta_le_one hl.le (by linarith)
    set V := twirl i W with hV
    set Wa := V + (((1 - q) / s : ℝ) : ℂ) • (W - V) with hWa
    have hWaloc : IsLocal S Wa := by
      intro j hj
      have h1 : twirl j V = V := by rw [hV, twirl_comm, hW j hj]
      rw [hWa, map_add, map_smul, map_sub, h1, hW j hj]
    have hWah : Wa.IsHermitian := by
      refine hVh.add ?_
      rw [Matrix.IsHermitian, conjTranspose_smul, (hWh.sub hVh).eq]
      simp
    have hsplit : FreshAncilla.depolSite q i W = (s : ℂ) • Wa + ((1 - s : ℝ) : ℂ) • V := by
      have e : (s : ℂ) * (((1 - q) / s : ℝ) : ℂ) = ((1 - q : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        field_simp
      rw [depolSite_apply, ← hV, hWa, smul_add, smul_smul, e]
      push_cast
      module
    have hsq := (posSemidef_depolSite_sq_sub hq0 hq i hWh).re_trace_mul_nonneg hM
    rw [← hs, ← hV, ← hWa] at hsq
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, trace_sub, trace_add, trace_smul,
      Complex.sub_re, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul] at hsq
    rw [hsplit]
    simp only [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, Complex.add_re,
      smul_eq_mul, Complex.re_ofReal_mul]
    refine (sq_mixture_le hs0.le hs1 ha hb (re_trace_sq_mul_nonneg hWah hM)
      (re_trace_sq_mul_nonneg hVh hM) (hS Wa hWaloc hWah) (hSi V hVloc hVh)).trans ?_
    refine mul_le_mul_of_nonneg_left (by linarith) ?_
    have : 0 ≤ 1 - s := by linarith
    positivity

/-- **Data processing.** A trace-preserving channel whose Heisenberg picture maps observables on
`S` to observables on `T` turns a bound on `T` into the same bound on `S`. The channel need not be
unital or a mixture of unitaries. -/
theorem ChiBound.map {S T : Finset ι} {c : ℝ} {X M : Op ι}
    {K : KrausFamily (ι → ZMod 2) (ι → ZMod 2)} (hK : K.IsTP) (hc : 0 ≤ c) (hM : M.PosSemidef)
    (hloc : ∀ W, IsLocal S W → IsLocal T (K.adjoint.map W)) (h : ChiBound T c X M) :
    ChiBound S c (K.map X) (K.map M) := by
  intro W hW hWh
  have hEh : (K.adjoint.map W).IsHermitian := by
    rw [KrausFamily.map_apply, Matrix.IsHermitian, conjTranspose_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hWh.eq,
      Matrix.mul_assoc]
  have hdual (A Z : Op ι) : (A * K.map Z).trace = (K.adjoint.map A * Z).trace := by
    rw [trace_mul_comm, KrausFamily.trace_map_mul, trace_mul_comm]
  rw [hdual, hdual]
  refine (h _ (hloc W hW) hEh).trans (mul_le_mul_of_nonneg_left ?_ hc)
  -- the Kadison–Schwarz inequality
  have h2 : (K.adjoint.map (W * W) - K.adjoint.map W * K.adjoint.map W).PosSemidef := by
    set E := K.adjoint.map W with hE
    have hEsum : ∑ j, (K.op j)ᴴ * W * K.op j = E := by
      simp [hE, KrausFamily.map_apply, KrausFamily.adjoint]
    have h1 : ∑ j, (K.op j)ᴴ * K.op j = (1 : Op ι) := KrausFamily.isTP_iff_effect_eq_one.1 hK
    have e : K.adjoint.map (W * W) - E * E =
        ∑ j, (W * K.op j - K.op j * E)ᴴ * (W * K.op j - K.op j * E) := by
      have ej (j : K.Index) : (W * K.op j - K.op j * E)ᴴ * (W * K.op j - K.op j * E) =
          (K.op j)ᴴ * (W * W) * K.op j - (K.op j)ᴴ * W * K.op j * E -
            E * ((K.op j)ᴴ * W * K.op j) + E * ((K.op j)ᴴ * K.op j) * E := by
        rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hWh.eq, hEh.eq]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel
      simp_rw [ej]
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← Matrix.sum_mul, ← Matrix.sum_mul,
        ← Matrix.mul_sum, ← Matrix.mul_sum, hEsum, h1, Matrix.mul_one]
      simp [KrausFamily.map_apply, KrausFamily.adjoint]
    rw [e]
    exact posSemidef_sum _ fun j _ => posSemidef_conjTranspose_mul_self _
  have := h2.re_trace_mul_nonneg hM
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at this
  linarith

/-- Two states have the bound `2` on every set of qubits, whatever the number of qubits. -/
theorem chiBound_two {ρ σ : Op ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) (S : Finset ι) : ChiBound S 2 (ρ - σ) (ρ + σ) := by
  have key {τ : Op ι} (hτ : τ.PosSemidef) (h1 : τ.trace = 1) {W : Op ι} (hW : W.IsHermitian) :
      ((W * τ).trace.re) ^ 2 ≤ (W * W * τ).trace.re := by
    set w := (W * τ).trace.re with hw
    have hh : (W - (w : ℂ) • (1 : Op ι)).IsHermitian := by
      refine hW.sub ?_
      rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one]
      simp
    have h := (posSemidef_mul_self hh).re_trace_mul_nonneg hτ
    have e : ((W - (w : ℂ) • (1 : Op ι)) * (W - (w : ℂ) • (1 : Op ι))) * τ =
        W * W * τ - ((2 * w : ℝ) : ℂ) • (W * τ) + ((w * w : ℝ) : ℂ) • τ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      push_cast
      module
    rw [e, trace_add, trace_sub, trace_smul, trace_smul, h1, Complex.add_re, Complex.sub_re,
      smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.one_re,
      ← hw] at h
    nlinarith
  intro W _ hWh
  have h1 := key hρ hρ1 hWh
  have h2 := key hσ hσ1 hWh
  rw [Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, Complex.sub_re, Complex.add_re]
  nlinarith [sq_nonneg ((W * ρ).trace.re + (W * σ).trace.re)]

/-- A bound `c` limits the advantage of every test on `S`. -/
theorem ChiBound.abs_sub_le {S : Finset ι} {c : ℝ} {ρ σ : Op ι} (h : ChiBound S c (ρ - σ) (ρ + σ))
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    (hc : 0 ≤ c) {E : Op ι} (hE : IsLocal S E) (hEe : IsEffect E) :
    |(E * ρ).trace.re - (E * σ).trace.re| ≤ √(c / 2) := by
  have hEh : E.IsHermitian := hEe.1.isHermitian
  have h1h : (1 : Op ι).IsHermitian := Matrix.isHermitian_one
  have hWh : (E - (1 - E)).IsHermitian := hEh.sub (h1h.sub hEh)
  have hWloc : IsLocal S (E - (1 - E)) := by
    intro i hi
    rw [map_sub, map_sub, twirl_one, hE i hi]
  have h1 := h _ hWloc hWh
  have hX : ((E - (1 - E)) * (ρ - σ)).trace.re = 2 * ((E * ρ).trace.re - (E * σ).trace.re) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, trace_sub, Complex.sub_re, hρ1,
      hσ1]
    ring
  -- `1 - (2 E - 1)² = 2 (E (1 - E) + (1 - E) E) ≥ 0`
  have hsq : (1 - (E - (1 - E)) * (E - (1 - E))).PosSemidef := by
    have e : 1 - (E - (1 - E)) * (E - (1 - E)) =
        (4 : ℂ) • (E * (1 - E) * E + (1 - E) * E * (1 - E)) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      module
    rw [e]
    refine PosSemidef.smul (PosSemidef.add ?_ ?_) (by positivity)
    · have := hEe.2.conjTranspose_mul_mul_same E
      rwa [hEh.eq] at this
    · have := hEe.1.conjTranspose_mul_mul_same (1 - E)
      rwa [(h1h.sub hEh).eq] at this
  have h2 := hsq.re_trace_mul_nonneg (hρ.add hσ)
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, trace_add, hρ1, hσ1,
    show ((1 : ℂ) + 1).re = 2 by norm_num] at h2
  rw [hX] at h1
  refine Real.abs_le_sqrt ?_
  nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.1 h2) hc]

end ChiBound

end ArbitraryGates
