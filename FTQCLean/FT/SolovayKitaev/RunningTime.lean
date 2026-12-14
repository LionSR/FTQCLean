/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SolovayKitaev.SpecialUnitary

/-!
# The classical running time of the Solovay–Kitaev algorithm

Theorem 15.1 of Gottesman's book (2026 draft, Section 15.1.2) also asserts that the
approximating sequence "can be found via a classical algorithm running for time
`O(polylog(1/δ))`". This file states and proves that claim in an explicit cost model.

**The cost model.** The algorithm `skApproxM` (`FTQCLean.FT.SolovayKitaev.SpecialUnitary`)
calls two oracles: `base`, which returns a word of the fixed initial `(L₀, ε₀)`-net, and
`decomp`, which writes an element near `1` as a product of `m` balanced commutators. For a fixed
dimension `D` and a fixed initial net both are constant-time operations (a lookup in a finite
table, and the diagonalization of a `D × D` matrix followed by `m` explicit `SU(2)` solutions);
we charge them abstract constants `cb` and `cd`. Every product or inverse of two `D × D`
matrices costs `1`. The instrumented algorithm `skRun` returns the word, its product (cached,
so that no word is ever re-multiplied), and the number `ops` of charged operations. Writing the
output word costs its length.

**Results.**

* `skRun_word`, `skRun_mat`: `skRun` computes exactly `skApproxM`, and its cached matrix is the
  product of the word.
* `skRun_ops_le`: `ops ≤ A (2m + 1)^k` at depth `k` (`2m + 1` recursive calls per level); for
  `m = 1` this is the `O(log^{log 3 / log (3/2)} (1/ε)) = O(log^{2.71} (1/ε))` operation count of
  Dawson–Nielsen, Section 5.
* `solovayKitaev_specialUnitary_runningTime`: **Theorem 15.1 with its running time**: for a
  dense inverse-closed gate set in `SU(D)`, `D ≥ 2`, the depth `k` can be chosen from `ε` alone so
  that the output is `ε`-accurate, has length `O(log^{κ} (1/ε))`, `κ = log (4D - 3)/log (3/2)`,
  and is computed with `O(log^{κ'} (1/ε))` charged operations, `κ' = log (2D - 1)/log (3/2)`;
  hence total time (operations plus writing the output) `O(log^{κ} (1/ε)) = O(polylog (1/ε))`.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.1.2, Theorem 15.1; C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev algorithm*,
Quantum Inf. Comput. 6 (2006), 81–95, Section 5.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace SolovayKitaev

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

section RunningTime

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The output of the instrumented algorithm: the word, its (cached) product, and the number of
charged operations. -/
structure SKRun (n : Type*) [Fintype n] [DecidableEq n] where
  /-- The output word. -/
  word : List SU[n]
  /-- The cached product of the word. -/
  mat : SU[n]
  /-- The number of charged operations. -/
  ops : ℕ

/-- **The instrumented Solovay–Kitaev algorithm.** At depth `0` it looks up the base word
(cost `cb`) and multiplies it out (cost its length). At depth `k + 1` it runs depth `k` on `U`,
forms `Δ = U U'⁻¹` (two matrix operations), decomposes `Δ` (cost `cd`), runs depth `k` on the
`2m` factors, and assembles `[Ṽ₁, W̃₁] ⋯ [Ṽ_m, W̃_m] U'` from the cached products (five
operations per commutator, `m` products and one final product). -/
def skRun {m : ℕ} (base : SU[n] → List SU[n]) (decomp : SU[n] → Fin m → SU[n] × SU[n])
    (cb cd : ℕ) : ℕ → SU[n] → SKRun n
  | 0, U => ⟨base U, (base U).prod, cb + (base U).length⟩
  | k + 1, U =>
    let r₀ := skRun base decomp cb cd k U
    let VW := decomp (U * r₀.mat⁻¹)
    let rV := fun i => skRun base decomp cb cd k (VW i).1
    let rW := fun i => skRun base decomp cb cd k (VW i).2
    ⟨skCombineM (fun i => (rV i).word) (fun i => (rW i).word) r₀.word,
      (List.ofFn fun i => (rV i).mat * (rW i).mat * (rV i).mat⁻¹ * (rW i).mat⁻¹).prod *
        r₀.mat,
      r₀.ops + ∑ i, ((rV i).ops + (rW i).ops) + (cd + 6 * m + 3)⟩

/-- `skRun` computes the Solovay–Kitaev word `skApproxM`, and caches its product. -/
theorem skRun_word_mat {m : ℕ} (base : SU[n] → List SU[n])
    (decomp : SU[n] → Fin m → SU[n] × SU[n]) (cb cd : ℕ) (k : ℕ) (U : SU[n]) :
    (skRun base decomp cb cd k U).word = skApproxM base decomp k U ∧
      (skRun base decomp cb cd k U).mat = (skApproxM base decomp k U).prod := by
  induction k generalizing U with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hU := ih U
    have hV := fun i => ih (decomp (U * (skRun base decomp cb cd k U).mat⁻¹) i).1
    have hW := fun i => ih (decomp (U * (skRun base decomp cb cd k U).mat⁻¹) i).2
    refine ⟨?_, ?_⟩
    · change skCombineM _ _ _ = _
      rw [skApproxM_succ, ← hU.2, ← hU.1]
      congr 1
      · funext i; exact (hV i).1
      · funext i; exact (hW i).1
    · change _ * _ = _
      rw [skApproxM_succ, prod_skCombineM, ← hU.2]
      refine congrArg (· * _) (congrArg List.prod (congrArg List.ofFn (funext fun i => ?_)))
      simp only [(hV i).2, (hW i).2]

theorem skRun_word {m : ℕ} (base : SU[n] → List SU[n])
    (decomp : SU[n] → Fin m → SU[n] × SU[n]) (cb cd : ℕ) (k : ℕ) (U : SU[n]) :
    (skRun base decomp cb cd k U).word = skApproxM base decomp k U :=
  (skRun_word_mat base decomp cb cd k U).1

theorem skRun_mat {m : ℕ} (base : SU[n] → List SU[n])
    (decomp : SU[n] → Fin m → SU[n] × SU[n]) (cb cd : ℕ) (k : ℕ) (U : SU[n]) :
    (skRun base decomp cb cd k U).mat = (skRun base decomp cb cd k U).word.prod := by
  rw [skRun_word]; exact (skRun_word_mat base decomp cb cd k U).2

/-- **Operation count**: with `2m + 1` recursive calls per level, depth `k` costs at most
`(cb + L₀ + cd + 6m + 3) (2m + 1)^k` charged operations (for `m ≥ 1`). -/
theorem skRun_ops_le {m : ℕ} (hm : 1 ≤ m) {base : SU[n] → List SU[n]} {L₀ : ℕ}
    (hbase : ∀ U, (base U).length ≤ L₀) (decomp : SU[n] → Fin m → SU[n] × SU[n])
    (cb cd : ℕ) (k : ℕ) (U : SU[n]) :
    (skRun base decomp cb cd k U).ops ≤ (cb + L₀ + (cd + 6 * m + 3)) * (2 * m + 1) ^ k := by
  set R := cd + 6 * m + 3
  set A := cb + L₀ + R
  suffices h : ∀ k U, (skRun base decomp cb cd k U).ops + R ≤ A * (2 * m + 1) ^ k by
    exact le_trans (Nat.le_add_right _ _) (h k U)
  intro k
  induction k with
  | zero =>
    intro U
    change cb + (base U).length + R ≤ A * (2 * m + 1) ^ 0
    have := hbase U
    simp only [A, pow_zero, mul_one]
    omega
  | succ k ih =>
    intro U
    set X := A * (2 * m + 1) ^ k
    change (skRun base decomp cb cd k U).ops +
        ∑ i, ((skRun base decomp cb cd k
          (decomp (U * (skRun base decomp cb cd k U).mat⁻¹) i).1).ops +
        (skRun base decomp cb cd k
          (decomp (U * (skRun base decomp cb cd k U).mat⁻¹) i).2).ops) + R + R ≤
      A * (2 * m + 1) ^ (k + 1)
    have h0 := ih U
    have hsum : ∑ i, ((skRun base decomp cb cd k
          (decomp (U * (skRun base decomp cb cd k U).mat⁻¹) i).1).ops +
        (skRun base decomp cb cd k
          (decomp (U * (skRun base decomp cb cd k U).mat⁻¹) i).2).ops) + m * (2 * R) ≤
        m * (2 * X) := by
      have : ∀ i : Fin m, (skRun base decomp cb cd k
          (decomp (U * (skRun base decomp cb cd k U).mat⁻¹) i).1).ops +
        (skRun base decomp cb cd k
          (decomp (U * (skRun base decomp cb cd k U).mat⁻¹) i).2).ops + 2 * R ≤ 2 * X := by
        intro i
        have h1 := ih (decomp (U * (skRun base decomp cb cd k U).mat⁻¹) i).1
        have h2 := ih (decomp (U * (skRun base decomp cb cd k U).mat⁻¹) i).2
        omega
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => this i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hs
      exact hs
    rw [pow_succ, ← mul_assoc]
    change _ ≤ X * (2 * m + 1)
    have hmR : R ≤ m * R := Nat.le_mul_of_pos_left R hm
    nlinarith

/-- The total running time (charged operations plus writing the output word) at depth `k` is
at most `(cb + 2 L₀ + cd + 6m + 3) (4m + 1)^k`. -/
theorem skRun_time_le {m : ℕ} (hm : 1 ≤ m) {base : SU[n] → List SU[n]} {L₀ : ℕ}
    (hbase : ∀ U, (base U).length ≤ L₀) (decomp : SU[n] → Fin m → SU[n] × SU[n])
    (cb cd : ℕ) (k : ℕ) (U : SU[n]) :
    (skRun base decomp cb cd k U).ops + (skRun base decomp cb cd k U).word.length ≤
      (cb + 2 * L₀ + (cd + 6 * m + 3)) * (4 * m + 1) ^ k := by
  have h1 := skRun_ops_le hm hbase decomp cb cd k U
  have h2 := length_skApproxM_le hbase decomp k U
  rw [← skRun_word base decomp cb cd k U] at h2
  have h3 : (2 * m + 1) ^ k ≤ (4 * m + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have h4 := Nat.mul_le_mul_left (cb + L₀ + (cd + 6 * m + 3)) h3
  nlinarith

end RunningTime

/-! ### Theorem 15.1 with its running time -/

section Theorem

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exponent `log (2m + 1) / log (3/2)` of the operation count (`≈ 2.71` for `m = 1`). -/
noncomputable def skOpsExponent (m : ℕ) : ℝ :=
  Real.log (2 * m + 1) / Real.log (3 / 2)

theorem skOpsExponent_nonneg (m : ℕ) : 0 ≤ skOpsExponent m :=
  div_nonneg (Real.log_nonneg (by have := m.cast_nonneg (α := ℝ); linarith))
    (Real.log_pos (by norm_num)).le

/-- **Theorem 15.1 (Solovay–Kitaev) for `SU(D)`, with the running time of the algorithm.**
Let `S ⊆ SU(n)`, `D = card n ≥ 2`, be inverse-closed with words dense in `SU(n)`, and put
`m = D - 1`. There are fixed oracles `base`, `decomp` such that for every pair of oracle costs
`cb, cd` there is a constant `K` with the following property: for every `ε ∈ (0, 1/2]` there is a
depth `k` (depending on `ε` only) such that for every `U ∈ SU(n)` the run
`skRun base decomp cb cd k U` outputs a word over `S` whose cached product is `ε`-close to `U`,
of length at most `K log^{κ_m} (1/ε)`, computed with at most `K log^{κ'_m} (1/ε)` charged
operations, `κ_m = log (4m + 1)/log (3/2)` and `κ'_m = log (2m + 1)/log (3/2)`. -/
theorem solovayKitaev_specialUnitary_runningTime (hn : 2 ≤ Fintype.card n) {S : Set SU[n]}
    (hS : IsInvClosed S) (hdense : Dense (Subgroup.closure S : Set SU[n])) :
    ∃ (base : SU[n] → List SU[n]) (decomp : SU[n] → Fin (Fintype.card n - 1) → SU[n] × SU[n]),
      ∀ cb cd : ℕ, ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ k : ℕ, ∀ U : SU[n],
        IsWord S (skRun base decomp cb cd k U).word ∧
        (skRun base decomp cb cd k U).mat = (skRun base decomp cb cd k U).word.prod ∧
        ‖(((skRun base decomp cb cd k U).mat : SU[n]) : Matrix n n ℂ) - U‖ < ε ∧
        ((skRun base decomp cb cd k U).word.length : ℝ) ≤
          K * Real.log (1 / ε) ^ skExponentM (Fintype.card n - 1) ∧
        ((skRun base decomp cb cd k U).ops : ℝ) ≤
          K * Real.log (1 / ε) ^ skOpsExponent (Fintype.card n - 1) := by
  set m := Fintype.card n - 1
  have hm : 1 ≤ m := by omega
  set c := skConstM m 1
  have hc1 : 1 ≤ c := one_le_skConstM _ _
  have hc2 : 0 < c ^ 2 := by positivity
  set ε₀ : ℝ := 1 / (2 * c ^ 2)
  have hε₀ : 0 < ε₀ := by positivity
  have hε₀r : ε₀ ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hsmall : c ^ 2 * ε₀ < 1 := by
    simp only [ε₀]; field_simp; norm_num
  obtain ⟨L₀, hnet⟩ := exists_isNet_of_dense hS hdense hε₀
  choose base hbaseS hbaseL hbaseε using hnet
  obtain ⟨decomp, hdecomp⟩ := (hasCommProducts_specialUnitary (n := n)).exists_decomp
  refine ⟨base, decomp, fun cb cd => ?_⟩
  set a := Real.log (1 / (c ^ 2 * ε₀))
  have hx₀ : 0 < c ^ 2 * ε₀ := by positivity
  have ha : 0 < a := Real.log_pos (by rw [lt_one_div (by norm_num) hx₀]; simpa using hsmall)
  set A : ℝ := ((cb + L₀ + (cd + 6 * m + 3) : ℕ) : ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  set K₁ : ℝ := L₀ * (1 / Real.log 2 ^ skExponentM m + (4 * m + 1) / a ^ skExponentM m)
  set K₂ : ℝ := A * (1 / Real.log 2 ^ skOpsExponent m + (2 * m + 1) / a ^ skOpsExponent m)
  refine ⟨max K₁ K₂, fun ε hε hε2 => ?_⟩
  obtain ⟨k, hkε, hkb⟩ := exists_skDepth hc1 hε₀ hsmall hε (by linarith)
  refine ⟨k, fun U => ?_⟩
  have hℓ2 : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_one_div (by norm_num) hε]; linarith)
  have hℓ : 0 ≤ Real.log (1 / ε) := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hℓ2
  have hword := skRun_word base decomp cb cd k U
  refine ⟨?_, skRun_mat base decomp cb cd k U, ?_, ?_, ?_⟩
  · rw [hword]; exact isWord_skApproxM hS hbaseS decomp k U
  · rw [skRun_mat, hword]
    exact (norm_prod_skApproxM_sub_le hbaseε zero_le_one hdecomp hε₀.le hε₀r hsmall.le k
      U).trans_lt hkε
  · rw [hword]
    have hlen : ((skApproxM base decomp k U).length : ℝ) ≤ (4 * m + 1 : ℝ) ^ k * L₀ := by
      exact_mod_cast length_skApproxM_le hbaseL decomp k U
    have hb : (1 : ℝ) ≤ 4 * m + 1 := by have := m.cast_nonneg (α := ℝ); linarith
    have h1 := hkb _ hb
    have h2 := one_add_mul_div_rpow_le (b := (4 * m + 1 : ℝ)) ha (by linarith)
      (skExponentM_nonneg m) hℓ2
    have hK : K₁ ≤ max K₁ K₂ := le_max_left _ _
    have hpow : 0 ≤ Real.log (1 / ε) ^ skExponentM m := Real.rpow_nonneg hℓ _
    calc ((skApproxM base decomp k U).length : ℝ) ≤ (4 * m + 1 : ℝ) ^ k * L₀ := hlen
      _ ≤ (1 + (4 * m + 1) * (Real.log (1 / ε) / a) ^ (Real.log (4 * m + 1) /
            Real.log (3 / 2))) * L₀ := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ ≤ ((1 / Real.log 2 ^ skExponentM m + (4 * m + 1) / a ^ skExponentM m) *
            Real.log (1 / ε) ^ skExponentM m) * L₀ :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ = K₁ * Real.log (1 / ε) ^ skExponentM m := by simp only [K₁]; ring
      _ ≤ max K₁ K₂ * Real.log (1 / ε) ^ skExponentM m := mul_le_mul_of_nonneg_right hK hpow
  · have hops : ((skRun base decomp cb cd k U).ops : ℝ) ≤ A * (2 * m + 1 : ℝ) ^ k := by
      have := skRun_ops_le hm hbaseL decomp cb cd k U
      simp only [A]
      exact_mod_cast this
    have hb : (1 : ℝ) ≤ 2 * m + 1 := by have := m.cast_nonneg (α := ℝ); linarith
    have h1 := hkb _ hb
    have h2 := one_add_mul_div_rpow_le (b := (2 * m + 1 : ℝ)) ha (by linarith)
      (skOpsExponent_nonneg m) hℓ2
    have hK : K₂ ≤ max K₁ K₂ := le_max_right _ _
    have hpow : 0 ≤ Real.log (1 / ε) ^ skOpsExponent m := Real.rpow_nonneg hℓ _
    calc ((skRun base decomp cb cd k U).ops : ℝ) ≤ A * (2 * m + 1 : ℝ) ^ k := hops
      _ ≤ A * (1 + (2 * m + 1) * (Real.log (1 / ε) / a) ^ (Real.log (2 * m + 1) /
            Real.log (3 / 2))) := mul_le_mul_of_nonneg_left h1 hA
      _ ≤ A * ((1 / Real.log 2 ^ skOpsExponent m + (2 * m + 1) / a ^ skOpsExponent m) *
            Real.log (1 / ε) ^ skOpsExponent m) := mul_le_mul_of_nonneg_left h2 hA
      _ = K₂ * Real.log (1 / ε) ^ skOpsExponent m := by simp only [K₂]; ring
      _ ≤ max K₁ K₂ * Real.log (1 / ε) ^ skOpsExponent m := mul_le_mul_of_nonneg_right hK hpow

end Theorem

end SolovayKitaev
