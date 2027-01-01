/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Algebraic.HermitianConstruction
import FTQCLean.Classical.Algebraic.QuantumReedSolomon
import FTQCLean.Stabilizer.Qudit.FieldSingleton

/-!
# Quantum MDS codes of length `q²` from Hermitian Reed–Solomon codes

Over `𝔽_{q²}` with the involution `σ x = x ^ q`, the full-length Reed–Solomon code `RS_k`
(evaluations at all `q²` points of polynomials of degree `< k`) is Hermitian self-orthogonal for
`k ≤ q - 1`: for `f, g` of degree `< k`, `∑_a f(a)^q g(a)` is the sum over `𝔽_{q²}` of a
polynomial of degree at most `(q + 1)(k - 1) < q² - 1`. Its Hermitian dual is `σ(RS_k^⊥) =
σ(RS_{q²-k})`, whose nonzero words have weight at least `k + 1`. The Hermitian construction then
gives the `[[q², q² - 2k, k + 1]]_q` quantum MDS codes (Grassl, Beth and Rötteler, *On optimal
quantum codes*, Int. J. Quantum Inf. 2 (2004); Ketkar et al., IEEE Trans. Inf. Theory 52 (2006),
Theorem 47), of length `q²` instead of the length `q` of the Euclidean construction
(`ReedSolomon.exists_quantumMDS_field`).

## Main statements

* `ReedSolomon.le_hermitianDual_full`: `RS_k ⊆ RS_k^{⊥h}` for `k ≤ q - 1`.
* `ReedSolomon.le_hammingNorm_hermitianDual`: the nonzero words of `RS_k^{⊥h}` have weight at
  least `k + 1`.
* `ReedSolomon.exists_quantumMDS_hermitian_field`,
  `ReedSolomon.exists_quantumMDS_hermitian_even`: the `[[q², q² - 2k, ≥ k + 1]]_q` codes.
-/

open Finset Module Polynomial

namespace ReedSolomon

variable {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L] [Algebra K L]

/-- The Frobenius `x ↦ x ^ q` of `L / K`, as a `K`-algebra map. -/
noncomputable def frob : L →ₐ[K] L := (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toAlgHom

theorem frob_apply (x : L) : frob (K := K) x = x ^ Fintype.card K := rfl

theorem card_eq_sq (hL : finrank K L = 2) : Fintype.card L = Fintype.card K ^ 2 := by
  rw [← hL, Module.card_eq_pow_finrank (K := K)]

theorem frob_frob (hL : finrank K L = 2) (x : L) : frob (K := K) (frob (K := K) x) = x := by
  rw [frob_apply, frob_apply, ← pow_mul, ← sq, ← card_eq_sq hL, FiniteField.pow_card]

theorem exists_frob_ne (hL : finrank K L = 2) : ∃ β : L, frob (K := K) β ≠ β := by
  by_contra h
  push Not at h
  have h1 : FiniteField.frobeniusAlgEquivOfAlgebraic K L = 1 := AlgEquiv.ext h
  have h2 := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L
  rw [h1, orderOf_one, hL] at h2
  exact absurd h2 (by norm_num)

/-- **Hermitian self-orthogonality of Reed–Solomon codes.** -/
theorem le_hermitianDual_full (hL : finrank K L = 2) {k : ℕ} (hk : k + 1 ≤ Fintype.card K) :
    reedSolomon (id : L → L) k ≤
      (reedSolomon (id : L → L) k).hermitianDual (frob (K := K) (L := L) : L →+* L) := by
  intro y hy
  rw [LinearCode.mem_hermitianDual]
  intro x hx
  obtain ⟨f, hf, hfx⟩ := mem_reedSolomon.1 hx
  obtain ⟨g, hg, hgy⟩ := mem_reedSolomon.1 hy
  have hxy : ∑ a, (frob (K := K) (L := L) : L →+* L) (x a) * y a =
      ∑ a, (f ^ Fintype.card K * g).eval a := by
    simp only [eval_mul, eval_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← hfx, ← hgy, id]; rfl
  rw [hxy]
  rcases eq_or_ne f 0 with rfl | hf0
  · simp [zero_pow (Fintype.card_ne_zero)]
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  refine sum_eval_eq_zero ?_
  rw [card_eq_sq hL, sq]
  set q := Fintype.card K
  have h1 := (natDegree_lt_iff_degree_lt hf0).2 hf
  have h2 := (natDegree_lt_iff_degree_lt hg0).2 hg
  have h3 := natDegree_mul_le (p := f ^ q) (q := g)
  have h4 : (f ^ q).natDegree ≤ q * f.natDegree := natDegree_pow_le
  have h5 : q * (f.natDegree + 2) ≤ q * q := Nat.mul_le_mul_left q (by omega)
  rw [Nat.mul_add] at h5
  omega

/-- The nonzero words of `RS_k^{⊥h}` have weight at least `k + 1`: applying `σ` coordinatewise
maps `RS_k^{⊥h}` into `RS_k^⊥ = RS_{q² - k}`. -/
theorem le_hammingNorm_hermitianDual [DecidableEq L] (hL : finrank K L = 2) {k : ℕ}
    (hk : k ≤ Fintype.card L) {y : L → L}
    (hy : y ∈ (reedSolomon (id : L → L) k).hermitianDual (frob (K := K) (L := L) : L →+* L))
    (hy0 : y ≠ 0) : k + 1 ≤ hammingNorm y := by
  have hσy : (fun a => frob (K := K) (y a)) ∈ reedSolomon (id : L → L) (Fintype.card L - k) := by
    have h := dual_full (F := L) (k := Fintype.card L - k) (by omega)
    rw [Nat.sub_sub_self hk] at h
    rw [← h, LinearCode.mem_dual]
    intro x hx
    have := LinearCode.mem_hermitianDual.1 hy x hx
    have h' := congrArg (frob (K := K)) this
    rw [map_sum, map_zero] at h'
    rw [← h', dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [AlgHom.coe_toRingHom, map_mul, frob_frob hL]
  have hinj : Function.Injective (frob (K := K) : L → L) :=
    fun a b h => by rw [← frob_frob hL a, h, frob_frob hL]
  have hnorm : hammingNorm (fun a => frob (K := K) (y a)) = hammingNorm y :=
    hammingNorm_comp (fun _ => frob (K := K)) (fun _ => hinj) (fun _ => map_zero _)
  rw [← hnorm]
  refine le_hammingNorm_full hk hσy fun h0 => hy0 (funext fun a => hinj ?_)
  rw [Pi.zero_apply, map_zero]
  exact congrFun h0 a

variable [DecidableEq K]

/-- A Hermitian self-orthogonal code over `GF(q²)`, `q` odd, whose Hermitian dual has minimum
weight at least `d` gives a `[[n, n - 2 dim C, ≥ d]]_q` stabilizer code
(`Hermitian.exists_fieldStabCode` for the Frobenius of `L / K`). -/
theorem exists_fieldStabCode_of_hermitianDual [DecidableEq L] {ι : Type*} [Fintype ι] {p : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) K] (hp : Odd p) (hL : finrank K L = 2) (C : LinearCode L ι)
    (hC : C ≤ C.hermitianDual (frob (K := K) (L := L) : L →+* L)) {d : ℕ}
    (hd : ∀ y ∈ C.hermitianDual (frob (K := K) (L := L) : L →+* L), y ≠ 0 →
      d ≤ hammingNorm y) :
    ∃ (S : FieldStabCode p K ι) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * finrank L C = Fintype.card ι ∧ S.DistGE d := by
  classical
  obtain ⟨β, hβ⟩ := exists_frob_ne hL
  exact Hermitian.exists_fieldStabCode (frob (K := K)) hp (frob_frob hL) hβ hL C hC
    fun y hy hyC => hd y hy fun h0 => hyC (h0 ▸ C.zero_mem)

/-- The form of `exists_fieldStabCode_of_hermitianDual` in characteristic two. -/
theorem exists_evenFieldStabCode_of_hermitianDual [DecidableEq L] {ι : Type*} [Fintype ι]
    [Algebra (ZMod 2) K] (hL : finrank K L = 2) (C : LinearCode L ι)
    (hC : C ≤ C.hermitianDual (frob (K := K) (L := L) : L →+* L)) {d : ℕ}
    (hd : ∀ y ∈ C.hermitianDual (frob (K := K) (L := L) : L →+* L), y ≠ 0 →
      d ≤ hammingNorm y) :
    ∃ (S : EvenFieldStabCode K ι) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * finrank L C = Fintype.card ι ∧ S.DistGE d := by
  classical
  obtain ⟨β, hβ⟩ := exists_frob_ne hL
  exact Hermitian.exists_evenFieldStabCode (frob (K := K)) (frob_frob hL) hβ hL C hC
    fun y hy hyC => hd y hy fun h0 => hyC (h0 ▸ C.zero_mem)

/-- **Quantum MDS codes of length `q²`, odd characteristic.** For a quadratic extension
`L = 𝔽_{q²}` of `K = 𝔽_q` and `k ≤ q - 1`, there is a true `GF(q)` stabilizer code on `q²`
registers with `q² - 2k` logical registers and distance at least `k + 1`. -/
theorem exists_quantumMDS_hermitian_field {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (hp : Odd p) (hL : finrank K L = 2) {k : ℕ} (hk : k + 1 ≤ Fintype.card K) :
    ∃ (S : FieldStabCode p K L) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * k = Fintype.card K ^ 2 ∧ S.DistGE (k + 1) := by
  classical
  have hkL : k ≤ Fintype.card L := by rw [card_eq_sq hL, sq]; nlinarith
  have h := exists_fieldStabCode_of_hermitianDual hp hL (reedSolomon (id : L → L) k)
    (le_hermitianDual_full hL hk) fun _ hy hy0 => le_hammingNorm_hermitianDual hL hkL hy hy0
  rwa [finrank_reedSolomon Function.injective_id hkL, card_eq_sq hL] at h

/-- **Quantum MDS codes of length `q²`, even characteristic.** -/
theorem exists_quantumMDS_hermitian_even [Algebra (ZMod 2) K] (hL : finrank K L = 2) {k : ℕ}
    (hk : k + 1 ≤ Fintype.card K) :
    ∃ (S : EvenFieldStabCode K L) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * k = Fintype.card K ^ 2 ∧ S.DistGE (k + 1) := by
  classical
  have hkL : k ≤ Fintype.card L := by rw [card_eq_sq hL, sq]; nlinarith
  have h := exists_evenFieldStabCode_of_hermitianDual hL (reedSolomon (id : L → L) k)
    (le_hermitianDual_full hL hk) fun _ hy hy0 => le_hammingNorm_hermitianDual hL hkL hy hy0
  rwa [finrank_reedSolomon Function.injective_id hkL, card_eq_sq hL] at h

/-! ### Exact distances -/

theorem two_mul_lt_sq {q k : ℕ} (hq : 2 ≤ q) (hk : k + 1 ≤ q) : 2 * k < q ^ 2 := by
  have := Nat.mul_le_mul_right q hq
  rw [sq]
  omega

/-- The codes of `exists_quantumMDS_hermitian_field` have distance exactly `k + 1`: they are
`[[q², q² - 2k, k + 1]]_q` quantum MDS codes. -/
theorem exists_quantumMDS_hermitian_field_eq {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (hp : Odd p) (hL : finrank K L = 2) {k : ℕ} (hk : k + 1 ≤ Fintype.card K) :
    ∃ (S : FieldStabCode p K L) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * k = Fintype.card K ^ 2 ∧ S.distance = k + 1 := by
  obtain ⟨S, hS, h1, h2⟩ := exists_quantumMDS_hermitian_field hp hL hk
  have h3 := two_mul_lt_sq (Fintype.one_lt_card (α := K)) hk
  have h4 := card_eq_sq hL
  refine ⟨S, hS, h1, ?_⟩
  exact_mod_cast S.distance_eq_of_mds hS (by omega) (by omega) h2

/-- The codes of `exists_quantumMDS_hermitian_even` have distance exactly `k + 1`. -/
theorem exists_quantumMDS_hermitian_even_eq [Algebra (ZMod 2) K] (hL : finrank K L = 2) {k : ℕ}
    (hk : k + 1 ≤ Fintype.card K) :
    ∃ (S : EvenFieldStabCode K L) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * k = Fintype.card K ^ 2 ∧ S.distance = k + 1 := by
  obtain ⟨S, hS, h1, h2⟩ := exists_quantumMDS_hermitian_even hL hk
  have h3 := two_mul_lt_sq (Fintype.one_lt_card (α := K)) hk
  have h4 := card_eq_sq hL
  refine ⟨S, hS, h1, ?_⟩
  exact_mod_cast S.distance_eq_of_mds hS (by omega) (by omega) h2

/-- The Euclidean codes `exists_quantumMDS_field` of length `q` have distance exactly `k + 1` for
`2k < q`. -/
theorem exists_quantumMDS_field_eq {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] {k : ℕ}
    (hk : 2 * k < Fintype.card K) :
    ∃ (S : FieldStabCode p K K) (hS : S.IsTrue),
      S.numLogicalF hS = Fintype.card K - 2 * k ∧ S.distance = k + 1 := by
  obtain ⟨S, hS, h1, h2⟩ := exists_quantumMDS_field (p := p) hk.le
  refine ⟨S, hS, h1, ?_⟩
  exact_mod_cast S.distance_eq_of_mds hS (d := k + 1) (by omega) (by omega)
    (FieldStabCode.le_distance_iff.1 (by exact_mod_cast h2))

/-- The Euclidean codes `exists_quantumMDS_even` of length `q` have distance exactly `k + 1` for
`2k < q`. -/
theorem exists_quantumMDS_even_eq [Algebra (ZMod 2) K] {k : ℕ} (hk : 2 * k < Fintype.card K) :
    ∃ (S : EvenFieldStabCode K K) (hS : S.IsTrue),
      S.numLogicalF hS = Fintype.card K - 2 * k ∧ S.distance = k + 1 := by
  obtain ⟨S, hS, h1, h2⟩ := exists_quantumMDS_even hk.le
  refine ⟨S, hS, h1, ?_⟩
  exact_mod_cast S.distance_eq_of_mds hS (d := k + 1) (by omega) (by omega)
    (EvenFieldStabCode.le_distance_iff.1 (by exact_mod_cast h2))

end ReedSolomon
