/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.HammingCode
import FTQCLean.Stabilizer.Qudit.GF4

/-!
# The quantum Hamming codes

A code over the field with four elements is *additive* when it is closed under addition and
*linear* when it is moreover closed under multiplication by the elements of the field. The two
notions differ: the code `{000, 111}` is additive but not linear.

The code spanned by the rows of a Hamming matrix over `GF4` with `r ≥ 2` rows (the dual `C⊥` of
the Hamming code `C`) is contained in its Hermitian dual: all its nonzero words have weight
`4 ^ (r - 1)`, which is even, and a linear code over `GF4` all of whose weights are even is
Hermitian self-orthogonal. The construction of stabilizer codes from Hermitian self-orthogonal
linear codes then gives the quantum Hamming code, with parameters
`[[(4 ^ r - 1) / 3, (4 ^ r - 1) / 3 - 2 r, 3]]`.

The notes construct one particular Hamming matrix `H_r` by recursion on `r` and check the
orthogonality of its rows by hand; the statements below hold for every Hamming matrix, with the
weights of the simplex code as the reason for the orthogonality.

Sources: R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
Part 2, §1.1 (Definition 1.2 and the remark after it) and §1.2 (Theorem 1.8); the same material
in the Summer 2025 notes *Classical GF(4) codes*, §1.2, and *GF(4) stabilizer codes,
concatenated codes, toric code*, §1.

## Main definitions

* `QuantumHamming.additiveExample`: the additive code `{000, 111}`.
* `Matrix.IsHammingMatrix.quantumHamming`: the quantum Hamming code of a Hamming matrix over
  `GF4`.

## Main statements

* `QuantumHamming.not_isLinear_additiveExample`: `{000, 111}` is additive but not linear.
* `LinearCode.le_hermitianDual_of_even`: a `GF4`-linear code whose weights are all even is
  Hermitian self-orthogonal.
* `Matrix.IsHammingMatrix.ofGenerator_le_hermitianDual`: `C⊥ ⊆ (C⊥)⊥` for a Hamming code `C`.
* `Matrix.IsHammingMatrix.hermitianDual_ofGenerator`: the Hermitian dual of `C⊥` is a Hamming
  code.
* `Matrix.IsHammingMatrix.numLogical_quantumHamming_add`,
  `Matrix.IsHammingMatrix.distance_quantumHamming`: the parameters `[[n, n - 2 r, 3]]`.
* `QuantumHamming.exists_stabCode`: Theorem 1.8, for every `r ≥ 2`.
-/

open Finset Matrix Module

namespace QuantumHamming

/-! ### Additive and linear codes -/

/-- The additive code `{000, 111}` over `GF4`: the span over the field with two elements of the
all-ones word (Trivedi, NAT3045 (2026), Part 2, remark after Definition 1.2; 2025 notes
*Classical GF(4) codes*, remark after Definition 1.2). -/
def additiveExample : Submodule F2 (Fin 3 → GF4) :=
  Submodule.span F2 {1}

/-- The words of `additiveExample` are `000` and `111`. -/
theorem mem_additiveExample_iff {x : Fin 3 → GF4} : x ∈ additiveExample ↔ x = 0 ∨ x = 1 := by
  rw [additiveExample, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (one_smul _ _)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

/-- The code `{000, 111}` is additive but not linear over `GF4`: no `GF4`-linear code has these
words, since `ω • 111` would be a codeword (Trivedi, NAT3045 (2026), Part 2, remark after
Definition 1.2). -/
theorem not_isLinear_additiveExample (C : LinearCode GF4 (Fin 3)) :
    (C : Set (Fin 3 → GF4)) ≠ additiveExample := by
  intro h
  have h1 : (1 : Fin 3 → GF4) ∈ C := by
    change (1 : Fin 3 → GF4) ∈ (C : Set (Fin 3 → GF4))
    rw [h]
    exact mem_additiveExample_iff.2 (Or.inr rfl)
  have hω : GF4.ω • (1 : Fin 3 → GF4) ∈ (C : Set (Fin 3 → GF4)) := C.smul_mem _ h1
  rw [h, SetLike.mem_coe, mem_additiveExample_iff] at hω
  rcases hω with hω | hω
  · exact absurd (congrFun hω 0) (by decide)
  · exact absurd (congrFun hω 0) (by decide)

end QuantumHamming

/-! ### Even weights and Hermitian self-orthogonality -/

namespace GF4

/-- `conj a * a = a ^ 3` is `1` for `a ≠ 0` and `0` for `a = 0`. -/
theorem conj_mul_self (a : GF4) : conj a * a = if a ≠ 0 then 1 else 0 := by
  rw [conj_apply]
  revert a
  decide

/-- An element `b` with `tr b = tr (ω² b) = 0`, written with the conjugation, is zero. -/
theorem eq_zero_of_add_conj_eq_zero {b : GF4} (h1 : b + conj b = 0)
    (hω : conj ω * b + ω * conj b = 0) : b = 0 := by
  simp only [conj_apply] at h1 hω
  revert b
  decide

end GF4

namespace LinearCode

variable {ι : Type*} [Fintype ι]

/-- The Hermitian norm `∑ i, conj (x i) * x i` of a word over `GF4` is its weight modulo `2`. -/
theorem sum_conj_mul_self (x : ι → GF4) :
    ∑ i, GF4.conj (x i) * x i = (hammingNorm x : GF4) := by
  simp only [GF4.conj_mul_self, Finset.sum_boole, hammingNorm]

/-- A linear code over `GF4` all of whose words have even weight is contained in its Hermitian
dual (used in Trivedi, NAT3045 (2026), Part 2, proof of Theorem 1.8). -/
theorem le_hermitianDual_of_even (C : LinearCode GF4 ι) (h : ∀ x ∈ C, Even (hammingNorm x)) :
    C ≤ C.hermitianDual GF4.conj := by
  have hQ : ∀ x ∈ C, ∑ i, GF4.conj (x i) * x i = 0 := by
    intro x hx
    obtain ⟨m, hm⟩ := h x hx
    rw [sum_conj_mul_self, hm, Nat.cast_add, CharTwo.add_self_eq_zero]
  intro y hy
  rw [mem_hermitianDual]
  intro x hx
  have key : ∀ a : GF4, ∑ i, GF4.conj ((a • x + y) i) * (a • x + y) i =
      GF4.conj a * a * ∑ i, GF4.conj (x i) * x i +
        GF4.conj a * ∑ i, GF4.conj (x i) * y i +
        a * GF4.conj (∑ i, GF4.conj (x i) * y i) + ∑ i, GF4.conj (y i) * y i := by
    intro a
    simp only [map_sum, map_mul, GF4.conj_conj, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    ring
  have hzero : ∀ a : GF4, GF4.conj a * ∑ i, GF4.conj (x i) * y i +
      a * GF4.conj (∑ i, GF4.conj (x i) * y i) = 0 := by
    intro a
    have h1 := key a
    rw [hQ _ (C.add_mem (C.smul_mem a hx) hy), hQ x hx, hQ y hy, mul_zero, zero_add,
      add_zero] at h1
    exact h1.symm
  refine GF4.eq_zero_of_add_conj_eq_zero ?_ (hzero GF4.ω)
  simpa using hzero 1

end LinearCode

/-! ### The quantum Hamming codes -/

namespace Matrix

namespace IsHammingMatrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {H : Matrix κ ι GF4}

/-- The words of the code spanned by the rows of a Hamming matrix over `GF4` with at least two
rows have even weight: the nonzero ones have weight `4 ^ (r - 1)`. -/
theorem even_hammingNorm_of_mem_ofGenerator (hH : H.IsHammingMatrix)
    (hκ : 2 ≤ Fintype.card κ) {x : ι → GF4} (hx : x ∈ LinearCode.ofGenerator H) :
    Even (hammingNorm x) := by
  classical
  obtain ⟨c, rfl⟩ := LinearCode.mem_ofGenerator.1 hx
  by_cases hc : c = 0
  · simp [hc]
  have h := hH.hammingNorm_vecMul hc
  rw [GF4.card] at h
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card κ = m + 2 := ⟨Fintype.card κ - 2, by omega⟩
  rw [hm, pow_succ, pow_succ] at h
  have h' : hammingNorm (c ᵥ* H) = 4 ^ m * 4 := Nat.eq_of_mul_eq_mul_right (by norm_num) h
  rw [h']
  exact ⟨4 ^ m * 2, by ring⟩

/-- **Trivedi, NAT3045 (2026), Part 2, Theorem 1.8 (first step).** For a Hamming code `C` over
`GF4` with `r ≥ 2` checks, the code `S = C⊥` spanned by the rows of the parity-check matrix
satisfies `S ⊆ S⊥` for the Hermitian form.

The hypothesis `r ≥ 2` is part of the source statement: for `r = 1` there is no
`[1, 0, 3]` code. -/
theorem ofGenerator_le_hermitianDual (hH : H.IsHammingMatrix) (hκ : 2 ≤ Fintype.card κ) :
    LinearCode.ofGenerator H ≤ (LinearCode.ofGenerator H).hermitianDual GF4.conj :=
  LinearCode.le_hermitianDual_of_even _ fun _ hx ↦ hH.even_hammingNorm_of_mem_ofGenerator hκ hx

omit [Fintype ι] [Fintype κ] in
/-- The entrywise conjugate of a Hamming matrix over `GF4` is a Hamming matrix. -/
theorem map_conj (hH : H.IsHammingMatrix) : (H.map GF4.conj).IsHammingMatrix where
  col_ne_zero j h0 := hH.col_ne_zero j (funext fun i ↦ by
    simpa using congrArg GF4.conj (congrFun h0 i))
  existsUnique_col v hv := by
    have hv' : (fun i ↦ GF4.conj (v i)) ≠ 0 := fun h ↦ hv (funext fun i ↦ by
      simpa using congrArg GF4.conj (congrFun h i))
    obtain ⟨j, ⟨a, ha⟩, huniq⟩ := hH.existsUnique_col _ hv'
    refine ⟨j, ⟨GF4.conj a, funext fun i ↦ ?_⟩, fun j' ⟨b, hb⟩ ↦
      huniq j' ⟨GF4.conj b, funext fun i ↦ ?_⟩⟩
    · simpa using congrArg GF4.conj (congrFun ha i)
    · simpa using congrArg GF4.conj (congrFun hb i)

omit [Fintype ι] in
/-- The code spanned by the rows of a Hamming matrix has dimension `r`. -/
theorem finrank_ofGenerator [Finite ι] (hH : H.IsHammingMatrix) :
    finrank GF4 (LinearCode.ofGenerator H) = Fintype.card κ := by
  cases nonempty_fintype ι
  rw [LinearCode.finrank_ofGenerator, hH.rank_eq_card]

omit [Fintype κ] in
/-- The Hermitian dual of the code spanned by the rows of a Hamming matrix `H` is the Hamming
code checked by the conjugate matrix. -/
theorem hermitianDual_ofGenerator [Finite κ] (hH : H.IsHammingMatrix) :
    (LinearCode.ofGenerator H).hermitianDual GF4.conj = LinearCode.ofCheck (H.map GF4.conj) := by
  cases nonempty_fintype κ
  have hle : (LinearCode.ofGenerator H).hermitianDual GF4.conj ≤
      LinearCode.ofCheck (H.map GF4.conj) := by
    intro y hy
    rw [LinearCode.mem_ofCheck]
    funext j
    exact hy (H.row j) (LinearCode.row_mem_ofGenerator H j)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := LinearCode.finrank_hermitianDual_add_finrank GF4.conj_bijective
    (LinearCode.ofGenerator H)
  have h2 := hH.map_conj.finrank_ofCheck_add_card
  rw [hH.finrank_ofGenerator] at h1
  omega

/-- The quantum Hamming code of a Hamming matrix `H` over `GF4` with `r ≥ 2` rows: the stabilizer
code of the Hermitian self-orthogonal code `C⊥` spanned by the rows of `H`
(Trivedi, NAT3045 (2026), Part 2, Theorem 1.8, via Theorem 1.7).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_perfect> -/
noncomputable def quantumHamming (hH : H.IsHammingMatrix) (hκ : 2 ≤ Fintype.card κ) :
    StabCode ι :=
  StabCode.ofLinearGF4 (LinearCode.ofGenerator H) (hH.ofGenerator_le_hermitianDual hκ)

/-- The length of a quantum Hamming code with `r` rows is `n = (4 ^ r - 1) / 3`. -/
theorem three_mul_card_add_one (hH : H.IsHammingMatrix) :
    3 * Fintype.card ι + 1 = 4 ^ Fintype.card κ := by
  simpa [GF4.card] using hH.card

/-- **Trivedi, NAT3045 (2026), Part 2, Theorem 1.8 (number of encoded qubits).** The quantum
Hamming code with `r` rows encodes `n - 2 r` qubits. -/
theorem numLogical_quantumHamming_add (hH : H.IsHammingMatrix) (hκ : 2 ≤ Fintype.card κ) :
    (hH.quantumHamming hκ).numLogical + 2 * Fintype.card κ = Fintype.card ι := by
  rw [quantumHamming, ← hH.finrank_ofGenerator]
  exact StabCode.numLogical_ofLinearGF4_add _ _

/-- **Trivedi, NAT3045 (2026), Part 2, Theorem 1.8 (distance).** The quantum Hamming code has
distance exactly `3`. -/
theorem distance_quantumHamming (hH : H.IsHammingMatrix) (hκ : 2 ≤ Fintype.card κ) :
    (hH.quantumHamming hκ).distance = 3 := by
  classical
  have hdual := hH.hermitianDual_ofGenerator
  have hmin := hH.map_conj.minDist_ofCheck hκ
  have hge : (hH.quantumHamming hκ).DistGE 3 := by
    rw [quantumHamming, StabCode.distGE_ofLinearGF4_iff, hdual]
    intro v hv hw
    by_contra hvC
    have hv0 : v ≠ 0 := fun h0 ↦ hvC (h0 ▸ Submodule.zero_mem _)
    have := LinearCode.minDist_le_hammingNorm _ hv hv0
    rw [hmin] at this
    have h3 : 3 ≤ hammingNorm v := by exact_mod_cast this
    omega
  have hne : LinearCode.ofCheck (H.map GF4.conj) ≠ ⊥ := by
    intro hbot
    rw [hbot, LinearCode.minDist_bot] at hmin
    exact absurd hmin (by decide)
  obtain ⟨v, hv, hv0, hvw⟩ := LinearCode.exists_hammingNorm_eq_minDist _ hne
  rw [hmin] at hvw
  have hv3 : hammingNorm v = 3 := by exact_mod_cast hvw.symm
  have hvC : v ∉ LinearCode.ofGenerator H := fun hC ↦ by
    have := hH.even_hammingNorm_of_mem_ofGenerator hκ hC
    rw [hv3] at this
    exact absurd this (by decide)
  refine le_antisymm ?_ (StabCode.le_distance_iff.2 hge)
  by_contra hlt
  have h4 : ((3 + 1 : ℕ) : ℕ∞) ≤ (hH.quantumHamming hκ).distance :=
    Order.add_one_le_of_lt (not_le.1 hlt)
  have h4' := StabCode.le_distance_iff.1 h4
  rw [quantumHamming, StabCode.distGE_ofLinearGF4_iff, hdual] at h4'
  exact hvC (h4' v hv (by simp [hv3]))

end IsHammingMatrix

end Matrix

namespace QuantumHamming

/-- **Trivedi, NAT3045 (2026), Part 2, Theorem 1.8.** For every `r ≥ 2`, with
`n = (4 ^ r - 1) / 3`, the classical Hamming code over `GF4` with `r` checks yields a quantum
`[[n, n - 2 r, 3]]` stabilizer code. -/
theorem exists_stabCode {r n : ℕ} (hr : 2 ≤ r) (hn : 3 * n + 1 = 4 ^ r) :
    ∃ S : StabCode (Fin n), S.numLogical + 2 * r = n ∧ S.distance = 3 := by
  obtain ⟨H, hH⟩ := Matrix.exists_isHammingMatrix GF4 (r := r) (n := n) (by simpa [GF4.card])
  have hκ : 2 ≤ Fintype.card (Fin r) := by simpa using hr
  refine ⟨hH.quantumHamming hκ, ?_, hH.distance_quantumHamming hκ⟩
  simpa using hH.numLogical_quantumHamming_add hκ

end QuantumHamming
