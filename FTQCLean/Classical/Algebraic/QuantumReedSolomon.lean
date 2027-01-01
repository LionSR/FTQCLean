/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Algebraic.ReedSolomon
import FTQCLean.Classical.Cyclic.Quantum
import FTQCLean.Stabilizer.Qudit.PrimePower
import FTQCLean.Stabilizer.Qudit.EvenField

/-!
# Quantum MDS codes of length `q` from full-length Reed–Solomon codes

Let `F` be a finite field with `q` elements and let `RS_k` be the Reed–Solomon code obtained by
evaluating the polynomials of degree `< k` at **all** points of `F`. Because
`∑_{a ∈ F} a^j = 0` for `j < q - 1`, codewords of `RS_k` and `RS_{q-k}` are orthogonal; comparing
dimensions gives `RS_{q-k}^⊥ = RS_k`. If `2k ≤ q`, then `RS_{q-k}` contains its dual, and the CSS
construction gives a quantum code `[[q, q - 2k, k + 1]]_q`, which meets the quantum Singleton bound.
The cyclic construction in `FTQCLean.Classical.Cyclic.QuantumRS` stops at length `q - 1`.

## Main results

* `ReedSolomon.sum_eval_eq_zero`: `∑_{a ∈ F} h(a) = 0` when `deg h < q - 1`.
* `ReedSolomon.dual_full`: `(RS_{q-k})^⊥ = RS_k` for `k ≤ q`.
* `ReedSolomon.dual_le_full`: `RS_{q-k}` contains its dual when `2k ≤ q`.
* `ReedSolomon.exists_quantumMDS_prime`: a qudit stabilizer code `[[p, p - 2k, ≥ k + 1]]_p`.
* `ReedSolomon.exists_quantumMDS_field`: a `GF(q)` stabilizer code `[[q, q - 2k, ≥ k + 1]]_q`
  (characteristic `p`, through `FieldStabCode`).
* `ReedSolomon.exists_quantumMDS_even`: the same over `GF(2^m)` (through `EvenFieldStabCode`).
-/

open Finset Function Module Polynomial

namespace ReedSolomon

variable {F : Type*} [Field F] [Fintype F]

/-- The sum of a polynomial of degree less than `q - 1` over all points of `𝔽_q` vanishes. -/
theorem sum_eval_eq_zero {h : F[X]} (hh : h.natDegree < Fintype.card F - 1) :
    ∑ a, h.eval a = 0 := by
  simp_rw [eval_eq_sum_range' hh]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one F i (Finset.mem_range.1 hi), mul_zero]

/-- The full-length Reed–Solomon codes `RS_k` and `RS_{q-k}` are orthogonal. -/
theorem le_dual_full (k : ℕ) :
    reedSolomon (id : F → F) k ≤ (reedSolomon (id : F → F) (Fintype.card F - k)).dual := by
  intro x hx
  rw [LinearCode.mem_dual]
  intro y hy
  obtain ⟨f, hf, hfx⟩ := mem_reedSolomon.1 hx
  obtain ⟨g, hg, hgy⟩ := mem_reedSolomon.1 hy
  have hxy : y ⬝ᵥ x = ∑ a, (g * f).eval a := by
    simp only [dotProduct, eval_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [← hfx, ← hgy, id]
  rw [hxy]
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  refine sum_eval_eq_zero ?_
  have h1 := (natDegree_lt_iff_degree_lt hf0).2 hf
  have h2 := (natDegree_lt_iff_degree_lt hg0).2 hg
  have := natDegree_mul_le (p := g) (q := f)
  omega

/-- **The dual of a full-length Reed–Solomon code.** For `k ≤ q`, `(RS_{q-k})^⊥ = RS_k`. -/
theorem dual_full {k : ℕ} (hk : k ≤ Fintype.card F) :
    (reedSolomon (id : F → F) (Fintype.card F - k)).dual = reedSolomon (id : F → F) k := by
  refine (Submodule.eq_of_le_of_finrank_le (le_dual_full k) ?_).symm
  have h1 := LinearCode.finrank_dual_add_finrank (reedSolomon (id : F → F) (Fintype.card F - k))
  rw [finrank_reedSolomon injective_id (by omega)] at h1
  rw [finrank_reedSolomon injective_id hk]
  omega

/-- If `2k ≤ q`, the full-length Reed–Solomon code `RS_{q-k}` contains its dual. -/
theorem dual_le_full {k : ℕ} (hk : 2 * k ≤ Fintype.card F) :
    (reedSolomon (id : F → F) (Fintype.card F - k)).dual ≤
      reedSolomon (id : F → F) (Fintype.card F - k) := by
  rw [dual_full (by omega)]
  exact reedSolomon_mono _ (by omega)

/-- Every nonzero codeword of `RS_{q-k}` has weight at least `k + 1`. -/
theorem le_hammingNorm_full [DecidableEq F] {k : ℕ} (hk : k ≤ Fintype.card F) {x : F → F}
    (hx : x ∈ reedSolomon (id : F → F) (Fintype.card F - k)) (hx0 : x ≠ 0) :
    k + 1 ≤ hammingNorm x := by
  have := card_lt_hammingNorm_add_of_mem_reedSolomon injective_id hx hx0
  omega

section Prime

variable {p : ℕ} [Fact p.Prime]

open QuditStabCode in
/-- **Quantum MDS codes of length `p`.** For a prime `p` and `2k ≤ p` there is a qudit
stabilizer code on `p` qudits with `p - 2k` logical qudits and distance at least `k + 1`. -/
theorem exists_quantumMDS_prime {k : ℕ} (hk : 2 * k ≤ p) :
    ∃ Q : QuditStabCode p (ZMod p), Q.numLogical = p - 2 * k ∧ k + 1 ≤ Q.distance := by
  have hk' : 2 * k ≤ Fintype.card (ZMod p) := by rwa [ZMod.card]
  obtain ⟨hQ1, hQ2⟩ := CyclicCode.quantum_params (dual_le_full hk')
    (fun x hx hx0 => le_hammingNorm_full (by omega) hx hx0)
  refine ⟨_, ?_, by exact_mod_cast hQ2⟩
  rw [finrank_reedSolomon injective_id (by omega)] at hQ1
  have := ZMod.card p
  omega

open QuditStabCode in
/-- The codes of `exists_quantumMDS_prime` have distance exactly `k + 1` when `2k < p`: by the
qudit quantum Singleton bound they are quantum MDS. -/
theorem exists_quantumMDS_prime_eq {k : ℕ} (hk : 2 * k < p) :
    ∃ Q : QuditStabCode p (ZMod p), Q.numLogical = p - 2 * k ∧ Q.distance = k + 1 := by
  obtain ⟨Q, h1, h2⟩ := exists_quantumMDS_prime hk.le
  refine ⟨Q, h1, le_antisymm ?_ h2⟩
  by_contra hlt
  push Not at hlt
  have h3 : ((k + 1 + 1 : ℕ) : ℕ∞) ≤ Q.distance := by
    push_cast
    exact Order.add_one_le_of_lt hlt
  have := singleton_bound (S := Q) (δ := k + 1) (by omega) (le_distance_iff.1 h3)
  rw [ZMod.card] at this
  omega

end Prime

section PrimePower

variable {p : ℕ} [Fact p.Prime] [DecidableEq F] [Algebra (ZMod p) F]

open FieldStabCode in
/-- **Quantum MDS codes of length `q` over `GF(q)`.** For a finite field `F` of characteristic `p`
with `q` elements and `2k ≤ q`, there is a `GF(q)` stabilizer code on `q` registers with `q - 2k`
logical registers and distance at least `k + 1`. -/
theorem exists_quantumMDS_field {k : ℕ} (hk : 2 * k ≤ Fintype.card F) :
    ∃ (S : FieldStabCode p F F) (hS : S.IsTrue),
      S.numLogicalF hS = Fintype.card F - 2 * k ∧ k + 1 ≤ S.distance := by
  have h := dual_le_full hk
  have hd : ∀ x ∈ reedSolomon (id : F → F) (Fintype.card F - k),
      x ∉ (reedSolomon (id : F → F) (Fintype.card F - k)).dual → k + 1 ≤ hammingNorm x :=
    fun x hx hx' => le_hammingNorm_full (by omega) hx fun h0 => hx' (h0 ▸ Submodule.zero_mem _)
  refine ⟨ofCSS (p := p) h, isTrue_ofCSS h, ?_, by
    exact_mod_cast le_distance_iff.2 (distGE_ofCSS h hd hd)⟩
  have h1 := numLogicalF_ofCSS_add (p := p) h
  rw [finrank_reedSolomon injective_id (by omega)] at h1
  omega

end PrimePower

section Even

variable [DecidableEq F] [Algebra (ZMod 2) F]

open EvenFieldStabCode in
/-- **Quantum MDS codes of length `2^m` over `GF(2^m)`.** For a finite field `F` of characteristic
two with `q` elements and `2k ≤ q`, there is a `GF(q)` stabilizer code on `q` registers with
`q - 2k` logical registers and distance at least `k + 1`. -/
theorem exists_quantumMDS_even {k : ℕ} (hk : 2 * k ≤ Fintype.card F) :
    ∃ (S : EvenFieldStabCode F F) (hS : S.IsTrue),
      S.numLogicalF hS = Fintype.card F - 2 * k ∧ k + 1 ≤ S.distance := by
  have h := dual_le_full hk
  have hd : ∀ x ∈ reedSolomon (id : F → F) (Fintype.card F - k),
      x ∉ (reedSolomon (id : F → F) (Fintype.card F - k)).dual → k + 1 ≤ hammingNorm x :=
    fun x hx hx' => le_hammingNorm_full (by omega) hx fun h0 => hx' (h0 ▸ Submodule.zero_mem _)
  refine ⟨ofCSS h, isTrue_ofCSS h, ?_, by
    exact_mod_cast le_distance_iff.2 (distGE_ofCSS h hd hd)⟩
  have h1 := numLogicalF_ofCSS_add h
  rw [finrank_reedSolomon injective_id (by omega)] at h1
  omega

end Even

end ReedSolomon
