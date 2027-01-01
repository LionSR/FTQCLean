/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Maximum-likelihood decoding over the erasure channel

Lemma 1 of Delfosse–Zémor (arXiv:1703.01517v1, "Maximum likelihood decoding for qubit loss"):
for an erasure `ℰ` and a measured syndrome `σ`, the coset `P̃ S` of any Pauli error `P̃ ⊂ ℰ` with
syndrome `σ` is a most likely coset. The source states it for surface codes and remarks that the
argument applies to any stabilizer code; it is proved here in that generality.

## The model

Errors form a finite abelian group `M` (Pauli operators modulo phases, as binary vectors; or
their `Z` parts alone). The syndrome is a homomorphism `syn : M →+ Syn`; the stabilizer group is a
subgroup `S` of its kernel; the errors supported in the erasure form a subgroup `P` (for the
erasure channel, the Paulis acting on the erased qubits only). The erasure channel applies a
uniformly random element of `P` (each erased qubit is replaced by the maximally mixed state,
that is, by a uniformly random Pauli). Given `σ`, the posterior on errors is uniform on
`{e ∈ P | syn e = σ}`, so the posterior probability of the coset `c + S` (the event that
the error is `c` up to a stabilizer, so that undoing `c` returns the code state) is
proportional to

  `count P syn S σ c = #{e ∈ P | syn e = σ ∧ e - c ∈ S}`.

## Main results

* `count_le_count`: **Lemma 1**. If `c₀ ∈ P` has syndrome `σ`, then `count σ c ≤ count σ c₀`
  for every `c`: the coset of any error in the erasure with the measured syndrome is a most
  likely coset. `count_eq_card` gives its value, `#(P ⊓ S)`, independent of `σ` and `c₀`: all
  consistent cosets are equally likely.
* `success_le_success`: the decoder form. A decoder `D` maps syndromes to corrections; it
  *succeeds* on `e` if `e - D (syn e) ∈ S`. A decoder that returns, for every syndrome realised
  in `P`, an element of `P` with that syndrome succeeds on at least as many errors of `P` as
  any decoder. Since all errors of `P` are equally likely, its success probability given the
  erasure is the largest possible: it is a maximum-likelihood decoder.

The peeling decoder is such a decoder (`Peeling.peeling_decoder`); the composition is in
`FTQCLean.Binary.UnionFind.PeelingML`.

Source: N. Delfosse and G. Zémor, arXiv:1703.01517v1, Lemma 1.
-/

open Finset

namespace ErasureML

variable {M Syn : Type*} [AddCommGroup M] [Fintype M] [AddCommGroup Syn]
variable (P S : AddSubgroup M) (syn : M →+ Syn)

open Classical in
/-- The number of errors in `P` with syndrome `σ` that the correction `c` returns to the code
space (`e - c ∈ S`). Proportional to the posterior probability of the coset `c + S` given the
erasure and the syndrome. -/
noncomputable def count (σ : Syn) (c : M) : ℕ :=
  #{e | e ∈ P ∧ syn e = σ ∧ e - c ∈ S}

variable {P S syn}

open Classical in
/-- Every consistent-coset count is at most `#(P ⊓ S)`. -/
theorem count_le_card (σ : Syn) (c : M) :
    count P S syn σ c ≤ #{k | k ∈ P ⊓ S} := by
  classical
  unfold count
  by_cases hne : ∃ x, x ∈ P ∧ syn x = σ ∧ x - c ∈ S
  · obtain ⟨x, hxP, -, hxS⟩ := hne
    refine Finset.card_le_card_of_injOn (fun e => e - x) ?_ ?_
    · intro e he
      simp only [coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
      simp only [coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, AddSubgroup.mem_inf]
      refine ⟨P.sub_mem he.1 hxP, ?_⟩
      have : e - x = (e - c) - (x - c) := by abel
      rw [this]
      exact S.sub_mem he.2.2 hxS
    · intro a _ b _ hab
      simpa using hab
  · push Not at hne
    have : ({e | e ∈ P ∧ syn e = σ ∧ e - c ∈ S} : Finset M) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      exact fun h1 h2 => hne e h1 h2
    rw [this, Finset.card_empty]
    exact Nat.zero_le _

open Classical in
/-- The count of a consistent correction in the erasure is exactly `#(P ⊓ S)`. -/
theorem count_eq_card (hS : S ≤ syn.ker) {σ : Syn} {c₀ : M} (hc₀ : c₀ ∈ P)
    (hσ : syn c₀ = σ) : count P S syn σ c₀ = #{k | k ∈ P ⊓ S} := by
  classical
  refine le_antisymm (count_le_card σ c₀) ?_
  unfold count
  refine Finset.card_le_card_of_injOn (fun k => k + c₀) ?_ ?_
  · intro k hk
    simp only [coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      AddSubgroup.mem_inf] at hk
    simp only [coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨P.add_mem hk.1 hc₀, ?_, ?_⟩
    · rw [map_add, hS hk.2, zero_add, hσ]
    · simpa using hk.2
  · intro a _ b _ hab
    simpa using hab

/-- **Lemma 1 of Delfosse–Zémor.** Given the erasure and the syndrome `σ`, the coset of any error
`c₀` supported in the erasure with syndrome `σ` is a most likely coset: no correction `c` is
consistent with more errors of the erasure with syndrome `σ`. -/
theorem count_le_count (hS : S ≤ syn.ker) {σ : Syn} {c₀ : M} (hc₀ : c₀ ∈ P)
    (hσ : syn c₀ = σ) (c : M) : count P S syn σ c ≤ count P S syn σ c₀ := by
  rw [count_eq_card hS hc₀ hσ]
  exact count_le_card σ c

variable (P S syn) in
open Classical in
/-- The number of errors in `P` on which the decoder `D` succeeds, that is, for which the error
equals the decoder's estimate `D (syn e)` up to a stabilizer. With `P` uniformly distributed
this is proportional to the success probability given the erasure. -/
noncomputable def success (D : Syn → M) : ℕ :=
  #{e | e ∈ P ∧ e - D (syn e) ∈ S}

variable (P syn) in
open Classical in
/-- The syndromes realised by errors in the erasure. -/
noncomputable def realised [DecidableEq Syn] : Finset Syn :=
  (Finset.univ.filter (· ∈ P)).image syn

/-- The success count is the sum over realised syndromes of the coset counts. -/
theorem success_eq_sum_count [DecidableEq Syn] (D : Syn → M) :
    success P S syn D = ∑ σ ∈ realised P syn, count P S syn σ (D σ) := by
  classical
  unfold success count realised
  rw [Finset.card_eq_sum_card_fiberwise (f := syn) (t := (Finset.univ.filter (· ∈ P)).image syn)]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨he, hD⟩, rfl⟩; exact ⟨he, rfl, hD⟩
    · rintro ⟨he, rfl, hD⟩; exact ⟨⟨he, hD⟩, rfl⟩
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
    exact Finset.mem_image.2 ⟨e, by simpa using he.1, rfl⟩

/-- **The decoder form of Lemma 1**: a decoder `D₀` that returns, for every syndrome realised in
the erasure, an error in the erasure with that syndrome succeeds on at least as many errors of
the erasure as any decoder `D`. All errors of the erasure being equally likely, `D₀` has the
largest success probability given the erasure: it is a maximum-likelihood decoder. -/
theorem success_le_success [DecidableEq Syn] (hS : S ≤ syn.ker) {D₀ : Syn → M}
    (hD₀ : ∀ σ ∈ realised P syn, D₀ σ ∈ P ∧ syn (D₀ σ) = σ) (D : Syn → M) :
    success P S syn D ≤ success P S syn D₀ := by
  rw [success_eq_sum_count, success_eq_sum_count]
  exact Finset.sum_le_sum fun σ hσ => count_le_count hS (hD₀ σ hσ).1 (hD₀ σ hσ).2 (D σ)

end ErasureML
