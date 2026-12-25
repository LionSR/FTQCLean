/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.LP14
import FTQCLean.Codes.Quantum.TransversalT.LP28
import FTQCLean.Codes.Quantum.TransversalT.LP38

/-!
# How few qubits a CSS code with transversal `T` can have

Let a CSS code on `n` qubits encode one logical qubit, with X stabilizers `D` (a binary linear
code) and a logical X operator `x`, so that its logical states are `|c̄⟩ = ∑_{a ∈ D} |c x + a⟩`
and its Z stabilizers form `(D + ⟨x⟩)^⊥`. The transversal gate `T^{⊗n}` multiplies `|v⟩` by
`ω^{wt v}`, `ω = e^{iπ/4}`; it preserves the code and acts as `diag(1, ω^r)` exactly when every
weight in `D` is `0` and every weight in `x + D` is `r` modulo 8 (Bravyi–Haah, PRA 86, 052329;
Rengaswamy–Calderbank–Newman–Pfister, arXiv:2001.04887; Hu–Liang–Calderbank, arXiv:2204.13176,
Theorem 1). The logical gate is non-Clifford iff `r` is odd. The X distance is the least weight in
`x + D` and the Z distance the least weight of `u ∈ D^⊥` with `x · u = 1`.

**Theorem** (`fifteen_le_card`, `twentyNine_le_card`, `thirtyNine_le_card`). Such a code with both
distances at least 3 has `n ≥ 15`; at least 5, `n ≥ 29`; at least 7, `n ≥ 39`.

The first bound is attained by the 15-qubit Reed–Muller code and recovers, for CSS codes with
`T^{⊗n}`, the result of Koutsioumpas, Banfield and Kay (arXiv:2210.14066). The second improves the
quantum Hamming bound `n ≥ 11` for distance 5; the smallest known code has `n = 49`, which the
computer classification of Wills et al. (arXiv:2609.30860) shows to be optimal among generalised
triorthogonal codes of length at most 54 (not a proof in Lean).

## Proof

The weight counts of `D`, of `x + D` and of `D^⊥` split by `x · u` satisfy the MacWilliams
identities (`Enumerators.lean`); `D` is self-orthogonal and orthogonal to `x`, since its weights
are divisible by 8. These give a linear program (`LPData`); padding with qubits in `|0⟩` makes it
monotone in `n`, and it is infeasible at `n = 14` with distance 3, at `n = 28` with distance 5 and
at `n = 38` with distance 7, by certificates checked with `linarith` (`LP14.lean`, `LP28.lean`,
`LP38.lean`).

Not covered: non-CSS codes, transversal gates other than `T^{⊗n}` (for example different powers of
`T` on different qubits), and more than one logical qubit.
-/

open Finset

namespace TransversalT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The hypotheses: a CSS code with X stabilizers `D` and logical X operator `x`, whose
transversal `T^{⊗n}` acts as `diag(1, ω^r)` with `r` odd, and whose X and Z distances are at
least `d`. -/
structure IsTransversalTCode (D : LinearCode (ZMod 2) ι) (x : ι → ZMod 2) (r d : ℕ) : Prop where
  weight_D : ∀ a ∈ D, hammingNorm a % 8 = 0
  weight_coset : ∀ a ∈ D, hammingNorm (x + a) % 8 = r
  odd : r % 2 = 1
  xDist : ∀ a ∈ D, d ≤ hammingNorm (x + a)
  zDist : ∀ u ∈ D.dual, x ⬝ᵥ u ≠ 0 → d ≤ hammingNorm u

variable {D : LinearCode (ZMod 2) ι} {x : ι → ZMod 2} {r d : ℕ}

theorem card_words_eq (C : LinearCode (ZMod 2) ι) :
    #(LinearCode.words C) = 2 ^ Module.finrank (ZMod 2) C := by
  classical
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := C)
  rw [ZMod.card] at h
  rw [← h, Fintype.card_subtype]
  simp [LinearCode.words]

omit [DecidableEq ι] in
theorem sum_count_eq (f : (ι → ZMod 2) → ℕ) (s : Finset (ι → ZMod 2))
    (hf : ∀ a ∈ s, f a ≤ Fintype.card ι) :
    ∑ i ∈ range (Fintype.card ι + 1), (#(s.filter fun a => f a = i) : ℝ) = #s := by
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise]
  exact fun a ha => mem_range.2 (Nat.lt_succ_of_le (hf a ha))

/-- The linear-program data of a code with transversal `T`. -/
noncomputable def lpData (h : IsTransversalTCode D x r d) :
    LPData (Fintype.card ι) d r where
  A := fun i => (A D i : ℝ)
  B := fun i => (B D x i : ℝ)
  P := fun k => (P D x k : ℝ)
  Q := fun k => (Q D x k : ℝ)
  S := #(LinearCode.words D)
  A_nonneg := fun _ => Nat.cast_nonneg _
  B_nonneg := fun _ => Nat.cast_nonneg _
  Q_nonneg := fun _ => Nat.cast_nonneg _
  A_zero := by
    have : (LinearCode.words D).filter (fun a => hammingNorm a = 0) = {0} := by
      ext a
      simp only [mem_filter, LinearCode.mem_words, hammingNorm_eq_zero, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨D.zero_mem, rfl⟩
    simp only [A, this, card_singleton, Nat.cast_one]
  A_eq_zero := fun i hi => by
    simp only [A, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff, LinearCode.mem_words]
    intro a ha hai
    apply hi
    have := h.weight_D a ha
    exact ⟨by omega, hai ▸ hammingNorm_le_card_fintype⟩
  B_eq_zero := fun i hi => by
    simp only [B, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff, LinearCode.mem_words]
    intro a ha hai
    apply hi
    exact ⟨hai ▸ h.weight_coset a ha, hai ▸ h.xDist a ha, hai ▸ hammingNorm_le_card_fintype⟩
  sum_A := sum_count_eq _ _ fun _ _ => hammingNorm_le_card_fintype
  sum_B := sum_count_eq _ _ fun _ _ => hammingNorm_le_card_fintype
  e1 := fun k => by
    have h1 := sum_krawtchouk_A D x k
    have h2 := sum_krawtchouk_B D x k
    have : ∑ i ∈ range (Fintype.card ι + 1),
        (krawtchouk 1 (Fintype.card ι) k i : ℝ) * ((A D i : ℝ) + B D x i) =
        ((∑ i ∈ range (Fintype.card ι + 1), krawtchouk 1 (Fintype.card ι) k i * (A D i : ℤ) +
          ∑ i ∈ range (Fintype.card ι + 1), krawtchouk 1 (Fintype.card ι) k i * (B D x i : ℤ) :
            ℤ) : ℝ) := by
      push_cast
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this, h1, h2]
    push_cast
    ring
  e2 := fun k => by
    have h1 := sum_krawtchouk_A D x k
    have h2 := sum_krawtchouk_B D x k
    have : ∑ i ∈ range (Fintype.card ι + 1),
        (krawtchouk 1 (Fintype.card ι) k i : ℝ) * ((A D i : ℝ) - B D x i) =
        ((∑ i ∈ range (Fintype.card ι + 1), krawtchouk 1 (Fintype.card ι) k i * (A D i : ℤ) -
          ∑ i ∈ range (Fintype.card ι + 1), krawtchouk 1 (Fintype.card ι) k i * (B D x i : ℤ) :
            ℤ) : ℝ) := by
      push_cast
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [this, h1, h2]
    push_cast
    ring
  A_le_P := fun k => by exact_mod_cast A_le_P h.weight_D h.weight_coset k
  Q_eq_zero := fun k hk => by
    simp only [Q, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff, LinearCode.mem_words]
    intro u hu ⟨hwk, hxu⟩
    have := h.zDist u hu hxu
    omega
  S_pow := ⟨Module.finrank (ZMod 2) D, by rw [card_words_eq]; push_cast; rfl⟩

omit [DecidableEq ι] in
theorem r_lt_eight (h : IsTransversalTCode D x r d) : r < 8 := by
  have := h.weight_coset 0 D.zero_mem
  omega

omit [DecidableEq ι] in
/-- **A CSS code with transversal `T` and distance 3 has at least 15 qubits.** -/
theorem fifteen_le_card (h : IsTransversalTCode D x r d) (hd : 3 ≤ d) :
    15 ≤ Fintype.card ι := by
  classical
  by_contra hn
  exact false_of_lpData_14_3 h.odd (r_lt_eight h)
    (((lpData h).ofLE hd).lift 14 (by omega))

omit [DecidableEq ι] in
/-- **A CSS code with transversal `T` and distance 5 has at least 29 qubits.** -/
theorem twentyNine_le_card (h : IsTransversalTCode D x r d) (hd : 5 ≤ d) :
    29 ≤ Fintype.card ι := by
  classical
  by_contra hn
  exact false_of_lpData_28_5 h.odd (r_lt_eight h)
    (((lpData h).ofLE hd).lift 28 (by omega))

omit [DecidableEq ι] in
/-- **A CSS code with transversal `T` and distance 7 has at least 39 qubits.** -/
theorem thirtyNine_le_card (h : IsTransversalTCode D x r d) (hd : 7 ≤ d) :
    39 ≤ Fintype.card ι := by
  classical
  by_contra hn
  exact false_of_lpData_38_7 h.odd (r_lt_eight h)
    (((lpData h).ofLE hd).lift 38 (by omega))

end TransversalT
