/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ConvolutionalDecoding
import FTQCLean.Stabilizer.Distance

/-!
# Tail-biting distances and closed terminations of the codes of Tables 9.2 and 9.3

This file settles the finite versions of the two quantum convolutional codes of Gottesman's
Tables 9.2 and 9.3: their tail-biting codes on a periodic chain of `N` blocks, and their
terminated codes on a window of blocks closed at both ends.

**Tail-biting distances.** The tail-biting code (`QConvCode.tailBiting`) reduces the generators
modulo `D^N - 1`. For a generator `M` supported on two consecutive blocks the syndrome of a
Pauli `v` on the periodic chain is `c(v, D^k M) = v_k ⊙ M[0] + v_{k+1} ⊙ M[1]`
(`form_flatSymp_delay_foldVec`), so the block conditions that prove distance three of the
infinite code (`QConvCode.eq_zero_of_isLogical_of_qwt_le_two`) also prove it on every periodic
chain of `N ≥ 3` blocks: a nonzero error of weight at most two has a nonzero block whose
predecessor vanishes, and either it is isolated or it is followed by one more single-qubit block
(`eq_zero_of_cyclic_syndrome`). Chains of one and two blocks need separate finite checks. The
results are:

* Table 9.2: the tail-biting code on `N` blocks is a `[[5N, N, 3]]` code **for every `N ≥ 1`**
  (for `N = 1` it is the five-qubit code) — no exceptions.
* Table 9.3: the tail-biting code on `N` blocks is a `[[3N, N, 3]]` code for every `N ≥ 3`;
  the exceptions are `N = 2`, a `[[6, 2, 2]]` code (`X` on the first qubit of both blocks
  commutes with all generators, since `(1 + D)(1 + D⁻¹) = D + D⁻¹ ≡ 0` modulo `D² - 1`), and
  `N = 1`, a `[[3, 1, 1]]` code (the folded generators `I Y Z`, `I X Y` leave the first qubit
  untouched).

**Closed terminations.** The book specifies the left terminators (`M₀` for Table 9.2, `M₀`, `M₀'`
for Table 9.3) but not the right terminating unitary `V`. Here the window is closed on the right
by two terminators placed on its last block, in place of the shifts of the generators that stick
out of it:

* Table 9.2, window of blocks `[0, W)`: `M₀`, the `4 W - 2` shifts `D^t M_j` lying in the window,
  and the right terminators `Z` on the middle qubit and `X Z` on the last two qubits of the last
  block (`X Z` is the part of `M₄` on its first block, the mirror image of `M₀ = Z X`). These
  `4 W + 1` generators commute and are independent: a `[[5 W, W - 1]]` code
  (`Table92.closedCode`, `Table92.numLogical_closedCode`).
* Table 9.3, window of blocks `[-1, W)` (shifted by one block, since `M₀`, `M₀'` start on the last
  qubit of block `-1`): `M₀`, `M₀'`, the `2 W` shifts `D^k M_j` (`-1 ≤ k ≤ W - 2`) lying in the
  window — the shifts `D⁻¹ M_j` also fit and commute with `M₀`, `M₀'` — and the right terminators
  `X X X` (the part of `M₁` on its first block) and `I Z Y` on block `W - 1`. These `2 W + 4`
  generators commute and are independent: a `[[3 (W + 1), W - 1]]` code
  (`Table93.closedCode`, `Table93.numLogical_closedCode`).

In both cases the stabilizer is exactly the terminated code of the library (the shifted
generators in the window, with the left terminators) completed by the right terminators
(`hat_closedCode_eq`), and its logical qubits are exactly the `W - 1` bulk logical qubits `X̄_t`,
`Z̄_t` lying in the window (`logical_mem_dual_closedCode`, `form_logX_logZ_window`). Without the
right terminators the codes would have `W + 1` logical qubits, the two extra ones at the right
end. Linear independence is proved by an echelon argument (`linearIndependent_of_pivot`,
`linearIndependent_windowSymp`): each generator has a pivot qubit on its first block.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 9.2.1, Definition 9.3, Tables 9.2 and 9.3 and the discussion of the terminating unitaries
`V_i` and `W` (pp. 146–148).

## Main definitions

* `Table92.rightTerm`, `Table92.closedPoly`, `Table92.closedGen`, `Table92.closedCode`: the
  closed code of Table 9.2 on `W` blocks.
* `Table93.leftTerm`, `Table93.rightTerm`, `Table93.closedPoly`, `Table93.closedGen`,
  `Table93.closedCode`: the closed code of Table 9.3 on the window `[-1, W)`.

## Main statements

* `Convolutional.form_flatSymp_delay_foldVec`: the tail-biting syndrome, block by block.
* `QConvCode.mem_dual_tailBiting_iff`: the normalizer of a tail-biting code.
* `QConvCode.distGE_three_tailBiting`, `QConvCode.distGE_three_tailBiting_two`,
  `QConvCode.distGE_three_tailBiting_one`, `QConvCode.distGE_two_tailBiting`: distance bounds of
  tail-biting codes from block conditions.
* `Table92.distance_tailBiting`: **the tail-biting codes of Table 9.2 have distance exactly `3`
  for every `N ≥ 1`**.
* `Table93.distance_tailBiting`: **those of Table 9.3 have distance exactly `3` for `N ≥ 3`**;
  `Table93.distance_tailBiting_two`, `Table93.distance_tailBiting_one`: distances `2` and `1`
  for `N = 2, 1`.
* `Table92.pairing_closedPoly`, `Table92.linearIndependent_closedGen`,
  `Table92.rank_closedCode`, `Table92.numLogical_closedCode`, `Table92.hat_closedCode_eq`,
  `Table92.logical_mem_dual_closedCode`: the closed code of Table 9.2 is a stabilizer code with
  `4 W + 1` independent commuting generators on `5 W` qubits encoding `W - 1` qubits.
* `Table93.pairing_closedPoly`, `Table93.linearIndependent_closedGen`,
  `Table93.rank_closedCode`, `Table93.numLogical_closedCode`, `Table93.hat_closedCode_eq`,
  `Table93.logical_mem_dual_closedCode`: the closed code of Table 9.3 has `2 W + 4` independent
  commuting generators on `3 (W + 1)` qubits and encodes `W - 1` qubits.

## Left out

* The distance of the closed codes. A computer search (not formalized) gives distance `3` for
  `2 ≤ W ≤ 5` for both tables; without the right terminators both terminated codes have
  boundary logical operators of weight one (Table 9.2) or two (Table 9.3).

## Book ambiguity

* The right terminating unitary `V` (and so the generators it adds at the right end) is not
  specified for either table; the terminators above are one choice making the finite codes
  genuine stabilizer codes whose logical qubits are exactly the bulk ones.
-/

open Finset Matrix Module
open scoped AddMonoidAlgebra

noncomputable section

namespace Convolutional

/-! ### Blocks of tail-biting Paulis -/

section TbBlocks

variable {ι : Type*}

/-- A polynomial supported in `[0, 2)` is `f₀ + f₁ D`. -/
theorem eq_of_polySupportedIn_two {f : F2[ℤ]} (hf : PolySupportedIn f 0 2) :
    f = f.coeff 0 • delay 0 + f.coeff 1 • delay 1 := by
  classical
  refine ext_coeff fun k => ?_
  by_cases h0 : k = 0
  · subst h0; simp [coeff_delay]
  by_cases h1 : k = 1
  · subst h1; simp
  rw [hf.coeff_eq_zero (by omega)]
  simp [coeff_delay, h0, Ne.symm h1]

/-- The blocks of the shift `D^k c` of a word `c` supported in `[0, 2)`, reduced modulo
`D^N - 1`: block `k` is `c[0]` and block `k + 1` is `c[1]` (they add up when `N = 1`). -/
theorem blk_delay_smul_foldVec {N : ℕ} {c : ι → F2[ℤ]} (hc : SupportedIn c 0 2) (k b : ZMod N) :
    blk (delay k • foldVec N c) b =
      (if k = b then blk c 0 else 0) + (if k + 1 = b then blk c 1 else 0) := by
  classical
  have e0 : (0 : ZMod N) = b - k ↔ k = b := by rw [eq_sub_iff_add_eq, zero_add]
  have e1 : (1 : ZMod N) = b - k ↔ k + 1 = b := by rw [eq_sub_iff_add_eq, add_comm]
  funext s
  rw [blk_delay_smul, blk_apply, foldVec_apply, eq_of_polySupportedIn_two (hc s)]
  simp only [map_add, fold_smul, fold_delay, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_delay, smul_eq_mul, Int.cast_zero,
    Int.cast_one, Pi.add_apply, e0, e1]
  split_ifs <;> simp

variable [Fintype ι]

/-- **The syndrome of a Pauli on the periodic chain of `N` blocks** for the shift `D^k M` of a
generator supported on two consecutive blocks: `c(v, D^k M) = v_k ⊙ M[0] + v_{k+1} ⊙ M[1]`
(for `N = 1` the two terms involve the same block). -/
theorem form_flatSymp_delay_foldVec {N : ℕ} [NeZero N] (v : Symp (ZMod N × ι) F2)
    {c : Symp ι F2[ℤ]} (hc : SupportedIn c 0 2) (k : ZMod N) :
    Symp.form v (flatSymp (delay k • foldVec N c)) =
      Symp.form (Symp.block k v) (blk c 0) + Symp.form (Symp.block (k + 1) v) (blk c 1) := by
  classical
  have h : ∀ (a : ZMod N) (w : Symp ι F2),
      ∑ b, Symp.form (Symp.block b v) (if a = b then w else 0) =
        Symp.form (Symp.block a v) w := fun a w => by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun b _ hb => by
      simp [Ne.symm hb]]
    simp
  rw [Symp.form_eq_sum_block]
  simp only [block_flatSymp, blk_delay_smul_foldVec hc, map_add, Finset.sum_add_distrib, h]

end TbBlocks

/-! ### Errors of weight at most two on a periodic chain of blocks -/

section Cyclic

variable {ι κ : Type*} [Fintype ι] {N : ℕ} {m₀ m₁ : κ → Symp ι F2} {e : ZMod N → Symp ι F2}

omit [Fintype ι] in
theorem natCast_ne_zero_of_lt {n : ℕ} (h0 : 0 < n) (hn : n < N) : (n : ZMod N) ≠ 0 := fun h => by
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

theorem weight_add_weight_le_sum [NeZero N] {a b : ZMod N} (hab : a ≠ b) :
    Symp.weight (e a) + Symp.weight (e b) ≤ ∑ g, Symp.weight (e g) := by
  classical
  rw [← Finset.sum_pair (f := fun g => Symp.weight (e g)) hab]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem weight_add_weight_add_weight_le_sum [NeZero N] {a b c : ZMod N} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    Symp.weight (e a) + Symp.weight (e b) + Symp.weight (e c) ≤ ∑ g, Symp.weight (e g) := by
  classical
  have h : a ∉ ({b, c} : Finset (ZMod N)) := by simp [hab, hac]
  rw [add_assoc, ← Finset.sum_pair (f := fun g => Symp.weight (e g)) hbc,
    ← Finset.sum_insert (f := fun g => Symp.weight (e g)) h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem one_le_weight {v : Symp ι F2} (hv : v ≠ 0) : 1 ≤ Symp.weight v :=
  Nat.one_le_iff_ne_zero.2 (mt Symp.weight_eq_zero.1 hv)

/-- An isolated nonzero block of weight at most two is detected by the shifts `D^(g - 1) M_j`
and `D^g M_j` of the generators, if every such Pauli anticommutes with a half of some
generator. -/
theorem false_of_isolated
    (h1 : ∀ e : Symp ι F2, Symp.weight e ≤ 2 → e ≠ 0 →
      ∃ j, Symp.form e (m₀ j) ≠ 0 ∨ Symp.form e (m₁ j) ≠ 0)
    (hsyn : ∀ k j, Symp.form (e k) (m₀ j) + Symp.form (e (k + 1)) (m₁ j) = 0) {g : ZMod N}
    (hg : e g ≠ 0) (hw : Symp.weight (e g) ≤ 2) (hprev : e (g - 1) = 0)
    (hnext : e (g + 1) = 0) : False := by
  obtain ⟨j, hj⟩ := h1 _ hw hg
  have hA := hsyn g j
  have hB := hsyn (g - 1) j
  rw [hnext, map_zero, LinearMap.zero_apply, add_zero] at hA
  rw [hprev, map_zero, LinearMap.zero_apply, zero_add, sub_add_cancel] at hB
  rcases hj with hj | hj
  · exact hj hA
  · exact hj hB

/-- **Errors of weight at most two on a periodic chain of `N ≥ 3` blocks**: if every nonzero
Pauli of weight at most two on a block anticommutes with a half `M_j[0]` or `M_j[1]` of some
generator, and every pair of single-qubit errors on consecutive blocks is detected by one of
the three shifts of some generator that see it, then the only error of total weight at most two
with trivial syndrome `v_k ⊙ M_j[0] + v_{k+1} ⊙ M_j[1]` is zero. -/
theorem eq_zero_of_cyclic_syndrome [NeZero N] (hN : 3 ≤ N)
    (h1 : ∀ e : Symp ι F2, Symp.weight e ≤ 2 → e ≠ 0 →
      ∃ j, Symp.form e (m₀ j) ≠ 0 ∨ Symp.form e (m₁ j) ≠ 0)
    (h2 : ∀ e : Symp ι F2, Symp.weight e = 1 → ∀ e' : Symp ι F2, Symp.weight e' = 1 →
      ∃ j, Symp.form e (m₁ j) ≠ 0 ∨ Symp.form e (m₀ j) + Symp.form e' (m₁ j) ≠ 0 ∨
        Symp.form e' (m₀ j) ≠ 0)
    (hsyn : ∀ k j, Symp.form (e k) (m₀ j) + Symp.form (e (k + 1)) (m₁ j) = 0)
    (hw : ∑ g, Symp.weight (e g) ≤ 2) : e = 0 := by
  classical
  have h1ne : (1 : ZMod N) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt one_pos (by omega)
  have h2ne : (1 + 1 : ZMod N) ≠ 0 := by
    rw [one_add_one_eq_two]; exact_mod_cast natCast_ne_zero_of_lt two_pos (by omega)
  have hsucc : ∀ g : ZMod N, g ≠ g + 1 := fun g h => h1ne (left_eq_add.1 h)
  have hpred : ∀ g : ZMod N, g ≠ g - 1 := fun g h => h1ne (sub_eq_self.1 h.symm)
  by_contra hne0
  obtain ⟨g, hg⟩ : ∃ g, e g ≠ 0 := by
    by_contra h
    push Not at h
    exact hne0 (funext h)
  -- a nonzero block whose predecessor vanishes
  obtain ⟨g0, hg0, hprev⟩ : ∃ g0, e g0 ≠ 0 ∧ e (g0 - 1) = 0 := by
    by_cases ha : e (g - 1) = 0
    · exact ⟨g, hg, ha⟩
    by_cases hb : e (g - 1 - 1) = 0
    · exact ⟨g - 1, ha, hb⟩
    exfalso
    have h3 := (weight_add_weight_add_weight_le_sum (e := e) (hpred g)
      (fun h => h2ne (by rw [sub_sub] at h; exact sub_eq_self.1 h.symm)) (hpred (g - 1))).trans hw
    have := one_le_weight hg
    have := one_le_weight ha
    have := one_le_weight hb
    omega
  have hw0 : Symp.weight (e g0) ≤ 2 := (Finset.single_le_sum (f := fun g => Symp.weight (e g))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ g0)).trans hw
  by_cases hnext : e (g0 + 1) = 0
  · exact false_of_isolated h1 hsyn hg0 hw0 hprev hnext
  -- two consecutive nonzero blocks of weight one, all other blocks zero
  have h12 := (weight_add_weight_le_sum (e := e) (hsucc g0)).trans hw
  have := one_le_weight hg0
  have := one_le_weight hnext
  have hn2 : e (g0 + 1 + 1) = 0 := by
    by_contra hn2
    have h3 := (weight_add_weight_add_weight_le_sum (e := e) (hsucc g0)
      (fun h => h2ne (by rw [add_assoc] at h; exact left_eq_add.1 h)) (hsucc (g0 + 1))).trans hw
    have := one_le_weight hn2
    omega
  obtain ⟨j, hj⟩ := h2 (e g0) (by omega) (e (g0 + 1)) (by omega)
  have hA := hsyn (g0 - 1) j
  have hB := hsyn g0 j
  have hC := hsyn (g0 + 1) j
  rw [hprev, map_zero, LinearMap.zero_apply, zero_add, sub_add_cancel] at hA
  rw [hn2, map_zero, LinearMap.zero_apply, add_zero] at hC
  rcases hj with hj | hj | hj
  · exact hj hA
  · exact hj hB
  · exact hj hC

/-- Errors of weight at most one on a periodic chain of `N ≥ 2` blocks are detected as soon as
every nonzero Pauli of weight at most two on a block anticommutes with a half of some
generator. -/
theorem eq_zero_of_cyclic_syndrome_of_le_one [NeZero N] (hN : 2 ≤ N)
    (h1 : ∀ e : Symp ι F2, Symp.weight e ≤ 2 → e ≠ 0 →
      ∃ j, Symp.form e (m₀ j) ≠ 0 ∨ Symp.form e (m₁ j) ≠ 0)
    (hsyn : ∀ k j, Symp.form (e k) (m₀ j) + Symp.form (e (k + 1)) (m₁ j) = 0)
    (hw : ∑ g, Symp.weight (e g) ≤ 1) : e = 0 := by
  classical
  have h1ne : (1 : ZMod N) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt one_pos (by omega)
  by_contra hne0
  obtain ⟨g, hg⟩ : ∃ g, e g ≠ 0 := by
    by_contra h
    push Not at h
    exact hne0 (funext h)
  have hother : ∀ b, g ≠ b → e b = 0 := fun b hb => by
    by_contra h
    have := (weight_add_weight_le_sum (e := e) hb).trans hw
    have := one_le_weight hg
    have := one_le_weight h
    omega
  have hw0 : Symp.weight (e g) ≤ 2 := ((Finset.single_le_sum (f := fun g => Symp.weight (e g))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)).trans hw).trans (by norm_num)
  exact false_of_isolated h1 hsyn hg hw0 (hother _ fun h => h1ne (sub_eq_self.1 h.symm))
    (hother _ fun h => h1ne (left_eq_add.1 h))

/-- **Errors of weight at most two on a periodic chain of two blocks.** -/
theorem eq_zero_of_cyclic_syndrome_two {e : ZMod 2 → Symp ι F2}
    (h1 : ∀ e : Symp ι F2, Symp.weight e ≤ 2 → e ≠ 0 →
      ∃ j, Symp.form e (m₀ j) ≠ 0 ∨ Symp.form e (m₁ j) ≠ 0)
    (h2 : ∀ e : Symp ι F2, Symp.weight e = 1 → ∀ e' : Symp ι F2, Symp.weight e' = 1 →
      ∃ j, Symp.form e (m₀ j) + Symp.form e' (m₁ j) ≠ 0 ∨
        Symp.form e' (m₀ j) + Symp.form e (m₁ j) ≠ 0)
    (hsyn : ∀ k j, Symp.form (e k) (m₀ j) + Symp.form (e (k + 1)) (m₁ j) = 0)
    (hw : ∑ g, Symp.weight (e g) ≤ 2) : e = 0 := by
  classical
  have hs0 := hsyn 0
  have hs1 := hsyn 1
  rw [zero_add] at hs0
  rw [show (1 + 1 : ZMod 2) = 0 from rfl] at hs1
  have hw' : Symp.weight (e 0) + Symp.weight (e 1) ≤ 2 :=
    (weight_add_weight_le_sum (e := e) (show (0 : ZMod 2) ≠ 1 by decide)).trans hw
  by_cases h0 : e 0 = 0
  · by_cases h1' : e 1 = 0
    · funext g; fin_cases g; exacts [h0, h1']
    · obtain ⟨j, hj⟩ := h1 _ (by omega) h1'
      have hA := hs0 j
      have hB := hs1 j
      rw [h0, map_zero, LinearMap.zero_apply, zero_add] at hA
      rw [h0, map_zero, LinearMap.zero_apply, add_zero] at hB
      rcases hj with hj | hj <;> [exact absurd hB hj; exact absurd hA hj]
  · by_cases h1' : e 1 = 0
    · obtain ⟨j, hj⟩ := h1 _ (by omega) h0
      have hA := hs0 j
      have hB := hs1 j
      rw [h1', map_zero, LinearMap.zero_apply, add_zero] at hA
      rw [h1', map_zero, LinearMap.zero_apply, zero_add] at hB
      rcases hj with hj | hj <;> [exact absurd hA hj; exact absurd hB hj]
    · have := one_le_weight h0
      have := one_le_weight h1'
      obtain ⟨j, hj⟩ := h2 (e 0) (by omega) (e 1) (by omega)
      rcases hj with hj | hj <;> [exact absurd (hs0 j) hj; exact absurd (hs1 j) hj]

end Cyclic

/-! ### Weight of tail-biting Paulis -/

section TbWeight

variable {ι : Type*} [Fintype ι]

/-- A polynomial Pauli supported on two consecutive blocks keeps its weight on a periodic chain
of at least two blocks. -/
theorem weight_flatSymp_foldVec {N : ℕ} [NeZero N] (hN : 2 ≤ N) {v : Symp ι F2[ℤ]}
    (hv : SupportedIn v 0 2) :
    Symp.weight (flatSymp (foldVec N v)) = Symp.weight (blk v 0) + Symp.weight (blk v 1) := by
  classical
  have h1 : (1 : ZMod N) ≠ 0 := by exact_mod_cast natCast_ne_zero_of_lt one_pos (by omega)
  have hb : ∀ b, Symp.block b (flatSymp (foldVec N v)) =
      (if 0 = b then blk v 0 else 0) + (if 1 = b then blk v 1 else 0) := fun b => by
    have := blk_delay_smul_foldVec hv (0 : ZMod N) b
    rw [delay_zero, one_smul, zero_add] at this
    rw [block_flatSymp, this]
  rw [Symp.weight_eq_sum_block, Finset.sum_eq_add (0 : ZMod N) 1 h1.symm
    (fun c _ hc => by simp [hb, Ne.symm hc.1, Ne.symm hc.2]) (by simp) (by simp)]
  simp [hb, h1, h1.symm]

/-- On a single block, the two halves of a polynomial Pauli supported on two consecutive blocks
add up. -/
theorem weight_flatSymp_foldVec_one {v : Symp ι F2[ℤ]} (hv : SupportedIn v 0 2) :
    Symp.weight (flatSymp (foldVec 1 v)) = Symp.weight (blk v 0 + blk v 1) := by
  classical
  have := blk_delay_smul_foldVec hv (0 : ZMod 1) 0
  rw [delay_zero, one_smul, zero_add, Subsingleton.elim (1 : ZMod 1) 0] at this
  rw [Symp.weight_eq_sum_block, Fintype.sum_subsingleton _ 0, block_flatSymp, this]
  simp

omit [Fintype ι] in
theorem eq_zero_of_block_eq_zero {N : ℕ} {v : Symp (ZMod N × ι) F2}
    (h : ∀ b, Symp.block b v = 0) : v = 0 := by
  funext u
  rcases u with ⟨b, i⟩ | ⟨b, i⟩
  · exact congrFun (h b) (Sum.inl i)
  · exact congrFun (h b) (Sum.inr i)

theorem weight_block_le {N : ℕ} [NeZero N] (v : Symp (ZMod N × ι) F2) (b : ZMod N) :
    Symp.weight (Symp.block b v) ≤ Symp.weight v := by
  rw [Symp.weight_eq_sum_block v]
  exact Finset.single_le_sum (f := fun g => Symp.weight (Symp.block g v))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)

end TbWeight

/-- A stabilizer has distance exactly `d` when it has distance at least `d` and some element of
the normalizer outside the stabilizer (up to phase) has weight `d`. -/
theorem distance_eq_of_distGE {ν : Type*} [Fintype ν] {S : StabCode ν} {d : ℕ}
    (hd : S.DistGE d) {v : Symp ν F2} (hv : v ∈ Symp.dual S.hat) (hv' : v ∉ S.hat)
    (hw : Symp.weight v = d) : S.distance = d :=
  le_antisymm (hw ▸ iInf_le (fun v : {v : Symp ν F2 // v ∈ Symp.dual S.hat ∧ v ∉ S.hat} =>
    (Symp.weight v.val : ℕ∞)) ⟨v, hv, hv'⟩) (StabCode.le_distance_iff.2 hd)

/-! ### The normalizer and the distance of tail-biting codes -/

namespace QConvCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (Q : QConvCode ι κ)

omit [Fintype κ] [DecidableEq κ] in
theorem toSymp_tbGen (N : ℕ) [NeZero N] (p : ZMod N × κ) :
    (Q.tbGen N p).toSymp = flatSymp (delay p.1 • foldVec N (Q.gen p.2)) := by
  simp [tbGen, tbPauli]

/-- **The normalizer of the tail-biting code**: the Paulis commuting with every reduced shift
`D^k M_j` of every generator. -/
theorem mem_dual_tailBiting_iff (hL : HasLeftInverse Q.gen) {N : ℕ} [NeZero N]
    {v : Symp (ZMod N × ι) F2} :
    v ∈ Symp.dual (Q.tailBiting hL N).hat ↔
      ∀ (k : ZMod N) j, Symp.form v (flatSymp (delay k • foldVec N (Q.gen j))) = 0 := by
  rw [(Q.isBasis_tailBiting hL N).isGeneratedBy.hat_eq, Symp.mem_dual']
  constructor
  · intro h k j
    exact h _ (Submodule.subset_span ⟨(k, j), Q.toSymp_tbGen N (k, j)⟩)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      simp only [toSymp_tbGen]
      exact h p.1 p.2
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]

/-- The syndrome of an element of the normalizer of the tail-biting code, block by block. -/
theorem syndrome_eq_zero_of_mem_dual (hQ : ∀ j, SupportedIn (Q.gen j) 0 2)
    (hL : HasLeftInverse Q.gen) {N : ℕ} [NeZero N] {v : Symp (ZMod N × ι) F2}
    (hv : v ∈ Symp.dual (Q.tailBiting hL N).hat) (k : ZMod N) (j : κ) :
    Symp.form (Symp.block k v) (blk (Q.gen j) 0) +
      Symp.form (Symp.block (k + 1) v) (blk (Q.gen j) 1) = 0 := by
  rw [← form_flatSymp_delay_foldVec v (hQ j) k]
  exact (Q.mem_dual_tailBiting_iff hL).1 hv k j

/-- **Distance at least three of long tail-biting codes**: under the block conditions of
`QConvCode.eq_zero_of_isLogical_of_qwt_le_two` (the ones proving distance three of the infinite
code), every tail-biting code on `N ≥ 3` blocks has distance at least three. -/
theorem distGE_three_tailBiting (hQ : ∀ j, SupportedIn (Q.gen j) 0 2)
    (hL : HasLeftInverse Q.gen) {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (h1 : ∀ e : Symp ι F2, Symp.weight e ≤ 2 → e ≠ 0 →
      ∃ j, Symp.form e (blk (Q.gen j) 0) ≠ 0 ∨ Symp.form e (blk (Q.gen j) 1) ≠ 0)
    (h2 : ∀ e : Symp ι F2, Symp.weight e = 1 → ∀ e' : Symp ι F2, Symp.weight e' = 1 →
      ∃ j, Symp.form e (blk (Q.gen j) 1) ≠ 0 ∨
        Symp.form e (blk (Q.gen j) 0) + Symp.form e' (blk (Q.gen j) 1) ≠ 0 ∨
        Symp.form e' (blk (Q.gen j) 0) ≠ 0) :
    (Q.tailBiting hL N).DistGE 3 := by
  rw [StabCode.distGE_iff_symp]
  intro v hv hw
  rw [eq_zero_of_block_eq_zero (congrFun (eq_zero_of_cyclic_syndrome
    (m₀ := fun j => blk (Q.gen j) 0) (m₁ := fun j => blk (Q.gen j) 1)
    (e := fun b => Symp.block b v) hN h1 h2
    (Q.syndrome_eq_zero_of_mem_dual hQ hL hv) (by rw [← Symp.weight_eq_sum_block]; omega)))]
  exact zero_mem _

/-- Tail-biting codes on `N ≥ 2` blocks detect every single-qubit error. -/
theorem distGE_two_tailBiting (hQ : ∀ j, SupportedIn (Q.gen j) 0 2)
    (hL : HasLeftInverse Q.gen) {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (h1 : ∀ e : Symp ι F2, Symp.weight e ≤ 2 → e ≠ 0 →
      ∃ j, Symp.form e (blk (Q.gen j) 0) ≠ 0 ∨ Symp.form e (blk (Q.gen j) 1) ≠ 0) :
    (Q.tailBiting hL N).DistGE 2 := by
  rw [StabCode.distGE_iff_symp]
  intro v hv hw
  rw [eq_zero_of_block_eq_zero (congrFun (eq_zero_of_cyclic_syndrome_of_le_one
    (m₀ := fun j => blk (Q.gen j) 0) (m₁ := fun j => blk (Q.gen j) 1)
    (e := fun b => Symp.block b v) hN h1 (Q.syndrome_eq_zero_of_mem_dual hQ hL hv)
    (by rw [← Symp.weight_eq_sum_block]; omega)))]
  exact zero_mem _

/-- Distance at least three of the tail-biting code on two blocks. -/
theorem distGE_three_tailBiting_two (hQ : ∀ j, SupportedIn (Q.gen j) 0 2)
    (hL : HasLeftInverse Q.gen)
    (h1 : ∀ e : Symp ι F2, Symp.weight e ≤ 2 → e ≠ 0 →
      ∃ j, Symp.form e (blk (Q.gen j) 0) ≠ 0 ∨ Symp.form e (blk (Q.gen j) 1) ≠ 0)
    (h2 : ∀ e : Symp ι F2, Symp.weight e = 1 → ∀ e' : Symp ι F2, Symp.weight e' = 1 →
      ∃ j, Symp.form e (blk (Q.gen j) 0) + Symp.form e' (blk (Q.gen j) 1) ≠ 0 ∨
        Symp.form e' (blk (Q.gen j) 0) + Symp.form e (blk (Q.gen j) 1) ≠ 0) :
    (Q.tailBiting hL 2).DistGE 3 := by
  rw [StabCode.distGE_iff_symp]
  intro v hv hw
  rw [eq_zero_of_block_eq_zero (congrFun (eq_zero_of_cyclic_syndrome_two
    (m₀ := fun j => blk (Q.gen j) 0) (m₁ := fun j => blk (Q.gen j) 1)
    (e := fun b => Symp.block b v) h1 h2 (Q.syndrome_eq_zero_of_mem_dual hQ hL hv)
    (by rw [← Symp.weight_eq_sum_block]; omega)))]
  exact zero_mem _

/-- Distance at least three of the tail-biting code on one block (all of `D` set to `1`). -/
theorem distGE_three_tailBiting_one (hQ : ∀ j, SupportedIn (Q.gen j) 0 2)
    (hL : HasLeftInverse Q.gen)
    (h0 : ∀ e : Symp ι F2, Symp.weight e ≤ 2 → e ≠ 0 →
      ∃ j, Symp.form e (blk (Q.gen j) 0) + Symp.form e (blk (Q.gen j) 1) ≠ 0) :
    (Q.tailBiting hL 1).DistGE 3 := by
  rw [StabCode.distGE_iff_symp]
  intro v hv hw
  have hb : ∀ b, Symp.block b v = 0 := fun b => by
    by_contra hne
    obtain ⟨j, hj⟩ := h0 _ ((weight_block_le v b).trans (by omega)) hne
    have := Q.syndrome_eq_zero_of_mem_dual hQ hL hv b j
    rw [Subsingleton.elim (b + 1) b] at this
    exact hj this
  rw [eq_zero_of_block_eq_zero hb]
  exact zero_mem _

/-- The tail-biting version of a polynomial Pauli whose polynomial products with the generators
vanish modulo `D^N - 1` lies in the normalizer of the tail-biting code. -/
theorem flatSymp_foldVec_mem_dual (hL : HasLeftInverse Q.gen) {N : ℕ} [NeZero N]
    {v : Symp ι F2[ℤ]} (hv : ∀ j, fold N (polyForm v (Q.gen j)) = 0) :
    flatSymp (foldVec N v) ∈ Symp.dual (Q.tailBiting hL N).hat := by
  rw [mem_dual_tailBiting_iff]
  intro k j
  have := (commute_tbPauli_iff N v (Q.gen j) 0 k).2 (by rw [hv j]; rfl)
  rwa [Pauli.commute_iff, tbPauli, tbPauli, Pauli.toSymp_herm, Pauli.toSymp_herm, delay_zero,
    one_smul] at this

/-- A tail-biting Pauli with a partner in the normalizer is not in the stabilizer. -/
theorem flatSymp_foldVec_notMem_hat (hL : HasLeftInverse Q.gen) {N : ℕ} [NeZero N]
    {v w : Symp ι F2[ℤ]} (hw : ∀ j, fold N (polyForm w (Q.gen j)) = 0)
    (hvw : (fold N (polyForm v w)).coeff 0 ≠ 0) :
    flatSymp (foldVec N v) ∉ (Q.tailBiting hL N).hat := fun hmem => by
  have h := Symp.mem_dual.1 (Q.flatSymp_foldVec_mem_dual hL hw) _ hmem
  apply hvw
  have := (commute_tbPauli_iff N v w 0 0).1 (by
    rw [Pauli.commute_iff, tbPauli, tbPauli, Pauli.toSymp_herm, Pauli.toSymp_herm, delay_zero,
      one_smul, one_smul]
    exact h)
  rwa [sub_self] at this

end QConvCode

/-! ### Tail-biting distances of the codes of Tables 9.2 and 9.3 -/

theorem coeff_one_zmod (N : ℕ) : (1 : F2[ZMod N]).coeff 0 ≠ 0 := by
  rw [← delay_zero, coeff_delay_self]
  exact one_ne_zero

namespace Table92

set_option maxRecDepth 100000 in
theorem detect_one : ∀ e : Symp (Fin 5) F2, Symp.weight e ≤ 2 → e ≠ 0 →
    ∃ j, Symp.form e (blk (code.gen j) 0) ≠ 0 ∨ Symp.form e (blk (code.gen j) 1) ≠ 0 := by
  have key : ∀ e : Symp (Fin 5) F2, Symp.weight e ≤ 2 → e ≠ 0 →
      ∃ j, Symp.form e (half j 0) ≠ 0 ∨ Symp.form e (half j 1) ≠ 0 := by decide
  intro e he he0
  simpa [code, ← blk_gen] using key e he he0

set_option maxRecDepth 100000 in
theorem detect_two : ∀ e : Symp (Fin 5) F2, Symp.weight e = 1 → ∀ e' : Symp (Fin 5) F2,
    Symp.weight e' = 1 → ∃ j, Symp.form e (blk (code.gen j) 1) ≠ 0 ∨
      Symp.form e (blk (code.gen j) 0) + Symp.form e' (blk (code.gen j) 1) ≠ 0 ∨
      Symp.form e' (blk (code.gen j) 0) ≠ 0 := by
  have key : ∀ e : Symp (Fin 5) F2, Symp.weight e = 1 → ∀ e' : Symp (Fin 5) F2,
      Symp.weight e' = 1 → ∃ j, Symp.form e (half j 1) ≠ 0 ∨
        Symp.form e (half j 0) + Symp.form e' (half j 1) ≠ 0 ∨
        Symp.form e' (half j 0) ≠ 0 := by decide
  intro e he e' he'
  simpa [code, ← blk_gen] using key e he e' he'

set_option maxRecDepth 100000 in
/-- On two blocks, a pair of single-qubit errors is detected by one of the two wrapped shifts. -/
theorem detect_two_cyclic : ∀ e : Symp (Fin 5) F2, Symp.weight e = 1 → ∀ e' : Symp (Fin 5) F2,
    Symp.weight e' = 1 → ∃ j,
      Symp.form e (blk (code.gen j) 0) + Symp.form e' (blk (code.gen j) 1) ≠ 0 ∨
      Symp.form e' (blk (code.gen j) 0) + Symp.form e (blk (code.gen j) 1) ≠ 0 := by
  have key : ∀ e : Symp (Fin 5) F2, Symp.weight e = 1 → ∀ e' : Symp (Fin 5) F2,
      Symp.weight e' = 1 → ∃ j,
        Symp.form e (half j 0) + Symp.form e' (half j 1) ≠ 0 ∨
        Symp.form e' (half j 0) + Symp.form e (half j 1) ≠ 0 := by decide
  intro e he e' he'
  simpa [code, ← blk_gen] using key e he e' he'

set_option maxRecDepth 100000 in
/-- On one block (`D = 1`), the folded generators `M_j[0] + M_j[1]` detect every error of weight
at most two: they generate the five-qubit code. -/
theorem detect_one_folded : ∀ e : Symp (Fin 5) F2, Symp.weight e ≤ 2 → e ≠ 0 →
    ∃ j, Symp.form e (blk (code.gen j) 0) + Symp.form e (blk (code.gen j) 1) ≠ 0 := by
  have key : ∀ e : Symp (Fin 5) F2, Symp.weight e ≤ 2 → e ≠ 0 →
      ∃ j, Symp.form e (half j 0) + Symp.form e (half j 1) ≠ 0 := by decide
  intro e he he0
  simpa [code, ← blk_gen] using key e he he0

/-- Every tail-biting code of Table 9.2 has distance at least three. -/
theorem distGE_three_tailBiting (N : ℕ) [NeZero N] :
    (code.tailBiting hasLeftInverse N).DistGE 3 := by
  rcases (show N = 1 ∨ N = 2 ∨ 3 ≤ N by have := NeZero.ne N; omega) with rfl | rfl | hN
  · exact code.distGE_three_tailBiting_one supportedIn_gen hasLeftInverse detect_one_folded
  · exact code.distGE_three_tailBiting_two supportedIn_gen hasLeftInverse detect_one
      detect_two_cyclic
  · exact code.distGE_three_tailBiting supportedIn_gen hasLeftInverse hN detect_one detect_two

theorem supportedIn_logZ : SupportedIn logZ 0 2 := by
  intro u
  rcases u with i | i <;> fin_cases i <;> exact polySupportedIn_of_mem (by simp [logZ])

theorem blk_logZ_zero : blk logZ 0 = Symp.mk ![0, 1, 0, 0, 0] ![0, 0, 0, 1, 0] := by
  funext u; rcases u with i | i <;> fin_cases i <;> simp [logZ, coeff_delay]

theorem blk_logZ_one : blk logZ 1 = Symp.mk ![1, 0, 0, 0, 0] 0 := by
  funext u; rcases u with i | i <;> fin_cases i <;> simp [logZ]

/-- **The tail-biting codes of Table 9.2 have distance exactly three**, on every number `N ≥ 1`
of blocks: they are `[[5N, N, 3]]` codes (for `N = 1`, the five-qubit code). The logical
`Z̄ = X I Z I X` is a weight-three element of the normalizer outside the stabilizer. -/
theorem distance_tailBiting (N : ℕ) [NeZero N] :
    (code.tailBiting hasLeftInverse N).distance = 3 := by
  refine distance_eq_of_distGE (distGE_three_tailBiting N)
    (code.flatSymp_foldVec_mem_dual hasLeftInverse (v := logZ) fun j => ?_)
    (code.flatSymp_foldVec_notMem_hat hasLeftInverse (w := logX) (fun j => ?_) ?_) ?_
  · rw [show code.gen j = gen j from rfl, polyForm_logZ_gen, map_zero]
  · rw [show code.gen j = gen j from rfl, polyForm_logX_gen, map_zero]
  · rw [← bar_polyForm, polyForm_logX_logZ, map_one, map_one]
    exact coeff_one_zmod N
  · rcases (show N = 1 ∨ 2 ≤ N by have := NeZero.ne N; omega) with rfl | hN
    · rw [weight_flatSymp_foldVec_one supportedIn_logZ, blk_logZ_zero, blk_logZ_one]
      decide
    · rw [weight_flatSymp_foldVec hN supportedIn_logZ, blk_logZ_zero, blk_logZ_one]
      decide

end Table92

namespace Table93

set_option maxRecDepth 100000 in
theorem detect_one : ∀ e : Symp (Fin 3) F2, Symp.weight e ≤ 2 → e ≠ 0 →
    ∃ j, Symp.form e (blk (code.gen j) 0) ≠ 0 ∨ Symp.form e (blk (code.gen j) 1) ≠ 0 := by
  have key : ∀ e : Symp (Fin 3) F2, Symp.weight e ≤ 2 → e ≠ 0 →
      ∃ j, Symp.form e (half j 0) ≠ 0 ∨ Symp.form e (half j 1) ≠ 0 := by decide
  intro e he he0
  simpa [code, ← blk_gen] using key e he he0

set_option maxRecDepth 100000 in
theorem detect_two : ∀ e : Symp (Fin 3) F2, Symp.weight e = 1 → ∀ e' : Symp (Fin 3) F2,
    Symp.weight e' = 1 → ∃ j, Symp.form e (blk (code.gen j) 1) ≠ 0 ∨
      Symp.form e (blk (code.gen j) 0) + Symp.form e' (blk (code.gen j) 1) ≠ 0 ∨
      Symp.form e' (blk (code.gen j) 0) ≠ 0 := by
  have key : ∀ e : Symp (Fin 3) F2, Symp.weight e = 1 → ∀ e' : Symp (Fin 3) F2,
      Symp.weight e' = 1 → ∃ j, Symp.form e (half j 1) ≠ 0 ∨
        Symp.form e (half j 0) + Symp.form e' (half j 1) ≠ 0 ∨
        Symp.form e' (half j 0) ≠ 0 := by decide
  intro e he e' he'
  simpa [code, ← blk_gen] using key e he e' he'

theorem supportedIn_logX : SupportedIn logX 0 2 := by
  intro u
  rcases u with i | i <;> fin_cases i <;> exact polySupportedIn_of_mem (by simp [logX])

theorem blk_logX_zero : blk logX 0 = Symp.mk ![1, 1, 0] ![0, 1, 1] := by
  funext u; rcases u with i | i <;> fin_cases i <;> simp [logX]

theorem blk_logX_one : blk logX 1 = 0 := by
  funext u; rcases u with i | i <;> fin_cases i <;> simp [logX]

/-- **The tail-biting codes of Table 9.3 on `N ≥ 3` blocks have distance exactly three**: they
are `[[3N, N, 3]]` codes, and `X̄ = X Y Z` has weight three. -/
theorem distance_tailBiting {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    (code.tailBiting hasLeftInverse N).distance = 3 := by
  refine distance_eq_of_distGE
    (code.distGE_three_tailBiting supportedIn_gen hasLeftInverse hN detect_one detect_two)
    (code.flatSymp_foldVec_mem_dual hasLeftInverse (v := logX) fun j => ?_)
    (code.flatSymp_foldVec_notMem_hat hasLeftInverse (w := logZ) (fun j => ?_) ?_) ?_
  · rw [show code.gen j = gen j from rfl, polyForm_logX_gen, map_zero]
  · rw [show code.gen j = gen j from rfl, polyForm_logZ_gen, map_zero]
  · rw [polyForm_logX_logZ, map_one]
    exact coeff_one_zmod N
  · rw [weight_flatSymp_foldVec (by omega) supportedIn_logX, blk_logX_zero, blk_logX_one]
    decide

/-- `X ⊗ I ⊗ I` on both blocks of the periodic chain of two blocks: a logical operator of weight
two of the tail-biting code on two blocks (it is not a logical operator of the infinite code). -/
def shortLogical : Symp (Fin 3) F2[ℤ] := Symp.mk ![1 + delay 1, 0, 0] 0

theorem fold_polyForm_shortLogical_gen (j : Fin 2) :
    fold 2 (polyForm shortLogical (code.gen j)) = 0 := by
  fin_cases j
  · simp [shortLogical, code, gen, polyForm, dotBar, Fin.sum_univ_three]
  · simp [shortLogical, code, gen, polyForm, dotBar, Fin.sum_univ_three, mul_add, add_mul,
      ← delay_add, add_comm (delay (1 : ZMod 2) : F2[ZMod 2]) 1]

theorem coeff_fold_polyForm_shortLogical_logZ :
    (fold 2 (polyForm shortLogical logZ)).coeff 0 ≠ 0 := by
  have h : (delay (1 : ZMod 2) : F2[ZMod 2]).coeff 0 = 0 := by rw [coeff_delay]; decide
  simp [shortLogical, logZ, polyForm, dotBar, Fin.sum_univ_three, h]

theorem supportedIn_shortLogical : SupportedIn shortLogical 0 2 := by
  intro u
  rcases u with i | i <;> fin_cases i <;>
    first
    | exact polySupportedIn_of_mem (Or.inl rfl)
    | exact polySupportedIn_of_mem (Or.inr (Or.inr (Or.inr rfl)))

/-- **The tail-biting code of Table 9.3 on two blocks has distance two**: it is a `[[6, 2, 2]]`
code. Single-qubit errors are detected, but `X ⊗ I ⊗ I` on both blocks commutes with the four
generators `M₁ + D M₁`, … (the polynomial products `(1 + D)(1 + D⁻¹) = D + D⁻¹` vanish modulo
`D² - 1`) and anticommutes with `Z̄ = Z X Y`. -/
theorem distance_tailBiting_two : (code.tailBiting hasLeftInverse 2).distance = 2 := by
  refine distance_eq_of_distGE
    (code.distGE_two_tailBiting supportedIn_gen hasLeftInverse le_rfl detect_one)
    (code.flatSymp_foldVec_mem_dual hasLeftInverse fold_polyForm_shortLogical_gen)
    (code.flatSymp_foldVec_notMem_hat hasLeftInverse (w := logZ) (fun j => ?_)
      coeff_fold_polyForm_shortLogical_logZ) ?_
  · rw [show code.gen j = gen j from rfl, polyForm_logZ_gen, map_zero]
  · rw [weight_flatSymp_foldVec le_rfl supportedIn_shortLogical]
    have h0 : blk shortLogical 0 = Symp.mk ![1, 0, 0] 0 := by
      funext u; rcases u with i | i <;> fin_cases i <;> simp [shortLogical, coeff_delay]
    have h1 : blk shortLogical 1 = Symp.mk ![1, 0, 0] 0 := by
      funext u; rcases u with i | i <;> fin_cases i <;> simp [shortLogical]
    rw [h0, h1]
    decide

/-- `X` on the first qubit: on a single block (`D = 1`) it commutes with both folded generators
`M₁(1) = I Y Z` and `M₂(1) = I X Y`. -/
def singleLogical : Symp (Fin 3) F2[ℤ] := Symp.mk ![1, 0, 0] 0

theorem fold_polyForm_singleLogical_gen (j : Fin 2) :
    fold 1 (polyForm singleLogical (code.gen j)) = 0 := by
  have h : (delay (-1 : ZMod 1) : F2[ZMod 1]) = 1 := by
    rw [Subsingleton.elim (-1 : ZMod 1) 0, delay_zero]
  fin_cases j
  · simp [singleLogical, code, gen, polyForm, dotBar, Fin.sum_univ_three]
  · simp [singleLogical, code, gen, polyForm, dotBar, Fin.sum_univ_three, h]

/-- **The tail-biting code of Table 9.3 on one block has distance one**: it is a `[[3, 1, 1]]`
code whose first qubit is untouched by the folded generators `I Y Z` and `I X Y`. -/
theorem distance_tailBiting_one : (code.tailBiting hasLeftInverse 1).distance = 1 := by
  refine distance_eq_of_distGE (StabCode.distGE_one _)
    (code.flatSymp_foldVec_mem_dual hasLeftInverse fold_polyForm_singleLogical_gen)
    (code.flatSymp_foldVec_notMem_hat hasLeftInverse (w := logZ) (fun j => ?_) ?_) ?_
  · rw [show code.gen j = gen j from rfl, polyForm_logZ_gen, map_zero]
  · simp [singleLogical, logZ, polyForm, dotBar, Fin.sum_univ_three]
  · have hs : SupportedIn singleLogical 0 2 := by
      intro u
      rcases u with i | i <;> fin_cases i <;> exact polySupportedIn_of_mem (by simp [singleLogical])
    rw [weight_flatSymp_foldVec_one hs]
    have h0 : blk singleLogical 0 + blk singleLogical 1 = Symp.mk ![1, 0, 0] 0 := by
      funext u; rcases u with i | i <;> fin_cases i <;> simp [singleLogical]
    rw [h0]
    decide

end Table93

/-! ### Echelon form -/

section Echelon

theorem eq_and_eq_of_mul_add {R x y x' y' : ℕ} (hy : y < R) (hy' : y' < R)
    (h : R * x + y = R * x' + y') : x = x' ∧ y = y' := by
  rcases lt_trichotomy x x' with hx | rfl | hx
  · have : R * (x + 1) ≤ R * x' := Nat.mul_le_mul_left _ hx
    rw [mul_add, mul_one] at this
    omega
  · omega
  · have : R * (x' + 1) ≤ R * x := Nat.mul_le_mul_left _ hx
    rw [mul_add, mul_one] at this
    omega

/-- **Echelon form.** A family of vectors, each with a *pivot* coordinate at which it does not
vanish and below which (for a ranking of the coordinates) it vanishes, the pivots having
distinct ranks, is linearly independent. -/
theorem linearIndependent_of_pivot {I α K : Type*} [Finite I] [Field K] {v : I → α → K}
    (r : α → ℕ) (p : I → α) (hinj : Function.Injective (r ∘ p)) (hp : ∀ i, v i (p i) ≠ 0)
    (hlow : ∀ i a, r a < r (p i) → v i a = 0) : LinearIndependent K v := by
  classical
  have := Fintype.ofFinite I
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  set S := Finset.univ.filter fun i => c i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, by simp [S, hi]⟩
  obtain ⟨i0, hi0, hmin⟩ := S.exists_min_image (fun i => r (p i)) hS
  have hc0 : c i0 ≠ 0 := by simpa [S] using hi0
  have := congrFun hc (p i0)
  rw [Finset.sum_apply, Finset.sum_eq_single i0] at this
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact mul_ne_zero hc0 (hp i0) this
  · intro i _ hi
    by_cases hci : c i = 0
    · simp [hci]
    · have hle := hmin i (by simp [S, hci])
      have hlt : r (p i0) < r (p i) := lt_of_le_of_ne hle fun h => hi (hinj h.symm)
      simp [hlow i _ hlt]
  · simp

/-- **Echelon form of windowed polynomial Paulis.** Let each `P i` vanish before the block
`s i` of the window `[a, a + W)` and have, on block `s i`, a pivot coordinate `c i` (nonzero,
with all coordinates of smaller rank zero). If the pairs `(s i, rank (c i))` are distinct, the
windowed Paulis are linearly independent. -/
theorem linearIndependent_windowSymp {ι I : Type*} [Finite I] {R : ℕ} (rk : ι ⊕ ι → ℕ)
    (hrk : ∀ c, rk c < R) {a : ℤ} {W : ℕ} (P : I → Symp ι F2[ℤ]) (s : I → ℤ)
    (c : I → ι ⊕ ι) (hs : ∀ i, a ≤ s i ∧ s i < a + W)
    (hlow : ∀ i k, k < s i → blk (P i) k = 0)
    (hpiv : ∀ i, blk (P i) (s i) (c i) ≠ 0)
    (hpre : ∀ i c', rk c' < rk (c i) → blk (P i) (s i) c' = 0)
    (hinj : Function.Injective fun i => (s i, rk (c i))) :
    LinearIndependent F2 fun i => windowSymp a W (P i) := by
  let t : I → Fin W := fun i => ⟨(s i - a).toNat, by have := hs i; omega⟩
  have ht : ∀ i, a + ((t i : ℕ) : ℤ) = s i := fun i => by
    have := hs i
    simp only [t]
    omega
  let p : I → (Fin W × ι) ⊕ (Fin W × ι) := fun i =>
    Sum.map (fun q => (t i, q)) (fun q => (t i, q)) (c i)
  have hp2 : ∀ i, Sum.map Prod.snd Prod.snd (p i) = c i := fun i => by
    simp only [p]; cases c i <;> rfl
  have hp1 : ∀ i, (Sum.elim Prod.fst Prod.fst (p i) : Fin W) = t i := fun i => by
    simp only [p]; cases c i <;> rfl
  have hval : ∀ i u, windowSymp a W (P i) u =
      blk (P i) (a + (Sum.elim Prod.fst Prod.fst u : Fin W)) (Sum.map Prod.snd Prod.snd u) :=
    fun _ _ => rfl
  refine linearIndependent_of_pivot
    (fun u => R * ((Sum.elim Prod.fst Prod.fst u : Fin W) : ℕ) + rk (Sum.map Prod.snd Prod.snd u))
    p ?_ ?_ ?_
  · intro i i' h
    simp only [Function.comp_apply, hp1, hp2] at h
    obtain ⟨h1, h2⟩ := eq_and_eq_of_mul_add (hrk _) (hrk _) h
    apply hinj
    simp only [Prod.mk.injEq]
    refine ⟨?_, h2⟩
    rw [← ht i, ← ht i', h1]
  · intro i
    rw [hval, hp1, hp2, ht]
    exact hpiv i
  · intro i u hu
    simp only [hp1, hp2] at hu
    rw [hval]
    rcases lt_trichotomy ((Sum.elim Prod.fst Prod.fst u : Fin W) : ℕ) (t i) with h | h | h
    · rw [hlow i _ (by have := ht i; omega)]
      rfl
    · rw [h] at hu
      rw [h, ht]
      exact hpre i _ (by omega)
    · exfalso
      have := Nat.mul_le_mul_left R (show (t i : ℕ) + 1 ≤ _ from h)
      rw [mul_add, mul_one] at this
      have := hrk (c i)
      omega

end Echelon

@[simp] theorem pairing_self {ι : Type*} [Fintype ι] (v : Symp ι F2[ℤ]) : pairing v v = 0 := by
  simp [pairing]

/-- The symplectic product of Paulis of the infinite chain is symmetric. -/
theorem pairing_comm {ι : Type*} [Fintype ι] (v w : Symp ι F2[ℤ]) :
    pairing v w = pairing w v := by
  unfold pairing
  congr 1
  funext g
  rw [Symp.form_swap, F2.neg_eq]

/-- The normalizer of the span of a family of vectors. -/
theorem mem_dual_span_range {ν ι' : Type*} [Fintype ν] (g : ι' → Symp ν F2) {v : Symp ν F2} :
    v ∈ Symp.dual (Submodule.span F2 (Set.range g)) ↔ ∀ i, Symp.form (g i) v = 0 := by
  rw [Symp.mem_dual]
  constructor
  · exact fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]

theorem coeff_ite_one_zero {k : ℤ} (hk : k ≠ 0) (c : Prop) [Decidable c] :
    (if c then (1 : F2[ℤ]) else 0).coeff k = 0 := by
  split_ifs
  · rw [coeff_one_int, ite_eq_right_iff]; exact fun h => absurd h hk
  · rfl

/-! ### The closed terminated code of Table 9.2 -/

theorem polySupportedIn_one_of_mem {f : F2[ℤ]} (hf : f ∈ ({0, 1} : Set F2[ℤ])) :
    PolySupportedIn f 0 1 := by
  classical
  rcases hf with rfl | rfl
  · intro k hk; simp at hk
  · intro k hk
    rw [coeff_one_int] at hk
    split_ifs at hk with h
    · omega
    · exact absurd rfl hk

/-- The ranking of the coordinates of a block used for the echelon forms below: `X` on qubit `q`
before `Z` on qubit `q`, before qubit `q + 1`. -/
def qrank {n : ℕ} : Fin n ⊕ Fin n → ℕ := Sum.elim (fun q => 2 * q) (fun q => 2 * q + 1)

namespace Table92

/-- The right terminators of the code of Table 9.2 (the book does not specify them). Entry `2`
is `Z` on the middle qubit of a block, put in place of the shift `D^(W-1) M₃` that sticks out of
the window `[0, W)`; entry `3` is `X Z` on the last two qubits of a block, put in place of
`D^(W-1) M₄`: it is the part of `M₄` on its first block, the mirror image of `M₀ = Z X`.
Entries `0`, `1` are never used, since the shifts of `M₁` and `M₂` always fit. -/
def rightTerm : Fin 4 → Symp (Fin 5) F2[ℤ] :=
  ![0, 0, Symp.mk 0 ![0, 0, 1, 0, 0], Symp.mk ![0, 0, 0, 1, 0] ![0, 0, 0, 0, 1]]

/-- The shift `D^t M_j` fits in the window of blocks `[0, W)`: `M₁` and `M₂` act on one block,
`M₃` and `M₄` on two. -/
def Fits (W : ℕ) (p : Fin W × Fin 4) : Prop := (p.2 : ℕ) < 2 ∨ (p.1 : ℕ) + 1 < W

instance (W : ℕ) : DecidablePred (Fits W) := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The generators of the closed code of Table 9.2 on the blocks `[0, W)`, as polynomial
Paulis: the left terminator `M₀`, the shifts `D^t M_j` lying in the window, and, in place of the
two shifts `D^(W-1) M₃`, `D^(W-1) M₄` sticking out of it, the right terminators. -/
def closedPoly (W : ℕ) : Option (Fin W × Fin 4) → Symp (Fin 5) F2[ℤ]
  | none => M0
  | some p => delay (p.1 : ℤ) • if Fits W p then gen p.2 else rightTerm p.2

theorem polyForm_M0_rightTerm (j : Fin 4) : polyForm M0 (rightTerm j) = 0 := by
  fin_cases j <;> simp [M0, rightTerm, polyForm, dotBar, Fin.sum_univ_five]

theorem polyForm_rightTerm_rightTerm (j j' : Fin 4) :
    polyForm (rightTerm j) (rightTerm j') = 0 := by
  fin_cases j <;> fin_cases j' <;> simp [rightTerm, polyForm, dotBar, Fin.sum_univ_five]

/-- Only `M₃` meets a right terminator, and only on its own block. -/
theorem polyForm_gen_rightTerm (j j' : Fin 4) :
    polyForm (gen j) (rightTerm j') = if j = 2 ∧ 2 ≤ j' then 1 else 0 := by
  fin_cases j <;> fin_cases j' <;> simp [gen, rightTerm, polyForm, dotBar, Fin.sum_univ_five]

theorem pairing_gen_rightTerm {W : ℕ} {p p' : Fin W × Fin 4} (h : Fits W p) (h' : ¬Fits W p') :
    pairing (delay (p.1 : ℤ) • gen p.2) (delay (p'.1 : ℤ) • rightTerm p'.2) = 0 := by
  rw [pairing_delay_smul, ← coeff_polyForm, polyForm_gen_rightTerm]
  split_ifs with hc
  · rw [coeff_one_int, ite_eq_right_iff]
    intro hk
    exfalso
    have h2 : (p.2 : ℕ) = 2 := by rw [hc.1]; rfl
    simp only [Fits, not_or, not_lt] at h h'
    omega
  · rfl

theorem pairing_closedPoly (W : ℕ) (i i' : Option (Fin W × Fin 4)) :
    pairing (closedPoly W i) (closedPoly W i') = 0 := by
  have hM0 : ∀ p : Fin W × Fin 4, pairing M0 (closedPoly W (some p)) = 0 := fun p => by
    simp only [closedPoly]
    split_ifs
    · exact (pairing_M0 (Int.natCast_nonneg _)).1 p.2
    · rw [← coeff_polyForm, polyForm_M0_rightTerm]; rfl
  rcases i with _ | p <;> rcases i' with _ | p'
  · exact pairing_self M0
  · exact hM0 p'
  · rw [pairing_comm]; exact hM0 p
  · simp only [closedPoly]
    by_cases h : Fits W p <;> by_cases h' : Fits W p' <;> simp only [h, h', ite_true, ite_false]
    · exact code.pairing_delay_gen _ _ _ _
    · exact pairing_gen_rightTerm h h'
    · rw [pairing_comm]; exact pairing_gen_rightTerm h' h
    · have ht : p.1 = p'.1 := by
        simp only [Fits, not_or, not_lt] at h h'
        exact Fin.ext (by omega)
      rw [pairing_delay_smul, ht, sub_self, ← coeff_polyForm, polyForm_rightTerm_rightTerm]
      rfl

theorem supportedIn_gen_one {j : Fin 4} (hj : (j : ℕ) < 2) : SupportedIn (gen j) 0 1 := by
  intro u
  fin_cases j
  · rcases u with i | i <;> fin_cases i <;> exact polySupportedIn_one_of_mem (by simp [gen])
  · rcases u with i | i <;> fin_cases i <;> exact polySupportedIn_one_of_mem (by simp [gen])
  · simp at hj
  · simp at hj

theorem supportedIn_rightTerm (j : Fin 4) : SupportedIn (rightTerm j) 0 1 := by
  intro u
  fin_cases j <;> rcases u with i | i <;> fin_cases i <;>
    exact polySupportedIn_one_of_mem (by simp [rightTerm])

/-- All generators of the closed code lie in the window `[0, W)`. -/
theorem supportedIn_closedPoly {W : ℕ} (hW : 0 < W) (i : Option (Fin W × Fin 4)) :
    SupportedIn (closedPoly W i) 0 W := by
  rcases i with _ | p
  · exact supportedIn_M0.mono hW
  · simp only [closedPoly]
    have ht := p.1.isLt
    split_ifs with h
    · rcases h with h | h
      · exact ((supportedIn_gen_one h).delay_smul _).widen (by simp) (by simp)
      · exact ((supportedIn_gen p.2).delay_smul _).widen (by simp) (by simp; omega)
    · exact ((supportedIn_rightTerm p.2).delay_smul _).widen (by simp) (by simp)

/-- The generators of the closed code of Table 9.2, as symplectic vectors on the `5 W` qubits of
the window. -/
def closedGen (W : ℕ) (i : Option (Fin W × Fin 4)) : Symp (Fin W × Fin 5) F2 :=
  windowSymp 0 W (closedPoly W i)

theorem form_closedGen {W : ℕ} (hW : 0 < W) (i i' : Option (Fin W × Fin 4)) :
    Symp.form (closedGen W i) (closedGen W i') = 0 := by
  rw [closedGen, closedGen, form_windowSymp (supportedIn_closedPoly hW i), pairing_closedPoly]

/-- The parts on their first block of `M₀`, of the generators and of the right terminators. -/
def rightHalf : Fin 4 → Symp (Fin 5) F2 :=
  ![0, 0, Symp.mk 0 ![0, 0, 1, 0, 0], Symp.mk ![0, 0, 0, 1, 0] ![0, 0, 0, 0, 1]]

theorem blk_rightTerm (j : Fin 4) : blk (rightTerm j) 0 = rightHalf j := by
  funext u
  fin_cases j <;> rcases u with i | i <;> fin_cases i <;> simp [rightTerm, rightHalf]

theorem blk_M0 : blk M0 0 = Symp.mk ![0, 1, 0, 0, 0] ![1, 0, 0, 0, 0] := by
  funext u
  rcases u with i | i <;> fin_cases i <;> simp [M0]

/-- The pivot of each generator of the closed code: `X` on qubit `j` of block `t` for `D^t M_j`
(and for the terminator `X Z`), `Z` on qubit `2` for the terminator `Z`, `Z` on qubit `0` of
block `0` for `M₀`. -/
def pivot (W : ℕ) : Option (Fin W × Fin 4) → Fin 5 ⊕ Fin 5
  | none => Sum.inr 0
  | some p => if Fits W p ∨ p.2 ≠ 2 then Sum.inl p.2.castSucc else Sum.inr 2

/-- The first block of each generator. -/
def start (W : ℕ) : Option (Fin W × Fin 4) → ℤ
  | none => 0
  | some p => p.1

set_option maxRecDepth 10000 in
theorem linearIndependent_closedGen {W : ℕ} (hW : 0 < W) :
    LinearIndependent F2 (closedGen W) := by
  have hgen : ∀ j : Fin 4, half j 0 (Sum.inl j.castSucc) ≠ 0 ∧
      ∀ c', qrank c' < qrank (Sum.inl j.castSucc : Fin 5 ⊕ Fin 5) → half j 0 c' = 0 := by decide
  have hrt : (rightHalf 2 (Sum.inr 2) ≠ 0 ∧ ∀ c', qrank c' < qrank (Sum.inr 2 : Fin 5 ⊕ Fin 5) →
      rightHalf 2 c' = 0) ∧ (rightHalf 3 (Sum.inl 3) ≠ 0 ∧
      ∀ c', qrank c' < qrank (Sum.inl 3 : Fin 5 ⊕ Fin 5) → rightHalf 3 c' = 0) := by decide
  have hM0 : Symp.mk ![0, 1, 0, 0, 0] ![1, 0, 0, 0, 0] (Sum.inr 0) ≠ (0 : F2) ∧
      ∀ c', qrank c' < qrank (Sum.inr 0 : Fin 5 ⊕ Fin 5) →
        Symp.mk ![0, 1, 0, 0, 0] ![1, 0, 0, 0, 0] c' = (0 : F2) := by decide
  have hblk : ∀ p : Fin W × Fin 4, blk (closedPoly W (some p)) (p.1 : ℤ) =
      if Fits W p then half p.2 0 else rightHalf p.2 := fun p => by
    simp only [closedPoly, blk_delay_smul, sub_self]
    split_ifs
    · exact blk_gen p.2 0
    · exact blk_rightTerm p.2
  have hnf : ∀ p : Fin W × Fin 4, ¬Fits W p → p.2 = 2 ∨ p.2 = 3 := fun p h => by
    simp only [Fits, not_or, not_lt] at h
    have := p.2.isLt
    rcases p with ⟨t, j⟩
    fin_cases j <;> simp_all
  refine linearIndependent_windowSymp (R := 10) qrank (fun c => by
    rcases c with q | q <;> simp [qrank] <;> omega) (closedPoly W) (start W) (pivot W)
    (fun i => ?_) (fun i k hk => ?_) (fun i => ?_) (fun i c' hc' => ?_) ?_
  · rcases i with _ | p
    · simp [start, hW]
    · simp [start]
  · rcases i with _ | p
    · exact blk_eq_zero_of_supportedIn supportedIn_M0 (by simp [start] at hk; omega)
    · simp only [start] at hk
      simp only [closedPoly, blk_delay_smul]
      split_ifs
      · exact blk_eq_zero_of_supportedIn (supportedIn_gen p.2) (by omega)
      · exact blk_eq_zero_of_supportedIn (supportedIn_rightTerm p.2) (by omega)
  · rcases i with _ | p
    · simp only [start, pivot, closedPoly]
      rw [blk_M0]
      exact hM0.1
    · simp only [start, pivot]
      rw [hblk]
      by_cases h : Fits W p
      · simp only [h, true_or, ite_true]
        exact (hgen p.2).1
      · rcases hnf p h with h2 | h2
        · simp only [h, h2, false_or, ne_eq, not_true_eq_false, ite_false]
          exact hrt.1.1
        · simp only [h, h2, false_or, ne_eq, ite_false]
          exact hrt.2.1
  · rcases i with _ | p
    · simp only [start, pivot, closedPoly] at hc' ⊢
      rw [blk_M0]
      exact hM0.2 c' hc'
    · simp only [start, pivot] at hc' ⊢
      rw [hblk]
      by_cases h : Fits W p
      · simp only [h, true_or, ite_true] at hc' ⊢
        exact (hgen p.2).2 c' hc'
      · rcases hnf p h with h2 | h2
        · simp only [h, h2, false_or, ne_eq, not_true_eq_false, ite_false] at hc' ⊢
          exact hrt.1.2 c' hc'
        · simp only [h, h2, false_or, ne_eq, ite_false] at hc' ⊢
          exact hrt.2.2 c' hc'
  · intro i i' h
    simp only [Prod.mk.injEq] at h
    rcases i with _ | ⟨t, j⟩ <;> rcases i' with _ | ⟨t', j'⟩
    · rfl
    · exfalso
      simp only [start, pivot] at h
      split_ifs at h <;> simp [qrank] at h; omega
    · exfalso
      simp only [start, pivot] at h
      split_ifs at h <;> simp [qrank] at h
    · simp only [start, pivot, Nat.cast_inj] at h
      have ht : t = t' := Fin.ext (by exact_mod_cast h.1)
      subst ht
      have hj : j = j' := by
        split_ifs at h with h1 h2 h2
        · exact Fin.ext (by simpa [qrank] using h.2)
        · simp [qrank] at h; omega
        · simp [qrank] at h; omega
        · simp only [not_or, not_not] at h1 h2; rw [h1.2, h2.2]
      rw [hj]

/-- **The closed terminated code of Table 9.2** on the window of blocks `[0, W)`: the stabilizer
code on `5 W` qubits generated by the left terminator `M₀`, the shifted generators lying in the
window, and the right terminators (`Z` on the middle qubit and `X Z` on the last two qubits of
the last block), which all commute and are independent. -/
def closedCode (W : ℕ) (hW : 0 < W) : StabCode (Fin W × Fin 5) :=
  StabCode.ofGenerators (fun i => Pauli.herm (closedGen W i)) (fun _ => Pauli.isHermitian_herm _)
    (fun i i' => by
      rw [Pauli.commute_iff, Pauli.toSymp_herm, Pauli.toSymp_herm]
      exact form_closedGen hW i i')
    (by
      rw [GenPauli.isIndependent_iff]
      simpa only [Pauli.toSymp_herm] using linearIndependent_closedGen hW)

theorem isBasis_closedCode (W : ℕ) (hW : 0 < W) :
    (closedCode W hW).IsBasis fun i => Pauli.herm (closedGen W i) :=
  StabCode.ofGenerators_isBasis _ _ _ _

theorem hat_closedCode (W : ℕ) (hW : 0 < W) :
    (closedCode W hW).hat = Submodule.span F2 (Set.range (closedGen W)) := by
  rw [(isBasis_closedCode W hW).isGeneratedBy.hat_eq]
  simp only [Pauli.toSymp_herm]

/-- **The closed code of Table 9.2 has `4 W + 1` independent generators**: `M₀`, the `2 W`
shifts of `M₁`, `M₂`, the `2 (W - 1)` shifts of `M₃`, `M₄` lying in the window, and the two
right terminators. -/
theorem rank_closedCode (W : ℕ) (hW : 0 < W) : (closedCode W hW).rank = 4 * W + 1 := by
  rw [← (isBasis_closedCode W hW).card_eq, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- **The closed code of Table 9.2 on `W` blocks is a `[[5 W, W - 1]]` code**: it encodes the
`W - 1` logical qubits `X̄_t, Z̄_t` (`t + 2 ≤ W`) of the shifts lying in the window. -/
theorem numLogical_closedCode (W : ℕ) (hW : 0 < W) : (closedCode W hW).numLogical = W - 1 := by
  rw [StabCode.numLogical, rank_closedCode, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

/-- A generator of the infinite code fitting in the window `[0, W)` is one of the generators of
the closed code. -/
theorem exists_fits_of_fitsIn {W : ℕ} (q : code.FitsIn 0 W) :
    ∃ t : Fin W, (t : ℤ) = q.val.1 ∧ Fits W (t, q.val.2) := by
  have h0 := nonneg_of_fitsIn q
  have hnz : ∀ (d : ℤ) (u : Fin 5 ⊕ Fin 5), (gen q.val.2 u).coeff d ≠ 0 → q.val.1 + d < W :=
    fun d u hu => by
      have := q.property u (q.val.1 + d) (by
        change (delay q.val.1 * code.gen q.val.2 u).coeff (q.val.1 + d) ≠ 0
        rwa [coeff_delay_mul, add_sub_cancel_left])
      omega
  have hb0 : ∀ j, ∃ u, (gen j u).coeff 0 ≠ 0 := fun j => by
    by_contra h
    push Not at h
    have := blk_gen j 0
    have h0' : half j 0 = 0 := by rw [← this]; funext u; exact h u
    revert h0'
    fin_cases j <;> decide
  have hb1 : ∀ j : Fin 4, 2 ≤ (j : ℕ) → ∃ u, (gen j u).coeff 1 ≠ 0 := fun j hj => by
    fin_cases j
    · simp at hj
    · simp at hj
    · exact ⟨Sum.inl 0, by simp [gen]⟩
    · exact ⟨Sum.inl 1, by simp [gen]⟩
  obtain ⟨u, hu⟩ := hb0 q.val.2
  have hlt := hnz 0 u hu
  refine ⟨⟨q.val.1.toNat, by omega⟩, by simp [h0], ?_⟩
  by_cases hj : (q.val.2 : ℕ) < 2
  · exact Or.inl hj
  · obtain ⟨u', hu'⟩ := hb1 q.val.2 (by omega)
    have := hnz 1 u' hu'
    exact Or.inr (by simp only; omega)

/-- The right terminators placed on the last block of the window `[0, W)`. -/
def rightTermGen (W : ℕ) (j : Fin 4) : Symp (Fin W × Fin 5) F2 :=
  windowSymp 0 W (delay ((W : ℤ) - 1) • rightTerm j)

/-- **The closed code is the terminated code of Table 9.2 completed by the right terminators**:
its stabilizer is spanned by that of `Table92.terminated` (the left terminator `M₀` and the
shifted generators lying in the window) together with `Z` on the middle qubit and `X Z` on the
last two qubits of the last block. -/
theorem hat_closedCode_eq (W : ℕ) (hW : 0 < W) :
    (closedCode W hW).hat =
      (terminated W hW).hat ⊔ Submodule.span F2 {rightTermGen W 2, rightTermGen W 3} := by
  rw [hat_closedCode, terminated, hat_stabOfIsotropic]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rcases i with _ | p
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨none, rfl⟩)
    · by_cases h : Fits W p
      · refine Submodule.mem_sup_left (Submodule.subset_span ⟨some ⟨((p.1 : ℤ), p.2), ?_⟩, ?_⟩)
        · have := supportedIn_closedPoly hW (some p)
          exact (by simpa only [closedPoly, h, ite_true] using this :
            SupportedIn (delay ((p.1 : ℕ) : ℤ) • gen p.2) 0 W)
        · simp only [termGen, QConvCode.truncGen, closedGen, closedPoly, h, ite_true]
          rfl
      · have ht : ((p.1 : ℕ) : ℤ) = (W : ℤ) - 1 := by
          simp only [Fits, not_or, not_lt] at h
          have := p.1.isLt
          omega
        have hc : closedGen W (some p) = rightTermGen W p.2 := by
          simp only [closedGen, closedPoly, h, ite_false, rightTermGen, ht]
        refine Submodule.mem_sup_right (Submodule.subset_span ?_)
        rw [hc]
        have hp := p.2.isLt
        rcases p with ⟨t, j⟩
        simp only [Fits, not_or, not_lt] at h
        fin_cases j
        · simp at h
        · simp at h
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ rfl
  · refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨q, rfl⟩
      rcases q with _ | q
      · exact Submodule.subset_span ⟨none, rfl⟩
      · obtain ⟨t, ht, hfit⟩ := exists_fits_of_fitsIn q
        refine Submodule.subset_span ⟨some (t, q.val.2), ?_⟩
        simp only [closedGen, closedPoly, hfit, ite_true, termGen, QConvCode.truncGen, ht]
        rfl
    · have hlast : ∀ j : Fin 4, 2 ≤ (j : ℕ) →
          rightTermGen W j ∈ Submodule.span F2 (Set.range (closedGen W)) := fun j hj => by
        refine Submodule.subset_span ⟨some (⟨W - 1, by omega⟩, j), ?_⟩
        have h : ¬Fits W (⟨W - 1, by omega⟩, j) := by simp [Fits]; omega
        have hc : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
        simp only [closedGen, closedPoly, h, ite_false, rightTermGen, hc]
      rintro _ (rfl | rfl)
      · exact hlast 2 (by decide)
      · exact hlast 3 (by decide)

theorem supportedIn_logX : SupportedIn logX 0 2 := by
  intro u
  rcases u with i | i <;> fin_cases i <;> exact polySupportedIn_of_mem (by simp [logX])

theorem polyForm_rightTerm_logX (j : Fin 4) :
    polyForm (rightTerm j) logX = if 2 ≤ j then 1 else 0 := by
  fin_cases j <;> simp [rightTerm, logX, polyForm, dotBar, Fin.sum_univ_five]

theorem polyForm_rightTerm_logZ (j : Fin 4) :
    polyForm (rightTerm j) logZ = if j = 3 then 1 else 0 := by
  fin_cases j <;> simp [rightTerm, logZ, polyForm, dotBar, Fin.sum_univ_five]

/-- The shifted logical operators lying in the window commute with all generators of the closed
code. -/
theorem pairing_closedPoly_logical {W : ℕ} {t : ℕ} (ht : t + 2 ≤ W) {L : Symp (Fin 5) F2[ℤ]}
    (hL : L = logX ∨ L = logZ) (i : Option (Fin W × Fin 4)) :
    pairing (closedPoly W i) (delay (t : ℤ) • L) = 0 := by
  have hgen : ∀ j, polyForm (gen j) L = 0 := fun j => by
    rcases hL with rfl | rfl
    · rw [← bar_polyForm, polyForm_logX_gen, map_zero]
    · rw [← bar_polyForm, polyForm_logZ_gen, map_zero]
  rcases i with _ | p
  · rcases hL with rfl | rfl
    · exact (pairing_M0 (Int.natCast_nonneg t)).2.1
    · exact (pairing_M0 (Int.natCast_nonneg t)).2.2
  · simp only [closedPoly]
    rw [pairing_delay_smul, ← coeff_polyForm]
    split_ifs with h
    · rw [hgen]; rfl
    · have hp : (p.1 : ℕ) + 1 = W := by
        simp only [Fits, not_or, not_lt] at h; have := p.1.isLt; omega
      have hk : (t : ℤ) - (p.1 : ℕ) ≠ 0 := by omega
      rcases hL with rfl | rfl
      · rw [polyForm_rightTerm_logX]; exact coeff_ite_one_zero hk _
      · rw [polyForm_rightTerm_logZ]; exact coeff_ite_one_zero hk _

/-- **The logical operators of the closed code of Table 9.2**: for `t + 2 ≤ W`, the shifts
`D^t X̄`, `D^t Z̄` lying in the window are in the normalizer of the closed code, and they form
`W - 1` conjugate pairs — all the logical qubits of the code (`numLogical_closedCode`). -/
theorem logical_mem_dual_closedCode {W : ℕ} (hW : 0 < W) {t : ℕ} (ht : t + 2 ≤ W) :
    windowSymp 0 W (delay (t : ℤ) • logX) ∈ Symp.dual (closedCode W hW).hat ∧
      windowSymp 0 W (delay (t : ℤ) • logZ) ∈ Symp.dual (closedCode W hW).hat := by
  rw [hat_closedCode, mem_dual_span_range, mem_dual_span_range]
  refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    rw [closedGen, form_windowSymp (supportedIn_closedPoly hW i)]
  · exact pairing_closedPoly_logical ht (Or.inl rfl) i
  · exact pairing_closedPoly_logical ht (Or.inr rfl) i

theorem form_logX_logZ_window {W t t' : ℕ} (ht : t + 2 ≤ W) :
    Symp.form (windowSymp 0 W (delay (t : ℤ) • logX)) (windowSymp 0 W (delay (t' : ℤ) • logZ)) =
      if t = t' then 1 else 0 := by
  rw [form_windowSymp ((supportedIn_logX.delay_smul _).widen (by simp) (by simp; omega)),
    pairing_delay_smul, ← coeff_polyForm, polyForm_logX_logZ, coeff_one_int]
  split_ifs <;> first | rfl | omega

end Table92

/-! ### The closed terminated code of Table 9.3 -/

namespace Table93

/-- The left terminators `M₀ = X X Z Y` and `M₀' = Z Z Y X` (Table 9.3), whose first qubit is
the last qubit of block `-1`. -/
def leftTerm : Fin 2 → Symp (Fin 3) F2[ℤ] := ![M0, M0']

/-- The right terminators of the code of Table 9.3 (the book does not specify them), put on the
last block in place of the shifts of `M₁`, `M₂` sticking out of the window: `X X X`, the part of
`M₁` on its first block, and `I Z Y`, its product with the logical `X̄ = X Y Z` of that block. -/
def rightTerm : Fin 2 → Symp (Fin 3) F2[ℤ] := ![Symp.mk ![1, 1, 1] 0, Symp.mk ![0, 0, 1] ![0, 1, 1]]

theorem polyForm_leftTerm_rightTerm (i j : Fin 2) :
    polyForm (leftTerm i) (rightTerm j) = if i = 0 ∧ j = 0 then 0 else delay (-1) := by
  fin_cases i <;> fin_cases j <;>
    simp [leftTerm, M0, M0', rightTerm, polyForm, dotBar, Fin.sum_univ_three, add_comm,
      add_left_comm]

theorem polyForm_gen_rightTerm (j j' : Fin 2) :
    polyForm (gen j) (rightTerm j') = if j = 1 then 1 else 0 := by
  fin_cases j <;> fin_cases j' <;>
    simp [gen, rightTerm, polyForm, dotBar, Fin.sum_univ_three, add_comm, add_left_comm]

theorem polyForm_rightTerm_rightTerm (j j' : Fin 2) :
    polyForm (rightTerm j) (rightTerm j') = 0 := by
  fin_cases j <;> fin_cases j' <;> simp [rightTerm, polyForm, dotBar, Fin.sum_univ_three]

/-- The generators of the closed code of Table 9.3 on the window of blocks `[-1, W)`, as
polynomial Paulis: the left terminators `M₀`, `M₀'`, the shifts `D^(t-1) M_j` (`t < W`) lying
in the window, and the right terminators on block `W - 1` (in place of `D^(W-1) M_j`). -/
def closedPoly (W : ℕ) : Fin 2 ⊕ (Fin (W + 1) × Fin 2) → Symp (Fin 3) F2[ℤ]
  | .inl i => leftTerm i
  | .inr p => delay ((p.1 : ℤ) - 1) • if (p.1 : ℕ) < W then gen p.2 else rightTerm p.2

theorem pairing_leftTerm (i : Fin 2) {W : ℕ} (hW : 0 < W) (p : Fin (W + 1) × Fin 2) :
    pairing (leftTerm i) (closedPoly W (.inr p)) = 0 := by
  rcases p with ⟨t, j⟩
  simp only [closedPoly]
  rw [← coeff_polyForm]
  split_ifs with ht
  · fin_cases i <;> fin_cases j <;>
      simp [leftTerm, polyForm_M0_gen, polyForm_M0'_gen, coeff_delay] <;> omega
  · rw [polyForm_leftTerm_rightTerm]
    split_ifs
    · rfl
    · rw [coeff_delay, ite_eq_right_iff]
      intro h
      omega

theorem pairing_closedPoly {W : ℕ} (hW : 0 < W) (i i' : Fin 2 ⊕ (Fin (W + 1) × Fin 2)) :
    pairing (closedPoly W i) (closedPoly W i') = 0 := by
  have hLL : ∀ a b : Fin 2, pairing (leftTerm a) (leftTerm b) = 0 := fun a b => by
    have h := (pairing_M0 (le_refl 0)).1
    fin_cases a <;> fin_cases b
    · exact pairing_self _
    · exact h
    · rw [pairing_comm]; exact h
    · exact pairing_self _
  rcases i with a | p <;> rcases i' with b | p'
  · exact hLL a b
  · exact pairing_leftTerm a hW p'
  · rw [pairing_comm]; exact pairing_leftTerm b hW p
  · simp only [closedPoly]
    have hgr : ∀ q q' : Fin (W + 1) × Fin 2, (q.1 : ℕ) < W → ¬(q'.1 : ℕ) < W →
        pairing (delay ((q.1 : ℤ) - 1) • gen q.2) (delay ((q'.1 : ℤ) - 1) • rightTerm q'.2) = 0 :=
      fun q q' hq hq' => by
        rw [pairing_delay_smul, ← coeff_polyForm, polyForm_gen_rightTerm]
        split_ifs
        · rw [coeff_one_int, ite_eq_right_iff]
          intro h
          omega
        · rfl
    by_cases h : (p.1 : ℕ) < W <;> by_cases h' : (p'.1 : ℕ) < W <;>
      simp only [h, h', ite_true, ite_false]
    · exact code.pairing_delay_gen _ _ _ _
    · exact hgr p p' h h'
    · rw [pairing_comm]; exact hgr p' p h' h
    · have ht : (p.1 : ℕ) = p'.1 := by have := p.1.isLt; have := p'.1.isLt; omega
      rw [pairing_delay_smul, ht, sub_self, ← coeff_polyForm, polyForm_rightTerm_rightTerm]
      rfl

theorem polySupportedIn_of_mem' {f : F2[ℤ]}
    (hf : f ∈ ({0, 1, delay (-1), 1 + delay (-1)} : Set F2[ℤ])) : PolySupportedIn f (-1) 2 := by
  have h0 : PolySupportedIn (1 : F2[ℤ]) (-1) 2 := fun k hk => by
    rw [coeff_one_int] at hk; split_ifs at hk with h <;> [omega; exact absurd rfl hk]
  have h1 : PolySupportedIn (delay (-1) : F2[ℤ]) (-1) 2 := fun k hk => by
    rw [coeff_delay] at hk; split_ifs at hk with h <;> [omega; exact absurd rfl hk]
  rcases hf with rfl | rfl | rfl | rfl
  · intro k hk; simp at hk
  · exact h0
  · exact h1
  · exact h0.add h1

theorem supportedIn_M0 : SupportedIn M0 (-1) 2 := by
  intro u
  rcases u with i | i <;> fin_cases i <;> exact polySupportedIn_of_mem' (by simp [M0])

theorem supportedIn_M0' : SupportedIn M0' (-1) 2 := by
  intro u
  rcases u with i | i <;> fin_cases i <;> exact polySupportedIn_of_mem' (by simp [M0'])

theorem supportedIn_rightTerm (j : Fin 2) : SupportedIn (rightTerm j) 0 1 := by
  intro u
  fin_cases j <;> rcases u with i | i <;> fin_cases i <;>
    exact polySupportedIn_one_of_mem (by simp [rightTerm])

/-- All generators of the closed code lie in the window `[-1, W)`. -/
theorem supportedIn_closedPoly {W : ℕ} (hW : 0 < W) (i : Fin 2 ⊕ (Fin (W + 1) × Fin 2)) :
    SupportedIn (closedPoly W i) (-1) (W + 1) := by
  rcases i with a | p
  · fin_cases a
    · exact supportedIn_M0.mono (by omega)
    · exact supportedIn_M0'.mono (by omega)
  · simp only [closedPoly]
    have ht := p.1.isLt
    split_ifs with h
    · exact ((supportedIn_gen p.2).delay_smul _).widen (by simp only [zero_add]; omega)
        (by simp only [zero_add]; omega)
    · exact ((supportedIn_rightTerm p.2).delay_smul _).widen (by simp only [zero_add]; omega)
        (by simp only [zero_add]; omega)

/-- The generators of the closed code of Table 9.3, as symplectic vectors on the `3 (W + 1)`
qubits of the window `[-1, W)`. -/
def closedGen (W : ℕ) (i : Fin 2 ⊕ (Fin (W + 1) × Fin 2)) : Symp (Fin (W + 1) × Fin 3) F2 :=
  windowSymp (-1) (W + 1) (closedPoly W i)

theorem form_closedGen {W : ℕ} (hW : 0 < W) (i i' : Fin 2 ⊕ (Fin (W + 1) × Fin 2)) :
    Symp.form (closedGen W i) (closedGen W i') = 0 := by
  rw [closedGen, closedGen, form_windowSymp (supportedIn_closedPoly hW i), pairing_closedPoly hW]

/-- The pivot of each generator for the echelon form. -/
def pivot (W : ℕ) : Fin 2 ⊕ (Fin (W + 1) × Fin 2) → Fin 3 ⊕ Fin 3
  | .inl i => if i = 0 then .inl 2 else .inr 2
  | .inr p => if p.2 = 0 then .inl 0 else if (p.1 : ℕ) < W then .inr 0 else .inr 1

/-- The first block of each generator. -/
def start (W : ℕ) : Fin 2 ⊕ (Fin (W + 1) × Fin 2) → ℤ
  | .inl _ => -1
  | .inr p => (p.1 : ℤ) - 1

theorem blk_leftTerm (i : Fin 2) :
    blk (leftTerm i) (-1) = ![Symp.mk ![0, 0, 1] 0, Symp.mk 0 ![0, 0, 1]] i := by
  funext u
  fin_cases i <;> rcases u with q | q <;> fin_cases q <;>
    simp [leftTerm, M0, M0', coeff_one_int]

theorem blk_rightTerm (j : Fin 2) :
    blk (rightTerm j) 0 = ![Symp.mk ![1, 1, 1] 0, Symp.mk ![0, 0, 1] ![0, 1, 1]] j := by
  funext u
  fin_cases j <;> rcases u with q | q <;> fin_cases q <;> simp [rightTerm]

theorem blk_leftTerm_lt (i : Fin 2) {k : ℤ} (hk : k < -1) : blk (leftTerm i) k = 0 := by
  fin_cases i
  · exact blk_eq_zero_of_supportedIn supportedIn_M0 (by omega)
  · exact blk_eq_zero_of_supportedIn supportedIn_M0' (by omega)

set_option maxRecDepth 10000 in
theorem linearIndependent_closedGen {W : ℕ} (hW : 0 < W) :
    LinearIndependent F2 (closedGen W) := by
  have hL : ∀ i : Fin 2,
      ![Symp.mk ![0, 0, 1] 0, Symp.mk 0 ![0, 0, 1]] i (if i = 0 then .inl 2 else .inr 2) ≠
        (0 : F2) ∧ ∀ c', qrank c' < qrank (if i = 0 then .inl 2 else .inr 2 : Fin 3 ⊕ Fin 3) →
        ![Symp.mk ![0, 0, 1] 0, Symp.mk 0 ![0, 0, 1]] i c' = (0 : F2) := by decide
  have hG : ∀ j : Fin 2, half j 0 (if j = 0 then .inl 0 else .inr 0) ≠ 0 ∧
      ∀ c', qrank c' < qrank (if j = 0 then .inl 0 else .inr 0 : Fin 3 ⊕ Fin 3) →
        half j 0 c' = 0 := by
    decide
  have hR : ∀ j : Fin 2,
      ![Symp.mk ![1, 1, 1] 0, Symp.mk ![0, 0, 1] ![0, 1, 1]] j
          (if j = 0 then .inl 0 else .inr 1) ≠ (0 : F2) ∧
        ∀ c', qrank c' < qrank (if j = 0 then .inl 0 else .inr 1 : Fin 3 ⊕ Fin 3) →
        ![Symp.mk ![1, 1, 1] 0, Symp.mk ![0, 0, 1] ![0, 1, 1]] j c' = (0 : F2) := by decide
  have hblk : ∀ p : Fin (W + 1) × Fin 2, blk (closedPoly W (.inr p)) ((p.1 : ℤ) - 1) =
      if (p.1 : ℕ) < W then half p.2 0 else
        ![Symp.mk ![1, 1, 1] 0, Symp.mk ![0, 0, 1] ![0, 1, 1]] p.2 := fun p => by
    simp only [closedPoly, blk_delay_smul, sub_self]
    split_ifs
    · exact blk_gen p.2 0
    · exact blk_rightTerm p.2
  have hpiv : ∀ p : Fin (W + 1) × Fin 2, pivot W (.inr p) =
      if (p.1 : ℕ) < W then (if p.2 = 0 then .inl 0 else .inr 0)
      else (if p.2 = 0 then .inl 0 else .inr 1) := fun p => by
    simp only [pivot]
    split_ifs <;> rfl
  refine linearIndependent_windowSymp (R := 6) qrank (fun c => by
    rcases c with q | q <;> simp [qrank] <;> omega) (closedPoly W) (start W) (pivot W)
    (fun i => ?_) (fun i k hk => ?_) (fun i => ?_) (fun i c' hc' => ?_) ?_
  · rcases i with a | p
    · simp only [start]; omega
    · have := p.1.isLt
      simp only [start]
      omega
  · rcases i with a | p
    · exact blk_leftTerm_lt a hk
    · simp only [start] at hk
      simp only [closedPoly, blk_delay_smul]
      split_ifs
      · exact blk_eq_zero_of_supportedIn (supportedIn_gen p.2) (by omega)
      · exact blk_eq_zero_of_supportedIn (supportedIn_rightTerm p.2) (by omega)
  · rcases i with a | p
    · simp only [start, pivot, closedPoly]
      rw [blk_leftTerm]
      exact (hL a).1
    · simp only [start]
      rw [hblk, hpiv]
      by_cases h : (p.1 : ℕ) < W <;> simp only [h, ite_true, ite_false]
      · exact (hG p.2).1
      · exact (hR p.2).1
  · rcases i with a | p
    · simp only [start, pivot, closedPoly] at hc' ⊢
      rw [blk_leftTerm]
      exact (hL a).2 c' hc'
    · simp only [start] at hc' ⊢
      rw [hpiv] at hc'
      rw [hblk]
      by_cases h : (p.1 : ℕ) < W <;> simp only [h, ite_true, ite_false] at hc' ⊢
      · exact (hG p.2).2 c' hc'
      · exact (hR p.2).2 c' hc'
  · intro i i' h
    simp only [Prod.mk.injEq] at h
    rcases i with a | ⟨t, j⟩ <;> rcases i' with b | ⟨t', j'⟩
    · fin_cases a <;> fin_cases b <;> simp [pivot, qrank] at h ⊢
    · exfalso
      simp only [start, pivot] at h
      fin_cases a <;> (split_ifs at h <;> simp [qrank] at h)
    · exfalso
      simp only [start, pivot] at h
      fin_cases b <;> (split_ifs at h <;> simp [qrank] at h)
    · simp only [start, pivot] at h
      have ht : t = t' := Fin.ext (by omega)
      subst ht
      have hj : j = j' := by
        have h2 := h.2
        clear hL hG hR hblk hpiv h
        by_cases ht : (t : ℕ) < W <;> fin_cases j <;> fin_cases j' <;>
          simp [qrank, ht] at h2 ⊢
      rw [hj]

/-- **The closed terminated code of Table 9.3** on the window of blocks `[-1, W)` (shifted by one
block so that the left terminators fit): the stabilizer code on `3 (W + 1)` qubits generated by
`M₀`, `M₀'`, the shifted generators lying in the window, and the right terminators `X X X` and
`I Z Y` on the last block, which all commute and are independent. -/
def closedCode (W : ℕ) (hW : 0 < W) : StabCode (Fin (W + 1) × Fin 3) :=
  StabCode.ofGenerators (fun i => Pauli.herm (closedGen W i)) (fun _ => Pauli.isHermitian_herm _)
    (fun i i' => by
      rw [Pauli.commute_iff, Pauli.toSymp_herm, Pauli.toSymp_herm]
      exact form_closedGen hW i i')
    (by
      rw [GenPauli.isIndependent_iff]
      simpa only [Pauli.toSymp_herm] using linearIndependent_closedGen hW)

theorem isBasis_closedCode (W : ℕ) (hW : 0 < W) :
    (closedCode W hW).IsBasis fun i => Pauli.herm (closedGen W i) :=
  StabCode.ofGenerators_isBasis _ _ _ _

theorem hat_closedCode (W : ℕ) (hW : 0 < W) :
    (closedCode W hW).hat = Submodule.span F2 (Set.range (closedGen W)) := by
  rw [(isBasis_closedCode W hW).isGeneratedBy.hat_eq]
  simp only [Pauli.toSymp_herm]

/-- **The closed code of Table 9.3 has `2 W + 4` independent generators**: `M₀`, `M₀'`, the
`2 W` shifts `D^k M_j` (`-1 ≤ k ≤ W - 2`) lying in the window, and the two right terminators. -/
theorem rank_closedCode (W : ℕ) (hW : 0 < W) : (closedCode W hW).rank = 2 * W + 4 := by
  rw [← (isBasis_closedCode W hW).card_eq, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  ring

/-- **The closed code of Table 9.3 on the window `[-1, W)` is a `[[3 (W + 1), W - 1]]` code**. -/
theorem numLogical_closedCode (W : ℕ) (hW : 0 < W) : (closedCode W hW).numLogical = W - 1 := by
  rw [StabCode.numLogical, rank_closedCode, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

/-- A generator of the infinite code fitting in the window `[-1, W)` is one of the generators of
the closed code: it is `D^k M_j` with `-1 ≤ k ≤ W - 2`. -/
theorem exists_of_fitsIn {W : ℕ} (q : code.FitsIn (-1) (W + 1)) :
    ∃ t : Fin (W + 1), (t : ℤ) - 1 = q.val.1 ∧ (t : ℕ) < W := by
  have hnz : ∀ (d : ℤ) (u : Fin 3 ⊕ Fin 3), (gen q.val.2 u).coeff d ≠ 0 →
      -1 ≤ q.val.1 + d ∧ q.val.1 + d < W := fun d u hu => by
    have := q.property u (q.val.1 + d) (by
      change (delay q.val.1 * code.gen q.val.2 u).coeff (q.val.1 + d) ≠ 0
      rwa [coeff_delay_mul, add_sub_cancel_left])
    push_cast at this
    omega
  have hb : ∀ (j : Fin 2) (d : Fin 2), ∃ u, (gen j u).coeff d ≠ 0 := fun j d => by
    by_contra h
    push Not at h
    have := blk_gen j d
    have h0 : half j d = 0 := by rw [← this]; funext u; exact h u
    revert h0
    fin_cases j <;> fin_cases d <;> decide
  obtain ⟨u, hu⟩ := hb q.val.2 0
  obtain ⟨u', hu'⟩ := hb q.val.2 1
  have h0 := hnz 0 u (by simpa using hu)
  have h1 := hnz 1 u' (by simpa using hu')
  exact ⟨⟨(q.val.1 + 1).toNat, by omega⟩, by simp; omega, by simp; omega⟩

/-- The left terminators on the window `[-1, W)`. -/
def leftTermGen (W : ℕ) (i : Fin 2) : Symp (Fin (W + 1) × Fin 3) F2 :=
  windowSymp (-1) (W + 1) (leftTerm i)

/-- The right terminators on the last block `W - 1` of the window `[-1, W)`. -/
def rightTermGen (W : ℕ) (j : Fin 2) : Symp (Fin (W + 1) × Fin 3) F2 :=
  windowSymp (-1) (W + 1) (delay ((W : ℤ) - 1) • rightTerm j)

/-- **The closed code is the terminated code of Table 9.3 completed by the terminators**: its
stabilizer is spanned by that of `QConvCode.truncated` on the window `[-1, W)` (the shifted
generators lying in it), the left terminators `M₀`, `M₀'` and the right terminators. -/
theorem hat_closedCode_eq (W : ℕ) (hW : 0 < W) :
    (closedCode W hW).hat = (code.truncated (-1) (W + 1)).hat ⊔
      Submodule.span F2 (Set.range (leftTermGen W) ∪ Set.range (rightTermGen W)) := by
  rw [hat_closedCode, QConvCode.hat_truncated]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rcases i with a | p
    · exact Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨a, rfl⟩))
    · by_cases h : (p.1 : ℕ) < W
      · refine Submodule.mem_sup_left (Submodule.subset_span ⟨⟨((p.1 : ℤ) - 1, p.2), ?_⟩, ?_⟩)
        · have := supportedIn_closedPoly hW (.inr p)
          exact (by simpa only [closedPoly, h, ite_true] using this :
            SupportedIn (delay ((p.1 : ℤ) - 1) • gen p.2) (-1) (W + 1))
        · simp only [QConvCode.truncGen, closedGen, closedPoly, h, ite_true]
          rfl
      · have ht : ((p.1 : ℕ) : ℤ) = W := by have := p.1.isLt; omega
        refine Submodule.mem_sup_right (Submodule.subset_span (Or.inr ⟨p.2, ?_⟩))
        simp only [closedGen, closedPoly, h, ite_false, rightTermGen, ht]
  · refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨q, rfl⟩
      obtain ⟨t, ht, hlt⟩ := exists_of_fitsIn q
      refine Submodule.subset_span ⟨.inr (t, q.val.2), ?_⟩
      simp only [closedGen, closedPoly, hlt, ite_true, QConvCode.truncGen, ht]
      rfl
    · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span ⟨.inl i, rfl⟩
      · refine Submodule.subset_span ⟨.inr (⟨W, by omega⟩, j), ?_⟩
        simp only [closedGen, closedPoly, lt_irrefl, ite_false, rightTermGen]

theorem polyForm_rightTerm_logX (j : Fin 2) : polyForm (rightTerm j) logX = 0 := by
  fin_cases j <;> simp [rightTerm, logX, polyForm, dotBar, Fin.sum_univ_three]

theorem polyForm_rightTerm_logZ (j : Fin 2) :
    polyForm (rightTerm j) logZ = if j = 1 then 1 else 0 := by
  fin_cases j <;> simp [rightTerm, logZ, polyForm, dotBar, Fin.sum_univ_three]

/-- The logical operators on the blocks `0, …, W - 2` commute with all generators of the closed
code. -/
theorem pairing_closedPoly_logical {W : ℕ} {t : ℕ} (ht : t + 2 ≤ W) {L : Symp (Fin 3) F2[ℤ]}
    (hL : L = logX ∨ L = logZ) (i : Fin 2 ⊕ (Fin (W + 1) × Fin 2)) :
    pairing (closedPoly W i) (delay (t : ℤ) • L) = 0 := by
  have hgen : ∀ j, polyForm (gen j) L = 0 := fun j => by
    rcases hL with rfl | rfl
    · rw [← bar_polyForm, polyForm_logX_gen, map_zero]
    · rw [← bar_polyForm, polyForm_logZ_gen, map_zero]
  have h0 := pairing_M0 (Int.natCast_nonneg t)
  rcases i with a | p
  · fin_cases a <;> rcases hL with rfl | rfl
    · exact h0.2.2.2.1
    · exact h0.2.2.2.2.1
    · exact h0.2.2.2.2.2.1
    · exact h0.2.2.2.2.2.2
  · simp only [closedPoly]
    rw [pairing_delay_smul, ← coeff_polyForm]
    split_ifs with h
    · rw [hgen]; rfl
    · have hp : (p.1 : ℕ) = W := by have := p.1.isLt; omega
      have hk : (t : ℤ) - ((p.1 : ℕ) - 1) ≠ 0 := by omega
      rcases hL with rfl | rfl
      · rw [polyForm_rightTerm_logX]; rfl
      · rw [polyForm_rightTerm_logZ]; exact coeff_ite_one_zero hk _

/-- **The logical operators of the closed code of Table 9.3**: for `0 ≤ t ≤ W - 2`, the logical
operators `X̄ = X Y Z`, `Z̄ = Z X Y` on block `t` are in the normalizer of the closed code, and
they form `W - 1` conjugate pairs — all the logical qubits of the code. (On block `-1` they
anticommute with `M₀`, and on block `W - 1` the right terminators fix `X̄`.) -/
theorem logical_mem_dual_closedCode {W : ℕ} (hW : 0 < W) {t : ℕ} (ht : t + 2 ≤ W) :
    windowSymp (-1) (W + 1) (delay (t : ℤ) • logX) ∈ Symp.dual (closedCode W hW).hat ∧
      windowSymp (-1) (W + 1) (delay (t : ℤ) • logZ) ∈ Symp.dual (closedCode W hW).hat := by
  rw [hat_closedCode, mem_dual_span_range, mem_dual_span_range]
  refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    rw [closedGen, form_windowSymp (supportedIn_closedPoly hW i)]
  · exact pairing_closedPoly_logical ht (Or.inl rfl) i
  · exact pairing_closedPoly_logical ht (Or.inr rfl) i

theorem form_logX_logZ_window {W t t' : ℕ} (ht : t + 2 ≤ W) :
    Symp.form (windowSymp (-1) (W + 1) (delay (t : ℤ) • logX))
        (windowSymp (-1) (W + 1) (delay (t' : ℤ) • logZ)) =
      if t = t' then 1 else 0 := by
  rw [form_windowSymp ((supportedIn_logX.delay_smul _).widen (by simp) (by simp; omega)),
    pairing_delay_smul, ← coeff_polyForm, polyForm_logX_logZ, coeff_one_int]
  split_ifs <;> first | rfl | omega

end Table93

end Convolutional
