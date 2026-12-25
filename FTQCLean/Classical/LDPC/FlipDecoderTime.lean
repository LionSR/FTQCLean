/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.FlipDecoder
import FTQCLean.ForMathlib.Computability.Worklist

/-!
# The flip decoder makes a linear number of tests

The flip decoder of Sipser and Spielman has to find a bit that sees more unsatisfied checks than
satisfied ones. A flip of `q` changes the syndrome only on the checks of `q`, so only the bits that
share a check with `q` have to be tested again. The program `FlipDecoder.search` keeps these bits
on a list (`LocalSearch.run`). If every bit is in at most `c` checks and every check has at most
`r` bits, it tests at most `n + (c r + 1) |σ|` bits on `n` bits and the syndrome `σ`
(`FlipDecoder.flip_decodes_linear`). A test of a bit reads the at most `c` syndrome bits of its
checks, and a flip changes these bits and puts at most `c r + 1` bits on the list. So for constant
`c` and `r` the number of these operations is linear in `n`.

The count is of tests; a machine model, with the cost of memory access, is not formalized.

Source: M. Sipser and D. A. Spielman, *Expander codes*, IEEE Trans. Inf. Theory 42 (1996),
1710–1722, Theorem 10.
-/

open Finset Matrix Relation

namespace FlipDecoder

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- The bits that share a check with `q`. -/
def sharing (H : Matrix κ ι F2) (q : ι) : Finset ι := (nbr H q).biUnion fun j => {i | H j i ≠ 0}

theorem card_sharing_le {H : Matrix κ ι F2} {c r : ℕ} (hdeg : ∀ q, #(nbr H q) ≤ c)
    (hrow : ∀ j, #{i | H j i ≠ 0} ≤ r) (q : ι) : #(sharing H q) ≤ c * r :=
  (card_biUnion_le_card_mul _ _ _ fun j _ => hrow j).trans (Nat.mul_le_mul_right _ (hdeg q))

/-- **The flip decoder as a local search**: the sites are the bits, a move is a flip, the
potential is the syndrome weight, and a flip of `q` wakes only bits that share a check with
`q`. -/
noncomputable def search (H : Matrix κ ι F2) : LocalSearch ((κ → F2) × (ι → F2)) ι where
  move q s := if #(nbr H q) < 2 * unsat H s.1 q then some (s.1 + H.col q, s.2 + Pi.single q 1)
    else none
  near q := q :: (sharing H q).toList
  pot s := hammingNorm s.1
  pot_lt {q s t} h := by
    split_ifs at h with hq
    obtain rfl := Option.some_injective _ h
    exact hammingNorm_add_col_lt hq
  self_mem q := List.mem_cons_self
  stuck {q w s t} h hw hs := by
    split_ifs at h with hq
    obtain rfl := Option.some_injective _ h
    have : unsat H (s.1 + H.col q) w = unsat H s.1 w := by
      refine congrArg card (filter_congr fun j hj => ?_)
      have hjq : H j q = 0 := by
        by_contra hjq
        refine hw (List.mem_cons_of_mem _ (mem_toList.2 (mem_biUnion.2 ⟨j, ?_, ?_⟩)))
        · simpa [nbr] using hjq
        · simpa [nbr] using hj
      simp [hjq]
    simpa only [this, ite_eq_right_iff, reduceCtorEq, imp_false] using hs

/-- **The flip decoder corrects every error of weight at most `A / 2` with a linear number of
tests.** If `H` is an `(A, c)`-expander whose columns have weight at most `c` and whose rows have
weight at most `r`, the program started on the syndrome of `e` with every bit pending returns `e`,
and it tests at most `n + (c r + 1) |H e|` bits. -/
theorem flip_decodes_linear [DecidableEq κ] {H : Matrix κ ι F2} {c r A : ℕ}
    (hdeg : ∀ q, #(nbr H q) ≤ c) (hrow : ∀ j, #{i | H j i ≠ 0} ≤ r) (hexp : Expands H c A)
    {e : ι → F2} (he : 2 * hammingNorm e ≤ A) :
    ((search H).run (H *ᵥ e, 0) univ.toList).1.2 = e ∧
      ((search H).run (H *ᵥ e, 0) univ.toList).2.length ≤
        Fintype.card ι + (c * r + 1) * hammingNorm (H *ᵥ e) := by
  obtain ⟨hreach, hstop, hlen⟩ := (search H).run_univ (C := c * r + 1)
    (fun q => by simpa [search] using card_sharing_le hdeg hrow q) (H *ᵥ e, 0)
  refine ⟨flip_corrects hdeg hexp he (ReflTransGen.mono ?_ _ _ hreach) fun q => ?_, hlen⟩
  · rintro ⟨σ, C⟩ t ⟨q, h⟩
    simp only [search] at h
    split_ifs at h with hq
    exact Option.some_injective _ h ▸ Step.flip σ C q hq
  · simpa [search] using hstop q

end FlipDecoder
