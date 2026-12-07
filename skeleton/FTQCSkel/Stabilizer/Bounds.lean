/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.ForMathlib.Coding.Hamming
import FTQCSkel.Stabilizer.Distance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Bounds on stabilizers by counting

Two bounds on the parameters of stabilizer codes that are proved by counting classes of Pauli
operators, with no Hilbert space: the quantum Hamming bound for stabilizers that are not
degenerate for the errors they correct, and the quantum Gilbert-Varshamov bound, which asserts
the existence of stabilizers with given parameters. The number of classes of Pauli operators of
weight `j` on `n` qubits is `n.choose j * 3 ^ j`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 7.1 (Theorem 7.1) and Section 7.2 (Theorem 7.2), pp. 109-111.

## Main statements

* `Symp.card_weight_eq`: the number of classes of Pauli operators of a given weight.
* `StabCode.hamming_bound`: the quantum Hamming bound for stabilizers (Theorem 7.2).
* `StabCode.exists_distGE_of_gilbertVarshamov`: the quantum Gilbert-Varshamov bound
  (Theorem 7.1).
-/

open Finset

-- SKEL unit=stab.bounds size=M route=transport along the bijection from `Symp ι F2` to
--   `ι → F2 × F2` sending `v` to `fun i => (v (Sum.inl i), v (Sum.inr i))`, under which the
--   weight is the Hamming norm; then `card_hammingNorm_eq` with `Fintype.card (F2 × F2) = 4`
/-- On `n` qubits there are `n.choose j * 3 ^ j` classes of Pauli operators of weight `j`
(Gottesman, eq. (7.12), p. 111, for qubits). -/
theorem Symp.card_weight_eq {ι : Type*} [Fintype ι] (j : ℕ) :
    Nat.card {v : Symp ι F2 // Symp.weight v = j} = (Fintype.card ι).choose j * 3 ^ j := by
  sorry

namespace StabCode

variable {ι : Type*} [Fintype ι]

-- SKEL unit=stab.bounds size=M route=take a basis `M` of `S` indexed by `Fin S.rank`
--   (`exists_isBasis`); by `syndrome_injOn_of_not_isDegenerateFor` the syndrome is injective on
--   the classes of weight at most `t`, of which there are `∑ j ≤ t, n.choose j * 3 ^ j`
--   (`Symp.card_weight_eq`), and there are `2 ^ S.rank` syndromes; multiply by
--   `2 ^ S.numLogical` and use `rank_add_numLogical`
/-- The quantum Hamming bound for stabilizers: a stabilizer on `n` qubits with `k` encoded
qubits and distance at least `2 t + 1` that is not degenerate for errors of weight at most `t`
satisfies `(∑ j ≤ t, n.choose j * 3 ^ j) * 2 ^ k ≤ 2 ^ n` (Gottesman, Theorem 7.2, p. 111, for
stabilizer codes on qubits). -/
theorem hamming_bound {S : StabCode ι} {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (hn : ¬ S.IsDegenerateFor t) :
    (∑ j ∈ range (t + 1), (Fintype.card ι).choose j * 3 ^ j) * 2 ^ S.numLogical ≤
      2 ^ Fintype.card ι := by
  sorry

-- SKEL unit=stab.bounds size=XL route=for `k = 0` any stabilizer with `n` generators works
--   (`distance_eq_top_iff`); for `1 ≤ k` double count the pairs of an isotropic subspace `V`
--   of dimension `n - k` and a vector of `Symp.dual V` outside `V`: every nonzero vector lies
--   in the same number of pairs, because the symplectic group is transitive on nonzero vectors
--   (`IsSymplecticFamily.exists_extend_basis`), so the vectors of weight less than `d` exclude
--   fewer subspaces than there are (Gottesman, eqs. (7.3)-(7.8)); lift a surviving subspace to
--   a stabilizer with `Pauli.herm` on a basis (`ofGenerators`)
/-- The quantum Gilbert-Varshamov bound: if `2 ^ k * ∑ j < d, n.choose j * 3 ^ j ≤ 2 ^ n` then
some stabilizer on `n` qubits has `k` encoded qubits and distance at least `d` (Gottesman,
Theorem 7.1, p. 109).

**Book ambiguity:** the counting argument of the book divides by `4 ^ k - 1` and so needs
`1 ≤ k`. For `k = 0` the statement holds here because the distance of a stabilizer with no
encoded qubit is `⊤`. The hypothesis `k ≤ n` is needed only for `d = 0`, where the sum is
empty. -/
theorem exists_distGE_of_gilbertVarshamov {k d : ℕ} (hk : k ≤ Fintype.card ι)
    (h : 2 ^ k * ∑ j ∈ range d, (Fintype.card ι).choose j * 3 ^ j ≤ 2 ^ Fintype.card ι) :
    ∃ S : StabCode ι, S.numLogical = k ∧ S.DistGE d := by
  sorry

end StabCode
