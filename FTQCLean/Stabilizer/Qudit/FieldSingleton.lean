/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Qudit.PrimePower
import FTQCLean.Stabilizer.Qudit.EvenField
import FTQCLean.Quantum.Code.Enumerators.Singleton

/-!
# The quantum Singleton bound for `GF(q)` stabilizer codes

A true `GF(q)` stabilizer code on `n` registers with `k ≥ 1` logical registers and distance at
least `δ + 1` satisfies `k + 2δ ≤ n` (Knill and Laflamme; Rains; Ketkar et al., IEEE Trans. Inf.
Theory 52 (2006), Theorem 12). The proof transfers the Hilbert-space Singleton bound
`QCode.singleton_bound_pow` through `dim T(S) = q ^ k` and the agreement of the combinatorial
and Hilbert-space distances.
-/

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι : Type*} [Fintype ι]

/-- **Quantum Singleton bound for `GF(q)` stabilizer codes.** -/
theorem singleton_bound (S : FieldStabCode p F ι) (hS : S.IsTrue) {δ : ℕ}
    (hk : 1 ≤ S.numLogicalF hS) (h : S.DistGE (δ + 1)) :
    S.numLogicalF hS + 2 * δ ≤ Fintype.card ι := by
  classical
  cases nonempty_fintype F
  exact QCode.singleton_bound_pow (α := F) Fintype.one_lt_card hk
    (S.finrank_codeSpace_of_isTrue hS) (distGE_codeSpace_iff.2 h)

/-- A true `GF(q)` stabilizer code with `n = k + 2(d - 1)`, `k ≥ 1`, and distance at least `d`
has distance exactly `d`: it is quantum MDS. -/
theorem distance_eq_of_mds (S : FieldStabCode p F ι) (hS : S.IsTrue) {d : ℕ}
    (hk : 1 ≤ S.numLogicalF hS) (hn : S.numLogicalF hS + 2 * d = Fintype.card ι + 2)
    (h : S.DistGE d) : S.distance = d := by
  refine le_antisymm ?_ (le_distance_iff.2 h)
  by_contra hlt
  push Not at hlt
  have h3 : ((d + 1 : ℕ) : ℕ∞) ≤ S.distance := by
    push_cast
    exact Order.add_one_le_of_lt hlt
  have := S.singleton_bound hS hk (le_distance_iff.1 h3)
  omega

end FieldStabCode

namespace EvenFieldStabCode

variable {F : Type*} [Field F] [Finite F] [DecidableEq F] [Algebra (ZMod 2) F] {ι : Type*}
  [Fintype ι]

/-- **Quantum Singleton bound for `GF(2^m)` stabilizer codes.** -/
theorem singleton_bound (S : EvenFieldStabCode F ι) (hS : S.IsTrue) {δ : ℕ}
    (hk : 1 ≤ S.numLogicalF hS) (h : S.DistGE (δ + 1)) :
    S.numLogicalF hS + 2 * δ ≤ Fintype.card ι := by
  classical
  cases nonempty_fintype F
  exact QCode.singleton_bound_pow (α := F) Fintype.one_lt_card hk
    (S.finrank_codeSpace_of_isTrue hS) (distGE_codeSpace_iff.2 h)

/-- A true `GF(2^m)` stabilizer code meeting the Singleton bound has distance exactly `d`. -/
theorem distance_eq_of_mds (S : EvenFieldStabCode F ι) (hS : S.IsTrue) {d : ℕ}
    (hk : 1 ≤ S.numLogicalF hS) (hn : S.numLogicalF hS + 2 * d = Fintype.card ι + 2)
    (h : S.DistGE d) : S.distance = d := by
  refine le_antisymm ?_ (le_distance_iff.2 h)
  by_contra hlt
  push Not at hlt
  have h3 : ((d + 1 : ℕ) : ℕ∞) ≤ S.distance := by
    push_cast
    exact Order.add_one_le_of_lt hlt
  have := S.singleton_bound hS hk (le_distance_iff.1 h3)
  omega

end EvenFieldStabCode
