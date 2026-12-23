/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.BravyiKoenig
import FTQCLean.Clifford.Hierarchy

/-!
# The logical hierarchy of the trivial code is the Clifford hierarchy

The logical hierarchy `BravyiKoenig.LogicalLevel Q 𝓟` of a code `Q` relative to a set `𝓟` of
logical Pauli operators generalizes the Clifford hierarchy: for the trivial code (the whole
state space) and `𝓟` the set of all Pauli matrices, a unitary is at level `k` of the logical
hierarchy exactly when it lies in the `k`-th level `C_k` of the Clifford hierarchy
`Clifford.hierarchy`. Consequently the Bravyi–König theorems
(`BravyiKoenig.logicalLevel_two_of_correctsErasure`, `BravyiKoenig.logicalLevel_of_regionList`)
are statements about the Clifford hierarchy of the encoded qubits.

## Main results

* `BravyiKoenig.logicalLevel_top_iff`: `LogicalLevel ⊤ (range toMatrix) k U ↔ U ∈ C_k`.
* `BravyiKoenig.logicalLevel_top_two_iff_clifford`: level `2` of the trivial code is the
  Clifford group.
-/

open Matrix

namespace BravyiKoenig

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An operator acting on every state as the scalar `c` is `c • 1`. -/
theorem eq_smul_one_iff {V : Op ι} {c : ℂ} : (∀ ψ, V *ᵥ ψ = c • ψ) ↔ V = c • 1 := by
  constructor
  · intro h
    refine Matrix.toLin'.injective (LinearMap.ext fun ψ => ?_)
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, h, Matrix.smul_mulVec, Matrix.one_mulVec]
  · rintro rfl ψ
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **The trivial code.** At level `k` of the logical hierarchy of the whole state space,
relative to all Pauli operators, lie exactly the unitaries of the `k`-th level of the Clifford
hierarchy. -/
theorem logicalLevel_top_iff :
    ∀ (k : ℕ) (U : Matrix.unitaryGroup (ι → F2) ℂ),
      LogicalLevel (⊤ : QCode (ι → F2)) (Set.range Pauli.toMatrix) k (U : Op ι) ↔
        U ∈ Clifford.hierarchy ι k
  | 0, U => by
    rw [logicalLevel_zero, Clifford.mem_hierarchy_zero_iff]
    simp only [Submodule.mem_top, true_implies, eq_smul_one_iff]
  | k + 1, U => by
    rw [logicalLevel_succ, Clifford.mem_hierarchy_succ_iff_commutator]
    constructor
    · intro h P
      rw [← logicalLevel_top_iff k]
      exact h _ ⟨P, rfl⟩
    · rintro h _ ⟨P, rfl⟩
      have := (logicalLevel_top_iff k _).2 (h P)
      exact this

/-- **Level two of the trivial code is the Clifford group.** -/
theorem logicalLevel_top_two_iff_clifford (U : Matrix.unitaryGroup (ι → F2) ℂ) :
    LogicalLevel (⊤ : QCode (ι → F2)) (Set.range Pauli.toMatrix) 2 (U : Op ι) ↔
      U ∈ Clifford ι := by
  rw [logicalLevel_top_iff, Clifford.mem_hierarchy_two_iff]

end BravyiKoenig
