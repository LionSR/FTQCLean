/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.Limits.LogicalHierarchyEncoded
import FTQCLean.FT.Transversal.Limits.PastawskiYoshida

/-!
# Transversal gates lie in the Clifford hierarchy

Every transversal logical gate of a qubit stabilizer code of distance at least `2` on `n`
qubits acts on the encoded qubits as an element of the `(n - 1)`-th level of the Clifford
hierarchy; more precisely, of level `D` as soon as `n ≤ (D + 1)(d - 1)`. Thus transversal gates
can never leave the Clifford hierarchy, and (`Clifford.hierarchy_not_dense`) they never form a
universal set, which recovers a weak form of the Eastin–Knill theorem.

## Main results

* `BravyiKoenig.logicalU_transversal_mem_hierarchy`: the level-`D` statement on the encoded
  qubits.
* `BravyiKoenig.logicalU_transversal_mem_hierarchy_of_distGE_two`: every transversal logical
  gate of a code of distance at least `2` is in the Clifford hierarchy.
* `BravyiKoenig.not_dense_transversalActions`: transversal logical gates are not universal.

Sources: F. Pastawski and B. Yoshida, Phys. Rev. A 91, 012305 (2015), arXiv:1408.1720;
J. T. Anderson and T. Jochym-O'Connor, *Classification of transversal gates in qubit stabilizer
codes*, Quantum Inf. Comput. 16 (2016), arXiv:1409.8320.
-/

open Matrix

namespace BravyiKoenig

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {u : ι → Matrix F2 F2 ℂ}
  {lam : Type*} [Fintype lam] [DecidableEq lam]

/-- **Transversal gates on the encoded qubits.** If `S` has distance at least `d > 0` and
`n ≤ (D + 1)(d - 1)`, every transversal logical gate acts on the encoded qubits as an element of
the `D`-th level of the Clifford hierarchy. -/
theorem logicalU_transversal_mem_hierarchy (hu : ∀ i, u i * (u i)ᴴ = 1)
    (hu' : ∀ i, (u i)ᴴ * u i = 1) (hUl : IsLogical S.codeSpace (piKron u)) {d : ℕ}
    (hd : S.DistGE d) (hd0 : 0 < d) (D : ℕ) (hn : Fintype.card ι ≤ (D + 1) * (d - 1))
    (L : S.LogicalFrame lam) (z : L.ZeroState) :
    logicalU (L.encoder z) hUl ∈ Clifford.hierarchy lam D :=
  (logicalLevel_iff_mem_hierarchy_encoder L z D hUl).1
    (logicalLevel_transversal_of_card_le hu hu' hUl hd hd0 D hn)

/-- **Transversal gates are in the Clifford hierarchy.** Every transversal logical gate of a
stabilizer code of distance at least `2` on `n` qubits is at level `n - 1` of the logical
Clifford hierarchy. -/
theorem logicalLevel_transversal_of_distGE_two (hu : ∀ i, u i * (u i)ᴴ = 1)
    (hu' : ∀ i, (u i)ᴴ * u i = 1) (hUl : IsLogical S.codeSpace (piKron u)) (hd : S.DistGE 2) :
    LogicalLevel S.codeSpace (logicalPaulis S) (Fintype.card ι - 1) (piKron u) :=
  logicalLevel_transversal_of_card_le hu hu' hUl hd (by norm_num) _ (by omega)

/-- Every transversal logical gate of a stabilizer code of distance at least `2` on `n` qubits
acts on the encoded qubits as an element of the `(n - 1)`-th level of the Clifford hierarchy. -/
theorem logicalU_transversal_mem_hierarchy_of_distGE_two (hu : ∀ i, u i * (u i)ᴴ = 1)
    (hu' : ∀ i, (u i)ᴴ * u i = 1) (hUl : IsLogical S.codeSpace (piKron u)) (hd : S.DistGE 2)
    (L : S.LogicalFrame lam) (z : L.ZeroState) :
    logicalU (L.encoder z) hUl ∈ Clifford.hierarchy lam (Fintype.card ι - 1) :=
  logicalU_transversal_mem_hierarchy hu hu' hUl hd (by norm_num) _ (by omega) L z

/-- The logical actions of the transversal logical gates of `S`. -/
def transversalActions (L : S.LogicalFrame lam) (z : L.ZeroState) :
    Set (Matrix.unitaryGroup (lam → F2) ℂ) :=
  {W | ∃ (u : ι → Matrix F2 F2 ℂ) (_ : ∀ i, u i * (u i)ᴴ = 1) (_ : ∀ i, (u i)ᴴ * u i = 1)
    (hUl : IsLogical S.codeSpace (piKron u)), logicalU (L.encoder z) hUl = W}

/-- **Transversal gates are not universal** (a weak Eastin–Knill theorem): for a code of
distance at least `2` with at least one encoded qubit, the logical actions of the transversal
gates are not dense in the logical unitary group. -/
theorem not_dense_transversalActions [Nonempty lam] (hd : S.DistGE 2) (L : S.LogicalFrame lam)
    (z : L.ZeroState) : ¬ Dense (transversalActions L z) := by
  intro hdense
  refine Clifford.hierarchy_not_dense (Fintype.card ι - 1) (hdense.mono ?_)
  rintro _ ⟨u, hu, hu', hUl, rfl⟩
  exact logicalU_transversal_mem_hierarchy_of_distGE_two hu hu' hUl hd L z

end BravyiKoenig
