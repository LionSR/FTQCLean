/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.SemiClifford.GottesmanMochon
import FTQCLean.Clifford.SemiClifford.Diagonal

/-!
# Not every gate of the third level of the Clifford hierarchy is semi-Clifford

This file is a formal certificate of a known refutation: it proves nothing new.

Beigi and Shor (arXiv:0810.5108, Section 1) state the definition and the conjecture of Zeng,
Chen and Chuang (arXiv:0712.2084, their reference [4]) as follows.

> **Definition 1.2** A unitary operator `U` acting on `n` qubits is called semi-Clifford if
> `U P U†` contains a maximal abelian subgroup of `P`. In other words, `U`, under conjugation,
> sends a maximal abelian subgroup of `P` to another maximal abelian subgroup of `P`.

> **Conjecture 1.1** [4] All gates in `C3` are semi-Clifford operations.

In Section 1.1 ("Related works") they write: "Gottesman and Mochon (personal communication)
have disproved Conjecture 1.1, i.e. they have found a gate in `C3` which is not semi-Clifford."
The gate and the argument checked here are those of Gottesman and Mochon, as given by Beigi and
Shor in Section 1.1. On seven qubits `A₁, A₂, A₃, B₁, B₂, B₃, R` (here `0, …, 6`), `U` is the
product of the controlled swaps of `Aᵢ` and `Bᵢ` controlled by `R`, `V` is the product of the
controlled-controlled-`Z` gates on `(A₁, A₂, A₃)`, `(A₁, B₂, B₃)`, `(B₁, A₂, B₃)` and
`(B₁, B₂, A₃)`, and the gate is `W = U V`:

* `W` is in `C₃` (`Clifford.GottesmanMochon.gm_mem_hierarchy_three`);
* `W⁻¹ = V U` is not in `C₃` (`Clifford.GottesmanMochon.gm_inv_notMem_hierarchy_three`);
* the inverse of a semi-Clifford gate of `C₃` is in `C₃`
  (`Clifford.SemiClifford.inv_mem_hierarchy_three`), through Proposition 1 of Zeng, Chen and
  Chuang (`Clifford.SemiClifford.IsSemiClifford.exists_isDiag`) and complex conjugation.

The definition of semi-Clifford used here (`Clifford.SemiClifford.IsSemiClifford`) asks only
that the gate send the elements of some maximal abelian subgroup of the Pauli group to Pauli
matrices. Definition 1.2 implies it: the preimage of a maximal abelian subgroup contained in
`U P U†` is an abelian subgroup of `P` of the largest possible order, hence maximal abelian
(this implication is not formalized). So the statement below refutes the conjecture under
Definition 1.2 as well.

Not proved here: the positive results, that the conjecture holds for at most three qubits
(Zeng, Chen and Chuang) and for at most six (Wang and Zhang, arXiv:2610.06402), and anything
about generalized semi-Clifford gates (Beigi and Shor, Definition 1.3 and Theorem 1.1).
-/

namespace Clifford

namespace SemiClifford

open GottesmanMochon

/-- The Gottesman–Mochon gate on seven qubits is in the third level of the Clifford hierarchy
but is not semi-Clifford (Beigi and Shor, arXiv:0810.5108, Section 1.1). -/
theorem gm_not_isSemiClifford : ¬ IsSemiClifford gmW :=
  fun h => gm_inv_notMem_hierarchy_three (inv_mem_hierarchy_three gm_mem_hierarchy_three h)

/-- **Conjecture 1.1 of Zeng, Chen and Chuang is false** (Gottesman and Mochon, as reported by
Beigi and Shor, arXiv:0810.5108, Section 1.1). The conjecture, as printed in Beigi and Shor,
Section 1: "All gates in `C3` are semi-Clifford operations." There is a gate on seven qubits in
the third level `C₃` of the Clifford hierarchy that is not semi-Clifford. This is a formal
certificate of a known refutation. -/
theorem not_forall_mem_hierarchy_three_isSemiClifford :
    ¬ ∀ (n : ℕ) (U : Matrix.unitaryGroup (Fin n → F2) ℂ),
      U ∈ hierarchy (Fin n) 3 → IsSemiClifford U :=
  fun h => gm_not_isSemiClifford (h 7 gmW gm_mem_hierarchy_three)

end SemiClifford

end Clifford
