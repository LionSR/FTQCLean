/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.SemiClifford.GottesmanMochon
import FTQCLean.Clifford.SemiClifford.Diagonal

/-!
# Not every gate of the third level of the Clifford hierarchy is semi-Clifford

Zeng, Chen and Chuang (arXiv:0712.2084) conjectured that every gate of the third level `C₃` of
the Clifford hierarchy is semi-Clifford. Beigi and Shor (arXiv:0810.5108, Section 1) print the
conjecture as

> **Conjecture 1.1** All gates in `C₃` are semi-Clifford operations.

and report a counterexample on seven qubits found by Gottesman and Mochon. This file checks
that counterexample in Lean.

The argument is the one of Beigi and Shor, Section 1.1: the Gottesman–Mochon gate `W` is in
`C₃` (`Clifford.GottesmanMochon.gm_mem_hierarchy_three`) and its inverse is not
(`Clifford.GottesmanMochon.gm_inv_notMem_hierarchy_three`), while the inverse of a semi-Clifford
gate of `C₃` is in `C₃` (`Clifford.SemiClifford.inv_mem_hierarchy_three`).

This is a known result (2008): the file certifies it and proves nothing new. The definition of
semi-Clifford used here (`Clifford.SemiClifford.IsSemiClifford`) asks only that the gate send
some maximal abelian subgroup of the Pauli group into the Pauli group. Beigi and Shor,
Definition 1.2, ask also that the image be maximal abelian; their definition implies this one,
so the statement below refutes the conjecture under theirs as well.

The conjecture holds for at most six qubits (Wang and Zhang, arXiv:2610.06402); that is not
proved here.
-/

namespace Clifford

namespace SemiClifford

open GottesmanMochon

/-- The Gottesman–Mochon gate on seven qubits is in the third level of the Clifford hierarchy
but is not semi-Clifford (Beigi and Shor, arXiv:0810.5108, Section 1.1). -/
theorem gm_not_isSemiClifford : ¬ IsSemiClifford gmW :=
  fun h => gm_inv_notMem_hierarchy_three (inv_mem_hierarchy_three gm_mem_hierarchy_three h)

/-- **Conjecture 1.1 of Zeng, Chen and Chuang is false**, as printed in Beigi and Shor,
arXiv:0810.5108, Section 1: "All gates in `C₃` are semi-Clifford operations." There is a gate
on seven qubits in the third level `C₃` of the Clifford hierarchy that is not semi-Clifford
(the Gottesman–Mochon gate, Beigi and Shor, Section 1.1). -/
theorem not_forall_mem_hierarchy_three_isSemiClifford :
    ¬ ∀ (n : ℕ) (U : Matrix.unitaryGroup (Fin n → F2) ℂ),
      U ∈ hierarchy (Fin n) 3 → IsSemiClifford U :=
  fun h => gm_not_isSemiClifford (h 7 gmW gm_mem_hierarchy_three)

end SemiClifford

end Clifford
