/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Generators

/-!
# Extracting a stabilizer basis from a generating family

Obtaining the basis by selection preserves constraints on individual checks,
such as weight, loss groups touched, and allowed Pauli letters at each site.
-/

open Submodule

namespace StabCode.IsGeneratedBy

variable {ι κ : Type*} [Fintype ι] {S : StabCode ι} {M : κ → Pauli ι}

/-- Choose a basis of the binary check space using members of the given
generating family. Empty and redundant generating lists are allowed. -/
theorem exists_hat_basis (h : S.IsGeneratedBy M) :
    ∃ u : Fin S.rank → κ,
      span F2 (Set.range fun i => (M (u i)).toSymp) = S.hat ∧
      LinearIndependent F2 (fun i => (M (u i)).toSymp) := by
  unfold StabCode.rank
  rw [h.hat_eq]
  obtain ⟨v, hv, hs, hi⟩ := exists_fun_fin_finrank_span_eq F2
    (Set.range fun i => (M i).toSymp)
  choose u hu using hv
  refine ⟨u, ?_⟩
  rw [show (fun i => (M (u i)).toSymp) = v from funext hu]
  exact ⟨hs, hi⟩

end StabCode.IsGeneratedBy
