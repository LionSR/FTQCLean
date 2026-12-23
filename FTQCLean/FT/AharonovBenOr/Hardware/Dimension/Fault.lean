/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Guard
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Compression

/-!
# Faults on the larger register alphabet

Unmarked transitions reset each input before applying the gate.
A marked transition is allowed every operator, including leakage and
correlations. The two paths use the very same occurrence ledger.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

namespace Adapter

variable (a : Adapter Q T)

theorem gate_span (G : Alphabet Q) (g : G.Symbol) :
    alphabetSpace (G.guard a) g ≤
      a.cut.through (Clean (G.input g)) (Clean (G.output g)) (alphabetSpace G g) := by
  apply Submodule.span_le.mpr
  rintro M ⟨i, rfl⟩
  change (a.pack _).op i.1 * ((G.gate g).op i.2.1 * (a.unpack _).op i.2.2) ∈ _
  change Matrix.basisInclusion (a.inclusion (G.output g)) * _ ∈ _
  rw [← Matrix.mul_assoc, a.inclusion_bank]
  exact a.cut.factor (L := fun b => a.decoder.op (i.2.2 b))
    (Allows.clean fun _ => ⟨_, rfl⟩) (Allows.clean fun _ => rfl)
    (Submodule.subset_span ⟨_, rfl⟩)

def fit (u : Net G J A B) (h : J → Bool) :
    Fits a.cut (u.path h) ((u.guard a).path h) := by
  induction u with
  | gate j g =>
    change Fits a.cut (if h j then ⊤ else alphabetSpace G g)
      (if h j then ⊤ else alphabetSpace (G.guard a) g)
    cases h j
    · exact Fits.good (a.gate_span G g)
    exact Fits.bad _ a.fallback _
  | thenDo u v hu hv => exact hv.compose hu
  | both u v hu hv => exact hu.tensor hv
  | wires u i o hu => exact hu.reroute o i

theorem compress_path (u : Net G J A B) (h : J → Bool)
    (d : Hardware (G.guard a) J) (i : (a.compress ((u.guard a).run h d)).Index) :
    (a.compress ((u.guard a).run h d)).op i ∈ u.path h := by
  change (a.unpack _).op i.1 *
    (((u.guard a).run h d).op i.2.1 * Matrix.basisInclusion (a.inclusion A)) ∈ _
  rw [← Matrix.mul_assoc, a.inclusion_bank]
  exact (a.fit u h).remove (L := fun b => a.decoder.op (i.1 b))
    (fun _ => ⟨_, rfl⟩) (fun _ => rfl) ((u.guard a).run_mem _ _ _)

end Adapter

end

end FTQCLean.AharonovBenOr.LevelReduction
