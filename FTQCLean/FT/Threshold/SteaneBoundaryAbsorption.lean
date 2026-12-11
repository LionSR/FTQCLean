/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneBoundarySectors

/-!
# Absorbing a shared EC at the input of a good CNOT successor

The good successor has one fault at a specified leading-bank address. The
syndrome-indexed logical map can be appended to the producer of that wire.
The ideal CNOT and its bounded output residual follow this map. The physical
transcript stays fixed; the auxiliary syndrome labels are coherently summed.
-/

open Matrix Finset Steane713.Ancilla
open Steane713.Syndrome.Layout.ThreeRound (Circuit Address)

namespace Steane713.Syndrome.CNOT

/-- Locality of the absorption for simultaneous inputs from two producers.
The formula also applies to coherently correlated sums of such local maps. -/
theorem Boundary.absorb_inputs (r : Boundary) (b : Bool) (c : Circuit) (u : OutputSector)
    (A B : EndBlock) :
    (r.component b c u).comp (blocks A B) =
      if b then blocks ((r.control.branch .ideal).comp A) ((logicalRow r.target c u.val).comp B)
      else blocks ((logicalRow r.control c u.val).comp A) ((r.target.branch .ideal).comp B) := by
  cases b <;> simp [Boundary.component, Boundary.absorbed, Boundary.partner, bankMap,
    Boundary.log, blocks_comp]

def Suffix.leadingPath (s : Suffix) (b : Bool) (a : Address) (F : a.2.2.Error) :
    s.AllowedPath := ⟨.fault (.inl (b, a)) F, trivial⟩

/-! Equations for the components of a leading-fault path, stated separately so that `simp`
does not have to discharge the side conditions of the overlapping-pattern equation lemmas. -/

private theorem inl_leading (b : Bool) (a : Address) (F : a.2.2.Error) (r : Boundary) :
    (Path.fault (.inl (b, a)) F).leading r = r.onSide b (.fault a.1 a.2.1 a.2.2 F) := rfl
private theorem inl_gate (b : Bool) (a : Address) (F : a.2.2.Error) :
    (Path.fault (.inl (b, a)) F).gate = .ideal := rfl
private theorem inl_output (b : Bool) (a : Address) (F : a.2.2.Error) (t : Bool) :
    (Path.fault (.inl (b, a)) F).output t = .ideal := rfl

/-- An operator identity on both arbitrary incoming physical banks for the actual
one-fault path. Its residual is uniform in the raw leading records and the local fault
matrix. All logical dependence on the faulty input wire is explicit in the component. -/
theorem Suffix.absorb_leading (s : Suffix) (b : Bool) :
    ∃ coeff : OutputSector → Coeff, ∀ (r : Boundary) (a : Address) (F : a.2.2.Error),
      s.branch r (s.leadingPath b a F) = ∑ u : OutputSector,
        (residual (coeff u)).comp (U.mulVecLin.comp
          (r.component b (.fault a.1 a.2.1 a.2.2 F) u)) := by
  have existsRow (u : OutputSector) : ∃ k : Coeff, ∀ d ∈ Encoded,
      s.run .ideal .ideal (U *ᵥ sideError b (sectorShift u) d) = residual k (U *ᵥ d) :=
    s.propagated b (sectorShift u)
  choose coeff h using existsRow
  refine ⟨coeff, fun r a F => ?_⟩
  let c := Circuit.fault a.1 a.2.1 a.2.2 F
  apply LinearMap.ext
  intro d
  simp only [Suffix.branch, Suffix.leadingPath, inl_output, inl_leading, inl_gate,
    Gate.matrix_ideal, LinearMap.comp_apply, Matrix.mulVecLin_apply]
  rw [r.reassemble b c]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, mulVec_sum, map_sum]
  apply sum_congr rfl
  intro u _
  exact h u _ (r.component_encoded b c u d)

/-- A coupled fault and environment are given by arbitrary matrix entries between
reference indices. The continuation receives the exact coherent sum of their
physical amplitudes. The component places the disturbance on the chosen incoming
wire, before the ideal CNOT, without conditioning on a record or a sector. -/
theorem Suffix.absorb_reference {I O V : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V]
    (s : Suffix) (b : Bool) :
    ∃ coeff : OutputSector → Coeff, ∀ (r : Boundary) (a : Address) (F : O → I → a.2.2.Error)
      (incoming : I → State) (next : (O → State) →ₗ[ℂ] V),
      next (fun o => ∑ i, s.branch r (s.leadingPath b a (F o i)) (incoming i)) =
        ∑ u : OutputSector, next (fun o => residual (coeff u) (U *ᵥ
          (r.partner b (∑ i, r.absorbed b (.fault a.1 a.2.1 a.2.2 (F o i)) u (incoming i))))) := by
  obtain ⟨coeff, h⟩ := s.absorb_leading b
  refine ⟨coeff, fun r a F incoming next => ?_⟩
  rw [← map_sum]
  congr 1
  funext o
  simp only [h, LinearMap.sum_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, map_sum,
    mulVec_sum, Finset.sum_apply, Boundary.component]
  rw [sum_comm]

end Steane713.Syndrome.CNOT
