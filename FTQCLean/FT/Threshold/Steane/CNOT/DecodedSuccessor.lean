/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.CNOT.BoundaryIdeal

/-!
# Ideal logical CNOT after the shared EC disturbance is absorbed

The two output syndrome registers remain quantum amplitude indices. Decoding
a correctable Pauli pair selects its coefficient independently of the logical
state. Thus the output logical operation in every syndrome row is the same
ideal CNOT applied to the boundary map, including for a correlated environment.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.HadamardRect
open Steane713.Syndrome.Layout.ThreeRound (Address)
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.CNOT

noncomputable def decodePair (z : Sector × Sector) : EndPair := blocks (decodeAt z.1) (decodeAt z.2)

/-- These are complete coordinates on both physical banks. No outcome or
syndrome component of the input was discarded to insert this decoder. -/
theorem decodePair_restore :
    (∑ z : Sector × Sector, (errorOp (representative z.1) (representative z.2)).comp
      (decodePair z)) = (LinearMap.id : EndPair) := by
  apply product_ext
  intro x y
  rw [Fintype.sum_prod_type]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, decodePair, blocks_product,
    error_product, LinearMap.id_apply]
  conv_rhs =>
    rw [← assemble_coordinates x, ← assemble_coordinates y, assemble_apply, assemble_apply]
  funext v
  simp only [tensorBlock, Finset.sum_apply, sum_mul, mul_sum]
  rw [sum_comm]
  rfl

private theorem decode_errors (e f : Shift) (z : Sector × Sector) {d : State} (hd : d ∈ Encoded) :
    decodePair z (errorOp e.pauli f.pauli d) =
      (if z = (shiftSector e, shiftSector f) then d else 0) := by
  let k : ℂ := if z = (shiftSector e, shiftSector f) then 1 else 0
  suffices eq : decodePair z (errorOp e.pauli f.pauli d) = k • d by
    split_ifs at eq ⊢ <;> simp_all [k]
  apply encoded_ext ((decodePair z).comp (errorOp e.pauli f.pauli))
    (k • (LinearMap.id : EndPair)) _ hd
  intro x hx y hy
  rw [LinearMap.comp_apply, error_product, decodePair, blocks_product]
  change tensorBlock (sectorCoordinates (act e.pauli x) z.1).val
    (sectorCoordinates (act f.pauli y) z.2).val = k • tensorBlock x y
  rw [decode_shift e ⟨x,hx⟩, decode_shift f ⟨y,hy⟩]
  by_cases hc : z.1 = shiftSector e <;> by_cases ht : z.2 = shiftSector f <;>
    funext v <;> simp [tensorBlock, k, Prod.ext_iff, hc, ht]

noncomputable def syndromeCoeff (a : Coeff) (z : Sector × Sector) : ℂ :=
  ∑ e : Shift × Shift, if z = (shiftSector e.1, shiftSector e.2) then a e else 0

theorem decode_residual (a : Coeff) (z : Sector × Sector) {d : State} (hd : d ∈ Encoded) :
    decodePair z (residual a d) = syndromeCoeff a z • d := by
  simp only [residual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, syndromeCoeff, Finset.sum_smul]
  apply sum_congr rfl
  intro e _
  rw [decode_errors e.1 e.2 z hd]
  split_ifs <;> simp

/-- If the faulty EC receives an encoded wire, its decoded output can only have
a syndrome-dependent scalar. The other wire may have arbitrary syndrome and be
entangled with it. No logical disturbance needs to be moved across a good producer. -/
theorem Suffix.decoded_clean_wire (s : Suffix) (b : Bool) (r : Boundary) (a : Address)
    (F : a.2.2.Error) :
    ∃ k : Sector × Sector → ℂ, ∀ d, encodedWire b d → ∀ z,
      decodePair z (s.branch r (s.leadingPath b a F) d) = k z • (U *ᵥ r.partner b d) := by
  obtain ⟨coeff, h⟩ := s.absorb_leading b
  let c := Layout.ThreeRound.Circuit.fault a.1 a.2.1 a.2.2 F
  choose scalar hs using fun u : OutputSector => r.absorbed_clean b c u
  refine ⟨fun z => ∑ u, syndromeCoeff (coeff u) z * scalar u, fun d hd z => ?_⟩
  rw [h r a F, LinearMap.sum_apply, map_sum, Finset.sum_smul]
  apply sum_congr rfl
  intro u _
  change decodePair z (residual (coeff u) (U *ᵥ r.component b c u d)) = _
  rw [decode_residual _ _ (logical_encoded (r.component_encoded b c u d))]
  simp only [Boundary.component, LinearMap.comp_apply, hs u d hd, map_smul, mulVec_smul, smul_smul]

/-- With both leading ECs ideal, the decoder extracts the two incident raw-record
sectors simultaneously. The outgoing coefficient is scalar on their joint logical state. -/
theorem Suffix.decoded_ideal_inputs (s : Suffix) (r : Boundary) (p : s.AllowedPath)
    (clean : ∀ b, p.val.input b = .ideal) :
    ∃ k : Sector × Sector → ℂ, ∀ d z, decodePair z (s.branch r p d) =
      k z • (U *ᵥ decodePair (Layout.ThreeRound.sector r.control.first,
        Layout.ThreeRound.sector r.target.first) d) := by
  obtain ⟨a, h⟩ := s.ideal_inputs r p clean
  refine ⟨fun z => syndromeCoeff a z * (r.control.amplitude * r.target.amplitude),
    fun d z => ?_⟩
  have hd : r.ideal d ∈ Encoded := both_encoded _ _ r.control.ideal_code r.target.ideal_code d
  rw [h, decode_residual _ _ (logical_encoded hd), r.ideal_decodes, LinearMap.smul_apply,
    mulVec_smul, smul_smul]
  rfl

/-- After insertion, the good successor performs the ideal logical CNOT on every
outgoing syndrome row. The incoming disturbance and the ideal spectator record are
inside its argument. An arbitrary joint continuation can mix both outgoing syndrome
labels, the reference and the logical data. -/
theorem Suffix.decoded_successor {I O V : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V]
    (s : Suffix) (b : Bool) :
    ∃ coeff : OutputSector → Coeff, ∀ (r : Boundary) (a : Address) (F : O → I → a.2.2.Error)
      (d : I → State) (next : (O → Sector × Sector → State) →ₗ[ℂ] V),
      next (fun o z => decodePair z (∑ i, s.branch r (s.leadingPath b a (F o i)) (d i))) =
        next (fun o z => U *ᵥ (∑ u : OutputSector, syndromeCoeff (coeff u) z •
          r.partner b (∑ i, r.absorbed b (.fault a.1 a.2.1 a.2.2 (F o i)) u (d i)))) := by
  obtain ⟨coeff, h⟩ := s.absorb_reference (I := I) (O := O) (V := O → State) b
  refine ⟨coeff, fun r a F d next => ?_⟩
  congr 1
  funext o z
  have physical := congrFun (h r a F d LinearMap.id) o
  simp only [LinearMap.id_apply, Finset.sum_apply] at physical
  rw [physical, map_sum, mulVec_sum]
  apply sum_congr rfl
  intro u _
  have hcode : r.partner b (∑ i, r.absorbed b (.fault a.1 a.2.1 a.2.2 (F o i)) u (d i))
      ∈ Encoded := by
    rw [map_sum]
    exact Encoded.sum_mem fun i _ => r.component_encoded b _ u (d i)
  rw [decode_residual _ _ (logical_encoded hcode), mulVec_smul]

end Steane713.Syndrome.CNOT
