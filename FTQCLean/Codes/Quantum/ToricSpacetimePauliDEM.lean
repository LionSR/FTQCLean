/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricSpacetimeDEM
import FTQCLean.Codes.Quantum.ToricSpacetimePauli

/-!
# Joint toric phenomenological detector error matrix

One circuit measures all physical stars and then all physical plaquettes in each round.
In dual coordinates the restricted detector matrix has two identical diagonal blocks.
Column labels on the second block are transported back to the physical qubit or plaquette
before selecting a fault mechanism. A Y fault has the sum of the X and Z data signatures.
-/

open Matrix

namespace Toric.Spacetime.PauliRun

variable {L T : ℕ}

/-- Flat generator index, stars first, then plaquettes, both in physical site coordinates. -/
def checkIndex (L : ℕ) : Site L ⊕ Site L ≃ Fin (L * L + L * L) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def orderedChecks (hL : 2 ≤ L) (i : Fin (L * L + L * L)) :=
  checks hL ((checkIndex L).symm i)

/-- The joint circuit detector matrix applied to raw measurements is the full
physical star and plaquette detector record. -/
theorem diffDetectorMatrix_raw (hL : 2 ≤ L) (f : PauliRun L T) (k : Fin (T + 1))
    (p : Site L ⊕ Site L) :
    (diffDetectorMatrix (orderedChecks hL) (T + 2) *ᵥ
      flattenRecord (orderedChecks hL) (fun t i => raw hL f t ((checkIndex L).symm i)))
      (k, checkIndex L p) = f.detectors k p := by
  rw [diffDetectorMatrix_mulVec, flattenRecord_at, flattenRecord_at, Equiv.symm_apply_apply]
  exact congrFun (raw_diff hL f k) p

private abbrev edgeSwap (L : ℕ) := hgpSwapEquiv (Fin L) (Fin L) (Fin L) (Fin L)

/-- In the second block the solver labels sites and qubits in the dual coordinate system. -/
def jointMechanism (hL : 2 ≤ L) :
    Location L T ⊕ Location L T → (phenomFaultModel (orderedChecks hL) (T + 2)).Mech
  | .inl (.inl (t, q)) => phenomDataMech _ _ t.castSucc q .Z
  | .inr (.inl (t, q)) => phenomDataMech _ _ t.castSucc (edgeSwap L q) .X
  | .inl (.inr (t, v)) => phenomRoMech _ _ t.castSucc.succ (checkIndex L (.inl v))
  | .inr (.inr (t, v)) => phenomRoMech _ _ t.castSucc.succ (checkIndex L (.inr v.swap))

/-- The actual joint DEM restricted to the two binary sets of fault mechanisms.
The right block uses dual coordinates on both its rows and columns. -/
def jointMatrix (hL : 2 ≤ L) (T : ℕ) :
    Matrix ((Fin (T + 1) × Site L) ⊕ (Fin (T + 1) × Site L)) (Location L T ⊕ Location L T) F2 :=
  let M := orderedChecks hL
  let δ := diffDetectors M (T + 2) (0 : Matrix (Fin 0) _ F2)
  (dem (repeatMeasCircuit M (T + 2)) δ (phenomFaultModel M (T + 2))).H.submatrix
    (Sum.elim (fun (k, v) => (k, checkIndex L (.inl v)))
      (fun (k, v) => (k, checkIndex L (.inr v.swap)))) (jointMechanism hL)

private theorem syndrome_order (hL : 2 ≤ L) (P : Pauli (Edge L)) (p : Site L ⊕ Site L) :
    Pauli.syndrome (orderedChecks hL) P (checkIndex L p) =
      Sum.elim (boundary P.z) (plaquetteBoundary P.x) p := by
  change Pauli.syndrome (checks hL) P ((checkIndex L).symm (checkIndex L p)) = _
  rw [Equiv.symm_apply_apply, syndrome_checks]

private theorem dual_single (q : Edge L) :
    dualChain (Pi.single (edgeSwap L q) 1) = Pi.single q 1 := by
  funext e
  simp [dualChain, Pi.single_apply, edgeSwap]

private theorem boundary_single_entry (hL : 2 ≤ L) (q : Edge L) (v : Site L) :
    boundary (Pi.single q 1) v = hgpHX (ringRepCheck L hL) (ringRepCheck L hL) v q := by
  rw [← checks_mulVec_eq_boundary hL, mulVec_single_one, col_apply]

/-- Exact block diagonalization. In particular, a flip of a star outcome gives no
plaquette detectors and an X data mechanism gives no star detectors. -/
theorem jointMatrix_eq_blocks (hL : 2 ≤ L) (T : ℕ) :
    jointMatrix hL T = fromBlocks (checkMatrix hL T) 0 0 (checkMatrix hL T) := by
  ext row col
  rcases row with ⟨k, v⟩ | ⟨k, v⟩ <;> rcases col with loc | loc <;>
    rcases loc with ⟨t, q⟩ | ⟨t, w⟩
  all_goals simp only [jointMatrix, submatrix_apply, Sum.elim_inl, Sum.elim_inr, jointMechanism,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, phenomDem_H_data, phenomDem_H_ro, syndrome_order, SinglePauliType.toPauli,
    GenPauli.X_def, GenPauli.Z_def, GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofZ_x,
    GenPauli.ofZ_z, plaquetteBoundary, dual_single, Prod.swap_swap, boundary_single_entry hL,
    map_zero, Pi.zero_apply, checkMatrix_data, checkMatrix_readout, Equiv.apply_eq_iff_eq,
    Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, ite_false]
  all_goals split <;> simp_all [dualChain, Fin.ext_iff]

/-- The joint restricted DEM multiplies the binary representation of a physical Pauli
history to its complete measured detectors, in original star and plaquette coordinates. -/
theorem jointMatrix_mulVec (hL : 2 ≤ L) (f : PauliRun L T) (k : Fin (T + 1))
    (p : Site L ⊕ Site L) :
    (jointMatrix hL T *ᵥ Sum.elim (faultVector f.starHistory)
      (faultVector (dualHistory f.faceHistory)))
      (p.elim (fun v => .inl (k, v)) (fun v => .inr (k, v.swap))) = f.detectors k p := by
  rw [jointMatrix_eq_blocks, fromBlocks_mulVec]
  cases p <;> simp [detectors, Function.comp_def, checkMatrix_mulVec]

/-- The mechanism for one physical Y has the sum of the two physical X and Z mechanism
columns even when their detector endpoints occupy different check families. -/
theorem y_data_signature (hL : 2 ≤ L) (t : Fin T) (q : Edge L) (k : Fin (T + 1))
    (p : Site L ⊕ Site L) :
    let M := orderedChecks hL
    let δ := diffDetectors M (T + 2) (0 : Matrix (Fin 0) _ F2)
    let H := (dem (repeatMeasCircuit M (T + 2)) δ (phenomFaultModel M (T + 2))).H
    let col τ := H (k, checkIndex L p) (phenomDataMech M (T + 2) t.castSucc q τ)
    col .Y = col .X + col .Z := by
  simp only [phenomDem_H_data, syndrome_order, SinglePauliType.toPauli]
  split
  · cases p <;> simp [GenPauli.X_def, GenPauli.Z_def, plaquetteBoundary, dualChain]
  · simp

end Toric.Spacetime.PauliRun
