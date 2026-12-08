/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricSpacetime
import FTQCLean.Circuit.Dem

/-!
# The toric spacetime incidence matrix inside the phenomenological DEM

Restrict the repeated-star DEM to between-round Z faults before each noisy measurement
and readout faults at those measurements. The initial and closing measurements are clean.
Both the circuit's differences of records and its matrix acting on these elementary
fault mechanisms give the same spacetime chain boundary.
-/

open Matrix

namespace Toric.Spacetime

variable {L T : ℕ}

/-- The repeated-measurement circuit orders the physical stars by their lattice coordinates. -/
def stars (hL : 2 ≤ L) (i : Fin (L * L)) := checks hL (.inl (finProdFinEquiv.symm i))

/-- Flatten a family of round records in the measurement order of `repeatMeasCircuit`. -/
def flattenRecord {ι : Type*} {r n : ℕ} (M : Fin r → Pauli ι) (bits : Fin n → Fin r → F2)
    (m : Fin (repeatMeasCircuit M n).numMeas) : F2 :=
  let p := finProdFinEquiv.symm (Fin.cast (numMeas_repeatMeasCircuit M n) m)
  bits p.1 p.2

@[simp] theorem flattenRecord_at {ι : Type*} {r n : ℕ} (M : Fin r → Pauli ι)
    (bits : Fin n → Fin r → F2) (t : Fin n) (i : Fin r) :
    flattenRecord M bits (repeatMeasFin M t i) = bits t i := by
  have h : Fin.cast (numMeas_repeatMeasCircuit _ _) (repeatMeasFin M t i) =
      finProdFinEquiv (t, i) := by
    apply Fin.ext
    change _ * _ + _ = _ + _ * _
    ac_rfl
  simp only [flattenRecord, h, Equiv.symm_apply_apply]

/-- Flatten the complete star record for the circuit. -/
def circuitRecord (hL : 2 ≤ L) (f : History L T) :
    Fin (repeatMeasCircuit (stars hL) (T + 2)).numMeas → F2 :=
  flattenRecord (stars hL) fun t i => record f t (finProdFinEquiv.symm i)

theorem circuitRecord_at (hL : 2 ≤ L) (f : History L T) (t : Fin (T + 2)) (i : Fin (L * L)) :
    circuitRecord hL f (repeatMeasFin (stars hL) t i) = record f t (finProdFinEquiv.symm i) :=
  flattenRecord_at _ _ _ _

/-- Applying the library circuit detector matrix to these records gives the toric
spacetime boundary, with exactly the same time and check labels. -/
theorem detectorMatrix_eq_boundary (hL : 2 ≤ L) (f : History L T)
    (t : Fin (T + 1)) (i : Fin (L * L)) :
    (diffDetectorMatrix (stars hL) (T + 2) *ᵥ circuitRecord hL f) (t, i) =
      chainBoundary f t (finProdFinEquiv.symm i) := by
  rw [diffDetectorMatrix_mulVec, circuitRecord_at, circuitRecord_at]
  exact congrFun (record_diff f t) _

/-- The permitted fault locations: a Z data edge or a readout site in one noisy round. -/
abbrev Location (L T : ℕ) := (Fin T × Edge L) ⊕ (Fin T × Site L)

/-- Coordinates of a fault history in the order used by the restricted check matrix. -/
def faultVector (f : History L T) : Location L T → F2 :=
  Sum.elim (fun (t, q) => f.data t q) (fun (t, v) => f.readout t v)

/-- Select precisely the physical mechanisms present in the time-bounded experiment. -/
def mechanism (hL : 2 ≤ L) : Location L T → (phenomFaultModel (stars hL) (T + 2)).Mech
  | .inl (t, q) => phenomDataMech (stars hL) (T + 2) t.castSucc q .Z
  | .inr (t, v) => phenomRoMech (stars hL) (T + 2) t.castSucc.succ (finProdFinEquiv v)

/-- The library DEM's check matrix restricted to the toric experiment. -/
def checkMatrix (hL : 2 ≤ L) (T : ℕ) : Matrix (Fin (T + 1) × Site L) (Location L T) F2 :=
  let M := stars hL
  let δ := diffDetectors M (T + 2) (0 : Matrix (Fin 0) _ F2)
  (dem (repeatMeasCircuit M (T + 2)) δ (phenomFaultModel M (T + 2))).H.submatrix
    (fun (k, v) => (k, finProdFinEquiv v)) (mechanism hL)

/-- A Z fault has exactly its spatial star endpoints in one detector layer. -/
theorem checkMatrix_data (hL : 2 ≤ L) (t : Fin T) (q : Edge L) (k : Fin (T + 1)) (v : Site L) :
    checkMatrix hL T (k, v) (.inl (t, q)) = if k = t.castSucc then
      hgpHX (ringRepCheck L hL) (ringRepCheck L hL) v q else 0 := by
  unfold checkMatrix
  rw [submatrix_apply, mechanism, phenomDem_H_data]
  congr 1
  change Pauli.syndrome (checks hL) (Pauli.Z q) (.inl (finProdFinEquiv.symm (finProdFinEquiv v))) =
    _
  rw [Equiv.symm_apply_apply, syndrome_checks]
  change boundary (Pi.single q 1) v = _
  rw [← checks_mulVec_eq_boundary hL, mulVec_single_one, col_apply]

/-- A readout flip is a temporal edge with one endpoint in each adjacent layer. -/
theorem checkMatrix_readout (hL : 2 ≤ L) (t : Fin T) (w : Site L) (k : Fin (T + 1)) (v : Site L) :
    checkMatrix hL T (k, v) (.inr (t, w)) =
      (if k = t.castSucc then (if v = w then 1 else 0) else 0) +
      (if k = t.succ then (if v = w then 1 else 0) else 0) := by
  unfold checkMatrix
  rw [submatrix_apply, mechanism, phenomDem_H_ro]
  by_cases h : v = w <;> simp [h, Fin.ext_iff]

private theorem sum_castSucc {α : Type*} [AddCommMonoid α] (g : Fin T → α) (k : Fin (T + 1)) :
    (∑ t, if k = t.castSucc then g t else 0) = Fin.snoc (α := fun _ => α) g 0 k := by
  cases k using Fin.lastCases with
  | last => simp [fun t => (Fin.castSucc_lt_last t).ne']
  | cast k => simp

private theorem sum_succ {α : Type*} [AddCommMonoid α] (g : Fin T → α) (k : Fin (T + 1)) :
    (∑ t, if k = t.succ then g t else 0) = Fin.cons (α := fun _ => α) 0 g k := by
  cases k using Fin.cases with
  | zero => simp [fun t => (Fin.succ_ne_zero t).symm]
  | succ k => simp

/-- Multiplying the actual phenomenological check matrix by any allowed fault history
gives the spatial and temporal incidence parities, including both time boundaries. -/
theorem checkMatrix_mulVec (hL : 2 ≤ L) (f : History L T) (k : Fin (T + 1)) (v : Site L) :
    (checkMatrix hL T *ᵥ faultVector f) (k, v) = chainBoundary f k v := by
  have spatial (t : Fin T) :
      (∑ q, checkMatrix hL T (k, v) (.inl (t, q)) * f.data t q) =
        if k = t.castSucc then boundary (f.data t) v else 0 := by
    by_cases hk : k = t.castSucc
    · simpa only [checkMatrix_data, hk, ite_true, mulVec, dotProduct] using
        congrFun (checks_mulVec_eq_boundary hL (f.data t)) v
    · simp [checkMatrix_data, hk]
  have temporal (t : Fin T) :
      (∑ w, checkMatrix hL T (k, v) (.inr (t, w)) * f.readout t w) =
        (if k = t.castSucc then f.readout t v else 0) +
        (if k = t.succ then f.readout t v else 0) := by
    by_cases h₁ : k = t.castSucc <;> by_cases h₂ : k = t.succ <;>
      simp [checkMatrix_readout, h₁, h₂, add_mul, Finset.sum_add_distrib]
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    faultVector, Sum.elim_inl, Sum.elim_inr, spatial, temporal, Finset.sum_add_distrib]
  rw [sum_castSucc, sum_castSucc, sum_succ]
  unfold chainBoundary
  simp only [Pi.add_apply, add_assoc]
  congr 1
  · cases k using Fin.lastCases <;> simp
  · congr 1
    · cases k using Fin.lastCases <;> simp
    · cases k using Fin.cases <;> simp

end Toric.Spacetime
