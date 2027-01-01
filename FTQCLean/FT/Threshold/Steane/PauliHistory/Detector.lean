/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.PauliHistory.Columns

/-!
# Both resident verifier detectors with a fixed Pauli history

Each of the fourteen verifier Z-read locations can carry a different Pauli.
Both physical records, the selected candidate syndrome measurement and the
discarded candidate record are retained, including when both verifiers reject.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.Layout
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.PauliHistory

abbrev Detector := Bool → Label
abbrev HalfRaw := Word × Word × Word × Word

def halfRecord (t : HalfRaw) : Record :=
  ⟨fun b => if b then t.2.1 else t.1, t.2.2.1, t.2.2.2⟩

noncomputable def verifier (v : Label) : Ket := act (pauli v) zeroKet

theorem verifier_mass (v : Label) : vecNormSq (verifier v) = 1 :=
  (vecNormSq_mulVec_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _) _).trans zeroKet_mass

/-- The seven verifier Paulis follow the seven check CNOTs and precede Z readout. -/
noncomputable def detectorFactory (v : Label) (m : Word) : Ket :=
  read m (fun p => (piKron (fun i => localMatrix (v.1 i) (v.2 i)) *ᵥ
    (fun y => couple univ (product zeroKet zeroKet) (config (fun i => (p i).1) y)))
    (fun i => (p i).2))

theorem detectorFactory_eq (v : Label) (m : Word) :
    detectorFactory v m = verifier v m • zeroKet := by
  funext x
  simp only [detectorFactory, couple_ideal, Ancilla.read, product, config, columns_matrix,
    Pi.smul_apply,
    smul_eq_mul]
  change (Pauli.toMatrix (pauli v) *ᵥ (zeroKet x • zeroKet)) m = _
  rw [mulVec_smul]
  exact mul_comm ..

/-- The bit chosen by the retry controller applies the CNOT to the resident candidate.
Every physical record is evaluated, even if the second attempt also rejects. -/
noncomputable def physicalHalf (f : Detector) (a : Axis) (t : HalfRaw) (d : Ket) : Ket :=
  let r := halfRecord t
  let prep (b : Bool) := detectorFactory (f b) (r.verifier b)
  observe a r.port r.raw r.discarded (liftPair r.port (gate a)
    (place r.port (cells (tensorBlock d (basis a (prep r.port)))) (prep (!r.port))))

noncomputable def factor (f : Detector) (t : HalfRaw) : ℂ :=
  verifier (f false) t.1 * verifier (f true) t.2.1 * zeroKet t.2.2.2

noncomputable def half (f : Detector) (a : Axis) (t : HalfRaw) : CNOT.EndBlock :=
  factor f t • dataMap a t.2.2.1 (ancilla a)

theorem half_physical (f : Detector) (a : Axis) (t : HalfRaw) (d : Ket) :
    physicalHalf f a t d = half f a t d := by
  rw [physicalHalf]
  dsimp only
  rw [fixed_pair, observe_place]
  simp only [detectorFactory_eq, map_smul, basis_ideal, Pi.smul_apply, smul_eq_mul]
  change _ • branch a _ d (_ • ancilla a) = _
  rw [← ancMap_apply, map_smul, ancMap_apply]
  simp only [half, LinearMap.smul_apply, dataMap_apply, smul_smul, factor]
  apply congrArg (fun z : ℂ => z • branch a _ d (ancilla a))
  cases h : (halfRecord t).port <;> simp only [Bool.not_false, Bool.not_true, halfRecord,
    Bool.false_eq_true, ite_false, ite_true] <;> ring

noncomputable def halfAmp (f : Detector) (s : Report) (t : HalfRaw) : ℂ :=
  if report t.2.2.1 = s then factor f t * (1 / 4) else 0

theorem half_shift (f : Detector) (a : Axis) (t : HalfRaw) (v : Label)
    {d : Ket} (hd : d ∈ code.codeSpace) :
    half f a t (act (pauli v) d) =
      halfAmp f (report (component a v.1 v.2)) t • act (pauli v) d := by
  rw [half, LinearMap.smul_apply, dataMap_apply, pauli, ideal_record _ _ _ _ hd]
  split_ifs <;> simp_all [halfAmp, smul_smul]

/-- The full raw amplitude law is normalized separately for each incident syndrome.
Verifier outcomes, including rejected ones, are summed in their original basis. -/
theorem half_mass (f : Detector) (s : Report) :
    ∑ t : HalfRaw, Complex.normSq (halfAmp f s t) = 1 := by
  have prob (v : Label) := verifier_mass v
  have raw : (∑ m : Word, if report m = s then (1 / 16 : ℝ) else 0) = 1 := by
    rw [← sum_filter, sum_const, records_per_report, nsmul_eq_mul]
    norm_num
  have split (a b m y : Word) : Complex.normSq (halfAmp f s (a,b,m,y)) =
      Complex.normSq (verifier (f false) a) * Complex.normSq (verifier (f true) b) *
      ((if report m = s then (1 / 16 : ℝ) else 0) * Complex.normSq (zeroKet y)) := by
    by_cases h : report m = s <;>
      simp [halfAmp, factor, h, Complex.normSq_mul]
    ring
  simp_rw [Fintype.sum_prod_type, split, ← mul_sum, ← sum_mul]
  simp only [show ∑ y, Complex.normSq (zeroKet y) = 1 from zeroKet_mass, mul_one, raw]
  simp_rw [← mul_sum]
  simp only [show ∀ v, ∑ m, Complex.normSq (verifier v m) = 1 from prob, mul_one]

end Steane713.Syndrome.PauliHistory
