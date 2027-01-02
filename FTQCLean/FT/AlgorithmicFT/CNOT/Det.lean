/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.CNOT.Born

/-!
# Deterministic detectors of transversal CNOT circuits

The detectors of the two sectors of a transversal CNOT circuit (`AFT.CNOTCircuit.detP`) vanish on
every fault-free record of positive Born-rule probability (`AFT.CNOTCircuit.detOK`), for a CSS code
(`HX HZᵀ = 0`). For every detector we exhibit a stabilizer of the input `|0…0⟩` that is carried
through the circuit, multiplied by the measured operators of the labels in the detector, to the
identity (`AFT.LOp.lpar_dotProduct_eq_of_fwd`).

The carried operator of an `X`-sector detector is `Z`-type throughout, `Z^{K HZ}` for a block
matrix `K` of check coefficients; a round of `Z` checks adds the coefficients of the detector in
that round, a CNOT layer multiplies `K` by the `Z`-sector layer matrix, and the `X` checks
commute with it because the code is CSS. The coefficients of the detector at time `t` make `K`
equal to its unit matrix exactly at time `t` (`AFT.CNOTCircuit.KX_cX`). The `Z` sector is the
mirror image with `X`-type operators, created by the Hadamards of the `|+⟩` blocks.
-/

open Matrix Pauli Finset

namespace AFT

namespace LOp

variable {ι Mech Lbl : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_lbls_of_meas {ops : List (LOp ι Mech Lbl)} {ℓ : Lbl} {P : Pauli ι}
    (h : meas ℓ P ∈ ops) : ℓ ∈ lbls ops := by
  induction ops with
  | nil => simp at h
  | cons op ops ih =>
    rcases List.mem_cons.1 h with h' | h'
    · subst h'; simp [lbls]
    · have := ih h'
      cases op <;> simp [lbls, this]

/-- An operator commuting with the measured operators is carried unchanged past labels outside
the parity. -/
theorem fwd_fix (c : Lbl → F2) (ops : List (LOp ι Mech Lbl)) (R : Pauli ι)
    (hg : ∀ op ∈ ops, NoGate op) (hc : ∀ ℓ ∈ lbls ops, c ℓ = 0)
    (hR : ∀ ℓ P, meas ℓ P ∈ ops → Commute R P) : FwdOK c ops R ∧ fwdR c ops R = R := by
  have := fwd_of_inv c {R} ops (fun op hop => ?_) R rfl
  · exact ⟨this.1, this.2⟩
  · cases op with
    | gate g => exact absurd (hg _ hop) id
    | fault μ E => trivial
    | meas ℓ P =>
      intro R' hR'
      rw [Set.mem_singleton_iff.1 hR']
      exact ⟨hR ℓ P hop, by simp [hc ℓ (mem_lbls_of_meas hop)]⟩

/-- Without gates, a `Z`-type operator is carried past `Z`-type measurements to the `Z`-type
operator of the sum. -/
theorem fwd_measZ (c : Lbl → F2) (ops : List (LOp ι Mech Lbl)) (hg : ∀ op ∈ ops, NoGate op)
    (hP : ∀ ℓ P, meas ℓ P ∈ ops → P = GenPauli.ofZ P.z) (r : ι → F2) :
    FwdOK c ops (GenPauli.ofZ r) ∧
      fwdR c ops (GenPauli.ofZ r) = GenPauli.ofZ (r + zacc c ops) := by
  refine ⟨(fwd_of_inv c (Set.range GenPauli.ofZ) ops (fun op hop => ?_) _ ⟨r, rfl⟩).1,
    fwdR_ofZ c ops hg (fun ℓ P h _ => hP ℓ P h) r⟩
  cases op with
  | gate g => exact absurd (hg _ hop) id
  | fault μ E => trivial
  | meas ℓ P =>
    rintro _ ⟨w, rfl⟩
    rw [hP ℓ P hop]
    refine ⟨commute_ofZ_ofZ _ _, ?_⟩
    split_ifs
    · exact ⟨w + P.z, GenPauli.ofZ_add _ _⟩
    · exact ⟨w, rfl⟩

/-- Without gates, an `X`-type operator is carried past `X`-type measurements to the `X`-type
operator of the sum. -/
theorem fwd_measX (c : Lbl → F2) (ops : List (LOp ι Mech Lbl)) (hg : ∀ op ∈ ops, NoGate op)
    (hP : ∀ ℓ P, meas ℓ P ∈ ops → P = GenPauli.ofX P.x) (r : ι → F2) :
    FwdOK c ops (GenPauli.ofX r) ∧
      fwdR c ops (GenPauli.ofX r) = GenPauli.ofX (r + xacc c ops) := by
  refine ⟨(fwd_of_inv c (Set.range GenPauli.ofX) ops (fun op hop => ?_) _ ⟨r, rfl⟩).1,
    fwdR_ofX c ops hg (fun ℓ P h _ => hP ℓ P h) r⟩
  cases op with
  | gate g => exact absurd (hg _ hop) id
  | fault μ E => trivial
  | meas ℓ P =>
    rintro _ ⟨w, rfl⟩
    rw [hP ℓ P hop]
    refine ⟨commute_ofX_ofX _ _, ?_⟩
    split_ifs
    · exact ⟨w + P.x, GenPauli.ofX_add _ _⟩
    · exact ⟨w, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem noGate_trips {α : Type*} {L : List α} {f : α → Lbl × Pauli ι × Mech × Pauli ι}
    (op : LOp ι Mech Lbl) (h : op ∈ trips L f) : NoGate op := by
  obtain ⟨a, -, rfl | rfl⟩ := mem_trips h <;> trivial

omit [Fintype ι] [DecidableEq ι] in
theorem noGate_faults {α : Type*} {L : List α} {f : α → Mech × Pauli ι}
    (op : LOp ι Mech Lbl) (h : op ∈ faults L f) : NoGate op := by
  obtain ⟨a, -, rfl⟩ := mem_faults h; trivial

omit [Fintype ι] [DecidableEq ι] in
theorem noGate_meass {α : Type*} {L : List α} {f : α → Lbl × Pauli ι}
    (op : LOp ι Mech Lbl) (h : op ∈ meass L f) : NoGate op := by
  obtain ⟨a, -, rfl⟩ := mem_meass h; trivial

omit [Fintype ι] [DecidableEq ι] in
theorem meas_mem_trips {α : Type*} {L : List α} {f : α → Lbl × Pauli ι × Mech × Pauli ι}
    {ℓ : Lbl} {P : Pauli ι} (h : meas ℓ P ∈ trips L f) : ∃ a ∈ L, ℓ = (f a).1 ∧ P = (f a).2.1 := by
  obtain ⟨a, ha, h | h⟩ := mem_trips h
  · cases h
  · cases h; exact ⟨a, ha, rfl, rfl⟩

/-- A `Z`-type operator carried past a list of measurements of `Z`-type operators. -/
theorem fwd_trips_ofZ {α : Type*} (c : Lbl → F2) (L : List α)
    (f : α → Lbl × Pauli ι × Mech × Pauli ι) (hf : ∀ a, (f a).2.1 = GenPauli.ofZ (f a).2.1.z)
    (r : ι → F2) :
    FwdOK c (trips L f) (GenPauli.ofZ r) ∧ fwdR c (trips L f) (GenPauli.ofZ r) =
      GenPauli.ofZ (r + (L.map fun a => c (f a).1 • (f a).2.1.z).sum) := by
  rw [← zacc_trips]
  exact fwd_measZ c _ (fun op h => noGate_trips op h)
    (fun ℓ P hP => by obtain ⟨a, -, -, rfl⟩ := meas_mem_trips hP; exact hf a) r

/-- An `X`-type operator carried past a list of measurements of `X`-type operators. -/
theorem fwd_trips_ofX {α : Type*} (c : Lbl → F2) (L : List α)
    (f : α → Lbl × Pauli ι × Mech × Pauli ι) (hf : ∀ a, (f a).2.1 = GenPauli.ofX (f a).2.1.x)
    (r : ι → F2) :
    FwdOK c (trips L f) (GenPauli.ofX r) ∧ fwdR c (trips L f) (GenPauli.ofX r) =
      GenPauli.ofX (r + (L.map fun a => c (f a).1 • (f a).2.1.x).sum) := by
  rw [← xacc_trips]
  exact fwd_measX c _ (fun op h => noGate_trips op h)
    (fun ℓ P hP => by obtain ⟨a, -, -, rfl⟩ := meas_mem_trips hP; exact hf a) r

omit [Fintype ι] [DecidableEq ι] in
theorem xacc_meass {α : Type*} (c : Lbl → F2) (L : List α) (f : α → Lbl × Pauli ι) :
    xacc c (meass L f : List (LOp ι Mech Lbl)) = (L.map fun a => c (f a).1 • (f a).2.x).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change c _ • _ + xacc c (meass L f) = _
    rw [ih]
    rfl

end LOp

/-- A block matrix as a vector on the qubits `Fin B × ι`. -/
def blockFlat {B : ℕ} {ι : Type*} (M : Matrix (Fin B) ι F2) : Fin B × ι → F2 :=
  fun p => M p.1 p.2

namespace TransversalCSSLayer

variable {B : ℕ} {ι : Type*} [Fintype ι]

theorem applyFun_ofZ (L : TransversalCSSLayer B) (hL : L.IsCNOTLayer) (M : Matrix (Fin B) ι F2) :
    L.applyFun (GenPauli.ofZ (blockFlat M)) = GenPauli.ofZ (blockFlat (L.zMat * M)) := by
  have hx := L.blockX_applyFun hL (GenPauli.ofZ (blockFlat M))
  have hz := L.blockZ_applyFun hL (GenPauli.ofZ (blockFlat M))
  rw [show blockX (GenPauli.ofZ (blockFlat M) : Pauli (Fin B × ι)) = 0 from rfl,
    Matrix.mul_zero] at hx
  rw [show blockZ (GenPauli.ofZ (blockFlat M) : Pauli (Fin B × ι)) = M from rfl] at hz
  ext1
  · funext p; exact congrFun₂ hx p.1 p.2
  · funext p; exact congrFun₂ hz p.1 p.2
  · simp [applyFun, GenPauli.ofZ, hL _]

theorem applyFun_ofX (L : TransversalCSSLayer B) (hL : L.IsCNOTLayer) (M : Matrix (Fin B) ι F2) :
    L.applyFun (GenPauli.ofX (blockFlat M)) = GenPauli.ofX (blockFlat (L.xMat * M)) := by
  have hx := L.blockX_applyFun hL (GenPauli.ofX (blockFlat M))
  have hz := L.blockZ_applyFun hL (GenPauli.ofX (blockFlat M))
  rw [show blockZ (GenPauli.ofX (blockFlat M) : Pauli (Fin B × ι)) = 0 from rfl,
    Matrix.mul_zero] at hz
  rw [show blockX (GenPauli.ofX (blockFlat M) : Pauli (Fin B × ι)) = M from rfl] at hx
  ext1
  · funext p; exact congrFun₂ hx p.1 p.2
  · funext p; exact congrFun₂ hz p.1 p.2
  · simp [applyFun, GenPauli.ofX, hL _]

end TransversalCSSLayer

namespace CNOTCircuit

variable {B : ℕ} {ι κX κZ LX LZ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κX]
  [DecidableEq κX] [Fintype κZ] [DecidableEq κZ]
  (C : CNOTCircuit B ι κX κZ LX LZ) (π : C.Pivots)

/-! ### The pieces of the circuit -/

/-- The coefficients of a parity on the `Z`-check labels of round `n`. -/
def Cz (c : C.Lbl → F2) (n : ℕ) : Matrix (Fin B) κZ F2 :=
  Matrix.of fun b j => if h : n < C.T + 1 then c (Sum.inl (⟨n, h⟩, b, j)) else 0

/-- The coefficients of a parity on the `X`-check labels of round `n`. -/
def Cx (c : C.Lbl → F2) (n : ℕ) : Matrix (Fin B) κX F2 :=
  Matrix.of fun b k => if h : n < C.T + 1 then c (Sum.inr (Sum.inl (⟨n, h⟩, b, k))) else 0

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwd_slot (c : C.Lbl → F2) (n : ℕ) (R : Pauli (Fin B × ι)) :
    LOp.FwdOK c (C.slot n) R ∧ LOp.fwdR c (C.slot n) R = R := by
  unfold slot
  split_ifs
  · refine LOp.fwd_fix c _ R (fun op h => ?_) (fun ℓ h => ?_) (fun ℓ P h => ?_)
    · rcases List.mem_append.1 h with h | h <;> exact LOp.noGate_faults op h
    · rw [LOp.lbls_append, LOp.lbls_faults, LOp.lbls_faults] at h; simp at h
    · rcases List.mem_append.1 h with h | h <;> (obtain ⟨a, -, ha⟩ := LOp.mem_faults h; cases ha)
  · exact ⟨trivial, rfl⟩

omit [Fintype κX] [DecidableEq κX] [DecidableEq κZ] in
theorem fwd_zRound_ofZ (c : C.Lbl → F2) (n : ℕ) (M : Matrix (Fin B) ι F2) :
    LOp.FwdOK c (C.zRound π n) (GenPauli.ofZ (blockFlat M)) ∧
      LOp.fwdR c (C.zRound π n) (GenPauli.ofZ (blockFlat M)) =
        GenPauli.ofZ (blockFlat (M + C.Cz c n * C.HZ)) := by
  unfold zRound
  split_ifs with h
  · refine ⟨(LOp.fwd_trips_ofZ c _ _ (fun a => rfl) _).1,
      (LOp.fwd_trips_ofZ c _ _ (fun a => rfl) _).2.trans (congrArg _ ?_)⟩
    rw [Finset.sum_map_toList]
    funext p
    simp [blockFlat, Finset.sum_apply, blockVec, Fintype.sum_prod_type, Matrix.mul_apply, Cz, h]
  · refine ⟨trivial, ?_⟩
    have : C.Cz c n = 0 := by ext b j; simp [Cz, h]
    rw [this, Matrix.zero_mul, add_zero]
    rfl

omit [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwd_xRound_ofX (c : C.Lbl → F2) (n : ℕ) (M : Matrix (Fin B) ι F2) :
    LOp.FwdOK c (C.xRound π n) (GenPauli.ofX (blockFlat M)) ∧
      LOp.fwdR c (C.xRound π n) (GenPauli.ofX (blockFlat M)) =
        GenPauli.ofX (blockFlat (M + C.Cx c n * C.HX)) := by
  unfold xRound
  split_ifs with h
  · refine ⟨(LOp.fwd_trips_ofX c _ _ (fun a => rfl) _).1,
      (LOp.fwd_trips_ofX c _ _ (fun a => rfl) _).2.trans (congrArg _ ?_)⟩
    rw [Finset.sum_map_toList]
    funext p
    simp [blockFlat, Finset.sum_apply, blockVec, Fintype.sum_prod_type, Matrix.mul_apply, Cx, h]
  · refine ⟨trivial, ?_⟩
    have : C.Cx c n = 0 := by ext b j; simp [Cx, h]
    rw [this, Matrix.zero_mul, add_zero]
    rfl

omit [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwd_xRound_ofZ (c : C.Lbl → F2) (n : ℕ) (M : Matrix (Fin B) ι F2) (hc : C.Cx c n = 0)
    (hM : M * C.HXᵀ = 0) :
    LOp.FwdOK c (C.xRound π n) (GenPauli.ofZ (blockFlat M)) ∧
      LOp.fwdR c (C.xRound π n) (GenPauli.ofZ (blockFlat M)) = GenPauli.ofZ (blockFlat M) := by
  unfold xRound
  split_ifs with h
  · refine LOp.fwd_fix c _ _ (fun op h => LOp.noGate_trips op h) (fun ℓ hℓ => ?_)
      (fun ℓ P hP => ?_)
    · rw [LOp.lbls_trips] at hℓ
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hℓ
      have := congrFun₂ hc a.1 a.2
      simpa [Cx, h] using this
    · obtain ⟨a, -, -, rfl⟩ := LOp.meas_mem_trips hP
      refine LOp.commute_ofZ_ofX _ _ ?_
      rw [show blockFlat M = fun p : Fin B × ι => M p.1 p.2 from rfl, dotProduct_blockVec]
      have := congrFun₂ hM a.1 a.2
      simpa [Matrix.mul_apply] using this
  · exact ⟨trivial, rfl⟩

omit [Fintype κX] [DecidableEq κX] [DecidableEq κZ] in
theorem fwd_zRound_ofX (c : C.Lbl → F2) (n : ℕ) (M : Matrix (Fin B) ι F2) (hc : C.Cz c n = 0)
    (hM : M * C.HZᵀ = 0) :
    LOp.FwdOK c (C.zRound π n) (GenPauli.ofX (blockFlat M)) ∧
      LOp.fwdR c (C.zRound π n) (GenPauli.ofX (blockFlat M)) = GenPauli.ofX (blockFlat M) := by
  unfold zRound
  split_ifs with h
  · refine LOp.fwd_fix c _ _ (fun op h => LOp.noGate_trips op h) (fun ℓ hℓ => ?_)
      (fun ℓ P hP => ?_)
    · rw [LOp.lbls_trips] at hℓ
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hℓ
      have := congrFun₂ hc a.1 a.2
      simpa [Cz, h] using this
    · obtain ⟨a, -, -, rfl⟩ := LOp.meas_mem_trips hP
      refine (LOp.commute_ofZ_ofX _ _ ?_).symm
      rw [dotProduct_comm, show blockFlat M = fun p : Fin B × ι => M p.1 p.2 from rfl,
        dotProduct_blockVec]
      have := congrFun₂ hM a.1 a.2
      simpa [Matrix.mul_apply] using this
  · exact ⟨trivial, rfl⟩

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwd_layerOps_ofZ (c : C.Lbl → F2) (n : ℕ) (M : Matrix (Fin B) ι F2) :
    LOp.FwdOK c (C.layerOps n) (GenPauli.ofZ (blockFlat M)) ∧
      LOp.fwdR c (C.layerOps n) (GenPauli.ofZ (blockFlat M)) =
        GenPauli.ofZ (blockFlat (C.zSector.lay n * M)) := by
  unfold layerOps
  split_ifs with h
  · refine ⟨LOp.fwdOK_gates _ _ _, ?_⟩
    rw [LOp.fwdR_gates, TransversalCSSLayer.apply_cnotGates_cnotPairs _ (C.isCNOT _),
      TransversalCSSLayer.applyFun_ofZ _ (C.isCNOT _)]
    simp [SectorCircuit.lay, zSector, h]
  · refine ⟨trivial, ?_⟩
    simp [SectorCircuit.lay, zSector, h]
    rfl

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwd_layerOps_ofX (c : C.Lbl → F2) (n : ℕ) (M : Matrix (Fin B) ι F2) :
    LOp.FwdOK c (C.layerOps n) (GenPauli.ofX (blockFlat M)) ∧
      LOp.fwdR c (C.layerOps n) (GenPauli.ofX (blockFlat M)) =
        GenPauli.ofX (blockFlat (C.xSector.lay n * M)) := by
  unfold layerOps
  split_ifs with h
  · refine ⟨LOp.fwdOK_gates _ _ _, ?_⟩
    rw [LOp.fwdR_gates, TransversalCSSLayer.apply_cnotGates_cnotPairs _ (C.isCNOT _),
      TransversalCSSLayer.applyFun_ofX _ (C.isCNOT _)]
    simp [SectorCircuit.lay, xSector, h]
  · refine ⟨trivial, ?_⟩
    simp [SectorCircuit.lay, xSector, h]
    rfl

/-! ### Time steps -/

omit [DecidableEq κX] [DecidableEq κZ] in
theorem fwd_stage_ofZ (hCSS : C.HZ * C.HXᵀ = 0) (c : C.Lbl → F2) (n : ℕ) (hc : C.Cx c n = 0)
    (K : Matrix (Fin B) κZ F2) :
    LOp.FwdOK c (C.stage π n) (GenPauli.ofZ (blockFlat (K * C.HZ))) ∧
      LOp.fwdR c (C.stage π n) (GenPauli.ofZ (blockFlat (K * C.HZ))) =
        GenPauli.ofZ (blockFlat ((C.zSector.lay n * (K + C.Cz c n)) * C.HZ)) := by
  rw [stage]
  simp only [LOp.fwdOK_append, LOp.fwdR_append]
  obtain ⟨s1, s2⟩ := C.fwd_slot c n (GenPauli.ofZ (blockFlat (K * C.HZ)))
  obtain ⟨z1, z2⟩ := C.fwd_zRound_ofZ π c n (K * C.HZ)
  have hM : (K * C.HZ + C.Cz c n * C.HZ) * C.HXᵀ = 0 := by
    rw [← Matrix.add_mul, Matrix.mul_assoc, hCSS, Matrix.mul_zero]
  obtain ⟨x1, x2⟩ := C.fwd_xRound_ofZ π c n _ hc hM
  obtain ⟨l1, l2⟩ := C.fwd_layerOps_ofZ c n (K * C.HZ + C.Cz c n * C.HZ)
  rw [s2, z2, x2, l2]
  exact ⟨⟨⟨⟨s1, z1⟩, x1⟩, l1⟩, by rw [← Matrix.add_mul, Matrix.mul_assoc]⟩

omit [DecidableEq κX] [DecidableEq κZ] in
theorem fwd_stage_ofX (hCSS : C.HX * C.HZᵀ = 0) (c : C.Lbl → F2) (n : ℕ) (hc : C.Cz c n = 0)
    (K : Matrix (Fin B) κX F2) :
    LOp.FwdOK c (C.stage π n) (GenPauli.ofX (blockFlat (K * C.HX))) ∧
      LOp.fwdR c (C.stage π n) (GenPauli.ofX (blockFlat (K * C.HX))) =
        GenPauli.ofX (blockFlat ((C.xSector.lay n * (K + C.Cx c n)) * C.HX)) := by
  rw [stage]
  simp only [LOp.fwdOK_append, LOp.fwdR_append]
  obtain ⟨s1, s2⟩ := C.fwd_slot c n (GenPauli.ofX (blockFlat (K * C.HX)))
  have hM : K * C.HX * C.HZᵀ = 0 := by rw [Matrix.mul_assoc, hCSS, Matrix.mul_zero]
  obtain ⟨z1, z2⟩ := C.fwd_zRound_ofX π c n (K * C.HX) hc hM
  obtain ⟨x1, x2⟩ := C.fwd_xRound_ofX π c n (K * C.HX)
  obtain ⟨l1, l2⟩ := C.fwd_layerOps_ofX c n (K * C.HX + C.Cx c n * C.HX)
  rw [s2, z2, x2, l2]
  exact ⟨⟨⟨⟨s1, z1⟩, x1⟩, l1⟩, by rw [← Matrix.add_mul, Matrix.mul_assoc]⟩

/-- The check coefficients of the `Z`-type operator carried by a parity of the `X` sector. -/
def KX (c : C.Lbl → F2) (K : Matrix (Fin B) κZ F2) : ℕ → Matrix (Fin B) κZ F2
  | 0 => K
  | n + 1 => C.zSector.lay n * (KX c K n + C.Cz c n)

/-- The check coefficients of the `X`-type operator carried by a parity of the `Z` sector. -/
def KZ (c : C.Lbl → F2) (K : Matrix (Fin B) κX F2) : ℕ → Matrix (Fin B) κX F2
  | 0 => K
  | n + 1 => C.xSector.lay n * (KZ c K n + C.Cx c n)

omit [DecidableEq κX] [DecidableEq κZ] in
theorem fwd_stages_ofZ (hCSS : C.HZ * C.HXᵀ = 0) (c : C.Lbl → F2) (hc : ∀ n, C.Cx c n = 0)
    (K : Matrix (Fin B) κZ F2) (k : ℕ) :
    LOp.FwdOK c (C.stages π 0 k) (GenPauli.ofZ (blockFlat (K * C.HZ))) ∧
      LOp.fwdR c (C.stages π 0 k) (GenPauli.ofZ (blockFlat (K * C.HZ))) =
        GenPauli.ofZ (blockFlat (C.KX c K k * C.HZ)) := by
  induction k with
  | zero => exact ⟨trivial, rfl⟩
  | succ k ih =>
    rw [stages_succ, LOp.fwdOK_append, LOp.fwdR_append, ih.2]
    have := C.fwd_stage_ofZ π hCSS c k (hc k) (C.KX c K k)
    exact ⟨⟨ih.1, ih.2 ▸ this.1⟩, this.2⟩

omit [DecidableEq κX] [DecidableEq κZ] in
theorem fwd_stages_ofX (hCSS : C.HX * C.HZᵀ = 0) (c : C.Lbl → F2) (hc : ∀ n, C.Cz c n = 0)
    (K : Matrix (Fin B) κX F2) (k : ℕ) :
    LOp.FwdOK c (C.stages π 0 k) (GenPauli.ofX (blockFlat (K * C.HX))) ∧
      LOp.fwdR c (C.stages π 0 k) (GenPauli.ofX (blockFlat (K * C.HX))) =
        GenPauli.ofX (blockFlat (C.KZ c K k * C.HX)) := by
  induction k with
  | zero => exact ⟨trivial, rfl⟩
  | succ k ih =>
    rw [stages_succ, LOp.fwdOK_append, LOp.fwdR_append, ih.2]
    have := C.fwd_stage_ofX π hCSS c k (hc k) (C.KZ c K k)
    exact ⟨⟨ih.1, ih.2 ▸ this.1⟩, this.2⟩

/-! ### Preparation and final measurements -/

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwdR_prep_ofZ (c : C.Lbl → F2) (w : Fin B × ι → F2) :
    LOp.fwdR c C.prep (GenPauli.ofZ w) =
      ⟨fun p => if C.plusBlk p.1 then w p else 0, fun p => if C.plusBlk p.1 then 0 else w p,
        0⟩ := by
  rw [prep, LOp.fwdR_gates, LOp.apply_hadGates _ (Finset.nodup_toList _)]
  ext1
  · funext p; simp [GenPauli.ofZ]
  · funext p; simp [GenPauli.ofZ]
  · simp [GenPauli.ofZ]

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwdR_prep_ofZ_of_notPlus (c : C.Lbl → F2) (w : Fin B × ι → F2)
    (hw : ∀ p : Fin B × ι, C.plusBlk p.1 = true → w p = 0) :
    LOp.fwdR c C.prep (GenPauli.ofZ w) = GenPauli.ofZ w := by
  rw [fwdR_prep_ofZ]
  ext1
  · funext p; by_cases h : C.plusBlk p.1 = true <;> simp [h, hw p, GenPauli.ofZ]
  · funext p; by_cases h : C.plusBlk p.1 = true <;> simp [h, hw p, GenPauli.ofZ]
  · rfl

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwdR_prep_ofZ_of_plus (c : C.Lbl → F2) (w : Fin B × ι → F2)
    (hw : ∀ p : Fin B × ι, C.plusBlk p.1 = false → w p = 0) :
    LOp.fwdR c C.prep (GenPauli.ofZ w) = GenPauli.ofX w := by
  rw [fwdR_prep_ofZ]
  ext1
  · funext p; by_cases h : C.plusBlk p.1 = true <;> simp_all [GenPauli.ofX]
  · funext p; by_cases h : C.plusBlk p.1 = true <;> simp_all [GenPauli.ofX]
  · rfl

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwd_final_ofZ (c : C.Lbl → F2) (M : Matrix (Fin B) ι F2)
    (hM : ∀ p : Fin B × ι, C.xMeasBlk p.1 = true → M p.1 p.2 = 0)
    (hcf : ∀ p : Fin B × ι, C.xMeasBlk p.1 = true → c (Sum.inr (Sum.inr p)) = 0) :
    LOp.FwdOK c C.final (GenPauli.ofZ (blockFlat M)) ∧
      LOp.fwdR c C.final (GenPauli.ofZ (blockFlat M)) =
        GenPauli.ofZ (blockFlat M + fun p => c (Sum.inr (Sum.inr p))) := by
  have hinv := LOp.fwd_of_inv c
    {R | ∃ w : Fin B × ι → F2, R = GenPauli.ofZ w ∧ ∀ p, C.xMeasBlk p.1 = true → w p = 0}
    C.final (fun op hop => ?_) _ ⟨_, rfl, hM⟩
  · refine ⟨hinv.1, ?_⟩
    unfold final
    rw [LOp.fwdR_ofZ c _ (fun op h => LOp.noGate_meass op h) (fun ℓ P hP hc1 => ?_)]
    · congr 1
      rw [LOp.zacc_meass, Finset.sum_map_toList]
      congr 1
      funext q
      rw [Finset.sum_apply, Finset.sum_eq_single q]
      · by_cases hq : C.xMeasBlk q.1 = true
        · simp [hq, hcf q hq]
        · simp [hq, GenPauli.Z, GenPauli.ofZ]
      · intro p _ hpq
        by_cases hp : C.xMeasBlk p.1 = true
        · simp [hp, hcf p hp]
        · simp [hp, GenPauli.Z, GenPauli.ofZ, Ne.symm hpq]
      · simp
    · obtain ⟨p, -, hp⟩ := LOp.mem_meass hP
      cases hp
      have : C.xMeasBlk p.1 = false := by
        by_contra h; rw [Bool.not_eq_false] at h; rw [hcf p h] at hc1; exact zero_ne_one hc1
      simp [this, GenPauli.Z, GenPauli.ofZ]
  · obtain ⟨p, -, rfl⟩ := LOp.mem_meass hop
    rintro _ ⟨w, rfl, hw⟩
    by_cases hx : C.xMeasBlk p.1 = true
    · simp only [hx, ↓reduceIte, hcf p hx, zero_ne_one]
      refine ⟨LOp.commute_ofZ_ofX _ _ ?_, w, rfl, hw⟩
      rw [dotProduct_single, mul_one, hw p hx]
    · simp only [hx, ↓reduceIte, Bool.false_eq_true]
      refine ⟨LOp.commute_ofZ_ofZ _ _, ?_⟩
      split_ifs
      · refine ⟨w + Pi.single p 1, (GenPauli.ofZ_add _ _).symm, fun q hq => ?_⟩
        have : q ≠ p := fun h => hx (h ▸ hq)
        simp [hw q hq, this]
      · exact ⟨w, rfl, hw⟩

omit [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] in
theorem fwd_final_ofX (c : C.Lbl → F2) (M : Matrix (Fin B) ι F2)
    (hM : ∀ p : Fin B × ι, C.xMeasBlk p.1 = false → M p.1 p.2 = 0)
    (hcf : ∀ p : Fin B × ι, C.xMeasBlk p.1 = false → c (Sum.inr (Sum.inr p)) = 0) :
    LOp.FwdOK c C.final (GenPauli.ofX (blockFlat M)) ∧
      LOp.fwdR c C.final (GenPauli.ofX (blockFlat M)) =
        GenPauli.ofX (blockFlat M + fun p => c (Sum.inr (Sum.inr p))) := by
  have hinv := LOp.fwd_of_inv c
    {R | ∃ w : Fin B × ι → F2, R = GenPauli.ofX w ∧ ∀ p, C.xMeasBlk p.1 = false → w p = 0}
    C.final (fun op hop => ?_) _ ⟨_, rfl, hM⟩
  · refine ⟨hinv.1, ?_⟩
    unfold final
    rw [LOp.fwdR_ofX c _ (fun op h => LOp.noGate_meass op h) (fun ℓ P hP hc1 => ?_)]
    · congr 1
      rw [LOp.xacc_meass, Finset.sum_map_toList]
      congr 1
      funext q
      rw [Finset.sum_apply, Finset.sum_eq_single q]
      · by_cases hq : C.xMeasBlk q.1 = true
        · simp [hq, GenPauli.X, GenPauli.ofX]
        · simp [hq, hcf q (by simpa using hq)]
      · intro p _ hpq
        by_cases hp : C.xMeasBlk p.1 = true
        · simp [hp, GenPauli.X, GenPauli.ofX, Ne.symm hpq]
        · simp [hp, hcf p (by simpa using hp)]
      · simp
    · obtain ⟨p, -, hp⟩ := LOp.mem_meass hP
      cases hp
      have : C.xMeasBlk p.1 = true := by
        by_contra h; rw [Bool.not_eq_true] at h; rw [hcf p h] at hc1; exact zero_ne_one hc1
      simp [this, GenPauli.X, GenPauli.ofX]
  · obtain ⟨p, -, rfl⟩ := LOp.mem_meass hop
    rintro _ ⟨w, rfl, hw⟩
    by_cases hx : C.xMeasBlk p.1 = true
    · simp only [hx, ↓reduceIte]
      refine ⟨LOp.commute_ofX_ofX _ _, ?_⟩
      split_ifs
      · refine ⟨w + Pi.single p 1, (GenPauli.ofX_add _ _).symm, fun q hq => ?_⟩
        have : q ≠ p := fun h => by rw [h, hx] at hq; cases hq
        simp [hw q hq, this]
      · exact ⟨w, rfl, hw⟩
    · have hx' : C.xMeasBlk p.1 = false := by simpa using hx
      simp only [hx, ↓reduceIte, Bool.false_eq_true, hcf p hx', zero_ne_one]
      refine ⟨(LOp.commute_ofZ_ofX _ _ ?_).symm, w, rfl, hw⟩
      rw [single_dotProduct, one_mul, hw p hx']

/-! ### The parities of the detectors -/

omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ]
  [DecidableEq κZ] in
theorem zlay_eq_transpose (n : ℕ) : C.zSector.lay n = (C.xSector.lay n)ᵀ := by
  simp only [SectorCircuit.lay, xSector, zSector]
  by_cases h : n < C.T
  · simp only [h, ↓reduceDIte]; exact TransversalCSSLayer.zMat_eq_transpose _
  · simp only [h, ↓reduceDIte]; exact transpose_one.symm

omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ]
  [DecidableEq κZ] in
theorem xlay_mul_self (n : ℕ) : C.xSector.lay n * C.xSector.lay n = 1 := by
  simp only [SectorCircuit.lay, xSector]
  by_cases h : n < C.T
  · simp only [h, ↓reduceDIte]; exact TransversalCSSLayer.xMat_mul_self _
  · simp only [h, ↓reduceDIte]; exact Matrix.one_mul 1

omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ]
  [DecidableEq κZ] in
theorem zlay_mul_self (n : ℕ) : C.zSector.lay n * C.zSector.lay n = 1 := by
  rw [zlay_eq_transpose, ← transpose_mul, xlay_mul_self, transpose_one]

omit [Fintype ι] [Fintype κX] [Fintype κZ] in
theorem rhoX_single_inl (m : Fin (C.T + 1) × Fin B × κZ) :
    C.rhoX (Pi.single (Sum.inl m) 1) = Pi.single (Sum.inl m : C.xSector.Meas) 1 := by
  funext x
  rcases x with x | x
  · by_cases h : x = m
    · subst h; simp [rhoX]
    · have e : (Sum.inl x : C.Lbl) ≠ Sum.inl m := fun e => h (Sum.inl_injective e)
      have e' : (Sum.inl x : C.xSector.Meas) ≠ Sum.inl m := fun e => h (Sum.inl_injective e)
      simp only [rhoX, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.single_eq_of_ne e]
      rw [Pi.single_apply, eq_comm, ite_eq_right_iff]
      exact fun h' => absurd h' e'
  · simp [rhoX]

omit [Fintype ι] [Fintype κX] [Fintype κZ] in
theorem rhoX_single_inr_inl (m : Fin (C.T + 1) × Fin B × κX) :
    C.rhoX (Pi.single (Sum.inr (Sum.inl m)) 1) = 0 := by
  funext x; rcases x with x | x <;> simp [rhoX]

omit [Fintype ι] [Fintype κX] [Fintype κZ] in
theorem rhoX_single_inr_inr (p : Fin B × ι) :
    C.rhoX (Pi.single (Sum.inr (Sum.inr p)) 1) = Pi.single (Sum.inr p : C.xSector.Meas) 1 := by
  funext x
  rcases x with x | x
  · simp [rhoX]
  · by_cases h : x = p
    · subst h; simp [rhoX]
    · simp [rhoX, h]

omit [Fintype ι] [Fintype κX] [Fintype κZ] in
theorem rhoZ_single_inl (m : Fin (C.T + 1) × Fin B × κZ) :
    C.rhoZ (Pi.single (Sum.inl m) 1) = 0 := by
  funext x; rcases x with x | x <;> simp [rhoZ]

omit [Fintype ι] [Fintype κX] [Fintype κZ] in
theorem rhoZ_single_inr_inl (m : Fin (C.T + 1) × Fin B × κX) :
    C.rhoZ (Pi.single (Sum.inr (Sum.inl m)) 1) = Pi.single (Sum.inl m : C.zSector.Meas) 1 := by
  funext x
  rcases x with x | x
  · by_cases h : x = m
    · subst h; simp [rhoZ]
    · have e : (Sum.inr (Sum.inl x) : C.Lbl) ≠ Sum.inr (Sum.inl m) :=
        fun e => h (Sum.inl_injective (Sum.inr_injective e))
      have e' : (Sum.inl x : C.zSector.Meas) ≠ Sum.inl m := fun e => h (Sum.inl_injective e)
      simp only [rhoZ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.single_eq_of_ne e]
      rw [Pi.single_apply, eq_comm, ite_eq_right_iff]
      exact fun h' => absurd h' e'
  · simp [rhoZ]

omit [Fintype ι] [Fintype κX] [Fintype κZ] in
theorem rhoZ_single_inr_inr (p : Fin B × ι) :
    C.rhoZ (Pi.single (Sum.inr (Sum.inr p)) 1) = Pi.single (Sum.inr p : C.zSector.Meas) 1 := by
  funext x
  rcases x with x | x
  · simp [rhoZ]
  · by_cases h : x = p
    · subst h; simp [rhoZ]
    · simp [rhoZ, h]

/-- The parity of the labels of an `X`-sector detector. -/
def cX (d : C.xSector.Det) (ℓ : C.Lbl) : F2 :=
  C.detLinP (Pi.single ℓ 1) (Sum.inl d)

/-- The parity of the labels of a `Z`-sector detector. -/
def cZ (d : C.zSector.Det) (ℓ : C.Lbl) : F2 :=
  C.detLinP (Pi.single ℓ 1) (Sum.inr d)

omit [Fintype κX] [Fintype κZ] in
theorem cX_eq (d : C.xSector.Det) (ℓ : C.Lbl) :
    C.cX d ℓ = C.xSector.detFun (C.rhoX (Pi.single ℓ 1)) d := rfl

omit [Fintype κX] [Fintype κZ] in
theorem cZ_eq (d : C.zSector.Det) (ℓ : C.Lbl) :
    C.cZ d ℓ = C.zSector.detFun (C.rhoZ (Pi.single ℓ 1)) d := rfl

omit [Fintype κX] [Fintype κZ] in
theorem Cx_cX (d : C.xSector.Det) (n : ℕ) : C.Cx (C.cX d) n = 0 := by
  ext b k
  simp only [Cx, of_apply]
  split_ifs
  · rw [cX_eq, rhoX_single_inr_inl]; exact congrFun (map_zero C.xSector.detLin) d
  · rfl

omit [Fintype κX] [Fintype κZ] in
theorem Cz_cZ (d : C.zSector.Det) (n : ℕ) : C.Cz (C.cZ d) n = 0 := by
  ext b k
  simp only [Cz, of_apply]
  split_ifs
  · rw [cZ_eq, rhoZ_single_inl]; exact congrFun (map_zero C.zSector.detLin) d
  · rfl

/-- The unit check matrix of an active `X`-sector detector. -/
def EX (d : C.xSector.Det) : Matrix (Fin B) κZ F2 :=
  Matrix.of fun c j => if C.xSector.active d.1 d.2.1 ∧ c = d.2.1 ∧ j = d.2.2 then 1 else 0

/-- The unit check matrix of an active `Z`-sector detector. -/
def EZ (d : C.zSector.Det) : Matrix (Fin B) κX F2 :=
  Matrix.of fun c k => if C.zSector.active d.1 d.2.1 ∧ c = d.2.1 ∧ k = d.2.2 then 1 else 0

omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] in
theorem mul_EX_apply (A : Matrix (Fin B) (Fin B) F2) (d : C.xSector.Det) (c' : Fin B) (j' : κZ) :
    (A * C.EX d) c' j' = if C.xSector.active d.1 d.2.1 ∧ j' = d.2.2 then A c' d.2.1 else 0 := by
  simp only [Matrix.mul_apply, EX, of_apply, mul_ite, mul_one, mul_zero]
  by_cases h : C.xSector.active d.1 d.2.1 ∧ j' = d.2.2
  · rw [Finset.sum_eq_single d.2.1]
    · simp [h]
    · intro x _ hx; simp [hx]
    · simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h'
    · exact absurd ⟨h'.1, h'.2.2⟩ h
    · rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κX] [Fintype κZ] [DecidableEq κZ] in
theorem mul_EZ_apply (A : Matrix (Fin B) (Fin B) F2) (d : C.zSector.Det) (c' : Fin B) (k' : κX) :
    (A * C.EZ d) c' k' = if C.zSector.active d.1 d.2.1 ∧ k' = d.2.2 then A c' d.2.1 else 0 := by
  simp only [Matrix.mul_apply, EZ, of_apply, mul_ite, mul_one, mul_zero]
  by_cases h : C.zSector.active d.1 d.2.1 ∧ k' = d.2.2
  · rw [Finset.sum_eq_single d.2.1]
    · simp [h]
    · intro x _ hx; simp [hx]
    · simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h'
    · exact absurd ⟨h'.1, h'.2.2⟩ h
    · rfl

omit [Fintype κX] [Fintype κZ] in
theorem Cz_cX (d : C.xSector.Det) (n : ℕ) (hn : n < C.T + 1) :
    C.Cz (C.cX d) n = (if n = d.1.val then C.EX d else 0) +
      (if d.1.val ≠ 0 ∧ n = d.1.val - 1 then C.zSector.lay n * C.EX d else 0) := by
  ext c' j'
  simp only [Cz, of_apply, hn, ↓reduceDIte, cX_eq, rhoX_single_inl]
  refine (C.xSector.detFun_single_inl ((⟨n, hn⟩, c', j') : Fin (C.xSector.T + 1) × Fin B × κZ)
    d).trans ?_
  obtain ⟨⟨t, ht⟩, b, j⟩ := d
  rw [Matrix.add_apply]
  by_cases h1 : n = t
  · subst h1
    have h2 : ¬ (n ≠ 0 ∧ n = n - 1) := by omega
    have h3 : ¬ (¬n = 0 ∧ n = n - 1 ∧ j' = j) := fun h => by omega
    by_cases ha : C.xSector.active n b <;> simp [h2, h3, ha, EX]
  · by_cases h2 : t ≠ 0 ∧ n = t - 1
    · obtain ⟨-, rfl⟩ := h2
      have ht0 : t ≠ 0 := by omega
      simp only [h1, ↓reduceIte, Matrix.zero_apply, zero_add, ht0, ne_eq, not_false_eq_true,
        true_and, and_true]
      rw [mul_EX_apply, zlay_eq_transpose, transpose_apply]
      by_cases ha : C.xSector.active t b <;> simp [ha]
    · have h3 : ¬ (t ≠ 0 ∧ n = t - 1 ∧ j' = j) := fun h => h2 ⟨h.1, h.2.1⟩
      simp [h1, h2, h3]

omit [Fintype κX] [Fintype κZ] in
theorem Cx_cZ (d : C.zSector.Det) (n : ℕ) (hn : n < C.T + 1) :
    C.Cx (C.cZ d) n = (if n = d.1.val then C.EZ d else 0) +
      (if d.1.val ≠ 0 ∧ n = d.1.val - 1 then C.xSector.lay n * C.EZ d else 0) := by
  ext c' k'
  simp only [Cx, of_apply, hn, ↓reduceDIte, cZ_eq, rhoZ_single_inr_inl]
  refine (C.zSector.detFun_single_inl ((⟨n, hn⟩, c', k') : Fin (C.zSector.T + 1) × Fin B × κX)
    d).trans ?_
  obtain ⟨⟨t, ht⟩, b, k⟩ := d
  rw [Matrix.add_apply]
  by_cases h1 : n = t
  · subst h1
    have h2 : ¬ (n ≠ 0 ∧ n = n - 1) := by omega
    have h3 : ¬ (¬n = 0 ∧ n = n - 1 ∧ k' = k) := fun h => by omega
    by_cases ha : C.zSector.active n b <;> simp [h2, h3, ha, EZ]
  · by_cases h2 : t ≠ 0 ∧ n = t - 1
    · obtain ⟨-, rfl⟩ := h2
      have hx : C.xSector.lay (t - 1) = (C.zSector.lay (t - 1))ᵀ := by
        rw [zlay_eq_transpose, transpose_transpose]
      have ht0 : t ≠ 0 := by omega
      simp only [h1, ↓reduceIte, Matrix.zero_apply, zero_add, ht0, ne_eq, not_false_eq_true,
        true_and, and_true]
      rw [mul_EZ_apply, hx, transpose_apply]
      by_cases ha : C.zSector.active t b <;> simp [ha]
    · have h3 : ¬ (t ≠ 0 ∧ n = t - 1 ∧ k' = k) := fun h => h2 ⟨h.1, h.2.1⟩
      simp [h1, h2, h3]

omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] in
theorem EX_add_self (d : C.xSector.Det) : C.EX d + C.EX d = 0 := by
  ext i j; exact CharTwo.add_self_eq_zero (C.EX d i j)

omit [Fintype ι] [DecidableEq ι] [Fintype κX] [Fintype κZ] [DecidableEq κZ] in
theorem EZ_add_self (d : C.zSector.Det) : C.EZ d + C.EZ d = 0 := by
  ext i j; exact CharTwo.add_self_eq_zero (C.EZ d i j)

omit [Fintype κX] [Fintype κZ] in
/-- **The check coefficients carried by an `X`-sector detector**: the unit matrix of the detector
at its own time, zero at every other time. -/
theorem KX_cX (d : C.xSector.Det) :
    ∀ n ≤ C.T + 1, C.KX (C.cX d) (if d.1.val = 0 then C.EX d else 0) n =
      if n = d.1.val then C.EX d else 0 := by
  intro n
  induction n with
  | zero =>
    intro _
    by_cases h : d.1.val = 0
    · simp [KX, h]
    · simp [KX, h, Ne.symm h]
  | succ n ih =>
    intro hn
    rw [KX, ih (by omega), C.Cz_cX d n (by omega)]
    obtain ⟨⟨t, ht⟩, b, j⟩ := d
    simp only
    by_cases h1 : n = t
    · subst h1
      have h2 : ¬ (n ≠ 0 ∧ n = n - 1) := by omega
      simp [h2, EX_add_self]
    · by_cases h2 : t ≠ 0 ∧ n = t - 1
      · obtain ⟨ht0, rfl⟩ := h2
        have h1' : t - 1 + 1 = t := by omega
        simp [h1, ht0, h1', ← Matrix.mul_assoc, zlay_mul_self]
      · simp [h1, h2, show n + 1 ≠ t by omega]

omit [Fintype κX] [Fintype κZ] in
/-- **The check coefficients carried by a `Z`-sector detector**. -/
theorem KZ_cZ (d : C.zSector.Det) :
    ∀ n ≤ C.T + 1, C.KZ (C.cZ d) (if d.1.val = 0 then C.EZ d else 0) n =
      if n = d.1.val then C.EZ d else 0 := by
  intro n
  induction n with
  | zero =>
    intro _
    by_cases h : d.1.val = 0
    · simp [KZ, h]
    · simp [KZ, h, Ne.symm h]
  | succ n ih =>
    intro hn
    rw [KZ, ih (by omega), C.Cx_cZ d n (by omega)]
    obtain ⟨⟨t, ht⟩, b, k⟩ := d
    simp only
    by_cases h1 : n = t
    · subst h1
      have h2 : ¬ (n ≠ 0 ∧ n = n - 1) := by omega
      simp [h2, EZ_add_self]
    · by_cases h2 : t ≠ 0 ∧ n = t - 1
      · obtain ⟨ht0, rfl⟩ := h2
        have h1' : t - 1 + 1 = t := by omega
        simp [h1, ht0, h1', ← Matrix.mul_assoc, xlay_mul_self]
      · simp [h1, h2, show n + 1 ≠ t by omega]

omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] in
theorem EX_mul_apply (d : C.xSector.Det) (N : Matrix κZ ι F2) (b' : Fin B) (q : ι) :
    (C.EX d * N) b' q = if C.xSector.active d.1 d.2.1 ∧ b' = d.2.1 then N d.2.2 q else 0 := by
  simp only [Matrix.mul_apply, EX, of_apply, ite_mul, one_mul, zero_mul]
  by_cases h : C.xSector.active d.1 d.2.1 ∧ b' = d.2.1
  · rw [Finset.sum_eq_single d.2.2]
    · simp [h]
    · intro x _ hx; simp [hx]
    · simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h'
    · exact absurd ⟨h'.1, h'.2.1⟩ h
    · rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κZ] [DecidableEq κZ] in
theorem EZ_mul_apply (d : C.zSector.Det) (N : Matrix κX ι F2) (b' : Fin B) (q : ι) :
    (C.EZ d * N) b' q = if C.zSector.active d.1 d.2.1 ∧ b' = d.2.1 then N d.2.2 q else 0 := by
  simp only [Matrix.mul_apply, EZ, of_apply, ite_mul, one_mul, zero_mul]
  by_cases h : C.zSector.active d.1 d.2.1 ∧ b' = d.2.1
  · rw [Finset.sum_eq_single d.2.2]
    · simp [h]
    · intro x _ hx; simp [hx]
    · simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h'
    · exact absurd ⟨h'.1, h'.2.1⟩ h
    · rfl

omit [Fintype κX] [Fintype κZ] in
theorem cX_final (d : C.xSector.Det) (p : Fin B × ι) :
    C.cX d (Sum.inr (Sum.inr p)) =
      if C.xSector.active d.1 d.2.1 ∧ (d.1 : ℕ) = C.T + 1 ∧ p.1 = d.2.1 then C.HZ d.2.2 p.2
      else 0 := by
  rw [cX_eq, rhoX_single_inr_inr]
  exact C.xSector.detFun_single_inr p d

omit [Fintype κX] [Fintype κZ] in
theorem cZ_final (d : C.zSector.Det) (p : Fin B × ι) :
    C.cZ d (Sum.inr (Sum.inr p)) =
      if C.zSector.active d.1 d.2.1 ∧ (d.1 : ℕ) = C.T + 1 ∧ p.1 = d.2.1 then C.HX d.2.2 p.2
      else 0 := by
  rw [cZ_eq, rhoZ_single_inr_inr]
  exact C.zSector.detFun_single_inr p d

/-! ### The carried stabilizers of the detectors -/

/-- **The stabilizer carried by an `X`-sector detector**: the `Z`-type stabilizer `Z^{h_j}` of
`|0…0⟩` on block `b` for a detector at time `0`, the identity otherwise, is carried through the
circuit to the identity. -/
theorem fwd_cX (hCSS : C.HZ * C.HXᵀ = 0) (d : C.xSector.Det) :
    LOp.FwdOK (C.cX d) (C.ops π)
        (GenPauli.ofZ (blockFlat ((if d.1.val = 0 then C.EX d else 0) * C.HZ))) ∧
      LOp.fwdR (C.cX d) (C.ops π)
        (GenPauli.ofZ (blockFlat ((if d.1.val = 0 then C.EX d else 0) * C.HZ))) = 1 := by
  have hP := C.fwdR_prep_ofZ_of_notPlus (C.cX d)
    (blockFlat ((if d.1.val = 0 then C.EX d else 0) * C.HZ)) (fun p hp => ?_)
  · have hS := C.fwd_stages_ofZ π hCSS (C.cX d) (C.Cx_cX d)
      (if d.1.val = 0 then C.EX d else 0) (C.T + 1)
    rw [C.KX_cX d (C.T + 1) le_rfl] at hS
    have hSl := C.fwd_slot (C.cX d) (C.T + 1)
      (GenPauli.ofZ (blockFlat ((if C.T + 1 = d.1.val then C.EX d else 0) * C.HZ)))
    have hF := C.fwd_final_ofZ (C.cX d) ((if C.T + 1 = d.1.val then C.EX d else 0) * C.HZ)
      (fun p hp => ?_) (fun p hp => ?_)
    · rw [ops]
      simp only [LOp.fwdOK_append, LOp.fwdR_append]
      rw [hP, hS.2, hSl.2, hF.2]
      refine ⟨⟨⟨⟨LOp.fwdOK_gates _ _ _, hS.1⟩, hSl.1⟩, hF.1⟩, ?_⟩
      rw [← GenPauli.ofZ_zero]
      congr 1
      funext p
      rw [Pi.add_apply, cX_final, blockFlat]
      by_cases h : C.T + 1 = d.1.val
      · simp only [h, ↓reduceIte, EX_mul_apply, true_and]
        exact CharTwo.add_self_eq_zero _
      · simp [h, Ne.symm h]
    · by_cases h : C.T + 1 = d.1.val
      · simp only [h, ↓reduceIte, EX_mul_apply]
        rw [ite_eq_right_iff]
        rintro ⟨ha, hb⟩
        have := ha.2 h.symm
        rw [← hb] at this; simp [hp] at this
      · simp [h]
    · rw [cX_final, ite_eq_right_iff]
      rintro ⟨ha, ht, hb⟩
      have := ha.2 ht
      rw [← hb] at this; simp [hp] at this
  · by_cases h : d.1.val = 0
    · simp only [blockFlat, h, ↓reduceIte, EX_mul_apply]
      rw [ite_eq_right_iff]
      rintro ⟨ha, hb⟩
      have := ha.1 (by omega)
      rw [← hb] at this; simp [hp] at this
    · simp [blockFlat, h]

/-- **The stabilizer carried by a `Z`-sector detector**: the `Z`-type stabilizer `Z^{h_k}` of
`|0…0⟩` on a `|+⟩` block `b` for a detector at time `0`, which the preparation turns into
`X^{h_k}`, the identity otherwise, is carried through the circuit to the identity. -/
theorem fwd_cZ (hCSS : C.HX * C.HZᵀ = 0) (d : C.zSector.Det) :
    LOp.FwdOK (C.cZ d) (C.ops π)
        (GenPauli.ofZ (blockFlat ((if d.1.val = 0 then C.EZ d else 0) * C.HX))) ∧
      LOp.fwdR (C.cZ d) (C.ops π)
        (GenPauli.ofZ (blockFlat ((if d.1.val = 0 then C.EZ d else 0) * C.HX))) = 1 := by
  have hP := C.fwdR_prep_ofZ_of_plus (C.cZ d)
    (blockFlat ((if d.1.val = 0 then C.EZ d else 0) * C.HX)) (fun p hp => ?_)
  · have hS := C.fwd_stages_ofX π hCSS (C.cZ d) (C.Cz_cZ d)
      (if d.1.val = 0 then C.EZ d else 0) (C.T + 1)
    rw [C.KZ_cZ d (C.T + 1) le_rfl] at hS
    have hSl := C.fwd_slot (C.cZ d) (C.T + 1)
      (GenPauli.ofX (blockFlat ((if C.T + 1 = d.1.val then C.EZ d else 0) * C.HX)))
    have hF := C.fwd_final_ofX (C.cZ d) ((if C.T + 1 = d.1.val then C.EZ d else 0) * C.HX)
      (fun p hp => ?_) (fun p hp => ?_)
    · rw [ops]
      simp only [LOp.fwdOK_append, LOp.fwdR_append]
      rw [hP, hS.2, hSl.2, hF.2]
      refine ⟨⟨⟨⟨LOp.fwdOK_gates _ _ _, hS.1⟩, hSl.1⟩, hF.1⟩, ?_⟩
      rw [← GenPauli.ofX_zero]
      congr 1
      funext p
      rw [Pi.add_apply, cZ_final, blockFlat]
      by_cases h : C.T + 1 = d.1.val
      · simp only [h, ↓reduceIte, EZ_mul_apply, true_and]
        exact CharTwo.add_self_eq_zero _
      · simp [h, Ne.symm h]
    · by_cases h : C.T + 1 = d.1.val
      · simp only [h, ↓reduceIte, EZ_mul_apply]
        rw [ite_eq_right_iff]
        rintro ⟨ha, hb⟩
        have := ha.2 h.symm
        rw [← hb] at this; simp [hp] at this
      · simp [h]
    · rw [cZ_final, ite_eq_right_iff]
      rintro ⟨ha, ht, hb⟩
      have := ha.2 ht
      rw [← hb] at this; simp [hp] at this
  · by_cases h : d.1.val = 0
    · simp only [blockFlat, h, ↓reduceIte, EZ_mul_apply]
      rw [ite_eq_right_iff]
      rintro ⟨ha, hb⟩
      have := ha.1 (by omega)
      rw [← hb] at this; simp [hp] at this
    · simp [blockFlat, h]

/-- **The detectors of a transversal CNOT circuit on a CSS code are deterministic** (Zhou et al.,
arXiv:2406.17653v2, SI Section *Algorithmic fault tolerance*, detectors of the transversal
circuit): they vanish on every fault-free record of positive Born-rule probability. -/
theorem detOK (hCSS : C.HX * C.HZᵀ = 0) : C.DetOK π := by
  intro v hv
  have hCSS' : C.HZ * C.HXᵀ = 0 := by
    rw [← transpose_transpose (C.HZ * C.HXᵀ), transpose_mul, transpose_transpose, hCSS,
      transpose_zero]
  funext d
  change LOp.lpar (fun ℓ => C.detLinP (Pi.single ℓ 1) d) (C.ops π) ⬝ᵥ v = 0
  rcases d with d | d
  · obtain ⟨h1, h2⟩ := C.fwd_cX π hCSS' d
    exact LOp.lpar_dotProduct_eq_of_fwd _ _ (C.measHerm_ops π) _ _ 0 v
      LOp.isStabState_zeroStab.1 (by rw [signed_zero]; exact LOp.ofZ_mem_zeroStab _) h1 h2 hv
  · obtain ⟨h1, h2⟩ := C.fwd_cZ π hCSS d
    exact LOp.lpar_dotProduct_eq_of_fwd _ _ (C.measHerm_ops π) _ _ 0 v
      LOp.isStabState_zeroStab.1 (by rw [signed_zero]; exact LOp.ofZ_mem_zeroStab _) h1 h2 hv

end CNOTCircuit

end AFT
