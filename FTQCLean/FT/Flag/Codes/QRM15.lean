/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Correction.Protocol
import FTQCLean.FT.Flag.Codes.ReedMuller
import FTQCLean.Codes.Quantum.Transversal.ReedMuller

/-!
# A fault-tolerant protocol for the `[[15, 1, 3]]` Reed–Muller code with flag error correction

The punctured quantum Reed–Muller code `QRM15` of the library lives on the fifteen nonzero vectors
of `Fin 4 → ZMod 2`. Its `X`-type stabilizers are spanned by the four punctured monomials `x_b`
(weight eight) and its `Z`-type stabilizers by the ten punctured monomials `x_b` and `x_a x_b`
(weights eight and four). This file measures these fourteen generators with flagged circuits of
eight gates, with the gate orders and controls of `FTQCLean.FT.Flag.Codes.ReedMuller` (qubit `q`
there is the vector of the binary digits of `q + 1` here), decodes with the lookup decoder,
identifies the stabilizer space with that of `QRM15` by span induction over the monomials, and
builds the protocol of Theorem 13.3 for `t = 1` with flag error correction, its locations, and
Theorem 14.6 for it. The code has a transversal `T` gate; this is its error-correction step with two
ancilla qubits per generator measurement.

## Main statements

* `PauliFrame.FlagQRM15.qrmFTEC_isFTEC`: flag error correction satisfies ECRP and ECCP for
  `t = 1`.
* `PauliFrame.FlagQRM15.logicalFrame`: the logical frame `X̄ = X^⊗15`, `Z̄ = Z^⊗15`.
* `PauliFrame.FlagQRM15.hat_code`: the stabilizer space of `QRM15` is that of the flag gadget.
* `PauliFrame.FlagQRM15.qrmProtocol`, `PauliFrame.FlagQRM15.qrmLocations`,
  `PauliFrame.FlagQRM15.qrmProtocol_levelReduces`.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Theorems 13.3, 14.6; R. Chao and B. W. Reichardt, *Quantum error correction with only two extra
qubits*, Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329.
-/

namespace PauliFrame

namespace FlagQRM15

open FlagReedMuller (posL posL_injective ctrlL cs)

/-- The binary digits of `q + 1`. -/
def vecOf (q : Fin 15) : Fin 4 → ZMod 2 := fun i => (((q.val + 1) / 2 ^ i.val) % 2 : ℕ)

theorem vecOf_ne_zero : ∀ q, vecOf q ≠ 0 := by
  decide

/-- Qubit `q` of `FTQCLean.FT.Flag.Codes.ReedMuller` as a qubit of `QRM15`. -/
def qb (q : Fin 15) : QRM15Point := ⟨vecOf q, vecOf_ne_zero q⟩

theorem qb_injective : Function.Injective qb := by
  decide

instance : Nonempty QRM15Point := ⟨qb 0⟩

/-- The flagged circuit of generator `j mod 14`. -/
def circ (j : ℕ) : LocationFlagCircuit QRM15Point 8 :=
  ⟨qb ∘ posL ⟨j % 14, Nat.mod_lt _ (by norm_num)⟩, qb_injective.comp (posL_injective _),
    ctrlL ⟨j % 14, Nat.mod_lt _ (by norm_num)⟩⟩

/-- The stabilizer space spanned by the measured operators. -/
def qrmV : Submodule F2 (Symp QRM15Point F2) := circSpan circ 14

theorem comm : ∀ i j : Fin 14, Symp.form (circ i).pauli (circ j).pauli = 0 := by
  decide +kernel

theorem dist_single : ∀ (q q' : QRM15Point) (a b a' b' : F2),
    syn (fun j : Fin 14 => (circ j).pauli) (sgl q a b) =
      syn (fun j : Fin 14 => (circ j).pauli) (sgl q' a' b') →
    cs.any (fun c => decide (sgl q a b + sgl q' a' b' = ∑ i, c i • (circ i).pauli)) = true := by
  decide +kernel

/-- The flag condition for the hook errors of generator `j`. -/
def DistFlagAt (j : Fin 14) : Prop :=
  (circ j).hookList.Forall fun g => (circ j).hookList.Forall fun g' =>
    syn (fun j : Fin 14 => (circ j).pauli) g = syn (fun j : Fin 14 => (circ j).pauli) g' →
    cs.any (fun c => decide (g + g' = ∑ i, c i • (circ i).pauli)) = true

/- One kernel decision for each generator. -/

theorem distFlagAt_0 : DistFlagAt 0 := by
  unfold DistFlagAt
  decide +kernel

theorem distFlagAt_1 : DistFlagAt 1 := by
  unfold DistFlagAt
  decide +kernel

theorem distFlagAt_2 : DistFlagAt 2 := by
  unfold DistFlagAt
  decide +kernel

theorem distFlagAt_3 : DistFlagAt 3 := by
  unfold DistFlagAt
  decide +kernel

theorem distFlagAt_4 : DistFlagAt 4 := by
  unfold DistFlagAt
  decide +kernel

theorem distFlagAt_5 : DistFlagAt 5 := by
  unfold DistFlagAt
  decide +kernel

theorem distFlagAt_6 : DistFlagAt 6 := by
  unfold DistFlagAt
  decide +kernel

theorem distFlagAt_7 : DistFlagAt 7 := by
  unfold DistFlagAt
  decide +kernel

theorem distFlagAt_8 : DistFlagAt 8 := by
  unfold DistFlagAt
  decide +kernel

theorem distFlagAt_9 : DistFlagAt 9 := by
  unfold DistFlagAt
  decide +kernel

theorem distFlagAt_10 : DistFlagAt 10 := by
  unfold DistFlagAt
  decide +kernel

theorem distFlagAt_11 : DistFlagAt 11 := by
  unfold DistFlagAt
  decide +kernel

theorem distFlagAt_12 : DistFlagAt 12 := by
  unfold DistFlagAt
  decide +kernel

theorem distFlagAt_13 : DistFlagAt 13 := by
  unfold DistFlagAt
  decide +kernel

theorem dist_flag : ∀ j : Fin 14,
    (circ j).hookList.Forall fun g => (circ j).hookList.Forall fun g' =>
    syn (fun j : Fin 14 => (circ j).pauli) g = syn (fun j : Fin 14 => (circ j).pauli) g' →
    cs.any (fun c => decide (g + g' = ∑ i, c i • (circ i).pauli)) = true := by
  intro j
  change DistFlagAt j
  match j with
  | ⟨0, _⟩ => exact distFlagAt_0
  | ⟨1, _⟩ => exact distFlagAt_1
  | ⟨2, _⟩ => exact distFlagAt_2
  | ⟨3, _⟩ => exact distFlagAt_3
  | ⟨4, _⟩ => exact distFlagAt_4
  | ⟨5, _⟩ => exact distFlagAt_5
  | ⟨6, _⟩ => exact distFlagAt_6
  | ⟨7, _⟩ => exact distFlagAt_7
  | ⟨8, _⟩ => exact distFlagAt_8
  | ⟨9, _⟩ => exact distFlagAt_9
  | ⟨10, _⟩ => exact distFlagAt_10
  | ⟨11, _⟩ => exact distFlagAt_11
  | ⟨12, _⟩ => exact distFlagAt_12
  | ⟨13, _⟩ => exact distFlagAt_13

/-- **Flag error correction with repeated syndromes and the lookup decoder for `QRM15`.** -/
noncomputable def qrmFTEC : ECGadget QRM15Point (FlagRounds QRM15Point fun _ => FLoc 8 → LocFault)
    :=
  flagFTEC (fun j => (circ j).gadget) 14
    (flagLookup (fun j => (circ j).pauli) 14 fun j => (circ j).hookSet)

/-- **Flag error correction for the `[[15, 1, 3]]` Reed–Muller code is fault tolerant**: ECRP and
ECCP for `t = 1`. -/
theorem qrmFTEC_isFTEC : qrmFTEC.IsFTEC qrmV 1 :=
  flagCircuits_isFTEC (by norm_num) circ 14 comm cs dist_single dist_flag

/-! ### The stabilizer space of `QRM15` -/

/-- The monomial measured by each generator. -/
def mono : Fin 14 → Finset (Fin 4) :=
  ![{0}, {1}, {2}, {3}, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]

/-- Generators `j < 4` measure `X` on a degree-one monomial, the others `Z` on a monomial of
degree one or two. -/
theorem pauli_eq : ∀ j : Fin 14, (circ j).pauli =
    if j.val < 4 then Symp.mk (puncturedMonomial (mono j)) 0
    else Symp.mk 0 (puncturedMonomial (mono j)) := by
  decide +kernel

theorem card_mono : ∀ j : Fin 14,
    1 ≤ (mono j).card ∧ (mono j).card ≤ if j.val < 4 then 1 else 2 := by
  decide

theorem exists_X : ∀ S : Finset (Fin 4), 1 ≤ S.card → S.card ≤ 1 →
    ∃ j : Fin 14, j.val < 4 ∧ mono j = S := by
  decide

theorem exists_Z : ∀ S : Finset (Fin 4), 1 ≤ S.card → S.card ≤ 2 →
    ∃ j : Fin 14, 4 ≤ j.val ∧ mono j = S := by
  decide

theorem circ_mem : ∀ j : Fin 14, (circ j).pauli ∈ qrmV :=
  fun j => Submodule.subset_span ⟨j, rfl⟩

theorem qrmV_le_hat : qrmV ≤ QRM15.toStabCode.hat := by
  rw [qrmV, circSpan, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, CSSCode.mem_hat_toStabCode, QRM15, puncturedQuantumReedMuller_C_X,
    puncturedQuantumReedMuller_C_Z]
  change Symp.x (circ j).pauli ∈ _ ∧ Symp.z (circ j).pauli ∈ _
  rw [pauli_eq j]
  have h := card_mono j
  split_ifs with hj
  · simp only [hj, ↓reduceIte] at h
    exact ⟨puncturedMonomial_mem_puncturedReedMullerEven h.1 h.2, Submodule.zero_mem _⟩
  · simp only [hj, ↓reduceIte] at h
    exact ⟨Submodule.zero_mem _, puncturedMonomial_mem_puncturedReedMullerEven h.1 h.2⟩

theorem mk_x_mem {x : QRM15Point → F2} (hx : x ∈ puncturedReedMullerEven 1 4) :
    Symp.mk x 0 ∈ qrmV := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨S, hS, rfl⟩ := hv
    obtain ⟨j, hj, rfl⟩ := exists_X S hS.1 hS.2
    have h := pauli_eq j
    simp only [hj, ↓reduceIte] at h
    rw [← h]
    exact circ_mem j
  | zero =>
    rw [show Symp.mk (0 : QRM15Point → F2) 0 = 0 from Symp.ext_xz rfl rfl]
    exact qrmV.zero_mem
  | add v w _ _ hv hw =>
    rw [show Symp.mk (v + w) (0 : QRM15Point → F2) = Symp.mk v 0 + Symp.mk w 0 by
      simp [Symp.mk_add]]
    exact qrmV.add_mem hv hw
  | smul c v _ hv =>
    rw [show Symp.mk (c • v) (0 : QRM15Point → F2) = c • Symp.mk v 0 by simp [Symp.smul_mk]]
    exact qrmV.smul_mem c hv

theorem mk_z_mem {z : QRM15Point → F2} (hz : z ∈ puncturedReedMullerEven 2 4) :
    Symp.mk 0 z ∈ qrmV := by
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨S, hS, rfl⟩ := hv
    obtain ⟨j, hj, rfl⟩ := exists_Z S hS.1 hS.2
    have h := pauli_eq j
    have hj' : ¬ j.val < 4 := by omega
    simp only [hj', ↓reduceIte] at h
    rw [← h]
    exact circ_mem j
  | zero =>
    rw [show Symp.mk (0 : QRM15Point → F2) 0 = 0 from Symp.ext_xz rfl rfl]
    exact qrmV.zero_mem
  | add v w _ _ hv hw =>
    rw [show Symp.mk (0 : QRM15Point → F2) (v + w) = Symp.mk 0 v + Symp.mk 0 w by
      simp [Symp.mk_add]]
    exact qrmV.add_mem hv hw
  | smul c v _ hv =>
    rw [show Symp.mk (0 : QRM15Point → F2) (c • v) = c • Symp.mk 0 v by simp [Symp.smul_mk]]
    exact qrmV.smul_mem c hv

/-- **The stabilizer space of `QRM15` is that of the flag gadget.** -/
theorem hat_code : QRM15.toStabCode.hat = qrmV := by
  refine le_antisymm (fun v hv => ?_) qrmV_le_hat
  rw [CSSCode.mem_hat_toStabCode, QRM15, puncturedQuantumReedMuller_C_X,
    puncturedQuantumReedMuller_C_Z] at hv
  have hsplit : v = Symp.mk (Symp.x v) 0 + Symp.mk 0 (Symp.z v) := by
    apply Symp.ext_xz <;> simp
  rw [hsplit]
  exact qrmV.add_mem (mk_x_mem hv.1) (mk_z_mem hv.2)

/-! ### The logical frame and the protocol -/

theorem one_mem_dual_C_X : (1 : QRM15Point → F2) ∈ QRM15.C_X.dual := by
  rw [QRM15.dual_C_X_eq_puncturedReedMuller_two]
  exact one_mem_puncturedReedMuller 2 4

/-- **The logical frame `X̄ = X^⊗15`, `Z̄ = Z^⊗15` of `QRM15`.** -/
def logicalFrame : QRM15.toStabCode.LogicalFrame (Fin 1) where
  xbar _ := Pauli.ofX 1
  zbar _ := Pauli.ofZ 1
  isHermitian_xbar _ := by decide
  isHermitian_zbar _ := by decide
  xbar_mem _ := CSSCode.ofX_mem_normalizer_toStabCode_iff.2 QRM15.one_mem_dual_C_Z
  zbar_mem _ := CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 one_mem_dual_C_X
  isSymplecticFamily :=
    { apply_x_x := by decide
      apply_z_z := by decide
      apply_z_x_self := by decide
      apply_z_x_of_ne := by decide }
  card_eq := by rw [Fintype.card_fin, QRM15.numLogical_eq]

theorem distGE_code : QRM15.toStabCode.DistGE (2 * 1 + 1) :=
  StabCode.le_distance_iff.1 QRM15.distance_eq.ge

/-- **The protocol of Theorem 13.3 for the `[[15, 1, 3]]` Reed–Muller code with flag error
correction.** -/
noncomputable def qrmProtocol : FTProtocol QRM15.toStabCode logicalFrame 1 :=
  flagProtocol logicalFrame distGE_code 0 (by norm_num) circ 14 hat_code.symm cs dist_single
    dist_flag

theorem qrmProtocol_ec : qrmProtocol.ec = qrmFTEC := rfl

/-- **The locations of the protocol for `QRM15` with flag error correction.** -/
noncomputable def qrmLocations :
    qrmProtocol.Locations (FlagLe QRM15Point 14 8)
      (VerPrepLoc QRM15Point ((1 + 1) * (1 + 1)) (zeroGenCount logicalFrame) 1)
      (VerLg QRM15Point ((1 + 1) * (1 + 1)) (cliffGenBound QRM15.toStabCode) 1)
      (VerLm QRM15Point ((1 + 1) * (1 + 1)) (zeroGenCount logicalFrame) 1) :=
  flagLocations logicalFrame distGE_code 0 (by norm_num) circ 14 hat_code.symm cs dist_single
    dist_flag

set_option synthInstance.maxSize 2000 in
/-- **Theorem 14.6 for the protocol for `QRM15` with flag error correction.** -/
theorem qrmProtocol_levelReduces {n : ℕ} (c : Fin n → FTProtocol.GateLabel (Fin 1))
    (hdet : (qrmProtocol.toLocated distGE_code qrmLocations).IsDeterministic c)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((qrmProtocol.toLocated distGE_code qrmLocations).ftCircuit c hdet)
      ((qrmProtocol.toLocated distGE_code qrmLocations).logCircuit c) q
      ((flagExRecSize QRM15.toStabCode logicalFrame 14 8).choose (1 + 1) * q ^ (1 + 1)) :=
  qrmProtocol.levelReduces distGE_code qrmLocations c hdet I
    (exRecSizeLE_flag logicalFrame 14 8) hq

end FlagQRM15

end PauliFrame
