/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CatPreparation
import FTQCLean.FT.ExRec.Located

/-!
# The protocol of Theorem 13.3 with verified cat states

The concrete fault-tolerant protocol of Gottesman's Theorem 13.3 in
`FTQCLean.FT.FTProtocol` and `FTQCLean.FT.ExRec.Located` (`PauliFrame.stdProtocol`) measures
stabilizer generators with cat states taken from `PrepGadget.idealWithError`: an ideal cat state
followed by an arbitrary Pauli error with one fault per qubit it acts on. That is the *conclusion*
of the cat verification of Section 12.1.3, assumed. This file replaces every such cat state by
the verified cat preparation of `FTQCLean.FT.CatPreparation` (the non-fault-tolerant encoder of
Figure 12.3a followed by `t` rounds of the parity checks of Figure 12.4, post-selected on even
parity), in the Shor EC gadget, in the Shor-verified preparations of `|0̄…0̄⟩`, of the Clifford
ancillas `(I ⊗ C̄)|Φ̄⟩` and of the magic state, and in the Knill measurement. No hypothesis on
cat states remains.

## The model

The Pauli-frame model of `FTQCLean.FT.FrameGadgets`. The cat state measuring a generator `M` of a
code on the qubits `ι` has one qubit per qubit of the block (`PauliFrame.verCatCircuit`), indexed
by `Fin (catWidth ι + 1)` through an equivalence with `ι` (`PauliFrame.catEquiv`); cat qubit `k`
controls the component of `M` on the data qubit `catEquiv k` (the identity off the support of
`M`). A branch of a cat preparation is an accepted branch of the verification circuit, and its
faults are the faulty locations of the encoder and of the parity checks.

As in `PauliFrame.stdProtocol`, the magic state `(I ⊗ T̄)|Φ̄⟩` is described in the
`T̄`-conjugated frame, in which it has the stabilizer space of the encoded Bell pair. Its
preparation is the deterministic gadget of Lemma 13.5 in that frame: a non-fault-tolerant encoder,
measurements of the generators of the stabilizer, which for the logical generators `P_i` are the
measurements of the Clifford operators `U_i = T̄ P_i T̄†`, and the correction `T̄ Q(s) T̄†` for the
syndrome `s`, which is the Pauli `Q(s)` in the conjugated frame. The Hilbert-space identities
behind this description are in `FTQCLean.FT.CliffordMeasurement`.

## Main definitions

* `PauliFrame.catEquiv`, `PauliFrame.verCatCircuit`: full-width cat-state measurement circuits.
* `PauliFrame.verEC`: Shor EC (Theorem 12.3) with verified cat states.
* `PauliFrame.verShorPrep`: Shor-verified preparation (Theorem 13.1) with verified cat states.
* `PauliFrame.verProtocol`: the protocol of Theorem 13.3 with verified cat states everywhere.

## Main statements

* `PauliFrame.verCatCircuit_pauli`: the circuit measures `M`.
* `PauliFrame.verEC_isFTEC` (**Theorem 12.3 with verified cats**): ECRP and ECCP for every
  stabilizer code of distance at least `2 t + 1`.
* `PauliFrame.verShorPrep_decodes`, `PauliFrame.verShorPrep_isPPP_isPCP` (**Theorem 13.1 with
  verified cats**).
* `PauliFrame.verProtocol` (**Theorem 13.3 with verified cats**), and
  `PauliFrame.exists_ftProtocol_verified`.
* `PauliFrame.verProtocol_ec`, `PauliFrame.verProtocol_prep`: the gadgets of the protocol are
  the verified ones.
* `PauliFrame.verifiedCatLocated`, `PauliFrame.verLocations`: the locations of the verified cat
  preparation (encoder and parity checks) and of every gadget of the protocol, constructed.
* `PauliFrame.verProtocol_levelReduces`, `PauliFrame.verProtocol_statDist_out_le_thresholdRate`
  (**Theorem 14.6 and one level of the threshold theorem for the protocol with verified cat
  states**), with the satisfiable determinism hypothesis `verProtocol_isDeterministic_waits`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 12.1.3 (Figures 12.3, 12.4), Theorems 12.1, 12.3, 12.6, 13.1–13.3, Lemma 13.5.
-/

open Finset

namespace PauliFrame

/-! ### Full-width cat-state measurements with verified cat states -/

section CatWidth

variable (ι : Type*) [Fintype ι]

/-- The number of qubits of the full-width cat state of a block of `ι` qubits, minus one. -/
def catWidth : ℕ := Fintype.card ι - 1

/-- The qubits of the full-width cat state, identified with the qubits of the block. -/
noncomputable def catEquiv [Nonempty ι] : Fin (catWidth ι + 1) ≃ ι :=
  (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin ι).symm

/-- The branches of a verified cat preparation on `n + 1` qubits with `t` rounds of checks: the
accepted branches of the verification circuit. -/
abbrev VerCatBranch (n t : ℕ) : Type :=
  {φ : DetectFaults (ChainFaults n) (fun _ => ParityFaults) //
    φ.Accepted (chainEnc n) (chainChecks n) n t}

variable {ι} [DecidableEq ι] [Nonempty ι]

theorem filter_catEquiv (i : ι) :
    (univ.filter fun k => catEquiv ι k = i) = {(catEquiv ι).symm i} := by
  ext k
  simp [Equiv.eq_symm_apply]

theorem sum_filter_catEquiv {β : Type*} [AddCommMonoid β] (f : ι → β) (i : ι) :
    ∑ k ∈ univ.filter (fun k => catEquiv ι k = i), f (catEquiv ι k) = f i := by
  rw [filter_catEquiv, sum_singleton, Equiv.apply_symm_apply]

/-- **The full-width cat-state measurement of `M`** (Gottesman, Section 12.1.2): cat qubit `k`
controls the component of `M` on the data qubit `catEquiv k`. -/
noncomputable def verCatCircuit (M : Symp ι F2) : CatCircuit ι (Fin (catWidth ι + 1)) where
  pos := catEquiv ι
  pos_injective := (catEquiv ι).injective
  ctrl := fun s => M (Sum.map (catEquiv ι) (catEquiv ι) s)

/-- The full-width cat-state circuit measures `M`. -/
theorem verCatCircuit_pauli (M : Symp ι F2) : (verCatCircuit M).pauli = M := by
  apply Symp.ext_xz <;> funext i
  · rw [CatCircuit.pauli, x_push]
    simp only [verCatCircuit, Symp.x_apply, Sum.map_inl]
    exact sum_filter_catEquiv (fun j => M (Sum.inl j)) i
  · rw [CatCircuit.pauli, z_push]
    simp only [verCatCircuit, Symp.z_apply, Sum.map_inr]
    exact sum_filter_catEquiv (fun j => M (Sum.inr j)) i

/-- **A full-width cat-state measurement with a verified cat state is a measurement step**
(Lemma 12.2, Claim 12.4, with the cat state built and verified as in Section 12.1.3). -/
theorem verCatCircuit_isMeasStep (M : Symp ι F2) (t : ℕ) :
    ((verCatCircuit M).gadget (verifiedCat (catWidth ι) t)).IsMeasStep M t := by
  have h := (verCatCircuit M).gadget_isMeasStep (Gc := verifiedCat (catWidth ι) t) (t := t)
    (fun φ hφ => verifiedCat_decodes φ hφ)
  rwa [verCatCircuit_pauli] at h

end CatWidth

/-! ### Shor EC and Shor-verified preparation with verified cat states -/

section Verified

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The branch of a cat-state measurement step with a verified cat state. -/
abbrev VerStepFaults (κ : Type*) [Fintype κ] (t : ℕ) : Type :=
  VerCatBranch (catWidth κ) t × CatFaults (Fin (catWidth κ + 1))

/-- The branch type of the Shor-verified preparation with verified cat states. -/
abbrev VerPrepFaults (κ : Type*) [Fintype κ] (t : ℕ) : Type _ :=
  Symp κ F2 × ShorFaults κ (fun _ => VerStepFaults κ t)

/-- **The Shor-verified preparation of the stabilizer state `T` with verified cat states**
(Theorem 13.1): an arbitrary encoder (an ideal encoder followed by arbitrary errors), then Shor
EC for a generating family of `T` with full-width cat-state measurements whose cat states are
built and verified as in Section 12.1.3, the minimum-weight decoder and `(t + 1)²` rounds. -/
noncomputable def verShorPrep [Nonempty κ] (T : Submodule F2 (Symp κ F2)) (t : ℕ) :
    PrepGadget κ (VerPrepFaults κ t) :=
  shorPrep (PrepGadget.idealWithError κ)
    (fun j => (verCatCircuit ((exists_generators T).choose_spec.choose j)).gadget
      (verifiedCat (catWidth κ) t))
    (exists_generators T).choose
    (minWeightSympDecoder fun j : Fin (exists_generators T).choose =>
      (exists_generators T).choose_spec.choose j) t ((t + 1) * (t + 1))

/-- **Theorem 13.1 with verified cat states**: the preparation is at most as many errors away
from the target stabilizer state as it has faults. -/
theorem verShorPrep_decodes [Nonempty κ] {T : Submodule F2 (Symp κ F2)} (hT : IsStateHat T)
    (t : ℕ) (φ : VerPrepFaults κ t) (hφ : (verShorPrep T t).faults φ ≤ t) :
    Decodes T ((verShorPrep T t).faults φ) ((verShorPrep T t).out φ) 0 := by
  set m := (exists_generators T).choose
  set M := (exists_generators T).choose_spec.choose
  have hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = T :=
    (exists_generators T).choose_spec.choose_spec
  have hφ' : (PrepGadget.idealWithError κ).faults φ.1 +
      (shorEC (fun j => (verCatCircuit (M j)).gadget (verifiedCat (catWidth κ) t)) m
        (minWeightSympDecoder fun j : Fin m => M j) t ((t + 1) * (t + 1))).faults φ.2 ≤ t := hφ
  exact (shorPrep_decodes hT hM le_rfl (fun j => verCatCircuit_isMeasStep (M j) t)
    (isSympDecoder_minWeightSympDecoder _ t) _ φ (by omega)).mono (Nat.le_add_left _ _)

theorem verShorPrep_isPPP_isPCP [Nonempty κ] {T V : Submodule F2 (Symp κ F2)}
    (hT : IsStateHat T) (hTV : T ≤ Symp.dual V) (t : ℕ) :
    (verShorPrep T t).IsPPP V t ∧ (verShorPrep T t).IsPCP T t :=
  ⟨fun φ hφ => passesFilter_of_decodes hTV (verShorPrep_decodes hT t φ hφ),
    fun φ hφ => (verShorPrep_decodes hT t φ hφ).mono hφ⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Shor EC with verified cat states** (Theorem 12.3, Section 12.1.3): `(t + 1)²` rounds of
full-width cat-state measurements of the generators used by the standard protocol, every cat state
built by Figure 12.3a and verified by `t` rounds of Figure 12.4, the syndrome rule of
Section 12.2.2 and the minimum-weight decoder. -/
noncomputable def verEC (S : StabCode ι) (t : ℕ) :
    ECGadget ι (ShorFaults ι fun _ => VerStepFaults ι t) :=
  shorEC (fun j => (verCatCircuit (ecGens S j)).gadget (verifiedCat (catWidth ι) t))
    (ecGenCount S) (minWeightSympDecoder fun j : Fin (ecGenCount S) => ecGens S j) t
    ((t + 1) * (t + 1))

/-- **Theorem 12.3 with verified cat states**: Shor EC whose cat states are built and verified
by the circuits of Section 12.1.3 satisfies ECRP and ECCP, for every stabilizer code of distance
at least `2 t + 1`. -/
theorem verEC_isFTEC (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1)) :
    (verEC S t).IsFTEC S.hat t :=
  shorEC_isFTEC S.hat_le_dual (span_ecGens S) (StabCode.distGE_iff_frame.1 hd) le_rfl
    (fun j => verCatCircuit_isMeasStep (ecGens S j) t) (isSympDecoder_minWeightSympDecoder _ t)

end Verified

/-! ### Theorem 13.3 with verified cat states -/

section Protocol

variable {ι lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

omit [DecidableEq ι] [DecidableEq lam] in
/-- A stabilizer code of distance at least `2 t + 1` with a logical qubit has a qubit. -/
theorem nonempty_of_distGE {S : StabCode ι} (L : S.LogicalFrame lam) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (j₀ : lam) : Nonempty ι :=
  Fintype.card_pos_iff.1 (lt_of_lt_of_le (Nat.succ_pos _) (two_mul_add_one_le_card L hd j₀))

variable {S : StabCode ι} (L : S.LogicalFrame lam) [Nonempty ι]

/-- The teleportation gadget of the logical Clifford gate `C` with an ancilla `(I ⊗ C̄)|Φ̄⟩`
prepared by Shor verification with verified cat states. -/
noncomputable def verCliffordGadget (t : ℕ) (C : Clifford lam) :
    GateGadget ι (TeleportFaults S.hat (VerPrepFaults (ι ⊕ ι) t)) :=
  cliffordTeleport S.hat (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (cliffordAction L C)
    (twoOfPrep (verShorPrep (pairHat (bellHatMap S.hat (cliffordAction L C))) t))

theorem verClifford_anc_isPPP_isPCP (t : ℕ) (C : Clifford lam) :
    (twoOfPrep (verShorPrep (pairHat (bellHatMap S.hat (cliffordAction L C))) t)).IsPPP S.hat t ∧
      (twoOfPrep (verShorPrep (pairHat (bellHatMap S.hat (cliffordAction L C))) t)).IsPCP
        (bellHatMap S.hat (cliffordAction L C)) t :=
  twoOfPrep_isPPP_isPCP (V := S.hat) (T₂ := bellHatMap S.hat (cliffordAction L C))
    (fun _ hp => ⟨hp.1, hp.2.1⟩) _
    (verShorPrep_decodes (isStateHat_pairHat (isPairStateHat_bellHatMap_cliffordAction L C)) t)

/-- **Theorem 13.2 with verified cat states**: the teleportation gadget of every logical Clifford
gate with a Shor-verified ancilla whose cat states are verified is a fault-tolerant gate
gadget. -/
theorem verCliffordGadget_isFTGate {t : ℕ} (hd : S.DistGE (2 * t + 1)) (C : Clifford lam) :
    (verCliffordGadget L t C).IsFTGate S.hat t (cliffordAction L C) :=
  cliffordTeleport_isFTGate S.hat_le_dual (span_range_subtype_val S.hat)
    (StabCode.distGE_iff_frame.1 hd) (isSympDecoder_minWeightSympDecoder _ t)
    (isFrameAction_cliffordAction L C) (verClifford_anc_isPPP_isPCP L t C).1
    (verClifford_anc_isPPP_isPCP L t C).2

/-- **The magic-state preparation with verified cat states** (Lemma 13.5, in the `T̄`-conjugated
frame): the deterministic Clifford-measurement gadget, whose frame description is the
Shor-verified preparation of the encoded Bell pair. -/
noncomputable def verMagic (t : ℕ) : TwoPrepGadget ι (VerPrepFaults (ι ⊕ ι) t) :=
  twoOfPrep (verShorPrep (pairHat (bellHatMap S.hat (cliffordAction L 1))) t)

theorem verMagic_isPPP (t : ℕ) : (verMagic L t).IsPPP S.hat t :=
  (verClifford_anc_isPPP_isPCP L t 1).1

theorem verMagic_isPCP (t : ℕ) : (verMagic L t).IsPCP (bellHat S.hat) t := fun φ hφ => by
  obtain ⟨f₁, f₂, h₁, h₂, hm⟩ := (verClifford_anc_isPPP_isPCP L t 1).2 φ hφ
  exact ⟨f₁, f₂, h₁, h₂, (bellHatMap_cliffordAction_one L).le hm⟩

/-- The Knill measurement of `Z̄_{j₀}` with a Shor-verified `|0̄…0̄⟩` ancilla whose cat states are
verified. -/
noncomputable def verMeas (j₀ : lam) (t : ℕ) :
    MeasGadget ι (Symp.dual S.hat) (KnillMeasFaults ι (VerPrepFaults ι t)) F2 :=
  knillMeas S.hat (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (L.zbar j₀).toSymp (verShorPrep (zeroLogHat L) t)

/-- **The fault-tolerant protocol of Theorem 13.3 with verified cat states everywhere**: Shor
verification of `|0̄…0̄⟩` (Theorem 13.1), Knill measurement of `Z̄_{j₀}` (Theorem 12.6), Shor EC
(Theorem 12.3), transversal storage, every logical Clifford gate by teleportation
(Theorem 13.2), and `T` by magic-state injection (Lemma 13.5 in the `T̄`-conjugated frame), every
cat state built by Figure 12.3a and verified by Figure 12.4. -/
noncomputable def verProtocol {t : ℕ} (hd : S.DistGE (2 * t + 1)) (j₀ : lam) :
    FTProtocol S L t where
  Φp := VerPrepFaults ι t
  prep := verShorPrep (zeroLogHat L) t
  prepTarget := zeroLogHat L
  prepTarget_isStateHat := isStateHat_zeroLogHat L
  hat_le_prepTarget := hat_le_zeroLogHat L
  prepTarget_le_dual := zeroLogHat_le_dual L
  prep_ppp := (verShorPrep_isPPP_isPCP (isStateHat_zeroLogHat L) (zeroLogHat_le_dual L) t).1
  prep_pcp := (verShorPrep_isPPP_isPCP (V := S.hat) (isStateHat_zeroLogHat L)
    (zeroLogHat_le_dual L) t).2
  measOp := (L.zbar j₀).toSymp
  measOp_mem := zeroLogHat_le_dual L (zbar_mem_zeroLogHat L j₀)
  measOp_notMem := zbar_notMem_hat L j₀
  Φm := KnillMeasFaults ι (VerPrepFaults ι t)
  meas := verMeas L j₀ t
  meas_mcp := knillMeas_isMCP S.hat_le_dual (span_range_subtype_val S.hat)
    (StabCode.distGE_iff_frame.1 hd) (isSympDecoder_minWeightSympDecoder _ t)
    (hat_le_zeroLogHat L) (zeroLogHat_le_dual L)
    ((isStateHat_zeroLogHat L).le_dual (zbar_mem_zeroLogHat L j₀))
    (verShorPrep_isPPP_isPCP (isStateHat_zeroLogHat L) (zeroLogHat_le_dual L) t).1
    (verShorPrep_isPPP_isPCP (V := S.hat) (isStateHat_zeroLogHat L) (zeroLogHat_le_dual L) t).2
  Φe := ShorFaults ι fun _ => VerStepFaults ι t
  ec := verEC S t
  ec_ftec := verEC_isFTEC S hd
  Φs := Symp ι F2
  storage := storage ι
  storage_ft := storage_isFTGate S.hat t
  Φc := TeleportFaults S.hat (VerPrepFaults (ι ⊕ ι) t)
  clifford := verCliffordGadget L t
  clifford_ft := verCliffordGadget_isFTGate L hd
  Φμ := VerPrepFaults (ι ⊕ ι) t
  magic _ := verMagic L t
  magic_ppp _ := verMagic_isPPP L t
  magic_pcp _ := verMagic_isPCP L t
  bellDecoder := minWeightSympDecoder Subtype.val
  bellDecoder_spec := isSympDecoder_minWeightSympDecoder _ t

variable {t : ℕ} (hd : S.DistGE (2 * t + 1)) (j₀ : lam)

/-- The EC gadget of the protocol is Shor EC with verified cat states. -/
theorem verProtocol_ec : (verProtocol L hd j₀).ec = verEC S t := rfl

/-- The preparation gadget of the protocol is Shor verification with verified cat states. -/
theorem verProtocol_prep : (verProtocol L hd j₀).prep = verShorPrep (zeroLogHat L) t := rfl

/-- The Clifford gadgets of the protocol use ancillas verified with verified cat states. -/
theorem verProtocol_clifford (C : Clifford lam) :
    (verProtocol L hd j₀).clifford C = verCliffordGadget L t C := rfl

end Protocol

/-! ### Locations of the verified gadgets and level reduction -/

section VerLocated

/-- The faulty locations of a parity check of Figure 12.4: the ancilla preparation, the two
`CNOT`s and the measurement. -/
def ParityFaults.flags (φ : ParityFaults) : Fin 4 → Bool :=
  ![decide (φ.prep ≠ 0), decide ¬(φ.cnot₁Cat = 0 ∧ φ.cnot₁Anc = 0),
    decide ¬(φ.cnot₂Cat = 0 ∧ φ.cnot₂Anc = 0), decide (φ.meas ≠ 0)]

theorem ParityFaults.card_flags (φ : ParityFaults) :
    (univ.filter fun l => φ.flags l = true).card = φ.count := by
  rw [Finset.card_filter, Fin.sum_univ_four, ParityFaults.count]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · by_cases h : φ.prep = 0 <;> simp [ParityFaults.flags, h]
  · by_cases h : φ.cnot₁Cat = 0 ∧ φ.cnot₁Anc = 0
    · simp [ParityFaults.flags, h.1, h.2]
    · simp only [ParityFaults.flags, h, ite_false]
      simp
  · by_cases h : φ.cnot₂Cat = 0 ∧ φ.cnot₂Anc = 0
    · simp [ParityFaults.flags, h.1, h.2]
    · simp only [ParityFaults.flags, h, ite_false]
      simp
  · by_cases h : φ.meas = 0 <;> simp [ParityFaults.flags, h]

/-- The locations of the verified cat preparation on `n + 1` qubits with `t` rounds: the `n + 1`
preparations and the `n` `CNOT`s of the encoder of Figure 12.3a, and the four locations of each
of the `n` parity checks of Figure 12.4 of each round. -/
abbrev VerCatLoc (n t : ℕ) : Type := Fin (n + 1) ⊕ Fin n ⊕ (Fin t × Fin n × Fin 4)

/-- **The locations of the verified cat preparation** (Section 12.1.3): on every accepted branch
the faulty locations are exactly as many as its faults. -/
def verifiedCatLocated (n t : ℕ) : Located (verifiedCat n t).faults (VerCatLoc n t) where
  supp φ := (univ.filter fun k => φ.val.enc.prep k ≠ 0).disjSum
    ((univ.filter fun k => φ.val.enc.gate k ≠ 0).disjSum
      (univ.filter fun p : Fin t × Fin n × Fin 4 => (φ.val.rounds p.1 p.2.1).flags p.2.2 = true))
  faults_le φ := by
    rw [card_disjSum, card_disjSum, ← add_assoc]
    refine le_of_eq ?_
    change (chainEnc n).faults φ.val.enc +
        ∑ i ∈ range t, roundFaults (chainChecks n) n (φ.val.rounds i) = _
    congr 1
    rw [Finset.card_filter, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, roundFaults, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ParityFaults.count _ = _
    rw [← ParityFaults.card_flags, Finset.card_filter]

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The locations of a full-width cat-state measurement with a verified cat state. -/
abbrev VerStepLoc (ι : Type) [Fintype ι] (t : ℕ) : Type :=
  VerCatLoc (catWidth ι) t ⊕ (Fin (catWidth ι + 1) ⊕ Fin (catWidth ι + 1))

/-- **The locations of a cat-state measurement with a verified cat state**: those of the cat
preparation and verification, one per controlled gate, and one per `X` measurement. -/
noncomputable def verCatStepLocated (M : Symp ι F2) (t : ℕ) :
    Located ((verCatCircuit M).gadget (verifiedCat (catWidth ι) t)).faults (VerStepLoc ι t) where
  supp ψ := ((verifiedCatLocated (catWidth ι) t).supp ψ.1).disjSum
    ((Symp.support ψ.2.gateCat ∪ Symp.support ψ.2.gateData).disjSum
      (univ.filter fun i => ψ.2.flip i ≠ 0))
  faults_le ψ := by
    rw [card_disjSum, card_disjSum]
    exact Nat.add_le_add ((verifiedCatLocated (catWidth ι) t).faults_le ψ.1) le_rfl

/-- The locations of the Shor-verified preparation with verified cat states. -/
abbrev VerPrepLoc (κ : Type) [Fintype κ] (N K t : ℕ) : Type :=
  κ ⊕ ShorLoc N K (VerStepLoc κ t) κ

/-- **The locations of the Shor-verified preparation with verified cat states.** -/
noncomputable def verShorPrepLocated {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (T : Submodule F2 (Symp κ F2)) (t : ℕ) {K : ℕ} (hK : stdGenCount T ≤ K) :
    Located (verShorPrep T t).faults (VerPrepLoc κ ((t + 1) * (t + 1)) K t) where
  supp φ := (Symp.support φ.1).disjSum ((shorECLocated
    (fun j => (verCatCircuit ((exists_generators T).choose_spec.choose j)).gadget
      (verifiedCat (catWidth κ) t))
    (fun j => verCatStepLocated ((exists_generators T).choose_spec.choose j) t) hK
    (minWeightSympDecoder fun j : Fin (exists_generators T).choose =>
      (exists_generators T).choose_spec.choose j) t ((t + 1) * (t + 1))).supp φ.2)
  faults_le φ := by
    rw [card_disjSum]
    exact Nat.add_le_add le_rfl ((shorECLocated _ _ hK _ t _).faults_le φ.2)

variable {lam : Type} [Fintype lam] [DecidableEq lam]

variable (ι) in
/-- The locations of the EC gadget of the verified protocol. -/
abbrev VerLe (N mS t : ℕ) : Type := ShorLoc N mS (VerStepLoc ι t) ι

variable (ι) in
/-- The locations of the gate gadgets of the verified protocol. -/
abbrev VerLg (N K t : ℕ) : Type := VerPrepLoc (ι ⊕ ι) N K t ⊕ (ι ⊕ ι ⊕ ι) ⊕ ι

variable (ι) in
/-- The locations of the measurement gadget of the verified protocol. -/
abbrev VerLm (N mZ t : ℕ) : Type := VerPrepLoc ι N mZ t ⊕ (ι ⊕ ι ⊕ ι)

variable {S : StabCode ι} (L : S.LogicalFrame lam) {t : ℕ} (hd : S.DistGE (2 * t + 1)) (j₀ : lam)

/-- **The locations of the protocol of Theorem 13.3 with verified cat states**, constructed. -/
noncomputable def verLocations :
    (verProtocol L hd j₀).Locations (VerLe ι ((t + 1) * (t + 1)) (ecGenCount S) t)
      (VerPrepLoc ι ((t + 1) * (t + 1)) (zeroGenCount L) t)
      (VerLg ι ((t + 1) * (t + 1)) (cliffGenBound S) t)
      (VerLm ι ((t + 1) * (t + 1)) (zeroGenCount L) t) where
  ec := shorECLocated _ (fun j => verCatStepLocated (ecGens S j) t) le_rfl _ t _
  prep := verShorPrepLocated (zeroLogHat L) t le_rfl
  storage := ⟨fun φ => (Symp.support φ).map ⟨fun i => Sum.inr (Sum.inr i), fun a b h => by
    simpa using h⟩, fun φ => by rw [card_map]; exact le_rfl⟩
  clifford C := teleportLocated S.hat _ _ _ (twoOfPrepLocated (verShorPrepLocated _ t
    (stdGenCount_le_cliffGenBound S (cliffordAction L C))))
  meas := knillMeasLocated S.hat _ _ _ (verShorPrepLocated (zeroLogHat L) t le_rfl)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype lam] [DecidableEq lam] in
set_option synthInstance.maxSize 2000 in
instance instDecidableEqVerLe (N mS t : ℕ) : DecidableEq (VerLe ι N mS t) :=
  inferInstanceAs (DecidableEq (ShorLoc N mS (VerStepLoc ι t) ι))

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype lam] [DecidableEq lam] in
set_option synthInstance.maxSize 2000 in
instance instDecidableEqVerPrepLoc (N K t : ℕ) : DecidableEq (VerPrepLoc ι N K t) :=
  inferInstanceAs (DecidableEq (ι ⊕ ShorLoc N K (VerStepLoc ι t) ι))

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype lam] [DecidableEq lam] in
set_option synthInstance.maxSize 2000 in
instance instDecidableEqVerLg (N K t : ℕ) : DecidableEq (VerLg ι N K t) :=
  inferInstanceAs (DecidableEq (VerPrepLoc (ι ⊕ ι) N K t ⊕ (ι ⊕ ι ⊕ ι) ⊕ ι))

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype lam] [DecidableEq lam] in
set_option synthInstance.maxSize 2000 in
instance instDecidableEqVerLm (N mZ t : ℕ) : DecidableEq (VerLm ι N mZ t) :=
  inferInstanceAs (DecidableEq (VerPrepLoc ι N mZ t ⊕ (ι ⊕ ι ⊕ ι)))

variable (S) in
/-- The size of the largest exRec of the verified protocol, computed from its location types. -/
noncomputable def verExRecSize (t : ℕ) : ℕ :=
  max (Fintype.card (VerLe ι ((t + 1) * (t + 1)) (ecGenCount S) t) +
      Fintype.card (VerPrepLoc ι ((t + 1) * (t + 1)) (zeroGenCount L) t))
    (max (2 * Fintype.card (VerLe ι ((t + 1) * (t + 1)) (ecGenCount S) t) +
        Fintype.card (VerLg ι ((t + 1) * (t + 1)) (cliffGenBound S) t))
      (Fintype.card (VerLe ι ((t + 1) * (t + 1)) (ecGenCount S) t) +
        Fintype.card (VerLm ι ((t + 1) * (t + 1)) (zeroGenCount L) t)))

omit [DecidableEq ι] [Nonempty ι] in
theorem exRecSizeLE_ver (t : ℕ) :
    ExRecSizeLE (VerLe ι ((t + 1) * (t + 1)) (ecGenCount S) t)
      (VerPrepLoc ι ((t + 1) * (t + 1)) (zeroGenCount L) t)
      (VerLm ι ((t + 1) * (t + 1)) (zeroGenCount L) t)
      (fun _ : FTProtocol.GateLabel lam => VerLg ι ((t + 1) * (t + 1)) (cliffGenBound S) t)
      (verExRecSize S L t) :=
  ⟨le_max_left _ _, fun _ => (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

omit [DecidableEq ι] [Nonempty ι] [DecidableEq lam] in
theorem t_add_one_le_verExRecSize (hd : S.DistGE (2 * t + 1)) (j₀ : lam) :
    t + 1 ≤ verExRecSize S L t := by
  have h := two_mul_add_one_le_card L hd j₀
  have : Fintype.card ι ≤ Fintype.card (VerLe ι ((t + 1) * (t + 1)) (ecGenCount S) t) := by
    simp only [VerLe, ShorLoc, Fintype.card_sum]
    exact Nat.le_add_left _ _
  exact le_trans (by omega) ((Nat.le_add_right _ _).trans (le_max_left _ _))

/-- **Theorem 14.6 for the protocol of Theorem 13.3 with verified cat states**: for every
one-block circuit of logical Clifford gates and waits with a deterministic ideal outcome, noise of
rate at most `q` on `FT(C)` is simulated by noise of rate at most `A.choose (t + 1) * q ^ (t + 1)`
on `C`, `A = verExRecSize`; every cat state of every gadget is built and verified by the
circuits of Section 12.1.3, and the locations are those of these circuits. -/
theorem verProtocol_levelReduces {n : ℕ} (c : Fin n → FTProtocol.GateLabel lam)
    (hdet : ((verProtocol L hd j₀).toLocated hd (verLocations L hd j₀)).IsDeterministic c)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (((verProtocol L hd j₀).toLocated hd (verLocations L hd j₀)).ftCircuit c
      hdet) (((verProtocol L hd j₀).toLocated hd (verLocations L hd j₀)).logCircuit c) q
      ((verExRecSize S L t).choose (t + 1) * q ^ (t + 1)) :=
  (verProtocol L hd j₀).levelReduces hd (verLocations L hd j₀) c hdet I (exRecSizeLE_ver L t) hq

/-- **One level of fault tolerance for the protocol with verified cat states, in threshold
form** (eqs. (14.49), (14.50)): with `A = verExRecSize`, `c = A.choose (t + 1)` and
`p_th = c ^ (-1 / t)`, the outcome of `FT(C)` under adversarial local stochastic noise of rate
`p` is within `(n + 2) * p_th * (p / p_th) ^ (t + 1)` of the ideal one. -/
theorem verProtocol_statDist_out_le_thresholdRate (ht : t ≠ 0) {n : ℕ}
    (c : Fin n → FTProtocol.GateLabel lam)
    (hdet : ((verProtocol L hd j₀).toLocated hd (verLocations L hd j₀)).IsDeterministic c)
    {I : Type*} [Fintype I] {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (((verProtocol L hd j₀).toLocated hd (verLocations L hd j₀)).ftCircuit c
      hdet) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (pointDist 0) ≤ (n + 2) *
      (thresholdRate ((verExRecSize S L t).choose (t + 1)) t *
        (p / thresholdRate ((verExRecSize S L t).choose (t + 1)) t) ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := verProtocol_levelReduces L hd j₀ c hdet I hp ν hν
  rw [← hout]
  have h := ν'.totalVariationDistance_out_ideal_le_card_mul hrate
  have hc : (0 : ℝ) < (verExRecSize S L t).choose (t + 1) :=
    by exact_mod_cast Nat.choose_pos (t_add_one_le_verExRecSize L hd j₀)
  have hform := mul_pow_sum_eq_thresholdRate hc ht p 1
  simp only [range_one, sum_singleton, pow_zero, pow_one] at hform
  rw [show ((verExRecSize S L t).choose (t + 1) : ℝ) * p ^ (t + 1) =
    p * (((verExRecSize S L t).choose (t + 1) : ℝ) * p ^ t) by ring, hform] at h
  simpa [LocatedProtocol.logCircuit] using h

/-- Circuits of waits have a deterministic ideal outcome for the verified protocol (the
hypothesis of the level reduction is satisfiable). -/
theorem verProtocol_isDeterministic_waits (n : ℕ) :
    ((verProtocol L hd j₀).toLocated hd (verLocations L hd j₀)).IsDeterministic
      (fun _ : Fin n => (none : FTProtocol.GateLabel lam)) :=
  LocatedProtocol.isDeterministic_of_act_eq_id _ _ (fun _ => rfl) fun τ hτ =>
    (isStateHat_zeroLogHat L).le_dual (zbar_mem_zeroLogHat L j₀) τ hτ

end VerLocated

/-- **Theorem 13.3 with verified cat states**: every stabilizer code of distance at least `2 t + 1`
with a logical qubit has a fault-tolerant protocol in which every cat state is built by the
circuit of Figure 12.3a and verified by the parity checks of Figure 12.4: the witness is
`PauliFrame.verProtocol` (`verProtocol_ec`, `verProtocol_prep`, `verProtocol_clifford`). -/
theorem exists_ftProtocol_verified {ι lam : Type} [Fintype ι] [Fintype lam]
    [DecidableEq lam] (S : StabCode ι) (L : S.LogicalFrame lam) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (j₀ : lam) :
    Nonempty (FTProtocol S L t) := by
  classical
  have := nonempty_of_distGE L hd j₀
  exact ⟨verProtocol L hd j₀⟩

end PauliFrame
