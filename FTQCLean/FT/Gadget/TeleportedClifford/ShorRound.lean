/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.TeleportedClifford.TieRound

/-!
# The teleported measurement of a logical Clifford involution with a transversal correction

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 13.5 (§13.3) with
Theorems 13.1 and 13.2. One round of the measurement of a logical Clifford involution of any
stabilizer code, as in `FTQCLean.FT.Gadget.TeleportedClifford.TieRound`, in which the correction
selected by the cat state is transversal: one gate on one qubit of the output block for each cat
qubit of the correction.

The two teleported circuits of a round, for the cat values `0` and `1`, act on the code as the
identity and the measured operator up to a phase that depends on the Bell record, and this phase
must be compensated. A phase selected by the cat value may be put into the gate selected at any
qubit of the output block (`Magic133Det.foldGate`), because the correction is linear in each of
its gates; a fault of that location is still an arbitrary operator on that qubit.

## Main statements

* `Magic133Det.isMuxFT_fold`: moving the phase into one of the selected gates preserves the
  fault tolerance of a gadget with selected gates.
* `Magic133Det.FoldRound.isMeasRound`: a round with a transversal correction is a round of the
  measurement of the logical Clifford involution, with as many faults as the branch has.
-/

open Finset Matrix QCode

namespace Magic133Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla StabProtocol.Multi.ShorPrepared

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ]

/-! ### The phase of the correction in one of its gates -/

/-- The phase `φ^a` selected by the cat value `a`. -/
def selPhase (φ : ℂ) (a : ZMod 2) : ℂ := if a = 0 then 1 else φ

/-- The selected phase is not zero. -/
theorem selPhase_ne_zero {φ : ℂ} (hφ : φ ≠ 0) (a : ZMod 2) : selPhase φ a ≠ 0 := by
  unfold selPhase
  split_ifs
  exacts [one_ne_zero, hφ]

/-- **The selected gates `Γ i` with the phase `φ^a` in the gate of the qubit `i₀`.** -/
noncomputable def foldGate (i₀ : ι) (φ : ℂ) (Γ : ι → ZMod 2 → Op3 ι) (i : ι) (a : ZMod 2) :
    Op3 ι :=
  (if i = i₀ then selPhase φ a else 1) • Γ i a

/-- **A scalar moves between the location of the phase and the gate of the qubit `i₀`**: the
product of operators on the qubits of the output block is the product of the same operators, that
of `i₀` divided by `c`, with the scalar `c` at the location of the phase. -/
theorem prodML_fold {c : ℂ} (hc : c ≠ 0) (i₀ : ι) {R : ι → Op3 ι}
    (hR : ∀ i, R i ∈ corrLoc (Sum.inl i)) :
    prodML (CorrLoc ι) (Op3 ι) (Sum.elim (fun i => (if i = i₀ then c⁻¹ else 1) • R i)
      fun _ => c • 1) = prodML ι (Op3 ι) R := by
  have hmem : ∀ p : CorrLoc ι, (Sum.elim (fun i => (if i = i₀ then c⁻¹ else 1) • R i)
      (fun _ => c • 1) p : Op3 ι) ∈ corrLoc p := by
    rintro (i | u)
    · exact Submodule.smul_mem _ _ (hR i)
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have h := (prodML ι (Op3 ι)).map_smul_univ (fun i => if i = i₀ then c⁻¹ else 1) R
  simp only [RingHom.id_apply, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [prodML_sum_unit (pairwise_commute_of_mem_corrLoc hmem)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc,
    one_smul]

section Fold

variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)}
  {t : ℕ} {L : Type} [Fintype L] [DecidableEq L] {D : IdealDecoder C t L} {Ubar : Matrix L L ℂ}
  {Ls Vs Ws : Type} [AddCommGroup Vs] [Module ℂ Vs]
  [AddCommGroup Ws] [Module ℂ Ws]
  {B : Ws →ₗ[ℂ] Op3 ι →ₗ[ℂ] Matrix (∀ i, X i) (∀ i, X i) ℂ}
  {Ψs : MultilinearMap (RingHom.id ℂ) (fun _ : Ls => Vs) Ws} {Γs : Ls → ZMod 2 → Vs}
  {locS : Ls → Submodule ℂ Vs} {s₀ : ℕ} {Γc : CorrLoc ι → ZMod 2 → Op3 ι} {φ : ℂ}

/-- **The phase of the correction does not need a location of its own.** If a gadget whose
correction has one location for each qubit of the output block and one for the phase `φ^a` is a
fault-tolerant gadget with selected gates, so is the gadget with the phase in the gate of the
qubit `i₀`. -/
theorem isMuxFT_fold (hφ : φ ≠ 0) (hΓ : ∀ a, Γc (Sum.inr ()) a = selPhase φ a • 1)
    (h : MuxRound.IsMuxFT (r := 2) D Ubar B Ψs (prodML (CorrLoc ι) (Op3 ι)) Γs Γc locS corrLoc s₀)
    (i₀ : ι) :
    MuxRound.IsMuxFT (r := 2) D Ubar B Ψs (prodML ι (Op3 ι)) Γs
      (foldGate i₀ φ fun i => Γc (Sum.inl i)) locS (fun i => corrLoc (Sum.inl i)) s₀ := by
  have hmem : ∀ i a, foldGate i₀ φ (fun i => Γc (Sum.inl i)) i a ∈ corrLoc (Sum.inl i) :=
    fun i a => Submodule.smul_mem _ _ (h.mem_c (Sum.inl i) a)
  -- dividing the gate of `i₀` by the phase gives back the gate without the phase
  have hdiv : ∀ i a, (if i = i₀ then (selPhase φ a)⁻¹ else 1) •
      foldGate i₀ φ (fun i => Γc (Sum.inl i)) i a = Γc (Sum.inl i) a := by
    intro i a
    unfold foldGate
    split_ifs
    · rw [smul_smul, inv_mul_cancel₀ (selPhase_ne_zero hφ a), one_smul]
    · rw [one_smul, one_smul]
  refine ⟨h.mem_s, hmem, fun h0 => ?_,
    fun As Ac a Rs Rc hRs hRsA hRc hRcA => ?_⟩
  · obtain ⟨μ, hμ⟩ := h.clean h0
    refine ⟨μ, fun a => ?_⟩
    rw [← hμ a, ← prodML_fold (selPhase_ne_zero hφ a) i₀ fun i => hmem i a]
    refine congrArg (fun R => B (Ψs fun p => Γs p a) (prodML (CorrLoc ι) (Op3 ι) R) *
      D.enc.toMatrix) (funext fun p => ?_)
    rcases p with i | u
    · exact hdiv i a
    · exact (hΓ a).symm
  · have hRc' : ∀ i, Rc i ∈ corrLoc (Sum.inl i) := fun i => by
      by_cases hi : i ∈ Ac
      · exact hRcA i hi
      · rw [hRc i hi]
        exact hmem i a
    have hF := h.faultProp As (Ac.map Function.Embedding.inl) a Rs
      (Sum.elim (fun i => (if i = i₀ then (selPhase φ a)⁻¹ else 1) • Rc i)
        fun _ => selPhase φ a • 1) hRs hRsA (fun p hp => ?_) (fun p hp => ?_)
    · rwa [prodML_fold (selPhase_ne_zero hφ a) i₀ hRc', Finset.card_map] at hF
    · rcases p with i | u
      · have hi : i ∉ Ac := fun hi => hp (Finset.mem_map_of_mem _ hi)
        rw [Sum.elim_inl, hRc i hi]
        exact hdiv i a
      · exact (hΓ a).symm
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hp
      exact Submodule.smul_mem _ _ (hRcA i hi)

end Fold

/-! ### One round -/

namespace TeleData

variable [Nonempty ι] {S : StabCode ι} {t : ℕ} (d : TeleData S lam κ t)

/-- **The transversal selected correction** of the round with record `b` of the spare pair and
Bell record `(mx | mz)`: at each qubit of the output block a one-qubit gate selected by the cat
value, the phase of the round being in the gate of one of them. -/
noncomputable def fcorr (rd : ResetData S d.Ubar) (b : Fin 2 × ι → F2) (mx mz : ι → F2) :
    ι → ZMod 2 → Op3 ι :=
  foldGate (Classical.arbitrary ι) (d.corrPhase mx mz * (rd.θ b)⁻¹)
    fun i => d.rcorr rd b mx mz (Sum.inl i)

/-- **The teleported gadget with a transversal selected correction is fault-tolerant**: with
ancilla pairs within `s₀` and `s₁` Pauli errors of the ideal ones and faults of the body on `Φ`,
the selection and the correction form a gadget with selected gates for the measured operator. -/
theorem isMuxFT_fcorr (rd : ResetData S d.Ubar) {Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ} {s₀ s₁ : ℕ}
    (hΓ₀ : Γ₀ ∈ nearSpace (bellState S) s₀) (hΓ₁ : Γ₁ ∈ nearSpace (cliffordAncState S d.Ubar) s₁)
    (b : Fin 2 × ι → F2) (mx mz : ι → F2) {Φ : Finset (TeleLoc ι)} {Nb : TeleLoc ι → Op3 ι}
    (hNb : IsBodyFault Φ Nb) :
    MuxRound.IsMuxFT (r := 2) d.dec d.UL (teleBil mx mz Nb)
      ((selLin Γ₀ Γ₁ b).compMultilinearMap (rselML ι)) (prodML ι (Op3 ι))
      (rselGate rd.W) (d.fcorr rd b mx mz) rselLoc (fun i => corrLoc (Sum.inl i))
      (s₀ + s₁ + Φ.card) := by
  have h1 : d.corrPhase mx mz ≠ 0 := fun h => by
    simpa [h] using (d.corrPhase_spec mx mz).1
  have h2 : rd.θ b ≠ 0 := fun h => by simpa [h] using rd.hθ b
  refine isMuxFT_fold (mul_ne_zero h1 (inv_ne_zero h2)) (fun a => ?_)
    (d.isMuxFT_reset rd hΓ₀ hΓ₁ b mx mz hNb) (Classical.arbitrary ι)
  change (if a = 0 then (1 : Op3 ι) else (d.corrPhase mx mz * (rd.θ b)⁻¹) • 1) = _
  unfold selPhase
  split_ifs
  exacts [(one_smul _ _).symm, rfl]

end TeleData

variable [Nonempty ι]

/-- One less than the number of cat qubits of a round: one for each swap and for each one-qubit
gate of the selection, and one for each qubit of the output block. -/
def catSize (ι : Type) [Fintype ι] : ℕ := Fintype.card (RSelLoc ι ⊕ ι) - 1

/-- The place of the cat qubits of a round: each controls the gate of one location. -/
noncomputable def catPlace (ι : Type) [Fintype ι] [Nonempty ι] :
    Fin (catSize ι + 1) ≃ RSelLoc ι ⊕ ι :=
  (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin _).symm

/-- **A branch of one round of the teleported measurement with a transversal correction**: the
Kraus branches of the Shor preparations of the two ancilla pairs with verified cat states
(Theorem 13.1), the record of the spare pair, the Bell record, the faults of the body of the
teleportation, the branch of the verified cat state, the faulty selected locations with their
operators, and the readout of the cat qubits. -/
structure FoldRound {S : StabCode ι} {t : ℕ} (d : TeleData S lam κ t)
    (rd : ResetData S d.Ubar) where
  /-- The branch of the preparation of the encoded Bell pair. -/
  p₀ : VerAncBranch (bellState S) t
  /-- The branch of the preparation of the ancilla of the measured operator. -/
  p₁ : VerAncBranch (cliffordAncState S d.Ubar) t
  /-- The record of the spare pair. -/
  b : Fin 2 × ι → F2
  /-- The record of the Bell measurement. -/
  mx : ι → F2
  /-- The record of the Bell measurement. -/
  mz : ι → F2
  /-- The fault path of the body of the teleportation. -/
  Φ : Finset (TeleLoc ι)
  /-- The operators of the body of the teleportation. -/
  Nb : TeleLoc ι → Op3 ι
  /-- The operators of the body are faults on the fault path. -/
  hNb : IsBodyFault Φ Nb
  /-- The branch of the verified cat state. -/
  cat : QuditVerifiedCat.QVerCat 2 (catSize ι)
  /-- The faulty selected locations. -/
  T : Finset (RSelLoc ι ⊕ ι)
  /-- The operators of the selection locations, by the values of the cat qubit. -/
  Λs : RSelLoc ι → ZMod 2 → ZMod 2 → Op4 ι
  /-- The operators of the correction locations, by the values of the cat qubit. -/
  Λc : ι → ZMod 2 → ZMod 2 → Op3 ι
  /-- A fault-free selection location carries its selected gate. -/
  hΛs : ∀ p, Sum.inl p ∉ T → MuxRound.IsCleanAt (rselGate rd.W p) (Λs p)
  /-- A faulty selection location carries operators of the location. -/
  hΛsT : ∀ p, Sum.inl p ∈ T → ∀ x y, Λs p x y ∈ rselLoc p
  /-- A fault-free correction location carries its selected gate. -/
  hΛc : ∀ i, Sum.inr i ∉ T → MuxRound.IsCleanAt (d.fcorr rd b mx mz i) (Λc i)
  /-- A faulty correction location carries operators on its qubit of the output block. -/
  hΛcT : ∀ i, Sum.inr i ∈ T → ∀ x y, Λc i x y ∈ corrLoc (Sum.inl i)
  /-- The readout of the cat qubits. -/
  m : RSelLoc ι ⊕ ι → ZMod 2

namespace FoldRound

variable {S : StabCode ι} {t : ℕ} {d : TeleData S lam κ t} {rd : ResetData S d.Ubar}

/-- The Kraus operator of the round, the cat state being verified by `t` rounds of checks. -/
noncomputable def op (b : FoldRound d rd) : Matrix (ι → F2) (ι → F2) ℂ :=
  MuxRound.round₂ (teleBil b.mx b.mz b.Nb)
    ((selLin b.p₀.2.op b.p₁.2.op b.b).compMultilinearMap (rselML ι)) (prodML ι (Op3 ι))
    b.Λs b.Λc (QuditVerifiedCat.reindex (catPlace ι) (b.cat.state t)) b.m

/-- The reported value: the parity of the readout of the cat qubits. -/
def outcome (b : FoldRound d rd) : ZMod 2 := ∑ p, b.m p

/-- The faults of the round: those of the two ancilla preparations, of the body of the
teleportation, of the cat state, and the faulty selected locations. -/
noncomputable def faults (b : FoldRound d rd) : ℕ :=
  b.p₀.faults + b.p₁.faults + b.Φ.card + b.cat.faults t + b.T.card

/-- **A round of the teleported measurement with a transversal correction is a round of the
measurement of the logical Clifford involution** (Lemma 13.5), for every stabilizer code, with as
many faults as the branch has. -/
theorem isMeasRound (hpow : d.UL ^ 2 = 1) (b : FoldRound d rd) :
    d.dec.IsMeasRound d.UL b.faults b.outcome b.op := by
  by_cases h : b.p₀.faults ≤ t ∧ b.p₁.faults ≤ t
  · have hζ := cliffordAncState_encodedGate_ne_zero d.F d.z
      (d.C : Matrix.unitaryGroup (lam → F2) ℂ).property
    have hΓ₀ := verShorPrep_op_mem_nearSpace (bellState_ne_zero S)
      (isStateHat_stateStab_bellState S) b.p₀.1 b.p₀.2 h.1
    have hΓ₁ := verShorPrep_op_mem_nearSpace hζ (isStateHat_stateStab_cliffordAncState
      (implementsAction_encodedGate d.F d.z d.C) hζ) b.p₁.1 b.p₁.2 h.2
    exact (d.isMuxFT_fcorr rd hΓ₀ hΓ₁ b.b b.mx b.mz b.hNb).round₂_isMeasRound hpow b.m
      (QuditVerifiedCat.reindex_mem_filterSpace (catPlace ι) (b.cat.mem_filterSpace t)) b.hΛs
      b.hΛsT b.hΛc b.hΛcT
  · refine ⟨fun w hw => ?_, fun hs => ?_⟩ <;> simp only [faults] at * <;> omega

end FoldRound

end Magic133Det
