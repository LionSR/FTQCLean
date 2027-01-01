/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Hadamard.ThreeRoundTransfer
import FTQCLean.FT.Threshold.Steane.Syndrome.ThreeRoundTranscript

/-!
# Adjacent three-round Steane Hadamard rectangles

In physical order the branch is EC, H, EC, H, EC. Only one transcript belongs
to the middle EC. A truncated predecessor retains its syndrome error before an
arbitrary continuation; it does not run the middle EC or insert an ideal decoder.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.HadamardRect

namespace Steane713.Syndrome.Layout.ThreeRound.Hadamard

/-- A clean middle EC exactly removes the preceding fault on each branch. Its
amplitude may depend on the left and middle transcripts and the fault operator. -/
theorem clean_shared_factor (p : Arm) (l m : Transcript) :
    ∃ k : ℂ, ∀ ψ ∈ code.codeSpace, m.branch .ideal (p.prefix l ψ) = k • (H *ᵥ ψ) := by
  let L := (m.branch .ideal).comp (p.prefix l)
  change ∃ k : ℂ, ∀ ψ ∈ code.codeSpace, L ψ = k • _
  apply uniform_scalar L
  intro ψ hψ
  change m.branch .ideal (p.prefix l ψ) ∈ _
  exact m.corrects (hadamard_encoded hψ) (p.prefix_clean l hψ)

/-- One physical shared EC, independently of how many complete rectangles refer to it. -/
noncomputable def adjacent (left : Arm) (middle : Circuit) (right : Arm)
    (l m r : Transcript) : Ket →ₗ[ℂ] Ket := (right.suffix r).comp ((m.branch middle).comp
      (left.prefix l))

/-- With the shared block ideal, one separate fault may occur on each outer arm.
The left and right coefficients retain the amplitudes of all three transcripts. -/
theorem separate_replacement (p s : Arm) (l m r : Transcript) :
    ∃ k : ℂ, ∃ a : Shift → ℂ, ∀ ψ ∈ code.codeSpace,
      adjacent p .ideal s l m r ψ = k • ∑ e, a e • act e.pauli (H *ᵥ (H *ᵥ ψ)) := by
  obtain ⟨k,hk⟩ := clean_shared_factor p l m
  obtain ⟨a,ha⟩ := common_error (s.suffix r) (fun _ hψ => s.suffix_clean r hψ)
  refine ⟨k,a,fun ψ hψ => ?_⟩
  rw [adjacent, LinearMap.comp_apply, LinearMap.comp_apply, hk ψ hψ, map_smul,
    ha _ (hadamard_encoded hψ)]

/-- If the unique shared fault is the fault of both good full rectangles, the
outer arms are ideal. Even on arbitrary input, the first ideal boundary selects
a definite logical component. The last boundary clears the one-site damage. -/
theorem shared_replacement (c : Circuit) (l m r : Transcript) :
    ∃ k : ℂ, ∀ d : Ket,
      adjacent (.ec .ideal) c (.ec .ideal) l m r d =
        l.amplitude • k • (H *ᵥ (H *ᵥ (sectorCoordinates d (sector l.first)).val)) := by
  let L := ((Arm.ec .ideal).suffix r).comp (m.branch c)
  have line (v : Ket) (hv : v ∈ code.codeSpace) : L v ∈ ℂ ∙ (H *ᵥ v) := by
    change r.branch .ideal (H *ᵥ m.branch c v) ∈ _
    exact r.corrects (hadamard_encoded hv) (hadamard_preserves_errors (m.clean c hv))
  obtain ⟨k,hk⟩ := uniform_scalar L line
  refine ⟨k,fun d => ?_⟩
  change L (H *ᵥ l.branch .ideal d) = _
  rw [l.ideal_sector, Matrix.mulVec_smul, map_smul,
    hk _ (hadamard_encoded (sectorCoordinates d _).property)]

/-- The two disjoint outer arms share the same types of physical fault site. The
chronological order is EC then H on the left, H then EC on the right. -/
abbrev ArmSite := Address ⊕ Wire
abbrev RightSite := Address ⊕ ArmSite
abbrev PairSite := ArmSite ⊕ RightSite

def ArmSite.Error : ArmSite → Type
  | .inl i => i.2.2.Error
  | .inr _ => Matrix F2 F2 ℂ

def ArmSite.fault : (i : ArmSite) → i.Error → Arm
  | .inl i, F => .ec (.fault i.1 i.2.1 i.2.2 F)
  | .inr j, F => .gate (.fault j F)

def RightSite.Error : RightSite → Type
  | .inl i => i.2.2.Error
  | .inr j => j.Error

def RightSite.fault : (i : RightSite) → i.Error → Fault
  | .inl i, F => .leading (.fault i.1 i.2.1 i.2.2 F)
  | .inr j, F => .remaining (j.fault F)

/-- The residual operator of a truncated good predecessor can be passed through
any linear continuation, including a bad successor. Its coefficients are fixed
before the continuation and before a logical input is chosen. -/
theorem truncate_before {V : Type*} [AddCommGroup V] [Module ℂ V] (p : Arm) (l : Transcript) :
    ∃ a : Shift → ℂ, ∀ (next : Ket →ₗ[ℂ] V) ψ, ψ ∈ code.codeSpace →
      next (p.prefix l ψ) = ∑ e, a e • next (act e.pauli (H *ᵥ ψ)) := by
  obtain ⟨a,ha⟩ := common_error (p.prefix l) (fun _ hψ => p.prefix_clean l hψ)
  refine ⟨a,fun next ψ hψ => ?_⟩
  rw [ha ψ hψ, map_sum]
  simp only [map_smul]

/-- The right rectangle can carry a fault in its leading shared EC. This identity
passes the whole residual error into that branch and never assumes the right
rectangle corrects a simultaneous incoming and internal fault. -/
theorem replace_adjacent (i : ArmSite) (F : i.Error) (l : Transcript) :
    ∃ a : Shift → ℂ, ∀ (j : RightSite) (G : j.Error) (m r : Transcript) ψ,
      ψ ∈ code.codeSpace →
      (j.fault G).full m r ((i.fault F).prefix l ψ) =
        ∑ e, a e • (j.fault G).full m r (act e.pauli (H *ᵥ ψ)) := by
  obtain ⟨a,ha⟩ := truncate_before (V := Ket) (i.fault F) l
  exact ⟨a,fun j G m r => ha ((j.fault G).full m r)⟩

/-- A joint physical fault at a fixed address gives logical-state-independent
environment matrices in the truncated replacement. Input amplitudes may be entangled. -/
theorem truncate_environment {I O : Type*} [Fintype I] (i : ArmSite)
    (F : O → I → i.Error) (l : Transcript) :
    ∃ A : Shift → Matrix O I ℂ, ∀ (o : O) (v : I → Ket), (∀ t, v t ∈ code.codeSpace) →
      (∑ t, (i.fault (F o t)).prefix l (v t)) = ∑ e, ∑ t, A e o t • act e.pauli (H *ᵥ v t) := by
  choose a ha using fun o t => common_error ((i.fault (F o t)).prefix l)
    (fun _ hv => (i.fault (F o t)).prefix_clean l hv)
  refine ⟨fun e o t => a o t e,fun o v hv => ?_⟩
  simp_rw [ha o _ _ (hv _)]
  exact Finset.sum_comm


/-- Expanding the two QICLean Kraus gate paths gives the fixed physical run, with
the shared three-round EC called exactly once. There is no summed middle record. -/
theorem adjacent_kraus (p s : Arm) (c : Circuit) (l m r : Transcript)
    (i : p.gateAt.circuit.Index) (j : s.gateAt.circuit.Index) (d : Ket) :
    adjacent p c s l m r d = s.correction.run r.first r.middle r.last
      (s.gateAt.circuit.kraus QuantumCircuit.KrausGate.ev j *ᵥ
        c.run m.first m.middle m.last (p.gateAt.circuit.kraus QuantumCircuit.KrausGate.ev i *ᵥ
          p.correction.run l.first l.middle l.last d)) := by
  rw [s.gateAt.kraus_eq, p.gateAt.kraus_eq, ← l.branch_apply, ← m.branch_apply, ← r.branch_apply]
  rfl

def zeroTranscript : Transcript := ⟨zeroLog, zeroLog, zeroLog⟩

private theorem quiet_branch : ∃ a : ℂ, a ≠ 0 ∧ ∀ ψ ∈ code.codeSpace,
    zeroTranscript.branch .ideal ψ = a • ψ := by
  have h0 : representative (sector zeroLog) = 1 := by decide
  have hn : scalar zeroLog ≠ 0 := by
    simp [scalar, RoundFault.coeff, RoundFault.phaseEvent, RoundFault.bitEvent, Event.coeff,
      Event.spectator, idealBranch_eq, zeroLog, Record.spare, amplitude, Log.selected,
      Record.used, zeroKet_apply, scale_ne_zero]
  refine ⟨zeroTranscript.amplitude, ?_, fun ψ hψ => ?_⟩
  · simpa [Transcript.amplitude, zeroTranscript] using mul_ne_zero (mul_ne_zero hn hn) hn
  · have coord : sectorCoordinates ψ = Pi.single (sector zeroLog) ⟨ψ,hψ⟩ := by
      apply sectorCoordinates.symm.injective
      change assemble (sectorCoordinates _) = assemble _
      rw [assemble_coordinates, assemble_single, h0, act, map_one, Matrix.one_mulVec]
    rw [zeroTranscript.ideal_sector, coord]
    simp only [zeroTranscript, Pi.single_eq_same]

/-- A concrete X during the shared first phase-factory wait changes the reports.
The fallback branch survives; its single amplitude multiplies the two all-zero outer
boundary amplitudes and the pair implements the two logical Hadamards. -/
theorem shared_flip_transcript :
    ∃ (m : Transcript) (k : ℂ), sector m.first ≠ sector m.middle ∧ k ≠ 0 ∧
      ∀ ψ ∈ code.codeSpace,
        adjacent (.ec .ideal) (.fault .first .phase (.factoryWait 0 0) Universality.pauliX)
          (.ec .ideal) zeroTranscript m zeroTranscript ψ = k • (H *ᵥ (H *ᵥ ψ)) := by
  obtain ⟨a,ha,outer⟩ := quiet_branch
  obtain ⟨x,y,z,b,hm,_,hb,mid⟩ := differing_early_flip
  let m : Transcript := ⟨x,y,z⟩
  let c := Circuit.fault .first .phase (.factoryWait 0 0) Universality.pauliX
  refine ⟨m,a*(b*a),hm,mul_ne_zero ha (mul_ne_zero hb ha),fun ψ hψ => ?_⟩
  have hmψ : m.branch c (H *ᵥ ψ) = b • (H *ᵥ ψ) :=
    (m.branch_apply c _).trans (mid _ (hadamard_encoded hψ))
  change zeroTranscript.branch .ideal (H *ᵥ m.branch c (H *ᵥ zeroTranscript.branch .ideal ψ)) = _
  rw [outer ψ hψ, Matrix.mulVec_smul, map_smul, hmψ, Matrix.mulVec_smul, Matrix.mulVec_smul,
    map_smul, map_smul, outer _ (hadamard_encoded (hadamard_encoded hψ)), smul_smul, smul_smul]
  rw [mul_assoc]

end Steane713.Syndrome.Layout.ThreeRound.Hadamard
