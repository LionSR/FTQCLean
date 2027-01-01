/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Adaptive.MidAdaptiveBorn
import FTQCLean.FT.AlgorithmicFT.Adaptive.LabelledNoSignal

/-!
# No-signalling of the ideal outcomes of adaptive surface-code circuits

Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with feed-forward. The Born-rule law of the first
`n + 1` ideal outcomes of the circuit of branch `h` of an adaptive surface-code program
(`AFT.SurfaceMidProgram`) depends only on the outcomes of `h` before stage `n`
(`AFT.SurfaceMidProgram.idealPrefixCausal`). This discharges the hypothesis `IdealPrefixCausal`
of `AFT.SurfaceMidProgram.tvDist_born_le`.

Let `D` be the measurement time of outcome `n`. Two branches that agree before stage `n` have the
same layers up to time `D` (`AFT.SurfaceMidProgram.causal`), so their circuits agree up to the
end of time step `D`. The rest of either circuit is split by the qubits `A` of the blocks
measured by time `D` (`AFT.LOp.GoodOp`): its layers act on blocks alive after `D`, its check
measurements are supported in one block, and its final measurements are single-qubit. The first
`n + 1` ideal outcomes read only the final measurements of blocks in `A`. By no-signalling
(`AFT.LOp.eff_eq_eff_qpart`) the effect of the rest is that of its measurements on `A`, which
are the same in both branches.

## Main results

* `AFT.SurfaceMidProgram.idealPrefixCausal`: **no-signalling of the ideal outcomes**.
* `AFT.SurfaceMidProgram.tvDist_born_le_adaptive`: **SI Theorem 10 with feed-forward for the
  Born-rule laws of adaptive surface-code circuits**, without the no-signalling hypothesis.

**Scope restriction (deferred idle measurement, noise model):** the remaining restrictions of
`AFT.SurfaceMidProgram.tvDist_born_le`: single-qubit faults between layers, pivot readout errors
and ideal syndrome extraction. See `docs/paper-gaps/zhou24_aft_adaptivity.tex` and
`docs/paper-gaps/zhou24_aft_frame_model.tex`.
-/

open Finset Matrix
open ComposableFT (tvDist)

namespace AFT

namespace LOp

variable {ι Mech Lbl : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Lbl]

/-- Fault locations do not change the effect. -/
theorem eff_keepFaults (Pr : Mech → Prop) [DecidablePred Pr] (X : List (LOp ι Mech Lbl))
    (Φ : (Lbl → F2) → Matrix (ι → F2) (ι → F2) ℂ) : eff (keepFaults Pr X) Φ = eff X Φ := by
  induction X generalizing Φ with
  | nil => rfl
  | cons op X ih =>
    cases op with
    | gate g => simp only [keepFaults, eff, ih]
    | meas ℓ P => simp only [keepFaults, eff, ih]
    | fault μ E => by_cases h : Pr μ <;> simp [keepFaults, eff, h, ih]

omit [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] in
theorem qpart_flatMap {α : Type*} (A : ι → Prop) (l : List α) (f : α → List (LOp ι Mech Lbl)) :
    qpart A (l.flatMap f) = l.flatMap fun a => qpart A (f a) := by
  have happ : ∀ X Y : List (LOp ι Mech Lbl), qpart A (X ++ Y) = qpart A X ++ qpart A Y := by
    intro X Y
    induction X with
    | nil => rfl
    | cons op X ih =>
      cases op with
      | gate _ => exact ih
      | meas ℓ P => simp only [List.cons_append, qpart]; split_ifs <;> simp [ih]
      | fault _ _ => exact ih
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, happ, ih]

omit [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] in
theorem qpart_gates (A : ι → Prop) (gs : List (CliffordGate ι)) :
    qpart A (gates gs : List (LOp ι Mech Lbl)) = [] := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact ih

end LOp

/-- The qubits a gate acts on lie in `S`. -/
def GateOn {ι : Type*} (S : ι → Prop) : CliffordGate ι → Prop
  | .H j => S j
  | .S j => S j
  | .CNOT c t _ => S c ∧ S t
  | .CZ a b _ => S a ∧ S b
  | .pauli _ => False

/-- A gate acting on the qubits `S` fixes the Pauli operators vanishing on `S`. -/
theorem GateOn.apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Prop} {g : CliffordGate ι}
    (hg : GateOn S g) {R : Pauli ι} (hR : ∀ j, S j → R.x j = 0 ∧ R.z j = 0) :
    g.toPauliAut R = R := by
  cases g with
  | H j => exact PauliAut.hadamard_apply_of_eq_zero j (hR j hg).1 (hR j hg).2
  | S j => exact PauliAut.phaseGate_apply_of_eq_zero j (hR j hg).1
  | CNOT c t h => exact PauliAut.cnot_apply_of_eq_zero c t h (hR c hg.1).1 (hR t hg.2).2
  | CZ a b h => exact PauliAut.cz_apply_of_eq_zero a b h (hR a hg.1).1 (hR b hg.2).1
  | pauli Q => exact hg.elim

theorem gateOn_of_mem_cnotGates {ι : Type*} [DecidableEq ι] {S : ι → Prop} {l : List (ι × ι)}
    (hl : ∀ a ∈ l, S a.1 ∧ S a.2) {g : CliffordGate ι} (hg : g ∈ LOp.cnotGates l) :
    GateOn S g := by
  obtain ⟨a, ha, hg⟩ := List.mem_flatMap.1 hg
  split_ifs at hg with h
  · rw [List.mem_singleton.1 hg]
    exact hl a ha
  · simp at hg

namespace FoldCode

variable {ι κ Lg : Type*} [Fintype ι] [DecidableEq ι] (Q : FoldCode ι κ Lg) {B : ℕ}

/-- **The gates of a layer act on its blocks.** (2406.17653, transversal and surface-code
realizations) -/
theorem gateOn_of_mem_layerGates (L : JLayer B) {g : CliffordGate (Fin B × ι)}
    (hg : g ∈ Q.layerGates L) : GateOn (fun p => p.1 ∈ L.blocks) g := by
  cases L with
  | cnot c t hct =>
    refine gateOn_of_mem_cnotGates (fun (a : (Fin B × ι) × (Fin B × ι)) ha => ?_) hg
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
    simp [JLayer.blocks]
  | foldH b =>
    have hsw : ∀ a ∈ Q.swapPairs b ++ Q.swapPairsRev b, a.1.1 = b ∧ a.2.1 = b := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha <;>
        · obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
          exact ⟨rfl, rfl⟩
    have hb : ∀ a ∈ Q.swapPairs b ++ Q.swapPairsRev b,
        (fun p : Fin B × ι => p.1 ∈ (JLayer.foldH b).blocks) a.1 ∧
          (fun p : Fin B × ι => p.1 ∈ (JLayer.foldH b).blocks) a.2 := fun a ha => by
      simp [JLayer.blocks, (hsw a ha).1, (hsw a ha).2]
    unfold layerGates foldHGates swapGates at hg
    simp only [List.mem_append, or_assoc] at hg
    rcases hg with h | h | h | h
    · unfold LOp.hadGates at h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
      simp [GateOn, JLayer.blocks]
    · exact gateOn_of_mem_cnotGates (fun a ha => hb a (List.mem_append_left _ ha)) h
    · exact gateOn_of_mem_cnotGates (fun a ha => hb a (List.mem_append_right _ ha)) h
    · exact gateOn_of_mem_cnotGates (fun a ha => hb a (List.mem_append_left _ ha)) h
  | foldS b =>
    simp only [layerGates, foldSGatesB, List.mem_append, List.mem_map] at hg
    rcases hg with ((⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩
    · simp [GateOn, JLayer.blocks]
    · simp [GateOn, JLayer.blocks]
    · simp [GateOn, JLayer.blocks]
    · unfold pairGate
      split_ifs <;> simp [GateOn, JLayer.blocks]

end FoldCode

namespace JointCircuit

variable {B : ℕ} {ι κ Lg : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Lg] [DecidableEq Lg] (C : JointCircuit B ι κ Lg)

omit [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
theorem qpart_layerOps (A : Fin B × ι → Prop) (n : ℕ) : LOp.qpart A (C.layerOps n) = [] := by
  unfold layerOps
  split_ifs
  · exact LOp.qpart_gates A _
  · rfl

omit [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] in
/-- The circuit cut after time step `D`. (2406.17653 SI Theorem 10, feed-forward) -/
theorem ops_split {D : ℕ} (hD : D ≤ C.T) :
    C.ops = (C.prep ++ C.stages 0 (D + 1)) ++
      (C.stages (D + 1) (C.T - D) ++ C.slot (C.T + 1) ++ C.final) := by
  have h : C.T + 1 = (D + 1) + (C.T - D) := by omega
  rw [ops, stages, stages, stages, h, ← List.range'_append_1, List.flatMap_append, ← h]
  simp only [Nat.zero_add, List.append_assoc]

omit [Fintype Lg] [DecidableEq Lg] in
theorem Lifetimes.eff_ops (lt : C.Lifetimes) (Φ : (C.Lbl → F2) → Matrix (Fin B × ι → F2) _ ℂ) :
    LOp.eff lt.ops Φ = LOp.eff C.ops Φ := by
  rw [Lifetimes.ops]
  exact LOp.eff_keepFaults _ _ _

end JointCircuit

namespace SurfaceMidProgram

open Adaptive LOp

variable {m B N : ℕ} (P : SurfaceMidProgram m B N)

/-- The ideal logical outcomes read off a labelled record. (2406.17653 SI Theorem 10) -/
noncomputable def readout (f : (P.circ 0).Lbl → F2) (i : Fin N) : F2 :=
  (P.lifetimes 0).schedule.outLinAt P.T ((P.circ 0).rho f) (P.program.sel i)

theorem idealOut_eq (h : Fin N → F2) (v : Fin (FOp.nMeas (P.phys h)) → F2) :
    P.idealOut h v = P.readout (LOp.push (P.lifetimes h).ops v) := by
  funext i
  rw [idealOut, ← mulVec_mulVec, JointCircuit.Lifetimes.recMat_mulVec,
    JointCircuit.Lifetimes.outMat_mulVec]
  rfl

/-- Outcome `i` reads only the final measurements of its block. -/
theorem readout_congr {f f' : (P.circ 0).Lbl → F2} (i : Fin N)
    (H : ∀ q, f (Sum.inr ((P.sel i).1, q)) = f' (Sum.inr ((P.sel i).1, q))) :
    P.readout f i = P.readout f' i := by
  change (if _ then ∑ q, _ * (P.circ 0).rho f (.inr (P.sel i, q)) else 0) =
    (if _ then ∑ q, _ * (P.circ 0).rho f' (.inr (P.sel i, q)) else 0)
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  change (if (P.sel i).2 then _ else _) = (if (P.sel i).2 then _ else _)
  split_ifs
  · exact H _
  · exact H _

/-- The labels read by the outcomes measured by time `D`: the final measurements of the blocks
measured by time `D`. -/
def lbls (D : ℕ) : Set ((P.circ 0).Lbl) :=
  {ℓ | Sum.elim (fun _ => False) (fun p => P.death p.1 ≤ D) ℓ}

/-- The qubits of the blocks measured by time `D`. -/
def qubits (D : ℕ) : Fin B × SurfaceQubit m → Prop := fun p => P.death p.1 ≤ D

theorem goodOp_meas {D : ℕ} {ℓ : (P.circ 0).Lbl} {R : Pauli (Fin B × SurfaceQubit m)}
    (hH : R.IsHermitian) (b : Fin B) (hR : ∀ p : Fin B × SurfaceQubit m, p.1 ≠ b →
      R.x p = 0 ∧ R.z p = 0) (hℓ : ℓ ∈ P.lbls D → P.death b ≤ D) :
    GoodOp (Mech := (P.circ 0).Mech) (P.qubits D) (P.lbls D) (.meas ℓ R) := by
  refine ⟨hH, ?_⟩
  by_cases hb : P.death b ≤ D
  · exact Or.inl fun p hp => hR p fun e => hp (by change P.death p.1 ≤ D; rw [e]; exact hb)
  · refine Or.inr ⟨fun h => hb (hℓ h), fun p hp => hR p fun e => ?_⟩
    have hp' : ¬¬P.death p.1 ≤ D := hp
    rw [e] at hp'
    exact hp' hb

/-- **The circuit after time step `D` is split by the blocks measured by time `D`.**
(2406.17653 SI Theorem 10, feed-forward) -/
theorem goodOp_tail (h : Fin N → F2) (D : ℕ) :
    ∀ op ∈ (P.circ h).stages (D + 1) (P.T - D) ++ (P.circ h).slot (P.T + 1) ++
      (P.circ h).final, GoodOp (P.qubits D) (P.lbls D) op := by
  have hblk : ∀ (b : Fin B) (w : SurfaceQubit m → F2) (p : Fin B × SurfaceQubit m), p.1 ≠ b →
      blockVec b w p = 0 := fun b w p hp => by simp [blockVec, hp]
  have hfaults : ∀ {α : Type} (L : List α) (g : α → (P.circ h).Mech × Pauli _),
      ∀ op ∈ (LOp.faults L g : List (P.circ h).JOp), GoodOp (P.qubits D) (P.lbls D) op :=
    fun L g op hop => by
      obtain ⟨a, -, rfl⟩ := LOp.mem_faults hop
      trivial
  have hslot : ∀ t, ∀ op ∈ (P.circ h).slot t, GoodOp (P.qubits D) (P.lbls D) op := by
    intro t op hop
    unfold JointCircuit.slot at hop
    split_ifs at hop
    · rcases List.mem_append.1 hop with hop | hop
      · exact hfaults _ _ op hop
      · exact hfaults _ _ op hop
    · simp at hop
  intro op hop
  rcases List.mem_append.1 hop with hop | hop
  · rcases List.mem_append.1 hop with hop | hop
    · obtain ⟨t, ht, hop⟩ := List.mem_flatMap.1 hop
      have ht : D + 1 ≤ t := (List.mem_range'_1.1 ht).1
      simp only [JointCircuit.stage, List.mem_append] at hop
      rcases hop with ((hop | hop) | hop) | hop
      · exact hslot t op hop
      · unfold JointCircuit.zRound at hop
        split_ifs at hop
        · obtain ⟨a, -, rfl | rfl⟩ := LOp.mem_trips hop
          · trivial
          · exact P.goodOp_meas (LOp.Pauli.isHermitian_ofZ _) a.1 (fun p hp => ⟨rfl, hblk _ _ p hp⟩)
              fun hℓ => hℓ.elim
        · simp at hop
      · unfold JointCircuit.xRound at hop
        split_ifs at hop
        · obtain ⟨a, -, rfl | rfl⟩ := LOp.mem_trips hop
          · trivial
          · exact P.goodOp_meas (LOp.isHermitian_ofX _) a.1 (fun p hp => ⟨hblk _ _ p hp, rfl⟩)
              fun hℓ => hℓ.elim
        · simp at hop
      · unfold JointCircuit.layerOps at hop
        split_ifs at hop with htT
        · obtain ⟨g, hg, rfl⟩ := LOp.mem_gates hop
          have hon := (surfaceFoldCode m).gateOn_of_mem_layerGates _ hg
          intro R hR
          refine hon.apply_eq fun p hp => hR p fun hA => ?_
          have := (P.live h ⟨t, htT⟩ p.1 hp).2
          change t < P.death p.1 at this
          exact absurd hA (by unfold qubits; omega)
        · simp at hop
    · exact hslot _ op hop
  · obtain ⟨p, -, rfl⟩ := LOp.mem_meass hop
    have hH : (if (P.circ h).xMeasBlk p.1 then GenPauli.X p else GenPauli.Z p :
        Pauli (Fin B × SurfaceQubit m)).IsHermitian := by
      split_ifs
      · exact LOp.isHermitian_ofX _
      · exact LOp.Pauli.isHermitian_ofZ _
    refine P.goodOp_meas hH p.1 (fun p' hp' => ?_) fun hℓ => hℓ
    have hne : p' ≠ p := fun e => hp' (e ▸ rfl)
    split_ifs <;> simp [hne]

/-- Two branches agreeing before stage `n` have the same layers up to the measurement time of
outcome `n`. (2406.17653 SI Theorem 10, feed-forward) -/
theorem layer_eq {n : ℕ} (hn : n < N) {h h' : Fin N → F2} (hp : PrefixEq n h h') (t : Fin P.T)
    (ht : (t : ℕ) ≤ P.death (P.sel ⟨n, hn⟩).1) : P.layer h t = P.layer h' t := by
  refine P.causal h h' t fun i hi => hp i ?_
  by_contra hi'
  have := P.death_mono (show (⟨n, hn⟩ : Fin N) ≤ i from not_lt.1 hi')
  simp only at this
  omega

/-- **The effects of the circuits of two branches agreeing before stage `n` agree** on functions
of the outcomes of the blocks measured by the measurement time of outcome `n`. -/
theorem eff_circ_eq {n : ℕ} (hn : n < N) {h h' : Fin N → F2} (hp : PrefixEq n h h')
    (G : ((P.circ 0).Lbl → F2) → ℝ)
    (hG : ∀ f f', (∀ ℓ ∈ P.lbls (P.death (P.sel ⟨n, hn⟩).1), f ℓ = f' ℓ) → G f = G f') :
    eff (P.circ h).ops (fun f => (G f : ℂ) • (1 : Matrix _ _ ℂ)) =
      eff (P.circ h').ops (fun f => (G f : ℂ) • (1 : Matrix _ _ ℂ)) := by
  set D := P.death (P.sel ⟨n, hn⟩).1 with hD
  have hDT : D ≤ P.T := P.death_le _
  have hA : (P.circ h).prep ++ (P.circ h).stages 0 (D + 1) =
      (P.circ h').prep ++ (P.circ h').stages 0 (D + 1) := by
    congr 1
    refine List.flatMap_congr fun t ht => ?_
    have ht : t ≤ D := by have := (List.mem_range'_1.1 ht).2; omega
    simp only [JointCircuit.stage]
    congr 1
    unfold JointCircuit.layerOps
    split_ifs with h1 h2 h2
    · change LOp.gates ((surfaceFoldCode m).layerGates (P.layer h ⟨t, h1⟩)) =
        LOp.gates ((surfaceFoldCode m).layerGates (P.layer h' ⟨t, h1⟩))
      rw [P.layer_eq hn hp ⟨t, h1⟩ ht]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  have hq : qpart (P.qubits D) ((P.circ h).stages (D + 1) (P.T - D) ++
        (P.circ h).slot (P.T + 1) ++ (P.circ h).final) =
      qpart (P.qubits D) ((P.circ h').stages (D + 1) (P.T - D) ++
        (P.circ h').slot (P.T + 1) ++ (P.circ h').final) := by
    simp only [qpart_append, JointCircuit.stages, qpart_flatMap, JointCircuit.stage,
      JointCircuit.qpart_layerOps, List.append_nil]
    rfl
  have hR : ∀ f : (P.circ 0).Lbl → F2,
      eff ((P.circ h).stages (D + 1) (P.T - D) ++ (P.circ h).slot (P.T + 1) ++
          (P.circ h).final)
          (fun f' : (P.circ 0).Lbl → F2 => ((G (f + f') : ℂ) • (1 : Matrix _ _ ℂ))) =
        eff ((P.circ h').stages (D + 1) (P.T - D) ++ (P.circ h').slot (P.T + 1) ++
          (P.circ h').final)
          (fun f' : (P.circ 0).Lbl → F2 => ((G (f + f') : ℂ) • (1 : Matrix _ _ ℂ))) := by
    intro f
    have hinv : ∀ f₁ f₂ : (P.circ 0).Lbl → F2, (∀ ℓ ∈ P.lbls D, f₁ ℓ = f₂ ℓ) →
        ((G (f + f₁) : ℂ) • (1 : Matrix (Fin B × SurfaceQubit m → F2)
          (Fin B × SurfaceQubit m → F2) ℂ)) =
          ((G (f + f₂) : ℂ) • (1 : Matrix (Fin B × SurfaceQubit m → F2)
            (Fin B × SurfaceQubit m → F2) ℂ)) := fun f₁ f₂ H => by
      rw [hG (f + f₁) (f + f₂) fun ℓ hℓ => by simp only [Pi.add_apply, H ℓ hℓ]]
    refine (eff_eq_eff_qpart _ _ _ (P.goodOp_tail h D) _ (fun _ => cm_smul_one _ _) hinv).trans
      (Eq.trans ?_
        (eff_eq_eff_qpart _ _ _ (P.goodOp_tail h' D) _ (fun _ => cm_smul_one _ _) hinv).symm)
    exact congrArg (fun X => eff X _) hq
  refine (congrArg (fun X => eff X _) (JointCircuit.ops_split _ hDT)).trans
    (Eq.trans ?_ (congrArg (fun X => eff X _) (JointCircuit.ops_split _ hDT)).symm)
  refine (eff_append _ _ _).trans (Eq.trans ?_ (eff_append _ _ _).symm)
  refine (congrArg (eff _) (funext hR)).trans ?_
  exact congrArg (fun X => eff X _) hA

open Classical in
theorem prefixProb_idealBranch (h : Fin N → F2) (k : ℕ) (q : Fin N → F2) :
    prefixProb (P.idealBranch h) k q =
      ∑ v, FOp.probR 0 (P.phys h) (LOp.zeroStab (Fin B × SurfaceQubit m)) v *
        (if PrefixEq k (P.readout (LOp.push (P.lifetimes h).ops v)) q then 1 else 0) := by
  simp only [prefixProb, idealBranch]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq, P.idealOut_eq]
  simp

/-- **No-signalling of the ideal outcomes under feed-forward** (Zhou et al., arXiv:2406.17653v2,
SI Theorem 10 with feed-forward): the Born-rule law of the first `n + 1` ideal outcomes of the
circuit of branch `h` depends only on the outcomes of `h` before stage `n`. -/
theorem idealPrefixCausal : P.IdealPrefixCausal := by
  classical
  intro n h h' hp q
  by_cases hn : n < N
  · rw [P.prefixProb_idealBranch, P.prefixProb_idealBranch]
    obtain ⟨hψ, hnorm⟩ := LOp.single_zero_mem_fixedSpace (ι := Fin B × SurfaceQubit m)
    refine LOp.sum_probR_mul_eq _ _ (P.measHerm h) (P.measHerm h') LOp.isStabState_zeroStab hψ
      hnorm (fun f => if PrefixEq (n + 1) (P.readout f) q then 1 else 0) ?_
    refine (JointCircuit.Lifetimes.eff_ops _ (P.lifetimes h) _).trans
      (Eq.trans ?_ (JointCircuit.Lifetimes.eff_ops _ (P.lifetimes h') _).symm)
    refine P.eff_circ_eq hn hp _ fun f f' H => ?_
    have : ∀ i : Fin N, i.val < n + 1 → P.readout f i = P.readout f' i := fun i hi =>
      P.readout_congr i fun r => H _ (by
        change P.death (P.sel i).1 ≤ P.death (P.sel ⟨n, hn⟩).1
        exact P.death_mono (show i ≤ ⟨n, hn⟩ from Nat.lt_succ_iff.1 hi))
    simp only [PrefixEq]
    congr 1
    exact propext ⟨fun H' i hi => (this i hi).symm.trans (H' i hi),
      fun H' i hi => (this i hi).trans (H' i hi)⟩
  · have : h = h' := funext fun i => hp i (by omega)
    rw [this]

/-- **SI Theorem 10 with feed-forward for the Born-rule laws of adaptive surface-code circuits
with mid-circuit measurements** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10 with SI
Definition *decoding strategy* and SI Theorem 11, `t = 1`, `d = m + 1`): for local stochastic
noise of rate `0 ≤ p ≤ 3.8 · 10⁻⁸`, the law of the outcomes committed by the staged decoder on the
Born-rule records of the adaptive physical circuit is within
`N · |faults| / (72 e) · (p / p₀)^{(m + 1)/2}`, `p₀ = zhouThreshold 3 6`, of the Born-rule law of
the ideal outcomes of the fault-free adaptive circuit, in total variation. The no-signalling of
the ideal outcomes is proved (`idealPrefixCausal`).

**Scope restriction (deferred idle measurement, noise model):** single-qubit faults between
layers, pivot readout errors and ideal syndrome extraction. See
`docs/paper-gaps/zhou24_aft_adaptivity.tex` and `docs/paper-gaps/zhou24_aft_frame_model.tex`. -/
theorem tvDist_born_le_adaptive {w : Finset P.schedule.Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 38 / 10 ^ 9) :
    tvDist (P.noisyLaw w) P.idealLaw ≤
      N * ((Fintype.card P.schedule.Mech : ℝ) / (72 * Real.exp 1) *
        (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2)) :=
  P.tvDist_born_le P.idealPrefixCausal hw hp0 hp

end SurfaceMidProgram

end AFT
