/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.FTErrorCorrection

/-!
# Fault-tolerant preparation of encoded stabilizer states

This file proves that the preparation gadgets of Gottesman's Section 13.1 satisfy the FT
Preparation Error Propagation and Correctness Properties (PPP and PCP, Definitions 10.13 and
10.14) for every stabilizer state encoded in every stabilizer code, in the Pauli-frame model of
`FTQCLean.FT.Gadget.FrameGadgets`.

## The fault model

The Pauli-frame model with stochastic Pauli faults (Gottesman, Theorem 10.1 and Corollary 10.2),
as in `FTQCLean.FT.Gadget.FTErrorCorrection`. The target is a logical stabilizer state of a code
with stabilizer space `V`; lumping the code and logical stabilizers together gives the stabilizer
space `T` of the encoded state, with `V ≤ T ≤ N(S)` and `T` Lagrangian (`T = T^⊥`, a single
state: `PauliFrame.IsStateHat`). A non-fault-tolerant encoding circuit is an arbitrary
`PrepGadget`: its output frame is unconstrained, except (for error detection) that it is
correct when the encoder has no fault. Syndrome measurements are `StepGadget`s obeying Claim 12.4
(`IsMeasStep`), for instance cat-state measurements with verified cat states. Classical
processing is perfect.

## Main results

* **Theorem 13.1** (`PauliFrame.shorPrep_decodes`, `PauliFrame.shorPrep_isPPP`,
  `PauliFrame.shorPrep_isPCP`): a non-fault-tolerant encoder (or no encoder at all, "random
  junk") followed by Shor error correction for the full stabilizer `T` of the encoded state
  satisfies PPP for the code and PCP for the target, however many faults the encoder has.
* **Section 13.1.1, error detection** (`PauliFrame.detectPrep_decodes`): an encoder followed by
  `t` rounds of syndrome measurement of `T`, keeping the state only when every round reports the
  trivial syndrome. With `s ≤ t` faults an accepted state is at most as many errors away from the
  target as there were faults in the verification.
* **Section 13.1.1, agreement** (`PauliFrame.agreePrep_decodes`): `t + 1` rounds of syndrome
  measurement on an arbitrary input, keeping the state when all syndromes agree, then a Pauli
  correction for the agreed syndrome.
* **Section 13.1.2 and 13.1.3, CSS ancillas** (`PauliFrame.isStateHat_zeroHat`,
  `PauliFrame.isStateHat_plusHat`, `PauliFrame.exists_shorPrep_zero_plus`): encoded `|0̄⟩` and
  `|+̄⟩` of every CSS code by Shor verification, and the encoded Bell pair from `|+̄⟩ ⊗ |0̄⟩` and a
  transversal `CNOT` (`PauliFrame.cssBellPrep_isPPP`, `PauliFrame.cssBellPrep_isPCP`), the
  ancillas of Steane and Knill error correction; Knill EC with this ancilla is fault tolerant
  (`PauliFrame.knillEC_cssBell_isFTEC`).
* `PauliFrame.exists_shorPrep`: for every stabilizer code with stabilizer space `V` and every
  encoded stabilizer state `T`, the hypotheses can be met (cat-state measurements of a generating
  family, the minimum-weight decoder, `(t + 1)²` rounds).

**Lemma 13.5 in the frame model.** The deterministic preparation of a Clifford eigenstate
`V |ξ⟩` measures `U_i = V M_i V†` and corrects with `V Q(s) V†`. Writing the logical state as
`V L |ξ⟩` with a logical Pauli frame `L`, the outcome of the measurement of `U_i` is the
commutation bit of `L` with `M_i` and the correction acts on `L` as the Pauli `Q(s)`
(`HierarchyTeleportation.mem_eigSpace_conjOps_iff`,
`HierarchyTeleportation.magic_preparation_deterministic`). In this `V`-conjugated frame the
gadget has exactly the frame description of Theorem 13.1 for the stabilizer state `|ξ⟩`, so
`shorPrep_decodes` gives its PPP and PCP.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 13.1 and Sections 13.1.1–13.1.3, Lemma 13.5.
-/

open Finset

namespace PauliFrame

/-! ### Stabilizer spaces of stabilizer states -/

section StateHat

variable {ι : Type*} [Fintype ι]

/-- The stabilizer space of a stabilizer state: a Lagrangian subspace `T = T^⊥` (isotropic, and
containing every vector commuting with it). -/
structure IsStateHat (T : Submodule F2 (Symp ι F2)) : Prop where
  le_dual : T ≤ Symp.dual T
  dual_le : Symp.dual T ≤ T

variable {T : Submodule F2 (Symp ι F2)}

/-- A stabilizer state detects every error: its "distance" is unbounded. -/
theorem IsStateHat.distGE (hT : IsStateHat T) (d : ℕ) : DistGE T d :=
  fun _ hv _ => hT.dual_le hv

/-- For a stabilizer state, passing the `r`-filter means being at most `r` errors away from the
state itself. -/
theorem IsStateHat.decodes_of_passesFilter (hT : IsStateHat T) {r : ℕ} {e : Symp ι F2}
    (h : PassesFilter T r e) : Decodes T r e 0 := by
  obtain ⟨f, hf, hm⟩ := h
  exact ⟨f, hf, by rw [add_zero]; exact hT.dual_le hm⟩

/-- A frame at most `r` errors away from a stabilizer state `T` refining the code (`T ≤ N(S)`)
passes the `r`-filter of the code. -/
theorem passesFilter_of_decodes {V : Submodule F2 (Symp ι F2)} (hT : T ≤ Symp.dual V) {r : ℕ}
    {e : Symp ι F2} (h : Decodes T r e 0) : PassesFilter V r e := by
  obtain ⟨f, hf, hm⟩ := h
  rw [add_zero] at hm
  exact ⟨f, hf, hT hm⟩

omit [Fintype ι] in
/-- Every subspace has a finite generating family indexed by `Fin m`, extended by zero to `ℕ`. -/
theorem exists_generators [Finite ι] (T : Submodule F2 (Symp ι F2)) :
    ∃ (m : ℕ) (M : ℕ → Symp ι F2), Submodule.span F2 (Set.range fun j : Fin m => M j) = T := by
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian T)
  refine ⟨m, fun j => if h : j < m then s ⟨j, h⟩ else 0, ?_⟩
  have : (fun j : Fin m => if h : (j : ℕ) < m then s ⟨j, h⟩ else 0) = s := by
    funext j
    simp [j.isLt]
  rw [this, hs]

end StateHat

/-! ### Theorem 13.1: preparation by Shor error correction -/

section ShorPrep

variable {ι : Type*} [Fintype ι] {Φe : Type*} {Ψ : ℕ → Type*}

/-- **Preparation by Shor EC** (Gottesman, Section 13.1.1): a non-fault-tolerant encoder `E`
followed by Shor error correction (`shorEC`) with the generators of the full stabilizer `T` of
the encoded state. A branch is a branch of the encoder and a branch of the EC step. -/
noncomputable def shorPrep (E : PrepGadget ι Φe) (G : (j : ℕ) → StepGadget ι (Ψ j)) (m : ℕ)
    (δ : (Fin m → F2) → Symp ι F2) (t N : ℕ) : PrepGadget ι (Φe × ShorFaults ι Ψ) where
  out φ := (shorEC G m δ t N).out (E.out φ.1) φ.2
  faults φ := E.faults φ.1 + (shorEC G m δ t N).faults φ.2

variable {T : Submodule F2 (Symp ι F2)} {M : ℕ → Symp ι F2} {m t N : ℕ}
  {G : (j : ℕ) → StepGadget ι (Ψ j)} {δ : (Fin m → F2) → Symp ι F2}

/-- **Theorem 13.1, the core.** With at most `t` faults in the Shor EC step, the prepared block
is at most as many errors away from the target state as there were faults in the EC step,
whatever the encoder did. -/
theorem shorPrep_decodes (hT : IsStateHat T)
    (hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = T) (hN : (t + 1) * (t + 1) ≤ N)
    (hG : ∀ j, (G j).IsMeasStep (M j) t) (hδ : IsSympDecoder (fun j : Fin m => M j) t δ)
    (E : PrepGadget ι Φe) (φ : Φe × ShorFaults ι Ψ)
    (hφ : (shorEC G m δ t N).faults φ.2 ≤ t) :
    Decodes T ((shorEC G m δ t N).faults φ.2) ((shorPrep E G m δ t N).out φ) 0 :=
  hT.decodes_of_passesFilter
    ((shorEC_isFTEC hT.le_dual hM (hT.distGE _) hN hG hδ).ecrp (E.out φ.1) φ.2 hφ)

/-- **Theorem 13.1, PPP.** Preparation by Shor EC satisfies the PPP for the code `V` (any code
with `T ≤ N(S)`). -/
theorem shorPrep_isPPP {V : Submodule F2 (Symp ι F2)} (hTV : T ≤ Symp.dual V) (hT : IsStateHat T)
    (hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = T) (hN : (t + 1) * (t + 1) ≤ N)
    (hG : ∀ j, (G j).IsMeasStep (M j) t) (hδ : IsSympDecoder (fun j : Fin m => M j) t δ)
    (E : PrepGadget ι Φe) : (shorPrep E G m δ t N).IsPPP V t := by
  intro φ hφ
  change E.faults φ.1 + (shorEC G m δ t N).faults φ.2 ≤ t at hφ
  exact (passesFilter_of_decodes hTV
    (shorPrep_decodes hT hM hN hG hδ E φ (by omega))).mono (Nat.le_add_left _ _)

/-- **Theorem 13.1, PCP.** Preparation by Shor EC satisfies the PCP for the target state `T`. -/
theorem shorPrep_isPCP (hT : IsStateHat T)
    (hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = T) (hN : (t + 1) * (t + 1) ≤ N)
    (hG : ∀ j, (G j).IsMeasStep (M j) t) (hδ : IsSympDecoder (fun j : Fin m => M j) t δ)
    (E : PrepGadget ι Φe) : (shorPrep E G m δ t N).IsPCP T t := by
  intro φ hφ
  change E.faults φ.1 + (shorEC G m δ t N).faults φ.2 ≤ t at hφ
  exact (shorPrep_decodes hT hM hN hG hδ E φ (by omega)).mono (by omega)

end ShorPrep

/-! ### Section 13.1.1: verification by error detection -/

section Detect

variable {ι : Type*} [Fintype ι] {Φe : Type*} {Ψ : ℕ → Type*}

/-- A branch of the verified preparation: the encoder branch and the branches of the syndrome
measurements of all rounds. -/
structure DetectFaults (Φe : Type*) (Ψ : ℕ → Type*) where
  /-- The branch of the encoder. -/
  enc : Φe
  /-- The branch of measurement `j` in round `i`. -/
  rounds : ℕ → (j : ℕ) → Ψ j

/-- The verification accepts: each of the `t` rounds reports the trivial syndrome. -/
def DetectFaults.Accepted (E : PrepGadget ι Φe) (G : (j : ℕ) → StepGadget ι (Ψ j)) (m t : ℕ)
    (φ : DetectFaults Φe Ψ) : Prop :=
  ∀ i < t, shorSynd G m (E.out φ.enc) φ.rounds i = 0

/-- **Verified preparation by error detection** (Gottesman, Section 13.1.1): a non-fault-tolerant
encoder followed by `t` rounds of syndrome measurement of the full stabilizer of the target; the
state is kept only when every round reports the trivial syndrome. Post-selection is modelled by
restricting the branches to the accepted ones. -/
def detectPrep (E : PrepGadget ι Φe) (G : (j : ℕ) → StepGadget ι (Ψ j)) (m t : ℕ) :
    PrepGadget ι {φ : DetectFaults Φe Ψ // φ.Accepted E G m t} where
  out φ := shorTraj G m (E.out φ.val.enc) φ.val.rounds t
  faults φ := E.faults φ.val.enc + ∑ i ∈ range t, roundFaults G m (φ.val.rounds i)

variable {T : Submodule F2 (Symp ι F2)} {M : ℕ → Symp ι F2} {m t : ℕ}
  {G : (j : ℕ) → StepGadget ι (Ψ j)}

/-- With at most `t` faults among the encoder and `t` rounds, one of these `t + 1` parts is
fault-free. -/
theorem exists_zero_of_sum_le {t : ℕ} (a : ℕ) (f : ℕ → ℕ)
    (h : a + ∑ i ∈ range t, f i ≤ t) : a = 0 ∨ ∃ j < t, f j = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hf⟩ := hcon
  have h1 : ∀ i ∈ range t, 1 ≤ f i := fun i hi =>
    Nat.one_le_iff_ne_zero.2 (hf i (Finset.mem_range.1 hi))
  have h2 := Finset.sum_le_sum h1
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h2
  omega

/-- **Section 13.1.1, error detection.** Let the encoder be correct when it has no fault, and let
`T` be the stabilizer space of the target, spanned by the measured generators. If an accepted
branch has at most `t` faults in total, the prepared block is at most as many errors away from
the target as there were faults in the verification rounds: the faults of the encoder do not
matter. -/
theorem detectPrep_decodes (hT : IsStateHat T)
    (hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = T)
    (hG : ∀ j, (G j).IsMeasStep (M j) t) {E : PrepGadget ι Φe}
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ T)
    (φ : {φ : DetectFaults Φe Ψ // φ.Accepted E G m t})
    (hφ : (detectPrep E G m t).faults φ ≤ t) :
    Decodes T (∑ i ∈ range t, roundFaults G m (φ.val.rounds i)) ((detectPrep E G m t).out φ) 0 := by
  change E.faults φ.val.enc + ∑ i ∈ range t, roundFaults G m (φ.val.rounds i) ≤ t at hφ
  have hMV : ∀ j < m, M j ∈ T := fun j hj => generators_mem hM ⟨j, hj⟩
  set e₀ := E.out φ.val.enc
  set ψ := φ.val.rounds
  have hψt : ∀ i < t, roundFaults G m (ψ i) ≤ t := fun i hi =>
    le_trans (Finset.single_le_sum (f := fun i => roundFaults G m (ψ i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)) (by omega)
  -- some frame entering a round (or the encoder output) lies in `T`
  obtain ⟨j, hjt, hj⟩ : ∃ j ≤ t, shorTraj G m e₀ ψ j ∈ T := by
    rcases exists_zero_of_sum_le _ _ hφ with h0 | ⟨j, hj, hfj⟩
    · exact ⟨0, Nat.zero_le _, hE _ h0⟩
    · refine ⟨j, hj.le, ?_⟩
      have hsyn := roundBits_eq_syn hT.le_dual hMV hG (shorTraj G m e₀ ψ j) (ψ j) hfj
      have hacc : shorSynd G m e₀ ψ j = 0 := φ.property j hj
      rw [shorSynd] at hacc
      rw [hacc] at hsyn
      exact hT.dual_le (mem_dual_of_syn_eq_zero hM hsyn.symm)
  obtain ⟨g, hg, hm⟩ := shorTraj_spec hMV hG e₀ ψ hψt j t hjt le_rfl
  refine ⟨g, hg.trans (Finset.sum_le_sum_of_subset fun i hi => Finset.mem_range.2
    (Finset.mem_Ico.1 hi).2), ?_⟩
  have : shorTraj G m e₀ ψ t + g + 0 =
      (shorTraj G m e₀ ψ t + shorTraj G m e₀ ψ j + g) + shorTraj G m e₀ ψ j := by f2_abel
  change shorTraj G m e₀ ψ t + g + 0 ∈ T
  rw [this]
  exact T.add_mem hm hj

/-- **Section 13.1.1, error detection: PPP and PCP.** -/
theorem detectPrep_isPPP_isPCP {V : Submodule F2 (Symp ι F2)} (hTV : T ≤ Symp.dual V)
    (hT : IsStateHat T) (hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = T)
    (hG : ∀ j, (G j).IsMeasStep (M j) t) {E : PrepGadget ι Φe}
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ T) :
    (detectPrep E G m t).IsPPP V t ∧ (detectPrep E G m t).IsPCP T t := by
  refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
  · exact (passesFilter_of_decodes hTV (detectPrep_decodes hT hM hG hE φ hφ)).mono
      (Nat.le_add_left _ _)
  · have hφ' := hφ
    change E.faults φ.val.enc + ∑ i ∈ range t, roundFaults G m (φ.val.rounds i) ≤ t at hφ'
    exact (detectPrep_decodes hT hM hG hE φ hφ).mono (by omega)

end Detect

/-! ### Section 13.1.1: `t + 1` agreeing rounds -/

section Agree

variable {ι : Type*} [Fintype ι] {Φe : Type*} {Ψ : ℕ → Type*}

/-- A branch of the agreement preparation: the branch of the initial (arbitrary) state, the
branches of the syndrome measurements and the faults of the final Pauli correction. -/
structure AgreeFaults (ι : Type*) [Fintype ι] (Φe : Type*) (Ψ : ℕ → Type*) where
  /-- The branch producing the initial state. -/
  enc : Φe
  /-- The branch of measurement `j` in round `i`. -/
  rounds : ℕ → (j : ℕ) → Ψ j
  /-- The Pauli faults of the final correction. -/
  corr : Symp ι F2

/-- The `t + 1` rounds all report the syndrome of the first round. -/
def AgreeFaults.Accepted (E : PrepGadget ι Φe) (G : (j : ℕ) → StepGadget ι (Ψ j)) (m t : ℕ)
    (φ : AgreeFaults ι Φe Ψ) : Prop :=
  ∀ i ≤ t, shorSynd G m (E.out φ.enc) φ.rounds i = shorSynd G m (E.out φ.enc) φ.rounds 0

/-- **Preparation by `t + 1` agreeing syndrome measurements** (Gottesman, Section 13.1.1, last
paragraph): starting from any state, measure the generators of the target `t + 1` times, keep
the state only when all syndromes agree, and apply the Pauli correction `δ` of the agreed
syndrome. -/
def agreePrep (E : PrepGadget ι Φe) (G : (j : ℕ) → StepGadget ι (Ψ j)) (m : ℕ)
    (δ : (Fin m → F2) → Symp ι F2) (t : ℕ) :
    PrepGadget ι {φ : AgreeFaults ι Φe Ψ // φ.Accepted E G m t} where
  out φ := shorTraj G m (E.out φ.val.enc) φ.val.rounds (t + 1) +
    δ (shorSynd G m (E.out φ.val.enc) φ.val.rounds 0) + φ.val.corr
  faults φ := (∑ i ∈ range (t + 1), roundFaults G m (φ.val.rounds i)) + Symp.weight φ.val.corr

variable {T : Submodule F2 (Symp ι F2)} {M : ℕ → Symp ι F2} {m t : ℕ}
  {G : (j : ℕ) → StepGadget ι (Ψ j)} {δ : (Fin m → F2) → Symp ι F2}

/-- **Section 13.1.1, agreement.** With at most `t` faults in an accepted branch, the prepared
block is at most as many errors away from the target as there were faults, whatever the initial
state. Only the matching property of the decoder is used. -/
theorem agreePrep_decodes (hT : IsStateHat T)
    (hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = T)
    (hG : ∀ j, (G j).IsMeasStep (M j) t) (hδ : IsSympDecoder (fun j : Fin m => M j) t δ)
    (E : PrepGadget ι Φe) (φ : {φ : AgreeFaults ι Φe Ψ // φ.Accepted E G m t})
    (hφ : (agreePrep E G m δ t).faults φ ≤ t) :
    Decodes T ((agreePrep E G m δ t).faults φ) ((agreePrep E G m δ t).out φ) 0 := by
  change (∑ i ∈ range (t + 1), roundFaults G m (φ.val.rounds i)) + Symp.weight φ.val.corr ≤ t at hφ
  have hMV : ∀ j < m, M j ∈ T := fun j hj => generators_mem hM ⟨j, hj⟩
  set e₀ := E.out φ.val.enc
  set ψ := φ.val.rounds
  have hψt : ∀ i < t + 1, roundFaults G m (ψ i) ≤ t := fun i hi =>
    le_trans (Finset.single_le_sum (f := fun i => roundFaults G m (ψ i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)) (by omega)
  obtain ⟨k, hkt, hfk⟩ := exists_fault_free_in_run (fun i => roundFaults G m (ψ i))
    (t := t) (j := 0) (N := t + 1) (by omega) (by omega)
  rw [zero_add] at hfk
  have hsyn := roundBits_eq_syn hT.le_dual hMV hG (shorTraj G m e₀ ψ k) (ψ k) hfk
  have hagr : shorSynd G m e₀ ψ k = shorSynd G m e₀ ψ 0 := φ.property k hkt
  rw [shorSynd] at hagr
  rw [hagr] at hsyn
  have hcorr : shorTraj G m e₀ ψ k + δ (shorSynd G m e₀ ψ 0) ∈ T := by
    rw [hsyn]
    exact hT.dual_le (hδ.add_mem_dual hM _)
  obtain ⟨g, hg, hm⟩ := shorTraj_spec hMV hG e₀ ψ hψt k (t + 1) (by omega) le_rfl
  refine ⟨g + φ.val.corr, ?_, ?_⟩
  · have h1 := Symp.weight_add_le g φ.val.corr
    have h2 : ∑ i ∈ Ico k (t + 1), roundFaults G m (ψ i) ≤
        ∑ i ∈ range (t + 1), roundFaults G m (ψ i) :=
      Finset.sum_le_sum_of_subset fun i hi => Finset.mem_range.2 (Finset.mem_Ico.1 hi).2
    change Symp.weight (g + φ.val.corr) ≤
      (∑ i ∈ range (t + 1), roundFaults G m (ψ i)) + Symp.weight φ.val.corr
    omega
  · change shorTraj G m e₀ ψ (t + 1) + δ (shorSynd G m e₀ ψ 0) + φ.val.corr + (g + φ.val.corr) + 0
      ∈ T
    have : shorTraj G m e₀ ψ (t + 1) + δ (shorSynd G m e₀ ψ 0) + φ.val.corr + (g + φ.val.corr) + 0 =
        (shorTraj G m e₀ ψ (t + 1) + shorTraj G m e₀ ψ k + g) +
          (shorTraj G m e₀ ψ k + δ (shorSynd G m e₀ ψ 0)) := by f2_abel
    rw [this]
    exact T.add_mem hm hcorr

/-- **Section 13.1.1, agreement: PPP and PCP.** -/
theorem agreePrep_isPPP_isPCP {V : Submodule F2 (Symp ι F2)} (hTV : T ≤ Symp.dual V)
    (hT : IsStateHat T) (hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = T)
    (hG : ∀ j, (G j).IsMeasStep (M j) t) (hδ : IsSympDecoder (fun j : Fin m => M j) t δ)
    (E : PrepGadget ι Φe) :
    (agreePrep E G m δ t).IsPPP V t ∧ (agreePrep E G m δ t).IsPCP T t :=
  ⟨fun φ hφ => passesFilter_of_decodes hTV (agreePrep_decodes hT hM hG hδ E φ hφ),
    fun φ hφ => (agreePrep_decodes hT hM hG hδ E φ hφ).mono hφ⟩

end Agree

/-! ### Every encoded stabilizer state of every stabilizer code -/

section Instances

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 13.1 for every encoded stabilizer state.** For every stabilizer state `T`, a
generating family of `T`, cat-state measurements of the generators (cat states from an ideal
preparation with arbitrary errors), the minimum-weight decoder and `(t + 1)²` rounds make
preparation by Shor EC satisfy PPP for every code `V` with `T ≤ N(S)` and PCP for `T`, after any
encoder `E`. -/
theorem exists_shorPrep {T V : Submodule F2 (Symp ι F2)} (hT : IsStateHat T)
    (hTV : T ≤ Symp.dual V) (t : ℕ) {Φe : Type*} (E : PrepGadget ι Φe) :
    ∃ (m : ℕ) (M : ℕ → Symp ι F2),
      Submodule.span F2 (Set.range fun j : Fin m => M j) = T ∧
      (shorPrep E (fun j => (CatCircuit.full (M j)).gadget (PrepGadget.idealWithError ι)) m
        (minWeightSympDecoder fun j : Fin m => M j) t ((t + 1) * (t + 1))).IsPPP V t ∧
      (shorPrep E (fun j => (CatCircuit.full (M j)).gadget (PrepGadget.idealWithError ι)) m
        (minWeightSympDecoder fun j : Fin m => M j) t ((t + 1) * (t + 1))).IsPCP T t := by
  obtain ⟨m, M, hM⟩ := exists_generators T
  have hG : ∀ j, ((CatCircuit.full (M j)).gadget (PrepGadget.idealWithError ι)).IsMeasStep
      (M j) t := fun j => by
    have h := (CatCircuit.full (M j)).gadget_isMeasStep (Gc := PrepGadget.idealWithError ι)
      (t := t) (fun φ _ => PrepGadget.idealWithError_decodes _ φ)
    rwa [CatCircuit.full_pauli] at h
  exact ⟨m, M, hM, shorPrep_isPPP hTV hT hM le_rfl hG (isSympDecoder_minWeightSympDecoder _ t) E,
    shorPrep_isPCP hT hM le_rfl hG (isSympDecoder_minWeightSympDecoder _ t) E⟩

end Instances

/-! ### Sections 13.1.2 and 13.1.3: ancillas for Steane and Knill error correction -/

section CSS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι)

omit [DecidableEq ι] in
/-- The encoded `|0̄…0̄⟩` of a CSS code is a stabilizer state. -/
theorem isStateHat_zeroHat : IsStateHat (zeroHat C) := by
  refine ⟨fun u hu v hv => ?_, fun v hv => mem_zeroHat.2 ⟨?_, ?_⟩⟩
  · have h1 : Symp.z v ⬝ᵥ Symp.x u = 0 := by
      rw [dotProduct_comm]
      exact LinearCode.mem_dual.1 (mem_zeroHat.1 hv).2 _ (mem_zeroHat.1 hu).1
    have h2 : Symp.x v ⬝ᵥ Symp.z u = 0 :=
      LinearCode.mem_dual.1 (mem_zeroHat.1 hu).2 _ (mem_zeroHat.1 hv).1
    rw [Symp.form_apply, f2_sub, h1, h2, add_zero]
  · rw [← LinearCode.dual_dual C.C_X, LinearCode.mem_dual]
    intro b hb
    have h := hv (Symp.mk 0 b)
      (mem_zeroHat.2 ⟨by rw [Symp.x_mk]; exact C.C_X.zero_mem, by rw [Symp.z_mk]; exact hb⟩)
    simpa [Symp.form_apply] using h
  · rw [LinearCode.mem_dual]
    intro a ha
    have h := hv (Symp.mk a 0)
      (mem_zeroHat.2 ⟨by rw [Symp.x_mk]; exact ha, by rw [Symp.z_mk]; exact C.C_X.dual.zero_mem⟩)
    simpa [Symp.form_apply] using h

omit [DecidableEq ι] in
/-- The encoded `|+̄…+̄⟩` of a CSS code is a stabilizer state. -/
theorem isStateHat_plusHat : IsStateHat (plusHat C) := by
  refine ⟨fun u hu v hv => ?_, fun v hv => mem_plusHat.2 ⟨?_, ?_⟩⟩
  · have h1 : Symp.z v ⬝ᵥ Symp.x u = 0 :=
      LinearCode.mem_dual.1 (mem_plusHat.1 hu).1 _ (mem_plusHat.1 hv).2
    have h2 : Symp.x v ⬝ᵥ Symp.z u = 0 := by
      rw [dotProduct_comm]
      exact LinearCode.mem_dual.1 (mem_plusHat.1 hv).1 _ (mem_plusHat.1 hu).2
    rw [Symp.form_apply, f2_sub, h1, h2, add_zero]
  · rw [LinearCode.mem_dual]
    intro b hb
    have h := hv (Symp.mk 0 b)
      (mem_plusHat.2 ⟨by rw [Symp.x_mk]; exact C.C_Z.dual.zero_mem, by rw [Symp.z_mk]; exact hb⟩)
    simpa [Symp.form_apply] using h
  · rw [← LinearCode.dual_dual C.C_Z, LinearCode.mem_dual]
    intro a ha
    have h := hv (Symp.mk a 0)
      (mem_plusHat.2 ⟨by rw [Symp.x_mk]; exact ha, by rw [Symp.z_mk]; exact C.C_Z.zero_mem⟩)
    simpa [Symp.form_apply] using h

/-- **Sections 13.1.2–13.1.3: Steane ancillas.** Every CSS code has fault-tolerant preparation
gadgets for its encoded `|0̄⟩` and `|+̄⟩` (Shor verification after any encoder), satisfying PPP
for the code and PCP for the ancilla state. -/
theorem exists_shorPrep_zero_plus (t : ℕ) {Φe : Type*} (E : PrepGadget ι Φe) :
    (∃ (m : ℕ) (M : ℕ → Symp ι F2),
      (shorPrep E (fun j => (CatCircuit.full (M j)).gadget (PrepGadget.idealWithError ι)) m
        (minWeightSympDecoder fun j : Fin m => M j) t ((t + 1) * (t + 1))).IsPPP
          C.toStabCode.hat t ∧
      (shorPrep E (fun j => (CatCircuit.full (M j)).gadget (PrepGadget.idealWithError ι)) m
        (minWeightSympDecoder fun j : Fin m => M j) t ((t + 1) * (t + 1))).IsPCP (zeroHat C) t) ∧
    (∃ (m : ℕ) (M : ℕ → Symp ι F2),
      (shorPrep E (fun j => (CatCircuit.full (M j)).gadget (PrepGadget.idealWithError ι)) m
        (minWeightSympDecoder fun j : Fin m => M j) t ((t + 1) * (t + 1))).IsPPP
          C.toStabCode.hat t ∧
      (shorPrep E (fun j => (CatCircuit.full (M j)).gadget (PrepGadget.idealWithError ι)) m
        (minWeightSympDecoder fun j : Fin m => M j) t ((t + 1) * (t + 1))).IsPCP
          (plusHat C) t) := by
  obtain ⟨m, M, -, h1, h2⟩ := exists_shorPrep (isStateHat_zeroHat C) (zeroHat_le_dual C) t E
  obtain ⟨m', M', -, h1', h2'⟩ := exists_shorPrep (isStateHat_plusHat C) (plusHat_le_dual C) t E
  exact ⟨⟨m, M, h1, h2⟩, ⟨m', M', h1', h2'⟩⟩

/-- The branch of the CSS Bell-pair preparation: the branches of the `|+̄⟩` and `|0̄⟩` preparations
and the faults after the transversal `CNOT` on the two blocks. -/
structure CSSBellFaults (ι Φ₁ Φ₂ : Type*) [Fintype ι] where
  /-- The branch of the `|+̄⟩` preparation. -/
  plus : Φ₁
  /-- The branch of the `|0̄⟩` preparation. -/
  zero : Φ₂
  /-- The faults on the first block after the transversal `CNOT`. -/
  gate₁ : Symp ι F2
  /-- The faults on the second block after the transversal `CNOT`. -/
  gate₂ : Symp ι F2

/-- The transversal `CNOT` from the first block to the second on Pauli frames: `X` errors of the
control are copied to the target, `Z` errors of the target to the control. -/
def cnotFrame (u v : Symp ι F2) : Symp ι F2 × Symp ι F2 :=
  (u + Symp.mk 0 (Symp.z v), v + Symp.mk (Symp.x u) 0)

omit [Fintype ι] [DecidableEq ι] in
theorem cnotFrame_add (u v u' v' : Symp ι F2) :
    cnotFrame (u + u') (v + v') = cnotFrame u v + cnotFrame u' v' := by
  simp only [cnotFrame, map_add, Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · rw [show Symp.mk (0 : ι → F2) (Symp.z v + Symp.z v') =
        Symp.mk 0 (Symp.z v) + Symp.mk 0 (Symp.z v') by rw [Symp.mk_add, add_zero]]
    abel
  · rw [show Symp.mk (Symp.x u + Symp.x u') (0 : ι → F2) =
        Symp.mk (Symp.x u) 0 + Symp.mk (Symp.x u') 0 by rw [Symp.mk_add, add_zero]]
    abel

variable {Φ₁ Φ₂ : Type*}

/-- **The CSS Bell pair** (Gottesman, Section 13.1.3): the encoded `|+̄⟩ ⊗ |0̄⟩` from two
preparation gadgets, followed by a transversal `CNOT` and its faults. -/
def cssBellPrep (A₁ : PrepGadget ι Φ₁) (A₂ : PrepGadget ι Φ₂) :
    TwoPrepGadget ι (CSSBellFaults ι Φ₁ Φ₂) where
  out φ := cnotFrame (A₁.out φ.plus) (A₂.out φ.zero) + (φ.gate₁, φ.gate₂)
  faults φ := A₁.faults φ.plus + A₂.faults φ.zero + gateCount φ.gate₁ φ.gate₂

variable {C}

omit [DecidableEq ι] in
/-- The transversal `CNOT` maps the stabilizer of `|+̄⟩ ⊗ |0̄⟩` into that of the encoded Bell
pair. -/
theorem cnotFrame_mem_bellHat {u v : Symp ι F2} (hu : u ∈ plusHat C) (hv : v ∈ zeroHat C) :
    cnotFrame u v ∈ bellHat C.toStabCode.hat := by
  obtain ⟨hux, huz⟩ := mem_plusHat.1 hu
  obtain ⟨hvx, hvz⟩ := mem_zeroHat.1 hv
  refine ⟨?_, ?_, ?_⟩
  · refine CSSCode.mem_dual_hat_toStabCode.2 ⟨?_, ?_⟩
    · simpa [cnotFrame] using hux
    · simpa [cnotFrame] using C.C_X.dual.add_mem (C.C_Z_le_C_X_dual huz) hvz
  · refine CSSCode.mem_dual_hat_toStabCode.2 ⟨?_, ?_⟩
    · simpa [cnotFrame] using C.C_Z.dual.add_mem (C.orth hvx) hux
    · simpa [cnotFrame] using hvz
  · refine CSSCode.mem_hat_toStabCode.2 ⟨?_, ?_⟩
    · have : Symp.x ((cnotFrame u v).1 + (cnotFrame u v).2) = Symp.x v := by
        simp only [cnotFrame, map_add, Symp.x_mk]
        f2_abel
      rw [this]
      exact hvx
    · have : Symp.z ((cnotFrame u v).1 + (cnotFrame u v).2) = Symp.z u := by
        simp only [cnotFrame, map_add, Symp.z_mk]
        f2_abel
      rw [this]
      exact huz

omit [DecidableEq ι] in
theorem weight_mk_x_zero_le (v : Symp ι F2) :
    Symp.weight (Symp.mk (Symp.x v) 0) ≤ Symp.weight v :=
  weight_le_card_of_forall _ fun i hi => by
    simp [(Symp.notMem_support.1 hi).1]

/-- If the outputs of the two ancillas are, up to as many errors as they have faults, in `|+̄⟩`
and `|0̄⟩`, the output of the Bell-pair preparation is, up to as many errors on each block as it has
faults, in the encoded Bell pair. -/
theorem cssBellPrep_decomp_of_decodes {A₁ : PrepGadget ι Φ₁} {A₂ : PrepGadget ι Φ₂}
    (φ : CSSBellFaults ι Φ₁ Φ₂)
    (h₁ : Decodes (plusHat C) (A₁.faults φ.plus) (A₁.out φ.plus) 0)
    (h₂ : Decodes (zeroHat C) (A₂.faults φ.zero) (A₂.out φ.zero) 0) :
    ∃ w₁ w₂ : Symp ι F2, Symp.weight w₁ ≤ (cssBellPrep A₁ A₂).faults φ ∧
      Symp.weight w₂ ≤ (cssBellPrep A₁ A₂).faults φ ∧
      (((cssBellPrep A₁ A₂).out φ).1 + w₁, ((cssBellPrep A₁ A₂).out φ).2 + w₂) ∈
        bellHat C.toStabCode.hat := by
  obtain ⟨f, hf, hm⟩ := h₁
  obtain ⟨f', hf', hm'⟩ := h₂
  rw [add_zero] at hm hm'
  have hmem := cnotFrame_mem_bellHat hm hm'
  rw [cnotFrame_add] at hmem
  have hg₁ := weight_le_gateCount_left φ.gate₁ φ.gate₂
  have hg₂ := weight_le_gateCount_right φ.gate₁ φ.gate₂
  refine ⟨(cnotFrame f f').1 + φ.gate₁, (cnotFrame f f').2 + φ.gate₂, ?_, ?_, ?_⟩
  · have h1 := Symp.weight_add_le (f + Symp.mk 0 (Symp.z f')) φ.gate₁
    have h2 := Symp.weight_add_le f (Symp.mk 0 (Symp.z f'))
    have h3 := weight_mk_zero_z_le f'
    change Symp.weight ((f + Symp.mk 0 (Symp.z f')) + φ.gate₁) ≤
      A₁.faults φ.plus + A₂.faults φ.zero + gateCount φ.gate₁ φ.gate₂
    omega
  · have h1 := Symp.weight_add_le (f' + Symp.mk (Symp.x f) 0) φ.gate₂
    have h2 := Symp.weight_add_le f' (Symp.mk (Symp.x f) 0)
    have h3 := weight_mk_x_zero_le f
    change Symp.weight ((f' + Symp.mk (Symp.x f) 0) + φ.gate₂) ≤
      A₁.faults φ.plus + A₂.faults φ.zero + gateCount φ.gate₁ φ.gate₂
    omega
  · have : (((cssBellPrep A₁ A₂).out φ).1 + ((cnotFrame f f').1 + φ.gate₁),
        ((cssBellPrep A₁ A₂).out φ).2 + ((cnotFrame f f').2 + φ.gate₂)) =
        (cnotFrame (A₁.out φ.plus) (A₂.out φ.zero) + cnotFrame f f') := by
      simp only [cssBellPrep]
      ext1 <;> simp only [Prod.fst_add, Prod.snd_add] <;> f2_abel
    rw [this]
    exact hmem

/-- PPP and PCP of the two ancillas give the decomposition of the Bell-pair frames. -/
theorem cssBellPrep_decomp {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1))
    {A₁ : PrepGadget ι Φ₁} {A₂ : PrepGadget ι Φ₂}
    (h₁P : A₁.IsPPP C.toStabCode.hat t) (h₁C : A₁.IsPCP (plusHat C) t)
    (h₂P : A₂.IsPPP C.toStabCode.hat t) (h₂C : A₂.IsPCP (zeroHat C) t)
    (φ : CSSBellFaults ι Φ₁ Φ₂) (hφ : (cssBellPrep A₁ A₂).faults φ ≤ t) :
    ∃ w₁ w₂ : Symp ι F2, Symp.weight w₁ ≤ (cssBellPrep A₁ A₂).faults φ ∧
      Symp.weight w₂ ≤ (cssBellPrep A₁ A₂).faults φ ∧
      (((cssBellPrep A₁ A₂).out φ).1 + w₁, ((cssBellPrep A₁ A₂).out φ).2 + w₂) ∈
        bellHat C.toStabCode.hat := by
  change A₁.faults φ.plus + A₂.faults φ.zero + gateCount φ.gate₁ φ.gate₂ ≤ t at hφ
  exact cssBellPrep_decomp_of_decodes φ
    (A₁.decodes_of_isPPP_of_isPCP C.toStabCode.hat_le_dual (hat_le_plusHat C) (plusHat_le_dual C)
      (StabCode.distGE_iff_frame.1 hd) h₁P h₁C φ.plus (by omega))
    (A₂.decodes_of_isPPP_of_isPCP C.toStabCode.hat_le_dual (hat_le_zeroHat C) (zeroHat_le_dual C)
      (StabCode.distGE_iff_frame.1 hd) h₂P h₂C φ.zero (by omega))

/-- **Section 13.1.3, the CSS Bell pair: PPP.** -/
theorem cssBellPrep_isPPP {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1))
    {A₁ : PrepGadget ι Φ₁} {A₂ : PrepGadget ι Φ₂}
    (h₁P : A₁.IsPPP C.toStabCode.hat t) (h₁C : A₁.IsPCP (plusHat C) t)
    (h₂P : A₂.IsPPP C.toStabCode.hat t) (h₂C : A₂.IsPCP (zeroHat C) t) :
    (cssBellPrep A₁ A₂).IsPPP C.toStabCode.hat t := by
  intro φ hφ
  obtain ⟨w₁, w₂, hw₁, hw₂, hm⟩ := cssBellPrep_decomp hd h₁P h₁C h₂P h₂C φ hφ
  exact ⟨⟨w₁, hw₁, hm.1⟩, ⟨w₂, hw₂, hm.2.1⟩⟩

/-- **Section 13.1.3, the CSS Bell pair: PCP** for the encoded Bell pair `bellHat`. -/
theorem cssBellPrep_isPCP {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1))
    {A₁ : PrepGadget ι Φ₁} {A₂ : PrepGadget ι Φ₂}
    (h₁P : A₁.IsPPP C.toStabCode.hat t) (h₁C : A₁.IsPCP (plusHat C) t)
    (h₂P : A₂.IsPPP C.toStabCode.hat t) (h₂C : A₂.IsPCP (zeroHat C) t) :
    (cssBellPrep A₁ A₂).IsPCP (bellHat C.toStabCode.hat) t := by
  intro φ hφ
  obtain ⟨w₁, w₂, hw₁, hw₂, hm⟩ := cssBellPrep_decomp hd h₁P h₁C h₂P h₂C φ hφ
  exact ⟨w₁, w₂, hw₁.trans hφ, hw₂.trans hφ, hm⟩

/-- **Knill EC for CSS codes with verified ancillas.** Knill error correction whose Bell pair is
made from Shor-verified `|+̄⟩` and `|0̄⟩` and a transversal `CNOT` is a fault-tolerant EC gadget. -/
theorem knillEC_cssBell_isFTEC {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1))
    {A₁ : PrepGadget ι Φ₁} {A₂ : PrepGadget ι Φ₂}
    (h₁P : A₁.IsPPP C.toStabCode.hat t) (h₁C : A₁.IsPCP (plusHat C) t)
    (h₂P : A₂.IsPPP C.toStabCode.hat t) (h₂C : A₂.IsPCP (zeroHat C) t) :
    (knillEC C.toStabCode.hat (Subtype.val : C.toStabCode.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) (cssBellPrep A₁ A₂)).IsFTEC C.toStabCode.hat t :=
  knillEC_isFTEC C.toStabCode.hat_le_dual (span_range_subtype_val _)
    (StabCode.distGE_iff_frame.1 hd) (isSympDecoder_minWeightSympDecoder _ t)
    (cssBellPrep_isPPP hd h₁P h₁C h₂P h₂C) (cssBellPrep_isPCP hd h₁P h₁C h₂P h₂C)

end CSS

end PauliFrame
