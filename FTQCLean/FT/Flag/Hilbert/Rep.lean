/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Hilbert.EC
import FTQCLean.FT.Flag.Correction.RepEC

/-!
# Repeated flag error correction in Hilbert space

`FTQCLean.FT.Flag.Correction.RepEC` proves that repeated flag error correction
(`PauliFrame.flagRepEC`, a variant of the protocol of Chamberland and Beverland) is a fault-tolerant
EC gadget for `t` faults in the Pauli-frame model, given `t`-flag circuits and a decoder for the
flag error sets. This file builds the protocol as a Hilbert-space circuit from the flagged
measurement circuits of `FTQCLean.FT.Flag.Hilbert.Measurement` and proves that its Pauli branches
realize the frame gadget, so that the Hilbert ECRP and ECCP hold under arbitrary CP faults at the
locations of a fault path.

## The adaptive protocol

The number of rounds depends on the records. With the outcome records `o i j` and the flag
records `r i j` of measurement `j` of round `i`, the stopping rule is evaluated on the records
(`FlagHilbert.RecStop`): stop after round `k` when the last `t + 1 - m` rounds raised no flag and
reported the same outcomes, `m` the number of flags in the rounds `0, …, k`. The executed circuit
(`FlagHilbert.repCircuit`) runs the rounds up to the first stop, at most `N`, and the transversal
correction `δ (flags) (outcomes of the stopping round)`.

A branch of the frame gadget that reports the records takes the same decisions: its flags and
syndromes are the records, so it stops after the same round (`FlagHilbert.frStopAt_eq`) and applies
the same correction (`FlagHilbert.flagRepCore_eq`); the rounds after the stop are fault-free.

## Main statements

* `PauliFrame.FlagHilbert.repCircuit_realizesEC`: the Pauli branches of the executed circuit
  realize `flagRepEC`.
* `PauliFrame.FlagHilbert.repCircuit_hilbert_isFTECH`: for a code of distance at least
  `2 t + 1` for which the frame gadget is fault-tolerant for `t` faults, the Kraus operators of the
  executed circuit with arbitrary CP faults satisfy the Hilbert ECRP and ECCP for `t` faults.

Sources: C. Chamberland and M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246, Section 3.1; D. Gottesman, *Surviving as
a Quantum Computer in a Classical World* (draft of 31 March 2026), Definitions 10.17–10.18.
-/

open Finset Matrix

namespace PauliFrame

namespace FlagHilbert

open ECCircuit MeasCircuit CatMeasCircuit AncCircuit

/-! ### The stopping rule on the records -/

section RepRecords

/-- The flagged measurements of round `i` in the flag records `r`. -/
def recFlags (m : ℕ) (r : ℕ → ℕ → F2) (i : ℕ) : List ℕ :=
  (List.range m).filter fun j => r i j ≠ 0

/-- The flagged measurements of the rounds `0, …, n - 1` in the flag records, in order. -/
def recFlagsUpto (m : ℕ) (r : ℕ → ℕ → F2) : ℕ → List ℕ
  | 0 => []
  | n + 1 => recFlagsUpto m r n ++ recFlags m r n

/-- The length of the stopping window after round `k` in the records. -/
def recWin (m : ℕ) (r : ℕ → ℕ → F2) (t k : ℕ) : ℕ := t + 1 - (recFlagsUpto m r (k + 1)).length

/-- **The stopping rule on the records** after round `k`: the last `recWin` rounds raised no flag
and reported the outcomes of round `k`. -/
def RecStop (m : ℕ) (o r : ℕ → ℕ → F2) (t k : ℕ) : Prop :=
  recWin m r t k ≤ k + 1 ∧ ∀ i, k + 1 - recWin m r t k ≤ i → i ≤ k →
    recFlags m r i = [] ∧ ∀ j < m, o i j = o k j

open Classical in
/-- The round after which the protocol stops, among the first `N`, in the records. -/
noncomputable def recStopAt (m : ℕ) (o r : ℕ → ℕ → F2) (t N : ℕ) : Option ℕ :=
  if h : ∃ k, k < N ∧ RecStop m o r t k then some (Nat.find h) else none

/-- The number of executed rounds. -/
noncomputable def recRounds (m : ℕ) (o r : ℕ → ℕ → F2) (t N : ℕ) : ℕ :=
  match recStopAt m o r t N with
  | some k => k + 1
  | none => N

/-- The executed correction: the decoder at the flags and the outcomes of the stopping round, or
none when the protocol does not stop. -/
noncomputable def recCorr {ι : Type*} [Fintype ι] (m : ℕ) (δ : List ℕ → (Fin m → F2) → Symp ι F2)
    (o r : ℕ → ℕ → F2) (t N : ℕ) : Symp ι F2 :=
  match recStopAt m o r t N with
  | some k => δ (recFlagsUpto m r (k + 1)) (fun j => o k j)
  | none => 0

theorem recRounds_le (m : ℕ) (o r : ℕ → ℕ → F2) (t N : ℕ) : recRounds m o r t N ≤ N := by
  classical
  unfold recRounds recStopAt
  split_ifs with h
  · exact Nat.find_spec h |>.1
  · exact le_rfl

end RepRecords

/-! ### Branches that report the records -/

section Match

variable {ι : Type*} [Fintype ι] {β : Type*} {G : ℕ → LocationFlagGadget ι β} {m : ℕ}
  {o r : ℕ → ℕ → F2} {e : Symp ι F2} {ρ : ℕ → ℕ → β}

/-- A round reports the records `o i`, `r i`. -/
def RoundOK (G : ℕ → LocationFlagGadget ι β) (m : ℕ) (o r : ℕ → ℕ → F2) (i : ℕ) (x : Symp ι F2)
    (ψ : ℕ → β) : Prop :=
  (∀ j : Fin m, flagBits G m x ψ j = o i j) ∧ ∀ j < m, (G j).flag (ψ j) = r i j

theorem roundFlagList_eq_recFlags {ψ : ℕ → β} {i : ℕ} (h : ∀ j < m, (G j).flag (ψ j) = r i j) :
    roundFlagList G m ψ = recFlags m r i := by
  unfold roundFlagList recFlags
  exact List.filter_congr fun j hj => by rw [h j (List.mem_range.1 hj)]

variable {n : ℕ} (hok : ∀ i < n, RoundOK G m o r i (frTraj G m e ρ i) (ρ i))
include hok

theorem frFlags_eq {i : ℕ} (hi : i < n) : frFlags G m ρ i = recFlags m r i :=
  roundFlagList_eq_recFlags (hok i hi).2

theorem frSyn_eq {i : ℕ} (hi : i < n) : frSyn G m e ρ i = fun j : Fin m => o i j :=
  funext (hok i hi).1

theorem flagsFrom_eq : ∀ k ≤ n, flagsFrom G m ρ 0 k = recFlagsUpto m r k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [flagsFrom_succ, recFlagsUpto, flagsFrom_eq k (by omega), zero_add,
      frFlags_eq hok (by omega)]

theorem frStop_iff {t k : ℕ} (hk : k < n) : FRStop G m e ρ t k ↔ RecStop m o r t k := by
  have hw : frWin G m ρ t k = recWin m r t k := by
    rw [frWin, recWin, flagsFrom_eq hok (k + 1) hk]
  unfold FRStop RecStop
  rw [hw]
  refine and_congr Iff.rfl (forall_congr' fun i => imp_congr_right fun _ =>
    imp_congr_right fun hik => ?_)
  rw [frFlags_eq hok (by omega), frSyn_eq hok (by omega), frSyn_eq hok hk]
  refine and_congr Iff.rfl ⟨fun h j hj => congrFun h ⟨j, hj⟩, fun h => funext fun j => h j j.isLt⟩

omit hok in
/-- The frame after `n` rounds only depends on the first `n` rounds. -/
theorem frTraj_congr {ρ' : ℕ → ℕ → β} :
    ∀ k, (∀ i < k, ρ i = ρ' i) → frTraj G m e ρ k = frTraj G m e ρ' k
  | 0, _ => rfl
  | k + 1, h => by
    change locationFlagTraj G (frTraj G m e ρ k) (ρ k) m = locationFlagTraj G (frTraj G m e ρ' k)
        (ρ' k) m
    rw [frTraj_congr k fun i hi => h i (by omega), h k (by omega)]

/-- **A branch that reports the records stops after the same round.** -/
theorem frStopAt_eq {t N : ℕ} (hn : n = recRounds m o r t N) :
    frStopAt G m e ρ t N = recStopAt m o r t N := by
  classical
  by_cases hex : ∃ k, k < N ∧ RecStop m o r t k
  · have hR : recStopAt m o r t N = some (Nat.find hex) := by
      simp only [recStopAt, hex, dite_true]
    have hn' : n = Nat.find hex + 1 := by rw [hn, recRounds, hR]
    have hex' : ∃ k, k < N ∧ FRStop G m e ρ t k :=
      ⟨Nat.find hex, (Nat.find_spec hex).1,
        (frStop_iff hok (k := Nat.find hex) (by omega)).2 (Nat.find_spec hex).2⟩
    rw [hR]
    simp only [frStopAt, hex', dite_true, Option.some.injEq]
    have hle : Nat.find hex' ≤ Nat.find hex :=
      Nat.find_min' hex' ⟨(Nat.find_spec hex).1, (frStop_iff hok (k := Nat.find hex)
        (by omega)).2 (Nat.find_spec hex).2⟩
    refine le_antisymm hle (Nat.find_min' hex ⟨(Nat.find_spec hex').1,
      (frStop_iff hok (k := Nat.find hex') (by omega)).1 (Nat.find_spec hex').2⟩)
  · have hR : recStopAt m o r t N = none := by simp only [recStopAt, hex, dite_false]
    have hn' : n = N := by rw [hn, recRounds, hR]
    have hex' : ¬ ∃ k, k < N ∧ FRStop G m e ρ t k := fun ⟨k, hk, hs⟩ =>
      hex ⟨k, hk, (frStop_iff hok (k := k) (by omega)).1 hs⟩
    rw [hR]
    simp only [frStopAt, hex', dite_false]

/-- **A branch that reports the records applies the executed correction** after the executed
rounds. -/
theorem flagRepCore_eq {t N : ℕ} (δ : List ℕ → (Fin m → F2) → Symp ι F2)
    (hn : n = recRounds m o r t N) :
    flagRepCore G m δ t N e ρ = frTraj G m e ρ n + recCorr m δ o r t N := by
  have hs := frStopAt_eq hok hn
  unfold flagRepCore recCorr
  rw [hs]
  cases h : recStopAt m o r t N with
  | some k =>
    have hn' : n = k + 1 := by rw [hn, recRounds, h]
    simp only
    rw [hn', flagsFrom_eq hok (k + 1) (by omega), frSyn_eq hok (by omega)]
  | none =>
    have hn' : n = N := by rw [hn, recRounds, h]
    simp only
    rw [hn', add_zero]

end Match

/-! ### The circuit -/

section Circuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

omit [DecidableEq ι] in
/-- The trajectory through the rounds is `frTraj`. -/
theorem genTraj_eq_frTraj {β : Type*} (G : ℕ → LocationFlagGadget ι β) (m : ℕ) (e : Symp ι F2)
    (ρ : ℕ → ℕ → β) :
    ∀ n, genTraj (fun _ x ψ => locationFlagTraj G x ψ m) e ρ n = frTraj G m e ρ n
  | 0 => rfl
  | n + 1 => by
    change locationFlagTraj G (genTraj _ e ρ n) (ρ n) m = locationFlagTraj G (frTraj G m e ρ n)
        (ρ n) m
    rw [genTraj_eq_frTraj G m e ρ n]

/-- **Repeated flag error correction** in Hilbert space, for the records `o`, `r`: the flagged
rounds up to the stop in the records, at most `N`, then the transversal correction. -/
noncomputable def repCircuit (H : ℕ → FlagHCircuit ι w) (hS : ScheduleOK w) (m t N : ℕ)
    (δ : List ℕ → (Fin m → F2) → Symp ι F2) (o r : ℕ → ℕ → F2) :
    LocGadget (ι ⊕ Fin 2) (SeqLoc (SeqLoc (FLoc w) m) (recRounds m o r t N) ⊕ ι)
      (Matrix (ι → F2) (ι → F2) ℂ) :=
  thenGadget (seqGadget (fun i => roundCircuit H hS m (o i) (r i)) (recRounds m o r t N))
    (corrGadget (recCorr m δ o r t N))

/-- **The Pauli branches of repeated flag error correction realize the frame gadget**
`flagRepEC`, with fault-free rounds after the stop. The measured operators are elements of the
stabilizer `S`. -/
theorem repCircuit_realizesEC (S : StabCode ι) (H : ℕ → FlagHCircuit ι w) (hS : ScheduleOK w)
    (hM : ∀ j, (H j).measOp ∈ S) (m t N : ℕ) (δ : List ℕ → (Fin m → F2) → Symp ι F2)
    (o r : ℕ → ℕ → F2) {Φ : Finset (SeqLoc (SeqLoc (FLoc w) m) (recRounds m o r t N) ⊕ ι)}
    {P : SeqLoc (SeqLoc (FLoc w) m) (recRounds m o r t N) ⊕ ι → Pauli (ι ⊕ Fin 2)}
    (hP : (repCircuit H hS m t N δ o r).IsPauliFault Φ P) :
    RealizesEC S (flagRepEC (fun j => (H j).C.gadget) m δ t N) Φ.card
      ((repCircuit H hS m t N δ o r).pauliBranch P) := by
  set G : ℕ → LocationFlagGadget ι (FLoc w → LocFault) := fun j => (H j).C.gadget with hG
  have hX : ∀ j, ∀ χ ∈ S.codeSpace, Pauli.toMatrix (H j).measOp *ᵥ χ = χ := fun j χ hχ =>
    StabCode.mem_codeSpace.1 hχ _ (hM j)
  have : Nonempty (ℕ → FLoc w → LocFault) := ⟨fun _ _ => 0⟩
  have hfull := thenGadget_realizes (X := S.codeSpace)
    (fun _ _ h => seqGadget_realizesTr S.codeSpace (fun i => roundCircuit H hS m (o i) (r i))
      (fun _ x ψ => locationFlagTraj G x ψ m) (fun i x ψ => RoundOK G m o r i x ψ)
      (fun _ => flagFaults G m) (fun i _ _ h' => roundCircuit_realizes H hS hX m (o i) (r i) h')
      (recRounds m o r t N) h)
    (fun _ _ h => corrGadget_realizes S.codeSpace _ h) hP
  intro E
  obtain ⟨⟨ρ, wc⟩, hf, c, hok, hχ⟩ := hfull E.toSymp
  obtain ⟨μ, hμ⟩ := toMatrix_eq_smul_ofSymp E
  obtain ⟨n, hn⟩ : ∃ n, recRounds m o r t N = n := ⟨_, rfl⟩
  set ρ' : ℕ → ℕ → FLoc w → LocFault := fun i => if i < n then ρ i else fun _ => 0 with hρ'
  have hρρ' : ∀ i < n, ρ i = ρ' i := fun i hi => by simp only [hρ', hi, ↓reduceIte]
  have hρ0 : ∀ i, n ≤ i → ρ' i = fun _ => 0 := fun i hi => by
    simp only [hρ', show ¬ i < n by omega, ↓reduceIte]
  have hnN : n ≤ N := hn ▸ recRounds_le m o r t N
  refine ⟨⟨ρ', wc⟩, ?_, μ * c, fun χ hχS => ?_⟩
  · have hsum : ∑ i ∈ range N, flagFaults G m (ρ' i) = ∑ i ∈ range n, flagFaults G m (ρ i) := by
      rw [← Finset.sum_range_add_sum_Ico _ hnN, Finset.sum_eq_zero (s := Ico n N), add_zero]
      · exact Finset.sum_congr rfl fun i hi => by rw [hρρ' i (Finset.mem_range.1 hi)]
      · intro i hi
        rw [hρ0 i (Finset.mem_Ico.1 hi).1]
        exact flagFaults_zero H m
    have hf' : ∑ i ∈ range n, flagFaults G m (ρ i) + Symp.weight wc ≤ Φ.card := hn ▸ hf
    change ∑ i ∈ range N, flagFaults G m (ρ' i) + Symp.weight wc ≤ Φ.card
    rw [hsum]
    exact hf'
  · rw [hμ, Matrix.smul_mulVec, Matrix.mulVec_smul, ← frameState]
    have hχ' : (repCircuit H hS m t N δ o r).pauliBranch P *ᵥ frameState E.toSymp χ = _ :=
      hχ χ hχS
    rw [hχ', smul_smul]
    by_cases hc : c = 0
    · rw [hc, mul_zero, zero_smul, zero_smul]
    · obtain ⟨hrounds, -⟩ := hok hc
      have htr : ∀ k ≤ n, frTraj G m E.toSymp ρ k = frTraj G m E.toSymp ρ' k := fun k hk =>
        frTraj_congr k fun i hi => hρρ' i (by omega)
      have hok' : ∀ i < n, RoundOK G m o r i (frTraj G m E.toSymp ρ' i) (ρ' i) := by
        intro i hi
        have h1 : RoundOK G m o r i (genTraj (fun _ x ψ => locationFlagTraj G x ψ m) E.toSymp ρ i)
            (ρ i) := hrounds i (hn ▸ hi)
        rw [genTraj_eq_frTraj, htr i hi.le, hρρ' i hi] at h1
        exact h1
      congr 2
      change genTraj (fun _ x ψ => locationFlagTraj G x ψ m) E.toSymp ρ (recRounds m o r t N) +
        recCorr m δ o r t N + wc = flagRepCore G m δ t N E.toSymp ρ' + wc
      rw [flagRepCore_eq hok' δ hn.symm, genTraj_eq_frTraj, hn, htr n le_rfl]

/-- **Repeated flag error correction in Hilbert space with arbitrary CP faults.** Let the
flagged measurement circuits `H j` with the schedule `hS` measure elements of the stabilizer of a
code `S` of distance at least `2 t + 1`, and let the frame gadget `flagRepEC` of their frame
gadgets with the decoder `δ` be fault-tolerant for `t` faults. For all records, every fault path
`Φ` of the executed circuit and every choice of Kraus operators of arbitrary CP maps at the
locations of `Φ`, the Kraus operator of the noisy circuit satisfies the Hilbert ECRP and ECCP
with `#Φ` faults, for every frame of least weight of the code. -/
theorem repCircuit_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode ι} (H : ℕ → FlagHCircuit ι w)
    (hS : ScheduleOK w) (hM : ∀ j, (H j).measOp ∈ S) {m t N : ℕ}
    {δ : List ℕ → (Fin m → F2) → Symp ι F2} (hd : S.DistGE (2 * t + 1))
    (hFT : (flagRepEC (fun j => (H j).C.gadget) m δ t N).IsFTEC S.hat t)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (o r : ℕ → ℕ → F2) {Φ : Finset (SeqLoc (SeqLoc (FLoc w) m) (recRounds m o r t N) ⊕ ι)}
    {A : SeqLoc (SeqLoc (FLoc w) m) (recRounds m o r t N) ⊕ ι → Type*}
    {K : ∀ l, A l → Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ}
    (hK : (repCircuit H hS m t N δ o r).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z t ((repCircuit H hS m t N δ o r).krausOp K a) Φ.card :=
  isFTECH_of_realizesEC' (t := t) _ F z hMin hd hFT
    (fun _ hPf => repCircuit_realizesEC S H hS hM m t N δ o r hPf) (hK a)

end Circuit

end FlagHilbert

end PauliFrame
