/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Hilbert.Measurement
import FTQCLean.FT.Flag.Correction.RepeatedSyndromes
import FTQCLean.FT.Gadget.Hilbert.ECCircuits

/-!
# Flag error correction in Hilbert space

`FTQCLean.FT.Flag.Correction.RepeatedSyndromes` proves that flag error correction with repeated
syndromes (`PauliFrame.flagFTEC`, Chao and Reichardt) is a fault-tolerant EC gadget for one fault in
the Pauli-frame model. This file builds the protocol as a Hilbert-space circuit from the flagged
measurement circuits of `FTQCLean.FT.Flag.Hilbert.Measurement` and proves that its Pauli branches
realize the frame gadget, so that the Hilbert ECRP and ECCP hold under arbitrary CP faults at the
locations of a fault path.

## The adaptive protocol

The protocol is adaptive: whether a third round of measurements runs depends on the records of
the first two. A round (`FlagHilbert.roundCircuit`) measures the generators `0, …, m - 1` with
their flagged measurement circuits in a row. With the outcome records `o i j` and the flag
records `r i j` of measurement `j` of round `i`:

* round 3 is skipped (`FlagHilbert.FlagSkip`) when round 1 raised a flag, or when neither round
  raised a flag and their syndromes agree. The circuit is then `FlagHilbert.flag2Circuit`: rounds
  1 and 2 and the correction `δ (first flag of round 1) (syndrome of round 2)`;
* otherwise the circuit is `FlagHilbert.flag3Circuit`: rounds 1, 2 and 3 and the correction
  `δ (first flag of round 2) (syndrome of round 3)`.

For each record exactly one of the two circuits runs, and the theorems below hold for that one.
A Pauli branch of the two-round circuit realizes the frame gadget with a fault-free third round.

## Main statements

* `PauliFrame.FlagHilbert.flagFTECCore_of_skip`, `PauliFrame.FlagHilbert.flagFTECCore_of_run`:
  the frame gadget applies the correction of the executed circuit when its branches report the
  records.
* `PauliFrame.FlagHilbert.flag2Circuit_realizesEC`,
  `PauliFrame.FlagHilbert.flag3Circuit_realizesEC`: the Pauli branches of the executed circuit
  realize `flagFTEC`.
* `PauliFrame.FlagHilbert.flag2Circuit_hilbert_isFTECH`,
  `PauliFrame.FlagHilbert.flag3Circuit_hilbert_isFTECH`: for a code of distance at least `3`
  for which the frame gadget is fault-tolerant, the Kraus operators of the executed circuit with
  arbitrary CP faults satisfy the Hilbert ECRP and ECCP for one fault.

Source: R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329; D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Definitions 10.17–10.18, Theorem 10.1.
-/

open Finset Matrix

namespace PauliFrame

namespace FlagHilbert

open ECCircuit MeasCircuit CatMeasCircuit AncCircuit

/-! ### Records of flags -/

section Records

open Classical in
/-- The first flagged measurement of a round of `m` measurements in the flag records `r`. -/
noncomputable def recFirst (m : ℕ) (r : ℕ → F2) : Option ℕ :=
  if h : ∃ j, j < m ∧ r j ≠ 0 then some (Nat.find h) else none

variable {ι : Type*} [Fintype ι] {β : Type*}

/-- The first flag of a round whose branches report the flag records `r`. -/
theorem firstFlag_eq_recFirst {G : ℕ → LocationFlagGadget ι β} {m : ℕ} {ψ : ℕ → β} {r : ℕ → F2}
    (h : ∀ j < m, (G j).flag (ψ j) = r j) : firstFlag G m ψ = recFirst m r := by
  classical
  have hiff : ∀ j, (j < m ∧ (G j).flag (ψ j) ≠ 0) ↔ (j < m ∧ r j ≠ 0) := fun j =>
    ⟨fun ⟨hj, hf⟩ => ⟨hj, h j hj ▸ hf⟩, fun ⟨hj, hf⟩ => ⟨hj, (h j hj).symm ▸ hf⟩⟩
  by_cases hex : ∃ j, j < m ∧ r j ≠ 0
  · have hex' : ∃ j, j < m ∧ (G j).flag (ψ j) ≠ 0 :=
      let ⟨j, hj⟩ := hex
      ⟨j, (hiff j).2 hj⟩
    simp only [firstFlag, recFirst, hex, hex', dite_true, Option.some.injEq]
    exact le_antisymm (Nat.find_min' _ ((hiff _).2 (Nat.find_spec hex)))
      (Nat.find_min' _ ((hiff _).1 (Nat.find_spec hex')))
  · have hex' : ¬ ∃ j, j < m ∧ (G j).flag (ψ j) ≠ 0 := fun ⟨j, hj⟩ => hex ⟨j, (hiff j).1 hj⟩
    simp only [firstFlag, recFirst, hex, hex', dite_false]

/-- **Round 3 is skipped** when round 1 raised a flag, or when neither of rounds 1 and 2 raised
a flag and their syndromes agree. -/
def FlagSkip (m : ℕ) (o r : ℕ → ℕ → F2) : Prop :=
  recFirst m (r 0) ≠ none ∨ (recFirst m (r 1) = none ∧ ∀ j < m, o 0 j = o 1 j)

variable {m : ℕ} {G : ℕ → LocationFlagGadget ι β} {δ : Option ℕ → (Fin m → F2) → Symp ι F2}
  {e : Symp ι F2} {ψ₁ ψ₂ ψ₃ : ℕ → β} {o r : ℕ → ℕ → F2}

/-- **The frame gadget with round 3 skipped** applies the correction by the first flag of
round 1 and the syndrome of round 2 after rounds 1 and 2, when its branches report the records.
-/
theorem flagFTECCore_of_skip (hb₁ : ∀ j : Fin m, flagBits G m e ψ₁ j = o 0 j)
    (hf₁ : ∀ j < m, (G j).flag (ψ₁ j) = r 0 j)
    (hb₂ : ∀ j : Fin m, flagBits G m (locationFlagTraj G e ψ₁ m) ψ₂ j = o 1 j)
    (hf₂ : ∀ j < m, (G j).flag (ψ₂ j) = r 1 j) (hskip : FlagSkip m o r) (w : Symp ι F2) :
    flagFTECCore G m δ e ⟨ψ₁, ψ₂, ψ₃, w⟩ =
      locationFlagTraj G (locationFlagTraj G e ψ₁ m) ψ₂ m + δ (recFirst m (r 0))
        (fun j => o 1 j) := by
  have hbits₂ : flagBits G m (locationFlagTraj G e ψ₁ m) ψ₂ = fun j : Fin m => o 1 j := funext hb₂
  cases h0 : recFirst m (r 0) with
  | some j =>
    simp only [flagFTECCore, firstFlag_eq_recFirst hf₁, h0, hbits₂]
  | none =>
    obtain ⟨h1, ho⟩ := hskip.resolve_left (by simp [h0])
    have hbits : flagBits G m e ψ₁ = flagBits G m (locationFlagTraj G e ψ₁ m) ψ₂ :=
      funext fun j => by rw [hb₁, hb₂, ho j j.isLt]
    simp only [flagFTECCore, firstFlag_eq_recFirst hf₁, firstFlag_eq_recFirst hf₂, h0, h1,
      hbits, ↓reduceIte, hbits₂]

/-- **The frame gadget with round 3 run** applies the correction by the first flag of round 2
and the syndrome of round 3 after all three rounds, when its branches report the records. -/
theorem flagFTECCore_of_run (hb₁ : ∀ j : Fin m, flagBits G m e ψ₁ j = o 0 j)
    (hf₁ : ∀ j < m, (G j).flag (ψ₁ j) = r 0 j)
    (hb₂ : ∀ j : Fin m, flagBits G m (locationFlagTraj G e ψ₁ m) ψ₂ j = o 1 j)
    (hf₂ : ∀ j < m, (G j).flag (ψ₂ j) = r 1 j)
    (hb₃ : ∀ j : Fin m, flagBits G m (locationFlagTraj G (locationFlagTraj G e ψ₁ m) ψ₂ m) ψ₃ j =
        o 2 j)
    (hrun : ¬ FlagSkip m o r) (w : Symp ι F2) :
    flagFTECCore G m δ e ⟨ψ₁, ψ₂, ψ₃, w⟩ =
      locationFlagTraj G (locationFlagTraj G (locationFlagTraj G e ψ₁ m) ψ₂ m) ψ₃ m +
        δ (recFirst m (r 1)) (fun j => o 2 j) := by
  have hbits₃ : flagBits G m (locationFlagTraj G (locationFlagTraj G e ψ₁ m) ψ₂ m) ψ₃ =
      fun j : Fin m => o 2 j :=
    funext hb₃
  simp only [FlagSkip, not_or, not_and, ne_eq, not_not] at hrun
  obtain ⟨h0, hne⟩ := hrun
  cases h1 : recFirst m (r 1) with
  | some j =>
    simp only [flagFTECCore, firstFlag_eq_recFirst hf₁, firstFlag_eq_recFirst hf₂, h0, h1,
      hbits₃]
  | none =>
    have hbits : flagBits G m e ψ₁ ≠ flagBits G m (locationFlagTraj G e ψ₁ m) ψ₂ := fun h =>
      hne h1 fun j hj => by rw [← hb₁ ⟨j, hj⟩, ← hb₂ ⟨j, hj⟩, h]
    simp only [flagFTECCore, firstFlag_eq_recFirst hf₁, firstFlag_eq_recFirst hf₂, h0, h1,
      hbits, ↓reduceIte, hbits₃]

end Records

/-! ### A flagged round -/

section Round

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

omit [DecidableEq ι] in
/-- The trajectory through the frame transitions of flagged gadgets is `locationFlagTraj`. -/
theorem genTraj_eq_flagTraj {β : Type*} (G : ℕ → LocationFlagGadget ι β) (e : Symp ι F2)
    (ψ : ℕ → β) :
    ∀ n, genTraj (fun j => (G j).out) e ψ n = locationFlagTraj G e ψ n
  | 0 => rfl
  | n + 1 => by
    change (G n).out (genTraj _ e ψ n) (ψ n) = (G n).out (locationFlagTraj G e ψ n) (ψ n)
    rw [genTraj_eq_flagTraj G e ψ n]

/-- **A flagged round** in Hilbert space: the flagged measurement circuits of the generators
`0, …, m - 1` in a row, with the outcome records `o j` and the flag records `r j`. -/
noncomputable def roundCircuit (H : ℕ → FlagHCircuit ι w) (hS : ScheduleOK w) (m : ℕ)
    (o r : ℕ → F2) :
    LocGadget (ι ⊕ Fin 2) (SeqLoc (FLoc w) m) (Matrix (ι → F2) (ι → F2) ℂ) :=
  seqGadget (fun j => (H j).flagMeasCircuit hS (o j) (r j)) m

/-- **The Pauli branches of a flagged round realize the frame trajectory** `locationFlagTraj` of the
gadgets `(H j).C.gadget` on states fixed by the measured operators, consistently with the records:
a nonzero branch reports the outcomes `o` and the flags `r`. -/
theorem roundCircuit_realizes (H : ℕ → FlagHCircuit ι w) (hS : ScheduleOK w)
    {X : Set ((ι → F2) → ℂ)} (hX : ∀ j, ∀ χ ∈ X, Pauli.toMatrix (H j).measOp *ᵥ χ = χ) (m : ℕ)
    (o r : ℕ → F2) {Φ : Finset (SeqLoc (FLoc w) m)} {P : SeqLoc (FLoc w) m → Pauli (ι ⊕ Fin 2)}
    (hP : (roundCircuit H hS m o r).IsPauliFault Φ P) :
    RealizesTr X (fun e ψ => locationFlagTraj (fun j => (H j).C.gadget) e ψ m)
      (fun e ψ => (∀ j : Fin m, flagBits (fun j => (H j).C.gadget) m e ψ j = o j) ∧
        ∀ j < m, (H j).C.gadget.flag (ψ j) = r j)
      (flagFaults (fun j => (H j).C.gadget) m) Φ.card
      ((roundCircuit H hS m o r).pauliBranch P) := by
  have : Nonempty (FLoc w → LocFault) := ⟨0⟩
  have h := seqGadget_realizesTr X (fun j => (H j).flagMeasCircuit hS (o j) (r j))
    (fun j => (H j).C.gadget.out)
    (fun j e φ => (H j).C.gadget.bit e φ = o j ∧ (H j).C.gadget.flag φ = r j)
    (fun j => (H j).C.gadget.faults)
    (fun j _ _ hP' => (H j).flagMeasCircuit_realizes hS (o j) (r j) (hX j) hP') m hP
  intro e
  obtain ⟨ψ, hψ, c, hok, hχ⟩ := h e
  refine ⟨ψ, hψ, c, fun hc => ⟨fun j => ?_, fun j hj => (hok hc j hj).2⟩, fun χ hχX => ?_⟩
  · have := (hok hc j j.isLt).1
    rw [genTraj_eq_flagTraj] at this
    exact this
  · have := hχ χ hχX
    simp only [genTraj_eq_flagTraj] at this
    exact this

/-- A fault-free round has no faults. -/
theorem flagFaults_zero (H : ℕ → FlagHCircuit ι w) (m : ℕ) :
    flagFaults (fun j => (H j).C.gadget) m (fun _ => 0) = 0 := by
  simp [flagFaults, LocationFlagCircuit.gadget]

end Round

/-! ### The two- and three-round circuits -/

section Circuits

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- **Flag EC with round 3 skipped** in Hilbert space: rounds 1 and 2 with the records `o 0, r 0`
and `o 1, r 1`, then the transversal correction by the first flag of round 1 and the syndrome of
round 2. -/
noncomputable def flag2Circuit (H : ℕ → FlagHCircuit ι w) (hS : ScheduleOK w) (m : ℕ)
    (δ : Option ℕ → (Fin m → F2) → Symp ι F2) (o r : ℕ → ℕ → F2) :
    LocGadget (ι ⊕ Fin 2) ((SeqLoc (FLoc w) m ⊕ SeqLoc (FLoc w) m) ⊕ ι)
      (Matrix (ι → F2) (ι → F2) ℂ) :=
  thenGadget (thenGadget (roundCircuit H hS m (o 0) (r 0)) (roundCircuit H hS m (o 1) (r 1)))
    (corrGadget (δ (recFirst m (r 0)) (fun j => o 1 j)))

/-- **Flag EC with round 3 run** in Hilbert space: rounds 1, 2 and 3 with the records `o i, r i`,
then the transversal correction by the first flag of round 2 and the syndrome of round 3. -/
noncomputable def flag3Circuit (H : ℕ → FlagHCircuit ι w) (hS : ScheduleOK w) (m : ℕ)
    (δ : Option ℕ → (Fin m → F2) → Symp ι F2) (o r : ℕ → ℕ → F2) :
    LocGadget (ι ⊕ Fin 2)
      (((SeqLoc (FLoc w) m ⊕ SeqLoc (FLoc w) m) ⊕ SeqLoc (FLoc w) m) ⊕ ι)
      (Matrix (ι → F2) (ι → F2) ℂ) :=
  thenGadget (thenGadget (thenGadget (roundCircuit H hS m (o 0) (r 0))
    (roundCircuit H hS m (o 1) (r 1))) (roundCircuit H hS m (o 2) (r 2)))
    (corrGadget (δ (recFirst m (r 1)) (fun j => o 2 j)))

/-- **The Pauli branches of flag EC with round 3 skipped realize the frame gadget** `flagFTEC`,
with a fault-free third round, for records that skip round 3. The measured operators are elements
of the stabilizer `S`. -/
theorem flag2Circuit_realizesEC (S : StabCode ι) (H : ℕ → FlagHCircuit ι w) (hS : ScheduleOK w)
    (hM : ∀ j, (H j).measOp ∈ S) (m : ℕ) (δ : Option ℕ → (Fin m → F2) → Symp ι F2)
    {o r : ℕ → ℕ → F2} (hskip : FlagSkip m o r)
    {Φ : Finset ((SeqLoc (FLoc w) m ⊕ SeqLoc (FLoc w) m) ⊕ ι)}
    {P : (SeqLoc (FLoc w) m ⊕ SeqLoc (FLoc w) m) ⊕ ι → Pauli (ι ⊕ Fin 2)}
    (hP : (flag2Circuit H hS m δ o r).IsPauliFault Φ P) :
    RealizesEC S (flagFTEC (fun j => (H j).C.gadget) m δ) Φ.card
      ((flag2Circuit H hS m δ o r).pauliBranch P) := by
  have hX : ∀ j, ∀ χ ∈ S.codeSpace, Pauli.toMatrix (H j).measOp *ᵥ χ = χ := fun j χ hχ =>
    StabCode.mem_codeSpace.1 hχ _ (hM j)
  have hfull := thenGadget_realizes (X := S.codeSpace)
    (fun _ _ h => thenGadget_realizes (fun _ _ h₁ => roundCircuit_realizes H hS hX m _ _ h₁)
      (fun _ _ h₂ => roundCircuit_realizes H hS hX m _ _ h₂) h)
    (fun _ _ h => corrGadget_realizes S.codeSpace _ h) hP
  intro E
  obtain ⟨⟨⟨ψ₁, ψ₂⟩, wc⟩, hf, c, hok, hχ⟩ := hfull E.toSymp
  obtain ⟨μ, hμ⟩ := toMatrix_eq_smul_ofSymp E
  refine ⟨⟨ψ₁, ψ₂, fun _ => 0, wc⟩, ?_, μ * c, fun χ hχS => ?_⟩
  · change flagFaults _ m ψ₁ + flagFaults _ m ψ₂ + flagFaults _ m (fun _ => 0) +
      Symp.weight wc ≤ Φ.card
    rw [flagFaults_zero]
    exact le_of_eq_of_le (by ring) hf
  · rw [hμ, Matrix.smul_mulVec, Matrix.mulVec_smul, ← frameState]
    have hχ' : (flag2Circuit H hS m δ o r).pauliBranch P *ᵥ frameState E.toSymp χ = _ :=
      hχ χ hχS
    rw [hχ', smul_smul]
    by_cases hc : c = 0
    · rw [hc, mul_zero, zero_smul, zero_smul]
    · obtain ⟨⟨⟨hb₁, hf₁⟩, hb₂, hf₂⟩, -⟩ := hok hc
      congr 2
      change _ + _ + wc = flagFTECCore _ m δ E.toSymp ⟨ψ₁, ψ₂, fun _ => 0, wc⟩ + wc
      rw [flagFTECCore_of_skip hb₁ hf₁ hb₂ hf₂ hskip]

/-- **The Pauli branches of flag EC with round 3 run realize the frame gadget** `flagFTEC`, for
records that do not skip round 3. The measured operators are elements of the stabilizer `S`. -/
theorem flag3Circuit_realizesEC (S : StabCode ι) (H : ℕ → FlagHCircuit ι w) (hS : ScheduleOK w)
    (hM : ∀ j, (H j).measOp ∈ S) (m : ℕ) (δ : Option ℕ → (Fin m → F2) → Symp ι F2)
    {o r : ℕ → ℕ → F2} (hrun : ¬ FlagSkip m o r)
    {Φ : Finset (((SeqLoc (FLoc w) m ⊕ SeqLoc (FLoc w) m) ⊕ SeqLoc (FLoc w) m) ⊕ ι)}
    {P : ((SeqLoc (FLoc w) m ⊕ SeqLoc (FLoc w) m) ⊕ SeqLoc (FLoc w) m) ⊕ ι → Pauli (ι ⊕ Fin 2)}
    (hP : (flag3Circuit H hS m δ o r).IsPauliFault Φ P) :
    RealizesEC S (flagFTEC (fun j => (H j).C.gadget) m δ) Φ.card
      ((flag3Circuit H hS m δ o r).pauliBranch P) := by
  have hX : ∀ j, ∀ χ ∈ S.codeSpace, Pauli.toMatrix (H j).measOp *ᵥ χ = χ := fun j χ hχ =>
    StabCode.mem_codeSpace.1 hχ _ (hM j)
  have hfull := thenGadget_realizes (X := S.codeSpace)
    (fun _ _ h => thenGadget_realizes
      (fun _ _ h' => thenGadget_realizes (fun _ _ h₁ => roundCircuit_realizes H hS hX m _ _ h₁)
        (fun _ _ h₂ => roundCircuit_realizes H hS hX m _ _ h₂) h')
      (fun _ _ h₃ => roundCircuit_realizes H hS hX m _ _ h₃) h)
    (fun _ _ h => corrGadget_realizes S.codeSpace _ h) hP
  intro E
  obtain ⟨⟨⟨⟨ψ₁, ψ₂⟩, ψ₃⟩, wc⟩, hf, c, hok, hχ⟩ := hfull E.toSymp
  obtain ⟨μ, hμ⟩ := toMatrix_eq_smul_ofSymp E
  refine ⟨⟨ψ₁, ψ₂, ψ₃, wc⟩, hf, μ * c, fun χ hχS => ?_⟩
  rw [hμ, Matrix.smul_mulVec, Matrix.mulVec_smul, ← frameState]
  have hχ' : (flag3Circuit H hS m δ o r).pauliBranch P *ᵥ frameState E.toSymp χ = _ :=
    hχ χ hχS
  rw [hχ', smul_smul]
  by_cases hc : c = 0
  · rw [hc, mul_zero, zero_smul, zero_smul]
  · obtain ⟨⟨⟨⟨hb₁, hf₁⟩, hb₂, hf₂⟩, hb₃, -⟩, -⟩ := hok hc
    congr 2
    change _ + _ + wc = flagFTECCore _ m δ E.toSymp ⟨ψ₁, ψ₂, ψ₃, wc⟩ + wc
    rw [flagFTECCore_of_run hb₁ hf₁ hb₂ hf₂ hb₃ hrun]

/-- **Flag EC in Hilbert space with arbitrary CP faults, round 3 skipped.** Let the flagged
measurement circuits `H j` with the schedule `hS` measure elements of the stabilizer of a code `S`
of distance at least `3`, and let the frame gadget `flagFTEC` of their frame gadgets with the
decoder `δ` be fault-tolerant for one fault. For all records that skip round 3, every fault path
`Φ` of the two-round circuit and every choice of Kraus operators of arbitrary CP maps at the
locations of `Φ`, the Kraus operator of the noisy circuit satisfies the Hilbert ECRP and ECCP
with `#Φ` faults, for every frame of least weight of the code. -/
theorem flag2Circuit_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode ι} (H : ℕ → FlagHCircuit ι w)
    (hS : ScheduleOK w) (hM : ∀ j, (H j).measOp ∈ S) {m : ℕ}
    {δ : Option ℕ → (Fin m → F2) → Symp ι F2} (hd : S.DistGE 3)
    (hFT : (flagFTEC (fun j => (H j).C.gadget) m δ).IsFTEC S.hat 1)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hskip : FlagSkip m o r)
    {Φ : Finset ((SeqLoc (FLoc w) m ⊕ SeqLoc (FLoc w) m) ⊕ ι)}
    {A : (SeqLoc (FLoc w) m ⊕ SeqLoc (FLoc w) m) ⊕ ι → Type*}
    {K : ∀ l, A l → Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ}
    (hK : (flag2Circuit H hS m δ o r).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag2Circuit H hS m δ o r).krausOp K a) Φ.card :=
  isFTECH_of_realizesEC' (t := 1) _ F z hMin hd hFT
    (fun _ hPf => flag2Circuit_realizesEC S H hS hM m δ hskip hPf) (hK a)

/-- **Flag EC in Hilbert space with arbitrary CP faults, round 3 run.** As
`flag2Circuit_hilbert_isFTECH`, for the records that do not skip round 3 and the three-round
circuit. -/
theorem flag3Circuit_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode ι} (H : ℕ → FlagHCircuit ι w)
    (hS : ScheduleOK w) (hM : ∀ j, (H j).measOp ∈ S) {m : ℕ}
    {δ : Option ℕ → (Fin m → F2) → Symp ι F2} (hd : S.DistGE 3)
    (hFT : (flagFTEC (fun j => (H j).C.gadget) m δ).IsFTEC S.hat 1)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hrun : ¬ FlagSkip m o r)
    {Φ : Finset (((SeqLoc (FLoc w) m ⊕ SeqLoc (FLoc w) m) ⊕ SeqLoc (FLoc w) m) ⊕ ι)}
    {A : ((SeqLoc (FLoc w) m ⊕ SeqLoc (FLoc w) m) ⊕ SeqLoc (FLoc w) m) ⊕ ι → Type*}
    {K : ∀ l, A l → Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ}
    (hK : (flag3Circuit H hS m δ o r).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag3Circuit H hS m δ o r).krausOp K a) Φ.card :=
  isFTECH_of_realizesEC' (t := 1) _ F z hMin hd hFT
    (fun _ hPf => flag3Circuit_realizesEC S H hS hM m δ hrun hPf) (hK a)

end Circuits

end FlagHilbert

end PauliFrame
