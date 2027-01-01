/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Hilbert.Lookup
import FTQCLean.FT.Flag.Codes.Hamming
import FTQCLean.FT.Flag.Codes.ReedMuller
import FTQCLean.FT.Flag.Codes.Shor
import FTQCLean.FT.Flag.Codes.LocationSurface
import FTQCLean.FT.Flag.Codes.SteaneProtocol

/-!
# Flag error correction in Hilbert space for further codes

Instances of `PauliFrame.FlagHilbert.lookupFlag2_hilbert_isFTECH` and
`PauliFrame.FlagHilbert.lookupFlag3_hilbert_isFTECH` for the codes whose flag protocols with the
lookup decoder are checked by `decide` in the frame model: the `[[15, 7, 3]]` quantum Hamming code,
the `[[15, 1, 3]]` quantum Reed–Muller code, Shor's `[[9, 1, 3]]` code, the distance-three rotated
surface code on `Fin 9` (for every stabilizer with their stabilizer spaces, with any signs) and
the Steane code `Steane713.code`. For each: flagged Hilbert circuits above the frame circuits
measuring elements of the stabilizer exist, and the Kraus operators of flag error correction with
arbitrary CP faults satisfy the Hilbert ECRP and ECCP for one fault, whether round 3 is skipped or
run.

Source: R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329.
-/

open Finset Matrix

namespace PauliFrame

namespace FlagHilbert

open ECCircuit MeasCircuit CatMeasCircuit AncCircuit

/-! ### The `[[15, 7, 3]]` quantum Hamming code -/

section Hamming

open FlagHamming

theorem hamming_circ_mem (j : ℕ) : (circ j).pauli ∈ hammingV := by
  have h : circ j = circ (j % 8) := by simp only [circ, Nat.mod_mod]
  rw [h]
  exact Submodule.subset_span ⟨⟨j % 8, Nat.mod_lt _ (by norm_num)⟩, rfl⟩

/-- **Flagged Hilbert circuits for the `[[15, 7, 3]]` quantum Hamming code**, measuring elements of
the stabilizer. -/
theorem exists_hamming_flagHCircuits {S : StabCode (Fin 15)} (hSV : S.hat = hammingV) :
    ∃ H : ℕ → FlagHCircuit (Fin 15) 8, (∀ j, (H j).C = circ j) ∧ ∀ j, (H j).measOp ∈ S :=
  exists_flagHCircuits circ fun j => hSV ▸ hamming_circ_mem j

/-- **Flag error correction for the `[[15, 7, 3]]` quantum Hamming code in Hilbert space, round 3
skipped**, with two extra qubits, under arbitrary CP faults. -/
theorem hammingFlag2_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode (Fin 15)} (hSV : S.hat = hammingV)
    {H : ℕ → FlagHCircuit (Fin 15) 8}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hskip : FlagSkip 8 o r)
    {Φ : Finset ((SeqLoc (FLoc 8) 8 ⊕ SeqLoc (FLoc 8) 8) ⊕ Fin 15)}
    {A : (SeqLoc (FLoc 8) 8 ⊕ SeqLoc (FLoc 8) 8) ⊕ Fin 15 → Type*}
    {K : ∀ l, A l → Matrix (Fin 15 ⊕ Fin 2 → F2) (Fin 15 ⊕ Fin 2 → F2) ℂ}
    (hK : (flag2Circuit H scheduleOK_eight 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag2Circuit H scheduleOK_eight 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupFlag2_hilbert_isFTECH (by norm_num) scheduleOK_eight circ 8 comm cs dist_single dist_flag
    hSV hHC hM F z hMin hskip hK a

/-- **Flag error correction for the `[[15, 7, 3]]` quantum Hamming code in Hilbert space, round 3
run.** -/
theorem hammingFlag3_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode (Fin 15)} (hSV : S.hat = hammingV)
    {H : ℕ → FlagHCircuit (Fin 15) 8}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hrun : ¬ FlagSkip 8 o r)
    {Φ : Finset (((SeqLoc (FLoc 8) 8 ⊕ SeqLoc (FLoc 8) 8) ⊕ SeqLoc (FLoc 8) 8) ⊕ Fin 15)}
    {A : ((SeqLoc (FLoc 8) 8 ⊕ SeqLoc (FLoc 8) 8) ⊕ SeqLoc (FLoc 8) 8) ⊕ Fin 15 → Type*}
    {K : ∀ l, A l → Matrix (Fin 15 ⊕ Fin 2 → F2) (Fin 15 ⊕ Fin 2 → F2) ℂ}
    (hK : (flag3Circuit H scheduleOK_eight 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag3Circuit H scheduleOK_eight 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupFlag3_hilbert_isFTECH (by norm_num) scheduleOK_eight circ 8 comm cs dist_single dist_flag
    hSV hHC hM F z hMin hrun hK a

end Hamming

/-! ### The `[[15, 1, 3]]` quantum Reed–Muller code on `Fin 15` -/

section Rm

open FlagReedMuller

theorem rm_circ_mem (j : ℕ) : (circ j).pauli ∈ rmV := by
  have h : circ j = circ (j % 14) := by simp only [circ, Nat.mod_mod]
  rw [h]
  exact Submodule.subset_span ⟨⟨j % 14, Nat.mod_lt _ (by norm_num)⟩, rfl⟩

/-- **Flagged Hilbert circuits for the `[[15, 1, 3]]` quantum Reed–Muller code on `Fin 15`**,
measuring elements of the stabilizer. -/
theorem exists_rm_flagHCircuits {S : StabCode (Fin 15)} (hSV : S.hat = rmV) :
    ∃ H : ℕ → FlagHCircuit (Fin 15) 8, (∀ j, (H j).C = circ j) ∧ ∀ j, (H j).measOp ∈ S :=
  exists_flagHCircuits circ fun j => hSV ▸ rm_circ_mem j

/-- **Flag error correction for the `[[15, 1, 3]]` quantum Reed–Muller code on `Fin 15` in Hilbert
space, round 3 skipped**, with two extra qubits, under arbitrary CP faults. -/
theorem rmFlag2_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode (Fin 15)} (hSV : S.hat = rmV)
    {H : ℕ → FlagHCircuit (Fin 15) 8}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hskip : FlagSkip 14 o r)
    {Φ : Finset ((SeqLoc (FLoc 8) 14 ⊕ SeqLoc (FLoc 8) 14) ⊕ Fin 15)}
    {A : (SeqLoc (FLoc 8) 14 ⊕ SeqLoc (FLoc 8) 14) ⊕ Fin 15 → Type*}
    {K : ∀ l, A l → Matrix (Fin 15 ⊕ Fin 2 → F2) (Fin 15 ⊕ Fin 2 → F2) ℂ}
    (hK : (flag2Circuit H scheduleOK_eight 14
      (flagLookup (fun j => (circ j).pauli) 14 fun j => (circ j).hookSet) o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag2Circuit H scheduleOK_eight 14
      (flagLookup (fun j => (circ j).pauli) 14 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupFlag2_hilbert_isFTECH (by norm_num) scheduleOK_eight circ 14 comm cs dist_single dist_flag
    hSV hHC hM F z hMin hskip hK a

/-- **Flag error correction for the `[[15, 1, 3]]` quantum Reed–Muller code on `Fin 15` in Hilbert
space, round 3 run.** -/
theorem rmFlag3_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode (Fin 15)} (hSV : S.hat = rmV)
    {H : ℕ → FlagHCircuit (Fin 15) 8}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hrun : ¬ FlagSkip 14 o r)
    {Φ : Finset (((SeqLoc (FLoc 8) 14 ⊕ SeqLoc (FLoc 8) 14) ⊕ SeqLoc (FLoc 8) 14) ⊕ Fin 15)}
    {A : ((SeqLoc (FLoc 8) 14 ⊕ SeqLoc (FLoc 8) 14) ⊕ SeqLoc (FLoc 8) 14) ⊕ Fin 15 → Type*}
    {K : ∀ l, A l → Matrix (Fin 15 ⊕ Fin 2 → F2) (Fin 15 ⊕ Fin 2 → F2) ℂ}
    (hK : (flag3Circuit H scheduleOK_eight 14
      (flagLookup (fun j => (circ j).pauli) 14 fun j => (circ j).hookSet) o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag3Circuit H scheduleOK_eight 14
      (flagLookup (fun j => (circ j).pauli) 14 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupFlag3_hilbert_isFTECH (by norm_num) scheduleOK_eight circ 14 comm cs dist_single dist_flag
    hSV hHC hM F z hMin hrun hK a

end Rm

/-! ### Shor's `[[9, 1, 3]]` code -/

section Shor9

open FlagShor

theorem shor9_circ_mem (j : ℕ) : (circ j).pauli ∈ shorV := by
  have h : circ j = circ (j % 8) := by simp only [circ, Nat.mod_mod]
  rw [h]
  exact Submodule.subset_span ⟨⟨j % 8, Nat.mod_lt _ (by norm_num)⟩, rfl⟩

/-- **Flagged Hilbert circuits for Shor's `[[9, 1, 3]]` code**, measuring elements of the
stabilizer. -/
theorem exists_shor9_flagHCircuits {S : StabCode (Fin 3 × Fin 3)} (hSV : S.hat = shorV) :
    ∃ H : ℕ → FlagHCircuit (Fin 3 × Fin 3) 6, (∀ j, (H j).C = circ j) ∧ ∀ j, (H j).measOp ∈ S :=
  exists_flagHCircuits circ fun j => hSV ▸ shor9_circ_mem j

/-- **Flag error correction for Shor's `[[9, 1, 3]]` code in Hilbert space, round 3 skipped**, with
two extra qubits, under arbitrary CP faults. -/
theorem shor9Flag2_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode (Fin 3 × Fin 3)} (hSV : S.hat = shorV)
    {H : ℕ → FlagHCircuit (Fin 3 × Fin 3) 6}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hskip : FlagSkip 8 o r)
    {Φ : Finset ((SeqLoc (FLoc 6) 8 ⊕ SeqLoc (FLoc 6) 8) ⊕ (Fin 3 × Fin 3))}
    {A : (SeqLoc (FLoc 6) 8 ⊕ SeqLoc (FLoc 6) 8) ⊕ (Fin 3 × Fin 3) → Type*}
    {K : ∀ l, A l → Matrix ((Fin 3 × Fin 3) ⊕ Fin 2 → F2) ((Fin 3 × Fin 3) ⊕ Fin 2 → F2) ℂ}
    (hK : (flag2Circuit H scheduleOK_six 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag2Circuit H scheduleOK_six 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupFlag2_hilbert_isFTECH (by norm_num) scheduleOK_six circ 8 comm cs dist_single dist_flag
    hSV hHC hM F z hMin hskip hK a

/-- **Flag error correction for Shor's `[[9, 1, 3]]` code in Hilbert space, round 3 run.** -/
theorem shor9Flag3_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode (Fin 3 × Fin 3)} (hSV : S.hat = shorV)
    {H : ℕ → FlagHCircuit (Fin 3 × Fin 3) 6}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hrun : ¬ FlagSkip 8 o r)
    {Φ : Finset (((SeqLoc (FLoc 6) 8 ⊕ SeqLoc (FLoc 6) 8) ⊕ SeqLoc (FLoc 6) 8) ⊕ (Fin 3 × Fin 3))}
    {A : ((SeqLoc (FLoc 6) 8 ⊕ SeqLoc (FLoc 6) 8) ⊕ SeqLoc (FLoc 6) 8) ⊕ (Fin 3 × Fin 3) → Type*}
    {K : ∀ l, A l → Matrix ((Fin 3 × Fin 3) ⊕ Fin 2 → F2) ((Fin 3 × Fin 3) ⊕ Fin 2 → F2) ℂ}
    (hK : (flag3Circuit H scheduleOK_six 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag3Circuit H scheduleOK_six 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupFlag3_hilbert_isFTECH (by norm_num) scheduleOK_six circ 8 comm cs dist_single dist_flag
    hSV hHC hM F z hMin hrun hK a

end Shor9

/-! ### The distance-three rotated surface code on `Fin 9` -/

section Surface9

open FlagSurface

theorem surface9_circ_mem (j : ℕ) : (circ j).pauli ∈ surfaceV := by
  have h : circ j = circ (j % 8) := by simp only [circ, Nat.mod_mod]
  rw [h]
  exact Submodule.subset_span ⟨⟨j % 8, Nat.mod_lt _ (by norm_num)⟩, rfl⟩

/-- **Flagged Hilbert circuits for the distance-three rotated surface code on `Fin 9`**, measuring
elements of the stabilizer. -/
theorem exists_surface9_flagHCircuits {S : StabCode (Fin 9)} (hSV : S.hat = surfaceV) :
    ∃ H : ℕ → FlagHCircuit (Fin 9) 4, (∀ j, (H j).C = circ j) ∧ ∀ j, (H j).measOp ∈ S :=
  exists_flagHCircuits circ fun j => hSV ▸ surface9_circ_mem j

/-- **Flag error correction for the distance-three rotated surface code on `Fin 9` in Hilbert space,
round 3 skipped**, with two extra qubits, under arbitrary CP faults. -/
theorem surface9Flag2_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode (Fin 9)} (hSV : S.hat = surfaceV)
    {H : ℕ → FlagHCircuit (Fin 9) 4}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hskip : FlagSkip 8 o r)
    {Φ : Finset ((SeqLoc (FLoc 4) 8 ⊕ SeqLoc (FLoc 4) 8) ⊕ Fin 9)}
    {A : (SeqLoc (FLoc 4) 8 ⊕ SeqLoc (FLoc 4) 8) ⊕ Fin 9 → Type*}
    {K : ∀ l, A l → Matrix (Fin 9 ⊕ Fin 2 → F2) (Fin 9 ⊕ Fin 2 → F2) ℂ}
    (hK : (flag2Circuit H scheduleOK_four 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag2Circuit H scheduleOK_four 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupFlag2_hilbert_isFTECH (by norm_num) scheduleOK_four circ 8 comm cs dist_single dist_flag
    hSV hHC hM F z hMin hskip hK a

/-- **Flag error correction for the distance-three rotated surface code on `Fin 9` in Hilbert space,
round 3 run.** -/
theorem surface9Flag3_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode (Fin 9)} (hSV : S.hat = surfaceV)
    {H : ℕ → FlagHCircuit (Fin 9) 4}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hrun : ¬ FlagSkip 8 o r)
    {Φ : Finset (((SeqLoc (FLoc 4) 8 ⊕ SeqLoc (FLoc 4) 8) ⊕ SeqLoc (FLoc 4) 8) ⊕ Fin 9)}
    {A : ((SeqLoc (FLoc 4) 8 ⊕ SeqLoc (FLoc 4) 8) ⊕ SeqLoc (FLoc 4) 8) ⊕ Fin 9 → Type*}
    {K : ∀ l, A l → Matrix (Fin 9 ⊕ Fin 2 → F2) (Fin 9 ⊕ Fin 2 → F2) ℂ}
    (hK : (flag3Circuit H scheduleOK_four 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag3Circuit H scheduleOK_four 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupFlag3_hilbert_isFTECH (by norm_num) scheduleOK_four circ 8 comm cs dist_single dist_flag
    hSV hHC hM F z hMin hrun hK a

end Surface9

/-! ### The Steane code `Steane713.code` -/

section Steane713

open FlagSteaneCode

theorem steane713_circ_mem (j : ℕ) : (circ j).pauli ∈ steaneCodeV := by
  have h : circ j = circ (j % 6) := by simp only [circ, Nat.mod_mod]
  rw [h]
  exact Submodule.subset_span ⟨⟨j % 6, Nat.mod_lt _ (by norm_num)⟩, rfl⟩

/-- **Flagged Hilbert circuits for the Steane code `Steane713.code`**, measuring elements of the
stabilizer. -/
theorem exists_steane713_flagHCircuits :
    ∃ H : ℕ → FlagHCircuit (Fin 7) 4, (∀ j, (H j).C = circ j) ∧
      ∀ j, (H j).measOp ∈ Steane713.code :=
  exists_flagHCircuits circ fun j => hat_code ▸ steane713_circ_mem j

/-- **Flag error correction for the Steane code `Steane713.code` in Hilbert space, round 3
skipped**, with two extra qubits, under arbitrary CP faults. -/
theorem steane713Flag2_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {H : ℕ → FlagHCircuit (Fin 7) 4}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ Steane713.code)
    (F : Steane713.code.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hskip : FlagSkip 6 o r)
    {Φ : Finset ((SeqLoc (FLoc 4) 6 ⊕ SeqLoc (FLoc 4) 6) ⊕ Fin 7)}
    {A : (SeqLoc (FLoc 4) 6 ⊕ SeqLoc (FLoc 4) 6) ⊕ Fin 7 → Type*}
    {K : ∀ l, A l → Matrix (Fin 7 ⊕ Fin 2 → F2) (Fin 7 ⊕ Fin 2 → F2) ℂ}
    (hK : (flag2Circuit H scheduleOK_four 6
      (flagLookup (fun j => (circ j).pauli) 6 fun j => (circ j).hookSet) o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag2Circuit H scheduleOK_four 6
      (flagLookup (fun j => (circ j).pauli) 6 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupFlag2_hilbert_isFTECH (by norm_num) scheduleOK_four circ 6 comm cs dist_single dist_flag
    hat_code hHC hM F z hMin hskip hK a

/-- **Flag error correction for the Steane code `Steane713.code` in Hilbert space, round 3 run.** -/
theorem steane713Flag3_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {H : ℕ → FlagHCircuit (Fin 7) 4}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ Steane713.code)
    (F : Steane713.code.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hrun : ¬ FlagSkip 6 o r)
    {Φ : Finset (((SeqLoc (FLoc 4) 6 ⊕ SeqLoc (FLoc 4) 6) ⊕ SeqLoc (FLoc 4) 6) ⊕ Fin 7)}
    {A : ((SeqLoc (FLoc 4) 6 ⊕ SeqLoc (FLoc 4) 6) ⊕ SeqLoc (FLoc 4) 6) ⊕ Fin 7 → Type*}
    {K : ∀ l, A l → Matrix (Fin 7 ⊕ Fin 2 → F2) (Fin 7 ⊕ Fin 2 → F2) ℂ}
    (hK : (flag3Circuit H scheduleOK_four 6
      (flagLookup (fun j => (circ j).pauli) 6 fun j => (circ j).hookSet) o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag3Circuit H scheduleOK_four 6
      (flagLookup (fun j => (circ j).pauli) 6 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupFlag3_hilbert_isFTECH (by norm_num) scheduleOK_four circ 6 comm cs dist_single dist_flag
    hat_code hHC hM F z hMin hrun hK a

end Steane713

end FlagHilbert

end PauliFrame
