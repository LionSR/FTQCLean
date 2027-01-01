/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Hilbert.Codes
import FTQCLean.FT.Flag.Codes.RotatedSurface
import FTQCLean.FT.Flag.Codes.QRM15

/-!
# Flag error correction in Hilbert space with the lookup decoder

`FTQCLean.FT.Flag.Correction.Lookup` proves that flag error correction with the lookup decoder is a
fault-tolerant EC gadget for one fault whenever single-qubit errors, and the flagged errors of each
generator, with the same syndrome differ by stabilizers (`PauliFrame.flagCircuits_isFTEC`, checked
by `decide` for concrete codes). This file lifts the result to Hilbert space: under the same
hypotheses, every stabilizer with the stabilizer space spanned by the measured vectors has distance
at least three (`FlagHilbert.distGE_three_of_single`), and the Kraus operators of flag error
correction with arbitrary CP faults satisfy the Hilbert ECRP and ECCP for one fault.

Instances: the distance-three rotated surface code and the `[[15, 1, 3]]` quantum Reed–Muller
code, each with its stabilizer.

## Main statements

* `PauliFrame.FlagHilbert.distGE_three_of_single`: errors of weight at most one with the same
  syndrome differing by stabilizers give distance at least three.
* `PauliFrame.FlagHilbert.lookupFlag2_hilbert_isFTECH`,
  `PauliFrame.FlagHilbert.lookupFlag3_hilbert_isFTECH`: the general statement.
* `PauliFrame.FlagHilbert.rotFlag2_hilbert_isFTECH`,
  `PauliFrame.FlagHilbert.rotFlag3_hilbert_isFTECH`,
  `PauliFrame.FlagHilbert.qrmFlag2_hilbert_isFTECH`,
  `PauliFrame.FlagHilbert.qrmFlag3_hilbert_isFTECH`.

Source: R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329; R. Chao and B. W. Reichardt,
*Flag fault-tolerant error correction for any stabilizer code*, PRX Quantum 1, 010302 (2020),
arXiv:1912.09549.
-/

open Finset Matrix

namespace PauliFrame

namespace FlagHilbert

open ECCircuit MeasCircuit CatMeasCircuit AncCircuit

/-! ### Distance from single-qubit syndromes -/

section Dist

variable {ι κ : Type*} [Fintype ι]

/-- **Errors of weight at most one with the same syndrome differing by stabilizers give distance at
least three**: a vector of the normalizer of weight at most two is the sum of two vectors of
weight at most one with the same syndrome. -/
theorem distGE_three_of_single {S : StabCode ι} {M : κ → Symp ι F2} (hM : ∀ k, M k ∈ S.hat)
    (h : ∀ g g', Symp.weight g ≤ 1 → Symp.weight g' ≤ 1 → syn M g = syn M g' →
      g + g' ∈ S.hat) :
    S.DistGE 3 := by
  rw [StabCode.distGE_iff_symp]
  intro v hv hw
  obtain ⟨a, b, ha, hb, rfl⟩ := Symp.exists_neg_add_eq_of_weight_le (t := 1) (v := v) (by omega)
  rw [f2_neg] at hv ⊢
  refine h a b ha hb ?_
  have h0 : syn M (a + b) = 0 := syn_eq_zero_of_mem_dual hM hv
  rw [syn_add] at h0
  have h1 := add_eq_zero_iff_eq_neg.1 h0
  rwa [f2_neg] at h1

end Dist

/-! ### The general statement -/

section Lookup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- The hypotheses of `flagCircuits_isFTEC` give distance at least three for every stabilizer with
the stabilizer space spanned by the measured vectors. -/
theorem lookup_distGE (hw : 2 ≤ w) (circ : ℕ → LocationFlagCircuit ι w) (r : ℕ)
    (cs : List (Fin r → F2))
    (hD0 : ∀ (q q' : ι) (a b a' b' : F2),
      syn (fun j : Fin r => (circ j).pauli) (sgl q a b) =
        syn (fun j : Fin r => (circ j).pauli) (sgl q' a' b') →
      cs.any (fun c => decide (sgl q a b + sgl q' a' b' = ∑ i, c i • (circ i).pauli)) = true)
    {S : StabCode ι} (hSV : S.hat = circSpan circ r) : S.DistGE 3 := by
  have : Nonempty ι := ⟨(circ 0).pos ⟨0, by omega⟩⟩
  refine distGE_three_of_single (M := fun j : Fin r => (circ j).pauli)
    (fun k => hSV ▸ Submodule.subset_span ⟨k, rfl⟩) fun g g' hg hg' hs => ?_
  obtain ⟨q, a, b, rfl⟩ := exists_sgl_of_weight_le_one hg
  obtain ⟨q', a', b', rfl⟩ := exists_sgl_of_weight_le_one hg'
  obtain ⟨c, -, hc⟩ := List.any_eq_true.1 (hD0 q q' a b a' b' hs)
  rw [of_decide_eq_true hc, hSV]
  exact sum_smul_mem_circSpan circ c

/-- **Flag error correction with the lookup decoder in Hilbert space, round 3 skipped.** Let the
flagged frame circuits `circ j` (at least two gates, schedule `hS`) satisfy the hypotheses of
`flagCircuits_isFTEC`, let `S` be a stabilizer with the stabilizer space spanned by their first `r`
measured vectors, and let the flagged Hilbert circuits `H j` above `circ j` measure elements of `S`.
For all records that skip round 3, every fault path `Φ` and every choice of Kraus operators of
arbitrary CP maps at its locations, the Kraus operator of the noisy two-round circuit satisfies the
Hilbert ECRP and ECCP with `#Φ` faults, for every frame of least weight of the code. -/
theorem lookupFlag2_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] (hw : 2 ≤ w) (hS : ScheduleOK w)
    (circ : ℕ → LocationFlagCircuit ι w) (r : ℕ)
    (hcomm : ∀ i j : Fin r, Symp.form (circ i).pauli (circ j).pauli = 0)
    (cs : List (Fin r → F2))
    (hD0 : ∀ (q q' : ι) (a b a' b' : F2),
      syn (fun j : Fin r => (circ j).pauli) (sgl q a b) =
        syn (fun j : Fin r => (circ j).pauli) (sgl q' a' b') →
      cs.any (fun c => decide (sgl q a b + sgl q' a' b' = ∑ i, c i • (circ i).pauli)) = true)
    (hDF : ∀ j : Fin r, (circ j).hookList.Forall fun g => (circ j).hookList.Forall fun g' =>
      syn (fun j : Fin r => (circ j).pauli) g = syn (fun j : Fin r => (circ j).pauli) g' →
      cs.any (fun c => decide (g + g' = ∑ i, c i • (circ i).pauli)) = true)
    {S : StabCode ι} (hSV : S.hat = circSpan circ r) {H : ℕ → FlagHCircuit ι w}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r' : ℕ → ℕ → F2} (hskip : FlagSkip r o r')
    {Φ : Finset ((SeqLoc (FLoc w) r ⊕ SeqLoc (FLoc w) r) ⊕ ι)}
    {A : (SeqLoc (FLoc w) r ⊕ SeqLoc (FLoc w) r) ⊕ ι → Type*}
    {K : ∀ l, A l → Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ}
    (hK : (flag2Circuit H hS r (flagLookup (fun j => (circ j).pauli) r fun j => (circ j).hookSet)
      o r').IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag2Circuit H hS r
      (flagLookup (fun j => (circ j).pauli) r fun j => (circ j).hookSet) o r').krausOp K a)
      Φ.card := by
  have hG : (fun j => (H j).C.gadget) = fun j => (circ j).gadget := funext fun j => by rw [hHC j]
  have hFT := flagCircuits_isFTEC hw circ r hcomm cs hD0 hDF
  rw [← hSV, ← hG] at hFT
  exact flag2Circuit_hilbert_isFTECH H hS hM (lookup_distGE hw circ r cs hD0 hSV) hFT F z hMin
    hskip hK a

/-- **Flag error correction with the lookup decoder in Hilbert space, round 3 run.** As
`lookupFlag2_hilbert_isFTECH`, for the records that do not skip round 3. -/
theorem lookupFlag3_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] (hw : 2 ≤ w) (hS : ScheduleOK w)
    (circ : ℕ → LocationFlagCircuit ι w) (r : ℕ)
    (hcomm : ∀ i j : Fin r, Symp.form (circ i).pauli (circ j).pauli = 0)
    (cs : List (Fin r → F2))
    (hD0 : ∀ (q q' : ι) (a b a' b' : F2),
      syn (fun j : Fin r => (circ j).pauli) (sgl q a b) =
        syn (fun j : Fin r => (circ j).pauli) (sgl q' a' b') →
      cs.any (fun c => decide (sgl q a b + sgl q' a' b' = ∑ i, c i • (circ i).pauli)) = true)
    (hDF : ∀ j : Fin r, (circ j).hookList.Forall fun g => (circ j).hookList.Forall fun g' =>
      syn (fun j : Fin r => (circ j).pauli) g = syn (fun j : Fin r => (circ j).pauli) g' →
      cs.any (fun c => decide (g + g' = ∑ i, c i • (circ i).pauli)) = true)
    {S : StabCode ι} (hSV : S.hat = circSpan circ r) {H : ℕ → FlagHCircuit ι w}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r' : ℕ → ℕ → F2} (hrun : ¬ FlagSkip r o r')
    {Φ : Finset (((SeqLoc (FLoc w) r ⊕ SeqLoc (FLoc w) r) ⊕ SeqLoc (FLoc w) r) ⊕ ι)}
    {A : ((SeqLoc (FLoc w) r ⊕ SeqLoc (FLoc w) r) ⊕ SeqLoc (FLoc w) r) ⊕ ι → Type*}
    {K : ∀ l, A l → Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ}
    (hK : (flag3Circuit H hS r (flagLookup (fun j => (circ j).pauli) r fun j => (circ j).hookSet)
      o r').IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag3Circuit H hS r
      (flagLookup (fun j => (circ j).pauli) r fun j => (circ j).hookSet) o r').krausOp K a)
      Φ.card := by
  have hG : (fun j => (H j).C.gadget) = fun j => (circ j).gadget := funext fun j => by rw [hHC j]
  have hFT := flagCircuits_isFTEC hw circ r hcomm cs hD0 hDF
  rw [← hSV, ← hG] at hFT
  exact flag3Circuit_hilbert_isFTECH H hS hM (lookup_distGE hw circ r cs hD0 hSV) hFT F z hMin
    hrun hK a

end Lookup

/-! ### The distance-three rotated surface code -/

section Rot

open FlagRotatedSurface

theorem rot_circ_mem (j : ℕ) : (circ j).pauli ∈ rotV := by
  have h : circ j = circ (j % 8) := by simp only [circ, Nat.mod_mod]
  rw [h]
  exact Submodule.subset_span ⟨⟨j % 8, Nat.mod_lt _ (by norm_num)⟩, rfl⟩

/-- **Flagged Hilbert circuits for the distance-three rotated surface code**, measuring elements
of its stabilizer. -/
theorem exists_rot_flagHCircuits :
    ∃ H : ℕ → FlagHCircuit (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) 4, (∀ j, (H j).C = circ j) ∧
      ∀ j, (H j).measOp ∈ FlagRotatedSurface.code :=
  exists_flagHCircuits circ fun j => hat_code ▸ rot_circ_mem j

/-- **Flag error correction for the distance-three rotated surface code in Hilbert space, round 3
skipped**, with two extra qubits, under arbitrary CP faults. -/
theorem rotFlag2_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {H : ℕ → FlagHCircuit (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) 4}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ FlagRotatedSurface.code)
    (F : code.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hskip : FlagSkip 8 o r)
    {Φ : Finset ((SeqLoc (FLoc 4) 8 ⊕ SeqLoc (FLoc 4) 8) ⊕ (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)))}
    {A : (SeqLoc (FLoc 4) 8 ⊕ SeqLoc (FLoc 4) 8) ⊕ (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) → Type*}
    {K : ∀ l, A l → Matrix ((Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) ⊕ Fin 2 → F2)
      ((Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) ⊕ Fin 2 → F2) ℂ}
    (hK : (flag2Circuit H scheduleOK_four 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag2Circuit H scheduleOK_four 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupFlag2_hilbert_isFTECH (by norm_num) scheduleOK_four circ 8 comm cs dist_single dist_flag
    hat_code hHC hM F z hMin hskip hK a

/-- **Flag error correction for the distance-three rotated surface code in Hilbert space, round 3
run.** -/
theorem rotFlag3_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {H : ℕ → FlagHCircuit (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) 4}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ FlagRotatedSurface.code)
    (F : code.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hrun : ¬ FlagSkip 8 o r)
    {Φ : Finset (((SeqLoc (FLoc 4) 8 ⊕ SeqLoc (FLoc 4) 8) ⊕ SeqLoc (FLoc 4) 8) ⊕
      (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)))}
    {A : ((SeqLoc (FLoc 4) 8 ⊕ SeqLoc (FLoc 4) 8) ⊕ SeqLoc (FLoc 4) 8) ⊕
      (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) → Type*}
    {K : ∀ l, A l → Matrix ((Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) ⊕ Fin 2 → F2)
      ((Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) ⊕ Fin 2 → F2) ℂ}
    (hK : (flag3Circuit H scheduleOK_four 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag3Circuit H scheduleOK_four 8
      (flagLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupFlag3_hilbert_isFTECH (by norm_num) scheduleOK_four circ 8 comm cs dist_single dist_flag
    hat_code hHC hM F z hMin hrun hK a

end Rot

/-! ### The `[[15, 1, 3]]` quantum Reed–Muller code -/

section QRM

open FlagQRM15
open FlagReedMuller (cs)

theorem qrm_circ_mem (j : ℕ) : (circ j).pauli ∈ qrmV := by
  have h : circ j = circ (j % 14) := by simp only [circ, Nat.mod_mod]
  rw [h]
  exact Submodule.subset_span ⟨⟨j % 14, Nat.mod_lt _ (by norm_num)⟩, rfl⟩

/-- **Flagged Hilbert circuits for the `[[15, 1, 3]]` quantum Reed–Muller code**, measuring
elements of its stabilizer. -/
theorem exists_qrm_flagHCircuits :
    ∃ H : ℕ → FlagHCircuit QRM15Point 8,
      (∀ j, (H j).C = circ j) ∧ ∀ j, (H j).measOp ∈ QRM15.toStabCode :=
  exists_flagHCircuits circ fun j => hat_code ▸ qrm_circ_mem j

/-- **Flag error correction for the `[[15, 1, 3]]` quantum Reed–Muller code in Hilbert space,
round 3 skipped**, with two extra qubits, under arbitrary CP faults. -/
theorem qrmFlag2_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {H : ℕ → FlagHCircuit QRM15Point 8}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ QRM15.toStabCode)
    (F : QRM15.toStabCode.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hskip : FlagSkip 14 o r)
    {Φ : Finset ((SeqLoc (FLoc 8) 14 ⊕ SeqLoc (FLoc 8) 14) ⊕ QRM15Point)}
    {A : (SeqLoc (FLoc 8) 14 ⊕ SeqLoc (FLoc 8) 14) ⊕ QRM15Point → Type*}
    {K : ∀ l, A l → Matrix (QRM15Point ⊕ Fin 2 → F2) (QRM15Point ⊕ Fin 2 → F2) ℂ}
    (hK : (flag2Circuit H scheduleOK_eight 14
      (flagLookup (fun j => (circ j).pauli) 14 fun j => (circ j).hookSet) o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag2Circuit H scheduleOK_eight 14
      (flagLookup (fun j => (circ j).pauli) 14 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupFlag2_hilbert_isFTECH (by norm_num) scheduleOK_eight circ 14 comm cs dist_single
    dist_flag hat_code hHC hM F z hMin hskip hK a

/-- **Flag error correction for the `[[15, 1, 3]]` quantum Reed–Muller code in Hilbert space,
round 3 run.** -/
theorem qrmFlag3_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {H : ℕ → FlagHCircuit QRM15Point 8}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ QRM15.toStabCode)
    (F : QRM15.toStabCode.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hrun : ¬ FlagSkip 14 o r)
    {Φ : Finset (((SeqLoc (FLoc 8) 14 ⊕ SeqLoc (FLoc 8) 14) ⊕ SeqLoc (FLoc 8) 14) ⊕ QRM15Point)}
    {A : ((SeqLoc (FLoc 8) 14 ⊕ SeqLoc (FLoc 8) 14) ⊕ SeqLoc (FLoc 8) 14) ⊕ QRM15Point → Type*}
    {K : ∀ l, A l → Matrix (QRM15Point ⊕ Fin 2 → F2) (QRM15Point ⊕ Fin 2 → F2) ℂ}
    (hK : (flag3Circuit H scheduleOK_eight 14
      (flagLookup (fun j => (circ j).pauli) 14 fun j => (circ j).hookSet) o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((flag3Circuit H scheduleOK_eight 14
      (flagLookup (fun j => (circ j).pauli) 14 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupFlag3_hilbert_isFTECH (by norm_num) scheduleOK_eight circ 14 comm cs dist_single
    dist_flag hat_code hHC hM F z hMin hrun hK a

end QRM

end FlagHilbert

end PauliFrame
