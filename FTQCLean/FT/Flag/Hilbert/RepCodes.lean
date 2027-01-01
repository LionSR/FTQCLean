/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Hilbert.Rep
import FTQCLean.FT.Flag.Hilbert.Lookup
import FTQCLean.FT.Flag.Correction.RepLookup
import FTQCLean.FT.Flag.Schedules.LocationWeightFour

/-!
# Repeated flag error correction in Hilbert space: instances

`FTQCLean.FT.Flag.Hilbert.Rep` lifts repeated flag error correction to Hilbert space for every
code of distance `2 t + 1` on which the frame protocol is fault-tolerant for `t` faults. This file
supplies the frame statements:

* for one fault, the lookup decoder of `FTQCLean.FT.Flag.Correction.RepLookup` under the hypotheses
  of `PauliFrame.flagCircuits_isFTEC` (`FlagHilbert.lookupRep_hilbert_isFTECH`), with instances for
  the distance-three rotated surface code and the `[[15, 1, 3]]` quantum Reed–Muller code;
* for `t` faults and weight-four generators, the canonical decoder of
  `FTQCLean.FT.Flag.Schedules.LocationWeightFour` under the flag `t`-FTEC condition
  (`FlagHilbert.weight4Rep_hilbert_isFTECH`). The condition for unflagged errors already gives
  distance at least `2 t + 1` (`FlagHilbert.distGE_of_weight_le`).
-/

open Finset Matrix

namespace PauliFrame

namespace FlagHilbert

open ECCircuit MeasCircuit CatMeasCircuit AncCircuit

/-! ### Distance from the syndromes of errors of weight at most `t` -/

section Dist

variable {ι κ : Type*} [Fintype ι]

/-- **Errors of weight at most `t` with the same syndrome differing by stabilizers give distance at
least `2 t + 1`**: a vector of the normalizer of weight at most `2 t` is the sum of two vectors of
weight at most `t` with the same syndrome. -/
theorem distGE_of_weight_le {S : StabCode ι} {M : κ → Symp ι F2} (hM : ∀ k, M k ∈ S.hat) {t : ℕ}
    (h : ∀ g g', Symp.weight g ≤ t → Symp.weight g' ≤ t → syn M g = syn M g' →
      g + g' ∈ S.hat) :
    S.DistGE (2 * t + 1) := by
  rw [StabCode.distGE_iff_symp]
  intro v hv hw
  obtain ⟨a, b, ha, hb, rfl⟩ := Symp.exists_neg_add_eq_of_weight_le (t := t) (v := v) (by omega)
  rw [f2_neg] at hv ⊢
  refine h a b ha hb ?_
  have h0 : syn M (a + b) = 0 := syn_eq_zero_of_mem_dual hM hv
  rw [syn_add] at h0
  have h1 := add_eq_zero_iff_eq_neg.1 h0
  rwa [f2_neg] at h1

end Dist

/-! ### One fault with the lookup decoder -/

section Lookup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- **Repeated flag error correction with the lookup decoder in Hilbert space.** Let the flagged
frame circuits `circ j` (at least two gates, schedule `hS`) satisfy the hypotheses of
`flagCircuits_isFTEC`, let `S` be a stabilizer with the stabilizer space spanned by their first `r`
measured vectors, and let the flagged Hilbert circuits `H j` above `circ j` measure elements of
`S`. For at least four rounds, all records, every fault path `Φ` and every choice of Kraus
operators of arbitrary CP maps at its locations, the Kraus operator of the noisy executed circuit
satisfies the Hilbert ECRP and ECCP for one fault with `#Φ` faults, for every frame of least weight
of the code. -/
theorem lookupRep_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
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
    (o r' : ℕ → ℕ → F2) {N : ℕ} (hN : 4 ≤ N)
    {Φ : Finset (SeqLoc (SeqLoc (FLoc w) r) (recRounds r o r' 1 N) ⊕ ι)}
    {A : SeqLoc (SeqLoc (FLoc w) r) (recRounds r o r' 1 N) ⊕ ι → Type*}
    {K : ∀ l, A l → Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ}
    (hK : (repCircuit H hS r 1 N
      (flagRepLookup (fun j => (circ j).pauli) r fun j => (circ j).hookSet) o r').IsKrausFault
      Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((repCircuit H hS r 1 N
      (flagRepLookup (fun j => (circ j).pauli) r fun j => (circ j).hookSet) o r').krausOp K a)
      Φ.card := by
  have hG : (fun j => (H j).C.gadget) = fun j => (circ j).gadget := funext fun j => by rw [hHC j]
  have hFT := flagRepCircuits_isFTEC hw circ r hcomm cs hD0 hDF hN
  unfold flagRepCircuitsEC at hFT
  rw [← hSV, ← hG] at hFT
  exact repCircuit_hilbert_isFTECH H hS hM (lookup_distGE hw circ r cs hD0 hSV) hFT F z hMin
    o r' hK a

end Lookup

/-! ### `t` faults with weight-four circuits -/

section WeightFour

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Repeated flag error correction with weight-four flagged circuits in Hilbert space** (for
codes of distance `2 t + 1`, Chamberland–Beverland, Section 3.1). Let the weight-four flagged
frame circuits `circ j` measure commuting generators of the stabilizer space of `S` and satisfy
the flag `t`-FTEC condition, and let the flagged Hilbert circuits `H j` above `circ j` (schedule
`hS`) measure elements of `S`. For at least `(t + 1)²` rounds, all records, every fault path `Φ`
and every choice of Kraus operators of arbitrary CP maps at its locations, the Kraus operator of
the noisy executed circuit with the canonical decoder satisfies the Hilbert ECRP and ECCP for `t`
faults with `#Φ` faults, for every frame of least weight of the code. -/
theorem weight4Rep_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] (hS : ScheduleOK 4) (circ : ℕ → LocationFlagCircuit ι 4)
    (r t : ℕ)
    (hcomm : ∀ i j : Fin r, Symp.form (circ i).pauli (circ j).pauli = 0)
    (hdist : ∀ P E E', (∀ j ∈ P, j < r) → InFlagErr (fun j v => (circ j).flagErr v) P t E →
      InFlagErr (fun j v => (circ j).flagErr v) P t E' →
      syn (fun j : Fin r => (circ j).pauli) E = syn (fun j : Fin r => (circ j).pauli) E' →
      E + E' ∈ circSpan circ r)
    {S : StabCode ι} (hSV : S.hat = circSpan circ r) {H : ℕ → FlagHCircuit ι 4}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (o r' : ℕ → ℕ → F2) {N : ℕ} (hN : (t + 1) * (t + 1) ≤ N)
    {Φ : Finset (SeqLoc (SeqLoc (FLoc 4) r) (recRounds r o r' t N) ⊕ ι)}
    {A : SeqLoc (SeqLoc (FLoc 4) r) (recRounds r o r' t N) ⊕ ι → Type*}
    {K : ∀ l, A l → Matrix (ι ⊕ Fin 2 → F2) (ι ⊕ Fin 2 → F2) ℂ}
    (hK : (repCircuit H hS r t N (flagRepDec (fun j v => (circ j).flagErr v)
      (fun j => (circ j).pauli) r t (lookup (fun j : Fin r => (circ j).pauli) ∅)) o r').IsKrausFault
      Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z t ((repCircuit H hS r t N (flagRepDec (fun j v => (circ j).flagErr v)
      (fun j => (circ j).pauli) r t (lookup (fun j : Fin r => (circ j).pauli) ∅)) o r').krausOp
      K a) Φ.card := by
  have hG : (fun j => (H j).C.gadget) = fun j => (circ j).gadget := funext fun j => by rw [hHC j]
  have hFT := flagRepCircuits4_isFTEC circ r t hcomm hN hdist
  unfold flagRep4CircuitsEC at hFT
  rw [← hSV, ← hG] at hFT
  have hd : S.DistGE (2 * t + 1) :=
    distGE_of_weight_le (M := fun j : Fin r => (circ j).pauli)
      (fun k => hSV ▸ Submodule.subset_span ⟨k, rfl⟩) fun g g' hg hg' hs =>
        hSV ▸ hdist [] g g' (by simp) (InFlagErr.small hg) (InFlagErr.small hg') hs
  exact repCircuit_hilbert_isFTECH H hS hM hd hFT F z hMin o r' hK a

end WeightFour

/-! ### Instances for one fault -/

section Rot

open FlagRotatedSurface

/-- **Repeated flag error correction for the distance-three rotated surface code in Hilbert
space**, with two extra qubits, at least four rounds, under arbitrary CP faults. -/
theorem rotRep_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {H : ℕ → FlagHCircuit (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) 4}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ FlagRotatedSurface.code)
    (F : code.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (o r : ℕ → ℕ → F2) {N : ℕ} (hN : 4 ≤ N)
    {Φ : Finset (SeqLoc (SeqLoc (FLoc 4) 8) (recRounds 8 o r 1 N) ⊕
      (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)))}
    {A : SeqLoc (SeqLoc (FLoc 4) 8) (recRounds 8 o r 1 N) ⊕ (Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) →
      Type*}
    {K : ∀ l, A l → Matrix ((Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) ⊕ Fin 2 → F2)
      ((Fin (2 * 1 + 1) × Fin (2 * 1 + 1)) ⊕ Fin 2 → F2) ℂ}
    (hK : (repCircuit H scheduleOK_four 8 1 N
      (flagRepLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).IsKrausFault
      Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((repCircuit H scheduleOK_four 8 1 N
      (flagRepLookup (fun j => (circ j).pauli) 8 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupRep_hilbert_isFTECH (by norm_num) scheduleOK_four circ 8 comm cs dist_single dist_flag
    hat_code hHC hM F z hMin o r hN hK a

end Rot

section QRM

open FlagQRM15
open FlagReedMuller (cs)

/-- **Repeated flag error correction for the `[[15, 1, 3]]` quantum Reed–Muller code in Hilbert
space**, with two extra qubits, at least four rounds, under arbitrary CP faults. -/
theorem qrmRep_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {H : ℕ → FlagHCircuit QRM15Point 8}
    (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ QRM15.toStabCode)
    (F : QRM15.toStabCode.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (o r : ℕ → ℕ → F2) {N : ℕ} (hN : 4 ≤ N)
    {Φ : Finset (SeqLoc (SeqLoc (FLoc 8) 14) (recRounds 14 o r 1 N) ⊕ QRM15Point)}
    {A : SeqLoc (SeqLoc (FLoc 8) 14) (recRounds 14 o r 1 N) ⊕ QRM15Point → Type*}
    {K : ∀ l, A l → Matrix (QRM15Point ⊕ Fin 2 → F2) (QRM15Point ⊕ Fin 2 → F2) ℂ}
    (hK : (repCircuit H scheduleOK_eight 14 1 N
      (flagRepLookup (fun j => (circ j).pauli) 14 fun j => (circ j).hookSet) o r).IsKrausFault
      Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1 ((repCircuit H scheduleOK_eight 14 1 N
      (flagRepLookup (fun j => (circ j).pauli) 14 fun j => (circ j).hookSet) o r).krausOp K a)
      Φ.card :=
  lookupRep_hilbert_isFTECH (by norm_num) scheduleOK_eight circ 14 comm cs dist_single dist_flag
    hat_code hHC hM F z hMin o r hN hK a

end QRM

end FlagHilbert

end PauliFrame
