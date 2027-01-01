/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Hilbert.EC
import FTQCLean.FT.Flag.Codes.LocationSteane
import FTQCLean.FT.Flag.Codes.Five

/-!
# Flag error correction in Hilbert space for concrete codes

`FTQCLean.FT.Flag.Hilbert.EC` proves the Hilbert ECRP and ECCP of flag error correction for
flagged measurement circuits `FlagHCircuit` that measure elements of the stabilizer. This file
supplies such circuits and the distance hypothesis:

* the controlled operators of a frame circuit `C` are the Hermitian Paulis of its gates with one
  sign flipped if needed (`FlagHilbert.gateLayer`), so that the measured operator, the product of
  the controlled operators, is any element of the stabilizer above `C.pauli`
  (`FlagHilbert.exists_toH_measOp`, `FlagHilbert.exists_flagHCircuits`);
* a decoder that corrects every error of weight at most one gives distance at least three
  (`FlagHilbert.distGE_three_of_decoder`).

For the Steane code and the five-qubit code with the flagged circuits of Chao and Reichardt
(`FTQCLean.FT.Flag.Codes.LocationSteane`, `FTQCLean.FT.Flag.Codes.Five`), every stabilizer with the
stabilizer space of the code, with any signs, has such circuits, and the Kraus operators of flag
error correction with arbitrary CP faults satisfy the Hilbert ECRP and ECCP for one fault.

## Main statements

* `PauliFrame.FlagHilbert.exists_flagHCircuits`: flagged Hilbert circuits above given frame
  circuits whose measured Paulis lie in the stabilizer space.
* `PauliFrame.FlagHilbert.distGE_three_of_decoder`.
* `PauliFrame.FlagHilbert.steaneFlag2_hilbert_isFTECH`,
  `PauliFrame.FlagHilbert.steaneFlag3_hilbert_isFTECH`: the Steane code with two extra qubits.
* `PauliFrame.FlagHilbert.fiveFlag2_hilbert_isFTECH`,
  `PauliFrame.FlagHilbert.fiveFlag3_hilbert_isFTECH`: the five-qubit code with two extra qubits.

Source: R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329; D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Theorem 3.4, Definitions 10.17–10.18.
-/

open Finset Matrix

namespace PauliFrame

namespace FlagHilbert

open ECCircuit MeasCircuit CatMeasCircuit AncCircuit

/-! ### Signed controlled operators -/

section Layer

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- The controlled operator of gate `k` of the frame circuit `C`: the Hermitian Pauli of its
vector, with the sign flipped at the gate `k₀` if any. -/
noncomputable def signedGateOp (C : LocationFlagCircuit ι w) (k₀ : Option (Fin w)) (k : Fin w) :
    Pauli ι :=
  if k₀ = some k then -Pauli.herm (C.gateOp k) else Pauli.herm (C.gateOp k)

theorem toSymp_signedGateOp (C : LocationFlagCircuit ι w) (k₀ : Option (Fin w)) (k : Fin w) :
    (signedGateOp C k₀ k).toSymp = C.gateOp k := by
  unfold signedGateOp
  split_ifs <;> simp

theorem isHermitian_signedGateOp (C : LocationFlagCircuit ι w) (k₀ : Option (Fin w)) (k : Fin w) :
    (signedGateOp C k₀ k).IsHermitian := by
  rw [Pauli.isHermitian_iff_eq_herm, toSymp_signedGateOp]
  unfold signedGateOp
  split_ifs <;> simp

/-- **The controlled layer of a flagged circuit** with an optional sign flip. -/
noncomputable def gateLayer (C : LocationFlagCircuit ι w) (k₀ : Option (Fin w)) : CtrlLayer ι
    (Fin w) where
  op := signedGateOp C k₀
  isHermitian := isHermitian_signedGateOp C k₀
  commute k l := Pauli.commute_iff.2 (by
    rw [toSymp_signedGateOp, toSymp_signedGateOp]
    exact C.form_push_mask _ _)

/-- **The flagged Hilbert circuit** of the frame circuit `C` with an optional sign flip. -/
noncomputable def toH (C : LocationFlagCircuit ι w) (k₀ : Option (Fin w)) : FlagHCircuit ι w :=
  ⟨C, gateLayer C k₀, toSymp_signedGateOp C k₀⟩

theorem gateLayer_word_one (C : LocationFlagCircuit ι w) (k₀ : Option (Fin w)) :
    (gateLayer C k₀).word (fun _ => 1) = univ.noncommProd (signedGateOp C k₀)
      (fun k _ l _ _ => (gateLayer C k₀).commute k l) :=
  Finset.noncommProd_congr rfl (fun k _ => by simp [CtrlLayer.factor, gateLayer]) _

/-- **The measured operator of a flagged circuit is any Hermitian Pauli `g` of the stabilizer
above its measured vector**, for a suitable sign. -/
theorem exists_toH_measOp {S : StabCode ι} {g : Pauli ι} (hg : g ∈ S) (C : LocationFlagCircuit ι w)
    (hC : C.pauli = g.toSymp) : ∃ k₀ : Option (Fin w), (toH C k₀).measOp = g := by
  have hgh := S.isHermitian hg
  rw [Pauli.isHermitian_iff_eq_herm] at hgh
  set W := (gateLayer C none).word fun _ => 1
  have hWs : W.toSymp = g.toSymp := by
    rw [CtrlLayer.toSymp_word, ← hC]
    simp only [gateLayer, toSymp_signedGateOp, LocationFlagCircuit.gateOp]
    rw [sum_smul_push_mask, mask_const, one_smul]
    rfl
  have hWh : W.IsHermitian := by
    rw [GenPauli.isHermitian_iff_mul_self, ← CtrlLayer.word_add]
    have : (fun _ : Fin w => (1 : F2)) + (fun _ => 1) = 0 := by
      funext k
      exact ZModModule.add_self 1
    rw [this, CtrlLayer.word_zero]
  rw [Pauli.isHermitian_iff_eq_herm, hWs] at hWh
  generalize g.toSymp = v at hgh hWh
  have hWg : W = g ∨ W = -g := by
    rcases hWh with h1 | h1 <;> rcases hgh with h2 | h2
    · exact Or.inl (h1.trans h2.symm)
    · right
      rw [h1, h2, neg_neg]
    · right
      rw [h1, h2]
    · exact Or.inl (h1.trans h2.symm)
  rcases hWg with h | h
  · exact ⟨none, h⟩
  · by_cases hw : Nonempty (Fin w)
    · obtain ⟨k₀⟩ := hw
      refine ⟨some k₀, ?_⟩
      have e1 := Finset.mul_noncommProd_erase univ (Finset.mem_univ k₀) (signedGateOp C none)
        (fun k _ l _ _ => (gateLayer C none).commute k l)
      have e2 := Finset.mul_noncommProd_erase univ (Finset.mem_univ k₀)
        (signedGateOp C (some k₀)) (fun k _ l _ _ => (gateLayer C (some k₀)).commute k l)
      have hrest : (univ.erase k₀).noncommProd (signedGateOp C (some k₀))
          (fun k _ l _ _ => (gateLayer C (some k₀)).commute k l) =
          (univ.erase k₀).noncommProd (signedGateOp C none)
            (fun k _ l _ _ => (gateLayer C none).commute k l) :=
        Finset.noncommProd_congr rfl (fun k hk => by
          have hk' : some k₀ ≠ some k := fun h' =>
            (Finset.mem_erase.1 hk).1 (Option.some_inj.1 h').symm
          simp [signedGateOp, hk']) _
      have h0 : signedGateOp C (some k₀) k₀ = -signedGateOp C none k₀ := by
        simp [signedGateOp]
      change (gateLayer C (some k₀)).word (fun _ => 1) = g
      rw [gateLayer_word_one, ← e2, hrest, h0, neg_mul, e1, ← gateLayer_word_one]
      change -W = g
      rw [h, neg_neg]
    · have hw' : IsEmpty (Fin w) := not_nonempty_iff.1 hw
      have h0 : g.toSymp = 0 := by
        rw [← hWs]
        change ((gateLayer C none).word fun _ => 1).toSymp = 0
        rw [CtrlLayer.toSymp_word, Finset.univ_eq_empty, Finset.sum_empty]
      refine ⟨none, ?_⟩
      have hg1 : g = 1 := Pauli.neg_one_notMem_iff.1 S.neg_one_notMem' g hg h0
      have hW1 : W = 1 := by
        have : (fun _ : Fin w => (1 : F2)) = 0 := funext fun i => hw'.elim i
        change (gateLayer C none).word _ = 1
        rw [this, CtrlLayer.word_zero]
      change W = g
      rw [hW1, hg1]

/-- **Flagged Hilbert circuits above frame circuits** whose measured vectors lie in the
stabilizer space of a code: the measured operators are elements of the stabilizer. -/
theorem exists_flagHCircuits {S : StabCode ι} (C : ℕ → LocationFlagCircuit ι w)
    (hC : ∀ j, (C j).pauli ∈ S.hat) :
    ∃ H : ℕ → FlagHCircuit ι w, (∀ j, (H j).C = C j) ∧ ∀ j, (H j).measOp ∈ S := by
  have key : ∀ j, ∃ k₀, (toH (C j) k₀).measOp ∈ S := by
    intro j
    have hh := StabCode.mem_or_neg_mem_of_isHermitian (S := S)
      (Pauli.isHermitian_herm (C j).pauli) (by rw [Pauli.toSymp_herm]; exact hC j)
    rcases hh with hg | hg
    · obtain ⟨k₀, hk⟩ := exists_toH_measOp hg (C j) (by rw [Pauli.toSymp_herm])
      exact ⟨k₀, hk ▸ hg⟩
    · obtain ⟨k₀, hk⟩ := exists_toH_measOp hg (C j) (by rw [GenPauli.toSymp_neg,
        Pauli.toSymp_herm])
      exact ⟨k₀, hk ▸ hg⟩
  choose k₀ hk using key
  exact ⟨fun j => toH (C j) (k₀ j), fun _ => rfl, hk⟩

end Layer

/-! ### Distance from a decoder -/

section Dist

variable {ι : Type*} [Fintype ι]

/-- **A decoder that corrects every single error gives distance at least three**: a vector of the
normalizer of weight at most two is the sum of two vectors of weight at most one with the same
syndrome, which the decoder corrects to the same class. -/
theorem distGE_three_of_decoder {S : StabCode ι} {m : ℕ} {M : ℕ → Symp ι F2}
    (hMV : ∀ j < m, M j ∈ S.hat) {δ₀ : (Fin m → F2) → Symp ι F2}
    (hδ₀ : ∀ g, Symp.weight g ≤ 1 → g + δ₀ (syn (fun j : Fin m => M j) g) ∈ S.hat) :
    S.DistGE 3 := by
  rw [StabCode.distGE_iff_symp]
  intro v hv hw
  obtain ⟨a, b, ha, hb, rfl⟩ := Symp.exists_neg_add_eq_of_weight_le (t := 1) (v := v) (by omega)
  rw [f2_neg] at hv ⊢
  have hs : syn (fun j : Fin m => M j) a = syn (fun j : Fin m => M j) b := by
    have h0 := syn_eq_zero_of_dual hMV hv
    rw [syn_add] at h0
    have h1 := add_eq_zero_iff_eq_neg.1 h0
    rwa [f2_neg] at h1
  have h := add_mem (hδ₀ a ha) (hδ₀ b hb)
  rw [hs, show b + δ₀ (syn (fun j : Fin m => M j) b) = δ₀ (syn (fun j : Fin m => M j) b) + b by
    abel, ← add_assoc, add_assoc a, ← two_smul F2, show (2 : F2) = 0 by decide, zero_smul,
    add_zero] at h
  exact h

end Dist

/-! ### The Steane code -/

section Steane

open FlagSteane

/-- Every generator vector of the flagged Steane circuits is in the stabilizer space. -/
theorem steane_gen_mem (j : ℕ) : gen j ∈ steaneV := by
  by_cases hj : j < 6
  · exact gen_mem j hj
  · have hk : 3 + (j - 3) % 3 < 6 := by omega
    have hr : FlagSteane.row j = FlagSteane.row (3 + (j - 3) % 3) := by
      ext
      simp only [FlagSteane.row]
      split_ifs <;> omega
    have h : gen j = gen (3 + (j - 3) % 3) := by
      simp only [gen, circ, hr, show ¬ j < 3 by omega, show ¬ 3 + (j - 3) % 3 < 3 by omega,
        ↓reduceIte]
    rw [h]
    exact gen_mem _ hk

/-- **Every stabilizer of the Steane code space has distance at least three.** -/
theorem steane_distGE {S : StabCode (Fin 7)} (hSV : S.hat = steaneV) : S.DistGE 3 :=
  distGE_three_of_decoder (m := 6) (M := gen) (fun j hj => hSV ▸ gen_mem j hj)
    (fun g hg => hSV ▸ dec_none_mem g hg)

/-- **Flagged Hilbert circuits for the Steane code**: for every stabilizer with the Steane code
space, with any signs, flagged circuits above the frame circuits `circ j` whose measured
operators are elements of the stabilizer. -/
theorem exists_steane_flagHCircuits {S : StabCode (Fin 7)} (hSV : S.hat = steaneV) :
    ∃ H : ℕ → FlagHCircuit (Fin 7) 4, (∀ j, (H j).C = circ j) ∧ ∀ j, (H j).measOp ∈ S :=
  exists_flagHCircuits circ fun j => hSV ▸ steane_gen_mem j

theorem steane_hFT {S : StabCode (Fin 7)} (hSV : S.hat = steaneV) {H : ℕ → FlagHCircuit (Fin 7) 4}
    (hHC : ∀ j, (H j).C = circ j) :
    (flagFTEC (fun j => (H j).C.gadget) 6 steaneDec).IsFTEC S.hat 1 := by
  have h : (fun j => (H j).C.gadget) = fun j => (circ j).gadget := funext fun j => by rw [hHC j]
  rw [h, hSV]
  exact steaneFTEC_isFTEC

/-- **Flag error correction for the Steane code in Hilbert space, round 3 skipped**: the
Chao–Reichardt protocol with two extra qubits. For every stabilizer `S` with the Steane code space
and flagged circuits `H j` above `circ j` measuring elements of `S`, all records that skip round
3, every fault path `Φ` and every choice of Kraus operators of arbitrary CP maps at its locations,
the Kraus operator of the noisy two-round circuit satisfies the Hilbert ECRP and ECCP with `#Φ`
faults, for every frame of least weight of the code. -/
theorem steaneFlag2_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode (Fin 7)} (hSV : S.hat = steaneV)
    {H : ℕ → FlagHCircuit (Fin 7) 4} (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hskip : FlagSkip 6 o r)
    {Φ : Finset ((SeqLoc (FLoc 4) 6 ⊕ SeqLoc (FLoc 4) 6) ⊕ Fin 7)}
    {A : (SeqLoc (FLoc 4) 6 ⊕ SeqLoc (FLoc 4) 6) ⊕ Fin 7 → Type*}
    {K : ∀ l, A l → Matrix (Fin 7 ⊕ Fin 2 → F2) (Fin 7 ⊕ Fin 2 → F2) ℂ}
    (hK : (flag2Circuit H scheduleOK_four 6 steaneDec o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1
      ((flag2Circuit H scheduleOK_four 6 steaneDec o r).krausOp K a) Φ.card :=
  flag2Circuit_hilbert_isFTECH H _ hM (steane_distGE hSV) (steane_hFT hSV hHC) F z hMin hskip hK a

/-- **Flag error correction for the Steane code in Hilbert space, round 3 run.** As
`steaneFlag2_hilbert_isFTECH`, for the records that do not skip round 3. -/
theorem steaneFlag3_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode (Fin 7)} (hSV : S.hat = steaneV)
    {H : ℕ → FlagHCircuit (Fin 7) 4} (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hrun : ¬ FlagSkip 6 o r)
    {Φ : Finset (((SeqLoc (FLoc 4) 6 ⊕ SeqLoc (FLoc 4) 6) ⊕ SeqLoc (FLoc 4) 6) ⊕ Fin 7)}
    {A : ((SeqLoc (FLoc 4) 6 ⊕ SeqLoc (FLoc 4) 6) ⊕ SeqLoc (FLoc 4) 6) ⊕ Fin 7 → Type*}
    {K : ∀ l, A l → Matrix (Fin 7 ⊕ Fin 2 → F2) (Fin 7 ⊕ Fin 2 → F2) ℂ}
    (hK : (flag3Circuit H scheduleOK_four 6 steaneDec o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1
      ((flag3Circuit H scheduleOK_four 6 steaneDec o r).krausOp K a) Φ.card :=
  flag3Circuit_hilbert_isFTECH H _ hM (steane_distGE hSV) (steane_hFT hSV hHC) F z hMin hrun hK a

end Steane

/-! ### The five-qubit code -/

section Five

open FlagFive

/-- Every generator vector of the flagged five-qubit circuits is in the stabilizer space. -/
theorem five_gen_mem (j : ℕ) : gen j ∈ fiveV := by
  have h : gen j = gen (j % 4) := by
    simp only [gen, circ, Nat.mod_mod]
  rw [h]
  exact gen_mem _ (Nat.mod_lt _ (by norm_num))

/-- **Every stabilizer of the five-qubit code space has distance at least three.** -/
theorem five_distGE {S : StabCode (Fin 5)} (hSV : S.hat = fiveV) : S.DistGE 3 :=
  distGE_three_of_decoder (m := 4) (M := gen) (fun j hj => hSV ▸ gen_mem j hj)
    (fun g hg => hSV ▸ dec_none_mem g hg)

/-- **Flagged Hilbert circuits for the five-qubit code**, for every stabilizer with its code
space. -/
theorem exists_five_flagHCircuits {S : StabCode (Fin 5)} (hSV : S.hat = fiveV) :
    ∃ H : ℕ → FlagHCircuit (Fin 5) 4, (∀ j, (H j).C = circ j) ∧ ∀ j, (H j).measOp ∈ S :=
  exists_flagHCircuits circ fun j => hSV ▸ five_gen_mem j

theorem five_hFT {S : StabCode (Fin 5)} (hSV : S.hat = fiveV) {H : ℕ → FlagHCircuit (Fin 5) 4}
    (hHC : ∀ j, (H j).C = circ j) :
    (flagFTEC (fun j => (H j).C.gadget) 4 fiveDec).IsFTEC S.hat 1 := by
  have h : (fun j => (H j).C.gadget) = fun j => (circ j).gadget := funext fun j => by rw [hHC j]
  rw [h, hSV]
  exact fiveFTEC_isFTEC

/-- **Flag error correction for the five-qubit code in Hilbert space, round 3 skipped.** -/
theorem fiveFlag2_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode (Fin 5)} (hSV : S.hat = fiveV)
    {H : ℕ → FlagHCircuit (Fin 5) 4} (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hskip : FlagSkip 4 o r)
    {Φ : Finset ((SeqLoc (FLoc 4) 4 ⊕ SeqLoc (FLoc 4) 4) ⊕ Fin 5)}
    {A : (SeqLoc (FLoc 4) 4 ⊕ SeqLoc (FLoc 4) 4) ⊕ Fin 5 → Type*}
    {K : ∀ l, A l → Matrix (Fin 5 ⊕ Fin 2 → F2) (Fin 5 ⊕ Fin 2 → F2) ℂ}
    (hK : (flag2Circuit H scheduleOK_four 4 fiveDec o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1
      ((flag2Circuit H scheduleOK_four 4 fiveDec o r).krausOp K a) Φ.card :=
  flag2Circuit_hilbert_isFTECH H _ hM (five_distGE hSV) (five_hFT hSV hHC) F z hMin hskip hK a

/-- **Flag error correction for the five-qubit code in Hilbert space, round 3 run.** -/
theorem fiveFlag3_hilbert_isFTECH {κs : Type*} [Fintype κs] [DecidableEq κs] {lam : Type*}
    [Fintype lam] [DecidableEq lam] {S : StabCode (Fin 5)} (hSV : S.hat = fiveV)
    {H : ℕ → FlagHCircuit (Fin 5) 4} (hHC : ∀ j, (H j).C = circ j) (hM : ∀ j, (H j).measOp ∈ S)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {o r : ℕ → ℕ → F2} (hrun : ¬ FlagSkip 4 o r)
    {Φ : Finset (((SeqLoc (FLoc 4) 4 ⊕ SeqLoc (FLoc 4) 4) ⊕ SeqLoc (FLoc 4) 4) ⊕ Fin 5)}
    {A : ((SeqLoc (FLoc 4) 4 ⊕ SeqLoc (FLoc 4) 4) ⊕ SeqLoc (FLoc 4) 4) ⊕ Fin 5 → Type*}
    {K : ∀ l, A l → Matrix (Fin 5 ⊕ Fin 2 → F2) (Fin 5 ⊕ Fin 2 → F2) ℂ}
    (hK : (flag3Circuit H scheduleOK_four 4 fiveDec o r).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    Gadget.IsFTECH F z 1
      ((flag3Circuit H scheduleOK_four 4 fiveDec o r).krausOp K a) Φ.card :=
  flag3Circuit_hilbert_isFTECH H _ hM (five_distGE hSV) (five_hFT hSV hHC) F z hMin hrun hK a

end Five

end FlagHilbert

end PauliFrame
