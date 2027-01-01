/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Correction.RepEC
import FTQCLean.FT.Flag.Correction.Lookup
import FTQCLean.FT.Flag.Codes.Hamming
import FTQCLean.FT.Flag.Codes.RotatedSurface
import FTQCLean.FT.Flag.Codes.Shor
import FTQCLean.FT.Flag.Codes.LocationSurface
import FTQCLean.FT.Flag.Codes.QRM15
import FTQCLean.FT.Flag.Codes.SteaneProtocol
import FTQCLean.FT.Flag.Codes.ReedMuller

/-!
# Repeated flag error correction for one fault

For `t = 1` the flag error sets of `FTQCLean.FT.Flag.Correction.RepEC` are small: an error of
`InFlagErr P 1` is an error of weight at most one when no measurement was flagged, and a flagged
error of generator `j` when `P = [j]`; two flags need two faults (`PauliFrame.InFlagErr.one_cases`).
So the lookup decoder of `FTQCLean.FT.Flag.Correction.Lookup`, applied with the first flagged
measurement, corrects them under the same hypotheses as two-round flag error correction.

The repeated protocol for `t = 1` measures all generators with flagged circuits, at most four times,
and stops after the first round that raised no flag and reports the syndrome of the round before
(`t + 1 - m = 2` rounds without flags agreeing when no flag was seen), or after the first round
without a flag after a flagged round (`t + 1 - m = 1`).

## Main statements

* `PauliFrame.flagRepLookup_isFTEC`: repeated flag error correction with the lookup decoder is
  fault tolerant for one fault.
* `PauliFrame.flagRepCircuits_isFTEC`: the same for codes measured by flagged circuits, with the
  hypotheses of `PauliFrame.flagCircuits_isFTEC`.
* Instances: the `[[15, 7, 3]]` Hamming code, the distance-three rotated and unrotated surface
  codes, Shor's code, the `[[15, 1, 3]]` quantum Reed–Muller code, the Steane code and the
  `[[15, 1, 3]]` Reed–Muller code of `FTQCLean.FT.Flag.Codes.ReedMuller`.
-/

open Finset

namespace PauliFrame

section One

variable {ι : Type*} [Fintype ι]

/-- **Flag error sets for one fault**: no flag and weight at most one, or one flagged
measurement and one of its flagged errors. -/
theorem InFlagErr.one_cases {H : ℕ → Set (Symp ι F2)} {P : List ℕ} {E : Symp ι F2}
    (h : InFlagErr (fun j _ => H j) P 1 E) :
    (P = [] ∧ Symp.weight E ≤ 1) ∨ ∃ j, P = [j] ∧ E ∈ H j := by
  have hl := h.length_le
  match P, h, hl with
  | [], h, _ => exact Or.inl ⟨rfl, h.weight_le rfl⟩
  | [j], h, _ =>
    obtain ⟨v, h', u, hv, hh, hk, rfl⟩ := h.of_singleton j rfl
    have hu : u = 0 := Symp.weight_eq_zero.1 (by omega)
    exact Or.inr ⟨j, rfl, by rw [hu, add_zero]; exact hh⟩
  | _ :: _ :: _, _, hl => exact absurd hl (by simp)

/-- The lookup decoder with the first flagged measurement. -/
noncomputable def flagRepLookup (M : ℕ → Symp ι F2) (m : ℕ) (H : ℕ → Set (Symp ι F2)) :
    List ℕ → (Fin m → F2) → Symp ι F2 :=
  fun P => flagLookup M m H P.head?

variable {V : Submodule F2 (Symp ι F2)} {Ψ : ℕ → Type*}

/-- **Repeated flag error correction with the lookup decoder is fault tolerant for one fault**,
under the hypotheses of `PauliFrame.flagFTEC_flagLookup_isFTEC`, with at least four rounds. -/
theorem flagRepLookup_isFTEC {G : (j : ℕ) → LocationFlagGadget ι (Ψ j)} {M : ℕ → Symp ι F2} {m : ℕ}
    {H : ℕ → Set (Symp ι F2)}
    (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hspan : ∀ x, syn (fun j : Fin m => M j) x = 0 → x ∈ Symp.dual V)
    (hG : ∀ j, (G j).IsFlagStep (M j) (H j))
    (hD0 : ∀ g g', Symp.weight g ≤ 1 → Symp.weight g' ≤ 1 →
      syn (fun j : Fin m => M j) g = syn (fun j : Fin m => M j) g' → g + g' ∈ V)
    (hDF : ∀ j < m, ∀ g ∈ H j, ∀ g' ∈ H j,
      syn (fun j : Fin m => M j) g = syn (fun j : Fin m => M j) g' → g + g' ∈ V)
    {N : ℕ} (hN : 4 ≤ N) :
    (flagRepEC G m (flagRepLookup M m H) 1 N).IsFTEC V 1 := by
  refine flagRepEC_isFTEC (Hf := fun j _ => H j) hV hMV hspan (fun j => (hG j).isTFlagStep)
    (by omega) (fun P x => syn_flagLookup M m H _ x) ?_
  intro P E hP hE
  rcases InFlagErr.one_cases hE with ⟨rfl, hw⟩ | ⟨j, rfl, hj⟩
  · exact add_lookup_mem (S := {g | Symp.weight g ≤ 1}) (fun g hg g' hg' => hD0 g g' hg hg') hw
  · exact add_lookup_mem (hDF j (hP j (by simp))) hj

end One

section Circuits

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- Repeated flag error correction for the code measured by the flagged circuits `circ j`,
`j < r`, with the lookup decoder, at most `N` rounds. -/
noncomputable def flagRepCircuitsEC (circ : ℕ → LocationFlagCircuit ι w) (r N : ℕ) :
    ECGadget ι (FlagRepRounds ι fun _ => FLoc w → LocFault) :=
  flagRepEC (fun j => (circ j).gadget) r
    (flagRepLookup (fun j => (circ j).pauli) r fun j => (circ j).hookSet) 1 N

/-- **Repeated flag error correction for a code measured by flagged circuits is fault tolerant
for one fault**, under the hypotheses of `PauliFrame.flagCircuits_isFTEC`, with at least four
rounds. -/
theorem flagRepCircuits_isFTEC (hw : 2 ≤ w) (circ : ℕ → LocationFlagCircuit ι w) (r : ℕ)
    (hcomm : ∀ i j : Fin r, Symp.form (circ i).pauli (circ j).pauli = 0)
    (cs : List (Fin r → F2))
    (hD0 : ∀ (q q' : ι) (a b a' b' : F2),
      syn (fun j : Fin r => (circ j).pauli) (sgl q a b) =
        syn (fun j : Fin r => (circ j).pauli) (sgl q' a' b') →
      cs.any (fun c => decide (sgl q a b + sgl q' a' b' = ∑ i, c i • (circ i).pauli)) = true)
    (hDF : ∀ j : Fin r, (circ j).hookList.Forall fun g => (circ j).hookList.Forall fun g' =>
      syn (fun j : Fin r => (circ j).pauli) g = syn (fun j : Fin r => (circ j).pauli) g' →
      cs.any (fun c => decide (g + g' = ∑ i, c i • (circ i).pauli)) = true)
    {N : ℕ} (hN : 4 ≤ N) :
    (flagRepCircuitsEC circ r N).IsFTEC (circSpan circ r) 1 := by
  have : Nonempty ι := ⟨(circ 0).pos ⟨0, by omega⟩⟩
  refine flagRepLookup_isFTEC (G := fun j => (circ j).gadget) (M := fun j => (circ j).pauli)
    (H := fun j => (circ j).hookSet) (Symp.span_range_le_dual hcomm)
    (fun j hj => Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    (fun _ h => mem_dual_of_syn_eq_zero rfl h) (fun j => (circ j).isFlagStep hw) ?_ ?_ hN
  · intro g g' hg hg' hs
    obtain ⟨q, a, b, rfl⟩ := exists_sgl_of_weight_le_one hg
    obtain ⟨q', a', b', rfl⟩ := exists_sgl_of_weight_le_one hg'
    obtain ⟨c, -, hc⟩ := List.any_eq_true.1 (hD0 q q' a b a' b' hs)
    rw [of_decide_eq_true hc]
    exact sum_smul_mem_circSpan circ c
  · intro j hj g hg g' hg' hs
    obtain ⟨c, -, hc⟩ := List.any_eq_true.1 (List.forall_iff_forall_mem.1
      (List.forall_iff_forall_mem.1 (hDF ⟨j, hj⟩) g ((circ j).mem_hookList hg)) g'
      ((circ j).mem_hookList hg') hs)
    rw [of_decide_eq_true hc]
    exact sum_smul_mem_circSpan circ c

end Circuits

/-! ### Instances -/

/-- **Repeated flag error correction for the `[[15, 7, 3]]` Hamming code.** -/
theorem FlagHamming.hammingRep_isFTEC {N : ℕ} (hN : 4 ≤ N) :
    (flagRepCircuitsEC FlagHamming.circ 8 N).IsFTEC FlagHamming.hammingV 1 :=
  flagRepCircuits_isFTEC (by norm_num) _ 8 FlagHamming.comm FlagHamming.cs
    FlagHamming.dist_single FlagHamming.dist_flag hN

/-- **Repeated flag error correction for the distance-three rotated surface code.** -/
theorem FlagRotatedSurface.rotRep_isFTEC {N : ℕ} (hN : 4 ≤ N) :
    (flagRepCircuitsEC FlagRotatedSurface.circ 8 N).IsFTEC FlagRotatedSurface.rotV 1 :=
  flagRepCircuits_isFTEC (by norm_num) _ 8 FlagRotatedSurface.comm FlagRotatedSurface.cs
    FlagRotatedSurface.dist_single FlagRotatedSurface.dist_flag hN

/-- **Repeated flag error correction for Shor's code.** -/
theorem FlagShor.shorRep_isFTEC {N : ℕ} (hN : 4 ≤ N) :
    (flagRepCircuitsEC FlagShor.circ 8 N).IsFTEC FlagShor.shorV 1 :=
  flagRepCircuits_isFTEC (by norm_num) _ 8 FlagShor.comm FlagShor.cs
    FlagShor.dist_single FlagShor.dist_flag hN

/-- **Repeated flag error correction for the distance-three surface code.** -/
theorem FlagSurface.surfaceRep_isFTEC {N : ℕ} (hN : 4 ≤ N) :
    (flagRepCircuitsEC FlagSurface.circ 8 N).IsFTEC FlagSurface.surfaceV 1 :=
  flagRepCircuits_isFTEC (by norm_num) _ 8 FlagSurface.comm FlagSurface.cs
    FlagSurface.dist_single FlagSurface.dist_flag hN

/-- **Repeated flag error correction for the `[[15, 1, 3]]` quantum Reed–Muller code.** -/
theorem FlagQRM15.qrmRep_isFTEC {N : ℕ} (hN : 4 ≤ N) :
    (flagRepCircuitsEC FlagQRM15.circ 14 N).IsFTEC FlagQRM15.qrmV 1 :=
  flagRepCircuits_isFTEC (by norm_num) _ 14 FlagQRM15.comm FlagReedMuller.cs
    FlagQRM15.dist_single FlagQRM15.dist_flag hN

/-- **Repeated flag error correction for the Steane code.** -/
theorem FlagSteaneCode.steaneRep_isFTEC {N : ℕ} (hN : 4 ≤ N) :
    (flagRepCircuitsEC FlagSteaneCode.circ 6 N).IsFTEC FlagSteaneCode.steaneCodeV 1 :=
  flagRepCircuits_isFTEC (by norm_num) _ 6 FlagSteaneCode.comm FlagSteaneCode.cs
    FlagSteaneCode.dist_single FlagSteaneCode.dist_flag hN

/-- **Repeated flag error correction for the `[[15, 1, 3]]` Reed–Muller code.** -/
theorem FlagReedMuller.rmRep_isFTEC {N : ℕ} (hN : 4 ≤ N) :
    (flagRepCircuitsEC FlagReedMuller.circ 14 N).IsFTEC FlagReedMuller.rmV 1 :=
  flagRepCircuits_isFTEC (by norm_num) _ 14 FlagReedMuller.comm FlagReedMuller.cs
    FlagReedMuller.dist_single FlagReedMuller.dist_flag hN

end PauliFrame
