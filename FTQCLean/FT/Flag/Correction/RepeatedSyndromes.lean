/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Correction.LocationDistanceThree

/-!
# Fault-tolerant error correction with flags and repeated syndromes

The Chao–Reichardt protocol of `FTQCLean.FT.Flag.Correction.LocationDistanceThree` stops the flagged
round early and measures the syndrome once more; it satisfies the error-correction correctness
property for one fault, but not the recovery property from arbitrary inputs
(`PauliFrame.FlagSteane.not_isECRP_one`): when the input already stops the flagged round, a fault in
the second round can leave an inconsistent syndrome. Repeating the syndrome measurement until it is
confirmed, as in the flag protocols of Chamberland and Beverland, removes this problem. For one
fault (`t = 1`):

1. measure all generators with flagged circuits (round 1);
2. if round 1 raised a flag at generator `j`, measure all generators again (round 2) and correct
   with the decoder for a flag at `j`;
3. otherwise measure all generators again with flagged circuits (round 2); if round 2 raised a flag
   at `j`, measure once more (round 3) and correct with the decoder for a flag at `j`;
4. otherwise, if the syndromes of rounds 1 and 2 agree, correct from it; if not, measure once more
   (round 3) and correct from round 3.

With one fault, a round that is used for decoding is fault-free or is preceded by a fault-free
round with the same syndrome, so the correction matches the data up to the error of that one fault.

## Main definitions

* `PauliFrame.flagBits`, `PauliFrame.firstFlag`: the syndrome and the first flag of a full
  flagged round.
* `PauliFrame.flagFTEC`: the error-correction gadget.

## Main statements

* `PauliFrame.flagFTECCore_spec`: which error and which syndrome the protocol corrects.
* `PauliFrame.flagFTEC_passesFilter`, `PauliFrame.flagFTEC_decodes`: the sharp forms of the two
  properties.
* `PauliFrame.flagFTEC_isFTEC`: the gadget is a fault-tolerant error-correction gadget for `t = 1`
  (ECRP and ECCP, Gottesman, Definitions 10.16–10.18), for every stabilizer code and flagged
  gadgets with the flag property, provided the decoder matches every syndrome, corrects every error
  of weight at most one, and after a flag of generator `j` every flagged error of `H j`.

## Fault counting

As in `FTQCLean.FT.Flag.Correction.LocationDistanceThree`, the fault count of a branch counts the
faults of all three rounds, including a third round that the protocol skips.

Sources: R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329; C. Chamberland and M. E. Beverland,
*Flag fault-tolerant error correction with arbitrary distance codes*, Quantum 2, 53 (2018),
arXiv:1708.02246, Section III.
-/

open Finset

namespace PauliFrame

section FlagFTEC

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {Ψ : ℕ → Type*}

/-- The syndrome reported by a full flagged round of `m` measurements. -/
def flagBits (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (m : ℕ) (e : Symp ι F2)
    (ψ : (j : ℕ) → Ψ j) :
    Fin m → F2 :=
  fun j => (G j).bit (locationFlagTraj G e ψ j) (ψ j)

open Classical in
/-- The first flagged measurement of a full flagged round of `m` measurements, if any. -/
noncomputable def firstFlag (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (m : ℕ) (ψ : (j : ℕ) → Ψ j) :
    Option ℕ :=
  if h : ∃ j, j < m ∧ (G j).flag (ψ j) ≠ 0 then some (Nat.find h) else none

/-- The number of faults of a full flagged round. -/
def flagFaults (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (m : ℕ) (ψ : (j : ℕ) → Ψ j) : ℕ :=
  ∑ j ∈ range m, (G j).faults (ψ j)

theorem firstFlag_eq_none {G : (j : ℕ) → LocationFlagGadget ι (Ψ j)} {m : ℕ} {ψ : (j : ℕ) → Ψ j}
    (h : ∀ j < m, (G j).flag (ψ j) = 0) : firstFlag G m ψ = none := by
  classical
  have hn : ¬ ∃ j, j < m ∧ (G j).flag (ψ j) ≠ 0 := fun ⟨j, hj, hf⟩ => hf (h j hj)
  simp [firstFlag, hn]

theorem firstFlag_eq_some {G : (j : ℕ) → LocationFlagGadget ι (Ψ j)} {m j : ℕ} {ψ : (j : ℕ) → Ψ j}
    (h : firstFlag G m ψ = some j) : j < m ∧ (G j).flag (ψ j) ≠ 0 := by
  classical
  unfold firstFlag at h
  split_ifs at h with hex
  · obtain rfl := Option.some.inj h
    exact Nat.find_spec hex

/-- The branch of the gadget: the branches of the three flagged rounds and the faults of the final
transversal correction. -/
structure FlagRounds (ι : Type*) [Fintype ι] (Ψ : ℕ → Type*) where
  /-- The branch of round 1. -/
  r1 : (j : ℕ) → Ψ j
  /-- The branch of round 2. -/
  r2 : (j : ℕ) → Ψ j
  /-- The branch of round 3. -/
  r3 : (j : ℕ) → Ψ j
  /-- The Pauli faults of the final transversal correction. -/
  corr : Symp ι F2

/-- The data frame before the final correction faults. -/
noncomputable def flagFTECCore (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (m : ℕ)
    (δ : Option ℕ → (Fin m → F2) → Symp ι F2) (e : Symp ι F2) (φ : FlagRounds ι Ψ) :
    Symp ι F2 :=
  let x1 := locationFlagTraj G e φ.r1 m
  let x2 := locationFlagTraj G x1 φ.r2 m
  let x3 := locationFlagTraj G x2 φ.r3 m
  match firstFlag G m φ.r1 with
  | some j => x2 + δ (some j) (flagBits G m x1 φ.r2)
  | none =>
    match firstFlag G m φ.r2 with
    | some j => x3 + δ (some j) (flagBits G m x2 φ.r3)
    | none =>
      if flagBits G m e φ.r1 = flagBits G m x1 φ.r2 then x2 + δ none (flagBits G m x1 φ.r2)
      else x3 + δ none (flagBits G m x2 φ.r3)

/-- **Flag error correction with repeated syndromes** for one fault: up to three full flagged
rounds of the `m` generator measurements `G j`, the decoder `δ` with the flag information, and
the final correction faults. -/
noncomputable def flagFTEC (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (m : ℕ)
    (δ : Option ℕ → (Fin m → F2) → Symp ι F2) : ECGadget ι (FlagRounds ι Ψ) where
  out e φ := flagFTECCore G m δ e φ + φ.corr
  faults φ := flagFaults G m φ.r1 + flagFaults G m φ.r2 + flagFaults G m φ.r3 +
    Symp.weight φ.corr

variable {M : ℕ → Symp ι F2} {m : ℕ} {H : ℕ → Set (Symp ι F2)}
  {G : (j : ℕ) → LocationFlagGadget ι (Ψ j)}

/-- **A fault-free flagged round** changes the data only by stabilizers, reports the syndrome of
its input and raises no flag. -/
theorem flagRound_clean (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hG : ∀ j, (G j).IsFlagStep (M j) (H j)) (x : Symp ι F2) (ψ : (j : ℕ) → Ψ j)
    (h0 : flagFaults G m ψ = 0) :
    locationFlagTraj G x ψ m + x ∈ V ∧ flagBits G m x ψ = syn (fun j : Fin m => M j) x ∧
      firstFlag G m ψ = none := by
  have hz : ∀ j < m, (G j).faults (ψ j) = 0 := fun j hj =>
    (Finset.sum_eq_zero_iff.1 h0) j (Finset.mem_range.2 hj)
  have htr : ∀ k ≤ m, locationFlagTraj G x ψ k + x ∈ V := fun k hk =>
    flagTraj_clean (k₀ := 0) hMV hG x ψ k (Nat.zero_le _) hk fun j _ hj => hz j (by omega)
  refine ⟨htr m le_rfl, ?_, firstFlag_eq_none fun j hj => ((hG j).clean x (ψ j) (hz j hj)).2.2⟩
  funext j
  rw [flagBits, ((hG j).clean _ _ (hz j j.isLt)).2.1, syn_apply]
  exact form_eq_of_add_mem (hV (hMV j j.isLt)) (htr j j.isLt.le)

/-- **A flagged round with at most one fault** changes the data by stabilizers and an error `g`:
of weight at most the number of faults when no flag is raised, and in `H j` when `j` is the first
flagged measurement. -/
theorem flagRound_one (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hG : ∀ j, (G j).IsFlagStep (M j) (H j)) (x : Symp ι F2) (ψ : (j : ℕ) → Ψ j)
    (h1 : flagFaults G m ψ ≤ 1) :
    ∃ g : Symp ι F2, locationFlagTraj G x ψ m + x + g ∈ V ∧
      (firstFlag G m ψ = none → Symp.weight g ≤ flagFaults G m ψ) ∧
      ∀ j, firstFlag G m ψ = some j → g ∈ H j := by
  by_cases h0 : flagFaults G m ψ = 0
  · obtain ⟨ht, -, hf⟩ := flagRound_clean hV hMV hG x ψ h0
    refine ⟨0, by rwa [add_zero], fun _ => by simp, fun j hj => ?_⟩
    rw [hf] at hj
    simp at hj
  · obtain ⟨j0, hj0m, hj0⟩ : ∃ j0 ∈ range m, (G j0).faults (ψ j0) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h0 (Finset.sum_eq_zero hcon)
    have hj0m' := Finset.mem_range.1 hj0m
    have hle := Finset.single_le_sum (f := fun j => (G j).faults (ψ j))
      (fun _ _ => Nat.zero_le _) hj0m
    have hone : (G j0).faults (ψ j0) ≤ 1 := hle.trans h1
    have hz : ∀ j < m, j ≠ j0 → (G j).faults (ψ j) = 0 := by
      intro j hj hne
      have := faults_pair_le (f := fun j => (G j).faults (ψ j)) hj hj0m' hne
      unfold flagFaults at h1
      omega
    have hpre : locationFlagTraj G x ψ j0 + x ∈ V :=
      flagTraj_clean (k₀ := 0) hMV hG x ψ j0 (Nat.zero_le _) hj0m'.le
        fun j _ hj => hz j (by omega) (by omega)
    obtain ⟨a, g, hout, hg0, hgH⟩ := (hG j0).single (locationFlagTraj G x ψ j0) (ψ j0) hone
    have hpost := flagTraj_clean (k₀ := j0 + 1) hMV hG x ψ m (by omega) le_rfl
      fun j hj1 hj2 => hz j hj2 (by omega)
    have hflag : ∀ j < m, j ≠ j0 → (G j).flag (ψ j) = 0 := fun j hj hne =>
      ((hG j).clean x (ψ j) (hz j hj hne)).2.2
    refine ⟨g, ?_, fun hn => ?_, fun j hj => ?_⟩
    · have : locationFlagTraj G x ψ m + x + g =
        (locationFlagTraj G x ψ m + locationFlagTraj G x ψ (j0 + 1)) +
          (locationFlagTraj G x ψ j0 + x) + a • M j0 := by
        change _ = _ + ((G j0).out _ _) + _ + _
        rw [hout]
        f2_abel
      rw [this]
      exact V.add_mem (V.add_mem hpost hpre) (V.smul_mem a (hMV j0 hj0m'))
    · have hf0 : (G j0).flag (ψ j0) = 0 := by
        by_contra hf
        classical
        have hex : ∃ j, j < m ∧ (G j).flag (ψ j) ≠ 0 := ⟨j0, hj0m', hf⟩
        simp [firstFlag, hex] at hn
      exact (hg0 hf0).trans hle
    · obtain ⟨hjm, hfj⟩ := firstFlag_eq_some hj
      have hjj : j = j0 := by
        by_contra hne
        exact hfj (hflag j hjm hne)
      subst hjj
      exact hgH hfj

/-- **What the protocol corrects.** With at most one fault in the rounds, the frame before the final
faults is `e + g + g'` corrected from the syndrome of `e + g`, up to a stabilizer: `g` is the error
made before the decoded round and `g'` an error the decoded syndrome does not see. Without a flag
their weights are bounded by the faults; after a flag of generator `j`, `g ∈ H j` and `g' = 0`. -/
theorem flagFTECCore_spec (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hG : ∀ j, (G j).IsFlagStep (M j) (H j)) (δ : Option ℕ → (Fin m → F2) → Symp ι F2)
    (e : Symp ι F2) (φ : FlagRounds ι Ψ)
    (hs : flagFaults G m φ.r1 + flagFaults G m φ.r2 + flagFaults G m φ.r3 ≤ 1) :
    ∃ (o : Option ℕ) (g g' : Symp ι F2),
      flagFTECCore G m δ e φ + (e + g + g' + δ o (syn (fun j : Fin m => M j) (e + g))) ∈ V ∧
      (o = none → Symp.weight g + Symp.weight g' ≤
        flagFaults G m φ.r1 + flagFaults G m φ.r2 + flagFaults G m φ.r3) ∧
      ∀ j, o = some j → j < m ∧ g ∈ H j ∧ g' = 0 ∧
        flagFaults G m φ.r1 + flagFaults G m φ.r2 + flagFaults G m φ.r3 = 1 := by
  set x1 := locationFlagTraj G e φ.r1 m with hx1
  set x2 := locationFlagTraj G x1 φ.r2 m with hx2
  set x3 := locationFlagTraj G x2 φ.r3 m with hx3
  have c1 := flagRound_clean hV hMV hG e φ.r1
  have c2 := flagRound_clean hV hMV hG x1 φ.r2
  have c3 := flagRound_clean hV hMV hG x2 φ.r3
  obtain ⟨g1, t1, w1, f1⟩ := flagRound_one hV hMV hG e φ.r1 (by omega)
  obtain ⟨g2, t2, w2, f2⟩ := flagRound_one hV hMV hG x1 φ.r2 (by omega)
  rw [← hx1] at c1 t1
  rw [← hx2] at c2 t2
  rw [← hx3] at c3
  -- the correction from the syndrome of `x`, where `x` is `e + g` up to a stabilizer
  have key : ∀ {o y x g g'}, y + x + g' ∈ V → x + e + g ∈ V →
      y + δ o (syn (fun j : Fin m => M j) x) +
        (e + g + g' + δ o (syn (fun j : Fin m => M j) (e + g))) ∈ V := by
    intro o y x g g' hy hx
    rw [syn_eq_of_add_mem hV hMV (show x + (e + g) ∈ V by rwa [← add_assoc])]
    convert V.add_mem hy hx using 1
    f2_abel
  unfold flagFTECCore
  dsimp only
  rw [← hx1, ← hx2, ← hx3]
  cases h1 : firstFlag G m φ.r1 with
  | some j =>
    have h0 : flagFaults G m φ.r1 ≠ 0 := fun h => by simp [(c1 h).2.2] at h1
    obtain ⟨t2, b2, -⟩ := c2 (by omega)
    refine ⟨some j, g1, 0, by rw [b2]; exact key (by rwa [add_zero]) t1, by simp, ?_⟩
    rintro _ ⟨⟩
    exact ⟨(firstFlag_eq_some h1).1, f1 j h1, rfl, by omega⟩
  | none =>
  have w1 := w1 h1
  cases h2 : firstFlag G m φ.r2 with
  | some j =>
    have h0 : flagFaults G m φ.r2 ≠ 0 := fun h => by simp [(c2 h).2.2] at h2
    obtain ⟨t3, b3, -⟩ := c3 (by omega)
    refine ⟨some j, g2, 0, ?_, by simp, ?_⟩
    · dsimp only
      rw [b3]
      refine key (by rwa [add_zero]) ?_
      convert V.add_mem t2 (c1 (by omega)).1 using 1
      f2_abel
    · rintro _ ⟨⟩
      exact ⟨(firstFlag_eq_some h2).1, f2 j h2, rfl, by omega⟩
  | none =>
  have w2 := w2 h2
  dsimp only
  split_ifs with hb
  · by_cases h0 : flagFaults G m φ.r1 = 0
    · -- the syndrome of `e`; the error of round 2 stays
      obtain ⟨t1, b1, -⟩ := c1 h0
      refine ⟨none, 0, g2, ?_, fun _ => by simp only [Symp.weight_zero]; omega, by simp⟩
      rw [← hb, b1]
      refine key ?_ (by simp [ZModModule.add_self])
      convert V.add_mem t2 t1 using 1
      f2_abel
    · obtain ⟨t2, b2, -⟩ := c2 (by omega)
      refine ⟨none, g1, 0, ?_, fun _ => by simp only [Symp.weight_zero]; omega, by simp⟩
      rw [b2]
      exact key (by rwa [add_zero]) t1
  · -- the syndromes differ, so the fault is in round 1 or 2
    have h0 : flagFaults G m φ.r3 = 0 := by
      by_contra h0
      obtain ⟨t1, b1, -⟩ := c1 (by omega)
      exact hb (by rw [b1, (c2 (by omega)).2.1, syn_eq_of_add_mem hV hMV t1])
    obtain ⟨t3, b3, -⟩ := c3 h0
    refine ⟨none, g1 + g2, 0, ?_, fun _ => ?_, by simp⟩
    · rw [b3]
      refine key (by rwa [add_zero]) ?_
      convert V.add_mem t2 t1 using 1
      f2_abel
    · have := Symp.weight_add_le g1 g2
      simp only [Symp.weight_zero]
      omega

/-- **Recovery, sharp form.** With `s ≤ 1` faults the output passes the `s`-filter, whatever the
input, provided the decoder matches every syndrome. -/
theorem flagFTEC_passesFilter (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hspan : ∀ x, syn (fun j : Fin m => M j) x = 0 → x ∈ Symp.dual V)
    (hG : ∀ j, (G j).IsFlagStep (M j) (H j)) {δ : Option ℕ → (Fin m → F2) → Symp ι F2}
    (hmatch : ∀ o x, syn (fun j : Fin m => M j) (δ o (syn (fun j : Fin m => M j) x)) =
      syn (fun j : Fin m => M j) x)
    (e : Symp ι F2) (φ : FlagRounds ι Ψ) (hs : (flagFTEC G m δ).faults φ ≤ 1) :
    PassesFilter V ((flagFTEC G m δ).faults φ) ((flagFTEC G m δ).out e φ) := by
  refine PassesFilter.add_weight ?_ le_rfl
  obtain ⟨o, g, g', hc, hw, hF⟩ := flagFTECCore_spec hV hMV hG δ e φ (Nat.le_of_add_right_le hs)
  refine ⟨g', ?_, ?_⟩
  · cases o with
    | none => exact (Nat.le_add_left _ _).trans (hw rfl)
    | some j => simp [(hF j rfl).2.2.1]
  · have hd : e + g + δ o (syn (fun j : Fin m => M j) (e + g)) ∈ Symp.dual V :=
      hspan _ (by rw [syn_add, hmatch, ZModModule.add_self])
    convert (Symp.dual V).add_mem (hV hc) hd using 1
    f2_abel

/-- **Correctness, sharp form.** With `r` input errors and `s` faults, `r + s ≤ 1`, the output is
at most `r + s` errors away from the input logical frame, provided the decoder corrects every
error of weight at most one and, after a flag of generator `j`, every flagged error of `H j`. -/
theorem flagFTEC_decodes (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hG : ∀ j, (G j).IsFlagStep (M j) (H j)) {δ : Option ℕ → (Fin m → F2) → Symp ι F2}
    (hδ0 : ∀ g, Symp.weight g ≤ 1 → g + δ none (syn (fun j : Fin m => M j) g) ∈ V)
    (hδF : ∀ j < m, ∀ g ∈ H j, g + δ (some j) (syn (fun j : Fin m => M j) g) ∈ V)
    {r : ℕ} {e l : Symp ι F2} (φ : FlagRounds ι Ψ) (hl : l ∈ Symp.dual V)
    (hd : Decodes V r e l) (hs : r + (flagFTEC G m δ).faults φ ≤ 1) :
    Decodes V (r + (flagFTEC G m δ).faults φ) ((flagFTEC G m δ).out e φ) l := by
  have hfa : (flagFTEC G m δ).faults φ = flagFaults G m φ.r1 + flagFaults G m φ.r2 +
      flagFaults G m φ.r3 + Symp.weight φ.corr := rfl
  rw [hfa] at hs ⊢
  rw [← add_assoc]
  refine Decodes.add_weight ?_ le_rfl
  obtain ⟨o, g, g', hc, hw, hF⟩ := flagFTECCore_spec hV hMV hG δ e φ (by omega)
  obtain ⟨f, hf, hm⟩ := hd
  -- the decoder sees the syndrome of `f + g`
  have hsyn : syn (fun j : Fin m => M j) (e + g) = syn (fun j : Fin m => M j) (f + g) := by
    have hef : e + g + (f + g) ∈ Symp.dual V := by
      convert (Symp.dual V).add_mem (hV hm) hl using 1
      f2_abel
    rw [← sub_eq_zero, f2_sub, ← syn_add]
    exact syn_eq_zero_of_dual hMV hef
  have hδ : f + g + δ o (syn (fun j : Fin m => M j) (f + g)) ∈ V := by
    cases o with
    | none =>
      have := hw rfl
      exact hδ0 _ ((Symp.weight_add_le f g).trans (by omega))
    | some j =>
      obtain ⟨hj, hg, -, h1⟩ := hF j rfl
      rw [Symp.weight_eq_zero.1 (show Symp.weight f = 0 by omega), zero_add]
      exact hδF j hj g hg
  refine ⟨g', ?_, ?_⟩
  · cases o with
    | none => have := hw rfl; omega
    | some j => simp [(hF j rfl).2.2.1]
  · rw [hsyn] at hc
    convert V.add_mem (V.add_mem hc hδ) hm using 1
    f2_abel

/-- **Flag error correction with repeated syndromes is fault tolerant for one fault**: it
satisfies ECRP and ECCP for `t = 1` (Gottesman, Definitions 10.16–10.18). -/
theorem flagFTEC_isFTEC (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hspan : ∀ x, syn (fun j : Fin m => M j) x = 0 → x ∈ Symp.dual V)
    (hG : ∀ j, (G j).IsFlagStep (M j) (H j)) {δ : Option ℕ → (Fin m → F2) → Symp ι F2}
    (hmatch : ∀ o x, syn (fun j : Fin m => M j) (δ o (syn (fun j : Fin m => M j) x)) =
      syn (fun j : Fin m => M j) x)
    (hδ0 : ∀ g, Symp.weight g ≤ 1 → g + δ none (syn (fun j : Fin m => M j) g) ∈ V)
    (hδF : ∀ j < m, ∀ g ∈ H j, g + δ (some j) (syn (fun j : Fin m => M j) g) ∈ V) :
    (flagFTEC G m δ).IsFTEC V 1 :=
  ⟨fun e φ hs => flagFTEC_passesFilter hV hMV hspan hG hmatch e φ hs,
    fun _ _ _ φ hl hd hs => (flagFTEC_decodes hV hMV hG hδ0 hδF φ hl hd hs).mono hs⟩

end FlagFTEC

end PauliFrame
