/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocationFlagEC

/-!
# Fault-tolerant error correction with flags and repeated syndromes

The Chao–Reichardt protocol of `FTQCLean.FT.LocationFlagEC` stops the flagged round early and
measures the syndrome once more; it satisfies the error-correction correctness property for one
fault, but not the recovery property from arbitrary inputs (`PauliFrame.FlagSteane.not_isECRP_one`):
when the input already stops the flagged round,
  a fault in the second round can leave an inconsistent
syndrome. Repeating the syndrome measurement until it is confirmed, as in the flag protocols of
Chamberland and Beverland, removes this problem. For one fault (`t = 1`):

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

* `PauliFrame.flagFTEC_passesFilter`, `PauliFrame.flagFTEC_decodes`: the sharp forms of the two
  properties.
* `PauliFrame.flagFTEC_isFTEC`: the gadget is a fault-tolerant error-correction gadget for `t = 1`
  (ECRP and ECCP, Gottesman, Definitions 10.16–10.18), for every stabilizer code and flagged
  gadgets with the flag property, provided the decoder matches every syndrome, corrects every error
  of weight at most one, and after a flag of generator `j` every flagged error of `H j`.

## Fault counting

As in `FTQCLean.FT.LocationFlagEC`,
  the fault count of a branch counts the faults of all three rounds,
including a third round that the protocol skips.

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

/-- Splitting the faults of a branch with at most one fault among the three rounds. -/
theorem rounds_cases {a b c d : ℕ} (h : a + b + c + d ≤ 1) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
      (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0) := by
  omega

section Core

variable (G) (δ : Option ℕ → (Fin m → F2) → Symp ι F2) (e : Symp ι F2) (φ : FlagRounds ι Ψ)

theorem core_flag1 {j : ℕ} (h : firstFlag G m φ.r1 = some j) :
    flagFTECCore G m δ e φ = locationFlagTraj G (locationFlagTraj G e φ.r1 m) φ.r2 m +
      δ (some j) (flagBits G m (locationFlagTraj G e φ.r1 m) φ.r2) := by
  simp only [flagFTECCore, h]

theorem core_flag2 {j : ℕ} (h1 : firstFlag G m φ.r1 = none) (h : firstFlag G m φ.r2 = some j) :
    flagFTECCore G m δ e φ =
      locationFlagTraj G (locationFlagTraj G (locationFlagTraj G e φ.r1 m) φ.r2 m) φ.r3 m +
      δ (some j) (flagBits G m (locationFlagTraj G (locationFlagTraj G e φ.r1 m) φ.r2 m) φ.r3) := by
  simp only [flagFTECCore, h1, h]

theorem core_eq (h1 : firstFlag G m φ.r1 = none) (h2 : firstFlag G m φ.r2 = none)
    (hb : flagBits G m e φ.r1 = flagBits G m (locationFlagTraj G e φ.r1 m) φ.r2) :
    flagFTECCore G m δ e φ = locationFlagTraj G (locationFlagTraj G e φ.r1 m) φ.r2 m +
      δ none (flagBits G m (locationFlagTraj G e φ.r1 m) φ.r2) := by
  simp only [flagFTECCore, h1, h2, hb, ↓reduceIte]

theorem core_ne (h1 : firstFlag G m φ.r1 = none) (h2 : firstFlag G m φ.r2 = none)
    (hb : flagBits G m e φ.r1 ≠ flagBits G m (locationFlagTraj G e φ.r1 m) φ.r2) :
    flagFTECCore G m δ e φ =
      locationFlagTraj G (locationFlagTraj G (locationFlagTraj G e φ.r1 m) φ.r2 m) φ.r3 m +
      δ none (flagBits G m (locationFlagTraj G (locationFlagTraj G e φ.r1 m) φ.r2 m) φ.r3) := by
  simp only [flagFTECCore, h1, h2, hb, ↓reduceIte]

end Core

/-- **Recovery, sharp form.** With `s ≤ 1` faults the output passes the `s`-filter, whatever the
input, provided the decoder matches every syndrome. -/
theorem flagFTEC_passesFilter (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hspan : ∀ x, syn (fun j : Fin m => M j) x = 0 → x ∈ Symp.dual V)
    (hG : ∀ j, (G j).IsFlagStep (M j) (H j)) {δ : Option ℕ → (Fin m → F2) → Symp ι F2}
    (hmatch : ∀ o x, syn (fun j : Fin m => M j) (δ o (syn (fun j : Fin m => M j) x)) =
      syn (fun j : Fin m => M j) x)
    (e : Symp ι F2) (φ : FlagRounds ι Ψ) (hs : (flagFTEC G m δ).faults φ ≤ 1) :
    PassesFilter V ((flagFTEC G m δ).faults φ) ((flagFTEC G m δ).out e φ) := by
  set Mm : Fin m → Symp ι F2 := fun j => M j with hMm
  set x1 := locationFlagTraj G e φ.r1 m with hx1
  set x2 := locationFlagTraj G x1 φ.r2 m with hx2
  set x3 := locationFlagTraj G x2 φ.r3 m with hx3
  have hfa : (flagFTEC G m δ).faults φ = flagFaults G m φ.r1 + flagFaults G m φ.r2 +
      flagFaults G m φ.r3 + Symp.weight φ.corr := rfl
  rw [hfa] at hs ⊢
  suffices hcore : PassesFilter V (flagFaults G m φ.r1 + flagFaults G m φ.r2 +
      flagFaults G m φ.r3) (flagFTECCore G m δ e φ) from hcore.add_weight le_rfl
  -- a corrected frame with a matching syndrome lies in the normalizer
  have hfix : ∀ (o : Option ℕ) (y z : Symp ι F2), y + z ∈ V →
      y + δ o (syn Mm z) ∈ Symp.dual V := by
    intro o y z hyz
    refine hspan _ ?_
    rw [syn_add, syn_eq_of_add_mem hV hMV hyz, hmatch, f2_add_self]
  have hpass : ∀ {k : ℕ} {y : Symp ι F2}, y ∈ Symp.dual V → PassesFilter V k y :=
    fun hy => ⟨0, by simp, by rwa [add_zero]⟩
  rcases rounds_cases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
  · -- no faults in the rounds
    obtain ⟨t1, b1, f1⟩ := flagRound_clean hV hMV hG e φ.r1 h1
    obtain ⟨t2, b2, f2⟩ := flagRound_clean hV hMV hG x1 φ.r2 h2
    have hsame : flagBits G m e φ.r1 = flagBits G m x1 φ.r2 := by
      rw [b1, b2, syn_eq_of_add_mem hV hMV t1]
    rw [core_eq G δ e φ f1 f2 hsame, b2]
    exact hpass (hfix none x2 x1 t2)
  · -- one fault in round 1
    obtain ⟨t2, b2, f2⟩ := flagRound_clean hV hMV hG x1 φ.r2 h2
    obtain ⟨t3, b3, -⟩ := flagRound_clean hV hMV hG x2 φ.r3 h3
    cases hf1 : firstFlag G m φ.r1 with
    | some j =>
      rw [core_flag1 G δ e φ hf1, b2]
      exact hpass (hfix _ x2 x1 t2)
    | none =>
      by_cases hb : flagBits G m e φ.r1 = flagBits G m x1 φ.r2
      · rw [core_eq G δ e φ hf1 f2 hb, b2]
        exact hpass (hfix none x2 x1 t2)
      · rw [core_ne G δ e φ hf1 f2 hb, b3]
        exact hpass (hfix none x3 x2 t3)
  · -- one fault in round 2
    obtain ⟨t1, b1, f1⟩ := flagRound_clean hV hMV hG e φ.r1 h1
    obtain ⟨t3, b3, -⟩ := flagRound_clean hV hMV hG x2 φ.r3 h3
    cases hf2 : firstFlag G m φ.r2 with
    | some j =>
      rw [core_flag2 G δ e φ f1 hf2, b3]
      exact hpass (hfix _ x3 x2 t3)
    | none =>
      by_cases hb : flagBits G m e φ.r1 = flagBits G m x1 φ.r2
      · obtain ⟨g, hg, hgw, -⟩ := flagRound_one hV hMV hG x1 φ.r2 (by omega)
        rw [core_eq G δ e φ f1 hf2 hb, ← hb, b1]
        refine ⟨g, (hgw hf2).trans (by omega), ?_⟩
        have : x2 + δ none (syn Mm e) + g =
            (x2 + x1 + g) + (x1 + e) + (e + δ none (syn Mm e)) := by f2_abel
        rw [this]
        refine (Symp.dual V).add_mem ((Symp.dual V).add_mem (hV hg) (hV t1)) ?_
        exact hfix none e e (by rw [f2_add_self]; exact V.zero_mem)
      · rw [core_ne G δ e φ f1 hf2 hb, b3]
        exact hpass (hfix none x3 x2 t3)
  · -- one fault in round 3
    obtain ⟨t1, b1, f1⟩ := flagRound_clean hV hMV hG e φ.r1 h1
    obtain ⟨t2, b2, f2⟩ := flagRound_clean hV hMV hG x1 φ.r2 h2
    have hsame : flagBits G m e φ.r1 = flagBits G m x1 φ.r2 := by
      rw [b1, b2, syn_eq_of_add_mem hV hMV t1]
    rw [core_eq G δ e φ f1 f2 hsame, b2]
    exact hpass (hfix none x2 x1 t2)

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
  set Mm : Fin m → Symp ι F2 := fun j => M j with hMm
  set x1 := locationFlagTraj G e φ.r1 m with hx1
  set x2 := locationFlagTraj G x1 φ.r2 m with hx2
  set x3 := locationFlagTraj G x2 φ.r3 m with hx3
  have hfa : (flagFTEC G m δ).faults φ = flagFaults G m φ.r1 + flagFaults G m φ.r2 +
      flagFaults G m φ.r3 + Symp.weight φ.corr := rfl
  rw [hfa] at hs ⊢
  suffices hcore : Decodes V (r + (flagFaults G m φ.r1 + flagFaults G m φ.r2 +
      flagFaults G m φ.r3)) (flagFTECCore G m δ e φ) l by
    exact (hcore.add_weight le_rfl).mono (by omega)
  obtain ⟨f, hf, hm⟩ := hd
  have hef : e + f ∈ Symp.dual V := by
    have : e + f = (e + f + l) + l := by f2_abel
    rw [this]
    exact (Symp.dual V).add_mem (hV hm) hl
  have hsynf : syn Mm e = syn Mm f := by
    have h0 := syn_eq_zero_of_dual hMV hef
    rw [syn_add] at h0
    rw [← sub_eq_zero, f2_sub]
    exact h0
  -- the residual of a correction from the syndrome of `x`, where `x = e + g` modulo `V`
  have hfin : ∀ {o : Option ℕ} {y x g : Symp ι F2}, y + x ∈ V → x + e + g ∈ V →
      Symp.weight f = 0 → g + δ o (syn Mm g) ∈ V →
      Decodes V 0 (y + δ o (syn Mm x)) l := by
    intro o y x g hyx hxg hf0 hδ
    have hel : e + l ∈ V := by
      rwa [Symp.weight_eq_zero.1 hf0, add_zero] at hm
    have he : e ∈ Symp.dual V := by
      have : e = (e + l) + l := by f2_abel
      rw [this]
      exact (Symp.dual V).add_mem (hV hel) hl
    have hsx : syn Mm x = syn Mm g := by
      rw [syn_eq_of_add_mem hV hMV (show x + (e + g) ∈ V by rwa [← add_assoc]), syn_add,
        syn_eq_zero_of_dual hMV he, zero_add]
    refine decodes_zero_iff.2 ?_
    rw [hsx]
    have : y + δ o (syn Mm g) + l = (y + x) + (x + e + g) + (e + l) + (g + δ o (syn Mm g)) := by
      f2_abel
    rw [this]
    exact V.add_mem (V.add_mem (V.add_mem hyx hxg) hel) hδ
  rcases rounds_cases (show flagFaults G m φ.r1 + flagFaults G m φ.r2 + flagFaults G m φ.r3 +
      Symp.weight φ.corr ≤ 1 by omega) with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
  · -- no faults in the rounds: correct the input error
    obtain ⟨t1, b1, f1⟩ := flagRound_clean hV hMV hG e φ.r1 h1
    obtain ⟨t2, b2, f2⟩ := flagRound_clean hV hMV hG x1 φ.r2 h2
    have hsame : flagBits G m e φ.r1 = flagBits G m x1 φ.r2 := by
      rw [b1, b2, syn_eq_of_add_mem hV hMV t1]
    rw [core_eq G δ e φ f1 f2 hsame, ← hsame, b1, hsynf]
    refine (decodes_zero_iff.2 ?_).mono (Nat.zero_le _)
    have : x2 + δ none (syn Mm f) + l =
        (x2 + x1) + (x1 + e) + (e + f + l) + (f + δ none (syn Mm f)) := by f2_abel
    rw [this]
    exact V.add_mem (V.add_mem (V.add_mem t2 t1) hm) (hδ0 f (hf.trans (by omega)))
  · -- one fault in round 1, no input errors
    have hf0 : Symp.weight f = 0 := by omega
    obtain ⟨t2, b2, f2⟩ := flagRound_clean hV hMV hG x1 φ.r2 h2
    obtain ⟨t3, b3, -⟩ := flagRound_clean hV hMV hG x2 φ.r3 h3
    obtain ⟨g, hg, hgw, hgH⟩ := flagRound_one hV hMV hG e φ.r1 (by omega)
    cases hf1 : firstFlag G m φ.r1 with
    | some j =>
      have hjm := (firstFlag_eq_some hf1).1
      rw [core_flag1 G δ e φ hf1, b2]
      exact (hfin t2 hg hf0 (hδF j hjm g (hgH j hf1))).mono (Nat.zero_le _)
    | none =>
      have hw : Symp.weight g ≤ 1 := (hgw hf1).trans (by omega)
      by_cases hb : flagBits G m e φ.r1 = flagBits G m x1 φ.r2
      · rw [core_eq G δ e φ hf1 f2 hb, b2]
        exact (hfin t2 hg hf0 (hδ0 g hw)).mono (Nat.zero_le _)
      · rw [core_ne G δ e φ hf1 f2 hb, b3]
        have hx2 : x2 + e + g ∈ V := by
          have : x2 + e + g = (x2 + x1) + (x1 + e + g) := by f2_abel
          rw [this]
          exact V.add_mem t2 hg
        exact (hfin t3 hx2 hf0 (hδ0 g hw)).mono (Nat.zero_le _)
  · -- one fault in round 2, no input errors
    have hf0 : Symp.weight f = 0 := by omega
    obtain ⟨t1, b1, f1⟩ := flagRound_clean hV hMV hG e φ.r1 h1
    obtain ⟨t3, b3, -⟩ := flagRound_clean hV hMV hG x2 φ.r3 h3
    obtain ⟨g, hg, hgw, hgH⟩ := flagRound_one hV hMV hG x1 φ.r2 (by omega)
    have hx2 : x2 + e + g ∈ V := by
      have : x2 + e + g = (x2 + x1 + g) + (x1 + e) := by f2_abel
      rw [this]
      exact V.add_mem hg t1
    cases hf2 : firstFlag G m φ.r2 with
    | some j =>
      have hjm := (firstFlag_eq_some hf2).1
      rw [core_flag2 G δ e φ f1 hf2, b3]
      exact (hfin t3 hx2 hf0 (hδF j hjm g (hgH j hf2))).mono (Nat.zero_le _)
    | none =>
      have hw : Symp.weight g ≤ 1 := (hgw hf2).trans (by omega)
      by_cases hb : flagBits G m e φ.r1 = flagBits G m x1 φ.r2
      · -- the syndrome of round 1 is trivial; the error of round 2 stays
        have hel : e + l ∈ V := by rwa [Symp.weight_eq_zero.1 hf0, add_zero] at hm
        have he : e ∈ Symp.dual V := by
          have : e = (e + l) + l := by f2_abel
          rw [this]
          exact (Symp.dual V).add_mem (hV hel) hl
        rw [core_eq G δ e φ f1 hf2 hb, ← hb, b1, syn_eq_zero_of_dual hMV he]
        have h00 : δ none 0 ∈ V := by
          have := hδ0 0 (by simp)
          rwa [syn_zero, zero_add] at this
        refine ⟨g, hw.trans (by omega), ?_⟩
        have : x2 + δ none 0 + g + l = (x2 + x1 + g) + (x1 + e) + (e + l) + δ none 0 := by
          f2_abel
        rw [this]
        exact V.add_mem (V.add_mem (V.add_mem hg t1) hel) h00
      · rw [core_ne G δ e φ f1 hf2 hb, b3]
        exact (hfin t3 hx2 hf0 (hδ0 g hw)).mono (Nat.zero_le _)
  · -- one fault in round 3, no input errors: rounds 1 and 2 agree
    have hf0 : Symp.weight f = 0 := by omega
    obtain ⟨t1, b1, f1⟩ := flagRound_clean hV hMV hG e φ.r1 h1
    obtain ⟨t2, b2, f2⟩ := flagRound_clean hV hMV hG x1 φ.r2 h2
    have hsame : flagBits G m e φ.r1 = flagBits G m x1 φ.r2 := by
      rw [b1, b2, syn_eq_of_add_mem hV hMV t1]
    rw [core_eq G δ e φ f1 f2 hsame, b2]
    have hx1 : x1 + e + 0 ∈ V := by rwa [add_zero]
    exact (hfin t2 hx1 hf0 (hδ0 0 (by simp))).mono (Nat.zero_le _)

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
