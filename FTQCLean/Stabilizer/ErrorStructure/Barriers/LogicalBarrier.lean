/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Hamming
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalCentralizer
import FTQCLean.Stabilizer.ErrorStructure.Barriers.WalkRefinement

/-!
# The number of logical Pauli pairs protected by an energy barrier

A low-barrier logical is a product of single-site errors returning to
syndrome zero without ever violating more than `b` checks. Consider *all*
such products together. The half symplectic rank of their centralizer
in the normalizer counts the remaining logical pairs. This may be
positive even in the presence of low-barrier logical errors.

The error paths are the Pauli version of the paths in Wei, Han, Li and
Liu, arXiv:2609.40220, Lemma 20. The count also applies to partial loss
of quantum information.
-/

open Finset Symp

namespace Pauli

variable {ι κ : Type*} [Fintype ι] {G : κ → Pauli ι}
    {A B : Finset (κ → F2)} {s t : κ → F2} {P : Pauli ι} {p q b r δ : ℕ}

theorem SyndromeWalk.mono (h : SyndromeWalk G A p s P t) (ha : A ⊆ B) (hp : p ≤ q) :
    SyndromeWalk G B q s P t := by
  induction h with
  | refl => exact .refl
  | step _ ht E he hf ih => exact ih.step (ha ht) E (he.trans hp) (ha hf)

variable [Fintype κ] [DecidableEq κ]

/-- The strings disagreeing with a sign pattern in at most `b` places.
The all-zero pattern gives the usual low-energy window. -/
def energyWindow (z : κ → F2) (b : ℕ) : Finset (κ → F2) :=
  univ.filter fun y => hammingDist z y ≤ b

theorem mem_energyWindow :
    s ∈ energyWindow t b ↔ hammingDist t s ≤ b := by simp [energyWindow]

theorem mem_energyWindow_zero :
    s ∈ energyWindow 0 b ↔ hammingNorm s ≤ b := by
  rw [mem_energyWindow, hammingDist_zero_left]

omit [DecidableEq κ] in
/-- An error can violate only the checks incident to its support. -/
theorem hammingNorm_syndrome_le [DecidableEq ι] (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (E : Pauli ι) : hammingNorm (syndrome G E) ≤ δ * E.weight := by
  classical
  let J (i : ι) := univ.filter fun j => i ∈ (G j).support
  have h : (univ.filter fun j => syndrome G E j ≠ 0) ⊆ E.support.biUnion J := by
    intro j hj
    by_contra hn
    refine (mem_filter.1 hj).2 (syndrome_apply_eq_zero_iff.2 ?_)
    have hd : Disjoint ((G j).support : Set ι) (E.support : Set ι) :=
      Set.disjoint_left.2 fun i hi hi' => hn (mem_biUnion.2 ⟨i, hi', mem_filter.2
        ⟨mem_univ _, hi⟩⟩)
    exact GenPauli.commute_of_disjoint hd (GenPauli.mem_supportedOn_iff_support.2 le_rfl)
      (GenPauli.mem_supportedOn_iff_support.2 le_rfl)
  exact (card_le_card h).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ _ fun i _ => hδ i).trans_eq (by
      rw [smul_eq_mul, mul_comm, GenPauli.weight_eq_card_support])))

/-- A syndrome near the center has a whole physical ball inside the
window. No independence of the checks is needed. -/
theorem containsBall_energyWindow [DecidableEq ι] (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hs : hammingNorm s + δ * r ≤ b) : ContainsBall G (energyWindow 0 b) s r := by
  intro E he
  rw [mem_energyWindow_zero]
  exact (hammingNorm_add_le _ _).trans ((Nat.add_le_add_left
    ((hammingNorm_syndrome_le hδ E).trans (Nat.mul_le_mul_left _ he)) _).trans hs)

/-- Bound the logical errors of an entire component using the
eccentricity of any chosen center in that component. -/
theorem SyndromeWalk.loopSpace_le_energyWindow [DecidableEq ι] (h : SyndromeWalk G A q s P t)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hc : ∀ u ∈ A, ∀ F, SyndromeWalk G A q t F u →
      hammingDist t u + δ * (q / 2) ≤ b) :
    loopSpace G A q s ≤ loopSpace G (energyWindow 0 b) 1 0 := by
  refine loopSpace_le_of_cover h (by decide) (r := q / 2) (by omega) ?_
  intro u hu F hf
  apply containsBall_energyWindow hδ
  simpa only [hammingDist_eq_hammingNorm_sub, F2.vec_sub_eq_add] using hc u hu F hf

end Pauli

namespace StabCode

open Pauli

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {S : StabCode ι} {G : κ → Pauli ι} {a b : ℕ}

/-- Logical qubits commuting with all single-site walks of height at most `b`. -/
noncomputable def barrierQubits (S : StabCode ι) (G : κ → Pauli ι) (b : ℕ) : ℕ :=
  ebitNum (dual (S.hat ⊔ loopSpace G (energyWindow 0 b) 1 0))

theorem barrierQubits_antitone (ha : a ≤ b) : S.barrierQubits G b ≤ S.barrierQubits G a := by
  apply ebitNum_mono
  apply dual_le_dual
  refine sup_le_sup_left ?_ _
  rintro _ ⟨E, he, rfl⟩
  exact (he.mono (fun _ h => mem_energyWindow.2 ((mem_energyWindow.1 h).trans ha))
    le_rfl).mem_loopSpace

/-- There is a surviving logical qubit exactly when two noncommuting
normalizer elements commute with every low-barrier closed walk. -/
theorem barrierQubits_pos_iff :
    0 < S.barrierQubits G b ↔
      ∃ P Q : Pauli ι, P ∈ S.normalizer ∧ Q ∈ S.normalizer ∧ ¬Commute P Q ∧
        ∀ E : Pauli ι, SyndromeWalk G (energyWindow 0 b) 1 0 E 0 →
          Commute P E ∧ Commute Q E := by
  rw [barrierQubits, ebitNum_pos_iff]
  have hd (L : Submodule F2 (Symp ι F2)) : dual (S.hat ⊔ L) = dual S.hat ⊓ dual L :=
    LinearMap.BilinForm.orthogonal_sup
  simp only [hd, Submodule.mem_inf, mem_normalizer_iff_toSymp, mem_dual_loopSpace]
  apply exists_congr
  intro P
  apply exists_congr
  intro Q
  exact ⟨fun ⟨⟨hp, hp'⟩, ⟨hq, hq'⟩, hn⟩ => ⟨hp, hq, hn, fun E he => ⟨hp' E he, hq' E he⟩⟩,
    fun ⟨hp, hq, hn, he⟩ => ⟨⟨hp, fun E h => (he E h).1⟩,
      ⟨hq, fun E h => (he E h).2⟩, hn⟩⟩

/-- Full protection is precisely the usual strict lower bound on the
minimum energy barrier of a nontrivial logical. -/
theorem IsGeneratedBy.barrierQubits_eq_iff (hG : S.IsGeneratedBy G) :
    S.barrierQubits G b = S.numLogical ↔
      ∀ E : Pauli ι, SyndromeWalk G (energyWindow 0 b) 1 0 E 0 → E.toSymp ∈ S.hat := by
  have h : S.hat ⊔ loopSpace G (energyWindow 0 b) 1 0 ≤ dual S.hat := by
    refine sup_le S.isIsotropic_hat ?_
    rintro _ ⟨P, hp, rfl⟩
    exact mem_normalizer_iff_toSymp.1 (hG.syndrome_eq_zero_iff.1 hp.syndrome_eq_zero)
  rw [barrierQubits, ebitNum_dual_eq_numLogical_iff le_sup_left h, sup_le_iff, and_iff_right le_rfl]
  exact ⟨fun hl E he => hl he.mem_loopSpace, by
    rintro H _ ⟨E, he, rfl⟩
    exact H E he⟩

end StabCode
