/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.LeadingRisk
import FTQCLean.FT.Counting.Peierls.ExcessPeierls

/-!
# Finite-rate certificates for robust stabilizer recovery

At a fixed local-stochastic rate, dual prices give upper and lower
bounds without any expansion in the rate. Blocking every logical split
yields an upper bound. Prices yield lower bounds whenever local
capacities permit charging the corresponding masks simultaneously.
Both concern the exact minimax value for arbitrary quantum recovery.
-/

open Finset FinitePacking

namespace StabCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {p r : ℝ}

theorem localRisk_le_iff (hp : 0 ≤ p) : S.localRisk p ≤ r ↔
    ∃ z, Covers (demand (S.Rivals id) (maskCharge GenPauli.support)) z ∧
      ∑ A, z A * p ^ A.card ≤ r := by
  classical
  have hb : Budget (maskCharge (fun P : Pauli ι => P.support)) (fun A => p ^ A.card) :=
    maskCharge_budget ⟨1, by simp [GenPauli.support_def]⟩ (fun A => pow_nonneg hp _) (by simp)
  obtain ⟨x, z, hx, hz, he⟩ := hb.exists_equal_lists (S.Rivals id)
  rw [localRisk, show dilute p (fun _ : Finset ι => 1) = (fun A => p ^ A.card) by
    funext A; simp [dilute], optimum_eq hx hz he]
  exact ⟨fun h => ⟨z, hz, he.ge.trans h⟩, fun ⟨_, hw, h⟩ => (weak hx hw).trans h⟩

/-- Any family of masks whose avoidance excludes pairwise logical
ambiguity gives a half-diamond error bound at finite rate. -/
theorem localRisk_le_of_avoiding (hp : 0 ≤ p) (F : BadFamily ι)
    (hf : ∀ X Y, F.Avoiding X → F.Avoiding Y → S.codeSpace.logicalRegions.Avoiding (X ∪ Y)) :
    S.localRisk p ≤ F.enumerator (fun _ => p) := by
  let z := fun A => if A ∈ F then (1 : ℝ) else 0
  have hz (A) : 0 ≤ z A := ite_nonneg zero_le_one le_rfl
  have hp' (P : Pauli ι) :
      (if ¬ F.Avoiding P.support then (1 : ℝ) else 0) ≤
        ∑ A, z A * maskCharge GenPauli.support P A := by
    classical
    have hn (A) (_ : A ∈ univ) : 0 ≤ z A * maskCharge GenPauli.support P A :=
      mul_nonneg (hz A) (maskCharge_nonneg ..)
    split
    · obtain ⟨A, ha, hs⟩ := (BadFamily.not_avoiding_iff ..).mp ‹_›
      exact le_trans (by simp [z, ha, maskCharge, hs])
        (single_le_sum hn (mem_univ A))
    · exact sum_nonneg hn
  refine (localRisk_le_iff hp).mpr ⟨z, listCover_iff.mpr ⟨hz, ?_⟩, ?_⟩
  · intro T hT _
    classical
    have hc : (T.filter fun P => F.Avoiding P.support).card ≤ 1 := by
      refine card_le_one.mpr fun P hP Q hQ => ?_
      obtain ⟨hp, hx⟩ := mem_filter.mp hP
      obtain ⟨hq, hy⟩ := mem_filter.mp hQ
      by_contra hn
      exact (S.rivals_iff_union P.support Q.support).mpr
        ⟨P, Q, le_rfl, le_rfl, hT.sector _ hp _ hq, hT.distinct hp hq hn⟩
        (hf _ _ hx hy)
    refine le_trans ?_ (sum_le_sum (s := T) fun P _ => hp' P)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, sub_le_iff_le_add]
    exact_mod_cast show T.card ≤ (T.filter fun P => ¬ F.Avoiding P.support).card + 1 by
      have := card_filter_add_card_filter_not (s := T) (fun P : Pauli ι => F.Avoiding P.support)
      omega
  · simp [z, ite_mul, BadFamily.enumerator]

/-- A covering collection of logical witnesses can be charged at
half of each witness size, including even sizes. -/
theorem localRisk_le_halves (hp : 0 ≤ p) {F : BadFamily ι}
    (hf : S.codeSpace.logicalRegions.LE F) :
    S.localRisk p ≤ (BadFamily.halfBad F).enumerator (fun _ => p) := by
  refine localRisk_le_of_avoiding hp _ ?_
  intro X Y hx hy
  apply hf
  intro A ha hu
  have hh : A ⊆ (A ∩ X) ∪ (A ∩ Y) := by
    intro i hi
    rcases mem_union.mp (hu hi) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hi, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hi, h⟩)
  have hc := (card_le_card hh).trans (card_union_le ..)
  rcases le_total (A ∩ X).card (A ∩ Y).card with h | h
  · exact (BadFamily.not_avoiding_halfBad_iff ..).mpr ⟨A, ha, by omega⟩ hy
  · exact (BadFamily.not_avoiding_halfBad_iff ..).mpr ⟨A, ha, by omega⟩ hx

/-- Odd minimum weight with paired counts in the excess above it.
No independence assumption on the support noise is used. -/
theorem localRisk_le_of_excess {F : BadFamily ι} {d t : ℕ} {A B : ℝ}
    (hf : S.codeSpace.logicalRegions.LE F) (hd : d + 1 = 2 * t) (hp : 0 ≤ p)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 4 * B * p < 1)
    (hmin : ∀ C ∈ F, d ≤ C.card)
    (hcount : ∀ s, (F.sizeCount (d + 2 * s) : ℝ) +
      2 * F.sizeCount (d + 2 * s + 1) ≤ A * B ^ s) :
    S.localRisk p ≤ p ^ t * (A * d.choose t) / (1 - 4 * B * p) :=
  (localRisk_le_halves hp hf).trans
    (F.enumerator_halfBad_le_excess hd hp ha hb hr hmin hcount)

end StabCode
