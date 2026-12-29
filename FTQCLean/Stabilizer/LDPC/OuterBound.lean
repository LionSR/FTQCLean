/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.Split
import FTQCLean.Stabilizer.LDPC.Mixed

/-!
# Combining the two orthogonal counts

The number of retained checks in the residual problem controls two quantities
in opposite directions. It reduces the number of available short directions
and increases the dimension on which the remaining checks have to separate
short errors. Eliminating this row count strengthens the redundancy bound.
-/

open Finset

namespace CheckWeight

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {w q m b l : ℕ} {g : κ → Symp ι F2} {G : Finset ι}

/-- Aggregate incidence with separate terms for unit syndromes and sites
using all three nonzero labels. -/
theorem local_incidence (hb : b ≤ 1) (hg : ∀ j, Symp.weight (g j) ≤ w)
    (hG : ∀ i ∈ G, Full g i) :
    (5 + b) * G.card ≤ w * Fintype.card κ + ∑ i ∈ G, width g i +
      (1 + b) * (G.filter fun i => (units g i).Nonempty).card + b * (tricolored g).card := by
  have h := sum_le_sum (s := G) (fun i hi => (hG i hi).incidence hb)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← card_filter,
    filter_mem_eq_inter] at h
  have he : ∑ i ∈ G, degree g i ≤ w * Fintype.card κ := by
    refine (sum_le_sum_of_subset (subset_univ _)).trans ?_
    simpa [degree] using sum_degreeOn_le g hg univ
  linarith only [h, he, Nat.mul_le_mul_left b
    (card_le_card (inter_subset_right : G ∩ tricolored g ⊆ tricolored g))]

/-- Difference between the row and coordinate coefficients of the mixed count. -/
def margin (w b : ℕ) := 2 * (w + 1) - (5 + b)

/-- Site coefficient in the coupled incidence bound. -/
def siteCoeff (w b : ℕ) := (5 + b) * (margin w b + 2)

/-- Row coefficient in the coupled incidence bound. -/
def rowCoeff (w b : ℕ) := (w + 2) * margin w b + 2 * (5 + b)

theorem margin_add (hw : 4 ≤ w) (hb : b ≤ 1) :
    margin w b + (5 + b) = 2 * (w + 1) := Nat.sub_add_cancel (by omega)

private theorem combine {L N n r J u p H : ℕ} (hw : 4 ≤ w) (hb : b ≤ 1) (hJ : J ≤ r)
    (h₁ : (5 + b) * n ≤ w * r + L + (1 + b) * u + b * p)
    (h₂ : q * (L + J) ≤ 2 * q * r + (r + q + 1))
    (h₃ : q * (2 * n + J) ≤ q * (N + 2 * r) + (r + q + 1))
    (h₄ : q * ((5 + b) * N) ≤ q * (2 * (w + 1) * J) +
      2 * (J + q + 1) + 2 * q * b * p + 20 * H) :
    q * (siteCoeff w b * n) ≤ q * (rowCoeff w b * r) +
      q * (margin w b * (1 + b)) * u + q * b * (margin w b + 2) * p +
      2 * (w + 2) * (r + q + 1) + 20 * H := by
  let D := margin w b
  have he : D + (5 + b) = 2 * (w + 1) := margin_add hw hb
  have hfirst :
      q * ((5 + b) * n + J) ≤ q * ((w + 2) * r + (1 + b) * u + b * p) + (r + q + 1) := by
    linarith only [Nat.mul_le_mul_left q h₁, h₂]
  have hsecond : 2 * q * (5 + b) * n ≤ q * D * J + 2 * q * (5 + b) * r +
      (5 + b + 2) * (r + q + 1) + 2 * q * b * p + 20 * H := by
    linarith only [Nat.mul_le_mul_left (5 + b) h₃, h₄, hJ, congrArg (fun x => q * x * J) he]
  unfold siteCoeff rowCoeff
  change q * ((5 + b) * (D + 2) * n) ≤ q * (((w + 2) * D + 2 * (5 + b)) * r) +
    q * (D * (1 + b)) * u + q * b * (D + 2) * p + 2 * (w + 2) * (r + q + 1) + 20 * H
  linarith only [Nat.mul_le_mul_left D hfirst, hsecond, congrArg (· * (r + q + 1)) he]

/-- **Coupled incidence theorem.** This form exposes the two local penalties
before the last shortening argument. G is an arbitrary set of full sites. -/
theorem coupled (hw : 4 ≤ w) (hb : b ≤ 1) (hq : 0 < q) (hm' : 0 < m)
    (hg : ∀ j, Symp.weight (g j) ≤ w) (hG : ∀ i ∈ G, Full g i)
    (hd : Protected g G l) (hl : (2 * m + 1) * Frame.innerCost w q ≤ l)
    (hm : q ^ m * (Fintype.card κ + 1) < (q + 1) ^ m) :
    q * (siteCoeff w b * G.card) ≤ q * (rowCoeff w b * Fintype.card κ) +
      q * (margin w b * (1 + b)) * (G.filter fun i => (units g i).Nonempty).card +
      q * b * (margin w b + 2) * (tricolored g).card +
      2 * (w + 2) * (Fintype.card κ + q + 1) + 20 * Fintype.card ι := by
  have hi : 0 < Frame.innerCost w q := by unfold Frame.innerCost; positivity
  obtain ⟨D, J, hD, h₂, h₃⟩ :=
    Frame.residual hd ((Nat.le_mul_of_pos_right _ hi).trans hl) hm
  have hmJ : q ^ m * (Fintype.card (↥J) + 1) < (q + 1) ^ m := by
    rw [Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_le_univ J) _)) hm
  have hc := hD.mixed hw hb (fun j => hg j) hq hm' hl hmJ
  rw [Fintype.card_coe] at hc
  refine combine hw hb (card_le_univ J) (local_incidence hb hg hG) h₂ h₃ (hc.trans ?_)
  have ht : tricolored (rows g J) ⊆ tricolored g :=
    tricolored_mono g fun _ j _ => ⟨j.val, rfl⟩
  gcongr

end CheckWeight
