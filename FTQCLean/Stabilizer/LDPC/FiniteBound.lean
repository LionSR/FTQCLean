/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.SyndromeGraph
import FTQCLean.Stabilizer.LDPC.Rounds

/-!
# Finite incidence bound for binary symplectic arrays

The tilt in the geometric stopping rule is exactly the slack earned on removing
a site together with a row. The final bound has no assumption on qubit degrees,
the occurrence of weight-one stabilizers, or independence of the input rows.
-/

open Finset

namespace CheckWeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w l T q a t m : ℕ}

namespace WeightedChecks

/-- Start with every qubit active, with cost one per qubit. -/
def unitCost {κ : Type} [Fintype κ] {g : κ → Symp ι F2}
    (hg : ∀ j, Symp.weight (g j) ≤ w) (hd : Protected g univ l) : WeightedChecks ι w l :=
  { Row := κ
    active := univ
    g := g
    cost := fun _ => 1
    weight := hg
    detects := fun v hv hv' => hd v hv (by simpa [Symp.weight] using hv') }

theorem total_unitCost {κ : Type} [Fintype κ] {g : κ → Symp ι F2}
    (hg : ∀ j, Symp.weight (g j) ≤ w) (hd : Protected g univ l) :
    (unitCost hg hd).total = (unitCost hg hd).n := by
  simp [unitCost, total, n]

variable (C : WeightedChecks ι w l)

theorem low_protected {L : ℕ} (hl : L * T ≤ l) : Protected C.g (C.low T) L := by
  intro v hv hw hz
  refine C.detects v (hv.trans (filter_subset _ _)) ?_ hz
  calc
    _ ≤ ∑ _i ∈ Symp.support v, T := sum_le_sum fun _ hi => (mem_filter.1 (hv hi)).2
    _ = Symp.weight v * T := by rw [sum_const, smul_eq_mul, Symp.weight]
    _ ≤ _ := (Nat.mul_le_mul_right _ hw).trans hl

theorem low_card (T : ℕ) : T * C.n ≤ T * (C.low T).card + C.total := by
  let H := C.active \ C.low T
  have h : T * H.card ≤ C.total := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (subset_univ _))
    intro i hi
    obtain ⟨ha, hn⟩ := mem_sdiff.1 hi
    exact le_of_not_ge fun hc => hn (mem_filter.2 ⟨ha, hc⟩)
  have he : H.card + (C.low T).card = C.n := card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [← he, mul_add]
  omega

/-- Finite form of the rate bound. The parameter q controls the two discarded
fractions. The parameter a can be as large as w − 3, giving a geometric
shortening schedule as soon as w exceeds three. -/
theorem finite_bound (hw : a + 3 ≤ w) (hc : C.total ≤ C.n)
    (hs : q * w ^ t ≤ savings w a t) (hm : q ^ m * (C.r + 1) < (q + 1) ^ m)
    (hl : (2 * m + 1) * (q * (w - 1) ^ t) ≤ l) :
    q * ((5 * w + 2) * C.n) ≤ q * ((w ^ 2 + 2 * w + 2) * C.r) +
      (w + 1) * (C.r + q + 1) + (6 * w + 2) * C.n := by
  let T := q * (w - 1) ^ t
  have hT : T ≤ l := (Nat.le_mul_of_pos_left _ (show 0 < 2 * m + 1 by omega)).trans hl
  obtain ⟨B, hB, ht, hf, hp⟩ := C.reduce (by omega) hT hs
  have hlow : q * B.n ≤ q * (B.low T).card + C.n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (w - 1) ^ t from pow_pos (by omega) _)
    have h := (B.low_card T).trans
      (Nat.add_le_add_left (ht.trans (Nat.mul_le_mul_left _ hc)) _)
    unfold T at *
    linarith only [h]
  have hm' : q ^ m * (B.r + 1) < (q + 1) ^ m :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right hB.rows_le 1)) hm
  have h := protected_card_le hm' B.weight hf (B.low_protected hl)
  let P := (B.low T).filter fun i => degree B.g i = 2
  have hP : P ⊆ B.singletons T := by
    intro i hi
    obtain ⟨hi, hdeg⟩ := mem_filter.1 hi
    exact mem_filter.2 ⟨hi, (hf i hi).unit_nonempty hdeg⟩
  change q * ((5 * w + 2) * (B.low T).card) ≤ q * ((w ^ 2 + w + 1) * B.r) +
    (w + 1) * ((q + 1) * (B.r + 1)) + q * w * P.card at h
  let d := C.n - B.n
  have hn : B.n + d = C.n := Nat.add_sub_of_le hB.sites
  have hr : B.r + d = C.r := by have := hB.balance; omega
  have ha : 5 * w + 2 + w * a ≤ w ^ 2 + 2 * w + 2 := by
    linarith only [Nat.mul_le_mul_left w hw]
  have hp' : q * P.card ≤ a * (q * d) + C.n :=
    (Nat.mul_le_mul_left q (card_le_card hP)).trans hp
  linarith only [h, Nat.mul_le_mul_left (5 * w + 2) hlow,
    Nat.mul_le_mul_left w hp', Nat.mul_le_mul_right (q * d) ha,
    Nat.mul_le_mul_left (w + 1) hB.rows_le, congrArg (fun x => q * ((5 * w + 2) * x)) hn,
    congrArg (fun x => q * ((w ^ 2 + 2 * w + 2) * x)) hr]

end WeightedChecks

omit [DecidableEq ι] in
/-- **Binary symplectic incidence bound.** It is enough that every error up to
the given weight with zero syndrome be in the row span. -/
theorem incidence {κ : Type} [Fintype κ] {g : κ → Symp ι F2}
    (hw : a + 3 ≤ w) (hg : ∀ j, Symp.weight (g j) ≤ w)
    (hs : q * w ^ t ≤ savings w a t)
    (hm : q ^ m * (Fintype.card κ + 1) < (q + 1) ^ m)
    (hd : Protected g univ ((2 * m + 1) * (q * (w - 1) ^ t))) :
    q * ((5 * w + 2) * Fintype.card ι) ≤ q * ((w ^ 2 + 2 * w + 2) * Fintype.card κ) +
      (w + 1) * (Fintype.card κ + q + 1) + (6 * w + 2) * Fintype.card ι := by
  classical
  let C := WeightedChecks.unitCost hg hd
  have hc := (WeightedChecks.total_unitCost hg hd).le
  simpa only [C, WeightedChecks.unitCost, WeightedChecks.n, WeightedChecks.r, card_univ] using
    C.finite_bound hw hc hs hm le_rfl

end CheckWeight
