/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.OuterBound
import FTQCLean.Stabilizer.LDPC.FiniteBound

/-!
# The coupled bound without local rank or degree assumptions

The outer shortening step removes one row together with a qubit. The difference
between row and site coefficients can therefore pay for unit-syndrome sites
that remain when the shortening schedule stops. Removing rows and clearing some
of their sites never introduces a third local Pauli label.
-/

open Finset

namespace CheckWeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q m w b a t l : ℕ}

/-- The outer site cost multiplies the budget needed by the residual count. -/
def budget (m w q t : ℕ) := (2 * m + 1) * Frame.innerCost w q * (q * (w - 1) ^ t)

/-- Coefficient of the linear remainder before division by the tolerance parameter. -/
def remainder (w b : ℕ) := 20 + margin w b * (1 + b) + siteCoeff w b

theorem pays_for_units (ha : (1 + b) * a + 3 + b ≤ w) :
    siteCoeff w b + margin w b * (1 + b) * a ≤ rowCoeff w b := by
  unfold siteCoeff rowCoeff
  linarith only [Nat.mul_le_mul_left (margin w b) ha]

namespace WeightedChecks

variable (C : WeightedChecks ι w l)

/-- **Weighted coupled bound.** The original site count need not equal the
size of the ambient qubit type. -/
theorem coupled_bound (hw : 4 ≤ w) (hb : b ≤ 1) (hq : 0 < q) (hm' : 0 < m)
    (ha : (1 + b) * a + 3 + b ≤ w) (hc : C.total ≤ C.n)
    (hs : q * w ^ t ≤ savings w a t) (hm : q ^ m * (C.r + 1) < (q + 1) ^ m)
    (hl : budget m w q t ≤ l) :
    q * (siteCoeff w b * C.n) ≤ q * (rowCoeff w b * C.r) +
      q * b * (margin w b + 2) * (tricolored C.g).card +
      2 * (w + 2) * (C.r + q + 1) + remainder w b * Fintype.card ι := by
  let T := q * (w - 1) ^ t
  let L := (2 * m + 1) * Frame.innerCost w q
  have hL : 0 < L := by unfold L Frame.innerCost; positivity
  have hT : T ≤ l := (Nat.le_mul_of_pos_left _ hL).trans hl
  obtain ⟨B, hB, ht, hf, hp⟩ := C.reduce (by omega) hT hs
  have hlow : q * B.n ≤ q * (B.low T).card + C.n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (w - 1) ^ t from pow_pos (by omega) _)
    have h := (B.low_card T).trans
      (Nat.add_le_add_left (ht.trans (Nat.mul_le_mul_left _ hc)) _)
    unfold T at *
    linarith only [h]
  have hmB : q ^ m * (B.r + 1) < (q + 1) ^ m :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right hB.rows_le 1)) hm
  have h := coupled hw hb hq hm' B.weight hf (B.low_protected (show L * T ≤ l from hl))
    le_rfl hmB
  change q * (siteCoeff w b * (B.low T).card) ≤ q * (rowCoeff w b * B.r) +
    q * (margin w b * (1 + b)) * (B.singletons T).card +
    q * b * (margin w b + 2) * (tricolored B.g).card +
    2 * (w + 2) * (B.r + q + 1) + 20 * Fintype.card ι at h
  let d := C.n - B.n
  have hn : B.n + d = C.n := Nat.add_sub_of_le hB.sites
  have hr : B.r + d = C.r := by have := hB.balance; omega
  have hc' : C.n ≤ Fintype.card ι := card_le_univ _
  change q * (B.singletons T).card ≤ a * (q * d) + C.n at hp
  unfold remainder
  linarith only [h, Nat.mul_le_mul_left (siteCoeff w b) hlow,
    Nat.mul_le_mul_left (margin w b * (1 + b)) hp,
    Nat.mul_le_mul_left (margin w b * (1 + b) + siteCoeff w b) hc',
    Nat.mul_le_mul_right (q * d) (pays_for_units ha),
    Nat.mul_le_mul_left (q * b * (margin w b + 2)) (card_le_card hB.colors),
    Nat.mul_le_mul_left (2 * (w + 2)) hB.rows_le,
    congrArg (fun x => q * (siteCoeff w b * x)) hn,
    congrArg (fun x => q * (rowCoeff w b * x)) hr]

end WeightedChecks

omit [DecidableEq ι] in
/-- **Finite binary incidence inequality.** No assumption on commutation,
independence, qubit degree or the local labels of the input rows is required.
Set b to zero for the uniform bound or one for the label-sensitive bound. -/
theorem binary_bound {κ : Type} [Fintype κ] {g : κ → Symp ι F2}
    (hw : 4 ≤ w) (hb : b ≤ 1) (hq : 0 < q) (hm' : 0 < m)
    (ha : (1 + b) * a + 3 + b ≤ w) (hg : ∀ j, Symp.weight (g j) ≤ w)
    (hs : q * w ^ t ≤ savings w a t)
    (hm : q ^ m * (Fintype.card κ + 1) < (q + 1) ^ m)
    (hd : Protected g univ (budget m w q t)) :
    q * (siteCoeff w b * Fintype.card ι) ≤ q * (rowCoeff w b * Fintype.card κ) +
      q * b * (margin w b + 2) * (tricolored g).card +
      2 * (w + 2) * (Fintype.card κ + q + 1) + remainder w b * Fintype.card ι := by
  classical
  let C : WeightedChecks ι w (budget m w q t) :=
    { Row := κ
      active := univ
      g := g
      cost := fun _ => 1
      weight := hg
      detects := fun v hv hv' => hd v hv (by simpa [Symp.weight] using hv') }
  have hc : C.total ≤ C.n := by simp [C, WeightedChecks.total, WeightedChecks.n]
  simpa only [C, WeightedChecks.n, WeightedChecks.r, card_univ] using
    C.coupled_bound hw hb hq hm' ha hc hs hm le_rfl

end CheckWeight
