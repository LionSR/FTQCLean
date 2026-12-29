/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.LabelBound

/-!
# Growing distance, with an explicit finite rate correction

This argument uses only the full rank and unit-syndrome tests. At a site not
using all three nonzero letters, two occurrences of each of two letters are
needed to avoid both tests. Summing the resulting inequalities at every
shortening step yields a distance-only bound. At weight four the correction
decays as the inverse logarithm of distance. Above four it decays as a power.
The weight-four estimate has no factor depending on the number of checks per
qubit, even at finite length.
-/

open Finset

namespace CheckWeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w l t : ℕ}

namespace WeightedChecks

variable (C : WeightedChecks ι w l)

/-- Shortfall from four incidences per site, with a one-incidence rebate for
each site using all three nonzero Pauli labels. -/
def deficit : ℕ := 4 * C.n - (w * C.r + (tricolored C.g).card)

private theorem full_deficit (hf : ∀ i ∈ C.low l, Full C.g i) :
    l * C.deficit ≤ 2 * l * (C.singletons l).card + 4 * C.total := by
  have h := local_incidence (by decide : 1 ≤ 1) C.weight hf
  have hw : ∑ i ∈ C.low l, width C.g i ≤ 2 * (C.low l).card := by
    simpa [mul_comm] using sum_le_sum (s := C.low l)
      (fun i _ => (show width C.g i ≤ 2 from min_le_left _ _))
  have hs : 4 * (C.low l).card ≤ w * C.r + 2 * (C.singletons l).card +
      (tricolored C.g).card := by
    unfold r singletons
    linarith only [h, hw]
  unfold deficit
  rw [Nat.mul_sub]
  exact Nat.sub_le_iff_le_add.2 (by linarith only [C.low_card l, Nat.mul_le_mul_left l hs])

private theorem advance {B : WeightedChecks ι w l} (hw : 4 ≤ w) (hB : C.Shortens B) :
    4 * C.n + (w - 4) * (C.n - B.n) + w * B.r + (tricolored B.g).card ≤
      4 * B.n + w * C.r + (tricolored C.g).card := by
  linarith only [congrArg (fun x => x * (C.n - B.n)) (Nat.sub_add_cancel hw),
    Nat.sub_add_cancel hB.sites, congrArg (w * ·) (Nat.sub_add_cancel hB.sites),
    congrArg (w * ·) hB.balance, card_le_card hB.colors]

private theorem layer (hw : 4 ≤ w) :
    ∃ B : WeightedChecks ι w l, C.Shortens B ∧ B.total ≤ (w - 1) * C.total ∧
      l * C.deficit ≤ l * (2 * w) * (C.n - B.n) + 4 * C.total := by
  obtain ⟨F, hF, ht, hf⟩ := C.clean le_rfl
  obtain ⟨B, hB, hn, hc⟩ := F.shorten_singletons (by omega) l
  have hD : C.deficit ≤ F.deficit := by
    have := C.advance hw hF
    unfold deficit
    omega
  refine ⟨B, hF.trans hB, ht ▸ hc, ?_⟩
  have he : (F.singletons l).card ≤ w * (C.n - B.n) := by
    linarith only [hn, Nat.mul_le_mul_left w hF.sites, congrArg (w * ·)
      (Nat.sub_add_cancel (hB.sites.trans hF.sites))]
  refine (Nat.mul_le_mul_left l hD).trans ((F.full_deficit hf).trans ?_)
  rw [ht]
  linarith only [Nat.mul_le_mul_left (2 * l) he]

/-- A geometric sum of the progress made in all the shortening steps. -/
private theorem accumulate (A a v G : ℕ) (hw : 4 ≤ w) (hA : A = 2 * w)
    (ha : a = w - 4) (hv : v = w - 1) (hG : G + (A + a) = A * v) (t : ℕ) :
    G * l * savings A a t * C.deficit + 4 * (A + a) ^ t * C.total ≤
      G * l * A ^ t * C.r + 4 * (A * v) ^ t * C.total := by
  have hpow (j : ℕ) : (A + a) ^ j ≤ (A * v) ^ j := Nat.pow_le_pow_left (by omega) j
  induction t generalizing C with
  | zero => simp [savings]
  | succ t ih =>
    by_cases h : 4 * C.n ≤ w * C.r + (tricolored C.g).card
    · rw [deficit, Nat.sub_eq_zero_of_le h, mul_zero, zero_add]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hpow _))).trans
        (Nat.le_add_left _ _)
    obtain ⟨B, hB, hV, hL⟩ := C.layer hw
    rw [← hv] at hV
    rw [← hA] at hL
    let u := C.n - B.n
    have hr : B.r + u = C.r := by
      have := hB.balance
      have := hB.sites
      unfold u
      omega
    have hD : C.deficit + a * u ≤ B.deficit := by
      have := C.advance hw hB
      rw [ha]
      unfold deficit u
      omega
    have hc : (A * v) ^ t * B.total + (A + a) ^ t * (v * C.total) ≤
        (A * v) ^ t * (v * C.total) + (A + a) ^ t * B.total := by
      nlinarith only [hpow t, hV]
    change l * C.deficit ≤ l * A * u + 4 * C.total at hL
    rw [savings, pow_succ, pow_succ, pow_succ]
    linarith only [Nat.mul_le_mul_left A (ih B), Nat.mul_le_mul_left (4 * A) hc,
      Nat.mul_le_mul_left (G * (A + a) ^ t) hL,
      Nat.mul_le_mul_left (A * (G * l * savings A a t)) hD,
      congrArg (fun x => G * l * A ^ t * A * x) hr,
      congrArg (fun x => G * l * A * u * x) (savings_eq A a t),
      congrArg (fun x => 4 * (A + a) ^ t * C.total * x) hG]

/-- The unweighted deficit obeys a geometric bound once the distance
budget reaches (w−1)^t. This applies to general symplectic arrays. -/
theorem deficit_bound (hw : 4 ≤ w) (hl : (w - 1) ^ t ≤ l) :
    2 * w * savings (2 * w) (w - 4) t * C.deficit ≤
      (2 * w) ^ t * (2 * w * C.r + 2 * C.total) := by
  let A := 2 * w
  let a := w - 4
  let v := w - 1
  let G := A * v - (A + a)
  have hg : 2 * A + (A + a) ≤ A * v := by
    have h₁ : a + 4 = w := Nat.sub_add_cancel hw
    have h₂ : v + 1 = w := Nat.sub_add_cancel (by omega)
    unfold A
    nlinarith
  have hG : G + (A + a) = A * v := Nat.sub_add_cancel (by omega)
  have hA : 2 * A ≤ G := by omega
  have hz : 0 < G * l := Nat.mul_pos (by unfold A at hA; omega)
    (lt_of_lt_of_le (pow_pos (by omega) _) hl)
  apply Nat.le_of_mul_le_mul_left _ hz
  have h := C.accumulate A a v G hw rfl rfl rfl hG t
  rw [mul_pow A v] at h
  change v ^ t ≤ l at hl
  change G * l * (A * savings A a t * C.deficit) ≤ G * l * (A ^ t * (A * C.r + 2 * C.total))
  linarith only [Nat.mul_le_mul_left A h, Nat.mul_le_mul_left (2 * A ^ t * C.total)
    (Nat.mul_le_mul hA hl), Nat.zero_le (4 * A * (A + a) ^ t * C.total)]

end WeightedChecks

end CheckWeight
