/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Async.Chains
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.LogicalClass
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Probability

/-!
# The probability that given boxes are bad

The active faces are independent with the rate `q`, and the new errors are local stochastic with
the rate `p`, independent of the active faces.

* `zone`: the places in one block near one box of the torus. Zones of boxes that are not near each
  other are disjoint.
* `badTorus`: the bad boxes of the torus.
* `clockBound`, `noiseBound`: bounds for the probability that a box is bad by its active faces, and
  by its errors.
* `sum_bad_le`: **`r` given boxes are all bad with probability at most `η^r`.**
-/

open Finset

namespace SweepRule.Dim

variable {d L : ℕ}

/-! ### Boxes of the torus -/

theorem proj_add_mul (n : ℕ) (x w : Fin d → ℤ) : proj n (x + fun i => (n : ℤ) * w i) =
    proj n x := by
  funext i
  simp [proj]

theorem exists_of_proj_eq {n : ℕ} {x y : Fin d → ℤ} (h : proj n x = proj n y) :
    ∃ w : Fin d → ℤ, x = y + fun i => (n : ℤ) * w i := by
  have h1 : ∀ i, ∃ w, x i = y i + n * w := fun i => by
    obtain ⟨w, hw⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (y i) (x i) n).1 (congrFun h i).symm
    exact ⟨w, by linarith⟩
  choose w hw using h1
  exact ⟨w, funext hw⟩

theorem box_add_mul (hL : 0 < L) (n : ℕ) (x w : Fin d → ℤ) :
    box L n (x + fun i => (L : ℤ) * w i) = box L n x + fun i => (n : ℤ) * w i := by
  funext i
  have hL' : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [box, Pi.add_apply]
  rw [show (x i + L * w i) * n = x i * n + n * w i * L by ring, Int.add_mul_ediv_right _ _ hL']

/-- The vertices of a box of the torus are the projection of a cube with the side `s`. -/
theorem exists_cube (hL : 0 < L) {n s : ℕ} (hs : L ≤ s * n) (c : Vertex d n) :
    ∃ x₀ : Fin d → ℤ, ∀ x, proj n (box L n x) = c → ∃ j : Fin d → ℕ, (∀ i, j i < s) ∧
      proj L x = proj L (x₀ + fun i => (j i : ℤ)) := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hn : (0 : ℤ) < n := by
    rcases n.eq_zero_or_pos with rfl | h
    · omega
    · exact_mod_cast h
  obtain ⟨c', rfl⟩ : ∃ c' : Fin d → ℤ, proj n c' = c := by
    choose f hf using fun i => ZMod.intCast_surjective (c i)
    exact ⟨f, funext hf⟩
  refine ⟨fun i => -(-(c' i * L) / n), fun x hx => ?_⟩
  obtain ⟨w, hw⟩ := exists_of_proj_eq hx.symm
  rw [← box_add_mul hL] at hw
  have h1 : ∀ i, ∃ j : ℕ, j < s ∧ x i + L * w i = -(-(c' i * L) / n) + j := fun i => by
    have e0 : (x i + L * w i) * n / L = c' i := (congrFun hw i).symm
    have e1 := Int.ediv_mul_le ((x i + L * w i) * n) hL'.ne'
    have e2 := Int.lt_ediv_add_one_mul_self ((x i + L * w i) * n) hL'
    rw [e0] at e1 e2
    have e3 := Int.ediv_mul_le (-(c' i * L)) hn.ne'
    have e4 := Int.lt_ediv_add_one_mul_self (-(c' i * L)) hn
    have e5 : (L : ℤ) ≤ s * n := by exact_mod_cast hs
    set a := -(c' i * L) / n
    have e6 : -a - 1 < x i + L * w i := lt_of_mul_lt_mul_right (by linarith) hn.le
    have e7 : x i + L * w i + a < s := lt_of_mul_lt_mul_right (by linarith) hn.le
    exact ⟨(x i + L * w i + a).toNat, by omega, by omega⟩
  choose j hj hj' using h1
  refine ⟨j, hj, ?_⟩
  rw [← proj_add_mul L x w]
  exact congrArg (proj L) (funext hj')

section Zone

variable [NeZero L] (T n B D : ℕ)

open Classical in
/-- The places in the block of the rounds `m B, …, (m + 1) B - 1` near the box `c` of the torus. The
same places are used for the active faces and for the new errors. -/
noncomputable def zone (z : ℕ × Vertex d n) : Finset (Loc T d L) :=
  univ.filter fun l => (z.1 * B ≤ l.1 ∧ l.1 < (z.1 + 1) * B) ∧ ∃ x : Fin d → ℤ,
    proj n (box L n x) = z.2 ∧ ∃ δ : Fin d → ℤ, (∀ i, 0 ≤ δ i ∧ δ i ≤ D) ∧ l.2.1 = proj L (x - δ)

variable {T n B D}

theorem mem_zone {z : ℕ × Vertex d n} {l : Loc T d L} : l ∈ zone T n B D z ↔
    (z.1 * B ≤ l.1 ∧ l.1 < (z.1 + 1) * B) ∧ ∃ x : Fin d → ℤ, proj n (box L n x) = z.2 ∧
      ∃ δ : Fin d → ℤ, (∀ i, 0 ≤ δ i ∧ δ i ≤ D) ∧ l.2.1 = proj L (x - δ) := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

/-- Zones that are not near each other are disjoint. -/
theorem disjoint_zone (hL : 0 < L) {K : ℕ} (hK : D * n + L ≤ K * L) {z z' : ℕ × Vertex d n}
    (h : ¬ (z.1 = z'.1 ∧ Near K z.2 z'.2)) :
    Disjoint (zone (L := L) T n B D z) (zone T n B D z') := by
  refine disjoint_left.2 fun l h1 h2 => h ?_
  obtain ⟨⟨a1, a2⟩, x, hx, δ, hδ, hl⟩ := mem_zone.1 h1
  obtain ⟨⟨b1, b2⟩, x', hx', δ', hδ', hl'⟩ := mem_zone.1 h2
  refine ⟨?_, ?_⟩
  · have e1 := lt_of_mul_lt_mul_right (a1.trans_lt b2) B.zero_le
    have e2 := lt_of_mul_lt_mul_right (b1.trans_lt a2) B.zero_le
    omega
  · obtain ⟨w, hw⟩ := exists_of_proj_eq (hl'.symm.trans hl)
    have e1 : ∀ i, x' i - δ' i = x i - δ i + L * w i := fun i => congrFun hw i
    refine ⟨box L n x' - (box L n x + fun i => (n : ℤ) * w i), fun i => ?_, ?_⟩
    · rw [← box_add_mul hL, Pi.sub_apply, abs_le]
      have f1 := box_le hL hK (x := x') (y := x + fun i => (L : ℤ) * w i) (i := i) (by
        rw [Pi.add_apply]; linarith [e1 i, (hδ i).1, (hδ' i).2])
      have f2 := box_le hL hK (x := x + fun i => (L : ℤ) * w i) (y := x') (i := i) (by
        rw [Pi.add_apply]; linarith [e1 i, (hδ i).2, (hδ' i).1])
      constructor <;> linarith
    · rw [← hx, ← hx']
      funext i
      simp [proj]

/-- The number of places in a zone. -/
theorem card_zone_le (hL : 0 < L) {s : ℕ} (hs : L ≤ s * n) (z : ℕ × Vertex d n) :
    #(zone (L := L) T n B D z) ≤ B * ((s + D) ^ d * 2 ^ d) := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_cube hL hs z.2
  let f : ℕ × (Fin d → Fin (s + D)) × Finset (Fin d) → ℕ × Vertex d L × Finset (Fin d) := fun y =>
    (y.1, proj L (x₀ - (fun _ => (D : ℤ)) + fun i => ((y.2.1 i : ℕ) : ℤ)), y.2.2)
  have h1 : (zone (L := L) T n B D z).image (fun l => ((l.1 : ℕ), l.2)) ⊆
      (Ico (z.1 * B) ((z.1 + 1) * B) ×ˢ univ).image f := by
    intro l' hl'
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hl'
    obtain ⟨ht, x, hx, δ, hδ, hl⟩ := mem_zone.1 hl
    obtain ⟨j, hj, hx⟩ := hx₀ x hx
    have hb : ∀ i, ((j i : ℤ) + D - δ i).toNat < s + D := fun i => by
      have := hδ i
      have := hj i
      omega
    refine mem_image.2 ⟨(l.1, fun i => ⟨_, hb i⟩, l.2.2),
      mem_product.2 ⟨mem_Ico.2 ht, mem_univ _⟩, Prod.ext rfl (Prod.ext ?_ rfl)⟩
    change proj L _ = l.2.1
    have e1 : ∀ i, (x i : ZMod L) = x₀ i + j i := fun i => by
      have := congrFun hx i
      simpa [proj] using this
    rw [hl]
    funext i
    have e2 : (((((j i : ℤ) + D - δ i).toNat : ℕ) : ℤ) : ZMod L) = j i + D - δ i := by
      rw [Int.toNat_of_nonneg (by have := hδ i; omega)]
      push_cast
      rfl
    simp only [proj, Pi.add_apply, Pi.sub_apply]
    rw [Int.cast_add, e2]
    push_cast
    rw [e1]
    ring
  have h2 := (card_le_card h1).trans card_image_le
  have h3 : Function.Injective fun l : Loc T d L => ((l.1 : ℕ), l.2) := fun l l' h =>
    Prod.ext (Fin.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  rw [card_image_of_injective _ h3, card_product, Nat.card_Ico, card_univ, Fintype.card_prod,
    Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_finset, Fintype.card_fin, ← Nat.sub_mul, Nat.add_sub_cancel_left, one_mul] at h2
  exact h2

end Zone

end SweepRule.Dim
