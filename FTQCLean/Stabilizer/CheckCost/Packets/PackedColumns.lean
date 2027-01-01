/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.BitPrimitives
import FTQCLean.Classical.QuaternaryTail
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckColumns

/-!
# A distance-three presentation from an arbitrary set of four-letter words

Each word gives a group of eight sites. Six common check coordinates
distinguish the eight site labels and the three types of error. A pair
of further binary coordinates per letter distinguishes the words.
Each nonzero letter activates exactly two rows at each of its sites.
The fixed eight-column matrix has even component sums, so all mixed
commutation terms vanish for *every* set of distinct input words.

This construction is a new result for controlling the maximum
number of measured checks meeting a site.
-/

open Finset Function FTQCLean.Cert QuaternaryTail

namespace Symp.Checks.Packed

/-- Eight pairs of binary masks on the six common rows. -/
def tags : Fin 8 → ℕ × ℕ :=
  ![(4, 17), (10, 3), (41, 8), (24, 26), (34, 50), (44, 32), (48, 20), (1, 6)]

def left (i : Fin 8) := vecOfMask 6 (tags i).1

def right (i : Fin 8) := vecOfMask 6 (tags i).2

/-- All 24 single-error labels are distinct and nonzero. -/
theorem tags_separate : Separate (rows left right) := by
  constructor
  · decide +kernel
  change ∀ p q, columns (rows left right) p = columns (rows left right) q → p = q
  decide +kernel

theorem tags_sum : ∀ j, (∑ i, left i j) = 0 ∧ (∑ i, right i j) = 0 := by
  decide +kernel

theorem tags_orthogonal : ∀ j k,
    ∑ i, (left i j * right i k + left i k * right i j) = 0 := by
  decide +kernel

theorem tags_weight : ∀ j, #(univ.filter fun i => left i j ≠ 0 ∨ right i j ≠ 0) = 4 := by
  decide +kernel

theorem tags_load : ∀ i, #(univ.filter fun j => left i j ≠ 0 ∨ right i j ≠ 0) = 3 := by
  decide +kernel

/-- Three invertible maps on one four-letter symbol. The first
two determine the columns and the third is their binary sum. -/
def xBit (u : Letter) : Bool → F2
  | false => u.1
  | true => u.2

def zBit (u : Letter) : Bool → F2
  | false => u.2
  | true => u.1 + u.2

theorem bit_injective (k : Fin 3) :
    Injective (fun u => triple (xBit u) (zBit u) k) := by
  revert k
  change ∀ k, ∀ u v, triple (xBit u) (zBit u) k = triple (xBit v) (zBit v) k → u = v
  decide +kernel

theorem active : ∀ u b, xBit u b ≠ 0 ∨ zBit u b ≠ 0 ↔ u ≠ 0 := by decide +kernel

variable {s m : ℕ}

abbrev Index (s : ℕ) := Fin 6 ⊕ (Fin s × Bool)

abbrev Site (m : ℕ) := Fin m × Fin 8

/-- Build the rows for a list of `m` words on `s` symbols. -/
def checks (w : Fin m → Fin s → Letter) : Index s → Symp (Site m) F2
  | .inl j => mk (fun i => left i.2 j) (fun i => right i.2 j)
  | .inr j => mk (fun i => xBit (w i.1 j.1) j.2) (fun i => zBit (w i.1 j.1) j.2)

variable {w : Fin m → Fin s → Letter}

theorem tags_proj (p : Site m × Fin 3) :
    (fun j => columns (checks w) p (.inl j)) = columns (rows left right) (p.1.2, p.2) := by
  obtain ⟨i, k⟩ := p
  fin_cases k <;> rfl

theorem bits_proj (p : Site m × Fin 3) (i : Fin s) :
    (fun b => columns (checks w) p (.inr (i, b))) =
      triple (xBit (w p.1.1 i)) (zBit (w p.1.1 i)) p.2 := by
  obtain ⟨u, k⟩ := p
  fin_cases k <;> rfl

theorem separate (hw : Injective w) : Separate (checks w) := by
  constructor
  · intro p he
    apply tags_separate.1 (p.1.2, p.2)
    rw [← tags_proj (w := w) p, he]
    rfl
  rintro ⟨⟨u, i⟩, k⟩ ⟨⟨v, j⟩, l⟩ he
  have ht : columns (rows left right) (i, k) = columns (rows left right) (j, l) :=
    (tags_proj (w := w) ((u, i), k)).symm.trans ((congrArg
      (fun f j => f (Sum.inl j)) he).trans (tags_proj (w := w) ((v, j), l)))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (tags_separate.2 ht)
  have he' : u = v := by
    apply hw
    funext t
    apply bit_injective k
    exact (bits_proj (w := w) ((u, i), k) t).symm.trans ((congrArg
      (fun f b => f (Sum.inr (t, b))) he).trans (bits_proj (w := w) ((v, i), k) t))
  rw [he']

/-- Orthogonality has no dependence on the distribution of the words. -/
theorem orthogonal (w : Fin m → Fin s → Letter) (j k : Index s) :
    form (checks w j) (checks w k) = 0 := by
  rw [form_eq_add, dotProduct, dotProduct, ← sum_add_distrib, Fintype.sum_prod_type]
  refine sum_eq_zero fun i _ => ?_
  rcases j with j | j <;> rcases k with k | k
  · exact tags_orthogonal j k
  · simp only [checks, x_mk, z_mk, sum_add_distrib, ← sum_mul, ← mul_sum,
      (tags_sum j).1, (tags_sum j).2, zero_mul, mul_zero, zero_add]
  · simp only [checks, x_mk, z_mk, sum_add_distrib, ← sum_mul, ← mul_sum,
      (tags_sum k).1, (tags_sum k).2, zero_mul, mul_zero, zero_add]
  simp only [checks, x_mk, z_mk, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (↑(8 : ℕ) : F2) = 0 by decide, zero_mul]

/-- Exact accounting for one site. -/
theorem load (w : Fin m → Fin s → Letter) (i : Site m) :
    #(univ.filter fun j => i ∈ support (checks w j)) =
      #(univ.filter fun j => left i.2 j ≠ 0 ∨ right i.2 j ≠ 0) + 2 * hammingNorm (w i.1) := by
  simp only [card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, checks,
    mem_support, mk_inl, mk_inr, active, hammingNorm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : w i.1 j = 0 <;> simp [h]

theorem load_eq (w : Fin m → Fin s → Letter) (i : Site m) :
    #(univ.filter fun j => i ∈ support (checks w j)) = 3 + 2 * hammingNorm (w i.1) := by
  rw [load, tags_load]

theorem bits_nonzero (hw : ∀ i, w i ≠ 0) (p : Site m × Fin 3) :
    (fun j => columns (checks w) p (.inr j)) ≠ 0 := by
  intro he
  apply hw p.1.1
  funext j
  apply bit_injective p.2
  dsimp only
  rw [← bits_proj (w := w) p]
  have h : ∀ k, triple (xBit 0) (zBit 0) k = 0 := by decide +kernel
  simp only [Pi.zero_apply, h]
  exact funext fun b => congrFun he (j, b)

end Symp.Checks.Packed
