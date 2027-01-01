/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.PivotWords
import FTQCLean.Stabilizer.CheckCost.Layouts.SparseLayout

/-!
# Eight-site groups for seven-hole readout

Each nonzero quaternary projective point contributes eight sites.
The three common rows are the binary pairs `(x,Lx)` for a symmetric
three-by-three matrix `L` with `L` and `L+I` invertible. Add the
first common row to each of the outer checks. Each row now costs
exactly six interactions per group. The pivot orientation prevents
any data qubit from seeing every row.
-/

open Finset Function QuaternaryTail

namespace Symp.Checks.Pivot

variable {s : ℕ}

abbrev Index (s : ℕ) := Fin 3 ⊕ (Fin s × Bool)
abbrev Site (s : ℕ) := Word s × Fin 8

/-- The columns of `L` in little-endian binary are 2, 5 and 6. -/
def tag (i : Fin 8) (j : Fin 3) : Letter :=
  ![![(0,0), (0,0), (0,0)], ![(1,0), (0,1), (0,0)],
    ![(0,1), (1,0), (0,1)], ![(1,1), (1,1), (0,1)],
    ![(0,0), (0,1), (1,1)], ![(1,0), (0,0), (1,1)],
    ![(0,1), (1,1), (1,0)], ![(1,1), (1,0), (1,0)]] i j

def marked (p : Fin 3 × Letter) (i : Fin 8) := tag i p.1 + p.2

def symbol (u : Letter) (b : Bool) : Letter := (Packed.xBit u b, Packed.zBit u b)

def label (x : Word s) : Index s → Fin 3 × Letter
  | .inl j => (j, 0)
  | .inr j => (0, symbol (x.val j.1) j.2)

def entry (j : Index s) (i : Site s) : Letter := marked (label i.1 j) i.2

def checks (j : Index s) : Symp (Site s) F2 :=
  mk (fun i => (entry j i).1) (fun i => (entry j i).2)

def bit (k : Fin 3) (u : Letter) : F2 := triple u.1 u.2 k

theorem bit_add : ∀ k u v, bit k (u + v) = bit k u + bit k v := by decide +kernel

theorem bit_tag : ∀ k i i', (∀ j, bit k (tag i j) = bit k (tag i' j)) → i = i' := by
  decide +kernel

theorem bit_turn : ∀ k u, (bit k (symbol u false), bit k (symbol u true)) = turn k u := by
  decide +kernel

theorem col (i : Site s) (k : Fin 3) (j : Index s) :
    columns checks (i, k) j = bit k (entry j i) := by
  fin_cases k <;> rfl

theorem anchor (x : Word s) (i : Fin 8) (j : Fin 3) :
    entry (.inl j) (x, i) = tag i j := by simp [entry, label, marked]

/-- Subtracting the first common syndrome bit recovers the
ordered projective column. -/
def project (y : Index s → F2) (j : Fin s) : Letter :=
  (y (.inr (j, false)) - y (.inl 0), y (.inr (j, true)) - y (.inl 0))

theorem project_col (x : Word s) (i : Fin 8) (k : Fin 3) :
    project (columns checks ((x, i), k)) = rotate (x, k) := by
  funext j
  simp only [project, col, anchor, rotate]
  change (bit k (tag i 0 + symbol (x.val j) false) - bit k (tag i 0),
    bit k (tag i 0 + symbol (x.val j) true) - bit k (tag i 0)) = _
  rw [bit_add, bit_add, add_sub_cancel_left, add_sub_cancel_left, bit_turn]

/-- The assignment misses exactly the seven nonzero syndromes
whose projection vanishes. -/
theorem separate (s : ℕ) : Separate (checks (s := s)) := by
  constructor
  · rintro ⟨⟨x, i⟩, k⟩ he
    apply rotate_ne (x, k)
    rw [← project_col x i, he]
    ext <;> simp [project]
  rintro ⟨⟨x, i⟩, k⟩ ⟨⟨y, l⟩, m⟩ he
  have hh := congrArg project he
  rw [project_col, project_col] at hh
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (rotate_inj hh)
  have ht (j : Fin 3) := congrFun he (Sum.inl j)
  simp only [col, anchor] at ht
  rw [bit_tag k i l ht]

theorem marked_orthogonal : ∀ p q : Fin 3 × Letter,
    ∑ i, ((marked p i).1 * (marked q i).2 + (marked q i).1 * (marked p i).2) = 0 := by
  decide +kernel

theorem orthogonal (j k : Index s) : form (checks j) (checks k) = 0 := by
  rw [form_eq_add, dotProduct, dotProduct, ← sum_add_distrib, Fintype.sum_prod_type]
  refine sum_eq_zero fun x _ => ?_
  exact marked_orthogonal (label x j) (label x k)

theorem marked_weight : ∀ p : Fin 3 × Letter,
    (∑ i, if (marked p i).1 ≠ 0 ∨ (marked p i).2 ≠ 0 then 1 else 0) = 6 := by
  decide +kernel

theorem row_weight (j : Index s) : weight (checks j) = 6 * Fintype.card (Word s) := by
  rw [weight_eq_sum, Fintype.sum_prod_type]
  have ht (x : Word s) := marked_weight (label x j)
  exact (sum_congr rfl (fun x _ => ht x)).trans (by simp [mul_comm])

theorem miss : ∀ i : Fin 8, (∃ j, tag i j = 0) ∨
    ∃ b, tag i 0 + symbol (0, 1) b = 0 := by decide +kernel

theorem inactive (i : Site s) : ∃ j, entry j i = 0 := by
  obtain ⟨x, i⟩ := i
  rcases miss i with ⟨j, hj⟩ | ⟨b, hb⟩
  · exact ⟨.inl j, (anchor _ _ _).trans hj⟩
  obtain ⟨j, hj, _⟩ := pivot x
  exact ⟨.inr (j, b), by simpa only [entry, marked, label, hj] using hb⟩

/-- Every site gains one unit over the trivial peak bound. -/
theorem peak (i : Site s) : siteLoad checks i < Fintype.card (Index s) := by
  obtain ⟨j, hj⟩ := inactive i
  rw [siteLoad, ← card_univ]
  exact card_lt_card (ssubset_univ_iff.mpr (fun he => by
    have hh := he.symm ▸ mem_univ j
    simp [mem_filter, checks, hj] at hh))

end Symp.Checks.Pivot
