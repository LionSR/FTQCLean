/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.PivotCode

/-!
# Keeping the full-load layer small in a perfect code

A row shear couples every pair of binary checks after the first
pair to the first check. For a full-load site, the first letter
must be the prescribed pivot. Each remaining letter has only two
possibilities. This supplies a much smaller upper bound than
counting heavy binary syndromes individually.
-/

open Finset Function QuaternaryTail F2.WeightFloor

namespace Symp.Checks

/-- Filling the whole syndrome space already implies commutation
for at least three checks. -/
theorem Separate.full_commutes {ι κ : Type*} [Fintype ι] [Fintype κ]
    {g : κ → Symp ι F2} (h : Separate g) (hr : 3 ≤ Fintype.card κ)
    (he : 3 * Fintype.card ι + 1 = 2 ^ Fintype.card κ) (j k : κ) :
    form (g j) (g k) = 0 := by
  classical
  have hu : GramZero (univ : Finset (κ → F2)) := by
    simpa using (show GramZero (∅ : Finset (κ → F2)) by intro i l; simp).complement hr
  have hf : syndromes g = univ := eq_univ_of_card _ (by rw [h.card, he]; simp [F2, ZMod.card])
  rw [← sum_columns_mul, ← h.sum (fun u => u j * u k) (by simp), hf]
  exact hu j k

namespace Pivot.Full

variable {s : ℕ}

abbrev Row (s : ℕ) := Fin (s + 1) × Bool

def entry (j : Row s) (x : Word (s + 1)) : Letter :=
  (if j.1 = 0 then 0 else symbol (x.val 0) false) + symbol (x.val j.1) j.2

def checks (j : Row s) : Symp (Word (s + 1)) F2 :=
  mk (fun x => (entry j x).1) (fun x => (entry j x).2)

def undo (y : Row s → F2) (j : Fin (s + 1)) : Letter :=
  let u := if j = 0 then 0 else y (0, false)
  (y (j, false) - u, y (j, true) - u)

theorem col (j : Row s) (x : Word (s + 1)) (k : Fin 3) :
    columns checks (x, k) j = bit k (entry j x) := by
  fin_cases k <;> rfl

theorem undo_col (x : Word (s + 1)) (k : Fin 3) :
    undo (columns checks (x, k)) = rotate (x, k) := by
  funext j
  by_cases hj : j = 0
  · subst j
    simp only [undo, col, entry, ↓reduceIte, zero_add, sub_zero, bit_turn, rotate]
  simp only [undo, col, entry, hj, ↓reduceIte, zero_add, bit_add, add_sub_cancel_left,
    bit_turn, rotate]

theorem separate (s : ℕ) : Separate (checks (s := s)) := by
  constructor
  · rintro ⟨x, k⟩ he
    apply rotate_ne (x, k)
    rw [← undo_col, he]
    ext <;> simp [undo]
  rintro ⟨x, k⟩ ⟨y, l⟩ he
  have hu := congrArg undo he
  rw [undo_col, undo_col] at hu
  exact rotate_inj hu

def busy (s : ℕ) := (univ : Finset (Word (s + 1))).filter fun x =>
  Fintype.card (Row s) ≤ siteLoad checks x

theorem active {x : Word (s + 1)} (hx : x ∈ busy s) (j : Row s) : entry j x ≠ 0 := by
  have hm := eq_univ_of_card (univ.filter fun l => x ∈ support (checks l))
    ((card_le_univ _).antisymm (mem_filter.mp hx).2)
  have hj := hm.symm ▸ mem_univ j
  have hh := (mem_filter.mp hj).2
  intro he
  simp [checks, he] at hh

theorem first {x : Word (s + 1)} (hx : x ∈ busy s) : x.val 0 = (0, 1) := by
  have hn : x.val 0 ≠ 0 := by
    intro he
    apply active hx (0, false)
    simpa only [entry, ↓reduceIte, he, zero_add] using
      (by decide +kernel : symbol 0 false = 0)
  obtain ⟨j, hj, hp⟩ := pivot x
  have hj' : j = 0 := by
    by_contra hh
    exact hn (hp _ (Fin.pos_of_ne_zero hh))
  rwa [← hj']

theorem allowed {x : Word (s + 1)} (hx : x ∈ busy s) (j : Fin s) (b : Bool) :
    symbol (0, 1) false + symbol (x.val j.succ) b ≠ 0 := by
  simpa only [entry, first hx, Fin.succ_ne_zero, ↓reduceIte] using active hx (j.succ, b)

/-- The first letter is fixed and all others are determined
by their support. -/
theorem tail (s : ℕ) : #(busy s) ≤ 2 ^ s := by
  let f : ↥(busy s) → Fin s → Bool := fun x j => mask x.val j.succ
  have hf : Injective f := by
    intro x y he
    refine Subtype.ext (Subtype.ext (funext ?_))
    intro j
    cases j using Fin.cases with
    | zero => exact (first x.property).trans (first y.property).symm
    | succ l =>
      have hh : x.val.val l.succ = 0 ↔ y.val.val l.succ = 0 := by
        simpa [f, mask] using congrFun he l
      by_cases hz : x.val.val l.succ = 0
      · exact hz.trans (hh.mp hz).symm
      exact fixed _ (by decide +kernel : symbol (0, 1) false ≠ 0) _ _ hz (mt hh.mpr hz)
        (allowed x.property _) (allowed y.property _)
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective _ hf

end Pivot.Full
end Symp.Checks
open Symp.Checks

namespace StabCode.PackedWeight

variable {n r w : ℕ}

theorem full_rank (h : PackedWeight n r w) (he : 2 ^ r = 3 * n + 1) :
    r = 2 * ((r - 2) / 2 + 1) := by
  have hr := h.rank_ge
  have ho : r ≠ 2 * (r / 2) + 1 := by
    intro ha
    have ht : 2 ^ r = 4 ^ (r / 2) * 2 := by
      rw [show r = 2 * (r / 2) + 1 from ha, pow_succ, pow_mul]
      rw [← ha]
      rfl
    have := Pivot.count (r / 2)
    omega
  omega

/-- The prescribed row shear cuts the maximum-load population
from exponential base `√3` in the rank to at most `√2`. -/
theorem full_basis (h : PackedWeight n r w) (he : 2 ^ r = 3 * n + 1) :
    ∃ (S : StabCode (Fin n)) (M : Fin r → Pauli (Fin n)), S.IsBasis M ∧ S.DistGE 3 ∧
      n - r ≤ S.numLogical ∧ (∀ j, (M j).weight = w) ∧
      #{i | r ≤ #(univ.filter fun j => i ∈ (M j).support)} ≤ 2 ^ ((r - 2) / 2) := by
  let s := (r - 2) / 2
  have hr : r = 2 * (s + 1) := h.full_rank he
  have hl : Fintype.card (Pivot.Full.Row s) = r := by
    simp only [Pivot.Full.Row, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have hn : Fintype.card (Pivot.Word (s + 1)) = n := by
    have hv : 2 ^ r = 4 ^ (s + 1) := (congrArg (fun j => (2 : ℕ) ^ j) hr).trans (pow_mul _ _ _)
    have hx := Pivot.count (s + 1)
    omega
  let e := Fintype.equivFinOfCardEq hn
  let f := Fintype.equivFinOfCardEq hl
  have hs := Pivot.Full.separate s
  have ho := hs.full_commutes (by rw [hl]; have := h.rank_ge; omega) (by rw [hl, hn, he])
  obtain ⟨S, M, hm, hd, hp, _, hi⟩ := hs.numbered ho e f.symm
  have hk : n - r ≤ S.numLogical := by
    have hh := hm.rank_le_card
    have hu := S.rank_add_numLogical
    rw [Fintype.card_fin] at hh hu
    omega
  have hb := hm.isBasis_of_card_eq (by rw [Fintype.card_fin, h.rank_eq hd hk])
  refine ⟨S, M, hb, hd, hk, fun j => ?_, ?_⟩
  · have hj : M j ≠ 1 := by
      intro hj
      apply (GenPauli.isIndependent_iff.mp hb.isIndependent).ne_zero j
      simp [hj]
    have hw := perfect_check_weight hd hp (by rw [Fintype.card_fin, h.rank_eq hd hk, he])
      (hm.mem j) hj
    rw [Fintype.card_fin] at hw
    have := h.weight
    omega
  refine le_trans (le_of_eq (card_equiv e.symm ?_)) (Pivot.Full.tail s)
  intro i
  simp only [Pivot.Full.busy, mem_filter, mem_univ, hi, hl, siteLoad]

end StabCode.PackedWeight
