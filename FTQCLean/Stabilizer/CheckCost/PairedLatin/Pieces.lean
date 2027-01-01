/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.SparseLayout
import FTQCLean.Stabilizer.CheckCost.LatinSquare.ReadoutWork
import Mathlib.Tactic.Ring

/-!
# Sites specified by their three Pauli classes

A site is a triple of disjoint sets of checks. Each pairwise
union is an error label. The commutation sign is the sum of
the three complete bipartite crossing matrices. This includes
sites with two nonempty classes and arbitrary multiplicities.
-/

open Finset Function

namespace Symp.Checks.PairedLatin

/-- Incidence lists for a single site. -/
structure Piece (V : Type*) where
  a : Finset V
  b : Finset V
  c : Finset V

namespace Piece

variable {V I : Type*} [DecidableEq V]

def Valid (p : Piece V) := Disjoint p.a p.b ∧ Disjoint p.a p.c ∧ Disjoint p.b p.c

def price (p : Piece V) := #p.a + #p.b + #p.c

def cuts (p : Piece V) : Fin 3 → Finset V := ![p.a ∪ p.c, p.b ∪ p.c, p.a ∪ p.b]

def checkRows (p : I → Piece V) : V → Symp I F2 :=
  rows (fun i => F2.indicator (p i).a + F2.indicator (p i).c) (fun i => F2.indicator (p i).b +
      F2.indicator (p i).c)

theorem column {p : I → Piece V} (hv : ∀ i, (p i).Valid) (i : I) (t : Fin 3) :
    columns (checkRows p) (i, t) = F2.indicator ((p i).cuts t) := by
  obtain ⟨hab, hac, hbc⟩ := hv i
  fin_cases t
  · exact F2.indicator_add_of_disjoint hac
  · exact F2.indicator_add_of_disjoint hbc
  change F2.indicator (p i).a + F2.indicator (p i).c + (F2.indicator (p i).b + F2.indicator (p i).c)
      = F2.indicator ((p i).a ∪ (p i).b)
  rw [add_add_add_comm, ← F2.indicator_add_of_disjoint hab]
  have hz : F2.indicator (p i).c + F2.indicator (p i).c = 0 := by funext x; exact F2.add_self _
  rw [hz, add_zero]

/-- Nonempty distinct labels verify the full one-error condition. -/
theorem separate {p : I → Piece V} (hv : ∀ i, (p i).Valid)
    (hn : ∀ i t, ((p i).cuts t).Nonempty)
    (hi : Injective (fun x : I × Fin 3 => (p x.1).cuts x.2)) :
    Separate (checkRows p) := by
  constructor
  · rintro ⟨i, t⟩ he
    rw [column hv] at he
    obtain ⟨j, hj⟩ := hn i t
    have h := congrFun he j
    simp [F2.indicator, hj] at h
  rintro ⟨i, t⟩ ⟨l, u⟩ he
  rw [column hv, column hv] at he
  exact hi (F2.indicator_injective he)

/-- Commutator of a complete bipartite graph of check pairs. -/
def wedge (s t : Finset V) (j k : V) := F2.indicator s j * F2.indicator t k + F2.indicator s k *
    F2.indicator t j

def sign (p : Piece V) (j k : V) :=
  wedge p.a p.b j k + wedge p.a p.c j k + wedge p.b p.c j k

theorem form_eq [Fintype I] (p : I → Piece V) (j k : V) :
    form (checkRows p j) (checkRows p k) = ∑ i, (p i).sign j k := by
  rw [form_eq_add, dotProduct, dotProduct, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [checkRows, rows, x_mk, z_mk, Pi.add_apply, sign, wedge]
  rw [show (F2.indicator (p i).a j + F2.indicator (p i).c j) * (F2.indicator (p i).b k +
      F2.indicator (p i).c k) +
    (F2.indicator (p i).a k + F2.indicator (p i).c k) * (F2.indicator (p i).b j + F2.indicator
        (p i).c j) =
      (p i).sign j k + (F2.indicator (p i).c j * F2.indicator (p i).c k + F2.indicator (p i).c j *
          F2.indicator (p i).c k) by
        unfold sign wedge
        ring, F2.add_self, add_zero]
  rfl

theorem work_le [Fintype I] [Fintype V] (p : I → Piece V) :
    ∑ j, weight (checkRows p j) ≤ ∑ i, (p i).price := by
  classical
  rw [← sum_siteLoad]
  refine sum_le_sum fun i _ => ?_
  have hh : univ.filter (fun j => i ∈ support (checkRows p j)) ⊆
      ((p i).a ∪ (p i).b) ∪ (p i).c := by
    intro j hj
    by_contra hn
    simp only [mem_union, not_or] at hn
    simp [checkRows, rows, mem_support, F2.indicator, hn.1.1, hn.1.2, hn.2] at hj
  exact (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- Realize the combinatorial design as a stabilizer and extract
a basis without increasing its total incidence budget. -/
theorem work [Fintype I] [Fintype V] {p : I → Piece V} {n k G : ℕ}
    (hn : Fintype.card I = n) (hk : k + Fintype.card V ≤ n)
    (hs : Separate (checkRows p)) (ho : ∀ j l, ∑ i, (p i).sign j l = 0)
    (hw : ∑ i, (p i).price ≤ G) : StabCode.Work n k 3 G := by
  classical
  obtain ⟨S, M, hm, hd, _, he, _⟩ := hs.numbered (fun j l => (form_eq p j l).trans (ho j l))
    (Fintype.equivFinOfCardEq hn) (Equiv.refl V)
  apply StabCode.Work.of_rows hm hd
  · have hh := S.rank_add_numLogical
    rw [Fintype.card_fin] at hh
    have := hm.rank_le_card
    omega
  simp only [he, Equiv.refl_apply]
  exact (work_le p).trans hw

end Piece

end Symp.Checks.PairedLatin
