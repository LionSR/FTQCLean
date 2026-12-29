/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.SparseLayout
import FTQCLean.Stabilizer.ReadoutWork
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

def bit (s : Finset V) (j : V) : F2 := if j ∈ s then 1 else 0

theorem bit_inj : Injective (bit (V := V)) := by
  intro s t he
  ext j
  have hh := congrFun he j
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp_all [bit]

theorem bit_add {s t : Finset V} (h : Disjoint s t) : bit s + bit t = bit (s ∪ t) := by
  funext j
  by_cases hs : j ∈ s
  · simp [bit, hs, disjoint_left.mp h hs]
  simp [bit, hs]

def checkRows (p : I → Piece V) : V → Symp I F2 :=
  rows (fun i => bit (p i).a + bit (p i).c) (fun i => bit (p i).b + bit (p i).c)

theorem column {p : I → Piece V} (hv : ∀ i, (p i).Valid) (i : I) (t : Fin 3) :
    columns (checkRows p) (i, t) = bit ((p i).cuts t) := by
  obtain ⟨hab, hac, hbc⟩ := hv i
  fin_cases t
  · exact bit_add hac
  · exact bit_add hbc
  change bit (p i).a + bit (p i).c + (bit (p i).b + bit (p i).c) = bit ((p i).a ∪ (p i).b)
  rw [add_add_add_comm, ← bit_add hab]
  have hz : bit (p i).c + bit (p i).c = 0 := by funext x; exact F2.add_self _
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
    simp [bit, hj] at h
  rintro ⟨i, t⟩ ⟨l, u⟩ he
  rw [column hv, column hv] at he
  exact hi (bit_inj he)

/-- Commutator of a complete bipartite graph of check pairs. -/
def wedge (s t : Finset V) (j k : V) := bit s j * bit t k + bit s k * bit t j

def sign (p : Piece V) (j k : V) :=
  wedge p.a p.b j k + wedge p.a p.c j k + wedge p.b p.c j k

theorem form_eq [Fintype I] (p : I → Piece V) (j k : V) :
    form (checkRows p j) (checkRows p k) = ∑ i, (p i).sign j k := by
  rw [form_eq_add, dotProduct, dotProduct, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [checkRows, rows, x_mk, z_mk, Pi.add_apply, sign, wedge]
  rw [show (bit (p i).a j + bit (p i).c j) * (bit (p i).b k + bit (p i).c k) +
    (bit (p i).a k + bit (p i).c k) * (bit (p i).b j + bit (p i).c j) =
      (p i).sign j k + (bit (p i).c j * bit (p i).c k + bit (p i).c j * bit (p i).c k) by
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
    simp [checkRows, rows, mem_support, bit, hn.1.1, hn.1.2, hn.2] at hj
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
