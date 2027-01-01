/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Blueprint
import FTQCLean.FT.Readout.PairedLatin.Slots

/-!
# Row order for the tripartite construction

The two axes precede the symbol register. Panel vertices
come first among symbols, followed by ordinary centers and
the two families of leaves. Thus each star and each internal
triangle admits a consistent order on its three interactions.
-/

open Finset Function Symp.Checks.TripartiteLatin
open Symp.Checks.PairedLatin (Piece Trio ends sides ends_eq board free outer)
open Symp.Checks.PairedLatin.Piece

set_option synthInstance.maxSize 512

namespace PauliReadout.TripartiteLatin

/-- Number a finite register in a window starting at zero. -/
structure Window (V : Type*) [Fintype V] where
  num : V → ℕ
  bound : ∀ v, num v < Fintype.card V
  inj : Injective num

namespace Window

variable {V U : Type*} [Fintype V] [Fintype U]

noncomputable def any (V : Type*) [Fintype V] : Window V :=
  ⟨fun v => (Fintype.equivFin V v).val, fun _ => Fin.isLt _,
    Fin.val_injective.comp (Fintype.equivFin V).injective⟩

def append (p : Window V) (q : Window U) : Window (V ⊕ U) where
  num := Sum.elim p.num (fun u => Fintype.card V + q.num u)
  bound := by
    rintro (v | u)
    · rw [Fintype.card_sum]
      exact (p.bound v).trans_le (Nat.le_add_right _ _)
    rw [Fintype.card_sum]
    exact Nat.add_lt_add_left (q.bound u) _
  inj := p.inj.sumElim (fun _ _ h => q.inj (Nat.add_left_cancel h))
    (fun v u h => ((p.bound v).not_ge (by rw [h]; exact Nat.le_add_right _ _)))

end Window

structure Numbering (H X D J : Type*) [Fintype H] [Fintype X] [Fintype D] [Fintype J]
    (n ρ : ℕ) where
  batches : ρ + 2 ≤ n
  x : Index H X D → ℕ
  x_lt : ∀ i, x i < n
  x_inj : Injective x
  key : Window (Hub H X)
  panel : Window J
  z : Alphabet H X D ρ → ℕ
  z_le : ∀ v, z v ≤ n + 2 * ρ
  z_inj : Injective z
  z_key : ∀ h, z (hub h) = key.num h
  pivot_first : ∀ p q, z (pivot p) < z (front q)
  first_last : ∀ p q, z (front p) < z (back q)

variable {H X D J : Type*} {ρ : ℕ} [Fintype H] [Fintype X] [Fintype D] [Fintype J] {n : ℕ}

theorem numbering (hρ : ρ + 2 ≤ n) (hn : Fintype.card (Index H X D) = n) :
    Nonempty (Numbering H X D J n ρ) := by
  let a := Window.any (Index H X D)
  let h := Window.any (Hub H X)
  let d := Window.any D
  let l := Window.any (H ⊕ D)
  let v := (h.append (Window.any (Fin (2 * ρ + 1)))).append (d.append (l.append l))
  refine ⟨hρ, a.num, fun i => (a.bound i).trans_eq hn, a.inj, h, Window.any J,
    v.num, fun z => ?_, v.inj, fun _ => rfl, ?_, ?_⟩
  · have hh : v.num z < n + 2 * ρ + 1 := (v.bound z).trans_eq (alphabet_count.trans (by rw [hn]))
    omega
  · rintro (i | u) q
    · change h.num (.inl i) < Fintype.card (Special H X ρ) + (Fintype.card D + l.num q)
      rw [Fintype.card_sum]
      have := h.bound (.inl i)
      omega
    change _ + d.num u < Fintype.card (Special H X ρ) + (Fintype.card D + l.num q)
    exact Nat.add_lt_add_left ((d.bound u).trans_le (Nat.le_add_right _ _)) _
  intro p q
  change _ + (_ + l.num p) < Fintype.card (Special H X ρ) +
    (Fintype.card D + (Fintype.card (H ⊕ D) + l.num q))
  exact Nat.add_lt_add_left (Nat.add_lt_add_left ((l.bound p).trans_le (Nat.le_add_right _ _)) _) _

namespace Numbering

variable (N : Numbering H X D J n ρ)

def rank : Row H X D ρ → ℕ
  | .inl (false, i) => N.x i
  | .inl (true, i) => n + N.x i
  | .inr z => 2 * n + N.z z

theorem rank_le (j : Row H X D ρ) : N.rank j ≤ 3 * n + 2 * ρ := by
  rcases j with ⟨_ | _, i⟩ | z
  · exact (N.x_lt i).le.trans (by omega)
  · change n + N.x i ≤ _
    have := N.x_lt i
    omega
  change 2 * n + N.z z ≤ _
  have := N.z_le z
  omega

theorem rank_inj : Injective N.rank := by
  rintro (⟨_ | _, i⟩ | z) (⟨_ | _, j⟩ | w) h
  all_goals simp only [rank, add_right_inj, N.x_inj.eq_iff, N.z_inj.eq_iff] at h
  all_goals
    try have := N.x_lt i
    try have := N.x_lt j
    first | subst_vars; rfl | omega

/-- Extra symbols may finish beyond tick `3n`. The cyclic shift
still avoids the reservation for the common site. -/
theorem last_bound (z : Alphabet H X D ρ) (i : Index H X D) :
    2 * n ≤ PairedLatin.finalSlot n (N.z z) (N.x i) ∧
    PairedLatin.finalSlot n (N.z z) (N.x i) ≤ 3 * n + 2 * ρ ∧
    PairedLatin.finalSlot n (N.z z) (N.x i) ≠ 2 * n + N.z z := by
  have := N.z_le z
  have := N.x_lt i
  unfold PairedLatin.finalSlot
  split <;> omega

end Numbering

end PauliReadout.TripartiteLatin
