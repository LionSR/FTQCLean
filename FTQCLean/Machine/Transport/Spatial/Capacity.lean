/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Operations

/-!
# Boundary capacity of a parallel layer

A link of coordinate span at most `R` crossing a square has an endpoint in one of four bands
of width `R`. A matching uses each site at most once, and a simultaneous move uses each site
at most once at departure and once at arrival. This gives bounds independent of array diameter,
the occupancy outside the square and the number of ancillas.
-/

open Finset

namespace AtomArray.Transport

variable {ι : Type*} {p q : ι → Point} {E F : List Link} {N H H' : ℕ}

/-- Largest displacement in a single coordinate. -/
def span (e : Link) : ℕ :=
  max (e.1.1 - e.2.1).natAbs (e.1.2 - e.2.2).natAbs

theorem span_le_of_distSq_le {a b : Point} {R : ℕ}
    (h : distSq a b ≤ (R : ℤ) ^ 2) : span (a, b) ≤ R := by
  unfold distSq at h
  refine max_le ?_ ?_
  · apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    have h' : ((a.1 - b.1).natAbs : ℤ) ^ 2 ≤ (R : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans h
    exact_mod_cast h'
  · apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    have h' : ((a.2 - b.2).natAbs : ℤ) ^ 2 ≤ (R : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
    exact_mod_cast h'

/-- Maximum coordinate displacement in one layer, zero for an empty layer. -/
def reach (E : List Link) : ℕ := E.toFinset.sup span

theorem reach_le {R : ℕ} : reach E ≤ R ↔ ∀ e ∈ E, span e ≤ R := by
  simp only [reach, Finset.sup_le_iff, List.mem_toFinset]

private def rim (z : Point) (L R : ℕ) : Finset Point :=
  (Ico z.1 (z.1 + R) ∪ Ico (z.1 + L - R) (z.1 + L)) ×ˢ Ico z.2 (z.2 + L) ∪
  Ico z.1 (z.1 + L) ×ˢ (Ico z.2 (z.2 + R) ∪ Ico (z.2 + L - R) (z.2 + L))

private theorem card_rim (z : Point) (L R : ℕ) : (rim z L R).card ≤ 4 * R * L := by
  have bands (a : ℤ) : (Ico a (a + R) ∪ Ico (a + L - R) (a + L)).card ≤ 2 * R := by
    apply (card_union_le ..).trans
    simp [Int.card_Ico, two_mul]
  apply (card_union_le ..).trans
  rw [card_product, card_product]
  simp only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
  exact (Nat.add_le_add (Nat.mul_le_mul_right L (bands _)) (Nat.mul_le_mul_left L (bands _))).trans
    (by ring_nf; exact le_rfl)

private theorem in_rim {z a b : Point} {L R : ℕ} (ha : a ∈ square z L)
    (hb : b ∉ square z L) (h : span (a, b) ≤ R) : a ∈ rim z L R := by
  simp only [rim, square, mem_product, mem_Ico, mem_union, span, max_le_iff] at *
  omega

private def mark (V : Finset Point) (a : Point) : ℕ := if a ∈ V then 1 else 0

private theorem boundary {m : ℕ}
    (h : ∀ V, (E.map fun e ↦ mark V e.1 + mark V e.2).sum ≤ m * V.card) :
    BoundaryBound E (4 * (m * reach E)) := by
  intro z L
  let V := rim z L (reach E)
  refine le_trans (b := (E.map fun e ↦ mark V e.1 + mark V e.2).sum) ?_ ?_
  · refine List.sum_le_sum fun e he ↦ ?_
    have hs := reach_le.mp (le_refl (reach E)) e he
    by_cases ha : e.1 ∈ square z L <;> by_cases hb : e.2 ∈ square z L
    · simp [crosses, ha, hb]
    · have hv : e.1 ∈ V := in_rim ha hb hs
      simp [crosses, ha, hb, mark, hv]
    · have hv : e.2 ∈ V := in_rim hb ha (by simp only [span] at hs ⊢; omega)
      simp [crosses, ha, hb, mark, hv]
    · simp [crosses, ha, hb]
  · exact (h V).trans <| (Nat.mul_le_mul_left m (card_rim z L _)).trans (by ring_nf; exact le_rfl)

private theorem work_le (E : List Link) : work E ≤ (2 * E.length) * reach E := by
  have h : work E ≤ (E.map length).length • (2 * reach E) := by
    refine List.sum_le_length_nsmul _ _ fun x hx ↦ ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have hs := reach_le.mp (le_refl (reach E)) e he
    unfold span at hs
    unfold length
    omega
  rw [List.length_map, smul_eq_mul, ← mul_assoc, mul_comm E.length] at h
  exact h

/-- The same reach budget `H` bounds crossings per unit side length and total link length
per atom. The two bounds can also be used separately when fewer than `N` atoms move. -/
structure Capacity (E : List Link) (N H : ℕ) : Prop where
  boundaryBound : BoundaryBound E (4 * H)
  work_le : work E ≤ N * H

theorem Capacity.nil (N : ℕ) : Capacity [] N 0 := by
  constructor
  · intro z L
    simp [crossings]
  · simp [work]

theorem Capacity.append (h : Capacity E N H) (h' : Capacity F N H') :
    Capacity (E ++ F) N (H + H') := by
  constructor
  · intro z L
    rw [crossings_append, mul_add, add_mul]
    exact Nat.add_le_add (h.boundaryBound z L) (h'.boundaryBound z L)
  · rw [work, List.map_append, List.sum_append, mul_add]
    exact Nat.add_le_add h.work_le h'.work_le

/-- The list of links of a parallel pulse, with multiplicities. -/
def pulseLinks (p : ι → Point) (ps : List (ι × ι)) : List Link :=
  ps.map fun e ↦ (p e.1, p e.2)

/-- Sum a function over both endpoints of each contact. -/
theorem sum_pulseLinks {M : Type*} [AddCommMonoid M] (p : ι → Point)
    (ps : List (ι × ι)) (g : Point → M) :
    ((pulseLinks p ps).map fun e ↦ g e.1 + g e.2).sum =
      ((ps.flatMap fun a ↦ [a.1, a.2]).map fun i ↦ g (p i)).sum := by
  unfold pulseLinks
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.cons_append,
      List.nil_append, ih, add_assoc]

variable [Fintype ι]

/-- A move can use both the initial and the final placement, each with at most one atom
per site. No intermediate placement or speed law is needed. -/
theorem capacity_move (hp : Function.Injective p) (hq : Function.Injective q) :
    Capacity (moveLinks p q) (Fintype.card ι) (2 * reach (moveLinks p q)) := by
  constructor
  · refine boundary (m := 2) fun V ↦ ?_
    rw [sum_moveLinks, sum_add_distrib, two_mul]
    have eq (r : ι → Point) : (∑ i, mark V (r i)) = (sites r V).card := by
      simp [mark, sum_boole, sites]
    rw [eq, eq]
    exact Nat.add_le_add (card_sites_le hp _) (card_sites_le hq _)
  · apply (work_le _).trans
    simp [moveLinks, mul_assoc, mul_left_comm]

/-- A parallel matching uses every participating atom only once, whichever side of the
square it occupies. -/
theorem capacity_pulse (hp : Function.Injective p) {ps : List (ι × ι)}
    (hd : (ps.flatMap fun a ↦ [a.1, a.2]).Nodup) :
    Capacity (pulseLinks p ps) (Fintype.card ι) (reach (pulseLinks p ps)) := by
  classical
  let l := ps.flatMap fun a ↦ [a.1, a.2]
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hd
  constructor
  · rw [← one_mul (reach _)]
    refine boundary (m := 1) fun V ↦ ?_
    rw [sum_pulseLinks, ← List.sum_toFinset _ hd, one_mul]
    exact le_trans (sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _))
      (show (∑ i, mark V (p i)) ≤ V.card by
        simpa [mark, sum_boole, sites] using card_sites_le hp V)
  · apply (work_le _).trans
    apply Nat.mul_le_mul_right
    have hlen : l.length = 2 * (pulseLinks p ps).length := by
      unfold l pulseLinks
      clear hcard hd
      induction ps with
      | nil => simp
      | cons a ps ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons,
          List.map_cons, ih]
        omega
    rw [← hlen, ← hcard]
    exact card_le_univ _

end AtomArray.Transport
