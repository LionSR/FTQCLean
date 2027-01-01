/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.PairedLatin.Panels
import FTQCLean.FT.Readout.Clocks.Padding

/-!
# A clock attaining the common-site obstruction

For these rows there is a sign-free clock with exactly as many
ticks as rows. The common site proves that the interaction
window of these rows cannot be shorter even with copies of the
control wires. Passing to a basis keeps all the upper bounds.
-/

open Finset Symp Symp.Checks Symp.Checks.PairedLatin Symp.Checks.PairedLatin.Piece

namespace PauliReadout.PairedLatin

section Clock

variable {I V : Type*} [DecidableEq V] [Fintype I] [Fintype V]
    {p : I → Piece V} {d n k G : ℕ}

/-- Accepted reservations give zero-copy readout of the stated
check rows. -/
theorem clock (B : OrderedBooking V I d) (hd : 0 < d)
    (hb : ∀ i, Ready B i (p i)) (ho : ∀ j k, form (checkRows p j) (checkRows p k) = 0) :
    ∃ τ : CheckClock (checkRows p) 0 d, τ.copies = 0 := by
  have h (i) : B.Ready i (fun j => i ∈ support (checkRows p j)) := by
    apply OrderedBooking.Ready.mono (hb i)
    intro j hj
    by_contra hh
    simp only [not_or] at hh
    simp [checkRows, Checks.rows, F2.indicator, hh.1, hh.2.1, hh.2.2] at hj
  obtain ⟨τ, ht⟩ := B.clock hd h ho
  exact ⟨τ, by simp [CheckClock.copies, ht]⟩

/-- Simultaneous code and readout certificate. -/
theorem paced (B : OrderedBooking V I d) (hd : 0 < d)
    (hb : ∀ i, Ready B i (p i)) (hn : Fintype.card I = n) (hk : k + Fintype.card V ≤ n)
    (hs : Separate (checkRows p)) (ho : ∀ j l, ∑ i, (p i).sign j l = 0)
    (hw : ∑ i, (p i).price ≤ G) : Paced n k 0 d 0 G := by
  have hc (j l) : form (checkRows p j) (checkRows p l) = 0 := (form_eq p j l).trans (ho j l)
  obtain ⟨τ, ht⟩ := clock B hd hb hc
  obtain ⟨S, M, hm, he, _, hM⟩ := hs.realize hc
  apply Paced.of_span τ hn _ he _ ht.le
  · rw [ht, add_zero]
    exact (work_le p).trans hw
  · rw [hm.hat_eq, funext hM]
  have hh := S.rank_add_numLogical
  have hr := hm.rank_le_card
  omega

end Clock

set_option synthInstance.maxSize 512

variable {H D W J : Type*} [DecidableEq H] [DecidableEq D] [DecidableEq W]
  [Fintype H] [Fintype D] [Fintype W] [Fintype J] {M : Chords H W} {u : ℕ}

omit [Fintype J] in
/-- The full list cannot be served in fewer than `9u+1`
interaction ticks, with any number of control copies. -/
theorem common_obstruction {I : Type*} [Fintype I] {p : I → Piece (Vertex H D W)}
    (hp : Fintype.card (H ⊕ D) = u) (hw : Fintype.card W = u)
    {i : I} (hi : p i = common) {a d : ℕ} (τ : CheckClock (checkRows p) a d) :
    9 * u + 1 ≤ d := by
  have h (j : Vertex H D W) : i ∈ support (checkRows p j) := by
    have hv : (p i).Valid := hi.symm ▸ common_valid
    have ha : j ∈ (p i).a ∨ j ∈ (p i).b ∨ j ∈ (p i).c := by
      rw [hi]
      rcases j with ⟨_ | _, x⟩ | z
      · exact Or.inl (mem_map.mpr ⟨x, mem_univ _, rfl⟩)
      · exact Or.inr (Or.inl (mem_map.mpr ⟨x, mem_univ _, rfl⟩))
      exact Or.inr (Or.inr (mem_map.mpr ⟨z, mem_univ _, rfl⟩))
    rcases ha with h | h | h
    · exact mem_support.mpr (Or.inl (by
        simp [checkRows, Checks.rows, F2.indicator, h, disjoint_left.mp hv.2.1 h]))
    · exact mem_support.mpr (Or.inr (by
        simp [checkRows, Checks.rows, F2.indicator, h, disjoint_left.mp hv.2.2 h]))
    exact mem_support.mpr (Or.inl (by
      simp [checkRows, Checks.rows, F2.indicator, h, disjoint_left.mp hv.2.1.symm h]))
  rw [← vertex_count hp hw, ← Fintype.card_fin d]
  exact Fintype.card_le_of_injective (fun j => (τ.link j i).2)
    (fun j k he => τ.data i j (h j) k (h k) he)

/-- **A complete paired Latin block.** Its length, interaction
count and deadline are bounded on the same basis, with no
control copies or sign gates. -/
theorem block (F : Filling M D) (P : Panels M J) (hp : Fintype.card (H ⊕ D) = u)
    (hw : Fintype.card W = u) (hu : 10 ≤ u) :
    Paced (9 * u ^ 2 + 7 * u + 1 + Fintype.card J)
      (9 * u ^ 2 - 2 * u + Fintype.card J) 0 (9 * u + 1) 0
      (27 * u ^ 2 + 26 * u + 1 + Fintype.card H) := by
  have ht : 4 ≤ Fintype.card (Track (H ⊕ D) W) := by
    rw [Fintype.card_sum, Fintype.card_sum (α := H ⊕ D) (β := W), hp, hw]
    omega
  obtain ⟨N⟩ := numbering hp hw
  have he := hw.trans hp.symm
  let L := F.light he P.simple
  let Q := P.heavy (D := D) ht
  apply paced (N.booking F P hu) (by omega) (N.ready F P hu he ht)
  · rw [Fintype.card_sum, Fintype.card_sum, double_count hp hw, Fintype.card_sum,
      triangle_count hp hw, hp, Fintype.card_option]
    omega
  · rw [vertex_count hp hw]
    have := Nat.le_self_pow (by decide : 2 ≠ 0) u
    omega
  · exact L.separate_join Q
  · intro j k
    rw [Fintype.sum_sum_type]
    change (∑ i, (L.sites i).sign j k) + ∑ i, (Q.sites i).sign j k = 0
    rw [L.sign_sum]
    have hh : (∑ i, edgeSign j k (supplied L.d L.t i)) =
        (∑ i, (Q.sites i).sign j k) + ∑ b, ∑ p, edgeSign j k (ray (L.s p) b) :=
      F.balance P he ht j k
    rw [hh, add_assoc (∑ i, (Q.sites i).sign j k), F2.add_self, add_zero, F2.add_self]
  rw [Fintype.sum_sum_type]
  change (∑ i, (L.sites i).price) + ∑ i, (Q.sites i).price ≤ _
  rw [L.price_sum, double_count hp hw, triangle_count hp hw, hp]
  have hh : ∑ i, (Q.sites i).price ≤ Fintype.card (Vertex H D W) + Fintype.card H :=
    P.heavy_price ht
  rw [vertex_count hp hw] at hh
  omega

end PauliReadout.PairedLatin
