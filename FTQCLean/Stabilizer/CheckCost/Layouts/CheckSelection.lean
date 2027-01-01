/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.EvenSelection
import FTQCLean.Stabilizer.CheckCost.DistanceFour.CheckSidon

/-!
# Extracting a commuting check matrix of a prescribed length

For binary rows every off-diagonal commutator is a sum of local
contributions. Apply the exact-size subset theorem to all row pairs
simultaneously. This works without a transitive symmetry of the
columns, and even if the original rows fail to commute.
-/

open Finset Function

namespace Symp.Checks

variable {ι κ ρ : Type*} {g : κ → Symp ι F2} {h : ℕ}

/-- Pull the two columns at each selected site into the new block. -/
def pick (g : κ → Symp ι F2) (e : ρ ↪ ι) : κ → Symp ρ F2 :=
  rows (fun i j => g j (.inl (e i))) (fun i j => g j (.inr (e i)))

theorem columns_pick (g : κ → Symp ι F2) (e : ρ ↪ ι) (p : ρ × Fin 3) :
    columns (pick g e) p = columns g (e p.1, p.2) := rfl

theorem Separate.pick (hs : Separate g) (e : ρ ↪ ι) : Separate (pick g e) :=
  ⟨fun p => hs.1 (e p.1, p.2), fun _ _ he =>
    (e.prodMap (Embedding.refl _)).injective (hs.2 he)⟩

theorem PairUnique.pick (hu : PairUnique g) (e : ρ ↪ ι) : PairUnique (pick g e) := by
  intro p q r s hn he
  simp only [columns_pick] at he
  have ht := hu _ _ _ _ (e.injective.ne hn) he
  exact ht.imp (fun h => (e.prodMap (Embedding.refl _)).injective h)
    (fun h => (e.prodMap (Embedding.refl _)).injective h)

variable [LinearOrder κ]

/-- One bit per unordered pair of checks. -/
def contribution (g : κ → Symp ι F2) (i : ι) (p : {jk : κ × κ // jk.1 < jk.2}) : F2 :=
  g p.val.1 (.inl i) * g p.val.2 (.inr i) + g p.val.2 (.inl i) * g p.val.1 (.inr i)

theorem commute_pick [Fintype ρ] {e : ρ ↪ ι}
    (hz : ∀ p, ∑ i, contribution g (e i) p = 0) :
    ∀ j k, form (pick g e j) (pick g e k) = 0 := by
  have ht (j k : κ) (hjk : j < k) : form (pick g e j) (pick g e k) = 0 := by
    rw [form_eq_add, dotProduct, dotProduct, ← sum_add_distrib]
    exact hz ⟨(j, k), hjk⟩
  intro j k
  rcases lt_trichotomy j k with h | rfl | h
  · exact ht _ _ h
  · exact form_self _
  rw [form_comm]
  exact ht _ _ h

variable [Fintype ι] [Fintype κ]

/-- Impose pairwise commutation without paying any additional rows. -/
theorem pick_commuting (g : κ → Symp ι F2) (hn : 5 * h ≤ Fintype.card ι)
    (hd : 20 * ((Fintype.card κ).choose 2 / 2 + 1) ≤ h) :
    ∃ e : Fin (2 * h) ↪ ι, ∀ j k, form (pick g e j) (pick g e k) = 0 := by
  obtain ⟨e, he⟩ := BinaryShell.select (contribution g) hn (by
    rw [Fintype.card_subtype, Fintype.card_product_filter_lt]
    exact hd)
  exact ⟨e, commute_pick he⟩

/-- Sufficient condition for two-error correction starting from an
arbitrary, possibly noncommuting, collection of Sidon columns. -/
theorem PairUnique.select (hu : PairUnique g) (hs : Separate g)
    (hn : 5 * h ≤ Fintype.card ι) (hd : 20 * ((Fintype.card κ).choose 2 / 2 + 1) ≤ h) :
    ∃ S : StabCode (Fin (2 * h)), S.rank ≤ Fintype.card κ ∧ S.DistGE 5 := by
  obtain ⟨e, he⟩ := pick_commuting g hn hd
  exact (hu.pick e).code (hs.pick e) he

end Symp.Checks
