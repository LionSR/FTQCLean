/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.ColumnEmbed
import FTQCLean.ForMathlib.Combinatorics.PermPacking

/-!
# Assembling permuted constant-weight packets

Every block comes from the same small list of rows, relabelled
by a different permutation. There is one extra block to handle
a remainder. The no-collision condition concerns only syndrome
supports. Commutation follows block by block.
-/

open Finset Equiv Perm

noncomputable section

namespace Symp.Checks.Packet

variable {ι ρ : Type*} {r : ℕ}

/-- A register for each member of a finite set of permutations,
followed by a short final register. -/
abbrev Sites (F : Finset (Perm (Fin r))) (ι ρ : Type*) := (↥F × ι) ⊕ ρ

/-- The packet part of one check. -/
def copies (F : Finset (Perm (Fin r))) (g : Fin r → Symp ι F2) (j : Fin r) :
    Symp (↥F × ι) F2 :=
  Symp.mk (fun i => place g i.1.val.toEmbedding j (.inl i.2))
    (fun i => place g i.1.val.toEmbedding j (.inr i.2))

def combine (F : Finset (Perm (Fin r))) (g : Fin r → Symp ι F2)
    (h : Fin r → Symp ρ F2) (j : Fin r) : Symp (Sites F ι ρ) F2 :=
  sumElim (copies F g j) (h j)

variable {F : Finset (Perm (Fin r))} {g : Fin r → Symp ι F2} {h : Fin r → Symp ρ F2}

theorem block_copies (j : Fin r) (σ : ↥F) :
    block σ (copies F g j) = place g σ.val.toEmbedding j := by
  ext (i | i) <;> rfl

theorem copy_columns (σ : ↥F) (i : ι) (t : Fin 3) :
    columns (combine F g h) (.inl (σ, i), t) =
      columns (place g σ.val.toEmbedding) (i, t) := by
  fin_cases t <;> rfl

theorem final_columns (i : ρ) (t : Fin 3) :
    columns (combine F g h) (.inr i, t) = columns h (i, t) := by
  fin_cases t <;> rfl

/-- Avoiding collisions within and
between the packets and the final register ensures separation. -/
theorem separate_combine (hg : Separate g) (hh : Separate h)
    (hf : Avoids F (labels g) (labels h)) : Separate (combine F g h) := by
  have hd (σ : ↥F) (p : ι × Fin 3) (q : ρ × Fin 3) :
      columns (place g σ.val.toEmbedding) p ≠ columns h q := by
    intro he
    apply hf.clean _ σ.property p q
    rw [← labels_place]
    unfold labels
    rw [he]
  constructor
  · rintro ⟨⟨σ, i⟩ | j, t⟩
    · rw [copy_columns]
      exact (hg.place_rows _).1 _
    rw [final_columns]
    exact hh.1 _
  rintro ⟨⟨σ, i⟩ | i, t⟩ ⟨⟨τ, j⟩ | j, u⟩ he
  · rw [copy_columns, copy_columns] at he
    have hst : σ = τ := by
      apply Subtype.ext
      apply hf.distinct _ σ.property _ τ.property (i, t) (j, u)
      rw [← labels_place, ← labels_place]
      unfold labels
      rw [he]
    subst τ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hg.place_rows _).2 he)
    rfl
  · rw [copy_columns, final_columns] at he
    exact (hd σ _ _ he).elim
  · rw [copy_columns, final_columns] at he
    exact (hd τ _ _ he.symm).elim
  rw [final_columns, final_columns] at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hh.2 he)
  rfl

variable [Fintype ι] [Fintype ρ]

theorem orthogonal_combine (hg : ∀ j k, form (g j) (g k) = 0)
    (hh : ∀ j k, form (h j) (h k) = 0) (j k : Fin r) :
    form (combine F g h j) (combine F g h k) = 0 := by
  rw [combine, combine, form_sumElim, hh, add_zero, form_eq_sum_block]
  exact sum_eq_zero fun σ _ => by rw [block_copies, block_copies, place_orthogonal hg]

theorem weight_combine {P : Finset (Fin r)}
    (hg : ∀ i j, i ∈ support (g j) ↔ j ∈ P) (j : Fin r) :
    weight (combine F g h j) = hits F P j * Fintype.card ι + weight (h j) := by
  classical
  rw [combine, weight_sumElim, weight_eq_sum_block]
  congr 1
  have hu (σ : ↥F) : weight (block σ (copies F g j)) =
      (if j ∈ P.map σ.val.toEmbedding then 1 else 0) * Fintype.card ι := by
    have hi (i : ι) : i ∈ support (block σ (copies F g j)) ↔ j ∈ P.map σ.val.toEmbedding := by
      rw [block_copies, mem_map_equiv]
      have hx : place g σ.val.toEmbedding j = g (σ.val.symm j) := by
        simpa only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using
          place_apply g σ.val.toEmbedding (σ.val.symm j)
      rw [hx, hg]
    rw [weight]
    by_cases ht : j ∈ P.map σ.val.toEmbedding
    · have he : support (block σ (copies F g j)) = univ :=
        eq_univ_of_forall fun i => (hi i).mpr ht
      rw [he, card_univ, ite_eq_left ht, one_mul]
    have he : support (block σ (copies F g j)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun i hm => ht ((hi i).mp hm)
    rw [he, card_empty, ite_eq_right ht, zero_mul]
  simp only [hu, ← sum_mul, hits, card_filter]
  rw [← sum_attach F (fun σ => if j ∈ P.map σ.toEmbedding then 1 else 0)]
  rfl

variable [DecidableEq ι] [DecidableEq ρ]

theorem load_copy {P : Finset (Fin r)} (hg : ∀ i j, i ∈ support (g j) ↔ j ∈ P)
    (σ : ↥F) (i : ι) :
    #(univ.filter fun j => Sum.inl (σ, i) ∈ support (combine F g h j)) = #P := by
  have hi : (univ.filter fun j => i ∈ support (g j)) = P := by
    ext j
    simp only [mem_filter, mem_univ, true_and, hg]
  have ht : (univ.filter fun j => Sum.inl (σ, i) ∈ support (combine F g h j)) =
      univ.filter fun j => i ∈ support (place g σ.val.toEmbedding j) := by
    simp only [mem_support]
    rfl
  rw [ht, used_places, hi, card_map]

theorem load_final (i : ρ) :
    #(univ.filter fun j => Sum.inr i ∈ support (combine F g h j)) =
      #(univ.filter fun j => i ∈ support (h j)) := by
  simp only [mem_support]
  rfl

end Symp.Checks.Packet
