/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.ColumnPacket

/-!
# Embedding syndrome rows into a larger register

Unused rows are zero. This operation preserves separation and
orthogonality and sends each column's support to its exact image.
-/

open Finset Function

noncomputable section

namespace Symp.Checks

variable {ι κ τ : Type*} {g : κ → Symp ι F2}

/-- Place each row in its assigned position. -/
def place (g : κ → Symp ι F2) (e : κ ↪ τ) := extend e g (fun _ => 0)

theorem place_apply (g : κ → Symp ι F2) (e : κ ↪ τ) (j : κ) :
    place g e (e j) = g j := e.injective.extend_apply _ _ _

theorem place_zero (g : κ → Symp ι F2) (e : κ ↪ τ) (j : τ) (hj : ¬∃ k, e k = j) :
    place g e j = 0 := extend_apply' _ _ _ hj

theorem columns_place (g : κ → Symp ι F2) (e : κ ↪ τ) (p : ι × Fin 3) (j : κ) :
    columns (place g e) p (e j) = columns g p j := by
  have he : place g e ∘ e = g := funext (place_apply g e)
  exact congrFun ((columns_comp (place g e) e p).symm.trans (by rw [he])) j

theorem columns_zero (g : κ → Symp ι F2) (p : ι × Fin 3) (j : κ) (hj : g j = 0) :
    columns g p j = 0 := by
  rcases p with ⟨i, t⟩
  fin_cases t <;> simp [columns, triple, hj]

theorem Separate.place_rows (hg : Separate g) (e : κ ↪ τ) : Separate (place g e) := by
  constructor
  · intro p hp
    apply hg.1 p
    exact funext fun j => (columns_place g e p j).symm.trans (congrFun hp (e j))
  intro p q h
  apply hg.2
  exact funext fun j => (columns_place g e p j).symm.trans
    ((congrFun h (e j)).trans (columns_place g e q j))

/-- The labels occupied by one error. -/
def labels [Fintype κ] (g : κ → Symp ι F2) (p : ι × Fin 3) :=
  univ.filter fun j => columns g p j ≠ 0

theorem labels_place [Fintype κ] [Fintype τ] (g : κ → Symp ι F2) (e : κ ↪ τ) (p : ι × Fin 3) :
    labels (place g e) p = (labels g p).map e := by
  ext j
  by_cases h : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := h
    rw [mem_map']
    simp only [labels, mem_filter, mem_univ, columns_place]
  exact iff_of_false
    (fun ht => (mem_filter.mp ht).2 (columns_zero _ _ _ (place_zero g e j h)))
    (fun ht => h (let ⟨k, _, hk⟩ := mem_map.mp ht; ⟨k, hk⟩))

variable [Fintype ι]

theorem place_orthogonal (hg : ∀ j k, form (g j) (g k) = 0) (e : κ ↪ τ) (j k : τ) :
    form (place g e j) (place g e k) = 0 := by
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [place_apply]
    by_cases hk : ∃ l, e l = k
    · obtain ⟨l, rfl⟩ := hk
      rw [place_apply, hg]
    rw [place_zero _ _ _ hk, map_zero]
  rw [place_zero _ _ _ hj, map_zero]
  rfl

variable [DecidableEq ι]

theorem used_places [Fintype κ] [Fintype τ] (g : κ → Symp ι F2) (e : κ ↪ τ) (i : ι) :
    (univ.filter fun j => i ∈ support (place g e j)) =
      (univ.filter fun j => i ∈ support (g j)).map e := by
  classical
  ext j
  by_cases h : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := h
    rw [mem_map']
    simp only [mem_filter, mem_univ, place_apply]
  rw [mem_filter, place_zero _ _ _ h]
  simp only [support_zero, notMem_empty, and_false, false_iff]
  exact fun ht => h (let ⟨k, _, hk⟩ := mem_map.mp ht; ⟨k, hk⟩)

theorem Packet.cover [Fintype κ] [Fintype τ] {s : ℕ} (h : Packet g s) (e : κ ↪ τ)
    (i : ι) : (univ.filter fun j => i ∈ support (place g e j)) = univ.map e := by
  rw [used_places, filter_true_of_mem (fun j _ => h.full i j)]

end Symp.Checks
