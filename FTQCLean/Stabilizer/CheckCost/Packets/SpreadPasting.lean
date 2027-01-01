/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Packets.PasteColumns
import FTQCLean.Stabilizer.CheckCost.Packets.ColumnEmbed
import FTQCLean.Stabilizer.CheckCost.Packets.Lengths
import FTQCLean.Stabilizer.CheckCost.Packets.ShortSpreads

/-!
# Pasting a variable even prefix at a cost of two new rows

This variant of the stabilizer pasting of Yu et al.,
arXiv:0901.1968, Section II, keeps a pure presentation for use
in the next step. The even length need not be a multiple of eight.
-/

open Function

namespace Symp.Checks

variable {ι κ : Type*} {g : κ → Symp ι F2}

namespace Presented

variable {r s n m : ℕ}

/-- Standardize both index sets, padding the row family if necessary. -/
theorem of_checks [Fintype ι] [Fintype κ] (hs : Separate g)
    (ho : ∀ j k, form (g j) (g k) = 0) (hn : Fintype.card ι = n) (hr : Fintype.card κ ≤ r) :
    Presented n r := by
  let e : ι ≃ Fin n := Fintype.equivOfCardEq (by simpa)
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α := κ) (β := Fin r) (by simpa)
  refine ⟨_, (hs.place_rows f).relabel e (Equiv.refl _), fun j k => ?_⟩
  exact (form_reindex _ _ _).trans (place_orthogonal ho f j k)

theorem mono (h : Presented n r) (hr : r ≤ s) : Presented n s := by
  obtain ⟨_, hs, ho⟩ := h
  exact of_checks hs ho (Fintype.card_fin _) (by simpa)

/-- Two tag rows let one add a prefix of length `m` to any pure
presentation on `n` sites without changing the other rows' budget. -/
theorem paste_even (h : Presented n s) (hs : 6 ≤ s) (hm : 6 ≤ m) (he : 2 ∣ m)
    (hu : m + 6 ≤ 2 ^ s ∨ m = 2 ^ s) : Presented (m + n) (s + 2) := by
  obtain ⟨x, y, hx, hc⟩ := Packets.tagged_even hs hm he hu
  obtain ⟨g, hg, ho⟩ := h
  let β := Fin (s - 4) ⊕ Fin 4
  let e : β ⊕ Bool ≃ Bool ⊕ β := Equiv.sumComm _ _
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α := Fin s) (β := β) (by
    simp only [β, Fintype.card_sum, Fintype.card_fin]
    omega)
  have hp (p) : (fun j => columns (tagged x y ∘ e) p (.inr j)) ≠ 0 := by
    rw [columns_comp]
    exact (Tagged.tag_proj x y p).trans_ne (Tagged.tag_ne p.2)
  have hx' : Separate (tagged x y ∘ e) := by
    have hr (v : Symp (Fin m) F2) : reindex (Equiv.refl _) v = v := by
      funext i
      cases i <;> rfl
    simpa only [hr, Function.comp_def] using hx.relabel (Equiv.refl _) e
  have ha := hx'.paste_of_nonzero (hg.place_rows f) hp
  exact of_checks ha (paste_orthogonal (fun j k => hc (e j) (e k)) (place_orthogonal ho f))
    (by simp) (by simp only [β, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]; omega)

theorem realize (h : Presented n r) :
    ∃ S : StabCode (Fin n), S.rank ≤ r ∧ S.DistGE 3 ∧ ¬ S.IsDegenerateFor 1 := by
  obtain ⟨g, hs, ho⟩ := h
  obtain ⟨S, M, hM, hd, hp, _⟩ := hs.realize ho
  exact ⟨S, by simpa using hM.rank_le_card, hd, hp⟩

end Presented
end Symp.Checks
