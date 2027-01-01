/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Latin.Deficit

/-!
# Three independent groups of omitted symbols

New result. Each of three alphabets is to be absent once per
symbol on both sides of a partial Latin rectangle. Prescribe
the deficient rows and columns separately in each group. If
the sides have equal size and every alphabet has at least
one plus a quarter of that size, local degrees suffice.
-/

open Finset

namespace BipartiteEdgeColoring.PartialLatin

variable {L R C D E : Type*} [DecidableEq L] [DecidableEq R] [Fintype C]

/-- The degrees after omitting each symbol once. -/
def demand (a : C ↪ L) (x : L) :=
  Fintype.card C - if x ∈ univ.map a then 1 else 0

theorem demand_add (a : C ↪ L) (x : L) :
    demand a x + (if x ∈ univ.map a then 1 else 0) = Fintype.card C := by
  unfold demand
  split
  · rename_i h
    obtain ⟨z, _, _⟩ := mem_map.mp h
    exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨z⟩)
  simp

theorem demand_total [Fintype L] (a : C ↪ L) :
    ∑ x, demand a x + Fintype.card C = Fintype.card L * Fintype.card C := by
  have hh := sum_congr (s₁ := univ) rfl fun x _ => demand_add a x
  rw [sum_add_distrib, sum_boole] at hh
  simpa only [mem_filter, filter_mem_eq_inter, univ_inter, card_map, card_univ,
    Nat.cast_id, sum_const, nsmul_eq_mul] using hh

omit [DecidableEq L] in
private theorem map_order (a : C ↪ L) : ∃ e : C ≃ ↥(univ.map a), ∀ z, (e z).val = a z := by
  let g : C → ↥(univ.map a) := fun z => ⟨a z, mem_map_of_mem a (mem_univ z)⟩
  have h : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun _ _ h => a.injective (congrArg Subtype.val h),
      by rw [Fintype.card_coe, card_map, card_univ]⟩
  exact ⟨Equiv.ofBijective g h, fun _ => rfl⟩

/-- Label the symbols by their prescribed missing rows. The
missing columns may be permuted. -/
theorem ordered [Finite L] [Finite R] (P : Finset (L × R)) (a : C ↪ L) (b : C ↪ R)
    (ha : ∀ x, degL P x = demand a x) (hb : ∀ y, degR P y = demand b y) :
    ∃ e : Equiv.Perm C, Nonempty (PartialLatin P (fun z => {a z}) (fun z => {b (e z)})) := by
  obtain ⟨i, j, ⟨f⟩⟩ := deficit C P (univ.map a) (univ.map b)
    (by rw [card_map, card_univ]) (by rw [card_map, card_univ])
    (fun x => by rw [ha, demand_add]) (fun y => by rw [hb, demand_add])
  obtain ⟨g, hg⟩ := map_order a
  obtain ⟨h, hh⟩ := map_order b
  let e := g.trans i.symm
  let u := e.trans (j.trans h.symm)
  have h₁ : (fun z => {(i z).val} : C → Finset L) ∘ e = fun z => {a z} := by
    ext x
    simp [e, hg]
  have h₂ : (fun z => {(j z).val} : C → Finset R) ∘ e = fun z => {b (u z)} := by
    funext z
    change {(j (e z)).val} = {b (h.symm (j (e z)))}
    rw [← hh, Equiv.apply_symm_apply]
  refine ⟨u, ?_⟩
  rw [← h₁, ← h₂]
  exact ⟨f.reindex e⟩

variable [Fintype L] [Fintype R] [Fintype D] [Fintype E] {n : ℕ}

private theorem take_group (P : Finset (L × R)) (a : C ↪ L) (b : C ↪ R)
    (hl : Fintype.card L = n) (hr : Fintype.card R = n) (hc : n + 4 ≤ 4 * Fintype.card C)
    (ha : ∀ x, 4 * demand a x + n ≤ 4 * degL P x)
    (hb : ∀ y, 4 * demand b y + n ≤ 4 * degR P y) :
    ∃ Q ⊆ P, (∀ x, degL Q x = demand a x) ∧ ∀ y, degR Q y = demand b y := by
  apply exists_dense_factor (n := n) _ _ _ (by omega)
  · have h₁ := demand_total a
    have h₂ := demand_total b
    rw [hl] at h₁
    rw [hr] at h₂
    omega
  · exact fun x => ⟨by have := demand_add a x; split_ifs at this <;> omega, ha x⟩
  exact fun y => ⟨by have := demand_add b y; split_ifs at this <;> omega, hb y⟩

/-- Construct a partial Latin filling by distributing the degree
deficits to three independent groups. The chosen missing positions
may overlap across groups in any pattern. -/
theorem three (P : Finset (L × R)) (a : C ↪ L) (b : C ↪ R) (c : D ↪ L)
    (d : D ↪ R) (e : E ↪ L) (f : E ↪ R)
    (hl : Fintype.card L = n) (hr : Fintype.card R = n) (hc : n + 4 ≤ 4 * Fintype.card C)
    (hd : n + 4 ≤ 4 * Fintype.card D) (he : n + 4 ≤ 4 * Fintype.card E)
    (ha : ∀ x, degL P x = demand a x + demand c x + demand e x)
    (hb : ∀ y, degR P y = demand b y + demand d y + demand f y) :
    ∃ (u : Equiv.Perm C) (v : Equiv.Perm D) (w : Equiv.Perm E), Nonempty
      (PartialLatin P
        (Sum.elim (fun z => {a z}) (Sum.elim (fun z => {c z}) (fun z => {e z})))
        (Sum.elim (fun z => {b (u z)}) (Sum.elim (fun z => {d (v z)}) (fun z => {f (w z)})))) := by
  have h₁ (x) : n ≤ 4 * demand e x := by have := demand_add e x; split_ifs at this <;> omega
  have h₂ (y) : n ≤ 4 * demand f y := by have := demand_add f y; split_ifs at this <;> omega
  obtain ⟨Q, hq, hqa, hqb⟩ := take_group P a b hl hr hc
    (fun x => by have := h₁ x; rw [ha]; omega)
    (fun y => by have := h₂ y; rw [hb]; omega)
  obtain ⟨R', ht, htc, htd⟩ := take_group (P \ Q) c d hl hr hd (fun x => by
    have h := degL_sdiff hq x
    rw [ha, hqa] at h
    have := h₁ x
    omega) (fun y => by
    have h := degR_sdiff hq y
    rw [hb, hqb] at h
    have := h₂ y
    omega)
  obtain ⟨u, ⟨F⟩⟩ := ordered _ a b hqa hqb
  obtain ⟨v, ⟨G⟩⟩ := ordered _ c d htc htd
  obtain ⟨w, ⟨H⟩⟩ := ordered ((P \ Q) \ R') e f (fun x => by
    have h := degL_sdiff hq x
    have h' := degL_sdiff ht x
    rw [ha, hqa] at h
    rw [htc] at h'
    omega) (fun y => by
    have h := degR_sdiff hq y
    have h' := degR_sdiff ht y
    rw [hb, hqb] at h
    rw [htd] at h'
    omega)
  exact ⟨u, v, w, ⟨F.append hq (G.append ht H)⟩⟩

end BipartiteEdgeColoring.PartialLatin
