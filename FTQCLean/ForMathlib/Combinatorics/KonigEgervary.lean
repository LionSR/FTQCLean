/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max

/-!
# The König–Egerváry theorem

A bipartite graph is given by neighbourhoods `t : ι → Finset α` of the left vertices. A
*matching* is a set `M` of edges `(x, a)`, `a ∈ t x`, no two sharing an endpoint; a *vertex cover*
is a pair `A ⊆ ι`, `B ⊆ α` meeting every edge.

**Theorem** (`KonigEgervary.exists_matching_cover`; König 1931, Egerváry 1931). There is a
matching and a vertex cover of the same size. Since every matching is at most as large as every
cover (`KonigEgervary.card_le_of_isCover`), the maximum size of a matching equals the minimum size
of a vertex cover.

**Proof** (via Hall's theorem). Let `δ = max_s (|s| - |N(s)|) ≥ 0` be the *deficiency*, attained at
`s₀`. Adding `δ` new right vertices joined to every left vertex makes Hall's condition hold, so
there is an injection `f` choosing a neighbour for every left vertex; at most `δ` of them use a new
vertex, so the others form a matching of size `≥ |ι| - δ`. On the other hand `(ι ∖ s₀, N(s₀))` is
a vertex cover of size `|ι| - |s₀| + |N(s₀)| = |ι| - δ`.

(`KonigEgervary.card_matching_eq` records the *defect form of Hall's theorem*: the maximum matching
has size `|ι| - δ`.)

## References

* D. König, *Gráfok és mátrixok*, Mat. Fiz. Lapok 38 (1931).
* E. Egerváry, *Matrixok kombinatorius tulajdonságairól*, Mat. Fiz. Lapok 38 (1931).
* O. Ore, *Graphs and matching theorems*, Duke Math. J. 22 (1955) (the deficiency version).
-/

open Finset

namespace KonigEgervary

variable {ι α : Type*} (t : ι → Finset α)

/-- `M` is a matching of the bipartite graph `t`. -/
def IsMatching (M : Finset (ι × α)) : Prop :=
  (∀ p ∈ M, p.2 ∈ t p.1) ∧ Set.InjOn Prod.fst (M : Set (ι × α)) ∧
    Set.InjOn Prod.snd (M : Set (ι × α))

/-- `(A, B)` is a vertex cover of the bipartite graph `t`. -/
def IsCover (A : Finset ι) (B : Finset α) : Prop := ∀ x, ∀ a ∈ t x, x ∈ A ∨ a ∈ B

variable {t}

/-- **Weak duality.** A matching is no larger than a vertex cover: each matching edge has an
endpoint in the cover, and distinct edges have distinct endpoints. -/
theorem card_le_of_isCover {M : Finset (ι × α)} (hM : IsMatching t M) {A : Finset ι}
    {B : Finset α} (hC : IsCover t A B) : #M ≤ #A + #B := by
  classical
  let g : ι × α → ι ⊕ α := fun p => if p.1 ∈ A then Sum.inl p.1 else Sum.inr p.2
  rw [← card_disjSum]
  refine card_le_card_of_injOn g (fun p hp => ?_) (fun p hp q hq hpq => ?_)
  · simp only [g]
    split_ifs with h
    · exact inl_mem_disjSum.2 h
    · exact inr_mem_disjSum.2 ((hC p.1 p.2 (hM.1 p hp)).resolve_left h)
  · simp only [g] at hpq
    split_ifs at hpq
    all_goals first
      | exact hM.2.1 hp hq (Sum.inl_injective hpq)
      | exact hM.2.2 hp hq (Sum.inr_injective hpq)

variable [Fintype ι] [DecidableEq α]

/-- The deficiency `max_s (|s| - |N(s)|)` of the bipartite graph `t`; it is `≥ 0` (take
`s = ∅`). -/
def deficiency (t : ι → Finset α) : ℤ :=
  (univ : Finset (Finset ι)).sup' univ_nonempty fun s => (#s : ℤ) - #(s.biUnion t)

theorem le_deficiency (s : Finset ι) : (#s : ℤ) - #(s.biUnion t) ≤ deficiency t :=
  le_sup' (fun s : Finset ι => (#s : ℤ) - #(s.biUnion t)) (mem_univ s)

theorem deficiency_nonneg : 0 ≤ deficiency t := by
  simpa using le_deficiency (t := t) ∅

theorem exists_deficiency : ∃ s : Finset ι, (#s : ℤ) - #(s.biUnion t) = deficiency t := by
  obtain ⟨s, -, hs⟩ := exists_mem_eq_sup' (univ_nonempty (α := Finset ι))
    fun s => (#s : ℤ) - #(s.biUnion t)
  exact ⟨s, hs.symm⟩

/-- **Defect Hall.** There is a matching with at least `|ι| - δ` edges. -/
theorem exists_matching : ∃ M : Finset (ι × α), IsMatching t M ∧
    (Fintype.card ι : ℤ) - deficiency t ≤ #M := by
  classical
  set δ := (deficiency t).toNat with hδdef
  have hδ : (δ : ℤ) = deficiency t := Int.toNat_of_nonneg deficiency_nonneg
  let t' : ι → Finset (α ⊕ Fin δ) := fun x => (t x).disjSum univ
  have hall : ∀ s : Finset ι, #s ≤ #(s.biUnion t') := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have h1 := le_deficiency (t := t) s
      calc #s ≤ #(s.biUnion t) + δ := by omega
        _ = #((s.biUnion t).disjSum (univ : Finset (Fin δ))) := by simp
        _ ≤ #(s.biUnion t') := card_le_card fun y hy => ?_
      rcases y with a | j
      · rw [inl_mem_disjSum, mem_biUnion] at hy
        obtain ⟨z, hz, ha⟩ := hy
        exact mem_biUnion.2 ⟨z, hz, inl_mem_disjSum.2 ha⟩
      · exact mem_biUnion.2 ⟨x, hx, inr_mem_disjSum.2 (mem_univ _)⟩
  obtain ⟨f, hfinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective t').1 hall
  let M : Finset (ι × α) := (univ.biUnion fun x => (t x).image fun a => (x, a)).filter
    fun p => f p.1 = Sum.inl p.2
  have hmemM : ∀ p, p ∈ M ↔ p.2 ∈ t p.1 ∧ f p.1 = Sum.inl p.2 := by
    rintro ⟨x, a⟩
    simp only [M, mem_filter, mem_biUnion, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨y, b, hb, rfl, rfl⟩, h⟩
      exact ⟨hb, h⟩
    · rintro ⟨ha, h⟩
      exact ⟨⟨x, a, ha, rfl, rfl⟩, h⟩
  have hM : IsMatching t M := by
    refine ⟨fun p hp => ((hmemM p).1 hp).1, fun p hp q hq h => ?_, fun p hp q hq h => ?_⟩
    · have h1 := ((hmemM p).1 hp).2
      have h2 := ((hmemM q).1 hq).2
      rw [h] at h1
      exact Prod.ext h (Sum.inl_injective (h1.symm.trans h2))
    · have h1 := ((hmemM p).1 hp).2
      have h2 := ((hmemM q).1 hq).2
      rw [h] at h1
      exact Prod.ext (hfinj (h1.trans h2.symm)) h
  refine ⟨M, hM, ?_⟩
  let Rr : Finset ι := univ.filter fun x => (f x).isRight
  have hcover : (univ : Finset ι) ⊆ M.image Prod.fst ∪ Rr := by
    intro x _
    rw [mem_union, mem_image]
    rcases hfx : f x with a | j
    · left
      have ha : a ∈ t x := by
        have := hf x
        rw [hfx] at this
        exact inl_mem_disjSum.1 this
      exact ⟨(x, a), (hmemM _).2 ⟨ha, hfx⟩, rfl⟩
    · right
      simp [Rr, hfx]
  have hRr : #Rr ≤ δ := by
    calc #Rr ≤ #((univ : Finset (Fin δ)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
          refine card_le_card_of_injOn f (fun x hx => ?_) hfinj.injOn
          simp only [Rr, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
          rcases hfx : f x with a | j
          · rw [hfx] at hx; cases hx
          · simp
      _ = δ := by simp
  have h1 := card_le_card hcover
  have h2 := card_union_le (M.image Prod.fst) Rr
  rw [card_image_of_injOn hM.2.1, card_univ] at *
  omega

omit [Fintype ι] [DecidableEq α] in
/-- **The König–Egerváry theorem.** Some matching and some vertex cover have the same size; hence
the maximum size of a matching equals the minimum size of a vertex cover. -/
theorem exists_matching_cover [Finite ι] : ∃ (M : Finset (ι × α)) (A : Finset ι) (B : Finset α),
    IsMatching t M ∧ IsCover t A B ∧ #M = #A + #B := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨M, hM, hMcard⟩ := exists_matching (t := t)
  obtain ⟨s₀, hs₀⟩ := exists_deficiency (t := t)
  have hC : IsCover t (univ \ s₀) (s₀.biUnion t) := by
    intro x a ha
    by_cases hx : x ∈ s₀
    · exact Or.inr (mem_biUnion.2 ⟨x, hx, ha⟩)
    · exact Or.inl (mem_sdiff.2 ⟨mem_univ _, hx⟩)
  refine ⟨M, univ \ s₀, s₀.biUnion t, hM, hC, le_antisymm (card_le_of_isCover hM hC) ?_⟩
  rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have := card_le_univ s₀
  omega

/-- **Defect form of Hall's theorem** (Ore). The maximum size of a matching is `|ι| - δ`. -/
theorem card_matching_eq : (∃ M : Finset (ι × α), IsMatching t M ∧
      (#M : ℤ) = Fintype.card ι - deficiency t) ∧
    ∀ M : Finset (ι × α), IsMatching t M → (#M : ℤ) ≤ Fintype.card ι - deficiency t := by
  classical
  obtain ⟨s₀, hs₀⟩ := exists_deficiency (t := t)
  have hC : IsCover t (univ \ s₀) (s₀.biUnion t) := by
    intro x a ha
    by_cases hx : x ∈ s₀
    · exact Or.inr (mem_biUnion.2 ⟨x, hx, ha⟩)
    · exact Or.inl (mem_sdiff.2 ⟨mem_univ _, hx⟩)
  have hcov : #(univ \ s₀) + #(s₀.biUnion t) = (Fintype.card ι : ℤ) - deficiency t := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have := card_le_univ s₀
    push_cast [this]
    omega
  have hle : ∀ M : Finset (ι × α), IsMatching t M → (#M : ℤ) ≤ Fintype.card ι - deficiency t :=
    fun M hM => by
      have := card_le_of_isCover hM hC
      rw [← hcov]
      exact_mod_cast this
  obtain ⟨M, hM, hMcard⟩ := exists_matching (t := t)
  exact ⟨⟨M, hM, le_antisymm (hle M hM) hMcard⟩, hle⟩

end KonigEgervary
