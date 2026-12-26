/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceBellCircuit

/-!
# Transferring witnesses through an incidence relation

Only bounded sets of candidate origins and destinations are needed.
The physical path can be fully correlated across locations.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Bell

/-!
## Finite influence bounds with fixed wiring

An incidence relation gives a uniform bound on sources per effective
location and destinations per physical source. Unions need no
independence. Disjoint physical alphabets use the maximum fanout.
-/

section Incidence

structure Contact (X Y : Type) (size fan : ℕ) where
  toRel : X → Y → Prop
  sources : ∀ y, ∃ s : Finset X, #s ≤ size ∧ ∀ x, toRel x y → x ∈ s
  targets : ∀ x, ∃ s : Finset Y, #s ≤ fan ∧ ∀ y, toRel x y → y ∈ s

namespace Contact

variable {X X' Y A : Type} {s t f g : ℕ}

def wire (a : A ↪ X) (b : A ↪ Y) : Contact X Y 1 1 where
  toRel x y := ∃ i, x = a i ∧ y = b i
  sources y := by
    by_cases e : ∃ i, y = b i
    · obtain ⟨i, rfl⟩ := e
      refine ⟨{a i}, (card_singleton _).le, ?_⟩
      rintro _ ⟨j, rfl, h⟩
      rw [b.injective h]
      exact mem_singleton_self _
    · exact ⟨∅, by simp, fun _ h => (e ⟨h.choose, h.choose_spec.2⟩).elim⟩
  targets x := by
    by_cases e : ∃ i, x = a i
    · obtain ⟨i, rfl⟩ := e
      refine ⟨{b i}, (card_singleton _).le, ?_⟩
      rintro _ ⟨j, h, rfl⟩
      rw [a.injective h]
      exact mem_singleton_self _
    · exact ⟨∅, by simp, fun _ h => (e ⟨h.choose, h.choose_spec.1⟩).elim⟩

def union (a : Contact X Y s f) (b : Contact X Y t g) : Contact X Y (s + t) (f + g) where
  toRel x y := a.toRel x y ∨ b.toRel x y
  sources y := by
    classical
    obtain ⟨l, hl, kl⟩ := a.sources y
    obtain ⟨r, hr, kr⟩ := b.sources y
    exact ⟨l ∪ r, (card_union_le ..).trans (Nat.add_le_add hl hr),
      fun x h => mem_union.mpr (h.imp (kl x) (kr x))⟩
  targets x := by
    classical
    obtain ⟨l, hl, kl⟩ := a.targets x
    obtain ⟨r, hr, kr⟩ := b.targets x
    exact ⟨l ∪ r, (card_union_le ..).trans (Nat.add_le_add hl hr),
      fun y h => mem_union.mpr (h.imp (kl y) (kr y))⟩

def beside (a : Contact X Y s f) (b : Contact X' Y t g) :
    Contact (X ⊕ X') Y (s + t) (max f g) where
  toRel := Sum.elim a.toRel b.toRel
  sources y := by
    obtain ⟨l, hl, kl⟩ := a.sources y
    obtain ⟨r, hr, kr⟩ := b.sources y
    refine ⟨l.disjSum r, by rw [card_disjSum]; exact Nat.add_le_add hl hr, ?_⟩
    rintro (x|x) h
    · exact inl_mem_disjSum.mpr (kl _ h)
    · exact inr_mem_disjSum.mpr (kr _ h)
  targets x := by
    cases x with
    | inl v =>
      obtain ⟨l, hl, k⟩ := a.targets v
      exact ⟨l, hl.trans (le_max_left ..), k⟩
    | inr v =>
      obtain ⟨l, hl, k⟩ := b.targets v
      exact ⟨l, hl.trans (le_max_right ..), k⟩

def repeatSource (a : Contact X Y s f) (A : Type) [Fintype A] :
    Contact (X × A) Y (s * Fintype.card A) f where
  toRel x := a.toRel x.1
  sources y := by
    obtain ⟨l, hl, k⟩ := a.sources y
    exact ⟨l ×ˢ univ, by rw [card_product, card_univ]; gcongr,
      fun x h => mem_product.mpr ⟨k _ h, mem_univ _⟩⟩
  targets x := a.targets x.1

end Contact

end Incidence

/-!
## Transfer of a witnessed failure on a fixed relation

The larger effective support is only a witness cover. No probability
is conditioned on a particular decoder choice or fault value.
-/

section Transfer

namespace Contact

variable {Ω X Y : Type} {s f : ℕ} (A : Contact X Y s f) (path : Ω → Finset X)

open scoped Classical in
noncomputable def reached [Fintype Y] (ω : Ω) : Finset Y :=
  univ.filter fun y => ∃ x ∈ path ω, A.toRel x y

open scoped Classical in
theorem sees [Fintype Y] {ω : Ω} {x : X} {y : Y} (hx : x ∈ path ω) (h : A.toRel x y) :
    y ∈ A.reached path ω := mem_filter.mpr ⟨mem_univ _, x, hx, h⟩

variable [Fintype X] [Fintype Y]

theorem transfer {ρ : X → ℝ} {q : ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hp : ∀ x, ρ x ≤ q ^ f / s)
    {S : Finset Y} {E : Ω → Prop} {b : ℝ} {eff : Ω → Finset Y}
    (sub : ∀ ω, eff ω ⊆ A.reached path ω)
    (h : Witnessed eff (fun _ => q) S E b) :
    Witnessed path ρ univ E b := by
  classical
  choose pool size src using A.sources
  let cut (y : Y) := (pool y).filter fun x => A.toRel x y
  have actual : ∀ ω y, y ∈ eff ω → ∃ x ∈ cut y, x ∈ path ω := by
    intro ω y hy
    obtain ⟨x, hx, rel⟩ := (mem_filter.mp (sub ω hy)).2
    exact ⟨x, mem_filter.mpr ⟨src y x rel, rel⟩, hx⟩
  have fan (x : X) : #{y | x ∈ cut y} ≤ f := by
    obtain ⟨targets, bound, fits⟩ := A.targets x
    refine (card_le_card ?_).trans bound
    exact fun y hy => fits y (mem_filter.mp (mem_filter.mp hy).2).2
  have cost (y : Y) : ∑ x ∈ cut y, ρ x ≤ q ^ f := by
    calc
      _ ≤ ∑ _x ∈ cut y, q ^ f / s := sum_le_sum fun x _ => hp x
      _ = (#(cut y) : ℝ) * (q ^ f / s) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ s * (q ^ f / s) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (card_filter_le _ _).trans (size y)
      _ ≤ q ^ f := by
        by_cases hs : s = 0
        · simp [hs, pow_nonneg hq]
        · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs)).le
  exact (Witnessed.ofSpread cut actual fan hρ hq hq1 cost h).mono
    (subset_univ _) (fun _ e => e) le_rfl

end Contact

end Transfer

/-!
## The pre-existing physical ledger as an influence relation

The original address map is injective. Removing its unused padding
cannot increase the 357-source or seventeen-destination bounds.
-/

section Base

open Memory.Extraction (Plan Reservation Beat Stamp)

variable {V W Ω : Type} [Fintype V] [DecidableEq V]

noncomputable def base (A : Plan V) (B : Reservation V) : Contact B.Event V 357 17 where
  toRel x y := B.place x ∈ A.sources y
  sources y := by
    refine ⟨(A.sources y).preimage B.place B.place.injective.injOn, ?_,
      fun x h => mem_preimage.mpr h⟩
    rw [← card_map (f := B.place)]
    exact (card_le_card (map_subset_iff_subset_preimage.mpr subset_rfl)).trans (A.size_sources y)
  targets x := ⟨_, A.fan (B.place x), fun y h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

def firstPath {X : Type} (path : Ω → Finset (X ⊕ W)) (ω : Ω) := (path ω).toLeft

theorem base_sub {s f : ℕ} (A : Plan V) (B : Reservation V) (C : Contact W V s f)
    (path : Ω → Finset (B.Event ⊕ W)) (labels : Ω → V → Beat → Stamp) (ω : Ω) :
    A.effective (B.path (firstPath path)) labels ω ⊆
      ((base A B).beside C).reached path ω := by
  intro v hv
  obtain ⟨l, hl, he⟩ := A.hit (B.path (firstPath path)) labels ω v hv
  obtain ⟨x, hx, rfl⟩ := mem_map.mp he
  exact Contact.sees _ path (x := .inl x) (by simpa [firstPath] using hx) hl

end Base

end LatticeSurgery.Seam.Parallel.Bell
