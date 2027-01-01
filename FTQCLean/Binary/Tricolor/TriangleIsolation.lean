/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.DiagonalTriples
import FTQCLean.Binary.Tricolor.Entropy
import FTQCLean.Binary.SplitHash
import FTQCLean.ForMathlib.Combinatorics.HashIsolation

/-!
# Isolating triangles inside a pair of hash fibers

An alternative proof of the counting step behind Fox–Lovász,
Lemma 5 (arXiv:1606.01230), in characteristic two. Work with
two hash outputs, one on each summand. After fixing both outputs
we only need the suffix bits for the tri-colored bound. There
are no auxiliary general-position assumptions on the points.
-/

open Finset Real

namespace F2.Triangles

variable {I ρ D T : Type*}

/-- All edges using index `i` in at least one arm. -/
def touch [DecidableEq I] (E : Finset (Edge I)) (i : I) : Finset (Edge I) :=
  E.filter fun e => i = e.1 ∨ i = e.2.1 ∨ i = e.2.2

private def near [DecidableEq I] (E : Finset (Edge I)) (e : Edge I) :=
  (touch E e.1 ∪ touch E e.2.1 ∪ touch E e.2.2).erase e

private def label [Fintype T] (s : D ⊕ T ≃ ρ) (x y : I → ρ → F2)
    (A : T → D → F2) (e : Edge I) :=
  (SplitHash.hash s A (x e.1), SplitHash.hash s A (y e.2.1))

variable [Fintype ρ] {x y z : I → ρ → F2} {S : Finset I}

private theorem related [DecidableEq I] {p q : Edge I}
    (hq : q ∈ edges x y z S) (hne : q ≠ p)
    (hh : p.1 = q.1 ∨ p.2.1 = q.2.1 ∨ p.2.2 = q.2.2) :
    q ∈ near (edges x y z S) p := by
  apply mem_erase.mpr
  refine ⟨hne, ?_⟩
  rcases hh with h | h | h
  · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hq, .inl h⟩))))
  · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hq, .inr (.inl h)⟩))))
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨hq, .inr (.inr h)⟩))

private theorem residual [DecidableEq I] [Fintype T] (s : D ⊕ T ≃ ρ) (A : T → D → F2)
    {P : Finset (Edge I)} (hs : P ⊆ edges x y z S)
    (hi : ∀ p ∈ P, ∀ q ∈ near (edges x y z S) p, label s x y A p ≠ label s x y A q)
    {c : (D → F2) × (D → F2)} (hc : ∀ p ∈ P, label s x y A p = c) :
    Tricolor (fun p : P => SplitHash.tail s (x p.val.1))
      (fun p => SplitHash.tail s (y p.val.2.1))
      (fun p => SplitHash.tail s (z p.val.2.2)) := by
  intro p q r
  have hp := mem.mp (hs p.property)
  have hq := mem.mp (hs q.property)
  have hr := mem.mp (hs r.property)
  rw [← SplitHash.tail_add]
  constructor
  · intro he
    let e : Edge I := (p.val.1, q.val.2.1, r.val.2.2)
    have hl : label s x y A e = c := Prod.ext
      (show SplitHash.hash s A (x p.val.1) = c.1 from congrArg Prod.fst (hc p.val p.property))
      (show SplitHash.hash s A (y q.val.2.1) = c.2 from congrArg Prod.snd (hc q.val q.property))
    have hh := hl.trans (hc _ r.property).symm
    have hm : e ∈ edges x y z S := by
      refine mem.mpr ⟨hp.1, hq.2.1, hr.2.2.1, SplitHash.joint s (A := A) ?_ he⟩
      rw [SplitHash.hash_add, show e.2.2 = r.val.2.2 from rfl, ← hr.2.2.2, SplitHash.hash_add]
      exact congrArg (fun a => a.1 + a.2) hh
    have hu (v : P) (hv : v.val.1 = e.1 ∨ v.val.2.1 = e.2.1 ∨ v.val.2.2 = e.2.2) :
        v.val = e := by
      by_contra hn
      exact hi _ v.property _ (related hm (Ne.symm hn) hv)
        ((hc _ v.property).trans hl.symm)
    have h₁ := hu p (.inl rfl)
    exact ⟨Subtype.ext (h₁.trans (hu q (.inr (.inl rfl))).symm),
      Subtype.ext (h₁.trans (hu r (.inr (.inr rfl))).symm)⟩
  rintro ⟨rfl, rfl⟩
  rw [hp.2.2.2]

private theorem isolate [DecidableEq I] [Fintype D] [DecidableEq D] [Fintype T]
    (h : Triangles x y z) (s : D ⊕ T ≃ ρ)
    (hd : ∀ i ∈ S, 6 * #(touch (edges x y z S) i) ≤ Fintype.card (D → F2)) :
    ∃ (A : T → D → F2) (P : Finset (Edge I)), P ⊆ edges x y z S ∧
      #(edges x y z S) ≤ 2 * #P ∧
      ∀ p ∈ P, ∀ q ∈ near (edges x y z S) p, label s x y A p ≠ label s x y A q := by
  classical
  let E := edges x y z S
  refine isolate_half E (near E) (label s x y) (M := Fintype.card (D → F2))
    Fintype.card_pos ?_ ?_
  · intro e he
    obtain ⟨ha, hb, hc, _⟩ := mem.mp he
    have hh : #(near E e) ≤ #(touch E e.1) + #(touch E e.2.1) + #(touch E e.2.2) :=
      card_erase_le.trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    have := hd _ ha
    have := hd _ hb
    have := hd _ hc
    unfold E at hh ⊢
    omega
  intro p hp q hq
  obtain ⟨hne, hh⟩ := mem_erase.mp hq
  have hq' : q ∈ E := by
    rcases mem_union.mp hh with hh | hh
    · rcases mem_union.mp hh with hh | hh <;> exact (mem_filter.mp hh).1
    exact (mem_filter.mp hh).1
  by_cases he : p.1 = q.1
  · have hy : y p.2.1 ≠ y q.2.1 := by
      intro hh
      apply hne
      exact Prod.ext he.symm (Prod.ext (h.right hh.symm) (h.output (by
        rw [← (mem.mp hp).2.2.2, ← (mem.mp hq').2.2.2, he, hh])))
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (SplitHash.collision s hy)
    exact fun A ha => mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd (mem_filter.mp ha).2⟩
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (SplitHash.collision s (h.left.ne he))
  exact fun A ha => mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst (mem_filter.mp ha).2⟩

/-- A degree bound permits a cut of `d` coordinates, leaving
a tri-colored matching in the remaining dimension for each
of the `2^(2d)` pairs of hash values. -/
theorem cut [DecidableEq I] (h : Triangles x y z) {d : ℕ} (hd : d ≤ Fintype.card ρ)
    (hi : ∀ i ∈ S, 6 * #(touch (edges x y z S) i) ≤ 2 ^ d) :
    (#(edges x y z S) : ℝ) ≤ 2 * ((2 : ℝ) ^ d) ^ 2 *
      exp (((Fintype.card ρ - d : ℕ) : ℝ) * Tricolor.rate) := by
  let D := Fin d
  let T := Fin (Fintype.card ρ - d)
  let s : D ⊕ T ≃ ρ := Fintype.equivOfCardEq (by simp [D, T, Nat.add_sub_of_le hd])
  have hc : Fintype.card (D → F2) = 2 ^ d := by simp [D, F2, ZMod.card]
  obtain ⟨A, P, hs, hh, hp⟩ := h.isolate s (S := S) (by simpa only [hc])
  obtain ⟨c, hf⟩ := large_fiber P (label s x y A)
  let Q := P.filter fun p => label s x y A p = c
  have hq := residual s A ((filter_subset _ P).trans hs)
    (fun p he => hp p (mem_filter.mp he).1)
    (c := c) (fun p he => (mem_filter.mp he).2)
  have he := hq.card_bound
  rw [Fintype.card_coe, show Fintype.card T = _ from Fintype.card_fin _] at he
  rw [Fintype.card_prod, hc, ← sq] at hf
  have h₁ : (#(edges x y z S) : ℝ) ≤ 2 * ((2 : ℝ) ^ d) ^ 2 * #Q := by
    exact_mod_cast (show #(edges x y z S) ≤ 2 * (2 ^ d) ^ 2 * #Q by
      rw [mul_assoc]
      exact hh.trans (Nat.mul_le_mul_left _ hf))
  exact h₁.trans (mul_le_mul_of_nonneg_left he (by positivity))

end F2.Triangles
