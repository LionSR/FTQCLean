/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real


/-!
# Ruzsa's Freiman-type theorem in `𝔽₂`-vector spaces

If a finite set `A` in a vector space over `𝔽₂` has doubling `K = |A + A|/|A|`, then `A` spans a
subspace of size at most `2^{K⁴} K |A|`: sets of small doubling are dense in a subspace.

Proof (Ruzsa): Plünnecke gives `|4A| ≤ K⁴|A|`, so the covering lemma yields `X ⊆ 3A` with
`|X| ≤ K⁴` and `3A ⊆ X + 2A` (in characteristic two `A - A = A + A`). Then `span X + 2A` is
stable under adding elements of `A`, hence contains `span A`, and `|span X| ≤ 2^{|X|}`.

## Main results

* `FreimanRuzsaF2.card_span_le`: `|span A| ≤ 2^m |A + A|` for some `m ≤ K⁴`.
* `FreimanRuzsaF2.card_span_le_rpow`: `|span A| ≤ 2^{K⁴} K |A|`.
-/

open Finset Module
open scoped Pointwise

namespace FreimanRuzsaF2

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

lemma neg_eq (v : V) : -v = v := by
  rw [← neg_one_smul (ZMod 2) v, show (-1 : ZMod 2) = 1 from rfl, one_smul]

lemma add_self (v : V) : v + v = 0 := by
  nth_rewrite 1 [← neg_eq v]; exact neg_add_cancel v

variable [DecidableEq V]

lemma sub_eq (B C : Finset V) : B - C = B + C := by
  have h : -C = C := by ext z; simp only [mem_neg', neg_eq]
  rw [sub_eq_add_neg, h]

omit [DecidableEq V] in
lemma smul_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  match c with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

omit [Module (ZMod 2) V] in
/-- Plünnecke: `|4A| ≤ K⁴ |A|` with `K = |A + A|/|A|`. -/
lemma card_four_le {A : Finset V} (hA : A.Nonempty) :
    (#(A + A + A + A) : ℝ) ≤ (#(A + A) / #A : ℝ) ^ 4 * #A := by
  have h := pluennecke_ruzsa_inequality_nsmul_add hA A 4
  have e : 4 • A = A + A + A + A := by
    simp only [succ_nsmul, zero_nsmul, zero_add]
  rw [e] at h
  have := (NNRat.cast_le (K := ℝ)).mpr h
  simpa using this

/-- **Ruzsa's theorem in `𝔽₂`-vector spaces**: if `|A + A| ≤ K|A|` then the span of `A` has size
at most `2^m |A + A|` for some `m ≤ K⁴`. -/
theorem card_span_le [Finite V] {A : Finset V} (hA : A.Nonempty) :
    ∃ m : ℕ, (m : ℝ) ≤ (#(A + A) / #A : ℝ) ^ 4 ∧
      Nat.card (Submodule.span (ZMod 2) (A : Set V)) ≤ 2 ^ m * #(A + A) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Fintype.ofFinite V
  set K : ℝ := #(A + A) / #A
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  -- covering `3A ⊆ X + 2A`
  have hcov : #(A + A + A + A) ≤ K ^ 4 * #A := card_four_le hA
  obtain ⟨X, -, hX, hcovX⟩ := ruzsa_covering_add hA hcov
  rw [sub_eq] at hcovX
  set H := Submodule.span (ZMod 2) (X : Set V)
  set T : Set V := {v | ∃ h ∈ H, ∃ s ∈ A + A, v = h + s}
  have hstep : ∀ a ∈ A, ∀ y ∈ T, a + y ∈ T := by
    rintro a ha y ⟨h, hh, s, hs, rfl⟩
    have h3 : a + s ∈ A + A + A := by
      rw [add_comm a s]; exact add_mem_add hs ha
    obtain ⟨x, hx, s', hs', e⟩ := mem_add.mp (hcovX h3)
    refine ⟨h + x, H.add_mem hh (Submodule.subset_span hx), s', hs', ?_⟩
    rw [add_assoc h x s', e]; abel
  have hspan : ∀ v ∈ Submodule.span (ZMod 2) (A : Set V), ∀ y ∈ T, v + y ∈ T := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem a ha => exact hstep a ha
    | zero => intro y hy; rwa [zero_add]
    | add x y _ _ hx hy => intro z hz; rw [add_assoc]; exact hx _ (hy z hz)
    | smul c x _ hx =>
      intro y hy
      rcases smul_cases c with rfl | rfl
      · rwa [zero_smul, zero_add]
      · rw [one_smul]; exact hx y hy
  obtain ⟨a, ha⟩ := hA
  have h0T : (0 : V) ∈ T := ⟨0, H.zero_mem, a + a, add_mem_add ha ha, by rw [add_self, add_zero]⟩
  have hsub : ((Submodule.span (ZMod 2) (A : Set V) : Set V).toFinset) ⊆
      (H : Set V).toFinset + (A + A) := by
    intro v hv
    rw [Set.mem_toFinset] at hv
    obtain ⟨h, hh, s, hs, e⟩ := (add_zero v) ▸ hspan v hv 0 h0T
    rw [e]; exact add_mem_add (Set.mem_toFinset.mpr hh) hs
  refine ⟨#X, hX, ?_⟩
  calc Nat.card (Submodule.span (ZMod 2) (A : Set V))
      = #((Submodule.span (ZMod 2) (A : Set V) : Set V).toFinset) := by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
    _ ≤ #((H : Set V).toFinset + (A + A)) := card_le_card hsub
    _ ≤ #((H : Set V).toFinset) * #(A + A) := card_add_le
    _ ≤ 2 ^ #X * #(A + A) := by
        refine Nat.mul_le_mul_right _ ?_
        rw [Set.toFinset_card]
        have hc : Fintype.card H = 2 ^ finrank (ZMod 2) H := by
          rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := H), ZMod.card]
        have hr : finrank (ZMod 2) H ≤ #X := finrank_span_finset_le_card X
        calc Fintype.card ↑(H : Set V) = Fintype.card H := rfl
          _ = 2 ^ finrank (ZMod 2) H := hc
          _ ≤ 2 ^ #X := Nat.pow_le_pow_right (by norm_num) hr

/-- Real form: `|span A| ≤ 2^{K⁴} K |A|` where `K = |A + A|/|A|`. -/
theorem card_span_le_rpow [Finite V] {A : Finset V} (hA : A.Nonempty) :
    (Nat.card (Submodule.span (ZMod 2) (A : Set V)) : ℝ) ≤
      (2 : ℝ) ^ ((#(A + A) / #A : ℝ) ^ 4) * (#(A + A) / #A : ℝ) * #A := by
  obtain ⟨m, hm, h⟩ := card_span_le hA
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have e : (#(A + A) / #A : ℝ) * #A = #(A + A) := by field_simp
  rw [mul_assoc, e]
  calc (Nat.card (Submodule.span (ZMod 2) (A : Set V)) : ℝ) ≤ (2 ^ m * #(A + A) : ℕ) := by
        exact_mod_cast h
    _ = (2 : ℝ) ^ (m : ℝ) * #(A + A) := by push_cast; rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ((#(A + A) / #A : ℝ) ^ 4) * #(A + A) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hm)
          (Nat.cast_nonneg _)

end FreimanRuzsaF2
