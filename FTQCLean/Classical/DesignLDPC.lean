/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ProjectivePlane
import Mathlib.InformationTheory.Hamming

/-!
# LDPC codes from designs

Use the blocks of a design as parity checks: the binary code `C(B)` consists of the words with
even weight on every block (`DesignLDPC.code`). If any two blocks share at most one point (a
**partial linear space**, equivalently a Tanner graph of girth at least `6`), the checks through a
point are **orthogonal** on it, which gives the classical bound of one-step majority-logic
decoding.

**Theorem** (`DesignLDPC.le_hammingNorm`). If every point lies on at least `r` blocks and two
blocks share at most one point, every nonzero word of `C(B)` has weight at least `r + 1`. For a
point `p` in the support, each of the `r` blocks through `p` must contain a second support point,
and these are distinct because the blocks meet only in `p`.

**Corollaries.**

* `2`-`(v, k, 1)` designs (Steiner systems) are partial linear spaces
  (`DesignLDPC.IsDesign.inter_le_one`).
* **Finite-geometry LDPC codes** (`DesignLDPC.projective_le_hammingNorm`): the code with the lines
  of `PG(2, q)` as checks has minimum distance at least `q + 2`.
* **Steiner triple systems** (`DesignLDPC.steiner_le_hammingNorm`): the code checked by the triples
  of an STS(`v`) has minimum distance at least `(v + 1) / 2`.

## References

* J. L. Massey, *Threshold Decoding*, MIT Press (1963).
* Y. Kou, S. Lin and M. P. C. Fossorier, *Low-density parity-check codes based on finite
  geometries: a rediscovery and new results*, IEEE Trans. Inf. Theory 47 (2001).
-/

open Finset

namespace DesignLDPC

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The binary code with the blocks of `B` as parity checks. -/
def code (B : Finset (Finset X)) : Set (X → ZMod 2) := {x | ∀ b ∈ B, ∑ i ∈ b, x i = 0}

/-- Two blocks share at most one point. -/
def IsPartialLinear (B : Finset (Finset X)) : Prop :=
  ∀ b ∈ B, ∀ b' ∈ B, ∀ p q : X, p ≠ q → p ∈ b → q ∈ b → p ∈ b' → q ∈ b' → b = b'

theorem eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

/-- **Orthogonal checks bound the distance:** in a partial linear space where every point is on at
least `r` blocks, every nonzero word of the code has weight at least `r + 1`. -/
theorem le_hammingNorm {B : Finset (Finset X)} (hB : IsPartialLinear B) {r : ℕ}
    (hr : ∀ p : X, r ≤ #(B.filter (p ∈ ·))) {x : X → ZMod 2} (hx : x ∈ code B) (hx0 : x ≠ 0) :
    r + 1 ≤ hammingNorm x := by
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  set S := univ.filter fun i => x i ≠ 0
  have hpS : p ∈ S := by simp [S, hp]
  -- every block through `p` contains a second support point
  have hsecond : ∀ b ∈ B.filter (p ∈ ·), ∃ q ∈ b, q ≠ p ∧ x q ≠ 0 := by
    intro b hb
    rw [mem_filter] at hb
    by_contra h
    push Not at h
    have hsum := hx b hb.1
    rw [← add_sum_erase _ _ hb.2, sum_eq_zero fun i hi => h i (mem_of_mem_erase hi)
      (ne_of_mem_erase hi), add_zero, eq_one_of_ne_zero hp] at hsum
    exact one_ne_zero hsum
  classical
  let f : Finset X → X := fun b => if h : ∃ q ∈ b, q ≠ p ∧ x q ≠ 0 then h.choose else p
  have hf : ∀ b ∈ B.filter (p ∈ ·), f b ∈ b ∧ f b ≠ p ∧ x (f b) ≠ 0 := by
    intro b hb
    have h := hsecond b hb
    simp only [f, h, dite_true]
    exact h.choose_spec
  have hinj : Set.InjOn f (B.filter (p ∈ ·) : Set (Finset X)) := by
    intro b hb b' hb' heq
    have h1 := hf b hb
    have h2 := hf b' hb'
    rw [coe_filter] at hb hb'
    exact hB b hb.1 b' hb'.1 p (f b) (Ne.symm h1.2.1) hb.2 h1.1 hb'.2 (heq ▸ h2.1)
  have hmaps : ∀ b ∈ B.filter (p ∈ ·), f b ∈ S.erase p := fun b hb => by
    have h := hf b hb
    exact mem_erase.2 ⟨h.2.1, by simp [S, h.2.2]⟩
  have hcard := card_le_card_of_injOn f hmaps hinj
  rw [card_erase_of_mem hpS] at hcard
  have hS : #S = hammingNorm x := rfl
  have := hr p
  have h1 : 1 ≤ #S := card_pos.2 ⟨p, hpS⟩
  omega

omit [Fintype X] in
/-- **Steiner systems are partial linear spaces.** -/
theorem IsDesign.inter_le_one {k : ℕ} {B : Finset (Finset X)} (hD : Designs.IsDesign 2 k 1 B) :
    IsPartialLinear B := by
  intro b hb b' hb' p q hpq hp hq hp' hq'
  have h := hD.count {p, q} (card_pair hpq)
  have hb1 : b ∈ B.filter ({p, q} ⊆ ·) := mem_filter.2 ⟨hb, by
    rw [insert_subset_iff, singleton_subset_iff]; exact ⟨hp, hq⟩⟩
  have hb2 : b' ∈ B.filter ({p, q} ⊆ ·) := mem_filter.2 ⟨hb', by
    rw [insert_subset_iff, singleton_subset_iff]; exact ⟨hp', hq'⟩⟩
  exact card_le_one.1 h.le b hb1 b' hb2

/-- In a `2`-`(v, k, 1)` design with `k ≥ 2`, every point lies on `(v - 1) / (k - 1)` blocks. -/
theorem IsDesign.rep_eq {k : ℕ} {B : Finset (Finset X)} (hD : Designs.IsDesign 2 k 1 B)
    (hk : 2 ≤ k) (p : X) : #(B.filter (p ∈ ·)) = (Fintype.card X - 1) / (k - 1) := by
  have h := hD.rep_mul p
  rw [one_mul] at h
  rw [← h, Nat.mul_div_cancel _ (by omega)]

/-- **Finite-geometry LDPC codes:** the code checked by the lines of `PG(2, q)` has minimum
distance at least `q + 2`. -/
theorem projective_le_hammingNorm {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {x : ProjectivePlane.Pt F → ZMod 2} (hx : x ∈ code (ProjectivePlane.lines F)) (hx0 : x ≠ 0) :
    Fintype.card F + 2 ≤ hammingNorm x := by
  have hD := ProjectivePlane.isDesign (F := F)
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  refine le_hammingNorm (IsDesign.inter_le_one hD) (r := Fintype.card F + 1) (fun p => ?_) hx hx0
  rw [IsDesign.rep_eq hD (by omega), ProjectivePlane.card_pt, Nat.add_sub_cancel,
    Nat.add_sub_cancel, show Fintype.card F ^ 2 + Fintype.card F =
      (Fintype.card F + 1) * Fintype.card F by ring, Nat.mul_div_cancel _ (by omega)]

/-- **Steiner triple system codes:** the code checked by the triples of an STS(`v`) has minimum
distance at least `(v + 1) / 2`. -/
theorem steiner_le_hammingNorm {B : Finset (Finset X)} (hD : Designs.IsDesign 2 3 1 B)
    {x : X → ZMod 2} (hx : x ∈ code B) (hx0 : x ≠ 0) :
    (Fintype.card X + 1) / 2 ≤ hammingNorm x := by
  have := le_hammingNorm (IsDesign.inter_le_one hD) (r := (Fintype.card X - 1) / 2)
    (fun p => (IsDesign.rep_eq hD (by norm_num) p).ge) hx hx0
  omega

end DesignLDPC
