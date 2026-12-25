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

**Majority-logic decoding** (`DesignLDPC.decode_add`). Flipping each bit for which more than half
of its checks fail corrects every error of weight at most `r / 2`, in one step; for `PG(2, q)`
that is `(q + 1) / 2` errors (`DesignLDPC.projective_decode`).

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

/-! ### One-step majority-logic decoding -/

/-- The number of checks through `p` violated by `y`. -/
def failed (B : Finset (Finset X)) (y : X → ZMod 2) (p : X) : ℕ :=
  #((B.filter (p ∈ ·)).filter fun b => ∑ i ∈ b, y i ≠ 0)

/-- **One-step majority-logic decoding:** flip every bit for which more than half of its checks
fail. -/
def decode (B : Finset (Finset X)) (y : X → ZMod 2) : X → ZMod 2 := fun p =>
  if #(B.filter (p ∈ ·)) < 2 * failed B y p then y p + 1 else y p

omit [Fintype X] in
/-- Through a point `p`, at most `|E \ {p}|` blocks meet `E \ {p}`. -/
theorem card_filter_meet_le {B : Finset (Finset X)} (hB : IsPartialLinear B) (p : X)
    (E : Finset X) :
    #((B.filter (p ∈ ·)).filter fun b => ∃ q ∈ b, q ≠ p ∧ q ∈ E) ≤ #(E.erase p) := by
  classical
  let f : Finset X → X := fun b => if h : ∃ q ∈ b, q ≠ p ∧ q ∈ E then h.choose else p
  have hf : ∀ b ∈ (B.filter (p ∈ ·)).filter fun b => ∃ q ∈ b, q ≠ p ∧ q ∈ E,
      f b ∈ b ∧ f b ≠ p ∧ f b ∈ E := by
    intro b hb
    have h := (mem_filter.1 hb).2
    simp only [f, h, dite_true]
    exact h.choose_spec
  refine card_le_card_of_injOn f (fun b hb => ?_) fun b hb b' hb' heq => ?_
  · have h := hf b hb
    exact mem_erase.2 ⟨h.2.1, h.2.2⟩
  · have h1 := hf b hb
    have h2 := hf b' hb'
    simp only [coe_filter, mem_filter] at hb hb'
    exact hB b hb.1.1 b' hb'.1.1 p (f b) (Ne.symm h1.2.1) hb.1.2 h1.1 hb'.1.2 (heq ▸ h2.1)

/-- **One-step majority-logic decoding corrects `⌊r/2⌋` errors** when the checks through each
point are orthogonal on it: if `c ∈ C(B)` and the error `e` has `2 wt(e) ≤ r_p` for every point,
then `decode (c + e) = c`. An erroneous bit fails all but at most `wt(e) - 1` of its `r_p` checks;
a correct bit fails at most `wt(e)` of them. -/
theorem decode_add {B : Finset (Finset X)} (hB : IsPartialLinear B) {c e : X → ZMod 2}
    (hc : c ∈ code B) (he : ∀ p, 2 * hammingNorm e ≤ #(B.filter (p ∈ ·))) :
    decode B (c + e) = c := by
  set E := univ.filter fun i => e i ≠ 0
  have hE : #E = hammingNorm e := rfl
  have hsyn : ∀ b ∈ B, ∑ i ∈ b, (c + e) i = ∑ i ∈ b, e i := fun b hb => by
    simp only [Pi.add_apply, sum_add_distrib, hc b hb, zero_add]
  funext p
  have hfail : failed B (c + e) p = #((B.filter (p ∈ ·)).filter fun b => ∑ i ∈ b, e i ≠ 0) := by
    unfold failed
    congr 1
    refine filter_congr fun b hb => ?_
    rw [hsyn b (mem_filter.1 hb).1]
  have hm := card_filter_meet_le hB p E
  have hp' := he p
  by_cases hp : e p = 0
  · -- a correct bit: every failing check meets `E \ {p}`
    have hsub : ((B.filter (p ∈ ·)).filter fun b => ∑ i ∈ b, e i ≠ 0) ⊆
        (B.filter (p ∈ ·)).filter fun b => ∃ q ∈ b, q ≠ p ∧ q ∈ E := by
      intro b hb
      rw [mem_filter] at hb ⊢
      refine ⟨hb.1, ?_⟩
      obtain ⟨q, hq, hq0⟩ := exists_ne_zero_of_sum_ne_zero hb.2
      exact ⟨q, hq, fun h => hq0 (h ▸ hp), by simp [E, hq0]⟩
    have h1 := card_le_card hsub
    have h2 : #(E.erase p) ≤ #E := card_erase_le
    have hdec : ¬ #(B.filter (p ∈ ·)) < 2 * failed B (c + e) p := by omega
    simp only [decode, hdec, ite_false, Pi.add_apply, hp, add_zero]
  · -- an erroneous bit: every satisfied check meets `E \ {p}`
    have hpE : p ∈ E := by simp [E, hp]
    have hsub : ((B.filter (p ∈ ·)).filter fun b => ¬ ∑ i ∈ b, e i ≠ 0) ⊆
        (B.filter (p ∈ ·)).filter fun b => ∃ q ∈ b, q ≠ p ∧ q ∈ E := by
      intro b hb
      rw [mem_filter] at hb ⊢
      refine ⟨hb.1, ?_⟩
      have hsum : ∑ i ∈ b, e i = 0 := by simpa using hb.2
      by_contra h
      push Not at h
      rw [← add_sum_erase _ _ (mem_filter.1 hb.1).2, sum_eq_zero fun i hi => by
        by_contra hi0
        exact h i (mem_of_mem_erase hi) (ne_of_mem_erase hi) (by simp [E, hi0]),
        add_zero] at hsum
      exact hp hsum
    have h1 := card_le_card hsub
    have hsplit := card_filter_add_card_filter_not (s := B.filter (p ∈ ·))
      fun b => ∑ i ∈ b, e i ≠ 0
    rw [card_erase_of_mem hpE] at hm
    have hE1 : 1 ≤ #E := card_pos.2 ⟨p, hpE⟩
    have hdec : #(B.filter (p ∈ ·)) < 2 * failed B (c + e) p := by omega
    simp only [decode, hdec, ite_true, Pi.add_apply, DesignLDPC.eq_one_of_ne_zero hp, add_assoc,
      show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]

/-- **Finite-geometry LDPC codes are one-step majority-logic decodable:** the `PG(2, q)` code
corrects every error of weight at most `(q + 1) / 2`. -/
theorem projective_decode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {c e : ProjectivePlane.Pt F → ZMod 2} (hc : c ∈ code (ProjectivePlane.lines F))
    (he : 2 * hammingNorm e ≤ Fintype.card F + 1) :
    decode (ProjectivePlane.lines F) (c + e) = c := by
  have hD := ProjectivePlane.isDesign (F := F)
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  refine decode_add (IsDesign.inter_le_one hD) hc fun p => ?_
  rw [IsDesign.rep_eq hD (by omega), ProjectivePlane.card_pt, Nat.add_sub_cancel,
    Nat.add_sub_cancel, show Fintype.card F ^ 2 + Fintype.card F =
      (Fintype.card F + 1) * Fintype.card F by ring, Nat.mul_div_cancel _ (by omega)]
  exact he

end DesignLDPC
