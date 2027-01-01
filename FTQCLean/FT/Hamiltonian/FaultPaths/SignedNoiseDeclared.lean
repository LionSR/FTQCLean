/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.SignedNoiseBoolean

/-!
# Bad boxes with declared boxes and non-adjacent children

The boxes of `SignedNoise.IsBad` are bad if they contain two bad boxes of the level before. For
noise with a random part that is large at a few places (forced faults,
`FTQCLean.FT.Hamiltonian.FaultPaths.ForcedAmplitudes`), some boxes are **declared** bad in advance,
for example because the forced faults alone make them bad, and the two bad children must **not be
adjacent**, so that they depend on independent parts of the random noise.

The declared boxes are data, `D k b`. The event `Bad D k b Φ` holds if `b` is declared, or if two
children of `b` that are not adjacent are bad. Its indicator has an expansion in the fault path `Φ`
whose weight `weight D k b` is `1` for declared boxes, and otherwise a sum over the sets `T` of
children that contain two non-adjacent ones of `2 ^ #T` times the product of the weights of the
children in `T` (`SignedNoise.expands_monotone`).

## Main definitions

* `SignedNoise.Declared.Bad`: the bad boxes, with declared boxes and non-adjacent children.
* `SignedNoise.Declared.weight`: the weights of their expansions.

## Main statements

* `SignedNoise.Declared.expands_bad`: **the indicator of `Bad D k b` has an expansion of weight
  `weight D k b` in the locations of `b`.**
* `SignedNoise.Declared.bad_mono`: more faults and more declared boxes give more bad boxes.
-/

open Finset

namespace SignedNoise

namespace Declared

variable {Loc β : Type*}

/-- Two different children in `U` that are not adjacent. -/
def NonAdjPair (adj : β → β → Prop) (U : Finset β) : Prop :=
  ∃ c ∈ U, ∃ c' ∈ U, c ≠ c' ∧ ¬ adj c c'

instance [DecidableEq β] (adj : β → β → Prop) [DecidableRel adj] :
    DecidablePred (NonAdjPair adj) := fun U => by unfold NonAdjPair; infer_instance

theorem NonAdjPair.mono {adj : β → β → Prop} {U V : Finset β} (h : U ⊆ V) :
    NonAdjPair adj U → NonAdjPair adj V := fun ⟨c, hc, c', hc', h1, h2⟩ =>
  ⟨c, h hc, c', h hc', h1, h2⟩

variable (cell : Loc → β) (kids : β → Finset β) (adj : ℕ → β → β → Prop) (D : ℕ → β → Prop)

/-- **Bad boxes with declared boxes**: a box of level `0` is bad if it is declared or has a faulty
location; a box of level `k + 1` if it is declared or has two bad children that are not
adjacent. -/
def Bad : ℕ → β → Finset Loc → Prop
  | 0, b, Φ => D 0 b ∨ ∃ l ∈ Φ, cell l = b
  | k + 1, b, Φ => D (k + 1) b ∨ ∃ c ∈ kids b, ∃ c' ∈ kids b, c ≠ c' ∧ ¬ adj k c c' ∧
      Bad k c Φ ∧ Bad k c' Φ

/-- The locations of the box `b` of level `k`. -/
def region : ℕ → β → Set Loc
  | 0, b => {l | cell l = b}
  | k + 1, b => {l | ∃ c ∈ kids b, l ∈ region k c}

variable [DecidableEq β] [∀ k b, Decidable (D k b)] [∀ k, DecidableRel (adj k)]

/-- **The weights of the expansions**: `1` for a declared box; `(1 + p) ^ n - 1` for a box of
level `0` with at most `n` locations; and for a box of a higher level the sum over the sets `T` of
its children that contain two non-adjacent ones of `2 ^ #T ∏_{c ∈ T} weight c`. -/
noncomputable def weight (p : ℝ) (n : ℕ) : ℕ → β → ℝ
  | 0, b => if D 0 b then 1 else (1 + p) ^ n - 1
  | k + 1, b => if D (k + 1) b then 1 else
      ∑ T ∈ (kids b).powerset with NonAdjPair (adj k) T, 2 ^ #T * ∏ c ∈ T, weight p n k c

variable {cell kids adj D}

theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (n : ℕ) : ∀ k b, 0 ≤ weight kids adj D p n k b
  | 0, b => by
    unfold weight
    split_ifs
    · exact zero_le_one
    · exact sub_nonneg.2 (one_le_pow₀ (by linarith))
  | k + 1, b => by
    unfold weight
    split_ifs
    · exact zero_le_one
    · exact sum_nonneg fun T _ => mul_nonneg (by positivity)
        (prod_nonneg fun c _ => weight_nonneg hp n k c)

omit [DecidableEq β] [∀ k b, Decidable (D k b)] [∀ k, DecidableRel (adj k)] in
/-- More faults give more bad boxes. -/
theorem bad_mono_faults {Φ Ψ : Finset Loc} (h : Φ ⊆ Ψ) :
    ∀ k b, Bad cell kids adj D k b Φ → Bad cell kids adj D k b Ψ
  | 0, _, h0 => h0.imp id fun ⟨l, hl, e⟩ => ⟨l, h hl, e⟩
  | k + 1, _, h1 => h1.imp id fun ⟨c, hc, c', hc', hne, hadj, e, e'⟩ =>
      ⟨c, hc, c', hc', hne, hadj, bad_mono_faults h k c e, bad_mono_faults h k c' e'⟩

omit [DecidableEq β] [∀ k b, Decidable (D k b)] [∀ k, DecidableRel (adj k)] in
/-- More declared boxes give more bad boxes. -/
theorem bad_mono_declared {D' : ℕ → β → Prop} (hD : ∀ k b, D k b → D' k b) {Φ : Finset Loc} :
    ∀ k b, Bad cell kids adj D k b Φ → Bad cell kids adj D' k b Φ
  | 0, b, h0 => h0.imp (hD 0 b) id
  | k + 1, b, h1 => h1.imp (hD (k + 1) b) fun ⟨c, hc, c', hc', hne, hadj, e, e'⟩ =>
      ⟨c, hc, c', hc', hne, hadj, bad_mono_declared hD k c e, bad_mono_declared hD k c' e'⟩

/-- **The expansion of a bad box.** Let a box of level `0` have at most `n` locations, and let
the children of a box have pairwise disjoint regions. Then the indicator of `Bad D k b` has an
expansion of weight `weight D p n k b` in the locations of `b`. -/
theorem expands_bad {p : ℝ} (hp : 0 ≤ p) {n : ℕ}
    (hcell : ∀ b, ∃ B : Finset Loc, #B ≤ n ∧ ∀ l, cell l = b → l ∈ B)
    (hkids : ∀ k b, ∀ c ∈ kids b, ∀ c' ∈ kids b, c ≠ c' →
      Disjoint (region cell kids k c) (region cell kids k c')) :
    ∀ k b, Expands p (region cell kids k b) (fun Φ => ind (Bad cell kids adj D k b Φ))
      (weight kids adj D p n k b) := by
  classical
  intro k
  induction k with
  | zero =>
    intro b
    by_cases hD : D 0 b
    · -- a declared box is always bad
      have h1 : ∀ Φ : Finset Loc, ind (Bad cell kids adj D 0 b Φ) = 1 := fun Φ =>
        ind_true (Or.inl hD)
      refine ((expands_one (p := p)).congr fun Φ => h1 Φ).mono (Set.empty_subset _) ?_
      simp only [weight, hD, ite_true, le_refl]
    · obtain ⟨B, hB, hB'⟩ := hcell b
      have h1 := (expands_one_two (P := fun l Φ => l ∈ Φ) (R := fun l => {l}) hp hp
        (B.filter fun l => cell l = b) (fun l _ => expands_mem l)
        fun l _ l' _ h => by simpa using h).1
      refine (h1.congr fun Φ => ind_congr ?_).mono ?_ ?_
      · constructor
        · rintro (h | ⟨l, hl, h2⟩)
          · exact absurd h hD
          · exact ⟨l, mem_filter.2 ⟨hB' l h2, h2⟩, hl⟩
        · rintro ⟨l, hl, h2⟩
          exact Or.inr ⟨l, h2, (mem_filter.1 hl).2⟩
      · rintro l ⟨l', hl', rfl⟩
        exact (mem_filter.1 hl').2
      · simp only [weight, hD, ite_false]
        have h5 : (1 + p) ^ #(B.filter fun l => cell l = b) ≤ (1 + p) ^ n :=
          pow_le_pow_right₀ (by linarith) ((card_filter_le _ _).trans hB)
        linarith
  | succ k ih =>
    intro b
    by_cases hD : D (k + 1) b
    · have h1 : ∀ Φ : Finset Loc, ind (Bad cell kids adj D (k + 1) b Φ) = 1 := fun Φ =>
        ind_true (Or.inl hD)
      refine ((expands_one (p := p)).congr fun Φ => h1 Φ).mono (Set.empty_subset _) ?_
      simp only [weight, hD, ite_true, le_refl]
    · have h1 := expands_monotone (P := fun c Φ => Bad cell kids adj D k c Φ)
        (R := fun c => region cell kids k c) hp (kids b) (fun c _ => ih c)
        (fun c _ => weight_nonneg hp n k c) (hkids k b) (NonAdjPair (adj k))
        (fun U V h => NonAdjPair.mono h)
      refine (h1.congr fun Φ => ind_congr ?_).mono (Set.Subset.refl _) ?_
      · constructor
        · rintro (h | ⟨c, hc, c', hc', hne, hadj, e, e'⟩)
          · exact absurd h hD
          · exact ⟨c, mem_filter.2 ⟨hc, e⟩, c', mem_filter.2 ⟨hc', e'⟩, hne, hadj⟩
        · rintro ⟨c, hc, c', hc', hne, hadj⟩
          exact Or.inr ⟨c, (mem_filter.1 hc).1, c', (mem_filter.1 hc').1, hne, hadj,
            (mem_filter.1 hc).2, (mem_filter.1 hc').2⟩
      · simp only [weight, hD, ite_false, le_refl]

omit [DecidableEq β] [∀ k b, Decidable (D k b)] [∀ k, DecidableRel (adj k)] in
/-- **Faults inside declared boxes do not matter.** Let `box k l` be the box of level `k` that
contains `l`, and let every location of `G` in the box `b` of level `k` lie in a box declared at
some level `j ≤ k`. Then `b` is bad with the faults `Φ ∪ G` if and only if it is bad with `Φ`. -/
theorem bad_union_iff [DecidableEq Loc] {box : ℕ → Loc → β} (hbox0 : ∀ l, box 0 l = cell l)
    (hup : ∀ k b c l, c ∈ kids b → box k l = c → box (k + 1) l = b)
    {Φ G : Finset Loc} :
    ∀ k b, (∀ l ∈ G, box k l = b → ∃ j ≤ k, D j (box j l)) →
      (Bad cell kids adj D k b (Φ ∪ G) ↔ Bad cell kids adj D k b Φ)
  | 0, b, hG => by
    simp only [Bad]
    constructor
    · rintro (h | ⟨l, hl, e⟩)
      · exact Or.inl h
      · rcases mem_union.1 hl with hl | hl
        · exact Or.inr ⟨l, hl, e⟩
        · obtain ⟨j, hj, hD⟩ := hG l hl (by rw [hbox0, e])
          obtain rfl : j = 0 := by omega
          rw [hbox0, e] at hD
          exact Or.inl hD
    · rintro (h | ⟨l, hl, e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨l, mem_union_left _ hl, e⟩
  | k + 1, b, hG => by
    by_cases hb : D (k + 1) b
    · exact ⟨fun _ => Or.inl hb, fun _ => Or.inl hb⟩
    have hcs : ∀ c ∈ kids b, (Bad cell kids adj D k c (Φ ∪ G) ↔ Bad cell kids adj D k c Φ) := by
      intro c hc
      refine bad_union_iff hbox0 hup k c fun l hl hlc => ?_
      obtain ⟨j, hj, hD⟩ := hG l hl (hup k b c l hc hlc)
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact ⟨j, by omega, hD⟩
      · obtain rfl : j = k + 1 := by omega
        rw [hup k b c l hc hlc] at hD
        exact absurd hD hb
    simp only [Bad, hb, false_or]
    constructor
    · rintro ⟨c, hc, c', hc', hne, hadj, e, e'⟩
      exact ⟨c, hc, c', hc', hne, hadj, (hcs c hc).1 e, (hcs c' hc').1 e'⟩
    · rintro ⟨c, hc, c', hc', hne, hadj, e, e'⟩
      exact ⟨c, hc, c', hc', hne, hadj, (hcs c hc).2 e, (hcs c' hc').2 e'⟩

end Declared

end SignedNoise
