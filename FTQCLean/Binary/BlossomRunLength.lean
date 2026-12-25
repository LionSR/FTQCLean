/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BlossomTermination

/-!
# A polynomial bound on the number of steps of Edmonds' algorithm

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.1 (toric.tex lines 773–775): the
minimal chain "can be determined on a classical computer, using standard algorithms, in a time
bounded by a polynomial of the number of lattice sites" (Edmonds). The algorithm is Algorithm
17.6 of Gottesman's book, formalized as the step relation `Edmonds.Blossom.Step` in
`FTQCLean.Binary.BlossomAlgorithm`, whose termination and correctness are proved in
`FTQCLean.Binary.BlossomTermination`.

## Main statements

* `Finset.card_le_two_mul_of_laminar`: a laminar family of nonempty subsets of a set of `n`
  elements has at most `2 n` members.
* `Edmonds.Blossom.card_Ω_le`: hence a state satisfying the invariants carries at most `2 |V|`
  blossoms.
* `Edmonds.Blossom.run_length_lt`: **every run of Algorithm 17.6 from step 1 has fewer than
  `4 (n + 1)² (2 n + 1)` steps**, `n = |V|`. Every step strictly decreases the lexicographic
  termination measure (`Edmonds.Blossom.measure_lt`), whose five coordinates are bounded by
  `n`, `1`, `n`, `2 n` and `1`; a mixed-radix encoding turns it into a decreasing natural number
  below `4 (n + 1)² (2 n + 1)`.

**Scope restriction (cost of one step):** the steps are steps of the relation `Step`, not
machine operations; the cost of carrying out one step (finding a tight edge, the least weight
adjustment, a blossom) is not modelled. Each step inspects polynomially many edges and sets, so
the running time is polynomial in `n` once a cost model is fixed. Documented in
`docs/paper-gaps/dklp02_matching_time.tex`.
-/

open Finset

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- Two members of a laminar family that both arise by adding `x` to members not containing
`x` coincide (the collision count of `card_le_two_mul_of_laminar`; DKLP §5.1). -/
private theorem eq_of_insert_mem {F : Finset (Finset α)} (hne : ∀ B ∈ F, B.Nonempty)
    (hlam : ∀ B ∈ F, ∀ B' ∈ F, B ⊆ B' ∨ B' ⊆ B ∨ Disjoint B B') {x : α} {B₁ B₂ : Finset α}
    (h₁ : B₁ ∈ F) (h₂ : B₂ ∈ F) (hx₁ : x ∉ B₁) (hx₂ : x ∉ B₂) (hC₁ : insert x B₁ ∈ F)
    (hsub : insert x B₁ ⊆ insert x B₂) : B₁ = B₂ := by
  have h12 : B₁ ⊆ B₂ := fun y hy => by
    have := hsub (mem_insert_of_mem hy)
    rcases mem_insert.1 this with rfl | h
    · exact absurd hy hx₁
    · exact h
  rcases hlam B₂ h₂ _ hC₁ with h | h | h
  · refine le_antisymm h12 fun y hy => ?_
    rcases mem_insert.1 (h hy) with rfl | h'
    · exact absurd hy hx₂
    · exact h'
  · exact absurd (h (mem_insert_self x B₁)) hx₂
  · obtain ⟨y, hy⟩ := hne B₁ h₁
    exact absurd (mem_insert_of_mem hy) (disjoint_left.1 h (h12 hy))

omit [DecidableEq α] in
/-- **A laminar family of nonempty subsets of an `n`-set has at most `2 n` members** (used for
the blossoms of Edmonds' algorithm, DKLP §5.1). By induction on the ground set: removing a
point `x` from every member loses at most two members, the set `{x}` and at most one member
`B` with `B ∪ {x}` also a member. -/
theorem card_le_two_mul_of_laminar (U : Finset α) (F : Finset (Finset α))
    (hU : ∀ B ∈ F, B ⊆ U) (hne : ∀ B ∈ F, B.Nonempty)
    (hlam : ∀ B ∈ F, ∀ B' ∈ F, B ⊆ B' ∨ B' ⊆ B ∨ Disjoint B B') :
    F.card ≤ 2 * U.card := by
  classical
  induction U using Finset.induction_on generalizing F with
  | empty =>
    rw [card_empty, mul_zero, Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro B hB
    obtain ⟨y, hy⟩ := hne B hB
    exact absurd (hU B hB hy) (notMem_empty y)
  | insert x U hxU ih =>
    set Fx := F.filter (x ∈ ·)
    set Fn := F.filter (x ∉ ·)
    set F' := (F.image (·.erase x)).filter Finset.Nonempty
    have hF' : F'.card ≤ 2 * U.card := by
      refine ih F' (fun B hB => ?_) (fun B hB => (mem_filter.1 hB).2) fun B hB B' hB' => ?_
      · obtain ⟨C, hC, rfl⟩ := mem_image.1 (mem_filter.1 hB).1
        intro y hy
        rcases mem_insert.1 (hU C hC (mem_of_mem_erase hy)) with rfl | h
        · exact absurd hy (notMem_erase _ _)
        · exact h
      · obtain ⟨C, hC, rfl⟩ := mem_image.1 (mem_filter.1 hB).1
        obtain ⟨C', hC', rfl⟩ := mem_image.1 (mem_filter.1 hB').1
        rcases hlam C hC C' hC' with h | h | h
        · exact Or.inl (erase_subset_erase x h)
        · exact Or.inr (Or.inl (erase_subset_erase x h))
        · exact Or.inr (Or.inr (disjoint_of_subset_left (erase_subset x C)
            (disjoint_of_subset_right (erase_subset x C') h)))
    -- the image of `F` is `Fx` erased together with `Fn`
    have himg : F.image (·.erase x) = Fx.image (·.erase x) ∪ Fn := by
      ext B
      simp only [mem_image, mem_union, mem_filter, Fx, Fn]
      constructor
      · rintro ⟨C, hC, rfl⟩
        by_cases hx : x ∈ C
        · exact Or.inl ⟨C, ⟨hC, hx⟩, rfl⟩
        · exact Or.inr ⟨by rwa [erase_eq_of_notMem hx], by simp⟩
      · rintro (⟨C, ⟨hC, _⟩, rfl⟩ | ⟨hB, hx⟩)
        · exact ⟨C, hC, rfl⟩
        · exact ⟨B, hB, erase_eq_of_notMem hx⟩
    have hinj : (Fx.image (·.erase x)).card = Fx.card :=
      card_image_of_injOn fun C hC C' hC' h => by
        have hx : x ∈ C := (mem_filter.1 (mem_coe.1 hC)).2
        have hx' : x ∈ C' := (mem_filter.1 (mem_coe.1 hC')).2
        simpa [insert_erase hx, insert_erase hx'] using congrArg (insert x) h
    have hinter : (Fx.image (·.erase x) ∩ Fn).card ≤ 1 := by
      refine card_le_one.2 fun B₁ hB₁ B₂ hB₂ => ?_
      obtain ⟨hB₁i, hB₁n⟩ := mem_inter.1 hB₁
      obtain ⟨hB₂i, hB₂n⟩ := mem_inter.1 hB₂
      obtain ⟨C₁, hC₁, e₁⟩ := mem_image.1 hB₁i
      obtain ⟨C₂, hC₂, e₂⟩ := mem_image.1 hB₂i
      have hx₁ : x ∉ B₁ := (mem_filter.1 hB₁n).2
      have hx₂ : x ∉ B₂ := (mem_filter.1 hB₂n).2
      have i₁ : insert x B₁ = C₁ := by rw [← e₁, insert_erase (mem_filter.1 hC₁).2]
      have i₂ : insert x B₂ = C₂ := by rw [← e₂, insert_erase (mem_filter.1 hC₂).2]
      have hC₁F : insert x B₁ ∈ F := i₁ ▸ (mem_filter.1 hC₁).1
      have hC₂F : insert x B₂ ∈ F := i₂ ▸ (mem_filter.1 hC₂).1
      rcases hlam _ hC₁F _ hC₂F with h | h | h
      · exact eq_of_insert_mem hne hlam (mem_filter.1 hB₁n).1 (mem_filter.1 hB₂n).1 hx₁ hx₂
          hC₁F h
      · exact (eq_of_insert_mem hne hlam (mem_filter.1 hB₂n).1 (mem_filter.1 hB₁n).1 hx₂ hx₁
          hC₂F h).symm
      · exact absurd (mem_insert_self x B₂) (disjoint_left.1 h (mem_insert_self x B₁))
    have hsplit : Fx.card + Fn.card = F.card := card_filter_add_card_filter_not _
    have hunion := card_union_add_card_inter (Fx.image (·.erase x)) Fn
    have hfilt : (F.image (·.erase x)).card ≤ F'.card + 1 := by
      have hsub : F.image (·.erase x) ⊆ insert ∅ F' := by
        intro B hB
        by_cases h : B.Nonempty
        · exact mem_insert_of_mem (mem_filter.2 ⟨hB, h⟩)
        · rw [not_nonempty_iff_eq_empty] at h
          exact h ▸ mem_insert_self _ _
      exact (card_le_card hsub).trans (card_insert_le _ _)
    rw [card_insert_of_notMem hxU]
    rw [himg] at hfilt
    omega

end Finset

namespace Edmonds

namespace Blossom

variable {V : Type*} [DecidableEq V] [Fintype V] {E : Finset (Sym2 V)} {w : Sym2 V → ℚ}

/-- **At most `2 |V|` blossoms** (DKLP §5.1): the blossoms of a state satisfying the invariants
form a laminar family of odd, hence nonempty, sets. -/
theorem card_Ω_le (hE : Loopless E) {σ : State V} (hinv : Inv E w σ) :
    σ.Ω.card ≤ 2 * Fintype.card V := by
  refine card_le_two_mul_of_laminar univ σ.Ω (fun B _ => subset_univ B) (fun B hB => ?_)
    fun B hB B' hB' => hinv.laminar hB hB'
  obtain ⟨β, hβ, hcov⟩ := exists_base hE hinv.wf hinv.matching hinv.fits B (Or.inl hB)
  have hodd : Odd B.card := ⟨(inside σ.M B).card, (card_inside hE hinv.matching hβ hcov).symm⟩
  exact card_pos.1 hodd.pos

/-- The mixed-radix encoding of the termination measure (DKLP §5.1): radices `2`, `n + 1`,
`2 n + 1`, `2` after the leading coordinate. -/
def encode (n : ℕ) (m : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (((m.1 * 2 + m.2.1) * (n + 1) + m.2.2.1) * (2 * n + 1) + m.2.2.2.1) * 2 + m.2.2.2.2

/-- One digit of a mixed-radix comparison (DKLP §5.1). -/
private theorem digit_lt {X' X y' y K : ℕ} (h : X' < X) (hy : y' < K) :
    X' * K + y' < X * K + y := by
  nlinarith

/-- A digit equal and a later one smaller (DKLP §5.1). -/
private theorem digit_lt' {X y' y K : ℕ} (h : y' < y) : X * K + y' < X * K + y := by
  omega

/-- The coordinates of the measure of a state satisfying the invariants are bounded by `n`,
`1`, `n`, `2 n`, `1` (DKLP §5.1). -/
theorem measure_bounds (hE : Loopless E) {σ : State V} (hinv : Inv E w σ) :
    (measure E w σ).1 ≤ Fintype.card V ∧ (measure E w σ).2.1 < 2 ∧
      (measure E w σ).2.2.1 < Fintype.card V + 1 ∧
      (measure E w σ).2.2.2.1 < 2 * Fintype.card V + 1 ∧ (measure E w σ).2.2.2.2 < 2 := by
  refine ⟨card_le_univ _, ?_, Nat.lt_succ_of_le (card_le_univ _), Nat.lt_succ_of_le
    ((card_filter_le _ _).trans (card_Ω_le hE hinv)), ?_⟩
  · simp only [measure, rootFlag]
    split_ifs <;> omega
  · simp only [measure, evFlag]
    split_ifs <;> omega

/-- **A step decreases the encoded measure** (DKLP §5.1; `measure_lt` with the bounds of
`measure_bounds`). -/
theorem encode_lt (hE : Loopless E) {σ τ : State V} (hinv : Inv E w σ) (h : Step E w σ τ) :
    encode (Fintype.card V) (measure E w τ) < encode (Fintype.card V) (measure E w σ) := by
  have hlt := measure_lt hinv h
  have bτ := measure_bounds hE (h.inv hE hinv)
  generalize measure E w τ = m' at hlt bτ ⊢
  generalize measure E w σ = m at hlt ⊢
  generalize Fintype.card V = n at bτ ⊢
  obtain ⟨a', b', c', d', e'⟩ := m'
  obtain ⟨a, b, c, d, e⟩ := m
  simp only at bτ
  simp only [Lex5, Prod.lex_def] at hlt
  simp only [encode]
  rcases hlt with h1 | ⟨rfl, h2 | ⟨rfl, h3 | ⟨rfl, h4 | ⟨rfl, h5⟩⟩⟩⟩
  · exact digit_lt (digit_lt (digit_lt (digit_lt h1 bτ.2.1) bτ.2.2.1) bτ.2.2.2.1) bτ.2.2.2.2
  · exact digit_lt (digit_lt (digit_lt (digit_lt' h2) bτ.2.2.1) bτ.2.2.2.1) bτ.2.2.2.2
  · exact digit_lt (digit_lt (digit_lt' h3) bτ.2.2.2.1) bτ.2.2.2.2
  · exact digit_lt (digit_lt' h4) bτ.2.2.2.2
  · exact digit_lt' h5

/-- **Polynomial number of steps** (DKLP §5.1, "in a time bounded by a polynomial of the number
of lattice sites", for Algorithm 17.6 of Gottesman's book): every run of the algorithm from step
1 that makes `k` steps has `k < 4 (n + 1)² (2 n + 1)`, `n = |V|`. -/
theorem run_length_lt (hE : Loopless E) (r : V) (f : ℕ → State V) (h0 : f 0 = init E w r)
    {k : ℕ} (hf : ∀ i < k, Step E w (f i) (f (i + 1))) :
    k < 4 * (Fintype.card V + 1) ^ 2 * (2 * Fintype.card V + 1) := by
  have hinv : ∀ i ≤ k, Inv E w (f i) := by
    intro i hi
    induction i with
    | zero => exact h0 ▸ inv_init hE r
    | succ i ih => exact (hf i (by omega)).inv hE (ih (by omega))
  have hdec : ∀ i ≤ k, encode (Fintype.card V) (measure E w (f i)) + i ≤
      encode (Fintype.card V) (measure E w (f 0)) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have := encode_lt hE (hinv i (by omega)) (hf i (by omega))
      have := ih (by omega)
      omega
  have h1 := hdec k le_rfl
  have b0 := measure_bounds hE (hinv 0 (Nat.zero_le _))
  have hm : encode (Fintype.card V) (measure E w (f 0)) <
      4 * (Fintype.card V + 1) ^ 2 * (2 * Fintype.card V + 1) := by
    generalize measure E w (f 0) = m at b0
    generalize Fintype.card V = n at b0
    obtain ⟨a, b, c, d, e⟩ := m
    simp only at b0
    simp only [encode]
    have h₁ : a * 2 + b < 2 * (n + 1) := by omega
    have h₂ : (a * 2 + b) * (n + 1) + c < 2 * (n + 1) * (n + 1) := by nlinarith
    have h₃ : ((a * 2 + b) * (n + 1) + c) * (2 * n + 1) + d <
        2 * (n + 1) * (n + 1) * (2 * n + 1) := by nlinarith
    nlinarith
  omega

end Blossom

end Edmonds
