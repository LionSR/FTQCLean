/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# The logarithmic energy barrier of codes without string operators

Bravyi and Haah (arXiv:1105.4159, Theorem 1) prove that for a stabilizer code on a lattice with
topological order and no logical string segments, every sequence of single-qubit errors that maps
the code space to itself by a nontrivial logical operator passes through a state with at least
`c log L` defects. This file proves the statement for one half of a CSS code on any finite space
with a distance; the cubic code is the instance in `FTQCLean.FT.Decoding.RG.CubicBarrier`.

## Setting

* `Code`: an error is `y : ι → F₂`, its syndrome is `H y : κ → F₂`; qubit `i` sits at `loc i`
  and check `c` at `pos c`, and a check sees only the qubits at distance at most `1`.
* `TQO C Λ α`: the hypotheses of the source, at the scale `Λ` (the source's `L_tqo`), each
  stated for operators whose support has diameter at most `Λ`:
  - `one`: an operator without syndrome is a stabilizer (first condition);
  - `two`: a neutral set of defects of diameter `δ` is created by an operator within distance
    `δ + 1` of each of its defects (second condition: `B₁(C_min(S))`);
  - `noStrings`: if the syndrome of `W` lies in two sets of diameter `ρ` at distance more than
    `α ρ`, the part in the first set is neutral (no logical string segments).

## Main statements

* `card_of_dense` (the source's Lemma 1): a set dense at the levels `0, …, p - 1` has at least
  `p + 1` elements.
* `localize` (the source's Lemma 2): the product of the errors between two consecutive syndromes
  of the level-`p` history equals, up to a stabilizer, an operator supported within distance
  `b ^ p` of the two syndromes.
* `barrier`: if `(2 α + 13) b ^ P + 4 ≤ Λ` with `b ≥ α + 13`, every walk from `0` to a
  nontrivial logical operator passes through a syndrome with at least `P + 2` defects.

## Comparison with the source

The levels are those of the source with the unit of length `b ^ p` in place of `(10 α) ^ p`.
The proof of Lemma 2 follows the source (charged clusters are locked near their initial
positions by the no-strings rule; neutral clusters are removed by local operators), with two
changes that make it rigorous:

* the clusters of consecutive sparse syndromes are matched explicitly (`Linked`): a level-`p`
  error splits into pieces near the matched pairs, and each piece has the syndrome of its pair;
* a charged cluster carries an operator `W` with syndrome the cluster plus its initial position,
  supported near the initial position, to which the no-strings rule is applied. Neutral clusters
  are carried by their local creators. This replaces the source's Proposition 1, whose hypothesis
  `4 m (2 + ξ) < L_tqo` is not needed: the bound does not depend on the maximal number of defects.
-/

open Finset

namespace LogBarrier

/-- One half of a CSS code on a space with a distance: the errors `ι → F₂`, the syndrome map `H`
to the checks `κ`, and the stabilizers `S`. Check `c` sees only the qubits at distance at most `1`
from its site. -/
structure Code (X ι κ : Type*) [Fintype ι] [Fintype κ] where
  /-- The distance on the sites. -/
  d : X → X → ℕ
  d_self : ∀ x, d x x = 0
  d_symm : ∀ x y, d x y = d y x
  d_tri : ∀ x y z, d x z ≤ d x y + d y z
  /-- The syndrome map. -/
  H : (ι → F2) →ₗ[F2] (κ → F2)
  /-- The stabilizers. -/
  S : Submodule F2 (ι → F2)
  /-- The site of a qubit. -/
  loc : ι → X
  /-- The site of a check. -/
  pos : κ → X
  H_S : ∀ s ∈ S, H s = 0
  isLocal : ∀ (y : ι → F2) (c : κ), (∀ i, d (loc i) (pos c) ≤ 1 → y i = 0) → H y c = 0

variable {X ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

namespace Code

variable (C : Code X ι κ)

omit [DecidableEq κ] in
theorem d_tri3 (x y z w : X) : C.d x w ≤ C.d x y + C.d y z + C.d z w :=
  (C.d_tri x z w).trans (Nat.add_le_add_right (C.d_tri x y z) _)

/-- The support of `y` has diameter at most `δ`. -/
def DiamLE (y : ι → F2) (δ : ℕ) : Prop :=
  ∀ i j, y i ≠ 0 → y j ≠ 0 → C.d (C.loc i) (C.loc j) ≤ δ

/-- The sites of the checks `K` have mutual distances at most `δ`. -/
def CDiam (K : Finset κ) (δ : ℕ) : Prop :=
  ∀ c ∈ K, ∀ c' ∈ K, C.d (C.pos c) (C.pos c') ≤ δ

/-- The site `x` is within distance `r` of a check of `K`. -/
def NearC (K : Finset κ) (r : ℕ) (x : X) : Prop := ∃ c ∈ K, C.d x (C.pos c) ≤ r

/-- The defects `K` are neutral at the scale `Λ`: an operator with support of diameter at most `Λ`
creates exactly them from the vacuum. -/
def Neutral (Λ : ℕ) (K : Finset κ) : Prop := ∃ O, C.H O = F2.indicator K ∧ C.DiamLE O Λ

/-- The defects of the error `y`. -/
noncomputable def defects (y : ι → F2) : Finset κ := univ.filter (C.H y · ≠ 0)

omit [DecidableEq κ] in
theorem mem_defects {y : ι → F2} {c : κ} : c ∈ C.defects y ↔ C.H y c ≠ 0 := by
  simp [defects]

/-- The hypotheses of Bravyi and Haah at the scale `Λ`: topological order and the no-strings rule
with the constant `α`. -/
structure TQO (Λ α : ℕ) : Prop where
  one : ∀ y, C.H y = 0 → C.DiamLE y Λ → y ∈ C.S
  two : ∀ (K : Finset κ) (δ : ℕ), δ ≤ Λ → C.CDiam K δ → C.Neutral Λ K →
    ∃ O, C.H O = F2.indicator K ∧ ∀ i, O i ≠ 0 → ∀ c ∈ K, C.d (C.loc i) (C.pos c) ≤ δ + 1
  noStrings : ∀ (W : ι → F2) (K₁ K₂ : Finset κ) (ρ : ℕ), C.DiamLE W Λ →
    (∀ c, C.H W c ≠ 0 → c ∈ K₁ ∨ c ∈ K₂) → C.CDiam K₁ ρ → C.CDiam K₂ ρ →
    (∀ c₁ ∈ K₁, ∀ c₂ ∈ K₂, α * ρ < C.d (C.pos c₁) (C.pos c₂)) →
    ∃ O, C.H O = (fun c => if c ∈ K₁ then C.H W c else 0) ∧ C.DiamLE O Λ

/-! ### Sparse and dense syndromes -/

/-- A set of defects is sparse at the scale `ξ` (with the next scale `Ξ`; the source's
Definition 1): it is partitioned into clusters of diameter at most `ξ`, and any two clusters
together have diameter more than `Ξ`. -/
def Sparse (ξ Ξ : ℕ) (D : Finset κ) : Prop :=
  ∃ P : Finset (Finset κ), (∀ c, c ∈ D ↔ ∃ K ∈ P, c ∈ K) ∧
    (∀ K ∈ P, ∀ K' ∈ P, K ≠ K' → Disjoint K K') ∧ (∀ K ∈ P, C.CDiam K ξ) ∧
    (∀ K ∈ P, ∀ K' ∈ P, K ≠ K' → ¬ C.CDiam (K ∪ K') Ξ)

omit [DecidableEq κ] in
theorem CDiam.mono {K : Finset κ} {δ δ' : ℕ} (h : C.CDiam K δ) (hδ : δ ≤ δ') : C.CDiam K δ' :=
  fun c hc c' hc' => (h c hc c' hc').trans hδ

omit [DecidableEq κ] in
theorem CDiam.subset {K K' : Finset κ} {δ : ℕ} (h : C.CDiam K δ) (hK : K' ⊆ K) : C.CDiam K' δ :=
  fun c hc c' hc' => h c (hK hc) c' (hK hc')

/-- **The source's Lemma 1**: a nonempty set of defects that is dense at the scales `b ^ q`,
`q < p`, has at least `p + 1` elements. -/
theorem card_of_dense {b : ℕ} (hb : 1 ≤ b) {D : Finset κ} (hD : D.Nonempty) {p : ℕ}
    (h : ∀ q < p, ¬ C.Sparse (b ^ q) (b ^ (q + 1)) D) : p + 1 ≤ D.card := by
  classical
  have key : ∀ q ≤ p, ∃ P : Finset (Finset κ), (∀ c, c ∈ D ↔ ∃ K ∈ P, c ∈ K) ∧
      (∀ K ∈ P, ∀ K' ∈ P, K ≠ K' → Disjoint K K') ∧ (∀ K ∈ P, C.CDiam K (b ^ q)) ∧
      P.card + q ≤ D.card := by
    intro q
    induction q with
    | zero =>
      intro _
      refine ⟨D.image fun c => {c}, fun c => ?_, ?_, ?_, ?_⟩
      · simp
      · simp only [mem_image]
        rintro _ ⟨c, -, rfl⟩ _ ⟨c', -, rfl⟩ hne
        simp only [disjoint_singleton]
        exact fun h => hne (by rw [h])
      · simp only [mem_image]
        rintro _ ⟨c, -, rfl⟩ x hx x' hx'
        rw [mem_singleton] at hx hx'
        subst hx hx'
        simp [C.d_self]
      · simpa using card_image_le
    | succ q ih =>
      intro hq
      obtain ⟨P, hcov, hdis, hdiam, hcard⟩ := ih (by omega)
      have hns := h q (by omega)
      simp only [Sparse, not_exists, not_and, not_forall, not_not] at hns
      obtain ⟨K, hK, K', hK', hne, hKK'⟩ := hns P hcov hdis hdiam
      refine ⟨insert (K ∪ K') ((P.erase K).erase K'), fun c => ?_, ?_, ?_, ?_⟩
      · rw [hcov c]
        constructor
        · rintro ⟨K₀, hK₀, hc⟩
          by_cases h1 : K₀ = K
          · exact ⟨K ∪ K', mem_insert_self _ _, by rw [h1] at hc; exact mem_union_left _ hc⟩
          by_cases h2 : K₀ = K'
          · exact ⟨K ∪ K', mem_insert_self _ _, by rw [h2] at hc; exact mem_union_right _ hc⟩
          exact ⟨K₀, mem_insert_of_mem (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hK₀⟩⟩), hc⟩
        · rintro ⟨K₀, hK₀, hc⟩
          rcases mem_insert.1 hK₀ with rfl | hK₀
          · rcases mem_union.1 hc with hc | hc
            · exact ⟨K, hK, hc⟩
            · exact ⟨K', hK', hc⟩
          · exact ⟨K₀, (mem_erase.1 (mem_erase.1 hK₀).2).2, hc⟩
      · have hdisU : ∀ K₀ ∈ (P.erase K).erase K', Disjoint (K ∪ K') K₀ := by
          intro K₀ hK₀
          obtain ⟨h2, hK₀⟩ := mem_erase.1 hK₀
          obtain ⟨h1, hK₀⟩ := mem_erase.1 hK₀
          exact disjoint_union_left.2 ⟨hdis _ hK _ hK₀ (Ne.symm h1), hdis _ hK' _ hK₀ (Ne.symm h2)⟩
        intro A hA B hB hAB
        rcases mem_insert.1 hA with rfl | hA <;> rcases mem_insert.1 hB with rfl | hB
        · exact absurd rfl hAB
        · exact hdisU B hB
        · exact (hdisU A hA).symm
        · exact hdis _ (mem_erase.1 (mem_erase.1 hA).2).2 _ (mem_erase.1 (mem_erase.1 hB).2).2 hAB
      · intro A hA
        rcases mem_insert.1 hA with rfl | hA
        · exact hKK'
        · exact (hdiam A (mem_erase.1 (mem_erase.1 hA).2).2).mono _
            (Nat.pow_le_pow_right hb (by omega))
      · have h1 : ((P.erase K).erase K').card = P.card - 2 := by
          rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hne, hK'⟩), card_erase_of_mem hK]; omega
        have h2 : 2 ≤ P.card := by
          calc 2 = ({K, K'} : Finset _).card := (card_pair hne).symm
            _ ≤ P.card := card_le_card (by
              intro x hx; rcases mem_insert.1 hx with rfl | hx
              · exact hK
              · rw [mem_singleton.1 hx]; exact hK')
        have := card_insert_le (K ∪ K') ((P.erase K).erase K')
        omega
  obtain ⟨P, hcov, -, -, hcard⟩ := key p le_rfl
  obtain ⟨c, hc⟩ := hD
  obtain ⟨K, hK, -⟩ := (hcov c).1 hc
  have : 1 ≤ P.card := card_pos.2 ⟨K, hK⟩
  omega

/-- The clusters of a sparse set are far apart. -/
theorem Sparse.sep {ξ Ξ : ℕ} {P : Finset (Finset κ)} (hdiam : ∀ K ∈ P, C.CDiam K ξ)
    (hsep : ∀ K ∈ P, ∀ K' ∈ P, K ≠ K' → ¬ C.CDiam (K ∪ K') Ξ) (hξ : ξ ≤ Ξ)
    {K K' : Finset κ} (hK : K ∈ P) (hK' : K' ∈ P) (hne : K ≠ K') {k k' : κ} (hk : k ∈ K)
    (hk' : k' ∈ K') : Ξ + 1 ≤ C.d (C.pos k) (C.pos k') + 2 * ξ := by
  have h := hsep K hK K' hK' hne
  simp only [CDiam, not_forall, not_le, mem_union] at h
  obtain ⟨a, ha, a', ha', hlt⟩ := h
  rcases ha with ha | ha <;> rcases ha' with ha' | ha'
  · have := hdiam K hK a ha a' ha'; omega
  · have := C.d_tri3 (C.pos a) (C.pos k) (C.pos k') (C.pos a')
    have := hdiam K hK a ha k hk
    have := hdiam K' hK' k' hk' a' ha'
    omega
  · have := C.d_tri3 (C.pos a) (C.pos k') (C.pos k) (C.pos a')
    have := hdiam K' hK' a ha k' hk'
    have := hdiam K hK k hk a' ha'
    have := C.d_symm (C.pos k') (C.pos k)
    omega
  · have := hdiam K' hK' a ha a' ha'; omega

/-! ### Restriction of an error to a region -/

open Classical in
/-- The restriction of `y` to the qubits at the sites `R`. -/
noncomputable def restr (R : X → Prop) (y : ι → F2) : ι → F2 :=
  fun i => if R (C.loc i) then y i else 0

omit [DecidableEq κ] in
open Classical in
theorem restr_apply (R : X → Prop) (y : ι → F2) (i : ι) :
    C.restr R y i = if R (C.loc i) then y i else 0 := rfl

omit [DecidableEq κ] in
theorem restr_ne {R : X → Prop} {y : ι → F2} {i : ι} (h : C.restr R y i ≠ 0) :
    R (C.loc i) ∧ y i ≠ 0 := by
  rw [restr_apply] at h
  split_ifs at h with hR
  · exact ⟨hR, h⟩
  · exact absurd rfl h

omit [DecidableEq κ] in
open Classical in
/-- **The syndrome of a restriction** to a region that is at distance at least `3` from the rest
of the support. -/
theorem H_restr {y : ι → F2} {R : X → Prop}
    (hsep : ∀ i, y i ≠ 0 → ¬ R (C.loc i) → ∀ x, R x → 3 ≤ C.d (C.loc i) x) (c : κ) :
    C.H (C.restr R y) c = if ∃ x, R x ∧ C.d x (C.pos c) ≤ 1 then C.H y c else 0 := by
  split_ifs with hx
  · obtain ⟨x, hRx, hxc⟩ := hx
    have : C.H (y - C.restr R y) c = 0 := C.isLocal _ c fun i hi => by
      simp only [Pi.sub_apply, restr_apply]
      split_ifs with hR
      · exact sub_self _
      · by_contra hy
        have h3 := hsep i (by simpa using hy) hR x hRx
        have := C.d_tri (C.loc i) (C.pos c) x
        have := C.d_symm (C.pos c) x
        omega
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at this
    exact this.symm
  · push Not at hx
    exact C.isLocal _ c fun i hi => by
      rw [restr_apply]
      split_ifs with hR
      · exact absurd hi (by have := hx _ hR; omega)
      · rfl

omit [DecidableEq κ] in
/-- **An error is the sum of its restrictions** to disjoint regions covering its support. -/
theorem sum_restr {γ : Type*} (G : Finset γ) (R : γ → X → Prop) {y : ι → F2}
    (hdis : ∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → ∀ x, R g x → ¬ R g' x)
    (hcov : ∀ i, y i ≠ 0 → ∃ g ∈ G, R g (C.loc i)) : ∑ g ∈ G, C.restr (R g) y = y := by
  funext i
  rw [Finset.sum_apply]
  by_cases hy : y i = 0
  · rw [hy]
    exact Finset.sum_eq_zero fun g _ => by rw [restr_apply]; split_ifs <;> simp [hy]
  obtain ⟨g, hg, hR⟩ := hcov i hy
  rw [Finset.sum_eq_single g (fun g' hg' hne => by
    rw [restr_apply, ite_eq_right (hdis g hg g' hg' (Ne.symm hne) _ hR)]) (fun h => absurd hg h),
    restr_apply, ite_eq_left hR]

omit [DecidableEq κ] in
open Classical in
/-- **The syndrome of a piece**: for regions at mutual distance at least `3` covering the support
of `y` and the sites of its defects, the syndrome of the restriction to a region is the
syndrome of `y` at the checks in that region. -/
theorem H_piece {γ : Type*} (G : Finset γ) (R : γ → X → Prop) {y : ι → F2}
    (hsep : ∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → ∀ x x', R g x → R g' x' → 3 ≤ C.d x x')
    (hcov : ∀ i, y i ≠ 0 → ∃ g ∈ G, R g (C.loc i))
    (hcovc : ∀ c, C.H y c ≠ 0 → ∃ g ∈ G, R g (C.pos c)) {g : γ} (hg : g ∈ G) (c : κ) :
    C.H (C.restr (R g) y) c = if R g (C.pos c) then C.H y c else 0 := by
  have hs : ∀ i, y i ≠ 0 → ¬ R g (C.loc i) → ∀ x, R g x → 3 ≤ C.d (C.loc i) x := by
    intro i hi hR x hx
    obtain ⟨g', hg', hR'⟩ := hcov i hi
    have hne : g' ≠ g := fun h => hR (h ▸ hR')
    exact hsep g' hg' g hg hne _ _ hR' hx
  rw [C.H_restr hs]
  by_cases hc : R g (C.pos c)
  · rw [ite_eq_left hc, ite_eq_left ⟨_, hc, by rw [C.d_self]; omega⟩]
  · rw [ite_eq_right hc]
    split_ifs with hx
    · obtain ⟨x, hx, hxc⟩ := hx
      by_contra hne
      obtain ⟨g', hg', hR'⟩ := hcovc c hne
      have hgg : g' ≠ g := fun h => hc (h ▸ hR')
      have := hsep g' hg' g hg hgg _ _ hR' hx
      rw [C.d_symm] at this
      omega
    · rfl

/-! ### Helpers -/

theorem H_eq_ind (y : ι → F2) : C.H y = F2.indicator (C.defects y) := by
  funext c
  rw [F2.indicator_apply]
  split_ifs with h
  · exact F2.eq_one_of_ne_zero (C.mem_defects.1 h)
  · simpa [C.mem_defects] using h

theorem neg_F2 {α : Type*} (y : α → F2) : -y = y := funext fun _ => F2.neg_eq _

omit [DecidableEq κ] in
/-- The syndrome of the error between two states. -/
theorem H_of_mem {ya yb E : ι → F2} (h : yb - ya - E ∈ C.S) : C.H E = C.H yb - C.H ya := by
  have := C.H_S _ h
  rw [map_sub, map_sub, sub_eq_zero] at this
  exact this.symm

omit [DecidableEq κ] in
theorem mem_defects_or {ya yb E : ι → F2} (h : yb - ya - E ∈ C.S) {c : κ} (hc : C.H E c ≠ 0) :
    c ∈ C.defects ya ∨ c ∈ C.defects yb := by
  rw [C.H_of_mem h, Pi.sub_apply] at hc
  by_contra hn
  simp only [not_or, C.mem_defects, not_not] at hn
  rw [hn.1, hn.2, sub_zero] at hc
  exact hc rfl

omit [Fintype ι] in
theorem ne_zero_of_sub {a b : ι → F2} {i : ι} (h : (a - b) i ≠ 0) : a i ≠ 0 ∨ b i ≠ 0 := by
  rw [F2.vec_sub_eq_add] at h
  exact F2.ne_zero_or_ne_zero_of_add_apply h

omit [Fintype ι] in
theorem ne_zero_of_sum {γ : Type*} {s : Finset γ} {f : γ → ι → F2} {i : ι}
    (h : (∑ g ∈ s, f g) i ≠ 0) : ∃ g ∈ s, f g i ≠ 0 := by
  by_contra hn
  push Not at hn
  rw [Finset.sum_apply, Finset.sum_eq_zero hn] at h
  exact h rfl

omit [DecidableEq κ] in
/-- Points near a set of small diameter are close to each other. -/
theorem diamLE_of_near {y : ι → F2} {K : Finset κ} {r δ : ℕ}
    (hy : ∀ i, y i ≠ 0 → C.NearC K r (C.loc i)) (hK : C.CDiam K δ) : C.DiamLE y (r + δ + r) := by
  intro i j hi hj
  obtain ⟨c, hc, hic⟩ := hy i hi
  obtain ⟨c', hc', hjc⟩ := hy j hj
  have := C.d_tri3 (C.loc i) (C.pos c) (C.pos c') (C.loc j)
  have := hK c hc c' hc'
  have := C.d_symm (C.pos c') (C.loc j)
  omega

omit [DecidableEq κ] in
/-- Sites near two far sets are far apart. -/
theorem far_of_near {A B : Finset κ} {r r' : ℕ} {x x' : X} (hx : C.NearC A r x)
    (hx' : C.NearC B r' x') (h : ∀ a ∈ A, ∀ b ∈ B, r + r' + 3 ≤ C.d (C.pos a) (C.pos b)) :
    3 ≤ C.d x x' := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hxb⟩ := hx'
  have := C.d_tri3 (C.pos a) x x' (C.pos b)
  have := h a ha b hb
  have := C.d_symm (C.pos a) x
  omega

omit [DecidableEq κ] in
theorem NearC.mono {K : Finset κ} {r r' : ℕ} {x : X} (h : C.NearC K r x) (hr : r ≤ r') :
    C.NearC K r' x := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, h.trans hr⟩

omit [DecidableEq κ] in
theorem NearC.self {K : Finset κ} {c : κ} (hc : c ∈ K) (r : ℕ) : C.NearC K r (C.pos c) :=
  ⟨c, hc, by rw [C.d_self]; omega⟩

open Classical in
/-- The syndrome of a piece, computed from the defects at its sites. -/
theorem piece_eq_ind {ya yb E : ι → F2} (hE : yb - ya - E ∈ C.S) {R : X → Prop}
    (hR : ∀ c, C.H (C.restr R E) c = if R (C.pos c) then C.H E c else 0) {Ka Kb : Finset κ}
    (ha : ∀ c, R (C.pos c) → (c ∈ C.defects ya ↔ c ∈ Ka))
    (hb : ∀ c, R (C.pos c) → (c ∈ C.defects yb ↔ c ∈ Kb))
    (hin : ∀ c, c ∈ Ka ∨ c ∈ Kb → R (C.pos c)) :
    C.H (C.restr R E) = F2.indicator Ka + F2.indicator Kb := by
  funext c
  rw [hR c, Pi.add_apply]
  split_ifs with hc
  · rw [C.H_of_mem hE, Pi.sub_apply, C.H_eq_ind, C.H_eq_ind, sub_eq_add_neg, F2.neg_eq,
      add_comm]
    simp only [F2.indicator_apply, ha c hc, hb c hc]
  · have h1 : c ∉ Ka := fun h => hc (hin c (Or.inl h))
    have h2 : c ∉ Kb := fun h => hc (hin c (Or.inr h))
    simp [F2.indicator_apply, h1, h2]

/-! ### Clusters and local creators -/

open Classical in
/-- The clusters chosen for a sparse set, without the empty one. -/
noncomputable def part (ξ Ξ : ℕ) (D : Finset κ) : Finset (Finset κ) :=
  if h : C.Sparse ξ Ξ D then h.choose.filter (·.Nonempty) else ∅

section Part

variable {C} {ξ Ξ : ℕ} {D : Finset κ} (h : C.Sparse ξ Ξ D)
include h

theorem part_cover (c : κ) : c ∈ D ↔ ∃ K ∈ C.part ξ Ξ D, c ∈ K := by
  rw [part, dite_eq_left h, h.choose_spec.1 c]
  constructor
  · rintro ⟨K, hK, hc⟩
    exact ⟨K, mem_filter.2 ⟨hK, ⟨c, hc⟩⟩, hc⟩
  · rintro ⟨K, hK, hc⟩
    exact ⟨K, (mem_filter.1 hK).1, hc⟩

theorem part_diam {K : Finset κ} (hK : K ∈ C.part ξ Ξ D) : C.CDiam K ξ := by
  rw [part, dite_eq_left h] at hK
  exact h.choose_spec.2.2.1 K (mem_filter.1 hK).1

theorem part_nonempty {K : Finset κ} (hK : K ∈ C.part ξ Ξ D) : K.Nonempty := by
  rw [part, dite_eq_left h] at hK
  exact (mem_filter.1 hK).2

theorem part_sep (hξ : ξ ≤ Ξ) {K K' : Finset κ} (hK : K ∈ C.part ξ Ξ D)
    (hK' : K' ∈ C.part ξ Ξ D) (hne : K ≠ K') {k k' : κ} (hk : k ∈ K) (hk' : k' ∈ K') :
    Ξ + 1 ≤ C.d (C.pos k) (C.pos k') + 2 * ξ := by
  rw [part, dite_eq_left h] at hK hK'
  exact Sparse.sep C (fun K hK => h.choose_spec.2.2.1 K hK) h.choose_spec.2.2.2 hξ
    (mem_filter.1 hK).1 (mem_filter.1 hK').1 hne hk hk'

theorem part_mem {K : Finset κ} (hK : K ∈ C.part ξ Ξ D) {c : κ} (hc : c ∈ K) : c ∈ D :=
  (part_cover h c).2 ⟨K, hK, hc⟩

end Part

open Classical in
/-- A local creator of the defects `K`, if there is one. -/
noncomputable def cr (ξ : ℕ) (K : Finset κ) : ι → F2 :=
  if h : K.Nonempty ∧ ∃ O, C.H O = F2.indicator K ∧ ∀ i, O i ≠ 0 → ∀ c ∈ K, C.d (C.loc i) (C.pos c)
      ≤ ξ + 1
  then h.2.choose else 0

theorem cr_near (ξ : ℕ) (K : Finset κ) (i : ι) (hi : C.cr ξ K i ≠ 0) :
    C.NearC K (ξ + 1) (C.loc i) := by
  rw [cr] at hi
  split_ifs at hi with h
  · obtain ⟨c, hc⟩ := h.1
    exact ⟨c, hc, h.2.choose_spec.2 i hi c hc⟩
  · exact absurd rfl hi

theorem H_cr {Λ α ξ : ℕ} (hT : C.TQO Λ α) (hξ : ξ ≤ Λ) {K : Finset κ} (hK : C.CDiam K ξ)
    (hn : C.Neutral Λ K) : C.H (C.cr ξ K) = F2.indicator K := by
  by_cases hne : K.Nonempty
  · have h : K.Nonempty ∧ ∃ O, C.H O = F2.indicator K ∧
        ∀ i, O i ≠ 0 → ∀ c ∈ K, C.d (C.loc i) (C.pos c) ≤ ξ + 1 :=
      ⟨hne, hT.two K ξ hξ hK hn⟩
    rw [cr, dite_eq_left h]
    exact h.2.choose_spec.1
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    have : ¬ ((∅ : Finset κ).Nonempty ∧ ∃ O, C.H O = F2.indicator ∅ ∧
        ∀ i, O i ≠ 0 → ∀ c ∈ (∅ : Finset κ), C.d (C.loc i) (C.pos c) ≤ ξ + 1) :=
      fun h => not_nonempty_empty h.1
    rw [cr, dite_eq_right this, map_zero]
    funext c
    simp [F2.indicator_apply]

/-- An operator without syndrome near a set of small diameter is a stabilizer. -/
theorem mem_S_of_near {Λ α : ℕ} (hT : C.TQO Λ α) {y : ι → F2} (hy : C.H y = 0) {K : Finset κ}
    {r δ : ℕ} (hn : ∀ i, y i ≠ 0 → C.NearC K r (C.loc i)) (hK : C.CDiam K δ)
    (hΛ : r + δ + r ≤ Λ) : y ∈ C.S :=
  hT.one y hy fun i j hi hj => (C.diamLE_of_near hn hK i j hi hj).trans hΛ

theorem neutral_of {Λ : ℕ} {O : ι → F2} {K K' : Finset κ} (hO : C.H O = F2.indicator K) {r δ : ℕ}
    (hn : ∀ i, O i ≠ 0 → C.NearC K' r (C.loc i)) (hK : C.CDiam K' δ) (hΛ : r + δ + r ≤ Λ) :
    C.Neutral Λ K :=
  ⟨O, hO, fun i j hi hj => (C.diamLE_of_near hn hK i j hi hj).trans hΛ⟩

/-! ### The induction step of Lemma 2 -/

open Classical in
/-- **The state of the induction** at an intermediate sparse syndrome `y`, relative to the
starting state `y₀`: up to a stabilizer, `y - y₀` is an operator `A` near the defects of `y₀`,
plus a local creator for each neutral cluster of `y`, plus for each charged cluster `K` an operator
`W K` with the syndrome `K` and the initial position `O K` of `K`, supported near `O K`. -/
def Inv (Λ α ξ Ξ : ℕ) (y₀ y : ι → F2) : Prop :=
  ∃ (A : ι → F2) (W : Finset κ → ι → F2) (O : Finset κ → Finset κ),
    (∀ i, A i ≠ 0 → C.NearC (C.defects y₀) (4 * ξ + 3) (C.loc i)) ∧
    (∀ K ∈ C.part ξ Ξ (C.defects y), ¬ C.Neutral Λ K →
      ¬ C.Neutral Λ (O K) ∧ C.CDiam (O K) ξ ∧
      (∃ c₀ ∈ O K, C.NearC (C.defects y₀) (2 * ξ + 2) (C.pos c₀)) ∧
      (∀ k ∈ K, ∀ k₀ ∈ O K, C.d (C.pos k) (C.pos k₀) ≤ (α + 2) * ξ) ∧
      C.H (W K) = F2.indicator K + F2.indicator (O K) ∧
      (∀ i, W K i ≠ 0 → C.NearC (O K) ((α + 6) * ξ + 2) (C.loc i))) ∧
    y - y₀ - (A + ∑ K ∈ C.part ξ Ξ (C.defects y),
      if C.Neutral Λ K then C.cr ξ K else W K) ∈ C.S

/-- **The first step**: from the dense syndrome `y₀` to the first sparse syndrome `y₂`. A cluster
of `y₂` far from the defects of `y₀` is created by a piece of the level-`p` error alone, so it is
neutral. -/
theorem inv_first {Λ α ξ Ξ : ℕ} (hT : C.TQO Λ α) (hξ : 1 ≤ ξ) (hΞ : (α + 13) * ξ ≤ Ξ)
    (hΛ : (2 * α + 13) * ξ + 4 ≤ Λ) {y₀ y₂ E : ι → F2} (hsp : C.Sparse ξ Ξ (C.defects y₂))
    (hE : y₂ - y₀ - E ∈ C.S)
    (hEn : ∀ i, E i ≠ 0 → C.NearC (C.defects y₀ ∪ C.defects y₂) ξ (C.loc i)) :
    C.Inv Λ α ξ Ξ y₀ y₂ := by
  classical
  set D₀ := C.defects y₀ with hD₀
  set P := C.part ξ Ξ (C.defects y₂) with hP
  have hΞ' : 13 * ξ ≤ Ξ := le_trans (Nat.mul_le_mul_right _ (by omega)) hΞ
  have hsep := fun {K K'} hK hK' hne {k k'} hk hk' =>
    part_sep hsp (by omega) (K := K) (K' := K') hK hK' hne (k := k) (k' := k') hk hk'
  let near : Finset κ → Prop := fun K => ∃ k ∈ K, C.NearC D₀ (2 * ξ + 2) (C.pos k)
  have hfar : ∀ K, ¬ near K → ∀ k ∈ K, ∀ c ∈ D₀, 2 * ξ + 3 ≤ C.d (C.pos k) (C.pos c) := by
    intro K hK k hk c hc
    by_contra hlt
    exact hK ⟨k, hk, c, hc, by omega⟩
  let Pf := P.filter fun K => ¬ near K
  let R : Option (Finset κ) → X → Prop := fun g x => match g with
    | none => C.NearC D₀ ξ x ∨ ∃ K ∈ P, near K ∧ C.NearC K ξ x
    | some K => C.NearC K ξ x
  let G : Finset (Option (Finset κ)) := insert none (Pf.image some)
  have hG : ∀ g ∈ G, g = none ∨ ∃ K ∈ Pf, g = some K := by
    intro g hg
    rcases mem_insert.1 hg with rfl | hg
    · exact Or.inl rfl
    · obtain ⟨K, hK, rfl⟩ := mem_image.1 hg
      exact Or.inr ⟨K, hK, rfl⟩
  -- a cluster far from `D₀` is far from every other region
  have hsep1 : ∀ g ∈ G, ∀ K ∈ Pf, g ≠ some K → ∀ x x', R g x → R (some K) x' → 3 ≤ C.d x x' := by
    intro g hg K hK hne x x' hx hx'
    obtain ⟨hKP, hKn⟩ := mem_filter.1 hK
    rcases hG g hg with rfl | ⟨K₁, hK₁, rfl⟩
    · rcases hx with hx | ⟨K₁, hK₁, hn₁, hx⟩
      · refine C.far_of_near hx hx' fun a ha b hb => ?_
        have := hfar K hKn b hb a ha
        rw [C.d_symm]; omega
      · have hne' : K₁ ≠ K := fun h => hKn (h ▸ hn₁)
        exact C.far_of_near hx hx' fun a ha b hb => by
          have := hsep hK₁ hKP hne' ha hb; nlinarith
    · have hne' : K₁ ≠ K := fun h => hne (by rw [h])
      exact C.far_of_near hx hx' fun a ha b hb => by
        have := hsep (mem_filter.1 hK₁).1 hKP hne' ha hb; nlinarith
  have hRsep : ∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → ∀ x x', R g x → R g' x' → 3 ≤ C.d x x' := by
    intro g hg g' hg' hne x x' hx hx'
    rcases hG g' hg' with rfl | ⟨K', hK', rfl⟩
    · rcases hG g hg with rfl | ⟨K, hK, rfl⟩
      · exact absurd rfl hne
      · rw [C.d_symm]
        exact hsep1 none (mem_insert_self _ _) K hK (by simp) x' x hx' hx
    · exact hsep1 g hg K' hK' hne x x' hx hx'
  have hcov0 : ∀ x c, c ∈ D₀ ∨ c ∈ C.defects y₂ → C.d x (C.pos c) ≤ ξ → ∃ g ∈ G, R g x := by
    intro x c hc hxc
    rcases hc with hc | hc
    · exact ⟨none, mem_insert_self _ _, Or.inl ⟨c, hc, hxc⟩⟩
    · obtain ⟨K, hK, hcK⟩ := (part_cover hsp c).1 hc
      by_cases hn : near K
      · exact ⟨none, mem_insert_self _ _, Or.inr ⟨K, hK, hn, c, hcK, hxc⟩⟩
      · exact ⟨some K, mem_insert_of_mem (mem_image.2 ⟨K, mem_filter.2 ⟨hK, hn⟩, rfl⟩),
          c, hcK, hxc⟩
  have hcovq : ∀ i, E i ≠ 0 → ∃ g ∈ G, R g (C.loc i) := by
    intro i hi
    obtain ⟨c, hc, hic⟩ := hEn i hi
    exact hcov0 _ c (mem_union.1 hc) hic
  have hcovc : ∀ c, C.H E c ≠ 0 → ∃ g ∈ G, R g (C.pos c) := fun c hc =>
    hcov0 _ c (C.mem_defects_or hE hc) (by rw [C.d_self]; omega)
  have hpiece := fun {g} (hg : g ∈ G) => C.H_piece G R hRsep hcovq hcovc hg
  -- the far clusters are neutral, and their pieces are stabilizers up to local creators
  have hfarH : ∀ K ∈ Pf, C.H (C.restr (R (some K)) E) = F2.indicator ∅ + F2.indicator K := by
    intro K hK
    obtain ⟨hKP, hKn⟩ := mem_filter.1 hK
    refine C.piece_eq_ind hE (hpiece (mem_insert_of_mem (mem_image.2 ⟨K, hK, rfl⟩)))
      (fun c hc => ?_) (fun c hc => ?_) ?_
    · simp only [notMem_empty, iff_false]
      intro hc0
      obtain ⟨k, hk, hck⟩ := hc
      have := hfar K hKn k hk c hc0
      rw [C.d_symm] at this
      omega
    · constructor
      · intro hc2
        obtain ⟨K₁, hK₁, hcK₁⟩ := (part_cover hsp c).1 hc2
        by_contra hcK
        obtain ⟨k, hk, hck⟩ := hc
        have hne : K₁ ≠ K := fun h => hcK (h ▸ hcK₁)
        have := hsep hK₁ hKP hne hcK₁ hk
        nlinarith
      · intro hcK
        exact part_mem hsp hKP hcK
    · rintro c (hc | hc)
      · exact absurd hc (notMem_empty c)
      · exact NearC.self C hc ξ
  have hfarN : ∀ K ∈ Pf, C.Neutral Λ K := by
    intro K hK
    refine C.neutral_of (O := C.restr (R (some K)) E) (K' := K) (r := ξ) (δ := ξ) ?_ ?_
      (part_diam hsp (mem_filter.1 hK).1) (by nlinarith)
    · rw [hfarH K hK]
      funext c
      simp [F2.indicator_apply]
    · intro i hi
      exact (C.restr_ne hi).1
  have hEsum : E = C.restr (R none) E + ∑ K ∈ Pf, C.restr (R (some K)) E := by
    have := C.sum_restr G R (fun g hg g' hg' hne x hx hx' => by
      have := hRsep g hg g' hg' hne x x hx hx'; rw [C.d_self] at this; omega) hcovq
    rw [sum_insert (by simp), sum_image (fun _ _ _ _ h => Option.some_injective _ h)] at this
    exact this.symm
  have hch : ∀ K ∈ P, ¬ C.Neutral Λ K → near K := fun K hK hn => by
    by_contra h
    exact hn (hfarN K (mem_filter.2 ⟨hK, h⟩))
  have hstab : ∀ K ∈ Pf, C.restr (R (some K)) E - C.cr ξ K ∈ C.S := by
    intro K hK
    have hKP := (mem_filter.1 hK).1
    refine C.mem_S_of_near hT (K := K) (r := ξ + 1) (δ := ξ) ?_ (fun i hi => ?_)
      (part_diam hsp hKP) (by nlinarith)
    · rw [map_sub, hfarH K hK, C.H_cr hT (by nlinarith) (part_diam hsp hKP) (hfarN K hK)]
      funext c
      simp [F2.indicator_apply]
    · rcases ne_zero_of_sub hi with hi | hi
      · exact ((C.restr_ne hi).1 : C.NearC K ξ _).mono C (by omega)
      · exact C.cr_near ξ K i hi
  have hsplit : (∑ K ∈ P, if C.Neutral Λ K then C.cr ξ K else (0 : ι → F2)) =
      ∑ K ∈ P.filter (fun K => near K ∧ C.Neutral Λ K), C.cr ξ K + ∑ K ∈ Pf, C.cr ξ K := by
    rw [← sum_filter, ← sum_filter_add_sum_filter_not (P.filter fun K => C.Neutral Λ K) near,
      filter_filter, filter_filter]
    congr 1
    · congr 1
      ext K
      simp only [mem_filter]
      tauto
    · congr 1
      ext K
      simp only [mem_filter, Pf]
      constructor
      · rintro ⟨hK, -, hn⟩
        exact ⟨hK, hn⟩
      · rintro ⟨hK, hn⟩
        exact ⟨hK, hfarN K (mem_filter.2 ⟨hK, hn⟩), hn⟩
  refine ⟨C.restr (R none) E - ∑ K ∈ P.filter (fun K => near K ∧ C.Neutral Λ K), C.cr ξ K,
    fun _ => 0, id, ?_, ?_, ?_⟩
  · intro i hi
    rcases ne_zero_of_sub hi with hi | hi
    · obtain ⟨hR, -⟩ := C.restr_ne hi
      rcases hR with hR | ⟨K, hK, ⟨k, hk, c, hc, hkc⟩, k', hk', hik'⟩
      · exact hR.mono C (by omega)
      · refine ⟨c, hc, ?_⟩
        have := C.d_tri3 (C.loc i) (C.pos k') (C.pos k) (C.pos c)
        have := part_diam hsp hK k' hk' k hk
        omega
    · obtain ⟨K, hK, hiK⟩ := ne_zero_of_sum hi
      obtain ⟨hKP, ⟨k, hk, c, hc, hkc⟩, -⟩ := mem_filter.1 hK
      obtain ⟨k', hk', hik'⟩ := C.cr_near ξ K i hiK
      refine ⟨c, hc, ?_⟩
      have := C.d_tri3 (C.loc i) (C.pos k') (C.pos k) (C.pos c)
      have := part_diam hsp hKP k' hk' k hk
      omega
  · intro K hK hn
    obtain ⟨k, hk, hkn⟩ := hch K hK hn
    refine ⟨hn, part_diam hsp hK, ⟨k, hk, hkn⟩, fun a ha b hb => ?_, ?_,
      fun i hi => absurd rfl hi⟩
    · exact (part_diam hsp hK a ha b hb).trans (by nlinarith)
    · rw [map_zero]
      exact (F2.vec_add_self (F2.indicator K)).symm
  · rw [hsplit]
    rw [show y₂ - y₀ - (C.restr (R none) E - ∑ K ∈ P.filter (fun K => near K ∧ C.Neutral Λ K),
        C.cr ξ K + (∑ K ∈ P.filter (fun K => near K ∧ C.Neutral Λ K), C.cr ξ K +
        ∑ K ∈ Pf, C.cr ξ K)) = (y₂ - y₀ - E) + (E - (C.restr (R none) E +
        ∑ K ∈ Pf, C.restr (R (some K)) E)) +
        ∑ K ∈ Pf, (C.restr (R (some K)) E - C.cr ξ K) by rw [sum_sub_distrib]; abel]
    rw [← hEsum, sub_self, add_zero]
    exact C.S.add_mem hE (C.S.sum_mem hstab)

/-- Two clusters at consecutive times are linked if they come within `2 ξ + 2`. -/
def Linked (ξ : ℕ) (K K' : Finset κ) : Prop :=
  ∃ k ∈ K, ∃ k' ∈ K', C.d (C.pos k) (C.pos k') ≤ 2 * ξ + 2

theorem cdiam_union_of_linked {ξ : ℕ} {K K' : Finset κ} (hK : C.CDiam K ξ) (hK' : C.CDiam K' ξ)
    (hl : C.Linked ξ K K') : C.CDiam (K ∪ K') (4 * ξ + 2) := by
  obtain ⟨a, ha, a', ha', haa⟩ := hl
  intro c hc c' hc'
  rcases mem_union.1 hc with hc | hc <;> rcases mem_union.1 hc' with hc' | hc'
  · have := hK c hc c' hc'; omega
  · have := C.d_tri3 (C.pos c) (C.pos a) (C.pos a') (C.pos c')
    have := hK c hc a ha; have := hK' a' ha' c' hc'; omega
  · have := C.d_tri3 (C.pos c) (C.pos a') (C.pos a) (C.pos c')
    have := hK' c hc a' ha'; have := hK a ha c' hc'
    have := C.d_symm (C.pos a') (C.pos a); omega
  · have := hK' c hc c' hc'; omega

omit [DecidableEq κ] in
theorem not_linked {ξ : ℕ} {K K' : Finset κ} (h : ¬ C.Linked ξ K K') :
    ∀ a ∈ K, ∀ b ∈ K', ξ + ξ + 3 ≤ C.d (C.pos a) (C.pos b) := by
  intro a ha b hb
  by_contra hlt
  exact h ⟨a, ha, b, hb, by omega⟩

omit [Fintype ι] [Fintype κ] in
private def midRegion (ξ : ℕ) (P' : Finset (Finset κ)) : Finset κ ⊕ Finset κ → X → Prop
  | .inl K, x => C.NearC K ξ x ∨ ∃ K' ∈ P', C.Linked ξ K K' ∧ C.NearC K' ξ x
  | .inr K', x => C.NearC K' ξ x

private theorem linked_unique_right {ξ Ξ : ℕ} {D₁ D₂ : Finset κ} (hξ : 1 ≤ ξ) (hΞ' : 13 * ξ ≤ Ξ)
    (hsp₁ : C.Sparse ξ Ξ D₁) (hsp₂ : C.Sparse ξ Ξ D₂) :
    ∀ ⦃K K₁ K₂ : Finset κ⦄, K ∈ C.part ξ Ξ D₁ → K₁ ∈ C.part ξ Ξ D₂ → K₂ ∈ C.part ξ Ξ D₂ →
      C.Linked ξ K K₁ → C.Linked ξ K K₂ → K₁ = K₂ := by
  intro K K₁ K₂ hK hK₁ hK₂ ⟨a, ha, b, hb, hab⟩ ⟨a', ha', b', hb', hab'⟩
  by_contra hne
  have := part_sep hsp₂ (by omega) hK₁ hK₂ hne hb hb'
  have := C.d_tri3 (C.pos b) (C.pos a) (C.pos a') (C.pos b')
  have := part_diam hsp₁ hK a ha a' ha'
  have := C.d_symm (C.pos b) (C.pos a)
  nlinarith

private theorem linked_unique_left {ξ Ξ : ℕ} {D₁ D₂ : Finset κ} (hξ : 1 ≤ ξ) (hΞ' : 13 * ξ ≤ Ξ)
    (hsp₁ : C.Sparse ξ Ξ D₁) (hsp₂ : C.Sparse ξ Ξ D₂) :
    ∀ ⦃K₁ K₂ K' : Finset κ⦄, K₁ ∈ C.part ξ Ξ D₁ → K₂ ∈ C.part ξ Ξ D₁ → K' ∈ C.part ξ Ξ D₂ →
      C.Linked ξ K₁ K' → C.Linked ξ K₂ K' → K₁ = K₂ := by
  intro K₁ K₂ K' hK₁ hK₂ hK' ⟨a, ha, b, hb, hab⟩ ⟨a', ha', b', hb', hab'⟩
  by_contra hne
  have := part_sep hsp₁ (by omega) hK₁ hK₂ hne ha ha'
  have := C.d_tri3 (C.pos a) (C.pos b) (C.pos b') (C.pos a')
  have := part_diam hsp₂ hK' b hb b' hb'
  have := C.d_symm (C.pos b') (C.pos a')
  nlinarith

open Classical in
private theorem midRegion_sep {ξ Ξ : ℕ} {D₁ D₂ : Finset κ} (hξ : 1 ≤ ξ) (hΞ' : 13 * ξ ≤ Ξ)
    (hsp₁ : C.Sparse ξ Ξ D₁) (hsp₂ : C.Sparse ξ Ξ D₂) :
    let P := C.part ξ Ξ D₁
    let P' := C.part ξ Ξ D₂
    let Pu' := P'.filter fun K' => ¬ ∃ K ∈ P, C.Linked ξ K K'
    ∀ g ∈ P.disjSum Pu', ∀ g' ∈ P.disjSum Pu', g ≠ g' → ∀ x x',
      C.midRegion ξ P' g x → C.midRegion ξ P' g' x' → 3 ≤ C.d x x' := by
  classical
  intro P P' Pu' g hg g' hg' hne x x' hx hx'
  have hsepP : ∀ {K K₂}, K ∈ P → K₂ ∈ P → K ≠ K₂ → ∀ a ∈ K, ∀ b ∈ K₂,
      2 * ξ + 3 ≤ C.d (C.pos a) (C.pos b) := fun hK hK₂ hne a ha b hb => by
    have := part_sep hsp₁ (by omega) hK hK₂ hne ha hb; omega
  have hsepP' : ∀ {K K₂}, K ∈ P' → K₂ ∈ P' → K ≠ K₂ → ∀ a ∈ K, ∀ b ∈ K₂,
      2 * ξ + 3 ≤ C.d (C.pos a) (C.pos b) := fun hK hK₂ hne a ha b hb => by
    have := part_sep hsp₂ (by omega) hK hK₂ hne ha hb; omega
  have hu2 := C.linked_unique_left hξ hΞ' hsp₁ hsp₂
  rcases g with K | K <;> rcases g' with K₂ | K₂
  · simp only [inl_mem_disjSum] at hg hg'
    have hne : K ≠ K₂ := fun h => hne (by rw [h])
    rcases hx with hx | ⟨K', hK', hl, hx⟩ <;> rcases hx' with hx' | ⟨K₂', hK₂', hl₂, hx'⟩
    · exact C.far_of_near hx hx' fun a ha b hb => by have := hsepP hg hg' hne a ha b hb; omega
    · refine C.far_of_near hx hx' (C.not_linked fun hl' => hne ?_)
      exact hu2 hg hg' hK₂' hl' hl₂
    · refine C.far_of_near hx hx' fun a ha b hb => ?_
      have := C.not_linked (ξ := ξ) (K := K₂) (K' := K') (fun hl' => hne (hu2 hg hg' hK' hl hl'))
        b hb a ha
      rw [C.d_symm]; omega
    · have hne' : K' ≠ K₂' := fun h => hne (hu2 hg hg' hK₂' (h ▸ hl) hl₂)
      exact C.far_of_near hx hx' fun a ha b hb => by
        have := hsepP' hK' hK₂' hne' a ha b hb; omega
  · simp only [inl_mem_disjSum, inr_mem_disjSum] at hg hg'
    obtain ⟨hK₂, hK₂u⟩ := mem_filter.1 hg'
    rcases hx with hx | ⟨K', hK', hl, hx⟩
    · exact C.far_of_near hx hx' (C.not_linked fun hl' => hK₂u ⟨K, hg, hl'⟩)
    · have hne' : K' ≠ K₂ := fun h => hK₂u ⟨K, hg, h ▸ hl⟩
      exact C.far_of_near hx hx' fun a ha b hb => by
        have := hsepP' hK' hK₂ hne' a ha b hb; omega
  · simp only [inl_mem_disjSum, inr_mem_disjSum] at hg hg'
    obtain ⟨hK, hKu⟩ := mem_filter.1 hg
    rw [C.d_symm]
    rcases hx' with hx' | ⟨K', hK', hl, hx'⟩
    · exact C.far_of_near hx' hx (C.not_linked fun hl' => hKu ⟨K₂, hg', hl'⟩)
    · have hne' : K' ≠ K := fun h => hKu ⟨K₂, hg', h ▸ hl⟩
      exact C.far_of_near hx' hx fun a ha b hb => by
        have := hsepP' hK' hK hne' a ha b hb; omega
  · simp only [inr_mem_disjSum] at hg hg'
    have hne : K ≠ K₂ := fun h => hne (by rw [h])
    exact C.far_of_near hx hx' fun a ha b hb => by
      have := hsepP' (mem_filter.1 hg).1 (mem_filter.1 hg').1 hne a ha b hb; omega

private theorem H_midPiece_cases {ξ Ξ : ℕ} {y₁ y₂ E : ι → F2} (hξ : 1 ≤ ξ) (hΞ' : 13 * ξ ≤ Ξ)
    (hsp₁ : C.Sparse ξ Ξ (C.defects y₁)) (hsp₂ : C.Sparse ξ Ξ (C.defects y₂))
    (hE : y₂ - y₁ - E ∈ C.S)
    (hEn : ∀ i, E i ≠ 0 → C.NearC (C.defects y₁ ∪ C.defects y₂) ξ (C.loc i)) :
    let P := C.part ξ Ξ (C.defects y₁)
    let P' := C.part ξ Ξ (C.defects y₂)
    let R := C.midRegion ξ P'
    (∀ K ∈ P, ∀ K' ∈ P', C.Linked ξ K K' →
      C.H (C.restr (R (.inl K)) E) = F2.indicator K + F2.indicator K') ∧
    (∀ K ∈ P, (¬ ∃ K' ∈ P', C.Linked ξ K K') →
      C.H (C.restr (R (.inl K)) E) = F2.indicator K + F2.indicator ∅) ∧
    (∀ K' ∈ P', (¬ ∃ K ∈ P, C.Linked ξ K K') →
      C.H (C.restr (R (.inr K')) E) = F2.indicator ∅ + F2.indicator K') := by
  classical
  intro P P' R
  have hsepP : ∀ {K K₂}, K ∈ P → K₂ ∈ P → K ≠ K₂ → ∀ a ∈ K, ∀ b ∈ K₂,
      2 * ξ + 3 ≤ C.d (C.pos a) (C.pos b) := fun hK hK₂ hne a ha b hb => by
    have := part_sep hsp₁ (by omega) hK hK₂ hne ha hb; omega
  have hsepP' : ∀ {K K₂}, K ∈ P' → K₂ ∈ P' → K ≠ K₂ → ∀ a ∈ K, ∀ b ∈ K₂,
      2 * ξ + 3 ≤ C.d (C.pos a) (C.pos b) := fun hK hK₂ hne a ha b hb => by
    have := part_sep hsp₂ (by omega) hK hK₂ hne ha hb; omega
  have hu1 := C.linked_unique_right hξ hΞ' hsp₁ hsp₂
  have hu2 := C.linked_unique_left hξ hΞ' hsp₁ hsp₂
  let Pu' := P'.filter fun K' => ¬ ∃ K ∈ P, C.Linked ξ K K'
  let G : Finset (Finset κ ⊕ Finset κ) := P.disjSum Pu'
  have hRsep := C.midRegion_sep hξ hΞ' hsp₁ hsp₂
  have hcov0 : ∀ x c, c ∈ C.defects y₁ ∨ c ∈ C.defects y₂ → C.d x (C.pos c) ≤ ξ →
      ∃ g ∈ G, R g x := by
    intro x c hc hxc
    rcases hc with hc | hc
    · obtain ⟨K, hK, hcK⟩ := (part_cover hsp₁ c).1 hc
      exact ⟨.inl K, by simpa [G] using hK, Or.inl ⟨c, hcK, hxc⟩⟩
    · obtain ⟨K', hK', hcK'⟩ := (part_cover hsp₂ c).1 hc
      by_cases hl : ∃ K ∈ P, C.Linked ξ K K'
      · obtain ⟨K, hK, hl⟩ := hl
        exact ⟨.inl K, by simpa [G] using hK, Or.inr ⟨K', hK', hl, c, hcK', hxc⟩⟩
      · exact ⟨.inr K', inr_mem_disjSum.2 (mem_filter.2 ⟨hK', hl⟩), c, hcK', hxc⟩
  have hcovq : ∀ i, E i ≠ 0 → ∃ g ∈ G, R g (C.loc i) := by
    intro i hi
    obtain ⟨c, hc, hic⟩ := hEn i hi
    exact hcov0 _ c (mem_union.1 hc) hic
  have hcovc : ∀ c, C.H E c ≠ 0 → ∃ g ∈ G, R g (C.pos c) := fun c hc =>
    hcov0 _ c (C.mem_defects_or hE hc) (by rw [C.d_self]; omega)
  have hpiece := fun {g} (hg : g ∈ G) => C.H_piece G R hRsep hcovq hcovc hg
  refine ⟨?_, ?_, ?_⟩
  · intro K hK K' hK' hl
    refine C.piece_eq_ind hE (hpiece (g := .inl K) (by simpa [G] using hK)) (fun c hc => ?_)
      (fun c hc => ?_) ?_
    · constructor
      · intro hc1
        obtain ⟨K₁, hK₁, hcK₁⟩ := (part_cover hsp₁ c).1 hc1
        by_contra hcK
        have hne : K₁ ≠ K := fun h => hcK (h ▸ hcK₁)
        rcases hc with ⟨k, hk, hck⟩ | ⟨K₂, hK₂, hl₂, k, hk, hck⟩
        · have := hsepP hK₁ hK hne c hcK₁ k hk; omega
        · exact hne (hu2 hK₁ hK hK₂ ⟨c, hcK₁, k, hk, by omega⟩ hl₂)
      · exact part_mem hsp₁ hK
    · constructor
      · intro hc2
        obtain ⟨K₂, hK₂, hcK₂⟩ := (part_cover hsp₂ c).1 hc2
        rcases hc with ⟨k, hk, hck⟩ | ⟨K₃, hK₃, hl₃, k, hk, hck⟩
        · have hl₂ : C.Linked ξ K K₂ := ⟨k, hk, c, hcK₂, by rw [C.d_symm]; omega⟩
          rwa [hu1 hK hK' hK₂ hl hl₂]
        · have h3 : K₃ = K' := hu1 hK hK₃ hK' hl₃ hl
          subst h3
          by_contra hcK
          have hne : K₂ ≠ K₃ := fun h => hcK (h ▸ hcK₂)
          have := hsepP' hK₂ hK₃ hne c hcK₂ k hk; omega
      · exact part_mem hsp₂ hK'
    · rintro c (hc | hc)
      · exact Or.inl (NearC.self C hc ξ)
      · exact Or.inr ⟨K', hK', hl, NearC.self C hc ξ⟩
  · intro K hK hnl
    refine C.piece_eq_ind hE (hpiece (g := .inl K) (by simpa [G] using hK)) (fun c hc => ?_)
      (fun c hc => ?_) ?_
    · constructor
      · intro hc1
        obtain ⟨K₁, hK₁, hcK₁⟩ := (part_cover hsp₁ c).1 hc1
        by_contra hcK
        have hne : K₁ ≠ K := fun h => hcK (h ▸ hcK₁)
        rcases hc with ⟨k, hk, hck⟩ | ⟨K₂, hK₂, hl₂, -⟩
        · have := hsepP hK₁ hK hne c hcK₁ k hk; omega
        · exact hnl ⟨K₂, hK₂, hl₂⟩
      · exact part_mem hsp₁ hK
    · simp only [notMem_empty, iff_false]
      intro hc2
      obtain ⟨K₂, hK₂, hcK₂⟩ := (part_cover hsp₂ c).1 hc2
      rcases hc with ⟨k, hk, hck⟩ | ⟨K₃, hK₃, hl₃, -⟩
      · exact hnl ⟨K₂, hK₂, k, hk, c, hcK₂, by rw [C.d_symm]; omega⟩
      · exact hnl ⟨K₃, hK₃, hl₃⟩
    · rintro c (hc | hc)
      · exact Or.inl (NearC.self C hc ξ)
      · exact absurd hc (notMem_empty c)
  · intro K' hK'P hK'u
    have hK' : K' ∈ Pu' := mem_filter.2 ⟨hK'P, hK'u⟩
    refine C.piece_eq_ind hE (hpiece (g := .inr K') (by simpa [G, Pu'] using hK'))
      (fun c hc => ?_) (fun c hc => ?_) ?_
    · simp only [notMem_empty, iff_false]
      intro hc1
      obtain ⟨K₁, hK₁, hcK₁⟩ := (part_cover hsp₁ c).1 hc1
      obtain ⟨k, hk, hck⟩ := hc
      exact hK'u ⟨K₁, hK₁, c, hcK₁, k, hk, by omega⟩
    · constructor
      · intro hc2
        obtain ⟨K₂, hK₂, hcK₂⟩ := (part_cover hsp₂ c).1 hc2
        by_contra hcK
        have hne : K₂ ≠ K' := fun h => hcK (h ▸ hcK₂)
        obtain ⟨k, hk, hck⟩ := hc
        have := hsepP' hK₂ hK'P hne c hcK₂ k hk; omega
      · exact part_mem hsp₂ hK'P
    · rintro c (hc | hc)
      · exact absurd hc (notMem_empty c)
      · exact NearC.self C hc ξ

private theorem mid_charged_step {Λ α ξ Ξ : ℕ} (hT : C.TQO Λ α) (hξ : 1 ≤ ξ)
    (hΞ' : 13 * ξ ≤ Ξ) (hΛ : (2 * α + 13) * ξ + 4 ≤ Λ) {y₀ y₁ y₂ E : ι → F2}
    (hsp₁ : C.Sparse ξ Ξ (C.defects y₁)) (hsp₂ : C.Sparse ξ Ξ (C.defects y₂))
    {K K' O : Finset κ} {W : ι → F2} (hK : K ∈ C.part ξ Ξ (C.defects y₁))
    (hK' : K' ∈ C.part ξ Ξ (C.defects y₂)) (hbl : C.Linked ξ K K')
    (hHl : C.H (C.restr (C.midRegion ξ (C.part ξ Ξ (C.defects y₂)) (.inl K)) E) =
      F2.indicator K + F2.indicator K')
    (hO1 : ¬ C.Neutral Λ O) (hO2 : C.CDiam O ξ)
    (hc₀ : ∃ c₀ ∈ O, C.NearC (C.defects y₀) (2 * ξ + 2) (C.pos c₀))
    (hclose : ∀ a ∈ K, ∀ b ∈ O, C.d (C.pos a) (C.pos b) ≤ (α + 2) * ξ)
    (hWH : C.H W = F2.indicator K + F2.indicator O)
    (hWn : ∀ i, W i ≠ 0 → C.NearC O ((α + 6) * ξ + 2) (C.loc i)) :
    let W' := W + C.restr (C.midRegion ξ (C.part ξ Ξ (C.defects y₂)) (.inl K)) E
    ¬ C.Neutral Λ O ∧ C.CDiam O ξ ∧
      (∃ c₀ ∈ O, C.NearC (C.defects y₀) (2 * ξ + 2) (C.pos c₀)) ∧
      (∀ a ∈ K', ∀ b ∈ O, C.d (C.pos a) (C.pos b) ≤ (α + 2) * ξ) ∧
      C.H W' = F2.indicator K' + F2.indicator O ∧
      ∀ i, W' i ≠ 0 → C.NearC O ((α + 6) * ξ + 2) (C.loc i) := by
  classical
  intro W'
  obtain ⟨c₀, hc₀, hc₀n⟩ := hc₀
  have hR1 : (α + 6) * ξ + 2 + ξ + ((α + 6) * ξ + 2) ≤ Λ := by nlinarith
  have hW'H : C.H W' = F2.indicator K' + F2.indicator O := by
    simp only [W']
    rw [map_add, hWH, hHl, add_add_add_comm, F2.vec_add_self, zero_add, add_comm]
  have hW'n : ∀ i, W' i ≠ 0 → C.NearC O ((α + 6) * ξ + 2) (C.loc i) := by
    intro i hi
    rcases F2.ne_zero_or_ne_zero_of_add_apply hi with hi | hi
    · exact hWn i hi
    · refine ⟨c₀, hc₀, ?_⟩
      have e : (α + 6) * ξ = (α + 2) * ξ + 4 * ξ := by ring
      rcases (C.restr_ne hi).1 with ⟨k, hk, h⟩ | ⟨K₂, hK₂, hl₂, k, hk, h⟩
      · have := C.d_tri (C.loc i) (C.pos k) (C.pos c₀)
        have := hclose k hk c₀ hc₀
        omega
      · have := C.linked_unique_right hξ hΞ' hsp₁ hsp₂ hK hK₂ hK' hl₂ hbl
        subst this
        obtain ⟨a, ha, a', ha', haa⟩ := hbl
        have := C.d_tri3 (C.loc i) (C.pos k) (C.pos a') (C.pos a)
        have := C.d_tri (C.loc i) (C.pos a) (C.pos c₀)
        have := part_diam hsp₂ hK₂ k hk a' ha'
        have := C.d_symm (C.pos a) (C.pos a')
        have := hclose a ha c₀ hc₀
        omega
  refine ⟨hO1, hO2, ⟨c₀, hc₀, hc₀n⟩, ?_, hW'H, hW'n⟩
  intro k' hk' k₀ hk₀
  by_contra hlt
  push Not at hlt
  apply hO1
  have hdiamW : C.DiamLE W' Λ := fun i j hi hj =>
    (C.diamLE_of_near hW'n hO2 i j hi hj).trans hR1
  obtain ⟨O'', hO''H, hO''d⟩ := hT.noStrings W' O K' ξ hdiamW
    (fun c hc => by
      rw [hW'H, Pi.add_apply, F2.indicator_apply, F2.indicator_apply] at hc
      by_contra hn
      push Not at hn
      rw [ite_eq_right hn.2, ite_eq_right hn.1, add_zero] at hc
      exact hc rfl) hO2 (part_diam hsp₂ hK')
    (fun c₁ hc₁ c₂ hc₂ => by
      have := C.d_tri3 (C.pos k') (C.pos c₂) (C.pos c₁) (C.pos k₀)
      have := part_diam hsp₂ hK' k' hk' c₂ hc₂
      have := hO2 c₁ hc₁ k₀ hk₀
      have := C.d_symm (C.pos c₂) (C.pos c₁)
      have e : (α + 2) * ξ = α * ξ + 2 * ξ := by ring
      omega)
  refine ⟨O'', ?_, hO''d⟩
  rw [hO''H]
  funext c
  rw [F2.indicator_apply]
  split_ifs with hc
  · rw [hW'H, Pi.add_apply, F2.indicator_apply, F2.indicator_apply, ite_eq_left hc]
    have : c ∉ K' := by
      intro hcK
      have := part_diam hsp₂ hK' k' hk' c hcK
      have := hO2 c hc k₀ hk₀
      have := C.d_tri (C.pos k') (C.pos c) (C.pos k₀)
      have e : (α + 2) * ξ = α * ξ + 2 * ξ := by ring
      omega
    rw [ite_eq_right this, zero_add]
  · rfl

/-- **The middle step**: from one sparse syndrome `y₁` to the next one `y₂`. The clusters are
matched; a charged cluster stays charged and, by the no-strings rule, within `(α + 2) ξ` of its
initial position. -/
theorem inv_mid {Λ α ξ Ξ : ℕ} (hT : C.TQO Λ α) (hξ : 1 ≤ ξ) (hΞ : (α + 13) * ξ ≤ Ξ)
    (hΛ : (2 * α + 13) * ξ + 4 ≤ Λ) {y₀ y₁ y₂ E : ι → F2} (hinv : C.Inv Λ α ξ Ξ y₀ y₁)
    (hsp₁ : C.Sparse ξ Ξ (C.defects y₁)) (hsp₂ : C.Sparse ξ Ξ (C.defects y₂))
    (hE : y₂ - y₁ - E ∈ C.S)
    (hEn : ∀ i, E i ≠ 0 → C.NearC (C.defects y₁ ∪ C.defects y₂) ξ (C.loc i)) :
    C.Inv Λ α ξ Ξ y₀ y₂ := by
  classical
  obtain ⟨A, W, O, hA, hW, hmem⟩ := hinv
  set P := C.part ξ Ξ (C.defects y₁) with hP
  set P' := C.part ξ Ξ (C.defects y₂) with hP'
  have hΞ' : 13 * ξ ≤ Ξ := le_trans (Nat.mul_le_mul_right _ (by omega)) hΞ
  have hu1 := C.linked_unique_right hξ hΞ' hsp₁ hsp₂
  have hu2 := C.linked_unique_left hξ hΞ' hsp₁ hsp₂
  let lk : Finset κ → Prop := fun K => ∃ K' ∈ P', C.Linked ξ K K'
  let lk' : Finset κ → Prop := fun K' => ∃ K ∈ P, C.Linked ξ K K'
  let Pu' := P'.filter fun K' => ¬ lk' K'
  let R := C.midRegion ξ P'
  let G : Finset (Finset κ ⊕ Finset κ) := P.disjSum Pu'
  have hRsep := C.midRegion_sep hξ hΞ' hsp₁ hsp₂
  have hcovq : ∀ i, E i ≠ 0 → ∃ g ∈ G, R g (C.loc i) := by
    intro i hi
    obtain ⟨c, hc, hic⟩ := hEn i hi
    rcases mem_union.1 hc with hc | hc
    · obtain ⟨K, hK, hcK⟩ := (part_cover hsp₁ c).1 hc
      exact ⟨.inl K, by simpa [G] using hK, Or.inl ⟨c, hcK, hic⟩⟩
    · obtain ⟨K', hK', hcK'⟩ := (part_cover hsp₂ c).1 hc
      by_cases hl : lk' K'
      · obtain ⟨K, hK, hl⟩ := hl
        exact ⟨.inl K, by simpa [G] using hK, Or.inr ⟨K', hK', hl, c, hcK', hic⟩⟩
      · exact ⟨.inr K', by simpa [G, Pu'] using ⟨hK', hl⟩, c, hcK', hic⟩
  obtain ⟨hHl, hHu, hHr'⟩ := C.H_midPiece_cases hξ hΞ' hsp₁ hsp₂ hE hEn
  have hHr : ∀ K' ∈ Pu', C.H (C.restr (R (.inr K')) E) = F2.indicator ∅ + F2.indicator K' :=
    fun K' hK' => hHr' K' (mem_filter.1 hK').1 (mem_filter.1 hK').2
  have hξΛ : ξ + 1 + (4 * ξ + 2) + (ξ + 1) ≤ Λ := by nlinarith
  -- the supports of the pieces
  have hnl : ∀ K ∈ P, ∀ K' ∈ P', C.Linked ξ K K' → ∀ i, C.restr (R (.inl K)) E i ≠ 0 →
      C.NearC (K ∪ K') (ξ + 1) (C.loc i) := by
    intro K hK K' hK' hl i hi
    rcases (C.restr_ne hi).1 with ⟨c, hc, h⟩ | ⟨K₂, hK₂, hl₂, c, hc, h⟩
    · exact ⟨c, mem_union_left _ hc, by omega⟩
    · have := hu1 hK hK₂ hK' hl₂ hl
      subst this
      exact ⟨c, mem_union_right _ hc, by omega⟩
  have hnu : ∀ K ∈ P, ¬ lk K → ∀ i, C.restr (R (.inl K)) E i ≠ 0 → C.NearC K (ξ + 1) (C.loc i) := by
    intro K hK hK' i hi
    rcases (C.restr_ne hi).1 with h | ⟨K₂, hK₂, hl₂, -⟩
    · exact h.mono C (by omega)
    · exact absurd ⟨K₂, hK₂, hl₂⟩ hK'
  have hnr : ∀ K', ∀ i, C.restr (R (.inr K')) E i ≠ 0 → C.NearC K' (ξ + 1) (C.loc i) :=
    fun K' i hi => ((C.restr_ne hi).1 : C.NearC K' ξ _).mono C (by omega)
  have hcrU : ∀ K K' : Finset κ, ∀ i, C.cr ξ K i ≠ 0 → C.NearC (K ∪ K') (ξ + 1) (C.loc i) := by
    intro K K' i hi
    obtain ⟨c, hc, h⟩ := C.cr_near ξ K i hi
    exact ⟨c, mem_union_left _ hc, h⟩
  have hcrU' : ∀ K K' : Finset κ, ∀ i, C.cr ξ K' i ≠ 0 → C.NearC (K ∪ K') (ξ + 1) (C.loc i) := by
    intro K K' i hi
    obtain ⟨c, hc, h⟩ := C.cr_near ξ K' i hi
    exact ⟨c, mem_union_right _ hc, h⟩
  -- neutrality
  have hNu : ∀ K ∈ P, ¬ lk K → C.Neutral Λ K := fun K hK hK' =>
    C.neutral_of (by rw [hHu K hK hK']; funext c; simp [F2.indicator_apply]) (hnu K hK hK')
      (part_diam hsp₁ hK) (by nlinarith)
  have hNr : ∀ K' ∈ Pu', C.Neutral Λ K' := fun K' hK' =>
    C.neutral_of (by rw [hHr K' hK']; funext c; simp [F2.indicator_apply]) (hnr K')
      (part_diam hsp₂ (mem_filter.1 hK').1) (by nlinarith)
  have hNlink : ∀ K ∈ P, ∀ K' ∈ P', C.Linked ξ K K' → (C.Neutral Λ K ↔ C.Neutral Λ K') := by
    intro K hK K' hK' hl
    have hdU := C.cdiam_union_of_linked (part_diam hsp₁ hK) (part_diam hsp₂ hK') hl
    constructor
    · intro hN
      refine C.neutral_of (O := C.restr (R (.inl K)) E + C.cr ξ K) ?_ (fun i hi => ?_) hdU hξΛ
      · rw [map_add, hHl K hK K' hK' hl, C.H_cr hT (by nlinarith) (part_diam hsp₁ hK) hN,
          add_right_comm, F2.vec_add_self, zero_add]
      · rcases F2.ne_zero_or_ne_zero_of_add_apply hi with hi | hi
        · exact hnl K hK K' hK' hl i hi
        · exact hcrU K K' i hi
    · intro hN
      refine C.neutral_of (O := C.restr (R (.inl K)) E + C.cr ξ K') ?_ (fun i hi => ?_) hdU hξΛ
      · rw [map_add, hHl K hK K' hK' hl, C.H_cr hT (by nlinarith) (part_diam hsp₂ hK') hN,
          add_assoc, F2.vec_add_self, add_zero]
      · rcases F2.ne_zero_or_ne_zero_of_add_apply hi with hi | hi
        · exact hnl K hK K' hK' hl i hi
        · exact hcrU' K K' i hi
  -- the partners
  let ps : Finset κ → Finset κ := fun K => if h : lk K then h.choose else ∅
  let bk : Finset κ → Finset κ := fun K' => if h : lk' K' then h.choose else ∅
  have hps : ∀ K, lk K → ps K ∈ P' ∧ C.Linked ξ K (ps K) := fun K h => by
    simp only [ps, dite_eq_left h]; exact h.choose_spec
  have hbk : ∀ K', lk' K' → bk K' ∈ P ∧ C.Linked ξ (bk K') K' := fun K' h => by
    simp only [bk, dite_eq_left h]; exact h.choose_spec
  let W' : Finset κ → ι → F2 := fun K' => W (bk K') + C.restr (R (.inl (bk K'))) E
  refine ⟨A, W', fun K' => O (bk K'), hA, ?_, ?_⟩
  · intro K' hK' hN'
    have hl' : lk' K' := by
      by_contra h
      exact hN' (hNr K' (mem_filter.2 ⟨hK', h⟩))
    obtain ⟨hbP, hbl⟩ := hbk K' hl'
    have hKch : ¬ C.Neutral Λ (bk K') := fun h => hN' ((hNlink (bk K') hbP K' hK' hbl).1 h)
    obtain ⟨hO1, hO2, hc₀, hclose, hWH, hWn⟩ := hW (bk K') hbP hKch
    exact C.mid_charged_step hT hξ hΞ' hΛ hsp₁ hsp₂ hbP hK' hbl (hHl (bk K') hbP K' hK' hbl)
      hO1 hO2 hc₀ hclose hWH hWn
  -- the sum
  let F : Finset κ → ι → F2 := fun K => if C.Neutral Λ K then C.cr ξ K else W K
  let F' : Finset κ → ι → F2 := fun K => if C.Neutral Λ K then C.cr ξ K else W' K
  let pc : Finset κ ⊕ Finset κ → ι → F2 := fun g => C.restr (R g) E
  have hEsum : E = ∑ K ∈ P, pc (.inl K) + ∑ K' ∈ Pu', pc (.inr K') := by
    have := C.sum_restr G R (fun g hg g' hg' hne x hx hx' => by
      have := hRsep g hg g' hg' hne x x hx hx'; rw [C.d_self] at this; omega) hcovq
    rw [sum_disjSum] at this
    exact this.symm
  let lin := P.filter lk
  let unl := P.filter fun K => ¬ lk K
  have hbij : ∑ K ∈ lin, F' (ps K) = ∑ K' ∈ P'.filter lk', F' K' := by
    refine Finset.sum_nbij' ps bk (fun K hK => ?_) (fun K' hK' => ?_) (fun K hK => ?_)
      (fun K' hK' => ?_) (fun _ _ => rfl)
    · obtain ⟨hKP, hl⟩ := mem_filter.1 hK
      obtain ⟨h1, h2⟩ := hps K hl
      exact mem_filter.2 ⟨h1, K, hKP, h2⟩
    · obtain ⟨hK'P, hl⟩ := mem_filter.1 hK'
      obtain ⟨h1, h2⟩ := hbk K' hl
      exact mem_filter.2 ⟨h1, K', hK'P, h2⟩
    · obtain ⟨hKP, hl⟩ := mem_filter.1 hK
      obtain ⟨h1, h2⟩ := hps K hl
      obtain ⟨h3, h4⟩ := hbk (ps K) ⟨K, hKP, h2⟩
      exact hu2 h3 hKP h1 h4 h2
    · obtain ⟨hK'P, hl⟩ := mem_filter.1 hK'
      obtain ⟨h1, h2⟩ := hbk K' hl
      obtain ⟨h3, h4⟩ := hps (bk K') ⟨K', hK'P, h2⟩
      exact hu1 h1 h3 hK'P h4 h2
  have ht1 : ∀ K ∈ lin, pc (.inl K) + F K - F' (ps K) ∈ C.S := by
    intro K hK
    obtain ⟨hKP, hl⟩ := mem_filter.1 hK
    obtain ⟨hK'P, hlK⟩ := hps K hl
    by_cases hN : C.Neutral Λ K
    · have hN' := (hNlink K hKP _ hK'P hlK).1 hN
      simp only [F, F', ite_eq_left hN, ite_eq_left hN']
      refine C.mem_S_of_near hT ?_ (fun i hi => ?_)
        (C.cdiam_union_of_linked (part_diam hsp₁ hKP) (part_diam hsp₂ hK'P) hlK) hξΛ
      · rw [map_sub, map_add, hHl K hKP _ hK'P hlK,
          C.H_cr hT (by nlinarith) (part_diam hsp₁ hKP) hN,
          C.H_cr hT (by nlinarith) (part_diam hsp₂ hK'P) hN', sub_eq_zero, add_right_comm,
          F2.vec_add_self, zero_add]
      · rcases ne_zero_of_sub hi with hi | hi
        · rcases F2.ne_zero_or_ne_zero_of_add_apply hi with hi | hi
          · exact hnl K hKP _ hK'P hlK i hi
          · exact hcrU K _ i hi
        · exact hcrU' K _ i hi
    · have hN' : ¬ C.Neutral Λ (ps K) := fun h => hN ((hNlink K hKP _ hK'P hlK).2 h)
      have hb : bk (ps K) = K := by
        obtain ⟨h3, h4⟩ := hbk (ps K) ⟨K, hKP, hlK⟩
        exact hu2 h3 hKP hK'P h4 hlK
      simp only [F, F', W', ite_eq_right hN, ite_eq_right hN', hb]
      rw [show pc (.inl K) + W K - (W K + C.restr (R (.inl K)) E) = 0 by simp only [pc]; abel]
      exact C.S.zero_mem
  have ht2 : ∀ K ∈ unl, pc (.inl K) + F K ∈ C.S := by
    intro K hK
    obtain ⟨hKP, hl⟩ := mem_filter.1 hK
    have hN := hNu K hKP hl
    simp only [F, ite_eq_left hN]
    refine C.mem_S_of_near hT (r := ξ + 1) ?_ (fun i hi => ?_) (part_diam hsp₁ hKP) (by nlinarith)
    · rw [map_add, hHu K hKP hl, C.H_cr hT (by nlinarith) (part_diam hsp₁ hKP) hN]
      funext c
      simp only [Pi.add_apply, F2.indicator_apply, notMem_empty, ite_false, add_zero, Pi.zero_apply]
      exact F2.add_self _
    · rcases F2.ne_zero_or_ne_zero_of_add_apply hi with hi | hi
      · exact hnu K hKP hl i hi
      · exact C.cr_near ξ K i hi
  have ht3 : ∀ K' ∈ Pu', pc (.inr K') - F' K' ∈ C.S := by
    intro K' hK'
    have hN := hNr K' hK'
    simp only [F', ite_eq_left hN]
    refine C.mem_S_of_near hT (r := ξ + 1) ?_ (fun i hi => ?_)
      (part_diam hsp₂ (mem_filter.1 hK').1) (by nlinarith)
    · rw [map_sub, hHr K' hK', C.H_cr hT (by nlinarith) (part_diam hsp₂ (mem_filter.1 hK').1) hN,
        sub_eq_zero]
      funext c
      simp [F2.indicator_apply]
    · rcases ne_zero_of_sub hi with hi | hi
      · exact hnr K' i hi
      · exact C.cr_near ξ K' i hi
  have hPs : ∀ f : Finset κ → ι → F2, ∑ K ∈ P, f K = ∑ K ∈ lin, f K + ∑ K ∈ unl, f K :=
    fun f => (sum_filter_add_sum_filter_not P lk f).symm
  have hP's : ∑ K' ∈ P', F' K' = ∑ K' ∈ P'.filter lk', F' K' + ∑ K' ∈ Pu', F' K' :=
    (sum_filter_add_sum_filter_not P' lk' F').symm
  change y₂ - y₀ - (A + ∑ K' ∈ P', F' K') ∈ C.S
  change y₁ - y₀ - (A + ∑ K ∈ P, F K) ∈ C.S at hmem
  rw [show y₂ - y₀ - (A + ∑ K' ∈ P', F' K') = (y₂ - y₁ - E) + (y₁ - y₀ - (A + ∑ K ∈ P, F K)) +
      (E - (∑ K ∈ P, pc (.inl K) + ∑ K' ∈ Pu', pc (.inr K'))) +
      ∑ K ∈ lin, (pc (.inl K) + F K - F' (ps K)) + ∑ K ∈ unl, (pc (.inl K) + F K) +
      ∑ K' ∈ Pu', (pc (.inr K') - F' K') by
    rw [hP's, ← hbij, hPs F, hPs fun K => pc (.inl K)]
    simp only [sum_add_distrib, sum_sub_distrib]
    abel]
  rw [← hEsum, sub_self, add_zero]
  exact C.S.add_mem (C.S.add_mem (C.S.add_mem (C.S.add_mem hE hmem) (C.S.sum_mem ht1))
    (C.S.sum_mem ht2)) (C.S.sum_mem ht3)

/-- **The last step**: from the last sparse syndrome `y₁` to the dense syndrome `y₃`. A cluster of
`y₁` far from the defects of `y₃` is annihilated by a piece alone, so it is neutral; the charged
clusters, with their operators `W`, stay near the defects of `y₀`. -/
theorem inv_final {Λ α ξ Ξ : ℕ} (hT : C.TQO Λ α) (hξ : 1 ≤ ξ) (hΞ : (α + 13) * ξ ≤ Ξ)
    (hΛ : (2 * α + 13) * ξ + 4 ≤ Λ) {y₀ y₁ y₃ E : ι → F2} (hinv : C.Inv Λ α ξ Ξ y₀ y₁)
    (hsp : C.Sparse ξ Ξ (C.defects y₁)) (hE : y₃ - y₁ - E ∈ C.S)
    (hEn : ∀ i, E i ≠ 0 → C.NearC (C.defects y₁ ∪ C.defects y₃) ξ (C.loc i)) :
    ∃ E', y₃ - y₀ - E' ∈ C.S ∧
      ∀ i, E' i ≠ 0 → C.NearC (C.defects y₀ ∪ C.defects y₃) ((α + 9) * ξ + 4) (C.loc i) := by
  classical
  obtain ⟨A, W, O, hA, hW, hmem⟩ := hinv
  set D₃ := C.defects y₃ with hD₃
  set P := C.part ξ Ξ (C.defects y₁) with hP
  have hΞ' : 13 * ξ ≤ Ξ := le_trans (Nat.mul_le_mul_right _ (by omega)) hΞ
  have hsep := fun {K K'} hK hK' hne {k k'} hk hk' =>
    part_sep hsp (by omega) (K := K) (K' := K') hK hK' hne (k := k) (k' := k') hk hk'
  let near : Finset κ → Prop := fun K => ∃ k ∈ K, C.NearC D₃ (2 * ξ + 2) (C.pos k)
  have hfar : ∀ K, ¬ near K → ∀ k ∈ K, ∀ c ∈ D₃, 2 * ξ + 3 ≤ C.d (C.pos k) (C.pos c) := by
    intro K hK k hk c hc
    by_contra hlt
    exact hK ⟨k, hk, c, hc, by omega⟩
  let Pf := P.filter fun K => ¬ near K
  let R : Option (Finset κ) → X → Prop := fun g x => match g with
    | none => C.NearC D₃ ξ x ∨ ∃ K ∈ P, near K ∧ C.NearC K ξ x
    | some K => C.NearC K ξ x
  let G : Finset (Option (Finset κ)) := insert none (Pf.image some)
  have hG : ∀ g ∈ G, g = none ∨ ∃ K ∈ Pf, g = some K := by
    intro g hg
    rcases mem_insert.1 hg with rfl | hg
    · exact Or.inl rfl
    · obtain ⟨K, hK, rfl⟩ := mem_image.1 hg
      exact Or.inr ⟨K, hK, rfl⟩
  have hsep1 : ∀ g ∈ G, ∀ K ∈ Pf, g ≠ some K → ∀ x x', R g x → R (some K) x' → 3 ≤ C.d x x' := by
    intro g hg K hK hne x x' hx hx'
    obtain ⟨hKP, hKn⟩ := mem_filter.1 hK
    rcases hG g hg with rfl | ⟨K₁, hK₁, rfl⟩
    · rcases hx with hx | ⟨K₁, hK₁, hn₁, hx⟩
      · refine C.far_of_near hx hx' fun a ha b hb => ?_
        have := hfar K hKn b hb a ha
        rw [C.d_symm]; omega
      · have hne' : K₁ ≠ K := fun h => hKn (h ▸ hn₁)
        exact C.far_of_near hx hx' fun a ha b hb => by
          have := hsep hK₁ hKP hne' ha hb; nlinarith
    · have hne' : K₁ ≠ K := fun h => hne (by rw [h])
      exact C.far_of_near hx hx' fun a ha b hb => by
        have := hsep (mem_filter.1 hK₁).1 hKP hne' ha hb; nlinarith
  have hRsep : ∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → ∀ x x', R g x → R g' x' → 3 ≤ C.d x x' := by
    intro g hg g' hg' hne x x' hx hx'
    rcases hG g' hg' with rfl | ⟨K', hK', rfl⟩
    · rcases hG g hg with rfl | ⟨K, hK, rfl⟩
      · exact absurd rfl hne
      · rw [C.d_symm]
        exact hsep1 none (mem_insert_self _ _) K hK (by simp) x' x hx' hx
    · exact hsep1 g hg K' hK' hne x x' hx hx'
  have hcov0 : ∀ x c, c ∈ C.defects y₁ ∨ c ∈ D₃ → C.d x (C.pos c) ≤ ξ → ∃ g ∈ G, R g x := by
    intro x c hc hxc
    rcases hc with hc | hc
    · obtain ⟨K, hK, hcK⟩ := (part_cover hsp c).1 hc
      by_cases hn : near K
      · exact ⟨none, mem_insert_self _ _, Or.inr ⟨K, hK, hn, c, hcK, hxc⟩⟩
      · exact ⟨some K, mem_insert_of_mem (mem_image.2 ⟨K, mem_filter.2 ⟨hK, hn⟩, rfl⟩),
          c, hcK, hxc⟩
    · exact ⟨none, mem_insert_self _ _, Or.inl ⟨c, hc, hxc⟩⟩
  have hcovq : ∀ i, E i ≠ 0 → ∃ g ∈ G, R g (C.loc i) := by
    intro i hi
    obtain ⟨c, hc, hic⟩ := hEn i hi
    exact hcov0 _ c (mem_union.1 hc) hic
  have hcovc : ∀ c, C.H E c ≠ 0 → ∃ g ∈ G, R g (C.pos c) := fun c hc =>
    hcov0 _ c (C.mem_defects_or hE hc) (by rw [C.d_self]; omega)
  have hpiece := fun {g} (hg : g ∈ G) => C.H_piece G R hRsep hcovq hcovc hg
  have hfarH : ∀ K ∈ Pf, C.H (C.restr (R (some K)) E) = F2.indicator K + F2.indicator ∅ := by
    intro K hK
    obtain ⟨hKP, hKn⟩ := mem_filter.1 hK
    refine C.piece_eq_ind hE (hpiece (mem_insert_of_mem (mem_image.2 ⟨K, hK, rfl⟩)))
      (fun c hc => ?_) (fun c hc => ?_) ?_
    · constructor
      · intro hc1
        obtain ⟨K₁, hK₁, hcK₁⟩ := (part_cover hsp c).1 hc1
        by_contra hcK
        obtain ⟨k, hk, hck⟩ := hc
        have hne : K₁ ≠ K := fun h => hcK (h ▸ hcK₁)
        have := hsep hK₁ hKP hne hcK₁ hk
        nlinarith
      · intro hcK
        exact part_mem hsp hKP hcK
    · simp only [notMem_empty, iff_false]
      intro hc3
      obtain ⟨k, hk, hck⟩ := hc
      have := hfar K hKn k hk c hc3
      rw [C.d_symm] at this
      omega
    · rintro c (hc | hc)
      · exact NearC.self C hc ξ
      · exact absurd hc (notMem_empty c)
  have hfarN : ∀ K ∈ Pf, C.Neutral Λ K := by
    intro K hK
    refine C.neutral_of (O := C.restr (R (some K)) E) (K' := K) (r := ξ) (δ := ξ) ?_ ?_
      (part_diam hsp (mem_filter.1 hK).1) (by nlinarith)
    · rw [hfarH K hK]
      funext c
      simp [F2.indicator_apply]
    · intro i hi
      exact (C.restr_ne hi).1
  have hEsum : E = C.restr (R none) E + ∑ K ∈ Pf, C.restr (R (some K)) E := by
    have := C.sum_restr G R (fun g hg g' hg' hne x hx hx' => by
      have := hRsep g hg g' hg' hne x x hx hx'; rw [C.d_self] at this; omega) hcovq
    rw [sum_insert (by simp), sum_image (fun _ _ _ _ h => Option.some_injective _ h)] at this
    exact this.symm
  have hstab : ∀ K ∈ Pf, C.restr (R (some K)) E + C.cr ξ K ∈ C.S := by
    intro K hK
    have hKP := (mem_filter.1 hK).1
    refine C.mem_S_of_near hT (K := K) (r := ξ + 1) (δ := ξ) ?_ (fun i hi => ?_)
      (part_diam hsp hKP) (by nlinarith)
    · rw [map_add, hfarH K hK, C.H_cr hT (by nlinarith) (part_diam hsp hKP) (hfarN K hK)]
      funext c
      simp only [Pi.add_apply, F2.indicator_apply, notMem_empty, ite_false, add_zero, Pi.zero_apply]
      exact F2.add_self _
    · rcases F2.ne_zero_or_ne_zero_of_add_apply hi with hi | hi
      · exact ((C.restr_ne hi).1 : C.NearC K ξ _).mono C (by omega)
      · exact C.cr_near ξ K i hi
  have hsplit : (∑ K ∈ P, if C.Neutral Λ K then C.cr ξ K else W K) =
      ∑ K ∈ P.filter (fun K => near K ∧ C.Neutral Λ K), C.cr ξ K + ∑ K ∈ Pf, C.cr ξ K +
      ∑ K ∈ P.filter (fun K => ¬ C.Neutral Λ K), W K := by
    rw [sum_ite, ← sum_filter_add_sum_filter_not (P.filter fun K => C.Neutral Λ K) near,
      filter_filter, filter_filter]
    congr 2
    · congr 1
      ext K
      simp only [mem_filter]
      tauto
    · congr 1
      ext K
      simp only [mem_filter, Pf]
      constructor
      · rintro ⟨hK, -, hn⟩
        exact ⟨hK, hn⟩
      · rintro ⟨hK, hn⟩
        exact ⟨hK, hfarN K (mem_filter.2 ⟨hK, hn⟩), hn⟩
  refine ⟨A + ∑ K ∈ P.filter (fun K => ¬ C.Neutral Λ K), W K + C.restr (R none) E +
    ∑ K ∈ P.filter (fun K => near K ∧ C.Neutral Λ K), C.cr ξ K, ?_, ?_⟩
  · rw [hsplit] at hmem
    rw [show y₃ - y₀ - (A + ∑ K ∈ P.filter (fun K => ¬ C.Neutral Λ K), W K +
        C.restr (R none) E + ∑ K ∈ P.filter (fun K => near K ∧ C.Neutral Λ K), C.cr ξ K) =
        (y₃ - y₁ - E) + (y₁ - y₀ - (A + (∑ K ∈ P.filter (fun K => near K ∧ C.Neutral Λ K),
        C.cr ξ K + ∑ K ∈ Pf, C.cr ξ K + ∑ K ∈ P.filter (fun K => ¬ C.Neutral Λ K), W K))) +
        (E - (C.restr (R none) E + ∑ K ∈ Pf, C.restr (R (some K)) E)) +
        ∑ K ∈ Pf, (C.restr (R (some K)) E + C.cr ξ K) by rw [sum_add_distrib]; abel]
    rw [← hEsum, sub_self, add_zero]
    exact C.S.add_mem (C.S.add_mem hE hmem) (C.S.sum_mem hstab)
  · have e : (α + 9) * ξ + 4 = (α + 6) * ξ + 2 + 3 * ξ + 2 := by ring
    intro i hi
    rcases F2.ne_zero_or_ne_zero_of_add_apply hi with hi | hi
    · rcases F2.ne_zero_or_ne_zero_of_add_apply hi with hi | hi
      · rcases F2.ne_zero_or_ne_zero_of_add_apply hi with hi | hi
        · obtain ⟨c, hc, h⟩ := hA i hi
          exact ⟨c, mem_union_left _ hc, by nlinarith⟩
        · obtain ⟨K, hK, hiK⟩ := ne_zero_of_sum hi
          obtain ⟨hKP, hKn⟩ := mem_filter.1 hK
          obtain ⟨-, hO2, ⟨c₀, hc₀, c, hc, hc₀c⟩, -, -, hWn⟩ := hW K hKP hKn
          obtain ⟨k₀, hk₀, hik₀⟩ := hWn i hiK
          refine ⟨c, mem_union_left _ hc, ?_⟩
          have := C.d_tri3 (C.loc i) (C.pos k₀) (C.pos c₀) (C.pos c)
          have := hO2 k₀ hk₀ c₀ hc₀
          omega
      · obtain ⟨hR, -⟩ := C.restr_ne hi
        rcases hR with ⟨c, hc, h⟩ | ⟨K, hK, ⟨k, hk, c, hc, hkc⟩, k', hk', hik'⟩
        · exact ⟨c, mem_union_right _ hc, by nlinarith⟩
        · refine ⟨c, mem_union_right _ hc, ?_⟩
          have := C.d_tri3 (C.loc i) (C.pos k') (C.pos k) (C.pos c)
          have := part_diam hsp hK k' hk' k hk
          nlinarith
    · obtain ⟨K, hK, hiK⟩ := ne_zero_of_sum hi
      obtain ⟨hKP, ⟨k, hk, c, hc, hkc⟩, -⟩ := mem_filter.1 hK
      obtain ⟨k', hk', hik'⟩ := C.cr_near ξ K i hiK
      refine ⟨c, mem_union_right _ hc, ?_⟩
      have := C.d_tri3 (C.loc i) (C.pos k') (C.pos k) (C.pos c)
      have := part_diam hsp hKP k' hk' k hk
      nlinarith

/-! ### Lemma 2 and the barrier -/

/-- The time `t` belongs to the level-`p` syndrome history of the walk `y` of length `T`: it is an
end of the walk, or its syndrome is dense at the scales `b ^ q`, `q < p`. -/
def Lev (b : ℕ) (y : ℕ → ι → F2) (T p t : ℕ) : Prop :=
  t = 0 ∨ t = T ∨ ∀ q < p, ¬ C.Sparse (b ^ q) (b ^ (q + 1)) (C.defects (y t))

/-- The previous time of a history. -/
theorem exists_prev {L : ℕ → Prop} {t₁ s : ℕ} (h₁ : L t₁) (hs : t₁ < s) :
    ∃ s', t₁ ≤ s' ∧ s' < s ∧ L s' ∧ ∀ t, s' < t → t < s → ¬ L t := by
  classical
  have hne : ((Finset.Ico t₁ s).filter L).Nonempty :=
    ⟨t₁, mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl, hs⟩, h₁⟩⟩
  set s' := ((Finset.Ico t₁ s).filter L).max' hne
  have hs' := Finset.max'_mem _ hne
  obtain ⟨h1, h2⟩ := mem_filter.1 hs'
  refine ⟨s', (mem_Ico.1 h1).1, (mem_Ico.1 h1).2, h2, fun t ht hts hL => ?_⟩
  have : t ≤ s' :=
    Finset.le_max' _ t (mem_filter.2 ⟨mem_Ico.2 ⟨by have := (mem_Ico.1 h1).1; omega, hts⟩, hL⟩)
  omega

theorem sparse_empty (ξ Ξ : ℕ) : C.Sparse ξ Ξ (∅ : Finset κ) :=
  ⟨∅, by simp, by simp, by simp, by simp⟩

/-- **Lemma 2 of the source**: if `(2 α + 13) b ^ q + 4 ≤ Λ` for `q < p`, the product of the
errors between consecutive times `t₁ < t₂` of the level-`p` history is, up to a stabilizer, an
operator supported within distance `b ^ p` of the defects at `t₁` and `t₂`. -/
theorem localize {Λ α b : ℕ} (hT : C.TQO Λ α) (hb : α + 13 ≤ b) {y : ℕ → ι → F2} {T : ℕ}
    (hstep : ∀ t < T, ∃ i, ∀ j, j ≠ i → y (t + 1) j = y t j) :
    ∀ p, (∀ q < p, (2 * α + 13) * b ^ q + 4 ≤ Λ) → ∀ t₁ t₂, t₁ < t₂ → t₂ ≤ T →
      C.Lev b y T p t₁ → C.Lev b y T p t₂ → (∀ t, t₁ < t → t < t₂ → ¬ C.Lev b y T p t) →
      ∃ E, y t₂ - y t₁ - E ∈ C.S ∧
        ∀ i, E i ≠ 0 → C.NearC (C.defects (y t₁) ∪ C.defects (y t₂)) (b ^ p) (C.loc i) := by
  have hb1 : 1 ≤ b := by omega
  intro p
  induction p with
  | zero =>
    intro _ t₁ t₂ h12 h2T _ _ hcons
    have ht₂ : t₂ = t₁ + 1 := by
      by_contra hne
      exact hcons (t₁ + 1) (by omega) (by omega) (Or.inr (Or.inr fun q hq => absurd hq (by omega)))
    subst ht₂
    obtain ⟨i, hi⟩ := hstep t₁ (by omega)
    set E₀ := y (t₁ + 1) - y t₁ with hE₀
    have hE₀j : ∀ j, j ≠ i → E₀ j = 0 := fun j hj => by
      simp only [hE₀, Pi.sub_apply, hi j hj, sub_self]
    by_cases hnear : ∃ c ∈ C.defects (y t₁) ∪ C.defects (y (t₁ + 1)), C.d (C.loc i) (C.pos c) ≤ 1
    · refine ⟨E₀, by simp, fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji
        exact hnear
      · exact absurd (hE₀j j hji) hj
    · refine ⟨0, ?_, fun j hj => absurd rfl hj⟩
      rw [sub_zero]
      refine hT.one _ (funext fun c => ?_) fun j k hj hk => ?_
      · by_cases hc : C.d (C.loc i) (C.pos c) ≤ 1
        · have h1 : C.H (y t₁) c = 0 := by
            by_contra h
            exact hnear ⟨c, mem_union_left _ (C.mem_defects.2 h), hc⟩
          have h2 : C.H (y (t₁ + 1)) c = 0 := by
            by_contra h
            exact hnear ⟨c, mem_union_right _ (C.mem_defects.2 h), hc⟩
          simp [hE₀, map_sub, h1, h2]
        · exact C.isLocal _ c fun j hj => by
            by_cases hji : j = i
            · subst hji; exact absurd hj hc
            · exact hE₀j j hji
      · by_cases hji : j = i
        · by_cases hki : k = i
          · subst hji hki; rw [C.d_self]; omega
          · exact absurd (hE₀j k hki) hk
        · exact absurd (hE₀j j hji) hj
  | succ p ih =>
    intro hΛ t₁ t₂ h12 h2T hL₁ hL₂ hcons
    have ihp := ih fun q hq => hΛ q (by omega)
    have hΛp := hΛ p (by omega)
    have hξ : 1 ≤ b ^ p := Nat.one_le_pow _ _ (by omega)
    have hΞ : (α + 13) * b ^ p ≤ b ^ p * b := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hb
    have hlev : ∀ t, C.Lev b y T (p + 1) t → C.Lev b y T p t := by
      rintro t (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr fun q hq => h q (by omega))
    -- the intermediate level-`p` times are sparse at level `p`
    have hsp : ∀ s, t₁ < s → s < t₂ → C.Lev b y T p s →
        C.Sparse (b ^ p) (b ^ p * b) (C.defects (y s)) := by
      intro s h1 h2 hs
      have hn := hcons s h1 h2
      rcases hs with hs | hs | hs
      · omega
      · omega
      · by_contra hsp
        refine hn (Or.inr (Or.inr fun q hq => ?_))
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
        · exact hs q hq
        · rwa [pow_succ]
    -- the invariant at the intermediate level-`p` times
    have hinv : ∀ s, t₁ < s → s < t₂ → C.Lev b y T p s →
        C.Inv Λ α (b ^ p) (b ^ p * b) (y t₁) (y s) := by
      intro s
      induction s using Nat.strong_induction_on with
      | _ s ihs =>
        intro h1 h2 hs
        obtain ⟨s', hs'1, hs'2, hLs', hcs'⟩ := exists_prev (hlev t₁ hL₁) h1
        obtain ⟨E, hE, hEn⟩ := ihp s' s hs'2 (by omega) hLs' hs hcs'
        rcases Nat.eq_or_lt_of_le hs'1 with rfl | hlt
        · exact C.inv_first hT hξ hΞ (by nlinarith) (hsp s h1 h2 hs) hE hEn
        · exact C.inv_mid hT hξ hΞ (by nlinarith) (ihs s' hs'2 hlt (by omega) hLs')
            (hsp s' hlt (by omega) hLs') (hsp s h1 h2 hs) hE hEn
    obtain ⟨s', hs'1, hs'2, hLs', hcs'⟩ := exists_prev (hlev t₁ hL₁) h12
    obtain ⟨E, hE, hEn⟩ := ihp s' t₂ hs'2 h2T hLs' (hlev t₂ hL₂) hcs'
    rcases Nat.eq_or_lt_of_le hs'1 with rfl | hlt
    · exact ⟨E, hE, fun i hi => (hEn i hi).mono C (Nat.pow_le_pow_right (by omega) (by omega))⟩
    · obtain ⟨E', hE', hE'n⟩ := C.inv_final hT hξ hΞ (by nlinarith)
        (hinv s' hlt hs'2 hLs') (hsp s' hlt hs'2 hLs') hE hEn
      refine ⟨E', hE', fun i hi => (hE'n i hi).mono C ?_⟩
      rw [pow_succ]
      nlinarith

/-- **The logarithmic energy barrier** (Bravyi–Haah, arXiv:1105.4159, Theorem 1, in the form
proved here): for a code with topological order and no string segments at the scale `Λ`
(`TQO Λ α`) and `b ≥ α + 13`, if `(2 α + 13) b ^ P + 4 ≤ Λ`, every walk of single-qubit errors from
`0` to a nontrivial logical operator passes through a syndrome with at least `P + 2` defects. -/
theorem barrier {Λ α b : ℕ} (hT : C.TQO Λ α) (hb : α + 13 ≤ b) {y : ℕ → ι → F2} {T : ℕ}
    (h0 : y 0 = 0) (hstep : ∀ t < T, ∃ i, ∀ j, j ≠ i → y (t + 1) j = y t j)
    (hlog : C.H (y T) = 0) (hnt : y T ∉ C.S) {P : ℕ} (hΛ : (2 * α + 13) * b ^ P + 4 ≤ Λ) :
    ∃ t ≤ T, P + 2 ≤ (C.defects (y t)).card := by
  have hT0 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with rfl | h
    · exact absurd (h0 ▸ C.S.zero_mem) hnt
    · exact h
  by_contra hall
  push Not at hall
  have hcons : ∀ t, 0 < t → t < T → ¬ C.Lev b y T (P + 1) t := by
    rintro t h1 h2 (h | h | h)
    · omega
    · omega
    · have hne : (C.defects (y t)).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro he
        exact h 0 (by omega) (he ▸ C.sparse_empty _ _)
      have := C.card_of_dense (by omega) hne h
      have := hall t (by omega)
      omega
  obtain ⟨E, hE, hEn⟩ := C.localize hT hb hstep (P + 1)
    (fun q hq => le_trans (by
      have := Nat.pow_le_pow_right (show 1 ≤ b by omega) (show q ≤ P by omega)
      nlinarith) hΛ) 0 T hT0 le_rfl (Or.inl rfl) (Or.inr (Or.inl rfl)) hcons
  have hD0 : C.defects (y 0) = ∅ := by
    ext c; simp [C.mem_defects, h0]
  have hDT : C.defects (y T) = ∅ := by
    ext c; simp [C.mem_defects, hlog]
  have hE0 : E = 0 := by
    funext i
    by_contra hi
    obtain ⟨c, hc, -⟩ := hEn i hi
    simp [hD0, hDT] at hc
  rw [hE0, sub_zero, h0, sub_zero] at hE
  exact hnt hE

/-- **The barrier for an isolated charge** (Bravyi–Haah, arXiv:1105.4159, Theorem 2, in the form
proved here): if the walk ends at an error whose defects contain a set `K` of diameter `r` that is
not neutral, with no other defect within distance `R` of `K`, and
`(2 α + 13) b ^ P + 4 ≤ Λ`, `2 b ^ (P + 1) + r ≤ Λ`, `2 b ^ (P + 1) + 2 < R`, then the walk
passes through a syndrome with at least `P + 2` defects. -/
theorem barrier_isolated {Λ α b : ℕ} (hT : C.TQO Λ α) (hb : α + 13 ≤ b) {y : ℕ → ι → F2}
    {T : ℕ} (h0 : y 0 = 0) (hstep : ∀ t < T, ∃ i, ∀ j, j ≠ i → y (t + 1) j = y t j)
    {K : Finset κ} {r R P : ℕ} (hK : K ⊆ C.defects (y T)) (hKd : C.CDiam K r)
    (hiso : ∀ c ∈ C.defects (y T), c ∉ K → ∀ k ∈ K, R < C.d (C.pos c) (C.pos k))
    (hch : ¬ C.Neutral Λ K) (hΛ : (2 * α + 13) * b ^ P + 4 ≤ Λ)
    (hr : 2 * b ^ (P + 1) + r ≤ Λ) (hR : 2 * b ^ (P + 1) + 2 < R) :
    ∃ t ≤ T, P + 2 ≤ (C.defects (y t)).card := by
  classical
  by_contra hall
  push Not at hall
  have hcons : ∀ t, 0 < t → t < T → ¬ C.Lev b y T (P + 1) t := by
    rintro t h1 h2 (h | h | h)
    · omega
    · omega
    · have hne : (C.defects (y t)).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro he
        exact h 0 (by omega) (he ▸ C.sparse_empty _ _)
      have := C.card_of_dense (by omega) hne h
      have := hall t (by omega)
      omega
  have hD0 : C.defects (y 0) = ∅ := by
    ext c; simp [C.mem_defects, h0]
  rcases Nat.eq_zero_or_pos T with hT0 | hT0
  · subst hT0
    rw [hD0, Finset.subset_empty] at hK
    subst hK
    exact hch ⟨0, by
        rw [map_zero]; funext c; simp [F2.indicator_apply], fun i j hi => absurd rfl hi⟩
  obtain ⟨E, hE, hEn⟩ := C.localize hT hb hstep (P + 1)
    (fun q hq => le_trans (by
      have := Nat.pow_le_pow_right (show 1 ≤ b by omega) (show q ≤ P by omega)
      nlinarith) hΛ) 0 T hT0 le_rfl (Or.inl rfl) (Or.inr (Or.inl rfl)) hcons
  rw [h0, sub_zero] at hE
  set ξ := b ^ (P + 1)
  set D := C.defects (y T)
  have hEn' : ∀ i, E i ≠ 0 → C.NearC D ξ (C.loc i) := fun i hi => by
    obtain ⟨c, hc, h⟩ := hEn i hi
    rw [hD0, empty_union] at hc
    exact ⟨c, hc, h⟩
  let Rg : Bool → X → Prop := fun g x => if g then C.NearC K ξ x else C.NearC (D \ K) ξ x
  have hsep : ∀ g ∈ (univ : Finset Bool), ∀ g' ∈ (univ : Finset Bool), g ≠ g' →
      ∀ x x', Rg g x → Rg g' x' → 3 ≤ C.d x x' := by
    have key : ∀ x x', C.NearC K ξ x → C.NearC (D \ K) ξ x' → 3 ≤ C.d x x' := by
      intro x x' hx hx'
      refine C.far_of_near hx hx' fun a ha c hc => ?_
      obtain ⟨hcD, hcK⟩ := mem_sdiff.1 hc
      have := hiso c hcD hcK a ha
      rw [C.d_symm]
      omega
    intro g _ g' _ hne x x' hx hx'
    cases g <;> cases g'
    · exact absurd rfl hne
    · rw [C.d_symm]; exact key x' x hx' hx
    · exact key x x' hx hx'
    · exact absurd rfl hne
  have hcov0 : ∀ x c, c ∈ D → C.d x (C.pos c) ≤ ξ → ∃ g ∈ (univ : Finset Bool), Rg g x := by
    intro x c hc hxc
    by_cases hcK : c ∈ K
    · exact ⟨true, mem_univ _, by simp only [Rg, ite_true]; exact ⟨c, hcK, hxc⟩⟩
    · exact ⟨false, mem_univ _, by simp only [Rg]; exact ⟨c, mem_sdiff.2 ⟨hc, hcK⟩, hxc⟩⟩
  have hHE : C.H E = C.H (y T) := by
    have := C.H_S _ hE
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  have hpiece := C.H_piece univ Rg hsep (fun i hi => by
      obtain ⟨c, hc, h⟩ := hEn' i hi
      exact hcov0 _ c hc h)
    (fun c hc => hcov0 _ c (by rw [hHE] at hc; exact C.mem_defects.2 hc)
      (by rw [C.d_self]; omega)) (g := true) (mem_univ _)
  apply hch
  refine C.neutral_of (O := C.restr (Rg true) E) (K' := K) (r := ξ) (δ := r) ?_ ?_ hKd
    (by omega)
  · funext c
    rw [hpiece c, F2.indicator_apply]
    simp only [Rg, ite_true]
    by_cases hcK : c ∈ K
    · rw [ite_eq_left (NearC.self C hcK ξ), ite_eq_left hcK, hHE]
      exact F2.eq_one_of_ne_zero (C.mem_defects.1 (hK hcK))
    · rw [ite_eq_right hcK]
      split_ifs with hn
      · rw [hHE]
        by_contra hc
        obtain ⟨k, hk, hck⟩ := hn
        have := hiso c (C.mem_defects.2 hc) hcK k hk
        omega
      · rfl
  · intro i hi
    have := (C.restr_ne hi).1
    simpa [Rg] using this

end Code

end LogBarrier
