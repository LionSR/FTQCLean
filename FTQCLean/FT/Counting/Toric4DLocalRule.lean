/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Homological
import FTQCLean.FT.Counting.Peierls

/-!
# The local recovery rule of the four-dimensional toric code never lengthens the strings

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §10. In the four-dimensional toric code
the qubits sit on plaquettes and the phase-error syndrome is a set of links, the *string*: a link
is occupied when its check `X_ℓ` is `-1`. The local rule chooses a set of nonoverlapping
plaquettes (no link shared by two of them) and flips a plaquette of the set when three or four of
its links are occupied, never when zero or one is, and with probability `1/2` when two are.
DKLP state that this procedure, "if it is perfectly executed and no further errors occur during
its execution, will never increase the total length of string on the lattice, but it will
sometimes reduce the length". This file proves that deterministic statement.

* `card_symmDiff_biUnion`: **the generic count.** Toggling a family of pairwise disjoint sets
  `b q`, `q ∈ F`, changes the size of a set `s` by `∑_{q ∈ F} (|b q| - 2 |s ∩ b q|)`.
* `localFlips`: the rule, for any sets `b q` (the links of the plaquette `q`) and any coin
  outcomes: flip `q` when `|b q| < 2 |s ∩ b q|`, or when `|b q| = 2 |s ∩ b q|` and its coin
  shows heads. For plaquettes with four links these are the cases "three or four occupied" and
  "two occupied".
* `card_localRule_le`, `card_localRule_lt`: one step of the rule never increases the length of
  the string, and decreases it when some chosen plaquette has three or four occupied links.
* `strings_localRule`, `hammingNorm_localRule_le`: the instance for the `D`-dimensional toric
  code of the library, `(toricComplex L hL D).css 1` (in particular `toric4D`, `D = 4`), with
  qubits on the plaquettes, the string of an error `e` being the support of `∂ e`, and every
  plaquette having four links (`BasedComplex.hammingNorm_col_toricComplex`).

The heat-bath comparison and the estimate `q_c ≥ μ₄^{-4}` of §10 are heuristic and not stated.
-/

open Finset Matrix
open scoped symmDiff

namespace LocalRule

variable {E Q : Type*} [DecidableEq E]

/-- `|A ∆ B| + 2 |A ∩ B| = |A| + |B|`. -/
theorem card_symmDiff_add (A B : Finset E) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  have hd : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  rw [symmDiff_def, sup_eq_union, card_union_of_disjoint hd, inter_comm B A] at *
  omega

/-- **The generic count.** Toggling pairwise disjoint sets `b q`, `q ∈ F`, in `s` gives
`|s ∆ ⋃ b q| = |s| + ∑_{q ∈ F} (|b q| - 2 |s ∩ b q|)`. -/
theorem card_symmDiff_biUnion (b : Q → Finset E) {F : Finset Q}
    (hd : (F : Set Q).PairwiseDisjoint b) (s : Finset E) :
    ((s ∆ F.biUnion b).card : ℤ) =
      s.card + ∑ q ∈ F, ((b q).card - 2 * (s ∩ b q).card : ℤ) := by
  have h := card_symmDiff_add s (F.biUnion b)
  have hU : (F.biUnion b).card = ∑ q ∈ F, (b q).card := card_biUnion hd
  have hI : (s ∩ F.biUnion b).card = ∑ q ∈ F, (s ∩ b q).card := by
    rw [inter_biUnion]
    exact card_biUnion fun q hq q' hq' hne =>
      (hd hq hq' hne).mono inter_subset_right inter_subset_right
  rw [sum_sub_distrib, ← mul_sum]
  have : ((s ∆ F.biUnion b).card : ℤ) + 2 * (s ∩ F.biUnion b).card =
      s.card + (F.biUnion b).card := by exact_mod_cast h
  rw [hU, hI] at this
  push_cast at this
  linarith

/-- **The local rule** (DKLP §10). Among the plaquettes `P`, flip `q` when more than half of its
links `b q` are occupied by the string `s`, and when exactly half are and its coin shows heads. -/
def localFlips (b : Q → Finset E) (P : Finset Q) (coin : Q → Bool) (s : Finset E) :
    Finset Q :=
  P.filter fun q => (b q).card < 2 * (s ∩ b q).card ∨
    ((b q).card = 2 * (s ∩ b q).card ∧ coin q = true)

/-- **One step of the local rule never lengthens the string** (DKLP §10), for nonoverlapping
plaquettes and every outcome of the coins. -/
theorem card_localRule_le (b : Q → Finset E) {P : Finset Q}
    (hd : (P : Set Q).PairwiseDisjoint b) (coin : Q → Bool) (s : Finset E) :
    (s ∆ (localFlips b P coin s).biUnion b).card ≤ s.card := by
  have hd' : ((localFlips b P coin s : Finset Q) : Set Q).PairwiseDisjoint b :=
    hd.subset (coe_subset.mpr (filter_subset _ _))
  have h := card_symmDiff_biUnion b hd' s
  have hneg : ∑ q ∈ localFlips b P coin s, ((b q).card - 2 * (s ∩ b q).card : ℤ) ≤ 0 :=
    sum_nonpos fun q hq => by
      have := (mem_filter.mp hq).2
      have : (b q).card ≤ 2 * (s ∩ b q).card := by omega
      have : ((b q).card : ℤ) ≤ 2 * (s ∩ b q).card := by exact_mod_cast this
      linarith
  have : ((s ∆ (localFlips b P coin s).biUnion b).card : ℤ) ≤ s.card := by linarith
  exact_mod_cast this

/-- **The local rule shortens the string** when some chosen plaquette with an even number of
links has more than half of them occupied (three or four of four): the length drops by at least
two. -/
theorem card_localRule_lt (b : Q → Finset E) {P : Finset Q}
    (hd : (P : Set Q).PairwiseDisjoint b) (coin : Q → Bool) (s : Finset E) {q : Q}
    (hq : q ∈ P) (heven : Even (b q).card) (more : (b q).card < 2 * (s ∩ b q).card) :
    (s ∆ (localFlips b P coin s).biUnion b).card + 2 ≤ s.card := by
  classical
  have hd' : ((localFlips b P coin s : Finset Q) : Set Q).PairwiseDisjoint b :=
    hd.subset (coe_subset.mpr (filter_subset _ _))
  have h := card_symmDiff_biUnion b hd' s
  have hmem : q ∈ localFlips b P coin s := mem_filter.mpr ⟨hq, Or.inl more⟩
  have term (r : Q) (hr : r ∈ localFlips b P coin s) :
      ((b r).card - 2 * (s ∩ b r).card : ℤ) ≤ 0 := by
    have := (mem_filter.mp hr).2
    have : (b r).card ≤ 2 * (s ∩ b r).card := by omega
    have : ((b r).card : ℤ) ≤ 2 * (s ∩ b r).card := by exact_mod_cast this
    linarith
  have hlt : ∑ r ∈ localFlips b P coin s, ((b r).card - 2 * (s ∩ b r).card : ℤ) ≤ -2 := by
    rw [← add_sum_erase _ _ hmem]
    have h1 : ∑ r ∈ (localFlips b P coin s).erase q, ((b r).card - 2 * (s ∩ b r).card : ℤ) ≤ 0 :=
      sum_nonpos fun r hr => term r (mem_of_mem_erase hr)
    have h2 : ((b q).card : ℤ) + 2 ≤ 2 * (s ∩ b q).card := by
      have : (b q).card + 2 ≤ 2 * (s ∩ b q).card := by
        obtain ⟨x, hx⟩ := heven
        omega
      exact_mod_cast this
    linarith
  have : ((s ∆ (localFlips b P coin s).biUnion b).card : ℤ) + 2 ≤ s.card := by linarith
  exact_mod_cast this

end LocalRule

namespace LocalRule

variable {E Q : Type*} [Fintype E] [DecidableEq E] [Fintype Q] [DecidableEq Q]

/-- The support of a sum of `F2` vectors is the symmetric difference of the supports. -/
theorem support_add (x y : E → F2) : F2.support (x + y) = F2.support x ∆ F2.support y := by
  ext i
  simp only [F2.support, mem_filter, mem_univ, true_and, mem_symmDiff, Pi.add_apply]
  generalize x i = a
  generalize y i = c
  revert a c
  decide

/-- The string of the error `e + 1_F` is the string of `e` toggled by the boundaries of the
plaquettes of `F`, when these boundaries are pairwise disjoint. -/
theorem support_mulVec_add_indicator (H : Matrix E Q F2) (e : Q → F2) (F : Finset Q)
    (hd : (F : Set Q).PairwiseDisjoint fun q => F2.support (H.col q)) :
    F2.support (H *ᵥ (e + F2.indicator F)) =
      F2.support (H *ᵥ e) ∆ F.biUnion fun q => F2.support (H.col q) := by
  classical
  induction F using Finset.induction_on generalizing e with
  | empty =>
    have : F2.indicator (∅ : Finset Q) = 0 := by funext i; simp
    rw [this, add_zero, biUnion_empty]
    exact (symmDiff_bot _).symm
  | insert a F ha ih =>
    have hdF : (F : Set Q).PairwiseDisjoint fun q => F2.support (H.col q) :=
      hd.subset (by simp)
    have hind : F2.indicator (insert a F) = Pi.single a 1 + F2.indicator F := by
      funext i
      by_cases hi : i = a
      · subst hi
        simp [ha]
      · simp [hi]
    have hdisj : Disjoint (F2.support (H.col a)) (F.biUnion fun q => F2.support (H.col q)) := by
      rw [disjoint_biUnion_right]
      intro q hq
      exact hd (by simp) (by simp [hq]) (fun h => ha (h ▸ hq))
    rw [hind, ← add_assoc, ih _ hdF, mulVec_add, mulVec_single_one, support_add, biUnion_insert,
      symmDiff_assoc]
    congr 1
    exact (hdisj.symmDiff_eq_sup).trans rfl

end LocalRule

namespace BasedComplex

open LocalRule

variable (L : ℕ) (hL : 2 ≤ L) (D : ℕ)

/-- The links of the plaquette `q` of the `D`-dimensional toric complex. -/
def plaquetteLinks (q : (toricComplex L hL D).Cell 2) : Finset ((toricComplex L hL D).Cell 1) :=
  F2.support (((toricComplex L hL D).d 1).col q)

/-- Every plaquette has four links. -/
theorem card_plaquetteLinks (q : (toricComplex L hL D).Cell 2) :
    (plaquetteLinks L hL D q).card = 4 := by
  rw [plaquetteLinks, F2.card_support]
  exact hammingNorm_col_toricComplex L hL D 1 q

/-- The string of a phase error `e` on the plaquettes: the links whose check is violated. -/
def strings (e : (toricComplex L hL D).Cell 2 → F2) : Finset ((toricComplex L hL D).Cell 1) :=
  F2.support (((toricComplex L hL D).d 1) *ᵥ e)

/-- **One step of the local rule on the toric code** (DKLP §10, `D = 4` for `toric4D`). For a
set `P` of nonoverlapping plaquettes and any coin outcomes, flipping the plaquettes chosen by the
rule (three or four occupied links; two occupied links and heads) toggles the string by their
links. -/
theorem strings_localRule {P : Finset ((toricComplex L hL D).Cell 2)}
    (hd : (P : Set _).PairwiseDisjoint (plaquetteLinks L hL D)) (coin : _ → Bool)
    (e : (toricComplex L hL D).Cell 2 → F2) :
    strings L hL D (e + F2.indicator (localFlips (plaquetteLinks L hL D) P coin
        (strings L hL D e))) =
      strings L hL D e ∆
        (localFlips (plaquetteLinks L hL D) P coin (strings L hL D e)).biUnion
          (plaquetteLinks L hL D) :=
  support_mulVec_add_indicator _ e _ (hd.subset (coe_subset.mpr (filter_subset _ _)))

/-- **The local rule never increases the total length of string** (DKLP §10): one step of the
rule on nonoverlapping plaquettes of the `D`-dimensional toric code (`toric4D` for `D = 4`),
perfectly executed and with no new errors, gives an error whose syndrome has at most as many
violated links, for every outcome of the coins. -/
theorem hammingNorm_localRule_le {P : Finset ((toricComplex L hL D).Cell 2)}
    (hd : (P : Set _).PairwiseDisjoint (plaquetteLinks L hL D)) (coin : _ → Bool)
    (e : (toricComplex L hL D).Cell 2 → F2) :
    hammingNorm (((toricComplex L hL D).d 1) *ᵥ (e + F2.indicator
        (localFlips (plaquetteLinks L hL D) P coin (strings L hL D e)))) ≤
      hammingNorm (((toricComplex L hL D).d 1) *ᵥ e) := by
  rw [← F2.card_support, ← F2.card_support]
  change (strings L hL D _).card ≤ (strings L hL D e).card
  rw [strings_localRule L hL D hd coin e]
  exact card_localRule_le _ hd coin _

/-- **The local rule shortens the string** when some chosen plaquette has three or four occupied
links: the number of violated links drops by at least two. -/
theorem hammingNorm_localRule_lt {P : Finset ((toricComplex L hL D).Cell 2)}
    (hd : (P : Set _).PairwiseDisjoint (plaquetteLinks L hL D)) (coin : _ → Bool)
    (e : (toricComplex L hL D).Cell 2 → F2) {q : (toricComplex L hL D).Cell 2} (hq : q ∈ P)
    (three : 3 ≤ (strings L hL D e ∩ plaquetteLinks L hL D q).card) :
    hammingNorm (((toricComplex L hL D).d 1) *ᵥ (e + F2.indicator
        (localFlips (plaquetteLinks L hL D) P coin (strings L hL D e)))) + 2 ≤
      hammingNorm (((toricComplex L hL D).d 1) *ᵥ e) := by
  rw [← F2.card_support, ← F2.card_support]
  change (strings L hL D _).card + 2 ≤ (strings L hL D e).card
  rw [strings_localRule L hL D hd coin e]
  refine card_localRule_lt _ hd coin _ hq ?_ ?_ <;> rw [card_plaquetteLinks]
  · exact ⟨2, rfl⟩
  · omega

end BasedComplex
