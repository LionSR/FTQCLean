/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Rat.Init
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic

/-!
# The Frankl–Wilson bound for `L`-intersecting families

**Theorem** (`FranklWilson.card_le`). Let `L` be a set of `s` natural numbers and `F` a family of
subsets of an `n`-set such that `|A ∩ B| ∈ L` for all distinct `A, B ∈ F`. Then
`|F| ≤ #{S : |S| ≤ s} = ∑_{i ≤ s} C(n, i)` (`FranklWilson.card_le_sum_choose`).

**Proof** (the polynomial method). View functions on subsets `X` as functions on the cube. For
`A ∈ F` put

`f_A(X) = ∏_{l ∈ L, l < |A|} (|A ∩ X| - l)`.

* `f_A(A) ≠ 0`, while `f_A(B) = 0` for `B ≠ A` with `|B| ≤ |A|`: then `|A ∩ B| < |A|` lies in `L`.
  Evaluating a vanishing combination at a member of least size with nonzero coefficient shows
  that the `f_A` are linearly independent (`FranklWilson.linearIndependent`).
* `|A ∩ X| = ∑_{i ∈ A} [i ∈ X]` and `[i ∈ X] [S ⊆ X] = [S ∪ {i} ⊆ X]`, so each `f_A` lies in the
  span of the indicators `X ↦ [S ⊆ X]` with `|S| ≤ s` (`FranklWilson.f_mem`).

**Ray-Chaudhuri–Wilson** (`FranklWilson.card_le_choose`). If moreover all members have size `k`
and `L ⊆ [0, k)`, then `|F| ≤ C(n, s)`: adjoin the functions `(|X| - k) [S ⊆ X]` for `|S| < s`,
which vanish on `k`-sets.

**Modular version** (`FranklWilson.card_le_modular`, Deza–Frankl–Wilson). If `L` is a set of
`s` residues mod a prime `p`, no member has size in `L` mod `p`, and distinct members meet in
`L` mod `p`, then `|F| ≤ ∑_{i ≤ s} C(n, i)`. In particular a family of `(2p - 1)`-sets avoiding
intersection size `p - 1` has at most `∑_{i < p} C(n, i)` members
(`FranklWilson.card_le_of_inter_ne`). The function spaces are taken over an arbitrary field.

**The Frankl–Wilson Ramsey graph** (`FranklWilson.ramsey_clique`, `FranklWilson.ramsey_indep`).
On the `(p² - 1)`-subsets of an `n`-set, join two sets when their intersection is `≢ -1 (mod p)`.
Cliques have at most `∑_{i < p} C(n, i)` vertices by the modular bound, and independent sets at
most `C(n, p - 1)` by Ray-Chaudhuri–Wilson.

**Oddtown** (`FranklWilson.oddtown`). A family of odd-size sets with pairwise even intersections
has at most `n` members: the characteristic vectors over `𝔽₂` are orthonormal.

## References

* P. Frankl and R. M. Wilson, *Intersection theorems with geometric consequences*,
  Combinatorica 1 (1981).
* D. K. Ray-Chaudhuri and R. M. Wilson, *On t-designs*, Osaka J. Math. 12 (1975).
* N. Alon, L. Babai and H. Suzuki, *Multilinear polynomials and Frankl–Ray-Chaudhuri–Wilson type
  intersection theorems*, J. Combin. Theory Ser. A 58 (1991).
* L. Babai and P. Frankl, *Linear Algebra Methods in Combinatorics*, Ch. 5.
-/

open Finset Module

namespace FranklWilson

variable {ι : Type*} [DecidableEq ι] {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- The indicator `X ↦ [S ⊆ X]` of the sets containing `S`. -/
def mono (S : Finset ι) : Finset ι → K := fun X => if S ⊆ X then 1 else 0

/-- The span of the `[S ⊆ X]` with `|S| ≤ d`. -/
noncomputable def V (K ι : Type*) [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι] (d : ℕ) :
    Submodule K (Finset ι → K) :=
  Submodule.span K ↑((univ.filter fun S : Finset ι => #S ≤ d).image (mono (K := K)))

theorem mono_mem [Fintype ι] {S : Finset ι} {d : ℕ} (hS : #S ≤ d) : mono S ∈ V K ι d :=
  Submodule.subset_span (mem_coe.2 (mem_image.2 ⟨S, by simp [hS], rfl⟩))

theorem V_mono [Fintype ι] {d e : ℕ} (hde : d ≤ e) : V K ι d ≤ V K ι e := by
  refine Submodule.span_le.2 fun g hg => ?_
  obtain ⟨S, hS, rfl⟩ := mem_image.1 (mem_coe.1 hg)
  exact mono_mem ((mem_filter.1 hS).2.trans hde)

omit [DecidableEq K] in
theorem card_inter_eq_sum (A X : Finset ι) :
    ((#(A ∩ X) : ℕ) : K) = ∑ i ∈ A, if i ∈ X then (1 : K) else 0 := by
  rw [← filter_mem_eq_inter, card_filter]
  push_cast
  rfl

/-- **Multiplying by a linear form raises the degree by one.** -/
theorem mul_mem [Fintype ι] {d : ℕ} {g : Finset ι → K} (hg : g ∈ V K ι d) (A : Finset ι) (l : K) :
    (fun X => ((#(A ∩ X) : ℕ) - l) * g X) ∈ V K ι (d + 1) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := mem_image.1 (mem_coe.1 hg)
    have hS' : #S ≤ d := (mem_filter.1 hS).2
    have : (fun X => ((#(A ∩ X) : ℕ) - l) * mono S X) =
        (∑ i ∈ A, mono (insert i S)) - l • mono S := by
      funext X
      simp only [card_inter_eq_sum, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        sub_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      simp only [mono, insert_subset_iff]
      by_cases hi : i ∈ X <;> by_cases hSX : S ⊆ X <;> simp [hi, hSX]
    rw [this]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => mono_mem ?_)
      (Submodule.smul_mem _ _ (V_mono (Nat.le_succ d) (mono_mem hS')))
    exact (card_insert_le i S).trans (by omega)
  | zero =>
    have : (fun X => (((#(A ∩ X) : ℕ) : K) - l) * (0 : Finset ι → K) X) = 0 := by
      funext X
      simp
    rw [this]
    exact (V K ι (d + 1)).zero_mem
  | add g h _ _ hg hh =>
    have : (fun X => ((#(A ∩ X) : ℕ) - l) * (g + h) X) =
        (fun X => ((#(A ∩ X) : ℕ) - l) * g X) + fun X => ((#(A ∩ X) : ℕ) - l) * h X := by
      funext X
      simp only [Pi.add_apply]
      ring
    rw [this]
    exact Submodule.add_mem _ hg hh
  | smul a g _ hg =>
    have : (fun X => ((#(A ∩ X) : ℕ) - l) * (a • g) X) =
        a • fun X => ((#(A ∩ X) : ℕ) - l) * g X := by
      funext X
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ hg

/-- **A product of `m` linear forms `|A ∩ X| - c_l` has degree at most `m`.** -/
theorem prod_mem [Fintype ι] {α : Type*} (A : Finset ι) (M : Finset α)
    (c : α → K) : (fun X => ∏ l ∈ M, (((#(A ∩ X) : ℕ) : K) - c l)) ∈ V K ι #M := by
  classical
  induction M using Finset.induction_on with
  | empty =>
    have : (fun X : Finset ι => ∏ l ∈ (∅ : Finset α), (((#(A ∩ X) : ℕ) : K) - c l)) =
        mono ∅ := by
      funext X
      simp [mono]
    rw [this]
    exact mono_mem (by simp)
  | insert l M hl ih =>
    have : (fun X => ∏ l' ∈ insert l M, (((#(A ∩ X) : ℕ) : K) - c l')) =
        fun X => (((#(A ∩ X) : ℕ) : K) - c l) * ∏ l' ∈ M, (((#(A ∩ X) : ℕ) : K) - c l') := by
      funext X
      rw [prod_insert hl]
    rw [this, card_insert_of_notMem hl]
    exact mul_mem ih A (c l)

/-- The polynomial `f_A(X) = ∏_{l ∈ L, l < |A|} (|A ∩ X| - l)`. -/
def f (L : Finset ℕ) (A : Finset ι) : Finset ι → ℚ :=
  fun X => ∏ l ∈ L.filter (· < #A), (((#(A ∩ X) : ℕ) : ℚ) - l)

theorem f_mem [Fintype ι] (L : Finset ℕ) (A : Finset ι) : f L A ∈ V ℚ ι #L :=
  V_mono (card_filter_le _ _) (prod_mem A _ fun l : ℕ => (l : ℚ))

theorem f_self_ne_zero (L : Finset ℕ) (A : Finset ι) : f L A A ≠ 0 := by
  simp only [f, inter_self]
  refine prod_ne_zero_iff.2 fun l hl => sub_ne_zero.2 ?_
  have := (mem_filter.1 hl).2
  exact_mod_cast this.ne'

theorem f_eq_zero {L : Finset ℕ} {F : Finset (Finset ι)}
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ∈ L) {A B : Finset ι} (hA : A ∈ F) (hB : B ∈ F)
    (hAB : A ≠ B) (hcard : #B ≤ #A) : f L A B = 0 := by
  refine prod_eq_zero (i := #(A ∩ B)) (mem_filter.2 ⟨hF A hA B hB hAB, ?_⟩) (sub_self _)
  by_contra h
  have hle : #A ≤ #(A ∩ B) := by omega
  have hsub : A ⊆ B := by
    have := eq_of_subset_of_card_le inter_subset_left hle
    rw [← this]
    exact inter_subset_right
  exact hAB (eq_of_subset_of_card_le hsub hcard)

/-- **The polynomials `f_A` are linearly independent.** -/
theorem linearIndependent {L : Finset ℕ} {F : Finset (Finset ι)}
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ∈ L) :
    LinearIndependent ℚ fun A : F => f L A.val := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨A, hA, hmin⟩ := exists_min_image (univ.filter fun A : F => g A ≠ 0) (fun A => #A.val)
    (let ⟨A, hA⟩ := hne; ⟨A, by simp [hA]⟩)
  have hA0 : g A ≠ 0 := (mem_filter.1 hA).2
  have hev := congrFun hg A.val
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
  rw [sum_eq_single A (fun B _ hBA => ?_) (by simp)] at hev
  · exact mul_ne_zero hA0 (f_self_ne_zero L A.val) hev
  · by_cases hgB : g B = 0
    · rw [hgB, zero_mul]
    · have hle := hmin B (by simp [hgB])
      rw [f_eq_zero hF B.property A.property (fun h => hBA (Subtype.ext h)) hle, mul_zero]

/-- **The Frankl–Wilson bound:** an `L`-intersecting family has at most `#{S : |S| ≤ |L|}`
members. -/
theorem card_le [Fintype ι] {L : Finset ℕ} {F : Finset (Finset ι)}
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ∈ L) :
    #F ≤ #(univ.filter fun S : Finset ι => #S ≤ #L) := by
  have hli : LinearIndependent ℚ fun A : F => (⟨f L A.val, f_mem L A.val⟩ : V ℚ ι #L) :=
    LinearIndependent.of_comp (V ℚ ι #L).subtype (linearIndependent hF)
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at h1
  have h2 : finrank ℚ (V ℚ ι #L) ≤
      #((univ.filter fun S : Finset ι => #S ≤ #L).image (mono (K := ℚ))) :=
    finrank_span_finset_le_card _
  exact h1.trans (h2.trans card_image_le)

omit [DecidableEq ι] in
theorem card_filter_card_le [Fintype ι] (s : ℕ) :
    #(univ.filter fun S : Finset ι => #S ≤ s) = ∑ i ∈ range (s + 1), (Fintype.card ι).choose i := by
  classical
  have : (univ.filter fun S : Finset ι => #S ≤ s) =
      (range (s + 1)).biUnion fun i => (univ : Finset ι).powersetCard i := by
    ext S
    simp [mem_powersetCard]
  rw [this, card_biUnion]
  · exact sum_congr rfl fun i _ => by rw [card_powersetCard, card_univ]
  · intro i _ j _ hij
    exact disjoint_left.2 fun S hi hj =>
      hij ((mem_powersetCard.1 hi).2.symm.trans (mem_powersetCard.1 hj).2)

/-- **The Frankl–Wilson bound** `|F| ≤ ∑_{i ≤ s} C(n, i)`. -/
theorem card_le_sum_choose [Fintype ι] {L : Finset ℕ} {F : Finset (Finset ι)}
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ∈ L) :
    #F ≤ ∑ i ∈ range (#L + 1), (Fintype.card ι).choose i :=
  (card_le hF).trans (card_filter_card_le _).le

/-- **Nonuniform Fisher-type bound:** if all pairwise intersections have the same size, the family
has at most `n + 1` members. -/
theorem card_le_of_inter_eq [Fintype ι] {F : Finset (Finset ι)} {lam : ℕ}
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) = lam) : #F ≤ Fintype.card ι + 1 := by
  have := card_le_sum_choose (L := {lam}) (F := F) fun A hA B hB hAB => by
    simp [hF A hA B hB hAB]
  simpa [sum_range_succ, add_comm] using this

/-! ### The uniform bound of Ray-Chaudhuri and Wilson -/

/-- The auxiliary function `g_S(X) = (|X| - k) [S ⊆ X]`, vanishing on `k`-sets. -/
def g (k : ℕ) (S : Finset ι) : Finset ι → ℚ := fun X => ((#X : ℕ) - (k : ℚ)) * mono S X

theorem g_mem [Fintype ι] (k : ℕ) (S : Finset ι) : g k S ∈ V ℚ ι (#S + 1) := by
  have h := mul_mem (mono_mem (K := ℚ) (le_refl #S)) univ (k : ℚ)
  simp only [univ_inter] at h
  exact h

/-- **Ray-Chaudhuri–Wilson:** a `k`-uniform family whose pairwise intersection sizes lie in a set
`L` of `s` values below `k` has at most `C(n, s)` members. The functions `f_A` together with the
`g_S`, `|S| < s`, are linearly independent in the span of the `[S ⊆ X]`, `|S| ≤ s`. -/
theorem card_le_choose [Fintype ι] {L : Finset ℕ} {F : Finset (Finset ι)} {k : ℕ}
    (hk : ∀ A ∈ F, #A = k) (hL : ∀ l ∈ L, l < k)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ∈ L) :
    #F ≤ (Fintype.card ι).choose #L := by
  set s := #L
  have hsk : s ≤ k := by
    have : L ⊆ range k := fun l hl => mem_range.2 (hL l hl)
    simpa using card_le_card this
  set Small := univ.filter fun S : Finset ι => #S < s
  have hfilter : ∀ A ∈ F, L.filter (· < #A) = L := fun A hA =>
    filter_true_of_mem fun l hl => by rw [hk A hA]; exact hL l hl
  -- the family `f_A` (`A ∈ F`) and `g_S` (`S ∈ Small`) inside `V s`
  let v : F ⊕ Small → V ℚ ι s := Sum.elim
    (fun A => ⟨f L A.val, f_mem L A.val⟩)
    (fun S => ⟨g k S.val, V_mono (by have := (mem_filter.1 S.property).2; omega) (g_mem k S.val)⟩)
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ A : F, c (Sum.inl A) • f L A.val + ∑ S : Small, c (Sum.inr S) • g k S.val = 0 := by
      have := congrArg Subtype.val hc
      simpa [v, Fintype.sum_sum_type] using this
    -- the coefficients of the `f_A` vanish: evaluate at `A`
    have hcA : ∀ A : F, c (Sum.inl A) = 0 := by
      intro A
      have hev := congrFun hc' A.val
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
      have hg0 : ∀ S : Small, g k S.val A.val = 0 := fun S => by
        simp [g, hk A.val A.property]
      simp only [hg0, mul_zero, sum_const_zero, add_zero] at hev
      rw [sum_eq_single A (fun B _ hBA => ?_) (by simp)] at hev
      · exact (mul_eq_zero.1 hev).resolve_right (f_self_ne_zero L A.val)
      · have hBA' : B.val ≠ A.val := fun h => hBA (Subtype.ext h)
        simp only [f, hfilter B.val B.property]
        rw [prod_eq_zero (i := #(B.val ∩ A.val)) (hF B.val B.property A.val A.property hBA')
          (sub_self _), mul_zero]
    -- the coefficients of the `g_S` vanish: evaluate at a smallest `S`
    have hcS : ∀ S : Small, c (Sum.inr S) = 0 := by
      have hc'' : ∑ S : Small, c (Sum.inr S) • g k S.val = 0 := by
        simpa [hcA] using hc'
      by_contra hne
      push Not at hne
      obtain ⟨S, hS, hmin⟩ := exists_min_image (univ.filter fun S : Small => c (Sum.inr S) ≠ 0)
        (fun S => #S.val) (let ⟨S, hS⟩ := hne; ⟨S, by simp [hS]⟩)
      have hS0 : c (Sum.inr S) ≠ 0 := (mem_filter.1 hS).2
      have hev := congrFun hc'' S.val
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
      rw [sum_eq_single S (fun T _ hTS => ?_) (by simp)] at hev
      · have hSs : #S.val < s := (mem_filter.1 S.property).2
        have hgS : g k S.val S.val ≠ 0 := by
          simp only [g, mono, subset_refl, ite_true, mul_one]
          exact sub_ne_zero.2 (by exact_mod_cast (show #S.val ≠ k by omega))
        exact mul_ne_zero hS0 hgS hev
      · by_cases hcT : c (Sum.inr T) = 0
        · rw [hcT, zero_mul]
        · have hle := hmin T (by simp [hcT])
          have hnot : ¬ T.val ⊆ S.val := fun hsub =>
            hTS (Subtype.ext (eq_of_subset_of_card_le hsub hle))
          simp [g, mono, hnot]
    intro x
    rcases x with A | S
    · exact hcA A
    · exact hcS S
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at h1
  have h2 : Module.finrank ℚ (V ℚ ι s) ≤
      #((univ.filter fun S : Finset ι => #S ≤ s).image (mono (K := ℚ))) :=
    finrank_span_finset_le_card _
  have h3 := card_image_le (s := univ.filter fun S : Finset ι => #S ≤ s) (f := mono (K := ℚ))
  have hsplit :
      #(univ.filter fun S : Finset ι => #S ≤ s) = #Small + (Fintype.card ι).choose s := by
    have := card_filter_add_card_filter_not (s := univ.filter fun S : Finset ι => #S ≤ s)
      fun S => #S < s
    rw [filter_filter, filter_filter] at this
    have e1 : (univ.filter fun S : Finset ι => #S ≤ s ∧ #S < s) = Small :=
      filter_congr fun S _ => by omega
    have e2 : (univ.filter fun S : Finset ι => #S ≤ s ∧ ¬ #S < s) =
        (univ : Finset ι).powersetCard s := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      omega
    rw [e1, e2, card_powersetCard, card_univ] at this
    exact this.symm
  omega

/-! ### Oddtown -/

/-- **Oddtown:** a family of odd-size sets with pairwise even intersections has at most `n`
members. -/
theorem oddtown [Fintype ι] {F : Finset (Finset ι)} (hodd : ∀ A ∈ F, #A % 2 = 1)
    (heven : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) % 2 = 0) : #F ≤ Fintype.card ι := by
  let v : F → ι → ZMod 2 := fun A i => if i ∈ A.val then 1 else 0
  have hdot : ∀ A B : F, ∑ i, v A i * v B i = ((#(A.val ∩ B.val) : ℕ) : ZMod 2) := by
    intro A B
    simp only [v, ite_zero_mul_ite_zero, mul_one]
    rw [sum_boole]
    congr 2
    ext i
    simp
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg A
    have h := congrArg (fun w : ι → ZMod 2 => ∑ i, w i * v A i) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
      sum_const_zero] at h
    simp only [sum_mul] at h
    rw [sum_comm] at h
    simp only [mul_assoc, ← mul_sum, hdot] at h
    rw [sum_eq_single A (fun B _ hBA => ?_) (by simp)] at h
    · have : ((#(A.val ∩ A.val) : ℕ) : ZMod 2) = 1 := by
        rw [inter_self, show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) by simp,
          ZMod.natCast_eq_natCast_iff']
        simpa using hodd A.val A.property
      rwa [this, mul_one] at h
    · rw [(ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero
        (heven B.val B.property A.val A.property fun h => hBA (Subtype.ext h))), mul_zero]
  have := hli.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this

/-! ### The modular version of Deza, Frankl and Wilson -/

/-- **Modular Frankl–Wilson.** Let `p` be a prime and `L` a set of `s` residues mod `p`. If no
member of `F` has size in `L` mod `p`, but any two distinct members meet in a number of points
lying in `L` mod `p`, then `|F| ≤ ∑_{i ≤ s} C(n, i)`. Over `𝔽_p` the polynomials
`f_A(X) = ∏_{l ∈ L} (|A ∩ X| - l)` satisfy `f_A(A) ≠ 0` and `f_A(B) = 0` for `B ≠ A`. -/
theorem card_le_modular [Fintype ι] {p : ℕ} [Fact p.Prime] {L : Finset (ZMod p)}
    {F : Finset (Finset ι)} (hA : ∀ A ∈ F, ((#A : ℕ) : ZMod p) ∉ L)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ((#(A ∩ B) : ℕ) : ZMod p) ∈ L) :
    #F ≤ ∑ i ∈ range (#L + 1), (Fintype.card ι).choose i := by
  set fM : Finset ι → Finset ι → ZMod p :=
    fun A X => ∏ l ∈ L, (((#(A ∩ X) : ℕ) : ZMod p) - id l)
  have hli0 : LinearIndependent (ZMod p) fun A : F => fM A.val := by
    rw [Fintype.linearIndependent_iff]
    intro g hg A
    have hev := congrFun hg A.val
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [sum_eq_single A (fun B _ hBA => ?_) (by simp)] at hev
    · have : fM A.val A.val ≠ 0 := by
        simp only [fM, inter_self, id]
        exact prod_ne_zero_iff.2 fun l hl => sub_ne_zero.2 fun h => hA A.val A.property (h ▸ hl)
      exact (mul_eq_zero.1 hev).resolve_right this
    · have hBA' : B.val ≠ A.val := fun h => hBA (Subtype.ext h)
      simp only [fM, id]
      rw [prod_eq_zero (hF B.val B.property A.val A.property hBA')
          (sub_self _), mul_zero]
  have hli : LinearIndependent (ZMod p)
      fun A : F => (⟨fM A.val, prod_mem A.val L id⟩ : V (ZMod p) ι #L) :=
    LinearIndependent.of_comp (V (ZMod p) ι #L).subtype hli0
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at h1
  have h2 : finrank (ZMod p) (V (ZMod p) ι #L) ≤
      #((univ.filter fun S : Finset ι => #S ≤ #L).image (mono (K := ZMod p))) :=
    finrank_span_finset_le_card _
  exact h1.trans (h2.trans (card_image_le.trans (card_filter_card_le _).le))

/-- **Frankl–Wilson for forbidden intersection `p - 1`.** For a prime `p`, a family of
`(2p - 1)`-sets no two of which meet in exactly `p - 1` points has at most `∑_{i < p} C(n, i)`
members. This is the bound behind the Frankl–Wilson explicit Ramsey graphs and the
Kahn–Kalai counterexample to Borsuk's conjecture. -/
theorem card_le_of_inter_ne [Fintype ι] {p : ℕ} [hp : Fact p.Prime] {F : Finset (Finset ι)}
    (hk : ∀ A ∈ F, #A = 2 * p - 1) (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ≠ p - 1) :
    #F ≤ ∑ i ∈ range p, (Fintype.card ι).choose i := by
  have hp2 := hp.out.two_le
  set L := (univ : Finset (ZMod p)).erase ((p - 1 : ℕ) : ZMod p)
  have hL : #L + 1 = p := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  rw [← hL]
  refine card_le_modular (L := L) (fun A hA => ?_) (fun A hA B hB hAB => ?_)
  · simp only [L, mem_erase, mem_univ, and_true, not_not, hk A hA]
    rw [ZMod.natCast_eq_natCast_iff', show 2 * p - 1 = (p - 1) + p by omega, Nat.add_mod_right]
  · simp only [L, mem_erase, mem_univ, and_true]
    rw [ne_eq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show p - 1 < p by omega)]
    have hm : #(A ∩ B) < 2 * p - 1 := by
      have hle : #(A ∩ B) ≤ #A := card_le_card inter_subset_left
      rcases hle.lt_or_eq with h | h
      · rwa [← hk A hA]
      · exfalso
        have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left h.ge
        have h2 : A ⊆ B := h1 ▸ inter_subset_right
        exact hAB (eq_of_subset_of_card_le h2 (by rw [hk A hA, hk B hB]))
    have hne := hF A hA B hB hAB
    rcases Nat.lt_or_ge (#(A ∩ B)) p with h | h
    · rw [Nat.mod_eq_of_lt h]
      exact hne
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega

/-! ### The Frankl–Wilson Ramsey graph -/

theorem inter_lt_of_card_eq {A B : Finset ι} {k : ℕ} (hA : #A = k) (hB : #B = k) (hAB : A ≠ B) :
    #(A ∩ B) < k := by
  have hle : #(A ∩ B) ≤ #A := card_le_card inter_subset_left
  rcases hle.lt_or_eq with h | h
  · rwa [← hA]
  · exfalso
    have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left h.ge
    have h2 : A ⊆ B := h1 ▸ inter_subset_right
    exact hAB (eq_of_subset_of_card_le h2 (by rw [hA, hB]))

/-- **Cliques of the Frankl–Wilson graph.** For a prime `p`, a family of `(p² - 1)`-sets any two
of which meet in a number of points `≢ -1 (mod p)` has at most `∑_{i < p} C(n, i)` members. -/
theorem ramsey_clique [Fintype ι] {p : ℕ} [hp : Fact p.Prime] {F : Finset (Finset ι)}
    (hk : ∀ A ∈ F, #A = p * p - 1)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) % p ≠ p - 1) :
    #F ≤ ∑ i ∈ range p, (Fintype.card ι).choose i := by
  have hp2 := hp.out.two_le
  set L := (univ : Finset (ZMod p)).erase ((p - 1 : ℕ) : ZMod p)
  have hL : #L + 1 = p := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  rw [← hL]
  refine card_le_modular (L := L) (fun A hA => ?_) (fun A hA B hB hAB => ?_)
  · simp only [L, mem_erase, mem_univ, and_true, not_not, hk A hA]
    have : p * p - 1 = (p - 1) + p * (p - 1) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega
    rw [ZMod.natCast_eq_natCast_iff', this, Nat.add_mul_mod_self_left]
  · simp only [L, mem_erase, mem_univ, and_true]
    rw [ne_eq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show p - 1 < p by omega)]
    exact hF A hA B hB hAB

/-- **Independent sets of the Frankl–Wilson graph.** For a prime `p`, a family of
`(p² - 1)`-sets any two of which meet in a number of points `≡ -1 (mod p)` has at most
`C(n, p - 1)` members: the intersection sizes lie in `{p - 1, 2p - 1, …, p² - p - 1}`, and
Ray-Chaudhuri–Wilson applies. With the clique bound, the graph on the `C(n, p² - 1)` sets
joining sets whose intersection is `≢ -1 (mod p)` has neither cliques nor independent sets of
size exceeding `∑_{i < p} C(n, i)`. -/
theorem ramsey_indep [Fintype ι] {p : ℕ} [hp : Fact p.Prime] {F : Finset (Finset ι)}
    (hk : ∀ A ∈ F, #A = p * p - 1)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) % p = p - 1) :
    #F ≤ (Fintype.card ι).choose (p - 1) := by
  have hp2 := hp.out.two_le
  set L := (range (p - 1)).image fun i => i * p + (p - 1)
  have hL : #L = p - 1 := by
    rw [card_image_of_injective, card_range]
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (by simpa using hij)
  have hpp : (p - 1) * p + (p - 1) = p * p - 1 := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  rw [← hL]
  refine card_le_choose hk (fun l hl => ?_) (fun A hA B hB hAB => ?_)
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
    have hi' : i + 1 ≤ p - 1 := by simpa using hi
    have : (i + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hi'
    rw [add_mul, one_mul] at this
    omega
  · have hlt := inter_lt_of_card_eq (hk A hA) (hk B hB) hAB
    have hmod := hF A hA B hB hAB
    have hdiv := Nat.div_add_mod (#(A ∩ B)) p
    refine mem_image.2 ⟨#(A ∩ B) / p, ?_, ?_⟩
    · rw [mem_range]
      by_contra hq
      have : (p - 1) * p ≤ #(A ∩ B) / p * p := Nat.mul_le_mul_right p (by omega)
      rw [mul_comm p] at hdiv
      omega
    · rw [mul_comm p] at hdiv
      omega

end FranklWilson
