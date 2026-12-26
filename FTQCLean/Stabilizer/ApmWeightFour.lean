/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.PermLift

/-!
# Words of weight four in codes of affine permutation matrices

Let `H` be the parity-check matrix of three block rows of affine permutation matrices, as in the
codes of Kasai and of Zhao et al. Every variable lies in exactly one check of each block row. A
word of `ker H` of weight four that contains the variable `v₁` contains, for each of the three
checks of `v₁`, a second variable of that check, and these three partners together with `v₁` are
the whole word. This file turns this observation into a finite certificate: if for every variable
`v₁` of a set of representatives and every choice of the block columns of the three partners some
check meets the four variables an odd number of times, then `ker H` has no word of weight four.
With even weights and distance at least four, the distance of `ker H` is then at least six.

The representatives may be taken up to the affine permutations that commute with every block:
such a permutation, applied to the coordinates of every block, maps `ker H` to itself.

The file also gives a check that a word with a short list as support lies in `ker H`, which only
looks at the checks that meet the list.

Source: K. Kasai, arXiv:2601.08824, Section 3; C. Zhao et al., arXiv:2604.16209, Appendix A.

## Main definitions

* `AllApm.listInd`: the word with a given list as support.
* `AllApm.certFour`, `AllApm.certAll`: the certificate against words of weight four.
* `AllApm.evenAll`: the check that a word with short support lies in `ker H`.

## Main results

* `AllApm.mulVec_apply`: a check of `H` sums the word at one variable of each block column.
* `AllApm.exists_partner`: every check of a variable of a word of `ker H` contains another variable
  of the word.
* `AllApm.mulVec_comp_eval`: affine permutations commuting with all blocks preserve `ker H`.
* `AllApm.six_le_minDist_ofCheck`: **a successful certificate gives distance at least six**.
* `AllApm.mulVec_listInd_eq_zero`: a word with short support whose checks are all even.
-/

open Finset Matrix

namespace AllApm

variable {J P : ℕ} [NeZero P] {κ : Type*} [Fintype κ]

/-- A check of the block matrix of affine permutations sums the word at the variable of each block
column that lies in this check. -/
theorem mulVec_apply (A : Fin J → κ → AffinePerm P) (v : κ × ZMod P → F2) (i : Fin J)
    (x : ZMod P) :
    (blockMatrix (fun i j => (A i j).toMatrix) *ᵥ v) (i, x) = ∑ j, v (j, (A i j).eval x) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockMatrix_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := AffinePerm.toMatrix_mulVec_apply (A i j) (fun y => v (j, y)) x
  simpa only [Matrix.mulVec, dotProduct] using h

theorem f2_eq_zero_of_ne_one {a : F2} (h : a ≠ 1) : a = 0 := by
  revert a h; decide

theorem f2_eq_one_of_ne_zero {a : F2} (h : a ≠ 0) : a = 1 := by
  revert a h; decide

/-- **Partners.** If a word of `ker H` contains the variable `(q, y)`, then the check of `(q, y)`
in every block row contains a variable of the word in another block column. -/
theorem exists_partner (A : Fin J → κ → AffinePerm P) {v : κ × ZMod P → F2}
    (hv : blockMatrix (fun i j => (A i j).toMatrix) *ᵥ v = 0) {q : κ} {y : ZMod P}
    (hqy : v (q, y) = 1) (i : Fin J) :
    ∃ q', q' ≠ q ∧ v (q', (A i q').eval ((A i q)⁻¹.eval y)) = 1 := by
  by_contra hcon
  push Not at hcon
  have h0 := congrFun hv (i, (A i q)⁻¹.eval y)
  rw [mulVec_apply, Finset.sum_eq_single q] at h0
  · rw [AffinePerm.eval_eval_inv, hqy] at h0
    exact one_ne_zero h0
  · exact fun j _ hj => f2_eq_zero_of_ne_one (hcon j hj)
  · exact fun h => absurd (Finset.mem_univ q) h

/-- **Symmetry.** An affine permutation that commutes with every block, applied to the coordinates
of every block, commutes with `H`. -/
theorem mulVec_comp_eval (A : Fin J → κ → AffinePerm P) (h : AffinePerm P)
    (hc : ∀ i j, Commute h (A i j)) (v : κ × ZMod P → F2) :
    blockMatrix (fun i j => (A i j).toMatrix) *ᵥ (fun p => v (p.1, h.eval p.2)) =
      fun p => (blockMatrix (fun i j => (A i j).toMatrix) *ᵥ v) (p.1, h.eval p.2) := by
  funext ⟨i, x⟩
  rw [mulVec_apply, mulVec_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := congrArg (fun f => AffinePerm.eval f x) (hc i j).eq
  simp only [AffinePerm.eval_mul] at h1
  rw [h1]

section ListWords

variable [DecidableEq κ]

/-- The word with the list `T` as support. -/
def listInd (T : List (κ × ZMod P)) : κ × ZMod P → F2 := fun p => if p ∈ T then 1 else 0

/-- The check `(i, x)` of the word `listInd T` is the number of members of `T` in this check. -/
theorem mulVec_listInd_apply (A : Fin J → κ → AffinePerm P) {T : List (κ × ZMod P)}
    (hT : T.Nodup) (i : Fin J) (x : ZMod P) :
    (blockMatrix (fun i j => (A i j).toMatrix) *ᵥ listInd T) (i, x) =
      ((T.countP fun w => (A i w.1).eval x == w.2 : ℕ) : F2) := by
  rw [mulVec_apply]
  simp only [listInd]
  rw [Finset.sum_boole, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hT.filter _)]
  congr 1
  refine Finset.card_bij (fun j _ => (j, (A i j).eval x)) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]
  · intro j₁ _ j₂ _ h
    exact (Prod.ext_iff.1 h).1
  · intro w hw
    simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hw
    refine ⟨w.1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hw.2]
      exact hw.1
    · rw [hw.2]

theorem hammingNorm_listInd {T : List (κ × ZMod P)} (hT : T.Nodup) :
    hammingNorm (listInd T) = T.length := by
  rw [hammingNorm, ← List.toFinset_card_of_nodup hT]
  congr 1
  ext p
  by_cases hp : p ∈ T <;> simp [listInd, hp]

theorem listInd_dotProduct {T S : List (κ × ZMod P)} (hT : T.Nodup) :
    listInd T ⬝ᵥ listInd S = ((T.countP fun w => w ∈ S : ℕ) : F2) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hT.filter _), dotProduct]
  simp only [listInd, mul_ite, mul_one, mul_zero]
  rw [show (∑ p, if p ∈ S then (if p ∈ T then (1 : F2) else 0) else 0) =
      ∑ p, if p ∈ T ∧ p ∈ S then (1 : F2) else 0 from
    Finset.sum_congr rfl fun p _ => by
      by_cases h1 : p ∈ T <;> by_cases h2 : p ∈ S <;> simp [h1, h2],
    Finset.sum_boole]
  congr 2
  ext p
  simp

end ListWords

/-! ### The certificate against words of weight four -/

section Certificate

variable [DecidableEq κ]

/-- Whether the check `(i, x)` meets the list `T` an odd number of times. -/
def oddAt (A : Fin 3 → κ → AffinePerm P) (T : List (κ × ZMod P)) (i : Fin 3) (x : ZMod P) :
    Bool :=
  (T.countP fun w => (A i w.1).eval x == w.2) % 2 == 1

/-- The variable in the block column `q'` of the check of `(q, y)` in the block row `i`. -/
def partner (A : Fin 3 → κ → AffinePerm P) (i : Fin 3) (q : κ) (y : ZMod P) (q' : κ) :
    κ × ZMod P :=
  (q', (A i q').eval ((A i q)⁻¹.eval y))

/-- The certificate for the variable `(q₁, r)` and the partners in the block columns `q₂, q₃, q₄`:
the four variables are distinct, and one of their checks meets them an odd number of times. -/
def certFour (A : Fin 3 → κ → AffinePerm P) (q₁ : κ) (r : ZMod P) (q₂ q₃ q₄ : κ) : Bool :=
  let T := [partner A 0 q₁ r q₂, partner A 1 q₁ r q₃, partner A 2 q₁ r q₄, (q₁, r)]
  (partner A 0 q₁ r q₂ != partner A 1 q₁ r q₃ && partner A 0 q₁ r q₂ != partner A 2 q₁ r q₄ &&
    partner A 1 q₁ r q₃ != partner A 2 q₁ r q₄) &&
    T.any fun u => [1, 2, 0].any fun i => oddAt A T i ((A i u.1)⁻¹.eval u.2)

/-- The certificate for all block columns `qs` and all representatives `reps`. -/
def certAll (A : Fin 3 → κ → AffinePerm P) (qs : List κ) (reps : List (ZMod P)) : Bool :=
  qs.all fun q₁ => reps.all fun r => qs.all fun q₂ => qs.all fun q₃ => qs.all fun q₄ =>
    q₂ == q₁ || q₃ == q₁ || q₄ == q₁ || certFour A q₁ r q₂ q₃ q₄

/-- A successful certificate excludes a word of weight four with the variable `(q₁, r)` and the
partners in the block columns `q₂, q₃, q₄`. -/
theorem not_weight_four (A : Fin 3 → κ → AffinePerm P) {v : κ × ZMod P → F2}
    (hv : blockMatrix (fun i j => (A i j).toMatrix) *ᵥ v = 0) (hw : hammingNorm v = 4)
    {q₁ q₂ q₃ q₄ : κ} {r : ZMod P} (h₂ : q₂ ≠ q₁) (h₃ : q₃ ≠ q₁) (h₄ : q₄ ≠ q₁)
    (hv₁ : v (q₁, r) = 1) (hv₂ : v (partner A 0 q₁ r q₂) = 1)
    (hv₃ : v (partner A 1 q₁ r q₃) = 1) (hv₄ : v (partner A 2 q₁ r q₄) = 1)
    (hc : certFour A q₁ r q₂ q₃ q₄ = true) : False := by
  simp only [certFour, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at hc
  obtain ⟨⟨⟨d₂₃, d₂₄⟩, d₃₄⟩, u, hu, i, -, hodd⟩ := hc
  set T := [partner A 0 q₁ r q₂, partner A 1 q₁ r q₃, partner A 2 q₁ r q₄, (q₁, r)] with hTdef
  have d₂ : partner A 0 q₁ r q₂ ≠ (q₁, r) := fun h => h₂ (Prod.ext_iff.1 h).1
  have d₃ : partner A 1 q₁ r q₃ ≠ (q₁, r) := fun h => h₃ (Prod.ext_iff.1 h).1
  have d₄ : partner A 2 q₁ r q₄ ≠ (q₁, r) := fun h => h₄ (Prod.ext_iff.1 h).1
  have hT : T.Nodup := by
    simp only [hTdef, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨d₂₃, d₂₄, d₂⟩, ⟨d₃₄, d₃⟩, d₄⟩
  have hsub : T.toFinset ⊆ Finset.univ.filter fun p => v p ≠ 0 := by
    intro p hp
    simp only [hTdef, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hp with rfl | rfl | rfl | rfl
    · rw [hv₂]; exact one_ne_zero
    · rw [hv₃]; exact one_ne_zero
    · rw [hv₄]; exact one_ne_zero
    · rw [hv₁]; exact one_ne_zero
  have hcard : (Finset.univ.filter fun p => v p ≠ 0).card ≤ T.toFinset.card := by
    rw [List.toFinset_card_of_nodup hT]
    exact hw.le
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hvT : v = listInd T := by
    funext p
    by_cases hp : p ∈ T
    · have hp' : p ∈ Finset.univ.filter fun p => v p ≠ 0 := hsub (List.mem_toFinset.2 hp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      simp only [listInd, hp, ite_true]
      exact f2_eq_one_of_ne_zero hp'
    · have hp' : p ∉ Finset.univ.filter fun p => v p ≠ 0 := by
        rw [← heq]; simpa using hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp'
      simp only [listInd, hp, ite_false]
      exact hp'
  have h0 := congrFun hv (i, (A i u.1)⁻¹.eval u.2)
  rw [hvT, mulVec_listInd_apply A hT] at h0
  simp only [oddAt, beq_iff_eq] at hodd
  rw [Pi.zero_apply, ZMod.natCast_eq_zero_iff] at h0
  omega

/-- **Distance six from the certificate.** If `ker H` has distance at least four, an affine
permutation of `syms` commuting with all blocks maps one of the representatives `reps` to every
coordinate, and the certificate succeeds, then `ker H` has distance at least six. -/
theorem six_le_minDist_ofCheck (A : Fin 3 → κ → AffinePerm P)
    (h4 : (4 : ℕ∞) ≤ ClassicalCode.minDist
      (LinearCode.ofCheck (blockMatrix fun i j => (A i j).toMatrix) : Set (κ × ZMod P → F2)))
    (qs : List κ) (hqs : ∀ q, q ∈ qs) (syms : List (AffinePerm P))
    (hsyms : ∀ h ∈ syms, ∀ i q,
      ((h.a : ZMod P) - 1) * (A i q).b = (((A i q).a : ZMod P) - 1) * h.b)
    (reps : List (ZMod P)) (hcover : ∀ y : ZMod P, ∃ h ∈ syms, ∃ r ∈ reps, h.eval r = y)
    (hcert : certAll A qs reps = true) :
    (6 : ℕ∞) ≤ ClassicalCode.minDist
      (LinearCode.ofCheck (blockMatrix fun i j => (A i j).toMatrix) : Set (κ × ZMod P → F2)) := by
  change ((6 : ℕ) : ℕ∞) ≤ _
  rw [LinearCode.natCast_le_minDist_iff]
  intro v hvmem hv0
  have hge4 := (LinearCode.natCast_le_minDist_iff _ (d := 4)).1 (by simpa using h4) v hvmem hv0
  rw [LinearCode.mem_ofCheck] at hvmem
  have heven := even_hammingNorm_of_allApm_mulVec_eq_zero (by norm_num : 0 < 3) A hvmem
  have hne4 : hammingNorm v ≠ 4 := by
    intro hw
    obtain ⟨⟨q₁, y₁⟩, hp⟩ : ∃ p, v p ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv0 (funext hcon)
    obtain ⟨h, hh, r, hr, hhr⟩ := hcover y₁
    have hc : ∀ i q, Commute h (A i q) := fun i q =>
      (AffinePerm.commute_iff _ _).2 (hsyms h hh i q)
    set v' : κ × ZMod P → F2 := fun p => v (p.1, h.eval p.2) with hv'def
    have hv' : blockMatrix (fun i j => (A i j).toMatrix) *ᵥ v' = 0 := by
      rw [hv'def, mulVec_comp_eval A h hc v, hvmem]
      rfl
    have hw' : hammingNorm v' = 4 := by
      have : v' = v ∘ Equiv.prodCongr (Equiv.refl κ) h.toEquiv := rfl
      rw [this, hammingNorm_comp_equiv, hw]
    have hv₁ : v' (q₁, r) = 1 := by
      simp only [hv'def, hhr]
      exact f2_eq_one_of_ne_zero hp
    obtain ⟨q₂, h₂, hv₂⟩ := exists_partner A hv' hv₁ 0
    obtain ⟨q₃, h₃, hv₃⟩ := exists_partner A hv' hv₁ 1
    obtain ⟨q₄, h₄, hv₄⟩ := exists_partner A hv' hv₁ 2
    have hcert' : certFour A q₁ r q₂ q₃ q₄ = true := by
      simp only [certAll, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcert
      rcases hcert q₁ (hqs q₁) r hr q₂ (hqs q₂) q₃ (hqs q₃) q₄ (hqs q₄) with
        ((h | h) | h) | h
      · exact absurd h h₂
      · exact absurd h h₃
      · exact absurd h h₄
      · exact h
    exact not_weight_four A hv' hw' h₂ h₃ h₄ hv₁ hv₂ hv₃ hv₄ hcert'
  obtain ⟨m, hm⟩ := heven
  omega

end Certificate

/-! ### Words with short support -/

section ShortSupport

variable [DecidableEq κ]

/-- Whether every check that meets the list `T` meets it an even number of times. -/
def evenAll (A : Fin J → κ → AffinePerm P) (rows : List (Fin J)) (T : List (κ × ZMod P)) :
    Bool :=
  T.all fun u => rows.all fun i =>
    (T.countP fun w => (A i w.1).eval ((A i u.1)⁻¹.eval u.2) == w.2) % 2 == 0

/-- A word with short support lies in `ker H` if every check meeting its support meets it an even
number of times. -/
theorem mulVec_listInd_eq_zero (A : Fin J → κ → AffinePerm P) (rows : List (Fin J))
    (hrows : ∀ i, i ∈ rows) {T : List (κ × ZMod P)} (hT : T.Nodup) (h : evenAll A rows T = true) :
    blockMatrix (fun i j => (A i j).toMatrix) *ᵥ listInd T = 0 := by
  funext ⟨i, x⟩
  rw [mulVec_listInd_apply A hT, Pi.zero_apply, ZMod.natCast_eq_zero_iff]
  by_cases hx : ∃ u ∈ T, (A i u.1).eval x = u.2
  · obtain ⟨u, hu, hux⟩ := hx
    have hxe : x = (A i u.1)⁻¹.eval u.2 := by rw [← hux, AffinePerm.eval_inv_eval]
    simp only [evenAll, List.all_eq_true, beq_iff_eq] at h
    have := h u hu i (hrows i)
    rw [← hxe] at this
    omega
  · push Not at hx
    rw [List.countP_eq_zero.2 fun w hw => by simpa using hx w hw]
    exact dvd_zero 2

end ShortSupport

end AllApm
