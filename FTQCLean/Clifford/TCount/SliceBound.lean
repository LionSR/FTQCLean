/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.HadamardFree

/-!
# Gram matrices of rows and the slice bound

* `TCount.card_ge_rank_gram`: `k` vectors `z_1, …, z_k ∈ 𝔽₂^D` have `k ≥ rank Γ`, where
  `Γ_{ab} = ∑ᵢ z_{ia} z_{ib}` is their Gram matrix in the column sense.
* `TCount.card_ge_rank_gram_succ`: if moreover every column has even weight (`Γ` has zero
  diagonal) and `Γ ≠ 0`, then `k ≥ rank Γ + 1`.

These are the lower bounds of Lempel's theorem (A. Lempel, *Matrix factorization over GF(2)
and trace-orthogonal bases of GF(2^n)*, SIAM J. Comput. 4 (1975)): the least number of rows of
`Y` with `Yᵀ Y = Γ` is `rank Γ`, or `rank Γ + 1` when `Γ ≠ 0` has zero diagonal.

* `TCount.slice_rows`, `TCount.Circuit.tCount_ge_slice`: a controlled diagonal Clifford with
  Gram matrix `Γ ≠ 0` needs `2μ + (μ mod 2)` `T` gates, `μ = rank Γ + [diag Γ = 0]`, in the
  Hadamard-free model of `TCount.Circuit` (gates CNOT, X, `T^k`; clean ancillas; no
  measurement; exact). This is the lower bound of Campbell and Howard (PRA 95, 022316 (2017),
  App. C), with a short proof: split the odd terms by the control bit.
* `TCount.Circuit.controlledS_tCount_ge`: controlled-`S^{⊗k}` needs `2k + (k mod 2)`.

Upper bounds (constructions) are not formalized here.
-/

open Module Matrix

namespace TCount

variable {K D : Type*} [Fintype K] [Fintype D] [DecidableEq D]

/-- The Gram matrix `Zᵀ Z` of rows `Z`. -/
def gram (Z : K → D → ZMod 2) : Matrix D D (ZMod 2) := (Matrix.of Z)ᵀ * Matrix.of Z

omit [DecidableEq D] [Fintype D] in
/-- `k` rows have a Gram matrix of rank at most `k`. -/
theorem card_ge_rank_gram [Finite D] (Z : K → D → ZMod 2) : (gram Z).rank ≤ Fintype.card K := by
  calc (gram Z).rank ≤ ((Matrix.of Z)ᵀ).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card K := Matrix.rank_le_card_width _

omit [DecidableEq D] [Fintype D] in
/-- Rows with even-weight columns and a nonzero Gram matrix number at least `rank + 1`. -/
theorem card_ge_rank_gram_succ [Finite D] (Z : K → D → ZMod 2) (heven : ∀ a, ∑ i, Z i a = 0)
    (hne : gram Z ≠ 0) : (gram Z).rank + 1 ≤ Fintype.card K := by
  classical
  set M := Matrix.of Z
  have h1 : (gram Z).rank ≤ Mᵀ.rank := Matrix.rank_mul_le_left _ _
  by_contra hlt
  have hrk : Mᵀ.rank = Fintype.card K := by
    have := Matrix.rank_le_card_width Mᵀ
    omega
  -- `Mᵀ` is injective, but kills the all-ones vector
  have hinj : Function.Injective Mᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot]
    have := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, hrk, finrank_fintype_fun_eq_card] at this
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hone : Mᵀ *ᵥ (fun _ => (1 : ZMod 2)) = 0 := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply, mul_one,
      Pi.zero_apply]
    exact heven a
  have h0 : (fun _ : K => (1 : ZMod 2)) = 0 := hinj (by
    rw [Matrix.mulVecLin_apply, hone, map_zero])
  apply hne
  have hK : IsEmpty K := by
    constructor; intro i; have := congrFun h0 i; simp at this
  ext a b
  simp [gram, Matrix.mul_apply]

/-- **Rows of a phase polynomial with general moments** (arXiv:2610.01024v3, Fact 9): the odd
rows of any representation have column sums `M1`, pairwise column products `M2` and triple
products `M3`, when these are the moments of the gate read by `Δ1`, `Δ2`, `Δ3`. -/
theorem exists_oddRows {L : List (Term D)} {φ : (D → ZMod 2) → ZMod 8} {c : ZMod 8}
    (hL : ∀ x, evalTerms L x = φ x + c) (M1 : D → ZMod 2) (M2 : D → D → ZMod 2)
    (M3 : D → D → D → ZMod 2)
    (h1 : ∀ a, 4 * Δ1 φ a = four (M1 a))
    (h2 : ∀ a b, a ≠ b → 2 * Δ2 φ a b = four (M2 a b))
    (h3 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → Δ3 φ a b c = four (M3 a b c)) :
    ∃ Y : Fin (oddCount L) → D → ZMod 2, (∀ a, ∑ j, Y j a = M1 a) ∧
      (∀ a b, a ≠ b → ∑ j, Y j a * Y j b = M2 a b) ∧
      ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∑ j, Y j a * Y j b * Y j c = M3 a b c := by
  have hfun : evalTerms L = fun x => φ x + c := funext hL
  set O := L.filter fun τ => odd8 τ.coeff = 1 with hO
  have hlen : oddCount L = O.length := oddCount_eq_length L
  let Y : Fin O.length → D → ZMod 2 := fun j a => (O[j.val]).form.lin a
  have hsum : ∀ g : Term D → ZMod 2, ∑ j : Fin O.length, g O[j.val] =
      (L.map fun τ => odd8 τ.coeff * g τ).sum := by
    intro g; rw [Fin.sum_univ_fun_getElem, sum_odd8_mul]
  rw [hlen]
  refine ⟨Y, fun a => ?_, fun a b hab => ?_, fun a b c' hab hac hbc => ?_⟩
  · apply four_injective
    rw [hsum (fun τ => τ.form.lin a), ← four_Δ1_evalTerms, hfun, Δ1_add_const, h1]
  · apply four_injective
    rw [hsum (fun τ => τ.form.lin a * τ.form.lin b), ← two_Δ2_evalTerms L hab, hfun,
      Δ2_add_const, h2 a b hab]
  · apply four_injective
    rw [hsum (fun τ => τ.form.lin a * τ.form.lin b * τ.form.lin c'),
      ← Δ3_evalTerms L hab hac hbc, hfun, Δ3_add_const, h3 a b c' hab hac hbc]

section Slice

variable {J E : Type*} [Fintype J] [Fintype E] [DecidableEq E]

lemma sum_subtype_eq_one (Y : J → ZMod 2) (f : J → ZMod 2) [DecidablePred fun j => Y j = 1] :
    ∑ j : {j // Y j = 1}, f j = ∑ j, Y j * f j := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => Y j = 1) (by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases (show Y j = 0 ∨ Y j = 1 by generalize Y j = z; revert z; decide) with h | h <;> simp [h]

lemma sum_subtype_eq_zero (Y : J → ZMod 2) (f : J → ZMod 2) [DecidablePred fun j => Y j = 0] :
    ∑ j : {j // Y j = 0}, f j = ∑ j, (1 + Y j) * f j := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => Y j = 0) (by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases (show Y j = 0 ∨ Y j = 1 by generalize Y j = z; revert z; decide) with h | h
  · simp only [h, ↓reduceIte, add_zero, one_mul]
  · simp only [h, one_ne_zero, ↓reduceIte, zero_eq_mul]; left; rfl

/-- The Gram matrix `Γ` of a controlled diagonal Clifford: `θ` on the diagonal, `β` off it. -/
def ctrlGram (θ : E → ZMod 2) (β : E → E → ZMod 2) : Matrix E E (ZMod 2) :=
  Matrix.of fun i i' => if i = i' then θ i else β i i'

/-- `μ = rank Γ`, plus one when `Γ` has zero diagonal (Lempel's number). -/
noncomputable def lempel (θ : E → ZMod 2) (β : E → E → ZMod 2) : ℕ :=
  (ctrlGram θ β).rank + if ∀ i, θ i = 0 then 1 else 0

/-- Rows with Gram matrix `Γ` and column sums `θ` number at least `μ`. -/
lemma lempel_le_card {K : Type*} [Fintype K] (θ : E → ZMod 2) (β : E → E → ZMod 2)
    (hΓ : ctrlGram θ β ≠ 0) (Z : K → E → ZMod 2) (hg : gram Z = ctrlGram θ β)
    (hcol : ∀ i, ∑ j, Z j i = θ i) : lempel θ β ≤ Fintype.card K := by
  unfold lempel
  split_ifs with hθ
  · have := card_ge_rank_gram_succ Z (fun i => (hcol i).trans (hθ i)) (by rw [hg]; exact hΓ)
    rwa [hg] at this
  · have := card_ge_rank_gram Z
    rw [hg] at this
    omega

/-- **The slice bound** (new proof of the lower bound of Campbell and Howard, PRA 95, 022316
(2017), App. C). Split the odd rows by the bit of the control qubit `none`. Both halves
have Gram matrix `Γ` on the targets, so each has at least `μ` rows (Lempel); the half with the
control bit set has even size. Hence `2μ + (μ mod 2)` rows. -/
theorem slice_rows (Y : J → Option E → ZMod 2) (θ : E → ZMod 2) (β : E → E → ZMod 2)
    (hM1 : ∀ a, ∑ j, Y j a = 0)
    (hM2h : ∀ i, ∑ j, Y j none * Y j (some i) = θ i)
    (hM2 : ∀ i i', i ≠ i' → ∑ j, Y j (some i) * Y j (some i') = 0)
    (hM3 : ∀ i i', i ≠ i' → ∑ j, Y j none * Y j (some i) * Y j (some i') = β i i')
    (hΓ : ctrlGram θ β ≠ 0) :
    2 * lempel θ β + lempel θ β % 2 ≤ Fintype.card J := by
  classical
  let Z1 : {j // Y j none = 1} → E → ZMod 2 := fun j i => Y j.val (some i)
  let Z0 : {j // Y j none = 0} → E → ZMod 2 := fun j i => Y j.val (some i)
  have hsq : ∀ z : ZMod 2, z * z = z := by decide
  have hcol1 : ∀ i, ∑ j, Z1 j i = θ i := by
    intro i; rw [sum_subtype_eq_one (fun j => Y j none) (fun j => Y j (some i))]; exact hM2h i
  have hcol0 : ∀ i, ∑ j, Z0 j i = θ i := by
    intro i
    rw [sum_subtype_eq_zero (fun j => Y j none) (fun j => Y j (some i))]
    simp only [add_mul, one_mul, Finset.sum_add_distrib, hM1 (some i), hM2h i, zero_add]
  have hg1 : gram Z1 = ctrlGram θ β := by
    ext i i'
    simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ctrlGram]
    rw [sum_subtype_eq_one (fun j => Y j none) (fun j => Y j (some i) * Y j (some i'))]
    split_ifs with h
    · subst h; simp only [hsq]; exact hM2h i
    · simp only [← mul_assoc]; exact hM3 i i' h
  have hg0 : gram Z0 = ctrlGram θ β := by
    ext i i'
    simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ctrlGram]
    rw [sum_subtype_eq_zero (fun j => Y j none) (fun j => Y j (some i) * Y j (some i'))]
    simp only [add_mul, one_mul, Finset.sum_add_distrib]
    split_ifs with h
    · subst h; simp only [hsq, hM1 (some i), hM2h i, zero_add]
    · simp only [← mul_assoc, hM2 i i' h, hM3 i i' h, zero_add]
  -- each half has at least `μ` rows
  have b1 := lempel_le_card θ β hΓ Z1 hg1 hcol1
  have b0 := lempel_le_card θ β hΓ Z0 hg0 hcol0
  -- the half with the control bit set has even size
  have heven : (Fintype.card {j // Y j none = 1} : ZMod 2) = 0 := by
    have h1 : (Fintype.card {j // Y j none = 1} : ZMod 2) = ∑ _j : {j // Y j none = 1}, 1 := by
      simp
    rw [h1, sum_subtype_eq_one (fun j => Y j none) (fun _ => 1)]
    simpa using hM1 none
  have hsplit : Fintype.card {j // Y j none = 1} + Fintype.card {j // Y j none = 0} =
      Fintype.card J := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have : (Finset.univ.filter fun j => Y j none = 0) =
        Finset.univ.filter (fun j => ¬ Y j none = 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      generalize Y j none = z; revert z; decide
    rw [this, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hev : Fintype.card {j // Y j none = 1} % 2 = 0 := by
    obtain ⟨r, hr⟩ := (ZMod.natCast_eq_zero_iff_even).mp heven
    omega
  set c1 := Fintype.card {j // Y j none = 1}
  set c0 := Fintype.card {j // Y j none = 0}
  have : lempel θ β ≤ c0 := by convert b0
  have : lempel θ β ≤ c1 := by convert b1
  omega

end Slice

section Controlled

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **The slice bound for controlled diagonal Cliffords** (lower bound of Campbell and Howard,
PRA 95, 022316 (2017), App. C; a known result, proved here by splitting rows on the control
bit. The isotropy floor of arXiv:2610.01024 is one lower when `μ` is odd, its Open Problem
"the missing unit on controlled unitaries"; this bound settles only the controlled case, not
the general question asked there). Let `φ` be the phase of a gate on a control
`none` and targets `some i` whose moments are those of `|0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ U_t^2`: no
order-one moments, order-two moments `θ i` between the control and target `i` and none among
targets, order-three moments `β i i'` on the control and two targets and none among targets.
If `Γ ≠ 0`, every Hadamard-free circuit with clean ancillas implementing `φ` has `T`-count at
least `2μ + (μ mod 2)`, `μ = rank Γ + [θ = 0]`. -/
theorem Circuit.tCount_ge_slice {A : Type*} [DecidableEq A]
    {C : List (Gate (Option E ⊕ A))} {φ : (Option E → ZMod 2) → ZMod 8}
    (h : Circuit.Implements C φ) (θ : E → ZMod 2) (β : E → E → ZMod 2)
    (h1 : ∀ a, 4 * Δ1 φ a = 0)
    (h2h : ∀ i, 2 * Δ2 φ none (some i) = four (θ i))
    (h2 : ∀ i i', i ≠ i' → 2 * Δ2 φ (some i) (some i') = 0)
    (h3h : ∀ i i', i ≠ i' → Δ3 φ none (some i) (some i') = four (β i i'))
    (hΓ : ctrlGram θ β ≠ 0) :
    2 * lempel θ β + lempel θ β % 2 ≤ Circuit.tCount C := by
  classical
  obtain ⟨L, c, hcount, hL⟩ := Circuit.implements_terms h
  have hfun : evalTerms L = fun x => φ x + c := funext hL
  let M2 : Option E → Option E → ZMod 2 := fun a b =>
    (L.map fun τ => odd8 τ.coeff * (τ.form.lin a * τ.form.lin b)).sum
  let M3 : Option E → Option E → Option E → ZMod 2 := fun a b c' =>
    (L.map fun τ => odd8 τ.coeff * (τ.form.lin a * τ.form.lin b * τ.form.lin c')).sum
  have e2 : ∀ a b, a ≠ b → 2 * Δ2 φ a b = four (M2 a b) := by
    intro a b hab
    rw [← two_Δ2_evalTerms L hab, hfun, Δ2_add_const]
  have e3 : ∀ a b c', a ≠ b → a ≠ c' → b ≠ c' → Δ3 φ a b c' = four (M3 a b c') := by
    intro a b c' hab hac hbc
    rw [← Δ3_evalTerms L hab hac hbc, hfun, Δ3_add_const]
  obtain ⟨Y, hY1, hY2, hY3⟩ := exists_oddRows hL (fun _ => 0) M2 M3
    (fun a => by rw [h1, four_zero]) e2 e3
  have hs : (some : E → Option E).Injective := Option.some_injective E
  have hcard := slice_rows Y θ β hY1
    (fun i => by
      rw [hY2 _ _ (Option.some_ne_none i).symm]
      exact four_injective ((e2 _ _ (Option.some_ne_none i).symm).symm.trans (h2h i)))
    (fun i i' hii => by
      rw [hY2 _ _ (hs.ne hii)]
      exact four_injective ((e2 _ _ (hs.ne hii)).symm.trans ((h2 i i' hii).trans four_zero.symm)))
    (fun i i' hii => by
      rw [hY3 _ _ _ (Option.some_ne_none i).symm (Option.some_ne_none i').symm (hs.ne hii)]
      exact four_injective ((e3 _ _ _ (Option.some_ne_none i).symm
        (Option.some_ne_none i').symm (hs.ne hii)).symm.trans (h3h i i' hii)))
    hΓ
  rw [Fintype.card_fin, hcount] at hcard
  exact hcard

/-- The phase of controlled-`S^{⊗k}`: control `none`, targets `E`,
`x ↦ 2 · x_none · Σ_i x_i` modulo 8. -/
def csPhase (x : Option E → ZMod 2) : ZMod 8 :=
  2 * bitZ8 (x none) * ∑ i, bitZ8 (x (some i))

omit [Fintype E] in
lemma bitZ8_ind (S : Finset (Option E)) (a : Option E) :
    bitZ8 (F2.indicator S a) = if a ∈ S then 1 else 0 := by
  unfold F2.indicator; split_ifs <;> rfl

lemma csPhase_ind (S : Finset (Option E)) :
    csPhase (F2.indicator S) = if none ∈ S then 2 * ((Finset.univ.filter fun i => some i ∈ S).card :
      ZMod 8)
      else 0 := by
  simp only [csPhase, bitZ8_ind]
  split_ifs <;> simp [Finset.sum_boole]

/-- **Controlled-`S^{⊗k}` needs `2k + (k mod 2)` `T` gates** in the Hadamard-free model with
clean ancillas (Campbell and Howard, PRA 95, 022316 (2017), App. C; known. For `k = 1` the
known count 3 of controlled-`S`). Here `Γ` is the identity, so `μ = k`. -/
theorem Circuit.controlledS_tCount_ge {A : Type*} [DecidableEq A]
    {C : List (Gate (Option E ⊕ A))} [Nonempty E]
    (h : Circuit.Implements C (csPhase (E := E))) :
    2 * Fintype.card E + Fintype.card E % 2 ≤ Circuit.tCount C := by
  classical
  have hΓ : ctrlGram (fun _ : E => (1 : ZMod 2)) (fun _ _ => 0) = 1 := by
    ext i i'; simp [ctrlGram, Matrix.one_apply]
  have hμ : lempel (fun _ : E => (1 : ZMod 2)) (fun _ _ => 0) = Fintype.card E := by
    simp only [lempel, hΓ, Matrix.rank_one]
    obtain ⟨i⟩ := ‹Nonempty E›
    rw [ite_eq_right_iff.mpr (fun h => absurd (h i) one_ne_zero), add_zero]
  rw [← hμ]
  refine Circuit.tCount_ge_slice h _ _ ?_ ?_ ?_ ?_ ?_
  · intro a; simp only [Δ1, csPhase_ind]; rcases a with _ | i <;> simp
  · intro i
    simp only [Δ2, csPhase_ind]
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false, ↓reduceIte,
      Option.some.injEq, false_or, Finset.filter_eq', Finset.mem_univ, Finset.card_singleton,
      Nat.cast_one, mul_one, Finset.filter_false, Finset.card_empty, Nat.cast_zero, mul_zero,
      sub_zero, Finset.notMem_empty, add_zero]
    decide
  · intro i i' _
    simp [Δ2, csPhase_ind, -F2.indicator_empty]
  · intro i i' hii
    simp only [Δ3, csPhase_ind]
    simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, or_self, or_false,
      ↓reduceIte, Option.some.injEq, false_or, Finset.filter_or, Finset.filter_eq',
      Finset.mem_univ, Finset.singleton_union, Finset.card_pair hii, Nat.cast_ofNat,
      Finset.card_singleton, Nat.cast_one, mul_one, sub_zero, Finset.filter_false,
      Finset.card_empty, Nat.cast_zero, mul_zero, add_zero, Finset.notMem_empty]
    decide
  · rw [hΓ]; exact one_ne_zero

end Controlled

end TCount
