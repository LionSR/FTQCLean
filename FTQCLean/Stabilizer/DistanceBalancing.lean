/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Homological

/-!
# Distance balancing

Breuckmann and Eberhardt (arXiv:2103.06309v2, §4.1, main.tex L510) quote the distance balancing
of M. B. Hastings, *Weight reduction for quantum codes*, arXiv:1611.03790, in the form of
S. Evra, T. Kaufman and G. Zémor, *Decodable quantum LDPC codes beyond the `√n` distance
barrier using high dimensional expanders*, arXiv:2004.07935 (Definition `def:product` and
Theorem `thm:product`, source lines 990–1006): a quantum code is tensored with a classical code,
and one of the two distances is multiplied by the classical distance. The logical count
`k' = k l` and the equality `d_Z' = d_Z` are not formalized here.

Here the quantum code is the CSS code of a based complex `C₂ → C₁ → C₀` (`X`-checks `d₀`,
`Z`-checks `d₁ᵀ`, `n = |C₁|`, `r_X = |C₀|`), the classical code has check matrix
`H : 𝔽₂^{r × m}`, and the new code is the CSS code at degree `1` of `C ⊗ A` with
`A = (𝔽₂^r → 𝔽₂^m, Hᵀ)`: qubits `(C₁ × [m]) ⊕ (C₀ × [r])`, `X`-checks on `C₀ × [m]` and
`Z`-checks on `(C₂ × [m]) ⊕ (C₁ × [r])` (`DistanceBalancing.code`).

**Local fix (E5):** the review prints the parameters as `[[nm + r_X r, kl, d_X, d_Z d]]`. The
qubit count fixes the orientation above, and in it the logical classes that contain `x ⊗ c`
with `c` a classical codeword are the cohomology (logical `X`) classes: the multiplied
distance is the `X`-distance, `d_X' ≥ d_X d` (`DistanceBalancing.xDistGE_code`). As in EKZ
(hypothesis `H₂(Y) = 0`, "no redundant rows"), the classical checks are assumed independent,
`rank H = r`; without it the classes of `H₀(C) ⊗ H₁(A)` can have small weight. EKZ state the
theorem for the co-complex, which exchanges the roles of `X` and `Z`. Recorded in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`.

## Main definitions

* `DistanceBalancing.checkX`, `DistanceBalancing.checkZ`, `DistanceBalancing.code`.

## Main statements

* `DistanceBalancing.card_qubits`: `nm + r_X r` qubits.
* `DistanceBalancing.xDistGE_code`, `DistanceBalancing.le_xDistance_code`: `d_X' ≥ d_X d`.
-/

open Finset Matrix Module

namespace DistanceBalancing

variable (C : BasedComplex) {R M : Type} [Fintype R] [Fintype M] [DecidableEq R] [DecidableEq M]
  (H : Matrix R M F2)

/-- The qubits `(C₁ × [m]) ⊕ (C₀ × [r])` of the balanced code. -/
abbrev Qubit (R M : Type) : Type := (C.Cell 1 × M) ⊕ (C.Cell 0 × R)

/-- The `X`-check matrix `(d₀ ⊗ id, id ⊗ Hᵀ)` on `C₀ × [m]`: the boundary of `C ⊗ A` out of
degree `1` (EKZ, arXiv:2004.07935, Definition `def:product`, after reversing the complex). -/
def checkX : Matrix (C.Cell 0 × M) (Qubit C R M) F2 :=
  Matrix.of fun x => Sum.elim (fun y => if x.2 = y.2 then C.d 0 x.1 y.1 else 0)
    (fun y => if x.1 = y.1 then H y.2 x.2 else 0)

/-- The `Z`-check matrix, the transpose of the boundary of `C ⊗ A` into degree `1`:
rows `(C₂ × [m]) ⊕ (C₁ × [r])`. -/
def checkZ : Matrix ((C.Cell 2 × M) ⊕ (C.Cell 1 × R)) (Qubit C R M) F2 :=
  Matrix.of fun z => Sum.elim
    (fun p => Sum.elim (fun y => if p.2 = y.2 then C.d 1 y.1 p.1 else 0) (fun _ => 0))
    (fun p => Sum.elim (fun y => if p.1 = y.1 then H p.2 y.2 else 0)
      (fun y => if p.2 = y.2 then C.d 0 y.1 p.1 else 0)) z

variable {C H}

/-- The `X`-part of a vector on the qubits, as a family of columns indexed by the bits. -/
def colX (x : Qubit C R M → F2) (a : M) : C.Cell 1 → F2 := fun c1 => x (Sum.inl (c1, a))

/-- The part of a vector on `C₀ × [r]`, as a family of columns indexed by the checks. -/
def colY (x : Qubit C R M → F2) (b : R) : C.Cell 0 → F2 := fun c0 => x (Sum.inr (c0, b))

theorem checkZ_mulVec_inl (x : Qubit C R M → F2) (c2 : C.Cell 2) (a : M) :
    (checkZ C H *ᵥ x) (Sum.inl (c2, a)) = ((C.d 1)ᵀ *ᵥ colX x a) c2 := by
  simp only [Matrix.mulVec, dotProduct, checkZ, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_sum_type, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
    Fintype.sum_prod_type, colX, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb])
    (by simp)]
  simp

theorem checkZ_mulVec_inr (x : Qubit C R M → F2) (c1 : C.Cell 1) (b : R) :
    (checkZ C H *ᵥ x) (Sum.inr (c1, b)) =
      (H *ᵥ fun a => colX x a c1) b + ((C.d 0)ᵀ *ᵥ colY x b) c1 := by
  simp only [Matrix.mulVec, dotProduct, checkZ, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_sum_type, Sum.elim_inl, Fintype.sum_prod_type, colX, colY,
    Matrix.transpose_apply]
  congr 1
  · rw [Finset.sum_eq_single c1 (fun c _ hc => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hc])
      (by simp)]
    simp
  · rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b (fun b' _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb])
      (by simp)]
    simp

omit [Fintype R] [DecidableEq R] in
theorem vecMul_checkX_inl (y : C.Cell 0 × M → F2) (c1 : C.Cell 1) (a : M) :
    (y ᵥ* checkX C H) (Sum.inl (c1, a)) = ((fun c0 => y (c0, a)) ᵥ* C.d 0) c1 := by
  simp only [Matrix.vecMul, dotProduct, checkX, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb])
    (by simp)]
  simp

omit [Fintype R] [DecidableEq R] in
theorem vecMul_checkX_inr (y : C.Cell 0 × M → F2) (c0 : C.Cell 0) (b : R) :
    (y ᵥ* checkX C H) (Sum.inr (c0, b)) = (H *ᵥ fun a => y (c0, a)) b := by
  simp only [Matrix.vecMul, dotProduct, checkX, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_prod_type, Matrix.mulVec]
  rw [Finset.sum_eq_single c0 (fun c _ hc => Finset.sum_eq_zero fun _ _ => by simp [hc])
    (by simp)]
  simp [mul_comm]

theorem checkZ_mulVec_vecMul_checkX (y : C.Cell 0 × M → F2) :
    checkZ C H *ᵥ (y ᵥ* checkX C H) = 0 := by
  funext q
  rcases q with ⟨c2, a⟩ | ⟨c1, b⟩
  · rw [checkZ_mulVec_inl, Pi.zero_apply]
    have hX : colX (y ᵥ* checkX C H) a = (fun c0 => y (c0, a)) ᵥ* C.d 0 :=
      funext fun c1 => vecMul_checkX_inl y c1 a
    rw [hX, Matrix.mulVec_transpose, Matrix.vecMul_vecMul, C.sq 0, Matrix.vecMul_zero,
      Pi.zero_apply]
  · rw [checkZ_mulVec_inr, Pi.zero_apply]
    have hX : (fun a => colX (y ᵥ* checkX C H) a c1) =
        fun a => ((fun c0 => y (c0, a)) ᵥ* C.d 0) c1 :=
      funext fun a => vecMul_checkX_inl y c1 a
    have hY : colY (y ᵥ* checkX C H) b = fun c0 => (H *ᵥ fun a => y (c0, a)) b :=
      funext fun c0 => vecMul_checkX_inr y c0 b
    rw [hX, hY]
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum]
    conv_lhs => arg 1; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c0 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [show H b a * (y (c0, a) * C.d 0 c0 c1) = C.d 0 c0 c1 * (H b a * y (c0, a)) by ring]
    exact CharTwo.add_self_eq_zero _

/-- `H_X' H_Z'ᵀ = 0`. -/
theorem checkX_mul_checkZ_transpose : checkX C H * (checkZ C H)ᵀ = 0 := by
  classical
  refine Matrix.ext fun i j => ?_
  have h := congrFun (checkZ_mulVec_vecMul_checkX (C := C) (H := H) (Pi.single i 1)) j
  rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, Matrix.single_one_vecMul] at h
  exact h

variable (C H) in
/-- **The distance-balanced code** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1, L510;
Evra–Kaufman–Zémor, arXiv:2004.07935, Definition `def:product`; Hastings, arXiv:1611.03790):
the CSS code at degree `1` of `C ⊗ A`, `A = (𝔽₂^r → 𝔽₂^m, Hᵀ)`. -/
noncomputable def code : CSSCode (Qubit C R M) :=
  CSSCode.ofCheck (checkX C H) (checkZ C H) checkX_mul_checkZ_transpose

omit [DecidableEq R] [DecidableEq M] in
variable (C R M) in
/-- The number of qubits is `n m + r_X r` (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1,
L510; EKZ, arXiv:2004.07935, Theorem `thm:product-overview`). -/
theorem card_qubits :
    Fintype.card (Qubit C R M) =
      Fintype.card (C.Cell 1) * Fintype.card M + Fintype.card (C.Cell 0) * Fintype.card R := by
  simp [Qubit, Fintype.card_sum, Fintype.card_prod]

omit [DecidableEq R] [DecidableEq M] in
/-- The weight of a vector on the qubits bounds the total weight of its columns on `C₁ × [m]`. -/
theorem sum_hammingNorm_colX_le (x : Qubit C R M → F2) :
    ∑ a, hammingNorm (colX x a) ≤ hammingNorm x := by
  classical
  have h1 : ∑ a, hammingNorm (colX x a) =
      (univ.filter fun p : C.Cell 1 × M => x (Sum.inl p) ≠ 0).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hammingNorm, Finset.card_filter]
    rfl
  rw [h1, hammingNorm]
  refine Finset.card_le_card_of_injOn Sum.inl (fun p hp => ?_) Sum.inl_injective.injOn
  simpa using (Finset.mem_filter.1 hp).2

/-- **Distance balancing multiplies the `X`-distance** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.1, L510; Evra–Kaufman–Zémor, arXiv:2004.07935, Theorem `thm:product`).
If the classical checks are independent (`rank H = r`, EKZ's `H₂(Y) = 0`), the original code has
`X`-distance at least `d_X` and every nonzero codeword of `ker H` has weight at least `d`, then
the balanced code has `X`-distance at least `d_X d`. **Local fix (E5):** the review attaches
the factor `d` to `d_Z`; in the orientation fixed by the qubit count `nm + r_X r` it is the
`X`-distance (`docs/paper-gaps/breuckmann_eberhardt_errata.tex`). -/
theorem xDistGE_code (hH : H.rank = Fintype.card R) {dX d : ℕ} (hC : (C.css 0).XDistGE dX)
    (hd : ∀ v, H *ᵥ v = 0 → v ≠ 0 → d ≤ hammingNorm v) : (code C H).XDistGE (dX * d) := by
  classical
  rw [code, CSSCode.xDistGE_ofCheck_iff]
  rw [BasedComplex.css, CSSCode.xDistGE_ofCheck_iff] at hC
  intro x hx hlt
  -- the cocycle conditions
  have hcoc : ∀ a, (C.d 1)ᵀ *ᵥ colX x a = 0 := fun a => funext fun c2 => by
    rw [← checkZ_mulVec_inl, hx, Pi.zero_apply, Pi.zero_apply]
  have hrel : ∀ b c1, (H *ᵥ fun a => colX x a c1) b = ((C.d 0)ᵀ *ᵥ colY x b) c1 :=
    fun b c1 => by
      have := congrFun hx (Sum.inr (c1, b))
      rw [checkZ_mulVec_inr, Pi.zero_apply] at this
      exact (CharTwo.add_eq_zero (R := F2)).1 this
  -- step 1: every column of `X` is a coboundary
  have hcol : ∀ a, colX x a ∈ LinearCode.ofGenerator (C.d 0) := by
    by_contra hne
    push Not at hne
    obtain ⟨a₀, ha₀⟩ := hne
    rw [← LinearCode.dual_dual (LinearCode.ofGenerator (C.d 0)), LinearCode.mem_dual] at ha₀
    push Not at ha₀
    obtain ⟨w, hw, hxw⟩ := ha₀
    rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hw
    set v : M → F2 := fun a => w ⬝ᵥ colX x a
    have hv : H *ᵥ v = 0 := funext fun b => by
      have h1 : (H *ᵥ v) b = w ⬝ᵥ fun c1 => (H *ᵥ fun a => colX x a c1) b := by
        simp only [v, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have h2 : (fun c1 => (H *ᵥ fun a => colX x a c1) b) = (C.d 0)ᵀ *ᵥ colY x b :=
        funext (hrel b)
      rw [h1, Pi.zero_apply, h2, Matrix.mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec,
        hw, dotProduct_zero]
    have hv0 : v ≠ 0 := fun h => hxw (congrFun h a₀)
    have hdv := hd v hv hv0
    have hbig : ∀ a, v a ≠ 0 → dX ≤ hammingNorm (colX x a) := fun a ha => by
      by_contra hlt'
      push Not at hlt'
      obtain ⟨y, hy⟩ := LinearCode.mem_ofGenerator.1 (hC _ (hcoc a) hlt')
      apply ha
      change w ⬝ᵥ colX x a = 0
      rw [← hy, dotProduct_comm, ← dotProduct_mulVec, hw, dotProduct_zero]
    have hsum : hammingNorm v * dX ≤ ∑ a, hammingNorm (colX x a) := by
      rw [hammingNorm, ← smul_eq_mul]
      refine (Finset.card_nsmul_le_sum _ _ _ fun a ha => hbig a (Finset.mem_filter.1 ha).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Nat.zero_le _)
    have := (sum_hammingNorm_colX_le x)
    have hmul : dX * d ≤ hammingNorm v * dX := by
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ hdv
    omega
  -- step 2: subtract a coboundary and solve the remaining part with a right inverse of `H`
  choose y₀ hy₀ using fun a => LinearCode.mem_ofGenerator.1 (hcol a)
  have hsurj := Matrix.mulVec_surjective_iff_rank_eq_card.2 hH
  choose rinv hrinv using fun b => hsurj (Pi.single b 1)
  set Y' : R → C.Cell 0 → F2 := fun b c0 => colY x b c0 + ∑ a, H b a * y₀ a c0
  have hY' : ∀ b, Y' b ᵥ* C.d 0 = 0 := fun b => by
    have h1 : colY x b ᵥ* C.d 0 = fun c1 => (H *ᵥ fun a => colX x a c1) b := funext fun c1 => by
      rw [hrel, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    have h2 : (fun c0 => ∑ a, H b a * y₀ a c0) ᵥ* C.d 0 =
        fun c1 => (H *ᵥ fun a => colX x a c1) b := funext fun c1 => by
      simp only [← hy₀, Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [show Y' b = colY x b + fun c0 => ∑ a, H b a * y₀ a c0 from rfl, Matrix.add_vecMul, h1, h2]
    exact funext fun _ => CharTwo.add_self_eq_zero _
  let z : C.Cell 0 × M → F2 := fun p => y₀ p.2 p.1 + ∑ b, rinv b p.2 * Y' b p.1
  refine LinearCode.mem_ofGenerator.2 ⟨z, funext fun q => ?_⟩
  rcases q with ⟨c1, a⟩ | ⟨c0, b⟩
  · rw [vecMul_checkX_inl]
    have hz : (fun c0 => z (c0, a)) = y₀ a + ∑ b, rinv b a • Y' b := funext fun c0 => by
      simp [z, Finset.sum_apply]
    rw [hz, Matrix.add_vecMul, Matrix.sum_vecMul]
    simp only [Matrix.smul_vecMul, hY', smul_zero, Finset.sum_const_zero, add_zero, hy₀]
    rfl
  · rw [vecMul_checkX_inr]
    have hz : (H *ᵥ fun a => z (c0, a)) b =
        (H *ᵥ fun a => y₀ a c0) b + ∑ b', (H *ᵥ rinv b') b * Y' b' c0 := by
      simp only [z, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hz]
    simp only [hrinv]
    rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [Ne.symm hb'])
      (by simp)]
    simp only [Pi.single_eq_same, one_mul, Y']
    simp only [Matrix.mulVec, dotProduct]
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    rfl

/-- The `X`-distance bound of `xDistGE_code` in terms of `CSSCode.xDistance`. -/
theorem le_xDistance_code (hH : H.rank = Fintype.card R) {dX d : ℕ}
    (hC : (dX : ℕ∞) ≤ (C.css 0).xDistance)
    (hd : ∀ v, H *ᵥ v = 0 → v ≠ 0 → d ≤ hammingNorm v) :
    ((dX * d : ℕ) : ℕ∞) ≤ (code C H).xDistance :=
  CSSCode.le_xDistance_iff.2 (xDistGE_code hH (CSSCode.le_xDistance_iff.1 hC) hd)

end DistanceBalancing
