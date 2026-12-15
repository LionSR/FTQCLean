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
and one of the two distances is multiplied by the classical distance.

Here the quantum code is the CSS code of a based complex `C₂ → C₁ → C₀` (`X`-checks `d₀`,
`Z`-checks `d₁ᵀ`, `n = |C₁|`, `r_X = |C₀|`), the classical code has check matrix
`H : 𝔽₂^{r × m}`, and the new code is the CSS code at degree `1` of `C ⊗ A` with
`A = (𝔽₂^r → 𝔽₂^m, Hᵀ)`: qubits `(C₁ × [m]) ⊕ (C₀ × [r])`, `X`-checks on `C₀ × [m]` and
`Z`-checks on `(C₂ × [m]) ⊕ (C₁ × [r])` (`DistanceBalancing.code`). The identification with
`BasedComplex.tensor C (BasedComplex.ofMatrix Hᵀ)` (`tensor_d_zero`, `tensor_d_one_transpose`)
gives the logical count from the Künneth formula and the check weights from those of a tensor
product.

**Local fix (E5):** the review prints the parameters as `[[nm + r_X r, kl, d_X, d_Z d]]`. The
qubit count fixes the orientation above, and in it the logical classes that contain `x ⊗ c`
with `c` a classical codeword are the cohomology (logical `X`) classes: the multiplied
distance is the `X`-distance, `d_X' ≥ d_X d`, and `d_Z' = d_Z`. In general
`k' = kl + (r_X − rank H_X)(r − rank H)`. As in EKZ (hypothesis `H₂(Y) = 0`, "no redundant
rows"), the classical checks are assumed independent, `rank H = r`, for the distance statements
and for `k' = kl`; without it the classes of `H₀(C) ⊗ H₁(A)` can have small weight. EKZ state
the theorem for the co-complex, which exchanges the roles of `X` and `Z`. Recorded in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`.

## Main definitions

* `DistanceBalancing.checkX`, `DistanceBalancing.checkZ`, `DistanceBalancing.code`.
* `DistanceBalancing.tensorEquiv₀`, `tensorEquiv₁`, `tensorEquiv₂`: the cells of `C ⊗ A` in
  degrees `0`, `1`, `2`.

## Main statements

* `DistanceBalancing.card_qubits`: `nm + r_X r` qubits.
* `DistanceBalancing.numLogical_code`: `k' = kl + (r_X − rank H_X)(r − rank H)`;
  `numLogical_code_of_rank`: `k' = kl` for independent classical checks.
* `DistanceBalancing.xDistGE_code`, `DistanceBalancing.le_xDistance_code`: `d_X' ≥ d_X d`.
* `DistanceBalancing.zDistGE_code`, `zDistance_code_le`, `zDistance_code`: `d_Z' = d_Z`.
* `DistanceBalancing.rowWeightLe_checkX`, `rowWeightLe_checkZ`, `colWeightLe_checkX`,
  `colWeightLe_checkZ`: check weights bounded by sums of those of the two codes.
-/

open Finset Matrix Module
open scoped Kronecker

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
the CSS code at degree `1` of `C ⊗ A`, `A = (𝔽₂^r → 𝔽₂^m, Hᵀ)`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/distance_balanced> -/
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


/-! ### The `Z`-distance -/

omit [DecidableEq R] in
theorem checkX_mulVec_apply (x : Qubit C R M → F2) (c0 : C.Cell 0) (a : M) :
    (checkX C H *ᵥ x) (c0, a) =
      (C.d 0 *ᵥ colX x a) c0 + ((fun b => colY x b c0) ᵥ* H) a := by
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, checkX, Matrix.of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, colX, colY]
  congr 1
  · rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb])
      (by simp)]
    simp
  · rw [Finset.sum_eq_single c0 (fun c _ hc => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hc])
      (by simp)]
    simp [mul_comm]

theorem vecMul_checkZ_inl (w : (C.Cell 2 × M) ⊕ (C.Cell 1 × R) → F2) (c1 : C.Cell 1) (a : M) :
    (w ᵥ* checkZ C H) (Sum.inl (c1, a)) =
      (C.d 1 *ᵥ fun c2 => w (Sum.inl (c2, a))) c1 + ((fun b => w (Sum.inr (c1, b))) ᵥ* H) a := by
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, checkZ, Matrix.of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb])
      (by simp)]
    simp [mul_comm]
  · rw [Finset.sum_eq_single c1 (fun c _ hc => Finset.sum_eq_zero fun _ _ => by simp [hc])
      (by simp)]
    simp

theorem vecMul_checkZ_inr (w : (C.Cell 2 × M) ⊕ (C.Cell 1 × R) → F2) (c0 : C.Cell 0) (b : R) :
    (w ᵥ* checkZ C H) (Sum.inr (c0, b)) =
      (C.d 0 *ᵥ fun c1 => w (Sum.inr (c1, b))) c0 := by
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, checkZ, Matrix.of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, mul_zero,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single b (fun b' _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb])
    (by simp)]
  simp [mul_comm]

/-- The support of a combination `∑ₐ f a • X a` lies in the union of the supports. -/
theorem hammingNorm_sum_mul_le {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ → F2)
    (X : κ → ι → F2) :
    hammingNorm (fun i => ∑ a, f a * X a i) ≤ ∑ a, hammingNorm (X a) := by
  classical
  simp only [hammingNorm]
  refine (Finset.card_le_card fun i hi => ?_).trans Finset.card_biUnion_le
  rw [Finset.mem_filter] at hi
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi.2
  exact Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_filter.2
    ⟨Finset.mem_univ _, right_ne_zero_of_mul ha⟩⟩

omit [Fintype M] [DecidableEq R] [DecidableEq M] in
/-- A matrix of full row rank has injective `vecMul`. -/
theorem vecMul_injective_of_rank [Finite M] (hH : H.rank = Fintype.card R) :
    Function.Injective H.vecMul := by
  have := Fintype.ofFinite M
  have h := LinearCode.finrank_ofCheck_add_rank Hᵀ
  rw [Matrix.rank_transpose, hH, add_eq_right, Submodule.finrank_eq_zero] at h
  intro u v huv
  have : u - v ∈ LinearCode.ofCheck Hᵀ := by
    rw [LinearCode.mem_ofCheck, Matrix.mulVec_transpose, Matrix.sub_vecMul]
    exact sub_eq_zero.2 huv
  rw [h, Submodule.mem_bot, sub_eq_zero] at this
  exact this

omit [DecidableEq R] [DecidableEq M] in
/-- A basis `g` of `ker H` with a dual family `e` (`e i ⬝ g j = δᵢⱼ`): every vector is
`v = ∑ᵢ (v ⬝ g i) e i + W H` for some `W`, since `v - ∑ᵢ (v ⬝ g i) e i` is orthogonal to
`ker H`, hence a combination of the rows of `H`. -/
theorem exists_dualBasis_kernel :
    ∃ (l : ℕ) (g e : Fin l → M → F2), (∀ i, H *ᵥ g i = 0) ∧
      ∀ v : M → F2, ∃ W : R → F2, v = (∑ i, (v ⬝ᵥ g i) • e i) + W ᵥ* H := by
  classical
  set K := LinearCode.ofCheck H
  let b := Module.finBasis F2 K
  set l := Module.finrank F2 K
  let g : Fin l → M → F2 := fun i => (b i : M → F2)
  let G : Matrix (Fin l) M F2 := Matrix.of g
  have hG : G.rank = l := by
    have hli : LinearIndependent F2 G.row :=
      (b.linearIndependent.map' K.subtype K.ker_subtype)
    simpa using hli.rank_matrix
  have hsurj := Matrix.mulVec_surjective_iff_rank_eq_card.2 (hG.trans (Fintype.card_fin l).symm)
  choose e he using fun i : Fin l => hsurj (Pi.single i 1)
  refine ⟨l, g, e, fun i => LinearCode.mem_ofCheck.1 (b i).property, fun v => ?_⟩
  set u := v - ∑ i, (v ⬝ᵥ g i) • e i
  have hu : u ∈ LinearCode.ofGenerator H := by
    rw [← LinearCode.dual_ofCheck, LinearCode.mem_dual]
    intro f hf
    have hrep := b.sum_repr ⟨f, hf⟩
    have hf' : f = ∑ j, b.repr ⟨f, hf⟩ j • g j := by
      have := congrArg Subtype.val hrep
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    rw [hf', sum_dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_dotProduct]
    have hj : g j ⬝ᵥ u = 0 := by
      have hej : ∀ i, g j ⬝ᵥ e i = if i = j then 1 else 0 := fun i => by
        have := congrFun (he i) j
        simp only [G, Matrix.mulVec, Matrix.of_apply] at this
        rw [this, Pi.single_apply]
        simp [eq_comm]
      simp only [u, dotProduct_sub, dotProduct_sum, dotProduct_smul, hej, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        dotProduct_comm v, sub_self]
    rw [hj, smul_zero]
  obtain ⟨W, hW⟩ := LinearCode.mem_ofGenerator.1 hu
  exact ⟨W, by rw [hW, add_sub_cancel]⟩

/-- **Distance balancing keeps the `Z`-distance**, lower bound (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.1, L510, corrected as E5; EKZ, arXiv:2004.07935, Theorem
`thm:product`). If the classical checks are independent and the original code has `Z`-distance
at least `d_Z`, so has the balanced code: for every `f ∈ ker H` the combination `∑ₐ f a X_a` of
the columns of a cycle is a cycle of `C` of no larger weight, and a cycle all of whose such
combinations are boundaries is itself a boundary. -/
theorem zDistGE_code (hH : H.rank = Fintype.card R) {dZ : ℕ} (hC : (C.css 0).ZDistGE dZ) :
    (code C H).ZDistGE dZ := by
  classical
  rw [code, CSSCode.zDistGE_ofCheck_iff]
  rw [BasedComplex.css, CSSCode.zDistGE_ofCheck_iff] at hC
  intro x hx hlt
  have hcyc : ∀ a c0, (C.d 0 *ᵥ colX x a) c0 + ((fun b => colY x b c0) ᵥ* H) a = 0 :=
    fun a c0 => by rw [← checkX_mulVec_apply, hx, Pi.zero_apply]
  -- step 1: every combination `∑ₐ f a X_a` with `H f = 0` is a boundary of `C`
  have hstep : ∀ f : M → F2, H *ᵥ f = 0 →
      (fun c1 => ∑ a, f a * colX x a c1) ∈ LinearCode.ofGenerator (C.d 1)ᵀ := by
    intro f hf
    refine hC _ (funext fun c0 => ?_) ?_
    · have h1 : (C.d 0 *ᵥ fun c1 => ∑ a, f a * colX x a c1) c0 =
          ∑ a, f a * (C.d 0 *ᵥ colX x a) c0 := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, Pi.zero_apply]
      have h2 : ∀ a, (C.d 0 *ᵥ colX x a) c0 = ((fun b => colY x b c0) ᵥ* H) a := fun a =>
        (CharTwo.add_eq_zero (R := F2)).1 (hcyc a c0)
      simp only [h2]
      rw [show ∑ a, f a * ((fun b => colY x b c0) ᵥ* H) a =
          (fun b => colY x b c0) ⬝ᵥ (H *ᵥ f) by
        rw [dotProduct_mulVec, dotProduct_comm]; rfl, hf, dotProduct_zero]
    · exact ((hammingNorm_sum_mul_le f fun a => colX x a).trans
        (sum_hammingNorm_colX_le x)).trans_lt hlt
  -- step 2: write `X = d₁ Z + W H`
  obtain ⟨l, g, e, hg, hdec⟩ := exists_dualBasis_kernel (H := H)
  choose z hz using fun i => LinearCode.mem_ofGenerator.1 (hstep (g i) (hg i))
  choose W hW using fun c1 => hdec fun a => colX x a c1
  let w : (C.Cell 2 × M) ⊕ (C.Cell 1 × R) → F2 :=
    Sum.elim (fun p => ∑ i, z i p.1 * e i p.2) (fun p => W p.1 p.2)
  have hinl : ∀ c1 a, (w ᵥ* checkZ C H) (Sum.inl (c1, a)) = x (Sum.inl (c1, a)) := by
    intro c1 a
    rw [vecMul_checkZ_inl]
    have hz' : ∀ i, (fun c1 => ∑ a, g i a * colX x a c1) = C.d 1 *ᵥ z i := fun i => by
      rw [← hz, Matrix.vecMul_transpose]
    have h1 : (C.d 1 *ᵥ fun c2 => w (Sum.inl (c2, a))) c1 =
        ∑ i, (C.d 1 *ᵥ z i) c1 * e i a := by
      simp only [w, Sum.elim_inl, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h2 := congrFun (hW c1) a
    rw [h1]
    simp only [w, Sum.elim_inr]
    rw [show x (Sum.inl (c1, a)) = colX x a c1 from rfl, h2, Pi.add_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hz' i]
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  -- the difference is a cycle supported on `C₀ × [r]`, hence zero
  set y := x + w ᵥ* checkZ C H
  have hy : checkX C H *ᵥ y = 0 := by
    rw [Matrix.mulVec_add, hx, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      checkX_mul_checkZ_transpose, Matrix.zero_mulVec, add_zero]
  have hyl : ∀ a, colX y a = 0 := fun a => funext fun c1 => by
    simp only [colX, y, Pi.add_apply, hinl, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  have hyr : ∀ c0 b, colY y b c0 = 0 := by
    intro c0
    have : (fun b => colY y b c0) ᵥ* H = 0 ᵥ* H := funext fun a => by
      have := checkX_mulVec_apply (H := H) y c0 a
      rw [hy, hyl, Matrix.mulVec_zero, Pi.zero_apply, Pi.zero_apply, zero_add] at this
      rw [Matrix.zero_vecMul]
      exact this.symm
    exact fun b => congrFun (vecMul_injective_of_rank hH this) b
  have hy0 : y = 0 := funext fun q => by
    rcases q with ⟨c1, a⟩ | ⟨c0, b⟩
    · exact congrFun (hyl a) c1
    · exact hyr c0 b
  have : x = w ᵥ* checkZ C H := by
    have := congrArg (· + w ᵥ* checkZ C H) hy0
    simp only [y, add_assoc, zero_add] at this
    have h2 : w ᵥ* checkZ C H + w ᵥ* checkZ C H = 0 :=
      funext fun _ => CharTwo.add_self_eq_zero _
    rwa [h2, add_zero] at this
  rw [this]
  exact LinearCode.vecMul_mem_ofGenerator _ _

/-- The vector `z ⊗ e_a` on `C₁ × [m]`, extended by zero on `C₀ × [r]`. -/
def tensorSingle (z : C.Cell 1 → F2) (a : M) : Qubit C R M → F2 :=
  Sum.elim (fun p => if p.2 = a then z p.1 else 0) 0

omit [DecidableEq R] in
theorem hammingNorm_tensorSingle (z : C.Cell 1 → F2) (a : M) :
    hammingNorm (tensorSingle (R := R) z a) = hammingNorm z := by
  classical
  rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  simp only [tensorSingle, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ne_eq, not_true_eq_false,
    ite_false, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **Distance balancing keeps the `Z`-distance**, upper bound (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.1, L510, corrected as E5). If the classical code is nonzero
(`l ≥ 1`), every nontrivial `Z`-logical `z` of the original code gives the nontrivial
`Z`-logical `z ⊗ e_a` of the balanced code, of the same weight, where `a` is a bit on which
some classical codeword is nonzero. -/
theorem zDistance_code_le (hl : ∃ f : M → F2, H *ᵥ f = 0 ∧ f ≠ 0) :
    (code C H).zDistance ≤ (C.css 0).zDistance := by
  classical
  obtain ⟨f, hf, hf0⟩ := hl
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hf0
  have ha1 : f a = 1 := F2.eq_one_of_ne_zero ha
  refine le_iInf fun ⟨z, hz, hzn⟩ => ?_
  simp only [BasedComplex.css, CSSCode.ofCheck_C_X, CSSCode.ofCheck_C_Z,
    LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hz hzn
  have hmem : tensorSingle (R := R) z a ∈ (code C H).C_X.dual ∧
      tensorSingle (R := R) z a ∉ (code C H).C_Z := by
    simp only [code, CSSCode.ofCheck_C_X, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
    refine ⟨funext fun ⟨c0, a'⟩ => ?_, fun hmem => hzn ?_⟩
    · rw [checkX_mulVec_apply]
      have h1 : colX (tensorSingle (R := R) z a) a' = if a' = a then z else 0 := by
        funext c1; by_cases h : a' = a <;> simp [colX, tensorSingle, h]
      have h2 : (fun b => colY (tensorSingle (R := R) z a) b c0) = 0 := rfl
      rw [h1, h2, Matrix.zero_vecMul]
      by_cases h : a' = a <;> simp [h, hz]
    · obtain ⟨w, hw⟩ := LinearCode.mem_ofGenerator.1 hmem
      refine LinearCode.mem_ofGenerator.2 ⟨fun c2 => ∑ a', f a' * w (Sum.inl (c2, a')), ?_⟩
      funext c1
      have hsum : ∑ a', f a' * (w ᵥ* checkZ C H) (Sum.inl (c1, a')) = z c1 := by
        rw [hw]
        simp only [tensorSingle, Sum.elim_inl]
        rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
        simp [ha1]
      rw [← hsum]
      simp only [vecMul_checkZ_inl, mul_add, Finset.sum_add_distrib]
      have h3 : ∑ a', f a' * ((fun b => w (Sum.inr (c1, b))) ᵥ* H) a' = 0 := by
        rw [show ∑ a', f a' * ((fun b => w (Sum.inr (c1, b))) ᵥ* H) a' =
            (fun b => w (Sum.inr (c1, b))) ⬝ᵥ (H *ᵥ f) by
          rw [dotProduct_mulVec, dotProduct_comm]; rfl, hf, dotProduct_zero]
      rw [h3, add_zero, Matrix.vecMul_transpose]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  calc (code C H).zDistance ≤ (hammingNorm (tensorSingle (R := R) z a) : ℕ∞) :=
        iInf_le (fun x : {x // x ∈ (code C H).C_X.dual ∧ x ∉ (code C H).C_Z} =>
          (hammingNorm x.val : ℕ∞)) ⟨_, hmem⟩
    _ = hammingNorm z := by rw [hammingNorm_tensorSingle]


/-! ### The balanced code as a tensor product of complexes -/

variable (C H) in
/-- The cells of degree `0` of `C ⊗ A`, `A = (𝔽₂^r → 𝔽₂^m, Hᵀ)`, are `C₀ × [m]`. -/
def tensorEquiv₀ : (C.tensor (BasedComplex.ofMatrix Hᵀ)).Cell 0 ≃ C.Cell 0 × M where
  toFun c :=
    match c with
    | ⟨⟨(0, 0), _⟩, p⟩ => p
    | ⟨⟨(0, _ + 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(_ + 1, _), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
  invFun p := ⟨Antidiag.mk 0 0 rfl, p⟩
  left_inv c := by
    rcases c with ⟨⟨⟨a, b⟩, hab⟩, p⟩
    have h := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 0, 0 => rfl
    | 0, _ + 1 => omega
    | _ + 1, _ => omega
  right_inv _ := rfl

variable (C H) in
/-- The cells of degree `1` of `C ⊗ A` are the qubits `(C₁ × [m]) ⊕ (C₀ × [r])`. -/
def tensorEquiv₁ : (C.tensor (BasedComplex.ofMatrix Hᵀ)).Cell 1 ≃ Qubit C R M where
  toFun c :=
    match c with
    | ⟨⟨(1, 0), _⟩, p⟩ => Sum.inl p
    | ⟨⟨(0, 1), _⟩, p⟩ => Sum.inr p
    | ⟨⟨(0, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, _ + 2), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, _ + 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(_ + 2, _), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
  invFun
    | Sum.inl p => ⟨Antidiag.mk 1 0 rfl, p⟩
    | Sum.inr p => ⟨Antidiag.mk 0 1 rfl, p⟩
  left_inv c := by
    rcases c with ⟨⟨⟨a, b⟩, hab⟩, p⟩
    have h := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 1, 0 => rfl
    | 0, 1 => rfl
    | 0, 0 => omega
    | 0, _ + 2 => omega
    | 1, _ + 1 => omega
    | _ + 2, _ => omega
  right_inv q := by cases q <;> rfl

variable (C H) in
/-- The cells of degree `2` of `C ⊗ A` are the `Z`-checks `(C₂ × [m]) ⊕ (C₁ × [r])`. -/
def tensorEquiv₂ :
    (C.tensor (BasedComplex.ofMatrix Hᵀ)).Cell 2 ≃ (C.Cell 2 × M) ⊕ (C.Cell 1 × R) where
  toFun c :=
    match c with
    | ⟨⟨(2, 0), _⟩, p⟩ => Sum.inl p
    | ⟨⟨(1, 1), _⟩, p⟩ => Sum.inr p
    | ⟨⟨(0, 2), _⟩, (_, y)⟩ => Empty.elim y
    | ⟨⟨(0, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, _ + 3), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, _ + 2), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(2, _ + 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(_ + 3, _), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
  invFun
    | Sum.inl p => ⟨Antidiag.mk 2 0 rfl, p⟩
    | Sum.inr p => ⟨Antidiag.mk 1 1 rfl, p⟩
  left_inv c := by
    rcases c with ⟨⟨⟨a, b⟩, hab⟩, p⟩
    have h := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 2, 0 => rfl
    | 1, 1 => rfl
    | 0, 2 => exact Empty.elim p.2
    | 0, 0 => omega
    | 0, 1 => omega
    | 0, _ + 3 => omega
    | 1, 0 => omega
    | 1, _ + 2 => omega
    | 2, _ + 1 => omega
    | _ + 3, _ => omega
  right_inv q := by cases q <;> rfl

variable (C H) in
/-- The `X`-check matrix is the boundary `∂ : (C ⊗ A)₁ → (C ⊗ A)₀` (EKZ, arXiv:2004.07935,
Definition `def:product`). -/
theorem tensor_d_zero :
    (C.tensor (BasedComplex.ofMatrix Hᵀ)).d 0 =
      (checkX C H).submatrix (tensorEquiv₀ C H) (tensorEquiv₁ C H) := by
  ext r c
  rcases r with ⟨⟨⟨a, b⟩, hab⟩, ⟨i, j⟩⟩
  rcases c with ⟨⟨⟨a', b'⟩, hab'⟩, q⟩
  have h1 := Finset.mem_antidiagonal.1 hab
  have h2 := Finset.mem_antidiagonal.1 hab'
  match a, b, a', b' with
  | 0, 0, 1, 0 =>
    rcases q with ⟨i', j'⟩
    change BasedComplex.tensorBlock C (BasedComplex.ofMatrix Hᵀ) 0 0 1 0 (i, j) (i', j') = _
    rw [BasedComplex.tensorBlock_succ_left]
    change (C.d 0 ⊗ₖ (1 : Matrix M M F2)) (i, j) (i', j') = checkX C H (i, j) (Sum.inl (i', j'))
    simp [checkX, Matrix.kroneckerMap_apply, Matrix.one_apply]
  | 0, 0, 0, 1 =>
    rcases q with ⟨i', j'⟩
    change BasedComplex.tensorBlock C (BasedComplex.ofMatrix Hᵀ) 0 0 0 1 (i, j) (i', j') = _
    rw [BasedComplex.tensorBlock_succ_right]
    change ((1 : Matrix (C.Cell 0) (C.Cell 0) F2) ⊗ₖ Hᵀ) (i, j) (i', j') =
      checkX C H (i, j) (Sum.inr (i', j'))
    simp [checkX, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rfl
  | 0, 0, 0, 0 => omega
  | 0, 0, 0, _ + 2 => omega
  | 0, 0, 1, _ + 1 => omega
  | 0, 0, _ + 2, _ => omega
  | 0, _ + 1, _, _ => omega
  | _ + 1, _, _, _ => omega

variable (C H) in
/-- The `Z`-check matrix is the transposed boundary `∂ : (C ⊗ A)₂ → (C ⊗ A)₁`. -/
theorem tensor_d_one_transpose :
    ((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1)ᵀ =
      (checkZ C H).submatrix (tensorEquiv₂ C H) (tensorEquiv₁ C H) := by
  ext r c
  rcases r with ⟨⟨⟨a, b⟩, hab⟩, p⟩
  rcases c with ⟨⟨⟨a', b'⟩, hab'⟩, q⟩
  have h1 := Finset.mem_antidiagonal.1 hab
  have h2 := Finset.mem_antidiagonal.1 hab'
  match a, b, a', b' with
  | 2, 0, 1, 0 =>
    rcases p with ⟨i, j⟩
    rcases q with ⟨i', j'⟩
    change BasedComplex.tensorBlock C (BasedComplex.ofMatrix Hᵀ) 1 0 2 0 (i', j') (i, j) = _
    rw [BasedComplex.tensorBlock_succ_left]
    change (C.d 1 ⊗ₖ (1 : Matrix M M F2)) (i', j') (i, j) =
      checkZ C H (Sum.inl (i, j)) (Sum.inl (i', j'))
    simp only [Nat.reduceAdd, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      checkZ, of_apply, Sum.elim_inl]
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
  | 2, 0, 0, 1 =>
    rcases p with ⟨i, j⟩
    rcases q with ⟨i', j'⟩
    change BasedComplex.tensorBlock C (BasedComplex.ofMatrix Hᵀ) 0 1 2 0 (i', j') (i, j) = _
    rw [BasedComplex.tensorBlock_eq_zero _ _ (by omega) (by omega)]
    rfl
  | 1, 1, 1, 0 =>
    rcases p with ⟨i, j⟩
    rcases q with ⟨i', j'⟩
    change BasedComplex.tensorBlock C (BasedComplex.ofMatrix Hᵀ) 1 0 1 1 (i', j') (i, j) = _
    rw [BasedComplex.tensorBlock_succ_right]
    change ((1 : Matrix (C.Cell 1) (C.Cell 1) F2) ⊗ₖ Hᵀ) (i', j') (i, j) =
      checkZ C H (Sum.inr (i, j)) (Sum.inl (i', j'))
    simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, checkZ, of_apply,
      Sum.elim_inr, Sum.elim_inl]
    exact if_congr eq_comm rfl rfl
  | 1, 1, 0, 1 =>
    rcases p with ⟨i, j⟩
    rcases q with ⟨i', j'⟩
    change BasedComplex.tensorBlock C (BasedComplex.ofMatrix Hᵀ) 0 1 1 1 (i', j') (i, j) = _
    rw [BasedComplex.tensorBlock_succ_left]
    change (C.d 0 ⊗ₖ (1 : Matrix R R F2)) (i', j') (i, j) =
      checkZ C H (Sum.inr (i, j)) (Sum.inr (i', j'))
    simp only [Nat.reduceAdd, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      checkZ, of_apply, Sum.elim_inr]
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
  | 0, 2, _, _ => exact Empty.elim p.2
  | 0, 0, _, _ => omega
  | 0, 1, _, _ => omega
  | 0, _ + 3, _, _ => omega
  | 1, 0, _, _ => omega
  | 1, _ + 2, _, _ => omega
  | 2, _ + 1, _, _ => omega
  | _ + 3, _, _, _ => omega
  | 2, 0, 0, 0 => omega
  | 2, 0, 0, _ + 2 => omega
  | 2, 0, 1, _ + 1 => omega
  | 2, 0, _ + 2, _ => omega
  | 1, 1, 0, 0 => omega
  | 1, 1, 0, _ + 2 => omega
  | 1, 1, 1, _ + 1 => omega
  | 1, 1, _ + 2, _ => omega


variable (C H) in
/-- The balanced code and the CSS code at degree `1` of `C ⊗ A` have the same number of logical
qubits. -/
theorem numLogical_code_eq_tensor :
    (code C H).toStabCode.numLogical =
      ((C.tensor (BasedComplex.ofMatrix Hᵀ)).css 0).toStabCode.numLogical := by
  have h1 := CSSCode.numLogical_ofCheck_add (checkX C H) (checkZ C H) checkX_mul_checkZ_transpose
  have h2 := CSSCode.numLogical_ofCheck_add ((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 0)
    ((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1)ᵀ
    (by rw [Matrix.transpose_transpose]; exact (C.tensor _).sq 0)
  have hr0 : ((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 0).rank = (checkX C H).rank := by
    rw [tensor_d_zero, Matrix.rank_submatrix]
  have hr1 : ((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1)ᵀ.rank = (checkZ C H).rank := by
    rw [tensor_d_one_transpose, Matrix.rank_submatrix]
  have hc : Fintype.card ((C.tensor (BasedComplex.ofMatrix Hᵀ)).Cell (0 + 1)) =
      Fintype.card (Qubit C R M) := Fintype.card_congr (tensorEquiv₁ C H)
  rw [hr0, hr1] at h2
  change (code C H).toStabCode.numLogical + _ + _ = _ at h1
  change ((C.tensor (BasedComplex.ofMatrix Hᵀ)).css 0).toStabCode.numLogical + _ + _ = _ at h2
  omega

variable (C H) in
/-- **The number of logical qubits of the balanced code** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.1, L510, corrected as E5), by the Künneth formula
(`BasedComplex.betti_tensor_eq`): `k' = k l + (r_X − rank H_X)(r − rank H)`, where
`l = dim ker H`. -/
theorem numLogical_code :
    (code C H).toStabCode.numLogical =
      (C.css 0).toStabCode.numLogical * Module.finrank F2 (LinearCode.ofCheck H) +
        (Fintype.card (C.Cell 0) - (C.d 0).rank) * (Fintype.card R - H.rank) := by
  rw [numLogical_code_eq_tensor, BasedComplex.numLogical_css_eq_betti,
    BasedComplex.betti_tensor_eq, BasedComplex.numLogical_css_eq_betti]
  have hA0 : (BasedComplex.ofMatrix Hᵀ).betti 0 = Module.finrank F2 (LinearCode.ofCheck H) := by
    rw [BasedComplex.betti_ofMatrix_zero, Matrix.transpose_transpose]
  have hA1 : (BasedComplex.ofMatrix Hᵀ).betti 1 = Fintype.card R - H.rank := by
    rw [BasedComplex.betti_ofMatrix_one]
    have := LinearCode.finrank_ofCheck_add_rank Hᵀ
    rw [Matrix.rank_transpose] at this
    omega
  have hC0 : C.betti 0 = Fintype.card (C.Cell 0) - (C.d 0).rank := rfl
  simp [Finset.Nat.antidiagonal_succ, hA0, hA1, hC0]
  ring

/-- With independent classical checks the balanced code encodes `k l` qubits
(EKZ, arXiv:2004.07935, Theorem `thm:product`). -/
theorem numLogical_code_of_rank (hH : H.rank = Fintype.card R) :
    (code C H).toStabCode.numLogical =
      (C.css 0).toStabCode.numLogical * Module.finrank F2 (LinearCode.ofCheck H) := by
  rw [numLogical_code, hH, Nat.sub_self, mul_zero, add_zero]

/-- **The `Z`-distance of the balanced code** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1,
L510, corrected as E5): with independent classical checks and a nonzero classical code,
`d_Z' = d_Z`. -/
theorem zDistance_code (hH : H.rank = Fintype.card R)
    (hl : ∃ f : M → F2, H *ᵥ f = 0 ∧ f ≠ 0) :
    (code C H).zDistance = (C.css 0).zDistance := by
  refine le_antisymm (zDistance_code_le hl) ?_
  cases h : (C.css 0).zDistance with
  | top =>
    rw [top_le_iff, CSSCode.zDistance_eq_top_iff, numLogical_code_of_rank hH,
      (CSSCode.zDistance_eq_top_iff).1 h, zero_mul]
  | coe dZ =>
    exact CSSCode.le_zDistance_iff.2 (zDistGE_code hH (CSSCode.le_zDistance_iff.1 h.symm.le))


/-! ### Check weights -/

variable (C H) in
theorem checkX_eq_submatrix :
    checkX C H = ((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 0).submatrix
      (tensorEquiv₀ C H).symm (tensorEquiv₁ C H).symm := by
  rw [tensor_d_zero]; ext; simp

variable (C H) in
theorem checkZ_eq_submatrix :
    checkZ C H = ((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1)ᵀ.submatrix
      (tensorEquiv₂ C H).symm (tensorEquiv₁ C H).symm := by
  rw [tensor_d_one_transpose]; ext; simp

omit [DecidableEq R] in
variable (C H) in
/-- The weight of the `X`-check `(c₀, a)`: the weight of the `X`-check `c₀` of the original code
plus the number of classical checks on the bit `a`. -/
theorem hammingNorm_row_checkX (c0 : C.Cell 0) (a : M) :
    hammingNorm ((checkX C H).row (c0, a)) =
      hammingNorm ((C.d 0).row c0) + hammingNorm (H.col a) := by
  classical
  rw [checkX_eq_submatrix]
  change hammingNorm (((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 0).row
    ⟨Antidiag.mk 0 0 rfl, (c0, a)⟩ ∘ (tensorEquiv₁ C H).symm) = _
  rw [hammingNorm_comp_equiv]
  exact (BasedComplex.hammingNorm_row_tensor _ _ _ _).trans rfl

variable (C H) in
/-- The weight of the `Z`-check `(c₂, a)`: the weight of the `Z`-check `c₂` of the original
code. -/
theorem hammingNorm_row_checkZ_inl (c2 : C.Cell 2) (a : M) :
    hammingNorm ((checkZ C H).row (Sum.inl (c2, a))) = hammingNorm ((C.d 1).col c2) := by
  rw [checkZ_eq_submatrix]
  change hammingNorm (((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1).col
    ⟨Antidiag.mk 2 0 rfl, (c2, a)⟩ ∘ (tensorEquiv₁ C H).symm) = _
  rw [hammingNorm_comp_equiv]
  exact (BasedComplex.hammingNorm_col_tensor _ _ _ _).trans rfl

variable (C H) in
/-- The weight of the `Z`-check `(c₁, b)`: the number of `X`-checks of the original code on the
qubit `c₁` plus the weight of the classical check `b`. -/
theorem hammingNorm_row_checkZ_inr (c1 : C.Cell 1) (b : R) :
    hammingNorm ((checkZ C H).row (Sum.inr (c1, b))) =
      hammingNorm ((C.d 0).col c1) + hammingNorm (H.row b) := by
  rw [checkZ_eq_submatrix]
  change hammingNorm (((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1).col
    ⟨Antidiag.mk 1 1 rfl, (c1, b)⟩ ∘ (tensorEquiv₁ C H).symm) = _
  rw [hammingNorm_comp_equiv]
  exact (BasedComplex.hammingNorm_col_tensor _ _ _ _).trans rfl

omit [DecidableEq M] in
theorem hammingNorm_ite_snd {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (b₀ : β)
    (f : α → F2) :
    hammingNorm (fun p : α × β => if p.2 = b₀ then f p.1 else 0) = hammingNorm f := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b₀ (fun b _ hb => by simp [hb]) (by simp)]
  simp

omit [DecidableEq M] in
theorem hammingNorm_ite_fst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] (a₀ : α)
    (f : β → F2) :
    hammingNorm (fun p : α × β => if p.1 = a₀ then f p.2 else 0) = hammingNorm f := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₀ (fun b _ hb => by simp [hb]) (by simp)]
  simp

omit [Fintype R] [DecidableEq R] in
variable (C H) in
/-- The number of `X`-checks on the qubit `(c₁, a)`. -/
theorem hammingNorm_col_checkX_inl (c1 : C.Cell 1) (a : M) :
    hammingNorm ((checkX C H).col (Sum.inl (c1, a))) = hammingNorm ((C.d 0).col c1) := by
  have : (checkX C H).col (Sum.inl (c1, a)) =
      fun p : C.Cell 0 × M => if p.2 = a then (C.d 0).col c1 p.1 else 0 := by
    funext p; simp [checkX, Matrix.col]
  rw [this, hammingNorm_ite_snd]

omit [Fintype R] [DecidableEq R] in
variable (C H) in
/-- The number of `X`-checks on the qubit `(c₀, b)`: the weight of the classical check `b`. -/
theorem hammingNorm_col_checkX_inr (c0 : C.Cell 0) (b : R) :
    hammingNorm ((checkX C H).col (Sum.inr (c0, b))) = hammingNorm (H.row b) := by
  have : (checkX C H).col (Sum.inr (c0, b)) =
      fun p : C.Cell 0 × M => if p.1 = c0 then H.row b p.2 else 0 := by
    funext p; simp [checkX, Matrix.col, Matrix.row]
  rw [this, hammingNorm_ite_fst]

variable (C H) in
/-- The number of `Z`-checks on the qubit `(c₁, a)`. -/
theorem hammingNorm_col_checkZ_inl (c1 : C.Cell 1) (a : M) :
    hammingNorm ((checkZ C H).col (Sum.inl (c1, a))) =
      hammingNorm ((C.d 1).row c1) + hammingNorm (H.col a) := by
  rw [checkZ_eq_submatrix]
  change hammingNorm (((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1).row
    ⟨Antidiag.mk 1 0 rfl, (c1, a)⟩ ∘ (tensorEquiv₂ C H).symm) = _
  rw [hammingNorm_comp_equiv]
  exact (BasedComplex.hammingNorm_row_tensor _ _ _ _).trans rfl

variable (C H) in
/-- The number of `Z`-checks on the qubit `(c₀, b)`. -/
theorem hammingNorm_col_checkZ_inr (c0 : C.Cell 0) (b : R) :
    hammingNorm ((checkZ C H).col (Sum.inr (c0, b))) = hammingNorm ((C.d 0).row c0) := by
  rw [checkZ_eq_submatrix]
  change hammingNorm (((C.tensor (BasedComplex.ofMatrix Hᵀ)).d 1).row
    ⟨Antidiag.mk 0 1 rfl, (c0, b)⟩ ∘ (tensorEquiv₂ C H).symm) = _
  rw [hammingNorm_comp_equiv]
  have : hammingNorm (((BasedComplex.ofMatrix Hᵀ).d 1).row b) = 0 :=
    (hammingNorm_eq_zero).2 (funext fun e => Empty.elim e)
  exact (BasedComplex.hammingNorm_row_tensor _ _ _ _).trans (congrArg (_ + ·) this)

omit [DecidableEq R] in
/-- **The balanced code is LDPC** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1, L510; EKZ,
arXiv:2004.07935, Theorem `thm:product`): the `X`-check weights are at most `w_X + c`, where
`w_X` bounds the `X`-check weights of the original code and `c` the number of classical checks
on a bit. -/
theorem rowWeightLe_checkX {wX c : ℕ} (h0 : (C.d 0).RowWeightLe wX) (hH : H.ColWeightLe c) :
    (checkX C H).RowWeightLe (wX + c) := fun ⟨c0, a⟩ => by
  rw [hammingNorm_row_checkX]; exact Nat.add_le_add (h0 c0) (hH a)

/-- The `Z`-check weights of the balanced code are at most `max w_Z (q_X + w)`, where `w_Z`
bounds the `Z`-check weights of the original code, `q_X` the number of its `X`-checks on a
qubit, and `w` the weights of the classical checks. -/
theorem rowWeightLe_checkZ {wZ qX w : ℕ} (h1 : (C.d 1).ColWeightLe wZ)
    (h0 : (C.d 0).ColWeightLe qX) (hH : H.RowWeightLe w) :
    (checkZ C H).RowWeightLe (max wZ (qX + w)) := fun i => by
  rcases i with ⟨c2, a⟩ | ⟨c1, b⟩
  · rw [hammingNorm_row_checkZ_inl]; exact (h1 c2).trans (le_max_left _ _)
  · rw [hammingNorm_row_checkZ_inr]
    exact (Nat.add_le_add (h0 c1) (hH b)).trans (le_max_right _ _)

omit [Fintype R] [DecidableEq R] in
/-- Every qubit of the balanced code is in at most `max q_X w` `X`-checks. -/
theorem colWeightLe_checkX {qX w : ℕ} (h0 : (C.d 0).ColWeightLe qX) (hH : H.RowWeightLe w) :
    (checkX C H).ColWeightLe (max qX w) := fun q => by
  rcases q with ⟨c1, a⟩ | ⟨c0, b⟩
  · rw [hammingNorm_col_checkX_inl]; exact (h0 c1).trans (le_max_left _ _)
  · rw [hammingNorm_col_checkX_inr]; exact (hH b).trans (le_max_right _ _)

/-- Every qubit of the balanced code is in at most `max (q_Z + c) w_X` `Z`-checks, where `q_Z`
bounds the number of `Z`-checks of the original code on a qubit. -/
theorem colWeightLe_checkZ {qZ wX c : ℕ} (h1 : (C.d 1).RowWeightLe qZ)
    (h0 : (C.d 0).RowWeightLe wX) (hH : H.ColWeightLe c) :
    (checkZ C H).ColWeightLe (max (qZ + c) wX) := fun q => by
  rcases q with ⟨c1, a⟩ | ⟨c0, b⟩
  · rw [hammingNorm_col_checkZ_inl]
    exact (Nat.add_le_add (h1 c1) (hH a)).trans (le_max_left _ _)
  · rw [hammingNorm_col_checkZ_inr]; exact (h0 c0).trans (le_max_right _ _)

end DistanceBalancing
