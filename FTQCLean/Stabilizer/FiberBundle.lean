/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Homological
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Fibre bundle codes

Breuckmann and Eberhardt (arXiv:2103.06309v2, §4.2, main.tex L523–530, and App. A.4,
L1018–1033) describe the fibre bundle codes of M. B. Hastings, J. Haah and R. O'Donnell, *Fiber
bundle codes: breaking the `N^{1/2} polylog(N)` barrier for quantum LDPC codes*, STOC 2021,
arXiv:2009.03921.

A base complex `B₁ → B₀` (boundary `H_B : Matrix B₀ B₁ 𝔽₂`) and a fibre complex `F₁ → F₀`
(boundary `H_F : Matrix F₀ F₁ 𝔽₂`) are combined with a *twist* `φ`: for every pair `(b¹, b⁰)` a
chain map `(φ₀, φ₁)` of the fibre, `H_F φ₁ = φ₀ H_F` (`FiberBundle.Twist`). The complex
`B ⊗_φ F` has cells `B₀ × F₀`, `(B₁ × F₀) ⊕ (B₀ × F₁)`, `B₁ × F₁`, and the boundary maps
`∂₁ = (∂_φ, id ⊗ ∂^F)` and `∂₂ = (id ⊗ ∂^F; ∂_φ)` with
`∂_φ (b¹ ⊗ f) = Σ_{b⁰ ∈ ∂ b¹} b⁰ ⊗ φ(b¹, b⁰) f` (`FiberBundle.complex`).

**Local fix (E10):** the review prints the second boundary map as `(∂_φ, ∂^B_1 ⊗ id_{F₀})`
(L1023). The map `∂_φ` is defined on `B₁ ⊗ F`, and it replaces `∂^B ⊗ id`, so the map out of
`B₀ ⊗ F₁ ⊕ B₁ ⊗ F₀` is `(id ⊗ ∂^F, ∂_φ)`; and `∂² = 0` needs every `φ(b¹, b⁰)` to be a chain map
of the fibre (`FiberBundle.d0_mul_d1`). With the trivial twist the code is the hypergraph
product (`FiberBundle.css_trivialTwist`). Recorded in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`.

**Local fix (E11):** the review states `H¹(B ⊗_φ F) = H¹(B)` when `∂^B_1` is surjective "and
technical conditions" (L1031–1033). The conditions are proved here in the form: the fibre has
one-dimensional homology at both ends, `ker H_F = ⟨u⟩` and `im H_F = ker ω` with `u, ω ≠ 0`, and
every twist fixes `u` and `ω` (`FiberBundle.betti_one_complex`). This covers the cyclic
repetition fibre of Hastings–Haah–O'Donnell with twists by permutations commuting with the
boundary, in particular cyclic shifts (`FiberBundle.betti_one_complex_ringRepCheck`). Without
the condition on the fibre the formula fails already for the trivial twist (Künneth gives
`H¹(B) ⊗ H⁰(F)`). Recorded in `docs/paper-gaps/breuckmann_eberhardt_errata.tex`.

## Main definitions

* `FiberBundle.Twist`, `FiberBundle.trivialTwist`, `FiberBundle.d0`, `FiberBundle.d1`,
  `FiberBundle.complex`.

## Main statements

* `FiberBundle.d0_mul_d1`: `∂² = 0`.
* `FiberBundle.css_trivialTwist`: the trivial twist gives the hypergraph product code;
  `numLogical_css_trivialTwist_eq_tensor`, `xDistance_css_trivialTwist_eq_tensor`,
  `zDistance_css_trivialTwist_eq_tensor`: it has the parameters of the code of
  `BasedComplex.tensor`; `betti_one_complex_trivialTwist`: the Künneth formula for it.
* `FiberBundle.betti_one_complex`, `FiberBundle.numLogical_css_complex`: `k = dim ker H_B`.
* `FiberBundle.betti_one_complex_ringRepCheck`: the cyclic fibre with permutation twists.
-/

open Finset Matrix Module

namespace FiberBundle

variable {B0 B1 F0 F1 : Type} [Fintype B0] [Fintype B1] [Fintype F0] [Fintype F1]
  [DecidableEq B0] [DecidableEq B1] [DecidableEq F0] [DecidableEq F1]

/-- A twist of a fibre bundle (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.4, L1019–1020;
Hastings–Haah–O'Donnell, arXiv:2009.03921): for every pair `(b¹, b⁰)` of a base bit and a base
check, a chain map `(φ₀, φ₁)` of the fibre complex, `H_F φ₁ = φ₀ H_F`. -/
structure Twist (HF : Matrix F0 F1 F2) (B0 B1 : Type) where
  /-- The action on the fibre `0`-cells. -/
  φ₀ : B1 → B0 → Matrix F0 F0 F2
  /-- The action on the fibre `1`-cells. -/
  φ₁ : B1 → B0 → Matrix F1 F1 F2
  /-- The chain-map condition. -/
  comm : ∀ b1 b0, HF * φ₁ b1 b0 = φ₀ b1 b0 * HF

/-- The trivial twist. -/
def trivialTwist (HF : Matrix F0 F1 F2) : Twist HF B0 B1 where
  φ₀ _ _ := 1
  φ₁ _ _ := 1
  comm _ _ := by rw [Matrix.mul_one, Matrix.one_mul]

variable (HB : Matrix B0 B1 F2) (HF : Matrix F0 F1 F2) (τ : Twist HF B0 B1)

/-- The first boundary map `(∂_φ, id ⊗ ∂^F) : (B₁ ⊗ F₀) ⊕ (B₀ ⊗ F₁) → B₀ ⊗ F₀`
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.4, L1023–1027, corrected as in E10). -/
def d0 : Matrix (B0 × F0) ((B1 × F0) ⊕ (B0 × F1)) F2 :=
  Matrix.of fun x => Sum.elim (fun y => HB x.1 y.1 * τ.φ₀ y.1 x.1 x.2 y.2)
    (fun y => if x.1 = y.1 then HF x.2 y.2 else 0)

/-- The second boundary map `(id ⊗ ∂^F; ∂_φ) : B₁ ⊗ F₁ → (B₁ ⊗ F₀) ⊕ (B₀ ⊗ F₁)`
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.4, L1023–1027). -/
def d1 : Matrix ((B1 × F0) ⊕ (B0 × F1)) (B1 × F1) F2 :=
  Matrix.of fun c y => Sum.elim (fun x => if x.1 = y.1 then HF x.2 y.2 else 0)
    (fun x => HB x.1 y.1 * τ.φ₁ y.1 x.1 x.2 y.2) c

omit [DecidableEq B1] [DecidableEq F0] [DecidableEq F1] in
theorem d0_mulVec_apply (x : (B1 × F0) ⊕ (B0 × F1) → F2) (b0 : B0) (f0 : F0) :
    (d0 HB HF τ *ᵥ x) (b0, f0) =
      ∑ b1, HB b0 b1 * (τ.φ₀ b1 b0 *ᵥ fun f => x (Sum.inl (b1, f))) f0 +
        (HF *ᵥ fun f => x (Sum.inr (b0, f))) f0 := by
  simp only [Matrix.mulVec, dotProduct, d0, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  congr 1
  rw [Finset.sum_eq_single b0 (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb])
    (by simp)]
  simp

omit [Fintype B0] [DecidableEq B0] [DecidableEq F0] [DecidableEq F1] in
theorem d1_mulVec_apply_inl (x : B1 × F1 → F2) (b1 : B1) (f0 : F0) :
    (d1 HB HF τ *ᵥ x) (Sum.inl (b1, f0)) = (HF *ᵥ fun f => x (b1, f)) f0 := by
  simp only [Matrix.mulVec, dotProduct, d1, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b1 (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb])
    (by simp)]
  simp

omit [Fintype B0] [DecidableEq B0] [DecidableEq F0] [DecidableEq F1] in
theorem d1_mulVec_apply_inr (x : B1 × F1 → F2) (b0 : B0) (f1 : F1) :
    (d1 HB HF τ *ᵥ x) (Sum.inr (b0, f1)) =
      ∑ b1, HB b0 b1 * (τ.φ₁ b1 b0 *ᵥ fun f => x (b1, f)) f1 := by
  simp only [Matrix.mulVec, dotProduct, d1, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

omit [DecidableEq F0] [DecidableEq F1] in
/-- **`∂² = 0` for fibre bundles** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.4,
L1023–1029; corrected boundary maps, E10): it holds because every twist is a chain map of the
fibre. -/
theorem d0_mul_d1 : d0 HB HF τ * d1 HB HF τ = 0 := by
  classical
  refine Matrix.mulVecLin_injective (LinearMap.ext fun x => ?_)
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.mulVecLin_zero,
    LinearMap.zero_apply]
  funext ⟨b0, f0⟩
  rw [d0_mulVec_apply, Pi.zero_apply]
  simp only [d1_mulVec_apply_inl, d1_mulVec_apply_inr]
  have hsplit : ∀ b1, (τ.φ₀ b1 b0 *ᵥ fun f => (HF *ᵥ fun f' => x (b1, f')) f) f0 =
      (HF *ᵥ τ.φ₁ b1 b0 *ᵥ fun f => x (b1, f)) f0 := fun b1 => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, τ.comm]
  have hsum : (HF *ᵥ fun f => ∑ b1, HB b0 b1 * (τ.φ₁ b1 b0 *ᵥ fun f' => x (b1, f')) f) f0 =
      ∑ b1, HB b0 b1 * (HF *ᵥ τ.φ₁ b1 b0 *ᵥ fun f => x (b1, f)) f0 := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun f _ => ?_
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  simp only [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b1 _ => ?_
  rw [← two_mul, show (2 : F2) = 0 from rfl, zero_mul]

/-- **The fibre bundle complex** `B ⊗_φ F` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.4,
L1018–1029; Hastings–Haah–O'Donnell, arXiv:2009.03921), with the corrected boundary maps
(**Local fix (E10)**, `docs/paper-gaps/breuckmann_eberhardt_errata.tex`).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/fiber_bundle> -/
def complex : BasedComplex where
  Cell
    | 0 => B0 × F0
    | 1 => (B1 × F0) ⊕ (B0 × F1)
    | 2 => B1 × F1
    | _ + 3 => Empty
  fin
    | 0 => inferInstance
    | 1 => inferInstance
    | 2 => inferInstance
    | _ + 3 => inferInstance
  dec
    | 0 => inferInstance
    | 1 => inferInstance
    | 2 => inferInstance
    | _ + 3 => inferInstance
  d
    | 0 => d0 HB HF τ
    | 1 => d1 HB HF τ
    | _ + 2 => 0
  sq
    | 0 => d0_mul_d1 HB HF τ
    | 1 => Matrix.mul_zero _
    | _ + 2 => Matrix.zero_mul 0

theorem complex_d_zero : (complex HB HF τ).d 0 = d0 HB HF τ :=
  rfl

theorem complex_d_one : (complex HB HF τ).d 1 = d1 HB HF τ :=
  rfl

omit [Fintype B0] [Fintype B1] [DecidableEq B1] in
theorem d0_trivialTwist : d0 HB HF (trivialTwist HF) = hgpHX HB HFᵀ := by
  ext ⟨b0, f0⟩ (⟨b1, f0'⟩ | ⟨b0', f1⟩)
  · simp only [d0, trivialTwist, Matrix.of_apply, Sum.elim_inl, hgpHX_apply_inl, Matrix.one_apply]
    by_cases h : f0 = f0' <;> simp [h]
  · simp [d0, hgpHX_apply_inr]

omit [Fintype B0] [Fintype B1] [DecidableEq B0] in
theorem d1_transpose_trivialTwist : (d1 HB HF (trivialTwist HF))ᵀ = hgpHZ HB HFᵀ := by
  ext ⟨b1, f1⟩ (⟨b1', f0⟩ | ⟨b0, f1'⟩)
  · simp only [d1, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl, hgpHZ_apply_inl]
    by_cases h : b1 = b1' <;> simp [h, eq_comm]
  · simp only [d1, trivialTwist, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr,
      hgpHZ_apply_inr, Matrix.one_apply]
    by_cases h : f1 = f1' <;> simp [h, eq_comm]

/-- **The trivial twist gives the tensor product** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.4, L1028): the CSS code of `B ⊗_1 F` is the hypergraph product code of `H_B` and
`H_Fᵀ`. -/
theorem css_trivialTwist :
    (complex HB HF (trivialTwist HF)).css 0 = CSSCode.hgp HB HFᵀ := by
  have h0 := d0_trivialTwist HB HF
  have h1 := d1_transpose_trivialTwist HB HF
  unfold BasedComplex.css CSSCode.hgp
  congr 1

/-- **The trivial twist gives the tensor product complex** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.4, L1028): the code of `B ⊗_1 F` and the code at degree `1` of
`BasedComplex.tensor B F` encode the same number of logical qubits. -/
theorem numLogical_css_trivialTwist_eq_tensor :
    ((complex HB HF (trivialTwist HF)).css 0).toStabCode.numLogical =
      (((BasedComplex.ofMatrix HB).tensor
        (BasedComplex.ofMatrix HF)).css 0).toStabCode.numLogical := by
  have h := tensor_twoTerm_css_numLogical HB HFᵀ
  rw [Matrix.transpose_transpose] at h
  rw [h]
  exact congrArg (fun C : CSSCode ((B1 × F0) ⊕ (B0 × F1)) => C.toStabCode.numLogical)
    (css_trivialTwist HB HF)

/-- The code of `B ⊗_1 F` and the code at degree `1` of `BasedComplex.tensor B F` have the same
`X`-distance (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.4, L1028). -/
theorem xDistance_css_trivialTwist_eq_tensor :
    ((complex HB HF (trivialTwist HF)).css 0).xDistance =
      (((BasedComplex.ofMatrix HB).tensor (BasedComplex.ofMatrix HF)).css 0).xDistance := by
  have h := tensor_twoTerm_css_xDistance HB HFᵀ
  rw [Matrix.transpose_transpose] at h
  rw [h]
  exact congrArg (fun C : CSSCode ((B1 × F0) ⊕ (B0 × F1)) => C.xDistance)
    (css_trivialTwist HB HF)

/-- The code of `B ⊗_1 F` and the code at degree `1` of `BasedComplex.tensor B F` have the same
`Z`-distance (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.4, L1028). -/
theorem zDistance_css_trivialTwist_eq_tensor :
    ((complex HB HF (trivialTwist HF)).css 0).zDistance =
      (((BasedComplex.ofMatrix HB).tensor (BasedComplex.ofMatrix HF)).css 0).zDistance := by
  have h := tensor_twoTerm_css_zDistance HB HFᵀ
  rw [Matrix.transpose_transpose] at h
  rw [h]
  exact congrArg (fun C : CSSCode ((B1 × F0) ⊕ (B0 × F1)) => C.zDistance)
    (css_trivialTwist HB HF)

/-- **Künneth formula for the trivial twist** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.3, L1002–1004 and App. A.4, L1028): `dim H₁(B ⊗_1 F) = dim H₁(B) dim H₀(F) +
dim H₀(B) dim H₁(F)`, with `H₁ = ker`, `H₀ = coker`. -/
theorem betti_one_complex_trivialTwist :
    (complex HB HF (trivialTwist HF)).betti 1 =
      finrank F2 (LinearCode.ofCheck HB) * finrank F2 (LinearCode.ofCheck HFᵀ) +
        finrank F2 (LinearCode.ofCheck HBᵀ) * finrank F2 (LinearCode.ofCheck HF) := by
  rw [← BasedComplex.numLogical_css_eq_betti, numLogical_css_trivialTwist_eq_tensor,
    BasedComplex.numLogical_css_eq_betti, BasedComplex.betti_tensor_eq]
  simp [Finset.Nat.antidiagonal_succ]
  ring

/-! ### The number of logical qubits -/

section Homology

variable {HB HF}

omit [Fintype B0] [DecidableEq B0] [DecidableEq F0] [DecidableEq F1] in
/-- The kernel of the second boundary map, for a fibre whose cycles are the multiples of `u`
and twists fixing `u`. -/
theorem mem_ker_d1_iff (u : F1 → F2) (hu : ∀ x, HF *ᵥ x = 0 ↔ ∃ a : F2, a • u = x) (hu0 : u ≠ 0)
    (hφ₁ : ∀ b1 b0, τ.φ₁ b1 b0 *ᵥ u = u) (x : B1 × F1 → F2) :
    d1 HB HF τ *ᵥ x = 0 ↔ ∃ c : B1 → F2, HB *ᵥ c = 0 ∧ ∀ p, x p = c p.1 * u p.2 := by
  obtain ⟨f₀, hf₀⟩ : ∃ f, u f ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (funext h)
  constructor
  · intro hx
    have hfib : ∀ b1, ∃ a : F2, a • u = fun f => x (b1, f) := fun b1 =>
      (hu _).1 (funext fun f0 => by rw [← d1_mulVec_apply_inl HB HF τ, hx, Pi.zero_apply,
        Pi.zero_apply])
    choose c hc using hfib
    have hxc : ∀ p, x p = c p.1 * u p.2 := fun p => by
      rw [← congrFun (hc p.1) p.2, Pi.smul_apply, smul_eq_mul]
    refine ⟨c, funext fun b0 => ?_, hxc⟩
    have h := congrFun hx (Sum.inr (b0, f₀))
    rw [d1_mulVec_apply_inr, Pi.zero_apply] at h
    have h' : ∀ b1, (τ.φ₁ b1 b0 *ᵥ fun f => x (b1, f)) f₀ = c b1 * u f₀ := fun b1 => by
      rw [← hc b1, Matrix.mulVec_smul, hφ₁, Pi.smul_apply, smul_eq_mul]
    simp only [h', ← mul_assoc, ← Finset.sum_mul] at h
    rw [Pi.zero_apply]
    exact (mul_eq_zero.1 h).resolve_right hf₀
  · rintro ⟨c, hc, hxc⟩
    have hx : ∀ b1, (fun f => x (b1, f)) = c b1 • u := fun b1 => funext fun f => by
      rw [hxc, Pi.smul_apply, smul_eq_mul]
    funext q
    rcases q with ⟨b1, f0⟩ | ⟨b0, f1⟩
    · rw [d1_mulVec_apply_inl, hx, Matrix.mulVec_smul, (hu u).2 ⟨1, one_smul _ _⟩, smul_zero]
      rfl
    · rw [d1_mulVec_apply_inr, Pi.zero_apply]
      simp only [hx, Matrix.mulVec_smul, hφ₁, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
        ← Finset.sum_mul]
      have := congrFun hc b0
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [this, zero_mul]

omit [DecidableEq B1] [DecidableEq F0] [DecidableEq F1] in
/-- The first boundary map is surjective when `H_B` is, for a fibre with `im H_F = ker ω`,
`ω ≠ 0`, and twists fixing `ω`. -/
theorem d0_mulVec_surjective (hB : Function.Surjective HB.mulVec) (ω : F0 → F2)
    (hω : ∀ y, (∃ x, HF *ᵥ x = y) ↔ ω ⬝ᵥ y = 0) (hω0 : ω ≠ 0)
    (hφ₀ : ∀ b1 b0, ω ᵥ* τ.φ₀ b1 b0 = ω) :
    Function.Surjective (d0 HB HF τ).mulVec := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, ω i ≠ 0 := by
    by_contra h
    push Not at h
    exact hω0 (funext h)
  set v : F0 → F2 := Pi.single i 1
  have hv : ω ⬝ᵥ v = 1 := by
    rw [dotProduct_single, mul_one]
    exact F2.eq_one_of_ne_zero hi
  intro y
  obtain ⟨c, hc⟩ := hB fun b0 => ω ⬝ᵥ fun f => y (b0, f)
  let z : B0 → F0 → F2 := fun b0 => ∑ b1, HB b0 b1 • (c b1 • (τ.φ₀ b1 b0 *ᵥ v))
  have hz : ∀ b0, ω ⬝ᵥ ((fun f => y (b0, f)) - z b0) = 0 := fun b0 => by
    have hcb := congrFun hc b0
    simp only [z, dotProduct_sub, dotProduct_sum, dotProduct_smul, dotProduct_mulVec, hφ₀, hv,
      smul_eq_mul, mul_one]
    rw [← hcb, Matrix.mulVec, dotProduct, sub_self]
  choose w hw using fun b0 => (hω _).2 (hz b0)
  refine ⟨Sum.elim (fun p => c p.1 * v p.2) (fun p => w p.1 p.2), funext fun ⟨b0, f0⟩ => ?_⟩
  rw [d0_mulVec_apply]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 : (HF *ᵥ fun f => w b0 f) f0 = y (b0, f0) - z b0 f0 := congrFun (hw b0) f0
  have h2 : ∑ b1, HB b0 b1 * (τ.φ₀ b1 b0 *ᵥ fun f => c b1 * v f) f0 = z b0 f0 := by
    simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [show (fun f => c b1 * v f) = c b1 • v from rfl, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul]
  rw [h1, h2, add_sub_cancel]

omit [DecidableEq F0] [DecidableEq F1] in
/-- For a fibre with `ker H_F = ⟨u⟩`, `im H_F = ker ω` and `u, ω ≠ 0`, the two ends of the fibre
have the same size. -/
theorem card_fibre_eq (u : F1 → F2) (hu : ∀ x, HF *ᵥ x = 0 ↔ ∃ a : F2, a • u = x) (hu0 : u ≠ 0)
    (ω : F0 → F2) (hω : ∀ y, (∃ x, HF *ᵥ x = y) ↔ ω ⬝ᵥ y = 0) (hω0 : ω ≠ 0) :
    Fintype.card F0 = Fintype.card F1 := by
  classical
  have hker : LinearMap.ker HF.mulVecLin = Submodule.span F2 {u} := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hu, Submodule.mem_span_singleton]
  have h1 := Matrix.finrank_ker_mulVecLin_add_rank HF
  rw [hker, finrank_span_singleton hu0] at h1
  let f : (F0 → F2) →ₗ[F2] F2 :=
    { toFun := fun y => ω ⬝ᵥ y
      map_add' := dotProduct_add ω
      map_smul' := fun a y => dotProduct_smul a ω y }
  have hrange : LinearMap.range HF.mulVecLin = LinearMap.ker f := by
    ext y
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    exact hω y
  have hf : LinearMap.range f = ⊤ := by
    obtain ⟨i, hi⟩ : ∃ i, ω i ≠ 0 := by
      by_contra h
      push Not at h
      exact hω0 (funext h)
    refine LinearMap.range_eq_top.2 fun a => ⟨a • Pi.single i 1, ?_⟩
    change ω ⬝ᵥ (a • Pi.single i 1) = a
    rw [dotProduct_smul, dotProduct_single, mul_one, F2.eq_one_of_ne_zero hi, smul_eq_mul,
      mul_one]
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  rw [hf, finrank_top, finrank_self, Module.finrank_fintype_fun_eq_card, ← hrange] at h2
  have h3 : HF.rank = finrank F2 (LinearMap.range HF.mulVecLin) :=
    HF.finrank_range_mulVecLin.symm
  omega

/-- **The homology of a fibre bundle** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.4,
L1031–1033; Hastings–Haah–O'Donnell, arXiv:2009.03921). **Local fix (E11):** if `H_B` is
surjective, the fibre has `ker H_F = ⟨u⟩` and `im H_F = ker ω` with `u, ω ≠ 0`, and every twist
fixes `u` and `ω`, then the first homology of `B ⊗_φ F` has the dimension of the code
`ker H_B` of the base, that is `|B₁| − |B₀|` (`docs/paper-gaps/breuckmann_eberhardt_errata.tex`).
-/
theorem betti_one_complex (hB : HB.rank = Fintype.card B0) (u : F1 → F2)
    (hu : ∀ x, HF *ᵥ x = 0 ↔ ∃ a : F2, a • u = x) (hu0 : u ≠ 0)
    (hφ₁ : ∀ b1 b0, τ.φ₁ b1 b0 *ᵥ u = u) (ω : F0 → F2)
    (hω : ∀ y, (∃ x, HF *ᵥ x = y) ↔ ω ⬝ᵥ y = 0) (hω0 : ω ≠ 0)
    (hφ₀ : ∀ b1 b0, ω ᵥ* τ.φ₀ b1 b0 = ω) :
    (complex HB HF τ).betti 1 = Fintype.card B1 - Fintype.card B0 := by
  have hcard := card_fibre_eq u hu hu0 ω hω hω0
  have hsum := (complex HB HF τ).betti_succ_add_ranks 0
  have hr0 : (d0 HB HF τ).rank = Fintype.card (B0 × F0) :=
    Matrix.mulVec_surjective_iff_rank_eq_card.1
      (d0_mulVec_surjective τ (Matrix.mulVec_surjective_iff_rank_eq_card.2 hB) ω hω hω0 hφ₀)
  -- the kernel of `d1` is the image of `ker H_B` under `c ↦ c ⊗ u`
  let ψ : (B1 → F2) →ₗ[F2] (B1 × F1 → F2) :=
    { toFun := fun c p => c p.1 * u p.2
      map_add' := fun _ _ => funext fun _ => add_mul _ _ _
      map_smul' := fun _ _ => funext fun _ => mul_assoc _ _ _ }
  obtain ⟨f₀, hf₀⟩ : ∃ f, u f ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (funext h)
  have hψ : Function.Injective ψ := fun c c' h => funext fun b1 => by
    have := congrFun h (b1, f₀)
    exact mul_right_cancel₀ hf₀ this
  have hker : LinearMap.ker (d1 HB HF τ).mulVecLin =
      (LinearMap.ker HB.mulVecLin).map ψ := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mem_ker_d1_iff τ u hu hu0 hφ₁]
    constructor
    · rintro ⟨c, hc, hx⟩
      exact ⟨c, hc, funext fun p => (hx p).symm⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, hc, fun _ => rfl⟩
  have hk1 := Matrix.finrank_ker_mulVecLin_add_rank (d1 HB HF τ)
  rw [hker, ← (Submodule.equivMapOfInjective ψ hψ _).finrank_eq] at hk1
  have hkB := Matrix.finrank_ker_mulVecLin_add_rank HB
  change (complex HB HF τ).betti 1 + (d0 HB HF τ).rank + (d1 HB HF τ).rank =
    Fintype.card ((B1 × F0) ⊕ (B0 × F1)) at hsum
  rw [hr0] at hsum
  simp only [Fintype.card_sum, Fintype.card_prod] at hsum hk1
  rw [hcard] at hsum
  omega

/-- **The number of logical qubits of a fibre bundle code** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.4, L1031–1035): under the hypotheses of `betti_one_complex`, the
fibre bundle code encodes as many qubits as the base code encodes bits. **Local fix (E11)**,
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`. -/
theorem numLogical_css_complex (hB : HB.rank = Fintype.card B0) (u : F1 → F2)
    (hu : ∀ x, HF *ᵥ x = 0 ↔ ∃ a : F2, a • u = x) (hu0 : u ≠ 0)
    (hφ₁ : ∀ b1 b0, τ.φ₁ b1 b0 *ᵥ u = u) (ω : F0 → F2)
    (hω : ∀ y, (∃ x, HF *ᵥ x = y) ↔ ω ⬝ᵥ y = 0) (hω0 : ω ≠ 0)
    (hφ₀ : ∀ b1 b0, ω ᵥ* τ.φ₀ b1 b0 = ω) :
    ((complex HB HF τ).css 0).toStabCode.numLogical =
      finrank F2 (LinearMap.ker HB.mulVecLin) := by
  rw [BasedComplex.numLogical_css_eq_betti,
    betti_one_complex τ hB u hu hu0 hφ₁ ω hω hω0 hφ₀]
  have := Matrix.finrank_ker_mulVecLin_add_rank HB
  omega


omit [DecidableEq F0] [DecidableEq F1] in
/-- For a fibre with `ker H_F = ⟨u⟩`, `u ≠ 0`, `ω ≠ 0`, `|F₀| = |F₁|` and `ω H_F = 0`, the image
of `H_F` is the kernel of `ω`. -/
theorem exists_mulVec_eq_iff (u : F1 → F2) (hu : ∀ x, HF *ᵥ x = 0 ↔ ∃ a : F2, a • u = x)
    (hu0 : u ≠ 0) (ω : F0 → F2) (hω0 : ω ≠ 0) (hcard : Fintype.card F0 = Fintype.card F1)
    (hle : ∀ x, ω ⬝ᵥ (HF *ᵥ x) = 0) (y : F0 → F2) :
    (∃ x, HF *ᵥ x = y) ↔ ω ⬝ᵥ y = 0 := by
  classical
  have hker : LinearMap.ker HF.mulVecLin = Submodule.span F2 {u} := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hu, Submodule.mem_span_singleton]
  have h1 := Matrix.finrank_ker_mulVecLin_add_rank HF
  rw [hker, finrank_span_singleton hu0] at h1
  let f : (F0 → F2) →ₗ[F2] F2 :=
    { toFun := fun y => ω ⬝ᵥ y
      map_add' := dotProduct_add ω
      map_smul' := fun a y => dotProduct_smul a ω y }
  have hf : LinearMap.range f = ⊤ := by
    obtain ⟨i, hi⟩ : ∃ i, ω i ≠ 0 := by
      by_contra h
      push Not at h
      exact hω0 (funext h)
    refine LinearMap.range_eq_top.2 fun a => ⟨a • Pi.single i 1, ?_⟩
    change ω ⬝ᵥ (a • Pi.single i 1) = a
    rw [dotProduct_smul, dotProduct_single, mul_one, F2.eq_one_of_ne_zero hi, smul_eq_mul,
      mul_one]
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  rw [hf, finrank_top, finrank_self, Module.finrank_fintype_fun_eq_card] at h2
  have h3 : HF.rank = finrank F2 (LinearMap.range HF.mulVecLin) :=
    HF.finrank_range_mulVecLin.symm
  have hle' : LinearMap.range HF.mulVecLin ≤ LinearMap.ker f := by
    rintro _ ⟨x, rfl⟩
    exact hle x
  have heq := Submodule.eq_of_le_of_finrank_eq hle' (by omega)
  have := Set.ext_iff.1 (congrArg SetLike.coe heq) y
  exact this

/-- **The cyclic fibre** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.2, L541, App. A.4,
L1031–1035; Hastings–Haah–O'Donnell, arXiv:2009.03921): for a surjective base boundary `H_B`,
the cyclic repetition fibre of length `L ≥ 2` and a twist whose components are permutation
matrices (for instance cyclic shifts), `dim H₁(B ⊗_φ F) = |B₁| − |B₀|`, the number of bits
encoded by the base. **Local fix (E11)**, `docs/paper-gaps/breuckmann_eberhardt_errata.tex`. -/
theorem betti_one_complex_ringRepCheck {L : ℕ} (hL : 2 ≤ L) {HB : Matrix B0 B1 F2}
    (τ : Twist (ringRepCheck L hL) B0 B1) (hB : HB.rank = Fintype.card B0)
    (hτ₀ : ∀ b1 b0, ∃ σ : Equiv.Perm (Fin L), τ.φ₀ b1 b0 = Equiv.Perm.permMatrix F2 σ)
    (hτ₁ : ∀ b1 b0, ∃ σ : Equiv.Perm (Fin L), τ.φ₁ b1 b0 = Equiv.Perm.permMatrix F2 σ) :
    (complex HB (ringRepCheck L hL) τ).betti 1 = Fintype.card B1 - Fintype.card B0 := by
  set one : Fin L → F2 := fun _ => 1
  have hone0 : one ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)
  have hu : ∀ x, ringRepCheck L hL *ᵥ x = 0 ↔ ∃ a : F2, a • one = x := fun x => by
    rw [← LinearCode.mem_ofCheck, ofCheck_ringRepCheck_eq_span, Submodule.mem_span_singleton]
  have hT : (ringRepCheck L hL)ᵀ *ᵥ one = 0 := by
    rw [← LinearCode.mem_ofCheck, ofCheck_ringRepCheck_transpose_eq, ofCheck_ringRepCheck_eq_span]
    exact Submodule.mem_span_singleton_self _
  have hle : ∀ x, one ⬝ᵥ (ringRepCheck L hL *ᵥ x) = 0 := fun x => by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, zero_dotProduct]
  refine betti_one_complex τ hB one hu hone0 (fun b1 b0 => ?_) one
    (exists_mulVec_eq_iff one hu hone0 one hone0 rfl hle) hone0 (fun b1 b0 => ?_)
  · obtain ⟨σ, hσ⟩ := hτ₁ b1 b0
    rw [hσ, Matrix.permMatrix_mulVec]
    rfl
  · obtain ⟨σ, hσ⟩ := hτ₀ b1 b0
    rw [hσ, Matrix.vecMul_permMatrix]
    rfl

end Homology

end FiberBundle
