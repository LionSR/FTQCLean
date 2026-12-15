/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSInputEncoded
import FTQCLean.FT.Tower.TowerOutCoef
import FTQCLean.FT.Schema.LogicalCSSLaw
import FTQCLean.FT.ThresholdTheorem

/-!
# Density matrices of the pair inputs and the signed pushforward of their coefficients

In Gottesman's construction (`arXiv:1310.2984v3`, Sections 5–7) the encoded ancillas consumed by
the teleported gates are prepared by towers whose outputs are a state `ρ` up to a residual Pauli
error. To compare the Born law of the noisy circuit on such inputs with an ideal law, this file
supplies the positivity facts and a signed pushforward of the phase-point coefficients:

* a Pauli conjugate, a tensor product over blocks, and the extension by `|0⟩` of density
  matrices are density matrices (`CSSInput.isDensity_pmat_conj`,
  `CSSInput.isDensity_sigmaTensor`, `CSSInput.isDensity_outExt`), so the Born laws on them are
  probability laws, and the CSS state of a code is a density matrix whose phase-space points are
  stabilizers (`CSSInput.isDensity_cssRho`, `CSSInput.mem_stateStab_cssRho`);
* the **signed pushforward** `CSSInput.ppPush ρ g` of the coefficients `c_ρ(x, z)` of the
  phase-point expansion of `ρ` along a map `g` of the points: it is invariant under the shifts of
  the points by the stabilizers of `ρ` (`CSSInput.ppPush_shift`), depends on `g` only on the
  support of the coefficients (`CSSInput.ppPush_congr_support`), has total mass the trace of `ρ`
  (`CSSInput.ppPush_sum`), and for the CSS state of a code, or a tensor product of such states, is
  the pushforward of the uniform law on its phase-space points (`CSSInput.ppPush_cssRho`,
  `CSSInput.ppPush_sigmaTensor_cssRho`);
* a mixture of probability laws equal to a fixed function `ν` outside a bad event of weight
  `ε < 1` makes `ν` a probability law within `ε` of the mixture
  (`ComposableFT.tvDist_mixture_le_of_exists_good`), so `ν` need not be shown to be a probability
  law separately.

## Main definitions

* `CSSInput.ppPush`: the signed pushforward of the phase-point coefficients.

## Main statements

* `CSSInput.isDensity_pmat_conj`, `CSSInput.isDensity_sigmaTensor`, `CSSInput.isDensity_outExt`,
  `CSSInput.isDensity_cssRho`, `CSSInput.mem_stateStab_cssRho`.
* `CSSInput.ppCoef_add_of_mem_stateStab`, `CSSInput.ppPush_shift`,
  `CSSInput.ppPush_congr_support`, `CSSInput.ppPush_sum`,
  `CSSInput.natCard_cssPhase`, `CSSInput.ppPush_cssRho`, `CSSInput.natCard_pi_cssPhase`,
  `CSSInput.ppPush_sigmaTensor_cssRho`.
* `ComposableFT.tvDist_mixture_le_of_exists_good`.
-/

open Matrix Finset CSSTower FTQCLean.Tower

open scoped MatrixOrder ComplexOrder

namespace CSSInput

/-! ### Density matrices -/

section Density

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A Pauli conjugate of a density matrix is a density matrix.** -/
theorem isDensity_pmat_conj {ρ : Matrix (Q → F2) (Q → F2) ℂ} (hρ : MTower.IsDensity ρ)
    (a b : Q → F2) : MTower.IsDensity (pmat a b * ρ * (pmat a b)ᴴ) where
  psd := hρ.psd.mul_mul_conjTranspose_same _
  trace_eq := by
    have hu : (pmat a b)ᴴ * pmat a b = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.1
        (Pauli.toMatrix_mem_unitaryGroup (GenPauli.ofSymp (Symp.mk a b)))
    rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul, hρ.trace_eq]

variable {O : Type} [Fintype O] [DecidableEq O] (out : O ↪ Q)

/-- The isometry `|a⟩ ↦ |a⟩ ⊗ |0…0⟩` from the qubits `O` into the qubits `Q`. -/
private noncomputable def outIso : Matrix (Q → F2) (O → F2) ℂ :=
  Matrix.of fun u a => if u = outJoin out a 0 then 1 else 0

private theorem sum_outIso_mul (u : Q → F2) (f : (O → F2) → ℂ) :
    ∑ a, outIso out u a * f a =
      if ∀ r : OutRest out, u r.val = 0 then f fun o => u (out o) else 0 := by
  have hiff : ∀ a, u = outJoin out a 0 ↔
      (∀ r : OutRest out, u r.val = 0) ∧ (fun o => u (out o)) = a := fun a => by
    constructor
    · rintro rfl
      exact ⟨fun r => outJoin_rest _ _ r, funext fun o => outJoin_out _ _ o⟩
    · rintro ⟨h, rfl⟩
      conv_lhs => rw [eq_outJoin (out := out) u]
      congr 1
      funext r
      exact h r
  simp only [outIso, Matrix.of_apply, ite_mul, one_mul, zero_mul, hiff, ite_and]
  split_ifs with h
  · simp
  · simp

private theorem outExt_eq_outIso (σ : Matrix (O → F2) (O → F2) ℂ) :
    outExt out σ = outIso out * σ * (outIso out)ᴴ := by
  ext u v
  have hs : ∀ a, star (outIso out v a) = outIso out v a := fun a => by
    simp only [outIso, Matrix.of_apply]
    split_ifs <;> simp
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, hs]
  simp_rw [mul_comm _ (outIso out v _)]
  rw [sum_outIso_mul, Matrix.mul_apply, sum_outIso_mul]
  simp only [outExt, Matrix.of_apply]
  split_ifs <;> tauto

omit [DecidableEq O] in
private theorem outIso_conjTranspose_mul : (outIso out)ᴴ * outIso out = 1 := by
  have hj : ∀ a b : O → F2, outJoin out a 0 = outJoin out b 0 ↔ a = b := fun a b =>
    ⟨fun h => funext fun o => by simpa using congrFun h (out o), fun h => h ▸ rfl⟩
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, outIso, Matrix.of_apply, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' univ (outJoin out a 0) fun u => if u = outJoin out b 0 then (1 : ℂ)
    else 0]
  simp only [mem_univ, ↓reduceIte, hj]

/-- **A state on some of the qubits, the others in `|0⟩`, is a density matrix.** -/
theorem isDensity_outExt {σ : Matrix (O → F2) (O → F2) ℂ} (hσ : MTower.IsDensity σ) :
    MTower.IsDensity (outExt out σ) where
  psd := by
    rw [outExt_eq_outIso]
    exact hσ.psd.mul_mul_conjTranspose_same _
  trace_eq := by
    rw [outExt_eq_outIso, Matrix.trace_mul_cycle, outIso_conjTranspose_mul, Matrix.one_mul,
      hσ.trace_eq]

end Density

section Sigma

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)]

/-- A sum over the configurations of `Σ i, B i` of a product over the blocks is the product over
the blocks of the sums. -/
private theorem sum_prod_sigma (f : ∀ i, (B i → F2) → ℂ) :
    ∑ u : (Σ i, B i) → F2, ∏ i, f i (fun q => u ⟨i, q⟩) = ∏ i, ∑ a, f i a := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => F2) _ _ fun _ => rfl

/-- **A tensor product of density matrices is a density matrix.** -/
theorem isDensity_sigmaTensor {ρ : ∀ i, Matrix (B i → F2) (B i → F2) ℂ}
    (h : ∀ i, MTower.IsDensity (ρ i)) : MTower.IsDensity (sigmaTensor ρ) where
  psd := by
    choose M hM using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h i).psd.nonneg
    have e : sigmaTensor ρ = (sigmaTensor M)ᴴ * sigmaTensor M := by
      ext u v
      simp only [sigmaTensor, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        hM, Matrix.star_eq_conjTranspose]
      rw [← sum_prod_sigma fun i a => star (M i a (fun q => u ⟨i, q⟩)) * M i a fun q => v ⟨i, q⟩]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [star_prod, ← Finset.prod_mul_distrib]
    rw [e]
    exact posSemidef_conjTranspose_mul_self _
  trace_eq := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, sigmaTensor, Matrix.of_apply]
    rw [sum_prod_sigma fun i a => ρ i a a]
    exact Finset.prod_eq_one fun i _ => (h i).trace_eq

end Sigma

/-! ### The signed pushforward of the phase-point coefficients -/

section Push

open SingleShotBlocks.BlockCSS

variable {O : Type} [Fintype O] [DecidableEq O] {α : Type} [DecidableEq α]

/-- **The signed pushforward of the phase-point coefficients** of `ρ` along a map `g` of the
points: the real part of the total coefficient `∑_{g(x, z) = o} c_ρ(x, z)` of the points sent to
`o`. For the input of a circuit read out by `g`, it is the ideal outcome law. -/
noncomputable def ppPush (ρ : Matrix (O → F2) (O → F2) ℂ) (g : (O → Bool) → (O → Bool) → α)
    (o : α) : ℝ :=
  (∑ x, ∑ z, if g x z = o then ppCoef ρ x z else 0).re

/-- **The coefficients are invariant under the stabilizers of the state**: shifting the point by
the bits of a Pauli operator fixing `ρ` does not change the coefficient. -/
theorem ppCoef_add_of_mem_stateStab {ρ : Matrix (O → F2) (O → F2) ℂ} {v : Symp O F2}
    (hv : v ∈ stateStab ρ) (x z : O → Bool) :
    ppCoef ρ x z = ppCoef ρ (x + ofF (Symp.x v)) (z + ofF (Symp.z v)) := by
  obtain ⟨P, hP, hfix⟩ := hv
  have hs : P.toSymp = (GenPauli.ofSymp v : Pauli O).toSymp := by
    rw [hP, GenPauli.toSymp_ofSymp]
  rw [← ppCoef_pauli_conj, ← pauli_conj_eq_of_toSymp_eq hs, hfix]

/-- **The signed pushforward is invariant under the stabilizers of the state**: shifting the
points by the bits of a Pauli operator fixing `ρ` does not change it. -/
theorem ppPush_shift {ρ : Matrix (O → F2) (O → F2) ℂ} {v : Symp O F2} (hv : v ∈ stateStab ρ)
    (g : (O → Bool) → (O → Bool) → α) :
    ppPush ρ (fun x z => g (x + ofF (Symp.x v)) (z + ofF (Symp.z v))) = ppPush ρ g := by
  have hc := ppCoef_add_of_mem_stateStab hv
  funext o
  unfold ppPush
  congr 1
  calc _ = ∑ x, ∑ z, if g (x + ofF (Symp.x v)) (z + ofF (Symp.z v)) = o then
        ppCoef ρ (x + ofF (Symp.x v)) (z + ofF (Symp.z v)) else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by rw [← hc]
    _ = _ := sum_sum_add_right (fun x z => if g x z = o then ppCoef ρ x z else 0) _ _

/-- **The signed pushforward depends only on the support of the coefficients.** -/
theorem ppPush_congr_support {ρ : Matrix (O → F2) (O → F2) ℂ}
    {g g' : (O → Bool) → (O → Bool) → α} (h : ∀ x z, ppCoef ρ x z ≠ 0 → g x z = g' x z) :
    ppPush ρ g = ppPush ρ g' := by
  funext o
  unfold ppPush
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases hc : ppCoef ρ x z = 0
  · simp [hc]
  · rw [h x z hc]

/-- **The total mass of the signed pushforward is the trace of the state.** -/
theorem ppPush_sum [Fintype α] (ρ : Matrix (O → F2) (O → F2) ℂ)
    (g : (O → Bool) → (O → Bool) → α) : ∑ o, ppPush ρ g o = (trace ρ).re := by
  unfold ppPush
  rw [← Complex.re_sum, trace_eq_sum_ppCoef]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => by simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-- A double sum over the pairs of bit vectors is the sum over the symplectic vectors. -/
private theorem sum_sum_eq_sum_symp {M : Type} [AddCommMonoid M]
    (K : (O → Bool) → (O → Bool) → M) :
    ∑ x, ∑ z, K x z = ∑ p : Symp O F2, K (ofF (Symp.x p)) (ofF (Symp.z p)) := by
  let e : (O → Bool) × (O → Bool) ≃ Symp O F2 :=
    { toFun := fun w => Symp.mk (toF w.1) (toF w.2)
      invFun := fun p => (ofF (Symp.x p), ofF (Symp.z p))
      left_inv := fun w => by simp [ofF_toF]
      right_inv := fun p => by simp [toF_ofF] }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun w => by simp [e, ofF_toF]

/-- **The CSS state of a code is a density matrix**: it is `|V|⁻¹` times the projector onto the
indicator vector of the codewords, whose squared norm is `|V|`. -/
theorem isDensity_cssRho (V : LinearCode F2 O) : MTower.IsDensity (cssRho V) where
  psd := by
    classical
    set χ : (O → F2) → ℂ := fun u => if u ∈ V then 1 else 0 with hχ
    have e : cssRho V = (((Nat.card V : ℝ)⁻¹ : ℝ) : ℂ) • vecMulVec χ (star χ) := by
      ext u v
      rw [cssRho_apply, Matrix.smul_apply, vecMulVec_apply]
      simp only [hχ, Pi.star_apply]
      split_ifs <;> simp_all
    rw [e]
    exact (posSemidef_vecMulVec_self_star χ).smul (Complex.zero_le_real.2 (by positivity))
  trace_eq := by
    classical
    have hs : ∑ u, diag (cssRho V) u =
        (∑ u : O → F2, if u ∈ V then (1 : ℂ) else 0) * (Nat.card V : ℂ)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [diag_apply, cssRho_apply]
      split_ifs <;> simp_all
    rw [Matrix.trace, hs, ← natCard_code_eq_sum, mul_inv_cancel₀ (natCard_code_ne_zero V)]

omit [DecidableEq O] in
/-- **The phase-space points of a CSS state are `2^n` in number**: `|V| · |V^⊥| = 2^n`. -/
theorem natCard_cssPhase (V : LinearCode F2 O) :
    Nat.card (cssPhase V) = 2 ^ Fintype.card O := by
  classical
  have h := trace_eq_sum_ppCoef (cssRho V)
  rw [(isDensity_cssRho V).trace_eq, sum_sum_eq_sum_symp] at h
  simp only [ppCoef_cssRho, toF_ofF, ← mem_cssPhase] at h
  have hW : ∑ p : Symp O F2, (if p ∈ cssPhase V then ((2 : ℂ) ^ Fintype.card O)⁻¹ else 0) =
      (Nat.card (cssPhase V) : ℂ) * ((2 : ℂ) ^ Fintype.card O)⁻¹ := by
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hW, eq_comm, mul_inv_eq_one₀ (pow_ne_zero _ two_ne_zero)] at h
  exact_mod_cast h

/-- **The phase-space points of a CSS state fix it**: the Pauli operator of a point of
`BlockCSS.cssPhase V` conjugates `cssRho V` to itself. -/
theorem mem_stateStab_cssRho {V : LinearCode F2 O} {v : Symp O F2} (hv : v ∈ cssPhase V) :
    v ∈ stateStab (cssRho V) := by
  classical
  obtain ⟨hx, hz⟩ := mem_cssPhase.1 hv
  refine ⟨GenPauli.ofSymp v, GenPauli.toSymp_ofSymp v, ?_⟩
  refine (sum_ppCoef_smul _).symm.trans (Eq.trans ?_ (sum_ppCoef_smul (cssRho V)))
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  have h1 : toF (x + ofF (Symp.x v)) ∈ V ↔ toF x ∈ V := by
    rw [toF_add, toF_ofF]
    exact ⟨fun h => by simpa using V.sub_mem h hx, fun h => V.add_mem h hx⟩
  have h2 : toF (z + ofF (Symp.z v)) ∈ V.dual ↔ toF z ∈ V.dual := by
    rw [toF_add, toF_ofF]
    exact ⟨fun h => by simpa using V.dual.sub_mem h hz, fun h => V.dual.add_mem h hz⟩
  rw [ppCoef_pauli_conj, ppCoef_cssRho, ppCoef_cssRho]
  simp only [h1, h2]

/-- **The signed pushforward of the CSS state is the pushforward of the uniform law on its
phase-space points**: the coefficients of `cssRho V` are uniform on `BlockCSS.cssPhase V`. -/
theorem ppPush_cssRho (V : LinearCode F2 O) (g : (O → Bool) → (O → Bool) → α) :
    ppPush (cssRho V) g = ComposableFT.pushforward
      (fun p : Symp O F2 => g (ofF (Symp.x p)) (ofF (Symp.z p))) (LogicalCSS.unifOn (cssPhase V))
  := by
  classical
  have hc : (((2 : ℂ) ^ Fintype.card O)⁻¹).re = 1 / (Nat.card (cssPhase V) : ℝ) := by
    rw [natCard_cssPhase, one_div, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, Complex.ofReal_re]
    push_cast
    rfl
  funext o
  unfold ppPush ComposableFT.pushforward
  rw [sum_sum_eq_sum_symp, Complex.re_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [ppCoef_cssRho, toF_ofF, ← mem_cssPhase, LogicalCSS.unifOn]
  split_ifs <;> simp [hc]

section Sigma

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)]

omit [DecidableEq ι] [∀ i, DecidableEq (B i)] in
/-- **The phase-space points of a tensor product of CSS states are `2^n` in number**: the points
of `BlockCSS.cssPhase (V i)` chosen block by block. -/
theorem natCard_pi_cssPhase (V : ∀ i, LinearCode F2 (B i)) :
    Nat.card (Submodule.pi Set.univ fun i => cssPhase (V i)) =
      2 ^ Fintype.card (Σ i, B i) := by
  have e : (Submodule.pi Set.univ fun i => cssPhase (V i)) ≃ ∀ i, cssPhase (V i) :=
    (Equiv.subtypeEquivRight fun p => by simp [Submodule.mem_pi]).trans Equiv.subtypePiEquivPi
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_sigma, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => natCard_cssPhase (V i)

/-- **The signed pushforward of a tensor product of CSS states is the pushforward of the uniform
law on its phase-space points**: the coefficients of the tensor product of the states
`cssRho (V i)` are uniform on the points chosen block by block in `BlockCSS.cssPhase (V i)`. -/
theorem ppPush_sigmaTensor_cssRho (V : ∀ i, LinearCode F2 (B i))
    (g : ((Σ i, B i) → Bool) → ((Σ i, B i) → Bool) → α) :
    ppPush (sigmaTensor fun i => cssRho (V i)) g = ComposableFT.pushforward
      (fun p : ∀ i, Symp (B i) F2 => g (fun q => ofF (Symp.x (p q.1)) q.2)
        (fun q => ofF (Symp.z (p q.1)) q.2))
      (LogicalCSS.unifOn (Submodule.pi Set.univ fun i => cssPhase (V i))) := by
  classical
  have hc : ∀ x z : (Σ i, B i) → Bool, ppCoef (sigmaTensor fun i => cssRho (V i)) x z =
      if (∀ i, toF (fun b => x ⟨i, b⟩) ∈ V i ∧ toF (fun b => z ⟨i, b⟩) ∈ (V i).dual) then
        ((2 : ℂ) ^ Fintype.card (Σ i, B i))⁻¹ else 0 := by
    intro x z
    rw [ppCoef_sigmaTensor]
    simp only [ppCoef_cssRho]
    rw [Fintype.prod_ite_zero, Fintype.card_sigma, Finset.prod_inv_distrib,
      Finset.prod_pow_eq_pow_sum]
  have hu : (((2 : ℂ) ^ Fintype.card (Σ i, B i))⁻¹).re =
      1 / (Nat.card (Submodule.pi Set.univ fun i => cssPhase (V i)) : ℝ) := by
    rw [natCard_pi_cssPhase, one_div, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, Complex.ofReal_re]
    push_cast
    rfl
  let e : ((Σ i, B i) → Bool) × ((Σ i, B i) → Bool) ≃ ∀ i, Symp (B i) F2 :=
    { toFun := fun w i => Symp.mk (toF fun b => w.1 ⟨i, b⟩) (toF fun b => w.2 ⟨i, b⟩)
      invFun := fun p => (fun q => ofF (Symp.x (p q.1)) q.2, fun q => ofF (Symp.z (p q.1)) q.2)
      left_inv := fun w => by
        ext q
        · exact congrFun (ofF_toF fun b => w.1 ⟨q.1, b⟩) q.2
        · exact congrFun (ofF_toF fun b => w.2 ⟨q.1, b⟩) q.2
      right_inv := fun p => funext fun i =>
        (congrArg₂ Symp.mk (toF_ofF _) (toF_ofF _)).trans (Symp.mk_x_z (p i)) }
  funext o
  unfold ppPush ComposableFT.pushforward
  rw [← Fintype.sum_prod_type', Complex.re_sum, Finset.sum_filter]
  refine Fintype.sum_equiv e _ _ fun w => ?_
  have hg : g (fun q => ofF (Symp.x (e w q.1)) q.2) (fun q => ofF (Symp.z (e w q.1)) q.2) =
      g w.1 w.2 := congrArg (fun w' : ((Σ i, B i) → Bool) × ((Σ i, B i) → Bool) => g w'.1 w'.2)
    (e.symm_apply_apply w)
  simp only [hg]
  rw [hc, LogicalCSS.unifOn]
  have hmem : e w ∈ Submodule.pi Set.univ (fun i => cssPhase (V i)) ↔
      ∀ i, toF (fun b => w.1 ⟨i, b⟩) ∈ V i ∧ toF (fun b => w.2 ⟨i, b⟩) ∈ (V i).dual := by
    simp [Submodule.mem_pi, mem_cssPhase, e]
  simp only [hmem]
  split_ifs <;> simp only [hu, Complex.zero_re]

end Sigma

end Push

end CSSInput

namespace ComposableFT

/-- **A mixture agreeing with `ν` outside a bad event of weight `ε < 1`**: if a mixture of
probability laws `μ f` with weights `w f` has `μ f = ν` whenever `f` is good, and the bad `f` weigh
at most `ε < 1`, then some good `f` has positive weight, so `ν` is a probability law, and the
mixture is within `ε` of `ν` (`tvDist_mixture_le_pred`). -/
theorem tvDist_mixture_le_of_exists_good {ι α : Type*} [Fintype ι] [Fintype α] {w : ι → ℝ}
    (hw : IsProbDist w) {μ : ι → α → ℝ} (hμ : ∀ f, IsProbDist (μ f)) {ν : α → ℝ}
    (good : ι → Prop) [DecidablePred good] (hgood : ∀ f, good f → μ f = ν) {ε : ℝ}
    (hbad : ∑ f with ¬good f, w f ≤ ε) (hε : ε < 1) :
    IsProbDist ν ∧ tvDist (fun x => ∑ f, w f * μ f x) ν ≤ ε := by
  have hsplit := Finset.sum_filter_add_sum_filter_not univ good w
  rw [hw.sum_eq_one] at hsplit
  obtain ⟨f, hf, -⟩ : ∃ f ∈ univ.filter good, w f ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by linarith)
  have hν : IsProbDist ν := hgood f (Finset.mem_filter.1 hf).2 ▸ hμ f
  exact ⟨hν, (tvDist_mixture_le_pred hw.nonneg hw.sum_eq_one hμ hν (fun f => ¬good f)
    fun f hf => hgood f (not_not.1 hf)).trans hbad⟩

end ComposableFT
