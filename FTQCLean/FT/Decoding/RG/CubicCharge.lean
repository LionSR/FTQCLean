/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.RG.CubicCore
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The charge of a syndrome of the cubic code

The syndromes of the `X` errors of Haah's cubic code are the polynomials `f u + g w`, with
`f = 1 + x + y + z` and `g = 1 + x y + y z + z x`. Over the field `F₄ = F₂(ω)`, the substitution

  `x ↦ ω² + ω t`, `y ↦ ω + ω² t`, `z ↦ t`

kills `f` and `g` (`phi_f3`, `phi_g3`), so it maps every syndrome to `0`: the image of a set of
defects is a conserved charge. The order of vanishing at `t = 0` of the image of `z^e s` is `e`
plus at most the degree of `s` (`natTrailingDegree_phi_le`). Hence two sets of defects of degree
at most `D` whose charges cancel lie within distance `D` in the direction `z`, unless their charge
is `0` (`charge_eq_zero_of_far`). This is the algebraic form of the no-strings rule
(Bravyi–Haah, arXiv:1105.4159; Haah, arXiv:1101.1962) used in
`FTQCLean.FT.Decoding.RG.CubicBarrier`.

Conversely, a polynomial of charge `0` is a syndrome `f U + g V`, with `U` and `V` of total degree
at most that of the polynomial (`exists_of_phi_eq_zero`).
-/

namespace CubicCore

open Polynomial

/-- The field with four elements. -/
abbrev F4 : Type := GaloisField 2 2

theorem exists_omega : ∃ ω : F4, ω ^ 2 + ω + 1 = 0 := by
  classical
  let _ : Fintype F4 := Fintype.ofFinite F4
  have hc : Fintype.card F4 = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]
    norm_num
  obtain ⟨ω, h0, h1⟩ : ∃ ω : F4, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset F4) ⊆ {0, 1} := fun x _ => by
      by_cases hx : x = 0
      · simp [hx]
      · simp [h x hx]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, hc] at this
    have := Finset.card_le_two (a := (0 : F4)) (b := 1)
    omega
  have h4 : ω ^ 4 = ω := by
    have := FiniteField.pow_card ω
    rwa [hc] at this
  have h3 : ω ^ 3 = 1 := by
    have : ω * (ω ^ 3 - 1) = 0 := by linear_combination h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h0)
  refine ⟨ω, ?_⟩
  have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)

/-- A primitive cube root of unity in `F₄`. -/
noncomputable def ω : F4 := exists_omega.choose

theorem omega_sq : ω ^ 2 + ω + 1 = 0 := exists_omega.choose_spec

theorem two_F4 : (2 : F4) = 0 := CharTwo.two_eq_zero

theorem omega_ne_zero : ω ≠ 0 := fun h => by
  have := omega_sq
  rw [h] at this
  simp at this

/-- The images of `x`, `y`, `z`. -/
noncomputable def img : Fin 3 → F4[X] := ![C (ω ^ 2) + C ω * X, C ω + C (ω ^ 2) * X, X]

/-- The charge map `x ↦ ω² + ω t`, `y ↦ ω + ω² t`, `z ↦ t`. -/
noncomputable def phi : B →ₐ[ZMod 2] F4[X] := MvPolynomial.aeval img

theorem two_F4X : (2 : F4[X]) = 0 := CharTwo.two_eq_zero

theorem omega_sq' : (C ω) ^ 2 + C ω + 1 = (0 : F4[X]) := by
  rw [← C_pow, ← C_add, ← C_1, ← C_add, omega_sq, map_zero]

theorem phi_f3 : phi f3 = 0 := by
  simp only [phi, f3, map_add, map_one, MvPolynomial.aeval_X, img]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, C_pow]
  linear_combination (1 + X) * omega_sq'

theorem phi_g3 : phi g3 = 0 := by
  simp only [phi, g3, map_add, map_one, map_mul, MvPolynomial.aeval_X, img]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, C_pow]
  linear_combination (C ω - 1 + X * C ω * (C ω - 1) + X ^ 2 * C ω) * omega_sq' +
    (1 + X * C ω + X * C ω ^ 2) * two_F4X

/-- The charge of a syndrome is zero. -/
theorem phi_syn (u w : B) : phi (f3 * u + g3 * w) = 0 := by
  rw [map_add, map_mul, map_mul, phi_f3, phi_g3, zero_mul, zero_mul, add_zero]

theorem natDegree_img_le (i : Fin 3) : (img i).natDegree ≤ 1 := by
  fin_cases i <;> simp only [img, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  · rw [add_comm]; exact natDegree_linear_le
  · rw [add_comm]; exact natDegree_linear_le
  · exact natDegree_X_le

/-- **The degree of a charge** is at most the total degree. -/
theorem natDegree_phi_le (s : B) : (phi s).natDegree ≤ s.totalDegree := by
  rw [phi, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (natDegree_pow_le).trans ?_
  have := natDegree_img_le i
  nlinarith

/-! ### The order of a charge at `t = 0` -/

theorem coeff_zero_img_pow (i : Fin 2) (k : ℕ) : ((img i.castSucc) ^ k).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, eval_pow]
  refine pow_ne_zero _ ?_
  fin_cases i <;> simp [img, omega_ne_zero]

/-- The image of a monomial `x^a y^b z^c` is `t^c` times a polynomial with nonzero constant term. -/
theorem phi_monomial (e : Fin 3 →₀ ℕ) :
    phi (MvPolynomial.monomial e 1) =
      ((img 0) ^ e 0 * (img 1) ^ e 1) * X ^ e 2 := by
  rw [phi, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_three]
  simp [img]

theorem phi_monomial_ne (e : Fin 3 →₀ ℕ) : phi (MvPolynomial.monomial e 1) ≠ 0 := by
  rw [phi_monomial]
  refine mul_ne_zero (fun h => ?_) (pow_ne_zero _ X_ne_zero)
  have := congrArg (fun p => p.coeff 0) h
  simp only [mul_coeff_zero, coeff_zero] at this
  exact mul_ne_zero (coeff_zero_img_pow 0 (e 0)) (coeff_zero_img_pow 1 (e 1)) this

theorem natTrailingDegree_phi_monomial (e : Fin 3 →₀ ℕ) :
    (phi (MvPolynomial.monomial e 1)).natTrailingDegree = e 2 := by
  rw [phi_monomial]
  have hu : ((img 0) ^ e 0 * (img 1) ^ e 1).coeff 0 ≠ 0 := by
    rw [mul_coeff_zero]
    exact mul_ne_zero (coeff_zero_img_pow 0 (e 0)) (coeff_zero_img_pow 1 (e 1))
  have hu0 : (img 0) ^ e 0 * (img 1) ^ e 1 ≠ 0 := fun h => hu (by rw [h, coeff_zero])
  rw [natTrailingDegree_mul_X_pow hu0, natTrailingDegree_eq_zero.2 (Or.inr hu), zero_add]

/-- **Charges that cancel lie close in the direction `z`**: if `z^{e₁} s₁` and `z^{e₂} s₂` (times
monomials) have the same charge, the charge of `s₁` is nonzero and `s₂` has total degree at most
`D`, then `e₁ ≤ e₂ + D` in the direction `z`. -/
theorem le_of_phi_eq {s₁ s₂ : B} {e₁ e₂ : Fin 3 →₀ ℕ} {D : ℕ} (h₂ : s₂.totalDegree ≤ D)
    (h : phi (MvPolynomial.monomial e₁ 1 * s₁) = phi (MvPolynomial.monomial e₂ 1 * s₂))
    (hne : phi s₁ ≠ 0) : e₁ 2 ≤ e₂ 2 + D := by
  rw [map_mul, map_mul] at h
  have hl : phi (MvPolynomial.monomial e₁ 1) * phi s₁ ≠ 0 := mul_ne_zero (phi_monomial_ne e₁) hne
  have hs₂ : phi s₂ ≠ 0 := fun h0 => hl (by rw [h, h0, mul_zero])
  have := congrArg natTrailingDegree h
  rw [natTrailingDegree_mul (phi_monomial_ne e₁) hne,
    natTrailingDegree_mul (phi_monomial_ne e₂) hs₂,
    natTrailingDegree_phi_monomial, natTrailingDegree_phi_monomial] at this
  have := (natTrailingDegree_le_natDegree (phi s₂)).trans ((natDegree_phi_le s₂).trans h₂)
  omega

/-! ### Symmetry -/

theorem rename_f3 (σ : Equiv.Perm (Fin 3)) : MvPolynomial.rename σ f3 = f3 := by
  have h : ∀ τ : Equiv.Perm (Fin 3), f3 = 1 + ∑ j, MvPolynomial.X (τ j) := fun τ => by
    rw [Equiv.sum_comp τ (fun j => (MvPolynomial.X j : B))]
    simp only [Fin.sum_univ_three, f3]
    ring
  conv_lhs => rw [h 1]
  rw [map_add, map_one, map_sum]
  simp only [MvPolynomial.rename_X, Equiv.Perm.coe_one, id]
  rw [← h σ]

theorem rename_g3 (σ : Equiv.Perm (Fin 3)) : MvPolynomial.rename σ g3 = g3 := by
  have h : ∀ τ : Equiv.Perm (Fin 3), g3 = 1 + MvPolynomial.X (τ 0) * MvPolynomial.X (τ 1) +
      MvPolynomial.X (τ 1) * MvPolynomial.X (τ 2) +
      MvPolynomial.X (τ 0) * MvPolynomial.X (τ 2) := by
    intro τ
    have hτ : ∀ i j, i ≠ j → τ i ≠ τ j := fun i j h e => h (τ.injective e)
    have h01 := hτ 0 1 (by decide)
    have h02 := hτ 0 2 (by decide)
    have h12 := hτ 1 2 (by decide)
    rw [g3]
    generalize τ 0 = a, τ 1 = b, τ 2 = c at h01 h02 h12 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at h01 h02 h12 ⊢ <;> ring
  conv_lhs => rw [h 1]
  simp only [map_add, map_one, map_mul, MvPolynomial.rename_X, Equiv.Perm.coe_one, id]
  rw [← h σ]

/-- The charge in the direction `j`: the substitution with `t` in the place of the `j`-th
variable. -/
noncomputable def phiDir (j : Fin 3) : B →ₐ[ZMod 2] F4[X] :=
  phi.comp (MvPolynomial.rename (Equiv.swap 2 j))

theorem phiDir_apply (j : Fin 3) (s : B) :
    phiDir j s = phi (MvPolynomial.rename (Equiv.swap 2 j) s) := rfl

theorem phiDir_syn (j : Fin 3) (u w : B) : phiDir j (f3 * u + g3 * w) = 0 := by
  rw [phiDir_apply, map_add, map_mul, map_mul, rename_f3, rename_g3, phi_syn]

theorem rename_monomial_swap (j : Fin 3) (e : Fin 3 →₀ ℕ) :
    MvPolynomial.rename (Equiv.swap 2 j) (MvPolynomial.monomial e (1 : ZMod 2)) =
      MvPolynomial.monomial (Finsupp.mapDomain (Equiv.swap 2 j) e) 1 :=
  MvPolynomial.rename_monomial _ _ _

theorem mapDomain_swap (j : Fin 3) (e : Fin 3 →₀ ℕ) :
    Finsupp.mapDomain (Equiv.swap 2 j) e 2 = e j := by
  have := Finsupp.mapDomain_apply_of_injective (Equiv.swap 2 j).injective e j
  rwa [Equiv.swap_apply_right] at this

theorem phiDir_monomial_ne (j : Fin 3) (e : Fin 3 →₀ ℕ) :
    phiDir j (MvPolynomial.monomial e 1) ≠ 0 := by
  rw [phiDir_apply, rename_monomial_swap]
  exact phi_monomial_ne _

theorem rename_swap_swap (j : Fin 3) (s : B) :
    MvPolynomial.rename (Equiv.swap 2 j) (MvPolynomial.rename (Equiv.swap 2 j) s) = s := by
  rw [MvPolynomial.rename_rename]
  convert MvPolynomial.rename_id_apply s
  funext i
  simp

/-- **Charges that cancel lie close in every direction.** -/
theorem le_of_phiDir_eq (j : Fin 3) {s₁ s₂ : B} {e₁ e₂ : Fin 3 →₀ ℕ} {D : ℕ}
    (h₂ : s₂.totalDegree ≤ D)
    (h : phiDir j (MvPolynomial.monomial e₁ 1 * s₁) = phiDir j (MvPolynomial.monomial e₂ 1 * s₂))
    (hne : phiDir j s₁ ≠ 0) : e₁ j ≤ e₂ j + D := by
  simp only [phiDir_apply, map_mul, rename_monomial_swap] at h
  have := le_of_phi_eq ((MvPolynomial.totalDegree_rename_le _ _).trans h₂) (by
    rw [map_mul, map_mul]; exact h) hne
  rwa [mapDomain_swap, mapDomain_swap] at this

/-! ### A polynomial of charge zero is a syndrome -/

theorem totalDegree_aeval_le {σ τ : Type*} (g : σ → MvPolynomial τ (ZMod 2))
    (hg : ∀ i, (g i).totalDegree ≤ 1) (s : MvPolynomial σ (ZMod 2)) :
    (MvPolynomial.aeval g s).totalDegree ≤ s.totalDegree := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have := hg i
  nlinarith

/-- The substitution `x ↦ 1 + y + z` in two variables. -/
noncomputable def gA : Fin 3 → A :=
  ![1 + MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0, MvPolynomial.X 1]

/-- The substitution `x ↦ 1 + y + z`. -/
noncomputable def gB : Fin 3 → B :=
  ![1 + MvPolynomial.X 1 + MvPolynomial.X 2, MvPolynomial.X 1, MvPolynomial.X 2]

theorem f3_dvd_sub (s : B) : f3 ∣ s - MvPolynomial.aeval gB s := by
  induction s using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    rw [show p * MvPolynomial.X i - MvPolynomial.aeval gB p * gB i =
      (p - MvPolynomial.aeval gB p) * MvPolynomial.X i +
        MvPolynomial.aeval gB p * (MvPolynomial.X i - gB i) by ring]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    fin_cases i
    · refine ⟨1, ?_⟩
      simp only [gB, f3, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linear_combination (-1 - MvPolynomial.X 1 - MvPolynomial.X 2 : B) * (CharTwo.two_eq_zero : (2
          : B) = 0)
    · simp [gB]
    · simp [gB]

theorem rename_aeval_gA (s : B) :
    MvPolynomial.rename Fin.succ (MvPolynomial.aeval gA s) = MvPolynomial.aeval gB s := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i <;> simp [gA, gB, MvPolynomial.rename_X]

theorem img_one : img 1 = C ω + C (ω ^ 2) * X := rfl

/-- The charge map on polynomials in `y, z`. -/
noncomputable def psi : A →ₐ[ZMod 2] F4[X] := MvPolynomial.aeval ![img 1, img 2]

theorem phi_rename_succ (p : A) : phi (MvPolynomial.rename Fin.succ p) = psi p := by
  rw [phi, psi, MvPolynomial.aeval_rename]
  congr 1

/-- `g` with `x = 1 + y + z`: `(1 + y + z)(y + z) + 1 + y z`. -/
noncomputable def hA : A := pa * pb + pc

theorem rename_hA :
    MvPolynomial.rename Fin.succ hA = g3 + f3 * (MvPolynomial.X 1 + MvPolynomial.X 2) := by
  simp only [hA, pa, pb, pc, map_add, map_mul, map_one, MvPolynomial.rename_X, g3, f3]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  linear_combination (-(MvPolynomial.X 0 * MvPolynomial.X 1) -
    MvPolynomial.X 0 * MvPolynomial.X 2 : B) * (CharTwo.two_eq_zero : (2 : B) = 0)

theorem psi_hA : psi hA = 0 := by
  rw [← phi_rename_succ, rename_hA, map_add, map_mul, phi_f3, phi_g3, zero_mul, add_zero]

/-- The polynomials in one variable. -/
abbrev A1 : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- Peeling off `y`. -/
noncomputable abbrev Φ : A ≃ₐ[ZMod 2] Polynomial A1 := MvPolynomial.finSuccEquiv (ZMod 2) 1

/-- `1 + z ↦ t`. -/
noncomputable def ι1 : A1 →ₐ[ZMod 2] F4[X] := MvPolynomial.aeval fun _ => X

theorem ι1_injective : Function.Injective ι1 := by
  have h : Transcendental (ZMod 2) (X : F4[X]) := fun ha =>
    Polynomial.transcendental_X F4 (ha.tower_top F4)
  exact (algebraicIndependent_unique_type_iff (ι := Fin 1)).2 h

/-- The charge map after peeling off `y`. -/
noncomputable def psi' : Polynomial A1 →+* F4[X] := Polynomial.eval₂RingHom ι1.toRingHom (img 1)

theorem psi'_Φ (p : A) : psi' (Φ p) = psi p := by
  have : psi'.comp (Φ : A →+* Polynomial A1) = psi.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · change psi' (Φ (MvPolynomial.C r)) = psi (MvPolynomial.C r)
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes,
        Polynomial.algebraMap_apply]
      simp [psi']
    · fin_cases i
      · simp [psi', psi, MvPolynomial.finSuccEquiv_X_zero]
      · have e : (MvPolynomial.X 1 : A) = MvPolynomial.X (0 : Fin 1).succ := rfl
        simp [psi', psi, e, MvPolynomial.finSuccEquiv_X_succ, ι1, img]
  exact congrArg (fun F => F p) this

theorem frob_ι1 (c : A1) : Polynomial.map (frobenius F4 2) (ι1 c) = ι1 c := by
  have : (Polynomial.mapRingHom (frobenius F4 2)).comp ι1.toRingHom = ι1.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ι1,
        MvPolynomial.aeval_C, Polynomial.coe_mapRingHom]
      rw [Polynomial.algebraMap_apply, Polynomial.map_C]
      congr 1
      exact congrArg (fun F => F r) (RingHom.ext_zmod ((frobenius F4 2).comp (algebraMap _ _))
        (algebraMap (ZMod 2) F4))
    · simp [ι1]
  exact congrArg (fun F => F c) this

theorem omega_cube : ω ^ 3 = 1 := by linear_combination (ω - 1) * omega_sq

theorem omega_ne_sq : ω - ω ^ 2 ≠ 0 := by
  intro h
  have h1 : ω = 1 := by
    have : ω * (1 - ω) = 0 := by linear_combination h
    have := (mul_eq_zero.1 this).resolve_left omega_ne_zero
    linear_combination -this
  have := omega_sq
  rw [h1] at this
  have h3 : (3 : F4) = 0 := by linear_combination this
  have : (1 : F4) = 0 := by linear_combination h3 - two_F4
  exact one_ne_zero this

/-- **Separation of the parts in `F₂` and `ω F₂`.** -/
theorem eq_zero_of_ι1 {c₀ c₁ : A1} (h : ι1 c₁ * img 1 + ι1 c₀ = 0) : c₀ = 0 ∧ c₁ = 0 := by
  have h' := congrArg (Polynomial.map (frobenius F4 2)) h
  rw [Polynomial.map_add, Polynomial.map_mul, frob_ι1, frob_ι1, Polynomial.map_zero] at h'
  have himg : Polynomial.map (frobenius F4 2) (img 1) = C (ω ^ 2) + C ω * X := by
    rw [img_one]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      frobenius_def]
    congr 2
    rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_succ, omega_cube, one_mul]
  rw [himg] at h'
  have hd : ι1 c₁ * (C (ω - ω ^ 2) * (1 - X)) = 0 := by
    have : ι1 c₁ * img 1 - ι1 c₁ * (C (ω ^ 2) + C ω * X) = 0 := by
      rw [sub_eq_zero]; linear_combination h - h'
    rw [← this, img_one, C_sub]
    ring
  have hne : C (ω - ω ^ 2) * (1 - X) ≠ (0 : F4[X]) := mul_ne_zero (C_ne_zero.2 omega_ne_sq)
    (fun h0 => by have := congrArg (fun p => p.coeff 0) h0; simp at this)
  have h1 : ι1 c₁ = 0 := (mul_eq_zero.1 hd).resolve_right hne
  rw [h1, zero_mul, zero_add] at h
  exact ⟨ι1_injective (by rw [h, map_zero]), ι1_injective (by rw [h1, map_zero])⟩

theorem two_A1X : (2 : Polynomial A1) = 0 := CharTwo.two_eq_zero

/-- `g` with `x = 1 + y + z` is monic of degree `2` in `y`. -/
theorem Φ_hA : Φ hA = X ^ 2 + (C (1 + MvPolynomial.X 0) * X +
    C (1 + MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2)) := by
  have e : (MvPolynomial.X 1 : A) = MvPolynomial.X (0 : Fin 1).succ := rfl
  simp only [hA, pa, pb, pc, map_add, map_mul, map_one, e, MvPolynomial.finSuccEquiv_X_zero,
    MvPolynomial.finSuccEquiv_X_succ, C_pow]
  linear_combination (X * C (MvPolynomial.X 0) : Polynomial A1) * two_A1X

theorem Φ_hA_monic : (Φ hA).Monic := by
  rw [Φ_hA]
  exact monic_X_pow_add (degree_linear_le.trans_lt (by norm_num))

theorem Φ_hA_natDegree : (Φ hA).natDegree = 2 := by
  rw [Φ_hA, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_linear_le.trans_lt (by norm_num)

theorem hA_ne : hA ≠ 0 := pq_ne

/-- `g + f (y + z)`, the polynomial `g` with `x` replaced by `1 + y + z`. -/
theorem totalDegree_rename_hA : 1 ≤ (MvPolynomial.rename Fin.succ hA : B).totalDegree := by
  by_contra h
  push Not at h
  have h0 : (MvPolynomial.rename Fin.succ hA : B).totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
  have hφ := congrArg phi h0
  rw [phi_rename_succ, psi_hA, phi, MvPolynomial.aeval_C] at hφ
  have hc : (MvPolynomial.rename Fin.succ hA : B).coeff 0 = 0 :=
    (algebraMap (ZMod 2) F4[X]).injective (hφ.symm.trans (map_zero _).symm)
  rw [hc, map_zero] at h0
  exact hA_ne (MvPolynomial.rename_injective _ (Fin.succ_injective _) (by rw [h0, map_zero]))

theorem f3_ne : f3 ≠ 0 := fun h => by
  have := f3_coeff 0
  rw [h] at this
  simp at this

/-- **A polynomial of charge zero is a syndrome** `f U + g V`, with `U` and `V` of total degree at
most its own. -/
theorem exists_of_phi_eq_zero {s : B} (hs : phi s = 0) :
    ∃ U V : B, s = f3 * U + g3 * V ∧ U.totalDegree ≤ s.totalDegree ∧
      V.totalDegree ≤ s.totalDegree := by
  set ra := MvPolynomial.aeval gA s with hra_def
  set r := MvPolynomial.aeval gB s with hr_def
  have hr : MvPolynomial.rename Fin.succ ra = r := rename_aeval_gA s
  obtain ⟨U₀, hU₀⟩ := f3_dvd_sub s
  replace hU₀ : s - r = f3 * U₀ := hU₀
  have hphir : phi r = 0 := by
    have := congrArg phi hU₀
    rw [map_sub, hs, zero_sub, map_mul, phi_f3, zero_mul, neg_eq_zero] at this
    exact this
  have hpsi : psi ra = 0 := by rw [← phi_rename_succ, hr, hphir]
  -- the division by `g` in the variable `y`
  have hmon := Φ_hA_monic
  have hdm := modByMonic_add_div (Φ ra) (Φ hA)
  have hrem1 : (Φ ra %ₘ Φ hA).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt (Φ ra) hmon (by
      intro h; have := Φ_hA_natDegree; rw [h, natDegree_one] at this; omega)
    rw [Φ_hA_natDegree] at this
    omega
  have hrem := eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le hrem1)
  have hpsirem : psi' (Φ ra %ₘ Φ hA) = 0 := by
    have h1 := psi'_Φ ra
    rw [hpsi, ← hdm, map_add, map_mul, psi'_Φ hA, psi_hA, zero_mul, add_zero] at h1
    exact h1
  rw [hrem] at hpsirem
  simp only [psi', coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hpsirem
  obtain ⟨hc0, hc1⟩ := eq_zero_of_ι1 hpsirem
  have hremz : Φ ra %ₘ Φ hA = 0 := by rw [hrem, hc0, hc1]; simp
  have hra : ra = hA * Φ.symm (Φ ra /ₘ Φ hA) :=
    Φ.injective (by
      rw [map_mul, AlgEquiv.apply_symm_apply]
      conv_lhs => rw [← hdm]
      rw [hremz, zero_add])
  set V : B := MvPolynomial.rename Fin.succ (Φ.symm (Φ ra /ₘ Φ hA)) with hV
  have hrV : r = MvPolynomial.rename Fin.succ hA * V := by rw [← hr, hra, map_mul]
  have hdegr : r.totalDegree ≤ s.totalDegree := totalDegree_aeval_le gB (fun i => by
    fin_cases i
    · simp only [gB, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      refine (MvPolynomial.totalDegree_add _ _).trans
        (max_le ((MvPolynomial.totalDegree_add _ _).trans
          (max_le (by simp) (MvPolynomial.totalDegree_X _).le)) (MvPolynomial.totalDegree_X _).le)
    · exact (MvPolynomial.totalDegree_X _).le
    · exact (MvPolynomial.totalDegree_X _).le) s
  have hdegV : V.totalDegree + 1 ≤ s.totalDegree ∨ V = 0 := by
    by_cases hV0 : V = 0
    · exact Or.inr hV0
    · left
      have hne : (MvPolynomial.rename Fin.succ hA : B) ≠ 0 := fun h => by
        have := totalDegree_rename_hA; rw [h] at this; simp at this
      have := MvPolynomial.totalDegree_mul_of_isDomain hne hV0
      rw [← hrV] at this
      have := totalDegree_rename_hA
      omega
  have hdegV' : V.totalDegree + 1 ≤ s.totalDegree + 1 := by
    rcases hdegV with h | h
    · omega
    · rw [h]; simp
  have hdegU₀ : U₀.totalDegree ≤ s.totalDegree := by
    by_cases hU0 : U₀ = 0
    · rw [hU0]; simp
    · have := MvPolynomial.totalDegree_mul_of_isDomain f3_ne hU0
      rw [← hU₀] at this
      have := (MvPolynomial.totalDegree_sub s r).trans (max_le le_rfl hdegr)
      omega
  refine ⟨U₀ + (MvPolynomial.X 1 + MvPolynomial.X 2) * V, V, ?_, ?_, by omega⟩
  · rw [rename_hA] at hrV
    linear_combination hU₀ + hrV
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le hdegU₀ ?_)
    by_cases hV0 : V = 0
    · rw [hV0, mul_zero]; simp
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h12 : (MvPolynomial.X 1 + MvPolynomial.X 2 : B).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_add _ _).trans
          (max_le ((MvPolynomial.totalDegree_X _).le) ((MvPolynomial.totalDegree_X _).le))
      rcases hdegV with h | h
      · omega
      · exact absurd h hV0

end CubicCore
