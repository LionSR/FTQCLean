/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.Qudit
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Coprime Chinese-Remainder tensor decomposition of Heisenberg–Weyl qudit Pauli groups

When `d₁` and `d₂` are coprime (`Nat.Coprime d₁ d₂`), the Chinese Remainder Theorem identifies
`ZMod (d₁ * d₂) ≃+* ZMod d₁ × ZMod d₂`. This induces:

1. **Pure group isomorphism** (`QuditPauli.coprimeEquiv`):
   `QuditPauli (d₁ * d₂) ι ≃* QuditPauli d₁ ι × QuditPauli d₂ ι`,
   splitting `X`, `Z`, and phase components independently modulo `d₁` and `d₂`.
2. **Matrix-preserving twisted CRT isomorphism** (`QuditPauli.crtMatrixEquiv`):
   scaling the `Z` and phase components on the `d₁` factor by `(d₂ : ZMod d₁)⁻¹` and on the
   `d₂` factor by `(d₁ : ZMod d₂)⁻¹` yields a group isomorphism
   `QuditPauli (d₁ * d₂) ι ≃* QuditPauli d₁ ι × QuditPauli d₂ ι` such that under the
   configuration-basis permutation `φ : (ι → ZMod (d₁ * d₂)) ≃ (ι → ZMod d₁) × (ι → ZMod d₂)`,
   `(toMatrix P).reindex φ φ = toMatrix (crtMatrixEquiv h P).1 ⊗ₖ toMatrix (crtMatrixEquiv h P).2`
   (`QuditPauli.toMatrix_reindex_crtEquiv`).

Together with `FTQCLean.Pauli.NiceErrorBasisProd` (which shows the Heisenberg–Weyl and
prime-power tensor bases have different index-group exponents when `q` is not squarefree), this
completes the structural comparison of the two approaches to composite-dimension qudits in
Gottesman, Section 8.1.3 (p. 130): coprime factors split literally as tensor products up to a
configuration-basis permutation and `Z`-exponent rescaling.

## Main definitions

* `QuditPauli.scaleZEquiv`: group automorphism of `QuditPauli d ι` scaling `Z` and phase by a
  unit `u : (ZMod d)ˣ`.
* `QuditPauli.coprimeEquiv`: `QuditPauli (d₁ * d₂) ι ≃* QuditPauli d₁ ι × QuditPauli d₂ ι`.
* `QuditPauli.crtBasisEquiv`: basis bijection
  `(ι → ZMod (d₁ * d₂)) ≃ (ι → ZMod d₁) × (ι → ZMod d₂)`.
* `QuditPauli.crtMatrixEquiv`: twisted CRT group isomorphism matching Kronecker products of
  matrices.

## Main statements

* `QuditPauli.phaseChar_mul_eq_crt`:
  `ω_{d₁ d₂}^a = ω_{d₁}^{u₁⁻¹ a₁} · ω_{d₂}^{u₂⁻¹ a₂}` where `u₁ = d₂ mod d₁`, `u₂ = d₁ mod d₂`.
* `QuditPauli.toMatrix_reindex_crtEquiv`: exact Kronecker-product matrix identity under
  `crtBasisEquiv`.
-/

open Matrix
open scoped Kronecker

namespace QuditPauli

variable {d d₁ d₂ : ℕ} {ι : Type*} [Fintype ι]

/-! ### Scaling `Z` and phase by a unit of `ZMod d` -/

/-- Scaling the `Z`-vector and phase of a qudit Pauli operator by a unit `u : (ZMod d)ˣ` while
leaving `X` unchanged is an automorphism of `QuditPauli d ι`. -/
def scaleZEquiv (u : (ZMod d)ˣ) : QuditPauli d ι ≃* QuditPauli d ι where
  toFun P := ⟨P.x, fun i => (u : ZMod d) * P.z i, (u : ZMod d) * P.phase⟩
  invFun P := ⟨P.x, fun i => ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * P.z i,
    ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * P.phase⟩
  left_inv P := by
    ext1
    · rfl
    · ext i; simp [← mul_assoc]
    · simp [← mul_assoc]
  right_inv P := by
    ext1
    · rfl
    · ext i; simp [← mul_assoc]
    · simp [← mul_assoc]
  map_mul' P Q := by
    ext1
    · rfl
    · ext i; simp [mul_add]
    · simp only [GenPauli.mul_phase, AddMonoidHom.id_apply, dotProduct, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

@[simp] theorem scaleZEquiv_x (u : (ZMod d)ˣ) (P : QuditPauli d ι) :
    (scaleZEquiv u P).x = P.x := rfl

@[simp] theorem scaleZEquiv_z (u : (ZMod d)ˣ) (P : QuditPauli d ι) (i : ι) :
    (scaleZEquiv u P).z i = (u : ZMod d) * P.z i := rfl

@[simp] theorem scaleZEquiv_phase (u : (ZMod d)ˣ) (P : QuditPauli d ι) :
    (scaleZEquiv u P).phase = (u : ZMod d) * P.phase := rfl

/-! ### Group isomorphism `QuditPauli (d₁ * d₂) ι ≃* QuditPauli d₁ ι × QuditPauli d₂ ι` -/

/-- **Chinese Remainder group isomorphism** for Heisenberg–Weyl qudit Pauli groups of coprime
dimensions `d₁`, `d₂`: `QuditPauli (d₁ * d₂) ι ≃* QuditPauli d₁ ι × QuditPauli d₂ ι`. -/
def coprimeEquiv (h : Nat.Coprime d₁ d₂) :
    QuditPauli (d₁ * d₂) ι ≃* QuditPauli d₁ ι × QuditPauli d₂ ι :=
  let e := ZMod.chineseRemainder h
  { toFun := fun P =>
      (⟨fun i => (e (P.x i)).1, fun i => (e (P.z i)).1, (e P.phase).1⟩,
       ⟨fun i => (e (P.x i)).2, fun i => (e (P.z i)).2, (e P.phase).2⟩)
    invFun := fun PQ =>
      ⟨fun i => e.symm (PQ.1.x i, PQ.2.x i),
       fun i => e.symm (PQ.1.z i, PQ.2.z i),
       e.symm (PQ.1.phase, PQ.2.phase)⟩
    left_inv := fun P => by
      ext1
      · ext i; exact e.symm_apply_apply (P.x i)
      · ext i; exact e.symm_apply_apply (P.z i)
      · exact e.symm_apply_apply P.phase
    right_inv := fun PQ => by
      ext1 <;> ext1
      · ext i; exact congrArg Prod.fst (e.apply_symm_apply (PQ.1.x i, PQ.2.x i))
      · ext i; exact congrArg Prod.fst (e.apply_symm_apply (PQ.1.z i, PQ.2.z i))
      · exact congrArg Prod.fst (e.apply_symm_apply (PQ.1.phase, PQ.2.phase))
      · ext i; exact congrArg Prod.snd (e.apply_symm_apply (PQ.1.x i, PQ.2.x i))
      · ext i; exact congrArg Prod.snd (e.apply_symm_apply (PQ.1.z i, PQ.2.z i))
      · exact congrArg Prod.snd (e.apply_symm_apply (PQ.1.phase, PQ.2.phase))
    map_mul' := fun P Q => by
      have hdot : ∀ (u v : ι → ZMod (d₁ * d₂)),
          e (u ⬝ᵥ v) = ((fun i => (e (u i)).1) ⬝ᵥ (fun i => (e (v i)).1),
                        (fun i => (e (u i)).2) ⬝ᵥ (fun i => (e (v i)).2)) := by
        intro u v
        simp only [dotProduct, map_sum, map_mul, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum,
          Prod.fst_mul, Prod.snd_mul, and_self]
      ext1 <;> ext1
      · ext i; exact congrArg Prod.fst (map_add e (P.x i) (Q.x i))
      · ext i; exact congrArg Prod.fst (map_add e (P.z i) (Q.z i))
      · simp only [Prod.fst_mul, GenPauli.mul_phase, AddMonoidHom.id_apply, map_add, hdot,
          Prod.fst_add]
      · ext i; exact congrArg Prod.snd (map_add e (P.x i) (Q.x i))
      · ext i; exact congrArg Prod.snd (map_add e (P.z i) (Q.z i))
      · simp only [Prod.snd_mul, GenPauli.mul_phase, AddMonoidHom.id_apply, map_add, hdot,
          Prod.snd_add] }

/-- The CRT bijection between configurations `(ι → ZMod (d₁ * d₂))` and pairs of configurations
`(ι → ZMod d₁) × (ι → ZMod d₂)`. -/
def crtBasisEquiv (h : Nat.Coprime d₁ d₂) :
    (ι → ZMod (d₁ * d₂)) ≃ (ι → ZMod d₁) × (ι → ZMod d₂) :=
  (Equiv.piCongrRight fun _ => (ZMod.chineseRemainder h).toEquiv).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

/-- The **twisted CRT isomorphism** matching Kronecker products of Heisenberg–Weyl matrices:
`coprimeEquiv h` followed by scaling `Z` and phase by `(d₂ : ZMod d₁)⁻¹` on the first factor and
`(d₁ : ZMod d₂)⁻¹` on the second factor. -/
def crtMatrixEquiv (h : Nat.Coprime d₁ d₂) :
    QuditPauli (d₁ * d₂) ι ≃* QuditPauli d₁ ι × QuditPauli d₂ ι :=
  (coprimeEquiv h).trans
    (MulEquiv.prodCongr
      (scaleZEquiv (ZMod.unitOfCoprime d₂ h.symm)⁻¹)
      (scaleZEquiv (ZMod.unitOfCoprime d₁ h)⁻¹))

@[simp] theorem crtMatrixEquiv_fst_x (h : Nat.Coprime d₁ d₂) (P : QuditPauli (d₁ * d₂) ι) (i : ι) :
    (crtMatrixEquiv h P).1.x i = (ZMod.chineseRemainder h (P.x i)).1 := rfl

@[simp] theorem crtMatrixEquiv_snd_x (h : Nat.Coprime d₁ d₂) (P : QuditPauli (d₁ * d₂) ι) (i : ι) :
    (crtMatrixEquiv h P).2.x i = (ZMod.chineseRemainder h (P.x i)).2 := rfl

@[simp] theorem crtMatrixEquiv_fst_z (h : Nat.Coprime d₁ d₂) (P : QuditPauli (d₁ * d₂) ι) (i : ι) :
    (crtMatrixEquiv h P).1.z i =
      (((ZMod.unitOfCoprime d₂ h.symm)⁻¹ : (ZMod d₁)ˣ) : ZMod d₁) *
        (ZMod.chineseRemainder h (P.z i)).1 := rfl

@[simp] theorem crtMatrixEquiv_snd_z (h : Nat.Coprime d₁ d₂) (P : QuditPauli (d₁ * d₂) ι) (i : ι) :
    (crtMatrixEquiv h P).2.z i =
      (((ZMod.unitOfCoprime d₁ h)⁻¹ : (ZMod d₂)ˣ) : ZMod d₂) *
        (ZMod.chineseRemainder h (P.z i)).2 := rfl

@[simp] theorem crtMatrixEquiv_fst_phase (h : Nat.Coprime d₁ d₂) (P : QuditPauli (d₁ * d₂) ι) :
    (crtMatrixEquiv h P).1.phase =
      (((ZMod.unitOfCoprime d₂ h.symm)⁻¹ : (ZMod d₁)ˣ) : ZMod d₁) *
        (ZMod.chineseRemainder h P.phase).1 := rfl

@[simp] theorem crtMatrixEquiv_snd_phase (h : Nat.Coprime d₁ d₂) (P : QuditPauli (d₁ * d₂) ι) :
    (crtMatrixEquiv h P).2.phase =
      (((ZMod.unitOfCoprime d₁ h)⁻¹ : (ZMod d₂)ˣ) : ZMod d₂) *
        (ZMod.chineseRemainder h P.phase).2 := rfl

/-! ### Phase-character splitting and Kronecker-product matrix identity -/

section MatrixCRT

variable [NeZero d₁] [NeZero d₂]

/-- Splitting `ω_{d₁ d₂}^a` into `ω_{d₁}^{u₁⁻¹ a₁} · ω_{d₂}^{u₂⁻¹ a₂}` where
`u₁ = (d₂ : ZMod d₁)` and `u₂ = (d₁ : ZMod d₂)` are invertible by `Nat.Coprime d₁ d₂`. -/
theorem phaseChar_mul_eq_crt (h : Nat.Coprime d₁ d₂) (a : ZMod (d₁ * d₂)) :
    phaseChar (d₁ * d₂) a =
      phaseChar d₁ (((ZMod.unitOfCoprime d₂ h.symm)⁻¹ : (ZMod d₁)ˣ) *
          (ZMod.chineseRemainder h a).1) *
      phaseChar d₂ (((ZMod.unitOfCoprime d₁ h)⁻¹ : (ZMod d₂)ˣ) *
          (ZMod.chineseRemainder h a).2) := by
  let u₁ : (ZMod d₁)ˣ := ZMod.unitOfCoprime d₂ h.symm
  let u₂ : (ZMod d₂)ˣ := ZMod.unitOfCoprime d₁ h
  let m₁ : ℕ := ((u₁⁻¹ : (ZMod d₁)ˣ) : ZMod d₁).val
  let m₂ : ℕ := ((u₂⁻¹ : (ZMod d₂)ˣ) : ZMod d₂).val
  have hm₁ : (m₁ : ZMod d₁) = ((u₁⁻¹ : (ZMod d₁)ˣ) : ZMod d₁) := ZMod.natCast_zmod_val _
  have hm₂ : (m₂ : ZMod d₂) = ((u₂⁻¹ : (ZMod d₂)ˣ) : ZMod d₂) := ZMod.natCast_zmod_val _
  have h1_crt : ((m₁ * d₂ + m₂ * d₁ : ℕ) : ZMod (d₁ * d₂)) = 1 := by
    apply (ZMod.chineseRemainder h).injective
    rw [map_natCast, map_one]
    ext
    · change ((m₁ * d₂ + m₂ * d₁ : ℕ) : ZMod d₁) = 1
      push_cast
      rw [hm₁, ZMod.natCast_self, mul_zero, add_zero]
      exact Units.inv_mul u₁
    · change ((m₁ * d₂ + m₂ * d₁ : ℕ) : ZMod d₂) = 1
      push_cast
      rw [hm₂, ZMod.natCast_self, mul_zero, zero_add]
      exact Units.inv_mul u₂
  have hd₁ : (d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d₁)
  have hd₂ : (d₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d₂)
  have hmul_right : ∀ n : ℕ,
      phaseChar (d₁ * d₂) ((n * d₂ : ℕ) : ZMod (d₁ * d₂)) = phaseChar d₁ (n : ZMod d₁) := by
    intro n
    rw [phaseChar, phaseChar, ← Int.cast_natCast (n * d₂), ← Int.cast_natCast n,
      ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1; push_cast; field_simp [hd₁, hd₂]
  have hmul_left : ∀ n : ℕ,
      phaseChar (d₁ * d₂) ((n * d₁ : ℕ) : ZMod (d₁ * d₂)) = phaseChar d₂ (n : ZMod d₂) := by
    intro n
    rw [phaseChar, phaseChar, ← Int.cast_natCast (n * d₁), ← Int.cast_natCast n,
      ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1; push_cast; field_simp [hd₁, hd₂]
  set k : ℕ := a.val
  have hka : (k : ZMod (d₁ * d₂)) = a := ZMod.natCast_zmod_val a
  rw [← hka]
  have ha : (k : ZMod (d₁ * d₂)) = ((k * m₁ * d₂ : ℕ) : ZMod (d₁ * d₂)) +
      ((k * m₂ * d₁ : ℕ) : ZMod (d₁ * d₂)) := by
    have hk := congrArg (fun x : ZMod (d₁ * d₂) => (k : ZMod (d₁ * d₂)) * x) h1_crt
    rw [mul_one] at hk
    rw [← hk]
    push_cast; ring
  have hk1 : (ZMod.chineseRemainder h (k : ZMod (d₁ * d₂))).1 = (k : ZMod d₁) := by
    rw [map_natCast]; rfl
  have hk2 : (ZMod.chineseRemainder h (k : ZMod (d₁ * d₂))).2 = (k : ZMod d₂) := by
    rw [map_natCast]; rfl
  conv_lhs => rw [ha]
  rw [AddChar.map_add_eq_mul, hmul_right (k * m₁), hmul_left (k * m₂), hk1, hk2]
  push_cast
  rw [hm₁, hm₂, mul_comm (k : ZMod d₁), mul_comm (k : ZMod d₂)]

/-- **Exact Kronecker-product matrix equivalence for coprime qudit dimensions**:
under the configuration-basis permutation `crtBasisEquiv h`, the Heisenberg–Weyl matrix of
`P : QuditPauli (d₁ * d₂) ι` is literally the Kronecker product of the matrices of the two
components of `crtMatrixEquiv h P`. -/
theorem toMatrix_reindex_crtEquiv [DecidableEq ι] (h : Nat.Coprime d₁ d₂)
    (P : QuditPauli (d₁ * d₂) ι) :
    (toMatrix P).reindex (crtBasisEquiv h) (crtBasisEquiv h) =
      toMatrix (crtMatrixEquiv h P).1 ⊗ₖ toMatrix (crtMatrixEquiv h P).2 := by
  ext ⟨t₁, t₂⟩ ⟨s₁, s₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    toMatrix_apply]
  set e := ZMod.chineseRemainder h
  have hts : (crtBasisEquiv h).symm (t₁, t₂) = (crtBasisEquiv h).symm (s₁, s₂) + P.x ↔
      t₁ = s₁ + (crtMatrixEquiv h P).1.x ∧ t₂ = s₂ + (crtMatrixEquiv h P).2.x := by
    rw [← (crtBasisEquiv h).apply_eq_iff_eq, Equiv.apply_symm_apply]
    constructor
    · intro heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      constructor
      · ext i
        have hi := congrFun h1 i
        simpa [crtBasisEquiv, e, map_add] using hi
      · ext i
        have hi := congrFun h2 i
        simpa [crtBasisEquiv, e, map_add] using hi
    · rintro ⟨ht₁, ht₂⟩
      ext i
      · have hi := congrFun ht₁ i
        simpa [crtBasisEquiv, e, map_add] using hi
      · have hi := congrFun ht₂ i
        simpa [crtBasisEquiv, e, map_add] using hi
  by_cases hcond : (crtBasisEquiv h).symm (t₁, t₂) = (crtBasisEquiv h).symm (s₁, s₂) + P.x
  · obtain ⟨h1, h2⟩ := hts.1 hcond
    rw [ite_eq_left hcond, ite_eq_left h1, ite_eq_left h2]
    rw [phaseChar_mul_eq_crt h P.phase, phaseChar_mul_eq_crt h (P.z ⬝ᵥ _)]
    have hdot1 : (((ZMod.unitOfCoprime d₂ h.symm)⁻¹ : (ZMod d₁)ˣ) : ZMod d₁) *
        (e (P.z ⬝ᵥ (crtBasisEquiv h).symm (s₁, s₂))).1 = (crtMatrixEquiv h P).1.z ⬝ᵥ s₁ := by
      simp only [dotProduct, map_sum, map_mul, Prod.fst_sum, Prod.fst_mul, Finset.mul_sum,
        crtMatrixEquiv_fst_z]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : (e ((crtBasisEquiv h).symm (s₁, s₂) i)).1 = s₁ i :=
        congrArg Prod.fst (e.apply_symm_apply (s₁ i, s₂ i))
      rw [hs, mul_assoc]
    have hdot2 : (((ZMod.unitOfCoprime d₁ h)⁻¹ : (ZMod d₂)ˣ) : ZMod d₂) *
        (e (P.z ⬝ᵥ (crtBasisEquiv h).symm (s₁, s₂))).2 = (crtMatrixEquiv h P).2.z ⬝ᵥ s₂ := by
      simp only [dotProduct, map_sum, map_mul, Prod.snd_sum, Prod.snd_mul, Finset.mul_sum,
        crtMatrixEquiv_snd_z]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : (e ((crtBasisEquiv h).symm (s₁, s₂) i)).2 = s₂ i :=
        congrArg Prod.snd (e.apply_symm_apply (s₁ i, s₂ i))
      rw [hs, mul_assoc]
    rw [hdot1, hdot2, ← crtMatrixEquiv_fst_phase h P, ← crtMatrixEquiv_snd_phase h P]
    ring
  · rw [ite_eq_right hcond]
    have hnot : ¬ (t₁ = s₁ + (crtMatrixEquiv h P).1.x ∧ t₂ = s₂ + (crtMatrixEquiv h P).2.x) :=
      fun hp => hcond (hts.2 hp)
    by_cases h1 : t₁ = s₁ + (crtMatrixEquiv h P).1.x
    · rw [ite_eq_left h1, ite_eq_right (fun h2 => hnot ⟨h1, h2⟩), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

end MatrixCRT

end QuditPauli
