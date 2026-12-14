/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery
import FTQCLean.Quantum.DecoherenceFree

/-!
# Operator quantum error correction

In *operator quantum error correction* (Kribs–Laflamme–Poulin) the code space `C` carries a
tensor product structure `C = A ⊗ B`: the logical information lives in the factor `A`, and the
*gauge* factor `B` is allowed to be disturbed arbitrarily. With an isometric encoder
`U : ℂ^{a × b} → ℂ^n` whose range is `C`, the **operator quantum error-correction condition**
for a set `𝓔` of errors is

`Uᴴ Eᴴ F U = 1_A ⊗ g_{EF}` for all `E, F ∈ 𝓔`,

(in projector form `P Eᴴ F P = 1_A ⊗ g_{EF}` on `C`): the error products act on the code as the
identity on `A`, tensored with an arbitrary operator `g_{EF}` on `B`. For `b` a point this is
the Knill–Laflamme condition `Uᴴ Eᴴ F U = c_{EF} 1` (`QCode.corrects_range_iff`).

This file proves that the condition characterizes the correctability of the subsystem `A`:

* operationally, for single errors: a channel `D` into the logical system *decodes the
  subsystem* (`SubsystemDecodes`) when it maps every corrupted product state
  `E U (ψ ⊗ φ)` to a multiple of `ψ`, whatever the gauge state `φ`;
  `isSubsystemQECC_iff_oqec` proves that such a `D` exists iff the condition holds;
* for channels (Kribs–Laflamme–Poulin–Lesosky): a quantum channel `N` is *correctable on `A`*
  when some channel `D` satisfies `D (N (U X Uᴴ)) = tr_B X` for every operator `X` on `A ⊗ B`;
  `exists_recovery_iff_oqec` proves that this holds iff the Kraus operators of `N` satisfy the
  condition. On product states this is `D (N (U (ρ ⊗ σ) Uᴴ)) = tr(σ) ρ`.

The proof reduces to the subspace theory of `FTQCLean.Quantum.Channel.Recovery`: the gauge
slices `ψ ↦ ψ ⊗ |k⟩` are isometric encoders of `A`, and the subsystem condition for `U` is the
Knill–Laflamme condition for the slice `U (· ⊗ |k₀⟩)` against the enlarged error set
`E U (· ⊗ |k⟩⟨k₀|) Uᴴ` (the errors followed by an arbitrary gauge move).

The connection with noiseless subsystems (`FTQCLean.Quantum.DecoherenceFree`): the condition
says that every `Uᴴ Eᴴ F U` commutes with all `A ⊗ 1`
(`oqecCondition_iff_commute`, by `DecoherenceFree.commute_kronecker_one_iff`).

## Main definitions

* `OperatorQEC.tensorVec ψ φ`: the product vector `ψ ⊗ φ` of `ℂ^a ⊗ ℂ^b`.
* `OperatorQEC.gaugeSlice a φ`: the operator `ψ ↦ ψ ⊗ φ` from `ℂ^a` to `ℂ^a ⊗ ℂ^b`.
* `OperatorQEC.traceGauge X`: the partial trace over the gauge factor `B`.
* `OperatorQEC.OQECCondition U 𝓔`: the operator QEC condition `Uᴴ Eᴴ F U = 1 ⊗ g`.
* `OperatorQEC.SubsystemDecodes U D 𝓔`, `OperatorQEC.IsSubsystemQECC U 𝓔`: the channel `D`
  (some channel) decodes the subsystem `A` of the encoder `U` against `𝓔`.

## Main statements

* `OperatorQEC.subsystemDecodes_iff_forall_exists_scalar`: decoding the subsystem means that
  each Kraus operator of `D`, after an error and a gauge slice, is a scalar.
* `OperatorQEC.SubsystemDecodes.oqecCondition`: necessity of the condition (no isometry needed).
* `OperatorQEC.OQECCondition.isSubsystemQECC`: sufficiency, constructing the decoder.
* `OperatorQEC.isSubsystemQECC_iff_oqec`: **the operator QEC theorem**.
* `OperatorQEC.SubsystemDecodes.map_eq_traceGauge`: after one error and the decoder, an
  arbitrary operator `X` on `A ⊗ B` becomes `tr_B ((1 ⊗ Γ_E) X)`; on product states
  `D (E U (ρ ⊗ σ) Uᴴ Eᴴ) = tr(Γ_E σ) ρ`.
* `OperatorQEC.SubsystemDecodes.map_map_eq_traceGauge`: the decoder inverts every quantum channel
  with Kraus operators in the span of the errors, up to the trace over the gauge:
  `D (N (U X Uᴴ)) = tr_B X`, in particular `D (N (U (ρ ⊗ σ) Uᴴ)) = tr(σ) ρ`.
* `OperatorQEC.exists_recovery_iff_oqec`: **correctability of a channel on a subsystem**
  (Kribs–Laflamme–Poulin–Lesosky, Theorem 3): a recovery with `D ∘ N ∘ U(·)Uᴴ = tr_B` exists iff
  the Kraus operators of `N` satisfy the operator QEC condition.
* `OperatorQEC.oqecCondition_unit_iff`: a subspace code is the special case of a trivial gauge
  factor.
* `OperatorQEC.oqecCondition_of_mul_eq`: noiseless subsystems (errors acting on the gauge factor
  only) satisfy the condition.

## References

* D. Kribs, R. Laflamme, D. Poulin, *Unified and generalized approach to quantum error
  correction*, Phys. Rev. Lett. 94, 180501 (2005), quant-ph/0412076.
* D. W. Kribs, R. Laflamme, D. Poulin, M. Lesosky, *Operator quantum error correction*,
  Quantum Inf. Comput. 6, 382 (2006), quant-ph/0504189, Theorem 3.
* D. Poulin, *Stabilizer formalism for operator quantum error correction*, Phys. Rev. Lett. 95,
  230504 (2005).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, Chapter 18,
  Section 18.3 (subsystem coding; only the section title in the draft of 2026).
-/

open Matrix
open scoped Kronecker

namespace OperatorQEC

variable {n m a b : Type} [Fintype n] [Fintype m] [Fintype a] [Fintype b] [DecidableEq a]
  [DecidableEq b]

/-! ### Product vectors, gauge slices and the partial trace over the gauge -/

/-- The product vector `ψ ⊗ φ` of `ℂ^a ⊗ ℂ^b`. -/
def tensorVec (ψ : a → ℂ) (φ : b → ℂ) : a × b → ℂ :=
  fun p ↦ ψ p.1 * φ p.2

variable (a) in
/-- The *gauge slice* `ψ ↦ ψ ⊗ φ`, an operator from the logical system `ℂ^a` to `ℂ^a ⊗ ℂ^b`.
For a unit vector `φ` it is an isometry. -/
def gaugeSlice (φ : b → ℂ) : Matrix (a × b) a ℂ :=
  Matrix.of fun p i ↦ if p.1 = i then φ p.2 else 0

/-- The partial trace over the gauge factor: the reduced operator on the logical factor `ℂ^a`. -/
def traceGauge (X : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  Matrix.of fun i i' ↦ ∑ k, X (i, k) (i', k)

omit [Fintype b] [DecidableEq b] in
theorem gaugeSlice_mulVec (φ : b → ℂ) (ψ : a → ℂ) : gaugeSlice a φ *ᵥ ψ = tensorVec ψ φ := by
  funext p
  simp [gaugeSlice, mulVec, dotProduct, tensorVec, mul_comm]

omit [Fintype a] [Fintype b] in
theorem gaugeSlice_single_apply (k : b) (p : a × b) (i : a) :
    gaugeSlice a (Pi.single k 1) p i = if p.1 = i ∧ p.2 = k then 1 else 0 := by
  simp only [gaugeSlice, Matrix.of_apply]
  by_cases h₁ : p.1 = i <;> by_cases h₂ : p.2 = k <;> simp [h₁, h₂]

/-- The compression of an operator on `ℂ^a ⊗ ℂ^b` by two basis gauge slices is its
`(k, l)` block: `(1 ⊗ ⟨k|) M (1 ⊗ |l⟩)`. -/
theorem conjTranspose_gaugeSlice_mul_mul (M : Matrix (a × b) (a × b) ℂ) (k l : b) :
    (gaugeSlice a (Pi.single k 1))ᴴ * M * gaugeSlice a (Pi.single l 1) =
      Matrix.of fun i i' ↦ M (i, k) (i', l) := by
  ext i i'
  simp only [Matrix.mul_apply, conjTranspose_apply, gaugeSlice_single_apply, Fintype.sum_prod_type,
    Matrix.of_apply]
  simp [ite_and, apply_ite (starRingEnd ℂ), Finset.sum_ite_eq']

/-- Basis gauge slices are orthonormal: `(1 ⊗ ⟨k|)(1 ⊗ |l⟩) = δ_{kl} 1`. -/
theorem conjTranspose_gaugeSlice_mul_gaugeSlice (k l : b) :
    (gaugeSlice a (Pi.single k 1))ᴴ * gaugeSlice a (Pi.single l 1) =
      if k = l then 1 else 0 := by
  have h := conjTranspose_gaugeSlice_mul_mul (1 : Matrix (a × b) (a × b) ℂ) k l
  rw [Matrix.mul_one] at h
  rw [h]
  ext i i'
  by_cases hkl : k = l
  · subst hkl
    simp [Matrix.one_apply]
  · simp [hkl]

/-- The compression of `1 ⊗ g` by two basis gauge slices is the scalar `g k l`. -/
theorem conjTranspose_gaugeSlice_mul_one_kronecker_mul (g : Matrix b b ℂ) (k l : b) :
    (gaugeSlice a (Pi.single k 1))ᴴ * ((1 : Matrix a a ℂ) ⊗ₖ g) * gaugeSlice a (Pi.single l 1) =
      g k l • 1 := by
  rw [conjTranspose_gaugeSlice_mul_mul]
  ext i i'
  simp [Matrix.one_apply]

omit [Fintype a] in
/-- A gauge slice is the combination of the basis gauge slices with the coefficients of `φ`. -/
theorem gaugeSlice_eq_sum (φ : b → ℂ) :
    gaugeSlice a φ = ∑ k, φ k • gaugeSlice a (Pi.single k 1) := by
  ext p i
  simp only [Matrix.sum_apply, Matrix.smul_apply, gaugeSlice_single_apply, smul_eq_mul]
  simp only [gaugeSlice, Matrix.of_apply]
  by_cases h : p.1 = i <;> simp [h]

/-- The basis gauge slices resolve the identity: `∑ k, (1 ⊗ |k⟩)(1 ⊗ ⟨k|) = 1`. -/
theorem sum_gaugeSlice_mul_conjTranspose :
    ∑ k, gaugeSlice a (Pi.single k 1) * (gaugeSlice a (Pi.single k 1))ᴴ =
      (1 : Matrix (a × b) (a × b) ℂ) := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, gaugeSlice_single_apply]
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : p₁ = q₁ <;> by_cases h₂ : p₂ = q₂ <;>
    simp [h₁, h₂, ite_and, Finset.sum_ite_eq, eq_comm]

omit [Fintype a] [DecidableEq a] [DecidableEq b] in
/-- The partial trace over the gauge of `ρ ⊗ σ` is `tr(σ) ρ`. -/
theorem traceGauge_kronecker (ρ : Matrix a a ℂ) (σ : Matrix b b ℂ) :
    traceGauge (ρ ⊗ₖ σ) = σ.trace • ρ := by
  ext i i'
  simp [traceGauge, Matrix.trace, Finset.mul_sum, mul_comm]

omit [Fintype a] [DecidableEq a] [DecidableEq b] in
/-- The partial trace over the gauge of the projector onto `ψ ⊗ φ` is `‖φ‖² |ψ⟩⟨ψ|`. -/
theorem traceGauge_vecMulVec_tensorVec (ψ : a → ℂ) (φ : b → ℂ) :
    traceGauge (vecMulVec (tensorVec ψ φ) (star (tensorVec ψ φ))) =
      (star φ ⬝ᵥ φ) • vecMulVec ψ (star ψ) := by
  ext i i'
  simp only [traceGauge, Matrix.of_apply, vecMulVec_apply, tensorVec, Pi.star_apply, star_mul',
    Matrix.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### The operator QEC condition and subsystem decoding -/

variable [DecidableEq m]

/-- The **operator quantum error-correction condition** of Kribs–Laflamme–Poulin for the encoder
`U : ℂ^{a × b} → ℂ^n` of the subsystem code `C = A ⊗ B` and the errors `𝓔`: for all `E, F` in
`𝓔`, `Uᴴ Eᴴ F U = 1_A ⊗ g_{EF}` for some operator `g_{EF}` on the gauge factor `B`. -/
def OQECCondition (U : Matrix n (a × b) ℂ) (𝓔 : Set (Matrix m n ℂ)) : Prop :=
  ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, ∃ g : Matrix b b ℂ, Uᴴ * (Eᴴ * F) * U = (1 : Matrix a a ℂ) ⊗ₖ g

/-- The channel `D : ℂ^m → ℂ^a` **decodes the subsystem** `A` of the encoder
`U : ℂ^{a × b} → ℂ^n` against the errors `𝓔`: `D` is trace preserving and, for every error
`E ∈ 𝓔`, every logical vector `ψ` and every gauge vector `φ`, maps the projector onto the
corrupted encoded state `E U (ψ ⊗ φ)` to a multiple of the projector onto `ψ`. The gauge
state `φ` is arbitrary and is discarded by the decoder. For a trivial gauge factor this is
`IsQECCWith` (`subsystemDecodes_iff_forall_isQECCWith`). -/
def SubsystemDecodes (U : Matrix n (a × b) ℂ) (D : KrausFamily m a)
    (𝓔 : Set (Matrix m n ℂ)) : Prop :=
  D.IsTP ∧ ∀ E ∈ 𝓔, ∀ ψ : a → ℂ, ∀ φ : b → ℂ, ∃ c : ℂ,
    D.map (vecMulVec (E *ᵥ U *ᵥ tensorVec ψ φ) (star (E *ᵥ U *ᵥ tensorVec ψ φ))) =
      c • vecMulVec ψ (star ψ)

/-- The subsystem `A` of the encoder `U` is **correctable** against `𝓔`: some channel decodes
it. -/
def IsSubsystemQECC (U : Matrix n (a × b) ℂ) (𝓔 : Set (Matrix m n ℂ)) : Prop :=
  ∃ D : KrausFamily m a, SubsystemDecodes U D 𝓔

variable {U : Matrix n (a × b) ℂ} {D : KrausFamily m a} {𝓔 : Set (Matrix m n ℂ)}

omit [DecidableEq b] in
/-- Decoding the subsystem is decoding every gauge slice `U (· ⊗ φ)` as a subspace code. -/
theorem subsystemDecodes_iff_forall_isQECCWith :
    SubsystemDecodes U D 𝓔 ↔ D.IsTP ∧ ∀ φ : b → ℂ, IsQECCWith (U * gaugeSlice a φ) D 𝓔 := by
  simp only [SubsystemDecodes, IsQECCWith, ← mulVec_mulVec, gaugeSlice_mulVec]
  constructor
  · rintro ⟨hD, h⟩
    exact ⟨hD, fun φ ↦ ⟨hD, fun E hE ψ ↦ h E hE ψ φ⟩⟩
  · rintro ⟨hD, h⟩
    exact ⟨hD, fun E hE ψ φ ↦ (h φ).2 E hE ψ⟩

/-- **Decoders act by scalars on gauge slices**: `D` decodes the subsystem iff it is trace
preserving and every Kraus operator, composed with an error, the encoder and a basis gauge
slice `1 ⊗ |k⟩`, is a scalar multiple of the identity of `A`. -/
theorem subsystemDecodes_iff_forall_exists_scalar :
    SubsystemDecodes U D 𝓔 ↔ D.IsTP ∧ ∀ E ∈ 𝓔, ∀ j k, ∃ c : ℂ,
      D.op j * E * (U * gaugeSlice a (Pi.single k 1)) = c • (1 : Matrix a a ℂ) := by
  rw [subsystemDecodes_iff_forall_isQECCWith]
  simp only [isQECCWith_iff_forall_exists_scalar]
  constructor
  · rintro ⟨hD, h⟩
    exact ⟨hD, fun E hE j k ↦ (h _).2 E hE j⟩
  · rintro ⟨hD, h⟩
    refine ⟨hD, fun φ ↦ ⟨hD, fun E hE j ↦ ?_⟩⟩
    choose c hc using h E hE j
    refine ⟨∑ k, φ k * c k, ?_⟩
    rw [gaugeSlice_eq_sum, Matrix.mul_sum, Matrix.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.mul_smul, hc, smul_smul]

omit [DecidableEq b] in
/-- **Necessity of the operator QEC condition**: if some channel decodes the subsystem `A` of
`U` against `𝓔`, then `Uᴴ Eᴴ F U = 1 ⊗ g_{EF}` for all `E, F ∈ 𝓔`. No isometry is needed. -/
theorem SubsystemDecodes.oqecCondition (h : SubsystemDecodes U D 𝓔) : OQECCondition U 𝓔 := by
  classical
  obtain ⟨hD, hs⟩ := subsystemDecodes_iff_forall_exists_scalar.mp h
  intro E hE F hF
  choose c hc using hs E hE
  choose d hd using hs F hF
  refine ⟨Matrix.of fun k l ↦ ∑ j, star (c j k) * d j l, ?_⟩
  ext ⟨i, k⟩ ⟨i', l⟩
  have key := hD.conjTranspose_mul_mul_eq_sum E F (U * gaugeSlice a (Pi.single k 1))
    (U * gaugeSlice a (Pi.single l 1))
  simp only [hc, hd, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, Matrix.mul_one,
    ← Finset.sum_smul] at key
  have hlhs : (U * gaugeSlice a (Pi.single k 1))ᴴ * (Eᴴ * F) * (U * gaugeSlice a (Pi.single l 1)) =
      (gaugeSlice a (Pi.single k 1))ᴴ * (Uᴴ * (Eᴴ * F) * U) * gaugeSlice a (Pi.single l 1) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hlhs, conjTranspose_gaugeSlice_mul_mul] at key
  have := congr_fun (congr_fun key i) i'
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
  rw [this, kronecker_apply, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **Sufficiency of the operator QEC condition**: if `U` is an isometry and the errors satisfy
`Uᴴ Eᴴ F U = 1 ⊗ g_{EF}`, then some channel decodes the subsystem `A`. The decoder is the
Knill–Laflamme decoder of the gauge slice `U (· ⊗ |k₀⟩)` for the errors `E U (1 ⊗ |k⟩⟨k₀|) Uᴴ`
(Gottesman, Theorem 2.7, through `QCode.Corrects.isQECC`). -/
theorem OQECCondition.isSubsystemQECC [Nonempty a] [Nonempty b] (hU : Uᴴ * U = 1)
    (h : OQECCondition U 𝓔) : IsSubsystemQECC U 𝓔 := by
  obtain ⟨k₀⟩ := ‹Nonempty b›
  set S : b → Matrix (a × b) a ℂ := fun k ↦ gaugeSlice a (Pi.single k 1) with hS
  set V₀ : Matrix n a ℂ := U * S k₀
  have hSS : ∀ k l, (S k)ᴴ * S l = if k = l then 1 else 0 :=
    conjTranspose_gaugeSlice_mul_gaugeSlice
  have hV₀ : V₀ᴴ * V₀ = 1 := by
    simp only [V₀, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU,
      Matrix.one_mul, hSS]
    simp
  -- the errors followed by an arbitrary gauge move
  set 𝓔' : Set (Matrix m n ℂ) := {G | ∃ E ∈ 𝓔, ∃ k, G = E * U * S k * (S k₀)ᴴ * Uᴴ}
  have hEV : ∀ E : Matrix m n ℂ, ∀ k, E * U * S k * (S k₀)ᴴ * Uᴴ * V₀ = E * (U * S k) := by
    intro E k
    simp only [V₀, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
    rw [hSS]
    simp
  have hC : QCode.Corrects (LinearMap.range V₀.mulVecLin) 𝓔' := by
    rw [QCode.corrects_range_iff hV₀]
    rintro _ ⟨E, hE, k, rfl⟩ _ ⟨F, hF, l, rfl⟩
    obtain ⟨g, hg⟩ := h E hE F hF
    refine ⟨g k l, ?_⟩
    have hsplit : ∀ E' F' : Matrix m n ℂ, V₀ᴴ * (E'ᴴ * F') * V₀ = (E' * V₀)ᴴ * (F' * V₀) :=
      fun E' F' ↦ by simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hsplit, hEV, hEV, conjTranspose_mul, conjTranspose_mul]
    calc (S k)ᴴ * Uᴴ * Eᴴ * (F * (U * S l))
        = (S k)ᴴ * (Uᴴ * (Eᴴ * F) * U) * S l := by simp only [Matrix.mul_assoc]
      _ = g k l • 1 := by rw [hg]; exact conjTranspose_gaugeSlice_mul_one_kronecker_mul g k l
  obtain ⟨D, hD⟩ := hC.isQECC hV₀
  refine ⟨D, subsystemDecodes_iff_forall_exists_scalar.mpr ⟨hD.isTP, fun E hE j k ↦ ?_⟩⟩
  obtain ⟨c, hc⟩ := hD.exists_scalar ⟨E, hE, k, rfl⟩ j
  refine ⟨c, ?_⟩
  rw [← hc, Matrix.mul_assoc (D.op j) _ V₀, hEV]
  simp only [S, Matrix.mul_assoc]

/-- **The operator quantum error-correction theorem** (Kribs–Laflamme–Poulin 2005; Kribs–
Laflamme–Poulin–Lesosky 2006, Theorem 3): for an isometric encoder `U` of a subsystem code
`A ⊗ B` (both factors nonempty), the subsystem `A` can be decoded against the errors `𝓔`
exactly when `Uᴴ Eᴴ F U = 1_A ⊗ g_{EF}` for all `E, F ∈ 𝓔`. -/
theorem isSubsystemQECC_iff_oqec [Nonempty a] [Nonempty b] (hU : Uᴴ * U = 1) :
    IsSubsystemQECC U 𝓔 ↔ OQECCondition U 𝓔 :=
  ⟨fun ⟨_, hD⟩ ↦ hD.oqecCondition, fun h ↦ h.isSubsystemQECC hU⟩

omit [DecidableEq m] in
/-- The operator QEC condition says that the compressed error products `Uᴴ Eᴴ F U` lie in the
commutant of the logical operators `A ⊗ 1`: they act on the gauge factor only
(`DecoherenceFree.commute_kronecker_one_iff`, Knill–Laflamme–Viola). -/
theorem oqecCondition_iff_commute :
    OQECCondition U 𝓔 ↔ ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, ∀ A : Matrix a a ℂ,
      Commute (A ⊗ₖ (1 : Matrix b b ℂ)) (Uᴴ * (Eᴴ * F) * U) := by
  simp only [OQECCondition, DecoherenceFree.commute_kronecker_one_iff]

/-! ### Decoding mixed and entangled states, and channels -/

omit [DecidableEq b] [DecidableEq m] in
/-- A sum over `a × b` of terms vanishing off the row `i`. -/
theorem sum_ite_fst (i : a) (g : a × b → ℂ) :
    ∑ p : a × b, (if i = p.1 then g p else 0) = ∑ k, g (i, k) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

omit [DecidableEq m] in
/-- An operator whose composition with each basis gauge slice `1 ⊗ |k⟩` is the scalar `c k` is
`∑ k, c k (1 ⊗ ⟨k|)`. -/
theorem eq_sum_smul_conjTranspose_gaugeSlice (T : Matrix a (a × b) ℂ) (c : b → ℂ)
    (hT : ∀ k, T * gaugeSlice a (Pi.single k 1) = c k • (1 : Matrix a a ℂ)) :
    T = ∑ k, c k • (gaugeSlice a (Pi.single k 1))ᴴ := by
  calc T = T * ∑ k, gaugeSlice a (Pi.single k 1) * (gaugeSlice a (Pi.single k 1))ᴴ := by
        rw [sum_gaugeSlice_mul_conjTranspose, Matrix.mul_one]
    _ = ∑ k, c k • (gaugeSlice a (Pi.single k 1))ᴴ := by
        simp only [Matrix.mul_sum, ← Matrix.mul_assoc, hT, Matrix.smul_mul, Matrix.one_mul]

omit [Fintype a] [DecidableEq m] in
theorem sum_smul_conjTranspose_gaugeSlice_apply (c : b → ℂ) (i : a) (p : a × b) :
    (∑ k, c k • (gaugeSlice a (Pi.single k 1))ᴴ) i p = if i = p.1 then c p.2 else 0 := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, conjTranspose_apply, gaugeSlice_single_apply,
    smul_eq_mul]
  by_cases h : i = p.1
  · subst h
    simp
  · simp [h, Ne.symm h]

omit [DecidableEq m] in
/-- **Kraus operators of the form `∑ k, c_j k (1 ⊗ ⟨k|)`** map an operator `X` on `A ⊗ B` to the
partial trace over the gauge of `(1 ⊗ Γ) X`, with `Γ l k = ∑ j, c j k * conj (c j l)`. -/
theorem sum_mul_mul_conjTranspose_eq_traceGauge {ι : Type} [Fintype ι]
    (T : ι → Matrix a (a × b) ℂ) (c : ι → b → ℂ)
    (hT : ∀ j, T j = ∑ k, c j k • (gaugeSlice a (Pi.single k 1))ᴴ)
    (X : Matrix (a × b) (a × b) ℂ) :
    ∑ j, T j * X * (T j)ᴴ =
      traceGauge (((1 : Matrix a a ℂ) ⊗ₖ Matrix.of fun l k ↦ ∑ j, c j k * star (c j l)) * X) := by
  ext i i'
  have hTe : ∀ j i p, T j i p = if i = p.1 then c j p.2 else 0 := fun j i p ↦ by
    rw [hT]
    exact sum_smul_conjTranspose_gaugeSlice_apply _ _ _
  have hrow : ∀ j (p : a × b), (T j * X) i p = ∑ k, c j k * X (i, k) p := fun j p ↦ by
    simp only [Matrix.mul_apply, hTe, ite_mul, zero_mul]
    exact sum_ite_fst i _
  have hlhs : ∀ j, (T j * X * (T j)ᴴ) i i' =
      ∑ l, (∑ k, c j k * X (i, k) (i', l)) * star (c j l) := fun j ↦ by
    rw [Matrix.mul_apply]
    simp only [hrow, conjTranspose_apply, hTe, apply_ite (star : ℂ → ℂ), star_zero, mul_ite,
      mul_zero]
    exact sum_ite_fst i' _
  rw [Matrix.sum_apply]
  simp only [hlhs, traceGauge, Matrix.of_apply, Matrix.mul_apply, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_fst]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

omit [DecidableEq b] in
/-- **What one error does to the logical information**: if `D` decodes the subsystem against
`𝓔`, then for each error `E ∈ 𝓔` there is an operator `Γ_E` on the gauge factor such that
`D (E U X Uᴴ Eᴴ) = tr_B ((1 ⊗ Γ_E) X)` for every operator `X` on `A ⊗ B`, entangled with the
gauge or not: the logical factor passes through untouched. -/
theorem SubsystemDecodes.map_eq_traceGauge (h : SubsystemDecodes U D 𝓔) {E : Matrix m n ℂ}
    (hE : E ∈ 𝓔) : ∃ Γ : Matrix b b ℂ, ∀ X : Matrix (a × b) (a × b) ℂ,
      D.map (E * U * X * Uᴴ * Eᴴ) = traceGauge (((1 : Matrix a a ℂ) ⊗ₖ Γ) * X) := by
  classical
  obtain ⟨-, hs⟩ := subsystemDecodes_iff_forall_exists_scalar.mp h
  choose c hc using hs E hE
  refine ⟨Matrix.of fun l k ↦ ∑ j, c j k * star (c j l), fun X ↦ ?_⟩
  rw [KrausFamily.map_apply, ← sum_mul_mul_conjTranspose_eq_traceGauge
    (fun j ↦ D.op j * E * U) c
    (fun j ↦ eq_sum_smul_conjTranspose_gaugeSlice _ _ fun k ↦ by rw [Matrix.mul_assoc, hc])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq a] [DecidableEq b] in
/-- On product states the decoder returns the logical state: `D (E U (ρ ⊗ σ) Uᴴ Eᴴ)` is
`tr(Γ_E σ) ρ`, whatever the gauge state `σ`. -/
theorem SubsystemDecodes.map_kronecker (h : SubsystemDecodes U D 𝓔) {E : Matrix m n ℂ}
    (hE : E ∈ 𝓔) : ∃ Γ : Matrix b b ℂ, ∀ (ρ : Matrix a a ℂ) (σ : Matrix b b ℂ),
      D.map (E * U * (ρ ⊗ₖ σ) * Uᴴ * Eᴴ) = (Γ * σ).trace • ρ := by
  classical
  obtain ⟨Γ, hΓ⟩ := h.map_eq_traceGauge hE
  exact ⟨Γ, fun ρ σ ↦ by rw [hΓ, ← mul_kronecker_mul, Matrix.one_mul, traceGauge_kronecker]⟩

omit [DecidableEq a] [DecidableEq b] in
/-- Decoding a set of errors decodes their span (linearity of quantum error correction,
Gottesman Theorem 2.4, for subsystems). -/
theorem SubsystemDecodes.span (h : SubsystemDecodes U D 𝓔) :
    SubsystemDecodes U D (Submodule.span ℂ 𝓔 : Set (Matrix m n ℂ)) := by
  classical
  rw [subsystemDecodes_iff_forall_isQECCWith] at h ⊢
  exact ⟨h.1, fun φ ↦ (h.2 φ).span⟩

/-- **The decoder inverts every channel made of correctable errors, up to the gauge**
(Kribs–Laflamme–Poulin–Lesosky): if `D` decodes the subsystem `A` of the isometry `U` against
`𝓔`, and `N` is a quantum channel whose Kraus operators are linear combinations of errors of
`𝓔`, then `D (N (U X Uᴴ)) = tr_B X` for every operator `X` on `A ⊗ B`. -/
theorem SubsystemDecodes.map_map_eq_traceGauge [DecidableEq n] (h : SubsystemDecodes U D 𝓔)
    (hU : Uᴴ * U = 1)
    {N : KrausFamily n m} (hN : N.IsTP) (hmem : ∀ i, N.op i ∈ Submodule.span ℂ 𝓔)
    (X : Matrix (a × b) (a × b) ℂ) : D.map (N.map (U * X * Uᴴ)) = traceGauge X := by
  obtain ⟨hD, hs⟩ := subsystemDecodes_iff_forall_exists_scalar.mp h.span
  choose c hc using fun (q : N.Index × D.Index) ↦ hs (N.op q.1) (hmem q.1) q.2
  set S : b → Matrix (a × b) a ℂ := fun k ↦ gaugeSlice a (Pi.single k 1) with hS
  have hc' : ∀ i j k, D.op j * N.op i * (U * S k) = c (i, j) k • 1 := fun i j k ↦ hc (i, j) k
  have hT : ∀ q : N.Index × D.Index, D.op q.2 * N.op q.1 * U = ∑ k, c q k • (S k)ᴴ :=
    fun q ↦ eq_sum_smul_conjTranspose_gaugeSlice _ _ fun k ↦ by rw [Matrix.mul_assoc, hc]
  -- the compressed effect of `D ∘ N` on the gauge slices is the identity
  have hΓ : ∀ k l, (∑ q : N.Index × D.Index, star (c q k) * c q l) • (1 : Matrix a a ℂ) =
      if k = l then 1 else 0 := by
    intro k l
    have h1 : (U * S k)ᴴ * (∑ i, (N.op i)ᴴ * N.op i) * (U * S l) =
        if k = l then (1 : Matrix a a ℂ) else 0 := by
      rw [show ∑ i, (N.op i)ᴴ * N.op i = 1 from hN, Matrix.mul_one, conjTranspose_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
      exact conjTranspose_gaugeSlice_mul_gaugeSlice k l
    have h2 : (U * S k)ᴴ * (∑ i, (N.op i)ᴴ * N.op i) * (U * S l) =
        (∑ q : N.Index × D.Index, star (c q k) * c q l) • (1 : Matrix a a ℂ) := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hD.conjTranspose_mul_mul_eq_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hc' i j k, hc' i j l]
      simp [smul_smul, mul_comm]
    exact h2.symm.trans h1
  have hsum : D.map (N.map (U * X * Uᴴ)) =
      ∑ q : N.Index × D.Index, (D.op q.2 * N.op q.1 * U) * X * (D.op q.2 * N.op q.1 * U)ᴴ := by
    rw [KrausFamily.map_apply N, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [KrausFamily.map_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hsum, sum_mul_mul_conjTranspose_eq_traceGauge _ c hT]
  congr 1
  convert Matrix.one_mul X using 2
  ext ⟨i, l⟩ ⟨i', k⟩
  have := congr_fun (congr_fun (hΓ l k) i) i
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at this
  rw [kronecker_apply, Matrix.of_apply, Matrix.one_apply, Matrix.one_apply]
  simp_rw [mul_comm (c _ k), this]
  by_cases hii : i = i' <;> by_cases hlk : l = k <;> simp [hii, hlk]

omit [Fintype a] [DecidableEq a] in
theorem vecMulVec_smul_star (α : ℂ) (ψ : a → ℂ) :
    vecMulVec (α • ψ) (star (α • ψ)) = (α * star α) • vecMulVec ψ (star ψ) := by
  ext i i'
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, star_smul, smul_eq_mul,
    Matrix.smul_apply]
  ring

/-- **Correctability of a channel on a subsystem** (Kribs–Laflamme–Poulin–Lesosky 2006,
Theorem 3): for an isometric encoder `U` of `A ⊗ B` and a quantum channel `N`, there is a
recovery channel `D` with `D (N (U X Uᴴ)) = tr_B X` for every operator `X` on `A ⊗ B` (in
particular `D (N (U (ρ ⊗ σ) Uᴴ)) = tr(σ) ρ`) if and only if the Kraus operators of `N` satisfy
the operator QEC condition `Uᴴ N_iᴴ N_j U = 1_A ⊗ g_{ij}`. -/
theorem exists_recovery_iff_oqec [Nonempty a] [Nonempty b] [DecidableEq n] (hU : Uᴴ * U = 1)
    {N : KrausFamily n m} (hN : N.IsTP) :
    (∃ D : KrausFamily m a, D.IsTP ∧
        ∀ X : Matrix (a × b) (a × b) ℂ, D.map (N.map (U * X * Uᴴ)) = traceGauge X) ↔
      OQECCondition U (Set.range N.op) := by
  constructor
  · rintro ⟨D, hD, hrec⟩
    refine SubsystemDecodes.oqecCondition (D := D) ⟨hD, ?_⟩
    rintro _ ⟨i, rfl⟩ ψ φ
    set v := tensorVec ψ φ
    let w : N.Index × D.Index → a → ℂ := fun q ↦ (D.op q.2 * N.op q.1 * U) *ᵥ v
    have hexp : D.map (N.map (U * vecMulVec v (star v) * Uᴴ)) =
        ∑ q, vecMulVec (w q) (star (w q)) := by
      rw [KrausFamily.map_apply N, map_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [KrausFamily.map_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [vecMulVec_mulVec_star]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    have key := hrec (vecMulVec v (star v))
    rw [hexp, traceGauge_vecMulVec_tensorVec] at key
    choose α hα using exists_smul_of_sum_vecMulVec_eq key
    refine ⟨∑ j, α (i, j) * star (α (i, j)), ?_⟩
    rw [KrausFamily.map_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← vecMulVec_mulVec_star, ← vecMulVec_smul_star, ← hα (i, j)]
    simp only [w, mulVec_mulVec, Matrix.mul_assoc]
  · intro h
    obtain ⟨D, hD⟩ := h.isSubsystemQECC hU
    exact ⟨D, hD.1, hD.map_map_eq_traceGauge hU hN fun i ↦ Submodule.subset_span ⟨i, rfl⟩⟩

/-! ### Special cases -/

omit [Fintype a] [DecidableEq m] in
/-- **Subspace codes are subsystem codes with a trivial gauge factor**: for `B = ℂ^1` the operator
QEC condition is the Knill–Laflamme condition `Uᴴ Eᴴ F U = c_{EF} 1`
(Gottesman, Theorem 2.7; `QCode.corrects_range_iff`). -/
theorem oqecCondition_unit_iff {U : Matrix n (a × Unit) ℂ} {𝓔 : Set (Matrix m n ℂ)} :
    OQECCondition U 𝓔 ↔ ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, ∃ c : ℂ, Uᴴ * (Eᴴ * F) * U = c • 1 := by
  have hk : ∀ g : Matrix Unit Unit ℂ, (1 : Matrix a a ℂ) ⊗ₖ g = g () () • 1 := fun g ↦ by
    ext ⟨i, u⟩ ⟨i', u'⟩
    simp [Matrix.one_apply, mul_comm]
  simp only [OQECCondition, hk]
  refine forall₂_congr fun E _ ↦ forall₂_congr fun F _ ↦ ⟨fun ⟨g, hg⟩ ↦ ⟨_, hg⟩, ?_⟩
  rintro ⟨c, hc⟩
  exact ⟨Matrix.of fun _ _ ↦ c, hc⟩

omit [DecidableEq m] in
/-- **Noiseless subsystems are correctable subsystems**: if every error acts on the code as an
operator on the gauge factor only, `E U = U (1 ⊗ B_E)`, then the operator QEC condition holds
with `g_{EF} = B_Eᴴ B_F` (and the trivial decoder suffices; Knill–Laflamme–Viola,
`DecoherenceFree.traceSys_map_tensorOne`). -/
theorem oqecCondition_of_mul_eq {𝓔 : Set (Matrix n n ℂ)} (hU : Uᴴ * U = 1)
    (B : Matrix n n ℂ → Matrix b b ℂ) (hB : ∀ E ∈ 𝓔, E * U = U * ((1 : Matrix a a ℂ) ⊗ₖ B E)) :
    OQECCondition U 𝓔 := by
  intro E hE F hF
  refine ⟨(B E)ᴴ * B F, ?_⟩
  calc Uᴴ * (Eᴴ * F) * U = (E * U)ᴴ * (F * U) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (1 : Matrix a a ℂ) ⊗ₖ ((B E)ᴴ * B F) := by
        rw [hB E hE, hB F hF, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU,
          Matrix.one_mul, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
          Matrix.one_mul]

end OperatorQEC
