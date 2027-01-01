/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Inputs.Pauli

/-!
# The phase-point coefficients of an encoded logical state

In Gottesman's construction (`arXiv:1310.2984v3`, Section 6, lines 441–449) a gate is applied
by teleportation through an encoded ancilla, the encoded state `(I ⊗ Ū)|Φ̄⟩`, which for a
gate `U` outside the CSS gates is not a CSS state. This file generalizes the expansion of the CSS
state (`CSSInput.sum_ppCoef_cssRho_mul`, `CSSInput.recDistI_cssRho_eq_avg`) to an arbitrary
logical matrix encoded into a binary code.

For a binary code `V ≤ F₂^Q`, a pivot basis `D` of `V` and a set `I ⊆ D.piv` of *logical
pivots*, the encoding isometry `E = CSSInput.encIso V I` sends the basis state `|a⟩` of the
qubits `I` to the normalized uniform superposition of the words `u ∈ V` equal to `a` on `I`; the
encoded state of a matrix `σ` on the qubits `I` is `CSSInput.encRho V I σ = E σ E†`. Then:

* the coefficients of `E A(a, b) E†`, for a phase-point operator `A(a, b)` on `I`, are uniform
  on the `2^(n - |I|)` points `(x, z)` with `x ∈ V`, `x = a` on `I` and `z + b ∈ V^⊥`
  (`CSSInput.ppCoef_encRho_ppoB`), which the encoding network of `D`, run with the bits `a` on
  `I`, the bits `t` of the other preparations and a final logical `Z^b`, parametrizes bijectively
  (`CSSInput.encPointIn`);
* by linearity in `σ`, summing a weight against the coefficients of `E σ E†` is the combination,
  with the coefficients `c_σ(a, b)` of `σ`, of the averages of the weight over the tape `t`
  (`CSSInput.sum_ppCoef_encRho_mul`), so the record distribution of a CSS circuit on an encoded
  input is the same combination of record laws of the two-bit model
  (`CSSInput.recDistI_encRho_eq`), on one block or on a family of blocks
  (`CSSInput.sum_ppCoef_sigmaTensor_encRho_mul`). The coefficients `c_σ(a, b)` are signed in
  general, so the combination is not a mixture;
* the encoding preserves the trace and density matrices (`CSSInput.trace_encRho`,
  `CSSInput.isDensity_encRho`), and the encoded `|+⟩^⊗I` is the CSS state of `V`
  (`CSSInput.encRho_cssRho_top`);
* a Pauli operator `X^x Z^z` with `x ∈ V` and `z` orthogonal to the non-logical basis vectors acts
  on the encoding as a logical Pauli operator (`CSSInput.pmat_mul_encIso`,
  `CSSInput.pmat_conj_encRho`); in particular the stabilizers fix every encoded state
  (`CSSInput.pmat_conj_encRho_of_stab`), and the logical Pauli operators conjugate it as the
  Pauli operators conjugate the logical state (`CSSInput.pmat_conj_encRho_logical`).

## Main definitions

* `CSSInput.encIso`, `CSSInput.encRho`: the encoding isometry and the encoded state.
* `CSSInput.encPointIn`: the point prepared by the encoding network from a logical point and the
  bits of the non-logical preparations.
* `CSSInput.extIn`: a vector on the logical pivots extended by `0`.

## Main statements

* `CSSInput.ppCoef_encRho_ppoB`, `CSSInput.sum_ppCoef_encRho_mul`,
  `CSSInput.recDistI_encRho_eq`, `CSSInput.sum_ppCoef_sigmaTensor_encRho_mul`.
* `CSSInput.trace_encRho`, `CSSInput.isDensity_encRho`, `CSSInput.encRho_cssRho_top`.
* `CSSInput.pmat_mul_encIso`, `CSSInput.pmat_conj_encRho`, `CSSInput.pmat_conj_encRho_of_stab`,
  `CSSInput.pmat_conj_encRho_logical`.
-/

open Matrix Finset CSSTower FTQCLean.Tower

open scoped ComplexOrder

namespace CSSInput

open SingleShotBlocks.BlockCSS

section Encoded

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The `Z` part of a logical Pauli operator** on the logical pivots `I`: the vector equal to
`b` on `I` and to `0` elsewhere. -/
def extIn (I : Finset Q) (b : I → F2) : Q → F2 := fun q => if h : q ∈ I then b ⟨q, h⟩ else 0

theorem extIn_dotProduct (I : Finset Q) (b : I → F2) (w : Q → F2) :
    extIn I b ⬝ᵥ w = b ⬝ᵥ fun p : I => w p := by
  rw [dotProduct, dotProduct, ← Finset.sum_subset (subset_univ I)
    (fun q _ hq => by simp [extIn, hq]), ← Finset.sum_coe_sort I]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [extIn, p.property]

/-- **The encoding isometry of the logical pivots** `I` of a binary code `V`: the basis state
`|a⟩` of the qubits `I` goes to `(2^|I| / |V|)^(1/2) ∑ |u⟩` over the words `u ∈ V` equal to `a`
on `I`. It is an isometry when `I` is a set of pivots of a pivot basis of `V` (the encoded states
then have the trace of the logical ones, `CSSInput.trace_encRho`). -/
noncomputable def encIso (V : LinearCode F2 Q) (I : Finset Q) : Matrix (Q → F2) (I → F2) ℂ :=
  Matrix.of fun u a => by
    classical
    exact if u ∈ V ∧ (fun p : I => u p) = a then
      ((Real.sqrt ((2 : ℝ) ^ #I / Nat.card V) : ℝ) : ℂ) else 0

omit [Fintype Q] [DecidableEq Q] in
open scoped Classical in
theorem encIso_apply (V : LinearCode F2 Q) (I : Finset Q) (u : Q → F2) (a : I → F2) :
    encIso V I u a = if u ∈ V ∧ (fun p : I => u p) = a then
      ((Real.sqrt ((2 : ℝ) ^ #I / Nat.card V) : ℝ) : ℂ) else 0 :=
  rfl

/-- **The encoded logical state** `E σ E†` of a matrix `σ` on the logical pivots `I`, with the
encoding isometry `E = encIso V I`. -/
noncomputable def encRho (V : LinearCode F2 Q) (I : Finset Q) (σ : Matrix (I → F2) (I → F2) ℂ) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  encIso V I * σ * (encIso V I)ᴴ

omit [Fintype Q] [DecidableEq Q] in
theorem encIso_norm (V : LinearCode F2 Q) (I : Finset Q) :
    ((Real.sqrt ((2 : ℝ) ^ #I / Nat.card V) : ℝ) : ℂ) *
      star ((Real.sqrt ((2 : ℝ) ^ #I / Nat.card V) : ℝ) : ℂ) = (2 : ℂ) ^ #I / Nat.card V := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

omit [Fintype Q] in
open scoped Classical in
/-- **The entries of the encoded state**: `(E σ E†)(u, v) = (2^|I| / |V|) σ(u|_I, v|_I)` for
`u, v ∈ V`, and `0` otherwise. -/
theorem encRho_apply (V : LinearCode F2 Q) (I : Finset Q) (σ : Matrix (I → F2) (I → F2) ℂ)
    (u v : Q → F2) : encRho V I σ u v = if u ∈ V ∧ v ∈ V then
      (2 : ℂ) ^ #I / Nat.card V * σ (fun p : I => u p) (fun p : I => v p) else 0 := by
  simp only [encRho, Matrix.mul_apply, conjTranspose_apply, encIso_apply]
  rw [← encIso_norm V I]
  generalize ((Real.sqrt ((2 : ℝ) ^ #I / Nat.card V) : ℝ) : ℂ) = s
  by_cases hu : u ∈ V <;> by_cases hv : v ∈ V <;>
    simp [hu, hv, apply_ite (starRingEnd ℂ), mul_ite]
  ring

/-- **The coefficients are linear in the logical state**: the coefficients of `E σ E†` are the
combination, with the coefficients of `σ`, of those of the encoded phase-point operators. -/
theorem encRho_ppCoef_expand (V : LinearCode F2 Q) (I : Finset Q)
    (σ : Matrix (I → F2) (I → F2) ℂ) (x z : Q → Bool) :
    ppCoef (encRho V I σ) x z =
      ∑ a : I → Bool, ∑ b : I → Bool, ppCoef σ a b * ppCoef (encRho V I (ppoB a b)) x z := by
  have hlin : encRho V I σ = ∑ a : I → Bool, ∑ b : I → Bool, ppCoef σ a b • encRho V I (ppoB a b)
      := by
    conv_lhs => rw [encRho, ← sum_ppCoef_smul σ]
    simp only [encRho, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hlin]
  simp only [ppCoef_sum, ppCoef_smul]

open scoped Classical in
/-- **The coefficients of an encoded phase-point operator**: the coefficients of `E A(a, b) E†`
are `2^(|I| - n)` on the points `(x, z)` with `x ∈ V`, `x = a` on `I`, and `z + b ∈ V^⊥` (with
`b` extended by `0` off `I`), and `0` elsewhere. -/
theorem ppCoef_encRho_ppoB (V : LinearCode F2 Q) (I : Finset Q) (a b : I → Bool)
    (x z : Q → Bool) : ppCoef (encRho V I (ppoB a b)) x z =
      if toF x ∈ V ∧ (fun p : I => toF x p) = toF a ∧ toF z + extIn I (toF b) ∈ V.dual then
        ((2 : ℂ) ^ (Fintype.card Q - #I))⁻¹ else 0 := by
  unfold ppCoef
  simp only [encRho_apply, ppoB, ppo_apply]
  by_cases hx : toF x ∈ V
  · by_cases ha : (fun p : I => toF x p) = toF a
    · have hmem : ∀ u, u + toF x ∈ V ↔ u ∈ V := fun u =>
        ⟨fun h => by simpa [add_assoc, F2.vec_add_self] using V.add_mem h hx,
          fun h => V.add_mem h hx⟩
      have e : ∀ u, (if u ∈ V ∧ toF x ∈ V then (2 : ℂ) ^ #I / Nat.card V *
          (if (fun p : I => toF x p) = toF a then
            F2.sign ℂ (toF b ⬝ᵥ ((fun p : I => u p) + toF a)) else 0) else 0) *
          F2.sign ℂ (toF z ⬝ᵥ (u + toF x)) = (2 : ℂ) ^ #I / Nat.card V *
          (if u + toF x ∈ V then F2.sign ℂ ((toF z + extIn I (toF b)) ⬝ᵥ (u + toF x)) else 0) := by
        intro u
        rw [hmem]
        simp only [hx, and_true, ha, ↓reduceIte]
        split_ifs
        · rw [add_dotProduct, F2.sign_add, extIn_dotProduct, ← ha]
          have : ((fun p : I => u p) + fun p : I => toF x p) = fun p : I => (u + toF x) p :=
            rfl
          rw [this]
          ring
        · simp
      simp only [e, ← Finset.mul_sum]
      rw [Fintype.sum_equiv (Equiv.addRight (toF x))
        (fun u => if u + toF x ∈ V then F2.sign ℂ ((toF z + extIn I (toF b)) ⬝ᵥ (u + toF x)) else 0)
        (fun u => if u ∈ V then F2.sign ℂ ((toF z + extIn I (toF b)) ⬝ᵥ u) else 0) fun _ => rfl,
        sum_code_sg]
      simp only [hx, ha, true_and]
      split_ifs
      · have hk : #I ≤ Fintype.card Q := card_le_univ I
        have h2 : (2 : ℂ) ^ Fintype.card Q = 2 ^ (Fintype.card Q - #I) * 2 ^ #I := by
          rw [← pow_add, Nat.sub_add_cancel hk]
        rw [h2]
        field_simp [natCard_code_ne_zero V]
      · simp
    · simp only [ha, ↓reduceIte, mul_zero, ite_self, zero_mul, Finset.sum_const_zero,
        false_and, and_false]
  · simp [hx]

/-- The trace of a matrix is the sum of its phase-point coefficients. -/
theorem trace_eq_sum_ppCoef (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    trace ρ = ∑ x : Q → Bool, ∑ z : Q → Bool, ppCoef ρ x z := by
  conv_lhs => rw [← sum_ppCoef_smul ρ]
  simp only [Matrix.trace_sum, Matrix.trace_smul, ppoB, trace_ppo, smul_eq_mul, mul_one]

omit [DecidableEq Q] in
/-- **Averaging over parametrized points**: if the coefficient is `c` on the image of a map `e`
of parameters with a left inverse `j`, and `0` elsewhere, summing a weight against the
coefficients is `c` times the sum of the weight over the parameters. -/
theorem sum_ite_mul_eq_sum_param {α β : Type} [Fintype α] [Fintype β] (S : α → α → Prop)
    [DecidableRel S] (c : ℂ) (G : α → α → ℂ) (e : β → α × α) (j : α → α → β)
    (he : ∀ t, S (e t).1 (e t).2) (hje : ∀ t, j (e t).1 (e t).2 = t)
    (hej : ∀ x z, S x z → e (j x z) = (x, z)) :
    ∑ x, ∑ z, (if S x z then c else 0) * G x z = c * ∑ t, G (e t).1 (e t).2 := by
  simp only [ite_mul, zero_mul]
  rw [← Fintype.sum_prod_type' (f := fun x z => if S x z then c * G x z else 0),
    ← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' e (fun p => j p.1 p.2) (fun t _ => by simpa using he t)
    (fun _ _ => mem_univ _) (fun t _ => hje t) (fun p hp => ?_) (fun _ _ => rfl)
  rw [mem_filter] at hp
  exact hej p.1 p.2 hp.2

variable {V : LinearCode F2 Q} (D : PivotBasis V) (I : Finset Q)

/-- **The point prepared by the encoding network on a logical phase-space point**: the encoding
network of the pivot basis `D` run with the bits `a` on the logical pivots `I` and the bits `t`
of the other preparations, followed by the logical `Z^b` (the vector `b` on `I`, `0` elsewhere).
Its `X` part is `∑_{p ∈ I} a_p g_p + ∑_{p ∈ piv \ I} t_p g_p`. -/
def encPointIn (a b : I → F2) (t : {q // q ∉ I} → F2) : Symp Q F2 :=
  encPoint D (fun q => if h : q ∈ I then a ⟨q, h⟩ else t ⟨q, h⟩) + Symp.mk 0 (extIn I b)

theorem x_encPointIn (a b : I → F2) (t : {q // q ∉ I} → F2) :
    Symp.x (encPointIn D I a b t) =
      D.encX (D.pivIn fun q => if h : q ∈ I then a ⟨q, h⟩ else t ⟨q, h⟩) := by
  simp [encPointIn, encPoint_apply]

theorem z_encPointIn (a b : I → F2) (t : {q // q ∉ I} → F2) :
    Symp.z (encPointIn D I a b t) =
      D.encZ (D.offIn fun q => if h : q ∈ I then a ⟨q, h⟩ else t ⟨q, h⟩) + extIn I b := by
  simp [encPointIn, encPoint_apply]

variable {I}

/-- **The network prepares points of the encoded phase-point operator**: the `X` part lies in
`V` and equals `a` on `I`, and the `Z` part plus the logical `b` lies in `V^⊥`. -/
theorem encPointIn_spec (hI : I ⊆ D.piv) (a b : I → F2) (t : {q // q ∉ I} → F2) :
    Symp.x (encPointIn D I a b t) ∈ V ∧ (fun p : I => Symp.x (encPointIn D I a b t) p) = a ∧
      Symp.z (encPointIn D I a b t) + extIn I b ∈ V.dual := by
  simp only [x_encPointIn, z_encPointIn]
  refine ⟨D.encX_pivIn_mem _, ?_, ?_⟩
  · funext p
    rw [encX_apply_of_mem D _ (hI p.property)]
    simp [PivotBasis.pivIn, hI p.property, p.property]
  · rw [add_assoc, F2.vec_add_self, add_zero]
    exact D.encZ_offIn_mem _

/-- The bits of the non-logical preparations are read off the point: the `X` part on the
pivots, the `Z` part elsewhere. -/
theorem sel_encPointIn (a b : I → F2) (t : {q // q ∉ I} → Bool) :
    (fun q : {q // q ∉ I} => if q.val ∈ D.piv then ofF (Symp.x (encPointIn D I a b (toF t))) q
      else ofF (Symp.z (encPointIn D I a b (toF t))) q) = t := by
  funext q
  split_ifs with hq
  · have e : Symp.x (encPointIn D I a b (toF t)) q = F2.ofBool (t q) := by
      rw [x_encPointIn, encX_apply_of_mem D _ hq]
      simp [PivotBasis.pivIn, hq, q.property]
    simp only [ofF, e]
    cases t q <;> rfl
  · have e : Symp.z (encPointIn D I a b (toF t)) q = F2.ofBool (t q) := by
      rw [z_encPointIn, Pi.add_apply, encZ_apply_of_notMem D _ hq]
      simp [PivotBasis.offIn, hq, q.property, extIn]
    simp only [ofF, e]
    cases t q <;> rfl

/-- **Every point of the encoded phase-point operator is prepared by the network**, from the
bits read off it. -/
theorem encPointIn_sel (hI : I ⊆ D.piv) {a b : I → Bool} {x z : Q → Bool}
    (h : toF x ∈ V ∧ (fun p : I => toF x p) = toF a ∧ toF z + extIn I (toF b) ∈ V.dual) :
    encPointIn D I (toF a) (toF b)
        (toF fun q : {q // q ∉ I} => if q.val ∈ D.piv then x q else z q) =
      Symp.mk (toF x) (toF z) := by
  obtain ⟨hx, ha, hz⟩ := h
  have htape : (fun q => if h : q ∈ I then toF a ⟨q, h⟩ else
      toF (fun q : {q // q ∉ I} => if q.val ∈ D.piv then x q else z q) ⟨q, h⟩) =
      fun q => if q ∈ D.piv then Symp.x (Symp.mk (toF x) (toF z + extIn I (toF b))) q
        else Symp.z (Symp.mk (toF x) (toF z + extIn I (toF b))) q := by
    funext q
    by_cases hq : q ∈ I
    · simp only [hq, ↓reduceDIte, hI hq, ↓reduceIte, Symp.x_mk, ← ha]
    · simp only [hq, ↓reduceDIte]
      by_cases hp : q ∈ D.piv
      · simp [hp]
      · simp [hp, extIn, hq]
  have hp := encPoint_eq_of_mem D (p := Symp.mk (toF x) (toF z + extIn I (toF b))) ⟨hx, hz⟩
  rw [encPointIn, htape, hp, Symp.mk_add, add_zero, add_assoc, F2.vec_add_self, add_zero]

open scoped Classical in
/-- **The points of an encoded phase-point operator are those of the encoding network**: summing
a weight `G` against the coefficients of `E A(a, b) E†` is the average of `G` over the points
`encPointIn D I a b t` prepared from the bits `t` of the non-logical preparations. -/
theorem sum_ppCoef_encRho_ppoB_mul (hI : I ⊆ D.piv) (a b : I → Bool)
    (G : (Q → Bool) → (Q → Bool) → ℂ) :
    ∑ x, ∑ z, ppCoef (encRho V I (ppoB a b)) x z * G x z =
      ((2 : ℂ) ^ (Fintype.card Q - #I))⁻¹ * ∑ t : {q // q ∉ I} → Bool,
        G (ofF (Symp.x (encPointIn D I (toF a) (toF b) (toF t))))
          (ofF (Symp.z (encPointIn D I (toF a) (toF b) (toF t)))) := by
  simp only [ppCoef_encRho_ppoB]
  refine sum_ite_mul_eq_sum_param _ _ G
    (fun t => (ofF (Symp.x (encPointIn D I (toF a) (toF b) (toF t))),
      ofF (Symp.z (encPointIn D I (toF a) (toF b) (toF t)))))
    (fun x z q => if q.val ∈ D.piv then x q else z q) (fun t => ?_)
    (fun t => sel_encPointIn D (toF a) (toF b) t) (fun x z h => ?_)
  · simp only [toF_ofF]
    exact encPointIn_spec D hI _ _ _
  · simp only [encPointIn_sel D hI h, Symp.x_mk, Symp.z_mk, ofF_toF]

/-- **Feeding an encoded logical state is a signed combination of averages over the tape of the
encoding network**: summing a weight `G` against the coefficients of `E σ E†` is the combination,
with the coefficients `c_σ(a, b)` of the logical state, of the averages of `G` over the points
`encPointIn D I a b t` prepared from the bits `t` of the non-logical preparations
(Gottesman `arXiv:1310.2984v3`, Section 6: the ancilla of a teleported gate is an encoded
logical state). -/
theorem sum_ppCoef_encRho_mul (hI : I ⊆ D.piv) (σ : Matrix (I → F2) (I → F2) ℂ)
    (G : (Q → Bool) → (Q → Bool) → ℂ) :
    ∑ x, ∑ z, ppCoef (encRho V I σ) x z * G x z =
      ∑ a : I → Bool, ∑ b : I → Bool, ppCoef σ a b *
        (((2 : ℂ) ^ (Fintype.card Q - #I))⁻¹ * ∑ t : {q // q ∉ I} → Bool,
          G (ofF (Symp.x (encPointIn D I (toF a) (toF b) (toF t))))
            (ofF (Symp.z (encPointIn D I (toF a) (toF b) (toF t))))) := by
  simp only [encRho_ppCoef_expand V I σ, Finset.sum_mul, ← sum_ppCoef_encRho_ppoB_mul D hI,
    Finset.mul_sum, mul_assoc]
  calc _ = ∑ x : Q → Bool, ∑ a : I → Bool, ∑ b : I → Bool, ∑ z : Q → Bool,
        ppCoef σ a b * (ppCoef (encRho V I (ppoB a b)) x z * G x z) :=
        Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : I → Bool, ∑ x : Q → Bool, ∑ b : I → Bool, ∑ z : Q → Bool,
        ppCoef σ a b * (ppCoef (encRho V I (ppoB a b)) x z * G x z) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- **The record distribution on an encoded logical state**: the combination, with the
coefficients of the logical state `σ`, of the averages over the bits `t` of the non-logical
preparations of the encoding network of `D` of the record laws of the two-bit model from the
points the network prepares. -/
theorem recDistI_encRho_eq {Out : Type} (C : Circuit Out) {V : LinearCode F2 C.Q}
    (D : PivotBasis V) {I : Finset C.Q} (hI : I ⊆ D.piv) (σ : Matrix (I → F2) (I → F2) ℂ)
    (F : C.L → Fault) (r : C.L → Bool) :
    recDistI C (encRho V I σ) F r = (∑ a : I → Bool, ∑ b : I → Bool, ppCoef σ a b *
      (((2 : ℂ) ^ (Fintype.card C.Q - #I))⁻¹ * ∑ t : {q // q ∉ I} → Bool,
        (lawOf (fun ω => grecord C (ofF (Symp.x (encPointIn D I (toF a) (toF b) (toF t))))
          (ofF (Symp.z (encPointIn D I (toF a) (toF b) (toF t)))) F ω) r : ℂ))).re := by
  rw [recDistI_eq, sum_ppCoef_encRho_mul D hI σ]

/-- **The encoding preserves the trace.** -/
theorem trace_encRho (hI : I ⊆ D.piv) (σ : Matrix (I → F2) (I → F2) ℂ) :
    trace (encRho V I σ) = trace σ := by
  have h := sum_ppCoef_encRho_mul D hI σ fun _ _ => 1
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_bool] at h
  have hc : Fintype.card {q // q ∉ I} = Fintype.card Q - #I := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [hc, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)] at h
  simp only [mul_one] at h
  rw [trace_eq_sum_ppCoef, h, trace_eq_sum_ppCoef]

/-- **The encoding of a density matrix is a density matrix.** -/
theorem isDensity_encRho (hI : I ⊆ D.piv) {σ : Matrix (I → F2) (I → F2) ℂ}
    (hσ : MTower.IsDensity σ) : MTower.IsDensity (encRho V I σ) where
  psd := hσ.psd.mul_mul_conjTranspose_same (encIso V I)
  trace_eq := by rw [trace_encRho D hI, hσ.trace_eq]

omit [Fintype Q] in
/-- **The encoded `|+…+⟩` is the CSS state of the code**: the logical state `|+⟩^⊗I`, the CSS
state of the full code on `I`, is encoded into the CSS state of `V`. -/
theorem encRho_cssRho_top [Finite Q] (V : LinearCode F2 Q) (I : Finset Q) :
    encRho V I (cssRho ⊤) = cssRho V := by
  classical
  have hc : (Nat.card (⊤ : LinearCode F2 I) : ℂ) = 2 ^ #I := by
    rw [Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_coe, ZMod.card]
    push_cast
    rfl
  ext u v
  rw [encRho_apply, cssRho_apply, cssRho_apply, hc]
  simp only [Submodule.mem_top, and_self, ↓reduceIte]
  split_ifs
  · field_simp [natCard_code_ne_zero V]
  · rfl

/-! ### Pauli operators on an encoded logical state -/

/-- On the code, a vector `z` orthogonal to the non-logical basis vectors reads only the logical
coordinates: `z · w = ∑_{p ∈ I} (z · g_p) w_p` for `w ∈ V`. -/
theorem dotProduct_eq_logical (hI : I ⊆ D.piv) {z : Q → F2}
    (hz : ∀ p ∈ D.piv, p ∉ I → z ⬝ᵥ D.vec p = 0) {w : Q → F2} (hw : w ∈ V) :
    z ⬝ᵥ w = (fun p : I => z ⬝ᵥ D.vec p) ⬝ᵥ fun p : I => w p := by
  conv_lhs => rw [D.eq_sum w hw]
  rw [dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  rw [← Finset.sum_subset hI (fun p hp hpI => by rw [hz p hp hpI, mul_zero]),
    ← Finset.sum_coe_sort I, dotProduct]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

/-- **A Pauli operator preserving the code acts on the encoding as a logical Pauli operator**:
for `x ∈ V` and `z` orthogonal to the non-logical basis vectors `g_p`, `p ∈ piv \ I`,
`X^x Z^z E = E X^{x|_I} Z^{z'}` with `z'_p = z · g_p`. -/
theorem pmat_mul_encIso (hI : I ⊆ D.piv) {x z : Q → F2} (hx : x ∈ V)
    (hz : ∀ p ∈ D.piv, p ∉ I → z ⬝ᵥ D.vec p = 0) :
    pmat x z * encIso V I =
      encIso V I * pmat (fun p : I => x p) (fun p : I => z ⬝ᵥ D.vec p) := by
  classical
  ext u c
  have hL : (pmat x z * encIso V I) u c = F2.sign ℂ (z ⬝ᵥ (u + x)) * encIso V I (u + x) c := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (u + x)]
    · rw [pmat_apply, ite_eq_left (by rw [add_assoc, F2.vec_add_self, add_zero])]
    · intro k _ hk
      rw [pmat_apply, ite_eq_right, zero_mul]
      intro h
      exact hk (by rw [h, add_assoc, F2.vec_add_self, add_zero])
    · intro h
      exact absurd (mem_univ _) h
  have hR : (encIso V I * pmat (fun p : I => x p) (fun p : I => z ⬝ᵥ D.vec p)) u c =
      encIso V I u (c + fun p : I => x p) * F2.sign ℂ ((fun p : I => z ⬝ᵥ D.vec p) ⬝ᵥ c) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (c + fun p : I => x p)]
    · rw [pmat_apply, ite_eq_left rfl]
    · intro k _ hk
      rw [pmat_apply, ite_eq_right, mul_zero]
      exact hk
    · intro h
      exact absurd (mem_univ _) h
  rw [hL, hR, encIso_apply, encIso_apply]
  have hmem : u + x ∈ V ↔ u ∈ V :=
    ⟨fun h => by simpa [add_assoc, F2.vec_add_self] using V.add_mem h hx, fun h => V.add_mem h hx⟩
  have hiff : (fun p : I => (u + x) p) = c ↔ (fun p : I => u p) = c + fun p : I => x p := by
    have hres : (fun p : I => (u + x) p) = (fun p : I => u p) + fun p : I => x p := rfl
    rw [hres]
    constructor
    · rintro h
      rw [← h, add_assoc, F2.vec_add_self, add_zero]
    · rintro h
      rw [h, add_assoc, F2.vec_add_self, add_zero]
  by_cases hu : u ∈ V
  · by_cases hc : (fun p : I => u p) = c + fun p : I => x p
    · have hc' := hiff.2 hc
      rw [ite_eq_left ⟨hmem.2 hu, hc'⟩, ite_eq_left ⟨hu, hc⟩,
        dotProduct_eq_logical D hI hz (hmem.2 hu), hc']
      ring
    · rw [ite_eq_right fun h => hc (hiff.1 h.2), ite_eq_right fun h => hc h.2]
      simp
  · rw [ite_eq_right fun h => hu (hmem.1 h.1), ite_eq_right fun h => hu h.1]
    simp

/-- **A Pauli operator preserving the code conjugates the encoded state as its logical Pauli
operator conjugates the logical state.** -/
theorem pmat_conj_encRho (hI : I ⊆ D.piv) {x z : Q → F2} (hx : x ∈ V)
    (hz : ∀ p ∈ D.piv, p ∉ I → z ⬝ᵥ D.vec p = 0) (σ : Matrix (I → F2) (I → F2) ℂ) :
    pmat x z * encRho V I σ * (pmat x z)ᴴ =
      encRho V I (pmat (fun p : I => x p) (fun p : I => z ⬝ᵥ D.vec p) * σ *
        (pmat (fun p : I => x p) (fun p : I => z ⬝ᵥ D.vec p))ᴴ) := by
  have h := pmat_mul_encIso D hI hx hz
  have h' := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul] at h'
  calc pmat x z * encRho V I σ * (pmat x z)ᴴ =
      (pmat x z * encIso V I) * σ * ((encIso V I)ᴴ * (pmat x z)ᴴ) := by
        simp only [encRho, Matrix.mul_assoc]
    _ = _ := by
        rw [h, h']
        simp only [encRho, Matrix.mul_assoc]

/-- **The stabilizers fix the encoded state**: for `x ∈ V` vanishing on the logical pivots and
`z ∈ V^⊥`, `X^x Z^z E σ E† (X^x Z^z)† = E σ E†`. -/
theorem pmat_conj_encRho_of_stab (hI : I ⊆ D.piv) {x z : Q → F2} (hx : x ∈ V)
    (hx0 : ∀ p ∈ I, x p = 0) (hz : z ∈ V.dual) (σ : Matrix (I → F2) (I → F2) ℂ) :
    pmat x z * encRho V I σ * (pmat x z)ᴴ = encRho V I σ := by
  have hd : ∀ p ∈ D.piv, z ⬝ᵥ D.vec p = 0 := fun p hp => by
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 hz _ (D.vec_mem p hp)
  have h0 : (fun p : I => x p) = 0 := funext fun p => hx0 p p.property
  have h1 : (fun p : I => z ⬝ᵥ D.vec p) = 0 := funext fun p => hd p (hI p.property)
  have hone : pmat (0 : I → F2) 0 = 1 := by
    rw [pmat]
    exact map_one _
  rw [pmat_conj_encRho D hI hx (fun p hp _ => hd p hp) σ, h0, h1, hone, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one]

/-- **The logical Pauli operators**: `X̄^a Z̄^b`, with `X̄^a = X^{∑_{p ∈ I} a_p g_p}` and
`Z̄^b = Z^b` on the logical pivots, conjugates the encoded state as `X^a Z^b` conjugates the
logical state. -/
theorem pmat_conj_encRho_logical (hI : I ⊆ D.piv) (a b : I → F2)
    (σ : Matrix (I → F2) (I → F2) ℂ) :
    pmat (∑ p : I, a p • D.vec p) (extIn I b) * encRho V I σ *
        (pmat (∑ p : I, a p • D.vec p) (extIn I b))ᴴ =
      encRho V I (pmat a b * σ * (pmat a b)ᴴ) := by
  have hx : ∑ p : I, a p • D.vec p ∈ V :=
    V.sum_mem fun p _ => V.smul_mem _ (D.vec_mem p (hI p.property))
  have hz : ∀ p ∈ D.piv, p ∉ I → extIn I b ⬝ᵥ D.vec p = 0 := by
    intro p hp hpI
    rw [extIn_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun p' _ => ?_
    rw [D.vec_piv p hp p' (hI p'.property),
      ite_eq_right fun h : (p' : Q) = p => hpI (h ▸ p'.property), mul_zero]
  have hX : (fun p : I => (∑ p' : I, a p' • D.vec p') p) = a := by
    funext p
    rw [Finset.sum_apply, Finset.sum_eq_single p]
    · rw [Pi.smul_apply, D.vec_piv p (hI p.property) p (hI p.property), ite_eq_left rfl,
        smul_eq_mul, mul_one]
    · intro p' _ hp'
      rw [Pi.smul_apply, D.vec_piv p' (hI p'.property) p (hI p.property),
        ite_eq_right fun h => hp' (Subtype.ext h).symm, smul_zero]
    · simp
  have hZ : (fun p : I => extIn I b ⬝ᵥ D.vec p) = b := by
    funext p
    rw [extIn_dotProduct, dotProduct, Finset.sum_eq_single p]
    · rw [D.vec_piv p (hI p.property) p (hI p.property), ite_eq_left rfl, mul_one]
    · intro p' _ hp'
      rw [D.vec_piv p (hI p.property) p' (hI p'.property),
        ite_eq_right fun h => hp' (Subtype.ext h), mul_zero]
    · simp
  rw [pmat_conj_encRho D hI hx hz σ, hX, hZ]

end Encoded

/-! ### Encoded logical states on a family of blocks -/

section SigmaEncoded

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)] {V : ∀ i, LinearCode F2 (B i)} (D : ∀ i, PivotBasis (V i))
  {I : ∀ i, Finset (B i)}

open scoped Classical in
/-- **Feeding encoded logical states on a family of blocks**: summing a weight `G` against the
coefficients of the tensor product of the states `E_i σ_i E_i†` is the combination, with the
products of the coefficients of the logical states, of the averages of `G` over the points
prepared, block by block, by the encoding networks of the pivot bases `D i` from the bits `t` of
their non-logical preparations. -/
theorem sum_ppCoef_sigmaTensor_encRho_mul (hI : ∀ i, I i ⊆ (D i).piv)
    (σ : ∀ i, Matrix (I i → F2) (I i → F2) ℂ)
    (G : ((Σ i, B i) → Bool) → ((Σ i, B i) → Bool) → ℂ) :
    ∑ x, ∑ z, ppCoef (sigmaTensor fun i => encRho (V i) (I i) (σ i)) x z * G x z =
      ∑ a : ∀ i, I i → Bool, ∑ b : ∀ i, I i → Bool, (∏ i, ppCoef (σ i) (a i) (b i)) *
        (((2 : ℂ) ^ ∑ i, (Fintype.card (B i) - #(I i)))⁻¹ *
          ∑ t : ∀ i, {q // q ∉ I i} → Bool,
            G (fun q => ofF (Symp.x (encPointIn (D q.1) (I q.1) (toF (a q.1)) (toF (b q.1))
                (toF (t q.1)))) q.2)
              (fun q => ofF (Symp.z (encPointIn (D q.1) (I q.1) (toF (a q.1)) (toF (b q.1))
                (toF (t q.1)))) q.2)) := by
  have hc : ∀ x z : (Σ i, B i) → Bool,
      ppCoef (sigmaTensor fun i => encRho (V i) (I i) (σ i)) x z =
        ∑ a : ∀ i, I i → Bool, ∑ b : ∀ i, I i → Bool, (∏ i, ppCoef (σ i) (a i) (b i)) *
          ppCoef (sigmaTensor fun i => encRho (V i) (I i) (ppoB (a i) (b i))) x z := by
    intro x z
    rw [ppCoef_sigmaTensor]
    simp only [encRho_ppCoef_expand _ _ (σ _)]
    rw [Fintype.prod_sum]
    simp only [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [ppCoef_sigmaTensor, Finset.prod_mul_distrib]
  have hind : ∀ (a b : ∀ i, I i → Bool) (x z : (Σ i, B i) → Bool),
      ppCoef (sigmaTensor fun i => encRho (V i) (I i) (ppoB (a i) (b i))) x z =
        if ∀ i, toF (fun q => x ⟨i, q⟩) ∈ V i ∧
            (fun p : I i => toF (fun q => x ⟨i, q⟩) p) = toF (a i) ∧
            toF (fun q => z ⟨i, q⟩) + extIn (I i) (toF (b i)) ∈ (V i).dual then
          ((2 : ℂ) ^ ∑ i, (Fintype.card (B i) - #(I i)))⁻¹ else 0 := by
    intro a b x z
    rw [ppCoef_sigmaTensor]
    simp only [ppCoef_encRho_ppoB]
    rw [Fintype.prod_ite_zero, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have hpt : ∀ a b : ∀ i, I i → Bool, ∑ x, ∑ z,
      ppCoef (sigmaTensor fun i => encRho (V i) (I i) (ppoB (a i) (b i))) x z * G x z =
        ((2 : ℂ) ^ ∑ i, (Fintype.card (B i) - #(I i)))⁻¹ *
          ∑ t : ∀ i, {q // q ∉ I i} → Bool,
            G (fun q => ofF (Symp.x (encPointIn (D q.1) (I q.1) (toF (a q.1)) (toF (b q.1))
                (toF (t q.1)))) q.2)
              (fun q => ofF (Symp.z (encPointIn (D q.1) (I q.1) (toF (a q.1)) (toF (b q.1))
                (toF (t q.1)))) q.2) := by
    intro a b
    simp only [hind a b]
    refine sum_ite_mul_eq_sum_param _ _ G
      (fun (t : ∀ i, {q // q ∉ I i} → Bool) =>
        (fun q => ofF (Symp.x (encPointIn (D q.1) (I q.1) (toF (a q.1)) (toF (b q.1))
          (toF (t q.1)))) q.2,
        fun q => ofF (Symp.z (encPointIn (D q.1) (I q.1) (toF (a q.1)) (toF (b q.1))
          (toF (t q.1)))) q.2))
      (fun (x z : (Σ i, B i) → Bool) (i : ι) (q : {q // q ∉ I i}) =>
        if q.val ∈ (D i).piv then x ⟨i, q⟩ else z ⟨i, q⟩) (fun t i => ?_)
      (fun t => ?_) (fun x z h => ?_)
    · have hx : (toF fun q => ofF (Symp.x (encPointIn (D i) (I i) (toF (a i)) (toF (b i))
          (toF (t i)))) q) = Symp.x (encPointIn (D i) (I i) (toF (a i)) (toF (b i)) (toF (t i)))
          := toF_ofF _
      have hz : (toF fun q => ofF (Symp.z (encPointIn (D i) (I i) (toF (a i)) (toF (b i))
          (toF (t i)))) q) = Symp.z (encPointIn (D i) (I i) (toF (a i)) (toF (b i)) (toF (t i)))
          := toF_ofF _
      rw [hx, hz]
      exact encPointIn_spec (D i) (hI i) _ _ _
    · funext i
      exact sel_encPointIn (D i) (toF (a i)) (toF (b i)) (t i)
    · ext ⟨i, q⟩
      · simp only [encPointIn_sel (D i) (hI i) (h i), Symp.x_mk, ofF, toF_apply]
        cases x ⟨i, q⟩ <;> rfl
      · simp only [encPointIn_sel (D i) (hI i) (h i), Symp.z_mk, ofF, toF_apply]
        cases z ⟨i, q⟩ <;> rfl
  simp only [hc, Finset.sum_mul, ← hpt, Finset.mul_sum, mul_assoc]
  calc _ = ∑ x : (Σ i, B i) → Bool, ∑ a : ∀ i, I i → Bool, ∑ b : ∀ i, I i → Bool,
        ∑ z : (Σ i, B i) → Bool, (∏ i, ppCoef (σ i) (a i) (b i)) *
          (ppCoef (sigmaTensor fun i => encRho (V i) (I i) (ppoB (a i) (b i))) x z * G x z) :=
        Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : ∀ i, I i → Bool, ∑ x : (Σ i, B i) → Bool, ∑ b : ∀ i, I i → Bool,
        ∑ z : (Σ i, B i) → Bool, (∏ i, ppCoef (σ i) (a i) (b i)) *
          (ppCoef (sigmaTensor fun i => encRho (V i) (I i) (ppoB (a i) (b i))) x z * G x z) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm

end SigmaEncoded

end CSSInput
