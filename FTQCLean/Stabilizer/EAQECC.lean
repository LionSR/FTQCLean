/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual
import FTQCLean.ForMathlib.Coding.RankCertificate
import FTQCLean.ForMathlib.Symplectic.Basis
import FTQCLean.Stabilizer.Bounds
import FTQCLean.Stabilizer.CSS
import FTQCLean.Stabilizer.Hilbert.Detection
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Entanglement-Assisted Quantum Error-Correcting Codes (EAQECCs)

An *entanglement-assisted quantum error-correcting code* (EAQECC) on Alice's `n` qubits `ι` is
specified by an arbitrary binary symplectic subspace `V : Submodule F2 (Symp ι F2)`—not assumed
to be isotropic—representing a possibly non-abelian set of Pauli check generators on Alice's
qubits.

By the **Darboux / symplectic Gram–Schmidt decomposition** over `F2`, the standard symplectic form
descends to a nondegenerate alternating bilinear form on the quotient `V / (V ⊓ V^⊥)`. Hence
`dim V - dim (V ⊓ V^⊥) = 2 * c` is always even, and `V` admits a canonical basis consisting of
`s = dim (V ⊓ V^⊥)` isotropic generators `g_1, …, g_s` spanning the isotropic radical
`Symp.radical V = V ⊓ V^⊥`, together with `c` mutually orthogonal hyperbolic pairs
`(p_1, q_1), …, (p_c, q_c)` satisfying `form (p_i) (q_j) = δ_{ij}`.

In the **Brun–Devetak–Hsieh construction**, sharing `c` maximally entangled pairs (ebits) with Bob
(whose half-ebits are assumed noiseless) allows each hyperbolic pair `(p_j, q_j)` to be extended
to commuting operators `(p_j ⊗ X_j, q_j ⊗ Z_j)` on `ι ⊕ Fin c` while extending each isotropic
generator `g_k` by `I` on Bob. This produces an ordinary abelian stabilizer code
`EAQECC.extendedStabCode C : StabCode (ι ⊕ Fin c)` of rank `s + 2 * c = dim V`, encoding
`k = (n + c) - (s + 2 * c) = n - s - c` logical qubits. An Alice-only error `E` is detectable by
the extended code if and only if its symplectic vector lies in `Symp.radical V` or outside
`Symp.dual V`.

We also establish:
* the **EA quantum Singleton bound** `k + 2 (d - 1) ≤ n + c` for `2 (d - 1) ≤ n` and the
  **Grassl–Huber–Winter bound** `k ≤ c` for `n < 2 (d - 1)`, proved via a pure-symplectic erasure
  cleaning argument on the extended stabilizer code;
* the **nondegenerate EA quantum Hamming bound**
  `∑_{j ≤ t} C(n, j) 3^j ≤ 2^(n - k + c)`;
* the **EA-CSS construction** from arbitrary binary parity-check matrices `HX`, `HZ` without any
  dual-containment condition `HX * HZᵀ = 0`, with exact ebit count `c = rank (HX * HZᵀ)` and
  `k + rank HX + rank HZ = n + rank (HX * HZᵀ)`;
* two certified concrete EAQECCs:
  1. `EA4131` (`[[4, 1, 3; 1]]`), the 4-qubit 1-ebit distance-3 Brun–Devetak–Hsieh code beating
     the unassisted 5-qubit minimum length and saturating the EA Singleton bound;
  2. `EA3132` (`[[3, 1, 3; 2]]`), the 3-qubit 2-ebit distance-3 EA-CSS code built from two copies
     of the `[3, 1, 3]` repetition code, with `V^⊥ = span {XXX, ZZZ}`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 9.4; T. Brun, I. Devetak, and M.-H. Hsieh, *Correcting Quantum Errors with
Entanglement*, Science 314 (2006), 436–439 (`quant-ph/0608027`); M. Grassl, F. Huber, and
A. Winter, *Entropic Proofs of Singleton Bounds for Quantum Error-Correcting Codes*, IEEE Trans.
Inf. Theory 68 (2022), 3942–3950 (`arXiv:2010.07902`).

## Main definitions

* `Symp.radical`: the isotropic radical `V ⊓ Symp.dual V`.
* `Symp.ebitNum`: the exact number of ebits `(dim V - dim (V ⊓ V^⊥)) / 2`.
* `Symp.DarbouxBasis`: a canonical Darboux / symplectic Gram–Schmidt basis of `V`.
* `Symp.embedAlice`, `Pauli.embedAlice`: embeddings of Alice-only vectors and Pauli operators into
  the joint Alice + Bob register `ι ⊕ κ`.
* `EAQECC`: an entanglement-assisted stabilizer code on Alice's qubits `ι`.
* `EAQECC.ebits`, `EAQECC.isoRank`, `EAQECC.rank`, `EAQECC.numLogical`: parameters `c, s, r, k`.
* `EAQECC.extendedStabCode`: the Brun–Devetak–Hsieh abelian stabilizer code on `ι ⊕ Fin c`.
* `EAQECC.DetectsPaulis`, `EAQECC.CorrectsPaulis`, `EAQECC.DistGE`, `EAQECC.distance`,
  `EAQECC.IsDegenerate`, `EAQECC.IsDegenerateFor`: EA detection, correction, distance, and
  degeneracy.
* `EAQECC.ofCSS`, `EAQECC.ofCSSCheck`: EA-CSS codes from arbitrary classical codes or check
  matrices.
* `EA4131.code`, `EA3132.code`: certified `[[4, 1, 3; 1]]` and `[[3, 1, 3; 2]]` EAQECCs.

## Main statements

* `Symp.exists_darboux_basis`, `Symp.even_finrank_sub_radical`, `Symp.ebitNum_eq_zero_iff`:
  Darboux canonical decomposition over `F2`.
* `EAQECC.isoRank_add_two_mul_ebits`, `EAQECC.finrank_le_card_add_ebits`,
  `EAQECC.numLogical_add_isoRank_add_ebits`, `EAQECC.numLogical_add_finrank`:
  Brun–Devetak–Hsieh dimension identities.
* `EAQECC.rank_extendedStabCode`, `EAQECC.numLogical_extendedStabCode`,
  `EAQECC.embedAlice_detectable_iff`, `EAQECC.toMatrix_embedAlice_mem_detectable_iff`,
  `EAQECC.distGE_iff_extendedCodeSpace`: properties of the extended stabilizer code and exact
  equivalence with Hilbert-space detectability of Alice-only errors.
* `EAQECC.singleton_bound`, `EAQECC.numLogical_le_ebits_of_lt_two_mul`, `EAQECC.hamming_bound`:
  EA Singleton, Grassl–Huber–Winter, and nondegenerate Hamming bounds.
* `EAQECC.eaCSS_ebits_eq_rank`, `EAQECC.eaCSS_numLogical_add`, `EAQECC.eaCSS_distGE_iff`:
  EA-CSS ebit count, dimension formula, and `X`/`Z` distance decoupling.
* `EA4131.distance_code`, `EA4131.singleton_bound_eq`, `EA3132.distance_code`,
  `EA3132.singleton_bound_eq`: certified parameters and bound saturation.
-/

open Finset Matrix Module
open LinearMap (BilinForm)

/-! ## Part 1: Darboux / Symplectic Gram–Schmidt Canonical Decomposition over `F2` -/

namespace Symp

section Darboux

variable {ι : Type*} [Fintype ι]

/-- The isotropic radical `V ⊓ V^⊥` of a subspace `V` of the binary symplectic space `Symp ι F2`.
It consists of the symplectic classes in `V` that commute with every element of `V`. -/
def radical (V : Submodule F2 (Symp ι F2)) : Submodule F2 (Symp ι F2) :=
  V ⊓ Symp.dual V

theorem mem_radical {V : Submodule F2 (Symp ι F2)} {v : Symp ι F2} :
    v ∈ radical V ↔ v ∈ V ∧ v ∈ Symp.dual V :=
  Iff.rfl

theorem radical_le (V : Submodule F2 (Symp ι F2)) : radical V ≤ V :=
  inf_le_left

theorem radical_le_dual (V : Submodule F2 (Symp ι F2)) : radical V ≤ Symp.dual V :=
  inf_le_right

/-- The isotropic radical of any subspace is isotropic. -/
theorem isIsotropic_radical (V : Submodule F2 (Symp ι F2)) : Symp.IsIsotropic (radical V) :=
  Symp.isIsotropic_iff.2 fun _ hv _ hw => hw.2 _ hv.1

/-- A subspace coincides with its isotropic radical if and only if it is isotropic. -/
theorem radical_eq_self_iff {V : Submodule F2 (Symp ι F2)} :
    radical V = V ↔ Symp.IsIsotropic V := by
  rw [radical, inf_eq_left, Symp.isIsotropic_iff_le_dual]

/-- A subspace and its symplectic dual share the same isotropic radical. -/
@[simp] theorem radical_dual (V : Submodule F2 (Symp ι F2)) :
    radical (Symp.dual V) = radical V := by
  rw [radical, radical, Symp.dual_dual, inf_comm]

/-- The symplectic dual of the isotropic radical is `V ⊔ V^⊥`. -/
theorem dual_radical (V : Submodule F2 (Symp ι F2)) :
    Symp.dual (radical V) = V ⊔ Symp.dual V := by
  rw [radical, Symp.dual,
    BilinForm.orthogonal_inf_of_nondegenerate Symp.form_nondegenerate Symp.form_isRefl]
  change Symp.dual V ⊔ Symp.dual (Symp.dual V) = V ⊔ Symp.dual V
  rw [Symp.dual_dual, sup_comm]

/-- The isotropic radical viewed as a submodule of `V`. -/
def radicalSub (V : Submodule F2 (Symp ι F2)) : Submodule F2 V :=
  (radical V).comap V.subtype

theorem mem_radicalSub {V : Submodule F2 (Symp ι F2)} {v : V} :
    v ∈ radicalSub V ↔ (v : Symp ι F2) ∈ radical V :=
  Iff.rfl

/-- `radicalSub V` is linearly isomorphic to `radical V`. -/
def radicalSubEquiv (V : Submodule F2 (Symp ι F2)) : radicalSub V ≃ₗ[F2] radical V where
  toFun v := ⟨v.val.val, v.property⟩
  invFun v := ⟨⟨v.val, radical_le V v.property⟩, v.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_radicalSub (V : Submodule F2 (Symp ι F2)) :
    finrank F2 (radicalSub V) = finrank F2 (radical V) :=
  (radicalSubEquiv V).finrank_eq

theorem finrank_quotient_radicalSub (V : Submodule F2 (Symp ι F2)) :
    finrank F2 (V ⧸ radicalSub V) = finrank F2 V - finrank F2 (radical V) := by
  have h := Submodule.finrank_quotient_add_finrank (radicalSub V)
  rw [finrank_radicalSub] at h
  omega

/-- The alternating bilinear form induced by `Symp.form` on the quotient `V / (V ⊓ V^⊥)`. -/
def quotientForm (V : Submodule F2 (Symp ι F2)) : BilinForm F2 (V ⧸ radicalSub V) :=
  let liftRow (v : V) : (V ⧸ radicalSub V) →ₗ[F2] F2 :=
    (radicalSub V).liftQ ((Symp.form v.val).comp V.subtype) fun w hw => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
      exact hw.2 v.val v.property
  let leftMap : V →ₗ[F2] ((V ⧸ radicalSub V) →ₗ[F2] F2) :=
    { toFun := liftRow
      map_add' := fun v₁ v₂ => LinearMap.ext fun q =>
        Submodule.Quotient.induction_on (radicalSub V) q fun w => by
          change Symp.form (v₁.val + v₂.val) w.val = Symp.form v₁.val w.val + Symp.form v₂.val w.val
          simp
      map_smul' := fun a v => LinearMap.ext fun q =>
        Submodule.Quotient.induction_on (radicalSub V) q fun w => by
          change Symp.form (a • v.val) w.val = a * Symp.form v.val w.val
          simp }
  (radicalSub V).liftQ leftMap fun v hv => by
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun q => Submodule.Quotient.induction_on (radicalSub V) q fun w => ?_
    change Symp.form v.val w.val = 0
    exact Symp.form_eq_zero_comm.1 (hv.2 w.val w.property)

@[simp] theorem quotientForm_mk (V : Submodule F2 (Symp ι F2)) (v w : V) :
    quotientForm V (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) = Symp.form v.val w.val :=
  rfl

/-- The induced form on `V / (V ⊓ V^⊥)` is alternating. -/
theorem quotientForm_isAlt (V : Submodule F2 (Symp ι F2)) : (quotientForm V).IsAlt := fun q =>
  Submodule.Quotient.induction_on (radicalSub V) q fun v => by
    rw [quotientForm_mk, Symp.form_self]

/-- The induced form on `V / (V ⊓ V^⊥)` is nondegenerate. -/
theorem quotientForm_nondegenerate (V : Submodule F2 (Symp ι F2)) :
    (quotientForm V).Nondegenerate := by
  have hsep : (quotientForm V).SeparatingLeft := fun q hq =>
    Submodule.Quotient.induction_on (radicalSub V) q (fun v hv => by
      rw [Submodule.Quotient.mk_eq_zero, mem_radicalSub, mem_radical]
      refine ⟨v.property, Symp.mem_dual'.2 fun w hw => ?_⟩
      simpa [quotientForm_mk] using hv (Submodule.Quotient.mk ⟨w, hw⟩)) hq
  exact ((quotientForm_isAlt V).isRefl.nondegenerate_iff_separatingLeft).2 hsep

/-- For any subspace `V` of `Symp ι F2`, the codimension `dim V - dim (V ⊓ V^⊥)` of the isotropic
radical inside `V` is always even. -/
theorem even_finrank_sub_radical (V : Submodule F2 (Symp ι F2)) :
    Even (finrank F2 V - finrank F2 (radical V)) := by
  rw [← finrank_quotient_radicalSub V]
  exact (quotientForm_isAlt V).even_finrank_of_nondegenerate (quotientForm_nondegenerate V)

/-- The exact number of shared ebits required to make `V` abelian:
`ebitNum V = (dim V - dim (V ⊓ V^⊥)) / 2`. -/
noncomputable def ebitNum (V : Submodule F2 (Symp ι F2)) : ℕ :=
  (finrank F2 V - finrank F2 (radical V)) / 2

theorem finrank_radical_le (V : Submodule F2 (Symp ι F2)) :
    finrank F2 (radical V) ≤ finrank F2 V :=
  Submodule.finrank_mono (radical_le V)

/-- Dimension decomposition: `dim V = dim (V ⊓ V^⊥) + 2 * ebitNum V`. -/
theorem finrank_eq_radical_add_two_mul_ebitNum (V : Submodule F2 (Symp ι F2)) :
    finrank F2 V = finrank F2 (radical V) + 2 * ebitNum V := by
  obtain ⟨m, hm⟩ := even_finrank_sub_radical V
  have hle := finrank_radical_le V
  rw [ebitNum]
  omega

/-- A subspace requires zero ebits if and only if it is isotropic. -/
theorem ebitNum_eq_zero_iff {V : Submodule F2 (Symp ι F2)} :
    ebitNum V = 0 ↔ Symp.IsIsotropic V := by
  have hdim := finrank_eq_radical_add_two_mul_ebitNum V
  rw [← radical_eq_self_iff]
  constructor
  · intro h0
    rw [h0, mul_zero, add_zero] at hdim
    exact Submodule.eq_of_le_of_finrank_eq (radical_le V) hdim.symm
  · intro hEq
    have hfr : finrank F2 (radical V) = finrank F2 V := by rw [hEq]
    omega

/-- For any subspace `V` of `Symp ι F2`, `dim (V ⊓ V^⊥) + ebitNum V ≤ |ι|`. -/
theorem finrank_radical_add_ebitNum_le (V : Submodule F2 (Symp ι F2)) :
    finrank F2 (radical V) + ebitNum V ≤ Fintype.card ι := by
  have h1 := finrank_eq_radical_add_two_mul_ebitNum V
  have h2 := Symp.finrank_add_finrank_dual V
  have h3 : finrank F2 (radical V) ≤ finrank F2 (Symp.dual V) :=
    Submodule.finrank_mono (radical_le_dual V)
  omega

/-- For any subspace `V` of `Symp ι F2`, `dim V ≤ |ι| + ebitNum V`. -/
theorem finrank_le_card_add_ebitNum (V : Submodule F2 (Symp ι F2)) :
    finrank F2 V ≤ Fintype.card ι + ebitNum V := by
  have h1 := finrank_eq_radical_add_two_mul_ebitNum V
  have h2 := finrank_radical_add_ebitNum_le V
  omega

/-- The ebit number never exceeds the number of Alice qubits. -/
theorem ebitNum_le_card (V : Submodule F2 (Symp ι F2)) : ebitNum V ≤ Fintype.card ι := by
  have h := finrank_radical_add_ebitNum_le V
  omega

/-- A canonical Darboux / symplectic Gram–Schmidt basis of a subspace `V ≤ Symp ι F2`:
`s` isotropic basis vectors `iso` spanning `V ⊓ V^⊥`, together with `c` mutually orthogonal
hyperbolic pairs `(hypX, hypZ)` in `V` satisfying `form (hypX i) (hypZ j) = δ_{ij}`. -/
structure DarbouxBasis (V : Submodule F2 (Symp ι F2)) (s c : ℕ) where
  /-- The `s` isotropic basis vectors spanning `V ⊓ V^⊥`. -/
  iso : Fin s → Symp ι F2
  /-- The first halves of the `c` hyperbolic pairs in `V`. -/
  hypX : Fin c → Symp ι F2
  /-- The second halves of the `c` hyperbolic pairs in `V`. -/
  hypZ : Fin c → Symp ι F2
  /-- Each isotropic generator belongs to `V ⊓ V^⊥`. -/
  iso_mem_radical : ∀ k, iso k ∈ radical V
  /-- Each `hypX i` belongs to `V`. -/
  hypX_mem : ∀ i, hypX i ∈ V
  /-- Each `hypZ i` belongs to `V`. -/
  hypZ_mem : ∀ i, hypZ i ∈ V
  /-- The isotropic generators are pairwise orthogonal. -/
  form_iso_iso : ∀ k l, Symp.form (iso k) (iso l) = 0
  /-- The `hypX` generators are pairwise orthogonal. -/
  form_hypX_hypX : ∀ i j, Symp.form (hypX i) (hypX j) = 0
  /-- The `hypZ` generators are pairwise orthogonal. -/
  form_hypZ_hypZ : ∀ i j, Symp.form (hypZ i) (hypZ j) = 0
  /-- Each `hypX i` anticommutes with `hypZ i` and commutes with `hypZ j` for `j ≠ i`. -/
  form_hypX_hypZ : ∀ i j, Symp.form (hypX i) (hypZ j) = if i = j then 1 else 0
  /-- The `hypX` generators are orthogonal to all isotropic generators. -/
  form_hypX_iso : ∀ i k, Symp.form (hypX i) (iso k) = 0
  /-- The `hypZ` generators are orthogonal to all isotropic generators. -/
  form_hypZ_iso : ∀ i k, Symp.form (hypZ i) (iso k) = 0
  /-- The isotropic generators span `V ⊓ V^⊥`. -/
  span_iso : Submodule.span F2 (Set.range iso) = radical V
  /-- All `s + 2 * c` generators together are linearly independent. -/
  linearIndependent : LinearIndependent F2 (Sum.elim iso (Sum.elim hypX hypZ))
  /-- All `s + 2 * c` generators together span `V`. -/
  span_eq : Submodule.span F2 (Set.range (Sum.elim iso (Sum.elim hypX hypZ))) = V

namespace DarbouxBasis

variable {V : Submodule F2 (Symp ι F2)} {s c : ℕ}

theorem form_hypZ_hypX (B : DarbouxBasis V s c) (i j : Fin c) :
    Symp.form (B.hypZ i) (B.hypX j) = if i = j then 1 else 0 := by
  by_cases hij : i = j <;> simp [Symp.form_comm, B.form_hypX_hypZ, hij, eq_comm]

theorem form_iso_hypX (B : DarbouxBasis V s c) (k : Fin s) (i : Fin c) :
    Symp.form (B.iso k) (B.hypX i) = 0 := by
  rw [Symp.form_comm, B.form_hypX_iso]

theorem form_iso_hypZ (B : DarbouxBasis V s c) (k : Fin s) (i : Fin c) :
    Symp.form (B.iso k) (B.hypZ i) = 0 := by
  rw [Symp.form_comm, B.form_hypZ_iso]

/-- The isotropic generators in a Darboux basis are linearly independent. -/
theorem linearIndependent_iso (B : DarbouxBasis V s c) : LinearIndependent F2 B.iso :=
  B.linearIndependent.comp Sum.inl Sum.inl_injective

/-- The `s + c` vectors `iso` and `hypX` span an isotropic subspace of dimension `s + c`. -/
theorem isIsotropic_span_iso_hypX (B : DarbouxBasis V s c) :
    Symp.IsIsotropic (Submodule.span F2 (Set.range (Sum.elim B.iso B.hypX))) := by
  rw [Symp.IsIsotropic, BilinForm.isTotallyIsotropic_span_iff]
  rintro _ ⟨k | i, rfl⟩ _ ⟨l | j, rfl⟩
  · exact B.form_iso_iso k l
  · exact B.form_iso_hypX k j
  · exact B.form_hypX_iso i l
  · exact B.form_hypX_hypX i j

/-- The total dimension of `V` equals `s + 2 * c`. -/
theorem finrank_eq (B : DarbouxBasis V s c) : finrank F2 V = s + 2 * c := by
  rw [← B.span_eq, finrank_span_eq_card B.linearIndependent, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- The number of isotropic generators equals `dim (V ⊓ V^⊥)`. -/
theorem iso_card_eq (B : DarbouxBasis V s c) : s = finrank F2 (radical V) := by
  rw [← B.span_iso, finrank_span_eq_card B.linearIndependent_iso, Fintype.card_fin]

/-- The number of hyperbolic pairs equals `ebitNum V`. -/
theorem hyp_card_eq (B : DarbouxBasis V s c) : c = ebitNum V := by
  have h1 := B.finrank_eq
  have h2 := B.iso_card_eq
  have h3 := finrank_eq_radical_add_two_mul_ebitNum V
  omega

/-- Construct a `DarbouxBasis` directly from a linearly independent family satisfying the Darboux
symplectic relations; the radical characterization `span iso = V ⊓ V^⊥` is deduced
automatically. -/
def ofRelations {s c : ℕ} (iso : Fin s → Symp ι F2) (hypX hypZ : Fin c → Symp ι F2)
    (hii : ∀ k l, Symp.form (iso k) (iso l) = 0)
    (hxx : ∀ i j, Symp.form (hypX i) (hypX j) = 0)
    (hzz : ∀ i j, Symp.form (hypZ i) (hypZ j) = 0)
    (hxz : ∀ i j, Symp.form (hypX i) (hypZ j) = if i = j then 1 else 0)
    (hxi : ∀ i k, Symp.form (hypX i) (iso k) = 0)
    (hzi : ∀ i k, Symp.form (hypZ i) (iso k) = 0)
    (hli : LinearIndependent F2 (Sum.elim iso (Sum.elim hypX hypZ))) :
    DarbouxBasis (Submodule.span F2 (Set.range (Sum.elim iso (Sum.elim hypX hypZ)))) s c := by
  set V := Submodule.span F2 (Set.range (Sum.elim iso (Sum.elim hypX hypZ)))
  have hisoV : ∀ k, iso k ∈ V := fun k => Submodule.subset_span ⟨Sum.inl k, rfl⟩
  have hXV : ∀ i, hypX i ∈ V := fun i => Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩
  have hZV : ∀ i, hypZ i ∈ V := fun i => Submodule.subset_span ⟨Sum.inr (Sum.inr i), rfl⟩
  have hisoRad : ∀ k, iso k ∈ radical V := by
    intro k
    refine ⟨hisoV k, Symp.mem_dual.2 fun w hw => ?_⟩
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨l | (i | i), rfl⟩
      · exact hii l k
      · exact hxi i k
      · exact hzi i k
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
    | smul _ _ _ h₁ => simp [h₁]
  have hspanIso : Submodule.span F2 (Set.range iso) = radical V := by
    refine le_antisymm (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hisoRad k)) ?_
    intro v hv
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hv.1
    have hsplit : v = (∑ k : Fin s, f (Sum.inl k) • iso k) +
        (∑ i : Fin c, f (Sum.inr (Sum.inl i)) • hypX i) +
        (∑ i : Fin c, f (Sum.inr (Sum.inr i)) • hypZ i) := by
      rw [← hf, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
      rfl
    have hfx : ∀ j : Fin c, f (Sum.inr (Sum.inl j)) = 0 := by
      intro j
      have h0 : Symp.form (hypZ j) v = 0 := Symp.mem_dual.1 hv.2 (hypZ j) (hZV j)
      rw [hsplit] at h0
      simp only [map_add, map_sum, map_smul, smul_eq_mul, hzi, hzz, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero] at h0
      have hzx : ∀ i : Fin c, Symp.form (hypZ j) (hypX i) = if i = j then 1 else 0 := fun i => by
        rw [Symp.form_comm, hxz]
      simp only [hzx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at h0
      exact h0
    have hfz : ∀ j : Fin c, f (Sum.inr (Sum.inr j)) = 0 := by
      intro j
      have h0 : Symp.form (hypX j) v = 0 := Symp.mem_dual.1 hv.2 (hypX j) (hXV j)
      rw [hsplit] at h0
      simp only [map_add, map_sum, map_smul, smul_eq_mul, hxi, hxx, mul_zero,
        Finset.sum_const_zero, zero_add] at h0
      simp only [hxz, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at h0
      exact h0
    rw [hsplit]
    simp only [hfx, hfz, zero_smul, Finset.sum_const_zero, add_zero]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact
    { iso := iso
      hypX := hypX
      hypZ := hypZ
      iso_mem_radical := hisoRad
      hypX_mem := hXV
      hypZ_mem := hZV
      form_iso_iso := hii
      form_hypX_hypX := hxx
      form_hypZ_hypZ := hzz
      form_hypX_hypZ := hxz
      form_hypX_iso := hxi
      form_hypZ_iso := hzi
      span_iso := hspanIso
      linearIndependent := hli
      span_eq := rfl }

end DarbouxBasis

/-- Existence of a canonical Darboux basis of any subspace `V ≤ Symp ι F2`, with exact parameters
`s = dim (V ⊓ V^⊥)` and `c = ebitNum V`. -/
theorem exists_darbouxBasis (V : Submodule F2 (Symp ι F2)) :
    Nonempty (DarbouxBasis V (finrank F2 (radical V)) (ebitNum V)) := by
  let bIso := Module.finBasis F2 (radical V)
  let g : Fin (finrank F2 (radical V)) → Symp ι F2 := fun k => (bIso k).val
  have hgRad : ∀ k, g k ∈ radical V := fun k => (bIso k).property
  have hgLI : LinearIndependent F2 g :=
    bIso.linearIndependent.map' (radical V).subtype (radical V).ker_subtype
  have hgSpan : Submodule.span F2 (Set.range g) = radical V := by
    have hfun : g = (radical V).subtype ∘ bIso := rfl
    rw [hfun, Set.range_comp, Submodule.span_image, bIso.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  obtain ⟨m, qx, qz, hfam, hdim⟩ :=
    BilinForm.exists_isSymplecticFamily_basis (quotientForm_nondegenerate V) (quotientForm_isAlt V)
  obtain rfl : m = ebitNum V := by
    rw [finrank_quotient_radicalSub V, finrank_eq_radical_add_two_mul_ebitNum V] at hdim
    omega
  choose vp hvp using fun i => Submodule.Quotient.mk_surjective (radicalSub V) (qx i)
  choose vq hvq using fun i => Submodule.Quotient.mk_surjective (radicalSub V) (qz i)
  let p : Fin (ebitNum V) → Symp ι F2 := fun i => (vp i).val
  let q : Fin (ebitNum V) → Symp ι F2 := fun i => (vq i).val
  have hpp : ∀ i j, Symp.form (p i) (p j) = 0 := fun i j => by
    rw [← quotientForm_mk V (vp i) (vp j), hvp, hvp]
    exact hfam.apply_x_x i j
  have hqq : ∀ i j, Symp.form (q i) (q j) = 0 := fun i j => by
    rw [← quotientForm_mk V (vq i) (vq j), hvq, hvq]
    exact hfam.apply_z_z i j
  have hqp : ∀ i j, Symp.form (q i) (p j) = if i = j then 1 else 0 := fun i j => by
    rw [← quotientForm_mk V (vq i) (vp j), hvq, hvp]
    exact hfam.apply_z_x i j
  have hpq : ∀ i j, Symp.form (p i) (q j) = if i = j then 1 else 0 := fun i j => by
    rw [Symp.form_comm, hqp]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hpg : ∀ i k, Symp.form (p i) (g k) = 0 := fun i k =>
    (hgRad k).2 (p i) (vp i).property
  have hqg : ∀ i k, Symp.form (q i) (g k) = 0 := fun i k =>
    (hgRad k).2 (q i) (vq i).property
  have hgg : ∀ k l, Symp.form (g k) (g l) = 0 := fun k l =>
    (hgRad l).2 (g k) (radical_le V (hgRad k))
  have hli : LinearIndependent F2 (Sum.elim g (Sum.elim p q)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hsplit : (∑ k, f (Sum.inl k) • g k) +
        (∑ i, f (Sum.inr (Sum.inl i)) • p i) +
        (∑ i, f (Sum.inr (Sum.inr i)) • q i) = 0 := by
      have h1 := hf
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc] at h1
      exact h1
    have hfp : ∀ j, f (Sum.inr (Sum.inl j)) = 0 := by
      intro j
      have h0 := congrArg (Symp.form (q j)) hsplit
      simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul, hqg, hqq, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero] at h0
      simp only [hqp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at h0
      exact h0
    have hfq : ∀ j, f (Sum.inr (Sum.inr j)) = 0 := by
      intro j
      have h0 := congrArg (Symp.form (p j)) hsplit
      simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul, hpg, hpp, mul_zero,
        Finset.sum_const_zero, zero_add] at h0
      simp only [hpq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at h0
      exact h0
    have hfg : ∀ k, f (Sum.inl k) = 0 := by
      have h0 : ∑ k, f (Sum.inl k) • g k = 0 := by
        simpa [hfp, hfq] using hsplit
      exact Fintype.linearIndependent_iff.1 hgLI _ h0
    rintro (k | (i | i))
    · exact hfg k
    · exact hfp i
    · exact hfq i
  have hspan_le : Submodule.span F2 (Set.range (Sum.elim g (Sum.elim p q))) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨k | (i | i), rfl⟩
    · exact radical_le V (hgRad k)
    · exact (vp i).property
    · exact (vq i).property
  have hspan_eq : Submodule.span F2 (Set.range (Sum.elim g (Sum.elim p q))) = V := by
    refine Submodule.eq_of_le_of_finrank_eq hspan_le ?_
    rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, finrank_eq_radical_add_two_mul_ebitNum V]
    omega
  exact ⟨{
    iso := g
    hypX := p
    hypZ := q
    iso_mem_radical := hgRad
    hypX_mem := fun i => (vp i).property
    hypZ_mem := fun i => (vq i).property
    form_iso_iso := hgg
    form_hypX_hypX := hpp
    form_hypZ_hypZ := hqq
    form_hypX_hypZ := hpq
    form_hypX_iso := hpg
    form_hypZ_iso := hqg
    span_iso := hgSpan
    linearIndependent := hli
    span_eq := hspan_eq }⟩

/-- **Symplectic Gram–Schmidt / Darboux Theorem over `F2`**: every subspace `V ≤ Symp ι F2`
admits a canonical basis consisting of `s = dim (V ⊓ V^⊥)` isotropic vectors `g` spanning
`V ⊓ V^⊥` and `c = ebitNum V` hyperbolic pairs `(p, q)` in `V` with
`form (p i) (q j) = δ_{ij}`, yielding `dim V = s + 2 * c`. -/
theorem exists_darboux_basis (V : Submodule F2 (Symp ι F2)) :
    ∃ (s c : ℕ) (g : Fin s → Symp ι F2) (p q : Fin c → Symp ι F2),
      (∀ k, g k ∈ radical V) ∧
      (∀ i, p i ∈ V ∧ q i ∈ V) ∧
      Submodule.span F2 (Set.range g) = radical V ∧
      (∀ i j, Symp.form (p i) (p j) = 0) ∧
      (∀ i j, Symp.form (q i) (q j) = 0) ∧
      (∀ i j, Symp.form (p i) (q j) = if i = j then 1 else 0) ∧
      (∀ i k, Symp.form (p i) (g k) = 0 ∧ Symp.form (q i) (g k) = 0) ∧
      LinearIndependent F2 (Sum.elim g (Sum.elim p q)) ∧
      Submodule.span F2 (Set.range (Sum.elim g (Sum.elim p q))) = V ∧
      finrank F2 V = s + 2 * c := by
  obtain ⟨B⟩ := exists_darbouxBasis V
  exact ⟨finrank F2 (radical V), ebitNum V, B.iso, B.hypX, B.hypZ,
    B.iso_mem_radical, fun i => ⟨B.hypX_mem i, B.hypZ_mem i⟩,
    B.span_iso, B.form_hypX_hypX, B.form_hypZ_hypZ, B.form_hypX_hypZ,
    fun i k => ⟨B.form_hypX_iso i k, B.form_hypZ_iso i k⟩,
    B.linearIndependent, B.span_eq, B.finrank_eq⟩

/-! ### Support duality and pure-symplectic erasure Singleton lemma -/

/-- The symplectic dual of the subspace of vectors supported on `s` is the subspace of vectors
supported on `sᶜ`. -/
theorem dual_supported_eq (s : Set ι) :
    Symp.dual (Symp.supported s : Submodule F2 (Symp ι F2)) = Symp.supported sᶜ := by
  classical
  refine le_antisymm ?_ ?_
  · intro w hw i hi
    have his : i ∈ s := by simpa using hi
    have hZ : Symp.mk (0 : ι → F2) (Pi.single i 1) ∈ Symp.supported s := by
      intro j hj
      have hji : j ≠ i := fun h => hj (h ▸ his)
      simp [hji]
    have hX : Symp.mk (Pi.single i (1 : F2)) 0 ∈ Symp.supported s := by
      intro j hj
      have hji : j ≠ i := fun h => hj (h ▸ his)
      simp [hji]
    have hx0 := Symp.mem_dual.1 hw _ hZ
    have hz0 := Symp.mem_dual.1 hw _ hX
    simp only [Symp.form_apply, Symp.x_mk, Symp.z_mk, zero_dotProduct, sub_zero, zero_sub,
      F2.neg_eq, single_dotProduct, one_mul, Symp.x_apply, Symp.z_apply] at hx0 hz0
    exact ⟨hx0, hz0⟩
  · intro w hw v hv
    exact Symp.form_eq_zero_of_disjoint disjoint_compl_right hv hw

omit [Fintype ι] in
/-- Linear isomorphism between vectors supported on a finite subset `S` and `Symp S K`, over any
field `K`. -/
def supportedEquiv {K : Type*} [Field K] [DecidableEq ι] (S : Finset ι) :
    (Symp.supported (S : Set ι) : Submodule K (Symp ι K)) ≃ₗ[K] Symp {i // i ∈ S} K where
  toFun v := Symp.comap Subtype.val v.val
  invFun w :=
    ⟨Symp.mk (fun i => if h : i ∈ S then Symp.x w ⟨i, h⟩ else 0)
      (fun i => if h : i ∈ S then Symp.z w ⟨i, h⟩ else 0),
      fun i hi => by
        have hi' : i ∉ S := hi
        simp [hi']⟩
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  left_inv v := by
    apply Subtype.ext
    funext j
    rcases j with i | i <;> by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, (v.property i hi).1]
    · simp [hi]
    · simp [hi, (v.property i hi).2]
  right_inv w := by
    funext j
    rcases j with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi]

omit [Fintype ι] in
/-- The subspace of symplectic vectors supported on `S` has dimension `2 * S.card`, over any
field `K`. -/
theorem finrank_supported {K : Type*} [Field K] (S : Finset ι) :
    finrank K (Symp.supported (S : Set ι) : Submodule K (Symp ι K)) = 2 * S.card := by
  classical
  rw [(supportedEquiv (K := K) S).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_coe, two_mul]

/-- Pure-symplectic erasure cleaning / Singleton lemma: if `H ≤ Symp ι F2` is an isotropic
subspace and `A, B : Finset ι` are disjoint subsets such that every vector in `H^⊥` supported on
`A` or on `B` lies in `H`, then `dim H^⊥ - dim H ≤ 2 * |(A ∪ B)ᶜ|`. -/
theorem finrank_dual_sub_le_two_mul_card_compl [DecidableEq ι]
    {H : Submodule F2 (Symp ι F2)} (hH : Symp.IsIsotropic H) {A B : Finset ι}
    (hA : Symp.supported (A : Set ι) ⊓ Symp.dual H ≤ H)
    (hB : Symp.supported (B : Set ι) ⊓ Symp.dual H ≤ H) :
    finrank F2 (Symp.dual H) - finrank F2 H ≤ 2 * (A ∪ B)ᶜ.card := by
  classical
  have hHle : H ≤ Symp.dual H := Symp.isIsotropic_iff_le_dual.1 hH
  have hcleanA : Symp.dual H ≤ Symp.supported (A : Set ι)ᶜ ⊔ H := by
    have h1 := Symp.dual_le_dual hA
    change Symp.dual H ≤ Symp.form.orthogonal (Symp.supported (A : Set ι) ⊓ Symp.dual H) at h1
    rw [BilinForm.orthogonal_inf_of_nondegenerate Symp.form_nondegenerate Symp.form_isRefl] at h1
    change Symp.dual H ≤ Symp.dual (Symp.supported (A : Set ι)) ⊔ Symp.dual (Symp.dual H) at h1
    rwa [dual_supported_eq, Symp.dual_dual] at h1
  set U : Submodule F2 (Symp ι F2) := Symp.dual H ⊓ Symp.supported (A : Set ι)ᶜ
  have hUH : U ⊔ H = Symp.dual H := by
    refine le_antisymm (sup_le inf_le_left hHle) fun w hw => ?_
    obtain ⟨u, hu, h, hh, rfl⟩ := Submodule.mem_sup.1 (hcleanA hw)
    have huD : u ∈ Symp.dual H := by
      have : u = (u + h) - h := by abel
      rw [this]
      exact (Symp.dual H).sub_mem hw (hHle hh)
    exact Submodule.add_mem_sup ⟨huD, hu⟩ hh
  set R : Finset ι := (A ∪ B)ᶜ
  let φ : U →ₗ[F2] (Symp.supported (R : Set ι) : Submodule F2 (Symp ι F2)) :=
    { toFun := fun u => ⟨Symp.restrict (R : Set ι) u.val, Symp.restrict_mem_supported _ _⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  have hker_le : LinearMap.ker φ ≤ H.comap U.subtype := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hres : Symp.restrict (R : Set ι) u.val = 0 := congrArg Subtype.val hu
    have huB : u.val ∈ Symp.supported (B : Set ι) := by
      intro i hiB
      by_cases hiA : i ∈ A
      · exact u.property.2 i (by simpa using hiA)
      · have hiR : i ∈ (R : Set ι) := by simp [R, hiA, hiB]
        have h1 := congrFun hres (Sum.inl i)
        have h2 := congrFun hres (Sum.inr i)
        simp only [Symp.restrict_apply_inl, Symp.restrict_apply_inr, hiR, ↓reduceIte,
          Pi.zero_apply] at h1 h2
        exact ⟨h1, h2⟩
    exact hB ⟨huB, u.property.1⟩
  have hker_equiv : (H.comap U.subtype) ≃ₗ[F2] (U ⊓ H : Submodule F2 (Symp ι F2)) :=
    { toFun := fun u => ⟨u.val.val, u.val.property, u.property⟩
      invFun := fun u => ⟨⟨u.val, u.property.1⟩, u.property.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hker_finrank :
      finrank F2 (LinearMap.ker φ) ≤ finrank F2 (U ⊓ H : Submodule F2 (Symp ι F2)) :=
    (Submodule.finrank_mono hker_le).trans hker_equiv.finrank_eq.le
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrange_le : finrank F2 (LinearMap.range φ) ≤ 2 * R.card :=
    (Submodule.finrank_le (LinearMap.range φ)).trans (finrank_supported (K := F2) R).le
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U H
  rw [hUH] at hmod
  omega

end Darboux

/-! ### Alice-only embedding into the joint Alice + Bob register -/

section EmbedAlice

variable {ι κ : Type*}

/-- Embed a symplectic vector on Alice's register `ι` into the joint register `ι ⊕ κ` by placing
zeros on Bob's qubits `κ`. -/
def embedAlice : Symp ι F2 →ₗ[F2] Symp (ι ⊕ κ) F2 :=
  Symp.sumEquiv.toLinearMap.comp (LinearMap.inl F2 (Symp ι F2) (Symp κ F2))

@[simp] theorem embedAlice_apply (v : Symp ι F2) :
    (embedAlice v : Symp (ι ⊕ κ) F2) = Symp.sumElim v 0 :=
  rfl

@[simp] theorem fst_embedAlice (v : Symp ι F2) :
    Symp.fst (embedAlice v : Symp (ι ⊕ κ) F2) = v :=
  Symp.fst_sumElim v 0

@[simp] theorem snd_embedAlice (v : Symp ι F2) :
    Symp.snd (embedAlice v : Symp (ι ⊕ κ) F2) = 0 :=
  Symp.snd_sumElim v 0

@[simp] theorem weight_embedAlice [Fintype ι] [Fintype κ] (v : Symp ι F2) :
    Symp.weight (embedAlice v : Symp (ι ⊕ κ) F2) = Symp.weight v := by
  rw [embedAlice_apply, Symp.weight_sumElim, Symp.weight_zero, add_zero]

@[simp] theorem form_embedAlice [Fintype ι] [Fintype κ] (v w : Symp ι F2) :
    Symp.form (embedAlice v : Symp (ι ⊕ κ) F2) (embedAlice w) = Symp.form v w := by
  simp [embedAlice_apply, Symp.form_sumElim]

theorem embedAlice_injective : Function.Injective (embedAlice : Symp ι F2 → Symp (ι ⊕ κ) F2) :=
  fun _ _ h => by simpa using congrArg Symp.fst h

end EmbedAlice

end Symp

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Embed a Pauli operator on Alice's qubits `ι` into the joint Alice + Bob register `ι ⊕ κ` by
tensoring with the identity on Bob's qubits `κ`. -/
def embedAlice : Pauli ι →* Pauli (ι ⊕ κ) :=
  GenPauli.inl

@[simp] theorem toSymp_embedAlice (P : Pauli ι) :
    (embedAlice P : Pauli (ι ⊕ κ)).toSymp = Symp.embedAlice P.toSymp := by
  change (GenPauli.tensor (P, (1 : Pauli κ))).toSymp = Symp.sumElim P.toSymp 0
  rw [GenPauli.toSymp_tensor, GenPauli.toSymp_one]

@[simp] theorem weight_embedAlice (P : Pauli ι) :
    (embedAlice P : Pauli (ι ⊕ κ)).weight = P.weight := by
  rw [GenPauli.weight_def, toSymp_embedAlice, Symp.weight_embedAlice, GenPauli.weight_def]

end Pauli

/-! ## Part 2: Entanglement-Assisted Stabilizer Codes (Brun–Devetak–Hsieh Construction) -/

/-- An entanglement-assisted quantum error-correcting code (EAQECC) on Alice's qubits `ι`,
specified by an arbitrary binary symplectic subspace `V ≤ Symp ι F2` (not assumed isotropic)
representing Alice's check generators (Gottesman, Section 9.4; Brun–Devetak–Hsieh 2006).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/eastab> -/
@[ext]
structure EAQECC (ι : Type*) [Fintype ι] where
  /-- The binary symplectic subspace of Alice's Pauli check generators. -/
  V : Submodule F2 (Symp ι F2)

namespace EAQECC

variable {ι : Type*} [Fintype ι]

/-! ### Constructors and parameters -/

/-- Promote an ordinary stabilizer code to a zero-ebit EAQECC. -/
def ofStabCode (S : StabCode ι) : EAQECC ι :=
  ⟨S.hat⟩

/-- The EAQECC generated by a family of (possibly non-commuting) Pauli operators on Alice's
qubits. -/
def ofGenerators {κ : Type*} (M : κ → Pauli ι) : EAQECC ι :=
  ⟨Submodule.span F2 (Set.range fun i => (M i).toSymp)⟩

/-- The EAQECC generated by a family of binary symplectic vectors on Alice's qubits. -/
def ofSympGenerators {κ : Type*} (g : κ → Symp ι F2) : EAQECC ι :=
  ⟨Submodule.span F2 (Set.range g)⟩

/-- The isotropic radical `V ⊓ V^⊥` of an EAQECC (its abelian stabilizer part on Alice). -/
def radical (C : EAQECC ι) : Submodule F2 (Symp ι F2) :=
  Symp.radical C.V

/-- The number `c` of shared ebits consumed by the EAQECC. -/
noncomputable def ebits (C : EAQECC ι) : ℕ :=
  Symp.ebitNum C.V

/-- The number `s = dim (V ⊓ V^⊥)` of independent isotropic generators on Alice. -/
noncomputable def isoRank (C : EAQECC ι) : ℕ :=
  finrank F2 (Symp.radical C.V)

/-- The total number `r = dim V = s + 2 * c` of independent check generators. -/
noncomputable def rank (C : EAQECC ι) : ℕ :=
  finrank F2 C.V

/-- The number `k = n - s - c` of logical qubits encoded by the EAQECC. -/
noncomputable def numLogical (C : EAQECC ι) : ℕ :=
  Fintype.card ι - C.isoRank - C.ebits

/-- Brun–Devetak–Hsieh generator decomposition: `s + 2 * c = dim V`. -/
theorem isoRank_add_two_mul_ebits (C : EAQECC ι) :
    C.isoRank + 2 * C.ebits = finrank F2 C.V :=
  (Symp.finrank_eq_radical_add_two_mul_ebitNum C.V).symm

/-- `s + c ≤ n` always holds because `span (g, p)` is an isotropic subspace of `Symp ι F2`. -/
theorem isoRank_add_ebits_le (C : EAQECC ι) :
    C.isoRank + C.ebits ≤ Fintype.card ι :=
  Symp.finrank_radical_add_ebitNum_le C.V

/-- `dim V ≤ n + c` always holds for any EAQECC. -/
theorem finrank_le_card_add_ebits (C : EAQECC ι) :
    finrank F2 C.V ≤ Fintype.card ι + C.ebits :=
  Symp.finrank_le_card_add_ebitNum C.V

/-- The exact Brun–Devetak–Hsieh qubit budget identity: `k + s + c = n`. -/
theorem numLogical_add_isoRank_add_ebits (C : EAQECC ι) :
    C.numLogical + C.isoRank + C.ebits = Fintype.card ι := by
  have h := C.isoRank_add_ebits_le
  rw [numLogical]
  omega

/-- The Brun–Devetak–Hsieh dimension formula: `k + dim V = n + c`. -/
theorem numLogical_add_finrank (C : EAQECC ι) :
    C.numLogical + finrank F2 C.V = Fintype.card ι + C.ebits := by
  have h1 := C.isoRank_add_two_mul_ebits
  have h2 := C.numLogical_add_isoRank_add_ebits
  omega

/-- `k + c ≤ n` always holds (equivalently `k + c = n - s`). -/
theorem numLogical_add_ebits_le (C : EAQECC ι) :
    C.numLogical + C.ebits ≤ Fintype.card ι := by
  have h := C.numLogical_add_isoRank_add_ebits
  omega

/-- The symplectic dual `V^⊥` has dimension `s + 2 * k`. -/
theorem finrank_dual (C : EAQECC ι) :
    finrank F2 (Symp.dual C.V) = C.isoRank + 2 * C.numLogical := by
  have h1 := Symp.finrank_add_finrank_dual C.V
  have h2 := C.isoRank_add_two_mul_ebits
  have h3 := C.numLogical_add_isoRank_add_ebits
  omega

@[simp] theorem ebits_ofStabCode (S : StabCode ι) : (ofStabCode S).ebits = 0 :=
  Symp.ebitNum_eq_zero_iff.2 S.isIsotropic_hat

@[simp] theorem isoRank_ofStabCode (S : StabCode ι) : (ofStabCode S).isoRank = S.rank := by
  rw [isoRank, ofStabCode, Symp.radical_eq_self_iff.2 S.isIsotropic_hat, StabCode.rank]

@[simp] theorem numLogical_ofStabCode (S : StabCode ι) :
    (ofStabCode S).numLogical = S.numLogical := by
  rw [numLogical, isoRank_ofStabCode, ebits_ofStabCode, Nat.sub_zero, StabCode.numLogical]

/-! ### Extended abelian stabilizer code on Alice + Bob (`ι ⊕ Fin C.ebits`) -/

/-- A chosen canonical Darboux basis of `C.V`, used to construct the extended stabilizer code. -/
noncomputable def darbouxBasis (C : EAQECC ι) : Symp.DarbouxBasis C.V C.isoRank C.ebits :=
  Classical.choice (Symp.exists_darbouxBasis C.V)

/-- The `s + 2 * c` extended symplectic generators on `ι ⊕ Fin C.ebits`:
each `g k` is extended by `0` on Bob, each `p j` by `X_j` on Bob, and each `q j` by `Z_j` on
Bob. -/
noncomputable def extendedSympGens (C : EAQECC ι) :
    Fin C.isoRank ⊕ (Fin C.ebits ⊕ Fin C.ebits) → Symp (ι ⊕ Fin C.ebits) F2 :=
  Sum.elim (fun k => Symp.sumElim (C.darbouxBasis.iso k) 0)
    (Sum.elim (fun j => Symp.sumElim (C.darbouxBasis.hypX j) (Symp.mk (Pi.single j 1) 0))
      (fun j => Symp.sumElim (C.darbouxBasis.hypZ j) (Symp.mk 0 (Pi.single j 1))))

theorem fst_extendedSympGens (C : EAQECC ι) :
    Symp.fst ∘ C.extendedSympGens =
      Sum.elim C.darbouxBasis.iso (Sum.elim C.darbouxBasis.hypX C.darbouxBasis.hypZ) := by
  funext idx
  rcases idx with k | (j | j) <;> simp [extendedSympGens]

theorem form_extendedSympGens (C : EAQECC ι)
    (a b : Fin C.isoRank ⊕ (Fin C.ebits ⊕ Fin C.ebits)) :
    Symp.form (C.extendedSympGens a) (C.extendedSympGens b) = 0 := by
  rcases a with k | (i | i) <;> rcases b with l | (j | j)
  · simp [extendedSympGens, Symp.form_sumElim, C.darbouxBasis.form_iso_iso]
  · simp [extendedSympGens, Symp.form_sumElim, C.darbouxBasis.form_iso_hypX]
  · simp [extendedSympGens, Symp.form_sumElim, C.darbouxBasis.form_iso_hypZ]
  · simp [extendedSympGens, Symp.form_sumElim, C.darbouxBasis.form_hypX_iso]
  · simp [extendedSympGens, Symp.form_sumElim, C.darbouxBasis.form_hypX_hypX]
  · by_cases hij : i = j
    · subst hij
      simp only [extendedSympGens, Sum.elim_inr, Sum.elim_inl, Symp.form_sumElim,
        C.darbouxBasis.form_hypX_hypZ, ↓reduceIte, Symp.form_mk, zero_dotProduct, zero_sub,
        F2.neg_eq, single_dotProduct, one_mul, Pi.single_eq_same]
      exact CharTwo.add_self_eq_zero (1 : F2)
    · simp [extendedSympGens, Symp.form_sumElim, C.darbouxBasis.form_hypX_hypZ, hij]
  · simp [extendedSympGens, Symp.form_sumElim, C.darbouxBasis.form_hypZ_iso]
  · by_cases hij : i = j
    · subst hij
      simp only [extendedSympGens, Sum.elim_inr, Sum.elim_inl, Symp.form_sumElim,
        C.darbouxBasis.form_hypZ_hypX, ↓reduceIte, Symp.form_mk, dotProduct_zero, sub_zero,
        single_dotProduct, one_mul, Pi.single_eq_same]
      exact CharTwo.add_self_eq_zero (1 : F2)
    · simp [extendedSympGens, Symp.form_sumElim, C.darbouxBasis.form_hypZ_hypX, hij]
  · simp [extendedSympGens, Symp.form_sumElim, C.darbouxBasis.form_hypZ_hypZ]

theorem linearIndependent_extendedSympGens (C : EAQECC ι) :
    LinearIndependent F2 C.extendedSympGens :=
  LinearIndependent.of_comp Symp.fst
    (by rw [fst_extendedSympGens]; exact C.darbouxBasis.linearIndependent)

/-- The Hermitian Pauli generators of the extended abelian stabilizer code on `ι ⊕ Fin C.ebits`. -/
noncomputable def extendedPauliGens (C : EAQECC ι) :
    Fin C.isoRank ⊕ (Fin C.ebits ⊕ Fin C.ebits) → Pauli (ι ⊕ Fin C.ebits) :=
  fun idx => Pauli.herm (C.extendedSympGens idx)

/-- The **Brun–Devetak–Hsieh extended abelian stabilizer code** on Alice's `n` qubits (`Sum.inl`)
and Bob's `c` noiseless half-ebits (`Sum.inr`). -/
noncomputable def extendedStabCode (C : EAQECC ι) : StabCode (ι ⊕ Fin C.ebits) :=
  StabCode.ofGenerators C.extendedPauliGens
    (fun _ => Pauli.isHermitian_herm _)
    (fun a b => by
      simp only [Pauli.commute_iff, extendedPauliGens, Pauli.toSymp_herm]
      exact C.form_extendedSympGens a b)
    (by
      rw [GenPauli.isIndependent_iff]
      have h : (fun idx => (C.extendedPauliGens idx).toSymp) = C.extendedSympGens :=
        funext fun idx => Pauli.toSymp_herm _
      rw [h]
      exact C.linearIndependent_extendedSympGens)

theorem extendedStabCode_isBasis (C : EAQECC ι) :
    C.extendedStabCode.IsBasis C.extendedPauliGens :=
  StabCode.ofGenerators_isBasis _ _ _ _

theorem extendedStabCode_hat (C : EAQECC ι) :
    C.extendedStabCode.hat = Submodule.span F2 (Set.range C.extendedSympGens) := by
  rw [C.extendedStabCode_isBasis.isGeneratedBy.hat_eq]
  congr 1
  ext v
  simp [extendedPauliGens]

/-- The symplectic classes of `C.extendedStabCode` form an isotropic subspace of
`Symp (ι ⊕ Fin C.ebits) F2`. -/
theorem isIsotropic_extendedStabCode_hat (C : EAQECC ι) :
    Symp.IsIsotropic C.extendedStabCode.hat :=
  C.extendedStabCode.isIsotropic_hat

/-- The extended abelian stabilizer code has rank `s + 2 * c = dim V`. -/
theorem rank_extendedStabCode (C : EAQECC ι) :
    C.extendedStabCode.rank = finrank F2 C.V := by
  rw [← C.extendedStabCode_isBasis.card_eq, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, ← C.isoRank_add_two_mul_ebits]
  omega

/-- The extended abelian stabilizer code encodes the exact same number of logical qubits:
`k = (n + c) - (s + 2 * c) = n - s - c = C.numLogical`. -/
theorem numLogical_extendedStabCode (C : EAQECC ι) :
    C.extendedStabCode.numLogical = C.numLogical := by
  have h1 := C.extendedStabCode.rank_add_numLogical
  rw [Fintype.card_sum, Fintype.card_fin, C.rank_extendedStabCode] at h1
  have h2 := C.numLogical_add_finrank
  omega

/-! ### Exact Alice-only error detection criterion -/

/-- An Alice-only vector `v` commutes with the extended stabilizer if and only if `v ∈ V^⊥`. -/
theorem embedAlice_mem_dual_extendedStabCode_hat (C : EAQECC ι) (v : Symp ι F2) :
    (Symp.embedAlice v : Symp (ι ⊕ Fin C.ebits) F2) ∈ Symp.dual C.extendedStabCode.hat ↔
      v ∈ Symp.dual C.V := by
  rw [C.extendedStabCode_hat, ← C.darbouxBasis.span_eq]
  simp only [Symp.mem_dual]
  constructor
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨idx, rfl⟩
      have hidx := h (C.extendedSympGens idx) (Submodule.subset_span ⟨idx, rfl⟩)
      rcases idx with k | (j | j)
      · simpa [extendedSympGens, Symp.form_sumElim] using hidx
      · simpa [extendedSympGens, Symp.form_sumElim] using hidx
      · simpa [extendedSympGens, Symp.form_sumElim] using hidx
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
    | smul _ _ _ h₁ => simp [h₁]
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨idx, rfl⟩
      have hmem : Sum.elim C.darbouxBasis.iso
          (Sum.elim C.darbouxBasis.hypX C.darbouxBasis.hypZ) idx ∈
          Submodule.span F2 (Set.range (Sum.elim C.darbouxBasis.iso
            (Sum.elim C.darbouxBasis.hypX C.darbouxBasis.hypZ))) :=
        Submodule.subset_span ⟨idx, rfl⟩
      have hv := h _ hmem
      rcases idx with k | (j | j)
      · simpa [extendedSympGens, Symp.form_sumElim] using hv
      · simpa [extendedSympGens, Symp.form_sumElim] using hv
      · simpa [extendedSympGens, Symp.form_sumElim] using hv
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
    | smul _ _ _ h₁ => rw [map_smul, LinearMap.smul_apply, h₁, smul_zero]

/-- An Alice-only vector `v` belongs to the extended stabilizer classes if and only if
`v ∈ V ⊓ V^⊥`. -/
theorem embedAlice_mem_extendedStabCode_hat (C : EAQECC ι) (v : Symp ι F2) :
    (Symp.embedAlice v : Symp (ι ⊕ Fin C.ebits) F2) ∈ C.extendedStabCode.hat ↔
      v ∈ Symp.radical C.V := by
  rw [C.extendedStabCode_hat, ← C.darbouxBasis.span_iso]
  constructor
  · intro hv
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hv
    have hsnd := congrArg Symp.snd hf
    rw [Symp.snd_embedAlice, map_sum, Fintype.sum_sum_type, Fintype.sum_sum_type] at hsnd
    simp only [map_smul, extendedSympGens, Sum.elim_inl, Sum.elim_inr, Symp.snd_sumElim,
      smul_zero, Finset.sum_const_zero, zero_add] at hsnd
    have hfx : ∀ j : Fin C.ebits, f (Sum.inr (Sum.inl j)) = 0 := fun j => by
      have h := congrFun hsnd (Sum.inl j)
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Symp.mk_inl,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Pi.single_apply, mul_ite,
        mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
      exact h
    have hfz : ∀ j : Fin C.ebits, f (Sum.inr (Sum.inr j)) = 0 := fun j => by
      have h := congrFun hsnd (Sum.inr j)
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Symp.mk_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Pi.single_apply, mul_ite,
        mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
      exact h
    have hfst : ∑ k : Fin C.isoRank, f (Sum.inl k) • C.darbouxBasis.iso k = v := by
      have h := congrArg Symp.fst hf
      rw [Symp.fst_embedAlice, map_sum, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
      simpa [extendedSympGens, hfx, hfz] using h
    rw [← hfst]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨k, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl k, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | smul _ _ _ h₁ => rw [map_smul]; exact Submodule.smul_mem _ _ h₁

/-- **Exact EA detection criterion**: an Alice-only symplectic error `v` is detectable by
`C.extendedStabCode` if and only if `v ∈ Symp.radical C.V ∨ v ∉ Symp.dual C.V`. -/
theorem embedAlice_detectable_iff (C : EAQECC ι) (v : Symp ι F2) :
    ((Symp.embedAlice v : Symp (ι ⊕ Fin C.ebits) F2) ∈ Symp.dual C.extendedStabCode.hat →
      (Symp.embedAlice v : Symp (ι ⊕ Fin C.ebits) F2) ∈ C.extendedStabCode.hat) ↔
      v ∈ Symp.radical C.V ∨ v ∉ Symp.dual C.V := by
  rw [C.embedAlice_mem_dual_extendedStabCode_hat, C.embedAlice_mem_extendedStabCode_hat]
  tauto

/-! ### EA error detection, correction, distance, and degeneracy -/

/-- The EAQECC `C` detects a set `𝓔` of Alice-only Pauli errors: every member of `𝓔` commuting
with `C.V` lies in the isotropic radical `V ⊓ V^⊥`. -/
def DetectsPaulis (C : EAQECC ι) (𝓔 : Set (Pauli ι)) : Prop :=
  ∀ E ∈ 𝓔, E.toSymp ∈ Symp.dual C.V → E.toSymp ∈ Symp.radical C.V

/-- The EAQECC `C` corrects a set `𝓔` of Alice-only Pauli errors: whenever `E⁻¹ * F` commutes with
`C.V`, it lies in the isotropic radical `V ⊓ V^⊥`. -/
def CorrectsPaulis (C : EAQECC ι) (𝓔 : Set (Pauli ι)) : Prop :=
  ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, (E⁻¹ * F).toSymp ∈ Symp.dual C.V → (E⁻¹ * F).toSymp ∈ Symp.radical C.V

/-- The EAQECC `C` has Alice-only distance at least `d`: every vector in `V^⊥` of weight less than
`d` belongs to the isotropic radical `V ⊓ V^⊥`. -/
def DistGE (C : EAQECC ι) (d : ℕ) : Prop :=
  ∀ v ∈ Symp.dual C.V, Symp.weight v < d → v ∈ Symp.radical C.V

/-- Since `Symp.radical C.V = C.V ⊓ Symp.dual C.V`, `DistGE` equivalently checks membership in
`C.V`. -/
theorem distGE_iff_mem_V {C : EAQECC ι} {d : ℕ} :
    C.DistGE d ↔ ∀ v ∈ Symp.dual C.V, Symp.weight v < d → v ∈ C.V :=
  forall₂_congr fun _ hv => forall_congr' fun _ => ⟨fun h => h.1, fun h => ⟨h, hv⟩⟩

/-- The EA distance of `C`: the least weight of a vector in `V^⊥ \ (V ⊓ V^⊥)`. It is `⊤` exactly
when `k = 0`. -/
noncomputable def distance (C : EAQECC ι) : ℕ∞ :=
  ⨅ v : {v : Symp ι F2 // v ∈ Symp.dual C.V ∧ v ∉ Symp.radical C.V}, (Symp.weight v.val : ℕ∞)

/-- `d ≤ C.distance` if and only if `C.DistGE d`. -/
theorem le_distance_iff {C : EAQECC ι} {d : ℕ} : (d : ℕ∞) ≤ C.distance ↔ C.DistGE d := by
  rw [distance, le_iInf_iff, DistGE]
  constructor
  · intro h v hv hw
    by_contra hn
    exact absurd (Nat.cast_le.1 (h ⟨v, hv, hn⟩)) (not_le.2 hw)
  · rintro h ⟨v, hv, hn⟩
    exact Nat.cast_le.2 (not_lt.1 fun hw => hn (h v hv hw))

theorem DistGE.anti {C : EAQECC ι} {d e : ℕ} (h : C.DistGE e) (hde : d ≤ e) : C.DistGE d :=
  fun v hv hw => h v hv (lt_of_lt_of_le hw hde)

@[simp] theorem distGE_zero (C : EAQECC ι) : C.DistGE 0 :=
  fun _ _ hw => absurd hw (Nat.not_lt_zero _)

theorem distGE_one (C : EAQECC ι) : C.DistGE 1 := fun v _ hw => by
  have h0 : v = 0 := Symp.weight_eq_zero.1 (Nat.lt_one_iff.1 hw)
  rw [h0]
  exact zero_mem _

/-- The EA distance is `⊤` if and only if `C` encodes `k = 0` logical qubits. -/
theorem distance_eq_top_iff {C : EAQECC ι} : C.distance = ⊤ ↔ C.numLogical = 0 := by
  rw [distance, ENat.iInf_natCast_eq_top]
  have h1 := C.finrank_dual
  rw [isoRank] at h1
  constructor
  · intro h
    have heq : Symp.radical C.V = Symp.dual C.V :=
      le_antisymm (Symp.radical_le_dual C.V) fun v hv => by_contra fun hn => h.false ⟨v, hv, hn⟩
    have hfr : finrank F2 (Symp.radical C.V) = finrank F2 (Symp.dual C.V) := by rw [heq]
    omega
  · intro hk
    have heq : Symp.radical C.V = Symp.dual C.V :=
      Submodule.eq_of_le_of_finrank_eq (Symp.radical_le_dual C.V) (by omega)
    exact ⟨fun v => v.property.2 (heq.symm.le v.property.1)⟩

/-- When `k ≠ 0`, the EA distance is at most the number `n` of Alice qubits. -/
theorem distance_le_card {C : EAQECC ι} (h : C.numLogical ≠ 0) :
    C.distance ≤ Fintype.card ι := by
  have hne : Nonempty {v : Symp ι F2 // v ∈ Symp.dual C.V ∧ v ∉ Symp.radical C.V} := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact h (distance_eq_top_iff.1 (ENat.iInf_natCast_eq_top.2 hne))
  obtain ⟨v⟩ := hne
  exact (iInf_le _ v).trans (Nat.cast_le.2 (Symp.weight_le_card _))

/-- Distance at least `2 * t + 1` means that all Alice-only Pauli errors of weight at most `t` are
correctable. -/
theorem distGE_iff_correctsPaulis {C : EAQECC ι} {t : ℕ} :
    C.DistGE (2 * t + 1) ↔ C.CorrectsPaulis {E : Pauli ι | E.weight ≤ t} := by
  constructor
  · intro h E hE F hF hD
    refine h _ hD ?_
    rw [← GenPauli.weight_def]
    exact Nat.lt_succ_of_le ((StabCode.weight_inv_mul_le E F).trans
      ((Nat.add_le_add hE hF).trans (by omega)))
  · intro h v hv hw
    obtain ⟨a, b, ha, hb, hab⟩ := Symp.exists_neg_add_eq_of_weight_le (Nat.le_of_lt_succ hw)
    have hEF : ((Pauli.ofSymp a)⁻¹ * Pauli.ofSymp b : Pauli ι).toSymp = v := by
      rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, GenPauli.toSymp_ofSymp,
        GenPauli.toSymp_ofSymp, hab]
    rw [← hEF]
    refine h (Pauli.ofSymp a) ?_ (Pauli.ofSymp b) ?_ (hEF.symm ▸ hv)
    · change (Pauli.ofSymp a : Pauli ι).weight ≤ t
      rwa [GenPauli.weight_def, GenPauli.toSymp_ofSymp]
    · change (Pauli.ofSymp b : Pauli ι).weight ≤ t
      rwa [GenPauli.weight_def, GenPauli.toSymp_ofSymp]

/-- A promoted stabilizer code has the same distance as an EAQECC. -/
@[simp] theorem distance_ofStabCode (S : StabCode ι) : (ofStabCode S).distance = S.distance := by
  rw [distance, StabCode.distance, ofStabCode, Symp.radical_eq_self_iff.2 S.isIsotropic_hat]

/-- An EAQECC is degenerate when its isotropic radical `V ⊓ V^⊥` contains a nonzero vector of
weight strictly less than the distance. -/
def IsDegenerate (C : EAQECC ι) : Prop :=
  ∃ v ∈ Symp.radical C.V, v ≠ 0 ∧ (Symp.weight v : ℕ∞) < C.distance

/-- An EAQECC is degenerate for weight-`t` Alice errors when its isotropic radical `V ⊓ V^⊥`
contains a nonzero vector of weight at most `2 * t`. -/
def IsDegenerateFor (C : EAQECC ι) (t : ℕ) : Prop :=
  ∃ v ∈ Symp.radical C.V, v ≠ 0 ∧ Symp.weight v ≤ 2 * t

theorem IsDegenerateFor.isDegenerate {C : EAQECC ι} {t : ℕ} (h : C.IsDegenerateFor t)
    (hd : C.DistGE (2 * t + 1)) : C.IsDegenerate := by
  obtain ⟨v, hv, hv0, hw⟩ := h
  exact ⟨v, hv, hv0, lt_of_lt_of_le (Nat.cast_lt.2 (Nat.lt_succ_of_le hw)) (le_distance_iff.2 hd)⟩

/-! ### Hilbert-space equivalence on `C.extendedStabCode.codeSpace` -/

section Hilbert

variable [DecidableEq ι]

/-- An Alice-only Pauli error `E` is detectable by the Hilbert-space code
`C.extendedStabCode.codeSpace` if and only if `E.toSymp ∈ Symp.radical C.V ∨ E.toSymp ∉ V^⊥`. -/
theorem toMatrix_embedAlice_mem_detectable_iff (C : EAQECC ι) (E : Pauli ι) :
    Pauli.toMatrix (Pauli.embedAlice E : Pauli (ι ⊕ Fin C.ebits)) ∈
        QCode.detectable C.extendedStabCode.codeSpace ↔
      E.toSymp ∈ Symp.radical C.V ∨ E.toSymp ∉ Symp.dual C.V := by
  rw [StabCode.toMatrix_mem_detectable_iff, StabCode.mem_normalizer_iff_toSymp,
    Pauli.toSymp_embedAlice, C.embedAlice_detectable_iff]

/-- The extended code space detects a set of Alice-only Pauli errors if and only if the EAQECC
detects it combinatorially. -/
theorem detects_extendedCodeSpace_iff (C : EAQECC ι) (𝓔 : Set (Pauli ι)) :
    QCode.Detects C.extendedStabCode.codeSpace
        ((fun E : Pauli ι => Pauli.toMatrix (Pauli.embedAlice E : Pauli (ι ⊕ Fin C.ebits))) '' 𝓔) ↔
      C.DetectsPaulis 𝓔 := by
  rw [QCode.detects_iff, Set.forall_mem_image, DetectsPaulis]
  refine forall₂_congr fun E _ => ?_
  rw [C.toMatrix_embedAlice_mem_detectable_iff]
  tauto

/-- The extended code space corrects a set of Alice-only Pauli errors if and only if the EAQECC
corrects it combinatorially. -/
theorem corrects_extendedCodeSpace_iff (C : EAQECC ι) (𝓔 : Set (Pauli ι)) :
    QCode.Corrects C.extendedStabCode.codeSpace
        ((fun E : Pauli ι => Pauli.toMatrix (Pauli.embedAlice E : Pauli (ι ⊕ Fin C.ebits))) '' 𝓔) ↔
      C.CorrectsPaulis 𝓔 := by
  constructor
  · intro h E hE F hF hD
    have h1 := h _ ⟨E, hE, rfl⟩ _ ⟨F, hF, rfl⟩
    rw [Pauli.conjTranspose_toMatrix, ← map_mul, ← map_inv, ← map_mul] at h1
    rcases (C.toMatrix_embedAlice_mem_detectable_iff (E⁻¹ * F)).1 h1 with hR | hND
    · exact hR
    · exact absurd hD hND
  · rintro h _ ⟨E, hE, rfl⟩ _ ⟨F, hF, rfl⟩
    rw [Pauli.conjTranspose_toMatrix, ← map_mul, ← map_inv, ← map_mul,
      C.toMatrix_embedAlice_mem_detectable_iff]
    by_cases hD : (E⁻¹ * F).toSymp ∈ Symp.dual C.V
    · exact Or.inl (h E hE F hF hD)
    · exact Or.inr hD

/-- `C.DistGE d` holds if and only if every Alice-only Pauli operator of weight less than `d` is
detectable by `C.extendedStabCode.codeSpace`. -/
theorem distGE_iff_extendedCodeSpace (C : EAQECC ι) (d : ℕ) :
    C.DistGE d ↔ ∀ E : Pauli ι, E.weight < d →
      Pauli.toMatrix (Pauli.embedAlice E : Pauli (ι ⊕ Fin C.ebits)) ∈
        QCode.detectable C.extendedStabCode.codeSpace := by
  constructor
  · intro h E hw
    rw [C.toMatrix_embedAlice_mem_detectable_iff]
    by_cases hD : E.toSymp ∈ Symp.dual C.V
    · exact Or.inl (h _ hD hw)
    · exact Or.inr hD
  · intro h v hv hw
    have hdet := h (Pauli.ofSymp v) (by rwa [GenPauli.weight_def, GenPauli.toSymp_ofSymp])
    rw [C.toMatrix_embedAlice_mem_detectable_iff, GenPauli.toSymp_ofSymp] at hdet
    exact hdet.resolve_right (not_not.2 hv)

end Hilbert

/-! ## Part 3: EA Quantum Singleton, Grassl–Huber–Winter, and Hamming Bounds -/

/-- Any subset `A ⊆ ι` of Alice's qubits of size less than `d` is a detectable erasure for the
extended stabilizer code `C.extendedStabCode`. -/
private theorem supported_map_inl_inf_dual_le {C : EAQECC ι} {d : ℕ} (hd : C.DistGE d)
    {A : Finset ι} (hA : A.card < d) :
    Symp.supported ((A.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (ι ⊕ Fin C.ebits)) :
        Set (ι ⊕ Fin C.ebits)) ⊓
      Symp.dual C.extendedStabCode.hat ≤ C.extendedStabCode.hat := by
  rintro u ⟨huS, huD⟩
  have hsnd : Symp.snd u = 0 := by
    funext x
    rcases x with j | j
    · exact (huS (Sum.inr j) (by simp)).1
    · exact (huS (Sum.inr j) (by simp)).2
  have huEq : u = Symp.embedAlice (Symp.fst u) := by
    rw [Symp.embedAlice_apply, ← hsnd, Symp.sumElim_fst_snd]
  rw [huEq] at huD ⊢
  change Symp.embedAlice (Symp.fst u) ∈ Symp.dual C.extendedStabCode.hat at huD
  rw [C.embedAlice_mem_dual_extendedStabCode_hat] at huD
  rw [C.embedAlice_mem_extendedStabCode_hat]
  refine hd (Symp.fst u) huD ?_
  have hsub : Symp.support (Symp.fst u) ⊆ A := by
    intro i hi
    by_contra hiA
    have hiA' : (Sum.inl i : ι ⊕ Fin C.ebits) ∉
        ((A.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (ι ⊕ Fin C.ebits)) :
          Set (ι ⊕ Fin C.ebits)) := by
      simpa using hiA
    have h0 := huS (Sum.inl i) hiA'
    rcases Symp.mem_support.1 hi with hx | hz
    · exact hx h0.1
    · exact hz h0.2
  exact lt_of_le_of_lt (Finset.card_le_card hsub) hA

/-- General erasure-partition bound for EAQECCs: for any two disjoint subsets `A, B ⊆ ι` of Alice's
qubits of size strictly less than `d`, `k + |A| + |B| ≤ n + c`. -/
theorem numLogical_add_card_le {C : EAQECC ι} {d : ℕ} (hd : C.DistGE d) {A B : Finset ι}
    (hAB : Disjoint A B) (hA : A.card < d) (hB : B.card < d) :
    C.numLogical + A.card + B.card ≤ Fintype.card ι + C.ebits := by
  classical
  set A' : Finset (ι ⊕ Fin C.ebits) := A.map ⟨Sum.inl, Sum.inl_injective⟩
  set B' : Finset (ι ⊕ Fin C.ebits) := B.map ⟨Sum.inl, Sum.inl_injective⟩
  have hdisj : Disjoint A' B' :=
    Finset.disjoint_map ⟨Sum.inl, Sum.inl_injective⟩ |>.2 hAB
  have hclean := Symp.finrank_dual_sub_le_two_mul_card_compl C.isIsotropic_extendedStabCode_hat
    (A := A') (B := B') (supported_map_inl_inf_dual_le hd hA) (supported_map_inl_inf_dual_le hd hB)
  have hdual := C.extendedStabCode.finrank_dual_hat
  have hrank := C.extendedStabCode.rank_add_numLogical
  rw [StabCode.rank] at hrank
  rw [C.numLogical_extendedStabCode] at hdual hrank
  have hcardR : (A' ∪ B')ᶜ.card + A.card + B.card = Fintype.card ι + C.ebits := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Fintype.card_sum, Fintype.card_fin]
    have hle : A.card + B.card ≤ Fintype.card ι := by
      rw [← Finset.card_union_of_disjoint hAB]
      exact Finset.card_le_univ _
    omega
  omega

/-- **EA Quantum Singleton Bound** (Brun–Devetak–Hsieh 2006; Grassl–Huber–Winter 2022):
for any EAQECC on `n` qubits with `c` ebits, `k` logical qubits, and distance at least `d`
satisfying `2 * (d - 1) ≤ n`, we have `k + 2 * (d - 1) ≤ n + c` (equivalently
`k - c ≤ n - 2 * (d - 1)`). Valid for both nondegenerate and degenerate EAQECCs. -/
theorem singleton_bound {C : EAQECC ι} {d : ℕ} (hd : C.DistGE d)
    (hle : 2 * (d - 1) ≤ Fintype.card ι) :
    C.numLogical + 2 * (d - 1) ≤ Fintype.card ι + C.ebits := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have h := C.numLogical_add_ebits_le
    omega
  · obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
      (n := d - 1) (by rw [Finset.card_univ]; omega)
    obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := Aᶜ)
      (n := d - 1) (by rw [Finset.card_compl]; omega)
    have hAB : Disjoint A B := Finset.disjoint_of_subset_right hBA disjoint_compl_right
    have h := numLogical_add_card_le hd hAB (by omega) (by omega)
    omega

/-- **Grassl–Huber–Winter EA Singleton Bound** (Theorem 6, `arXiv:2010.07902`):
whenever `n < 2 * (d - 1)`, any EAQECC of distance at least `d` satisfies `k ≤ c`
(this is the exact sharp bound in the regime `2 * (d - 1) > n`, where degenerate EAQECCs can
violate `k + 2 * (d - 1) ≤ n + c`). -/
theorem numLogical_le_ebits_of_lt_two_mul {C : EAQECC ι} {d : ℕ} (hd : C.DistGE d)
    (hlt : Fintype.card ι < 2 * (d - 1)) :
    C.numLogical ≤ C.ebits := by
  classical
  by_cases hdn : d ≤ Fintype.card ι
  · obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
      (n := d - 1) (by rw [Finset.card_univ]; omega)
    have hAc : Aᶜ.card = Fintype.card ι - (d - 1) := by rw [Finset.card_compl, hA]
    have h := numLogical_add_card_le hd (A := A) (B := Aᶜ) disjoint_compl_right (by omega)
      (by omega)
    omega
  · have h := numLogical_add_card_le hd (A := Finset.univ) (B := ∅) (by simp)
      (by rw [Finset.card_univ]; omega) (by simp; omega)
    simp only [Finset.card_univ, Finset.card_empty, add_zero] at h
    omega

/-- **Nondegenerate EA Quantum Hamming Bound** (subtraction-free form):
for an EAQECC on `n` qubits with `c` ebits, `k` logical qubits, and distance at least `2 * t + 1`
that is nondegenerate for weight-`t` Alice errors,
`(∑ j ≤ t, n.choose j * 3 ^ j) * 2 ^ k ≤ 2 ^ (n + c)`. -/
theorem hamming_bound_mul {C : EAQECC ι} {t : ℕ} (hd : C.DistGE (2 * t + 1))
    (hn : ¬ C.IsDegenerateFor t) :
    (∑ j ∈ Finset.range (t + 1), (Fintype.card ι).choose j * 3 ^ j) * 2 ^ C.numLogical ≤
      2 ^ (Fintype.card ι + C.ebits) := by
  classical
  let b := Module.finBasis F2 C.V
  let syn : {v : Symp ι F2 // Symp.weight v < t + 1} → (Fin (finrank F2 C.V) → F2) :=
    fun v i => Symp.form (b i).val v.val
  have hsyn : Function.Injective syn := by
    intro v w hvw
    have hD : v.val + w.val ∈ Symp.dual C.V := by
      rw [Symp.mem_dual]
      intro u hu
      have hspan : u ∈ Submodule.span F2 (Set.range fun i => (b i).val) := by
        have hfun : (fun i => (b i).val) = C.V.subtype ∘ b := rfl
        rw [hfun, Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top,
          Submodule.range_subtype]
        exact hu
      clear hu
      induction hspan using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨i, rfl⟩
        have hi := congrFun hvw i
        simp only [syn] at hi
        rw [map_add, hi]
        exact CharTwo.add_self_eq_zero _
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [map_add Symp.form, LinearMap.add_apply, h₁, h₂, add_zero]
      | smul _ _ _ h₁ => rw [map_smul Symp.form, LinearMap.smul_apply, h₁, smul_zero]
    have hwt : Symp.weight (v.val + w.val) ≤ 2 * t :=
      (Symp.weight_add_le v.val w.val).trans (by have := v.property; have := w.property; omega)
    have hrad : v.val + w.val ∈ Symp.radical C.V := hd _ hD (Nat.lt_succ_of_le hwt)
    have hzero : v.val + w.val = 0 := by
      by_contra hne
      exact hn ⟨v.val + w.val, hrad, hne, hwt⟩
    exact Subtype.ext (funext fun j => CharTwo.add_eq_zero.1 (congrFun hzero j))
  have hle : ∑ j ∈ Finset.range (t + 1), (Fintype.card ι).choose j * 3 ^ j ≤
      2 ^ finrank F2 C.V := by
    rw [← Symp.card_weight_lt (ι := ι) (t + 1)]
    calc Nat.card {v : Symp ι F2 // Symp.weight v < t + 1}
        ≤ Nat.card (Fin (finrank F2 C.V) → F2) := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_injective syn hsyn
      _ = 2 ^ finrank F2 C.V := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  calc (∑ j ∈ Finset.range (t + 1), (Fintype.card ι).choose j * 3 ^ j) * 2 ^ C.numLogical
      ≤ 2 ^ finrank F2 C.V * 2 ^ C.numLogical := Nat.mul_le_mul_right _ hle
    _ = 2 ^ (Fintype.card ι + C.ebits) := by
      rw [← pow_add, add_comm, C.numLogical_add_finrank]

/-- **Nondegenerate EA Quantum Hamming Bound**:
`∑ j ≤ t, n.choose j * 3 ^ j ≤ 2 ^ (n - k + c)` (note `n - k + c = dim V`). -/
theorem hamming_bound {C : EAQECC ι} {t : ℕ} (hd : C.DistGE (2 * t + 1))
    (hn : ¬ C.IsDegenerateFor t) :
    ∑ j ∈ Finset.range (t + 1), (Fintype.card ι).choose j * 3 ^ j ≤
      2 ^ (Fintype.card ι - C.numLogical + C.ebits) := by
  have hmul := hamming_bound_mul hd hn
  have hle : C.numLogical ≤ Fintype.card ι := by
    have := C.numLogical_add_ebits_le
    omega
  have hexp : Fintype.card ι - C.numLogical + C.ebits + C.numLogical =
      Fintype.card ι + C.ebits := by
    omega
  rw [← hexp, pow_add] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos two_pos _)

/-! ## Part 4: EA-CSS Construction from Arbitrary Classical Codes -/

/-- The symplectic subspace of pairs `(x | z)` with `x ∈ C_X` and `z ∈ C_Z`, for arbitrary binary
linear codes `C_X, C_Z` (with no orthogonality assumption `C_X ≤ C_Z.dual`). -/
def cssSympSubspace (C_X C_Z : LinearCode F2 ι) : Submodule F2 (Symp ι F2) where
  carrier := {v | Symp.x v ∈ C_X ∧ Symp.z v ∈ C_Z}
  add_mem' := fun {v w} hv hw => ⟨by simpa using C_X.add_mem hv.1 hw.1,
    by simpa using C_Z.add_mem hv.2 hw.2⟩
  zero_mem' := ⟨C_X.zero_mem, C_Z.zero_mem⟩
  smul_mem' := fun c v hv => ⟨by simpa using C_X.smul_mem c hv.1,
    by simpa using C_Z.smul_mem c hv.2⟩

omit [Fintype ι] in
theorem mem_cssSympSubspace {C_X C_Z : LinearCode F2 ι} {v : Symp ι F2} :
    v ∈ cssSympSubspace C_X C_Z ↔ Symp.x v ∈ C_X ∧ Symp.z v ∈ C_Z :=
  Iff.rfl

omit [Fintype ι] in
/-- `cssSympSubspace C_X C_Z` is linearly isomorphic to `C_X × C_Z`. -/
def cssSympSubspaceEquiv (C_X C_Z : LinearCode F2 ι) :
    cssSympSubspace C_X C_Z ≃ₗ[F2] C_X × C_Z where
  toFun v := (⟨Symp.x v.val, v.property.1⟩, ⟨Symp.z v.val, v.property.2⟩)
  invFun p := ⟨Symp.mk p.1.val p.2.val, p.1.property, p.2.property⟩
  map_add' _ _ := Prod.ext (Subtype.ext (map_add Symp.x _ _)) (Subtype.ext (map_add Symp.z _ _))
  map_smul' _ _ := Prod.ext (Subtype.ext (map_smul Symp.x _ _)) (Subtype.ext (map_smul Symp.z _ _))
  left_inv v := Subtype.ext (Symp.mk_x_z v.val)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

omit [Fintype ι] in
theorem finrank_cssSympSubspace [Finite ι] (C_X C_Z : LinearCode F2 ι) :
    finrank F2 (cssSympSubspace C_X C_Z) = finrank F2 C_X + finrank F2 C_Z := by
  rw [(cssSympSubspaceEquiv C_X C_Z).finrank_eq, Module.finrank_prod]

/-- The EA-CSS code built from arbitrary binary linear codes `C_X` and `C_Z` (zero
dual-containment hypothesis required!). -/
def ofCSS (C_X C_Z : LinearCode F2 ι) : EAQECC ι :=
  ⟨cssSympSubspace C_X C_Z⟩

/-- The EA-CSS code built from arbitrary binary parity-check matrices `HX` and `HZ` (without
requiring `HX * HZᵀ = 0`). -/
def ofCSSCheck {ρX ρZ : Type*} (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) : EAQECC ι :=
  ofCSS (LinearCode.ofGenerator HX) (LinearCode.ofGenerator HZ)

/-- The check subspace of `ofCSSCheck HX HZ` is `rowSpace(HX, 0) ⊔ rowSpace(0, HZ)`. -/
theorem ofCSSCheck_V_eq_sup {ρX ρZ : Type*} [Finite ρX] [Finite ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) :
    (ofCSSCheck HX HZ).V =
      Submodule.span F2 (Set.range fun i => Symp.mk (HX.row i) 0) ⊔
        Submodule.span F2 (Set.range fun j => Symp.mk 0 (HZ.row j)) := by
  cases nonempty_fintype ρX
  cases nonempty_fintype ρZ
  refine le_antisymm ?_ (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
  · intro v hv
    obtain ⟨a, ha⟩ := LinearCode.mem_ofGenerator.1 hv.1
    obtain ⟨b, hb⟩ := LinearCode.mem_ofGenerator.1 hv.2
    have hv_eq : v = (∑ i : ρX, a i • Symp.mk (HX.row i) 0) +
        (∑ j : ρZ, b j • Symp.mk 0 (HZ.row j)) := by
      apply Symp.ext_xz
      · rw [map_add, map_sum, map_sum, ← ha]
        simp only [map_smul, Symp.x_mk, smul_zero, Finset.sum_const_zero, add_zero]
        ext k
        simp [Matrix.vecMul, dotProduct, Matrix.row]
      · rw [map_add, map_sum, map_sum, ← hb]
        simp only [map_smul, Symp.z_mk, smul_zero, Finset.sum_const_zero, zero_add]
        ext k
        simp [Matrix.vecMul, dotProduct, Matrix.row]
    rw [hv_eq]
    exact Submodule.add_mem_sup
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · rintro _ ⟨i, rfl⟩
    exact ⟨LinearCode.row_mem_ofGenerator HX i, (LinearCode.ofGenerator HZ).zero_mem⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨(LinearCode.ofGenerator HX).zero_mem, LinearCode.row_mem_ofGenerator HZ j⟩

/-- The symplectic dual of an EA-CSS subspace decouples into `C_Z.dual` and `C_X.dual`. -/
theorem mem_dual_ofCSS (C_X C_Z : LinearCode F2 ι) {v : Symp ι F2} :
    v ∈ Symp.dual (ofCSS C_X C_Z).V ↔ Symp.x v ∈ C_Z.dual ∧ Symp.z v ∈ C_X.dual := by
  rw [Symp.mem_dual, LinearCode.mem_dual, LinearCode.mem_dual]
  constructor
  · intro hv
    refine ⟨fun z hz => ?_, fun x hx => ?_⟩
    · have h := hv (Symp.mk 0 z) ⟨C_X.zero_mem, hz⟩
      rw [Symp.form_apply, Symp.z_mk, Symp.x_mk, zero_dotProduct, sub_zero] at h
      exact h
    · have h := hv (Symp.mk x 0) ⟨hx, C_Z.zero_mem⟩
      rw [Symp.form_apply, Symp.z_mk, Symp.x_mk, zero_dotProduct, zero_sub, neg_eq_zero] at h
      exact h
  · rintro ⟨hx, hz⟩ w hw
    rw [Symp.form_apply, hx _ hw.2, hz _ hw.1, sub_self]

/-- The isotropic radical of an EA-CSS code decouples as `(C_X ⊓ C_Z.dual) × (C_Z ⊓ C_X.dual)`. -/
theorem radical_ofCSS (C_X C_Z : LinearCode F2 ι) :
    Symp.radical (ofCSS C_X C_Z).V = cssSympSubspace (C_X ⊓ C_Z.dual) (C_Z ⊓ C_X.dual) := by
  ext v
  rw [Symp.mem_radical, mem_dual_ofCSS, mem_cssSympSubspace, ofCSS, mem_cssSympSubspace,
    Submodule.mem_inf, Submodule.mem_inf]
  tauto

/-- Helper: for binary matrices `A, B`, the dimension of `rowSpace A ⊓ ker B` plus `rank (A * Bᵀ)`
equals `rank A`. -/
private theorem finrank_ofGenerator_inf_dual_add_rank {ρ₁ ρ₂ : Type*} [Finite ρ₁] [Finite ρ₂]
    (A : Matrix ρ₁ ι F2) (B : Matrix ρ₂ ι F2) :
    finrank F2 ↥(LinearCode.ofGenerator A ⊓ (LinearCode.ofGenerator B).dual) + (A * Bᵀ).rank =
      A.rank := by
  cases nonempty_fintype ρ₁
  cases nonempty_fintype ρ₂
  let T : LinearCode.ofGenerator A →ₗ[F2] (ρ₂ → F2) :=
    B.mulVecLin.comp (LinearCode.ofGenerator A).subtype
  have hker_eq : LinearMap.ker T =
      ((LinearCode.ofGenerator A ⊓ (LinearCode.ofGenerator B).dual).comap
        (LinearCode.ofGenerator A).subtype) := by
    ext ⟨x, hx⟩
    simp only [T, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      Matrix.mulVecLin_apply, Submodule.mem_comap, Submodule.mem_inf,
      LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, hx, true_and]
  have hker_equiv : LinearMap.ker T ≃ₗ[F2]
      (LinearCode.ofGenerator A ⊓ (LinearCode.ofGenerator B).dual : LinearCode F2 ι) :=
    (LinearEquiv.ofEq _ _ hker_eq).trans
      { toFun := fun v => ⟨v.val.val, v.property⟩
        invFun := fun v => ⟨⟨v.val, v.property.1⟩, v.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hrange_eq : LinearMap.range T = LinearMap.range (B * Aᵀ).mulVecLin := by
    ext y
    simp only [T, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Matrix.mulVecLin_apply, Subtype.exists]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := LinearCode.mem_ofGenerator.1 hx
      refine ⟨c, ?_⟩
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    · rintro ⟨c, rfl⟩
      refine ⟨c ᵥ* A, LinearCode.vecMul_mem_ofGenerator A c, ?_⟩
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
  have hrank_T : finrank F2 (LinearMap.range T) = (A * Bᵀ).rank := by
    rw [hrange_eq]
    rw [Matrix.finrank_range_mulVecLin]
    rw [← Matrix.rank_transpose (B * Aᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hrank_T, hker_equiv.finrank_eq, LinearCode.finrank_ofGenerator] at hrn
  omega

/-- **EA-CSS Ebit Formula**: for arbitrary binary check matrices `HX` and `HZ`, the exact number of
ebits required by `EAQECC.ofCSSCheck HX HZ` is `Matrix.rank (HX * HZᵀ)`. -/
theorem eaCSS_ebits_eq_rank {ρX ρZ : Type*} [Finite ρX] [Finite ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) :
    (ofCSSCheck HX HZ).ebits = (HX * HZᵀ).rank := by
  cases nonempty_fintype ρX
  cases nonempty_fintype ρZ
  have hV : finrank F2 (ofCSSCheck HX HZ).V = HX.rank + HZ.rank := by
    rw [ofCSSCheck, ofCSS, finrank_cssSympSubspace, LinearCode.finrank_ofGenerator,
      LinearCode.finrank_ofGenerator]
  have hrad : finrank F2 (Symp.radical (ofCSSCheck HX HZ).V) =
      finrank F2 ↥(LinearCode.ofGenerator HX ⊓ (LinearCode.ofGenerator HZ).dual) +
        finrank F2 ↥(LinearCode.ofGenerator HZ ⊓ (LinearCode.ofGenerator HX).dual) := by
    rw [ofCSSCheck, radical_ofCSS, finrank_cssSympSubspace]
  have hX := finrank_ofGenerator_inf_dual_add_rank HX HZ
  have hZ := finrank_ofGenerator_inf_dual_add_rank HZ HX
  have htr : (HZ * HXᵀ).rank = (HX * HZᵀ).rank := by
    rw [← Matrix.rank_transpose (HZ * HXᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr] at hZ
  have hdim := (ofCSSCheck HX HZ).isoRank_add_two_mul_ebits
  rw [isoRank, hrad, hV] at hdim
  omega

/-- An EA-CSS code requires zero ebits if and only if `HX * HZᵀ = 0` (recovering standard CSS
codes). -/
theorem eaCSS_ebits_eq_zero_iff {ρX ρZ : Type*} [Finite ρX] [Finite ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) :
    (ofCSSCheck HX HZ).ebits = 0 ↔ HX * HZᵀ = 0 := by
  cases nonempty_fintype ρZ
  rw [eaCSS_ebits_eq_rank]
  rw [← Matrix.finrank_range_mulVecLin]
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h
    classical
    ext i j
    have h0 := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
    simp only [Matrix.mulVecLin_apply, LinearMap.zero_apply, Pi.zero_apply,
      Matrix.mulVec_single_one, Matrix.col_apply] at h0
    exact h0
  · rintro h
    rw [h]
    ext v i
    simp

/-- The isotropic rank of `ofCSSCheck HX HZ` satisfies
`s + 2 * rank (HX * HZᵀ) = rank HX + rank HZ`. -/
theorem eaCSS_isoRank_add {ρX ρZ : Type*} [Finite ρX] [Finite ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) :
    (ofCSSCheck HX HZ).isoRank + 2 * (HX * HZᵀ).rank = HX.rank + HZ.rank := by
  have hV : finrank F2 (ofCSSCheck HX HZ).V = HX.rank + HZ.rank := by
    rw [ofCSSCheck, ofCSS, finrank_cssSympSubspace, LinearCode.finrank_ofGenerator,
      LinearCode.finrank_ofGenerator]
  have hdim := (ofCSSCheck HX HZ).isoRank_add_two_mul_ebits
  rw [eaCSS_ebits_eq_rank, hV] at hdim
  exact hdim

/-- **EA-CSS Dimension Formula** (subtraction-free):
`k + rank HX + rank HZ = n + rank (HX * HZᵀ)`. -/
theorem eaCSS_numLogical_add {ρX ρZ : Type*} [Finite ρX] [Finite ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) :
    (ofCSSCheck HX HZ).numLogical + HX.rank + HZ.rank =
      Fintype.card ι + (HX * HZᵀ).rank := by
  have hV : finrank F2 (ofCSSCheck HX HZ).V = HX.rank + HZ.rank := by
    rw [ofCSSCheck, ofCSS, finrank_cssSympSubspace, LinearCode.finrank_ofGenerator,
      LinearCode.finrank_ofGenerator]
  have h := (ofCSSCheck HX HZ).numLogical_add_finrank
  rw [eaCSS_ebits_eq_rank, hV] at h
  omega

/-- **EA-CSS Dimension Formula**: `k = n + rank (HX * HZᵀ) - rank HX - rank HZ`. -/
theorem eaCSS_numLogical {ρX ρZ : Type*} [Finite ρX] [Finite ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) :
    (ofCSSCheck HX HZ).numLogical =
      Fintype.card ι + (HX * HZᵀ).rank - HX.rank - HZ.rank := by
  have h := eaCSS_numLogical_add HX HZ
  omega

/-- When `rank HX + rank HZ ≤ n`, the EA-CSS dimension formula also holds in the order
`k = n - rank HX - rank HZ + rank (HX * HZᵀ)`. -/
theorem eaCSS_numLogical_of_le {ρX ρZ : Type*} [Finite ρX] [Finite ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (hle : HX.rank + HZ.rank ≤ Fintype.card ι) :
    (ofCSSCheck HX HZ).numLogical =
      Fintype.card ι - HX.rank - HZ.rank + (HX * HZᵀ).rank := by
  have h := eaCSS_numLogical_add HX HZ
  omega

/-- EA-CSS distance decoupling: `(ofCSS C_X C_Z).DistGE d` holds if and only if every vector in
`C_Z.dual` of Hamming weight less than `d` lies in `C_X`, and every vector in `C_X.dual` of
Hamming weight less than `d` lies in `C_Z`. -/
theorem eaCSS_distGE_iff (C_X C_Z : LinearCode F2 ι) {d : ℕ} :
    (ofCSS C_X C_Z).DistGE d ↔
      (∀ x ∈ C_Z.dual, hammingNorm x < d → x ∈ C_X) ∧
        (∀ z ∈ C_X.dual, hammingNorm z < d → z ∈ C_Z) := by
  rw [distGE_iff_mem_V]
  have hwx : ∀ v : Symp ι F2, hammingNorm (Symp.x v) ≤ Symp.weight v := fun v =>
    Finset.card_le_card fun i hi => Symp.mem_support.2 (Or.inl (Finset.mem_filter.1 hi).2)
  have hwz : ∀ v : Symp ι F2, hammingNorm (Symp.z v) ≤ Symp.weight v := fun v =>
    Finset.card_le_card fun i hi => Symp.mem_support.2 (Or.inr (Finset.mem_filter.1 hi).2)
  have hmkX : ∀ x : ι → F2, Symp.weight (Symp.mk x 0) = hammingNorm x := fun x => by
    rw [Symp.weight, Symp.support_mk, hammingNorm]
    exact congrArg Finset.card (Finset.ext fun i => by simp)
  have hmkZ : ∀ z : ι → F2, Symp.weight (Symp.mk 0 z) = hammingNorm z := fun z => by
    rw [Symp.weight, Symp.support_mk, hammingNorm]
    exact congrArg Finset.card (Finset.ext fun i => by simp)
  constructor
  · intro h
    refine ⟨fun x hx hw => ?_, fun z hz hw => ?_⟩
    · have hv := h (Symp.mk x 0) ((mem_dual_ofCSS C_X C_Z).2 ⟨hx, C_X.dual.zero_mem⟩)
        (by rwa [hmkX])
      exact hv.1
    · have hv := h (Symp.mk 0 z) ((mem_dual_ofCSS C_X C_Z).2 ⟨C_Z.dual.zero_mem, hz⟩)
        (by rwa [hmkZ])
      exact hv.2
  · rintro ⟨hx, hz⟩ v hv hw
    obtain ⟨hvx, hvz⟩ := (mem_dual_ofCSS C_X C_Z).1 hv
    exact ⟨hx _ hvx (lt_of_le_of_lt (hwx v) hw), hz _ hvz (lt_of_le_of_lt (hwz v) hw)⟩

/-- Check-matrix form of EA-CSS distance decoupling. -/
theorem eaCSS_distGE_ofCSSCheck_iff {ρX ρZ : Type*}
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) {d : ℕ} :
    (ofCSSCheck HX HZ).DistGE d ↔
      (∀ x : ι → F2, HZ *ᵥ x = 0 → hammingNorm x < d → x ∈ LinearCode.ofGenerator HX) ∧
        (∀ z : ι → F2, HX *ᵥ z = 0 → hammingNorm z < d → z ∈ LinearCode.ofGenerator HZ) := by
  rw [ofCSSCheck, eaCSS_distGE_iff]
  simp only [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

/-- For a standard CSS code `D`, `EAQECC.ofCSS D.C_X D.C_Z` coincides with
`EAQECC.ofStabCode D.toStabCode`. -/
theorem ofCSS_eq_ofStabCode (D : CSSCode ι) :
    ofCSS D.C_X D.C_Z = ofStabCode D.toStabCode := by
  ext v
  rw [ofCSS, mem_cssSympSubspace, ofStabCode, CSSCode.mem_hat_toStabCode]

end EAQECC

/-! ## Part 5: Certified Concrete EAQECC Instances -/

/-! ### The Brun–Devetak–Hsieh `[[4, 1, 3; 1]]` code (`EA4131`) -/

namespace EA4131

/-- First isotropic generator `X Z Z X` of the `[[4, 1, 3; 1]]` code. -/
def g0 : Symp (Fin 4) F2 := Symp.mk ![1, 0, 0, 1] ![0, 1, 1, 0]

/-- Second isotropic generator `Y X X Y` of the `[[4, 1, 3; 1]]` code. -/
def g1 : Symp (Fin 4) F2 := Symp.mk ![1, 1, 1, 1] ![1, 0, 0, 1]

/-- First half `I X Z Z` of the hyperbolic pair of the `[[4, 1, 3; 1]]` code. -/
def p0 : Symp (Fin 4) F2 := Symp.mk ![0, 1, 0, 0] ![0, 0, 1, 1]

/-- Second half `X I X Z` of the hyperbolic pair of the `[[4, 1, 3; 1]]` code. -/
def q0 : Symp (Fin 4) F2 := Symp.mk ![1, 0, 1, 0] ![0, 0, 0, 1]

/-- The two isotropic generators `X Z Z X` and `Y X X Y`. -/
def isoGens : Fin 2 → Symp (Fin 4) F2 := ![g0, g1]

/-- The hyperbolic `X`-type generator `I X Z Z`. -/
def hypXGens : Fin 1 → Symp (Fin 4) F2 := ![p0]

/-- The hyperbolic `Z`-type generator `X I X Z`. -/
def hypZGens : Fin 1 → Symp (Fin 4) F2 := ![q0]

/-- All four generators in canonical Darboux order. -/
def allGens : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → Symp (Fin 4) F2 :=
  Sum.elim isoGens (Sum.elim hypXGens hypZGens)

theorem linearIndependent_allGens : LinearIndependent F2 allGens := by
  rw [Fintype.linearIndependent_iff]
  exact (by decide : ∀ f : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → F2,
    (∑ i, f i • allGens i) = 0 → ∀ i, f i = 0)

/-- The `[[4, 1, 3; 1]]` Brun–Devetak–Hsieh EAQECC on `Fin 4`, obtained by placing the fifth qubit
of the five-qubit code on Bob's noiseless half-ebit. -/
def code : EAQECC (Fin 4) :=
  ⟨Submodule.span F2 (Set.range allGens)⟩

/-- Explicit Darboux basis of `EA4131.code` with `s = 2` isotropic generators and `c = 1`
hyperbolic pair. -/
def darbouxBasis : Symp.DarbouxBasis code.V 2 1 :=
  Symp.DarbouxBasis.ofRelations isoGens hypXGens hypZGens
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    linearIndependent_allGens

/-- `EA4131` uses `4` physical qubits on Alice's side. -/
theorem card_index : Fintype.card (Fin 4) = 4 :=
  Fintype.card_fin 4

/-- `EA4131` has `s = 2` independent isotropic generators. -/
theorem isoRank_code : code.isoRank = 2 :=
  darbouxBasis.iso_card_eq.symm

/-- `EA4131` consumes `c = 1` ebit. -/
theorem ebits_code : code.ebits = 1 :=
  darbouxBasis.hyp_card_eq.symm

/-- `EA4131` has total check rank `4`. -/
theorem rank_code : code.rank = 4 :=
  darbouxBasis.finrank_eq

/-- `EA4131` encodes `k = 1` logical qubit. -/
theorem numLogical_code : code.numLogical = 1 := by
  have h := code.numLogical_add_isoRank_add_ebits
  rw [isoRank_code, ebits_code, card_index] at h
  omega

/-- Parameterization of the 4-dimensional dual space `V^⊥` of `EA4131` by the four free bits
`(x₁, x₂, z₂, z₃)`. -/
def dualParam (x1 x2 z2 z3 : F2) : Symp (Fin 4) F2 :=
  Symp.mk ![x1 + z2, x1, x2, x1 + x2 + z2 + z3] ![x1 + x2 + z3, x1 + z2 + z3, z2, z3]

private theorem eq_dualParam_of_mem_dual {v : Symp (Fin 4) F2} (hv : v ∈ Symp.dual code.V) :
    v = dualParam (Symp.x v 1) (Symp.x v 2) (Symp.z v 2) (Symp.z v 3) := by
  have h0 : Symp.form g0 v = 0 := Symp.mem_dual.1 hv g0 (Submodule.subset_span ⟨Sum.inl 0, rfl⟩)
  have h1 : Symp.form g1 v = 0 := Symp.mem_dual.1 hv g1 (Submodule.subset_span ⟨Sum.inl 1, rfl⟩)
  have hp : Symp.form p0 v = 0 :=
    Symp.mem_dual.1 hv p0 (Submodule.subset_span ⟨Sum.inr (Sum.inl 0), rfl⟩)
  have hq : Symp.form q0 v = 0 :=
    Symp.mem_dual.1 hv q0 (Submodule.subset_span ⟨Sum.inr (Sum.inr 0), rfl⟩)
  simp only [Symp.form_apply, dotProduct, Fin.sum_univ_four, g0, g1, p0, q0, Symp.x_mk, Symp.z_mk,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add,
    add_zero, CharTwo.sub_eq_add] at h0 h1 hp hq
  have hz0 : Symp.z v 0 = Symp.x v 1 + Symp.x v 2 + Symp.z v 3 := by
    have h := congrArg (· + Symp.z v 0) h0
    have hlhs : Symp.x v 1 + Symp.x v 2 + (Symp.z v 0 + Symp.z v 3) + Symp.z v 0 =
        Symp.x v 1 + Symp.x v 2 + Symp.z v 3 := by
      have h2 := CharTwo.add_self_eq_zero (Symp.z v 0)
      linear_combination h2
    rw [hlhs, zero_add] at h
    exact h.symm
  have hx3 : Symp.x v 3 = Symp.x v 1 + Symp.x v 2 + Symp.z v 2 + Symp.z v 3 := by
    have h := congrArg (· + Symp.x v 3) hq
    have hlhs : Symp.x v 3 + (Symp.z v 0 + Symp.z v 2) + Symp.x v 3 = Symp.z v 0 + Symp.z v 2 := by
      have h2 := CharTwo.add_self_eq_zero (Symp.x v 3)
      linear_combination h2
    rw [hlhs, zero_add, hz0] at h
    linear_combination -h
  have hz1 : Symp.z v 1 = Symp.x v 1 + Symp.z v 2 + Symp.z v 3 := by
    have h := congrArg (· + Symp.z v 1) hp
    have hlhs : Symp.x v 2 + Symp.x v 3 + Symp.z v 1 + Symp.z v 1 = Symp.x v 2 + Symp.x v 3 := by
      have h2 := CharTwo.add_self_eq_zero (Symp.z v 1)
      linear_combination h2
    rw [hlhs, zero_add, hx3] at h
    have hx2 := CharTwo.add_self_eq_zero (Symp.x v 2)
    linear_combination -h + hx2
  have hx0 : Symp.x v 0 = Symp.x v 1 + Symp.z v 2 := by
    have h := congrArg (· + Symp.x v 0) h1
    have hlhs : Symp.x v 0 + Symp.x v 3 + (Symp.z v 0 + Symp.z v 1 + Symp.z v 2 + Symp.z v 3) +
        Symp.x v 0 = Symp.x v 3 + (Symp.z v 0 + Symp.z v 1 + Symp.z v 2 + Symp.z v 3) := by
      have h2 := CharTwo.add_self_eq_zero (Symp.x v 0)
      linear_combination h2
    rw [hlhs, zero_add, hz0, hx3, hz1] at h
    have hx1 := CharTwo.add_self_eq_zero (Symp.x v 1)
    have hx2 := CharTwo.add_self_eq_zero (Symp.x v 2)
    have hz2 := CharTwo.add_self_eq_zero (Symp.z v 2)
    have hz3 := CharTwo.add_self_eq_zero (Symp.z v 3)
    linear_combination -h + hx1 + hx2 + hz2 + 2 * hz3
  apply Symp.ext_xz <;> funext i <;> fin_cases i <;> simp [dualParam, hx0, hx3, hz0, hz1]

/-- `EA4131` has EA distance at least `3` (corrects every single-qubit error on Alice). -/
theorem distGE_code : code.DistGE 3 := by
  intro v hv hw
  have hparam := eq_dualParam_of_mem_dual hv
  rw [hparam] at hw ⊢
  have h0 : dualParam (Symp.x v 1) (Symp.x v 2) (Symp.z v 2) (Symp.z v 3) = 0 :=
    (by decide : ∀ a b c d : F2,
      Symp.weight (dualParam a b c d) < 3 → dualParam a b c d = 0) _ _ _ _ hw
  rw [h0]
  exact zero_mem _

/-- A weight-3 logical operator `Z X Z I` in `V^⊥ \ (V ⊓ V^⊥)` of `EA4131`. -/
def logicalOp : Symp (Fin 4) F2 := Symp.mk ![0, 1, 0, 0] ![1, 0, 1, 0]

theorem logicalOp_mem_dual : logicalOp ∈ Symp.dual code.V := by
  rw [code, Symp.mem_dual]
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨idx, rfl⟩
    revert idx
    decide
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul _ _ _ h₁ => simp [h₁]

theorem logicalOp_notMem_radical : logicalOp ∉ Symp.radical code.V := by
  rw [← darbouxBasis.span_iso]
  intro h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 h
  exact (by decide : ∀ c : Fin 2 → F2, (∑ k, c k • isoGens k) ≠ logicalOp) c hc

theorem weight_logicalOp : Symp.weight logicalOp = 3 := by
  decide

/-- The exact EA distance of `EA4131` is `3`. -/
theorem distance_code : code.distance = 3 := by
  refine le_antisymm ?_ (EAQECC.le_distance_iff.2 distGE_code)
  have hle := iInf_le
    (fun v : {v : Symp (Fin 4) F2 // v ∈ Symp.dual code.V ∧ v ∉ Symp.radical code.V} =>
      (Symp.weight v.val : ℕ∞))
    ⟨logicalOp, logicalOp_mem_dual, logicalOp_notMem_radical⟩
  simpa [EAQECC.distance, weight_logicalOp] using hle

/-- Every nonzero element of the isotropic radical of `EA4131` has weight `4`. -/
theorem weight_eq_four_of_mem_radical {v : Symp (Fin 4) F2} (hv : v ∈ Symp.radical code.V)
    (hv0 : v ≠ 0) : Symp.weight v = 4 := by
  rw [← darbouxBasis.span_iso] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hv
  exact (by decide : ∀ c : Fin 2 → F2,
    (∑ k, c k • isoGens k) ≠ 0 → Symp.weight (∑ k, c k • isoGens k) = 4) c hv0

/-- `EA4131` is nondegenerate for single-qubit Alice errors. -/
theorem not_isDegenerateFor_one : ¬ code.IsDegenerateFor 1 := by
  rintro ⟨v, hv, hv0, hw⟩
  have h4 := weight_eq_four_of_mem_radical hv hv0
  omega

/-- `EA4131` is nondegenerate. -/
theorem not_isDegenerate : ¬ code.IsDegenerate := by
  rintro ⟨v, hv, hv0, hlt⟩
  rw [distance_code, weight_eq_four_of_mem_radical hv hv0] at hlt
  exact absurd (Nat.cast_lt.1 hlt) (by decide)

/-- `EA4131` saturates the EA quantum Singleton bound: `k + 2 * (d - 1) = n + c` (`1 + 4 = 4 + 1`).
-/
theorem singleton_bound_eq :
    code.numLogical + 2 * (3 - 1) = Fintype.card (Fin 4) + code.ebits := by
  have _ := EAQECC.singleton_bound distGE_code (by rw [card_index])
  rw [numLogical_code, card_index, ebits_code]

/-- Verification of the nondegenerate EA quantum Hamming bound on `EA4131`:
`1 + 4 * 3 = 13 ≤ 16 = 2 ^ (4 - 1 + 1)`. -/
theorem hamming_bound_values :
    (∑ j ∈ Finset.range 2, (Fintype.card (Fin 4)).choose j * 3 ^ j) = 13 ∧
      2 ^ (Fintype.card (Fin 4) - code.numLogical + code.ebits) = 16 := by
  have _ := EAQECC.hamming_bound (t := 1) distGE_code not_isDegenerateFor_one
  rw [numLogical_code, ebits_code, card_index]
  exact ⟨by decide, by decide⟩

end EA4131

/-! ### The `[[3, 1, 3; 2]]` EA-CSS code (`EA3132`) -/

namespace EA3132

/-- Parity-check matrix of the classical `[3, 1, 3]` binary repetition code, used for both `HX`
and `HZ` in the `[[3, 1, 3; 2]]` EA-CSS code. -/
def H : Matrix (Fin 2) (Fin 3) F2 :=
  !![1, 1, 0; 0, 1, 1]

/-- A right inverse of `H`, certifying `H.rank = 2`. -/
def HRightInv : Matrix (Fin 3) (Fin 2) F2 :=
  !![1, 0; 0, 0; 0, 1]

theorem H_mul_HRightInv : H * HRightInv = 1 := by
  decide

theorem rank_H : H.rank = 2 :=
  (Matrix.rank_eq_card_of_mul_eq_one H_mul_HRightInv).trans (Fintype.card_fin 2)

theorem H_mul_transpose_H_sq : (H * Hᵀ) * (H * Hᵀ) = 1 := by
  decide

theorem rank_H_mul_transpose_H : (H * Hᵀ).rank = 2 :=
  (Matrix.rank_eq_card_of_mul_eq_one H_mul_transpose_H_sq).trans (Fintype.card_fin 2)

/-- The `[[3, 1, 3; 2]]` EA-CSS code built from two copies of the classical `[3, 1, 3]` repetition
code (`V = span {XXI, IXX, ZZI, IZZ}`, `V^⊥ = span {XXX, ZZZ}`).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/ea_3_1_3-2> -/
def code : EAQECC (Fin 3) :=
  EAQECC.ofCSSCheck H H

/-- `EA3132` uses `3` physical qubits on Alice's side. -/
theorem card_index : Fintype.card (Fin 3) = 3 :=
  Fintype.card_fin 3

/-- `EA3132` consumes `c = 2` ebits. -/
theorem ebits_code : code.ebits = 2 := by
  rw [code, EAQECC.eaCSS_ebits_eq_rank, rank_H_mul_transpose_H]

/-- `EA3132` has `s = 0` isotropic generators (purely entanglement-assisted). -/
theorem isoRank_code : code.isoRank = 0 := by
  have h := EAQECC.eaCSS_isoRank_add H H
  rw [rank_H, rank_H_mul_transpose_H] at h
  change code.isoRank + 2 * 2 = 2 + 2 at h
  omega

/-- `EA3132` has total check rank `4`. -/
theorem rank_code : code.rank = 4 := by
  have h := code.isoRank_add_two_mul_ebits
  rw [isoRank_code, ebits_code] at h
  exact h.symm

/-- `EA3132` encodes `k = 1` logical qubit. -/
theorem numLogical_code : code.numLogical = 1 := by
  have h := EAQECC.eaCSS_numLogical_add H H
  rw [rank_H, rank_H_mul_transpose_H, card_index] at h
  change code.numLogical + 2 + 2 = 3 + 2 at h
  omega

/-- The symplectic dual of `EA3132.code.V` is `span {XXX, ZZZ}`. -/
theorem dual_eq_span :
    Symp.dual code.V = Submodule.span F2 ({Symp.mk (1 : Fin 3 → F2) 0, Symp.mk 0 1} :
      Set (Symp (Fin 3) F2)) := by
  ext v
  rw [code, EAQECC.ofCSSCheck, EAQECC.mem_dual_ofCSS, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck, LinearCode.mem_ofCheck, Submodule.mem_span_pair]
  constructor
  · rintro ⟨hx, hz⟩
    have hconst : ∀ u : Fin 3 → F2, H *ᵥ u = 0 → u = u 0 • (1 : Fin 3 → F2) := by decide
    refine ⟨Symp.x v 0, Symp.z v 0, ?_⟩
    apply Symp.ext_xz
    · simpa [Symp.smul_mk] using (hconst (Symp.x v) hx).symm
    · simpa [Symp.smul_mk] using (hconst (Symp.z v) hz).symm
  · rintro ⟨a, b, rfl⟩
    refine ⟨?_, ?_⟩ <;>
      simpa [Symp.smul_mk] using (by decide : ∀ c : F2, H *ᵥ (c • (1 : Fin 3 → F2)) = 0) _

/-- `EA3132` has EA distance at least `3`. -/
theorem distGE_code : code.DistGE 3 := by
  rw [code, EAQECC.eaCSS_distGE_ofCSSCheck_iff]
  have h0 : ∀ x : Fin 3 → F2, H *ᵥ x = 0 → hammingNorm x < 3 → x = 0 := by decide
  refine ⟨fun x hx hw => ?_, fun z hz hw => ?_⟩
  · rw [h0 x hx hw]; exact (LinearCode.ofGenerator H).zero_mem
  · rw [h0 z hz hw]; exact (LinearCode.ofGenerator H).zero_mem

/-- The weight-3 logical operator `X X X` lies in `V^⊥ \ (V ⊓ V^⊥)`. -/
def logicalX : Symp (Fin 3) F2 := Symp.mk 1 0

theorem logicalX_mem_dual : logicalX ∈ Symp.dual code.V := by
  rw [dual_eq_span]
  exact Submodule.subset_span (Set.mem_insert _ _)

theorem logicalX_notMem_radical : logicalX ∉ Symp.radical code.V := by
  intro h
  have h0 : finrank F2 (Symp.radical code.V) = 0 := isoRank_code
  have hbot : Symp.radical code.V = ⊥ := Submodule.finrank_eq_zero.1 h0
  rw [hbot, Submodule.mem_bot] at h
  exact absurd h (by decide)

theorem weight_logicalX : Symp.weight logicalX = 3 := by
  decide

/-- The exact EA distance of `EA3132` is `3`. -/
theorem distance_code : code.distance = 3 := by
  refine le_antisymm ?_ (EAQECC.le_distance_iff.2 distGE_code)
  have hle := iInf_le
    (fun v : {v : Symp (Fin 3) F2 // v ∈ Symp.dual code.V ∧ v ∉ Symp.radical code.V} =>
      (Symp.weight v.val : ℕ∞))
    ⟨logicalX, logicalX_mem_dual, logicalX_notMem_radical⟩
  simpa [EAQECC.distance, weight_logicalX] using hle

/-- Because `s = 0` (`radical = ⊥`), `EA3132` is nondegenerate for every error weight `t`. -/
theorem not_isDegenerateFor (t : ℕ) : ¬ code.IsDegenerateFor t := by
  rintro ⟨v, hv, hv0, -⟩
  have hbot : Symp.radical code.V = ⊥ := Submodule.finrank_eq_zero.1 isoRank_code
  rw [hbot, Submodule.mem_bot] at hv
  exact hv0 hv

/-- `EA3132` saturates `k + 2 * (d - 1) = n + c` (`1 + 4 = 3 + 2`). -/
theorem singleton_bound_eq :
    code.numLogical + 2 * (3 - 1) = Fintype.card (Fin 3) + code.ebits := by
  rw [numLogical_code, card_index, ebits_code]

/-- `EA3132` lies in the regime `n < 2 * (d - 1)` (`3 < 4`) and satisfies the
Grassl–Huber–Winter bound `k ≤ c` (`1 ≤ 2`). -/
theorem ghw_bound : code.numLogical ≤ code.ebits :=
  EAQECC.numLogical_le_ebits_of_lt_two_mul distGE_code (by rw [card_index]; omega)

end EA3132
