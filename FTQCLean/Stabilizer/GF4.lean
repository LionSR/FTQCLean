/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual
import FTQCLean.ForMathlib.FiniteField.GF4
import FTQCLean.Stabilizer.Distance
import FTQCLean.Stabilizer.Generators

/-!
# The GF(4) representation of stabilizer codes

The binary symplectic space `Symp ι F2` identifies as an `F2`-vector space with `ι → GF4` by
sending `(x | z)` to `i ↦ x i + z i * ω`: at each qubit, `0, 1, ω, ω²` represent `I, X, Z, Y`.
Under this identification (`Symp.gf4Equiv`), the symplectic weight becomes the Hamming weight over
`GF4`, the symplectic form becomes the trace-Hermitian form `∑ i, tr (conj (u i) * v i)`, and
isotropic subspaces correspond to additive (`F2`-linear) codes over `GF4` that are contained in
their trace-Hermitian dual (`LinearCode.traceHermDual`).

For a `GF4`-linear code `C`, the trace-Hermitian dual coincides with the Hermitian dual
`C.hermitianDual GF4.conj` (Gottesman, Proposition 5.3). Consequently, every Hermitian
self-orthogonal `[n, k]` linear code over `GF4` yields an `[[n, n - 2k, d]]` stabilizer code
(`StabCode.ofLinearGF4`) whose distance is at least the minimum distance of the Hermitian dual
(Gottesman, Theorem 5.2).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Sections 5.2.3 and 5.2.4, Proposition 5.3 and Theorem 5.2, pp. 82-84.

## Main definitions

* `Symp.gf4Equiv`: the `F2`-linear equivalence `Symp ι F2 ≃ₗ[F2] (ι → GF4)`.
* `LinearCode.traceHermDual`: the dual of an additive (`F2`-linear) code over `GF4` for the
  trace-Hermitian form.
* `StabCode.ofAdditiveGF4`: a stabilizer code from a trace-Hermitian self-orthogonal additive
  code over `GF4`.
* `StabCode.ofLinearGF4`: a stabilizer code from a Hermitian self-orthogonal `GF4`-linear code
  (Theorem 5.2).

## Main statements

* `GF4.traceHerm_nondegenerate`: the trace-Hermitian form on `GF4` is nondegenerate.
* `Symp.hammingNorm_gf4Equiv`, `Symp.wordForm_traceHerm_gf4Equiv`: `gf4Equiv` preserves weight
  and carries the symplectic form to the trace-Hermitian word form.
* `Symp.dual_map_gf4Equiv`, `Symp.dual_comap_gf4Equiv`, `Symp.isIsotropic_comap_gf4Equiv_iff`:
  symplectic duality and isotropy correspond to the trace-Hermitian dual.
* `LinearCode.traceHermDual_eq_hermitianDual`: for a `GF4`-linear code the trace-Hermitian dual
  equals the Hermitian dual (Proposition 5.3).
* `StabCode.hat_ofAdditiveGF4`, `StabCode.rank_ofAdditiveGF4`,
  `StabCode.numLogical_ofAdditiveGF4_add`, `StabCode.distGE_ofAdditiveGF4_iff`,
  `StabCode.minDist_traceHermDual_le_distance`: parameters and distance of `ofAdditiveGF4`.
* `StabCode.rank_ofLinearGF4`, `StabCode.numLogical_ofLinearGF4_add`,
  `StabCode.distGE_ofLinearGF4_iff`, `StabCode.minDist_hermitianDual_le_distance`:
  parameters and distance of `ofLinearGF4` (Theorem 5.2).
-/

open Finset Module Matrix

/-! ### Properties of the trace-Hermitian form on `GF4` -/

namespace GF4

/-- The trace-Hermitian form on `GF4` is nondegenerate (Gottesman, Section 5.2.3, p. 82). -/
theorem traceHerm_nondegenerate : traceHerm.Nondegenerate :=
  ⟨fun _ h => eq_zero_of_traceHerm_eq_zero h,
    fun _ h => eq_zero_of_traceHerm_eq_zero fun b => by rw [traceHerm_comm]; exact h b⟩

/-- The trace-Hermitian form on `GF4` is reflexive. -/
theorem traceHerm_isRefl : traceHerm.IsRefl :=
  fun _ _ h => by rwa [traceHerm_comm]

/-- Conjugation on `GF4` is bijective. -/
theorem conj_bijective : Function.Bijective conj :=
  Function.Involutive.bijective conj_conj

/-- Scalar multiplication by `F2` acts coordinatewise on `GF4`. -/
theorem smul_mk (c x z : F2) : c • (⟨x, z⟩ : GF4) = ⟨c * x, c * z⟩ := by
  rw [Algebra.smul_def, algebraMap_apply]
  revert c x z
  decide

end GF4

/-! ### The `F2`-linear equivalence between `Symp ι F2` and `ι → GF4` -/

namespace Symp

variable {ι : Type*}

/-- The `F2`-linear equivalence identifying a binary symplectic vector `(x | z)` with the `GF4`
word `i ↦ x i + z i * ω` (Gottesman, Section 5.2.3, Table 5.1, p. 82). -/
def gf4Equiv (ι : Type*) : Symp ι F2 ≃ₗ[F2] (ι → GF4) where
  toFun v i := ⟨x v i, z v i⟩
  invFun u := mk (fun i => (u i).re) (fun i => (u i).im)
  map_add' _ _ := rfl
  map_smul' c v := by
    funext i
    simp [GF4.smul_mk]
  left_inv v := mk_x_z v
  right_inv _ := rfl

@[simp]
theorem gf4Equiv_apply (v : Symp ι F2) (i : ι) :
    gf4Equiv ι v i = ⟨x v i, z v i⟩ :=
  rfl

theorem gf4Equiv_symm_apply (u : ι → GF4) :
    (gf4Equiv ι).symm u = mk (fun i => (u i).re) (fun i => (u i).im) :=
  rfl

@[simp]
theorem x_gf4Equiv_symm (u : ι → GF4) (i : ι) :
    x ((gf4Equiv ι).symm u) i = (u i).re :=
  rfl

@[simp]
theorem z_gf4Equiv_symm (u : ι → GF4) (i : ι) :
    z ((gf4Equiv ι).symm u) i = (u i).im :=
  rfl

/-- Under `gf4Equiv`, the Hamming weight over `GF4` equals the symplectic weight
(Gottesman, Section 5.2.3, p. 82). -/
@[simp]
theorem hammingNorm_gf4Equiv [Fintype ι] (v : Symp ι F2) :
    hammingNorm (gf4Equiv ι v) = weight v := by
  rw [hammingNorm, weight_eq_sum, Finset.card_filter]
  refine sum_congr rfl fun i _ => ?_
  have key : ∀ a b : F2, (⟨a, b⟩ : GF4) ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by decide
  simp [key]

/-- Under `(gf4Equiv ι).symm`, the symplectic weight equals the Hamming weight over `GF4`. -/
@[simp]
theorem weight_gf4Equiv_symm [Fintype ι] (u : ι → GF4) :
    weight ((gf4Equiv ι).symm u) = hammingNorm u := by
  rw [← hammingNorm_gf4Equiv, LinearEquiv.apply_symm_apply]

/-- Under `gf4Equiv`, the trace-Hermitian form on `ι → GF4` agrees with the binary symplectic
form (Gottesman, Section 5.2.3, eq. (5.16), p. 82). -/
theorem wordForm_traceHerm_gf4Equiv [Fintype ι] (v w : Symp ι F2) :
    LinearCode.wordForm GF4.traceHerm (gf4Equiv ι v) (gf4Equiv ι w) = form v w := by
  rw [LinearCode.wordForm_apply, form_eq_add]
  simp only [gf4Equiv_apply, GF4.traceHerm_mk, sum_add_distrib]
  rfl

/-- Under `(gf4Equiv ι).symm`, the binary symplectic form agrees with the trace-Hermitian form. -/
theorem form_gf4Equiv_symm [Fintype ι] (u v : ι → GF4) :
    form ((gf4Equiv ι).symm u) ((gf4Equiv ι).symm v) =
      LinearCode.wordForm GF4.traceHerm u v := by
  rw [← wordForm_traceHerm_gf4Equiv, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end Symp

/-! ### Trace-Hermitian dual and Gottesman Proposition 5.3 -/

namespace LinearCode

variable {ι : Type*} [Fintype ι]

/-- The trace-Hermitian dual of an additive (`F2`-linear) code over `GF4`: the words `y` with
`∑ i, GF4.traceHerm (x i) (y i) = 0` for every codeword `x`
(Gottesman, Section 5.2.3, p. 83). -/
def traceHermDual (C : Submodule F2 (ι → GF4)) : Submodule F2 (ι → GF4) :=
  dualWith GF4.traceHerm C

theorem mem_traceHermDual {C : Submodule F2 (ι → GF4)} {y : ι → GF4} :
    y ∈ traceHermDual C ↔ ∀ x ∈ C, ∑ i, GF4.traceHerm (x i) (y i) = 0 :=
  Iff.rfl

theorem traceHermDual_anti {C D : Submodule F2 (ι → GF4)} (h : C ≤ D) :
    traceHermDual D ≤ traceHermDual C :=
  dualWith_anti _ h

/-- The `F2`-dimensions of an additive `GF4` code and its trace-Hermitian dual add up to `2 |ι|`
(Gottesman, Section 5.2.3, p. 83). -/
theorem finrank_traceHermDual_add_finrank (C : Submodule F2 (ι → GF4)) :
    finrank F2 (traceHermDual C) + finrank F2 C = 2 * Fintype.card ι := by
  have h := finrank_dualWith_add_finrank GF4.traceHerm_nondegenerate C
  rw [GF4.finrank_eq_two, mul_comm] at h
  exact h

/-- The trace-Hermitian double dual of an additive `GF4` code is the code itself. -/
@[simp]
theorem traceHermDual_traceHermDual (C : Submodule F2 (ι → GF4)) :
    traceHermDual (traceHermDual C) = C :=
  dualWith_dualWith GF4.traceHerm_nondegenerate GF4.traceHerm_isRefl C

/-- **Gottesman Proposition 5.3** (p. 83): for a `GF4`-linear code `C`, its trace-Hermitian dual
coincides with its Hermitian dual. -/
theorem traceHermDual_eq_hermitianDual (C : LinearCode GF4 ι) :
    traceHermDual (C.restrictScalars F2) = (C.hermitianDual GF4.conj).restrictScalars F2 := by
  ext y
  rw [mem_traceHermDual, Submodule.restrictScalars_mem, mem_hermitianDual]
  constructor
  · intro hy x hx
    have h1 : GF4.tr (∑ i, GF4.conj (x i) * y i) = 0 := by
      rw [map_sum]
      exact hy x hx
    have h2 : GF4.tr (GF4.ω * ∑ i, GF4.conj (x i) * y i) = 0 := by
      have hω : GF4.conj (GF4.ω ^ 2) = GF4.ω := by decide
      have hmul : GF4.ω * ∑ i, GF4.conj (x i) * y i =
          ∑ i, GF4.conj ((GF4.ω ^ 2 • x) i) * y i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, map_mul, hω, mul_assoc]
      rw [hmul, map_sum]
      exact hy (GF4.ω ^ 2 • x) (C.smul_mem _ hx)
    exact GF4.eq_zero_of_tr_eq_zero_of_tr_ω_mul_eq_zero h1 h2
  · intro hy x hx
    change ∑ i, GF4.tr (GF4.conj (x i) * y i) = 0
    rw [← map_sum, hy x hx, map_zero]

/-- A `GF4`-linear code is Hermitian self-orthogonal if and only if its underlying additive code
is trace-Hermitian self-orthogonal (Gottesman, Proposition 5.3, p. 83). -/
theorem le_hermitianDual_iff_restrictScalars_le_traceHermDual (C : LinearCode GF4 ι) :
    C ≤ C.hermitianDual GF4.conj ↔
      C.restrictScalars F2 ≤ traceHermDual (C.restrictScalars F2) := by
  rw [traceHermDual_eq_hermitianDual]
  rfl

omit [Fintype ι] in
/-- The `F2`-dimension of a `GF4`-linear code is twice its `GF4`-dimension. -/
theorem finrank_restrictScalars_eq_two_mul [Finite ι] (C : LinearCode GF4 ι) :
    finrank F2 (C.restrictScalars F2) = 2 * finrank GF4 C := by
  cases nonempty_fintype ι
  have hcard : Nat.card (C.restrictScalars F2) = Nat.card C :=
    Nat.card_congr
      { toFun := fun x => ⟨x.val, x.property⟩
        invFun := fun x => ⟨x.val, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Module.natCard_eq_pow_finrank (K := F2) (V := C.restrictScalars F2),
    Module.natCard_eq_pow_finrank (K := GF4) (V := C),
    Nat.card_zmod, Nat.card_eq_fintype_card, GF4.card, show (4 : ℕ) = 2 ^ 2 by rfl,
    ← pow_mul] at hcard
  exact Nat.pow_right_injective le_rfl hcard

end LinearCode

/-! ### Correspondence between symplectic duals and trace-Hermitian duals -/

namespace Symp

variable {ι : Type*} [Fintype ι]

/-- Under `gf4Equiv`, the symplectic dual of a subspace maps to the trace-Hermitian dual of its
image (Gottesman, Section 5.2.3, p. 83). -/
theorem dual_map_gf4Equiv (W : Submodule F2 (Symp ι F2)) :
    (dual W).map (gf4Equiv ι).toLinearMap =
      LinearCode.traceHermDual (W.map (gf4Equiv ι).toLinearMap) := by
  ext u
  rw [Submodule.mem_map, LinearCode.mem_traceHermDual]
  constructor
  · rintro ⟨w, hw, rfl⟩ x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
    change LinearCode.wordForm GF4.traceHerm (gf4Equiv ι v) (gf4Equiv ι w) = 0
    rw [wordForm_traceHerm_gf4Equiv]
    exact hw v hv
  · intro hu
    refine ⟨(gf4Equiv ι).symm u, fun v hv => ?_, (gf4Equiv ι).apply_symm_apply u⟩
    rw [← wordForm_traceHerm_gf4Equiv, LinearEquiv.apply_symm_apply]
    exact hu (gf4Equiv ι v) ⟨v, hv, rfl⟩

/-- The symplectic dual of the preimage of an additive `GF4` code under `gf4Equiv` is the
preimage of its trace-Hermitian dual. -/
theorem dual_comap_gf4Equiv (C : Submodule F2 (ι → GF4)) :
    dual (C.comap (gf4Equiv ι).toLinearMap) =
      (LinearCode.traceHermDual C).comap (gf4Equiv ι).toLinearMap := by
  ext w
  rw [mem_dual, Submodule.mem_comap, LinearCode.mem_traceHermDual]
  constructor
  · intro hw x hx
    change LinearCode.wordForm GF4.traceHerm x (gf4Equiv ι w) = 0
    have hpre : (gf4Equiv ι).symm x ∈ C.comap (gf4Equiv ι).toLinearMap := by
      simpa using hx
    have h0 := hw _ hpre
    rwa [← wordForm_traceHerm_gf4Equiv, LinearEquiv.apply_symm_apply] at h0
  · intro hw v hv
    rw [← wordForm_traceHerm_gf4Equiv]
    exact hw (gf4Equiv ι v) hv

/-- An additive `GF4` code has isotropic symplectic preimage if and only if it is contained in
its trace-Hermitian dual (Gottesman, Section 5.2.3, p. 83). -/
theorem isIsotropic_comap_gf4Equiv_iff {C : Submodule F2 (ι → GF4)} :
    IsIsotropic (C.comap (gf4Equiv ι).toLinearMap) ↔ C ≤ LinearCode.traceHermDual C := by
  rw [isIsotropic_iff_le_dual, dual_comap_gf4Equiv]
  constructor
  · intro h x hx
    have hpre : (gf4Equiv ι).symm x ∈ C.comap (gf4Equiv ι).toLinearMap := by
      simpa using hx
    simpa using h hpre
  · intro h v hv
    exact h hv

/-- A subspace of `Symp ι F2` is isotropic if and only if its image under `gf4Equiv` is contained
in its trace-Hermitian dual. -/
theorem isIsotropic_iff_map_gf4Equiv {W : Submodule F2 (Symp ι F2)} :
    IsIsotropic W ↔
      W.map (gf4Equiv ι).toLinearMap ≤
        LinearCode.traceHermDual (W.map (gf4Equiv ι).toLinearMap) := by
  rw [← isIsotropic_comap_gf4Equiv_iff]
  have h : (W.map (gf4Equiv ι).toLinearMap).comap (gf4Equiv ι).toLinearMap = W :=
    Submodule.comap_map_eq_self (LinearEquiv.ker (gf4Equiv ι) ▸ bot_le)
  rw [h]

end Symp

/-! ### Stabilizer codes from additive and linear `GF4` codes (Gottesman Theorem 5.2) -/

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-- The image under `gf4Equiv` of the symplectic classes of any stabilizer code is an additive
`GF4` code contained in its trace-Hermitian dual (Gottesman, Section 5.2.3, p. 83). -/
theorem hat_map_gf4Equiv_le_traceHermDual (S : StabCode ι) :
    S.hat.map (Symp.gf4Equiv ι).toLinearMap ≤
      LinearCode.traceHermDual (S.hat.map (Symp.gf4Equiv ι).toLinearMap) :=
  Symp.isIsotropic_iff_map_gf4Equiv.1 S.isIsotropic_hat

/-- A stabilizer code constructed from a trace-Hermitian self-orthogonal additive (`F2`-linear)
code `C` over `GF4`, by lifting a basis of its symplectic preimage via `Pauli.herm`
(Gottesman, Section 5.2.3, p. 83).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stabilizer_over_gf4> -/
noncomputable def ofAdditiveGF4 (C : Submodule F2 (ι → GF4))
    (h : C ≤ LinearCode.traceHermDual C) : StabCode ι :=
  let V := C.comap (Symp.gf4Equiv ι).toLinearMap
  let b := Module.finBasis F2 V
  let M : Fin (finrank F2 V) → Pauli ι := fun i => Pauli.herm (b i).val
  ofGenerators M
    (fun _ => Pauli.isHermitian_herm _)
    (fun i j => by
      rw [Pauli.commute_iff, Pauli.toSymp_herm, Pauli.toSymp_herm]
      exact Symp.isIsotropic_iff.1 (Symp.isIsotropic_comap_gf4Equiv_iff.2 h)
        _ (b i).property _ (b j).property)
    (by
      rw [GenPauli.isIndependent_iff]
      have hfun : (fun i => (M i).toSymp) = V.subtype ∘ b :=
        funext fun _ => Pauli.toSymp_herm _
      rw [hfun]
      exact b.linearIndependent.map' V.subtype V.ker_subtype)

/-- The symplectic classes of `ofAdditiveGF4 C h` are the preimage of `C` under `gf4Equiv`. -/
theorem hat_ofAdditiveGF4 (C : Submodule F2 (ι → GF4)) (h : C ≤ LinearCode.traceHermDual C) :
    (ofAdditiveGF4 C h).hat = C.comap (Symp.gf4Equiv ι).toLinearMap := by
  let V := C.comap (Symp.gf4Equiv ι).toLinearMap
  let b := Module.finBasis F2 V
  have hfun : (fun i => (Pauli.herm (b i).val).toSymp) = V.subtype ∘ b :=
    funext fun _ => Pauli.toSymp_herm _
  rw [ofAdditiveGF4, (ofGenerators_isBasis _ _ _ _).isGeneratedBy.hat_eq, hfun, Set.range_comp,
    Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- The image under `gf4Equiv` of the symplectic classes of `ofAdditiveGF4 C h` is `C`. -/
theorem hat_map_gf4Equiv_ofAdditiveGF4 (C : Submodule F2 (ι → GF4))
    (h : C ≤ LinearCode.traceHermDual C) :
    (ofAdditiveGF4 C h).hat.map (Symp.gf4Equiv ι).toLinearMap = C := by
  rw [hat_ofAdditiveGF4, Submodule.map_comap_eq_self]
  rw [LinearEquiv.range]
  exact le_top

/-- The number of independent stabilizer generators of `ofAdditiveGF4 C h` is the `F2`-dimension
of `C` (Gottesman, Section 5.2.3, p. 83). -/
theorem rank_ofAdditiveGF4 (C : Submodule F2 (ι → GF4)) (h : C ≤ LinearCode.traceHermDual C) :
    (ofAdditiveGF4 C h).rank = finrank F2 C := by
  rw [rank, hat_ofAdditiveGF4]
  let e : C.comap (Symp.gf4Equiv ι).toLinearMap ≃ₗ[F2] C :=
    { toFun := fun v => ⟨Symp.gf4Equiv ι v.val, v.property⟩
      invFun := fun u => ⟨(Symp.gf4Equiv ι).symm u.val, by simp [u.property]⟩
      map_add' := fun _ _ => Subtype.ext (map_add (Symp.gf4Equiv ι) _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul (Symp.gf4Equiv ι) _ _)
      left_inv := fun _ => Subtype.ext ((Symp.gf4Equiv ι).symm_apply_apply _)
      right_inv := fun _ => Subtype.ext ((Symp.gf4Equiv ι).apply_symm_apply _) }
  exact e.finrank_eq

/-- The number of encoded qubits of `ofAdditiveGF4 C h` plus the `F2`-dimension of `C` equals
the number of physical qubits (Gottesman, Section 5.2.3, p. 83). -/
theorem numLogical_ofAdditiveGF4_add (C : Submodule F2 (ι → GF4))
    (h : C ≤ LinearCode.traceHermDual C) :
    (ofAdditiveGF4 C h).numLogical + finrank F2 C = Fintype.card ι := by
  rw [← rank_ofAdditiveGF4 C h, add_comm, rank_add_numLogical]

/-- `ofAdditiveGF4 C h` has distance at least `d` if and only if every word of weight less than
`d` in the trace-Hermitian dual of `C` lies in `C` (Gottesman, Section 5.2.3, p. 83). -/
theorem distGE_ofAdditiveGF4_iff (C : Submodule F2 (ι → GF4))
    (h : C ≤ LinearCode.traceHermDual C) {d : ℕ} :
    (ofAdditiveGF4 C h).DistGE d ↔
      ∀ v ∈ LinearCode.traceHermDual C, hammingNorm v < d → v ∈ C := by
  rw [distGE_iff_symp, hat_ofAdditiveGF4, Symp.dual_comap_gf4Equiv]
  constructor
  · intro hdist u hu hw
    have := hdist ((Symp.gf4Equiv ι).symm u) (by simpa using hu) (by simpa using hw)
    simpa using this
  · intro hdist v hv hw
    exact hdist (Symp.gf4Equiv ι v) hv (by rwa [Symp.hammingNorm_gf4Equiv])

/-- The distance of `ofAdditiveGF4 C h` is at least the minimum distance of the trace-Hermitian
dual of `C` (Gottesman, Section 5.2.3, p. 83). -/
theorem minDist_traceHermDual_le_distance (C : Submodule F2 (ι → GF4))
    (h : C ≤ LinearCode.traceHermDual C) :
    ClassicalCode.minDist (LinearCode.traceHermDual C : Set (ι → GF4)) ≤
      (ofAdditiveGF4 C h).distance := by
  rw [distance, le_iInf_iff]
  rintro ⟨v, hv, hn⟩
  rw [hat_ofAdditiveGF4, Symp.dual_comap_gf4Equiv] at hv
  rw [hat_ofAdditiveGF4] at hn
  have hu : Symp.gf4Equiv ι v ∈ LinearCode.traceHermDual C := hv
  have hu0 : Symp.gf4Equiv ι v ≠ 0 := fun h0 => hn (by
    change Symp.gf4Equiv ι v ∈ C
    rw [h0]
    exact C.zero_mem)
  rw [← Symp.hammingNorm_gf4Equiv v]
  exact ClassicalCode.minDist_addSubgroup_le (LinearCode.traceHermDual C).toAddSubgroup hu hu0

/-- If `ofAdditiveGF4 C h` is nondegenerate, its distance equals the minimum distance of the
trace-Hermitian dual of `C`. -/
theorem minDist_traceHermDual_eq_distance_of_not_isDegenerate (C : Submodule F2 (ι → GF4))
    (h : C ≤ LinearCode.traceHermDual C) (hnd : ¬ (ofAdditiveGF4 C h).IsDegenerate) :
    ClassicalCode.minDist (LinearCode.traceHermDual C : Set (ι → GF4)) =
      (ofAdditiveGF4 C h).distance := by
  refine le_antisymm (minDist_traceHermDual_le_distance C h) ?_
  rw [ClassicalCode.le_minDist_iff]
  intro x hx y hy hxy
  rw [hammingDist_eq_hammingNorm_sub]
  set u := x - y
  have hu : u ∈ LinearCode.traceHermDual C := (LinearCode.traceHermDual C).sub_mem hx hy
  have hu0 : u ≠ 0 := sub_ne_zero.2 hxy
  by_cases huC : u ∈ C
  · have hmem : (Symp.gf4Equiv ι).symm u ∈ (ofAdditiveGF4 C h).hat := by
      rw [hat_ofAdditiveGF4]
      simpa using huC
    obtain ⟨P, hPS, hP⟩ := mem_hat.1 hmem
    have hP1 : P ≠ 1 := by
      rintro rfl
      rw [GenPauli.toSymp_one] at hP
      exact hu0 (by simpa using congrArg (Symp.gf4Equiv ι) hP.symm)
    have hle : (ofAdditiveGF4 C h).distance ≤ (P.weight : ℕ∞) :=
      not_lt.1 fun hlt => hnd ⟨P, hPS, hP1, hlt⟩
    rwa [GenPauli.weight_def, hP, Symp.weight_gf4Equiv_symm] at hle
  · have hdual : (Symp.gf4Equiv ι).symm u ∈ Symp.dual (ofAdditiveGF4 C h).hat := by
      rw [hat_ofAdditiveGF4, Symp.dual_comap_gf4Equiv]
      simpa using hu
    have hnot : (Symp.gf4Equiv ι).symm u ∉ (ofAdditiveGF4 C h).hat := by
      rw [hat_ofAdditiveGF4]
      simpa using huC
    have hle := iInf_le (fun v : {v : Symp ι F2 //
      v ∈ Symp.dual (ofAdditiveGF4 C h).hat ∧ v ∉ (ofAdditiveGF4 C h).hat} =>
        (Symp.weight v.val : ℕ∞)) ⟨(Symp.gf4Equiv ι).symm u, hdual, hnot⟩
    simpa [distance] using hle

/-- **Gottesman Theorem 5.2** (p. 83): a stabilizer code constructed from a Hermitian
self-orthogonal `GF4`-linear code `C`. If `C` is an `[n, k]` linear code over `GF4` with
`C ≤ C.hermitianDual GF4.conj`, this yields an `[[n, n - 2k, d]]` stabilizer code with
`d ≥ minDist (C.hermitianDual GF4.conj)`. -/
noncomputable def ofLinearGF4 (C : LinearCode GF4 ι)
    (h : C ≤ C.hermitianDual GF4.conj) : StabCode ι :=
  ofAdditiveGF4 (C.restrictScalars F2)
    ((LinearCode.le_hermitianDual_iff_restrictScalars_le_traceHermDual C).1 h)

/-- The symplectic classes of `ofLinearGF4 C h` are the preimage of `C` under `gf4Equiv`. -/
theorem hat_ofLinearGF4 (C : LinearCode GF4 ι) (h : C ≤ C.hermitianDual GF4.conj) :
    (ofLinearGF4 C h).hat = (C.restrictScalars F2).comap (Symp.gf4Equiv ι).toLinearMap :=
  hat_ofAdditiveGF4 _ _

/-- The number of independent stabilizer generators of `ofLinearGF4 C h` is `2 * dim C`
(Gottesman, Theorem 5.2, p. 83). -/
theorem rank_ofLinearGF4 (C : LinearCode GF4 ι) (h : C ≤ C.hermitianDual GF4.conj) :
    (ofLinearGF4 C h).rank = 2 * finrank GF4 C := by
  rw [ofLinearGF4, rank_ofAdditiveGF4, LinearCode.finrank_restrictScalars_eq_two_mul]

/-- The number of encoded qubits of `ofLinearGF4 C h` plus twice the `GF4`-dimension of `C`
equals the number of physical qubits: `k_Q + 2 k_C = n` (Gottesman, Theorem 5.2, p. 83). -/
theorem numLogical_ofLinearGF4_add (C : LinearCode GF4 ι) (h : C ≤ C.hermitianDual GF4.conj) :
    (ofLinearGF4 C h).numLogical + 2 * finrank GF4 C = Fintype.card ι := by
  rw [← rank_ofLinearGF4 C h, add_comm, rank_add_numLogical]

/-- `ofLinearGF4 C h` has distance at least `d` if and only if every word of weight less than
`d` in the Hermitian dual of `C` lies in `C` (Gottesman, Theorem 5.2, p. 83). -/
theorem distGE_ofLinearGF4_iff (C : LinearCode GF4 ι) (h : C ≤ C.hermitianDual GF4.conj)
    {d : ℕ} :
    (ofLinearGF4 C h).DistGE d ↔
      ∀ v ∈ C.hermitianDual GF4.conj, hammingNorm v < d → v ∈ C := by
  rw [ofLinearGF4, distGE_ofAdditiveGF4_iff, LinearCode.traceHermDual_eq_hermitianDual]
  rfl

/-- The distance of `ofLinearGF4 C h` is at least the minimum distance of the Hermitian dual
of `C` (Gottesman, Theorem 5.2, p. 83). -/
theorem minDist_hermitianDual_le_distance (C : LinearCode GF4 ι)
    (h : C ≤ C.hermitianDual GF4.conj) :
    ClassicalCode.minDist (C.hermitianDual GF4.conj : Set (ι → GF4)) ≤
      (ofLinearGF4 C h).distance := by
  have hset : (LinearCode.traceHermDual (C.restrictScalars F2) : Set (ι → GF4)) =
      (C.hermitianDual GF4.conj : Set (ι → GF4)) := by
    rw [LinearCode.traceHermDual_eq_hermitianDual]
    rfl
  rw [← hset]
  exact minDist_traceHermDual_le_distance (C.restrictScalars F2) _

/-- If `ofLinearGF4 C h` is nondegenerate, its distance equals the minimum distance of the
Hermitian dual of `C`. -/
theorem minDist_hermitianDual_eq_distance_of_not_isDegenerate (C : LinearCode GF4 ι)
    (h : C ≤ C.hermitianDual GF4.conj) (hnd : ¬ (ofLinearGF4 C h).IsDegenerate) :
    ClassicalCode.minDist (C.hermitianDual GF4.conj : Set (ι → GF4)) =
      (ofLinearGF4 C h).distance := by
  have hset : (LinearCode.traceHermDual (C.restrictScalars F2) : Set (ι → GF4)) =
      (C.hermitianDual GF4.conj : Set (ι → GF4)) := by
    rw [LinearCode.traceHermDual_eq_hermitianDual]
    rfl
  rw [← hset]
  exact minDist_traceHermDual_eq_distance_of_not_isDegenerate (C.restrictScalars F2) _ hnd

end StabCode
