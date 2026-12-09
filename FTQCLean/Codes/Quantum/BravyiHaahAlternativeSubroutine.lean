/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.BravyiHaahSubroutine

/-!
# The alternative Bravyi–Haah distillation subroutine

Bravyi–Haah, *Magic state distillation with low overhead*, arXiv:1209.2426v1, Appendix
"Alternative distillation subroutine" (`magic.tex` lines 1125–1240), adapt the scheme of
Bravyi–Kitaev to a triorthogonal matrix `G`. On `n` noisy magic states it

1. measures the `Z`-type checks `Z(f)`, `f ∈ 𝒢^⊥`, with outcomes `(-1)^{μ(f)}`;
2. chooses `w` with `μ(f) = (w, f)` and applies `A(w)^†`, where `A = T X T^†`;
3. applies the diagonal Clifford `U` of Lemma 2;
4. measures the `X`-type checks `X(g)`, `g ∈ 𝒢₀`, and accepts on the trivial outcome;
5. decodes.

The source claims that it outputs the same state with the same success probability as the
subroutine of §4. This file proves that for every syndrome `w` the accepted branch maps the
noisy input `ℰ^{⊗n}(|A^{⊗n}⟩⟨A^{⊗n}|)` to `∑_x p_out(x) Z̄^x |Ā⟩⟨Ā| Z̄^x`, the accepted output
of §4 (`TriorthogonalMatrix.bravyiHaah_subroutine`), with the same circuit `U`.

## Model

Vectors are unnormalized. The input is `|A^{⊗n}⟩ = T̂ |+⟩^{⊗n}` with `|+⟩^{⊗n}` the all-ones
vector (`2^{n/2}` times the normalized state), and `T̂` the transversal `T`/`T^†` pattern of
§4 (all `T` in the source). The branch with syndrome `w` is the Kraus operator
`Π_X U A(w)^† Π_w`, where `Π_w = X(w) Π_Z X(w)` projects onto the `Z`-syndrome
`f ↦ (w, f)` and `Π_X` onto the trivial `X`-syndrome (`CSSCode.projX`, `CSSCode.projZ`). With
the normalized input each branch is `2^{-n}` times the output of §4 with the unnormalized
`|G⟩`; it is accepted with the same weight for every syndrome, as in the source's
`η_2 = Π_Z ρ^{⊗n} Π_Z / 𝒵`. The noise `ℰ^{⊗n}` is `TriorthogonalMatrix.zNoise`, as in §4.

**Scope restriction (noise model):** as in `FTQCLean.Codes.Quantum.BravyiHaahSubroutine`, the
input is `ℰ^{⊗n}` applied after `T̂`, and the teleportation circuit realizing it from noisy
`|A⟩` inputs is not composed. Documented in `docs/paper-gaps/bravyi_haah_subroutine_noise.tex`.

## Main statements

* `CSSCode.projZ_eq_diagonal`: `Π_Z` is the diagonal indicator of `C_Z^⊥`.
* `CSSCode.syndromeCorrection_mulVec`: steps 1–2 on one error pattern,
  `A(w)^† Π_w Z(e) T̂ |+^n⟩ = (-1)^{(e, w)} Z(e) T̂ Π_Z |+^n⟩`.
* `TriorthogonalMatrix.bravyiHaah_alternative_subroutine`: the accepted output of every
  syndrome branch is `∑_x p_out(x) Z̄^x |Ā⟩⟨Ā| Z̄^x`.
* `TriorthogonalMatrix.alternative_eq_subroutine`: it equals the accepted output of §4 for the
  same `U`, so the two subroutines have the same output and success probability.
-/

open Finset Matrix MagicTwirl DistillationHilbert

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι)

open Classical in
/-- `Π_Z` is the diagonal projector onto the span of the basis vectors of `C_Z^⊥` (Bravyi–Haah,
arXiv:1209.2426v1, Appendix "Alternative distillation subroutine": the projector onto the
trivial `Z`-syndrome). -/
theorem projZ_eq_diagonal :
    C.projZ = diagonal fun y => if y ∈ C.C_Z.dual then 1 else 0 := by
  ext t s
  have h := C.projZ_mulVec_apply (Pi.single s 1) t
  rw [Matrix.mulVec_single_one] at h
  rw [Matrix.diagonal_apply]
  change C.projZ t s = _ at h
  rw [h]
  by_cases hts : t = s
  · subst hts; simp
  · simp [hts]

open Classical in
/-- **Steps 1–2 of the alternative subroutine on one error pattern** (Bravyi–Haah,
arXiv:1209.2426v1, Appendix "Alternative distillation subroutine", "the correcting operator
`A(w)^†` has the same `Z`-syndrome as the one measured"): for a diagonal unitary `D` (such as
the transversal `T`) and the syndrome projector `Π_w = X(w) Π_Z X(w)`,
`D X(w) D^† · Π_w · Z(e) D |+^n⟩ = (-1)^{(e, w)} Z(e) D Π_Z |+^n⟩`. -/
theorem syndromeCorrection_mulVec {d : (ι → F2) → ℂ} (hd : ∀ y, star (d y) * d y = 1)
    (w e : ι → F2) :
    (diagonal d * Pauli.toMatrix (Pauli.ofX w) * (diagonal d)ᴴ *
        (Pauli.toMatrix (Pauli.ofX w) * C.projZ * Pauli.toMatrix (Pauli.ofX w))) *ᵥ
      (Pauli.toMatrix (Pauli.ofZ e) *ᵥ (diagonal d *ᵥ fun _ => 1)) =
      (-1 : ℂ) ^ (e ⬝ᵥ w).val •
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ
          (diagonal d *ᵥ fun y => if y ∈ C.C_Z.dual then 1 else 0)) := by
  simp only [← Matrix.mulVec_mulVec]
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, toMatrix_ofX_mulVec_apply,
    toMatrix_ofZ_mulVec_apply, projZ_mulVec_apply, Matrix.diagonal_conjTranspose,
    Pi.star_apply, add_assoc, F2.vec_add_self, add_zero]
  have hdot : (-1 : ℂ) ^ (e ⬝ᵥ (y + w)).val =
      (-1 : ℂ) ^ (e ⬝ᵥ y).val * (-1 : ℂ) ^ (e ⬝ᵥ w).val := by
    rw [dotProduct_add, ZMod.neg_one_pow_val_add]
  split_ifs with h1
  · rw [hdot]
    linear_combination ((-1 : ℂ) ^ (e ⬝ᵥ y).val * (-1 : ℂ) ^ (e ⬝ᵥ w).val * d y) *
      hd (y + w)
  · simp

end CSSCode

namespace TriorthogonalMatrix

variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [Fintype ι] [DecidableEq ι]

/-- The Kraus operator of the accepted branch with `Z`-syndrome `f ↦ (w, f)` of the
alternative subroutine (Bravyi–Haah, arXiv:1209.2426v1, Appendix "Alternative distillation
subroutine", steps 1–4): `Π_X U A(w)^† Π_w`, with `Π_w = X(w) Π_Z X(w)` (step 1),
`A(w)^† = T̂ X(w) T̂^†` (step 2; `A = T X T^†` is Hermitian), the circuit `U` of the gates
(step 3), and `Π_X` the projector onto the trivial `X`-syndrome of `𝒢₀` (step 4). -/
noncomputable def altKraus (T : TriorthogonalMatrix κ σ ι) (sgn : ι → Bool)
    (gates : List (DiagCliffordGate ι)) (w : ι → F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  T.toCSSCode.projX * (gates.map DiagCliffordGate.toMatrix).prod *
    (Clifford.transversalSignedT sgn * Pauli.toMatrix (Pauli.ofX w) *
      (Clifford.transversalSignedT sgn)ᴴ) *
    (Pauli.toMatrix (Pauli.ofX w) * T.toCSSCode.projZ * Pauli.toMatrix (Pauli.ofX w))

omit [DecidableEq ι] in
/-- The diagonal of the transversal `T`/`T^†` pattern has unimodular entries. -/
theorem exists_transversalSignedT_eq_diagonal (sgn : ι → Bool) :
    ∃ d : (ι → F2) → ℂ, Clifford.transversalSignedT sgn = diagonal d ∧
      ∀ y, star (d y) * d y = 1 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : (ι → F2) → ℂ, Clifford.transversalSignedT sgn = diagonal d :=
    ⟨_, Clifford.transversalSignedT_eq_diagonal sgn⟩
  refine ⟨d, hd, fun y => ?_⟩
  have hU := Matrix.mem_unitaryGroup_iff'.mp (Clifford.transversalSignedT_mem_unitaryGroup sgn)
  rw [hd, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal] at hU
  simpa using congrFun (congrFun hU y) y

/-- **One error pattern through the alternative subroutine** (Bravyi–Haah,
arXiv:1209.2426v1, Appendix "Alternative distillation subroutine"): the branch with syndrome
`w` sends `Z(e) T̂ |+^n⟩` to `(-1)^{(e, w)} Π Z(e) U T̂ |G⟩`, the image of the same error on the
input `T̂ |G⟩` under the subroutine of §4. -/
theorem altKraus_mulVec_ofZ [DecidableEq κ] (T : TriorthogonalMatrix κ σ ι) (sgn : ι → Bool)
    (gates : List (DiagCliffordGate ι)) (w e : ι → F2) :
    T.altKraus sgn gates w *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ (Clifford.transversalSignedT sgn *ᵥ fun _ => 1)) =
      (-1 : ℂ) ^ (e ⬝ᵥ w).val • (T.toCSSCode.toStabCode.projector *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ ((gates.map DiagCliffordGate.toMatrix).prod *ᵥ
          (Clifford.transversalSignedT sgn *ᵥ T.gState)))) := by
  classical
  obtain ⟨d, hd, hdu⟩ := exists_transversalSignedT_eq_diagonal sgn
  obtain ⟨u, hu⟩ := DiagCliffordGate.exists_prod_eq_diagonal gates
  have hg : T.gState = fun y => if y ∈ T.toCSSCode.C_Z.dual then 1 else 0 := by
    funext y; rw [gState_apply]
  have hB := T.toCSSCode.syndromeCorrection_mulVec hdu w e
  rw [altKraus, Matrix.mul_assoc (T.toCSSCode.projX * _), ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hd, hB, hu, hg,
    Matrix.mulVec_smul, Matrix.mulVec_smul, diagonal_mulVec_ofZ_comm,
    CSSCode.projector_eq_projX_mul_projZ, ← Matrix.mulVec_mulVec]
  congr 2
  funext y
  simp only [CSSCode.projZ_mulVec_apply, CSSCode.toMatrix_ofZ_mulVec_apply,
    Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- **The alternative subroutine has the output of §4** (Bravyi–Haah, arXiv:1209.2426v1,
Appendix "Alternative distillation subroutine": "Both subroutines output the same state and
have the same success probability"): for every circuit `U`, every syndrome `w` and every error
rate `p`, the accepted output `Π_X U A(w)^† Π_w ℰ^{⊗n}(|A^{⊗n}⟩⟨A^{⊗n}|) Π_w A(w) U^† Π_X` is
the accepted output `Π U ℰ^{⊗n}(T̂ |G⟩⟨G| T̂^†) U^† Π` of the subroutine of §4. -/
theorem alternative_eq_subroutine [DecidableEq κ] (T : TriorthogonalMatrix κ σ ι) (sgn : ι → Bool)
    (gates : List (DiagCliffordGate ι)) (p : ℝ) (w : ι → F2) :
    T.altKraus sgn gates w *
        zNoise p (ketBra (Clifford.transversalSignedT sgn *ᵥ fun _ => 1)) *
        (T.altKraus sgn gates w)ᴴ =
      T.toCSSCode.toStabCode.projector *
          ((gates.map DiagCliffordGate.toMatrix).prod *
            zNoise p (ketBra (Clifford.transversalSignedT sgn *ᵥ T.gState)) *
            ((gates.map DiagCliffordGate.toMatrix).prod)ᴴ) *
          T.toCSSCode.toStabCode.projector := by
  classical
  obtain ⟨u, hu⟩ := DiagCliffordGate.exists_prod_eq_diagonal gates
  have hP : (T.toCSSCode.toStabCode.projector)ᴴ = T.toCSSCode.toStabCode.projector := by
    rw [StabCode.projector_eq_projMatrix, Submodule.conjTranspose_projMatrix]
  conv_rhs => arg 2; rw [← hP]
  rw [hu, diagonal_mul_zNoise_ketBra, zNoise_ketBra, zNoise_ketBra, mul_sum_ketBra_mul,
    mul_sum_ketBra_mul]
  refine Finset.sum_congr rfl fun Φ _ => ?_
  have hs : ∀ k : ℕ, (-1 : ℂ) ^ k * star ((-1 : ℂ) ^ k) = 1 := fun k => by
    rw [star_pow, star_neg, star_one, ← mul_pow]
    simp
  rw [altKraus_mulVec_ofZ, hu, ketBra_smul, diagonal_mulVec_ofZ_comm, hs, one_smul]

/-- **The alternative distillation subroutine** (Bravyi–Haah, arXiv:1209.2426v1, Appendix
"Alternative distillation subroutine"): for a triorthogonal matrix and any pattern of `T` and
`T^†` gates there is a circuit `U` of `S` and `Λ(Z)` gates (Lemma 2) such that, for every input
error rate `p` and every measured `Z`-syndrome `w`, the accepted output of steps 1–4 on
`ℰ^{⊗n}(|A^{⊗n}⟩⟨A^{⊗n}|)` is `∑_x p_out(x) Z̄^x |Ā⟩⟨Ā| Z̄^x` (eqs. `rho_out`, `p_out`), with
success weight `∑_x p_out(x) = P_s` (`sum_pOut`). -/
theorem bravyiHaah_alternative_subroutine [DecidableEq κ] (T : TriorthogonalMatrix κ σ ι)
    (sgn : ι → Bool) :
    ∃ gates : List (DiagCliffordGate ι), (∀ g ∈ gates, g.IsValid) ∧ ∀ (p : ℝ) (w : ι → F2),
      T.altKraus sgn gates w *
          zNoise p (ketBra (Clifford.transversalSignedT sgn *ᵥ fun _ => 1)) *
          (T.altKraus sgn gates w)ᴴ =
        ∑ x, (T.pOut p x : ℂ) •
          ketBra (Pauli.toMatrix (Pauli.ofZ (x ᵥ* T.G₁)) *ᵥ T.magicState) := by
  obtain ⟨gates, hval, h⟩ := T.bravyiHaah_subroutine sgn
  exact ⟨gates, hval, fun p w => (T.alternative_eq_subroutine sgn gates p w).trans (h p)⟩

end TriorthogonalMatrix
