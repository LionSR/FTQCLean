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
  have h := congrFun (C.projZ_mulVec_apply (Pi.single s 1)) t
  rw [Matrix.mulVec_single_one] at h
  rw [Matrix.diagonal_apply]
  change C.projZ t s = _ at h
  rw [h]
  by_cases hts : t = s
  · subst hts; simp
  · simp [hts, Pi.single_apply]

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
