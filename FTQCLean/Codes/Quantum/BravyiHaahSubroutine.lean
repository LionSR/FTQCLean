/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TriorthogonalClifford
import FTQCLean.Codes.Quantum.BravyiHaahOutputErrors
import FTQCLean.Codes.Quantum.DistillationHilbert

/-!
# The Bravyi–Haah distillation subroutine in Hilbert space

Bravyi–Haah, *Magic state distillation with low overhead*, arXiv:1209.2426v1, §4 ("Distillation
subroutine"). For a triorthogonal matrix `G` with logical rows `f^1, …, f^k` (`G₁`) and stabilizer
rows `G₀`, the subroutine prepares `|G⟩` (the encoded `|+^{⊗k}⟩` of `CSS(X, 𝒢₀; Z, 𝒢^⊥)`), applies
the noisy gate `(ℰ ∘ 𝒯)^{⊗n}`, the diagonal Clifford `U` of Lemma 2, projects onto the code space
(trivial syndrome of the `X`-type stabilizers) and decodes. The paper computes

`Π₀ η₂ Π₀ = ∑_x p_out(x) |Ā_x⟩⟨Ā_x|`, `p_out(x) = ∑_{f ∈ 𝒢^⊥ + x₁f^1 + … + x_kf^k} (1-p)^{n-|f|}
p^{|f|}`

(eqs. `rho_out`, `p_out`), where `|Ā_x⟩ = Z̄^x |Ā^{⊗k}⟩` is the encoded `|A_{x₁}⟩ ⊗ ⋯ ⊗ |A_{x_k}⟩`.

## Main statements

* `TriorthogonalMatrix.sub_vecMul_mem_C_Z_iff`, `mem_dual_C_X_of_sub_vecMul_mem_C_Z`: an error
  `f` passes the `X` checks iff `f ∈ 𝒢₀^⊥ = 𝒢₁ ⊕ 𝒢^⊥`, and then `f = x G₁ + g` with `g ∈ 𝒢^⊥` for
  the unique `x_a = (f^a, f)`.
* `TriorthogonalMatrix.projector_mul_zNoise_mul_projector`: `Π₀ ℰ^{⊗n}(|Ā⟩⟨Ā|) Π₀ = ∑_x p_out(x)
  |Ā_x⟩⟨Ā_x|` for the encoded magic state `|Ā⟩ = |A^{⊗k}⟩` of any triorthogonal matrix.
* `TriorthogonalMatrix.bravyiHaah_subroutine`: the whole subroutine, with the circuit `U` of `S`
  and `Λ(Z)` gates of Lemma 2 (`exists_cliffordCircuit_mulVec_gState`) and every pattern of `T`
  and `T†` gates.
* `TriorthogonalMatrix.toMatrix_ofZ_vecMul_G₁_mulVec_magicState`: `Z̄^x |Ā⟩ = |Ā_x⟩ =
  ∑_a (-1)^{x·a} e^{iπ|a|/4} |a⟩_L`, the encoded `⊗_a |A_{x_a}⟩`.
* `TriorthogonalMatrix.sum_pOut`, `sum_pOut_apply_eq_one`, `sum_pOut_ne_zero`: the weights `p_out`
  sum to the acceptance probability `P_s = CSSCode.acceptProb`, those with `x_a = 1` to the
  per-output error `CSSCode.outputErrProb (f^a)` (so `q_a = outputErrProb / acceptProb`, eq. `q`),
  and those with `x ≠ 0` to `CSSCode.logicalZErrProb`; these are the quantities expanded to order
  `p²` in `FTQCLean.Codes.Quantum.BravyiHaahOutputErrors`.

## Model

The noise `ℰ^{⊗n}(η) = ∑_f p^{|f|}(1-p)^{n-|f|} Z(f) η Z(f)` is the expansion of the product of
the one-qubit maps `ℰ(η) = (1-p) η + p Z η Z` of eq. `TE` (`zNoise`). That `(ℰ ∘ 𝒯)^{⊗n}` is
realized by teleporting `T` with twirled noisy magic states (Fig. `Tgate`) is formalized end-to-end
below (`teleportTKraus`, `sum_teleportTKraus_twirlT_eq_zNoise`,
`TriorthogonalMatrix.bravyiHaah_subroutine_of_twirlT`,
`TriorthogonalMatrix.bravyiHaah_subroutine_magicStateX_of_twirlT`), resolving
`docs/paper-gaps/bh12_subroutine_noise.tex`.
-/

open Finset Matrix MagicTwirl GateTeleportation DistillationHilbert

namespace TriorthogonalMatrix

variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [Fintype ι]

/-! ### Overlaps of rows -/

omit [Fintype κ] [Fintype σ] in
/-- Over `F₂` the dot product of `u` and `v` is the parity of the weight of `u · v`. -/
theorem dotProduct_eq_hammingNorm (u v : ι → F2) :
    u ⬝ᵥ v = (hammingNorm (fun q => u q * v q) : F2) := by
  classical
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum, dotProduct]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases F2.eq_zero_or_eq_one (u q * v q) with h | h <;> simp [h]

open Classical in
/-- Two logical rows have dot product `δ_{ab}`: odd weights and even pairwise overlaps (Bravyi–Haah,
arXiv:1209.2426v1, Definition 1, eqs. `ort2`). -/
theorem row_G₁_dotProduct_row_G₁ (T : TriorthogonalMatrix κ σ ι) (a b : κ) :
    T.G₁.row a ⬝ᵥ T.G₁.row b = if a = b then 1 else 0 := by
  rw [dotProduct_eq_hammingNorm]
  split_ifs with h
  · subst h
    have hw : (fun q => T.G₁.row a q * T.G₁.row a q) = T.G₁.row a := by
      funext q; rcases F2.eq_zero_or_eq_one (T.G₁.row a q) with h | h <;> rw [h] <;> decide
    rw [hw, ← ZMod.natCast_mod, T.odd_logical_weight a]
    rfl
  · exact (ZMod.natCast_eq_zero_iff _ _).2
      (T.even_pairwise_overlap (Sum.inl a) (Sum.inl b) (by simpa using h))

/-- A logical row is orthogonal to every stabilizer row (Bravyi–Haah, arXiv:1209.2426v1,
Definition 1). -/
theorem row_G₁_dotProduct_row_G₀ (T : TriorthogonalMatrix κ σ ι) (a : κ) (i : σ) :
    T.G₁.row a ⬝ᵥ T.G₀.row i = 0 := by
  rw [dotProduct_eq_hammingNorm]
  exact (ZMod.natCast_eq_zero_iff _ _).2
    (T.even_pairwise_overlap (Sum.inl a) (Sum.inr i) (by simp))

/-- `(f^a, x G₁) = x_a` (Bravyi–Haah, arXiv:1209.2426v1, §4: the coefficients of
`f = g + x₁ f^1 + ⋯ + x_k f^k`). -/
theorem row_G₁_dotProduct_vecMul (T : TriorthogonalMatrix κ σ ι) (x : κ → F2) (a : κ) :
    T.G₁.row a ⬝ᵥ (x ᵥ* T.G₁) = x a := by
  classical
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
  have : T.G₁ *ᵥ T.G₁.row a = Pi.single a 1 := by
    funext b
    change T.G₁.row b ⬝ᵥ T.G₁.row a = _
    rw [row_G₁_dotProduct_row_G₁, Pi.single_apply]
  rw [this, dotProduct_single, mul_one]

/-- `(g, x G₁) = 0` for a stabilizer row `g` (Bravyi–Haah, arXiv:1209.2426v1, Definition 1). -/
theorem row_G₀_dotProduct_vecMul (T : TriorthogonalMatrix κ σ ι) (x : κ → F2) (i : σ) :
    T.G₀.row i ⬝ᵥ (x ᵥ* T.G₁) = 0 := by
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
  have : T.G₁ *ᵥ T.G₀.row i = 0 := by
    funext b
    exact row_G₁_dotProduct_row_G₀ T b i
  rw [this, dotProduct_zero]

/-- `f ∈ 𝒢₀^⊥` iff `f` is orthogonal to every row of `G₀`: the `Z` errors passing the `X` checks
(Bravyi–Haah, arXiv:1209.2426v1, §4). -/
theorem mem_dual_C_X_iff (T : TriorthogonalMatrix κ σ ι) (f : ι → F2) :
    f ∈ T.toCSSCode.C_X.dual ↔ ∀ i, T.G₀.row i ⬝ᵥ f = 0 := by
  rw [toCSSCode_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, funext_iff]
  rfl

/-- `g ∈ 𝒢^⊥` iff `g` is orthogonal to every row of `G` (Bravyi–Haah, arXiv:1209.2426v1, §3). -/
theorem mem_C_Z_iff (T : TriorthogonalMatrix κ σ ι) (g : ι → F2) :
    g ∈ T.toCSSCode.C_Z ↔ (∀ a, T.G₁.row a ⬝ᵥ g = 0) ∧ ∀ i, T.G₀.row i ⬝ᵥ g = 0 := by
  rw [toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, funext_iff]
  constructor
  · intro h
    exact ⟨fun a => h (Sum.inl a), fun i => h (Sum.inr i)⟩
  · rintro ⟨h₁, h₀⟩ (a | i)
    · exact h₁ a
    · exact h₀ i

/-- The logical coefficients `x_a = (f^a, f)` of an error `f` (Bravyi–Haah, arXiv:1209.2426v1, §4,
`f = g + x₁ f^1 + ⋯ + x_k f^k`). -/
def logicalPart (T : TriorthogonalMatrix κ σ ι) (f : ι → F2) : κ → F2 :=
  fun a => T.G₁.row a ⬝ᵥ f

/-- **`𝒢₀^⊥ = 𝒢₁ ⊕ 𝒢^⊥`, the decomposition** (Bravyi–Haah, arXiv:1209.2426v1, §4, "any vector
`f ∈ 𝒢₁ ⊕ 𝒢^⊥` can be written as `f = g + x₁ f^1 + ⋯ + x_k f^k`"): for `f ∈ 𝒢₀^⊥` and `x : F₂^k`,
`f - x G₁ ∈ 𝒢^⊥` iff `x` is the logical part `x_a = (f^a, f)`. -/
theorem sub_vecMul_mem_C_Z_iff (T : TriorthogonalMatrix κ σ ι) {f : ι → F2}
    (hf : f ∈ T.toCSSCode.C_X.dual) (x : κ → F2) :
    f - x ᵥ* T.G₁ ∈ T.toCSSCode.C_Z ↔ x = T.logicalPart f := by
  rw [mem_C_Z_iff]
  simp only [dotProduct_sub, row_G₁_dotProduct_vecMul, row_G₀_dotProduct_vecMul, sub_zero]
  rw [mem_dual_C_X_iff] at hf
  constructor
  · rintro ⟨h, -⟩
    funext a
    exact (sub_eq_zero.1 (h a)).symm
  · rintro rfl
    exact ⟨fun a => sub_self _, hf⟩

/-- Only errors in `𝒢₀^⊥` have a decomposition `f = x G₁ + g`, `g ∈ 𝒢^⊥` (Bravyi–Haah,
arXiv:1209.2426v1, §4, "these are the only `Z`-type errors commuting with all `X`-type
stabilizers"). -/
theorem mem_dual_C_X_of_sub_vecMul_mem_C_Z (T : TriorthogonalMatrix κ σ ι) {f : ι → F2}
    {x : κ → F2} (h : f - x ᵥ* T.G₁ ∈ T.toCSSCode.C_Z) : f ∈ T.toCSSCode.C_X.dual := by
  rw [mem_dual_C_X_iff]
  intro i
  have := ((mem_C_Z_iff T _).1 h).2 i
  rwa [dotProduct_sub, row_G₀_dotProduct_vecMul, sub_zero] at this

open Classical in
/-- A sum over the logical words `x` selecting `f - x G₁ ∈ 𝒢^⊥` has at most the one term
`x = x(f)`, present iff `f ∈ 𝒢₀^⊥` (Bravyi–Haah, arXiv:1209.2426v1, §4). -/
theorem sum_ite_sub_vecMul_mem_C_Z {M : Type*} [AddCommMonoid M] (T : TriorthogonalMatrix κ σ ι)
    (f : ι → F2) (s : Finset (κ → F2)) (g : (κ → F2) → M) :
    (∑ x ∈ s, if f - x ᵥ* T.G₁ ∈ T.toCSSCode.C_Z then g x else 0) =
      if f ∈ T.toCSSCode.C_X.dual ∧ T.logicalPart f ∈ s then g (T.logicalPart f) else 0 := by
  classical
  by_cases hf : f ∈ T.toCSSCode.C_X.dual
  · rw [Finset.sum_congr rfl fun x _ => by rw [if_congr (sub_vecMul_mem_C_Z_iff T hf x) rfl rfl],
      Finset.sum_ite_eq']
    by_cases hs : T.logicalPart f ∈ s
    · rw [ite_eq_left hs, ite_eq_left ⟨hf, hs⟩]
    · rw [ite_eq_right hs, ite_eq_right fun h => hs h.2]
  · rw [Finset.sum_eq_zero fun x _ =>
      ite_eq_right fun h => hf (mem_dual_C_X_of_sub_vecMul_mem_C_Z T h),
      ite_eq_right fun h => hf h.1]

/-! ### The output weights -/

variable [DecidableEq ι]

open Classical in
/-- The output weight `p_out(x) = ∑_{f ∈ 𝒢^⊥ + x G₁} p^{|f|} (1-p)^{n-|f|}` of the logical error
pattern `x` (Bravyi–Haah, arXiv:1209.2426v1, §4, eq. `p_out`). -/
noncomputable def pOut (T : TriorthogonalMatrix κ σ ι) (p : ℝ) (x : κ → F2) : ℝ :=
  ∑ Φ with CSSCode.faultVec Φ - x ᵥ* T.G₁ ∈ T.toCSSCode.C_Z, faultWeight (fun _ => p) Φ

open Classical in
/-- The output weights of the patterns in a set `s` add up to the weight of the errors passing the
checks whose logical part lies in `s` (Bravyi–Haah, arXiv:1209.2426v1, §4). -/
theorem sum_pOut_filter (T : TriorthogonalMatrix κ σ ι) (p : ℝ) (s : Finset (κ → F2)) :
    ∑ x ∈ s, T.pOut p x = ∑ Φ with CSSCode.faultVec Φ ∈ T.toCSSCode.C_X.dual ∧
      T.logicalPart (CSSCode.faultVec Φ) ∈ s, faultWeight (fun _ => p) Φ := by
  simp only [pOut, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun Φ _ => sum_ite_sub_vecMul_mem_C_Z T _ s _

/-- **The success probability** (Bravyi–Haah, arXiv:1209.2426v1, §4, eq. `P_s`): `∑_x p_out(x) =
P_s = ∑_{f ∈ 𝒢₀^⊥} (1-p)^{n-|f|} p^{|f|}`. -/
theorem sum_pOut [DecidableEq κ] (T : TriorthogonalMatrix κ σ ι) (p : ℝ) :
    ∑ x, T.pOut p x = T.toCSSCode.acceptProb p := by
  rw [sum_pOut_filter, CSSCode.acceptProb]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext Φ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]

open Classical in
/-- **The error of output `a`** (Bravyi–Haah, arXiv:1209.2426v1, §4, eq. `q`): `∑_{x_a = 1}
p_out(x)` is the probability `CSSCode.outputErrProb (f^a)` that the checks pass and output `a` is
flipped; so `q_a = 1 - P_s^{-1} ∑_{x_a = 0} p_out(x) = outputErrProb (f^a) / acceptProb`. -/
theorem sum_pOut_apply_eq_one [DecidableEq κ] (T : TriorthogonalMatrix κ σ ι) (p : ℝ) (a : κ) :
    ∑ x with x a = 1, T.pOut p x = T.toCSSCode.outputErrProb (T.G₁.row a) p := by
  rw [sum_pOut_filter, CSSCode.outputErrProb]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext Φ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, logicalPart]

open Classical in
/-- **Some output is wrong** (Bravyi–Haah, arXiv:1209.2426v1, §4, eq. `rho_out`): `∑_{x ≠ 0}
p_out(x) = CSSCode.logicalZErrProb`, since `x(f) = 0` iff `f ∈ 𝒢^⊥` for `f ∈ 𝒢₀^⊥`. -/
theorem sum_pOut_ne_zero [DecidableEq κ] (T : TriorthogonalMatrix κ σ ι) (p : ℝ) :
    ∑ x with x ≠ 0, T.pOut p x = T.toCSSCode.logicalZErrProb p := by
  rw [sum_pOut_filter, CSSCode.logicalZErrProb]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext Φ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun hf => ?_
  have h := sub_vecMul_mem_C_Z_iff T hf 0
  rw [Matrix.zero_vecMul, sub_zero] at h
  rw [h]
  exact ne_comm

/-! ### Hilbert space -/

/-- `Z(f) Z(g) = Z(f + g)`. -/
theorem toMatrix_ofZ_mul_toMatrix_ofZ (f g : ι → F2) :
    Pauli.toMatrix (Pauli.ofZ f) * Pauli.toMatrix (Pauli.ofZ g) =
      Pauli.toMatrix (Pauli.ofZ (f + g)) := by
  rw [CSSCode.toMatrix_ofZ_eq_diagonal, CSSCode.toMatrix_ofZ_eq_diagonal,
    CSSCode.toMatrix_ofZ_eq_diagonal, diagonal_mul_diagonal]
  congr 1; funext v
  rw [add_dotProduct, F2.neg_one_pow_val_add]

/-- The product noise `ℰ^{⊗n}(η) = ∑_f p^{|f|} (1-p)^{n-|f|} Z(f) η Z(f)` of independent `Z` errors
of rate `p` (Bravyi–Haah, arXiv:1209.2426v1, §4, eq. `TE`, expanded over the error sets). -/
noncomputable def zNoise (p : ℝ) (η : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  ∑ Φ : Finset ι, (faultWeight (fun _ => p) Φ : ℂ) •
    (Pauli.toMatrix (Pauli.ofZ (CSSCode.faultVec Φ)) * η *
      Pauli.toMatrix (Pauli.ofZ (CSSCode.faultVec Φ)))

/-- The noise applied to a pure state is a mixture of the states `Z(f) |ψ⟩`. -/
theorem zNoise_ketBra (p : ℝ) (ψ : (ι → F2) → ℂ) :
    zNoise p (ketBra ψ) = ∑ Φ : Finset ι, (faultWeight (fun _ => p) Φ : ℂ) •
      ketBra (Pauli.toMatrix (Pauli.ofZ (CSSCode.faultVec Φ)) *ᵥ ψ) := by
  refine Finset.sum_congr rfl fun Φ _ => ?_
  rw [← mul_ketBra_mul_conjTranspose, conjTranspose_toMatrix_ofZ]

/-- A diagonal unitary such as the Clifford `U` of Lemma 2 commutes with `Z` errors (Bravyi–Haah,
arXiv:1209.2426v1, §4: "`U` is diagonal in the `Z`-basis and thus commutes with any `Z`-error"). -/
theorem diagonal_mul_zNoise_ketBra (p : ℝ) (d ψ : (ι → F2) → ℂ) :
    diagonal d * zNoise p (ketBra ψ) * (diagonal d)ᴴ = zNoise p (ketBra (diagonal d *ᵥ ψ)) := by
  rw [zNoise_ketBra, zNoise_ketBra, mul_sum_ketBra_mul]
  simp_rw [diagonal_mulVec_ofZ_comm]

/-- The noise is unchanged by a global phase of the state. -/
theorem zNoise_ketBra_smul (p : ℝ) {c : ℂ} (hc : c * star c = 1) (ψ : (ι → F2) → ℂ) :
    zNoise p (ketBra (c • ψ)) = zNoise p (ketBra ψ) := by
  rw [ketBra_smul, hc, one_smul]

/-- The encoded magic state `|Ā⟩` lies in the code space (Bravyi–Haah, arXiv:1209.2426v1,
Lemma `code`). -/
theorem magicState_mem_codeSpace [DecidableEq κ] (T : TriorthogonalMatrix κ σ ι) :
    T.magicState ∈ T.toCSSCode.toStabCode.codeSpace :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (T.logicalBasis_mem_codeSpace a)

/-- `Z(g)` fixes the code space for `g ∈ 𝒢^⊥`: it is a stabilizer (Bravyi–Haah,
arXiv:1209.2426v1, §4, "since `Z(g)` is a stabilizer"). -/
theorem toMatrix_ofZ_mulVec_of_mem (T : TriorthogonalMatrix κ σ ι) {g : ι → F2}
    (hg : g ∈ T.toCSSCode.C_Z) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ T.toCSSCode.toStabCode.codeSpace) :
    Pauli.toMatrix (Pauli.ofZ g) *ᵥ ψ = ψ :=
  (StabCode.mem_codeSpace.1 hψ) _ (CSSCode.mem_toStabCode.2 ⟨by simp, by simpa using hg, by simp⟩)

open Classical in
/-- **One error pattern** (Bravyi–Haah, arXiv:1209.2426v1, §4): `Π₀ Z(f) |Ā⟩` is `0` unless
`f ∈ 𝒢₀^⊥`, and then it is `Z(x(f) G₁) |Ā⟩`; summed over the logical words `x` with
`f - x G₁ ∈ 𝒢^⊥`. -/
theorem ketBra_projector_mulVec_ofZ [DecidableEq κ] (T : TriorthogonalMatrix κ σ ι)
    (f : ι → F2) :
    ketBra (T.toCSSCode.toStabCode.projector *ᵥ
        (Pauli.toMatrix (Pauli.ofZ f) *ᵥ T.magicState)) =
      ∑ x, if f - x ᵥ* T.G₁ ∈ T.toCSSCode.C_Z then
        ketBra (Pauli.toMatrix (Pauli.ofZ (x ᵥ* T.G₁)) *ᵥ T.magicState) else 0 := by
  classical
  rw [sum_ite_sub_vecMul_mem_C_Z,
    CSSCode.projector_mulVec_ofZ_mulVec _ T.magicState_mem_codeSpace]
  by_cases hf : f ∈ T.toCSSCode.C_X.dual
  · rw [ite_eq_left hf, ite_eq_left ⟨hf, Finset.mem_univ _⟩]
    have hg := (sub_vecMul_mem_C_Z_iff T hf (T.logicalPart f)).2 rfl
    have key : Pauli.toMatrix (Pauli.ofZ f) *ᵥ T.magicState =
        Pauli.toMatrix (Pauli.ofZ (T.logicalPart f ᵥ* T.G₁)) *ᵥ T.magicState := by
      calc Pauli.toMatrix (Pauli.ofZ f) *ᵥ T.magicState =
            Pauli.toMatrix (Pauli.ofZ (T.logicalPart f ᵥ* T.G₁ +
              (f - T.logicalPart f ᵥ* T.G₁))) *ᵥ T.magicState := by
            rw [add_sub_cancel]
        _ = Pauli.toMatrix (Pauli.ofZ (T.logicalPart f ᵥ* T.G₁)) *ᵥ
              (Pauli.toMatrix (Pauli.ofZ (f - T.logicalPart f ᵥ* T.G₁)) *ᵥ T.magicState) := by
            rw [mulVec_mulVec, toMatrix_ofZ_mul_toMatrix_ofZ]
        _ = _ := by rw [toMatrix_ofZ_mulVec_of_mem T hg T.magicState_mem_codeSpace]
    rw [key]
  · rw [ite_eq_right hf, ite_eq_right fun h => hf h.1, ketBra_zero]

/-- **The accepted state of the Bravyi–Haah subroutine** (arXiv:1209.2426v1, §4, eqs. `rho_out`,
`p_out`): for a triorthogonal matrix and independent `Z` errors of rate `p` on the encoded magic
state, `Π₀ ℰ^{⊗n}(|Ā⟩⟨Ā|) Π₀ = ∑_x p_out(x) Z̄^x |Ā⟩⟨Ā| Z̄^x`, with `Z̄^x = Z(x G₁)`. -/
theorem projector_mul_zNoise_mul_projector [DecidableEq κ] (T : TriorthogonalMatrix κ σ ι)
    (p : ℝ) :
    T.toCSSCode.toStabCode.projector * zNoise p (ketBra T.magicState) *
        T.toCSSCode.toStabCode.projector =
      ∑ x, (T.pOut p x : ℂ) •
        ketBra (Pauli.toMatrix (Pauli.ofZ (x ᵥ* T.G₁)) *ᵥ T.magicState) := by
  classical
  have hP : (T.toCSSCode.toStabCode.projector)ᴴ = T.toCSSCode.toStabCode.projector := by
    rw [StabCode.projector_eq_projMatrix, Submodule.conjTranspose_projMatrix]
  conv_lhs => arg 2; rw [← hP]
  rw [zNoise_ketBra, mul_sum_ketBra_mul]
  simp_rw [ketBra_projector_mulVec_ofZ, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pOut, Complex.ofReal_sum, Finset.sum_smul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Φ _ => ?_
  split_ifs <;> first | rfl | simp_all

/-- **Bravyi–Haah's distillation subroutine** (arXiv:1209.2426v1, §4, Fig. `protocol`): for a
triorthogonal matrix and any pattern of `T` and `T†` gates there is a circuit `U` of `S` and
`Λ(Z)` gates (Lemma 2) such that, for every input error rate `p`, preparing `|G⟩`, applying the
noisy gates `ℰ^{⊗n} ∘ 𝒯^{⊗n}`, then `U`, and projecting onto the code space gives
`∑_x p_out(x) |Ā_x⟩⟨Ā_x|` with `|Ā_x⟩ = Z̄^x |Ā⟩` (eq. `rho_out`, before normalization by
`P_s = ∑_x p_out(x)`). -/
theorem bravyiHaah_subroutine [DecidableEq κ] (T : TriorthogonalMatrix κ σ ι) (sgn : ι → Bool) :
    ∃ G : CliffordCircuit ι, (∀ g ∈ G, g.IsSCZ) ∧ ∀ p : ℝ,
      T.toCSSCode.toStabCode.projector *
          ((CliffordCircuit.toMatrix G) *
            zNoise p (ketBra (Clifford.transversalSignedT sgn *ᵥ T.gState)) *
            ((CliffordCircuit.toMatrix G))ᴴ) *
          T.toCSSCode.toStabCode.projector =
        ∑ x, (T.pOut p x : ℂ) •
          ketBra (Pauli.toMatrix (Pauli.ofZ (x ᵥ* T.G₁)) *ᵥ T.magicState) := by
  obtain ⟨G, c, hG, hc, hU⟩ := T.exists_cliffordCircuit_mulVec_gState sgn
  obtain ⟨d, hd⟩ := CliffordCircuit.exists_toMatrix_eq_diagonal hG
  refine ⟨G, hG, fun p => ?_⟩
  rw [hd, diagonal_mul_zNoise_ketBra, ← hd, hU, zNoise_ketBra_smul _ hc,
    projector_mul_zNoise_mul_projector]

/-! ### The decoded output -/

/-- `Z̄^x = Z(x G₁)` acts on the logical basis by the sign `(-1)^{x·a}` (Bravyi–Haah,
arXiv:1209.2426v1, Lemma `code`: `Z̄_a = Z(f^a)` are the logical `Z` operators). -/
theorem toMatrix_ofZ_vecMul_G₁_mulVec_logicalBasis (T : TriorthogonalMatrix κ σ ι)
    (x a : κ → F2) :
    Pauli.toMatrix (Pauli.ofZ (x ᵥ* T.G₁)) *ᵥ T.logicalBasis a =
      ((-1 : ℂ) ^ (x ⬝ᵥ a).val) • T.logicalBasis a := by
  have hx : x ᵥ* T.G₁ ∈ T.toCSSCode.C_X.dual := by
    rw [mem_dual_C_X_iff]
    exact fun i => row_G₀_dotProduct_vecMul T x i
  rw [logicalBasis, CSSCode.toMatrix_ofZ_mulVec_cosetState hx]
  congr 3
  rw [← Matrix.dotProduct_mulVec]
  congr 1
  funext b
  exact row_G₁_dotProduct_vecMul T a b

/-- The encoded state `|Ā_x⟩ = ∑_a (-1)^{x·a} e^{iπ|a|/4} |a⟩_L`, that is the encoding of
`|A_{x₁}⟩ ⊗ ⋯ ⊗ |A_{x_k}⟩` with `|A_1⟩ = Z|A_0⟩` (Bravyi–Haah, arXiv:1209.2426v1, §4, eq.
`rho_out`). -/
noncomputable def magicStateX [DecidableEq κ] (T : TriorthogonalMatrix κ σ ι) (x : κ → F2) :
    (ι → F2) → ℂ :=
  ∑ a : κ → F2, ((-1 : ℂ) ^ (x ⬝ᵥ a).val *
    Complex.exp ((hammingNorm a : ℂ) * (Real.pi / 4) * Complex.I)) • T.logicalBasis a

/-- `Z̄^x |Ā⟩ = |Ā_x⟩` (Bravyi–Haah, arXiv:1209.2426v1, §4: `Z(f) |Ā⟩ = Z̄_1^{x_1} ⋯ Z̄_k^{x_k}
|Ā⟩`). -/
theorem toMatrix_ofZ_vecMul_G₁_mulVec_magicState [DecidableEq κ] (T : TriorthogonalMatrix κ σ ι)
    (x : κ → F2) :
    Pauli.toMatrix (Pauli.ofZ (x ᵥ* T.G₁)) *ᵥ T.magicState = T.magicStateX x := by
  rw [magicState, magicStateX, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_smul, toMatrix_ofZ_vecMul_G₁_mulVec_logicalBasis, smul_smul, mul_comm]

/-- **The output of the subroutine in the logical basis** (Bravyi–Haah, arXiv:1209.2426v1, §4,
eq. `rho_out`): `Π₀ η₂ Π₀ = ∑_x p_out(x) |Ā_x⟩⟨Ā_x|`. -/
theorem bravyiHaah_subroutine_magicStateX [DecidableEq κ] (T : TriorthogonalMatrix κ σ ι)
    (sgn : ι → Bool) :
    ∃ G : CliffordCircuit ι, (∀ g ∈ G, g.IsSCZ) ∧ ∀ p : ℝ,
      T.toCSSCode.toStabCode.projector *
          ((CliffordCircuit.toMatrix G) *
            zNoise p (ketBra (Clifford.transversalSignedT sgn *ᵥ T.gState)) *
            ((CliffordCircuit.toMatrix G))ᴴ) *
          T.toCSSCode.toStabCode.projector =
        ∑ x, (T.pOut p x : ℂ) • ketBra (T.magicStateX x) := by
  obtain ⟨G, hG, h⟩ := T.bravyiHaah_subroutine sgn
  refine ⟨G, hG, fun p => ?_⟩
  rw [h p]
  simp_rw [toMatrix_ofZ_vecMul_G₁_mulVec_magicState]

/-! ### Composing Fig. `Tgate` teleportation with the distillation subroutine -/

/-- The Kraus operator of transversal `T`-gate teleportation on `n` qubits (Bravyi–Haah,
arXiv:1209.2426v1, §4, Fig. `Tgate`) for input data state `ψ` and ancilla measurement outcome
`b : ι → F2`, mapping the `n`-qubit ancilla magic-state register to the `n`-qubit data register:
attach `|ψ⟩`, apply transversal `CNOT` from data to ancillas, project ancillas onto `|b⟩`, apply
the diagonal Clifford correction `T X^b T† X^b` on data, and discard the measured ancillas. -/
noncomputable def teleportTKraus (ψ : (ι → F2) → ℂ) (b : ι → F2) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  extractData b * onData (diagCorr (Clifford.transversalT ι) b) * ancProj b *
    blockCNOT ι * attachData ψ

omit [Fintype κ] [Fintype σ] in
theorem teleportTKraus_mulVec (ψ φ : (ι → F2) → ℂ) (b : ι → F2) :
    teleportTKraus ψ b *ᵥ φ =
      extractData b *ᵥ (onData (diagCorr (Clifford.transversalT ι) b) *ᵥ (ancProj b *ᵥ
        (blockCNOT ι *ᵥ tensorBlock ψ φ))) := by
  simp only [teleportTKraus, ← Matrix.mulVec_mulVec, attachData_mulVec]

omit [Fintype κ] [Fintype σ] in
/-- Action of `teleportTKraus` on phase-errored magic states `Z^e |T⟩^{⊗ n}`: applies `Z^e T^{⊗ n}`
to `ψ` up to the measurement normalization `(-1)^{e · b} 2^{-n/2}`. -/
theorem teleportTKraus_mulVec_ofZ (ψ : (ι → F2) → ℂ) (e b : ι → F2) :
    teleportTKraus ψ b *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ GateTeleportation.magicState (Clifford.transversalT ι)) =
      ((-1 : ℂ) ^ (e ⬝ᵥ b).val * telNorm ι) •
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ (Clifford.transversalT ι *ᵥ ψ)) := by
  obtain ⟨u, hTu, hu⟩ := exists_diagonal_transversalT ι
  rw [teleportTKraus_mulVec, hTu, teleport_ofZ hu, ← hTu, Matrix.mulVec_smul,
    extractData_tensorBlock]

omit [Fintype κ] [Fintype σ] in
/-- General-`ι` version of `DistillationHilbert.piKron_twirlT_eq_sum_ketBra`: `n` copies of a
twirled noisy magic state of fidelity `1 - ε` equal the independent `Z`-error mixture on
`|T⟩^{⊗ n}`. -/
theorem piKron_twirlT_eq_sum_ketBra_any {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) :
    Matrix.piKron (fun _ : ι => twirlT ρ) =
      ∑ Φ : Finset ι, (faultWeight (fun _ => ε) Φ : ℂ) •
        ketBra (Pauli.toMatrix (Pauli.ofZ (CSSCode.faultVec Φ)) *ᵥ
          GateTeleportation.magicState (Clifford.transversalT ι)) := by
  rw [Distillation.piKron_twirlT_eq_sum hρ hε]
  refine Finset.sum_congr rfl fun Φ _ => ?_
  have hzOn : Pauli.toMatrix (Pauli.ofZ (CSSCode.faultVec Φ)) = Distillation.zOn Φ := by
    rw [FaceDistillation.toMatrix_eq_smul_piKron, Distillation.zOn]
    simp only [GenPauli.ofZ, AddChar.map_zero_eq_one, one_smul]
    congr 1
    funext q
    by_cases hq : q ∈ Φ
    · simp [CSSCode.faultVec, hq, sigmaZ]
    · simp [CSSCode.faultVec, hq, xzMat_zero_zero]
  rw [← hzOn, piKron_ketBra, ← magicState_transversalT,
    ← mul_ketBra_mul_conjTranspose, conjTranspose_toMatrix_ofZ]

omit [Fintype κ] [Fintype σ] in
/-- **Fig. `Tgate` realizes `(ℰ ∘ 𝒯)^{⊗ n}`** (Bravyi–Haah, arXiv:1209.2426v1, §4, eq. `TE` and
Fig. `Tgate`): teleporting `T^{⊗ n}` onto any state `|ψ⟩` using `n` copies of a twirled noisy
magic state `ρ` with `tr ρ = 1` and `⟨T|ρ|T⟩ = 1 - ε` yields `ℰ^{⊗ n}(T^{⊗ n}|ψ⟩⟨ψ|T^{†⊗ n})`
upon summing over all measurement outcomes `b : ι → F2`. -/
theorem sum_teleportTKraus_twirlT_eq_zNoise (ψ : (ι → F2) → ℂ)
    {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) :
    ∑ b : ι → F2,
      teleportTKraus ψ b * Matrix.piKron (fun _ : ι => twirlT ρ) * (teleportTKraus ψ b)ᴴ =
      zNoise ε (ketBra (Clifford.transversalT ι *ᵥ ψ)) := by
  have hterm : ∀ b : ι → F2,
      teleportTKraus ψ b * Matrix.piKron (fun _ : ι => twirlT ρ) * (teleportTKraus ψ b)ᴴ =
        ∑ Φ : Finset ι, (faultWeight (fun _ => ε) Φ : ℂ) •
          ketBra (teleportTKraus ψ b *ᵥ
            (Pauli.toMatrix (Pauli.ofZ (CSSCode.faultVec Φ)) *ᵥ
              GateTeleportation.magicState (Clifford.transversalT ι))) := fun b => by
    rw [piKron_twirlT_eq_sum_ketBra_any hρ hε, mul_sum_ketBra_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm, zNoise_ketBra]
  refine Finset.sum_congr rfl fun Φ _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  calc ∑ b : ι → F2, ketBra (teleportTKraus ψ b *ᵥ
          (Pauli.toMatrix (Pauli.ofZ (CSSCode.faultVec Φ)) *ᵥ
            GateTeleportation.magicState (Clifford.transversalT ι)))
      = ∑ b : ι → F2, (telNorm ι * star (telNorm ι)) •
          ketBra (Pauli.toMatrix (Pauli.ofZ (CSSCode.faultVec Φ)) *ᵥ
            (Clifford.transversalT ι *ᵥ ψ)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [teleportTKraus_mulVec_ofZ, ketBra_smul, neg_one_pow_mul_star]
    _ = (∑ _b : ι → F2, telNorm ι * star (telNorm ι)) •
          ketBra (Pauli.toMatrix (Pauli.ofZ (CSSCode.faultVec Φ)) *ᵥ
            (Clifford.transversalT ι *ᵥ ψ)) := Finset.sum_smul.symm
    _ = ketBra (Pauli.toMatrix (Pauli.ofZ (CSSCode.faultVec Φ)) *ᵥ
          (Clifford.transversalT ι *ᵥ ψ)) := by
        rw [sum_telNorm_mul_star, one_smul]

/-- **End-to-end Bravyi–Haah distillation subroutine from twirled noisy magic states**
(Bravyi–Haah, arXiv:1209.2426v1, §4, Fig. `Tgate` + Fig. `protocol` + eqs. `rho_out`, `p_out`;
resolves `docs/paper-gaps/bh12_subroutine_noise.tex`). Composing Fig. `Tgate` teleportation of
`T^{⊗ n}` on `|G⟩` using `n` copies of any twirled noisy state `ρ` (`tr ρ = 1`,
`⟨T|ρ|T⟩ = 1 - ε`) with the diagonal `S`/`CZ` Clifford `U` of Lemma 2 and projection `Π₀` onto
the code space gives `∑_x p_out(ε, x) |Ā_x⟩⟨Ā_x|`, summed over teleportation outcomes `b`. -/
theorem bravyiHaah_subroutine_magicStateX_of_twirlT [DecidableEq κ]
    (T : TriorthogonalMatrix κ σ ι) :
    ∃ G : CliffordCircuit ι, (∀ g ∈ G, g.IsSCZ) ∧
      ∀ {ρ : Matrix F2 F2 ℂ}, ρ.trace = 1 → ∀ {ε : ℝ},
        star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε →
        ∑ b : ι → F2,
          (T.toCSSCode.toStabCode.projector * CliffordCircuit.toMatrix G *
            teleportTKraus T.gState b) *
            Matrix.piKron (fun _ : ι => twirlT ρ) *
            (T.toCSSCode.toStabCode.projector * CliffordCircuit.toMatrix G *
              teleportTKraus T.gState b)ᴴ =
          ∑ x, (T.pOut ε x : ℂ) • ketBra (T.magicStateX x) := by
  obtain ⟨G, hG, hsub⟩ := T.bravyiHaah_subroutine_magicStateX (fun _ => true)
  refine ⟨G, hG, fun {ρ} hρ {ε} hε => ?_⟩
  have hfactor : ∀ b : ι → F2,
      (T.toCSSCode.toStabCode.projector * CliffordCircuit.toMatrix G *
        teleportTKraus T.gState b) *
        Matrix.piKron (fun _ : ι => twirlT ρ) *
        (T.toCSSCode.toStabCode.projector * CliffordCircuit.toMatrix G *
          teleportTKraus T.gState b)ᴴ =
      T.toCSSCode.toStabCode.projector *
        (CliffordCircuit.toMatrix G *
          (teleportTKraus T.gState b * Matrix.piKron (fun _ : ι => twirlT ρ) *
            (teleportTKraus T.gState b)ᴴ) *
          (CliffordCircuit.toMatrix G)ᴴ) *
        (T.toCSSCode.toStabCode.projector)ᴴ := fun b => by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hP : (T.toCSSCode.toStabCode.projector)ᴴ = T.toCSSCode.toStabCode.projector := by
    rw [StabCode.projector_eq_projMatrix, Submodule.conjTranspose_projMatrix]
  simp_rw [hfactor, hP]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
    sum_teleportTKraus_twirlT_eq_zNoise T.gState hρ hε]
  simpa [Clifford.transversalSignedT_true] using hsub ε

end TriorthogonalMatrix
