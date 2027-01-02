/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.CNOT.Layer
import FTQCLean.Codes.Quantum.CSSReindex

/-!
# Fold-transversal `H` and `S` on the surface code: logical action and spread

Zhou et al., arXiv:2406.17653v2, Definition of the surface-code transversal realization: on the
unrotated surface code the logical `H` is transversal `H` followed by the reflection of the patch
about its diagonal, and the logical `S` is fold-transversal: `S` on the qubits of the diagonal and
`CZ` on each pair of qubits exchanged by the reflection. Both act within the parts `{q, σ q}` of the
partition of the qubits into reflection orbits, so the partition size is `t = 2`.

The unrotated surface code is the symmetric hypergraph product `hgp H H` (`surfaceCode m`), and
the reflection is the exchange of the two factors (`AFT.hgpFold`). Everything is stated for any
symmetric hypergraph product and specialized to `surfaceCode m`.

We work at the level of Pauli operators modulo phases, `(x, z) ∈ F₂^ι × F₂^ι`:

* `AFT.foldH σ (x, z) = (z ∘ σ, x ∘ σ)` (transversal `H`, then the qubit permutation `σ`);
* `AFT.foldS σ (x, z) = (x, z + x ∘ σ)` (`S` on the fixed qubits of `σ`, `CZ` on the pairs).

## Main results

* `AFT.sympForm_foldH`, `AFT.sympForm_foldS`: both maps preserve the symplectic form (for `foldS`,
  `σ` an involution).
* `AFT.mem_hgp_C_Z_iff_fold`, `AFT.hgpHZ_mulVec_eq_zero_iff_fold`: the fold exchanges the `X`
  and `Z` stabilizer spaces and the `X` and `Z` check kernels of `hgp H H`.
* `AFT.foldH_mem_stabilizer`, `AFT.foldS_mem_stabilizer`, `AFT.foldH_mem_normalizer`,
  `AFT.foldS_mem_normalizer`: both maps preserve the stabilizer and its normalizer.
* `AFT.surface_foldH_logical`, `AFT.surface_foldS_logical`: on `surfaceCode m`, fold `H` exchanges
  `X̄` and `Z̄` (logical `H`) and fold `S` maps `X̄ ↦ Ȳ = X̄Z̄` and fixes `Z̄` (logical `S`).
* `AFT.card_pairSupport_foldH`, `AFT.card_pairSupport_foldS_le`: spread `1` for fold `H` and `2` for
  fold `S` (Zhou et al., SI Lemma *transversal* with `t = 2`).

**Scope restriction (fold gates, symplectic level):** the logical action is proved modulo phases
(on `F₂^ι × F₂^ι`), not on the Hilbert space; the extension of the transversal distance property
(`AFT.SectorCircuit.dist_spread`) to circuits containing these gates, which mix the two Pauli
sectors, is not proved. See `docs/paper-gaps/zhou24_aft_boundary_cluster.tex`.
-/

open Finset Matrix

namespace AFT

/-! ### Fold maps on Pauli operators modulo phases -/

section FoldMaps

variable {ι : Type*} [Fintype ι]

/-- The symplectic form `⟨(x, z), (x', z')⟩ = x ⬝ z' + z ⬝ x'` on Pauli operators modulo
phases. -/
def sympForm (P Q : (ι → F2) × (ι → F2)) : F2 :=
  P.1 ⬝ᵥ Q.2 + P.2 ⬝ᵥ Q.1

/-- **Fold-transversal `H`**: transversal `H` (exchange of `x` and `z`), then the qubit
permutation `σ`. -/
def foldH (σ : ι ≃ ι) (P : (ι → F2) × (ι → F2)) : (ι → F2) × (ι → F2) :=
  (P.2 ∘ σ, P.1 ∘ σ)

/-- **Fold-transversal `S`**: `S` on the qubits fixed by `σ` and `CZ` on each pair `{q, σ q}`,
`X_q ↦ X_q Z_{σ q}`. -/
def foldS (σ : ι ≃ ι) (P : (ι → F2) × (ι → F2)) : (ι → F2) × (ι → F2) :=
  (P.1, P.2 + P.1 ∘ σ)

theorem dotProduct_comp_equiv (σ : ι ≃ ι) (x y : ι → F2) : (x ∘ σ) ⬝ᵥ (y ∘ σ) = x ⬝ᵥ y := by
  simp only [dotProduct, Function.comp_apply]
  exact Equiv.sum_comp σ fun q => x q * y q

theorem dotProduct_comp_involutive {σ : ι ≃ ι} (hσ : ∀ q, σ (σ q) = q) (x y : ι → F2) :
    (x ∘ σ) ⬝ᵥ y = x ⬝ᵥ (y ∘ σ) := by
  have := dotProduct_comp_equiv σ (x ∘ σ) y
  simp only [Function.comp_assoc] at this
  rw [← this]
  congr 1
  funext q
  simp [hσ]

theorem sympForm_foldH (σ : ι ≃ ι) (P Q : (ι → F2) × (ι → F2)) :
    sympForm (foldH σ P) (foldH σ Q) = sympForm P Q := by
  simp only [sympForm, foldH, dotProduct_comp_equiv]
  exact add_comm _ _

theorem sympForm_foldS {σ : ι ≃ ι} (hσ : ∀ q, σ (σ q) = q) (P Q : (ι → F2) × (ι → F2)) :
    sympForm (foldS σ P) (foldS σ Q) = sympForm P Q := by
  simp only [sympForm, foldS, dotProduct_add, add_dotProduct,
    dotProduct_comp_involutive hσ P.1 Q.1]
  linear_combination F2.add_self (P.1 ⬝ᵥ (Q.1 ∘ σ))

/-- The qubits on which a Pauli operator modulo phases acts. -/
def pairSupport (P : (ι → F2) × (ι → F2)) : Finset ι :=
  univ.filter fun q => P.1 q ≠ 0 ∨ P.2 q ≠ 0

@[simp] theorem mem_pairSupport {P : (ι → F2) × (ι → F2)} {q : ι} :
    q ∈ pairSupport P ↔ P.1 q ≠ 0 ∨ P.2 q ≠ 0 := by
  simp [pairSupport]

/-- **Spread of fold `H`**: it moves the support by `σ⁻¹`; the weight is unchanged. -/
theorem card_pairSupport_foldH (σ : ι ≃ ι) (P : (ι → F2) × (ι → F2)) :
    #(pairSupport (foldH σ P)) = #(pairSupport P) := by
  refine Finset.card_bij (fun q _ => σ q) (fun q hq => ?_) (fun _ _ _ _ h => σ.injective h)
    (fun q hq => ⟨σ.symm q, ?_, by simp⟩)
  · rw [mem_pairSupport] at hq ⊢
    simp only [foldH, Function.comp_apply] at hq
    exact hq.symm
  · rw [mem_pairSupport] at hq ⊢
    simp only [foldH, Function.comp_apply, Equiv.apply_symm_apply]
    exact hq.symm

/-- Fold `S` acts within the parts `{q, σ q}`. -/
theorem mem_pairSupport_foldS {σ : ι ≃ ι} {P : (ι → F2) × (ι → F2)} {q : ι}
    (hq : q ∈ pairSupport (foldS σ P)) : q ∈ pairSupport P ∨ σ q ∈ pairSupport P := by
  rw [mem_pairSupport] at hq
  rw [mem_pairSupport, mem_pairSupport]
  simp only [foldS, Pi.add_apply, Function.comp_apply] at hq
  by_contra h
  push Not at h
  rcases hq with h1 | h2
  · exact h1 h.1.1
  · exact h2 (by rw [h.1.2, h.2.1, add_zero])

/-- **Spread of fold `S`**: the weight at most doubles (partition size `t = 2`). -/
theorem card_pairSupport_foldS_le (σ : ι ≃ ι) (P : (ι → F2) × (ι → F2)) :
    #(pairSupport (foldS σ P)) ≤ 2 * #(pairSupport P) := by
  classical
  calc #(pairSupport (foldS σ P)) ≤ #(pairSupport P ∪ (pairSupport P).map σ.symm.toEmbedding) := by
        refine Finset.card_le_card fun q hq => ?_
        rcases mem_pairSupport_foldS hq with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_map.2 ⟨σ q, h, by simp⟩)
    _ ≤ #(pairSupport P) + #((pairSupport P).map σ.symm.toEmbedding) := card_union_le _ _
    _ = 2 * #(pairSupport P) := by rw [card_map]; ring

end FoldMaps

/-! ### The fold of a symmetric hypergraph product -/

section HGPFold

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]
  (H : Matrix r n F2)

/-- **The fold of the symmetric hypergraph product** `hgp H H`: the exchange of the two factors of
both qubit blocks (the reflection of the surface-code patch about its diagonal). -/
def hgpFold (r n : Type*) : ((n × n) ⊕ (r × r)) ≃ ((n × n) ⊕ (r × r)) :=
  hgpSwapEquiv r n r n

omit [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n] in
@[simp] theorem hgpFold_hgpFold (q : (n × n) ⊕ (r × r)) : hgpFold r n (hgpFold r n q) = q := by
  rcases q with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl

omit [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n] in
theorem hgpFold_symm : (hgpFold r n).symm = hgpFold r n := by
  ext q
  rw [Equiv.symm_apply_eq, hgpFold_hgpFold]

omit [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n] in
theorem comp_hgpFold_comp_hgpFold (x : (n × n) ⊕ (r × r) → F2) :
    (x ∘ hgpFold r n) ∘ hgpFold r n = x := by
  funext q; simp

omit [Fintype r] [Fintype n] in
theorem hgpHZ_eq_submatrix_fold :
    hgpHZ H H = (hgpHX H H).submatrix (Equiv.prodComm n r) (hgpFold r n) :=
  hgpHZ_eq_submatrix_hgpHX H H

/-- The fold exchanges the `X` and `Z` stabilizer spaces of `hgp H H`. -/
theorem mem_hgp_C_Z_iff_fold (x : (n × n) ⊕ (r × r) → F2) :
    x ∈ (CSSCode.hgp H H).C_Z ↔ x ∘ hgpFold r n ∈ (CSSCode.hgp H H).C_X := by
  simp only [CSSCode.hgp, CSSCode.ofCheck_C_Z, CSSCode.ofCheck_C_X]
  rw [hgpHZ_eq_submatrix_fold, LinearCode.mem_ofGenerator_submatrix, hgpFold_symm]

theorem mem_hgp_C_X_iff_fold (x : (n × n) ⊕ (r × r) → F2) :
    x ∈ (CSSCode.hgp H H).C_X ↔ x ∘ hgpFold r n ∈ (CSSCode.hgp H H).C_Z := by
  rw [mem_hgp_C_Z_iff_fold, comp_hgpFold_comp_hgpFold]

/-- The fold exchanges the kernels of the `X` and `Z` check matrices of `hgp H H`. -/
theorem hgpHZ_mulVec_eq_zero_iff_fold (x : (n × n) ⊕ (r × r) → F2) :
    hgpHZ H H *ᵥ x = 0 ↔ hgpHX H H *ᵥ (x ∘ hgpFold r n) = 0 := by
  rw [hgpHZ_eq_submatrix_fold, submatrix_mulVec_equiv, hgpFold_symm]
  constructor
  · intro h
    funext p
    simpa using congrFun h p.swap
  · intro h
    rw [h]
    rfl

theorem hgpHX_mulVec_eq_zero_iff_fold (x : (n × n) ⊕ (r × r) → F2) :
    hgpHX H H *ᵥ x = 0 ↔ hgpHZ H H *ᵥ (x ∘ hgpFold r n) = 0 := by
  rw [hgpHZ_mulVec_eq_zero_iff_fold, comp_hgpFold_comp_hgpFold]

/-- **Fold `H` preserves the stabilizer** of `hgp H H`. -/
theorem foldH_mem_stabilizer {P : ((n × n) ⊕ (r × r) → F2) × ((n × n) ⊕ (r × r) → F2)}
    (hx : P.1 ∈ (CSSCode.hgp H H).C_X) (hz : P.2 ∈ (CSSCode.hgp H H).C_Z) :
    (foldH (hgpFold r n) P).1 ∈ (CSSCode.hgp H H).C_X ∧
      (foldH (hgpFold r n) P).2 ∈ (CSSCode.hgp H H).C_Z :=
  ⟨(mem_hgp_C_Z_iff_fold H _).1 hz, (mem_hgp_C_X_iff_fold H _).1 hx⟩

/-- **Fold `S` preserves the stabilizer** of `hgp H H`. -/
theorem foldS_mem_stabilizer {P : ((n × n) ⊕ (r × r) → F2) × ((n × n) ⊕ (r × r) → F2)}
    (hx : P.1 ∈ (CSSCode.hgp H H).C_X) (hz : P.2 ∈ (CSSCode.hgp H H).C_Z) :
    (foldS (hgpFold r n) P).1 ∈ (CSSCode.hgp H H).C_X ∧
      (foldS (hgpFold r n) P).2 ∈ (CSSCode.hgp H H).C_Z :=
  ⟨hx, (CSSCode.hgp H H).C_Z.add_mem hz ((mem_hgp_C_X_iff_fold H _).1 hx)⟩

/-- **Fold `H` preserves the normalizer**: `X` parts in `ker HZ` and `Z` parts in `ker HX` are
exchanged. -/
theorem foldH_mem_normalizer {P : ((n × n) ⊕ (r × r) → F2) × ((n × n) ⊕ (r × r) → F2)}
    (hx : hgpHZ H H *ᵥ P.1 = 0) (hz : hgpHX H H *ᵥ P.2 = 0) :
    hgpHZ H H *ᵥ (foldH (hgpFold r n) P).1 = 0 ∧ hgpHX H H *ᵥ (foldH (hgpFold r n) P).2 = 0 :=
  ⟨(hgpHX_mulVec_eq_zero_iff_fold H _).1 hz, (hgpHZ_mulVec_eq_zero_iff_fold H _).1 hx⟩

/-- **Fold `S` preserves the normalizer.** -/
theorem foldS_mem_normalizer {P : ((n × n) ⊕ (r × r) → F2) × ((n × n) ⊕ (r × r) → F2)}
    (hx : hgpHZ H H *ᵥ P.1 = 0) (hz : hgpHX H H *ᵥ P.2 = 0) :
    hgpHZ H H *ᵥ (foldS (hgpFold r n) P).1 = 0 ∧ hgpHX H H *ᵥ (foldS (hgpFold r n) P).2 = 0 := by
  refine ⟨hx, ?_⟩
  simp only [foldS, mulVec_add, hz, (hgpHZ_mulVec_eq_zero_iff_fold H _).1 hx, add_zero]

end HGPFold

/-! ### The surface code -/

/-- The diagonal reflection of the unrotated surface code `surfaceCode m`. -/
abbrev surfaceFold (m : ℕ) : SurfaceQubit m ≃ SurfaceQubit m :=
  hgpFold (Fin m) (Fin (m + 1))

theorem surfaceCodeXLog_comp_fold (m : ℕ) :
    surfaceCodeXLog m ∘ surfaceFold m = surfaceCodeZLog m := by
  funext q
  rcases q with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl

theorem surfaceCodeZLog_comp_fold (m : ℕ) :
    surfaceCodeZLog m ∘ surfaceFold m = surfaceCodeXLog m := by
  funext q
  rcases q with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl

/-- **Logical action of fold `H` on `surfaceCode m`** (Zhou et al., arXiv:2406.17653v2, surface
code realization, `H` with reflection): `X̄ ↦ Z̄` and `Z̄ ↦ X̄`. -/
theorem surface_foldH_logical (m : ℕ) :
    foldH (surfaceFold m) (surfaceCodeXLog m, 0) = (0, surfaceCodeZLog m) ∧
      foldH (surfaceFold m) (0, surfaceCodeZLog m) = (surfaceCodeXLog m, 0) := by
  refine ⟨?_, ?_⟩ <;> simp only [foldH, surfaceCodeXLog_comp_fold, surfaceCodeZLog_comp_fold] <;>
    rfl

/-- **Logical action of fold `S` on `surfaceCode m`** (Zhou et al., arXiv:2406.17653v2, surface
code realization, fold-transversal `S`): `X̄ ↦ Ȳ = X̄ Z̄` and `Z̄ ↦ Z̄`. -/
theorem surface_foldS_logical (m : ℕ) :
    foldS (surfaceFold m) (surfaceCodeXLog m, 0) = (surfaceCodeXLog m, surfaceCodeZLog m) ∧
      foldS (surfaceFold m) (0, surfaceCodeZLog m) = (0, surfaceCodeZLog m) := by
  refine ⟨?_, ?_⟩
  · simp only [foldS, surfaceCodeXLog_comp_fold, zero_add]
  · simp only [foldS]
    congr 1
    funext q
    simp

/-- Fold `H` and fold `S` on `surfaceCode m` preserve the stabilizer and its normalizer and the
symplectic form; fold `H` has spread `1`, fold `S` spread `2`. -/
theorem surface_fold_preserves (m : ℕ)
    (P : (SurfaceQubit m → F2) × (SurfaceQubit m → F2))
    (hx : P.1 ∈ (surfaceCode m).C_X) (hz : P.2 ∈ (surfaceCode m).C_Z) :
    ((foldH (surfaceFold m) P).1 ∈ (surfaceCode m).C_X ∧
        (foldH (surfaceFold m) P).2 ∈ (surfaceCode m).C_Z) ∧
      ((foldS (surfaceFold m) P).1 ∈ (surfaceCode m).C_X ∧
        (foldS (surfaceFold m) P).2 ∈ (surfaceCode m).C_Z) ∧
      #(pairSupport (foldH (surfaceFold m) P)) = #(pairSupport P) ∧
      #(pairSupport (foldS (surfaceFold m) P)) ≤ 2 * #(pairSupport P) :=
  ⟨foldH_mem_stabilizer _ hx hz, foldS_mem_stabilizer _ hx hz, card_pairSupport_foldH _ P,
    card_pairSupport_foldS_le _ P⟩

end AFT
