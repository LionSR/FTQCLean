/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.InfoTheoretic
import QICLean.Entropy.StrongSubadditivity.MutualInformationDataProcessing
import QICLean.Entropy.StrongSubadditivity.EqualitySeparability
import QICLean.Entropy.VonNeumann.Bipartite
import QICLean.Entropy.VonNeumann.EntropyDecomposition
import QICLean.Entropy.VonNeumann.MaximallyMixedSubspace

/-!
# Coherent information and quantum error correction

The information-theoretic criterion for quantum error correction (Gottesman, Section 9.3):
the amount of quantum information that a system `Q` holds about a reference system `R` is the
coherent information `I_c(ρ_{RQ}) = S(ρ_Q) - S(ρ_{RQ})` (Definition 9.5). A channel `F` cannot
increase it (the quantum data processing inequality, Theorem 9.4), and a channel `F : L → Q`
can be inverted exactly when it preserves it on pure inputs, `I_c(F, ρ) = S(ρ_L)`
(Theorem 9.5). For `F = E ∘ U`, with `U` an encoder and `E` a noise channel, this is an
information-theoretic form of the quantum error-correction conditions.

The entropies are the von Neumann entropies of QICLean. The data processing inequality is
obtained from QICLean's data processing inequality for the mutual information (itself a
consequence of strong subadditivity): for a state of `R ⊗ L`,
`I_c(ρ) = I(R : L) - S(ρ_R)`, and the channel does not touch `R`. The converse direction of
Theorem 9.5 follows the book's proof: purify `F` by its Stinespring isometry, use the equality
of the entropies of the two halves of a pure state to turn `I_c(F, ρ) = S(ρ_L)` into
`S(ρ_{RE}) = S(ρ_R) + S(ρ_E)` (equations (9.40), (9.41)), conclude that `ρ_{RE}` is a product
state (the equality case of subadditivity, from the Hayashi–Hayden–Jozsa–Petz–Winter structure
theorem for equality in strong subadditivity), and invoke the decoupling criterion of
`FTQCLean.Quantum.Code.InfoTheoretic`.

The systems are `R = Fin dR`, `L = Fin dL`, `Q = Fin dQ`, as in QICLean's entropy library; the
environment of a channel is the index type of its Kraus family.

Source: Gottesman, Section 9.3: Definition 9.5 (p. 153, equations (9.32), (9.33)),
Theorem 9.4 (p. 154, equations (9.34), (9.35)), Theorem 9.5 and its proof (pp. 154-155,
equations (9.40), (9.41)).

## Main definitions

* `stateEntropy ρ`: the von Neumann entropy `S(ρ)` of a Hermitian matrix (and `0` otherwise).
* `coherentInfo ρ`: the coherent information `I_c(ρ_{RQ}) = S(ρ_Q) - S(ρ_{RQ})` (9.32).
* `channelCoherentInfo T ρ`: the coherent information `I_c(T, ρ) = S(T(ρ_L)) - S((I ⊗ T)ρ)`
  of a channel for an input state of `R ⊗ L` (9.33).

## Main statements

* `coherentInfo_eq_mutualInformation_sub`: `I_c(ρ) = I(R : Q) - S(ρ_R)`.
* `channelCoherentInfo_le_coherentInfo`: **the quantum data processing inequality**
  `I_c(T, ρ) ≤ I_c(ρ)` (Theorem 9.4, (9.34)).
* `channelCoherentInfo_comp_le`: its second form `I_c(G ∘ T, ρ) ≤ I_c(T, ρ)` (9.35).
* `coherentInfo_vecMulVec`: `I_c(ρ) = S(ρ_L)` for a pure state.
* `eq_kronecker_iff_stateEntropy_eq_add`: equality in subadditivity,
  `S(ρ_{AB}) = S(ρ_A) + S(ρ_B)`, holds exactly for product states.
* `KrausFamily.channelCoherentInfo_eq_refEnv`: equation (9.40),
  `I_c(F, ψ) = S(ρ_{RE}) - S(ρ_E)`.
* `KrausFamily.exists_recovery_iff_coherentInfo`: **Theorem 9.5**: a quantum channel
  `F : L → Q` has a left inverse `G ∘ F = I` if and only if `I_c(F, ρ) = S(ρ_L)` for every
  pure state `ρ` of `R ⊗ L`, for a reference `R` at least as large as `L`.
* `KrausFamily.exists_recovery_iff_coherentInfo_maxEntangled`: the remark after the proof: the
  condition for the maximally entangled state alone suffices; there it reads
  `I_c(F, Φ) = log dim L`.
* `KrausFamily.channelCoherentInfo_eq_of_leftInverse`: a channel with a left inverse preserves
  the coherent information of every (mixed) state.
* `QCode.corrects_iff_coherentInfo`: the information-theoretic form of the quantum
  error-correction conditions, for an isometric encoder followed by a noise channel.
* `KrausFamily.exists_recovery_iff_stateEntropy_refEnv`: recovery exactly when
  `S(σ_{RE}) = S(σ_R) + S(σ_E)`, i.e. `I(R : E) = 0`, for the maximally entangled input;
  `QCode.exists_recovery_traceOut_iff_stateEntropy`: the same for the erasure of a set of
  sites, `I(R : S) = 0`.
* `exists_purification`, `neg_stateEntropy_le_coherentInfo`,
  `coherentInfo_le_stateEntropy_partialTraceRight`, `abs_coherentInfo_le`:
  `|I_c(ρ_{RQ})| ≤ S(ρ_R)` (subadditivity and the Araki–Lieb inequality).
* `coherentInfo_splitState`: equation (9.31), `I_c = S(Q₁) = S(Q) - S(E)` when `Q = Q₁ ⊗ Q₂`
  with `Q₁` entangled only with `R` and `Q₂` only with `E`.
-/

open Matrix
open scoped ComplexOrder Kronecker

section Entropy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The von Neumann entropy `S(ρ) = -tr ρ log ρ` of a Hermitian matrix, and `0` for a matrix
that is not Hermitian. It is QICLean's `vonNeumannEntropy`, without the Hermiticity proof as an
argument. -/
noncomputable def stateEntropy (ρ : Matrix n n ℂ) : ℝ :=
  if h : ρ.IsHermitian then vonNeumannEntropy ρ h else 0

theorem stateEntropy_eq {ρ : Matrix n n ℂ} (h : ρ.IsHermitian) :
    stateEntropy ρ = vonNeumannEntropy ρ h :=
  dite_eq_left_of_eq_true (eq_true h)

/-- A pure state has zero entropy. -/
theorem stateEntropy_vecMulVec {ψ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    stateEntropy (vecMulVec ψ (star ψ)) = 0 := by
  rw [stateEntropy_eq (posSemidef_vecMulVec_self_star ψ).isHermitian]
  refine vonNeumannEntropy_eq_zero_of_rank_le_one (posSemidef_vecMulVec_self_star ψ) ?_
    (rank_vecMulVec_le _ _)
  rw [trace_vecMulVec, dotProduct_comm, hψ]

/-- The maximally mixed state of `Fin d` has entropy `log d`. -/
theorem stateEntropy_maximallyMixed {d : ℕ} [NeZero d] :
    stateEntropy (((d : ℂ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) = Real.log d := by
  have h := Matrix.vonNeumannEntropy_maximallyMixedOn (d := d)
  rw [← stateEntropy_eq] at h
  exact h

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The two halves of a pure state have the same entropy** (Gottesman, p. 153: "since the
global state is pure, `S(E) = S(RQ)`"). -/
theorem stateEntropy_partialTraceRight_vecMulVec (ψ : n × m → ℂ) :
    stateEntropy (partialTraceRight (vecMulVec ψ (star ψ))) =
      stateEntropy (partialTraceLeft (vecMulVec ψ (star ψ))) := by
  rw [stateEntropy_eq (posSemidef_vecMulVec_self_star ψ).partialTraceRight.isHermitian,
    stateEntropy_eq (posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian]
  exact Entropy.pure_marginal_entropy_eq ψ

/-- The entropy is invariant under relabelling of the basis. -/
theorem stateEntropy_submatrix_equiv (e : m ≃ n) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    stateEntropy (ρ.submatrix e e) = stateEntropy ρ := by
  rw [stateEntropy_eq hρ, stateEntropy_eq ((isHermitian_submatrix_equiv e).mpr hρ)]
  exact vonNeumannEntropy_submatrix_equiv e ρ hρ

end Entropy

section ProductStates

variable {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

omit [DecidableEq A] [DecidableEq C] in
/-- A normalized product `X ⊗ Y` is the product of its reduced states. -/
theorem kronecker_eq_partialTrace_kronecker (X : Matrix A A ℂ) (Y : Matrix C C ℂ)
    (h : (X ⊗ₖ Y).trace = 1) :
    X ⊗ₖ Y = partialTraceRight (X ⊗ₖ Y) ⊗ₖ partialTraceLeft (X ⊗ₖ Y) := by
  rw [partialTraceRight_kronecker, partialTraceLeft_kronecker, smul_kronecker, kronecker_smul,
    smul_smul, mul_comm, ← trace_kronecker, h, one_smul]

/-- **The equality case of subadditivity**: a bipartite density matrix whose entropy is the
sum of the entropies of its reduced states is the product of its reduced states. This is the
step "which is true only when `σ_{RE} = σ_R ⊗ σ_E`" of Gottesman's proof of Theorem 9.5
(p. 155, equation (9.41)). It is derived from the structure theorem for equality in strong
subadditivity (Hayashi, Theorem 5.24; Hayden–Jozsa–Petz–Winter), with a trivial middle system:
the middle system has a single block, so the state is a single product. -/
theorem eq_kronecker_of_stateEntropy_eq_add {σ : Matrix (A × C) (A × C) ℂ}
    (hσ : σ.PosSemidef) (htr : σ.trace = 1)
    (h : stateEntropy σ = stateEntropy (partialTraceRight σ) + stateEntropy (partialTraceLeft σ)) :
    σ = partialTraceRight σ ⊗ₖ partialTraceLeft σ := by
  let a := (Fintype.equivFin A).symm
  let b := (Fintype.equivFin C).symm
  let e := a.prodCongr ((Equiv.uniqueProd (Fin (Fintype.card C)) (Fin 1)).trans b)
  let eA := (Equiv.prodUnique (Fin (Fintype.card A)) (Fin 1)).trans a
  let eB := (Equiv.uniqueProd (Fin (Fintype.card C)) (Fin 1)).trans b
  let τ := σ.submatrix e e
  have hτ : τ.PosSemidef := hσ.submatrix e
  have hτtr : τ.trace = 1 := by
    rw [Matrix.trace_submatrix_equiv]
    exact htr
  have hA : Matrix.traceC_ABC τ = (partialTraceRight σ).submatrix eA eA := by
    ext i j
    change (∑ c, σ (a i.1, b c) (a j.1, b c)) = ∑ c, σ (a i.1, c) (a j.1, c)
    exact b.sum_comp (fun c ↦ σ (a i.1, c) (a j.1, c))
  have hB : Matrix.traceA_ABC τ = (partialTraceLeft σ).submatrix eB eB := by
    ext i j
    change (∑ c, σ (a c, b i.2) (a c, b j.2)) = ∑ c, σ (c, b i.2) (c, b j.2)
    exact a.sum_comp (fun c ↦ σ (c, b i.2) (c, b j.2))
  have hmid : vonNeumannEntropy (Matrix.traceAC_ABC τ)
      (Matrix.traceAC_ABC_isHermitian hτ.isHermitian) = 0 :=
    Entropy.vonNeumannEntropy_eq_zero_of_fin_one _ _
      (by rw [← Matrix.trace_eq_trace_traceAC_ABC τ]; exact hτtr)
  have hEq : IsSSAEquality τ hτ.isHermitian := by
    rw [IsSSAEquality, hmid, add_zero, ← stateEntropy_eq, ← stateEntropy_eq, ← stateEntropy_eq,
      hA, hB, stateEntropy_submatrix_equiv _ hσ.isHermitian,
      stateEntropy_submatrix_equiv _ hσ.partialTraceRight.isHermitian,
      stateEntropy_submatrix_equiv _ hσ.partialTraceLeft.isHermitian]
    exact h
  obtain ⟨H⟩ := Entropy.exists_quantumMarkovDecomposition_of_ssaEquality τ ⟨hτ, hτtr⟩ hEq
  have hsum := Entropy.traceB_ABC_eq_sum_of_quantumMarkovDecomposition H
  -- At most one block of the decomposition contributes: the middle system is `Fin 1`.
  set f : Fin H.m → Matrix (Fin (Fintype.card A) × Fin (Fintype.card C))
      (Fin (Fintype.card A) × Fin (Fintype.card C)) ℂ := fun j ↦
    ((H.p j : ℂ) • partialTraceRight (H.ρ_left j)) ⊗ₖ partialTraceLeft (H.ρ_right j) with hf
  have hne : ∀ j, f j ≠ 0 → Nonempty (Fin (H.dL j) × Fin (H.dR j)) := by
    intro j hj
    have hL : Nonempty (Fin (H.dL j)) := by
      by_contra hL
      rw [not_nonempty_iff] at hL
      refine hj ?_
      simp only [hf]
      rw [show partialTraceRight (H.ρ_left j) = 0 from by
        ext i i'
        simp [partialTraceRight_apply], smul_zero, zero_kronecker]
    have hR : Nonempty (Fin (H.dR j)) := by
      by_contra hR
      rw [not_nonempty_iff] at hR
      refine hj ?_
      simp only [hf]
      rw [show partialTraceLeft (H.ρ_right j) = 0 from by
        ext i i'
        simp [partialTraceLeft_apply], kronecker_zero]
    exact ⟨(hL.some, hR.some)⟩
  have huniq : ∀ j j', f j ≠ 0 → f j' ≠ 0 → j = j' := by
    intro j j' hj hj'
    obtain ⟨p⟩ := hne j hj
    obtain ⟨p'⟩ := hne j' hj'
    have h1 : H.decompB.symm ⟨j, p⟩ = H.decompB.symm ⟨j', p'⟩ := Subsingleton.elim _ _
    exact congrArg Sigma.fst (H.decompB.symm.injective h1)
  obtain ⟨X, Y, hXY⟩ : ∃ X Y, Matrix.traceB_ABC τ = X ⊗ₖ Y := by
    rw [hsum]
    by_cases hex : ∃ j, f j ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      refine ⟨_, _, Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (by simp)⟩
      by_contra hfj
      exact hj (huniq j j₀ hfj hj₀)
    · push Not at hex
      exact ⟨0, 0, by simp only [hex, Finset.sum_const_zero, zero_kronecker]⟩
  have hσXY : σ = X.submatrix a.symm a.symm ⊗ₖ Y.submatrix b.symm b.symm := by
    ext ⟨x, c⟩ ⟨x', c'⟩
    have := congrFun (congrFun hXY (a.symm x, b.symm c)) (a.symm x', b.symm c')
    rw [Matrix.traceB_ABC_apply, Fin.sum_univ_one, kroneckerMap_apply] at this
    rw [kroneckerMap_apply, submatrix_apply, submatrix_apply, ← this]
    simp [τ, e]
  rw [hσXY] at htr ⊢
  exact kronecker_eq_partialTrace_kronecker _ _ htr

/-- **Equality in subadditivity** (Gottesman, proof of Theorem 9.5, p. 155): for a bipartite
density matrix, `S(ρ_{AB}) = S(ρ_A) + S(ρ_B)` exactly when `ρ_{AB} = ρ_A ⊗ ρ_B`. -/
theorem eq_kronecker_iff_stateEntropy_eq_add {σ : Matrix (A × C) (A × C) ℂ}
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    σ = partialTraceRight σ ⊗ₖ partialTraceLeft σ ↔
      stateEntropy σ = stateEntropy (partialTraceRight σ) + stateEntropy (partialTraceLeft σ) := by
  refine ⟨fun h ↦ ?_, eq_kronecker_of_stateEntropy_eq_add hσ htr⟩
  have hA := hσ.partialTraceRight
  have hB := hσ.partialTraceLeft
  have hAtr : (partialTraceRight σ).trace = 1 := by rw [trace_partialTraceRight, htr]
  have hBtr : (partialTraceLeft σ).trace = 1 := by rw [trace_partialTraceLeft, htr]
  conv_lhs => rw [h]
  rw [stateEntropy_eq (hA.kronecker hB).isHermitian, vonNeumannEntropy_kronecker hA hB hAtr hBtr,
    ← stateEntropy_eq, ← stateEntropy_eq]

end ProductStates

section CoherentInformation

variable {R α β : Type} [Fintype R] [DecidableEq R] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

/-- The **coherent information** of a state `ρ_{RQ}` of a reference system `R` and a system `Q`
(Gottesman, Definition 9.5, p. 153, equation (9.32)): `I_c(ρ_{RQ}) = S(ρ_Q) - S(ρ_{RQ})`, the
amount of quantum information in `Q` about `R`. It is minus the conditional entropy
`S(R|Q)`. -/
noncomputable def coherentInfo (ρ : Matrix (R × α) (R × α) ℂ) : ℝ :=
  stateEntropy (partialTraceLeft ρ) - stateEntropy ρ

/-- The **coherent information of a channel** `T : L → Q` for a state `ρ` of `R ⊗ L`
(Gottesman, Definition 9.5, p. 153, equation (9.33)):
`I_c(T, ρ) = S(T(ρ_L)) - S((I ⊗ T)(ρ))`. The book takes `ρ` pure; the definition makes sense
for every state. -/
noncomputable def channelCoherentInfo (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (ρ : Matrix (R × α) (R × α) ℂ) : ℝ :=
  stateEntropy (T (partialTraceLeft ρ)) - stateEntropy (idTensorMap T ρ)

omit [Fintype R] [DecidableEq R] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- The `(r, r')` block of `(I ⊗ T)(ρ)` is `T` applied to the `(r, r')` block of `ρ`. -/
theorem bipartiteBlock_idTensorMap (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (ρ : Matrix (R × α) (R × α) ℂ) (r r' : R) :
    bipartiteBlock (idTensorMap T ρ) r r' = T (bipartiteBlock ρ r r') := by
  ext y y'
  rfl

omit [DecidableEq R] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- The output system of `(I ⊗ T)(ρ)` is `T(ρ_L)`. -/
theorem partialTraceLeft_idTensorMap (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (ρ : Matrix (R × α) (R × α) ℂ) :
    partialTraceLeft (idTensorMap T ρ) = T (partialTraceLeft ρ) := by
  have h : partialTraceLeft ρ = ∑ r, bipartiteBlock ρ r r := by
    ext x x'
    simp [partialTraceLeft_apply, Matrix.sum_apply, bipartiteBlock_apply]
  ext y y'
  rw [h, map_sum, Matrix.sum_apply, partialTraceLeft_apply]
  rfl

omit [Fintype R] [DecidableEq R] [DecidableEq α] [DecidableEq β] in
/-- A trace-preserving `T` does not change the reduced state on `R`. -/
theorem partialTraceRight_idTensorMap {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hT : ∀ X, (T X).trace = X.trace) (ρ : Matrix (R × α) (R × α) ℂ) :
    partialTraceRight (idTensorMap T ρ) = partialTraceRight ρ := by
  ext r r'
  have h := hT (bipartiteBlock ρ r r')
  simp only [trace, diag_apply, bipartiteBlock_apply] at h
  rw [partialTraceRight_apply, partialTraceRight_apply, ← h]
  rfl

omit [DecidableEq R] [DecidableEq α] [DecidableEq β] in
theorem trace_idTensorMap {T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hT : ∀ X, (T X).trace = X.trace) (ρ : Matrix (R × α) (R × α) ℂ) :
    (idTensorMap T ρ).trace = ρ.trace := by
  rw [← trace_partialTraceRight, partialTraceRight_idTensorMap hT, trace_partialTraceRight]

omit [Fintype R] [DecidableEq R] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- `(I ⊗ G) ∘ (I ⊗ T) = I ⊗ (G ∘ T)`. -/
theorem idTensorMap_idTensorMap {γ : Type} (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (G : Matrix β β ℂ →ₗ[ℂ] Matrix γ γ ℂ) (ρ : Matrix (R × α) (R × α) ℂ) :
    idTensorMap G (idTensorMap T ρ) = idTensorMap (G ∘ₗ T) ρ := by
  ext ⟨r, z⟩ ⟨r', z'⟩
  rw [idTensorMap_apply, idTensorMap_apply, bipartiteBlock_idTensorMap, LinearMap.comp_apply]

omit [Fintype α] [DecidableEq α] in
/-- The coherent information of a channel is the coherent information of its output. -/
theorem channelCoherentInfo_eq_coherentInfo
    (T : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (ρ : Matrix (R × α) (R × α) ℂ) :
    channelCoherentInfo T ρ = coherentInfo (idTensorMap T ρ) := by
  rw [channelCoherentInfo, coherentInfo, partialTraceLeft_idTensorMap]

/-- The coherent information of the identity channel is the coherent information of the
state: `I_c(I, ρ) = I_c(ρ)`. -/
theorem channelCoherentInfo_id (ρ : Matrix (R × α) (R × α) ℂ) :
    channelCoherentInfo LinearMap.id ρ = coherentInfo ρ := by
  rw [channelCoherentInfo_eq_coherentInfo]
  congr 1

/-- For a pure state of `R ⊗ L` the coherent information is the entropy of `L`
(Gottesman, proof of Theorem 9.5, p. 155: "`I_c(ρ) = S(ρ_L)` since `ρ` is a pure state"). -/
theorem coherentInfo_vecMulVec {ψ : R × α → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    coherentInfo (vecMulVec ψ (star ψ)) = stateEntropy (partialTraceLeft (vecMulVec ψ (star ψ)))
    := by
  rw [coherentInfo, stateEntropy_vecMulVec hψ, sub_zero]

end CoherentInformation

section DataProcessing

variable {dR dL dQ : ℕ}

/-- The coherent information is the mutual information minus the entropy of the reference:
`I_c(ρ_{RQ}) = I(R : Q) - S(ρ_R)`. -/
theorem coherentInfo_eq_mutualInformation_sub (ρ : Matrix (Fin dR × Fin dQ) (Fin dR × Fin dQ) ℂ)
    (hρ : ρ.IsHermitian) :
    coherentInfo ρ = mutualInformation ρ hρ - stateEntropy (partialTraceRight ρ) := by
  rw [coherentInfo, mutualInformation, stateEntropy_eq hρ,
    stateEntropy_eq (partialTraceLeft_isHermitian hρ),
    stateEntropy_eq (partialTraceRight_isHermitian hρ)]
  simp only [traceRight, traceLeft]
  ring

/-- **The quantum data processing inequality** (Gottesman, Theorem 9.4, p. 154, equation
(9.34)): a quantum channel `T : L → Q` cannot increase the coherent information,
`I_c(T, ρ) ≤ I_c(ρ)`, for every state `ρ` of `R ⊗ L`. The proof goes through the data
processing inequality for the mutual information, `I(R : Q) ≤ I(R : L)`, a consequence of
strong subadditivity as in the book: `I_c = I(R : ·) - S(ρ_R)`, and `T` does not touch `R`. -/
theorem channelCoherentInfo_le_coherentInfo
    {T : Matrix (Fin dL) (Fin dL) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ} (hT : IsKrausCPTP T)
    {ρ : Matrix (Fin dR × Fin dL) (Fin dR × Fin dL) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) : channelCoherentInfo T ρ ≤ coherentInfo ρ := by
  have hT' := hT.idTensorMap_posSemidef hρ
  rw [channelCoherentInfo_eq_coherentInfo, coherentInfo_eq_mutualInformation_sub _ hT'.isHermitian,
    coherentInfo_eq_mutualInformation_sub _ hρ.isHermitian,
    partialTraceRight_idTensorMap hT.trace_map]
  have h : mutualInformation (idTensorMap T ρ) hT'.isHermitian ≤
      mutualInformation ρ hρ.isHermitian := hT.mutualInformation_idTensorMap_le ρ hρ htr
  linarith

/-- **Data processing, second form** (Gottesman, Theorem 9.4, p. 154, equation (9.35)): if `T`
maps `L` to `Q` and `G` maps `Q` to `Q'`, then `I_c(G ∘ T, ρ) ≤ I_c(T, ρ)`. -/
theorem channelCoherentInfo_comp_le {dQ' : ℕ}
    {T : Matrix (Fin dL) (Fin dL) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ}
    {G : Matrix (Fin dQ) (Fin dQ) ℂ →ₗ[ℂ] Matrix (Fin dQ') (Fin dQ') ℂ} (hT : IsKrausCPTP T)
    (hG : IsKrausCPTP G) {ρ : Matrix (Fin dR × Fin dL) (Fin dR × Fin dL) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    channelCoherentInfo (G ∘ₗ T) ρ ≤ channelCoherentInfo T ρ := by
  rw [channelCoherentInfo_eq_coherentInfo, ← idTensorMap_idTensorMap,
    ← channelCoherentInfo_eq_coherentInfo, channelCoherentInfo_eq_coherentInfo T]
  exact channelCoherentInfo_le_coherentInfo hG (hT.idTensorMap_posSemidef hρ)
    (by rw [trace_idTensorMap hT.trace_map, htr])

/-- For a pure input the coherent information of a channel is at most the entropy of the
input on `L`: `I_c(T, ρ) ≤ S(ρ_L)` (Gottesman, proof of Theorem 9.5, p. 155). -/
theorem channelCoherentInfo_vecMulVec_le
    {T : Matrix (Fin dL) (Fin dL) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ} (hT : IsKrausCPTP T)
    {ψ : Fin dR × Fin dL → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    channelCoherentInfo T (vecMulVec ψ (star ψ)) ≤
      stateEntropy (partialTraceLeft (vecMulVec ψ (star ψ))) := by
  rw [← coherentInfo_vecMulVec hψ]
  exact channelCoherentInfo_le_coherentInfo hT (posSemidef_vecMulVec_self_star ψ)
    (by rw [trace_vecMulVec, dotProduct_comm, hψ])

end DataProcessing

namespace KrausFamily

section Purification

variable {R k m : Type} [Fintype R] [DecidableEq R] [Fintype k] [DecidableEq k] [Fintype m]
  [DecidableEq m]

/-- The output purification `(1_R ⊗ V) ψ` of `KrausFamily.outputPurification`, with its
factors arranged as `(R × Q) × E`. -/
def outputPurificationRQ (F : KrausFamily k m) (ψ : R × k → ℂ) : (R × m) × F.Index → ℂ :=
  fun p ↦ F.outputPurification ψ ((p.1.1, p.2), p.1.2)

omit [DecidableEq R] [DecidableEq k] [DecidableEq m] in
/-- The environment of the rearranged purification is the environment of `σ_{RE}`. -/
theorem partialTraceLeft_outputPurificationRQ (F : KrausFamily k m) (ψ : R × k → ℂ) :
    partialTraceLeft (vecMulVec (F.outputPurificationRQ ψ) (star (F.outputPurificationRQ ψ))) =
      partialTraceLeft (F.refEnvState ψ) := by
  ext a b
  simp only [partialTraceLeft_apply, vecMulVec_apply, Pi.star_apply, refEnvState,
    partialTraceRight_apply, Fintype.sum_prod_type, outputPurificationRQ]

omit [Fintype R] [DecidableEq R] [DecidableEq k] [Fintype m] [DecidableEq m] in
/-- **The reference and the output receive `I ⊗ F`**: discarding the environment of the
purification gives `(I ⊗ F)(|ψ⟩⟨ψ|)`. -/
theorem partialTraceRight_outputPurificationRQ (F : KrausFamily k m) (ψ : R × k → ℂ) :
    partialTraceRight (vecMulVec (F.outputPurificationRQ ψ) (star (F.outputPurificationRQ ψ))) =
      idTensorMap F.map (vecMulVec ψ (star ψ)) := by
  ext ⟨r, y⟩ ⟨r', y'⟩
  rw [idTensorMap_apply, map_apply, Matrix.sum_apply, partialTraceRight_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [vecMulVec_apply, Pi.star_apply, outputPurificationRQ, outputPurification,
    star_sum, star_mul', Matrix.mul_apply, conjTranspose_apply, bipartiteBlock_apply,
    Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  ring

omit [DecidableEq k] in
/-- **Equation (9.40)** (Gottesman, proof of Theorem 9.5, p. 155): for a pure input `ψ` of
`R ⊗ L`, the coherent information of `F` is `I_c(F, ψ) = S(Q) - S(RQ) = S(RE) - S(E)`, the
entropies of the reference and the environment after the Stinespring dilation of `F`. -/
theorem channelCoherentInfo_eq_refEnv (F : KrausFamily k m) [DecidableEq F.Index]
    (ψ : R × k → ℂ) :
    channelCoherentInfo F.map (vecMulVec ψ (star ψ)) =
      stateEntropy (F.refEnvState ψ) - stateEntropy (partialTraceLeft (F.refEnvState ψ)) := by
  rw [channelCoherentInfo, ← partialTraceLeft_outputPurification,
    ← partialTraceRight_outputPurificationRQ,
    ← stateEntropy_partialTraceRight_vecMulVec (F.outputPurification ψ),
    stateEntropy_partialTraceRight_vecMulVec (F.outputPurificationRQ ψ),
    partialTraceLeft_outputPurificationRQ]
  rfl

end Purification

section Recovery

variable {R k m : Type} [Fintype R] [DecidableEq R] [Fintype k] [DecidableEq k] [Fintype m]
  [DecidableEq m]

/-- **Theorem 9.5 for the maximally entangled input** (Gottesman, Theorem 9.5 and the remark
after its proof, p. 155: "all we really need is for `I_c(F, ρ) = S(ρ_L)` for a maximally
entangled state `ρ`"): a quantum channel `F : L → Q` on a nonempty system `L` has a left
inverse exactly when `I_c(F, Φ) = S(Φ_L)` for the maximally entangled state `Φ` of `L` with a
reference `R` containing a copy of `L`. The proof is the book's: by (9.40) the condition says
`S(σ_{RE}) = S(σ_R) + S(σ_E)`, so `σ_{RE}` is a product state (9.41), and decoupling of the
reference from the environment is equivalent to recovery. -/
theorem exists_recovery_iff_coherentInfo_maxEntangled [Nonempty k] {F : KrausFamily k m}
    (hF : F.IsTP) (e : k ↪ R) :
    (∃ G : KrausFamily m k, G.IsTP ∧ ∀ ρ, G.map (F.map ρ) = ρ) ↔
      channelCoherentInfo F.map (vecMulVec (maxEntangled e) (star (maxEntangled e))) =
        stateEntropy (partialTraceLeft (vecMulVec (maxEntangled e) (star (maxEntangled e)))) := by
  classical
  have hpsd : (F.refEnvState (maxEntangled e)).PosSemidef :=
    (posSemidef_vecMulVec_self_star _).partialTraceRight
  have htr : (F.refEnvState (maxEntangled e)).trace = 1 := by
    rw [trace_refEnvState hF, star_maxEntangled_dotProduct]
  rw [exists_recovery_iff_refEnvState_maxEntangled hF e,
    eq_kronecker_iff_stateEntropy_eq_add hpsd htr, channelCoherentInfo_eq_refEnv,
    ← stateEntropy_partialTraceRight_vecMulVec, ← partialTraceRight_refEnvState hF]
  constructor <;> intro h <;> linarith

end Recovery

section Theorem95

variable {dR dL dQ : ℕ}

/-- **A channel with a left inverse preserves the coherent information** (Gottesman, proof of
Theorem 9.5, p. 155, the forward direction, which "follows immediately from the data processing
inequality"): if `G ∘ F = I` then `I_c(F, ρ) = I_c(ρ)` for every state `ρ` of `R ⊗ L`. -/
theorem channelCoherentInfo_eq_of_leftInverse {F : KrausFamily (Fin dL) (Fin dQ)}
    (hF : F.IsTP) {G : KrausFamily (Fin dQ) (Fin dL)} (hG : G.IsTP)
    (hGF : ∀ ρ, G.map (F.map ρ) = ρ) {ρ : Matrix (Fin dR × Fin dL) (Fin dR × Fin dL) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    channelCoherentInfo F.map ρ = coherentInfo ρ := by
  refine le_antisymm (channelCoherentInfo_le_coherentInfo (isKrausCPTP_map hF) hρ htr) ?_
  have hid : G.map ∘ₗ F.map = LinearMap.id := LinearMap.ext hGF
  calc coherentInfo ρ = channelCoherentInfo (G.map ∘ₗ F.map) ρ := by
        rw [hid, channelCoherentInfo_id]
    _ ≤ channelCoherentInfo F.map ρ :=
        channelCoherentInfo_comp_le (isKrausCPTP_map hF) (isKrausCPTP_map hG) hρ htr

/-- **Theorem 9.5** (Gottesman, Section 9.3, p. 154): let `F : L → Q` be a quantum channel and
`R` a reference system of dimension at least that of `L`. There is a quantum channel `G` with
`G ∘ F = I` if and only if `I_c(F, ρ) = S(ρ_L)` for all pure states `ρ` of `R ⊗ L`.

The forward direction is the data processing inequality applied to `F` and to `G ∘ F`; the
converse uses only the maximally entangled state, as the book remarks.

**Book ambiguity:** the theorem is stated for every system `L`; when `L` is zero-dimensional
there is no pure state at all while a channel `G` into `L` exists only if `Q` is also
zero-dimensional, so `L` is taken nonempty. -/
theorem exists_recovery_iff_coherentInfo [NeZero dL] (hd : dL ≤ dR)
    {F : KrausFamily (Fin dL) (Fin dQ)} (hF : F.IsTP) :
    (∃ G : KrausFamily (Fin dQ) (Fin dL), G.IsTP ∧ ∀ ρ, G.map (F.map ρ) = ρ) ↔
      ∀ ψ : Fin dR × Fin dL → ℂ, star ψ ⬝ᵥ ψ = 1 →
        channelCoherentInfo F.map (vecMulVec ψ (star ψ)) =
          stateEntropy (partialTraceLeft (vecMulVec ψ (star ψ))) := by
  constructor
  · rintro ⟨G, hG, hGF⟩ ψ hψ
    rw [channelCoherentInfo_eq_of_leftInverse hF hG hGF (posSemidef_vecMulVec_self_star ψ)
      (by rw [trace_vecMulVec, dotProduct_comm, hψ]), coherentInfo_vecMulVec hψ]
  · intro h
    exact (exists_recovery_iff_coherentInfo_maxEntangled hF (Fin.castLEEmb hd)).mpr
      (h _ (star_maxEntangled_dotProduct _))

/-- The entropy of the maximally entangled state of `L = Fin d` on `L` is `log d`. -/
theorem stateEntropy_partialTraceLeft_maxEntangled [NeZero dL] (e : Fin dL ↪ Fin dR) :
    stateEntropy (partialTraceLeft (vecMulVec (maxEntangled e) (star (maxEntangled e)))) =
      Real.log dL := by
  rw [partialTraceLeft_maxEntangled, Fintype.card_fin, stateEntropy_maximallyMixed]

/-- **Theorem 9.5 with the maximally entangled state** (Gottesman, remark after the proof of
Theorem 9.5, p. 155): a quantum channel `F` on `L = Fin dL` has a left inverse exactly when its
coherent information for the maximally entangled state is maximal, `I_c(F, Φ) = log dL`. -/
theorem exists_recovery_iff_coherentInfo_maxEntangled_eq_log [NeZero dL]
    (e : Fin dL ↪ Fin dR) {F : KrausFamily (Fin dL) (Fin dQ)} (hF : F.IsTP) :
    (∃ G : KrausFamily (Fin dQ) (Fin dL), G.IsTP ∧ ∀ ρ, G.map (F.map ρ) = ρ) ↔
      channelCoherentInfo F.map (vecMulVec (maxEntangled e) (star (maxEntangled e))) =
        Real.log dL := by
  rw [exists_recovery_iff_coherentInfo_maxEntangled hF e,
    stateEntropy_partialTraceLeft_maxEntangled]

end Theorem95

end KrausFamily

namespace QCode

open KrausFamily

variable {dn dm dL dR : ℕ}

/-- **The quantum error-correction conditions in information-theoretic form** (Gottesman,
Section 9.3, the remark after Theorem 9.5, p. 155: with `F = E ∘ U`, Theorem 9.5 "gives us the
desired information-theoretic version of the QECC conditions"): for an isometric encoder
`U : L → C` and a quantum channel `N` on the physical system, the code `range U` satisfies the
error-correction conditions for the Kraus operators of `N` exactly when the encoded channel
`N ∘ U` keeps all the quantum information, `I_c(N ∘ U, ρ) = S(ρ_L)` for every pure state `ρ` of
`R ⊗ L`. -/
theorem corrects_iff_coherentInfo [NeZero dL] (hd : dL ≤ dR)
    {U : Matrix (Fin dn) (Fin dL) ℂ} (hU : Uᴴ * U = 1) {N : KrausFamily (Fin dn) (Fin dm)}
    (hN : N.IsTP) :
    Corrects (LinearMap.range U.mulVecLin) (Set.range N.op) ↔
      ∀ ψ : Fin dR × Fin dL → ℂ, star ψ ⬝ᵥ ψ = 1 →
        channelCoherentInfo (N.precomp U).map (vecMulVec ψ (star ψ)) =
          stateEntropy (partialTraceLeft (vecMulVec ψ (star ψ))) := by
  rw [← exists_recovery_iff_corrects hU hN, ← exists_recovery_iff_coherentInfo hd (hN.precomp hU)]
  simp only [map_precomp]

/-- The same for a code with a chosen encoder (Gottesman, Section 9.3, p. 155). -/
theorem corrects_iff_coherentInfo_of_encoder [NeZero dL] (hd : dL ≤ dR) {Q : QCode (Fin dn)}
    (U : Encoder Q (Fin dL)) {N : KrausFamily (Fin dn) (Fin dm)} (hN : N.IsTP) :
    Corrects Q (Set.range N.op) ↔
      ∀ ψ : Fin dR × Fin dL → ℂ, star ψ ⬝ᵥ ψ = 1 →
        channelCoherentInfo (N.precomp U.toMatrix).map (vecMulVec ψ (star ψ)) =
          stateEntropy (partialTraceLeft (vecMulVec ψ (star ψ))) := by
  rw [← QCode.corrects_iff_coherentInfo hd U.isometry hN, U.range_eq]

end QCode

section Bounds

/-! ### Bounds on the coherent information

The coherent information `I_c(ρ_{RQ}) = -S(R|Q)` lies between `-S(ρ_R)` and `S(ρ_R)`. The
lower bound is subadditivity; the upper bound is the Araki–Lieb inequality, proved here as in
the book's arguments by purifying the state and applying subadditivity to the purification. -/

open scoped MatrixOrder

variable {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

omit [DecidableEq A] in
/-- **Every state has a purification** (Gottesman, Section 9.3.1, p. 153: "we can let the joint
state of `RQE` be a pure state"): a positive semidefinite `ρ` on `A` is the reduced state of the
vector `ψ(x, y) = (√ρ)_{x y}` on `A ⊗ A`. -/
theorem exists_purification {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    ∃ ψ : A × A → ℂ, partialTraceRight (vecMulVec ψ (star ψ)) = ρ := by
  classical
  let S := CFC.sqrt ρ
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hmul : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  refine ⟨fun p ↦ S p.1 p.2, ?_⟩
  ext x x'
  rw [partialTraceRight_apply, ← hmul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change S x y * star (S x' y) = S x y * S y x'
  rw [← congrFun (congrFun hS y) x', conjTranspose_apply]

/-- **Subadditivity bound**: `I_c(ρ_{AC}) ≥ -S(ρ_A)` for every density matrix on `A ⊗ C`. -/
theorem neg_stateEntropy_le_coherentInfo {ρ : Matrix (A × C) (A × C) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) : -stateEntropy (partialTraceRight ρ) ≤ coherentInfo ρ := by
  have h := Entropy.subadditivity ρ hρ htr
  rw [← stateEntropy_eq, ← stateEntropy_eq, ← stateEntropy_eq] at h
  rw [coherentInfo]
  linarith

/-- `I_c(ρ_{AC}) ≤ S(ρ_C)`: the joint entropy is nonnegative. -/
theorem coherentInfo_le_stateEntropy {ρ : Matrix (A × C) (A × C) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) : coherentInfo ρ ≤ stateEntropy (partialTraceLeft ρ) := by
  have h := vonNeumannEntropy_nonneg_of_posSemidef_trace_one hρ htr
  rw [← stateEntropy_eq] at h
  rw [coherentInfo]
  linarith

/-- **The Araki–Lieb inequality in coherent-information form**: `I_c(ρ_{AC}) ≤ S(ρ_A)`, that
is, `S(ρ_C) ≤ S(ρ_A) + S(ρ_{AC})`. The system `C` cannot hold more quantum information about
the reference `A` than `A` has entropy (for a pure state it holds exactly `S(ρ_A)`). Proof:
purify `ρ` by a system `P`; then `S(ρ_{AC}) = S(ρ_P)` and `S(ρ_C) = S(ρ_{AP})`, and
subadditivity for `ρ_{AP}` is the claim. -/
theorem coherentInfo_le_stateEntropy_partialTraceRight {ρ : Matrix (A × C) (A × C) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    coherentInfo ρ ≤ stateEntropy (partialTraceRight ρ) := by
  obtain ⟨ψ, hψ⟩ := exists_purification hρ
  -- the purification rearranged as `C × (A × P)`
  let φ : C × (A × (A × C)) → ℂ := fun p ↦ ψ ((p.2.1, p.1), p.2.2)
  set σ := partialTraceLeft (vecMulVec φ (star φ)) with hσ
  have hσpsd : σ.PosSemidef := (posSemidef_vecMulVec_self_star φ).partialTraceLeft
  have hφC : partialTraceRight (vecMulVec φ (star φ)) = partialTraceLeft ρ := by
    ext c c'
    rw [← hψ]
    simp only [partialTraceRight_apply, partialTraceLeft_apply, vecMulVec_apply,
      Pi.star_apply, Fintype.sum_prod_type, φ]
  have hσA : partialTraceRight σ = partialTraceRight ρ := by
    ext a a'
    rw [← hψ]
    simp only [hσ, partialTraceRight_apply, partialTraceLeft_apply, vecMulVec_apply,
      Pi.star_apply, φ]
    exact Finset.sum_comm
  have hσP : partialTraceLeft σ = partialTraceLeft (vecMulVec ψ (star ψ)) := by
    ext p p'
    simp only [hσ, partialTraceLeft_apply, vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, φ]
  have hσtr : σ.trace = 1 := by
    rw [hσ, trace_partialTraceLeft, ← trace_partialTraceRight, hφC, trace_partialTraceLeft,
      htr]
  have hsub := Entropy.subadditivity σ hσpsd hσtr
  rw [← stateEntropy_eq, ← stateEntropy_eq, ← stateEntropy_eq, hσA, hσP, hσ,
    ← stateEntropy_partialTraceRight_vecMulVec, hφC,
    ← stateEntropy_partialTraceRight_vecMulVec, hψ] at hsub
  rw [coherentInfo]
  linarith

/-- `|I_c(ρ_{AC})| ≤ S(ρ_A)`. -/
theorem abs_coherentInfo_le {ρ : Matrix (A × C) (A × C) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) : |coherentInfo ρ| ≤ stateEntropy (partialTraceRight ρ) :=
  abs_le.mpr ⟨neg_stateEntropy_le_coherentInfo hρ htr,
    coherentInfo_le_stateEntropy_partialTraceRight hρ htr⟩

end Bounds

section ProductExample

/-! ### The motivating example (9.31)

When `Q` splits as `Q₁ ⊗ Q₂`, with `Q₁` entangled only with the reference `R` (a pure state
`ψ` of `R ⊗ Q₁`) and `Q₂` only with the environment (a state `τ` of `Q₂`, purified by `E`),
the amount of quantum information in `Q` about `R` is `S(Q₁) = S(Q) - S(E)`. -/

variable {R Q₁ Q₂ : Type} [Fintype R] [DecidableEq R] [Fintype Q₁] [DecidableEq Q₁]
  [Fintype Q₂] [DecidableEq Q₂]

/-- The state `|ψ⟩⟨ψ|_{R Q₁} ⊗ τ_{Q₂}` as a state of `R ⊗ Q` with `Q = Q₁ ⊗ Q₂`. -/
def splitState (ψ : R × Q₁ → ℂ) (τ : Matrix Q₂ Q₂ ℂ) :
    Matrix (R × (Q₁ × Q₂)) (R × (Q₁ × Q₂)) ℂ :=
  (vecMulVec ψ (star ψ) ⊗ₖ τ).submatrix (Equiv.prodAssoc R Q₁ Q₂).symm
    (Equiv.prodAssoc R Q₁ Q₂).symm

omit [DecidableEq R] [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] in
theorem partialTraceLeft_splitState (ψ : R × Q₁ → ℂ) (τ : Matrix Q₂ Q₂ ℂ) :
    partialTraceLeft (splitState ψ τ) = partialTraceLeft (vecMulVec ψ (star ψ)) ⊗ₖ τ := by
  ext ⟨q, z⟩ ⟨q', z'⟩
  simp only [splitState, partialTraceLeft_apply, submatrix_apply, kroneckerMap_apply,
    Finset.sum_mul]
  rfl

/-- **Equation (9.31)** (Gottesman, Section 9.3.1, p. 153): if `Q = Q₁ ⊗ Q₂` with `Q₁` in a pure
state `ψ` with the reference and `Q₂` in a state `τ` uncorrelated with it, then the coherent
information is `I_c = S(Q₁) = S(Q) - S(Q₂)`; here `S(Q₂) = S(E)` for the environment `E`
purifying `Q₂`. -/
theorem coherentInfo_splitState {ψ : R × Q₁ → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {τ : Matrix Q₂ Q₂ ℂ} (hτ : τ.PosSemidef) (hτtr : τ.trace = 1) :
    coherentInfo (splitState ψ τ) = stateEntropy (partialTraceLeft (vecMulVec ψ (star ψ))) ∧
      coherentInfo (splitState ψ τ) =
        stateEntropy (partialTraceLeft (splitState ψ τ)) - stateEntropy τ := by
  have hP := posSemidef_vecMulVec_self_star ψ
  have hPtr : (vecMulVec ψ (star ψ)).trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, hψ]
  have hL := hP.partialTraceLeft
  have hLtr : (partialTraceLeft (vecMulVec ψ (star ψ))).trace = 1 := by
    rw [trace_partialTraceLeft, hPtr]
  have hjoint : stateEntropy (splitState ψ τ) = stateEntropy τ := by
    rw [splitState, stateEntropy_submatrix_equiv _ (hP.kronecker hτ).isHermitian,
      stateEntropy_eq (hP.kronecker hτ).isHermitian, vonNeumannEntropy_kronecker hP hτ hPtr hτtr,
      ← stateEntropy_eq, ← stateEntropy_eq, stateEntropy_vecMulVec hψ, zero_add]
  have hQ : stateEntropy (partialTraceLeft (splitState ψ τ)) =
      stateEntropy (partialTraceLeft (vecMulVec ψ (star ψ))) + stateEntropy τ := by
    rw [partialTraceLeft_splitState, stateEntropy_eq (hL.kronecker hτ).isHermitian,
      vonNeumannEntropy_kronecker hL hτ hLtr hτtr, ← stateEntropy_eq, ← stateEntropy_eq]
  refine ⟨?_, ?_⟩ <;> rw [coherentInfo, hjoint]
  · rw [hQ]
    ring

end ProductExample

namespace KrausFamily

section EntropicDecoupling

variable {R k m : Type} [Fintype R] [DecidableEq R] [Fintype k] [DecidableEq k] [Fintype m]
  [DecidableEq m]

/-- **Recovery as vanishing mutual information between the reference and the environment**
(Gottesman, proof of Theorem 9.5, p. 155, equation (9.41)): a quantum channel `F` on a nonempty
system `L` has a left inverse exactly when, for the maximally entangled input, the reference
and the environment have `S(σ_{RE}) = S(σ_R) + S(σ_E)`, that is `I(R : E) = 0`. -/
theorem exists_recovery_iff_stateEntropy_refEnv [Nonempty k] {F : KrausFamily k m}
    [DecidableEq F.Index] (hF : F.IsTP) (e : k ↪ R) :
    (∃ G : KrausFamily m k, G.IsTP ∧ ∀ ρ, G.map (F.map ρ) = ρ) ↔
      stateEntropy (F.refEnvState (maxEntangled e)) =
        stateEntropy (partialTraceRight (F.refEnvState (maxEntangled e))) +
          stateEntropy (partialTraceLeft (F.refEnvState (maxEntangled e))) := by
  rw [exists_recovery_iff_refEnvState_maxEntangled hF e]
  exact eq_kronecker_iff_stateEntropy_eq_add (posSemidef_vecMulVec_self_star _).partialTraceRight
    (by rw [trace_refEnvState hF, star_maxEntangled_dotProduct])

end EntropicDecoupling

end KrausFamily

namespace QCode

open KrausFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- **Erasure in entropic form** (Gottesman, proof of Theorem 9.5, p. 155, and
Proposition 2.12, p. 40): for an encoder `U` of a code `Q` on a register, the sites outside
`S` can restore the encoded state after the sites of `S` are discarded if and only if, when the
logical system is maximally entangled with a reference `R`, the reference and the sites of `S`
carry no correlation: `S(σ_{RS}) = S(σ_R) + S(σ_S)`. -/
theorem exists_recovery_traceOut_iff_stateEntropy {R : Type} [Fintype R] [DecidableEq R]
    {Q : QCode (∀ i, X i)} {k : Type} [Fintype k] [DecidableEq k] [Nonempty k]
    (U : Encoder Q k) (S : Finset ι) (e : k ↪ R) :
    (∃ D : KrausFamily (∀ i : {i // i ∉ S}, X i) k, D.IsTP ∧
        ∀ ρ, D.map ((traceOut S).map (U.toMatrix * ρ * U.toMatrixᴴ)) = ρ) ↔
      stateEntropy (((traceOut S).precomp U.toMatrix).refEnvState (maxEntangled e)) =
        stateEntropy (partialTraceRight
          (((traceOut S).precomp U.toMatrix).refEnvState (maxEntangled e))) +
        stateEntropy (partialTraceLeft
          (((traceOut S).precomp U.toMatrix).refEnvState (maxEntangled e))) := by
  rw [← exists_recovery_iff_stateEntropy_refEnv ((isTP_traceOut S).precomp U.isometry) e]
  simp only [map_precomp]

end QCode
