/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.EntropyFresh

/-!
# Storage time under dephasing without fresh qubits is `O(n / p)`

Ben-Or, Gottesman and Hassidim (*Quantum refrigerator*, arXiv:1301.1995) consider `n` qubits in
a closed system: at each time step an arbitrary unitary acts on all of them, then every qubit
undergoes the dephasing channel `ρ ↦ (1 - p) ρ + p Z ρ Z` (their Section 2 and Section 5). Their
Theorem 5.2 shows that half of an EPR pair cannot be stored for more than `O(n³)` steps, and their
Section 7 asks: "Can this upper bound be improved, or is there some storage procedure that is
better than the obvious one?" (a good code stores it for `O(n / log n)` steps). Gottesman's book
draft (*Surviving as a Quantum Computer in a Classical World*, 2026, Section 15.4.3, p. 295)
states that the overhead for dephasing noise is polynomial, without proof; the upper half of that
statement is listed as not formalized in `FTQCLean.FT.Assumptions.NonUnitalCooling`.

This file proves that the storage time is `O(n / p)`: with a reference `R` that is never touched,
`(1 + 2 p T) · I_c(R⟩Q) ≤ n log 2 - S(ρ₀)` after `T` steps and any decoding to a system `Q`
(`storage_bound_const`), so a coherent information `κ > 0` survives only for
`2 p T ≤ n log 2 / κ - 1` (`storage_time_bound`). The proof:

* **Entropy production of a dephasing layer.** Write `c = 1 - 2 p` and `Φ_c` for dephasing of
  every qubit (`dephN c n`, a Schur multiplier with weight `c ^ (Hamming distance)`), `E = Φ_0`
  for complete dephasing. For every state `ρ` of `R ⊗ C`,
  `c S(ρ) + (1 - c) S(E ρ) ≤ S(Φ_c ρ)` (`entropy_dephN_ge`). Induction over the qubits: concavity
  of the entropy for the first qubit (`stateEntropy_mixture_ge`), the induction hypothesis for
  the others with the first qubit moved into the reference, and the fact that the dephasing gain
  `S(E₁ τ) - S(τ)` of one qubit cannot increase under a channel on the other systems
  (`gain_mono`, from data processing of the conditional entropy through the Stinespring isometry
  of `E₁`, `copyV`).
* **Dephasing gain against coherent information.** `S(C)_ρ ≤ S(R C)_{E ρ}`
  (`stateEntropy_partialTraceLeft_le_dephN_zero`): `E ρ` is block diagonal over the classical
  register, and complete dephasing does not lower the entropy of `C`
  (`stateEntropy_le_dephN_zero`). Hence `S(Φ_c ρ) ≥ S(ρ) + 2 p I_c(R⟩C)_ρ`
  (`stateEntropy_add_coherentInfo_le`).
* **Accumulation.** The coherent information never increases (data processing,
  `coherentInfo_idTensorMap_le`), so each of the `T` steps produces at least `2 p I_c(final)` of
  entropy; the total is at most `S(C) - S(R C) ≤ n log 2 - I_c(final)` at the end
  (`storage_bound`, with time-dependent rates `c t`).

The entropies are natural logarithms. The constant `2 p` is not sharp: the sharp entropy
contraction constant of qubit dephasing, `4 p (1 - p)`, is proved by Gao and Zhao
(arXiv:2608.19685, Corollary 3.7) and is not formalized here. Fidelity statements (that a high
fidelity of the stored qubit forces `I_c` close to `log 2`) need a continuity bound for the
entropy that is not formalized here either; the theorems are stated for the coherent information.

Placement: `stateEntropy_mixture_ge`, `condEntropy_le_idTensorMap_gen`,
`negMulLog_trace_le_stateEntropy` and `idTensorMap_singleKrausMap` are general facts that would
belong next to `EntropyFresh.condEntropy_mixture_ge` or in QICLean.

## Main definitions

* `DephasingStorage.schur`: Schur (entrywise) multipliers.
* `DephasingStorage.qdeph c`, `DephasingStorage.dephN c n`: dephasing of one qubit and of every
  qubit of an `n`-qubit register, with contraction factor `c = 1 - 2 p` (`qdeph_eq`).
* `DephasingStorage.storageState`: the closed system of Ben-Or, Gottesman and Hassidim, unitary
  steps alternating with dephasing layers, with an untouched reference.

## Main statements

* `DephasingStorage.isKrausCPTP_qdeph`, `DephasingStorage.isKrausCPTP_dephN`: these are channels.
* `DephasingStorage.gain_mono`: the dephasing gain obeys data processing.
* `DephasingStorage.entropy_dephN_ge`: entropy production of a dephasing layer.
* `DephasingStorage.stateEntropy_partialTraceLeft_le_dephN_zero`: `S(C) ≤ S(R C)` after complete
  dephasing of `C`.
* `DephasingStorage.stateEntropy_add_coherentInfo_le`: `S(Φ ρ) ≥ S(ρ) + 2 p I_c(R⟩C)_ρ`.
* `DephasingStorage.storage_bound`, `DephasingStorage.storage_bound_const`,
  `DephasingStorage.storage_time_bound`: the storage bound.
-/

open Matrix Finset
open scoped Matrix ComplexOrder Kronecker

namespace DephasingStorage

open EntropyFresh

/-! ### Schur multipliers -/

section Schur

variable {κ : Type*}

/-- The Schur (entrywise) multiplier by the weight matrix `w`. -/
noncomputable def schur (w : κ → κ → ℂ) : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun X := Matrix.of fun i j => w i j * X i j
  map_add' X Y := by ext i j; simp [mul_add]
  map_smul' c X := by ext i j; simp; ring

@[simp] theorem schur_apply (w : κ → κ → ℂ) (X : Matrix κ κ ℂ) (i j : κ) :
    schur w X i j = w i j * X i j := rfl

theorem schur_schur (w w' : κ → κ → ℂ) (X : Matrix κ κ ℂ) :
    schur w (schur w' X) = schur (fun i j => w i j * w' i j) X := by
  ext i j; simp [mul_assoc]

theorem schur_congr {w w' : κ → κ → ℂ} (h : ∀ i j, w i j = w' i j) (X : Matrix κ κ ℂ) :
    schur w X = schur w' X := by
  ext i j; simp [h]

theorem schur_submatrix {ι : Type*} (w : κ → κ → ℂ) (X : Matrix κ κ ℂ) (e : ι ≃ κ) :
    (schur w X).submatrix e e = schur (fun i j => w (e i) (e j)) (X.submatrix e e) := by
  ext i j; simp

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- A Schur multiplier on the second factor is the Schur multiplier with the lifted weight. -/
theorem idTensorMap_schur (w : β → β → ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    idTensorMap (schur w) X = schur (fun p q => w p.2 q.2) X := by
  ext ⟨a, b⟩ ⟨a', b'⟩; simp [idTensorMap_apply]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- A Schur multiplier on the first factor is the Schur multiplier with the lifted weight. -/
theorem tensorMapId_schur (w : α → α → ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    tensorMapId (schur w) X = schur (fun p q => w p.1 q.1) X := by
  ext ⟨a, b⟩ ⟨a', b'⟩; simp [tensorMapId_apply]

end Schur

/-! ### Dephasing of one qubit and of a register -/

section Dephasing

/-- The Schur weight of single-qubit dephasing with contraction factor `c`: the diagonal entries
are kept, the off-diagonal entries are multiplied by `c`. -/
noncomputable def coef (c : ℝ) (a b : Fin 2) : ℂ := if a = b then 1 else (c : ℂ)

/-- **Single-qubit dephasing** with contraction factor `c`: `X ↦ (1 - p) X + p Z X Z` for
`c = 1 - 2 p` (`qdeph_eq`). For `c = 0` it is the complete dephasing `X ↦ diag X`. -/
noncomputable def qdeph (c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  schur (coef c)

/-- The Pauli `Z`. -/
noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- `qdeph (1 - 2 p)` is the dephasing channel `ρ ↦ (1 - p) ρ + p Z ρ Z` of Gottesman's
Section 15.4.3 and of Ben-Or, Gottesman and Hassidim, eq. (6). -/
theorem qdeph_eq (p : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    qdeph (1 - 2 * p) X = ((1 - p : ℝ) : ℂ) • X + ((p : ℝ) : ℂ) • (pauliZ * X * pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qdeph, coef, pauliZ, Matrix.mul_apply, Matrix.diagonal] <;> ring

theorem isKrausCPTP_qdeph {c : ℝ} (hc0 : -1 ≤ c) (hc1 : c ≤ 1) : IsKrausCPTP (qdeph c) := by
  set a : ℂ := ((Real.sqrt ((1 + c) / 2) : ℝ) : ℂ)
  set b : ℂ := ((Real.sqrt ((1 - c) / 2) : ℝ) : ℂ)
  have ha' : (starRingEnd ℂ) a = a := Complex.conj_ofReal _
  have hb' : (starRingEnd ℂ) b = b := Complex.conj_ofReal _
  have ha : a ^ 2 = (1 + (c : ℂ)) / 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 + c) / 2)]
    push_cast; ring
  have hb : b ^ 2 = (1 - (c : ℂ)) / 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 - c) / 2)]
    push_cast; ring
  refine ⟨2, ![a • (1 : Matrix (Fin 2) (Fin 2) ℂ), b • pauliZ], ?_, ?_⟩
  · intro X
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qdeph, coef, pauliZ, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two,
        Matrix.smul_apply, conjTranspose_apply, ha', hb'] <;>
      ring_nf <;> simp only [ha, hb] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliZ, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two,
        Matrix.smul_apply, conjTranspose_apply, ha', hb'] <;>
      ring_nf <;> simp only [ha, hb] <;> ring

/-- The Schur weight of dephasing with contraction factor `c` on each of the `n` qubits of the
register `Fin (2 ^ n)` (sites peeled off by `EntropyFresh.regEquiv`): the entry `(x, y)` is
multiplied by `c ^ (number of sites where x and y differ)`. -/
noncomputable def wt (c : ℝ) : (n : ℕ) → Fin (2 ^ n) → Fin (2 ^ n) → ℂ
  | 0 => fun _ _ => 1
  | n + 1 => fun i j => coef c ((regEquiv 2 n).symm i).1 ((regEquiv 2 n).symm j).1 *
      wt c n ((regEquiv 2 n).symm i).2 ((regEquiv 2 n).symm j).2

/-- **Dephasing on every qubit of an `n`-qubit register**, with contraction factor `c`; for
`c = 1 - 2 p` it is `ρ ↦ (1 - p) ρ + p Z ρ Z` on each qubit, for `c = 0` the complete dephasing
in the computational basis. -/
noncomputable def dephN (c : ℝ) (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  schur (wt c n)

theorem wt_succ_regEquiv (c : ℝ) (n : ℕ) (a b : Fin 2) (x y : Fin (2 ^ n)) :
    wt c (n + 1) (regEquiv 2 n (a, x)) (regEquiv 2 n (b, y)) = coef c a b * wt c n x y := by
  simp [wt]

/-- The recursive structure of `dephN`: the first qubit, then the remaining `n`. -/
theorem dephN_succ (c : ℝ) (n : ℕ) :
    dephN c (n + 1) = equivReindexMap (regEquiv 2 n) ∘ₗ
      (idTensorMapLM (dephN c n) ∘ₗ tensorMapIdLM (qdeph c)) ∘ₗ
        equivReindexMap (regEquiv 2 n).symm := by
  apply LinearMap.ext; intro X
  ext i j
  obtain ⟨⟨a, x⟩, rfl⟩ := (regEquiv 2 n).surjective i
  obtain ⟨⟨b, y⟩, rfl⟩ := (regEquiv 2 n).surjective j
  simp [dephN, equivReindexMap, idTensorMapLM_apply,
    tensorMapIdLM_apply, idTensorMap_apply, tensorMapId_apply, qdeph, wt_succ_regEquiv]
  ring

theorem isKrausCPTP_dephN {c : ℝ} (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    ∀ n, IsKrausCPTP (dephN c n)
  | 0 => by
    have : dephN c 0 = LinearMap.id := by
      apply LinearMap.ext; intro X; ext i j; simp [dephN, wt]
    rw [this]; exact isKrausCPTP_id
  | n + 1 => by
    rw [dephN_succ]
    exact isKrausCPTP_comp
      (isKrausCPTP_comp (equivReindexMap_isKrausCPTP _)
        (isKrausCPTP_comp (tensorMapIdLM_isKrausCPTP (isKrausCPTP_qdeph hc0 hc1))
          (idTensorMapLM_isKrausCPTP (isKrausCPTP_dephN hc0 hc1 n))))
      (equivReindexMap_isKrausCPTP _)

theorem wt_self (c : ℝ) : ∀ (n : ℕ) (x : Fin (2 ^ n)), wt c n x x = 1
  | 0, _ => rfl
  | n + 1, x => by simp [wt, coef, wt_self c n]

theorem wt_zero (n : ℕ) (x y : Fin (2 ^ n)) : wt 0 n x y = if x = y then 1 else 0 := by
  induction n with
  | zero =>
    have : x = y := Fin.ext (by have := x.isLt; have := y.isLt; simp at *)
    simp [wt, this]
  | succ n ih =>
    obtain ⟨⟨a, u⟩, rfl⟩ := (regEquiv 2 n).surjective x
    obtain ⟨⟨b, v⟩, rfl⟩ := (regEquiv 2 n).surjective y
    rw [wt_succ_regEquiv, ih]
    simp only [coef, (regEquiv 2 n).apply_eq_iff_eq, Prod.mk.injEq]
    split_ifs <;> simp_all

/-- Complete dephasing absorbs partial dephasing: `E ∘ Φ_c = E`. -/
theorem wt_zero_mul (c : ℝ) (n : ℕ) (x y : Fin (2 ^ n)) : wt 0 n x y * wt c n x y = wt 0 n x y := by
  rw [wt_zero]; split_ifs with h
  · subst h; rw [wt_self, one_mul]
  · rw [zero_mul]

theorem coef_mix (c : ℝ) (a b : Fin 2) : coef c a b = (c : ℂ) * 1 + (1 - (c : ℂ)) * coef 0 a b := by
  simp only [coef]; split_ifs <;> push_cast <;> ring

theorem coef_zero_mul (c : ℝ) (a b : Fin 2) : coef 0 a b * coef c a b = coef 0 a b := by
  simp only [coef]; split_ifs <;> simp

end Dephasing

/-! ### Entropy inequalities on arbitrary finite index types -/

section General

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem posSemidef_submatrix_equiv {ι : Type*} {X : Matrix κ κ ℂ} (hX : X.PosSemidef) (e : ι ≃ κ) :
    (X.submatrix e e).PosSemidef := hX.submatrix e

/-- **Concavity of the von Neumann entropy**: `(1 - q) S(ρ) + q S(σ) ≤ S((1 - q) ρ + q σ)` for
states `ρ`, `σ` on any finite index type. Obtained from the concavity of the conditional entropy
(`EntropyFresh.condEntropy_mixture_ge`) with a trivial conditioning system. -/
theorem stateEntropy_mixture_ge {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {ρ σ : Matrix κ κ ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) :
    (1 - q) * stateEntropy ρ + q * stateEntropy σ ≤ stateEntropy ((1 - q) • ρ + q • σ) := by
  let e : κ × Unit ≃ κ := Equiv.prodPUnit κ
  have hmix : ((1 - q) • ρ + q • σ).PosSemidef :=
    (hρ.smul (by linarith)).add (hσ.smul hq0)
  have key : ∀ X : Matrix κ κ ℂ, X.PosSemidef → X.trace = 1 →
      condEntropy (X.submatrix e e) = stateEntropy X := by
    intro X hX hX1
    have hpt : partialTraceLeft (X.submatrix e e) = (1 : Matrix Unit Unit ℂ) := by
      ext u v
      have h1 : ∑ k : κ, X k k = 1 := hX1
      simp only [partialTraceLeft_apply, submatrix_apply, Matrix.one_apply]
      simpa [e] using h1
    have h1 : (1 : Matrix Unit Unit ℂ) = vecMulVec (fun _ => (1 : ℂ)) (star fun _ => (1 : ℂ)) := by
      ext u v; simp [vecMulVec]
    have h0 : stateEntropy (1 : Matrix Unit Unit ℂ) = 0 := by
      rw [h1]; exact stateEntropy_vecMulVec (by simp [dotProduct])
    rw [condEntropy, hpt, h0, sub_zero, stateEntropy_submatrix_equiv e hX.isHermitian]
  have h := condEntropy_mixture_ge hq0 hq1 (hρ.submatrix e) (hσ.submatrix e)
    (by rw [Matrix.trace_submatrix_equiv, hρ1]) (by rw [Matrix.trace_submatrix_equiv, hσ1])
  have hsub : (1 - q) • ρ.submatrix e e + q • σ.submatrix e e =
      ((1 - q) • ρ + q • σ).submatrix e e := by ext i j; simp
  rw [hsub, key _ hρ hρ1, key _ hσ hσ1, key _ hmix (by
    rw [trace_add, trace_smul, trace_smul, hρ1, hσ1]; simp)] at h
  exact h

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **Data processing for the conditional entropy on arbitrary finite index types**: a channel `T`
on the conditioning system `B` cannot decrease `S(A|B)`. This is
`EntropyFresh.condEntropy_le_idTensorMap` transported along `α ≃ Fin a`, `β ≃ Fin b`. -/
theorem condEntropy_le_idTensorMap_gen {T : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ}
    (hT : IsKrausCPTP T) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) : condEntropy ρ ≤ condEntropy (idTensorMap T ρ) := by
  let eα := Fintype.equivFin α
  let eβ := Fintype.equivFin β
  let e : Fin (Fintype.card α) × Fin (Fintype.card β) ≃ α × β := eα.symm.prodCongr eβ.symm
  let T' : Matrix (Fin (Fintype.card β)) (Fin (Fintype.card β)) ℂ →ₗ[ℂ]
      Matrix (Fin (Fintype.card β)) (Fin (Fintype.card β)) ℂ :=
    equivReindexMap eβ ∘ₗ T ∘ₗ equivReindexMap eβ.symm
  have hT' : IsKrausCPTP T' :=
    isKrausCPTP_comp (isKrausCPTP_comp (equivReindexMap_isKrausCPTP _) hT)
      (equivReindexMap_isKrausCPTP _)
  have hcond : ∀ X : Matrix (α × β) (α × β) ℂ, X.IsHermitian →
      condEntropy (X.submatrix e e) = condEntropy X := by
    intro X hX
    have hpt : partialTraceLeft (X.submatrix e e) =
        (partialTraceLeft X).submatrix eβ.symm eβ.symm := by
      ext i j
      simp only [partialTraceLeft_apply, submatrix_apply, e, Equiv.prodCongr_apply, Prod.map]
      exact (Equiv.sum_comp eα.symm (fun a => X (a, eβ.symm i) (a, eβ.symm j)))
    rw [condEntropy, condEntropy, hpt, stateEntropy_submatrix_equiv _ hX,
      stateEntropy_submatrix_equiv _ (partialTraceLeft_isHermitian hX)]
  have hmap : idTensorMap T' (ρ.submatrix e e) = (idTensorMap T ρ).submatrix e e := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have hblock : (bipartiteBlock (ρ.submatrix e e) i₁ j₁).submatrix eβ.symm.symm eβ.symm.symm =
        bipartiteBlock ρ (eα.symm i₁) (eα.symm j₁) := by
      ext x y; simp [e]
    simp only [idTensorMap_apply, T', LinearMap.comp_apply, equivReindexMap,
      LinearEquiv.coe_toLinearMap, Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]
    rw [hblock]
    rfl
  have h := condEntropy_le_idTensorMap hT' (hρ.submatrix e)
    (by rw [Matrix.trace_submatrix_equiv, hρ1])
  have hpos : (idTensorMap T ρ).PosSemidef :=
    (idTensorMapLM_isKrausCPTP (δ := α) hT).map_posSemidef hρ
  rw [hmap, hcond _ hρ.isHermitian, hcond _ hpos.isHermitian] at h
  exact h

end General

/-! ### Dephasing gains do not increase under channels on the other systems -/

section Gain

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The isometry that copies the computational basis of the first qubit into a new qubit `F`
(the Stinespring isometry of complete dephasing): `|a, b⟩ ↦ |a⟩_F |a, b⟩`. -/
def copyV (β : Type*) [DecidableEq β] : Matrix (Fin 2 × (Fin 2 × β)) (Fin 2 × β) ℂ :=
  fun p q => if p.1 = p.2.1 ∧ p.2 = q then 1 else 0

theorem copyV_isometry : (copyV β)ᴴ * copyV β = 1 := by
  ext q q'
  simp only [Matrix.mul_apply, conjTranspose_apply, copyV, Matrix.one_apply]
  rw [Fintype.sum_eq_single (q.1, q)]
  · by_cases h : q = q' <;> simp [h]
  · rintro ⟨f, r⟩ hp
    by_cases h1 : f = r.1
    · by_cases h2 : r = q
      · subst h1 h2; exact absurd rfl hp
      · simp [h2]
    · simp [h1]

theorem copyV_conj_apply (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ)
    (p p' : Fin 2 × (Fin 2 × β)) :
    (copyV β * X * (copyV β)ᴴ) p p' = if p.1 = p.2.1 ∧ p'.1 = p'.2.1 then X p.2 p'.2 else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, copyV]
  rw [Finset.sum_eq_single p'.2]
  · rw [Finset.sum_eq_single p.2]
    · by_cases h1 : p.1 = p.2.1 <;> by_cases h2 : p'.1 = p'.2.1 <;> simp [h1, h2]
    · intro q _ hq; simp [Ne.symm hq]
    · simp
  · intro q _ hq; simp [Ne.symm hq]
  · simp

theorem partialTraceLeft_copyV (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    partialTraceLeft (copyV β * X * (copyV β)ᴴ) = tensorMapId (qdeph 0) X := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTraceLeft_apply, copyV_conj_apply, tensorMapId_apply, qdeph, schur_apply,
    bipartiteSlice_apply, coef]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = a' <;> simp [h]
  · intro f _ hf; simp [hf]
  · simp

theorem idTensorMap_copyV {T : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ}
    (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    idTensorMap (idTensorMapLM (δ := Fin 2) T) (copyV β * X * (copyV β)ᴴ) =
      copyV β * idTensorMap T X * (copyV β)ᴴ := by
  ext ⟨f, a, b⟩ ⟨f', a', b'⟩
  rw [copyV_conj_apply]
  simp only [idTensorMap_apply, idTensorMapLM_apply]
  by_cases h : f = a ∧ f' = a'
  · have hb : bipartiteBlock (bipartiteBlock (copyV β * X * (copyV β)ᴴ) f f') a a' =
        bipartiteBlock X a a' := by
      ext u v; simp [copyV_conj_apply, h]
    rw [hb, ite_eq_left h]
  · have hb : bipartiteBlock (bipartiteBlock (copyV β * X * (copyV β)ᴴ) f f') a a' = 0 := by
      ext u v; simp only [bipartiteBlock_apply, copyV_conj_apply]; simp [h]
    rw [hb, ite_eq_right h, map_zero]; rfl

theorem stateEntropy_copyV {X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hX : X.IsHermitian) :
    stateEntropy (copyV β * X * (copyV β)ᴴ) = stateEntropy X := by
  have h := vonNeumannEntropy_singleKraus_isometry (copyV β) copyV_isometry X hX
  rw [stateEntropy_eq hX, ← h, stateEntropy_eq (isHermitian_mul_mul_conjTranspose _ hX)]
  rfl

/-- **The dephasing gain of a qubit does not increase under a channel on the other systems.**
For a state `σ` of `Fin 2 ⊗ B` and a channel `T` on `B`, with `E₁` the complete dephasing of the
qubit: `S(E₁ T σ) - S(T σ) ≤ S(E₁ σ) - S(σ)`. Equivalently `D(σ ‖ E₁ σ)` (which equals
`S(E₁ σ) - S(σ)`) obeys data processing under `T`. Proof: with `V` the copy isometry,
`S(σ) - S(E₁ σ) = S(F | Q B)` for `V σ V†`, and a channel on the conditioning system `B` cannot
decrease a conditional entropy (`condEntropy_le_idTensorMap_gen`). -/
theorem gain_mono {T : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ} (hT : IsKrausCPTP T)
    {σ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    stateEntropy (tensorMapId (qdeph 0) (idTensorMap T σ)) - stateEntropy (idTensorMap T σ) ≤
      stateEntropy (tensorMapId (qdeph 0) σ) - stateEntropy σ := by
  have hT2 : IsKrausCPTP (idTensorMapLM (δ := Fin 2) T) := idTensorMapLM_isKrausCPTP hT
  have hω : (copyV β * σ * (copyV β)ᴴ).PosSemidef := hσ.mul_mul_conjTranspose_same _
  have hω1 : (copyV β * σ * (copyV β)ᴴ).trace = 1 := by
    rw [trace_mul_cycle, copyV_isometry, one_mul, hσ1]
  have hTσ : (idTensorMap T σ).IsHermitian :=
    ((idTensorMapLM_isKrausCPTP (δ := Fin 2) hT).map_posSemidef hσ).isHermitian
  have h := condEntropy_le_idTensorMap_gen hT2 hω hω1
  rw [idTensorMap_copyV] at h
  simp only [condEntropy, partialTraceLeft_copyV, stateEntropy_copyV hσ.isHermitian,
    stateEntropy_copyV hTσ] at h
  linarith

end Gain

/-! ### Entropy production of one layer of dephasing -/

section Production

/-- The register of `n + 1` qubits with a reference `γ`, written as the first qubit, the
reference and the remaining `n` qubits. -/
def splitEquiv (γ : Type*) (n : ℕ) : Fin 2 × (γ × Fin (2 ^ n)) ≃ γ × Fin (2 ^ (n + 1)) where
  toFun p := (p.2.1, regEquiv 2 n (p.1, p.2.2))
  invFun q := (((regEquiv 2 n).symm q.2).1, (q.1, ((regEquiv 2 n).symm q.2).2))
  left_inv p := by simp
  right_inv q := by simp

@[simp] theorem splitEquiv_apply (γ : Type*) (n : ℕ) (p : Fin 2 × (γ × Fin (2 ^ n))) :
    splitEquiv γ n p = (p.2.1, regEquiv 2 n (p.1, p.2.2)) := rfl

theorem idTensorMapLM_schur {α β : Type*} (w : β → β → ℂ) :
    idTensorMapLM (δ := α) (schur w) = schur (fun p q => w p.2 q.2) := by
  apply LinearMap.ext; intro X; exact idTensorMap_schur w X

theorem dephN_succ_submatrix {γ : Type*} (c : ℝ) (n : ℕ)
    (ρ : Matrix (γ × Fin (2 ^ (n + 1))) (γ × Fin (2 ^ (n + 1))) ℂ) :
    (idTensorMap (dephN c (n + 1)) ρ).submatrix (splitEquiv γ n) (splitEquiv γ n) =
      schur (fun p q => coef c p.1 q.1 * wt c n p.2.2 q.2.2)
        (ρ.submatrix (splitEquiv γ n) (splitEquiv γ n)) := by
  rw [dephN, idTensorMap_schur, schur_submatrix]
  refine schur_congr (fun p q => ?_) _
  rw [splitEquiv_apply, splitEquiv_apply]
  exact wt_succ_regEquiv c n p.1 q.1 p.2.2 q.2.2

variable {γ : Type} [Fintype γ] [DecidableEq γ]

theorem isKrausCPTP_idTensorMapLM_dephN {c : ℝ} (hc0 : -1 ≤ c) (hc1 : c ≤ 1) (n : ℕ)
    (δ : Type*) [Fintype δ] [DecidableEq δ] :
    IsKrausCPTP (idTensorMapLM (δ := δ) (dephN c n)) :=
  idTensorMapLM_isKrausCPTP (isKrausCPTP_dephN hc0 hc1 n)

/-- **Entropy production of a layer of dephasing** (the key inequality): for a state `ρ` of a
reference `γ` and `n` qubits, and dephasing of contraction factor `c ∈ [0, 1]` on every qubit
(that is `c = 1 - 2 p`),
`c S(ρ) + (1 - c) S(E ρ) ≤ S(Φ_c ρ)`, with `E` the complete dephasing of the `n` qubits.
Equivalently `S(Φ_c ρ) - S(ρ) ≥ (1 - c) (S(E ρ) - S(ρ)) = 2 p D(ρ ‖ E ρ)`.
Proof by induction over the qubits: concavity of the entropy for the first qubit
(`stateEntropy_mixture_ge`), the induction hypothesis for the others (with the first qubit added
to the reference), and `gain_mono` with `E ∘ Φ_c = E` on the others. -/
theorem entropy_dephN_ge {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ (n : ℕ) (γ : Type) [Fintype γ] [DecidableEq γ]
      (ρ : Matrix (γ × Fin (2 ^ n)) (γ × Fin (2 ^ n)) ℂ), ρ.PosSemidef → ρ.trace = 1 →
      c * stateEntropy ρ + (1 - c) * stateEntropy (idTensorMap (dephN 0 n) ρ) ≤
        stateEntropy (idTensorMap (dephN c n) ρ)
  | 0, γ, _, _, ρ, _, _ => by
    have h : ∀ c' : ℝ, idTensorMap (dephN c' 0) ρ = ρ := by
      intro c'; rw [dephN, idTensorMap_schur]; ext i j; simp [wt]
    rw [h, h]; linarith
  | n + 1, γ, _, _, ρ, hρ, hρ1 => by
    have hm1 : (-1 : ℝ) ≤ c := by linarith
    have hz0 : (-1 : ℝ) ≤ 0 := by norm_num
    have hz1 : (0 : ℝ) ≤ 1 := by norm_num
    set e := splitEquiv γ n
    set σ := ρ.submatrix e e with hσdef
    have hσ : σ.PosSemidef := hρ.submatrix e
    have hσ1 : σ.trace = 1 := by rw [hσdef, Matrix.trace_submatrix_equiv, hρ1]
    -- the maps on `Fin 2 × (γ × Fin (2 ^ n))`
    set Φr : Matrix (Fin 2 × (γ × Fin (2 ^ n))) (Fin 2 × (γ × Fin (2 ^ n))) ℂ →ₗ[ℂ] _ :=
      idTensorMapLM (δ := Fin 2) (idTensorMapLM (δ := γ) (dephN c n)) with hΦr
    set Er : Matrix (Fin 2 × (γ × Fin (2 ^ n))) (Fin 2 × (γ × Fin (2 ^ n))) ℂ →ₗ[ℂ] _ :=
      idTensorMapLM (δ := Fin 2) (idTensorMapLM (δ := γ) (dephN 0 n)) with hEr
    have hΦr_cptp : IsKrausCPTP Φr :=
      idTensorMapLM_isKrausCPTP (isKrausCPTP_idTensorMapLM_dephN hm1 hc1 n γ)
    have hEr_cptp : IsKrausCPTP (idTensorMapLM (δ := γ) (dephN 0 n)) :=
      isKrausCPTP_idTensorMapLM_dephN hz0 hz1 n γ
    have hE1_cptp : IsKrausCPTP (tensorMapIdLM (δ := γ × Fin (2 ^ n)) (qdeph 0)) :=
      tensorMapIdLM_isKrausCPTP (isKrausCPTP_qdeph hz0 hz1)
    have hΦr_apply : ∀ X, Φr X = schur (fun p q => wt c n p.2.2 q.2.2) X := by
      intro X
      rw [hΦr, dephN, idTensorMapLM_schur, idTensorMapLM_schur]
    have hEr_apply : ∀ X, Er X = schur (fun p q => wt 0 n p.2.2 q.2.2) X := by
      intro X
      rw [hEr, dephN, idTensorMapLM_schur, idTensorMapLM_schur]
    have hE1_apply : ∀ X : Matrix (Fin 2 × (γ × Fin (2 ^ n))) (Fin 2 × (γ × Fin (2 ^ n))) ℂ,
        tensorMapId (qdeph 0) X = schur (fun p q => coef 0 p.1 q.1) X := by
      intro X; rw [qdeph, tensorMapId_schur]
    set τ := Φr σ with hτdef
    have hτ : τ.PosSemidef := hΦr_cptp.map_posSemidef hσ
    have hτ1 : τ.trace = 1 := by rw [hτdef, hΦr_cptp.trace_map, hσ1]
    have hE1τ : (tensorMapId (qdeph 0) τ).PosSemidef :=
      hE1_cptp.map_posSemidef (X := τ) hτ
    have hE1τ1 : (tensorMapId (qdeph 0) τ).trace = 1 := by
      rw [← tensorMapIdLM_apply, hE1_cptp.trace_map, hτ1]
    -- (A) concavity for the first qubit
    have hmix : tensorMapId (qdeph c) τ =
        (1 - (1 - c)) • τ + (1 - c) • tensorMapId (qdeph 0) τ := by
      ext ⟨a, g, x⟩ ⟨b, g', y⟩
      simp only [tensorMapId_apply, qdeph, schur_apply, bipartiteSlice_apply, Matrix.add_apply,
        Matrix.smul_apply, coef, Complex.real_smul]
      split_ifs <;> push_cast <;> ring
    have hA := stateEntropy_mixture_ge (q := 1 - c) (by linarith) (by linarith) hτ hE1τ hτ1 hE1τ1
    rw [← hmix] at hA
    -- (B) the gain of the first qubit does not increase under `E` on the others
    have hB := gain_mono hEr_cptp hτ hτ1
    have hErτ : idTensorMap (idTensorMapLM (δ := γ) (dephN 0 n)) τ = Er σ := by
      change Er (Φr σ) = Er σ
      rw [hEr_apply, hEr_apply, hΦr_apply, schur_schur]
      exact schur_congr (fun p q => wt_zero_mul c n _ _) _
    rw [hErτ] at hB
    -- (C) the induction hypothesis for the remaining `n` qubits, the first qubit in the reference
    let a := Equiv.prodAssoc (Fin 2) γ (Fin (2 ^ n))
    have hσ' : (σ.submatrix a a).PosSemidef := hσ.submatrix a
    have hσ'1 : (σ.submatrix a a).trace = 1 := by rw [Matrix.trace_submatrix_equiv, hσ1]
    have hC := entropy_dephN_ge hc0 hc1 n (Fin 2 × γ) (σ.submatrix a a) hσ' hσ'1
    have hCc : ∀ c' : ℝ, idTensorMap (dephN c' n) (σ.submatrix a a) =
        (schur (fun p q => wt c' n p.2.2 q.2.2) σ).submatrix a a := by
      intro c'
      rw [dephN, idTensorMap_schur, schur_submatrix]
      rfl
    have hτH : (schur (fun p q => wt c n p.2.2 q.2.2) σ).IsHermitian := by
      rw [← hΦr_apply]; exact hτ.isHermitian
    have hErσ : (Er σ).PosSemidef := (idTensorMapLM_isKrausCPTP hEr_cptp).map_posSemidef hσ
    have hErH : (schur (fun p q => wt 0 n p.2.2 q.2.2) σ).IsHermitian := by
      rw [← hEr_apply]; exact hErσ.isHermitian
    rw [hCc, hCc, stateEntropy_submatrix_equiv a hσ.isHermitian,
      stateEntropy_submatrix_equiv a hτH, stateEntropy_submatrix_equiv a hErH,
      ← hΦr_apply, ← hEr_apply] at hC
    -- translate back to `ρ`
    have hfull : ∀ c' : ℝ, -1 ≤ c' → c' ≤ 1 → stateEntropy (idTensorMap (dephN c' (n + 1)) ρ) =
        stateEntropy (schur (fun p q => coef c' p.1 q.1 * wt c' n p.2.2 q.2.2) σ) := by
      intro c' h0 h1
      have hH : (idTensorMap (dephN c' (n + 1)) ρ).IsHermitian :=
        ((isKrausCPTP_idTensorMapLM_dephN h0 h1 (n + 1) γ).map_posSemidef hρ).isHermitian
      rw [← dephN_succ_submatrix, stateEntropy_submatrix_equiv _ hH]
    have hρσ : stateEntropy ρ = stateEntropy σ :=
      (stateEntropy_submatrix_equiv e hρ.isHermitian).symm
    have hΦ : schur (fun p q => coef c p.1 q.1 * wt c n p.2.2 q.2.2) σ =
        tensorMapId (qdeph c) τ := by
      rw [qdeph, tensorMapId_schur, hτdef, hΦr_apply, schur_schur]
    have hE : schur (fun p q => coef 0 p.1 q.1 * wt 0 n p.2.2 q.2.2) σ =
        tensorMapId (qdeph 0) (Er σ) := by
      rw [qdeph, tensorMapId_schur, hEr_apply, schur_schur]
    rw [hfull c hm1 hc1, hfull 0 hz0 hz1, hρσ, hΦ, hE]
    have hB' := mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ 1 - c)
    nlinarith [hA, hB', hC]

end Production

/-! ### Complete dephasing of the register and the coherent information -/

section Classical

theorem negMulLog_sum_le {ι : Type*} (t : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ t, 0 ≤ f i) :
    Real.negMulLog (∑ i ∈ t, f i) ≤ ∑ i ∈ t, Real.negMulLog (f i) := by
  rw [Real.negMulLog, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Real.negMulLog, neg_mul, neg_le_neg_iff]
  rcases eq_or_lt_of_le (hf i hi) with h | h
  · rw [← h]; simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h
      (Finset.single_le_sum hf hi)) (hf i hi)

/-- For a positive semidefinite `M`, `S(M) ≥ -tr M log tr M`. -/
theorem negMulLog_trace_le_stateEntropy {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℂ} (hM : M.PosSemidef) :
    Real.negMulLog M.trace.re ≤ stateEntropy M := by
  rw [stateEntropy_eq hM.isHermitian, hM.isHermitian.trace_eq_sum_eigenvalues]
  simp only [Complex.re_sum]
  exact negMulLog_sum_le _ _ fun i _ => hM.eigenvalues_nonneg i

/-- Complete dephasing of the first qubit is the average of the identity and conjugation by
`Z ⊗ 1`, written as a diagonal unitary. -/
noncomputable def zFirst (β : Type*) [DecidableEq β] : Matrix (Fin 2 × β) (Fin 2 × β) ℂ :=
  Matrix.diagonal fun p => if p.1 = 0 then 1 else -1

theorem zFirst_unitary {β : Type*} [Fintype β] [DecidableEq β] :
    (zFirst β)ᴴ * zFirst β = 1 := by
  rw [zFirst, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext p; by_cases h : p.1 = 0 <;> simp [h]

theorem tensorMapId_qdeph_zero_eq {β : Type*} [Fintype β] [DecidableEq β]
    (X : Matrix (Fin 2 × β) (Fin 2 × β) ℂ) :
    tensorMapId (qdeph 0) X =
      (1 - (1 / 2 : ℝ)) • X + (1 / 2 : ℝ) • (zFirst β * X * (zFirst β)ᴴ) := by
  rw [zFirst, diagonal_conjTranspose]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [tensorMapId_apply, qdeph, schur_apply, bipartiteSlice_apply, coef, Matrix.add_apply,
    Matrix.smul_apply, Pi.star_apply, diagonal_mul, mul_diagonal]
  fin_cases a <;> fin_cases a' <;> simp <;> ring

/-- **Complete dephasing of one qubit does not lower the entropy**: `S(τ) ≤ S(E₁ τ)`. -/
theorem stateEntropy_le_tensorMapId_qdeph_zero {β : Type*} [Fintype β] [DecidableEq β]
    {τ : Matrix (Fin 2 × β) (Fin 2 × β) ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) :
    stateEntropy τ ≤ stateEntropy (tensorMapId (qdeph 0) τ) := by
  have hU := zFirst_unitary (β := β)
  have hz : (zFirst β * τ * (zFirst β)ᴴ).PosSemidef := hτ.mul_mul_conjTranspose_same _
  have hz1 : (zFirst β * τ * (zFirst β)ᴴ).trace = 1 := by
    rw [trace_mul_cycle, hU, one_mul, hτ1]
  have h := stateEntropy_mixture_ge (q := 1 / 2) (by norm_num) (by norm_num) hτ hz hτ1 hz1
  rw [stateEntropy_unitary_conj hU hτ.isHermitian, ← tensorMapId_qdeph_zero_eq] at h
  linarith

/-- **Complete dephasing of all `n` qubits does not lower the entropy**, with any reference `γ`:
`S(ρ) ≤ S(E ρ)`. -/
theorem stateEntropy_le_dephN_zero :
    ∀ (n : ℕ) (γ : Type) [Fintype γ] [DecidableEq γ]
      (ρ : Matrix (γ × Fin (2 ^ n)) (γ × Fin (2 ^ n)) ℂ), ρ.PosSemidef → ρ.trace = 1 →
      stateEntropy ρ ≤ stateEntropy (idTensorMap (dephN 0 n) ρ)
  | 0, γ, _, _, ρ, _, _ => by
    have h : idTensorMap (dephN 0 0) ρ = ρ := by
      rw [dephN, idTensorMap_schur]; ext i j; simp [wt]
    rw [h]
  | n + 1, γ, _, _, ρ, hρ, hρ1 => by
    have hz0 : (-1 : ℝ) ≤ 0 := by norm_num
    have hz1 : (0 : ℝ) ≤ 1 := by norm_num
    set e := splitEquiv γ n
    set σ := ρ.submatrix e e with hσdef
    have hσ : σ.PosSemidef := hρ.submatrix e
    have hσ1 : σ.trace = 1 := by rw [hσdef, Matrix.trace_submatrix_equiv, hρ1]
    set Er : Matrix (Fin 2 × (γ × Fin (2 ^ n))) (Fin 2 × (γ × Fin (2 ^ n))) ℂ →ₗ[ℂ] _ :=
      idTensorMapLM (δ := Fin 2) (idTensorMapLM (δ := γ) (dephN 0 n)) with hEr
    have hEr_cptp : IsKrausCPTP Er :=
      idTensorMapLM_isKrausCPTP (isKrausCPTP_idTensorMapLM_dephN hz0 hz1 n γ)
    have hEr_apply : ∀ X, Er X = schur (fun p q => wt 0 n p.2.2 q.2.2) X := by
      intro X
      rw [hEr, dephN, idTensorMapLM_schur, idTensorMapLM_schur]
    have hτ : (Er σ).PosSemidef := hEr_cptp.map_posSemidef hσ
    have hτ1 : (Er σ).trace = 1 := by rw [hEr_cptp.trace_map, hσ1]
    have hA := stateEntropy_le_tensorMapId_qdeph_zero hτ hτ1
    let a := Equiv.prodAssoc (Fin 2) γ (Fin (2 ^ n))
    have hC := stateEntropy_le_dephN_zero n (Fin 2 × γ) (σ.submatrix a a) (hσ.submatrix a)
      (by rw [Matrix.trace_submatrix_equiv, hσ1])
    have hCc : idTensorMap (dephN 0 n) (σ.submatrix a a) =
        (schur (fun p q => wt 0 n p.2.2 q.2.2) σ).submatrix a a := by
      rw [dephN, idTensorMap_schur, schur_submatrix]
      rfl
    have hErH : (schur (fun p q => wt 0 n p.2.2 q.2.2) σ).IsHermitian := by
      rw [← hEr_apply]; exact hτ.isHermitian
    rw [hCc, stateEntropy_submatrix_equiv a hσ.isHermitian,
      stateEntropy_submatrix_equiv a hErH, ← hEr_apply] at hC
    have hH : (idTensorMap (dephN 0 (n + 1)) ρ).IsHermitian :=
      ((isKrausCPTP_idTensorMapLM_dephN hz0 hz1 (n + 1) γ).map_posSemidef hρ).isHermitian
    have hfull : stateEntropy (idTensorMap (dephN 0 (n + 1)) ρ) =
        stateEntropy (tensorMapId (qdeph 0) (Er σ)) := by
      rw [← stateEntropy_submatrix_equiv e hH, dephN_succ_submatrix, qdeph, tensorMapId_schur,
        hEr_apply, schur_schur]
    rw [hfull, ← stateEntropy_submatrix_equiv e hρ.isHermitian]
    exact hC.trans hA

/-- **A state that is classical on `C` has `S(RC) ≥ S(C)`, and dephasing `C` cannot lower `S(C)`**:
for every state `ρ` of `R ⊗ C`, with `C` a register of `n` qubits and `E` its complete dephasing,
`S(C)_ρ ≤ S(R C)_{E ρ}`. Consequently `S(E ρ) - S(ρ) ≥ S(C)_ρ - S(R C)_ρ = I_c(R⟩C)_ρ`
(`coherentInfo_le_dephasingGain`). -/
theorem stateEntropy_partialTraceLeft_le_dephN_zero {γ : Type} [Fintype γ] [DecidableEq γ]
    {n : ℕ} {ρ : Matrix (γ × Fin (2 ^ n)) (γ × Fin (2 ^ n)) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) :
    stateEntropy (partialTraceLeft ρ) ≤ stateEntropy (idTensorMap (dephN 0 n) ρ) := by
  have hz0 : (-1 : ℝ) ≤ 0 := by norm_num
  have hz1 : (0 : ℝ) ≤ 1 := by norm_num
  set σ := partialTraceLeft ρ with hσdef
  have hσ : σ.PosSemidef := hρ.partialTraceLeft
  have hσ1 : σ.trace = 1 := by rw [hσdef, trace_partialTraceLeft, hρ1]
  -- (i) dephasing `C` does not lower `S(C)`
  let u : Unit × Fin (2 ^ n) ≃ Fin (2 ^ n) := Equiv.punitProd _
  have hi := stateEntropy_le_dephN_zero n Unit (σ.submatrix u u) (hσ.submatrix u)
    (by rw [Matrix.trace_submatrix_equiv, hσ1])
  -- (ii) the dephased `C` is diagonal
  have hdiagσ : idTensorMap (dephN 0 n) (σ.submatrix u u) =
      (Matrix.diagonal fun x => ((σ x x).re : ℂ)).submatrix u u := by
    rw [dephN, idTensorMap_schur]
    ext ⟨_, x⟩ ⟨_, y⟩
    simp only [schur_apply, wt_zero, submatrix_apply, diagonal_apply, u, Equiv.punitProd_apply]
    split_ifs with h
    · subst h
      have him : (σ x x).im = 0 := Complex.conj_eq_iff_im.mp (hσ.isHermitian.apply x x)
      simp [Complex.ext_iff, him]
    · simp
  have hdH : (Matrix.diagonal fun x => ((σ x x).re : ℂ)).IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro x; exact Complex.conj_ofReal _
  rw [hdiagσ, stateEntropy_submatrix_equiv u hdH, stateEntropy_submatrix_equiv u hσ.isHermitian,
    stateEntropy_eq hdH, vonNeumannEntropy_diagonal] at hi
  -- (iii) the dephased state is block diagonal over the classical register
  let M : Fin (2 ^ n) → Matrix γ γ ℂ := fun x => ρ.submatrix (fun r => (r, x)) (fun r => (r, x))
  have hMpsd : ∀ x, (M x).PosSemidef := fun x => hρ.submatrix _
  have hblock : idTensorMap (dephN 0 n) ρ = blockDiagonal M := by
    rw [dephN, idTensorMap_schur]
    ext ⟨r, x⟩ ⟨r', x'⟩
    simp only [schur_apply, wt_zero, blockDiagonal_apply, M, submatrix_apply]
    split_ifs with h
    · subst h; simp
    · simp
  have hBH : (blockDiagonal M).IsHermitian := by
    rw [← hblock]
    exact ((isKrausCPTP_idTensorMapLM_dephN hz0 hz1 n γ).map_posSemidef hρ).isHermitian
  have hS : stateEntropy (idTensorMap (dephN 0 n) ρ) = ∑ x, stateEntropy (M x) := by
    rw [hblock, stateEntropy_eq hBH,
      vonNeumannEntropy_blockDiagonal M (fun x => (hMpsd x).isHermitian) hBH]
    exact Finset.sum_congr rfl fun x _ => (stateEntropy_eq (hMpsd x).isHermitian).symm
  have hdiag : ∀ x, (σ x x).re = (M x).trace.re := by
    intro x; simp [hσdef, partialTraceLeft_apply, M, Matrix.trace]
  rw [hS]
  refine hi.trans (Finset.sum_le_sum fun x _ => ?_)
  rw [hdiag]
  exact negMulLog_trace_le_stateEntropy (hMpsd x)

end Classical

/-! ### The storage bound -/

section Storage

/-- **Entropy production of one layer of dephasing, against the coherent information**: for a
state `ρ` of a reference `γ` and `n` qubits and dephasing `ρ ↦ (1 - p) ρ + p Z ρ Z` on every
qubit, written with `c = 1 - 2 p ∈ [0, 1]`,
`S(Φ ρ) ≥ S(ρ) + (1 - c) I_c(R⟩C)_ρ = S(ρ) + 2 p I_c(R⟩C)_ρ`. -/
theorem stateEntropy_add_coherentInfo_le {γ : Type} [Fintype γ] [DecidableEq γ] {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {n : ℕ} {ρ : Matrix (γ × Fin (2 ^ n)) (γ × Fin (2 ^ n)) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    stateEntropy ρ + (1 - c) * coherentInfo ρ ≤ stateEntropy (idTensorMap (dephN c n) ρ) := by
  have h1 := entropy_dephN_ge hc0 hc1 n γ ρ hρ hρ1
  have h2 := stateEntropy_partialTraceLeft_le_dephN_zero hρ hρ1
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - c)
  rw [coherentInfo]
  nlinarith

variable {α β δ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype δ]
  [DecidableEq δ]

omit [DecidableEq α] [DecidableEq β] in
/-- A unitary (or isometric) conjugation of the second factor is conjugation by `1 ⊗ U`. -/
theorem idTensorMap_singleKrausMap (U : Matrix β α ℂ) (ρ : Matrix (δ × α) (δ × α) ℂ) :
    idTensorMap (singleKrausMap U) ρ =
      ((1 : Matrix δ δ ℂ) ⊗ₖ U) * ρ * ((1 : Matrix δ δ ℂ) ⊗ₖ U)ᴴ := by
  ext ⟨a, k⟩ ⟨b, l⟩
  simp only [idTensorMap_apply, singleKrausMap_apply, Matrix.mul_apply,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.kroneckerMap_apply,
    Matrix.one_apply, bipartiteBlock_apply]
  simp_rw [Fintype.sum_prod_type]
  simp

omit [DecidableEq β] in
theorem stateEntropy_idTensorMap_unitary {U : Matrix α α ℂ} (hU : Uᴴ * U = 1)
    {ρ : Matrix (δ × α) (δ × α) ℂ} (hρ : ρ.IsHermitian) :
    stateEntropy (idTensorMap (singleKrausMap U) ρ) = stateEntropy ρ := by
  rw [idTensorMap_singleKrausMap]
  apply stateEntropy_unitary_conj _ hρ
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    one_mul, hU, Matrix.one_kronecker_one]

/-- **Coherent information cannot increase under a channel on `C`** (the data processing
inequality, from `channelCoherentInfo_le_coherentInfo`). -/
theorem coherentInfo_idTensorMap_le {r dL dQ : ℕ}
    {T : Matrix (Fin dL) (Fin dL) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ} (hT : IsKrausCPTP T)
    {ρ : Matrix (Fin r × Fin dL) (Fin r × Fin dL) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    coherentInfo (idTensorMap T ρ) ≤ coherentInfo ρ := by
  rw [← channelCoherentInfo_eq_coherentInfo]
  exact channelCoherentInfo_le_coherentInfo hT hρ hρ1

/-- The state after `t` steps of the storage protocol of Ben-Or, Gottesman and Hassidim
(Section 2): at step `t` an arbitrary unitary `U t` acts on the `n` qubits, then every qubit is
dephased with contraction factor `c t` (`c t = 1 - 2 p` for dephasing probability `p`). The
reference `Fin r` is never touched. -/
noncomputable def storageState {r n : ℕ} (c : ℕ → ℝ)
    (U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ) :
    ℕ → Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ
  | 0 => ρ₀
  | t + 1 =>
    idTensorMap (dephN (c t) n) (idTensorMap (singleKrausMap (U t)) (storageState c U ρ₀ t))

variable {r n : ℕ} {c : ℕ → ℝ} {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
  {ρ₀ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ}

theorem isKrausCPTP_unitary {U : Matrix α α ℂ} (hU : Uᴴ * U = 1) :
    IsKrausCPTP (singleKrausMap U) :=
  isKrausCPTP_of_singleKraus U (fun _ => rfl) hU

theorem storageState_state (hc0 : ∀ t, 0 ≤ c t) (hc1 : ∀ t, c t ≤ 1)
    (hU : ∀ t, (U t)ᴴ * U t = 1) (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) :
    ∀ t, (storageState c U ρ₀ t).PosSemidef ∧ (storageState c U ρ₀ t).trace = 1
  | 0 => ⟨hρ₀, hρ₀1⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := storageState_state hc0 hc1 hU hρ₀ hρ₀1 t
    have hD := isKrausCPTP_idTensorMapLM_dephN (by linarith [hc0 t]) (hc1 t) n (Fin r)
    have hV := idTensorMapLM_isKrausCPTP (δ := Fin r) (isKrausCPTP_unitary (hU t))
    exact ⟨hD.map_posSemidef (hV.map_posSemidef h1), by
      change (idTensorMapLM (dephN (c t) n) (idTensorMapLM (singleKrausMap (U t)) _)).trace = 1
      rw [hD.trace_map, hV.trace_map, h2]⟩

section Steps

variable (hc0 : ∀ t, 0 ≤ c t) (hc1 : ∀ t, c t ≤ 1) (hU : ∀ t, (U t)ᴴ * U t = 1)
  (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
include hc0 hc1 hU hρ₀ hρ₀1

theorem storageMid_state (t : ℕ) :
    (idTensorMap (singleKrausMap (U t)) (storageState c U ρ₀ t)).PosSemidef ∧
      (idTensorMap (singleKrausMap (U t)) (storageState c U ρ₀ t)).trace = 1 := by
  obtain ⟨h1, h2⟩ := storageState_state hc0 hc1 hU hρ₀ hρ₀1 t
  have hV := idTensorMapLM_isKrausCPTP (δ := Fin r) (isKrausCPTP_unitary (hU t))
  exact ⟨hV.map_posSemidef h1, by
    change (idTensorMapLM (singleKrausMap (U t)) _).trace = 1
    rw [hV.trace_map, h2]⟩

theorem coherentInfo_storageState_le_mid (t : ℕ) :
    ∀ s, coherentInfo (storageState c U ρ₀ (t + 1 + s)) ≤
      coherentInfo (idTensorMap (singleKrausMap (U t)) (storageState c U ρ₀ t)) := by
  intro s
  induction s with
  | zero =>
    obtain ⟨h1, h2⟩ := storageMid_state hc0 hc1 hU hρ₀ hρ₀1 t
    exact coherentInfo_idTensorMap_le (isKrausCPTP_dephN (by linarith [hc0 t]) (hc1 t) n) h1 h2
  | succ s ih =>
    obtain ⟨h1, h2⟩ := storageMid_state hc0 hc1 hU hρ₀ hρ₀1 (t + 1 + s)
    obtain ⟨g1, g2⟩ := storageState_state hc0 hc1 hU hρ₀ hρ₀1 (t + 1 + s)
    have a1 := coherentInfo_idTensorMap_le
      (isKrausCPTP_dephN (by linarith [hc0 (t + 1 + s)]) (hc1 (t + 1 + s)) n) h1 h2
    have a2 := coherentInfo_idTensorMap_le (isKrausCPTP_unitary (hU (t + 1 + s))) g1 g2
    have heq : t + 1 + (s + 1) = (t + 1 + s) + 1 := by ring
    rw [heq]
    exact a1.trans (a2.trans ih)

theorem stateEntropy_storageState_ge (T : ℕ) :
    stateEntropy ρ₀ + ∑ t ∈ Finset.range T, (1 - c t) *
        coherentInfo (idTensorMap (singleKrausMap (U t)) (storageState c U ρ₀ t)) ≤
      stateEntropy (storageState c U ρ₀ T) := by
  induction T with
  | zero => simp [storageState]
  | succ T ih =>
    obtain ⟨h1, h2⟩ := storageMid_state hc0 hc1 hU hρ₀ hρ₀1 T
    obtain ⟨g1, _⟩ := storageState_state hc0 hc1 hU hρ₀ hρ₀1 T
    have a := stateEntropy_add_coherentInfo_le (hc0 T) (hc1 T) h1 h2
    rw [stateEntropy_idTensorMap_unitary (hU T) g1.isHermitian] at a
    rw [Finset.sum_range_succ]
    change _ ≤ stateEntropy (idTensorMap (dephN (c T) n)
      (idTensorMap (singleKrausMap (U T)) (storageState c U ρ₀ T)))
    linarith

end Steps

theorem stateEntropy_partialTraceLeft_le_log {r n : ℕ}
    {ρ : Matrix (Fin r × Fin (2 ^ n)) (Fin r × Fin (2 ^ n)) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) : stateEntropy (partialTraceLeft ρ) ≤ n * Real.log 2 := by
  have hC : (partialTraceLeft ρ).PosSemidef := hρ.partialTraceLeft
  have hC1 : (partialTraceLeft ρ).trace = 1 := by rw [trace_partialTraceLeft, hρ1]
  rw [stateEntropy_eq hC.isHermitian]
  have h := Entropy.vonNeumannEntropy_le_log_card hC hC1
  simpa [Fintype.card_fin, Real.log_pow] using h

/-- **Storage bound for dephasing without fresh qubits** (answers the question of Ben-Or,
Gottesman and Hassidim, *Quantum refrigerator*, arXiv:1301.1995, Section 7, whether their
`O(n³)` bound on the storage time of a qubit, Theorem 5.2, can be improved).

`n` qubits `C` and an untouched reference `Fin r` start in the state `ρ₀`. At each step `t` an
arbitrary unitary `U t` acts on `C`, then every qubit of `C` dephases with contraction factor
`c t ∈ [0, 1]` (`c t = 1 - 2 p` for `ρ ↦ (1 - p) ρ + p Z ρ Z`). After `T` steps any decoding
channel `Dec` from `C` to any system `Q` is applied. Then
`(1 + ∑_{t < T} (1 - c t)) · I_c(R⟩Q) ≤ n log 2 - S(ρ₀)`.
For constant `c = 1 - 2 p` this is `(1 + 2 p T) I_c ≤ n log 2`, so keeping a coherent information
`I_c ≥ κ > 0` forces `T ≤ (n log 2 / κ - 1) / (2 p) = O(n / p)`. -/
theorem storage_bound (hc0 : ∀ t, 0 ≤ c t) (hc1 : ∀ t, c t ≤ 1) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) {dQ : ℕ}
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ}
    (hDec : IsKrausCPTP Dec) :
    (1 + ∑ t ∈ Finset.range T, (1 - c t)) *
        coherentInfo (idTensorMap Dec (storageState c U ρ₀ T)) ≤
      n * Real.log 2 - stateEntropy ρ₀ := by
  obtain ⟨g1, g2⟩ := storageState_state hc0 hc1 hU hρ₀ hρ₀1 T
  set I := coherentInfo (storageState c U ρ₀ T) with hI
  have hdec : coherentInfo (idTensorMap Dec (storageState c U ρ₀ T)) ≤ I :=
    coherentInfo_idTensorMap_le hDec g1 g2
  have hS := stateEntropy_storageState_ge hc0 hc1 hU hρ₀ hρ₀1 T
  have hmid : ∀ t ∈ Finset.range T, (1 - c t) * I ≤ (1 - c t) *
      coherentInfo (idTensorMap (singleKrausMap (U t)) (storageState c U ρ₀ t)) := by
    intro t ht
    have htT : t + 1 + (T - t - 1) = T := by
      have := Finset.mem_range.mp ht; omega
    have h := coherentInfo_storageState_le_mid hc0 hc1 hU hρ₀ hρ₀1 t (T - t - 1)
    rw [htT] at h
    exact mul_le_mul_of_nonneg_left h (by linarith [hc1 t])
  have hsum := Finset.sum_le_sum hmid
  rw [← Finset.sum_mul] at hsum
  have hlog := stateEntropy_partialTraceLeft_le_log g1 g2
  have hIdef : I = stateEntropy (partialTraceLeft (storageState c U ρ₀ T)) -
      stateEntropy (storageState c U ρ₀ T) := rfl
  have hpos : 0 ≤ 1 + ∑ t ∈ Finset.range T, (1 - c t) := by
    have : 0 ≤ ∑ t ∈ Finset.range T, (1 - c t) :=
      Finset.sum_nonneg fun t _ => by linarith [hc1 t]
    linarith
  calc (1 + ∑ t ∈ Finset.range T, (1 - c t)) *
        coherentInfo (idTensorMap Dec (storageState c U ρ₀ T))
      ≤ (1 + ∑ t ∈ Finset.range T, (1 - c t)) * I := mul_le_mul_of_nonneg_left hdec hpos
    _ ≤ n * Real.log 2 - stateEntropy ρ₀ := by nlinarith

/-- **Storage bound at constant dephasing probability**: with dephasing `ρ ↦ (1-p) ρ + p Z ρ Z`,
`0 ≤ p ≤ 1/2`, on every qubit after every unitary step, any decoding after `T` steps has
`(1 + 2 p T) I_c(R⟩Q) ≤ n log 2 - S(ρ₀) ≤ n log 2`. -/
theorem storage_bound_const {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hU : ∀ t, (U t)ᴴ * U t = 1) (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) {dQ : ℕ}
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ}
    (hDec : IsKrausCPTP Dec) :
    (1 + 2 * p * T) * coherentInfo (idTensorMap Dec (storageState (fun _ => 1 - 2 * p) U ρ₀ T))
      ≤ n * Real.log 2 - stateEntropy ρ₀ := by
  have h := storage_bound (c := fun _ => 1 - 2 * p) (fun _ => by linarith) (fun _ => by linarith)
    hU hρ₀ hρ₀1 T hDec
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  convert h using 2
  ring

/-- **Storage time is `O(n / p)`**: if after `T` steps of dephasing with probability `p > 0`
some decoding keeps a coherent information `I_c(R⟩Q) ≥ κ > 0` (for one stored qubit, `κ` close
to `log 2` when the stored state has high fidelity), then `2 p T ≤ n log 2 / κ - 1`. -/
theorem storage_time_bound {p κ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hκ : 0 < κ)
    (hU : ∀ t, (U t)ᴴ * U t = 1) (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) {dQ : ℕ}
    {Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ}
    (hDec : IsKrausCPTP Dec)
    (hI : κ ≤ coherentInfo (idTensorMap Dec (storageState (fun _ => 1 - 2 * p) U ρ₀ T))) :
    2 * p * T ≤ n * Real.log 2 / κ - 1 := by
  have h := storage_bound_const hp0 hp1 hU hρ₀ hρ₀1 T hDec
  have hS : 0 ≤ stateEntropy ρ₀ := stateEntropy_nonneg hρ₀ hρ₀1
  have hT : 0 ≤ 2 * p * (T : ℝ) := by positivity
  rw [le_sub_iff_add_le, le_div_iff₀ hκ]
  nlinarith

end Storage

end DephasingStorage
