/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.FreshAncilla
import FTQCLean.Quantum.Code.CoherentInfo
import QICLean.Entropy.Conditional.ConditionalEntropy
import QICLean.Entropy.Relative.KleinInequality
import QICLean.Channel.KrausMap.LocalizedKrausCPTP

/-!
# Fresh ancillas: the entropy form of Theorem 15.4

Gottesman's Theorem 15.4: in a closed system of `n` qubits in which every time step is an
arbitrary unitary followed by depolarizing noise of probability `p` on every qubit, the state
becomes exponentially close to the maximally mixed state. `FTQCLean.FT.Assumptions.FreshAncilla`
proves this with the Hilbert-Schmidt norm. This file follows the book's own proof, which tracks
the von Neumann entropy (eqs. (15.5)-(15.11)), for sites of any dimension `d`.

* **The channel.** The depolarizing channel in replacement form is
  `X ↦ (1 - q) X + q tr (X) I / d` (`replaceMap`); it is a quantum channel for `0 ≤ q ≤ 1`, with
  Kraus operators `√(1 - q) I` and `√(q / d) |a⟩⟨b|` (`isKrausCPTP_replaceMap`). For qubits it is
  the channel `(1 - p) ρ + (p / 3) (X ρ X + Y ρ Y + Z ρ Z)` of eq. (1.20) with `q = 4 p / 3`
  (`map_depolarizingChannel_eq_replaceMap`), the decomposition used after eq. (15.10). On a
  register `Fin (d ^ n)` of `n` sites the channel `depolAll d q n` acts on every site: it is
  `replaceMap ⊗ depolAll (n - 1)` after splitting off the first site.

* **One site (eqs. (15.5)-(15.10)).** For a state of `A ⊗ B`, with `A` the first site,
  `S(AB) = S(A|B) + S(B)` (the chain rule (15.5) one site at a time). Depolarizing `A` and then
  applying a channel `T` to the remaining sites `B`:
  - a channel on the conditioning system cannot decrease the conditional entropy (eq. (15.7),
    `condEntropy_le_idTensorMap`); this is data processing for the mutual information, from
    strong subadditivity;
  - `(D ⊗ id) ρ = (1 - q) ρ + q (I/d ⊗ ρ_B)` (`tensorMapId_replaceMap`), the conditional entropy
    is concave (`condEntropy_mixture_ge`), and `S(I/d | B) = log d`
    (`condEntropy_siteMixed_kronecker`): eq. (15.9).
  Induction over the sites (`entropy_step`, `entropy_depolAll_ge`) gives
  `S(D^{⊗n} ρ) ≥ (1 - q) S(ρ) + q n log d`, which is eq. (15.10), i.e. eq. (15.11):
  `n log d - S(ρ') ≤ (1 - q) (n log d - S(ρ))` (`log_sub_entropy_depolAll_le`).

* **Theorem 15.4.** With a unitary at each step (which does not change the entropy), the
  entropy deficit decays as `n log d - S(ρ_t) ≤ (1 - q) ^ t (n log d - S(ρ₀))`
  (`log_sub_entropy_evolve_le`; for qubits in bits, `n - S(ρ_t) ≤ (1 - 4p/3) ^ t (n - S(ρ₀))`,
  `bits_sub_entropy_evolve_le`), and `S(ρ_t) → n log d` (`tendsto_entropy_evolve`). The deficit
  is the relative entropy to the maximally mixed state, `D(ρ ‖ I/D) = log D - S(ρ)`
  (`relEntropy_maxMixed`), so `D(ρ_t ‖ I/d^n) ≤ (1 - q) ^ t D(ρ₀ ‖ I/d^n)`
  (`relEntropy_maxMixed_evolve_le`); and "the only state with maximal entropy is the completely
  mixed state" is the equality case of Klein's inequality (`stateEntropy_eq_log_card_iff`).

The entropies are natural logarithms (QICLean's `vonNeumannEntropy`, through `stateEntropy`);
the book counts in bits, so its `n` is our `n log 2`. Quantum Pinsker, which would turn the
relative-entropy bound into a trace-distance bound, is not available in QICLean; the
Hilbert-Schmidt convergence is in `FTQCLean.FT.Assumptions.FreshAncilla`.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.4.2, Theorem 15.4 and its proof, eqs. (15.5)-(15.11); eq. (1.20) for the depolarizing
channel.

## Main definitions

* `EntropyFresh.replaceMap d q`: the single-site depolarizing channel in replacement form.
* `EntropyFresh.regEquiv`, `EntropyFresh.depolAll d q n`: registers of `n` sites and the
  depolarizing channel on every site.
* `EntropyFresh.condEntropy`: `S(A|B) = S(AB) - S(B)`.
* `EntropyFresh.evolve`: the closed system of Theorem 15.4.
* `EntropyFresh.maxMixed`: the maximally mixed state.

## Main statements

* `EntropyFresh.isKrausCPTP_replaceMap`, `EntropyFresh.isKrausCPTP_depolAll`: these are channels.
* `EntropyFresh.map_depolarizingChannel_eq_replaceMap`: eq. (1.20) in replacement form.
* `EntropyFresh.condEntropy_le_idTensorMap`: eq. (15.7).
* `EntropyFresh.condEntropy_mixture_ge`: concavity of the conditional entropy (eq. (15.9)).
* `EntropyFresh.entropy_step`, `EntropyFresh.entropy_depolAll_ge`,
  `EntropyFresh.log_sub_entropy_depolAll_le`: eqs. (15.8)-(15.11).
* `EntropyFresh.log_sub_entropy_evolve_le`, `EntropyFresh.bits_sub_entropy_evolve_le`,
  `EntropyFresh.tendsto_entropy_evolve`: Theorem 15.4, entropy form.
* `EntropyFresh.relEntropy_maxMixed`, `EntropyFresh.relEntropy_maxMixed_evolve_le`,
  `EntropyFresh.stateEntropy_eq_log_card_iff`: the relative-entropy form and the uniqueness of
  the maximum.
-/

open Matrix Finset
open scoped Matrix ComplexOrder Kronecker

namespace EntropyFresh

/-! ### The depolarizing channel in replacement form -/

section Channel

variable (d : ℕ)

/-- The map `X ↦ tr (X) I`. -/
noncomputable def traceOneMap : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := X.trace • (1 : Matrix (Fin d) (Fin d) ℂ)
  map_add' X Y := by rw [trace_add, add_smul]
  map_smul' c X := by rw [trace_smul, smul_eq_mul, mul_smul]; rfl

theorem traceOneMap_apply (X : Matrix (Fin d) (Fin d) ℂ) : traceOneMap d X = X.trace • 1 := rfl

/-- The matrix units `|a⟩⟨b|` are Kraus operators of `X ↦ tr (X) I`. -/
theorem isKrausCP_traceOneMap : IsKrausCP (traceOneMap d) := by
  refine ⟨d * d, fun k => Matrix.single (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 1,
    fun X => ?_⟩
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, conjTranspose_single, star_one,
    single_mul_mul_single, one_mul, mul_one]
  have h : ∀ a : Fin d, ∑ b : Fin d, Matrix.single a a (X b b) = Matrix.single a a X.trace :=
    fun a => by
      ext i j
      simp only [Matrix.sum_apply, Matrix.single_apply]
      split_ifs <;> simp [trace]
  simp only [h, traceOneMap_apply]
  ext i j
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ite_false, mul_zero]
    refine (Finset.sum_eq_zero fun c _ => ite_eq_right_iff.mpr ?_).symm
    rintro ⟨rfl, rfl⟩
    exact absurd rfl hij

/-- **The depolarizing channel in replacement form**: `X ↦ (1 - q) X + q tr (X) I / d`. For
`d = 2` and `q = 4 p / 3` it is the depolarizing channel of eq. (1.20)
(`map_depolarizingChannel_eq_replaceMap`). -/
noncomputable def replaceMap (q : ℝ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  ((1 - q : ℝ) : ℂ) • LinearMap.id + ((q / d : ℝ) : ℂ) • traceOneMap d

theorem replaceMap_apply (q : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    replaceMap d q X = ((1 - q : ℝ) : ℂ) • X + ((q / d : ℝ) : ℂ) • (X.trace • 1) := rfl

variable {d}

theorem trace_replaceMap (hd : d ≠ 0) (q : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    (replaceMap d q X).trace = X.trace := by
  rw [replaceMap_apply, trace_add, trace_smul, trace_smul, trace_smul, trace_one,
    Fintype.card_fin]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  push_cast
  simp only [smul_eq_mul]
  field_simp
  ring

theorem isKrausCPTP_replaceMap (hd : d ≠ 0) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsKrausCPTP (replaceMap d q) := by
  refine isKrausCPTP_of_isKrausCP_trace_preserving ?_ (trace_replaceMap hd q)
  exact (isKrausCPTP_id.isKrausCP.nonneg_smul (by linarith)).add
    ((isKrausCP_traceOneMap d).nonneg_smul (div_nonneg hq0 (Nat.cast_nonneg d)))

/-- The replacement form of the depolarizing channel tensored with the identity:
`(D ⊗ id) X = (1 - q) X + (q / d) (I ⊗ tr_A X)`. -/
theorem tensorMapId_replaceMap {m : Type*} (q : ℝ)
    (X : Matrix (Fin d × m) (Fin d × m) ℂ) :
    tensorMapId (replaceMap d q) X =
      ((1 - q : ℝ) : ℂ) • X + ((q / d : ℝ) : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
        partialTraceLeft X) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [tensorMapId_apply, replaceMap_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, kroneckerMap_apply, partialTraceLeft_apply, trace, Matrix.diag, bipartiteSlice,
    Matrix.one_apply]
  split_ifs <;> ring

end Channel

/-! ### Partial traces of local maps -/

section LocalMaps

variable {a b : ℕ}

/-- A map on the second factor commutes with the partial trace over the first factor. -/
theorem partialTraceLeft_idTensorMap (T : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ)
    (X : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) :
    partialTraceLeft (idTensorMap T X) = T (partialTraceLeft X) := by
  have hsum : partialTraceLeft X = ∑ k, bipartiteBlock X k k := by
    ext i j
    simp [Matrix.sum_apply, bipartiteBlock_apply]
  rw [hsum, map_sum]
  ext i j
  simp [Matrix.sum_apply]

/-- A trace-preserving map on the second factor does not change the partial trace over it. -/
theorem partialTraceRight_idTensorMap {T : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
    (hT : ∀ Y, (T Y).trace = Y.trace) (X : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) :
    partialTraceRight (idTensorMap T X) = partialTraceRight X := by
  ext i j
  have h := hT (bipartiteBlock X i j)
  simp only [trace, Matrix.diag] at h
  simpa [bipartiteBlock_apply] using h

/-- A trace-preserving map on the first factor does not change the partial trace over it. -/
theorem partialTraceLeft_tensorMapId {T : Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin a) (Fin a) ℂ}
    (hT : ∀ Y, (T Y).trace = Y.trace) (X : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) :
    partialTraceLeft (tensorMapId T X) = partialTraceLeft X := by
  ext i j
  have h := hT (bipartiteSlice X i j)
  simp only [trace, Matrix.diag] at h
  simpa [bipartiteSlice] using h

end LocalMaps

/-! ### Conditional entropy: data processing and concavity -/

section Conditional

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The conditional entropy `S(A|B) = S(AB) - S(B)` of a state of `A ⊗ B` (`A` the first
factor). -/
noncomputable def condEntropy (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  stateEntropy ρ - stateEntropy (partialTraceLeft ρ)

theorem condEntropy_eq_conditionalEntropy {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.IsHermitian) :
    condEntropy ρ = Entropy.conditionalEntropy ρ hρ := by
  rw [condEntropy, Entropy.conditionalEntropy, stateEntropy_eq hρ,
    stateEntropy_eq (partialTraceLeft_isHermitian hρ)]

theorem ofReal_smul_eq {γ : Type*} (r : ℝ) (A : Matrix γ γ ℂ) : ((r : ℂ)) • A = r • A := by
  ext i j
  simp [Complex.real_smul]

/-- **Concavity of the conditional entropy** (used in eq. (15.9)):
`(1 - q) S(A|B)_ρ + q S(A|B)_σ ≤ S(A|B)_{(1 - q) ρ + q σ}` for states `ρ`, `σ` and
`0 ≤ q ≤ 1`. -/
theorem condEntropy_mixture_ge {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {ρ σ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) :
    (1 - q) * condEntropy ρ + q * condEntropy σ ≤ condEntropy ((1 - q) • ρ + q • σ) := by
  have h := (Entropy.conditionalEntropy_mixture_mem_Icc ![1 - q, q]
    (fun j => by fin_cases j <;> simp [hq0, hq1]) (by simp [Fin.sum_univ_two])
    ![ρ, σ] (fun j => by fin_cases j <;> simpa) (fun j => by fin_cases j <;> simpa)).1
  simp only [← condEntropy_eq_conditionalEntropy] at h
  have hsum : ∑ j, (![1 - q, q] : Fin 2 → ℝ) j • (![ρ, σ] : Fin 2 → Matrix _ _ ℂ) j =
      (1 - q) • ρ + q • σ := by
    simp [Fin.sum_univ_two]
  rw [hsum, Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith

end Conditional

section DataProcessing

variable {a b : ℕ}

/-- **Data processing for the conditional entropy** (eq. (15.7)): a channel `T` acting on the
conditioning system `B` cannot decrease `S(A|B)`. This is the data processing inequality for the
mutual information, `S(A|B) = S(A) - I(A : B)`, a consequence of strong subadditivity. -/
theorem condEntropy_le_idTensorMap {T : Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ}
    (hT : IsKrausCPTP T) {ρ : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) : condEntropy ρ ≤ condEntropy (idTensorMap T ρ) := by
  have hτ := hT.idTensorMap_posSemidef hρ
  have hI := hT.mutualInformation_idTensorMap_le ρ hρ hρ1
  have hR := partialTraceRight_idTensorMap (fun Y => hT.trace_map Y) ρ
  simp only [Entropy.mutualInformation, mutualInformation, Matrix.traceRight, Matrix.traceLeft]
    at hI
  rw [← stateEntropy_eq, ← stateEntropy_eq, ← stateEntropy_eq, ← stateEntropy_eq,
    ← stateEntropy_eq, ← stateEntropy_eq, hR] at hI
  unfold condEntropy
  linarith

end DataProcessing

/-! ### One site of depolarizing noise: eqs. (15.7)-(15.10) -/

section Step

variable {d m : ℕ} [NeZero d]

/-- The maximally mixed state `I / d` of one site. -/
noncomputable def siteMixed (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := ((d : ℂ))⁻¹ • 1

omit [NeZero d] in
theorem posSemidef_siteMixed : (siteMixed d).PosSemidef :=
  PosSemidef.one.smul (by
    have h : ((d : ℂ))⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h]
    exact Complex.zero_le_real.mpr (by positivity))

theorem trace_siteMixed : (siteMixed d).trace = 1 := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [siteMixed, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hd]

theorem stateEntropy_siteMixed : stateEntropy (siteMixed d) = Real.log d :=
  stateEntropy_maximallyMixed (d := d)

/-- The conditional entropy of `I / d ⊗ X` is `log d`: in eq. (15.9), `S(I/2 | i+1, …, n) = 1`
bit. -/
theorem condEntropy_siteMixed_kronecker {X : Matrix (Fin m) (Fin m) ℂ} (hX : X.PosSemidef)
    (hX1 : X.trace = 1) : condEntropy (siteMixed d ⊗ₖ X) = Real.log d := by
  have hk := vonNeumannEntropy_kronecker (posSemidef_siteMixed (d := d)) hX
    (trace_siteMixed (d := d)) hX1
  rw [← stateEntropy_eq, ← stateEntropy_eq, ← stateEntropy_eq, stateEntropy_siteMixed] at hk
  rw [condEntropy, hk, partialTraceLeft_kronecker, trace_siteMixed, one_smul]
  ring

/-- **One depolarized site** (eqs. (15.7)-(15.10) for the first site): if a channel `T` on the
remaining sites satisfies `(1 - q) S(X) + q c ≤ S(T X)` on states, then depolarizing the first
site (rate `q`) and applying `T` to the rest satisfies the same bound with `c + log d`. The proof
is the book's: `S(AB) = S(A|B) + S(B)` (chain rule (15.5)), the conditional entropy does not
decrease under `T` on `B` (eq. (15.7)), concavity in the decomposition
`D(ρ) = (1 - q) ρ + q (I/d ⊗ ρ_B)` (eq. (15.9)), and `S(I/d | B) = log d`. -/
theorem entropy_step {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {T : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ} (hT : IsKrausCPTP T) {c : ℝ}
    (hTent : ∀ X : Matrix (Fin m) (Fin m) ℂ, X.PosSemidef → X.trace = 1 →
      (1 - q) * stateEntropy X + q * c ≤ stateEntropy (T X))
    {ρ : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    (1 - q) * stateEntropy ρ + q * (Real.log d + c) ≤
      stateEntropy (idTensorMap T (tensorMapId (replaceMap d q) ρ)) := by
  have hd : d ≠ 0 := NeZero.ne d
  have hσ : (tensorMapId (replaceMap d q) ρ).PosSemidef :=
    (isKrausCPTP_replaceMap hd hq0 hq1).tensorMapId_posSemidef hρ
  have hσB : partialTraceLeft (tensorMapId (replaceMap d q) ρ) = partialTraceLeft ρ :=
    partialTraceLeft_tensorMapId (trace_replaceMap hd q) ρ
  have hσ1 : (tensorMapId (replaceMap d q) ρ).trace = 1 := by
    rw [← trace_partialTraceLeft, hσB, trace_partialTraceLeft, hρ1]
  have hρB : (partialTraceLeft ρ).PosSemidef := hρ.partialTraceLeft
  have hρB1 : (partialTraceLeft ρ).trace = 1 := by rw [trace_partialTraceLeft, hρ1]
  have hM : (siteMixed d ⊗ₖ partialTraceLeft ρ).PosSemidef := posSemidef_siteMixed.kronecker hρB
  have hM1 : (siteMixed d ⊗ₖ partialTraceLeft ρ).trace = 1 := by
    rw [trace_kronecker, trace_siteMixed, hρB1, one_mul]
  have hσeq : tensorMapId (replaceMap d q) ρ =
      (1 - q) • ρ + q • (siteMixed d ⊗ₖ partialTraceLeft ρ) := by
    rw [tensorMapId_replaceMap, ← ofReal_smul_eq, ← ofReal_smul_eq, siteMixed, smul_kronecker,
      smul_smul]
    congr 2
    push_cast
    ring
  have h1 := condEntropy_le_idTensorMap hT hσ hσ1
  have h2 := condEntropy_mixture_ge hq0 hq1 hρ hM hρ1 hM1
  rw [← hσeq] at h2
  have h3 := condEntropy_siteMixed_kronecker (d := d) hρB hρB1
  have h4 : partialTraceLeft (idTensorMap T (tensorMapId (replaceMap d q) ρ)) =
      T (partialTraceLeft ρ) := by
    rw [partialTraceLeft_idTensorMap, hσB]
  have h5 := hTent _ hρB hρB1
  rw [h3] at h2
  unfold condEntropy at h1 h2
  rw [h4, hσB] at h1
  rw [hσB] at h2
  nlinarith

end Step

/-! ### Depolarizing noise on every site of a register: Theorem 15.4 -/

section Register

variable {d : ℕ}

/-- The register of `n + 1` sites as its first site and the remaining `n` sites:
`Fin d × Fin (d ^ n) ≃ Fin (d ^ (n + 1))`. -/
def regEquiv (d n : ℕ) : Fin d × Fin (d ^ n) ≃ Fin (d ^ (n + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' d n).symm)

/-- The depolarizing channel (rate `q`, replacement form) on each of the `n` sites of the register
`Fin (d ^ n)`: the `n`-fold tensor power of `replaceMap d q`, defined by peeling off the first
site. -/
noncomputable def depolAll (d : ℕ) (q : ℝ) : (n : ℕ) →
    Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ
  | 0 => LinearMap.id
  | n + 1 => equivReindexMap (regEquiv d n) ∘ₗ
      (idTensorMapLM (depolAll d q n) ∘ₗ tensorMapIdLM (replaceMap d q)) ∘ₗ
        equivReindexMap (regEquiv d n).symm

theorem depolAll_zero (q : ℝ) (ρ : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) ℂ) :
    depolAll d q 0 ρ = ρ := rfl

theorem depolAll_succ (q : ℝ) (n : ℕ) (ρ : Matrix (Fin (d ^ (n + 1))) (Fin (d ^ (n + 1))) ℂ) :
    depolAll d q (n + 1) ρ =
      (idTensorMap (depolAll d q n) (tensorMapId (replaceMap d q)
        (ρ.submatrix (regEquiv d n) (regEquiv d n)))).submatrix (regEquiv d n).symm
          (regEquiv d n).symm := rfl

theorem isKrausCPTP_depolAll (hd : d ≠ 0) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ n, IsKrausCPTP (depolAll d q n)
  | 0 => isKrausCPTP_id
  | n + 1 => isKrausCPTP_comp
      (isKrausCPTP_comp (equivReindexMap_isKrausCPTP _)
        (isKrausCPTP_comp (tensorMapIdLM_isKrausCPTP (isKrausCPTP_replaceMap hd hq0 hq1))
          (idTensorMapLM_isKrausCPTP (isKrausCPTP_depolAll hd hq0 hq1 n))))
      (equivReindexMap_isKrausCPTP _)

theorem stateEntropy_nonneg {α : Type*} [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) : 0 ≤ stateEntropy ρ := by
  rw [stateEntropy_eq hρ.isHermitian]
  exact Entropy.vonNeumannEntropy_nonneg_of_posSemidef_trace_one hρ hρ1

/-- **Entropy production of depolarizing noise** (eqs. (15.5)-(15.10)): for a state `ρ` of `n`
sites, depolarizing every site with rate `q ∈ [0, 1]` gives
`S(D^{⊗n} ρ) ≥ (1 - q) S(ρ) + q n log d`. -/
theorem entropy_depolAll_ge [NeZero d] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ (n : ℕ) (ρ : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ), ρ.PosSemidef → ρ.trace = 1 →
      (1 - q) * stateEntropy ρ + q * (n * Real.log d) ≤ stateEntropy (depolAll d q n ρ)
  | 0, ρ, hρ, hρ1 => by
    rw [depolAll_zero]
    have := stateEntropy_nonneg hρ hρ1
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]
    nlinarith
  | n + 1, ρ, hρ, hρ1 => by
    have hd : d ≠ 0 := NeZero.ne d
    let e := regEquiv d n
    have hρ' : (ρ.submatrix e e).PosSemidef := hρ.submatrix e
    have hρ'1 : (ρ.submatrix e e).trace = 1 := by rw [trace_submatrix_equiv, hρ1]
    have h := entropy_step hq0 hq1 (isKrausCPTP_depolAll hd hq0 hq1 n)
      (entropy_depolAll_ge hq0 hq1 n) hρ' hρ'1
    have hτ : (idTensorMap (depolAll d q n) (tensorMapId (replaceMap d q)
        (ρ.submatrix e e))).IsHermitian :=
      ((isKrausCPTP_depolAll hd hq0 hq1 n).idTensorMap_posSemidef
        ((isKrausCPTP_replaceMap hd hq0 hq1).tensorMapId_posSemidef hρ')).isHermitian
    rw [depolAll_succ, stateEntropy_submatrix_equiv _ hτ]
    rw [stateEntropy_submatrix_equiv _ hρ.isHermitian] at h
    push_cast
    linarith

/-- **Eq. (15.11)**: the entropy deficit `n log d - S` shrinks by the factor `1 - q` under one
round of depolarizing noise on every site. -/
theorem log_sub_entropy_depolAll_le [NeZero d] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ)
    {ρ : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    n * Real.log d - stateEntropy (depolAll d q n ρ) ≤
      (1 - q) * (n * Real.log d - stateEntropy ρ) := by
  have := entropy_depolAll_ge hq0 hq1 n ρ hρ hρ1
  linarith

/-- The closed system of Theorem 15.4: at each time step an arbitrary unitary `U t` on all `n`
sites, followed by depolarizing noise of rate `q` on every site. -/
noncomputable def evolve (d : ℕ) (q : ℝ) (n : ℕ) (U : ℕ → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ)
    (ρ₀ : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ) : ℕ → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ
  | 0 => ρ₀
  | t + 1 => depolAll d q n (U t * evolve d q n U ρ₀ t * (U t)ᴴ)

theorem evolve_state (hd : d ≠ 0) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n : ℕ}
    {U : ℕ → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) :
    ∀ t, (evolve d q n U ρ₀ t).PosSemidef ∧ (evolve d q n U ρ₀ t).trace = 1
  | 0 => ⟨hρ₀, hρ₀1⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := evolve_state hd hq0 hq1 hU hρ₀ hρ₀1 t
    refine ⟨(isKrausCPTP_depolAll hd hq0 hq1 n).map_posSemidef
      (h1.mul_mul_conjTranspose_same _), ?_⟩
    change (depolAll d q n (U t * evolve d q n U ρ₀ t * (U t)ᴴ)).trace = 1
    rw [(isKrausCPTP_depolAll hd hq0 hq1 n).trace_map, trace_mul_cycle, hU t, one_mul, h2]

/-- A unitary does not change the entropy. -/
theorem stateEntropy_unitary_conj {α : Type*} [Fintype α] [DecidableEq α] {U ρ : Matrix α α ℂ}
    (hU : Uᴴ * U = 1) (hρ : ρ.IsHermitian) : stateEntropy (U * ρ * Uᴴ) = stateEntropy ρ := by
  have h := vonNeumannEntropy_singleKraus_isometry U hU ρ hρ
  rw [stateEntropy_eq hρ, ← h, stateEntropy_eq (isHermitian_mul_mul_conjTranspose U hρ)]
  rfl

/-- **Theorem 15.4, entropy form** (Gottesman, eqs. (15.5)-(15.11)): in a closed system of `n`
sites in which every time step is a unitary followed by depolarizing noise of rate `q` on every
site, the entropy deficit decays exponentially:
`n log d - S(ρ_t) ≤ (1 - q) ^ t (n log d - S(ρ₀))`. For qubits `d = 2` and `q = 4 p / 3`
(`map_depolarizingChannel_eq_replaceMap`). -/
theorem log_sub_entropy_evolve_le [NeZero d] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n : ℕ}
    {U : ℕ → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    (t : ℕ) :
    n * Real.log d - stateEntropy (evolve d q n U ρ₀ t) ≤
      (1 - q) ^ t * (n * Real.log d - stateEntropy ρ₀) := by
  have hd : d ≠ 0 := NeZero.ne d
  induction t with
  | zero => simp [evolve]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := evolve_state hd hq0 hq1 hU hρ₀ hρ₀1 t
    have hstep := log_sub_entropy_depolAll_le hq0 hq1 n (h1.mul_mul_conjTranspose_same (U t))
      (by rw [trace_mul_cycle, hU t, one_mul, h2])
    rw [stateEntropy_unitary_conj (hU t) h1.isHermitian] at hstep
    change n * Real.log d - stateEntropy (depolAll d q n (U t * evolve d q n U ρ₀ t * (U t)ᴴ))
      ≤ _
    calc _ ≤ (1 - q) * (n * Real.log d - stateEntropy (evolve d q n U ρ₀ t)) := hstep
      _ ≤ (1 - q) * ((1 - q) ^ t * (n * Real.log d - stateEntropy ρ₀)) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = _ := by ring

/-- The entropy tends to its maximum `n log d` when `q > 0`: the state becomes indistinguishable
from the maximally mixed state (see `relEntropy_maxMixed_evolve_le`). -/
theorem tendsto_entropy_evolve [NeZero d] {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {n : ℕ}
    {U : ℕ → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) :
    Filter.Tendsto (fun t => stateEntropy (evolve d q n U ρ₀ t)) Filter.atTop
      (nhds (n * Real.log d)) := by
  have hd : d ≠ 0 := NeZero.ne d
  have hgeo : Filter.Tendsto (fun t : ℕ => (1 - q) ^ t * (n * Real.log d - stateEntropy ρ₀))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const
      (n * Real.log d - stateEntropy ρ₀)
  -- the entropy is at most `log (d ^ n) = n log d`
  have hmax : ∀ t, stateEntropy (evolve d q n U ρ₀ t) ≤ n * Real.log d := by
    intro t
    obtain ⟨h1, h2⟩ := evolve_state hd hq0.le hq1 hU hρ₀ hρ₀1 t
    rw [stateEntropy_eq h1.isHermitian]
    have := Entropy.vonNeumannEntropy_le_log_card h1 h2
    rwa [Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  have hlow := fun t => log_sub_entropy_evolve_le hq0.le hq1 hU hρ₀ hρ₀1 t
  have h1 : Filter.Tendsto (fun t => n * Real.log d - stateEntropy (evolve d q n U ρ₀ t))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeo
      (fun t => by linarith [hmax t]) hlow
  have := h1.const_sub (n * Real.log d)
  simpa using this

end Register

/-! ### Relative entropy to the maximally mixed state; uniqueness of the maximum -/

section RelativeEntropy

open scoped Matrix.Norms.L2Operator

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The maximally mixed state `I / D` on `α`. -/
noncomputable def maxMixed (α : Type*) [Fintype α] [DecidableEq α] : Matrix α α ℂ :=
  ((Fintype.card α : ℂ))⁻¹ • 1

theorem maxMixed_eq_algebraMap :
    maxMixed α = algebraMap ℝ (Matrix α α ℂ) ((Fintype.card α : ℝ)⁻¹) := by
  rw [Algebra.algebraMap_eq_smul_one, maxMixed, ← ofReal_smul_eq]
  push_cast
  rfl

theorem posSemidef_maxMixed : (maxMixed α).PosSemidef := by
  refine PosSemidef.one.smul ?_
  have h : ((Fintype.card α : ℂ))⁻¹ = (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h]
  exact Complex.zero_le_real.mpr (by positivity)

theorem trace_maxMixed [Nonempty α] : (maxMixed α).trace = 1 := by
  have hd : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [maxMixed, trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ hd]

/-- **Relative entropy to the maximally mixed state**: `D(ρ ‖ I / D) = log D - S(ρ)`. -/
theorem relEntropy_maxMixed {ρ : Matrix α α ℂ} (hρ : ρ.IsHermitian) (hρ1 : ρ.trace = 1) :
    quantumRelativeEntropy ρ (maxMixed α) = Real.log (Fintype.card α) - stateEntropy ρ := by
  rw [quantumRelativeEntropy_eq_trace_mul_log_sub, maxMixed_eq_algebraMap, CFC.log_algebraMap,
    stateEntropy_eq hρ, vonNeumannEntropy_eq_neg_trace_mul_log hρ, Algebra.algebraMap_eq_smul_one,
    Matrix.mul_smul, mul_one, trace_smul, hρ1, Real.log_inv]
  simp [Complex.log_re]
  ring

/-- **The maximum of the entropy is attained only at the maximally mixed state** (Gottesman,
end of the proof of Theorem 15.4): for a state `ρ` of a `D`-dimensional system,
`S(ρ) = log D` if and only if `ρ = I / D`. This is the equality case of Klein's inequality. -/
theorem stateEntropy_eq_log_card_iff [Nonempty α] {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) : stateEntropy ρ = Real.log (Fintype.card α) ↔ ρ = maxMixed α := by
  have hdet : IsUnit (maxMixed α).det := by
    rw [maxMixed, det_smul, det_one, mul_one]
    have hd : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact (pow_ne_zero _ (inv_ne_zero hd)).isUnit
  rw [← quantumRelativeEntropy_eq_zero_iff hρ hρ1 posSemidef_maxMixed trace_maxMixed hdet,
    relEntropy_maxMixed hρ.isHermitian hρ1]
  constructor <;> intro h <;> linarith

/-- **Theorem 15.4, relative entropy form**: the relative entropy of the state of the closed
system to the maximally mixed state decays exponentially,
`D(ρ_t ‖ I / d ^ n) ≤ (1 - q) ^ t D(ρ₀ ‖ I / d ^ n)`. -/
theorem relEntropy_maxMixed_evolve_le {d : ℕ} [NeZero d] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} {U : ℕ → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    (t : ℕ) :
    quantumRelativeEntropy (evolve d q n U ρ₀ t) (maxMixed _) ≤
      (1 - q) ^ t * quantumRelativeEntropy ρ₀ (maxMixed _) := by
  obtain ⟨h1, h2⟩ := evolve_state (NeZero.ne d) hq0 hq1 hU hρ₀ hρ₀1 t
  rw [relEntropy_maxMixed h1.isHermitian h2, relEntropy_maxMixed hρ₀.isHermitian hρ₀1,
    Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  exact log_sub_entropy_evolve_le hq0 hq1 hU hρ₀ hρ₀1 t

end RelativeEntropy

/-! ### Qubits: the depolarizing channel of eq. (1.20) -/

section Qubits

/-- **The depolarizing channel of eq. (1.20) in replacement form**:
`D_p(ρ) = (1 - p) ρ + (p / 3) (X ρ X + Y ρ Y + Z ρ Z) = (1 - 4p/3) ρ + (4p/3) I / 2`
(Gottesman, proof of Theorem 15.4). -/
theorem map_depolarizingChannel_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolarizingChannel p).map ρ =
      ((1 - 4 * p / 3 : ℝ) : ℂ) • ρ + ((2 * p / 3 : ℝ) : ℂ) • (ρ.trace • 1) := by
  ext u v
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  have hexp : ∀ k, ((depolarizingChannel p).op k * ρ * ((depolarizingChannel p).op k)ᴴ) u v =
      ∑ a, ∑ b, (depolarizingChannel p).op k u a * star ((depolarizingChannel p).op k v b) *
        ρ a b := by
    intro k
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := (depolarizingChannel p).Index)),
    ← Finset.sum_mul, FreshAncilla.depolarizing_op_mul_star_sum hp0 hp1]
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [FreshAncilla.sum_zmod2, trace, Matrix.diag]
  have h01 : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  rcases h01 u with rfl | rfl <;> rcases h01 v with rfl | rfl <;>
    simp [hne, hne.symm] <;> ring

/-- The same identity in terms of `replaceMap`: the depolarizing channel of eq. (1.20) with
probability `p` is the replacement channel with rate `q = 4 p / 3`. -/
theorem map_depolarizingChannel_eq_replaceMap {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolarizingChannel p).map ρ = replaceMap 2 (4 * p / 3) ρ := by
  rw [map_depolarizingChannel_eq hp0 hp1]
  change _ = ((1 - 4 * p / 3 : ℝ) : ℂ) • ρ + ((4 * p / 3 / 2 : ℝ) : ℂ) • (ρ.trace • 1)
  congr 3
  ring

/-- **Theorem 15.4 for qubits, in bits** (Gottesman, eq. (15.11)): with entropies measured in
bits, `n - S(ρ_t) ≤ (1 - 4p/3) ^ t (n - S(ρ₀))` for depolarizing noise of probability `p` on each
qubit. Here `depolAll 2 (4 p / 3) n` is the channel (1.20) on every qubit
(`map_depolarizingChannel_eq_replaceMap`). -/
theorem bits_sub_entropy_evolve_le {p : ℝ} (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4) {n : ℕ}
    {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    (t : ℕ) :
    n - stateEntropy (evolve 2 (4 * p / 3) n U ρ₀ t) / Real.log 2 ≤
      (1 - 4 * p / 3) ^ t * (n - stateEntropy ρ₀ / Real.log 2) := by
  have h := log_sub_entropy_evolve_le (d := 2) (q := 4 * p / 3) (by linarith) (by linarith) hU
    hρ₀ hρ₀1 t
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : (n : ℝ) - stateEntropy (evolve 2 (4 * p / 3) n U ρ₀ t) / Real.log 2 =
      ((n : ℝ) * Real.log (2 : ℕ) - stateEntropy (evolve 2 (4 * p / 3) n U ρ₀ t)) /
        Real.log 2 := by
    push_cast; field_simp
  have e2 : (1 - 4 * p / 3) ^ t * ((n : ℝ) - stateEntropy ρ₀ / Real.log 2) =
      (1 - 4 * p / 3) ^ t * ((n : ℝ) * Real.log (2 : ℕ) - stateEntropy ρ₀) / Real.log 2 := by
    push_cast; field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right h hlog.le

end Qubits

end EntropyFresh
