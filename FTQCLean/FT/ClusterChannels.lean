/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ClusterDecoding
import FTQCLean.FT.LocationChannels
import FTQCLean.Quantum.Register.Basic
import FTQCLean.Stabilizer.Hilbert.Sectors

/-!
# Minimum-weight decoding of independent general channels

Every qubit of a stabilizer code has a channel with Kraus operators `K i j`, arbitrary `2 × 2`
matrices with `∑ j, (K i j)ᴴ * K i j = 1`, for example a rotation. Then the checks are measured
without errors, and a Pauli operator of minimum weight with the measured syndrome is applied.
The input is a state of the code and of a reference system on which nothing acts.

* `corrected M C K ψ`: the state after these steps.
* `IsMinWeight`, `exists_isMinWeight`: minimum-weight decoders.
* `distToId K`: the distance of a channel to the identity, the sum of the absolute values of the
  entries of the difference of the matrices of the channels in the basis of the Pauli operators.
* `traceDistance_corrected_le`: **the corrected state is close to the input.** The number of encoded
  qubits is arbitrary.

**This is not new, and weaker than what is known.** Z. Han, Y. Zhao, Y. Xu, Y. Wang and Z.-W. Liu,
arXiv:2609.20537, prove a threshold for minimum-weight decoding of coherent noise (Theorem 18) and
of general local channels (Theorem 19), for all stabilizer codes with sparse checks, with a bound
that is exponential in the distance `d`. Here the checks must be local for a distance of polynomial
growth, and the bound is exponential in `d / log² d`. The proofs differ: they sum over the connected
components of errors and correction together, here the clusters depend on the errors alone. See also
Theorem 1 of S. Tamiya and M. Koashi, arXiv:2609.20708, for maximum-likelihood decoding of coherent
`Z` rotations and a bounded number of encoded qubits.
-/

open Finset Matrix SignedNoise LocationChannels ClusterBound ClusterCount ClusterDensity
  ClusterDecoding

open scoped Kronecker

namespace ClusterChannels

variable {ι κ J A : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype J] [Fintype A] [DecidableEq A]

/-! ### One qubit -/

/-- The Pauli operators `X ^ a * Z ^ b` of one qubit. -/
def pauli (q : F2 × F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun t s => if t = s + q.1 then (-1) ^ (q.2 * s).val else 0

/-- The operator with the given coefficients. -/
def op (v : F2 × F2 → ℂ) : Matrix F2 F2 ℂ := ∑ q, v q • pauli q

/-- The coefficients of an operator. -/
noncomputable def coef (K : Matrix F2 F2 ℂ) (q : F2 × F2) : ℂ := ((pauli q)ᴴ * K).trace / 2

theorem sum_f2 {E : Type*} [AddCommMonoid E] (f : F2 → E) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

theorem op_coef (K : Matrix F2 F2 ℂ) : op (coef K) = K := by
  have h10 : ¬ (1 : F2) = 0 := by decide
  have h01 : ¬ (0 : F2) = 1 := by decide
  have h11 : (1 : F2) + 1 = 0 := by decide
  have v1 : (1 : F2).val = 1 := rfl
  have v0 : (0 : F2).val = 0 := rfl
  ext t s
  simp only [op, coef, Matrix.sum_apply, Matrix.smul_apply, Fintype.sum_prod_type, sum_f2,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, pauli, Matrix.of_apply,
    smul_eq_mul]
  rcases F2.eq_zero_or_eq_one t with rfl | rfl <;> rcases F2.eq_zero_or_eq_one s with rfl | rfl <;>
    simp [h10, h01, h11, v0, v1] <;> ring

theorem conjTranspose_pauli_mul (q : F2 × F2) : (pauli q)ᴴ * pauli q = 1 := by
  have h10 : ¬ (1 : F2) = 0 := by decide
  have h01 : ¬ (0 : F2) = 1 := by decide
  have h11 : (1 : F2) + 1 = 0 := by decide
  have v1 : (1 : F2).val = 1 := rfl
  have v0 : (0 : F2).val = 0 := rfl
  obtain ⟨a, b⟩ := q
  ext t s
  simp only [Matrix.mul_apply, sum_f2, conjTranspose_apply, pauli, Matrix.of_apply,
    Matrix.one_apply]
  rcases F2.eq_zero_or_eq_one t with rfl | rfl <;> rcases F2.eq_zero_or_eq_one s with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [h10, h01, h11, v0, v1]

/-- The Kraus operators of a channel of one qubit. -/
def IsKrausFamily (K : J → Matrix F2 F2 ℂ) : Prop := ∑ j, (K j)ᴴ * K j = 1

/-- The distance of a channel to the identity: the sum of the absolute values of the entries of the
difference of the matrices of the channels in the basis of the Pauli operators. -/
noncomputable def distToId (K : J → Matrix F2 F2 ℂ) : ℝ :=
  ∑ q, ‖gram (fun j => coef (K j)) (fun j => coef (K j)) q - idGram q‖

/-! ### All qubits -/

/-- The symplectic vector of a choice of Pauli operators. -/
def err (ω : ι → F2 × F2) : Symp ι F2 := Symp.mk (fun i => (ω i).1) fun i => (ω i).2

/-- The Pauli operator with a given symplectic vector. -/
noncomputable def mat (v : Symp ι F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  Pauli.toMatrix (GenPauli.ofSymp v : Pauli ι)

theorem piKron_pauli (ω : ι → F2 × F2) : piKron (fun i => pauli (ω i)) = mat (err ω) := by
  ext t s
  rw [piKron_apply, mat, Pauli.toMatrix_apply]
  by_cases h : t = s + fun i => (ω i).1
  · have h1 : ∀ i, t i = s i + (ω i).1 := fun i => congrFun h i
    have h2 : (-1 : ℂ) ^ ((fun i => (ω i).2) ⬝ᵥ s).val = ∏ i, (-1 : ℂ) ^ ((ω i).2 * s i).val := by
      simp only [← Pauli.phaseChar_toPhase]
      exact map_prod (Pauli.phaseChar.compAddMonoidHom F2.toPhase).toMonoidHom
        (fun i => Multiplicative.ofAdd ((ω i).2 * s i)) univ
    refine Eq.trans ?_ (ite_eq_left h).symm
    refine Eq.trans ?_ (one_mul _).symm
    refine Eq.trans ?_ h2.symm
    exact prod_congr rfl fun i _ => ite_eq_left (h1 i)
  · refine Eq.trans ?_ (ite_eq_right h).symm
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- The expansion of a product of operators in Pauli operators. -/
theorem piKron_op (v : ι → F2 × F2 → ℂ) :
    piKron (fun i => op (v i)) = ∑ ω : ι → F2 × F2, (∏ i, v i (ω i)) • mat (err ω) := by
  unfold op
  rw [← piKron_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [← piKron_pauli]
  ext t s
  simp only [piKron_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]

/-! ### The reference system -/

/-- The operator `O` acts on the first system. -/
noncomputable def act (O : Matrix (ι → F2) (ι → F2) ℂ) (φ : (ι → F2) × A → ℂ) :
    (ι → F2) × A → ℂ := (O ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ φ

theorem act_apply (O : Matrix (ι → F2) (ι → F2) ℂ) (φ : (ι → F2) × A → ℂ) (y : ι → F2) (a : A) :
    act O φ (y, a) = (O *ᵥ fun x => φ (x, a)) y := by
  rw [act, mulVec, dotProduct, Fintype.sum_prod_type, mulVec, dotProduct]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem a (mem_univ _) fun b _ hb => by
    rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]]
  rw [kroneckerMap_apply, Matrix.one_apply_eq, mul_one]

theorem act_sum {Ω : Type*} (s : Finset Ω) (c : Ω → ℂ) (O : Ω → Matrix (ι → F2) (ι → F2) ℂ)
    (φ : (ι → F2) × A → ℂ) : act (∑ ω ∈ s, c ω • O ω) φ = ∑ ω ∈ s, c ω • act (O ω) φ := by
  funext ⟨y, a⟩
  simp only [act_apply, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply]

theorem star_act_dotProduct (O : Matrix (ι → F2) (ι → F2) ℂ) (φ : (ι → F2) × A → ℂ) :
    star (act O φ) ⬝ᵥ act O φ = star φ ⬝ᵥ act (Oᴴ * O) φ := by
  rw [act, act, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul]

/-! ### Syndromes -/

open scoped ComplexOrder in
/-- The projection of a vector orthogonal to the subspace. -/
theorem projMatrix_mulVec_of_orthogonal {n : Type} [Fintype n] [DecidableEq n]
    (Q : Submodule ℂ (n → ℂ)) {φ : n → ℂ} (h : ∀ u ∈ Q, star u ⬝ᵥ φ = 0) :
    Q.projMatrix *ᵥ φ = 0 := by
  have h1 := Q.projMatrix_mulVec_mem φ
  exact dotProduct_star_self_eq_zero.1 ((Q.star_dotProduct_projMatrix_mulVec h1 φ).trans (h _ h1))

omit [Fintype κ] [DecidableEq κ] in
theorem projMatrix_mulVec_eq_zero {M : κ → Pauli ι} (hH : ∀ k, (M k).IsHermitian) {s r : κ → F2}
    (h : s ≠ r) {φ : (ι → F2) → ℂ} (hφ : φ ∈ Pauli.syndromeSpace M r) :
    (Pauli.syndromeSpace M s).projMatrix *ᵥ φ = 0 :=
  projMatrix_mulVec_of_orthogonal _ fun _ hu =>
    Pauli.star_dotProduct_eq_zero_of_mem_syndromeSpace hH h hu hφ

/-- The projections onto the syndrome spaces are a complete measurement. -/
theorem sum_projMatrix_syndromeSpace {M : κ → Pauli ι}
    (hH : ∀ k, (M k).IsHermitian) (hc : ∀ i j, Commute (M i) (M j)) :
    ∑ s, (Pauli.syndromeSpace M s).projMatrix = 1 := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun φ => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.one_mulVec]
  have h : φ ∈ ⨆ s, Pauli.syndromeSpace M s := by
    rw [Pauli.iSup_syndromeSpace hH hc]; exact Submodule.mem_top
  induction h using Submodule.iSup_induction' with
  | mem r φ hφ =>
    rw [sum_mulVec, sum_eq_single_of_mem r (mem_univ _) fun s _ hs =>
      projMatrix_mulVec_eq_zero hH hs hφ, Submodule.projMatrix_mulVec_of_mem _ hφ]
  | zero => rw [mulVec_zero]
  | add φ φ' _ _ h h' => rw [mulVec_add, h, h']

/-- Measure the checks and apply the correction. -/
noncomputable def correct (M : κ → Pauli ι) (C : (κ → F2) → Symp ι F2) (s : κ → F2) :
    Matrix (ι → F2) (ι → F2) ℂ := mat (C s) * (Pauli.syndromeSpace M s).projMatrix

theorem mat_conjTranspose_mul (v : Symp ι F2) : (mat v)ᴴ * mat v = 1 :=
  mem_unitaryGroup_iff'.1 (GenPauli.toMatrix_mem_unitaryGroup _ _)

theorem sum_correct {M : κ → Pauli ι} (hH : ∀ k, (M k).IsHermitian)
    (hc : ∀ i j, Commute (M i) (M j)) (C : (κ → F2) → Symp ι F2) :
    ∑ s, (correct M C s)ᴴ * correct M C s = 1 := by
  rw [← sum_projMatrix_syndromeSpace hH hc]
  refine sum_congr rfl fun s _ => ?_
  rw [correct, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (mat (C s))ᴴ,
    mat_conjTranspose_mul, Matrix.one_mul, Submodule.conjTranspose_projMatrix,
    Submodule.projMatrix_mul_self]

/-- The syndrome of a symplectic vector. -/
def syn (M : κ → Pauli ι) (v : Symp ι F2) : κ → F2 := fun k => Symp.form (M k).toSymp v

/-- The decoder returns an error of minimum weight with the given syndrome. -/
structure IsMinWeight (M : κ → Pauli ι) (C : (κ → F2) → Symp ι F2) : Prop where
  syn_eq : ∀ v, syn M (C (syn M v)) = syn M v
  weight_le : ∀ v, Symp.weight (C (syn M v)) ≤ Symp.weight v

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- There is a minimum-weight decoder. -/
theorem exists_isMinWeight (M : κ → Pauli ι) : ∃ C, IsMinWeight M C := by
  classical
  have h : ∀ s : κ → F2, ∃ u : Symp ι F2, ∀ v, syn M v = s →
      syn M u = s ∧ Symp.weight u ≤ Symp.weight v := by
    intro s
    by_cases hs : ∃ v, syn M v = s
    · obtain ⟨u, hu, hmin⟩ := exists_min_image (univ.filter fun v => syn M v = s) Symp.weight
        ⟨hs.choose, mem_filter.2 ⟨mem_univ _, hs.choose_spec⟩⟩
      exact ⟨u, fun v hv => ⟨(mem_filter.1 hu).2, hmin v (mem_filter.2 ⟨mem_univ _, hv⟩)⟩⟩
    · exact ⟨0, fun v hv => absurd ⟨v, hv⟩ hs⟩
  choose C hC using h
  exact ⟨C, fun v => (hC _ v rfl).1, fun v => (hC _ v rfl).2⟩

/-- **The state after the channels, the measurement of the checks and the correction.** -/
noncomputable def corrected (M : κ → Pauli ι) (C : (κ → F2) → Symp ι F2)
    (K : ι → J → Matrix F2 F2 ℂ) (ψ : (ι → F2) × A → ℂ) :
    Matrix ((ι → F2) × A) ((ι → F2) × A) ℂ :=
  ∑ j : ι → J, ∑ s, vecMulVec (act (correct M C s * piKron fun i => K i (j i)) ψ)
    (star (act (correct M C s * piKron fun i => K i (j i)) ψ))

/-- The output for a choice of Pauli errors and a syndrome. -/
noncomputable def vec (M : κ → Pauli ι) (C : (κ → F2) → Symp ι F2) (ψ : (ι → F2) × A → ℂ)
    (ω : ι → F2 × F2) (s : κ → F2) : (ι → F2) × A → ℂ := act (correct M C s * mat (err ω)) ψ

omit [Fintype κ] [DecidableEq κ] in
theorem out_vec (M : κ → Pauli ι) (C : (κ → F2) → Symp ι F2) (ψ : (ι → F2) × A → ℂ)
    (v : ι → F2 × F2 → ℂ) (s : κ → F2) :
    out (vec M C ψ) v s = act (correct M C s * piKron fun i => op (v i)) ψ := by
  rw [piKron_op, Matrix.mul_sum]
  simp only [Matrix.mul_smul]
  rw [act_sum]
  rfl

theorem normalized_vec {M : κ → Pauli ι} (hH : ∀ k, (M k).IsHermitian)
    (hc : ∀ i j, Commute (M i) (M j)) (C : (κ → F2) → Symp ι F2) {ψ : (ι → F2) × A → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {a : ι → J → F2 × F2 → ℂ}
    (ha : ∀ i, IsKrausFamily fun j => op (a i j)) : Normalized (vec M C ψ) a := by
  have h0 : ∀ (j : ι → J) s, (correct M C s * piKron fun i => op (a i (j i)))ᴴ *
      (correct M C s * piKron fun i => op (a i (j i))) = (piKron fun i => op (a i (j i)))ᴴ *
        ((correct M C s)ᴴ * correct M C s) * piKron fun i => op (a i (j i)) := by
    intro j s; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have h1 : ∑ p : (ι → J) × (κ → F2), (1 : ℂ) •
      ((correct M C p.2 * piKron fun i => op (a i (p.1 i)))ᴴ *
        (correct M C p.2 * piKron fun i => op (a i (p.1 i)))) = 1 := by
    simp only [one_smul, Fintype.sum_prod_type, h0]
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, sum_correct hH hc, Matrix.mul_one]
    simp only [piKron_conjTranspose, piKron_mul]
    rw [piKron_sum (fun i j => (op (a i j))ᴴ * op (a i j)), ← piKron_one]
    exact congrArg _ (funext ha)
  unfold Normalized
  simp only [out_vec, star_act_dotProduct]
  have h2 := congrArg (fun O => star ψ ⬝ᵥ act O ψ) h1
  rw [act_sum, dotProduct_sum, Fintype.sum_prod_type] at h2
  simp only [one_smul] at h2
  rw [h2, act, one_kronecker_one, one_mulVec, hψ]

theorem isKrausFamily_pauliFamily [DecidableEq J] (j₀ : J) (q : F2 × F2) :
    IsKrausFamily fun j => op (pauliFamily j₀ q j) := by
  have h1 : op (Pi.single q 1) = pauli q := by
    unfold op
    rw [sum_eq_single_of_mem q (mem_univ _) fun x _ hx => by simp [hx]]
    simp
  unfold IsKrausFamily pauliFamily
  rw [sum_eq_single_of_mem j₀ (mem_univ _) fun j _ hj => by simp [hj, op]]
  simp only [ite_true, h1, conjTranspose_pauli_mul]

/-! ### Good sets of errors -/

theorem slice_mem {S : StabCode ι} {P : Pauli ι} (hP : P.toSymp ∈ S.hat) :
    ∃ c : ℂ, ∀ φ ∈ S.codeSpace, Pauli.toMatrix P *ᵥ φ = c • φ := by
  obtain ⟨a, ha⟩ := StabCode.toSymp_mem_hat_iff.1 hP
  have e : P = GenPauli.scalar (-a) * (GenPauli.scalar a * P) := by
    rw [← mul_assoc, ← GenPauli.scalar_add, neg_add_cancel, GenPauli.scalar_zero, one_mul]
  refine ⟨Pauli.phaseChar (-a), fun φ hφ => ?_⟩
  rw [e, map_mul, ← mulVec_mulVec, StabCode.mem_codeSpace.1 hφ _ ha, Pauli.toMatrix,
    GenPauli.toMatrix_scalar, smul_mulVec, one_mulVec]

omit [Fintype κ] [DecidableEq κ] in
/-- **Corrected Pauli errors restore the input**: if error times correction is a stabilizer, the
output is a multiple of the input. -/
theorem vec_eq_smul_of_mem_hat {S : StabCode ι} {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    {C : (κ → F2) → Symp ι F2} {ψ : (ι → F2) × A → ℂ}
    (hψ : ∀ a, (fun x => ψ (x, a)) ∈ S.codeSpace) {ω : ι → F2 × F2}
    (h : err ω + C (syn M (err ω)) ∈ S.hat) (s : κ → F2) : ∃ c : ℂ, vec M C ψ ω s = c • ψ := by
  have hE : ∀ a, mat (err ω) *ᵥ (fun x => ψ (x, a)) ∈ Pauli.syndromeSpace M (syn M (err ω)) := by
    intro a
    have h1 := Pauli.toMatrix_mulVec_mem_syndromeSpace (M := M) (s := 0) (GenPauli.ofSymp (err ω))
      (ψ := fun x => ψ (x, a)) (by rw [hM.syndromeSpace_zero]; exact hψ a)
    rw [zero_add] at h1
    exact h1
  by_cases hs : s = syn M (err ω)
  · subst hs
    obtain ⟨c, hc⟩ := slice_mem (S := S)
      (P := GenPauli.ofSymp (C (syn M (err ω))) * GenPauli.ofSymp (err ω)) (by
        rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp, add_comm]
        exact h)
    refine ⟨c, ?_⟩
    funext ⟨y, a⟩
    rw [vec, act_apply, correct, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      Submodule.projMatrix_mulVec_of_mem _ (hE a), mulVec_mulVec, mat, mat, ← map_mul, hc _ (hψ a)]
    rfl
  · refine ⟨0, ?_⟩
    funext ⟨y, a⟩
    rw [vec, act_apply, correct, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      projMatrix_mulVec_eq_zero (fun k => S.isHermitian (hM.mem k)) hs (hE a), mulVec_zero,
      zero_smul]
    rfl

omit [DecidableEq ι] in
theorem support_err_subset {ω : ι → F2 × F2} {Φ : Finset ι} (hω : ∀ i ∉ Φ, ω i = 0) :
    Symp.support (err ω) ⊆ Φ := by
  classical
  intro i hi
  by_contra hno
  rw [Symp.mem_support] at hi
  simp [err, hω i hno] at hi

/-- **Any decoder with independent general channels.** If the event `Bad` has an expansion of weight
`ε`, and the decoder corrects all Pauli errors on sets that are not bad, the corrected state has
trace distance at most `2 ε` to the input. -/
theorem traceDistance_corrected_le_of_expands [Nonempty J] {S : StabCode ι} {M : κ → Pauli ι}
    (hM : S.IsGeneratedBy M) {C : (κ → F2) → Symp ι F2} {p ε : ℝ} {Bad : Finset ι → Prop}
    (hbad : Expands p Set.univ (fun Φ => ind (Bad Φ)) ε)
    (hC : ∀ Φ, ¬ Bad Φ → ∀ e : Symp ι F2, Symp.support e ⊆ Φ → e + C (syn M e) ∈ S.hat)
    {K : ι → J → Matrix F2 F2 ℂ} (hK : ∀ i, IsKrausFamily (K i)) (hKp : ∀ i, distToId (K i) ≤ p)
    {ψ : (ι → F2) × A → ℂ} (hψ1 : star ψ ⬝ᵥ ψ = 1)
    (hψ : ∀ a, (fun x => ψ (x, a)) ∈ S.codeSpace) :
    traceDistance (vecMulVec ψ (star ψ)) (corrected M C K ψ) ≤ 2 * ε := by
  classical
  have hH : ∀ k, (M k).IsHermitian := fun k => S.isHermitian (hM.mem k)
  have hc : ∀ i j, Commute (M i) (M j) := fun i j => S.commute (hM.mem i) (hM.mem j)
  obtain ⟨j₀⟩ := ‹Nonempty J›
  set a : ι → J → F2 × F2 → ℂ := fun i j => coef (K i j) with ha
  have hstate : corrected M C K ψ = outState (vec M C ψ) a := by
    unfold corrected outState
    simp only [out_vec, ha, op_coef]
  rw [hstate]
  refine traceDistance_le_of_expands j₀ hψ1 (fun T y => ?_) hKp hbad fun Φ hΦ ω hω s =>
    vec_eq_smul_of_mem_hat hM hψ (hC Φ hΦ _ (support_err_subset hω)) s
  refine normalized_vec hH hc C hψ1 fun i => ?_
  by_cases hi : i ∈ T
  · simp only [hi, ite_true]; exact isKrausFamily_pauliFamily j₀ _
  · simp only [hi, ite_false, op_coef]; exact hK i

/-- **Minimum-weight decoding of independent general channels.** `S` is a stabilizer code with any
number of encoded qubits, whose checks `M` are local for the distance `δ` of the qubits, and whose
distance is at least `d ≥ radius m = 5 m (log₂ m + 1)²`. Every qubit has an arbitrary channel, whose
distance to the identity is at most `p`. Then the state corrected by a minimum-weight decoder has
trace distance at most `2 (exp (n (p / p₀) ^ (m + 1)) - 1)` to the input, which may be entangled
with a reference system. -/
theorem traceDistance_corrected_le [Nonempty J] {S : StabCode ι} {M : κ → Pauli ι}
    (hM : S.IsGeneratedBy M) {δ : ι → ι → ℕ} (hδ : IsLocal δ M) {d : ℕ} (hd : S.DistGE d)
    {C : (κ → F2) → Symp ι F2} (hC : IsMinWeight M C) {w : ι → ι → ℝ} {B R : ℝ}
    (hg : Growth δ gap w B R) (hB : 1 ≤ B) {p p₀ : ℝ} (hp0 : 0 < p₀) (hpp : p ≤ p₀)
    (hpB : 4 * B * (p₀ * Real.exp (1 + 2 * R)) ≤ 1) {m : ℕ} (hm : radius m ≤ d)
    {K : ι → J → Matrix F2 F2 ℂ} (hK : ∀ i, IsKrausFamily (K i)) (hKp : ∀ i, distToId (K i) ≤ p)
    {ψ : (ι → F2) × A → ℂ} (hψ1 : star ψ ⬝ᵥ ψ = 1)
    (hψ : ∀ a, (fun x => ψ (x, a)) ∈ S.codeSpace) (hp : 0 ≤ p) :
    traceDistance (vecMulVec ψ (star ψ)) (corrected M C K ψ) ≤
      2 * (Real.exp (Fintype.card ι * (p / p₀) ^ (m + 1)) - 1) := by
  classical
  have hfar := isFar_farRel (g := gap) hδ.symm gap_mono
  have h1R : Real.exp (1 + R) ≤ Real.exp (1 + 2 * R) :=
    Real.exp_le_exp.2 (by linarith [hg.M_nonneg])
  have h2 : 4 * B * (p * Real.exp (1 + 2 * R)) ≤ 4 * B * (p₀ * Real.exp (1 + 2 * R)) := by gcongr
  have h3 : 4 * B * (p₀ * Real.exp (1 + R)) ≤ 4 * B * (p₀ * Real.exp (1 + 2 * R)) := by gcongr
  have hsmall : SmallNear (farRel δ gap) p 1 := smallNear hg hp (h2.trans hpB)
  have hsum := sum_large_le hg hB hp hp0 hpp (h3.trans hpB) (m + 1)
  have hexp := expands_cluster hfar hp hsmall univ (univ.filter fun S : Finset ι => m + 1 ≤ #S)
  simp only [coe_univ, inter_univ] at hexp
  refine (traceDistance_corrected_le_of_expands hM hexp (fun Φ hΦ e he => ?_) hK hKp hψ1 hψ).trans
    (by gcongr)
  obtain ⟨D, hD, hi⟩ := exists_decomp hfar Φ
  refine add_mem_hat hM hδ hd hD (fun T hT => ?_) he
    (fun k => (congrFun (hC.syn_eq e) k).symm) fun u hu => ?_
  · refine (radius_mono ?_).trans hm
    by_contra hbig
    exact hΦ ⟨T, mem_filter.2 ⟨mem_univ _, by omega⟩, D, hD, hi, hT⟩
  · have h3 : syn M u = syn M e := (funext hu).trans (hC.syn_eq e)
    rw [← h3]; exact hC.weight_le u

end ClusterChannels
