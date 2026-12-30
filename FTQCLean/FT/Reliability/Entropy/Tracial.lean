/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Entropy.Gain
import FTQCLean.FT.Reliability.Entropy.Pinsker

/-!
# Complete tracial contraction and repeated quantum control

An affine lower bound on entropy production in terms of the deficit of
conditional entropy extends to a product of identical channels. A constant
term contributes once per site. This is the tracial version of the argument
from FTQCLean's EntropyFresh module, Theorem 15.4 of Gottesman's notes.
-/

open Matrix EntropyFresh DephasingStorage
open scoped ComplexOrder Kronecker

namespace Reliability.Tracial

noncomputable section

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Channel (d : ℕ) := Module.End ℂ (Mat d)

variable {d n : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- The entropy gain at a single site, in the presence of all spectators.
For b = 0 the conditional entropy deficit contracts by a factor 1-a. -/
def Line (T : Channel d) (a b : ℝ) : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] (A : Matrix (Fin d × β) (Fin d × β) ℂ),
    A.PosSemidef → A.trace = 1 →
      a * (Real.log d + stateEntropy (partialTraceLeft A) - stateEntropy A) + b ≤
        stateEntropy (tensorMapId T A) - stateEntropy A

/-- Product of identical channels, with the register ordering of EntropyFresh. -/
def power (T : Channel d) : (n : ℕ) → Channel (d ^ n)
  | 0 => LinearMap.id
  | n + 1 => equivReindexMap (regEquiv d n) ∘ₗ
      (idTensorMapLM (power T n) ∘ₗ tensorMapIdLM T) ∘ₗ equivReindexMap (regEquiv d n).symm

theorem power_channel {T : Channel d} (ht : IsKrausCPTP T) :
    ∀ n : ℕ, IsKrausCPTP (power T n)
  | 0 => isKrausCPTP_id
  | n + 1 => isKrausCPTP_comp
      (isKrausCPTP_comp (equivReindexMap_isKrausCPTP _)
        (isKrausCPTP_comp (tensorMapIdLM_isKrausCPTP ht)
          (idTensorMapLM_isKrausCPTP (power_channel ht n)))) (equivReindexMap_isKrausCPTP _)

private def peel (R : Type) (d n : ℕ) : Fin d × (R × Fin (d ^ n)) ≃ R × Fin (d ^ (n + 1)) where
  toFun p := (p.2.1, regEquiv d n (p.1, p.2.2))
  invFun q := (((regEquiv d n).symm q.2).1, (q.1, ((regEquiv d n).symm q.2).2))
  left_inv p := by simp
  right_inv q := by simp

omit [Fintype R] [DecidableEq R] in
private theorem peel_apply (T : Channel d)
    (A : Matrix (R × Fin (d ^ (n + 1))) (R × Fin (d ^ (n + 1))) ℂ) :
    (idTensorMap (power T (n + 1)) A).submatrix (peel R d n) (peel R d n) =
      idTensorMap (idTensorMapLM (δ := R) (power T n))
        (tensorMapId T (A.submatrix (peel R d n) (peel R d n))) := by
  ext ⟨i, r, k⟩ ⟨j, s, l⟩
  change (idTensorMap (power T n)
    (tensorMapId T ((bipartiteBlock A r s).submatrix (regEquiv d n) (regEquiv d n))))
      ((regEquiv d n).symm (regEquiv d n (i, k))) ((regEquiv d n).symm (regEquiv d n (j, l))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

omit [Fintype R] [DecidableEq R] in
private theorem peel_trace
    (A : Matrix (R × Fin (d ^ (n + 1))) (R × Fin (d ^ (n + 1))) ℂ) :
    partialTraceRight (partialTraceLeft (A.submatrix (peel R d n) (peel R d n))) =
      partialTraceRight A := by
  ext i j
  simp only [partialTraceRight_apply, partialTraceLeft_apply, submatrix_apply]
  rw [← (regEquiv d n).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

omit [Fintype R] [DecidableEq R] in
private theorem marginal (A : Matrix (Fin n × R) (Fin n × R) ℂ) :
    partialTraceLeft A = ∑ i, bipartiteBlock A i i := by
  ext i j
  simp [Matrix.sum_apply, bipartiteBlock_apply]

private theorem step {β : Type} [Fintype β] [DecidableEq β]
    {T : Channel d} {U : Module.End ℂ (Matrix β β ℂ)}
    (ht : IsKrausCPTP T) (hu : IsKrausCPTP U) {a b : ℝ} (hl : Line T a b)
    {A : Matrix (Fin d × β) (Fin d × β) ℂ} (ha : A.PosSemidef) (ta : A.trace = 1) :
    a * (Real.log d + stateEntropy (partialTraceLeft A) - stateEntropy A) + b +
        (stateEntropy (U (partialTraceLeft A)) - stateEntropy (partialTraceLeft A)) ≤
      stateEntropy (idTensorMap U (tensorMapId T A)) - stateEntropy A := by
  have hm := tensorMapIdLM_isKrausCPTP (δ := β) ht
  have hp := hm.map_posSemidef ha
  have he := (hm.trace_map A).trans ta
  have hf : partialTraceLeft (tensorMapId T A) = partialTraceLeft A := by
    ext i j
    exact ht.trace_map (bipartiteSlice A i j)
  have hg (X : Matrix (Fin d × β) (Fin d × β) ℂ) :
      partialTraceLeft (idTensorMap U X) = U (partialTraceLeft X) := by
    rw [marginal X, map_sum]
    ext i j
    simp [Matrix.sum_apply]
  have h := condEntropy_le_idTensorMap_gen hu hp he
  rw [condEntropy, condEntropy, tensorMapIdLM_apply, hg, hf] at h
  linarith only [h, hl _ A ha ta]

/-- Complete tracial contraction is preserved by products. The affine
intercept accumulates linearly in the number of sites. -/
theorem tensorize {T : Channel d} (ht : IsKrausCPTP T) {a b : ℝ} (hl : Line T a b)
    {A : Matrix (R × Fin (d ^ n)) (R × Fin (d ^ n)) ℂ} (ha : A.PosSemidef) (ta : A.trace = 1) :
    a * (n * Real.log d + stateEntropy (partialTraceRight A) - stateEntropy A) + n * b ≤
      stateEntropy (idTensorMap (power T n) A) - stateEntropy A := by
  induction n with
  | zero =>
    let : Unique (Fin (d ^ 0)) := by rw [pow_zero]; infer_instance
    let e : R ≃ R × Fin (d ^ 0) := (Equiv.prodUnique R (Fin (d ^ 0))).symm
    have he : partialTraceRight A = A.submatrix e e := by
      ext i j
      rw [partialTraceRight_apply, Fintype.sum_unique]
      rfl
    have h0 : idTensorMap (power T 0) A = A := rfl
    rw [h0, he, stateEntropy_submatrix_equiv e ha.isHermitian]
    simp
  | succ n ih =>
    let e := peel R d n
    let B := A.submatrix e e
    have hb : B.PosSemidef := ha.submatrix e
    have tb : B.trace = 1 := (trace_submatrix_equiv e A).trans ta
    have hp := idTensorMapLM_isKrausCPTP (δ := R) (power_channel ht (n + 1))
    have hh := (hp.map_posSemidef ha).isHermitian
    rw [idTensorMapLM_apply] at hh
    have h := ih hb.partialTraceLeft (by rw [trace_partialTraceLeft, tb])
    have hs := step ht (idTensorMapLM_isKrausCPTP (δ := R) (power_channel ht n)) hl hb tb
    unfold B e at hs h
    rw [peel_trace] at h
    rw [stateEntropy_submatrix_equiv _ ha.isHermitian, idTensorMapLM_apply, ← peel_apply,
      stateEntropy_submatrix_equiv _ hh] at hs
    push_cast
    linarith only [hs, h]

/-- No spectator. -/
theorem entropy {T : Channel d} (ht : IsKrausCPTP T) {a b : ℝ} (hl : Line T a b)
    {A : Mat (d ^ n)} (ha : A.PosSemidef) (ta : A.trace = 1) :
    a * (n * Real.log d - stateEntropy A) + n * b ≤
      stateEntropy (power T n A) - stateEntropy A := by
  let e : Unit × Fin (d ^ n) ≃ Fin (d ^ n) := Equiv.uniqueProd _ Unit
  have h := tensorize (n := n) ht hl (ha.submatrix e) (by rw [trace_submatrix_equiv, ta])
  have he : idTensorMap (power T n) (A.submatrix e e) = (power T n A).submatrix e e := rfl
  have hp := (power_channel ht n).map_posSemidef ha
  have hh : partialTraceRight (A.submatrix e e) = (1 : Matrix Unit Unit ℂ) := by
    ext i j
    rw [partialTraceRight_apply, Matrix.one_apply, ite_eq_left (Subsingleton.elim i j)]
    exact ta
  rw [he, stateEntropy_submatrix_equiv _ ha.isHermitian,
    stateEntropy_submatrix_equiv _ hp.isHermitian, hh,
    stateEntropy_eq isHermitian_one, _root_.Entropy.vonNeumannEntropy_of_unique] at h
  simpa using h

/-- State-independent support condition for the tracial reference. -/
theorem tracial_support {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) (h : maxMixed ι *ᵥ v = 0) : A *ᵥ v = 0 := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [maxMixed, smul_mulVec, one_mulVec] at h
  rw [(smul_eq_zero.mp h).resolve_left (inv_ne_zero hn), mulVec_zero]

theorem trace_bound {D : ℕ} [NeZero D] {A : Mat D} (ha : A.PosSemidef) (ta : A.trace = 1) :
    traceNorm (A - maxMixed _) ^ 2 ≤ 2 * (Real.log D - stateEntropy A) := by
  have h := Entropy.pinsker ha ta posSemidef_maxMixed trace_maxMixed (tracial_support A)
  rw [relEntropy_maxMixed ha.isHermitian ta, Fintype.card_fin] at h
  exact h

/-- The trace-norm conclusion of Gottesman's Theorem 15.4 for EntropyFresh.evolve,
including arbitrary intervening unitary gates. -/
theorem controlled_depolarization [NeZero d] {q : ℝ} (hq : 0 ≤ q) (hw : q ≤ 1)
    {U : ℕ → Mat (d ^ n)} (hu : ∀ t, (U t)ᴴ * U t = 1) {A : Mat (d ^ n)}
    (ha : A.PosSemidef) (ta : A.trace = 1) (t : ℕ) :
    traceNorm (evolve d q n U A t - maxMixed _) ^ 2 ≤
      2 * ((1 - q) ^ t * (n * Real.log d - stateEntropy A)) := by
  obtain ⟨hp, he⟩ := evolve_state (NeZero.ne d) hq hw hu ha ta t
  have h := trace_bound hp he
  rw [Nat.cast_pow, Real.log_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (log_sub_entropy_evolve_le hq hw hu ha ta t)
    (by norm_num))

end

end Reliability.Tracial
