/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Sweep.RandomSigns
import QICLean.Analysis.TraceNorm.TraceNormContractivity
import QICLean.Channel.Positive.PureStateTraceNorm

/-!
# Random signs: no memory for `α < 1`

`random_sign_power_law_memory` is a local memory for the toric code (`D = 2`) when the pair terms of
every noise period are `ε s s' g s s' O s s'`, with `|g s s'| ≤ lam (1 + d)^(-α)`, `α > 1 = D / 2`,
and independent uniform signs `ε = ±1` that are new in every period. Here is the converse for
`α < 1`, in the same model.

* `random_sign_no_memory`: **for every `α < 1` and every `lam > 0` there are terms of this class
  (`O s s' = Z_s Z_{s'}`, `g s s' = min lam (1/2) · (1 + d(s, s'))^(-α)`) and, for every `L ≥ 2`, two
  orthogonal code states `ψ` and `Z̄ ψ` such that after one data period of this noise, averaged over
  the signs, every recovery fails for one of them with trace distance at least `(1 - η L) / 2`.**
  Here a recovery is any positive, trace-preserving linear map, and `η L → 0`
  (`tendsto_eta_zero`).

## Proof

The terms commute and are diagonal, so for fixed signs the period multiplies the amplitude of the
basis state `x` by a phase `exp(-i θ_ε(x))`. Averaged over the signs, the entry `(a, b)` of the state
is multiplied by `∏_p cos(g_p (σ_p(a) - σ_p(b)))` (`periodAverage_apply`), where `σ_p = ±1` is the
eigenvalue of `Z_s Z_{s'}`. If `a + b = u`, at least `k (m - k)` factors are `cos(2 g_p)`, where `k`
is the weight of `u` and `m = 2L²`: those of the pairs of data qubits with one qubit in the support
of `u`. Since `Z̄` has even weight, the two averaged states differ only in entries with `u ≠ 0, 𝟙`.
Summing the entries gives `η = 2((1 + q)^m - 1)` with `q = exp(-m c₀)`,
`c₀ = sin²(lam (1 + L)^(-α))`. For `α < 1`, `m c₀ ≥ const · L^(2 - 2α)` grows faster than `log m`,
and `η → 0`. This is the Fourier argument of `docs/research/zero_mean_field.md` §2; it is
elementary.

## What this says and what it does not say

* With `random_sign_power_law_memory` the exponent `D / 2 = 1` is sharp for random signs that are new
  in every period. `α = 1` is open.
* The bound is for the state averaged over the signs. Only the period of the waiting data qubits is
  used; the recovery may know everything else, including the signs of all other periods.
* `g` is the largest coupling of the class for `lam ≤ 1/2`; for larger `lam` the same `g` lies in
  the class.
* For signs fixed in all periods (quasi-static disorder), and for equal signs, nothing is proved.
-/

open Finset Matrix SignExpansions NonMarkovianModel
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

variable {L : ℕ}

/-! ### The operators `Z_s Z_{s'}` -/

section Diagonal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem toMatrix_ofZ (v : ι → F2) :
    Pauli.toMatrix (Pauli.ofZ v) = diagonal fun x => (-1 : ℂ) ^ (v ⬝ᵥ x).val := by
  ext t s
  rw [Pauli.toMatrix_apply, diagonal_apply]
  by_cases h : t = s <;> simp [h]

theorem toMatrix_mul_of_z {P Q : Pauli ι} (hP : P.x = 0 ∧ P.phase = 0) (hQ : Q.x = 0 ∧ Q.phase = 0) :
    Pauli.toMatrix P * Pauli.toMatrix Q = diagonal fun x => (-1 : ℂ) ^ ((P.z + Q.z) ⬝ᵥ x).val := by
  have e : ∀ {R : Pauli ι}, R.x = 0 ∧ R.phase = 0 → R = Pauli.ofZ R.z := fun {R} h =>
    GenPauli.ext (by simp [h.1]) (by simp) (by simp [h.2])
  calc Pauli.toMatrix P * Pauli.toMatrix Q =
      Pauli.toMatrix (Pauli.ofZ P.z) * Pauli.toMatrix (Pauli.ofZ Q.z) := by rw [← e hP, ← e hQ]
    _ = _ := by rw [← map_mul, ← GenPauli.ofZ_add, toMatrix_ofZ]

theorem commute_diagonal {n : Type} [Fintype n] [DecidableEq n] (d d' : n → ℂ) :
    Commute (diagonal d) (diagonal d') := by
  change _ * _ = _ * _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext x; ring

theorem isHermitian_diagonal_sign {n : Type} [DecidableEq n] (k : n → ℕ) :
    (diagonal fun x => (-1 : ℂ) ^ k x).IsHermitian := by
  rw [IsHermitian, diagonal_conjTranspose]
  congr 1; funext x; simp

end Diagonal

/-- The label of `Z` on a location. At a readout it gives the identity. -/
def zLabel : Label := (0, fun _ => 1)

theorem z_wirePauli (s : Slot L) :
    (wirePauli s zLabel).x = 0 ∧ (wirePauli s zLabel).phase = 0 := by
  cases s <;> refine ⟨?_, rfl⟩ <;> funext w <;> rcases w with (w | w) | w <;>
    simp [wirePauli, flipPauli, zLabel]

theorem z_slotData (s : Slot L) :
    (slotData s zLabel).x = 0 ∧ (slotData s zLabel).phase = 0 :=
  ⟨funext fun e => congrFun (z_wirePauli s).1 (Sum.inr e), (z_wirePauli s).2⟩

/-- **The terms `Z_s Z_{s'}`** for all pairs of locations. -/
noncomputable def zErrors : PairErrors L where
  label _ _ := (zLabel, zLabel)
  isHermitian _ _ _ _ := by
    simp only [pairPauli]
    rw [toMatrix_mul_of_z (z_wirePauli _) (z_wirePauli _)]
    exact isHermitian_diagonal_sign _
  commute _ _ _ _ _ _ := by
    simp only [pairPauli]
    rw [toMatrix_mul_of_z (z_wirePauli _) (z_wirePauli _),
      toMatrix_mul_of_z (z_wirePauli _) (z_wirePauli _)]
    exact commute_diagonal _ _
  isHermitian_data _ _ := by
    simp only [pairPauli]
    rw [toMatrix_mul_of_z (z_slotData _) (z_slotData _)]
    exact isHermitian_diagonal_sign _
  commute_data _ _ _ _ := by
    simp only [pairPauli]
    rw [toMatrix_mul_of_z (z_slotData _) (z_slotData _),
      toMatrix_mul_of_z (z_slotData _) (z_slotData _)]
    exact commute_diagonal _ _

/-- The `Z` part of the term of the pair `p` on the data qubits. -/
def pairZ (p : Slot L × Slot L) : Toric.Edge L → F2 :=
  (slotData p.1 zLabel).z + (slotData p.2 zLabel).z

/-- The eigenvalue `±1` of the term of `p` at the basis state `x`. -/
noncomputable def pairSign (p : Slot L × Slot L) (x : Toric.Edge L → F2) : ℝ :=
  (-1) ^ (pairZ p ⬝ᵥ x).val

theorem pairPauli_zErrors (p : Slot L × Slot L) :
    pairPauli slotData (zErrors (L := L)).label p =
      diagonal fun x => ((pairSign p x : ℝ) : ℂ) := by
  show Pauli.toMatrix (slotData p.1 zLabel) * Pauli.toMatrix (slotData p.2 zLabel) = _
  rw [toMatrix_mul_of_z (z_slotData _) (z_slotData _)]
  congr 1; funext x; simp [pairSign, pairZ]

/-! ### The average over the signs -/

/-- The phase of the basis state `x` in the data period for the signs `ε`. -/
noncomputable def phase (g : Slot L → Slot L → ℝ) (ε : Slot L × Slot L → Bool)
    (x : Toric.Edge L → F2) : ℝ :=
  ∑ p ∈ stepPairs L 6, (if ε p then -1 else 1) * g p.1 p.2 * pairSign p x

theorem diagonal_onSystem {n : Type} [DecidableEq n] (d : n → ℂ) :
    onSystem Unit (diagonal d) = diagonal fun q : n × Unit => d q.1 := by
  ext ⟨a, _⟩ ⟨b, _⟩
  simp [onSystem, diagonal_apply]

theorem sum_smul_diagonal {n Q : Type} [DecidableEq n] (s : Finset Q) (c : Q → ℂ)
    (d : Q → n → ℂ) :
    ∑ p ∈ s, c p • diagonal (d p) = diagonal fun x => ∑ p ∈ s, c p * d p x := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, h]

/-- **The data period is diagonal**, with the phases `exp(-i θ_ε(x))`. -/
theorem signEvolution_zErrors (g : Slot L → Slot L → ℝ) (ε : Slot L × Slot L → Bool) :
    signEvolution slotData (zErrors (L := L)).label g 6 ε =
      diagonal fun q => Complex.exp (-(phase g ε q.1 : ℂ) * Complex.I) := by
  rw [signEvolution, timeOrderedExp_const _ zero_le_one, stepExp]
  simp only [pairPauli_zErrors, diagonal_onSystem]
  rw [sum_smul_diagonal, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1; funext q
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul, phase]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  cases ε p <;> simp [sgn] <;> ring

/-- **The state after one data period, averaged over the signs**, for the input `χ` of the data
qubits. The evolution is that of the last period of `randomSignState`. -/
noncomputable def periodAverage (g : Slot L → Slot L → ℝ) (χ : (Toric.Edge L → F2) → ℂ) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  ((2 : ℂ) ^ Fintype.card (Slot L × Slot L))⁻¹ • ∑ ε : Slot L × Slot L → Bool,
    vecMulVec (fun x => (signEvolution slotData (zErrors (L := L)).label g 6 ε *ᵥ
        withBath χ fun _ : Unit => 1) (x, ()))
      (star fun x => (signEvolution slotData (zErrors (L := L)).label g 6 ε *ᵥ
        withBath χ fun _ : Unit => 1) (x, ()))

/-- The average of independent phases `exp(∓ i t_p)` is `∏ cos t_p`. -/
theorem average_phases {Ev : Type} [Fintype Ev] [DecidableEq Ev] (A : Finset Ev) (t : Ev → ℝ) :
    ((2 : ℂ) ^ Fintype.card Ev)⁻¹ * ∑ ε : Ev → Bool,
      ∏ p ∈ A, Complex.exp (-(((if ε p then -1 else 1) * t p : ℝ) : ℂ) * Complex.I) =
        ∏ p ∈ A, ((Real.cos (t p) : ℝ) : ℂ) := by
  set H : Ev → Bool → ℂ := fun p b =>
    if p ∈ A then Complex.exp (-(((if b then -1 else 1) * t p : ℝ) : ℂ) * Complex.I) else 1
  have h1 : ∀ ε : Ev → Bool, ∏ p ∈ A, Complex.exp (-(((if ε p then -1 else 1) * t p : ℝ) : ℂ) *
      Complex.I) = ∏ p, H p (ε p) := fun ε => by
    simp only [H]; rw [prod_ite_mem, univ_inter]
  simp only [h1]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => (univ : Finset Bool)) H, ← card_univ,
    ← prod_const, ← prod_inv_distrib, ← prod_mul_distrib]
  rw [show ∏ p ∈ A, ((Real.cos (t p) : ℝ) : ℂ) = ∏ p, if p ∈ A then ((Real.cos (t p) : ℝ) : ℂ)
    else 1 by rw [prod_ite_mem, univ_inter]]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ A
  · simp only [H, hp, ite_true, Fintype.sum_bool, Bool.false_eq_true, ite_false]
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  · simp only [H, hp, ite_false, Fintype.sum_bool]
    norm_num

/-- **The entries of the average state**: the entry `(a, b)` of `χ χ†` is multiplied by
`∏_p cos(g_p (σ_p(a) - σ_p(b)))`. -/
theorem periodAverage_apply (g : Slot L → Slot L → ℝ) (χ : (Toric.Edge L → F2) → ℂ)
    (a b : Toric.Edge L → F2) :
    periodAverage g χ a b = ((∏ p ∈ stepPairs L 6,
      Real.cos (g p.1 p.2 * (pairSign p a - pairSign p b)) : ℝ) : ℂ) * (χ a * star (χ b)) := by
  have h1 : ∀ (ε : Slot L × Slot L → Bool) (x : Toric.Edge L → F2),
      (signEvolution slotData (zErrors (L := L)).label g 6 ε *ᵥ
        withBath χ fun _ : Unit => 1) (x, ()) =
          Complex.exp (-(phase g ε x : ℂ) * Complex.I) * χ x := fun ε x => by
    rw [signEvolution_zErrors, mulVec_diagonal]
    simp [withBath]
  have h2 : ∀ ε : Slot L × Slot L → Bool,
      Complex.exp (-(phase g ε a : ℂ) * Complex.I) *
        star (Complex.exp (-(phase g ε b : ℂ) * Complex.I)) =
      ∏ p ∈ stepPairs L 6, Complex.exp (-(((if ε p then -1 else 1) *
        (g p.1 p.2 * (pairSign p a - pairSign p b)) : ℝ) : ℂ) * Complex.I) := fun ε => by
    rw [← Complex.exp_sum, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, phase]
    push_cast
    simp only [Finset.sum_mul, neg_mul, mul_neg, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    ring
  rw [periodAverage, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [vecMulVec_apply, Pi.star_apply, h1]
  calc _ = ((2 : ℂ) ^ Fintype.card (Slot L × Slot L))⁻¹ * ∑ ε : Slot L × Slot L → Bool,
        (Complex.exp (-(phase g ε a : ℂ) * Complex.I) *
          star (Complex.exp (-(phase g ε b : ℂ) * Complex.I))) * (χ a * star (χ b)) := by
        congr 1; refine sum_congr rfl fun ε _ => ?_; rw [star_mul']; ring
    _ = _ := by
        simp only [h2]
        rw [← Finset.sum_mul, ← mul_assoc, average_phases, Complex.ofReal_prod]

/-! ### The trace distance by the entries -/

theorem traceNorm_le_sum_norm {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) :
    traceNorm M ≤ ∑ i, ∑ j, ‖M i j‖ := by
  have hM : M = ∑ i, ∑ j, vecMulVec (Pi.single i (M i j)) (star (Pi.single j (1 : ℂ))) := by
    ext a b
    simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
    rw [sum_eq_single a (fun i _ h => by simp [Ne.symm h]) (by simp),
      sum_eq_single b (fun j _ h => by simp [Ne.symm h]) (by simp)]
    simp
  have hsub : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin D) (Fin D) ℂ),
      traceNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, traceNorm (f i) := fun s f =>
    le_sum_of_subadditive _ traceNorm_zero.le traceNorm_add_le s f
  conv_lhs => rw [hM]
  refine (hsub _ _).trans (sum_le_sum fun i _ => (hsub _ _).trans
    (sum_le_sum fun j _ => (traceNorm_vecMulVec_le _ _).trans (le_of_eq ?_)))
  simp [PiLp.toLp_single]

/-- The trace distance is at most half the sum of the norms of the entries of the difference. -/
theorem traceDistance_le_sum_norm {n : Type} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    traceDistance ρ σ ≤ (∑ a, ∑ b, ‖ρ a b - σ a b‖) / 2 := by
  let e := (Fintype.equivFin n).symm
  rw [← traceDistance_submatrix_equiv e hρ hσ, traceDistance_eq_traceNorm]
  refine div_le_div_of_nonneg_right ((traceNorm_le_sum_norm _).trans (le_of_eq ?_)) (by norm_num)
  rw [← e.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  rfl

/-! ### The entries of the difference -/

theorem neg_one_pow_val_add (x y : F2) :
    (-1 : ℝ) ^ (x + y).val = (-1) ^ x.val * (-1) ^ y.val := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 + 1 : F2) = 0 from rfl, show (1 : F2).val = 1 from rfl]; norm_num

theorem pairSign_add (p : Slot L × Slot L) (a u : Toric.Edge L → F2) :
    pairSign p (a + u) = pairSign p a * (-1) ^ (pairZ p ⬝ᵥ u).val := by
  rw [pairSign, pairSign, dotProduct_add, neg_one_pow_val_add]

/-- The factor of the cuts of `u`. -/
noncomputable def cutFactor (g : Slot L → Slot L → ℝ) (u : Toric.Edge L → F2) : ℝ :=
  ∏ p ∈ stepPairs L 6, if pairZ p ⬝ᵥ u = 1 then |Real.cos (2 * g p.1 p.2)| else 1

theorem abs_cos_pairSign (g : Slot L → Slot L → ℝ) (p : Slot L × Slot L)
    (a u : Toric.Edge L → F2) :
    |Real.cos (g p.1 p.2 * (pairSign p a - pairSign p (a + u)))| =
      if pairZ p ⬝ᵥ u = 1 then |Real.cos (2 * g p.1 p.2)| else 1 := by
  rw [pairSign_add]
  rcases F2.eq_zero_or_eq_one (pairZ p ⬝ᵥ u) with h | h
  · rw [h, ite_eq_right (by decide)]; simp
  · rw [h, ite_eq_left rfl, show (1 : F2).val = 1 from rfl]
    rcases neg_one_pow_eq_or ℝ (pairZ p ⬝ᵥ a).val with h1 | h1 <;>
      simp only [pairSign, h1] <;> ring_nf
    · rw [Real.cos_neg]

/-- The data qubits outside the support of `u`. -/
def offSupp (u : Toric.Edge L → F2) : Finset (Toric.Edge L) := univ.filter fun e => u e ≠ 1

/-- The data qubits in the support of `u`. -/
def onSupp (u : Toric.Edge L → F2) : Finset (Toric.Edge L) := univ.filter fun e => u e = 1

theorem pairZ_readIdle (e e' : Toric.Edge L) :
    pairZ (Slot.readIdle e, Slot.readIdle e') = Pi.single e 1 + Pi.single e' 1 := by
  funext f
  simp [pairZ, slotData, wirePauli, zLabel, Toric.Extraction.dataPauli, Toric.Extraction.data,
    Pi.single_apply]

/-- **The number of cut pairs**: at least `k (m - k)`. -/
theorem card_cut_ge (u : Toric.Edge L → F2) :
    #(onSupp u) * #(offSupp u) ≤ #((stepPairs L 6).filter fun p => pairZ p ⬝ᵥ u = 1) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun q => (Slot.readIdle q.1, Slot.readIdle q.2)) ?_ ?_
  · intro q hq
    obtain ⟨h1, h2⟩ := mem_product.1 hq
    have h1' := (mem_filter.1 h1).2
    have h2' : u q.2 = 0 := by
      rcases F2.eq_zero_or_eq_one (u q.2) with h | h
      · exact h
      · exact absurd h (mem_filter.1 h2).2
    refine mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, ?_⟩
    · simp [stepSet, slots_toFinset, stepOf]
    · simp [stepSet, slots_toFinset, stepOf]
    · rw [pairZ_readIdle, add_dotProduct, single_dotProduct, single_dotProduct, h1', h2']
      simp
  · intro q _ q' _ h
    simp only [Prod.mk.injEq, Slot.readIdle.injEq] at h
    exact Prod.ext h.1 h.2

theorem cutFactor_le (g : Slot L → Slot L → ℝ) {c₀ : ℝ} (h0 : 0 ≤ c₀) (hc : ∀ p ∈ stepPairs L 6,
    c₀ ≤ Real.sin (g p.1 p.2) ^ 2) (hg : ∀ p ∈ stepPairs L 6, 0 ≤ g p.1 p.2 ∧ g p.1 p.2 ≤ 1 / 2)
    (u : Toric.Edge L → F2) :
    cutFactor g u ≤ Real.exp (-(2 * c₀ * (#(onSupp u) * #(offSupp u) : ℕ))) := by
  set C := (stepPairs L 6).filter fun p => pairZ p ⬝ᵥ u = 1
  have hr : ∀ p ∈ C, |Real.cos (2 * g p.1 p.2)| ≤ Real.exp (-(2 * c₀)) := fun p hp => by
    have hp' := (mem_filter.1 hp).1
    obtain ⟨h0, h1⟩ := hg p hp'
    have hcos : 0 ≤ Real.cos (2 * g p.1 p.2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    rw [abs_of_nonneg hcos, Real.cos_two_mul, Real.cos_sq']
    have := Real.add_one_le_exp (-(2 * Real.sin (g p.1 p.2) ^ 2))
    have h3 := hc p hp'
    calc _ = -(2 * Real.sin (g p.1 p.2) ^ 2) + 1 := by ring
      _ ≤ _ := this
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  rw [cutFactor, prod_ite, prod_const_one, mul_one]
  calc ∏ p ∈ C, |Real.cos (2 * g p.1 p.2)| ≤ ∏ _p ∈ C, Real.exp (-(2 * c₀)) :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) hr
    _ = Real.exp (-(2 * c₀)) ^ #C := prod_const _
    _ = Real.exp (-(2 * c₀ * (#C : ℕ))) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by
        have h4 : ((#(onSupp u) * #(offSupp u) : ℕ) : ℝ) ≤ (#C : ℝ) := by
          exact_mod_cast card_cut_ge (L := L) u
        nlinarith)

theorem cutFactor_nonneg (g : Slot L → Slot L → ℝ) (u : Toric.Edge L → F2) :
    0 ≤ cutFactor g u :=
  prod_nonneg fun p _ => by split_ifs <;> positivity

theorem isHermitian_periodAverage (g : Slot L → Slot L → ℝ) (χ : (Toric.Edge L → F2) → ℂ) :
    (periodAverage g χ).IsHermitian := by
  ext a b
  rw [conjTranspose_apply, periodAverage_apply, periodAverage_apply, star_mul', star_mul',
    star_star, Complex.star_def, Complex.conj_ofReal]
  rw [show (∏ p ∈ stepPairs L 6, Real.cos (g p.1 p.2 * (pairSign p b - pairSign p a))) =
      ∏ p ∈ stepPairs L 6, Real.cos (g p.1 p.2 * (pairSign p a - pairSign p b)) from
    prod_congr rfl fun p _ => by
      rw [show g p.1 p.2 * (pairSign p b - pairSign p a) =
        -(g p.1 p.2 * (pairSign p a - pairSign p b)) by ring, Real.cos_neg]]
  ring

theorem sum_norm_mul_le {ψ : (Toric.Edge L → F2) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (u : Toric.Edge L → F2) : ∑ a, ‖ψ a‖ * ‖ψ (a + u)‖ ≤ 1 := by
  have h1 : ∑ a, ‖ψ a‖ ^ 2 = 1 := by
    rw [dotProduct] at hψ
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul'] at hψ
    exact_mod_cast hψ
  have h2 : ∑ a, ‖ψ (a + u)‖ ^ 2 = 1 := by
    rw [← h1]; exact Fintype.sum_equiv (Equiv.addRight u) _ _ fun _ => rfl
  calc ∑ a, ‖ψ a‖ * ‖ψ (a + u)‖ ≤ ∑ a, (‖ψ a‖ ^ 2 + ‖ψ (a + u)‖ ^ 2) / 2 :=
        sum_le_sum fun a _ => by nlinarith [sq_nonneg (‖ψ a‖ - ‖ψ (a + u)‖)]
    _ = 1 := by rw [← sum_div, sum_add_distrib, h1, h2]; norm_num

/-- **The two average states differ by the cut factors** of the `u` that anticommute with `Z^z`.
-/
theorem traceDistance_periodAverage_le (g : Slot L → Slot L → ℝ) {ψ : (Toric.Edge L → F2) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (z : Toric.Edge L → F2) :
    traceDistance (periodAverage g ψ) (periodAverage g (Pauli.toMatrix (Pauli.ofZ z) *ᵥ ψ)) ≤
      ∑ u, if z ⬝ᵥ u = 1 then cutFactor g u else 0 := by
  set φ := Pauli.toMatrix (Pauli.ofZ z) *ᵥ ψ
  have hφ : ∀ x, φ x = (((-1 : ℝ) ^ (z ⬝ᵥ x).val : ℝ) : ℂ) * ψ x := fun x => by
    simp only [φ, toMatrix_ofZ, mulVec_diagonal]; push_cast; rfl
  set w : (Toric.Edge L → F2) → ℝ := fun u => if z ⬝ᵥ u = 1 then 2 * cutFactor g u else 0
  have hw0 : ∀ u, 0 ≤ w u := fun u => by
    simp only [w]; split_ifs
    · exact mul_nonneg zero_le_two (cutFactor_nonneg g u)
    · exact le_rfl
  have hent : ∀ a u, ‖periodAverage g ψ a (a + u) - periodAverage g φ a (a + u)‖ =
      w u * (‖ψ a‖ * ‖ψ (a + u)‖) := by
    intro a u
    rw [periodAverage_apply, periodAverage_apply, hφ, hφ]
    set c := ∏ p ∈ stepPairs L 6, Real.cos (g p.1 p.2 * (pairSign p a - pairSign p (a + u)))
    have hc : |c| = cutFactor g u := by
      rw [abs_prod]; exact prod_congr rfl fun p _ => abs_cos_pairSign g p a u
    have hs : (-1 : ℝ) ^ (z ⬝ᵥ a).val * (-1) ^ (z ⬝ᵥ (a + u)).val = (-1) ^ (z ⬝ᵥ u).val := by
      rw [dotProduct_add, neg_one_pow_val_add, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, one_mul]
    have hd : (c : ℂ) * (ψ a * star (ψ (a + u))) -
        (c : ℂ) * ((((-1 : ℝ) ^ (z ⬝ᵥ a).val : ℝ) : ℂ) * ψ a *
          star ((((-1 : ℝ) ^ (z ⬝ᵥ (a + u)).val : ℝ) : ℂ) * ψ (a + u))) =
        (c : ℂ) * (ψ a * star (ψ (a + u))) * (1 - (((-1 : ℝ) ^ (z ⬝ᵥ u).val : ℝ) : ℂ)) := by
      rw [← hs, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [hd, norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, hc]
    simp only [w]
    rcases F2.eq_zero_or_eq_one (z ⬝ᵥ u) with h | h
    · rw [h, ite_eq_right (by decide)]; simp
    · rw [h, ite_eq_left rfl, show (1 : F2).val = 1 from rfl]
      norm_num; ring
  refine (traceDistance_le_sum_norm (isHermitian_periodAverage g ψ)
    (isHermitian_periodAverage g φ)).trans ?_
  have hsum : ∑ a, ∑ b, ‖periodAverage g ψ a b - periodAverage g φ a b‖ =
      ∑ u, w u * ∑ a, ‖ψ a‖ * ‖ψ (a + u)‖ := by
    calc _ = ∑ a, ∑ u, ‖periodAverage g ψ a (a + u) - periodAverage g φ a (a + u)‖ :=
          sum_congr rfl fun a _ => (Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ => rfl).symm
      _ = _ := by simp only [hent]; rw [sum_comm]; simp only [mul_sum]
  rw [hsum, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), sum_mul]
  refine sum_le_sum fun u _ => ?_
  calc w u * ∑ a, ‖ψ a‖ * ‖ψ (a + u)‖ ≤ w u * 1 :=
        mul_le_mul_of_nonneg_left (sum_norm_mul_le hψ u) (hw0 u)
    _ = _ := by simp only [w]; split_ifs <;> ring

/-! ### The sum over the cuts -/

theorem card_onSupp_add (u : Toric.Edge L → F2) :
    #(onSupp u) + #(offSupp u) = Fintype.card (Toric.Edge L) :=
  card_filter_add_card_filter_not _

theorem exp_cut_le {c₀ : ℝ} (h0 : 0 ≤ c₀) {k j : ℕ} :
    Real.exp (-(2 * c₀ * ((k * j : ℕ) : ℝ))) ≤
      Real.exp (-(c₀ * ((k + j : ℕ) : ℝ))) ^ k + Real.exp (-(c₀ * ((k + j : ℕ) : ℝ))) ^ j := by
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  push_cast
  rcases le_total k j with h | h
  · have h' : (k : ℝ) ≤ j := by exact_mod_cast h
    refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    nlinarith [mul_nonneg h0 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · have h' : (j : ℝ) ≤ k := by exact_mod_cast h
    refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
    nlinarith [mul_nonneg h0 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

theorem sum_pow_card_filter (q : ℝ) (P : F2 → Prop) [DecidablePred P] :
    ∑ u : Toric.Edge L → F2, q ^ #(univ.filter fun e => P (u e)) =
      (∑ b : F2, if P b then q else 1) ^ Fintype.card (Toric.Edge L) := by
  have h1 : ∀ u : Toric.Edge L → F2, q ^ #(univ.filter fun e => P (u e)) =
      ∏ e, if P (u e) then q else 1 := fun u => by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  simp only [h1]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => (univ : Finset F2))
    (fun _ b => if P b then q else 1), prod_const, card_univ]

theorem sum_F2 (h : F2 → ℝ) : ∑ b : F2, h b = h 0 + h 1 := by
  rw [show (univ : Finset F2) = {0, 1} by decide, sum_pair (by decide)]

/-- **The sum over the cuts.** -/
theorem sum_cut_le {c₀ : ℝ} (h0 : 0 ≤ c₀) {z : Toric.Edge L → F2} (hz : ∑ e, z e = 0) :
    (∑ u : Toric.Edge L → F2, if z ⬝ᵥ u = 1 then
      Real.exp (-(2 * c₀ * ((#(onSupp u) * #(offSupp u) : ℕ) : ℝ))) else 0) ≤
      2 * ((1 + Real.exp (-(c₀ * Fintype.card (Toric.Edge L)))) ^ Fintype.card (Toric.Edge L) - 1) := by
  set m := Fintype.card (Toric.Edge L)
  set q := Real.exp (-(c₀ * m))
  set A : (Toric.Edge L → F2) → ℝ := fun u => q ^ #(onSupp u)
  set B : (Toric.Edge L → F2) → ℝ := fun u => q ^ #(offSupp u)
  have hA : ∑ u, A u = (1 + q) ^ m := by
    simp only [A, onSupp]
    rw [sum_pow_card_filter q (fun b => b = 1), sum_F2]
    congr 1
  have hB : ∑ u, B u = (1 + q) ^ m := by
    simp only [B, offSupp]
    rw [sum_pow_card_filter q (fun b => b ≠ 1), sum_F2]
    congr 1; simp [add_comm]
  have hA0 : A 0 = 1 := by simp [A, onSupp]
  have hB1 : B (fun _ => 1) = 1 := by simp [B, offSupp]
  have hterm : ∀ u, (if z ⬝ᵥ u = 1 then
      Real.exp (-(2 * c₀ * ((#(onSupp u) * #(offSupp u) : ℕ) : ℝ))) else 0) ≤
      (if u = 0 then 0 else A u) + (if u = fun _ => 1 then 0 else B u) := by
    intro u
    split_ifs with h1 h2 h3 h3
    · rw [h2, dotProduct_zero] at h1; exact absurd h1 (by decide)
    · rw [h2, dotProduct_zero] at h1; exact absurd h1 (by decide)
    · rw [h3] at h1
      have : z ⬝ᵥ (fun _ => (1 : F2)) = 0 := by simp [dotProduct, hz]
      rw [this] at h1; exact absurd h1 (by decide)
    · have h4 := exp_cut_le h0 (k := #(onSupp u)) (j := #(offSupp u))
      rw [card_onSupp_add] at h4
      simpa [A, B, q, m] using h4
    · positivity
    · positivity
    · positivity
    · positivity
  have hsplit : ∀ (F : (Toric.Edge L → F2) → ℝ) (v : Toric.Edge L → F2),
      ∑ u, (if u = v then 0 else F u) = ∑ u, F u - F v := fun F v => by
    have h : ∀ u, (if u = v then 0 else F u) = F u - if u = v then F u else 0 := fun u => by
      split_ifs <;> simp
    simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  refine (sum_le_sum fun u _ => hterm u).trans (le_of_eq ?_)
  rw [sum_add_distrib, hsplit, hsplit, hA, hB, hA0, hB1]
  ring

/-! ### Two orthogonal code states -/

open scoped ComplexOrder in
/-- There is a code state `ψ` such that `Z̄ ψ` is a code state orthogonal to `ψ`, where `Z̄ = Z^z`
is a logical operator of even weight `2L` (a loop of both windings). -/
theorem exists_logical_phase (hL : 2 ≤ L) : ∃ (z : Toric.Edge L → F2)
    (ψ : (Toric.Edge L → F2) → ℂ), ∑ e, z e = 0 ∧ ψ ∈ (toricCode L hL).toStabCode.codeSpace ∧
      Pauli.toMatrix (Pauli.ofZ z) *ᵥ ψ ∈ (toricCode L hL).toStabCode.codeSpace ∧
      star ψ ⬝ᵥ ψ = 1 ∧
      star (Pauli.toMatrix (Pauli.ofZ z) *ᵥ ψ) ⬝ᵥ (Pauli.toMatrix (Pauli.ofZ z) *ᵥ ψ) = 1 ∧
      star ψ ⬝ᵥ (Pauli.toMatrix (Pauli.ofZ z) *ᵥ ψ) = 0 := by
  classical
  let o : Toric.Site L := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let x := Toric.dualLoops o (1, 0)
  let z := Toric.loops o (1, 1)
  have hz : ∑ e, z e = 0 := by
    have h2 : ∀ a : F2, a + a = 0 := by decide
    rw [Fintype.sum_sum_type]
    convert h2 (∑ q : Toric.Site L, if q.2 = o.2 then (1 : F2) else 0) using 2
    · exact sum_congr rfl fun q _ => by simp [z, Toric.loops]
    · rw [← (Equiv.prodComm _ _).sum_comp]
      exact sum_congr rfl fun q _ => by simp [z, Toric.loops, o]
  have hcode : ∀ {P : Pauli (Toric.Edge L)}, Pauli.syndrome (Toric.checks hL) P = 0 →
      ∀ {φ}, φ ∈ (toricCode L hL).toStabCode.codeSpace →
        Pauli.toMatrix P *ᵥ φ ∈ (toricCode L hL).toStabCode.codeSpace := by
    intro P hP φ hφ
    rw [← (Toric.checks_generate hL).syndromeSpace_zero] at hφ ⊢
    simpa [hP] using Pauli.toMatrix_mulVec_mem_syndromeSpace P hφ
  have hX : Pauli.syndrome (Toric.checks hL) (Pauli.ofX x) = 0 := by
    rw [Toric.syndrome_checks]
    funext a
    rcases a with a | a
    · simp
    · simp [x, Toric.plaquetteBoundary, Toric.dualLoops, Toric.boundary_loops]
  have hZ : Pauli.syndrome (Toric.checks hL) (Pauli.ofZ z) = 0 := by
    rw [Toric.syndrome_checks]
    funext a
    rcases a with a | a
    · simp [z, Toric.boundary_loops]
    · simp [Toric.plaquetteBoundary, Toric.dualChain, Toric.boundary]
  -- an eigenvector of the logical `X`
  let M : Unit → Pauli (Toric.Edge L) := fun _ => Pauli.ofX x
  obtain ⟨φ, hφ, hφ0, s, hs⟩ : ∃ φ ∈ (toricCode L hL).toStabCode.codeSpace, φ ≠ 0 ∧
      ∃ s, φ ∈ Pauli.syndromeSpace M s := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (toricCode L hL).toStabCode.codeSpace_ne_bot
    set Xm := Pauli.toMatrix (Pauli.ofX x)
    have hXX : Xm *ᵥ Xm *ᵥ v = v := by
      rw [mulVec_mulVec, ← map_mul, ← GenPauli.ofX_add, F2.vec_add_self, GenPauli.ofX_zero,
        map_one, one_mulVec]
    by_cases h : v + Xm *ᵥ v = 0
    · refine ⟨v, hv, hv0, 1, fun _ => ?_⟩
      change Xm *ᵥ v = _
      rw [eq_neg_of_add_eq_zero_right h]
      simp [show (1 : F2).val = 1 from rfl]
    · refine ⟨v + Xm *ᵥ v, Submodule.add_mem _ hv (hcode hX hv), h, 0, fun _ => ?_⟩
      change Xm *ᵥ (v + Xm *ᵥ v) = _
      rw [mulVec_add, hXX, add_comm]
      simp
  obtain ⟨c, hc⟩ : ∃ c : ℂ, star (c • φ) ⬝ᵥ (c • φ) = 1 := by
    have h1 : 0 < star φ ⬝ᵥ φ := dotProduct_star_self_pos_iff.2 hφ0
    obtain ⟨h2, h3⟩ := Complex.pos_iff.1 h1
    refine ⟨((√(star φ ⬝ᵥ φ).re)⁻¹ : ℝ), ?_⟩
    have h4 : star φ ⬝ᵥ φ = ((star φ ⬝ᵥ φ).re : ℂ) := Complex.ext rfl (by simpa using h3.symm)
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, h4, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, ← mul_inv, Real.mul_self_sqrt h2.le, inv_mul_cancel₀ h2.ne']
    rfl
  have hψs := Submodule.smul_mem _ c hs
  refine ⟨z, c • φ, hz, Submodule.smul_mem _ c hφ, hcode hZ (Submodule.smul_mem _ c hφ), hc, ?_, ?_⟩
  · have hU := (Unitary.mem_iff.1 (Pauli.toMatrix_mem_unitaryGroup (Pauli.ofZ z))).1
    rw [star_eq_conjTranspose] at hU
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec, hc]
  · refine Pauli.star_dotProduct_eq_zero_of_mem_syndromeSpace (M := M) (s := s)
      (s' := s + Pauli.syndrome M (Pauli.ofZ z)) (fun _ => ?_) ?_ hψs
      (Pauli.toMatrix_mulVec_mem_syndromeSpace _ hψs)
    · rw [Pauli.isHermitian_iff_phase]; simp [M]
    · intro h
      have h1 : Pauli.syndrome M (Pauli.ofZ z) () = 0 := by
        have := congrFun h ()
        simpa using this
      have h2 : x ⬝ᵥ z = 1 := by
        rw [Toric.dualLoops_dotProduct_loops]; simp
      rw [Pauli.syndrome_apply] at h1
      have h3 : x ⬝ᵥ z = 0 ∨ z ⬝ᵥ x = 0 := by
        simp [M, Symp.form_apply] at h1
        exact .inl h1
      rcases h3 with h3 | h3
      · rw [h2] at h3; exact absurd h3 (by decide)
      · rw [dotProduct_comm, h2] at h3; exact absurd h3 (by decide)

/-! ### Recoveries -/

/-- **A positive, trace-preserving map does not increase the trace distance** (Wolf, Theorem 8.16,
through `traceNorm_map_le_of_positive_of_tracePreserving`), on any finite basis. It also maps
Hermitian matrices to Hermitian matrices. -/
theorem traceDistance_map_le {n : Type} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (hpos : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef →
      (R ρ).PosSemidef) (htr : ∀ ρ : Matrix n n ℂ, (R ρ).trace = ρ.trace) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    (R ρ).IsHermitian ∧ traceDistance (R ρ) (R σ) ≤ traceDistance ρ σ := by
  let e := Fintype.equivFin n
  let r : Matrix n n ℂ ≃ₗ[ℂ] Matrix (Fin _) (Fin _) ℂ := reindexLinearEquiv ℂ ℂ e e
  let T := r.toLinearMap ∘ₗ R ∘ₗ r.symm.toLinearMap
  have hT : ∀ X, T X = (R (X.submatrix e e)).submatrix e.symm e.symm := fun X => rfl
  have hTpos : ∀ X : Matrix (Fin _) (Fin _) ℂ, X.PosSemidef → (T X).PosSemidef :=
    fun X hX => by rw [hT]; exact (hpos _ (hX.submatrix e)).submatrix e.symm
  have hTtr : ∀ X : Matrix (Fin _) (Fin _) ℂ, (T X).trace = X.trace := fun X => by
    rw [hT, trace_submatrix_equiv, htr, trace_submatrix_equiv]
  have hback : ∀ X : Matrix n n ℂ, R X = (T (X.submatrix e.symm e.symm)).submatrix e e :=
    fun X => by rw [hT]; ext; simp
  have hH : ∀ X : Matrix n n ℂ, X.IsHermitian → (R X).IsHermitian := fun X hX => by
    rw [hback]
    exact (isHermitian_map_of_positive hTpos ((isHermitian_submatrix_equiv e.symm).2 hX)).submatrix e
  refine ⟨hH ρ hρ, ?_⟩
  have h1 := traceDistance_submatrix_equiv e.symm (hH ρ hρ) (hH σ hσ)
  have h2 := traceDistance_submatrix_equiv e.symm hρ hσ
  rw [← h1, ← h2, traceDistance_eq_traceNorm, traceDistance_eq_traceNorm]
  have h3 : (R ρ).submatrix e.symm e.symm - (R σ).submatrix e.symm e.symm =
      T (ρ.submatrix e.symm e.symm - σ.submatrix e.symm e.symm) := by
    rw [map_sub, hT, hT]; simp
  rw [h3]
  exact div_le_div_of_nonneg_right (traceNorm_map_le_of_positive_of_tracePreserving hTpos hTtr
    ((hρ.submatrix e.symm).sub (hσ.submatrix e.symm))) (by norm_num)

end LocalDecoder.Sweep.Circuit
