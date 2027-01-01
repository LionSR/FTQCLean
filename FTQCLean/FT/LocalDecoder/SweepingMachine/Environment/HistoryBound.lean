/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.HistoryEval
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.TwoSidedTrace

/-!
# The decoupled bath is a contraction

The state of pairs of histories of the circuit, with a kernel that is realized by unitaries on an
environment and a unit vector, restricted to the fault paths that contain `Q` on the ket and `Q'`
on the bra, has trace norm at most `p ^ #Q · p ^ #Q'`
(`docs/research/baths/noncommuting_bath_proof.md`, Lemma 5). The kernel needs to be realized only on
the words of the circuit, which list its periods once each (`msupp_histPaths`). No positivity of the
kernel is used beyond the realization.

* `gammaForm_congr`, `pairHist_congr`: only the words of the support enter.
* `pairHist_realized₂`: **a kernel realized by two evaluations is a state of pairs of vectors.**
* `traceNorm_pathPairs_le`: **the contraction bound.**
-/

open Finset Matrix HistoryState PathTotals LocalFamilies PeriodAmplitudes BathFamilies
  BathAmplitudes

namespace HistoryState

variable {α : Type*} {P : Type*} {per : α → P}

open LocalDecoder.Sweep.Circuit in
theorem gammaForm_congr {Γ Γ' : FreeMonoid α → FreeMonoid α → ℂ} {a' a : Hist α}
    {ps' ps : List P} (ha' : Supp per ps' a') (ha : Supp per ps a)
    (h : ∀ w w', w.toList.map per = ps → w'.toList.map per = ps' → Γ w w' = Γ' w w') :
    gammaForm Γ a' a = gammaForm Γ' a' a := by
  unfold gammaForm
  refine Finsupp.sum_congr fun w' hw' => Finsupp.sum_congr fun w hw => ?_
  rw [h w w' (ha w hw) (ha' w' hw')]

open LocalDecoder.Sweep.Circuit in
/-- **Only the words of the support enter the state of pairs of histories.** -/
theorem pairHist_congr {K N M : Type*} [Fintype K] [Fintype M]
    {Γ Γ' : FreeMonoid α → FreeMonoid α → ℂ} {A A' : K → Matrix N M (Hist α)} {ps ps' : List P}
    (hA : ∀ k, MSupp per ps (A k)) (hA' : ∀ k, MSupp per ps' (A' k))
    (h : ∀ w w', w.toList.map per = ps → w'.toList.map per = ps' → Γ w w' = Γ' w w')
    (v : M → ℂ) : pairHist Γ A A' v = pairHist Γ' A A' v := by
  unfold pairHist
  refine sum_congr rfl fun k _ => ?_
  ext y y'
  simp only [of_apply]
  exact sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by
    rw [gammaForm_congr (hA' k y' x') (hA k y x) h]

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The form of a kernel realized by two evaluations. -/
theorem gammaForm_realized₂ (φ φ' : Hist α →ₐ[ℂ] Matrix E E ℂ) (Ω : E → ℂ) (a' a : Hist α) :
    gammaForm (fun w w' => star (φ' (MonoidAlgebra.of ℂ _ w') *ᵥ Ω) ⬝ᵥ
      (φ (MonoidAlgebra.of ℂ _ w) *ᵥ Ω)) a' a = star (φ' a' *ᵥ Ω) ⬝ᵥ (φ a *ᵥ Ω) := by
  rw [hom_apply φ' a', hom_apply φ a, gammaForm]
  simp only [Finsupp.sum, Matrix.sum_mulVec, smul_mulVec, star_sum, star_smul, sum_dotProduct,
    dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w' _ => sum_congr rfl fun w _ => ?_
  ring

/-- **A kernel realized by two evaluations gives a state of pairs of vectors.** -/
theorem pairHist_realized₂ {K N M : Type*} [Fintype K] [Fintype M]
    (φ φ' : Hist α →ₐ[ℂ] Matrix E E ℂ) (Ω : E → ℂ) (A A' : K → Matrix N M (Hist α))
    (v : M → ℂ) :
    pairHist (fun w w' => star (φ' (MonoidAlgebra.of ℂ _ w') *ᵥ Ω) ⬝ᵥ
      (φ (MonoidAlgebra.of ℂ _ w) *ᵥ Ω)) A A' v =
      ∑ q : K × E, vecMulVec (realVec φ Ω A v q) (star (realVec φ' Ω A' v q)) := by
  have key : ∀ (a b : M → E → ℂ), ∑ e, (∑ x, v x * a x e) * star (∑ x', v x' * b x' e) =
      ∑ x, ∑ x', (v x * star (v x')) * ∑ e, star (b x' e) * a x e := by
    intro a b
    simp only [star_sum, star_mul']
    simp only [Finset.sum_mul_sum]
    conv_rhs => simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun x' _ => sum_congr rfl fun e _ => by ring
  rw [pairHist, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  ext y y'
  simp only [of_apply, gammaForm_realized₂, Matrix.sum_apply, vecMulVec_apply, realVec,
    Pi.star_apply]
  rw [key (fun x e => (φ (A k y x) *ᵥ Ω) e) (fun x e => (φ' (A' k y' x) *ᵥ Ω) e)]
  rfl

end HistoryState

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot prepK readK matchK dataOperator recordEquiv)

variable {L T : ℕ}

theorem msupp_symPaths {α : Type*} {per : α → Fin T × ℕ} : ∀ {T' : ℕ} {φ : Fin T' → Fin T}
    {P : Fin T' → ℕ → Finset (Slot L) → Matrix (Bits L × Unit) (Bits L × Unit) (Hist α)}
    {PD : Fin T' → Finset (Slot L) →
      Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) (Hist α)},
    (∀ t k Φ, MSupp per [(φ t, k)] (P t k Φ)) → (∀ t Φ, MSupp per [] (PD t Φ)) →
    ∀ (Φ : Finset (Fin T' × Slot L)) (rs : Fin (T' + 1) → Anc L → F2),
      MSupp per (canon φ) (symPaths P PD Φ rs)
  | 0, _, _, _, _, _, _, rs => by simpa [canon, symPaths] using msupp_ideal (per := per) _
  | _ + 1, φ, P, PD, hP, hD, Φ, rs => by
    rw [symPaths, canon]
    exact msupp_mul (msupp_symPaths (φ := fun t => φ t.succ) (fun t k Φ => hP t.succ k Φ)
      (fun t Φ => hD t.succ Φ) _ _) (msupp_symRound (fun k => hP 0 k _) (hD 0 _) _)

/-- **The words of the components of the circuit of histories list its periods.** -/
theorem msupp_histPaths {p : ℝ} {F G : Fin T → Finset (Slot L)}
    (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t)) (Φ : Finset (Fin T × Slot L))
    (rs : Fin (T + 1) → Anc L → F2) :
    MSupp letterPer (canon fun t => t) (histPaths N Φ rs) :=
  msupp_symPaths (fun t k _ => msupp_mul (fun _ _ => supp_algebraMap _) (msupp_letterMat t k))
    (fun _ _ _ _ => supp_algebraMap _) Φ rs

variable [NeZero L]

/-- **The sum of the components of the paths that contain `Q`, after the correction.** -/
noncomputable def corrPaths {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (Q : Finset (Fin T × Slot L)) (rs : Fin (T + 1) → Anc L → F2) :
    Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) (Hist (Letter L T)) :=
  ideal (R := Hist (Letter L T)) (Pauli.toMatrix (correction M ℓ T (List.ofFn rs))) *
    ∑ Φ ∈ (univ \ forcedLocs F).powerset with Q ⊆ Φ, histPaths N Φ rs

theorem msupp_corrPaths {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (Q : Finset (Fin T × Slot L)) (rs : Fin (T + 1) → Anc L → F2) :
    MSupp letterPer (canon fun t => t) (corrPaths M ℓ N Q rs) := by
  unfold corrPaths
  refine msupp_mul (ps := []) (msupp_ideal _) fun i j => ?_
  rw [Matrix.sum_apply]
  exact supp_sum _ fun Φ _ => msupp_histPaths N Φ rs i j

/-- The data block of a matrix over the data and a trivial environment. -/
def red {N : Type} (X : Matrix (N × Unit) (N × Unit) ℂ) : Matrix N N ℂ :=
  fun y y' => X (y, ()) (y', ())

theorem flat_sum {E : Type} {n m ι : Type} (s : Finset ι)
    (M : ι → Matrix (n × Unit) (m × Unit) (Matrix E E ℂ)) :
    flat (∑ i ∈ s, M i) = ∑ i ∈ s, flat (M i) := by
  ext i j
  simp only [flat, Matrix.sum_apply]

/-- **The vectors of a realized kernel are those of the flattened evaluated circuit.** -/
theorem realVec_eq {E : Type} [Fintype E] [DecidableEq E] {α : Type*} {N : Type} [Fintype N]
    (φ : Hist α →ₐ[ℂ] Matrix E E ℂ) (Ω : E → ℂ) {K : Type}
    (A : K → Matrix (N × Unit) (N × Unit) (Hist α)) (ψ : N → ℂ) (q : K × E) (y : N) :
    realVec φ Ω A (withBath ψ fun _ => 1) q (y, ()) =
      (flat ((A q.1).map φ) *ᵥ withBath ψ Ω) (y, q.2) := by
  simp only [realVec, mulVec, dotProduct, Fintype.sum_prod_type, withBath, flat, map_apply,
    Fintype.univ_unit, sum_singleton, mul_one]
  simp only [mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun e _ => by ring

/-- Evaluated by unitaries and flattened, the corrected sum of the paths is that of the dressed
noise. -/
theorem flat_corrPaths {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    {E : Type} [Fintype E] [DecidableEq E] (φ : Letter L T → Matrix E E ℂ)
    (hφ : ∀ a, φ a ∈ unitary (Matrix E E ℂ)) (Q : Finset (Fin T × Slot L))
    (rs : Fin (T + 1) → Anc L → F2) :
    flat ((corrPaths M ℓ N Q rs).map (letterEv φ)) =
      onSystem E (Pauli.toMatrix (correction M ℓ T (List.ofFn rs))) *
        ∑ Φ ∈ (univ \ forcedLocs F).powerset with Q ⊆ Φ,
          insPaths (fun t => ((N t).lift (E := E)).dress (fun k => dressing k fun τ => φ (t, k, τ))
            (fun k _ => dressing_mem k _) (fun k _ => dressing_preserves k fun _ => hφ _))
            Φ rs := by
  unfold corrPaths
  rw [map_mul_hom, flat_mul, map_ideal_hom, flat_ideal]
  congr 1
  have e : (∑ Φ ∈ (univ \ forcedLocs F).powerset with Q ⊆ Φ, histPaths N Φ rs).map
      (letterEv φ) = ∑ Φ ∈ (univ \ forcedLocs F).powerset with Q ⊆ Φ,
        (histPaths N Φ rs).map (letterEv φ) := by
    ext i j
    simp only [map_apply, Matrix.sum_apply, map_sum]
  rw [e, flat_sum]
  exact sum_congr rfl fun Φ _ => flat_histPaths N φ hφ Φ rs

/-- The squared norm of the vectors of the realized circuit, restricted to the paths that contain
`Q`, is at most `p ^ (2 #Q)`. -/
theorem nsq_realVec_le {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    {E : Type} [Fintype E] [DecidableEq E] (φ : Letter L T → Matrix E E ℂ)
    (hφ : ∀ a, φ a ∈ unitary (Matrix E E ℂ)) (Ω : E → ℂ) (hΩ : star Ω ⬝ᵥ Ω = 1)
    {Q : Finset (Fin T × Slot L)} (hQ : Q ⊆ univ \ forcedLocs F) (ψ : (Toric.Edge L → F2) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    0 ≤ p ^ #Q ∧ nsq (fun (q : (Fin (T + 1) → Anc L → F2) × E) y =>
      realVec (letterEv φ) Ω (corrPaths M ℓ N Q) (withBath ψ fun _ => 1) q (y, ())) ≤
        (p ^ #Q) ^ 2 := by
  have hb := (insPaths_amplitudes fun t => ((N t).lift (E := E)).dress
    (fun k => dressing k fun τ => φ (t, k, τ)) (fun k _ => dressing_mem k _)
    (fun k _ => dressing_preserves k fun _ => hφ _)).bounded Q hQ
  refine ⟨hb.1, ?_⟩
  have h1 := hb.2 (withBath ψ Ω)
  rw [withBath_dotProduct hψ hΩ, Complex.one_re, mul_one] at h1
  simp only [realVec_eq]
  rw [nsq_slice (fun rs => flat ((corrPaths M ℓ N Q rs).map (letterEv φ)) *ᵥ withBath ψ Ω)]
  simp only [flat_corrPaths M ℓ N φ hφ Q]
  rw [nsq_correction]
  exact h1

/-- **The decoupled bath is a contraction** (`docs/research/baths/noncommuting_bath_proof.md`,
Lemma 5). If the kernel `Γ` is realized on the words of the circuit by unitary letters `φ` (ket)
and `φ'` (bra) and a unit vector `Ω`, the state of pairs of histories of the paths that contain
`Q` on the ket and `Q'` on the bra has trace norm at most `p ^ #Q · p ^ #Q'`. -/
theorem traceNorm_corrPairs_le {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    {E : Type} [Fintype E] [DecidableEq E] (φ φ' : Letter L T → Matrix E E ℂ)
    (hφ : ∀ a, φ a ∈ unitary (Matrix E E ℂ)) (hφ' : ∀ a, φ' a ∈ unitary (Matrix E E ℂ))
    (Ω : E → ℂ) (hΩ : star Ω ⬝ᵥ Ω = 1) {Γ : FreeMonoid (Letter L T) → FreeMonoid (Letter L T) → ℂ}
    (hΓ : ∀ w w', w.toList.map letterPer = canon (fun t => t) →
      w'.toList.map letterPer = canon (fun t => t) →
        Γ w w' = star (letterEv φ' (MonoidAlgebra.of ℂ _ w') *ᵥ Ω) ⬝ᵥ
          (letterEv φ (MonoidAlgebra.of ℂ _ w) *ᵥ Ω))
    {Q Q' : Finset (Fin T × Slot L)} (hQ : Q ⊆ univ \ forcedLocs F)
    (hQ' : Q' ⊆ univ \ forcedLocs F) (ψ : (Toric.Edge L → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    rectangularTraceNorm (red (pairHist Γ (corrPaths M ℓ N Q) (corrPaths M ℓ N Q')
      (withBath ψ fun _ => 1))) ≤ p ^ #Q * p ^ #Q' := by
  rw [pairHist_congr (fun rs => msupp_corrPaths M ℓ N Q rs) (fun rs => msupp_corrPaths M ℓ N Q' rs)
    hΓ, pairHist_realized₂]
  set u := fun (q : (Fin (T + 1) → Anc L → F2) × E) y =>
    realVec (letterEv φ) Ω (corrPaths M ℓ N Q) (withBath ψ fun _ => 1) q (y, ())
  set u' := fun (q : (Fin (T + 1) → Anc L → F2) × E) y =>
    realVec (letterEv φ') Ω (corrPaths M ℓ N Q') (withBath ψ fun _ => 1) q (y, ())
  have e : red (∑ q, vecMulVec (realVec (letterEv φ) Ω (corrPaths M ℓ N Q)
      (withBath ψ fun _ => 1) q) (star (realVec (letterEv φ') Ω (corrPaths M ℓ N Q')
        (withBath ψ fun _ => 1) q))) = ∑ q, vecMulVec (u q) (star (u' q)) := by
    ext y y'
    simp only [red, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, u, u']
  rw [e]
  obtain ⟨h0, h1⟩ := nsq_realVec_le M ℓ N φ hφ Ω hΩ hQ ψ hψ
  obtain ⟨h0', h1'⟩ := nsq_realVec_le M ℓ N φ' hφ' Ω hΩ hQ' ψ hψ
  refine (traceNorm_pairs_le u u').trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) h0)
  · exact (Real.sqrt_le_sqrt h1).trans (Real.sqrt_sq h0).le
  · exact (Real.sqrt_le_sqrt h1').trans (Real.sqrt_sq h0').le

end LocalDecoder.Sweep.Circuit
