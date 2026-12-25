/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.Protocol
import FTQCLean.FT.HilbertCatMeasurement
import FTQCLean.FT.ExRec.HilbertCodeSim

/-!
# Lemma 13.5: fault-tolerant measurement of a transversal Clifford operator, in Hilbert space

Gottesman's Lemma 13.5 measures a transversal logical Clifford operator `Ū` (with `Ū² = 1`)
fault-tolerantly with cat states: the gates `C−W_i` from cat qubit `i` to data qubit `i`, an
`X`-basis readout of the cat, repeated `2 t + 1` times with EC in between, and a majority vote.
The book proves it "as for Pauli measurements" (Theorem 12.1). That argument does not carry
over verbatim. For a Clifford `W_i` an `X` fault on a cat qubit changes the data by `W_i`, a
non-Pauli error. Also, one round with an error on the input data does not act as a (possibly
wrong) projective measurement of `Ū`. It decoheres the eigenspaces of `Ū` with an error that
depends on the outcome (see below). This file proves the lemma directly in Hilbert space, with
arbitrary fault operators, by tracking each eigenspace of `Ū` separately.

## The argument

* **One round** (`CliffordCat.round_isCliffRound`). Let `U = ⨂ W_i`, `W_i² = 1`. A round with
  `s` faults reporting `o` has Kraus operator `F₀ + F₁ U` with `F₀, F₁` errors on at most `s`
  sites. Without faults, `F₁ = (-1)^o F₀` (`QCode.IsCliffRound`). Expand the cat state in its
  two branches `|0…0⟩, |1…1⟩`. Each fault-free site contributes `⟨m_i|H|b⟩ W_i^b`, and each
  faulty site contributes an arbitrary single-site operator.
* **On an eigenspace** (`QCode.IdealDecoder.IsLogicalInvolution.round_step`). Let `G` be an
  error on `w` sites and `Π̄_c = (1 + (-1)^c Ū)/2`. Then
  `(F₀ + F₁ U) G enc Π̄_c = (F₀ G + (-1)^c F₁ (U G U)) enc Π̄_c`, and `U G U` is still an error
  on `w` sites. A reliable round (`s = w = 0`) that reports `o ≠ c` annihilates the eigenspace.
* **Error correction** (`QCode.IdealDecoder.exists_ec_mul_enc`). An EC branch with `f` faults
  turns `G enc` into `G' enc` with `G'` on at most `f` sites. Rounds after a fault-free EC
  therefore start clean.
* **Majority** (`QCode.IdealDecoder.IsLogicalInvolution.repProd_mul_enc`). With at most `t`
  faults in total, at most `t` of the `2 t + 1` rounds are unreliable. So
  `K E enc = G enc Π̄_{maj}` for the Kraus operator `K` of the whole gadget, any input error `E`
  and an error `G` within the fault budget.
* **Reconstruction** (`QCode.IdealDecoder.exists_reconstruct`,
  `QCode.IdealDecoder.measCorrect_of_forall`). The ideal decoder determines every state that
  passes the `r`-filter, `w = ∑_k Y_k D_k w` with `Y_k = E_k enc`. This turns the operator
  identity into the MCP (Definition 10.15).

## Main results

* `QCode.IdealDecoder.IsLogicalInvolution.repProd_isFTMeas`: the MCP for `2 t + 1` rounds of any
  logical involution, with arbitrary FT EC branches (abstract Lemma 13.5, measurement form).
* `QCode.IdealDecoder.IsLogicalInvolution.repProd_isFTPrep`: the post-selected preparation of an
  eigenstate (Lemma 13.5, preparation form), from an arbitrary input after one EC.
* `CliffordCat.round_isCliffRound`: the concrete Hilbert-space cat round (cat state that passes
  the `s`-filter of the cat code, controlled `W_i`, arbitrary faults on the gates and readouts).
* `StabCode.Frame.catRounds_isFTMeas`, `StabCode.Frame.catRounds_isFTPrep`,
  `StabCode.Frame.catRounds_knill_isFTMeas`: Lemma 13.5 for every stabilizer code and every
  transversal involution `⨂ W_i` that implements a logical operator. The last one uses Knill EC,
  unconditionally.
* `steane_catHadamard_isFTMeas`, `steane_catHadamard_isFTPrep_magicH`: the instance of the
  logical Hadamard of the Steane code (`H^⊗7`). The second gives an FT preparation of the encoded
  `H`-type magic state `magicH` (Section 13.3). `steane_catHadamard_hypotheses` shows the
  hypotheses are satisfiable.

## Model and restrictions

The fault operators are arbitrary matrices: on the two qubits of each faulty `C−W` gate and on
each faulty cat readout. The cat state is any state that passes the `s`-filter of the code
`ℂ |cat⟩` (for example a verified cat with `s` faults whose errors do not spread). The measured
operator must be an involution, `W_i² = 1`, as in the book's use of Lemma 13.5 (`H`, and Paulis).

## Book remark

The text says the proof "is the same as for Pauli measurements". With a data error before the
round, a round of a non-Pauli Clifford measurement acts as `Σ_b (F₀ G + (-1)^b F₁ U G U) Π̄_b`.
That is not a projective measurement followed by an error, because the error depends on the
eigenspace. The repetition argument still goes through if each eigenspace is tracked separately,
as is done here.

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 13.5, Theorem 12.1,
  Definitions 10.13–10.15, Section 13.3.
-/

open Finset Matrix
open PauliFrame.ECCircuit (sgn sgn_add sgn_zero sgn_one sgn_mul_self)
open PauliFrame (majority)

namespace QCode

/-! ### The decoder determines the filtered states -/

section Reconstruct

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]

namespace IdealDecoder

variable (D : IdealDecoder C t L)

/-- **The ideal decoder determines the filtered states.** For `r ≤ t` there are corrupted
encoders `Y k = E_k enc` (`E_k` an error on at most `r` sites), one for each Kraus operator of
the ideal decoder, such that every state `w` passing the `r`-filter is
`w = ∑ k, Y k (D_k w)`: the decoder outcome amplitudes of a filtered state determine it. -/
theorem exists_reconstruct [Nonempty L] {r : ℕ} (hr : r ≤ t) :
    ∃ Y : D.dec.Index → Matrix (∀ i, X i) L ℂ,
      (∀ k, ∃ E ∈ siteErrors X r, Y k = E * D.enc.toMatrix) ∧
        ∀ w ∈ filterSpace C r, w = ∑ k, Y k *ᵥ (D.dec.op k *ᵥ w) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty L›
  let μ : Matrix (∀ i, X i) (∀ i, X i) ℂ →ₗ[ℂ] Matrix (∀ i, X i) L ℂ :=
    { toFun := fun E => E * D.enc.toMatrix
      map_add' := fun E F => Matrix.add_mul E F _
      map_smul' := fun c E => Matrix.smul_mul c E _ }
  let M : Submodule ℂ (Matrix (∀ i, X i) L ℂ) := (siteErrors X r).map μ
  have hM : ∀ Y ∈ M, ∀ k, D.dec.op k * Y = (D.dec.op k * Y) x₀ x₀ • (1 : Matrix L L ℂ) := by
    rintro _ ⟨E, hE, rfl⟩ k
    obtain ⟨c, hc⟩ := D.exists_scalar_of_le hr hE k
    change D.dec.op k * (E * D.enc.toMatrix) = (D.dec.op k * (E * D.enc.toMatrix)) x₀ x₀ • 1
    rw [← Matrix.mul_assoc, hc]
    simp
  let c : M →ₗ[ℂ] (D.dec.Index → ℂ) :=
    { toFun := fun Y k => (D.dec.op k * (Y : Matrix (∀ i, X i) L ℂ)) x₀ x₀
      map_add' := fun Y Z => by
        funext k
        simp [Matrix.mul_add]
      map_smul' := fun a Y => by
        funext k
        simp [Matrix.mul_smul] }
  have hcY : ∀ Y : M, ∀ k, D.dec.op k * (Y : Matrix (∀ i, X i) L ℂ) =
      c Y k • (1 : Matrix L L ℂ) := fun Y k => hM Y Y.property k
  have hTP : ∑ k, (D.dec.op k)ᴴ * D.dec.op k = 1 := D.isTP
  have hinj : LinearMap.ker c = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun Y hY => ?_
    have h1 : (Y : Matrix (∀ i, X i) L ℂ) =
        ∑ k, (D.dec.op k)ᴴ * (D.dec.op k * (Y : Matrix (∀ i, X i) L ℂ)) := by
      rw [show (∑ k, (D.dec.op k)ᴴ * (D.dec.op k * (Y : Matrix (∀ i, X i) L ℂ))) =
          (∑ k, (D.dec.op k)ᴴ * D.dec.op k) * (Y : Matrix (∀ i, X i) L ℂ) by
            rw [Matrix.sum_mul]; simp only [Matrix.mul_assoc], hTP, Matrix.one_mul]
    refine Subtype.ext ?_
    rw [h1]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hcY Y k, show c Y k = 0 from congrFun hY k, zero_smul, Matrix.mul_zero]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective c hinj
  have hgc : ∀ Y : M, g (c Y) = Y := fun Y => LinearMap.congr_fun hg Y
  refine ⟨fun k => (g (Pi.single k 1) : Matrix (∀ i, X i) L ℂ), fun k => ?_, fun w hw => ?_⟩
  · obtain ⟨E, hE, hEg⟩ := (g (Pi.single k 1)).property
    exact ⟨E, hE, hEg.symm⟩
  · have hY : ∀ Y : M, (Y : Matrix (∀ i, X i) L ℂ) =
        ∑ k, c Y k • (g (Pi.single k 1) : Matrix (∀ i, X i) L ℂ) := by
      intro Y
      have hsum : c Y = ∑ k, c Y k • (Pi.single k 1 : D.dec.Index → ℂ) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [← hgc Y, hsum]
      simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
    rw [filterSpace_eq_errorRange D.enc] at hw
    induction hw using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨E, hE, x, rfl⟩ := hφ
      let Y : M := ⟨E * D.enc.toMatrix, E, hE, rfl⟩
      have h1 : E *ᵥ (D.enc.toMatrix *ᵥ x) = (Y : Matrix (∀ i, X i) L ℂ) *ᵥ x := by
        simp [Y, Matrix.mulVec_mulVec]
      rw [h1]
      conv_lhs => rw [hY Y]
      rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : D.dec.op k *ᵥ ((Y : Matrix (∀ i, X i) L ℂ) *ᵥ x) = c Y k • x := by
        rw [Matrix.mulVec_mulVec, hcY Y k, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hk, Matrix.mulVec_smul, Matrix.smul_mulVec]
    | zero => simp
    | add v w _ _ hv hw =>
      conv_lhs => rw [hv, hw]
      simp only [Matrix.mulVec_add, Finset.sum_add_distrib]
    | smul a v _ hv =>
      conv_lhs => rw [hv]
      simp only [Matrix.mulVec_smul, Finset.smul_sum]

/-- **Measurement correctness from the corrupted encoders.** If, for every error `E` on at most
`r ≤ t` sites, the measurement branch `K` after the corrupted encoder `E enc` only sees the range
of the logical projector `Pl` (`K E enc Pl = K E enc`), then `K` is measurement-correct on the
`r`-filtered states for `Pl` (Definition 10.15). -/
theorem measCorrect_of_forall [Nonempty L] {r : ℕ} (hr : r ≤ t) {Pl : Matrix L L ℂ} {O : Type*}
    {K : Matrix O (∀ i, X i) ℂ}
    (h : ∀ E ∈ siteErrors X r, K * E * D.enc.toMatrix * Pl = K * E * D.enc.toMatrix) :
    D.MeasCorrect r Pl K := by
  obtain ⟨Y, hY, hrec⟩ := D.exists_reconstruct hr
  intro ψ hψ hPl
  rw [hrec ψ hψ, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨E, hE, hEk⟩ := hY k
  rw [hEk, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← h E hE, ← Matrix.mulVec_mulVec, hPl k,
    Matrix.mulVec_zero]

/-- **A filtered operator with scalar decoder amplitudes is a corrupted encoder.** If every
column of `V` passes the `f`-filter (`f ≤ t`) and every Kraus operator of the ideal decoder maps
`V` to a scalar, then `V = G enc` for an error `G` on at most `f` sites. -/
theorem exists_eq_mul_enc [Nonempty L] {f : ℕ} (hf : f ≤ t) {V : Matrix (∀ i, X i) L ℂ}
    (hV : ∀ x, V *ᵥ x ∈ filterSpace C f) (ha : ∀ k, ∃ a : ℂ, D.dec.op k * V = a • 1) :
    ∃ G ∈ siteErrors X f, V = G * D.enc.toMatrix := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty L›
  choose a ha using ha
  have key : ∀ w ∈ filterSpace C f, ∃ G ∈ siteErrors X f, ∀ k,
      (D.dec.op k *ᵥ w) x₀ = (D.dec.op k * G * D.enc.toMatrix) x₀ x₀ := by
    intro w hw
    rw [filterSpace_eq_errorRange D.enc] at hw
    induction hw using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨E, hE, y, rfl⟩ := hφ
      refine ⟨y x₀ • E, Submodule.smul_mem _ _ hE, fun k => ?_⟩
      obtain ⟨c, hc⟩ := D.exists_scalar_of_le hf hE k
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc, Matrix.mul_smul, Matrix.smul_mul, hc]
      simp [Matrix.smul_mulVec, mul_comm]
    | zero => exact ⟨0, zero_mem _, fun k => by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨G, hG, hGv⟩ := hv
      obtain ⟨G', hG', hGw⟩ := hw
      refine ⟨G + G', add_mem hG hG', fun k => ?_⟩
      rw [Matrix.mulVec_add, Pi.add_apply, hGv, hGw, Matrix.mul_add, Matrix.add_mul,
        Matrix.add_apply]
    | smul b v _ hv =>
      obtain ⟨G, hG, hGv⟩ := hv
      refine ⟨b • G, Submodule.smul_mem _ _ hG, fun k => ?_⟩
      rw [Matrix.mulVec_smul, Pi.smul_apply, hGv, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply]
  obtain ⟨G, hG, hGk⟩ := key _ (hV (Pi.single x₀ 1))
  refine ⟨G, hG, ?_⟩
  have hdiff : ∀ k, D.dec.op k * (V - G * D.enc.toMatrix) = 0 := by
    intro k
    obtain ⟨b, hb⟩ := D.exists_scalar_of_le hf hG k
    have h1 := hGk k
    rw [Matrix.mulVec_mulVec, ha k, hb] at h1
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, Matrix.smul_apply, Matrix.one_apply_eq] at h1
    rw [Matrix.mul_sub, ha k, ← Matrix.mul_assoc, hb, h1, sub_self]
  have hTP : ∑ k, (D.dec.op k)ᴴ * D.dec.op k = 1 := D.isTP
  have h0 : V - G * D.enc.toMatrix = 0 := by
    calc V - G * D.enc.toMatrix = (∑ k, (D.dec.op k)ᴴ * D.dec.op k) *
          (V - G * D.enc.toMatrix) := by rw [hTP, Matrix.one_mul]
      _ = 0 := by
        rw [Matrix.sum_mul]
        exact Finset.sum_eq_zero fun k _ => by rw [Matrix.mul_assoc, hdiff k, Matrix.mul_zero]
  exact sub_eq_zero.mp h0

/-- **An error-correction branch on a corrupted encoder is a corrupted encoder.** If `B` is an
EC branch with `f` faults (ECRP and ECCP) and `G` an error on at most `w` sites with
`w + f ≤ t`, then `B G enc = G' enc` for an error `G'` on at most `f` sites: EC removes the input
error up to a new error of weight at most its number of faults, and acts on the logical state as
the identity. -/
theorem exists_ec_mul_enc [Nonempty L] {B : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f w : ℕ}
    (hB : D.IsFTEC B f) {G : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hG : G ∈ siteErrors X w)
    (hwf : w + f ≤ t) :
    ∃ G' ∈ siteErrors X f, B * G * D.enc.toMatrix = G' * D.enc.toMatrix := by
  refine D.exists_eq_mul_enc (by omega) (fun x => ?_) (fun k => ?_)
  · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact hB.ecrp (by omega) _
  · obtain ⟨A, hA⟩ := hB.eccp w hwf
    have hfix : filterProj C w * (G * D.enc.toMatrix) = G * D.enc.toMatrix := by
      refine PauliFrame.matrix_eq_of_forall_mulVec fun v => ?_
      rw [← Matrix.mulVec_mulVec, filterProj_mulVec_eq_self_iff.mpr]
      rw [← Matrix.mulVec_mulVec]
      exact mulVec_mem_filterSpace hG (D.enc.mulVec_mem _)
    choose a ha using fun j => D.exists_scalar_of_le (by omega) hG j
    refine ⟨∑ j, A k j * a j, ?_⟩
    calc D.dec.op k * (B * G * D.enc.toMatrix)
        = D.dec.op k * B * filterProj C w * (G * D.enc.toMatrix) := by
          rw [Matrix.mul_assoc (D.dec.op k * B), hfix]
          simp only [Matrix.mul_assoc]
      _ = ∑ j, A k j • (D.dec.op j * G * D.enc.toMatrix) := by
          rw [hA k, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, hfix]
      _ = (∑ j, A k j * a j) • 1 := by
          simp only [ha, smul_smul, Finset.sum_smul]

end IdealDecoder

end Reconstruct

/-! ### Measuring a logical involution -/

section Involution

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]

/-- The projector `(1 + (-1)^b Ū) / 2` onto the eigenvalue `(-1)^b` of a logical involution `Ū`:
the ideal measurement of `Ū` with outcome `b`. -/
noncomputable def logProj (Ubar : Matrix L L ℂ) (b : F2) : Matrix L L ℂ :=
  (1 / 2 : ℂ) • (1 + sgn b • Ubar)

omit [Fintype L] in
theorem logProj_zero_add_one (Ubar : Matrix L L ℂ) : logProj Ubar 0 + logProj Ubar 1 = 1 := by
  ext i j
  simp only [logProj, sgn_zero, sgn_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem mul_logProj {Ubar : Matrix L L ℂ} (hU : Ubar * Ubar = 1) (b : F2) :
    Ubar * logProj Ubar b = sgn b • logProj Ubar b := by
  have hs := sgn_mul_self b
  rw [logProj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hU]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  linear_combination (-(1 / 2) * Ubar i j) * hs

theorem logProj_mul_logProj {Ubar : Matrix L L ℂ} (hU : Ubar * Ubar = 1) (b c : F2) :
    logProj Ubar b * logProj Ubar c = if b = c then logProj Ubar c else 0 := by
  conv_lhs => rw [logProj]
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, mul_logProj hU, smul_smul,
    ← sgn_add]
  split_ifs with h
  · subst h
    rw [PauliFrame.f2_add_self, sgn_zero, one_smul, ← two_smul ℂ, smul_smul]
    norm_num
  · have h1 : b + c = 1 := by
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
        rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> first | rfl | exact absurd rfl h
    rw [h1, sgn_one, neg_one_smul, add_neg_cancel, smul_zero]

theorem logProj_mul_self {Ubar : Matrix L L ℂ} (hU : Ubar * Ubar = 1) (b : F2) :
    logProj Ubar b * logProj Ubar b = logProj Ubar b := by
  simp [logProj_mul_logProj hU]

omit [Fintype L] in
theorem logProj_isHermitian {Ubar : Matrix L L ℂ} (hU : Ubar.IsHermitian) (b : F2) :
    (logProj Ubar b).IsHermitian := by
  rw [Matrix.IsHermitian, logProj, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
    conjTranspose_smul, hU.eq]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [sgn_zero, sgn_one]

/-- **A round of a measurement of the involution `U`** with `s` faults reporting the bit `o`: the
Kraus operator is `F₀ + F₁ U` for two errors `F₀, F₁` on at most `s` sites, and without faults
`F₁ = (-1)^o F₀`, so that it is a multiple of the projector `(1 + (-1)^o U) / 2` of the ideal
measurement onto the reported outcome. -/
def IsCliffRound (U : Matrix (∀ i, X i) (∀ i, X i) ℂ) (s : ℕ) (o : F2)
    (K : Matrix (∀ i, X i) (∀ i, X i) ℂ) : Prop :=
  ∃ F₀ ∈ siteErrors X s, ∃ F₁ ∈ siteErrors X s, K = F₀ + F₁ * U ∧ (s = 0 → F₁ = sgn o • F₀)

/-- The rounds with `s` faults reporting `o` form a subspace. -/
def cliffRoundSpace (U : Matrix (∀ i, X i) (∀ i, X i) ℂ) (s : ℕ) (o : F2) :
    Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ) where
  carrier := {K | IsCliffRound U s o K}
  add_mem' := by
    rintro _ _ ⟨F₀, hF₀, F₁, hF₁, rfl, h⟩ ⟨G₀, hG₀, G₁, hG₁, rfl, h'⟩
    refine ⟨F₀ + G₀, add_mem hF₀ hG₀, F₁ + G₁, add_mem hF₁ hG₁, by rw [Matrix.add_mul]; abel,
      fun hs => by rw [h hs, h' hs, smul_add]⟩
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ => by simp⟩
  smul_mem' := by
    rintro c _ ⟨F₀, hF₀, F₁, hF₁, rfl, h⟩
    refine ⟨c • F₀, Submodule.smul_mem _ _ hF₀, c • F₁, Submodule.smul_mem _ _ hF₁,
      by rw [smul_add, Matrix.smul_mul], fun hs => by rw [h hs, smul_comm]⟩

theorem mem_cliffRoundSpace {U : Matrix (∀ i, X i) (∀ i, X i) ℂ} {s : ℕ} {o : F2}
    {K : Matrix (∀ i, X i) (∀ i, X i) ℂ} : K ∈ cliffRoundSpace U s o ↔ IsCliffRound U s o K :=
  Iff.rfl

theorem IsCliffRound.mono {U K : Matrix (∀ i, X i) (∀ i, X i) ℂ} {s s' : ℕ} {o : F2}
    (h : IsCliffRound U s o K) (hs : s ≤ s') : IsCliffRound U s' o K := by
  obtain ⟨F₀, hF₀, F₁, hF₁, hK, h0⟩ := h
  exact ⟨F₀, siteErrors_mono hs hF₀, F₁, siteErrors_mono hs hF₁, hK,
    fun hs' => h0 (by omega)⟩

namespace IdealDecoder

variable (D : IdealDecoder C t L)

/-- **A transversal logical involution** for the ideal decoder `D`: a physical operator `U` with
`U² = 1` implementing the logical operator `Ū` (`U enc = enc Ū`) and conjugating every error on
at most `r` sites into an error on at most `r` sites (as a transversal operator does,
`QCode.piKron_isLogicalInvolution`). -/
structure IsLogicalInvolution (U : Matrix (∀ i, X i) (∀ i, X i) ℂ) (Ubar : Matrix L L ℂ) :
    Prop where
  mul_self : U * U = 1
  mul_enc : U * D.enc.toMatrix = D.enc.toMatrix * Ubar
  conj_mem : ∀ r, ∀ E ∈ siteErrors X r, U * E * U ∈ siteErrors X r

variable {D}

theorem IsLogicalInvolution.ubar_mul_self {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {Ubar : Matrix L L ℂ} (hU : D.IsLogicalInvolution U Ubar) : Ubar * Ubar = 1 := by
  have h : D.enc.toMatrix * (Ubar * Ubar) = D.enc.toMatrix := by
    rw [← Matrix.mul_assoc, ← hU.mul_enc, Matrix.mul_assoc, ← hU.mul_enc, ← Matrix.mul_assoc,
      hU.mul_self, Matrix.one_mul]
  calc Ubar * Ubar = D.enc.toMatrixᴴ * (D.enc.toMatrix * (Ubar * Ubar)) := by
        rw [← Matrix.mul_assoc, D.enc.isometry, Matrix.one_mul]
    _ = 1 := by rw [h, D.enc.isometry]

theorem f2_add_eq_one_of_ne {o c : F2} (h : o ≠ c) : o + c = 1 := by
  rcases F2.eq_zero_or_eq_one o with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> first | rfl | exact absurd rfl h

/-- **One round on a corrupted encoder, in a fixed eigenspace.** Let `K` be a round of the
measurement of `U` with `s` faults reporting `o`, and `G` an error on at most `w` sites. On the
eigenspace `c` of `Ū`, `K G enc Π̄_c = G' enc Π̄_c` for an error `G'` on at most `s + w` sites;
when the round is reliable (no fault and no input error) and reports `o ≠ c`, `G' = 0`. -/
theorem IsLogicalInvolution.round_step {U : Matrix (∀ i, X i) (∀ i, X i) ℂ} {Ubar : Matrix L L ℂ}
    (hU : D.IsLogicalInvolution U Ubar) {s w : ℕ} {o : F2} {K : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hK : IsCliffRound U s o K) {G : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hG : G ∈ siteErrors X w)
    (c : F2) :
    ∃ G' ∈ siteErrors X (s + w), K * G * D.enc.toMatrix * logProj Ubar c =
      G' * D.enc.toMatrix * logProj Ubar c ∧ (s = 0 → w = 0 → o ≠ c → G' = 0) := by
  obtain ⟨F₀, hF₀, F₁, hF₁, rfl, h0⟩ := hK
  have hUG := hU.conj_mem w G hG
  refine ⟨F₀ * G + sgn c • (F₁ * (U * G * U)),
    add_mem (mul_mem_siteErrors hF₀ hG) (Submodule.smul_mem _ _ (mul_mem_siteErrors hF₁ hUG)),
    ?_, fun hs hw hoc => ?_⟩
  · have e : U * G * D.enc.toMatrix * logProj Ubar c =
        sgn c • (U * G * U * D.enc.toMatrix * logProj Ubar c) := by
      calc U * G * D.enc.toMatrix * logProj Ubar c
          = U * G * U * (U * D.enc.toMatrix) * logProj Ubar c := by
            rw [← Matrix.mul_assoc (U * G * U), Matrix.mul_assoc (U * G) U U, hU.mul_self,
              Matrix.mul_one]
        _ = U * G * U * D.enc.toMatrix * (Ubar * logProj Ubar c) := by
            rw [hU.mul_enc]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [mul_logProj hU.ubar_mul_self, Matrix.mul_smul]
    have e' : F₁ * U * G * D.enc.toMatrix * logProj Ubar c =
        F₁ * (U * G * D.enc.toMatrix * logProj Ubar c) := by
      simp only [Matrix.mul_assoc]
    rw [show (F₀ + F₁ * U) * G * D.enc.toMatrix * logProj Ubar c =
        F₀ * G * D.enc.toMatrix * logProj Ubar c +
          F₁ * U * G * D.enc.toMatrix * logProj Ubar c by simp only [Matrix.add_mul], e', e,
      Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  · subst hw
    obtain ⟨l, rfl⟩ := exists_eq_smul_one_of_mem_siteErrors_zero hG
    have hUU : U * (l • (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ)) * U = l • 1 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU.mul_self]
    have hco : sgn c * sgn o = -1 := by
      rw [← sgn_add, add_comm, f2_add_eq_one_of_ne hoc, sgn_one]
    rw [hUU, h0 hs]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [show sgn c * (l * sgn o) = -l by rw [mul_left_comm, hco, mul_neg_one], neg_smul,
      add_neg_cancel]

/-- The weight of the input error of the round `i` of the repeated measurement: the input error
`r` for the first round, and the faults of the preceding EC gadget otherwise. -/
def roundInput (r : ℕ) (sB : ℕ → ℕ) : ℕ → ℕ
  | 0 => r
  | i + 1 => sB i

open PauliFrame.CatMeasCircuit in
/-- **The repeated measurement in a fixed eigenspace** (the induction of the proof of
Theorem 12.1, for the measurement of a logical involution in Hilbert space). Let the `A i` be
rounds of the measurement of `U` with `sA i` faults reporting `oA i`, and the `B j` EC branches
with `sB j` faults, and `E` an error on at most `r` sites. If every EC gadget sees at most `t`
errors and faults, then on the eigenspace `c` of `Ū` the product of the first `n + 1` rounds and
`n` EC branches applied to `E enc` is a corrupted encoder `G enc Π̄_c`, and it vanishes if a
reliable round (no fault, no input error) reported `o ≠ c`. -/
theorem IsLogicalInvolution.repProd_chain [Nonempty L] {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {Ubar : Matrix L L ℂ} (hU : D.IsLogicalInvolution U Ubar)
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → F2} {r : ℕ}
    {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E ∈ siteErrors X r) (c : F2) (n : ℕ)
    (hA : ∀ i ≤ n, IsCliffRound U (sA i) (oA i) (A i)) (hB : ∀ j < n, D.IsFTEC (B j) (sB j))
    (hw : ∀ j < n, roundInput r sB j + sA j + sB j ≤ t) :
    (∃ G ∈ siteErrors X (sA n + roundInput r sB n),
      repProd A B n * E * D.enc.toMatrix * logProj Ubar c =
        G * D.enc.toMatrix * logProj Ubar c) ∧
      ((∃ i ≤ n, sA i = 0 ∧ roundInput r sB i = 0 ∧ oA i ≠ c) →
        repProd A B n * E * D.enc.toMatrix * logProj Ubar c = 0) := by
  induction n with
  | zero =>
    obtain ⟨G', hG', heq, hrel⟩ := hU.round_step (hA 0 le_rfl) hE c
    refine ⟨⟨G', hG', heq⟩, fun ⟨i, hi, h1, h2, h3⟩ => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    change A 0 * E * D.enc.toMatrix * logProj Ubar c = 0
    rw [heq, hrel h1 h2 h3]
    simp
  | succ n ih =>
    obtain ⟨⟨G, hG, hY⟩, hY0⟩ := ih (fun i hi => hA i (by omega)) (fun j hj => hB j (by omega))
      (fun j hj => hw j (by omega))
    obtain ⟨G'', hG'', hec⟩ := D.exists_ec_mul_enc (hB n (by omega)) hG
      (by have := hw n (by omega); omega)
    obtain ⟨G''', hG''', heq, hrel⟩ := hU.round_step (hA (n + 1) le_rfl) hG'' c
    have hsplit : repProd A B (n + 1) * E * D.enc.toMatrix * logProj Ubar c =
        A (n + 1) * (B n * (repProd A B n * E * D.enc.toMatrix * logProj Ubar c)) := by
      change A (n + 1) * B n * repProd A B n * E * D.enc.toMatrix * logProj Ubar c = _
      simp only [Matrix.mul_assoc]
    have hval : repProd A B (n + 1) * E * D.enc.toMatrix * logProj Ubar c =
        G''' * D.enc.toMatrix * logProj Ubar c := by
      rw [hsplit, hY, ← heq]
      calc A (n + 1) * (B n * (G * D.enc.toMatrix * logProj Ubar c))
          = A (n + 1) * (B n * G * D.enc.toMatrix) * logProj Ubar c := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hec]; simp only [Matrix.mul_assoc]
    refine ⟨⟨G''', hG''', hval⟩, fun ⟨i, hi, h1, h2, h3⟩ => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · rw [hsplit, hY0 ⟨i, by omega, h1, h2, h3⟩]
      simp
    · obtain rfl : i = n + 1 := by omega
      rw [hval, hrel h1 h2 h3]
      simp

/-- Two distinct terms of a sum of naturals. -/
theorem add_le_sum_range {f : ℕ → ℕ} {k N : ℕ} (hk : k + 1 < N) :
    f k + f (k + 1) ≤ ∑ j ∈ range N, f j := by
  have h : ({k, k + 1} : Finset ℕ) ⊆ range N := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  calc f k + f (k + 1) = ∑ j ∈ ({k, k + 1} : Finset ℕ), f j := by
        rw [Finset.sum_pair (by omega)]
    _ ≤ _ := Finset.sum_le_sum_of_subset h

open PauliFrame.CatMeasCircuit in
/-- **The repeated measurement of a logical involution is a corrupted encoder followed by the
projector onto the majority outcome** (Theorem 12.1 for Clifford operators, Lemma 13.5). Let
`A i` (`i ≤ 2 t`) be rounds of the measurement of `U` with `sA i` faults reporting `oA i`, `B j`
(`j < 2 t`) EC branches with `sB j` faults, and `E` an error on at most `r` sites, with
`r + ∑ sA + ∑ sB ≤ t`. Then `K_{2t} B_{2t-1} ⋯ B_0 K_0 E enc = G enc Π̄_b` for the majority `b`
of the reported bits and an error `G` on at most `sA (2t) + roundInput r sB (2t)` sites. -/
theorem IsLogicalInvolution.repProd_mul_enc [Nonempty L] {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {Ubar : Matrix L L ℂ} (hU : D.IsLogicalInvolution U Ubar)
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → F2} {r : ℕ}
    (hA : ∀ i ≤ 2 * t, IsCliffRound U (sA i) (oA i) (A i))
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j))
    (hrs : r + (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j) ≤ t)
    {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E ∈ siteErrors X r) :
    ∃ G ∈ siteErrors X (sA (2 * t) + roundInput r sB (2 * t)),
      repProd A B (2 * t) * E * D.enc.toMatrix =
        G * D.enc.toMatrix * logProj Ubar (majority (2 * t + 1) oA) := by
  have hw : ∀ j < 2 * t, roundInput r sB j + sA j + sB j ≤ t := by
    intro j hj
    have hsA : sA j ≤ ∑ i ∈ range (2 * t + 1), sA i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    rcases j with _ | k
    · have hsB : sB 0 ≤ ∑ j ∈ range (2 * t), sB j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
      change r + sA 0 + sB 0 ≤ t
      omega
    · have hsB := add_le_sum_range (f := sB) hj
      change sB k + sA (k + 1) + sB (k + 1) ≤ t
      omega
  set b := majority (2 * t + 1) oA
  -- the eigenspace of the wrong outcome is killed by a reliable round
  have hkill : repProd A B (2 * t) * E * D.enc.toMatrix * logProj Ubar (b + 1) = 0 := by
    refine (hU.repProd_chain hE (b + 1) (2 * t) hA hB hw).2 ?_
    by_contra hcon
    push Not at hcon
    have hsub : ((range (2 * t + 1)).filter fun i => oA i ≠ b + 1) ⊆
        (range (2 * t + 1)).filter fun i => sA i + roundInput r sB i ≠ 0 := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, fun h0 => hi.2 ?_⟩
      exact hcon i (by have := Finset.mem_range.1 hi.1; omega) (by omega) (by omega)
    have hcard := (Finset.card_le_card hsub).trans
      (PauliFrame.card_filter_ne_zero_le_sum (range (2 * t + 1))
        (fun i => sA i + roundInput r sB i))
    have hin : ∑ i ∈ range (2 * t + 1), roundInput r sB i = r + ∑ j ∈ range (2 * t), sB j := by
      rw [Finset.sum_range_succ', add_comm]
      rfl
    rw [Finset.sum_add_distrib, hin] at hcard
    have hmaj := PauliFrame.majority_eq (t := t) (b := oA) (c := b + 1)
      (by omega)
    have hb1 : b = b + 1 := hmaj
    rcases F2.eq_zero_or_eq_one b with h | h <;> rw [h] at hb1 <;> exact absurd hb1 (by decide)
  obtain ⟨⟨G, hG, hY⟩, -⟩ := hU.repProd_chain hE b (2 * t) hA hB hw
  refine ⟨G, hG, ?_⟩
  have hsum : logProj Ubar b + logProj Ubar (b + 1) = 1 := by
    rcases F2.eq_zero_or_eq_one b with h | h <;> rw [h]
    · simpa using logProj_zero_add_one Ubar
    · rw [show (1 : F2) + 1 = 0 from rfl, add_comm]
      exact logProj_zero_add_one Ubar
  calc repProd A B (2 * t) * E * D.enc.toMatrix
      = repProd A B (2 * t) * E * D.enc.toMatrix * (logProj Ubar b + logProj Ubar (b + 1)) := by
        rw [hsum, Matrix.mul_one]
    _ = _ := by rw [Matrix.mul_add, hkill, add_zero, hY]

/-- The weight bound of the output error of `IsLogicalInvolution.repProd_mul_enc` is at most the
input weight plus the number of faults. -/
theorem roundInput_le {sA sB : ℕ → ℕ} (r t' : ℕ) :
    sA (2 * t') + roundInput r sB (2 * t') ≤
      r + (∑ i ∈ range (2 * t' + 1), sA i + ∑ j ∈ range (2 * t'), sB j) := by
  have hsA : sA (2 * t') ≤ ∑ i ∈ range (2 * t' + 1), sA i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  rcases Nat.eq_zero_or_pos t' with ht | ht
  · subst ht
    change sA 0 + r ≤ _
    simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, Finset.sum_range_zero, add_zero]
    omega
  · obtain ⟨k, hk⟩ : ∃ k, 2 * t' = k + 1 := ⟨2 * t' - 1, by omega⟩
    have hsB : sB k ≤ ∑ j ∈ range (2 * t'), sB j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    have hin : roundInput r sB (2 * t') = sB k := by rw [hk]; rfl
    rw [hin]
    omega

open PauliFrame.CatMeasCircuit in
/-- **The repeated measurement of a logical involution acts on corrupted encoders**:
`K E enc = G enc Π̄_b` with `G` on at most `r + s` sites, `s` the total number of faults. -/
theorem IsLogicalInvolution.repProd_mul_enc_le [Nonempty L]
    {U : Matrix (∀ i, X i) (∀ i, X i) ℂ} {Ubar : Matrix L L ℂ} (hU : D.IsLogicalInvolution U Ubar)
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → F2}
    (hA : ∀ i ≤ 2 * t, IsCliffRound U (sA i) (oA i) (A i))
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) {r : ℕ}
    (hr : r + (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j) ≤ t)
    {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E ∈ siteErrors X r) :
    ∃ G ∈ siteErrors X (r + (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j)),
      repProd A B (2 * t) * E * D.enc.toMatrix =
        G * D.enc.toMatrix * logProj Ubar (majority (2 * t + 1) oA) := by
  obtain ⟨G, hG, hY⟩ := hU.repProd_mul_enc hA hB hr hE
  exact ⟨G, siteErrors_mono (roundInput_le r t) hG, hY⟩

/-- **Fault-tolerant preparation from a corrupted-encoder identity.** If an operator `K` maps
every corrupted encoder `E enc` (`E` on at most `f₀` sites) to a corrupted encoder `G enc P`
(`G` on at most `f₀ + s` sites) whenever `f₀ + s ≤ t`, and the logical operator `P` has range in
`ℂ v`, then `K` applied after an EC branch with `f₀` faults to **any** input prepares `v`
(Definitions 10.13–10.14) with `f₀ + s` faults. -/
theorem isFTPrep_of_forall_mul_enc {K : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {P : Matrix L L ℂ} {s f₀ : ℕ}
    (hK : f₀ + s ≤ t → ∀ E ∈ siteErrors X f₀, ∃ G ∈ siteErrors X (f₀ + s),
      K * E * D.enc.toMatrix = G * D.enc.toMatrix * P)
    {v : L → ℂ} (hv : ∀ y, ∃ a : ℂ, P *ᵥ y = a • v) {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hB₀ : D.IsFTEC B₀ f₀) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (K *ᵥ (B₀ *ᵥ ψ)) (f₀ + s) := by
  have key : ∀ w ∈ filterSpace C f₀, f₀ + s ≤ t →
      K *ᵥ w ∈ filterSpace C (f₀ + s) ∧ ∀ k, ∃ a : ℂ, D.dec.op k *ᵥ (K *ᵥ w) = a • v := by
    intro w hw hs
    rw [filterSpace_eq_errorRange D.enc] at hw
    induction hw using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨E, hE, x, rfl⟩ := hφ
      obtain ⟨G, hG, hY⟩ := hK hs E hE
      obtain ⟨a, ha⟩ := hv x
      have hval : K *ᵥ (E *ᵥ (D.enc.toMatrix *ᵥ x)) = a • (G *ᵥ (D.enc.toMatrix *ᵥ v)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hY, ← Matrix.mulVec_mulVec, ha,
          Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      refine ⟨?_, fun k => ?_⟩
      · rw [hval]
        exact Submodule.smul_mem _ _ (mulVec_mem_filterSpace hG (D.enc.mulVec_mem v))
      · obtain ⟨b, hb⟩ := D.exists_scalar_of_le hs hG k
        refine ⟨a * b, ?_⟩
        rw [hval, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hb,
          Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    | zero => exact ⟨by simp, fun k => ⟨0, by simp⟩⟩
    | add v₁ v₂ _ _ h₁ h₂ =>
      refine ⟨by rw [Matrix.mulVec_add]; exact add_mem h₁.1 h₂.1, fun k => ?_⟩
      obtain ⟨a, ha⟩ := h₁.2 k
      obtain ⟨b, hb⟩ := h₂.2 k
      exact ⟨a + b, by rw [Matrix.mulVec_add, Matrix.mulVec_add, ha, hb, add_smul]⟩
    | smul c v₁ _ h₁ =>
      refine ⟨by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ h₁.1, fun k => ?_⟩
      obtain ⟨a, ha⟩ := h₁.2 k
      exact ⟨c * a, by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ha, smul_smul]⟩
  have hin : ∀ hs : f₀ + s ≤ t, B₀ *ᵥ ψ ∈ filterSpace C f₀ := fun hs => hB₀.ecrp (by omega) ψ
  exact ⟨fun hs => (key _ (hin hs) hs).1, fun hs => (key _ (hin hs) hs).2⟩

open PauliFrame.CatMeasCircuit in
/-- **The MCP for the repeated measurement of a logical involution** (Theorem 12.1 for Clifford
operators, as used in Lemma 13.5, Definition 10.15). The Kraus operator
`K_{2t} B_{2t-1} ⋯ B_0 K_0` of `2 t + 1` measurement rounds of `U` interleaved with `2 t` EC
branches, reporting the majority of the round outcomes, satisfies the MCP for the projector of
the ideal measurement of `Ū` onto that majority, with the total number of faults. -/
theorem IsLogicalInvolution.repProd_isFTMeas [Nonempty L] {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {Ubar : Matrix L L ℂ} (hU : D.IsLogicalInvolution U Ubar)
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → F2}
    (hA : ∀ i ≤ 2 * t, IsCliffRound U (sA i) (oA i) (A i))
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) :
    D.IsFTMeas (logProj Ubar (majority (2 * t + 1) oA)) (repProd A B (2 * t))
      (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j) := by
  intro r hr
  refine D.measCorrect_of_forall (by omega) fun E hE => ?_
  obtain ⟨G, -, hY⟩ := hU.repProd_mul_enc hA hB hr hE
  rw [hY, Matrix.mul_assoc, logProj_mul_self hU.ubar_mul_self]

open PauliFrame.CatMeasCircuit in
/-- **Lemma 13.5, post-selected version, for one logical involution.** Let `v` span the
eigenspace `b₀` of the logical involution `Ū` (`Π̄_{b₀} y ∈ ℂ v` for all `y`). Apply an EC branch
`B₀` with `f₀` faults to **any** input state `ψ` (for example a non-fault-tolerant encoding of
`v`, or junk), then `2 t + 1` measurement rounds of `U` interleaved with `2 t` EC branches, and
keep the output when the majority of the reported bits is `b₀`. The output is a fault-tolerant
preparation of `v` (PPP and PCP, Definitions 10.13–10.14) with the total number of faults. -/
theorem IsLogicalInvolution.repProd_isFTPrep [Nonempty L] {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {Ubar : Matrix L L ℂ} (hU : D.IsLogicalInvolution U Ubar)
    {A B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ} {oA : ℕ → F2}
    (hA : ∀ i ≤ 2 * t, IsCliffRound U (sA i) (oA i) (A i))
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ}
    (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, logProj Ubar (majority (2 * t + 1) oA) *ᵥ y = a • v)
    (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (repProd A B (2 * t) *ᵥ (B₀ *ᵥ ψ))
      (f₀ + (∑ i ∈ range (2 * t + 1), sA i + ∑ j ∈ range (2 * t), sB j)) := by
  exact isFTPrep_of_forall_mul_enc (fun hs _ hE => hU.repProd_mul_enc_le hA hB hs hE) hv hB₀ ψ

end IdealDecoder

end Involution

end QCode

/-! ### Transversal involutions -/

section Transversal

open QCode

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A transversal operator `⨂ W i` with `W i² = 1` conjugates errors into errors of the same
support**: `U E U` is an error on at most `r` sites when `E` is. -/
theorem piKron_conj_mem_siteErrors {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1) {r : ℕ}
    {E : Matrix (ι → F2) (ι → F2) ℂ} (hE : E ∈ siteErrors (fun _ : ι => F2) r) :
    Matrix.piKron W * E * Matrix.piKron W ∈ siteErrors (fun _ : ι => F2) r := by
  let φ : Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ :=
    { toFun := fun E => Matrix.piKron W * E * Matrix.piKron W
      map_add' := fun E F => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c E => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have h : siteErrors (fun _ : ι => F2) r ≤ (siteErrors (fun _ : ι => F2) r).comap φ := by
    refine iSup_le fun S => ?_
    rw [supportedOperators_eq_span_piKron, Submodule.span_le]
    rintro _ ⟨B, rfl⟩
    change Matrix.piKron W * Matrix.piKron (fun i => if i ∈ S.val then B i else 1) *
      Matrix.piKron W ∈ siteErrors (fun _ : ι => F2) r
    rw [Matrix.piKron_mul, Matrix.piKron_mul]
    have he : (fun i => W i * (if i ∈ S.val then B i else 1) * W i) =
        fun i => if i ∈ S.val then W i * B i * W i else 1 := by
      funext i
      split_ifs
      · rfl
      · rw [Matrix.mul_one, hW]
    rw [he]
    exact (Matrix.isSupportedOn_piKron_ite S.val _).mem_siteErrors S.property
  exact h hE

/-- **A transversal involution implementing a logical operator is a logical involution** for the
ideal decoder of every frame of a stabilizer code. -/
theorem StabCode.Frame.piKron_isLogicalInvolution {lam κ : Type} [Fintype lam] [DecidableEq lam]
    [Fintype κ] [DecidableEq κ] {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1)
    {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * Ubar) :
    (F.toIdealDecoder z hMin hd).IsLogicalInvolution (Matrix.piKron W) Ubar where
  mul_self := by rw [Matrix.piKron_mul]; simp only [hW, Matrix.piKron_one]
  mul_enc := hU
  conj_mem _ _ hE := piKron_conj_mem_siteErrors hW hE

end Transversal

/-! ### The cat-state measurement of a transversal involution, as a Hilbert-space circuit -/

namespace CliffordCat

open QCode

/-- The power `W^b` of a one-qubit operator, `b ∈ {0, 1}`. -/
def wpow (w : Matrix F2 F2 ℂ) (b : F2) : Matrix F2 F2 ℂ := if b = 0 then 1 else w

theorem wpow_mul_self {w : Matrix F2 F2 ℂ} (hw : w * w = 1) (b : F2) :
    wpow w b * wpow w b = 1 := by
  unfold wpow
  split_ifs
  · rw [Matrix.mul_one]
  · exact hw

/-- **The controlled gate `C−W` of eq. (13.19)** on a data qubit and a cat qubit (the pair
`(data, cat)`): `|x⟩ ⊗ |c⟩ ↦ W^c |x⟩ ⊗ |c⟩`. -/
def ctrlW (w : Matrix F2 F2 ℂ) : Matrix (F2 × F2) (F2 × F2) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then wpow w p.2 p.1 q.1 else 0

/-- Bringing in a cat qubit in the state `v` next to a data qubit: `|x⟩ ↦ |x⟩ ⊗ v`. -/
def catIn (v : F2 → ℂ) : Matrix (F2 × F2) F2 ℂ :=
  Matrix.of fun p y => if p.1 = y then v p.2 else 0

/-- The amplitude `⟨μ| H |c⟩ = (-1)^{μ c} / √2` of the `X`-basis readout of a cat qubit. -/
noncomputable def hAmp (μ c : F2) : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn (μ * c)

/-- **The `X` readout of a cat qubit** with result `μ` (Hadamard, then `Z` measurement), the data
qubit untouched: `|x⟩ ⊗ |c⟩ ↦ ⟨μ|H|c⟩ |x⟩`. -/
noncomputable def catOut (μ : F2) : Matrix F2 (F2 × F2) ℂ :=
  Matrix.of fun y p => if p.1 = y then hAmp μ p.2 else 0

/-- An operator `M` on the cat qubit of a pair. -/
def onCat (M : Matrix F2 F2 ℂ) : Matrix (F2 × F2) (F2 × F2) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then M p.2 q.2 else 0

theorem onCat_one : onCat 1 = 1 := by
  ext p q
  simp only [onCat, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

private theorem sum_F2 {M : Type*} [AddCommMonoid M] (f : F2 → M) : ∑ b, f b = f 0 + f 1 := by
  rw [show (Finset.univ : Finset F2) = {0, 1} by decide, Finset.sum_pair (by decide)]

/-- **An undisturbed site**: `⟨μ|H` after `C−W` on the cat basis state `|b⟩` acts on the data
qubit as `⟨μ|H|b⟩ W^b`. -/
theorem catOut_ctrlW_catIn (μ b : F2) (w : Matrix F2 F2 ℂ) :
    catOut μ * ctrlW w * catIn (Pi.single b 1) = hAmp μ b • wpow w b := by
  ext y y'
  simp only [Matrix.mul_apply, catOut, ctrlW, catIn, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, smul_eq_mul, Pi.single_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Bringing in the cat register in the state `γ` next to the data block:
`χ ↦ χ ⊗ γ` on the pairs `(data i, cat i)`. -/
def catEmbed (γ : (ι → F2) → ℂ) : Matrix (ι → F2 × F2) (ι → F2) ℂ :=
  Matrix.of fun σ x => if (fun i => (σ i).1) = x then γ (fun i => (σ i).2) else 0

omit [DecidableEq ι] in
theorem catEmbed_add (γ γ' : (ι → F2) → ℂ) : catEmbed (γ + γ') = catEmbed γ + catEmbed γ' := by
  ext σ x
  simp only [catEmbed, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

omit [DecidableEq ι] in
theorem catEmbed_smul (c : ℂ) (γ : (ι → F2) → ℂ) : catEmbed (c • γ) = c • catEmbed γ := by
  ext σ x
  simp only [catEmbed, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- A product cat state is brought in site by site. -/
theorem catEmbed_blockVec (v : ι → F2 → ℂ) :
    catEmbed (blockVec v) = Matrix.piKron fun i => catIn (v i) := by
  ext σ x
  simp only [catEmbed, catIn, Matrix.of_apply, Matrix.piKron_apply, blockVec_apply]
  by_cases h : (fun i => (σ i).1) = x
  · simp only [h, ↓reduceIte]
    exact Finset.prod_congr rfl fun i _ => by simp [← congrFun h i]
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

/-- The code of the cat state `|0…0⟩ + |1…1⟩`: the multiples of the cat state. Its `s`-filter
consists of the cat states with errors on at most `s` cat qubits, the output of a cat
preparation with at most `s` faults whose errors are not spread (a verified cat). -/
noncomputable def catCode (ι : Type) [Fintype ι] [DecidableEq ι] : QCode (ι → F2) :=
  Submodule.span ℂ {PauliFrame.CatMeasCircuit.catVec ι}

/-- **The Kraus operator of one round of the cat-state measurement of the transversal operator
`⨂ W i`** (Gottesman, Lemma 13.5 with `r = 2`, Figure 12.2 with controlled Cliffords), for the
record `m` of the cat readouts: the cat register in the state `γ` is brought in next to the data
block, the gate `C−W_i` acts on data qubit `i` and cat qubit `i`, followed by a fault operator
`G i` on these two qubits, then a fault operator `M i` on cat qubit `i` before its `X` readout
with result `m i`. The reported bit is `∑ m`. A fault-free location carries the identity. -/
noncomputable def round (W : ι → Matrix F2 F2 ℂ) (γ : (ι → F2) → ℂ)
    (G : ι → Matrix (F2 × F2) (F2 × F2) ℂ) (M : ι → Matrix F2 F2 ℂ) (m : ι → F2) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.piKron (fun i => catOut (m i)) * Matrix.piKron (fun i => onCat (M i)) *
    Matrix.piKron G * Matrix.piKron (fun i => ctrlW (W i)) * catEmbed γ

/-- The round as a linear function of the cat state. -/
noncomputable def roundLin (W : ι → Matrix F2 F2 ℂ) (G : ι → Matrix (F2 × F2) (F2 × F2) ℂ)
    (M : ι → Matrix F2 F2 ℂ) (m : ι → F2) :
    ((ι → F2) → ℂ) →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ where
  toFun γ := round W γ G M m
  map_add' γ γ' := by rw [round, round, round, catEmbed_add, Matrix.mul_add]
  map_smul' c γ := by rw [round, round, catEmbed_smul, Matrix.mul_smul]; rfl

/-- **The algebra of a round**: a sum over the cat value `b` of product operators which, off a
set `T` of sites, are `h b i • W i ^ b`, is `F₀ + F₁ ⨂ W` with `F₀, F₁` supported on `T`. -/
theorem sum_piKron_eq {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1)
    (A : F2 → ι → Matrix F2 F2 ℂ) (h : F2 → ι → ℂ) (T : Finset ι)
    (hA : ∀ b, ∀ i ∉ T, A b i = h b i • wpow (W i) b) :
    ∑ b, Matrix.piKron (A b) =
      Matrix.piKron (fun i => if i ∈ T then A 0 i * wpow (W i) 0 else h 0 i • 1) +
        Matrix.piKron (fun i => if i ∈ T then A 1 i * wpow (W i) 1 else h 1 i • 1) *
          Matrix.piKron W := by
  have key : ∀ b, Matrix.piKron (A b) =
      Matrix.piKron (fun i => if i ∈ T then A b i * wpow (W i) b else h b i • 1) *
        Matrix.piKron (fun i => wpow (W i) b) := by
    intro b
    rw [Matrix.piKron_mul]
    congr 1
    funext i
    split_ifs with hi
    · rw [Matrix.mul_assoc, wpow_mul_self (hW i), Matrix.mul_one]
    · rw [Matrix.smul_mul, Matrix.one_mul, hA b i hi]
  rw [sum_F2, key, key]
  congr 1
  simp [wpow]

/-- A product operator whose factors off `T` are scalar multiples of the identity is supported on
`T`. -/
theorem piKron_ite_smul_mem_siteErrors (B : ι → Matrix F2 F2 ℂ) (c : ι → ℂ) (T : Finset ι) :
    Matrix.piKron (fun i => if i ∈ T then B i else c i • 1) ∈
      siteErrors (fun _ : ι => F2) T.card := by
  have h : (fun i => if i ∈ T then B i else c i • (1 : Matrix F2 F2 ℂ)) =
      fun i => (if i ∈ T then 1 else c i) • (if i ∈ T then B i else 1) := by
    funext i
    split_ifs <;> simp
  have hs : (Matrix.piKron fun i => (if i ∈ T then 1 else c i) •
      (if i ∈ T then B i else (1 : Matrix F2 F2 ℂ))) =
      (∏ i, if i ∈ T then 1 else c i) • Matrix.piKron (fun i => if i ∈ T then B i else 1) := by
    ext x y
    simp only [Matrix.piKron_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  rw [h, hs]
  exact Submodule.smul_mem _ _ ((Matrix.isSupportedOn_piKron_ite T B).mem_siteErrors le_rfl)

omit [Fintype ι] [DecidableEq ι] in
theorem prod_sgn (s : Finset ι) (m : ι → F2) : ∏ i ∈ s, sgn (m i) = sgn (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, sgn_add]

/-- **One round with a cat state having errors on the sites `S`** (a product operator `⨂ N i`,
`N i = 1` off `S`, applied to the cat state), gate faults on the sites `T` and readout faults on
the sites `T'`, is a round of the measurement of `⨂ W i` with `#S + #T + #T'` faults reporting
`∑ m`. -/
theorem round_piKron_catVec {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1) (m : ι → F2)
    {S : Finset ι} (N : ι → Matrix F2 F2 ℂ) (hN : ∀ i ∉ S, N i = 1) {T : Finset ι}
    {G : ι → Matrix (F2 × F2) (F2 × F2) ℂ} (hG : ∀ i ∉ T, G i = 1) {T' : Finset ι}
    {M : ι → Matrix F2 F2 ℂ} (hM : ∀ i ∉ T', M i = 1) :
    IsCliffRound (Matrix.piKron W) (S.card + T.card + T'.card) (∑ i, m i)
      (round W (Matrix.piKron N *ᵥ PauliFrame.CatMeasCircuit.catVec ι) G M m) := by
  set T₀ := S ∪ T ∪ T'
  set A : F2 → ι → Matrix F2 F2 ℂ := fun b i =>
    catOut (m i) * onCat (M i) * G i * ctrlW (W i) * catIn (N i *ᵥ Pi.single b 1)
  have hcat : PauliFrame.CatMeasCircuit.catVec ι =
      ∑ b : F2, blockVec (fun _ : ι => (Pi.single b 1 : F2 → ℂ)) := by
    rw [sum_F2, blockVec_single, blockVec_single]
    rfl
  have hround : round W (Matrix.piKron N *ᵥ PauliFrame.CatMeasCircuit.catVec ι) G M m =
      ∑ b, Matrix.piKron (A b) := by
    rw [hcat, Matrix.mulVec_sum]
    change roundLin W G M m _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change round W _ G M m = _
    rw [piKron_mulVec_blockVec, round, catEmbed_blockVec, Matrix.piKron_mul, Matrix.piKron_mul,
      Matrix.piKron_mul, Matrix.piKron_mul]
  have hA : ∀ b, ∀ i ∉ T₀, A b i = hAmp (m i) b • wpow (W i) b := by
    intro b i hi
    have hiS : i ∉ S := fun h => hi (by simp [T₀, h])
    have hiT : i ∉ T := fun h => hi (by simp [T₀, h])
    have hiT' : i ∉ T' := fun h => hi (by simp [T₀, h])
    simp only [A, hN i hiS, hG i hiT, hM i hiT', onCat_one, Matrix.mul_one, Matrix.one_mulVec]
    exact catOut_ctrlW_catIn (m i) b (W i)
  have hcard : T₀.card ≤ S.card + T.card + T'.card :=
    (Finset.card_union_le _ _).trans (by have := Finset.card_union_le S T; omega)
  rw [hround, sum_piKron_eq hW A (fun b i => hAmp (m i) b) T₀ hA]
  refine ⟨_, siteErrors_mono hcard (piKron_ite_smul_mem_siteErrors _ _ _), _,
    siteErrors_mono hcard (piKron_ite_smul_mem_siteErrors _ _ _), rfl, fun h0 => ?_⟩
  have hT₀ : T₀ = ∅ := by
    rw [← Finset.card_eq_zero]
    omega
  simp only [hT₀, Finset.notMem_empty, ↓reduceIte]
  rw [piKron_smul_one, piKron_smul_one, smul_smul]
  congr 1
  simp only [hAmp, mul_zero, sgn_zero, mul_one, Finset.prod_mul_distrib, prod_sgn]
  ring

/-- **One round with a cat state passing the `s`-filter of the cat code** (for example the output
of a verified cat preparation with `s` faults), gate faults on the sites `T` and readout faults
on the sites `T'`, is a round of the measurement of `⨂ W i` with `s + #T + #T'` faults reporting
`∑ m`. -/
theorem round_isCliffRound {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1) (m : ι → F2)
    {s : ℕ} {γ : (ι → F2) → ℂ} (hγ : γ ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) s)
    {T : Finset ι} {G : ι → Matrix (F2 × F2) (F2 × F2) ℂ} (hG : ∀ i ∉ T, G i = 1)
    {T' : Finset ι} {M : ι → Matrix F2 F2 ℂ} (hM : ∀ i ∉ T', M i = 1) :
    IsCliffRound (Matrix.piKron W) (s + T.card + T'.card) (∑ i, m i) (round W γ G M m) := by
  set P := (cliffRoundSpace (X := fun _ : ι => F2) (Matrix.piKron W) (s + T.card + T'.card)
    (∑ i, m i)).comap (roundLin W G M m)
  let ev : Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] ((ι → F2) → ℂ) :=
    { toFun := fun E => E *ᵥ PauliFrame.CatMeasCircuit.catVec ι
      map_add' := fun E E' => Matrix.add_mulVec E E' _
      map_smul' := fun c E => Matrix.smul_mulVec c E _ }
  have hgen : siteErrors (fun _ : ι => F2) s ≤ P.comap ev := by
    refine iSup_le fun S => ?_
    rw [supportedOperators_eq_span_piKron, Submodule.span_le]
    rintro _ ⟨B, rfl⟩
    have h1 := (round_piKron_catVec hW m (S := S.val) (fun i => if i ∈ S.val then B i else 1)
      (fun i hi => by simp [hi]) hG hM).mono (s' := s + T.card + T'.card)
      (by have := S.property; omega)
    exact h1
  have hle : filterSpace (X := fun _ : ι => F2) (catCode ι) s ≤ P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨E, hE, ψ, hψ, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hψ
    rw [Matrix.mulVec_smul]
    exact P.smul_mem a (hgen hE)
  exact hle hγ

end CliffordCat

/-! ### Lemma 13.5 for stabilizer codes -/

section Stabilizer

open QCode CliffordCat PauliFrame.CatMeasCircuit

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ]

/-- **Lemma 13.5 (measurement form) for a stabilizer code, in Hilbert space.** Let `⨂ W i`
(`W i² = 1`) be a transversal operator of a stabilizer code of distance at least `2 t + 1`
implementing the logical operator `Ū`. Run `2 t + 1` rounds of the cat-state measurement of
`⨂ W i` (round `i`: a cat state passing the `sc i`-filter of the cat code, the gates `C−W_j`,
arbitrary operators `G i j` on the two qubits of the gates of the sites `T i` and `M i j` on the
cat qubits of the sites `T' i`, cat readout record `m i`), interleaved with `2 t` EC branches
`B j` with `sB j` faults, and report the majority of the parities `∑ m i`. Every Kraus operator
satisfies the MCP (Definition 10.15) for the ideal measurement of `Ū` onto that majority, with the
total number of faults. Faults are arbitrary operators, in particular `X` errors on cat qubits,
which become non-Pauli errors on the data. -/
theorem StabCode.Frame.catRounds_isFTMeas {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1)
    {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * Ubar)
    {γ : ℕ → (ι → F2) → ℂ} {sc : ℕ → ℕ}
    (hγ : ∀ i, γ i ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) (sc i))
    {T T' : ℕ → Finset ι} {G : ℕ → ι → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → ι → Matrix F2 F2 ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (m : ℕ → ι → F2)
    {B : ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B j) (sB j)) :
    (F.toIdealDecoder z hMin hd).IsFTMeas
      (logProj Ubar (majority (2 * t + 1) fun i => ∑ j, m i j))
      (repProd (fun i => round W (γ i) (G i) (M i) (m i)) B (2 * t))
      (∑ i ∈ range (2 * t + 1), (sc i + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * t), sB j) :=
  (F.piKron_isLogicalInvolution z hMin hd hW hU).repProd_isFTMeas
    (fun i _ => round_isCliffRound hW (m i) (hγ i) (hG i) (hM i)) hB

/-- **Lemma 13.5 (preparation form) for a stabilizer code, in Hilbert space.** With the rounds of
`StabCode.Frame.catRounds_isFTMeas`, an EC branch `B₀` with `f₀` faults applied first to an
arbitrary state `ψ`, and `v` spanning the eigenspace `b₀` of `Ū`, keeping the output when the
majority is `b₀` gives a fault-tolerant preparation of `v` (Definitions 10.13–10.14). -/
theorem StabCode.Frame.catRounds_isFTPrep {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1)
    {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * Ubar)
    {γ : ℕ → (ι → F2) → ℂ} {sc : ℕ → ℕ}
    (hγ : ∀ i, γ i ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) (sc i))
    {T T' : ℕ → Finset ι} {G : ℕ → ι → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → ι → Matrix F2 F2 ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (m : ℕ → ι → F2)
    {B : ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B j) (sB j))
    {B₀ : Matrix (ι → F2) (ι → F2) ℂ} {f₀ : ℕ} (hB₀ : (F.toIdealDecoder z hMin hd).IsFTEC B₀ f₀)
    {v : (lam → F2) → ℂ}
    (hv : ∀ y, ∃ a : ℂ, logProj Ubar (majority (2 * t + 1) fun i => ∑ j, m i j) *ᵥ y = a • v)
    (ψ : (ι → F2) → ℂ) :
    (F.toIdealDecoder z hMin hd).IsFTPrep v
      (repProd (fun i => round W (γ i) (G i) (M i) (m i)) B (2 * t) *ᵥ (B₀ *ᵥ ψ))
      (f₀ + (∑ i ∈ range (2 * t + 1), (sc i + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * t), sB j)) :=
  (F.piKron_isLogicalInvolution z hMin hd hW hU).repProd_isFTPrep
    (fun i _ => round_isCliffRound hW (m i) (hγ i) (hG i) (hM i)) hB hB₀ hv ψ

open PauliFrame PauliFrame.ECCircuit in
/-- **Lemma 13.5 with Knill EC, unconditionally for every stabilizer code**: the EC branches are
Kraus operators of the noisy Knill EC circuit with arbitrary CP faults on fault paths `Φ j`
(Theorem 12.6 in Hilbert space). -/
theorem StabCode.Frame.catRounds_knill_isFTMeas {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1)
    {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * Ubar)
    {γ : ℕ → (ι → F2) → ℂ} {sc : ℕ → ℕ}
    (hγ : ∀ i, γ i ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) (sc i))
    {T T' : ℕ → Finset ι} {G : ℕ → ι → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → ι → Matrix F2 F2 ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (m : ℕ → ι → F2) (mx mz : ℕ → ι → F2)
    {Φ : ℕ → Finset (KnillLoc ι (Fin 2 × ι))} {A : ℕ → KnillLoc ι (Fin 2 × ι) → Type*}
    {K : ∀ j l, A j l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : ∀ j, (knillCircuit (Subtype.val : S.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) (idealPrep (bellState S)) (mx j) (mz j)).IsKrausFault
        (Φ j) (K j)) (a : ∀ j l, A j l) :
    (F.toIdealDecoder z hMin hd).IsFTMeas
      (logProj Ubar (majority (2 * t + 1) fun i => ∑ j, m i j))
      (repProd (fun i => round W (γ i) (G i) (M i) (m i)) (fun j =>
        (knillCircuit (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
          (idealPrep (bellState S)) (mx j) (mz j)).krausOp (K j) (a j)) (2 * t))
      (∑ i ∈ range (2 * t + 1), (sc i + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * t), (Φ j).card) :=
  F.catRounds_isFTMeas z hMin hd hW hU hγ hG hM m fun j _ =>
    StabCode.Frame.knillCircuit_isFTEC S hd F z hMin (mx j) (mz j) (hK j) (a j)

end Stabilizer

/-! ### Example: measuring the logical Hadamard of the Steane code -/

namespace CliffordCat

open QCode

/-- The one-qubit Hadamard matrix, `H a b = (-1)^{a b} / √2`. -/
noncomputable def hadOne : Matrix F2 F2 ℂ := Matrix.of hAmp

private theorem inv_sqrt_two_mul_self' :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem hadOne_mul_self : hadOne * hadOne = 1 := by
  have h11 : (1 : F2) * 1 = 1 := by decide
  have h := inv_sqrt_two_mul_self'
  ext a b
  rw [Matrix.mul_apply, sum_F2]
  simp only [hadOne, hAmp, Matrix.of_apply]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp only [mul_zero, mul_one, h11, sgn_zero, sgn_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : F2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : F2) ≠ 0 by decide)] <;>
    first | ring1 | linear_combination 2 * h

/-- The ideal cat state passes the `0`-filter of the cat code. -/
theorem catVec_mem_filterSpace {ι : Type} [Fintype ι] [DecidableEq ι] :
    PauliFrame.CatMeasCircuit.catVec ι ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) 0 := by
  simpa using mulVec_mem_filterSpace (C := catCode ι) (one_mem_siteErrors 0)
    (Submodule.mem_span_singleton_self (PauliFrame.CatMeasCircuit.catVec ι))

open HilbertStrip.CodeSim in
/-- **The transversal Hadamard of the Steane code is `H^⊗7`** as a product operator. -/
theorem hadMat_eq_piKron : hadMat = Matrix.piKron fun _ : Fin 7 => hadOne := by
  ext c a
  simp only [hadMat, Matrix.of_apply, Matrix.piKron_apply, hadOne, hAmp,
    PauliFrame.ECCircuit.hadRow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, prod_sgn, dotProduct]

/-- The logical Hadamard of one encoded qubit, `H̄ s t = (-1)^{s t} / √2`. -/
noncomputable abbrev hBar : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ := Clifford.hadamard (0 : Fin 1)

/-- **The `H`-type magic state** `(1 + H) |0⟩ / 2 ∝ cos(π/8) |0⟩ + sin(π/8) |1⟩`, the
`+1` eigenvector of the Hadamard (Gottesman, Section 13.3, used with Lemma 13.5 to prepare the
magic state for the `π/8` gate). -/
noncomputable def magicH : (Fin 1 → F2) → ℂ := logProj hBar 0 *ᵥ Pi.single 0 1

/-- **The `+1` eigenspace of the logical Hadamard is spanned by `magicH`.** -/
theorem logProj_hBar_mulVec (y : (Fin 1 → F2) → ℂ) :
    ∃ a : ℂ, logProj hBar 0 *ᵥ y = a • magicH := by
  set q : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hq : q * q = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    norm_num at hq
  have hsum : ∀ f : (Fin 1 → F2) → ℂ, ∑ x, f x = f (fun _ => 0) + f (fun _ => 1) := by
    intro f
    rw [← (Equiv.funUnique (Fin 1) F2).symm.sum_comp, sum_F2]
    rfl
  have hP : ∀ s x : Fin 1 → F2, logProj hBar 0 s x =
      (1 / 2) * ((if s 0 = x 0 then 1 else 0) + q⁻¹ * sgn (s 0 * x 0)) := by
    intro s x
    simp only [logProj, sgn_zero, one_smul, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, smul_eq_mul, hBar, HilbertStrip.CodeSim.hadamard_one_apply, q]
    congr 2
    simp only [funext_iff, Fin.forall_fin_one]
  refine ⟨y (fun _ => 0) + (q - 1) * y (fun _ => 1), ?_⟩
  ext s
  simp only [magicH, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hsum, hP,
    Pi.single_apply]
  have h11 : (1 : F2) * 1 = 1 := by decide
  have hz0 : (fun _ : Fin 1 => (0 : F2)) = 0 := rfl
  have hz1 : (fun _ : Fin 1 => (1 : F2)) ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
  rcases F2.eq_zero_or_eq_one (s 0) with h | h <;>
    simp only [h, mul_zero, mul_one, h11, sgn_zero, sgn_one, ↓reduceIte, hz0, hz1,
      show (0 : F2) ≠ 1 by decide, show (1 : F2) ≠ 0 by decide] <;>
    simp <;> field_simp <;> first | ring1 | linear_combination (-y fun _ => 1) * hq

end CliffordCat

section SteaneHadamard

open QCode CliffordCat PauliFrame.CatMeasCircuit HilbertStrip.CodeSim

/-- The Steane code corrects one error: distance at least `2 · 1 + 1`. -/
theorem steane_distGE : Steane713.code.DistGE (2 * 1 + 1) :=
  Steane713.distGE_code

variable {κ : Type} [Fintype κ] [DecidableEq κ] (F : Steane713.code.Frame (Fin 1) κ)
  (hZ : F.zbar 0 = Steane713.logicalZ) (hX : F.xbar 0 = Steane713.logicalX)
  (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)

include hZ hX in
/-- **Lemma 13.5 for the logical Hadamard of the Steane code** (`t = 1`, three rounds of the
cat-state measurement of `H^⊗7` with controlled Hadamards, two EC branches): every Kraus operator
satisfies the MCP for the ideal measurement of `H̄` onto the majority of the reported bits. -/
theorem steane_catHadamard_isFTMeas {γ : ℕ → (Fin 7 → F2) → ℂ} {sc : ℕ → ℕ}
    (hγ : ∀ i, γ i ∈ filterSpace (X := fun _ : Fin 7 => F2) (catCode (Fin 7)) (sc i))
    {T T' : ℕ → Finset (Fin 7)} {G : ℕ → Fin 7 → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → Fin 7 → Matrix F2 F2 ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (m : ℕ → Fin 7 → F2)
    {B : ℕ → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * 1, (F.toIdealDecoder z hMin steane_distGE).IsFTEC (B j) (sB j)) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTMeas
      (logProj hBar (majority (2 * 1 + 1) fun i => ∑ j, m i j))
      (repProd (fun i => round (fun _ => hadOne) (γ i) (G i) (M i) (m i)) B (2 * 1))
      (∑ i ∈ range (2 * 1 + 1), (sc i + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * 1), sB j) :=
  F.catRounds_isFTMeas z hMin steane_distGE (fun _ => hadOne_mul_self)
    (by rw [← hadMat_eq_piKron]; exact hadMat_mul_encoderMatrix F hZ hX z) hγ hG hM m hB

include hZ hX in
/-- **Fault-tolerant preparation of the encoded `H`-type magic state of the Steane code**
(Lemma 13.5 as used in Section 13.3): after an EC branch on an arbitrary input, three rounds of
the cat-state measurement of `H^⊗7` interleaved with two EC branches, kept when the majority of
the reported bits is `0`, give a fault-tolerant preparation of the `+1` eigenstate `magicH` of
the logical Hadamard. -/
theorem steane_catHadamard_isFTPrep_magicH {γ : ℕ → (Fin 7 → F2) → ℂ} {sc : ℕ → ℕ}
    (hγ : ∀ i, γ i ∈ filterSpace (X := fun _ : Fin 7 => F2) (catCode (Fin 7)) (sc i))
    {T T' : ℕ → Finset (Fin 7)} {G : ℕ → Fin 7 → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → Fin 7 → Matrix F2 F2 ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (m : ℕ → Fin 7 → F2)
    (hmaj : majority (2 * 1 + 1) (fun i => ∑ j, m i j) = 0)
    {B : ℕ → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * 1, (F.toIdealDecoder z hMin steane_distGE).IsFTEC (B j) (sB j))
    {B₀ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {f₀ : ℕ}
    (hB₀ : (F.toIdealDecoder z hMin steane_distGE).IsFTEC B₀ f₀)
    (ψ : (Fin 7 → F2) → ℂ) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicH
      (repProd (fun i => round (fun _ => hadOne) (γ i) (G i) (M i) (m i)) B (2 * 1) *ᵥ
        (B₀ *ᵥ ψ))
      (f₀ + (∑ i ∈ range (2 * 1 + 1), (sc i + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * 1), sB j)) :=
  F.catRounds_isFTPrep z hMin steane_distGE (fun _ => hadOne_mul_self)
    (by rw [← hadMat_eq_piKron]; exact hadMat_mul_encoderMatrix F hZ hX z) hγ hG hM m hB hB₀
    (by rw [hmaj]; exact logProj_hBar_mulVec) ψ

/-- **The hypotheses are satisfiable**: frames of least weight of the Steane code with the
transversal logical operators and encoded zero states exist, and the fault-free cat state passes
the `0`-filter of the cat code. -/
theorem steane_catHadamard_hypotheses :
    (∃ F : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank),
      F.zbar 0 = Steane713.logicalZ ∧ F.xbar 0 = Steane713.logicalX ∧ F.IsMinWeight ∧
        Nonempty F.toLogicalFrame.ZeroState) ∧
    PauliFrame.CatMeasCircuit.catVec (Fin 7) ∈
      filterSpace (X := fun _ : Fin 7 => F2) (catCode (Fin 7)) 0 := by
  obtain ⟨F, hZ, hX, hMin⟩ := exists_frame_transversal
  exact ⟨⟨F, hZ, hX, hMin, F.toLogicalFrame.nonempty_zeroState⟩, catVec_mem_filterSpace⟩

end SteaneHadamard
