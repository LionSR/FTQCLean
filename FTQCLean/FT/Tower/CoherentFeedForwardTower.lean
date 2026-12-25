/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentEntangledInput

/-!
# Theorem 15.5 for Clifford + `T` circuits (`T` by injection with feed-forward) under coherent noise

`FTQCLean.FT.Tower.CoherentInput` proves Gottesman's Theorem 15.5, as a statistical distance,
for Clifford circuits on noiselessly encoded inputs (magic states included) under coherent
non-Markovian noise with a shared bath, but without classical feed-forward, so without `T`
gates. This file adds the feed-forward: **every Clifford circuit with causal classical
feed-forward on an encoded input** (`MTower.FCircuit`; in particular every Clifford + `T`
circuit, each `T` gate an injection of an encoded magic state `|A⟩` with the `S` correction
controlled by the outcome), simulated by the feed-forward Steane tower `MTower.ilevel` whose
controller decodes the logical record in time order and chooses the transversal gates, under
coherent noise (`QFF.FFNoise`), reproduces the adaptive Born law of the circuit
(`MTower.FCircuit.adaptLaw`) to within `2 ε (1 + ε)`, `ε = (1 + p_L) ^ T - 1`, **with no
dependence on the number of branches of the feed-forward**.

## The argument

`FTQCLean.FT.Tower.CoherentEntangledInput` proves the theorem for encoded inputs entangled with
the bath, `∑ₖ |0⟩ ⊗ Enc ψₖ ⊗ eₖ` with `eₖ` orthonormal (`QEnt.statDist_ff_ent`). A pure input
`|0⟩ ⊗ Enc ψ ⊗ h₀` with a unit bath vector `h₀` is the case of one term, which gives the
statements of this file. The covariance argument of `QIn.gram_runsI` does not pass a controlled `S`
(a logical `X̄` on the magic input flips the decoded control and comes out as a transversal `S̄`,
not a Pauli frame); it is applied to the slices of the tower, one for every logical record, and
the slices are glued by causality.

## Main statements

* `QFF.statDist_ff_le` (**Theorem 15.5 with feed-forward on encoded inputs**): below the
  threshold `p_th = 1 / 10484640`, the outcome distribution of the level `L` is within
  `2 ε (1 + ε)` of the adaptive Born law, `ε = (1 + p_th (q₀ / p_th) ^ (2 ^ L)) ^ T - 1`.
* `QFF.exists_level_statDist_ff_le` (**the threshold**) and `QFF.exists_level_polylog_statDist_ff`
  (**with the overhead**: accuracy `4 δ` at a level with at most `450 x ^ (log₂ 450) T`
  locations, `x = O(log (T / δ))`, for random outcomes).
* `QFF.statDist_ff_le_of_near` (**imperfect encoded inputs**): an initial state of computer and
  bath within `η` of the ideal encoded input adds at most `η (2 + η) / 2`.
* `QFF.rotFF`, `QFF.exists_level_rot_ff`: the coherent over-rotations `exp(-i θ Z)` after every
  location, on every branch, are such noise; every Clifford circuit with feed-forward on every
  encoded input is simulated to any accuracy for `|θ| < 1 / 10484640`.
* `QFF.exists_level_tInj_rot` (**the `T` gate by injection under coherent noise**): the circuit
  `MTower.tInj` on `|0⟩ ⊗ |A⟩` gives `0` with probability `(2 + √2) / 4` to any accuracy under
  over-rotations of every angle `|θ| < 1 / 10484640`: non-stabilizer statistics that require the
  feed-forward (without it the outcome is uniform, `MTower.tInj_noFF`).

## Restrictions, and what remains

* The magic states are an input supplied noiselessly encoded `L` times, as in `MTower`; their
  fault-tolerant preparation inside the coherent tower (injection by noisy encoders as in
  `MInj`, then distillation as in `CTower`) is not modelled. `QFF.statDist_ff_le_of_near`
  reduces it to producing a state within `η` of the ideal encoded input, entangled with the bath
  or not.
* The classical controller is noiseless (it decodes and chooses the gates exactly), as in the
  book; the noise may depend on the classical information it has.
* The noise is isometric with outcome-independent ideal bath dynamics, as in the Clifford theorem
  (`QIn.statDist_input_le`); the constant is `10484640` and the code the Steane code.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5, Lemma 15.7, eqs. (15.34)-(15.38), (15.67), (15.97)-(15.104)),
Section 15.1.1 (approximate gates), Section 13.2 (magic states, `T` by injection), Section 14.7
(Definition 14.9, Theorem 14.7).
-/

open Matrix Finset

namespace QFF

open CSSTower HTower STower QCoh CoherentTower MTower QRead ATower QIn QEnt

/-! ### Theorem 15.5 for Clifford circuits with feed-forward -/

section Main

/-- A unit vector is an orthonormal family of one vector. -/
theorem orthonormal_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {h₀ : H}
    (hn₀ : ‖h₀‖ = 1) : Orthonormal ℂ fun _ : Fin 1 => h₀ :=
  ⟨fun _ => hn₀, fun i j hij => absurd (Subsingleton.elim i j) hij⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Theorem 15.5 for Clifford circuits with classical feed-forward on encoded inputs, under
coherent noise** (Clifford + `T` by injection of encoded magic states). Let `A` be a Clifford
circuit with causal feed-forward (`MTower.FCircuit`: the gates of a location chosen on the
outcomes of smaller rank, e.g. the `S` correction of a `T` injection), `ψ` a unit input vector
(magic states on the magic qubits), supplied noiselessly encoded `L` times. Let the level `L`
of the feed-forward tower (`MTower.ilevel`) run under coherent non-Markovian noise with a shared
bath (`QFF.FFNoise`: on every branch an isometric `QCoh.QNoise` of amplitude `q₀` below the
threshold, with outcome-independent ideal bath dynamics, causal in the branch), its controller
decoding the logical record in time order and choosing the gates. Then the outcome distribution
(the readout of the decoded record) is within statistical distance `2 ε (1 + ε)` of the adaptive
Born law of `A` on `ψ`, `ε = (1 + p_L) ^ T - 1`, `p_L = p_th (q₀ / p_th) ^ (2 ^ L)`,
`p_th = 1 / 10484640`, `T` the number of locations of `A`, **independently of the number of
branches**. -/
theorem statDist_ff_le (A : FCircuit Out) {ψ : (A.C.Q → F2) → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1)
    (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hth : q₀ ≤ thresholdRate cohS 1) (N : FFNoise (ilevel A (vecMulVec ψ (star ψ)) L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) (h₀ : H) (hn₀ : ‖h₀‖ = 1) :
    totalVariationDistance (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ)) L).dec
        (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1)))
        (N.evolution (vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀)))
      (A.adaptLaw (vecMulVec ψ (star ψ))) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1)) := by
  have h := statDist_ff_ent_aux A (fun _ : Fin 1 => ψ) (by simpa using hψ) (orthonormal_const hn₀)
    (ρ := vecMulVec ψ (star ψ)) (by simp) L hq₀ hsmall hth N hN hB
  simpa only [Fin.sum_univ_one] using h

end Main

/-! ### The threshold and the overhead -/

section Threshold

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Theorem 15.5 with feed-forward, the threshold**: for every coherent amplitude
`q₀ < 1 / 10484640` and every `δ > 0`, from some level on, every isometric causal coherent noise
with feed-forward of amplitude `q₀` with outcome-independent ideal bath dynamics gives, for every
unit input `ψ` (magic states included), an outcome distribution within statistical distance `δ`
of the adaptive Born law of `A` on `ψ`. -/
theorem exists_level_statDist_ff_le (A : FCircuit Out) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hlt : q₀ < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀, ∀ L ≥ L₀, ∀ ψ : (A.C.Q → F2) → ℂ, ∑ y, ‖ψ y‖ ^ 2 = 1 →
      ∀ N : FFNoise (ilevel A (vecMulVec ψ (star ψ)) L) H q₀, (∀ κ, (N.N κ).IsIsometric) →
        (∀ κ, (N.N κ).BathIndep) → ∀ h₀ : H, ‖h₀‖ = 1 →
          totalVariationDistance (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ))
              L).dec
              (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1)))
              (N.evolution (vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀)))
            (A.adaptLaw (vecMulVec ψ (star ψ))) ≤ δ := by
  have hth : q₀ < thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hlt
  set η := min 1 (δ / 4) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohS_pos one_ne_zero hq₀ hth
    (Fintype.card A.C.L) hη0
  refine ⟨L₀, fun L hL ψ hψ N hN hB h₀ hn₀ => ?_⟩
  refine (statDist_ff_le A hψ L hq₀ (small_cohS hq₀ hlt.le) hth.le N hN hB h₀ hn₀).trans ?_
  set e := (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1
  have he : e < η := hL₀ L hL
  have he0 : 0 ≤ e := by
    have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L :=
      one_le_pow₀ (by linarith)
    simp only [e]
    linarith
  have h1 : η ≤ 1 := min_le_left _ _
  have h2 : η ≤ δ / 4 := min_le_right _ _
  nlinarith

/-- **Theorem 15.5 with feed-forward and its overhead** (Gottesman, Theorem 15.5: "the overhead
is polylogarithmic in `T / ε`"): for every Clifford circuit with causal feed-forward `A` of `T`
locations, every coherent amplitude `0 < q < 1 / 10484640` and every accuracy `0 < δ ≤ 1`, there
is a level `L` at which every isometric causal coherent noise with feed-forward of amplitude `q`
with outcome-independent ideal bath dynamics, on every encoded unit input, gives an outcome
distribution within statistical distance `4 δ` of the adaptive Born law, and the level-`L`
circuit has at most `450 x ^ (log₂ 450) T` locations,
`x = max 1 (log (e T / (c δ)) / log (1 / (c q)))`, `c = 10484640`. -/
theorem exists_level_polylog_statDist_ff (A : FCircuit Out) {q : ℝ} (hq : 0 < q)
    (hq1 : q < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ ψ : (A.C.Q → F2) → ℂ, ∑ y, ‖ψ y‖ ^ 2 = 1 →
      ∀ N : FFNoise (ilevel A (vecMulVec ψ (star ψ)) L) H q, (∀ κ, (N.N κ).IsIsometric) →
        (∀ κ, (N.N κ).BathIndep) → ∀ h₀ : H, ‖h₀‖ = 1 →
          totalVariationDistance (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ))
              L).dec
              (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1)))
              (N.evolution (vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀)))
            (A.adaptLaw (vecMulVec ψ (star ψ))) ≤ 4 * δ) ∧
      ∀ ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ, (Fintype.card (ilevel A ρ L).B.L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card A.C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * q))) ^ Real.logb 2 450 * Fintype.card A.C.L := by
  obtain ⟨L, hL, hcard⟩ := exists_level_polylog A hq hq1 hδ hδ1
  refine ⟨L, fun ψ hψ N hN hB h₀ hn₀ => ?_, hcard⟩
  have hth : q ≤ thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hq1.le
  exact (statDist_ff_le A hψ _ hq.le (small_cohS hq.le hq1.le) hth N hN hB h₀ hn₀).trans hL

end Threshold

/-! ### The `T` gate by injection under coherent over-rotations -/

section Rot

variable {Out : Type} {A : FCircuit Out}

theorem opOf_slice (lv : ILevel A) (κ : A.C.L → Bool) (l : lv.B.L) :
    opOf (lv.slice κ) l = opOf lv.B l :=
  rfl

theorem idealK_slice (lv : ILevel A) {κ κ' : A.C.L → Bool} {l : lv.B.L}
    (h1 : lv.hadK κ l = lv.hadK κ' l) (h2 : lv.phK κ l = lv.phK κ' l) (op : Op lv.B.Q)
    (b : Bool) : idealK (lv.slice κ) (l, op) b = idealK (lv.slice κ') (l, op) b := by
  change skraus (lv.B.basis l) (lv.hadK κ l) (lv.phK κ l) (lv.B.dg l) op 0 b =
    skraus (lv.B.basis l) (lv.hadK κ' l) (lv.phK κ' l) (lv.B.dg l) op 0 b
  rw [h1, h2]

/-- **Coherent over-rotations with feed-forward** (Section 15.1.1): on every branch, every
location of the slice is followed by `exp(-i θ Z)` on its first qubit (`QCoh.rotNoise`), the
bath idle. Causal since the gates are (`MTower.IGood.flags`). -/
noncomputable def rotFF (lv : ILevel A) (hg : IGood A lv) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (θ : ℝ) : FFNoise lv H (Real.sqrt (2 - 2 * Real.cos θ)) where
  N κ := rotNoise (lv.slice κ) θ
  causal κ κ' l h := by
    obtain ⟨h1, h2⟩ := hg.flags κ κ' l h
    constructor
    · change slotOp l (fun b => zRot θ (opQ (opOf (lv.slice κ) l)) *
          idealK (lv.slice κ) (l, opOf (lv.slice κ) l) b) (fun _ => ContinuousLinearMap.id ℂ H) =
        slotOp l (fun b => zRot θ (opQ (opOf (lv.slice κ') l)) *
          idealK (lv.slice κ') (l, opOf (lv.slice κ') l) b) (fun _ => ContinuousLinearMap.id ℂ H)
      simp only [opOf_slice, idealK_slice lv h1 h2]
    · change slotOp l (fun b => idealK (lv.slice κ) (l, opOf (lv.slice κ) l) b)
          (fun _ => ContinuousLinearMap.id ℂ H) =
        slotOp l (fun b => idealK (lv.slice κ') (l, opOf (lv.slice κ') l) b)
          (fun _ => ContinuousLinearMap.id ℂ H)
      simp only [opOf_slice, idealK_slice lv h1 h2]

theorem sum_norm_psiA : ∑ y, ‖MTower.psiA y‖ ^ 2 = 1 := by
  have h := isDensity_rhoA.trace_eq
  rw [rhoA, Matrix.trace_vecMulVec] at h
  have h' := congrArg Complex.re h
  rwa [re_dotProduct_star', Complex.one_re] at h'

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]

/-- **Theorem 15.5 for the `T` gate by injection under coherent over-rotations** (concrete
instance): the circuit `MTower.tInj` (prepare `|+⟩`, inject `T` from the magic qubit in
`|A⟩ = T |+⟩` by a `CNOT` and a `Z` measurement, apply `S` **when the decoded outcome is `1`**,
apply `S†`, measure in the `X` basis), its input `|0⟩ ⊗ |A⟩` encoded `L` times, run on the level
`L` of the feed-forward Steane tower with every physical location followed by the over-rotation
`exp(-i θ Z)`, the controller decoding in time order and choosing the transversal `S` gates. For
every angle `|θ| < 1 / 10484640` and every `δ > 0`, from some level on the outcome distribution
is within statistical distance `δ` of `((2 + √2) / 4, (2 - √2) / 4)`: the statistics of
`T† |+⟩` measured in the `X` basis, which no stabilizer input gives and which without the
feed-forward would be uniform (`MTower.tInj_noFF`). -/
theorem exists_level_tInj_rot {θ : ℝ} (hθ : |θ| < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀, ∀ L ≥ L₀, ∀ h₀ : H, ‖h₀‖ = 1 →
      totalVariationDistance (outDistQ (fun p => tInj.C.readout ((ilevel tInj rhoA L).dec
          (regRec (ilevel tInj rhoA L).B.prog p.1)))
          ((rotFF (ilevel tInj rhoA L) (igood_level isDensity_rhoA L) H θ).evolution
            (vec 0 (encN tInj rhoA L MTower.psiA) h₀)))
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤ δ := by
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_ff_le (H := H) tInj
    (Real.sqrt_nonneg (2 - 2 * Real.cos θ)) ((sqrt_two_sub_two_cos_le θ).trans_lt hθ) hδ
  refine ⟨L₀, fun L hL h₀ hn₀ => ?_⟩
  have h := hL₀ L hL MTower.psiA sum_norm_psiA
    (rotFF (ilevel tInj rhoA L) (igood_level isDensity_rhoA L) H θ)
    (fun κ => rotNoise_isIsometric _ θ) (fun κ => rotNoise_bathIndep _ θ) h₀ hn₀
  have e : tInj.adaptLaw (vecMulVec MTower.psiA (star MTower.psiA)) =
      fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4 := tInj_adaptLaw
  rw [e] at h
  exact h

end Rot

/-! ### Imperfect encoded inputs -/

section Robust

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Theorem 15.5 with feed-forward on imperfect encoded inputs**: if the actual initial state
`Ψ₀` of computer and bath (the magic states prepared by any process, possibly entangled with the
bath) is within `η` of the ideal encoded input `|0⟩ ⊗ Enc ψ ⊗ h₀`, the outcome distribution is
within `2 ε (1 + ε) + η (2 + η) / 2` of the adaptive Born law of `A` on `ψ`. -/
theorem statDist_ff_le_of_near (A : FCircuit Out) {ψ : (A.C.Q → F2) → ℂ}
    (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hth : q₀ ≤ thresholdRate cohS 1) (N : FFNoise (ilevel A (vecMulVec ψ (star ψ)) L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) (h₀ : H) (hn₀ : ‖h₀‖ = 1)
    {η : ℝ} (Ψ₀ : StateSp (Cfg (ilevel A (vecMulVec ψ (star ψ)) L).B.L
      (ilevel A (vecMulVec ψ (star ψ)) L).B.Q) H)
    (hΨ₀ : ‖Ψ₀ - vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀‖ ≤ η) :
    totalVariationDistance (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ)) L).dec
        (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1))) (N.evolution Ψ₀))
      (A.adaptLaw (vecMulVec ψ (star ψ))) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card A.C.L - 1)) +
        η * (2 + η) / 2 :=
  statDist_ff_ent_of_near A (fun _ : Fin 1 => ψ) (by simpa using hψ) (orthonormal_const hn₀)
    (by simp) L hq₀ hsmall hth N hN hB Ψ₀ (by simpa only [Fin.sum_univ_one] using hΨ₀)

end Robust

/-! ### Every Clifford + `T` circuit under coherent over-rotations -/

section RotAll

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Theorem 15.5 for every Clifford circuit with feed-forward under coherent over-rotations**
(Section 15.1.1 with Theorem 15.5): for every angle `|θ| < 1 / 10484640` and every `δ > 0`, from
some level on, the feed-forward tower of `A` with every physical location followed by
`exp(-i θ Z)`, on every noiselessly encoded unit input `ψ`, gives an outcome distribution within
statistical distance `δ` of the adaptive Born law of `A` on `ψ`. -/
theorem exists_level_rot_ff (A : FCircuit Out) {θ : ℝ} (hθ : |θ| < 1 / 10484640) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ L₀, ∀ L ≥ L₀, ∀ ψ : (A.C.Q → F2) → ℂ, ∀ hψ : ∑ y, ‖ψ y‖ ^ 2 = 1, ∀ h₀ : H, ‖h₀‖ = 1 →
      totalVariationDistance (outDistQ (fun p => A.C.readout ((ilevel A (vecMulVec ψ (star ψ))
          L).dec
          (regRec (ilevel A (vecMulVec ψ (star ψ)) L).B.prog p.1)))
          ((rotFF (ilevel A (vecMulVec ψ (star ψ)) L)
            (igood_level (QIn.isDensity_pure (v := ψ) hψ) L) H θ).evolution
            (vec 0 (encN A (vecMulVec ψ (star ψ)) L ψ) h₀)))
        (A.adaptLaw (vecMulVec ψ (star ψ))) ≤ δ := by
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_ff_le (H := H) A
    (Real.sqrt_nonneg (2 - 2 * Real.cos θ)) ((sqrt_two_sub_two_cos_le θ).trans_lt hθ) hδ
  refine ⟨L₀, fun L hL ψ hψ h₀ hn₀ => ?_⟩
  exact hL₀ L hL ψ hψ (rotFF (ilevel A (vecMulVec ψ (star ψ)) L)
    (igood_level (QIn.isDensity_pure (v := ψ) hψ) L) H θ) (fun _ => rotNoise_isIsometric _ θ)
    (fun _ => rotNoise_bathIndep _ θ) h₀ hn₀

end RotAll

end QFF
