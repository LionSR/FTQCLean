/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentInputGram
import FTQCLean.FT.Tower.CoherentCliffordPolylog

/-!
# Theorem 15.5 for Clifford circuits on encoded non-stabilizer inputs under coherent noise

The coherent threshold of `FTQCLean.FT.Tower.CoherentCliffordLiftLines`
(`QCoh.exists_level_statDist_le_clifford`) covers Clifford circuits on `|0…0⟩`, and
`FTQCLean.FT.Tower.CoherentReadout` the transversal readout of encoded magic states. This file
proves Gottesman's Theorem 15.5, as a statistical distance, for **every Clifford circuit acting on
a noiselessly encoded input state**, magic states included, under coherent non-Markovian noise
with a shared bath: the gates, the Steane error correction and the measurements of the
concatenated tower all act on the encoded non-stabilizer state.

## The model

* **The circuit**: any Clifford circuit `C` (`STower.Circuit`: preparations of `|0⟩`/`|+⟩`,
  `CNOT`, `H`, `S`, `S†`, waits, `Z`/`X` measurements, any classical readout of the record); no
  location needs to act on prepared qubits. Its level-`L` simulation is `MTower.towerI C L`
  (`C_{k+1} = FT(C_k)`, the Steane gadgets with Steane error correction on every link).
* **The input**: any vector `ψ` of norm one on the qubits of `C` (magic states `|A⟩ = T|+⟩` on
  some qubits, `|0⟩` on others), supplied noiselessly encoded `L` times (`QIn.encVI`, the vector
  form of `MTower.inputI`, as in `MTower`); the bath starts in `h₀`.
* **The noise**: `QCoh.QNoise` on the level-`L` circuit: every location `V l = G l + (V l - G l)`,
  the faulty part any operator of norm at most `q` on the qubits of the location, its cell and a
  shared bath; isometric (`QNoise.IsIsometric`) with outcome-independent ideal bath dynamics
  (`QNoise.BathIndep`), as in the Clifford theorem.
* **The ideal outcome distribution**: the Born rule of `C` on `ψ` (`MTower.bornLawI C
  |ψ⟩⟨ψ| 0`).

## The argument

The evolution is the sum of the fault-path operators; those with a bad level-`0` image have norm
at most `ε = (1 + p_L) ^ T - 1` (`QIn.norm_badI_le`, Lemma 15.7's level reduction with the
constant `10484640`); the good part is a superposition of good fault runs from the encoded input
tensored with bath vectors (`QRead.pathOp_mem_runSpanF`), and by Lemma 15.7 in operator form on
encoded inputs (`QIn.gram_runsI`) every two of them have a decoded Gram form `κ` times the Born
rule of `ψ`. Then `QCoh.factor_of_gram` and `QCoh.statDist_outDistQ_le_of_factor`.

## Main statements

* `QIn.statDist_input_le` (**Theorem 15.5 for Clifford circuits on encoded inputs**): below the
  threshold, the outcome distribution of the level-`L` simulation is within `ε (2 + 3 ε)` of the
  Born rule of `ψ`, `ε = (1 + p_th (q / p_th) ^ (2 ^ L)) ^ T - 1`, `p_th = 1 / 10484640`.
* `QIn.exists_level_statDist_input_le` (**the threshold**): for `q < 1 / 10484640` and every
  `ε > 0`, from some level on, every such noise gives a distance at most `ε`, for every input.
* `QIn.exists_level_polylog_statDist_input` (**with the overhead**): the accuracy `5 δ` is
  reached at a level with at most `450 x ^ (log₂ 450) T` locations, `x = O(log (T / δ))`.
* `QIn.cX`, `QIn.psiX`, `QIn.bornLawI_cX` (**a magic state through the whole tower**): the `X`
  measurement of `|A⟩` has the non-stabilizer statistics `(2 + √2) / 4`; `QIn.exists_level_magic`
  reproduces it to any accuracy at high enough level under the coherent over-rotations
  `QCoh.rotNoise` of every angle `|θ| < 1 / 10484640`, through the Steane-EC tower.

## Restrictions, and what remains

* The input is noiselessly encoded (as in `MTower`); its fault-tolerant preparation (injection
  with distillation) is not modelled.
* **No classical feed-forward** (what remains of Theorem 15.5 for Clifford + `T`): the circuits
  are Clifford circuits whose gates do not depend on outcomes, so universality through `T` by
  injection (`MTower.tInj`: `CNOT` into the magic qubit, `Z` measurement, `S` controlled by the
  decoded outcome) is not covered. Two things are missing. (1) A model of register-controlled
  locations in `QCoh` (the ideal operator of a location chosen by the decoded value of earlier
  cells), with the flags of the level-`L` circuits `towerI C_b L` of the branches `b` of the
  controls living on one location type (today they are equal only propositionally, through the
  recursion of `towerI`), and the decoder tracking the chosen gates in time order (as
  `MTower.ILevel` does for Pauli faults). (2) The covariance argument of this file does not pass a
  controlled `S`: a logical `X̄` on the magic input flips the decoded control, so it comes out as
  a transversal `S̄` rather than a Pauli frame. The proof plan that avoids (2): by causality the
  register-`s` component of the feed-forward evolution is that of the Clifford branch `C_{b(s)}`,
  so the decoded record distribution of the good part is `∑ κ_{b(r)} P(r)` with
  `κ_b = ‖good_b‖ ^ 2 ∈ [(1 - ε) ^ 2, (1 + ε) ^ 2]` by `QIn.gram_runsI` for each branch, and the
  bad part of the feed-forward expansion is small by the same level reduction; this gives a
  statistical distance `O(ε)` with no dependence on the number of branches.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5, Lemma 15.7, Claim 15.8, eqs. (15.67), (15.97)-(15.104)), Section
15.1.1 (approximate gates), Section 13.2 (magic states), Lemma 14.5, Theorem 14.6.
-/

open Matrix Finset

namespace QIn

open CSSTower HTower STower QCoh CoherentTower MTower QRead

/-! ### Theorem 15.5 for Clifford circuits on encoded inputs -/

section Main

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The good part of the fault-path expansion of the level-`L` circuit. -/
noncomputable def goodI (C : STower.Circuit Out) (L : ℕ) {q : ℝ} (N : QNoise (towerI C L) H q) :
    CoherentTower.Op (Cfg (towerI C L).L (towerI C L).Q) H :=
  ∑ Φ with cbadI C L Φ = ∅, N.pathOp Φ

/-- The bad part of the fault-path expansion of the level-`L` circuit. -/
noncomputable def badI (C : STower.Circuit Out) (L : ℕ) {q : ℝ} (N : QNoise (towerI C L) H q) :
    CoherentTower.Op (Cfg (towerI C L).L (towerI C L).Q) H :=
  ∑ Φ with cbadI C L Φ ≠ ∅, N.pathOp Φ

/-- `gramQ` through a classical post-processing of the record. -/
theorem gramQ_comp {X O O' : Type} [Fintype X] [Fintype O] [DecidableEq O] [DecidableEq O']
    (f : X → O) (g : O → O') (ξ ξ' : X → ℂ) (o : O') :
    gramQ (fun p => g (f p)) ξ ξ' o = ∑ r, if g r = o then gramQ f ξ ξ' r else 0 := by
  unfold gramQ
  simp only [sum_filter]
  have e : ∀ a, (if g (f a) = o then star (ξ a) * ξ' a else 0) =
      ∑ x, if g x = o then (if f a = x then star (ξ a) * ξ' a else 0) else 0 := by
    intro a
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- The encoded input has norm one. -/
theorem sum_norm_encVI (C : STower.Circuit Out) {ψ : (C.Q → F2) → ℂ}
    (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) (L : ℕ) : ∑ y, ‖encVI C L ψ y‖ ^ 2 = 1 := by
  have h := (isDensity_inputI C (isDensity_pure hψ) L).trace_eq
  rw [inputI_pure, Matrix.trace_vecMulVec] at h
  have h' := congrArg Complex.re h
  rwa [re_dotProduct_star', Complex.one_re] at h'

variable [Nontrivial H]

theorem evolution_eq_goodI_add_badI (C : STower.Circuit Out) (L : ℕ) {q : ℝ}
    (N : QNoise (towerI C L) H q) : N.evolution = goodI C L N + badI C L N := by
  rw [← N.sum_pathOp_and_isLocallyBounded.1]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- **The bad part is small** (Lemma 15.7's level reduction, eqs. (15.97)-(15.102)). -/
theorem norm_badI_le (C : STower.Circuit Out) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2) (hth : q₀ ≤ thresholdRate cohS 1)
    (N : QNoise (towerI C L) H q₀) :
    ‖badI C L N‖ ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1 :=
  norm_sum_cbadI_ne_le C hq₀ hsmall hth L N.pathOp N.sum_pathOp_and_isLocallyBounded.2

/-- **Theorem 15.5 for Clifford circuits on encoded inputs** (magic states included): for
isometric coherent non-Markovian noise with outcome-independent ideal bath dynamics, of amplitude
`q₀` below the threshold, the outcome distribution of the level-`L` simulation of `C` on the
noiselessly encoded input `ψ` is within statistical distance `ε (2 + 3 ε)` of the Born rule of `C`
on `ψ`, `ε = (1 + p_L) ^ T - 1`. -/
theorem statDist_input_le [Fintype Out] [DecidableEq Out] (C : STower.Circuit Out) (L : ℕ)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hth : q₀ ≤ thresholdRate cohS 1) (N : QNoise (towerI C L) H q₀) (hN : N.IsIsometric)
    (hB : N.BathIndep) {ψ : (C.Q → F2) → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    totalVariationDistance (outDistQ (readQ (towerI C L)) (N.evolution (vec 0 (encVI C L ψ) h₀)))
        (bornLawI C (vecMulVec ψ (star ψ)) 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1)) := by
  set v : StateSp (Cfg (towerI C L).L (towerI C L).Q) H := vec 0 (encVI C L ψ) h₀
  have hv1 : ‖v‖ = 1 := by
    have h := norm_vec_zero (L := (towerI C L).L) (encVI C L ψ) h₀
    rw [sum_norm_encVI C hψ L, hn₀, one_pow, one_mul] at h
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (h.trans (one_pow 2).symm)
  have hev : N.evolution v = goodI C L N v + badI C L N v := by
    rw [evolution_eq_goodI_add_badI]
    rfl
  have hn : ‖goodI C L N v + badI C L N v‖ = 1 := by
    rw [← hev, norm_evolution_of_clear N hN (vec_zero_clearOff _ _), hv1]
  have hb : ‖badI C L N v‖ ≤
      (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1 := by
    refine ((badI C L N).le_opNorm v).trans ?_
    rw [hv1, mul_one]
    exact norm_badI_le C L hq₀ hsmall hth N
  set S : Set (Cfg (towerI C L).L (towerI C L).Q → ℂ) := {ξ | ∃ Φ : Finset (towerI C L).L,
    cbadI C L Φ = ∅ ∧ ∃ M ∈ Frames (towerI C L) Φ, ξ = runI C L M ψ}
  have hS : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ o, gramQ (readQ (towerI C L)) ξ ξ' o =
      c * bornLawI C (vecMulVec ψ (star ψ)) 0 o := by
    rintro _ ⟨Φ, hΦ, M, hM, rfl⟩ _ ⟨Φ', hΦ', M', hM', rfl⟩
    obtain ⟨κ, hκ⟩ := gram_runsI hΦ hΦ' hM hM'
    refine ⟨κ, fun o => ?_⟩
    have hrd : readQ (towerI C L) = fun p => C.readout (recI C L p) :=
      funext fun p => readout_towerI C L _
    rw [hrd, gramQ_comp, bornLawI_eq]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    split_ifs
    · rw [hκ, dot_gE]
    · simp
  have hspan : goodI C L N v ∈
      Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h} := by
    rw [goodI, FunLike.coe_sum, Finset.sum_apply]
    refine Submodule.sum_mem _ fun Φ hΦ => ?_
    have h := pathOp_mem_runSpanF N hB Φ (cfgOf (encVI C L ψ)) h₀
    rw [← vec_eq_tensV] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩
    exact ⟨_, ⟨Φ, (mem_filter.mp hΦ).2, M, hM, rfl⟩, h, rfl⟩
  obtain ⟨κ, hκ⟩ := factor_of_gram (readQ (towerI C L)) hS hspan
  rw [hev]
  exact statDist_outDistQ_le_of_factor _ hn hb (isProbDist_bornLawI C (isDensity_pure hψ) 0) hκ

/-- **Theorem 15.5 for Clifford circuits on encoded inputs, the threshold**: for every coherent
amplitude `q₀ < 1 / 10484640` and every `ε > 0`, from some level on, every isometric coherent
noise of amplitude `q₀` with outcome-independent ideal bath dynamics gives, for every input `ψ`
of norm one (magic states included), an outcome distribution within statistical distance `ε` of
the Born rule of `C` on `ψ`. -/
theorem exists_level_statDist_input_le [Fintype Out] [DecidableEq Out] (C : STower.Circuit Out)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerI C L) H q₀), N.IsIsometric → N.BathIndep →
      ∀ ψ : (C.Q → F2) → ℂ, ∑ y, ‖ψ y‖ ^ 2 = 1 → ∀ h₀ : H, ‖h₀‖ = 1 →
        totalVariationDistance (outDistQ (readQ (towerI C L)) (N.evolution (vec 0 (encVI C L ψ)
            h₀)))
          (bornLawI C (vecMulVec ψ (star ψ)) 0) ≤ ε := by
  have hth : q₀ < thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hlt
  set δ := min 1 (ε / 5) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohS_pos one_ne_zero hq₀ hth
    (Fintype.card C.L) hδ0
  refine ⟨L₀, fun L hL N hN hB ψ hψ h₀ hn₀ => ?_⟩
  refine (statDist_input_le C L hq₀ (small_cohS hq₀ hlt.le) hth.le N hN hB hψ h₀ hn₀).trans ?_
  set e := (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1
  have he : e < δ := hL₀ L hL
  have he0 : 0 ≤ e := by
    have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L :=
      one_le_pow₀ (by linarith)
    simp only [e]
    linarith
  have h1 : δ ≤ 1 := min_le_left _ _
  have h2 : δ ≤ ε / 5 := min_le_right _ _
  nlinarith

/-- **Theorem 15.5 with its overhead on encoded inputs** (Gottesman, Theorem 15.5: "the overhead
is polylogarithmic in `T / ε`"): for every Clifford circuit `C` of `T` locations, every coherent
amplitude `0 < q < 1 / 10484640` and every accuracy `0 < δ ≤ 1`, there is a level `L` such that
every isometric coherent non-Markovian noise of amplitude `q` with outcome-independent ideal bath
dynamics, on every noiselessly encoded input of norm one, gives an outcome distribution within
statistical distance `5 δ` of the Born rule of the input, and the level-`L` circuit has at most
`450 x ^ (log₂ 450) T` locations, `x = max 1 (log (e T / (c δ)) / log (1 / (c q)))`,
`c = 10484640`. -/
theorem exists_level_polylog_statDist_input [Fintype Out] [DecidableEq Out]
    (C : STower.Circuit Out) {q : ℝ} (hq : 0 < q) (hq1 : q < 1 / 10484640) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (N : QNoise (towerI C L) H q), N.IsIsometric → N.BathIndep →
        ∀ ψ : (C.Q → F2) → ℂ, ∑ y, ‖ψ y‖ ^ 2 = 1 → ∀ h₀ : H, ‖h₀‖ = 1 →
        totalVariationDistance (outDistQ (readQ (towerI C L)) (N.evolution (vec 0 (encVI C L ψ)
            h₀)))
          (bornLawI C (vecMulVec ψ (star ψ)) 0) ≤ 5 * δ) ∧
      (Fintype.card (towerI C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * q))) ^ Real.logb 2 450 * Fintype.card C.L := by
  set x := max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
    Real.log (1 / (10484640 * q))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  refine ⟨⌈Real.logb 2 x⌉₊, fun N hN hB ψ hψ h₀ hn₀ => ?_, ?_⟩
  · have hth : q ≤ thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hq1.le
    have h := statDist_input_le C _ hq.le (small_cohS hq.le hq1.le) hth N hN hB hψ h₀ hn₀
    have he := polylog_level_le (Fintype.card C.L) hq hq1 hδ hδ1
    set e := (1 + NonMarkovianLevel.towerRate cohS 1 q ⌈Real.logb 2 x⌉₊) ^
      Fintype.card C.L - 1 with he_def
    have he0 : 0 ≤ e := by
      have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq.le ⌈Real.logb 2 x⌉₊
      have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q ⌈Real.logb 2 x⌉₊) ^
          Fintype.card C.L := one_le_pow₀ (by linarith)
      simp only [e]
      linarith
    refine h.trans ?_
    nlinarith
  · have h1 : (Fintype.card (towerI C ⌈Real.logb 2 x⌉₊).L : ℝ) ≤
        ((450 ^ ⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) * Fintype.card C.L := by
      exact_mod_cast card_towerI_le C _
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 450) hx1
    push_cast
    exact h2

end Main

/-! ### A magic state through the tower -/

section Magic

/-- **The `X` measurement of one qubit**, read out as its outcome; at level `L` of the input tower
it is the Steane measurement of the concatenated code, with Steane error correction. -/
abbrev cX : STower.Circuit Bool where
  Q := Unit
  L := Unit
  prog := [((), .meas ())]
  nodup := by simp
  complete := fun _ => by simp
  basis := fun _ => true
  readout := fun r => r ()
  had := fun _ => false
  ph := fun _ => false
  dg := fun _ => false

/-- **The magic state** `|A⟩ = T |+⟩ = (|0⟩ + e^{iπ/4} |1⟩) / √2` on the qubit of `cX`. -/
noncomputable def psiX : (Unit → F2) → ℂ :=
  fun x => if x () = 0 then (Real.sqrt 2 : ℂ)⁻¹ else (1 + Complex.I) / 2

theorem sum_unit_fun {X M : Type} [Fintype X] [AddCommMonoid M] (g : (Unit → X) → M) :
    ∑ f, g f = ∑ x, g (fun _ => x) :=
  Fintype.sum_equiv (Equiv.funUnique Unit X) _ _ fun f => by
    congr 1

theorem sum_F2 {M : Type} [AddCommMonoid M] (g : F2 → M) : ∑ x, g x = g 0 + g 1 := by
  rw [show (univ : Finset F2) = {0, 1} from by decide, sum_pair (by decide)]

theorem sum_norm_psiX : ∑ y, ‖psiX y‖ ^ 2 = 1 := by
  rw [sum_unit_fun, sum_F2]
  simp only [psiX, ↓reduceIte, one_ne_zero]
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
    inv_pow, Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  simp
  norm_num

theorem qrecord_cX (m : cX.L → Bool) : cX.qrecord 0 m = m := by
  funext u
  change Function.update (0 : Unit → Bool) () (m () + flipOf true (0 : Fault)) u = m u
  rw [flipOf_zero, QCoh.bool_add_false]
  cases u
  exact Function.update_self _ _ _

theorem krausOf_cX (m : cX.L → Bool) :
    cX.krausOf 0 m = prj (pmat (Pi.single () 1) 0) (bf (m ())) := by
  change skraus true false false false (.meas ()) 0 (m ()) * 1 = _
  rw [Matrix.mul_one]
  exact congrFun (skraus_meas true false false false ()) (m ())

theorem recDistI_cX (v : (cX.Q → F2) → ℂ) (r : cX.L → Bool) :
    recDistI cX (vecMulVec v (star v)) 0 r =
      ∑ s, ‖(prj (pmat (Pi.single () 1) 0) (bf (r ())) *ᵥ v) s‖ ^ 2 := by
  rw [recDistI_pure, Finset.sum_eq_single r]
  · rw [qrecord_cX, ite_eq_left rfl, krausOf_cX]
  · intro m _ hm
    rw [qrecord_cX, ite_eq_right hm]
  · simp

/-- **The non-stabilizer statistics of the magic state through `cX`**: `0` with probability
`(2 + √2) / 4`. -/
theorem bornLawI_cX : bornLawI cX (vecMulVec psiX (star psiX)) 0 false = (2 + Real.sqrt 2) / 4 := by
  rw [bornLawI_eq]
  change (∑ r : Unit → Bool, if r () = false then recDistI cX (vecMulVec psiX (star psiX)) 0 r
    else 0) = _
  rw [sum_unit_fun, Fintype.sum_bool]
  simp only [Bool.true_eq_false, ↓reduceIte, zero_add]
  rw [recDistI_cX]
  simp only [bf_false]
  rw [sum_unit_fun, sum_F2]
  have hX : ∀ x : Unit → F2, (prj (pmat (Pi.single () 1) 0) 0 *ᵥ psiX) x =
      (1 / 2 : ℂ) * (psiX x + psiX (x + Pi.single () 1)) := by
    intro x
    simp only [prj, sg_zero, one_smul, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [pmat_mulVec_apply', zero_dotProduct, sg_zero, one_mul]
  rw [hX, hX]
  have h01 : ((fun _ : Unit => (0 : F2)) + Pi.single () 1) = fun _ => 1 := by
    funext u; cases u; rfl
  have h10 : ((fun _ : Unit => (1 : F2)) + Pi.single () 1) = fun _ => 0 := by
    funext u; cases u; rfl
  rw [h01, h10]
  simp only [psiX, ↓reduceIte, one_ne_zero]
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 2 := by positivity
  have hc : (1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ + (1 + Complex.I) / 2) =
      ⟨1 / (2 * Real.sqrt 2) + 1 / 4, 1 / 4⟩ := by
    apply Complex.ext
    · simp
      field_simp
      nlinarith
    · simp
      norm_num
  have hc' : (1 / 2 : ℂ) * ((1 + Complex.I) / 2 + (Real.sqrt 2 : ℂ)⁻¹) =
      ⟨1 / (2 * Real.sqrt 2) + 1 / 4, 1 / 4⟩ := by rw [add_comm]; exact hc
  rw [hc, hc', Complex.sq_norm, Complex.normSq_mk]
  field_simp
  nlinarith

/-- **Theorem 15.5 for an encoded magic state under coherent over-rotations** (concrete
instance, `QCoh.rotNoise`): for every angle `|θ| < 1 / 10484640` and every `ε > 0`, from some
level on, the level-`L` simulation of the `X` measurement of the encoded `|A⟩` (Steane error
correction included), under the over-rotation `exp(-i θ Z)` after every location, is within
statistical distance `ε` of the Born rule of `|A⟩`, which gives `0` with probability
`(2 + √2) / 4` (`QIn.bornLawI_cX`): statistics no stabilizer input produces. -/
theorem exists_level_magic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] {θ : ℝ} (hθ : |θ| < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ h₀ : H, ‖h₀‖ = 1 →
      totalVariationDistance (outDistQ (readQ (towerI cX L))
        ((rotNoise (H := H) (towerI cX L) θ).evolution (vec 0 (encVI cX L psiX) h₀)))
        (bornLawI cX (vecMulVec psiX (star psiX)) 0) ≤ ε := by
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_input_le (H := H) cX
    (Real.sqrt_nonneg (2 - 2 * Real.cos θ)) ((sqrt_two_sub_two_cos_le θ).trans_lt hθ) hε
  exact ⟨L₀, fun L hL h₀ hn₀ => hL₀ L hL _ (rotNoise_isIsometric _ θ) (rotNoise_bathIndep _ θ)
    psiX sum_norm_psiX h₀ hn₀⟩

end Magic

end QIn
