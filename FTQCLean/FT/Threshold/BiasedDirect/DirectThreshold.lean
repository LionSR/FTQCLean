/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.DirectBiased
import FTQCLean.FT.Threshold.BiasedRep.Threshold

/-!
# The threshold of direct parity measurements under biased noise

Let the physical operations be preparations of `|+⟩`, measurements of `X` and `CPHASE` gates, with
adversarial local stochastic noise of rate `ε` for dephasing faults and `ε'` for the other faults.
In the scheme of this directory the parities of the blocks of the repetition code are measured
directly, with seven qubits in a block and seven rounds, or five rounds in the teleportations of
subblocks and of the locations of the circuit. The Bell pairs are prepared as in the Fibonacci
scheme, with physical pairs that are discarded if two of five rounds differ from the majority. The
strengths of the Bell pairs of level `16`, evaluated by the kernel (`BiasedDirect.cellUp_dirStr`),
show that noise with `ε ≤ 3.6 × 10⁻³` and `ε' ≤ 3.6 × 10⁻⁷` on the scheme is simulated by noise of
rate `24 / 10 ^ 8` on the circuit (`BiasedDirect.exists_reduce_directScheme`). So CSS circuits are
simulated with any accuracy and polylogarithmic overhead at these rates
(`BiasedDirect.directFamily_toleratesOn`), without any hypothesis on the scheme. The published value
for the bias `10⁴` is `3.51 × 10⁻³`.

## Main definitions

* `BiasedDirect.directScheme`: the scheme for a CSS circuit.
* `BiasedDirect.directFamily`, `BiasedDirect.directClass`: the family of the simulations, and noise
  of bias `η`.

## Main statements

* `BiasedDirect.exists_reduce_directScheme`, `BiasedDirect.statDist_directScheme_le`: the accuracy
  of the simulation.
* `BiasedDirect.isPhase_directScheme`: the operations of the scheme.
* `BiasedDirect.directFamily_toleratesOn`, `BiasedDirect.thresholdOn_directFamily_ge`: the
  threshold.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V and Appendix D; D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (draft of 31 March 2026), Section 15.5, which quotes the rates `3.5 × 10⁻³` and
`3.5 × 10⁻⁷`.
-/

open Finset WeightedCover
open scoped ENNReal

namespace BiasedDirect

open CSSTower (Circuit SelectCircuit noisy tower)
open FibonacciScheme

/-! ### The strengths at the rates `3.6 × 10⁻³` and `3.6 × 10⁻⁷` -/

/-- The weight of an error of a test at one place. -/
def cellUp (Q : Bool → ℕ) (s : RepStr) (m : Bool) : ℕ :=
  bif m then badUp Q 5 s.mk s.cst s.2.1.2.2 2 + 3 * badUp Q 5 s.mk s.cst s.2.1.2.2 1
  else 5 * 5 * 7 * Q true + voteFive Q 3

/-- The strengths of the errors of a test. -/
def cellTest (Q : Bool → ℕ) (s : RepStr) (m : Bool) (l : ℕ) : ℕ :=
  3 * mulUp (geoUp s.2.2) (s.1 m l) + leafStr (cellUp Q s m) l

theorem cellQ_le {Q : Bool → ℕ} (s : RepStr) (m : Bool) :
    cellQ 3 2 (rateE Q) (up (geoUp s.2.2) * up s.2.1.1) (up (geoUp s.2.2) * up s.2.1.2.1)
      (up s.2.1.2.2) m ≤ up (cellUp Q s m) := by
  cases m
  · change ((5 * 5 * 7 : ℕ) : ℝ≥0∞) * rateE Q true + voteC 7 2 (rateE Q) 3 ≤
      up (5 * 5 * 7 * Q true + voteFive Q 3)
    rw [up_add, up_mul]
    exact add_le_add le_rfl (voteC_five 3)
  · change badC 3 5 _ _ _ _ 2 + 3 * badC 3 5 _ _ _ _ 1 ≤
      up (badUp Q 5 s.mk s.cst s.2.1.2.2 2 + 3 * badUp Q 5 s.mk s.cst s.2.1.2.2 1)
    rw [up_add, up_mul]
    exact add_le_add (badC_le (up_mul_up _ _) (up_mul_up _ _))
      (mul_le_mul' le_rfl (badC_le (up_mul_up _ _) (up_mul_up _ _)))

theorem testStr_le_cellTest {Q : Bool → ℕ} (s : RepStr) (m : Bool) (l : ℕ) :
    testStr (fun l => up (geoUp s.2.2) * up (s.1 m l)) (fun _ : Unit => leafStr
      (cellQ 3 2 (rateE Q) (up (geoUp s.2.2) * up s.2.1.1) (up (geoUp s.2.2) * up s.2.1.2.1)
        (up s.2.1.2.2) m)) l ≤ up (cellTest Q s m l) := by
  rw [testStr, cellTest, up_add, up_mul, Fintype.sum_unique]
  exact add_le_add (mul_le_mul' le_rfl (up_mul_up _ _)) (leafStr_le (cellQ_le s m) l)

/-- **The rates as fixed-point numbers**: `3.6 × 10⁻³ + 3.6 × 10⁻⁷` for the dephasing faults and
`3.6 × 10⁻⁷` for the others. -/
def rateDir (k : Bool) : ℕ :=
  bif k then 36 * (unit / 10 ^ 8) else 36 * (unit / 10 ^ 4) + 36 * (unit / 10 ^ 8)

/-- **The strengths of the tests with the Bell pairs of level `16`**, evaluated by the kernel: a
test fails with probability at most `81 / 10 ^ 32`, and a Bell pair is rejected with probability at
most `3 / 10 ^ 8`. -/
theorem cellUp_dirStr : (dirStr rateDir 15).2.2 ≤ 3 * (unit / 10 ^ 8) ∧ ∀ m,
    (decUp (cellTest rateDir (dirStr rateDir 15) m) 16).2.1 +
      (decUp (cellTest rateDir (dirStr rateDir 15) m) 16).2.2 ≤ 81 * (unit / 10 ^ 32) := by
  decide +kernel

/-! ### The scheme -/

section Scheme

variable {Out : Type}

/-- **The scheme with direct parity measurements for the circuit `D`**: Bell pairs of level `16` on
blocks of seven qubits, prepared in four attempts each, and five rounds of every parity of a
location. -/
noncomputable abbrev directScheme (D : Circuit Out) : SelectCircuit Out :=
  directEncode D (dirPair 15).1 (dirPair 15).2 3 2

/-- **The frame of the scheme**: the ancillas carry a Hadamard. -/
noncomputable abbrev directFrame (D : Circuit Out) : (directScheme D).Q → Bool :=
  encFrame D (dirFrame 15)

/-- **The operations of the scheme** are preparations of `|+⟩`, measurements of `X` and `CPHASE`
gates, and the choices of accepted attempts need no gates. -/
theorem isPhase_directScheme (D : Circuit Out) : (directScheme D).IsPhase (directFrame D) ∧
    (directScheme D).KeepsFrame (directFrame D) :=
  isPhase_directEncode D (isPhase_dirPair 15).1 (isPhase_dirPair 15).2 (dirFrame_out 15)

variable [Fintype Out] [DecidableEq Out]

theorem kindRate_eq : kindRate (36 / 10 ^ 4) (36 / 10 ^ 8) = rateE rateDir := by
  have h1 : up (36 * (unit / 10 ^ 8)) = ENNReal.ofReal (36 / 10 ^ 8) := by
    rw [up_frac 36 (by norm_num)]
    norm_num
  have h2 : up (36 * (unit / 10 ^ 4)) = ENNReal.ofReal (36 / 10 ^ 4) := by
    rw [up_frac 36 (by norm_num)]
    norm_num
  funext k
  cases k
  · refine Eq.trans ?_ (up_add _ _).symm
    rw [h1, h2]
    exact ENNReal.ofReal_add (by norm_num) (by norm_num)
  · exact h1.symm

/-- **Biased noise on the scheme is simulated by noise of rate `24 / 10 ^ 8` on `D`**, if the
dephasing faults have rate at most `3.6 × 10⁻³` and the other faults at most `3.6 × 10⁻⁷`. -/
theorem exists_reduce_directScheme (D : Circuit Out) {I : Type} [Fintype I]
    (ν : AdvNoise ((directScheme D).biased (directFrame D)) I)
    (hν : ∀ y, ν.rate (.inl y) ≤ 36 / 10 ^ 4) (hν' : ∀ y, ν.rate (.inr y) ≤ 36 / 10 ^ 8) :
    ∃ ν' : AdvNoise (noisy D) I, ν'.out = ν.out ∧ ∀ l, ν'.rate l ≤ 24 / 10 ^ 8 := by
  obtain ⟨hg, acc, n, cb, e, hB, hG⟩ := repOk_dirPair (Q := rateDir) 15
  refine exists_reduce_directEncode D hB (isPhase_directScheme D).1 (by norm_num) (by norm_num)
    (by norm_num) (fun S => ?_) ν hν hν'
  rw [circK_directEncode, kindRate_eq]
  have h0 : up (3 * (unit / 10 ^ 8)) = ENNReal.ofReal (3 / 10 ^ 8) := by
    rw [up_frac 3 (by norm_num)]
    norm_num
  have h2 : ENNReal.ofReal (24 / 10 ^ 8) = 8 * up (3 * (unit / 10 ^ 8)) := by
    rw [h0, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h3 : up (81 * (unit / 10 ^ 32)) = up (3 * (unit / 10 ^ 8)) ^ 4 := by
    rw [h0, up_frac 81 (by norm_num), ← ENNReal.ofReal_pow (by positivity)]
    norm_num
  rw [h2]
  refine covK_directTrack D hG hg (one_le_geoUp _) (sum_pow_le_geoUp _) (fun m => ?_)
    (pow_le_pow_left' (up_mono cellUp_dirStr.1) 4) ?_ S
  · have h4 := decW_le_decUp (j := 16) fun l _ => testStr_le_cellTest (Q := rateDir)
      (dirStr rateDir 15) m l
    refine (add_le_add h4.2.1 h4.2.2).trans ?_
    rw [← up_add, ← h3]
    exact up_mono (cellUp_dirStr.2 m)
  · rw [← up_unit]
    exact up_mono (by decide +kernel)

/-- **Accuracy of the scheme**: under biased noise with rates at most `3.6 × 10⁻³` and
`3.6 × 10⁻⁷`, the simulation of a CSS circuit `C` with `T` locations on `l` levels of the
`[[7, 1, 3]]` code is within `T (1 / 327645) (327645 · 24 / 10 ^ 8) ^ (2 ^ l)` of the ideal outcome
distribution of `C`. -/
theorem statDist_directScheme_le (C : Circuit Out) (l : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise ((directScheme (tower C l)).biased (directFrame _)) I)
    (hν : ∀ y, ν.rate (.inl y) ≤ 36 / 10 ^ 4) (hν' : ∀ y, ν.rate (.inr y) ≤ 36 / 10 ^ 8) :
    statDist ν.out (noisy C).ideal ≤
      Fintype.card C.L * (1 / 327645 * (327645 * (24 / 10 ^ 8)) ^ (2 ^ l)) := by
  obtain ⟨ν', h1, h2⟩ := exists_reduce_directScheme (tower C l) ν hν hν'
  rw [← h1]
  exact CSSTower.tower_statDist_le' C (by norm_num) (by norm_num) l ν' h2

/-! ### The threshold -/

variable (Out) in
/-- **The family of the simulations with direct parity measurements** against biased noise
(`BiasedRep.schemeFamily`). -/
noncomputable abbrev directFamily : ProtocolFamily.{0, 0, 0, 1} :=
  BiasedRep.schemeFamily (Out := Out) directScheme directFrame

variable (Out) in
/-- **Noise of bias `η`** on the scheme (`BiasedRep.schemeClass`). -/
abbrev directClass (η : ℝ) : (directFamily Out).NoiseClass :=
  BiasedRep.schemeClass directScheme directFrame η

omit [Fintype Out] [DecidableEq Out] in
/-- **The overhead of the scheme**: a constant number of locations for every location. -/
theorem exists_card_directScheme : ∃ m : ℕ, ∀ D : Circuit Out,
    Fintype.card ((directScheme D).L ⊕ (directScheme D).L) = m * Fintype.card D.L := by
  have key : ∀ (L : Type) [Fintype L], ∃ m : ℕ, ∀ D : Circuit Out,
      Fintype.card (DirEncL D 16 3 3 2 L ⊕ DirEncL D 16 3 3 2 L) = m * Fintype.card D.L :=
    fun L _ => ⟨2 * (2 * (4 * Fintype.card L) + Fintype.card (Addr 16) *
      Fintype.card (CellL 3 2)), fun D => by
        simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, sum_const, card_univ,
          smul_eq_mul, Fintype.card_bool, Fintype.card_fin]
        ring⟩
  exact key (dirPair 15).1.L

/-- **CSS circuits are simulated under noise of bias `10⁴` and rate `3.6 × 10⁻³`** with
polylogarithmic overhead (P. Aliferis and J. Preskill, arXiv:0710.1301, `3.51 × 10⁻³`). -/
theorem directFamily_toleratesOn :
    (directFamily Out).ToleratesOn (directClass Out (10 ^ 4)) (36 / 10 ^ 4) :=
  BiasedRep.schemeFamily_toleratesOn exists_card_directScheme fun D _ _ ν h h' =>
    exists_reduce_directScheme D ν h fun y => (h' y).trans (by norm_num)

/-- **The threshold for CSS circuits under noise of bias `10⁴` is at least `3.6 × 10⁻³`**, so at
least the published `3.51 × 10⁻³`. -/
theorem thresholdOn_directFamily_ge :
    36 / 10 ^ 4 ≤ (directFamily Out).thresholdOn (directClass Out (10 ^ 4)) :=
  le_csSup ⟨1, fun _ h => h.1.2⟩ ⟨⟨by norm_num, by norm_num⟩, directFamily_toleratesOn⟩

end Scheme

end BiasedDirect
