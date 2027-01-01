/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Cuts.TwoLinesSize
import FTQCLean.FT.Universal.Adaptive.InstrumentReuse

/-!
# Circuits of instruments on two lines and on the grid, with the size bound

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Theorem 10.4 in
the basic model of Definition 10.1, on two parallel lines of qubits (Section 15.2.2 with Figure 15.3
and Proposition 15.3) and on the square grid: the locations of the ideal circuit are preparations,
gates, general quantum channels and measurements in any basis, chosen by the outcomes of the earlier
steps, and the fault-tolerant circuit has `O(n ^ 3 T polylog (n ^ 3 T / ε))` locations for a circuit
of `T` locations on `n` qubits.

The ideal circuit is replaced by its dilation with reused ancillas (`CRec.dilR`): every location is
a unitary on its qubits and ancillas at its first qubit, followed by the measurement of the ancillas
and their reset by an `X` controlled by the outcome. The dilation has `n (1 + M)` qubits, `M` the
number of ancillas of all kinds, and at most a constant times `T` locations, so its compiled word on
two lines has the size of the circuit up to a constant.

## Main definitions

* `StabKit.instrLines`: the member of the family for a circuit of instruments.

## Main statements

* `StabKit.threshold_twoLines_size_instrument`: **Theorem 10.4 on two lines with the size bound
  for circuits of instruments**, for every stabilizer code with one logical qubit and coherent
  noise.
* `StabKit.threshold_adversarial_twoLines_size_instrument`: **the same for block-local CP noise**,
  on two lines and on the square grid.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2, Proposition 15.3, Definitions 10.1-10.3 and 14.1, Theorems 10.4 and 15.5.
-/

open Finset Matrix

namespace HilbertMB

universe w

namespace StabKit

open HilbertStrip CMCircuit Kit KitMeas SteaneKit MemTower FProg MagicRealize QHam QCoh CSSTower
open CoherentTower DistillTower Geometry CDist CRec CRec.ALetter

variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {S : StabCode ι₀} {t : ℕ}

/-- **The fault-tolerant circuit on two parallel lines of a circuit of instruments** (Gottesman,
Section 15.2.2, Definition 10.1, Theorem 10.4): the circuit on two lines (`StabKit.adaptLines`) of
the dilation of `c` with reused ancillas (`CRec.dilR`), compiled with the words `ws`, with `r`
rounds of distillation and the level `L + 1`; its readout keeps the final measurements of the qubits
of `c` and the records of `c`. -/
noncomputable abbrev instrLines (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t)
    {K : Type} [Fintype K] [DecidableEq K] {κ O A : K → Type} [∀ k, Fintype (κ k)]
    [∀ k, Nonempty (κ k)] [∀ k, DecidableEq (κ k)] [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)]
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] (m : K → ℕ) {ι R : Type} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R] (c : List (List (ILoc κ O A ι R)))
    (hc : IsICircuit c) (ws : ∀ k, List (RGate (RK κ O m k ⊕ RA A k))) (r L : ℕ) :
    KSpec (alph True fun _ => ()) (ι ⊕ R → F2) × List ℕ :=
  ((adaptLines.{w} hk hd ht (dilR m c hc) ws r L).1.mapOut dRdR,
    (adaptLines.{w} hk hd ht (dilR m c hc) ws r L).2)

/-- **Theorem 10.4 on two parallel lines, with the size bound, for circuits of instruments**
(Gottesman, Theorem 10.4 in the basic model of Definition 10.1, Section 15.2.2 with Figure 15.3 and
Proposition 15.3), for every stabilizer code `S` with one logical qubit and distance at least
`2 t + 1`, `t ≥ 1`, and every finite set of kinds of locations, the kind `k` a finite family of
instruments `J k a` on `κ k` qubits with outcomes `out k a` of `O k` bits: unitary gates,
preparations, general quantum channels and measurements in any basis. The threshold
`p₀ = StabKit.laneThreshold S t` is positive. There are numbers of ancillas `m`, Clifford + `T`
words `ws n`, a constant `B` and an exponent `a`, which fix the family of fault-tolerant circuits
`StabKit.instrLines S m c (ws n) r L` before the rate, the circuit and `ε`, such that

* every member of the family is a circuit on two parallel lines of qubits, with locations on one
  qubit or on two neighbours, that runs in time steps with a wait location on every idle qubit;
* for every rate `0 ≤ p ≤ p₀`, every circuit `c` in time steps of such locations on a nonempty
  register `ι` with record slots `R`, started on `|0…0⟩`, ended by the `Z` measurement of every
  qubit, in which the operation of every location is an arbitrary function of the outcomes of the
  earlier steps, and every `ε > 0`, some member of the family is within `ε`: every coherent family
  of the rate `p` on all its locations gives an outcome distribution, final measurements and
  records, within `ε` of the outcome law of `c`, from every initial state of the qubits;
* this member has at most `B W log (2 + W / ε) ^ a` locations, wait locations included, where
  `W = n ^ 3 T`, `n` the number of qubits and `T` the number of locations of `c`, wait locations
  included. The record slots do not enter: they are classical memory (Definition 10.1). -/
theorem threshold_twoLines_size_instrument (hk : 0 < S.numLogical) (hk1 : S.numLogical = 1)
    (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {K : Type} [Fintype K] [DecidableEq K]
    {κ O A : K → Type} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)] [∀ k, DecidableEq (κ k)]
    [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    (J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2)) (hJ : ∀ k a, (J k a).IsTP)
    (out : ∀ k a, (J k a).Index → O k → F2) :
    0 < laneThreshold S t ∧ ∃ (m : K → ℕ) (ws : ℕ → ∀ k, List (RGate (RK κ O m k ⊕ RA A k)))
      (B : ℝ) (a : ℕ), 0 ≤ B ∧
      (∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c) (n r L : ℕ),
        (instrLines.{w} hk hd ht m c hc (ws n) r L).1.OnTwoLines ∧
        ∃ D, (instrLines.{w} hk hd ht m c hc (ws n) r L).1.InStepsCuts
          (instrLines.{w} hk hd ht m c hc (ws n) r L).2 D) ∧
      ∀ {p : ℝ}, 0 ≤ p → p ≤ laneThreshold S t → ∀ {ι R : Type} [Fintype ι] [DecidableEq ι]
        [Nonempty ι] [Fintype R] [DecidableEq R] (c : List (List (ILoc κ O A ι R)))
        (hc : IsICircuit c) {ε : ℝ}, 0 < ε →
        ∃ n r L : ℕ, (instrLines.{w} hk hd ht m c hc (ws n) r L).1.circ.CutsClose.{w}
            (instrLines.{w} hk hd ht m c hc (ws n) r L).2 p (iLaw J out c.flatten) ε ∧
          (((instrLines.{w} hk hd ht m c hc (ws n) r L).1.n + 2 : ℕ) : ℝ) ≤
            polyBound B a (Fintype.card ι ^ 3 * sizeT ILoc.foot c) ε := by
  obtain ⟨m, V, hV⟩ := exists_isDilation J hJ out
  obtain ⟨hp₀, ws, B, a, hB, hfam, H⟩ := threshold_twoLines_size_adaptive.{w} hk hk1 hd ht (RV V)
  set A₀ : ℕ := ∑ k, Fintype.card (κ k)
  have hA : ∀ k, Fintype.card (κ k) ≤ A₀ := fun k =>
    Finset.single_le_sum (f := fun k => Fintype.card (κ k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  set M : ℕ := Fintype.card (Σ k, O k ⊕ Fin (m k))
  set C : ℕ := (1 + M) ^ 3 * (3 * (1 + M) * (1 + A₀)) with hC
  have hC1 : (1 : ℝ) ≤ C := by
    have : 1 ≤ C := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  refine ⟨hp₀, m, ws, B * C * (1 + 2 * Real.log C) ^ a, a, by positivity,
    fun c hc n r L => hfam (dilR m c hc) n r L, fun {p} hp0 hp ι R _ _ _ _ _ c hc ε hε => ?_⟩
  obtain ⟨n, r, L, hcl, hsz⟩ := H hp0 hp (dilR m c hc) hε
  refine ⟨n, r, L, hcl.mapOut dRdR fun y => (iLaw_eq_sum_dilR hV c hc y).symm,
    hsz.trans (polyBound_le_of_le_mul a hB hC1 ?_ hε)⟩
  have h1 := size_dilR_le (m := m) c hc hA
  have h2 : Fintype.card (AQ O m ι ι) = Fintype.card ι * (1 + M) := by
    rw [Fintype.card_sum, Fintype.card_prod]
    ring
  have h3 : (Fintype.card (AQ O m ι ι)) ^ 3 * (dilR m c hc).size ≤
      C * (Fintype.card ι ^ 3 * sizeT ILoc.foot c) := by
    rw [h2, hC]
    calc (Fintype.card ι * (1 + M)) ^ 3 * (dilR m c hc).size
        = Fintype.card ι ^ 3 * (1 + M) ^ 3 * (dilR m c hc).size := by ring
      _ ≤ Fintype.card ι ^ 3 * (1 + M) ^ 3 * (3 * (1 + M) * (1 + A₀) * sizeT ILoc.foot c) := by
          gcongr
      _ = _ := by ring
  exact_mod_cast h3

/-- **Theorem 10.4 on two parallel lines and on the square grid, with the size bound, for circuits
of instruments and block-local CP noise** (Gottesman, Theorem 10.4 in the basic model of Definition
10.1 with Definitions 10.2, 10.3 and 14.1, Section 15.2.2 with Figure 15.3 and Proposition 15.3),
for every stabilizer code with one logical qubit and distance at least `2 t + 1`, `t ≥ 1`: as
`StabKit.threshold_twoLines_size_instrument`, with the threshold `p₀ ^ 2`, where the members of the
family are on two lines and on the square grid in time steps (`Kit.KSpec.OnGridInTime`) and the
outcome distribution of the member, final measurements and records, is within `ε` of the outcome law
of the circuit of instruments `c` for every adversarial local stochastic noise of rate at most
`p ≤ p₀ ^ 2`, preparations and wait locations included, and every pure initial state `ψ` of the
qubits. The faults act on the qubits of their location and on environments of these qubits that
persist through the computation, and they may depend on the gate selected by the classical control.
The family is fixed before the rate, the circuit and `ε`.

The member has at most `B W log (2 + W / ε) ^ a` locations, `W = n ^ 3 T`, for a circuit `c` of `T`
locations on `n` qubits: the ancillas of the locations are measured and reset after use, and the
record slots do not count. -/
theorem threshold_adversarial_twoLines_size_instrument (hk : 0 < S.numLogical)
    (hk1 : S.numLogical = 1) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {K : Type} [Fintype K]
    [DecidableEq K] {κ O A : K → Type} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
    [∀ k, DecidableEq (κ k)] [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)] [∀ k, Fintype (A k)]
    [∀ k, DecidableEq (A k)] (J : ∀ k, A k → KrausFamily (κ k → F2) (κ k → F2))
    (hJ : ∀ k a, (J k a).IsTP) (out : ∀ k a, (J k a).Index → O k → F2) :
    0 < laneThreshold S t ^ 2 ∧ ∃ (m : K → ℕ) (ws : ℕ → ∀ k, List (RGate (RK κ O m k ⊕ RA A k)))
      (B : ℝ) (a : ℕ), 0 ≤ B ∧
      (∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : List (List (ILoc κ O A ι R))) (hc : IsICircuit c) (n r L : ℕ),
        (instrLines.{0} hk hd ht m c hc (ws n) r L).1.OnTwoLines ∧
        (instrLines.{0} hk hd ht m c hc (ws n) r L).1.OnGridInTime) ∧
      ∀ {p : ℝ}, p ≤ laneThreshold S t ^ 2 → ∀ {ι R : Type} [Fintype ι] [DecidableEq ι]
        [Nonempty ι] [Fintype R] [DecidableEq R] (c : List (List (ILoc κ O A ι R)))
        (hc : IsICircuit c) {ε : ℝ}, 0 < ε →
        ∃ n r L : ℕ,
          (∀ (ψ : ((instrLines.{0} hk hd ht m c hc (ws n) r L).1.B → F2) → ℂ)
            (hψ : star ψ ⬝ᵥ ψ = 1) (I : Type) [Fintype I] (ν : AdvNoise
              (((instrLines.{0} hk hd ht m c hc (ws n) r L).1.circ.withInput ψ hψ).cm.noisyViewAny
                (instrLines.{0} hk hd ht m c hc (ws n) r L).1.circ.blk) I),
            (∀ l, ν.rate l ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε) ∧
          (((instrLines.{0} hk hd ht m c hc (ws n) r L).1.n + 2 : ℕ) : ℝ) ≤
            polyBound B a (Fintype.card ι ^ 3 * sizeT ILoc.foot c) ε := by
  obtain ⟨hp₀, m, ws, B, a, hB, hfam, H⟩ :=
    threshold_twoLines_size_instrument.{0} hk hk1 hd ht J hJ out
  refine ⟨by positivity, m, ws, B, a, hB, fun c hc n r L => ?_,
    fun {p} hp ι R _ _ _ _ _ c hc ε hε => ?_⟩
  · obtain ⟨hs, D, hT⟩ := hfam c hc n r L
    exact ⟨hs, hs.onGridInTime hT.inStepsCut.inTimeStepsCut.inTimeSteps⟩
  obtain ⟨n, r, L, hcl, hsz⟩ := H (Real.sqrt_nonneg p) (Real.sqrt_le_iff.2 ⟨hp₀.le, hp⟩) c hc hε
  obtain ⟨-, D, hT⟩ := hfam c hc n r L
  exact ⟨n, r, L, fun ψ hψ I _ ν hν =>
    (hcl.withInput ψ hψ).statDist_advNoise hT.pairwise hT.le ν hν, hsz⟩

end StabKit

end HilbertMB
