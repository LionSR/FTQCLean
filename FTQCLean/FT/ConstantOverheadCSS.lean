/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadCircuit

/-!
# Constant-overhead fault tolerance: both sectors of a CSS block, with hook errors

Gottesman's constant-overhead scheme (`arXiv:1310.2984v3`, Sections 3–5; the book's Chapter 16)
measures the checks of a CSS LDPC code with bounded-depth circuits. `FTQCLean.FT.ConstantOverhead`
proves the theorem for decoding problems hit by local stochastic noise, and
`FTQCLean.FT.ConstantOverheadCircuit` derives such a problem from the extraction circuit of one
type of checks, for the errors of one type (bit flips seen by `Z`-type checks). This file does
the circuit level for **both sectors of a CSS block**: the `X`-type and the `Z`-type checks are
measured on a common schedule, faults are arbitrary Pauli errors on all locations of both
circuits, and the errors of each extraction circuit that are copied onto the data by its gates
(**hook errors**) are seen by the checks of the other type.

## The model

A block-round is `T` rounds of extraction of a CSS code and a transversal readout. The `X`-type
checks `Cp` have ancillas prepared in `|+⟩`, `CNOT`s from the ancilla onto the data at the steps
`τp j q < S`, and an `X` measurement; the `Z`-type checks `Cb` have ancillas prepared in `|0⟩`,
`CNOT`s from the data onto the ancilla at the steps `τb j q < S`, and a `Z` measurement. Both
schedules run on one clock of `S` steps. The locations (`CSSLoc`, `SecLoc`) are: every data qubit
before every step, every ancilla of both types before every step (its preparation, idling and
measurement), every gate between a data qubit and an ancilla, and the readout. A fault at a
location is an arbitrary Pauli error on its qubits (`Pauli2`: two `(x, z)` pairs, the second for
the ancilla of a gate), chosen by an adversary (`κ`); the fault path is local stochastic.

The circuits are Clifford, so the errors are tracked in the Pauli frame, and the `x` and `z`
components propagate independently through `CNOT`s:

* `z` on data reaches the `X`-type ancillas (`CNOT` target to control) and stays on the data
  through the `Z`-type gates; `x` on data reaches the `Z`-type ancillas and stays through the
  `X`-type gates. This is the bit-flip model of `ConstantOverheadCircuit` for each sector.
* `z` on an `X`-type ancilla flips its outcome; `x` on a `Z`-type ancilla flips its outcome.
* **Hooks**: `z` on a `Z`-type ancilla is copied onto the data qubit of each later gate of its
  check (target to control), and `x` on an `X`-type ancilla onto the data qubit of each later gate
  of its check (control to target). One fault thus spreads onto up to `r` data qubits of the
  other sector (`hookSet`, `secVec_single_ancB`).
* A faulty gate leaves an error on its data qubit after the gate and one on its ancilla, which
  for the other sector then hooks.

`img` and `coef` are this propagation table, from the locations to the virtual flips of the bit-
flip model of one sector (`ExtLoc`); `secVec` sums the contributions, and the outcomes, readout
and detectors of the sector are `measured`, `readout`, `physDet` of `ConstantOverheadCircuit`
applied to `secVec`. The phase sector is `SecLoc Q Cp Cb` with the `z` components (`phaseVec`), the
bit sector the same construction with the roles of the two types exchanged (`swapLoc`) and the `x`
components (`bitSecVec`); a `Y` error counts in both.

## Results

* `prob_logicalFail_of_spread_le`: any circuit whose faults spread onto at most `m` spacetime bits
  of a sector, at most `K` locations onto any one bit, gives the Peierls bound of the spacetime
  problem at the rate `spRate K m p = (K p) ^ (1 / m)`.
* `card_secSpread_le`, `card_filter_mem_secSpread_le`: with checks of weight `≤ r` and qubits in
  `≤ c` checks of each type, a location spreads onto at most `secM r c = (r + 2) (c + 1)` bits of
  a sector (the hooks cost the factor `r + 2` over the `c + 1` of one sector alone), and at most
  `secK r c S = extK r S · (c + 1) (S + r + 2)` locations spread onto a bit.
* `prob_phaseFail_le`: **the phase sector**, hooks of the `Z`-type circuit included, fails with at
  most the Peierls bound at the rate `spRate (secK r c S) (secM r c) p`; `prob_bitFail_le`: the
  same for the bit sector, hooks of the `X`-type circuit included; `prob_cssFail_le`: a block fails
  in either sector with at most the sum of the two bounds.
* `dsum`, `distGE_dsum`, `dsum_row_le`, `dsum_col_le`: the two sectors as one decoding problem.
* `CSSLDPCFamily`, `CSSLDPCFamily.spacetimeFamily`: a constant-rate CSS LDPC family gives a
  `GoodLDPCFamily` of block-rounds with both sectors; `isLocalStochastic_cssStageBits`: circuit
  noise on all stages gives local stochastic bits of both sectors at the rate
  `spRate (secK r c S) (2 secM r c) p`.
* `CSSLDPCFamily.css_constant_overhead_threshold`: **Gottesman's constant-overhead theorem with
  both sectors and hooks**: below `cssThreshold F S = p_th(Δ') ^ (2 secM r c) / secK r c S > 0`
  (`cssThreshold_pos`), polynomial-depth circuits of width `W` run at spatial overhead `2 κ / R`
  within total variation `ε` of ideal under circuit noise on all extraction circuits.
* `ConstantOverhead.ClassicalExpanderFamily.toCSSLDPCFamily`, `hgp_css_constant_overhead`,
  `hgp_css_constant_overhead_tv`: the hypergraph-product codes of `ConstantOverhead` (both check
  types on the same qubits) at overhead `4 κ / R₀²`.

## Restrictions

* The rates are those of bounded spreading, `O(p ^ (1 / (2 (r + 2) (c + 1))))` for the joint
  statement: a threshold that is a positive constant, but small. The joint statement uses one
  decoding problem for both sectors, whose bits are those of both, so the exponent doubles; the
  block-level bounds `prob_phaseFail_le`, `prob_bitFail_le` keep `secM r c`.
* The schedules are arbitrary maps `τp`, `τb`; the propagation is that of the Pauli frame and
  holds for any order of the gates. The noiseless circuit measures the stabilizers only for some
  orders of the `X`- and `Z`-type gates (`ExtractionSchedule.IsMeasuringCSS`, e.g. all `X`-type
  gates first). For these, `FTQCLean.FT.ConstantOverheadExtractionCircuit` derives this propagation
  and the outcomes from the circuit.
* The final readout is read in the `X` basis for the phase sector and in the `Z` basis for the
  bit sector: the joint failure event is that of the Pauli error left on the block.
* Not formalized: the factories and the teleported gates (as in `ConstantOverheadCircuit`), and
  single-shot decoding.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*, Quantum Inf. Comput.
  14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 3–5;
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Chapter 16
  and Section 15.8.1 (correlated faults as local stochastic noise); Section 11 (hook errors of
  syndrome extraction circuits).
-/

open Finset Matrix ConstantOverheadCircuit

namespace ConstantOverheadCSS

/-! ## Part 1: from bounded spreading to the Peierls bound -/

section Engine

/-- The rate `(K p) ^ (1 / m)` of a bit pattern when every fault spreads onto at most `m` bits and
at most `K` locations spread onto any one bit. -/
noncomputable def spRate (K m : ℕ) (p : ℝ) : ℝ :=
  ((K : ℝ) * p) ^ ((1 : ℝ) / m)

theorem spRate_nonneg (K m : ℕ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ spRate K m p :=
  Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) _

theorem spRate_le_one (K m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : (K : ℝ) * p ≤ 1) :
    spRate K m p ≤ 1 :=
  Real.rpow_le_one (mul_nonneg (Nat.cast_nonneg _) hp) hp1 (by positivity)

theorem spRate_pow (K : ℕ) {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 ≤ p) :
    spRate K m p ^ m = (K : ℝ) * p := by
  unfold spRate
  rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (Nat.cast_nonneg _) hp)]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [one_div_mul_cancel hm', Real.rpow_one]

/-- The rate is strictly increasing in the physical rate. -/
theorem spRate_lt_spRate {K m : ℕ} (hK : 0 < K) (hm : 0 < m) {p p' : ℝ} (hp : 0 ≤ p)
    (hpp : p < p') : spRate K m p < spRate K m p' := by
  unfold spRate
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  exact Real.rpow_lt_rpow (mul_nonneg hK'.le hp) (mul_lt_mul_of_pos_left hpp hK') (by positivity)

/-- Double counting: the locations whose spread `(img l).biUnion sp` contains `b` are at most
`K P` when at most `K` virtual locations spread onto `b` and every virtual location is the image
of at most `P` locations. -/
theorem card_filter_mem_biUnion_le {L V ι : Type*} [Fintype L] [Fintype V]
    [DecidableEq V] [DecidableEq ι] (img : L → Finset V) (sp : V → Finset ι) (b : ι) {K P : ℕ}
    (hK : #(univ.filter fun v => b ∈ sp v) ≤ K)
    (hP : ∀ v, #(univ.filter fun l => v ∈ img l) ≤ P) :
    #(univ.filter fun l => b ∈ (img l).biUnion sp) ≤ K * P := by
  classical
  have hsub : (univ.filter fun l => b ∈ (img l).biUnion sp) ⊆
      (univ.filter fun v => b ∈ sp v).biUnion fun v => univ.filter fun l => v ∈ img l := by
    intro l hl
    obtain ⟨v, hv, hbv⟩ := mem_biUnion.mp (mem_filter.mp hl).2
    exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hbv⟩, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ v ∈ univ.filter fun v => b ∈ sp v, #(univ.filter fun l => v ∈ img l)
      ≤ ∑ _v ∈ univ.filter fun v => b ∈ sp v, P := sum_le_sum fun v _ => hP v
    _ = #(univ.filter fun v => b ∈ sp v) * P := by rw [sum_const, smul_eq_mul]
    _ ≤ K * P := Nat.mul_le_mul_right _ hK

/-- The spread `(img l).biUnion sp` has at most `a c` bits when `img l` has at most `a` elements
and every `sp v` at most `c`. -/
theorem card_biUnion_le_mul {V ι : Type*} [DecidableEq ι] (s : Finset V) (sp : V → Finset ι)
    {a c : ℕ} (hs : #s ≤ a) (hc : ∀ v, #(sp v) ≤ c) : #(s.biUnion sp) ≤ a * c := by
  refine card_biUnion_le.trans ?_
  calc ∑ v ∈ s, #(sp v) ≤ ∑ _v ∈ s, c := sum_le_sum fun v _ => hc v
    _ = #s * c := by rw [sum_const, smul_eq_mul]
    _ ≤ a * c := Nat.mul_le_mul_right _ hs

variable {Q C O : Type*} [Fintype Q] [Fintype C] [Fintype O] [DecidableEq Q] [DecidableEq C]
  {S T : ℕ} {Loc X : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype X]

/-- **From bounded spreading to the Peierls bound.** Let `vec ω x` be the flips of the extraction
circuit of the checks of `P` (in the sense of `ConstantOverheadCircuit.ExtLoc`) produced by the
fault path `ω` of an arbitrary circuit with locations `Loc` when the faulty locations do `x`, and
let the flipped spacetime bits lie in the spreads `sp l` of the faulty locations, each of at most
`m` bits, at most `K` locations spreading onto any one bit. Under local stochastic noise of rate
`p` with adversarial faulty locations, any cluster-halving decoder of the spacetime problem fails
with at most the Peierls probability at the rate `spRate K m p = (K p) ^ (1 / m)`. -/
theorem prob_logicalFail_of_spread_le (P : DistProblem C O Q) (τ : C → Q → Fin S)
    {dec : Decoder (spacetime P T)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset Loc → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) {κ : Finset Loc → X → ℝ} (hκ0 : ∀ ω x, 0 ≤ κ ω x)
    (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (vec : Finset Loc → X → ExtLoc Q C S T → F2)
    (sp : Loc → Finset (Bit Q C T))
    (hsp : ∀ ω x, F2.support (bitVec P.H τ (vec ω x)) ⊆ eventFaultPath sp ω) {m K : ℕ}
    (hm0 : 0 < m) (hm : ∀ l, #(sp l) ≤ m) (hK : ∀ b, #(univ.filter fun l => b ∈ sp l) ≤ K)
    (hp0 : 0 ≤ p) (hp1 : (K : ℝ) * p ≤ 1)
    (hr : 2 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt (spRate K m p) < 1) :
    ∑ ω, ∑ x, (if P.L *ᵥ readout (vec ω x) +
        stL P.L T *ᵥ dec.decode (physDet P.H τ (vec ω x)) ≠ 0 then w ω * κ ω x else 0) ≤
      (Fintype.card (Bit Q C T) : ℝ) / (Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt (spRate K m p)) ^ d /
        (1 - 2 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt (spRate K m p)) := by
  classical
  set E : Finset Loc → X → Finset (Bit Q C T) := fun ω x => F2.support (bitVec P.H τ (vec ω x))
  let Bad : Finset (Bit Q C T) → Prop := fun Φ => (spacetime P T).L *ᵥ
    (F2.indicator Φ + dec.decode ((spacetime P T).H *ᵥ F2.indicator Φ)) ≠ 0
  have hevent : ∀ ω x, (P.L *ᵥ readout (vec ω x) +
      stL P.L T *ᵥ dec.decode (physDet P.H τ (vec ω x)) ≠ 0) ↔ Bad (E ω x) := by
    intro ω x
    simp only [Bad, E, F2.indicator_support, spacetime]
    rw [readout_eq P.H τ, ← stL_mulVec (C := C), physDet_eq, mulVec_add]
  have hsum : (∑ ω, ∑ x, (if P.L *ᵥ readout (vec ω x) +
      stL P.L T *ᵥ dec.decode (physDet P.H τ (vec ω x)) ≠ 0 then w ω * κ ω x else 0)) =
      ∑ Φ with Bad Φ, inducedWeight w κ E Φ := by
    rw [sum_inducedWeight_filter]
    exact sum_congr rfl fun ω _ => sum_congr rfl fun x _ => if_congr (hevent ω x) rfl rfl
  rw [hsum]
  have hΔ : ∀ v, ((spacetime P T).adjGraph.neighborFinset v).card ≤ (r + 1) * max c 2 := by
    intro v
    have := (spacetime P T).degree_adjGraph_le (hammingNorm_stH_row_le hrow T)
      (hammingNorm_stH_col_le hcol T) v
    simpa using this
  have hΔ1 : 1 ≤ (r + 1) * max c 2 :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hLS : IsLocalStochastic (inducedWeight w κ E) fun _ => spRate K m p :=
    isLocalStochastic_inducedWeight hw hκ0 hκ1 sp hsp hm0 hm
      (mul_nonneg (Nat.cast_nonneg _) hp0)
      (fun b => by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK b) hp0)
      (spRate_nonneg K m hp0) (spRate_le_one K m hp0 hp1) (spRate_pow K hm0 hp0).ge
  exact hdec.prob_logicalFail_le hΔ hΔ1 (distGE_spacetime hd T) hd1 hLS hr

end Engine

/-! ## Part 2: one sector of a CSS extraction round, with the hooks of the other sector -/

section Sector

variable {Q A B : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A] {S T : ℕ}

/-- The locations of `T` rounds of CSS syndrome extraction followed by a transversal readout, seen
from the sector whose checks are `A` (the *measured* checks: their ancillas collect the errors of
the sector from the data) while the checks `B` of the other sector act on the same data qubits:

* `inl (q, k, t)`: data qubit `q` just before time step `k` of round `t` (idling, `k = S`: after
  the last step);
* `inr (inl (j, k, t))`: the ancilla of the measured check `j` just before step `k`
  (`k = 0`: its preparation, `k = S`: its measurement);
* `inr (inr (inl (j, k, t)))`: the ancilla of the other check `j` just before step `k`;
* `inr (inr (inr (inl (j, q, t))))`: the two-qubit gate between data qubit `q` and the ancilla of
  the measured check `j` in round `t` (at step `τA j q`);
* `inr (inr (inr (inr (inl (j, q, t)))))`: the two-qubit gate between data qubit `q` and the
  ancilla of the other check `j` (at step `τB j q`);
* `inr (inr (inr (inr (inr q))))`: the readout of data qubit `q`. -/
abbrev SecLoc (Q A B : Type*) (S T : ℕ) : Type _ :=
  (Q × Fin (S + 1) × Fin T) ⊕ (A × Fin (S + 1) × Fin T) ⊕ (B × Fin (S + 1) × Fin T) ⊕
    (A × Q × Fin T) ⊕ (B × Q × Fin T) ⊕ Q

/-- Decidable equality of the locations (stated in steps: the nested sum is too deep for the
default instance search). -/
instance instDecidableEqSecLoc [DecidableEq B] : DecidableEq (SecLoc Q A B S T) :=
  have : DecidableEq ((A × Q × Fin T) ⊕ (B × Q × Fin T) ⊕ Q) := inferInstance
  have : DecidableEq ((B × Fin (S + 1) × Fin T) ⊕ (A × Q × Fin T) ⊕ (B × Q × Fin T) ⊕ Q) :=
    inferInstance
  have : DecidableEq ((A × Fin (S + 1) × Fin T) ⊕ (B × Fin (S + 1) × Fin T) ⊕
    (A × Q × Fin T) ⊕ (B × Q × Fin T) ⊕ Q) := inferInstance
  inferInstance

/-- **The hook of an ancilla of the other sector.** An error of the sector on the ancilla of the
other check `j` just before step `k` of round `t` is copied by every later gate of `j` onto its
data qubit: it lands on data qubit `q` of `j` after the gate, at step `τB j q ≥ k`, which is the
data location `inl (q, τB j q + 1, t)`. (For the phase sector, `j` is a `Z` check whose ancilla is
the target of `CNOT`s from the data: a `Z` error on a target is copied onto the control. For the
bit sector, `j` is an `X` check whose ancilla is the control of `CNOT`s onto the data: an `X`
error on a control is copied onto the target.) -/
def hookSet (HB : Matrix B Q F2) (τB : B → Q → Fin S) (j : B) (k : ℕ) (t : Fin T) :
    Finset (ExtLoc Q A S T) :=
  (univ.filter fun q => HB j q ≠ 0 ∧ k ≤ (τB j q).val).image fun q => .inl (q, (τB j q).succ, t)

theorem mem_hookSet {HB : Matrix B Q F2} {τB : B → Q → Fin S} {j : B} {k : ℕ} {t : Fin T}
    {v : ExtLoc Q A S T} :
    v ∈ hookSet HB τB j k t ↔ ∃ q, (HB j q ≠ 0 ∧ k ≤ (τB j q).val) ∧
      .inl (q, (τB j q).succ, t) = v := by
  simp [hookSet]

theorem card_hookSet_le {HB : Matrix B Q F2} {r : ℕ} (hrow : ∀ j, hammingNorm (HB.row j) ≤ r)
    (τB : B → Q → Fin S) (j : B) (k : ℕ) (t : Fin T) :
    #(hookSet (A := A) HB τB j k t) ≤ r := by
  refine card_image_le.trans ((card_le_card fun q hq => ?_).trans (hrow j))
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2.1⟩

/-- **The propagation table of the sector**: the virtual flips (locations of the bit-flip model
`ConstantOverheadCircuit.ExtLoc` of the measured checks) onto which the error of the sector at a
location propagates.

* An error on a data qubit is a flip of that data location.
* An error on the ancilla of a measured check flips its outcome, whenever it happens: the ancilla
  is never copied onto the data in this sector.
* An error on the ancilla of an other check is copied onto the data qubits of its later gates
  (`hookSet`): **the hook error**.
* A faulty gate of a measured check leaves an error on its data qubit after the gate and one on
  the ancilla.
* A faulty gate of an other check leaves an error on its data qubit after the gate and one on the
  ancilla, which then hooks onto the data qubits of the later gates of that check.
* A readout error flips the readout. -/
def img (HA : Matrix A Q F2) (τA : A → Q → Fin S) (HB : Matrix B Q F2) (τB : B → Q → Fin S) :
    SecLoc Q A B S T → Finset (ExtLoc Q A S T)
  | .inl x => {.inl x}
  | .inr (.inl (j, _, t)) => {.inr (.inl (j, t))}
  | .inr (.inr (.inl (j, k, t))) => hookSet HB τB j k.val t
  | .inr (.inr (.inr (.inl (j, q, t)))) =>
      if HA j q ≠ 0 then {.inl (q, (τA j q).succ, t), .inr (.inl (j, t))} else ∅
  | .inr (.inr (.inr (.inr (.inl (j, q, t))))) =>
      if HB j q ≠ 0 then insert (.inl (q, (τB j q).succ, t)) (hookSet HB τB j ((τB j q).val + 1) t)
      else ∅
  | .inr (.inr (.inr (.inr (.inr q)))) => {.inr (.inr q)}

/-- The contribution of the error `a` of the sector at a location to the virtual flip `v`: `a.1`
is the error on the first qubit of the location (the data qubit of a gate), `a.2` the one on the
second qubit (the ancilla of a gate); one-qubit locations use `a.1`. -/
def coef (HA : Matrix A Q F2) (τA : A → Q → Fin S) (HB : Matrix B Q F2) (τB : B → Q → Fin S) :
    SecLoc Q A B S T → ExtLoc Q A S T → F2 × F2 → F2
  | .inl x, v, a => if v = .inl x then a.1 else 0
  | .inr (.inl (j, _, t)), v, a => if v = .inr (.inl (j, t)) then a.1 else 0
  | .inr (.inr (.inl (j, k, t))), v, a => if v ∈ hookSet HB τB j k.val t then a.1 else 0
  | .inr (.inr (.inr (.inl (j, q, t)))), v, a =>
      if HA j q ≠ 0 then (if v = .inl (q, (τA j q).succ, t) then a.1 else 0) +
        (if v = .inr (.inl (j, t)) then a.2 else 0) else 0
  | .inr (.inr (.inr (.inr (.inl (j, q, t))))), v, a =>
      if HB j q ≠ 0 then (if v = .inl (q, (τB j q).succ, t) then a.1 else 0) +
        (if v ∈ hookSet HB τB j ((τB j q).val + 1) t then a.2 else 0) else 0
  | .inr (.inr (.inr (.inr (.inr q)))), v, a => if v = .inr (.inr q) then a.1 else 0

/-- **The virtual flips of the sector**: the sum of the contributions of the errors `f` of the
sector at all locations. The physical outcomes of the measured checks, the readout and the
detectors are those of the bit-flip model (`measured`, `readout`, `physDet`) applied to these
flips. -/
def secVec [Fintype A] [Fintype B] (HA : Matrix A Q F2) (τA : A → Q → Fin S) (HB : Matrix B Q F2)
    (τB : B → Q → Fin S)
    (f : SecLoc Q A B S T → F2 × F2) : ExtLoc Q A S T → F2 :=
  fun v => ∑ l, coef HA τA HB τB l v (f l)

private theorem ne_zero_or_ne_zero_of_add_ne_zero' {a b : F2} (h : a + b ≠ 0) :
    a ≠ 0 ∨ b ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (by rw [hc.1, hc.2, add_zero])

theorem mem_img_of_coef_ne_zero {HA : Matrix A Q F2} {τA : A → Q → Fin S} {HB : Matrix B Q F2}
    {τB : B → Q → Fin S} {l : SecLoc Q A B S T} {v : ExtLoc Q A S T} {a : F2 × F2}
    (h : coef HA τA HB τB l v a ≠ 0) : v ∈ img HA τA HB τB l ∧ a ≠ 0 := by
  have h1 : a.1 ≠ 0 → a ≠ 0 := fun h ha => h (by rw [ha]; rfl)
  have h2 : a.2 ≠ 0 → a ≠ 0 := fun h ha => h (by rw [ha]; rfl)
  rcases l with ⟨q, k, t⟩ | ⟨j, k, t⟩ | ⟨j, k, t⟩ | ⟨j, q, t⟩ | ⟨j, q, t⟩ | q
  · simp only [coef] at h
    split_ifs at h with hv
    · exact ⟨by simp [img, hv], h1 h⟩
    · exact absurd rfl h
  · simp only [coef] at h
    split_ifs at h with hv
    · exact ⟨by simp [img, hv], h1 h⟩
    · exact absurd rfl h
  · simp only [coef] at h
    split_ifs at h with hv
    · exact ⟨hv, h1 h⟩
    · exact absurd rfl h
  · simp only [coef] at h
    by_cases hH : HA j q ≠ 0
    · rw [ite_eq_left hH] at h
      rcases ne_zero_or_ne_zero_of_add_ne_zero' h with h' | h'
      · by_cases hv : v = .inl (q, (τA j q).succ, t)
        · rw [ite_eq_left hv] at h'
          exact ⟨by simp [img, hH, hv], h1 h'⟩
        · rw [ite_eq_right hv] at h'
          exact absurd rfl h'
      · by_cases hv : v = .inr (.inl (j, t))
        · rw [ite_eq_left hv] at h'
          exact ⟨by simp [img, hH, hv], h2 h'⟩
        · rw [ite_eq_right hv] at h'
          exact absurd rfl h'
    · rw [ite_eq_right hH] at h
      exact absurd rfl h
  · simp only [coef] at h
    by_cases hH : HB j q ≠ 0
    · rw [ite_eq_left hH] at h
      rcases ne_zero_or_ne_zero_of_add_ne_zero' h with h' | h'
      · by_cases hv : v = .inl (q, (τB j q).succ, t)
        · rw [ite_eq_left hv] at h'
          refine ⟨?_, h1 h'⟩
          simp only [img, ite_eq_left hH]
          exact hv ▸ mem_insert_self _ _
        · rw [ite_eq_right hv] at h'
          exact absurd rfl h'
      · by_cases hv : v ∈ hookSet HB τB j ((τB j q).val + 1) t
        · rw [ite_eq_left hv] at h'
          refine ⟨?_, h2 h'⟩
          simp only [img, ite_eq_left hH]
          exact mem_insert_of_mem hv
        · rw [ite_eq_right hv] at h'
          exact absurd rfl h'
    · rw [ite_eq_right hH] at h
      exact absurd rfl h
  · simp only [coef] at h
    split_ifs at h with hv
    · exact ⟨by simp [img, hv], h1 h⟩
    · exact absurd rfl h

/-- A virtual flip comes from an error at a location whose propagation reaches it. -/
theorem exists_of_secVec_ne_zero [Fintype A] [Fintype B] {HA : Matrix A Q F2} {τA : A → Q → Fin S}
    {HB : Matrix B Q F2} {τB : B → Q → Fin S} {f : SecLoc Q A B S T → F2 × F2}
    {v : ExtLoc Q A S T} (h : secVec HA τA HB τB f v ≠ 0) :
    ∃ l, f l ≠ 0 ∧ v ∈ img HA τA HB τB l := by
  obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨l, (mem_img_of_coef_ne_zero hl).2, (mem_img_of_coef_ne_zero hl).1⟩

theorem coef_zero (HA : Matrix A Q F2)
    (τA : A → Q → Fin S) (HB : Matrix B Q F2) (τB : B → Q → Fin S) (l : SecLoc Q A B S T)
    (v : ExtLoc Q A S T) : coef HA τA HB τB l v 0 = 0 := by
  rcases l with x | ⟨j, k, t⟩ | ⟨j, k, t⟩ | ⟨j, q, t⟩ | ⟨j, q, t⟩ | q <;>
    simp [coef]

/-- **The hook, explicitly**: a single error of the sector on the ancilla of the other check `j`
just before step `k` of round `t` (and no other error) gives exactly the virtual flips of the data
qubits of the later gates of `j`. -/
theorem secVec_single_ancB [Fintype A] [Fintype B] [DecidableEq B] (HA : Matrix A Q F2)
    (τA : A → Q → Fin S) (HB : Matrix B Q F2) (τB : B → Q → Fin S) (j : B) (k : Fin (S + 1))
    (t : Fin T) :
    secVec HA τA HB τB (Pi.single (.inr (.inr (.inl (j, k, t)))) (1, 0)) =
      F2.indicator (hookSet HB τB j k.val t) := by
  funext v
  unfold secVec
  rw [Fintype.sum_eq_single (.inr (.inr (.inl (j, k, t))))]
  · simp [coef]
  · intro l hl
    rw [Pi.single_eq_of_ne hl]
    exact coef_zero HA τA HB τB l v

/-- The spacetime bits of the sector that an error at a location can flip: the spreads, in the
bit-flip model of the measured checks, of the virtual flips it propagates to. -/
def secSpread [Fintype A] (HA : Matrix A Q F2) (τA : A → Q → Fin S) (HB : Matrix B Q F2)
    (τB : B → Q → Fin S) (l : SecLoc Q A B S T) : Finset (Bit Q A T) :=
  (img HA τA HB τB l).biUnion (spread HA τA)

/-- **Every flipped bit of the sector is in the spread of an erroneous location.** -/
theorem exists_of_mem_support_bitVec_secVec [Fintype A] [Fintype B] {HA : Matrix A Q F2}
    {τA : A → Q → Fin S}
    {HB : Matrix B Q F2} {τB : B → Q → Fin S} {f : SecLoc Q A B S T → F2 × F2}
    {b : Bit Q A T} (hb : b ∈ F2.support (bitVec HA τA (secVec HA τA HB τB f))) :
    ∃ l, f l ≠ 0 ∧ b ∈ secSpread HA τA HB τB l := by
  obtain ⟨v, hv, hbv⟩ := mem_eventFaultPath.mp (support_bitVec_subset HA τA _ hb)
  rw [F2.mem_support] at hv
  obtain ⟨l, hl, hvl⟩ := exists_of_secVec_ne_zero hv
  exact ⟨l, hl, mem_biUnion.mpr ⟨v, hvl, hbv⟩⟩

/-- An error propagates to at most `r + 2` virtual flips when the other checks have weight at most
`r` (the hook of a faulty gate of the other sector reaches its data qubit and at most `r` others;
a faulty gate of the measured sector has two virtual flips). -/
theorem card_img_le {HA : Matrix A Q F2} (τA : A → Q → Fin S) {HB : Matrix B Q F2} {r : ℕ}
    (hrowB : ∀ j, hammingNorm (HB.row j) ≤ r) (τB : B → Q → Fin S) (l : SecLoc Q A B S T) :
    #(img HA τA HB τB l) ≤ r + 2 := by
  rcases l with ⟨q, k, t⟩ | ⟨j, k, t⟩ | ⟨j, k, t⟩ | ⟨j, q, t⟩ | ⟨j, q, t⟩ | q
  · simp [img]
  · simp [img]
  · exact (card_hookSet_le hrowB τB j _ t).trans (by omega)
  · simp only [img]
    split_ifs
    · exact (card_insert_le _ _).trans (by simp)
    · simp
  · simp only [img]
    split_ifs
    · have := card_hookSet_le (A := A) hrowB τB j ((τB j q).val + 1) t
      exact (card_insert_le _ _).trans (by omega)
    · simp
  · simp [img]

/-- **An error spreads onto at most `(r + 2) (c + 1)` bits of the sector.** -/
theorem card_secSpread_le [Fintype A] {HA : Matrix A Q F2} {HB : Matrix B Q F2} {r c : ℕ}
    (hcolA : ∀ q, hammingNorm (HA.col q) ≤ c) (hrowB : ∀ j, hammingNorm (HB.row j) ≤ r)
    (τA : A → Q → Fin S) (τB : B → Q → Fin S) (l : SecLoc Q A B S T) :
    #(secSpread HA τA HB τB l) ≤ (r + 2) * (c + 1) :=
  card_biUnion_le_mul _ _ (card_img_le τA hrowB τB l) (card_spread_le hcolA τA)

/-- **A virtual flip is reached from at most `(c + 1) (S + r + 2)` locations** when every check
has weight at most `r` and every data qubit is in at most `c` checks of each sector. -/
theorem card_filter_mem_img_le [Fintype A] [Fintype B] {HA : Matrix A Q F2} {HB : Matrix B Q F2}
    {r c : ℕ}
    (hrowA : ∀ j, hammingNorm (HA.row j) ≤ r) (hcolA : ∀ q, hammingNorm (HA.col q) ≤ c)
    (hcolB : ∀ q, hammingNorm (HB.col q) ≤ c) (hrowB : ∀ j, hammingNorm (HB.row j) ≤ r)
    (τA : A → Q → Fin S) (τB : B → Q → Fin S) (v : ExtLoc Q A S T) :
    #(univ.filter fun l : SecLoc Q A B S T => v ∈ img HA τA HB τB l) ≤
      (c + 1) * (S + r + 2) := by
  classical
  rcases v with ⟨q, k, t⟩ | ⟨j, t⟩ | q
  · -- a data flip: the data location, hooks of other ancillas, and gates on `q`
    set JA : Finset A := univ.filter fun j => HA j q ≠ 0
    set JB : Finset B := univ.filter fun j => HB j q ≠ 0
    have hJA : #JA ≤ c := (card_le_card fun j hj => by
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩).trans (hcolA q)
    have hJB : #JB ≤ c := (card_le_card fun j hj => by
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩).trans (hcolB q)
    let s1 : Finset (SecLoc Q A B S T) := {.inl (q, k, t)}
    let s2 : Finset (SecLoc Q A B S T) :=
      (JB ×ˢ (univ : Finset (Fin (S + 1)))).image fun jk => .inr (.inr (.inl (jk.1, jk.2, t)))
    let s3 : Finset (SecLoc Q A B S T) := JA.image fun j => .inr (.inr (.inr (.inl (j, q, t))))
    let s4 : Finset (SecLoc Q A B S T) := JB.biUnion fun j =>
      (univ.filter fun q' => HB j q' ≠ 0).image fun q' =>
        .inr (.inr (.inr (.inr (.inl (j, q', t)))))
    have hsub : (univ.filter fun l : SecLoc Q A B S T =>
        (.inl (q, k, t) : ExtLoc Q A S T) ∈ img HA τA HB τB l) ⊆ s1 ∪ s2 ∪ s3 ∪ s4 := by
      intro l hl
      have hl' := (mem_filter.mp hl).2
      rcases l with ⟨q', k', t'⟩ | ⟨j, k', t'⟩ | ⟨j, k', t'⟩ | ⟨j, q', t'⟩ | ⟨j, q', t'⟩ | q'
      · simp only [img, mem_singleton, Sum.inl.injEq] at hl'
        rw [← hl']
        simp [s1]
      · simp [img] at hl'
      · obtain ⟨q0, ⟨hH, -⟩, he⟩ := mem_hookSet.mp hl'
        simp only [Sum.inl.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, -, rfl⟩ := he
        refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
        exact mem_image.mpr ⟨(j, k'), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hH⟩,
          mem_univ _⟩, rfl⟩
      · simp only [img] at hl'
        split_ifs at hl' with hH
        · simp only [mem_insert, Sum.inl.injEq, Prod.mk.injEq, mem_singleton, reduceCtorEq,
            or_false] at hl'
          obtain ⟨rfl, -, rfl⟩ := hl'
          exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j,
            mem_filter.mpr ⟨mem_univ _, hH⟩, rfl⟩))
        · simp at hl'
      · simp only [img] at hl'
        split_ifs at hl' with hH
        · rcases mem_insert.mp hl' with he | he
          · simp only [Sum.inl.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, -, rfl⟩ := he
            exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hH⟩,
              mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hH⟩, rfl⟩⟩)
          · obtain ⟨q0, ⟨hH0, -⟩, he⟩ := mem_hookSet.mp he
            simp only [Sum.inl.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, -, rfl⟩ := he
            exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hH0⟩,
              mem_image.mpr ⟨q', mem_filter.mpr ⟨mem_univ _, hH⟩, rfl⟩⟩)
        · simp at hl'
      · simp [img] at hl'
    have h2 : #s2 ≤ c * (S + 1) := card_image_le.trans (by
      rw [card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hJB)
    have h3 : #s3 ≤ c := card_image_le.trans hJA
    have h4 : #s4 ≤ c * r := card_biUnion_le_mul _ _ hJB fun j => card_image_le.trans
      ((card_le_card fun q' hq' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq').2⟩).trans
        (hrowB j))
    calc _ ≤ #(s1 ∪ s2 ∪ s3 ∪ s4) := card_le_card hsub
      _ ≤ #s1 + #s2 + #s3 + #s4 := by
          refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
          exact card_union_le _ _
      _ ≤ 1 + c * (S + 1) + c + c * r := by
          have : #s1 = 1 := card_singleton _
          omega
      _ ≤ (c + 1) * (S + r + 2) := by nlinarith
  · -- an outcome flip: the measured ancilla at every step and the gates of the check
    let s1 : Finset (SecLoc Q A B S T) :=
      (univ : Finset (Fin (S + 1))).image fun k => .inr (.inl (j, k, t))
    let s2 : Finset (SecLoc Q A B S T) :=
      (univ.filter fun q => HA j q ≠ 0).image fun q => .inr (.inr (.inr (.inl (j, q, t))))
    have hsub : (univ.filter fun l : SecLoc Q A B S T =>
        (.inr (.inl (j, t)) : ExtLoc Q A S T) ∈ img HA τA HB τB l) ⊆ s1 ∪ s2 := by
      intro l hl
      have hl' := (mem_filter.mp hl).2
      rcases l with ⟨q', k', t'⟩ | ⟨j', k', t'⟩ | ⟨j', k', t'⟩ | ⟨j', q', t'⟩ | ⟨j', q', t'⟩ | q'
      · simp [img] at hl'
      · simp only [img, mem_singleton, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hl'
        obtain ⟨rfl, rfl⟩ := hl'
        exact mem_union_left _ (mem_image.mpr ⟨k', mem_univ _, rfl⟩)
      · obtain ⟨q0, -, he⟩ := mem_hookSet.mp hl'
        simp at he
      · simp only [img] at hl'
        split_ifs at hl' with hH
        · simp only [mem_insert, reduceCtorEq, mem_singleton, Sum.inr.injEq, Sum.inl.injEq,
            Prod.mk.injEq, false_or] at hl'
          obtain ⟨rfl, rfl⟩ := hl'
          exact mem_union_right _ (mem_image.mpr ⟨q', mem_filter.mpr ⟨mem_univ _, hH⟩, rfl⟩)
        · simp at hl'
      · simp only [img] at hl'
        split_ifs at hl' with hH
        · rcases mem_insert.mp hl' with he | he
          · simp at he
          · obtain ⟨q0, -, he⟩ := mem_hookSet.mp he
            simp at he
        · simp at hl'
      · simp [img] at hl'
    have h1 : #s1 ≤ S + 1 := card_image_le.trans (by simp)
    have h2 : #s2 ≤ r := card_image_le.trans
      ((card_le_card fun q hq => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩).trans
        (hrowA j))
    calc _ ≤ #(s1 ∪ s2) := card_le_card hsub
      _ ≤ #s1 + #s2 := card_union_le _ _
      _ ≤ (c + 1) * (S + r + 2) := by nlinarith
  · -- a readout flip: the readout location
    have hsub : (univ.filter fun l : SecLoc Q A B S T =>
        (.inr (.inr q) : ExtLoc Q A S T) ∈ img HA τA HB τB l) ⊆
          {.inr (.inr (.inr (.inr (.inr q))))} := by
      intro l hl
      have hl' := (mem_filter.mp hl).2
      rcases l with ⟨q', k', t'⟩ | ⟨j', k', t'⟩ | ⟨j', k', t'⟩ | ⟨j', q', t'⟩ | ⟨j', q', t'⟩ | q'
      · simp [img] at hl'
      · simp [img] at hl'
      · obtain ⟨q0, -, he⟩ := mem_hookSet.mp hl'
        simp at he
      · simp only [img] at hl'
        split_ifs at hl'
        · simp at hl'
        · simp at hl'
      · simp only [img] at hl'
        split_ifs at hl'
        · rcases mem_insert.mp hl' with he | he
          · simp at he
          · obtain ⟨q0, -, he⟩ := mem_hookSet.mp he
            simp at he
        · simp at hl'
      · simp only [img, mem_singleton, Sum.inr.injEq] at hl'
        rw [hl']
        exact mem_singleton_self _
    refine (card_le_card hsub).trans ?_
    rw [card_singleton]
    nlinarith

/-- The number of locations that can flip a given bit of the sector,
`extK r S * ((c + 1) (S + r + 2))`. -/
def secK (r c S : ℕ) : ℕ := extK r S * ((c + 1) * (S + r + 2))

/-- The largest spread of a location onto the bits of a sector, `(r + 2) (c + 1)`. -/
def secM (r c : ℕ) : ℕ := (r + 2) * (c + 1)

theorem secK_pos (r c S : ℕ) : 0 < secK r c S := by
  unfold secK extK
  positivity

theorem secM_pos (r c : ℕ) : 0 < secM r c := by
  unfold secM
  positivity

/-- **A bit of the sector is flipped by at most `secK r c S` locations.** -/
theorem card_filter_mem_secSpread_le [Fintype A] [Fintype B] {HA : Matrix A Q F2}
    {HB : Matrix B Q F2} {r c : ℕ}
    (hrowA : ∀ j, hammingNorm (HA.row j) ≤ r) (hcolA : ∀ q, hammingNorm (HA.col q) ≤ c)
    (hrowB : ∀ j, hammingNorm (HB.row j) ≤ r) (hcolB : ∀ q, hammingNorm (HB.col q) ≤ c)
    (τA : A → Q → Fin S) (τB : B → Q → Fin S) (b : Bit Q A T) :
    #(univ.filter fun l : SecLoc Q A B S T => b ∈ secSpread HA τA HB τB l) ≤ secK r c S :=
  card_filter_mem_biUnion_le _ _ b (card_touch_le hrowA τA b)
    (card_filter_mem_img_le hrowA hcolA hcolB hrowB τA τB)

/-- Exchanging the roles of the two sectors: the measured ancillas become the other ones and the
other way round. -/
def swapLoc : SecLoc Q A B S T → SecLoc Q B A S T
  | .inl x => .inl x
  | .inr (.inl x) => .inr (.inr (.inl x))
  | .inr (.inr (.inl x)) => .inr (.inl x)
  | .inr (.inr (.inr (.inl x))) => .inr (.inr (.inr (.inr (.inl x))))
  | .inr (.inr (.inr (.inr (.inl x)))) => .inr (.inr (.inr (.inl x)))
  | .inr (.inr (.inr (.inr (.inr q)))) => .inr (.inr (.inr (.inr (.inr q))))

omit [Fintype Q] [DecidableEq Q] [DecidableEq A] in
@[simp]
theorem swapLoc_swapLoc (l : SecLoc Q A B S T) : swapLoc (swapLoc l) = l := by
  rcases l with x | x | x | x | x | q <;> rfl

end Sector

/-! ## Part 3: a CSS block, both sectors -/

section CSS

variable {Q Cp Cb : Type*} [Fintype Q] [DecidableEq Q] {S T : ℕ}

/-- A Pauli error on the (at most two) qubits of a location: the `(x, z)` components on the first
qubit (the data qubit of a gate) and on the second qubit (the ancilla of a gate). -/
abbrev Pauli2 : Type := (F2 × F2) × (F2 × F2)

/-- **The locations of a CSS block**: `T` rounds of syndrome extraction of a CSS code, with the
`X`-type checks `Cp` (their ancillas detect phase flips) and the `Z`-type checks `Cb` (their
ancillas detect bit flips) scheduled on a common clock of `S` steps, followed by a transversal
readout (`SecLoc Q Cp Cb S T`, the phase sector's point of view). -/
abbrev CSSLoc (Q Cp Cb : Type*) (S T : ℕ) : Type _ := SecLoc Q Cp Cb S T

/-- The errors realized on the fault path `ω`: a faulty location does what the adversary chose,
the other locations do nothing. -/
def realize [DecidableEq Cp] [DecidableEq Cb] (ω : Finset (CSSLoc Q Cp Cb S T)) (e : CSSLoc Q Cp Cb
    S T → Pauli2) :
    CSSLoc Q Cp Cb S T → Pauli2 :=
  fun l => if l ∈ ω then e l else 0

/-- The phase-flip components of the errors (`Z` parts), on the locations seen from the phase
sector. -/
def phaseErr (g : CSSLoc Q Cp Cb S T → Pauli2) : SecLoc Q Cp Cb S T → F2 × F2 :=
  fun l => ((g l).1.2, (g l).2.2)

/-- The bit-flip components of the errors (`X` parts), on the locations seen from the bit
sector. -/
def bitErr (g : CSSLoc Q Cp Cb S T → Pauli2) : SecLoc Q Cb Cp S T → F2 × F2 :=
  fun l => ((g (swapLoc l)).1.1, (g (swapLoc l)).2.1)

/-- **The phase sector** of the block: the virtual phase flips seen by the `X`-type checks, with
the hooks of the ancillas of the `Z`-type checks. -/
def phaseVec [Fintype Cp] [Fintype Cb] [DecidableEq Cp] (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin S)
    (Hb : Matrix Cb Q F2)
    (τb : Cb → Q → Fin S) (g : CSSLoc Q Cp Cb S T → Pauli2) : ExtLoc Q Cp S T → F2 :=
  secVec Hp τp Hb τb (phaseErr g)

/-- **The bit sector** of the block: the virtual bit flips seen by the `Z`-type checks, with the
hooks of the ancillas of the `X`-type checks. -/
def bitSecVec [Fintype Cp] [Fintype Cb] [DecidableEq Cb] (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin
    S) (Hb : Matrix Cb Q F2)
    (τb : Cb → Q → Fin S) (g : CSSLoc Q Cp Cb S T → Pauli2) : ExtLoc Q Cb S T → F2 :=
  secVec Hb τb Hp τp (bitErr g)

/-- The phase-sector bits an error at a location can flip. -/
def phaseSpread [Fintype Cp] [DecidableEq Cp] (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin S) (Hb :
    Matrix Cb Q F2)
    (τb : Cb → Q → Fin S) (l : CSSLoc Q Cp Cb S T) : Finset (Bit Q Cp T) :=
  secSpread Hp τp Hb τb l

/-- The bit-sector bits an error at a location can flip. -/
def bitSpread [Fintype Cb] [DecidableEq Cb] (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin S) (Hb :
    Matrix Cb Q F2)
    (τb : Cb → Q → Fin S) (l : CSSLoc Q Cp Cb S T) : Finset (Bit Q Cb T) :=
  secSpread Hb τb Hp τp (swapLoc l)

omit [DecidableEq Q] in
theorem filter_realize_subset [Fintype Cp] [Fintype Cb] [DecidableEq Q] [DecidableEq Cp]
    [DecidableEq Cb] (ω : Finset (CSSLoc Q Cp Cb S T))
    (e : CSSLoc Q Cp Cb S T → Pauli2) :
    univ.filter (fun l => realize ω e l ≠ 0) ⊆ ω := by
  intro l hl
  by_contra h
  exact (mem_filter.mp hl).2 (by simp [realize, h])

/-- **Every flipped phase-sector bit is in the phase spread of an erroneous location.** -/
theorem support_phase_subset [Fintype Cp] [Fintype Cb] [DecidableEq Cp] (Hp : Matrix Cp Q F2) (τp :
    Cp → Q → Fin S) (Hb : Matrix Cb Q F2)
    (τb : Cb → Q → Fin S) (g : CSSLoc Q Cp Cb S T → Pauli2) :
    F2.support (bitVec Hp τp (phaseVec Hp τp Hb τb g)) ⊆
      eventFaultPath (phaseSpread Hp τp Hb τb) (univ.filter fun l => g l ≠ 0) := by
  intro b hb
  obtain ⟨l, hl, hbl⟩ := exists_of_mem_support_bitVec_secVec hb
  refine mem_eventFaultPath.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, fun h => hl ?_⟩, hbl⟩
  simp [phaseErr, h]

/-- **Every flipped bit-sector bit is in the bit spread of an erroneous location.** -/
theorem support_bit_subset [Fintype Cp] [Fintype Cb] [DecidableEq Cb] (Hp : Matrix Cp Q F2) (τp :
    Cp → Q → Fin S) (Hb : Matrix Cb Q F2)
    (τb : Cb → Q → Fin S) (g : CSSLoc Q Cp Cb S T → Pauli2) :
    F2.support (bitVec Hb τb (bitSecVec Hp τp Hb τb g)) ⊆
      eventFaultPath (bitSpread Hp τp Hb τb) (univ.filter fun l => g l ≠ 0) := by
  intro b hb
  obtain ⟨l, hl, hbl⟩ := exists_of_mem_support_bitVec_secVec hb
  refine mem_eventFaultPath.mpr ⟨swapLoc l, mem_filter.mpr ⟨mem_univ _, fun h => hl ?_⟩, ?_⟩
  · simp [bitErr, h]
  · simpa [bitSpread] using hbl

theorem card_phaseSpread_le [Fintype Cp] [DecidableEq Cp] {Hp : Matrix Cp Q F2} {Hb : Matrix Cb Q
    F2} {r c : ℕ}
    (hcolp : ∀ q, hammingNorm (Hp.col q) ≤ c) (hrowb : ∀ j, hammingNorm (Hb.row j) ≤ r)
    (τp : Cp → Q → Fin S) (τb : Cb → Q → Fin S) (l : CSSLoc Q Cp Cb S T) :
    #(phaseSpread Hp τp Hb τb l) ≤ secM r c :=
  card_secSpread_le hcolp hrowb τp τb l

theorem card_bitSpread_le [Fintype Cb] [DecidableEq Cb] {Hp : Matrix Cp Q F2} {Hb : Matrix Cb Q F2}
    {r c : ℕ}
    (hrowp : ∀ j, hammingNorm (Hp.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Hb.col q) ≤ c)
    (τp : Cp → Q → Fin S) (τb : Cb → Q → Fin S) (l : CSSLoc Q Cp Cb S T) :
    #(bitSpread Hp τp Hb τb l) ≤ secM r c :=
  card_secSpread_le hcolb hrowp τb τp (swapLoc l)

theorem card_filter_phaseSpread_le [Fintype Cp] [Fintype Cb] [DecidableEq Cp] {Hp : Matrix Cp Q F2}
    {Hb : Matrix Cb Q F2} {r c : ℕ}
    (hrowp : ∀ j, hammingNorm (Hp.row j) ≤ r) (hcolp : ∀ q, hammingNorm (Hp.col q) ≤ c)
    (hrowb : ∀ j, hammingNorm (Hb.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Hb.col q) ≤ c)
    (τp : Cp → Q → Fin S) (τb : Cb → Q → Fin S) (b : Bit Q Cp T) :
    #(univ.filter fun l : CSSLoc Q Cp Cb S T => b ∈ phaseSpread Hp τp Hb τb l) ≤ secK r c S :=
  card_filter_mem_secSpread_le hrowp hcolp hrowb hcolb τp τb b

theorem card_filter_bitSpread_le [Fintype Cp] [Fintype Cb] [DecidableEq Cb] {Hp : Matrix Cp Q F2}
    {Hb : Matrix Cb Q F2} {r c : ℕ}
    (hrowp : ∀ j, hammingNorm (Hp.row j) ≤ r) (hcolp : ∀ q, hammingNorm (Hp.col q) ≤ c)
    (hrowb : ∀ j, hammingNorm (Hb.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Hb.col q) ≤ c)
    (τp : Cp → Q → Fin S) (τb : Cb → Q → Fin S) (b : Bit Q Cb T) :
    #(univ.filter fun l : CSSLoc Q Cp Cb S T => b ∈ bitSpread Hp τp Hb τb l) ≤ secK r c S := by
  classical
  refine (card_le_card_of_injOn (fun l : CSSLoc Q Cp Cb S T => swapLoc l)
    (t := univ.filter fun l : SecLoc Q Cb Cp S T => b ∈ secSpread Hb τb Hp τp l)
    (fun l hl => ?_) (fun l _ l' _ h => ?_)).trans
      (card_filter_mem_secSpread_le hrowb hcolb hrowp hcolp τb τp b)
  · exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hl)).2⟩)
  · simpa using congrArg swapLoc h

/-- The phase-sector logical failure of the block: the decoded `X`-basis readout of the block,
decoded with `decP` from the detectors of the `X`-type checks, has a logical error. -/
def PhaseFail [Fintype Cp] [Fintype Cb] [DecidableEq Cp] {Op : Type*} [Fintype Op] (Pp :
    DistProblem Cp Op Q) (τp : Cp → Q → Fin S)
    (Hb : Matrix Cb Q F2) (τb : Cb → Q → Fin S) (decP : Decoder (spacetime Pp T))
    (g : CSSLoc Q Cp Cb S T → Pauli2) : Prop :=
  Pp.L *ᵥ readout (phaseVec Pp.H τp Hb τb g) +
    stL Pp.L T *ᵥ decP.decode (physDet Pp.H τp (phaseVec Pp.H τp Hb τb g)) ≠ 0

/-- The bit-sector logical failure of the block: the decoded `Z`-basis readout of the block,
decoded with `decB` from the detectors of the `Z`-type checks, has a logical error. -/
def BitFail [Fintype Cp] [Fintype Cb] [DecidableEq Cb] {Ob : Type*} [Fintype Ob] (Hp : Matrix Cp Q
    F2) (τp : Cp → Q → Fin S)
    (Pb : DistProblem Cb Ob Q) (τb : Cb → Q → Fin S) (decB : Decoder (spacetime Pb T))
    (g : CSSLoc Q Cp Cb S T → Pauli2) : Prop :=
  Pb.L *ᵥ readout (bitSecVec Hp τp Pb.H τb g) +
    stL Pb.L T *ᵥ decB.decode (physDet Pb.H τb (bitSecVec Hp τp Pb.H τb g)) ≠ 0

instance [Fintype Cp] [Fintype Cb] [DecidableEq Cp] {Op : Type*} [Fintype Op]
    (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Hb : Matrix Cb Q F2) (τb : Cb → Q → Fin S)
    (decP : Decoder (spacetime Pp T)) : DecidablePred (PhaseFail Pp τp Hb τb decP) :=
  fun _ => by unfold PhaseFail; infer_instance

instance [Fintype Cp] [Fintype Cb] [DecidableEq Cb] {Ob : Type*} [Fintype Ob]
    (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q) (τb : Cb → Q → Fin S)
    (decB : Decoder (spacetime Pb T)) : DecidablePred (BitFail Hp τp Pb τb decB) :=
  fun _ => by unfold BitFail; infer_instance

open ConstantOverhead in
/-- **The phase sector of a CSS block under circuit noise, with hooks** (Gottesman
`1310.2984v3`, Sections 3–4, for the phase-flip errors). Run `T` rounds of the extraction circuit
of a CSS code (`X`-type checks of `Pp`, `Z`-type checks `Hb`, every check of weight at most `r`,
every qubit in at most `c` checks of each type, a common schedule of depth `S`) and a transversal
readout, under local stochastic circuit noise of rate `p` with arbitrary (adversarial) Pauli
faults on all locations, including the ancillas and gates of the `Z`-type checks, whose phase
errors hook onto the data. Any cluster-halving decoder of the phase spacetime problem fails with
at most the Peierls probability (degree `(r + 1) max c 2`, the phase distance `d`) at the rate
`spRate (secK r c S) (secM r c) p`. -/
theorem prob_phaseFail_le [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] {Op : Type*}
    [Fintype Op] (Pp : DistProblem Cp Op Q)
    (τp : Cp → Q → Fin S) (Hb : Matrix Cb Q F2) (τb : Cb → Q → Fin S)
    {decP : Decoder (spacetime Pp T)} (hdec : decP.IsClusterHalving) {r c d : ℕ}
    (hrowp : ∀ j, hammingNorm (Pp.H.row j) ≤ r) (hcolp : ∀ q, hammingNorm (Pp.H.col q) ≤ c)
    (hrowb : ∀ j, hammingNorm (Hb.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Hb.col q) ≤ c)
    (hd : Pp.DistGE d) (hd1 : 1 ≤ d) {w : Finset (CSSLoc Q Cp Cb S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (CSSLoc Q Cp Cb S T) → (CSSLoc Q Cp Cb S T → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hp1 : (secK r c S : ℝ) * p ≤ 1)
    (hr : peierlsRatio ((r + 1) * max c 2) (spRate (secK r c S) (secM r c) p) < 1) :
    ∑ ω, ∑ e, (if PhaseFail Pp τp Hb τb decP (realize ω e) then w ω * κ ω e else 0) ≤
      peierlsBlockFail (Fintype.card (Bit Q Cp T)) ((r + 1) * max c 2) d
        (spRate (secK r c S) (secM r c) p) := by
  classical
  exact prob_logicalFail_of_spread_le Pp τp hdec hrowp hcolp hd hd1 hw hκ0 hκ1
    (fun ω e => phaseVec Pp.H τp Hb τb (realize ω e)) (phaseSpread Pp.H τp Hb τb)
    (fun ω e => (support_phase_subset Pp.H τp Hb τb _).trans
      (biUnion_subset_biUnion_of_subset_left _ (filter_realize_subset ω e)))
    (secM_pos r c) (card_phaseSpread_le hcolp hrowb τp τb)
    (card_filter_phaseSpread_le hrowp hcolp hrowb hcolb τp τb) hp0 hp1 hr

open ConstantOverhead in
/-- **The bit sector of a CSS block under circuit noise, with hooks**: as `prob_phaseFail_le`,
for the bit flips seen by the `Z`-type checks, the bit errors of the ancillas and gates of the
`X`-type checks hooking onto the data. -/
theorem prob_bitFail_le [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] {Ob : Type*}
    [Fintype Ob] (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin S)
    (Pb : DistProblem Cb Ob Q) (τb : Cb → Q → Fin S)
    {decB : Decoder (spacetime Pb T)} (hdec : decB.IsClusterHalving) {r c d : ℕ}
    (hrowp : ∀ j, hammingNorm (Hp.row j) ≤ r) (hcolp : ∀ q, hammingNorm (Hp.col q) ≤ c)
    (hrowb : ∀ j, hammingNorm (Pb.H.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Pb.H.col q) ≤ c)
    (hd : Pb.DistGE d) (hd1 : 1 ≤ d) {w : Finset (CSSLoc Q Cp Cb S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (CSSLoc Q Cp Cb S T) → (CSSLoc Q Cp Cb S T → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hp1 : (secK r c S : ℝ) * p ≤ 1)
    (hr : peierlsRatio ((r + 1) * max c 2) (spRate (secK r c S) (secM r c) p) < 1) :
    ∑ ω, ∑ e, (if BitFail Hp τp Pb τb decB (realize ω e) then w ω * κ ω e else 0) ≤
      peierlsBlockFail (Fintype.card (Bit Q Cb T)) ((r + 1) * max c 2) d
        (spRate (secK r c S) (secM r c) p) := by
  classical
  exact prob_logicalFail_of_spread_le Pb τb hdec hrowb hcolb hd hd1 hw hκ0 hκ1
    (fun ω e => bitSecVec Hp τp Pb.H τb (realize ω e)) (bitSpread Hp τp Pb.H τb)
    (fun ω e => (support_bit_subset Hp τp Pb.H τb _).trans
      (biUnion_subset_biUnion_of_subset_left _ (filter_realize_subset ω e)))
    (secM_pos r c) (card_bitSpread_le hrowp hcolb τp τb)
    (card_filter_bitSpread_le hrowp hcolp hrowb hcolb τp τb) hp0 hp1 hr

theorem ite_or_le {P₁ P₂ : Prop} [Decidable P₁] [Decidable P₂] {a : ℝ} (ha : 0 ≤ a) :
    (if P₁ ∨ P₂ then a else 0) ≤ (if P₁ then a else 0) + (if P₂ then a else 0) := by
  by_cases h₁ : P₁ <;> by_cases h₂ : P₂ <;> simp [h₁, h₂, ha]

open ConstantOverhead in
/-- **Both sectors of a CSS block under circuit noise** (Gottesman `1310.2984v3`, Sections 3–4,
both error types): the block fails in either sector with at most the sum of the Peierls bounds of
the two sectors. Every fault is an arbitrary two-qubit Pauli error at its location; a `Y` error
counts in both sectors, and the hooks of each extraction circuit spread onto the data seen by
the other. -/
theorem prob_cssFail_le [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] {Op Ob : Type*}
    [Fintype Op] [Fintype Ob] (Pp : DistProblem Cp Op Q)
    (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q) (τb : Cb → Q → Fin S)
    {decP : Decoder (spacetime Pp T)} (hdecP : decP.IsClusterHalving)
    {decB : Decoder (spacetime Pb T)} (hdecB : decB.IsClusterHalving) {r c d : ℕ}
    (hrowp : ∀ j, hammingNorm (Pp.H.row j) ≤ r) (hcolp : ∀ q, hammingNorm (Pp.H.col q) ≤ c)
    (hrowb : ∀ j, hammingNorm (Pb.H.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Pb.H.col q) ≤ c)
    (hdp : Pp.DistGE d) (hdb : Pb.DistGE d) (hd1 : 1 ≤ d)
    {w : Finset (CSSLoc Q Cp Cb S T) → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (CSSLoc Q Cp Cb S T) → (CSSLoc Q Cp Cb S T → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hp1 : (secK r c S : ℝ) * p ≤ 1)
    (hr : peierlsRatio ((r + 1) * max c 2) (spRate (secK r c S) (secM r c) p) < 1) :
    ∑ ω, ∑ e, (if PhaseFail Pp τp Pb.H τb decP (realize ω e) ∨
        BitFail Pp.H τp Pb τb decB (realize ω e) then w ω * κ ω e else 0) ≤
      peierlsBlockFail (Fintype.card (Bit Q Cp T)) ((r + 1) * max c 2) d
          (spRate (secK r c S) (secM r c) p) +
        peierlsBlockFail (Fintype.card (Bit Q Cb T)) ((r + 1) * max c 2) d
          (spRate (secK r c S) (secM r c) p) := by
  classical
  refine le_trans ?_ (add_le_add
    (prob_phaseFail_le Pp τp Pb.H τb hdecP hrowp hcolp hrowb hcolb hdp hd1 hw hκ0 hκ1 hp0 hp1 hr)
    (prob_bitFail_le Pp.H τp Pb τb hdecB hrowp hcolp hrowb hcolb hdb hd1 hw hκ0 hκ1 hp0 hp1 hr))
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun e _ => ite_or_le (mul_nonneg (hw.nonneg ω) (hκ0 ω e))

end CSS

/-! ## Part 4: the two sectors as one decoding problem, and the constant-overhead theorem -/

section DirectSum

variable {C₁ O₁ ι₁ C₂ O₂ ι₂ : Type*} [Fintype C₁] [Fintype O₁] [Fintype ι₁] [Fintype C₂]
  [Fintype O₂] [Fintype ι₂]

/-- The direct sum of two binary distance problems: the checks, observables and bits of both, the
checks of each acting on its own bits. -/
def dsum (P₁ : DistProblem C₁ O₁ ι₁) (P₂ : DistProblem C₂ O₂ ι₂) :
    DistProblem (C₁ ⊕ C₂) (O₁ ⊕ O₂) (ι₁ ⊕ ι₂) :=
  ⟨Matrix.fromBlocks P₁.H 0 0 P₂.H, Matrix.fromBlocks P₁.L 0 0 P₂.L⟩

theorem dsum_H_mulVec (P₁ : DistProblem C₁ O₁ ι₁) (P₂ : DistProblem C₂ O₂ ι₂)
    (f : ι₁ ⊕ ι₂ → F2) :
    (dsum P₁ P₂).H *ᵥ f = Sum.elim (P₁.H *ᵥ (f ∘ Sum.inl)) (P₂.H *ᵥ (f ∘ Sum.inr)) := by
  simp [dsum, Matrix.fromBlocks_mulVec]

theorem dsum_L_mulVec (P₁ : DistProblem C₁ O₁ ι₁) (P₂ : DistProblem C₂ O₂ ι₂)
    (f : ι₁ ⊕ ι₂ → F2) :
    (dsum P₁ P₂).L *ᵥ f = Sum.elim (P₁.L *ᵥ (f ∘ Sum.inl)) (P₂.L *ᵥ (f ∘ Sum.inr)) := by
  simp [dsum, Matrix.fromBlocks_mulVec]

omit [Fintype C₁] [Fintype O₁] [Fintype C₂] [Fintype O₂] in
theorem hammingNorm_sum_elim (f : ι₁ → F2) (g : ι₂ → F2) :
    hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

omit [Fintype C₁] [Fintype O₁] [Fintype C₂] [Fintype O₂] in
theorem hammingNorm_comp_inl_le (f : ι₁ ⊕ ι₂ → F2) :
    hammingNorm (f ∘ Sum.inl) ≤ hammingNorm f := by
  conv_rhs => rw [← Sum.elim_comp_inl_inr f]
  rw [hammingNorm_sum_elim]
  exact Nat.le_add_right _ _

omit [Fintype C₁] [Fintype O₁] [Fintype C₂] [Fintype O₂] in
theorem hammingNorm_comp_inr_le (f : ι₁ ⊕ ι₂ → F2) :
    hammingNorm (f ∘ Sum.inr) ≤ hammingNorm f := by
  conv_rhs => rw [← Sum.elim_comp_inl_inr f]
  rw [hammingNorm_sum_elim]
  exact Nat.le_add_left _ _

theorem dsum_row_le {P₁ : DistProblem C₁ O₁ ι₁} {P₂ : DistProblem C₂ O₂ ι₂} {r : ℕ}
    (h₁ : ∀ j, hammingNorm (P₁.H.row j) ≤ r) (h₂ : ∀ j, hammingNorm (P₂.H.row j) ≤ r) :
    ∀ j, hammingNorm ((dsum P₁ P₂).H.row j) ≤ r := by
  rintro (j | j)
  · have : (dsum P₁ P₂).H.row (Sum.inl j) = Sum.elim (P₁.H.row j) (0 : ι₂ → F2) := by
      funext x
      rcases x with x | x <;> rfl
    rw [this, hammingNorm_sum_elim, hammingNorm_zero, add_zero]
    exact h₁ j
  · have : (dsum P₁ P₂).H.row (Sum.inr j) = Sum.elim (0 : ι₁ → F2) (P₂.H.row j) := by
      funext x
      rcases x with x | x <;> rfl
    rw [this, hammingNorm_sum_elim, hammingNorm_zero, zero_add]
    exact h₂ j

theorem dsum_col_le {P₁ : DistProblem C₁ O₁ ι₁} {P₂ : DistProblem C₂ O₂ ι₂} {c : ℕ}
    (h₁ : ∀ q, hammingNorm (P₁.H.col q) ≤ c) (h₂ : ∀ q, hammingNorm (P₂.H.col q) ≤ c) :
    ∀ q, hammingNorm ((dsum P₁ P₂).H.col q) ≤ c := by
  rintro (q | q)
  · have : (dsum P₁ P₂).H.col (Sum.inl q) = Sum.elim (P₁.H.col q) (0 : C₂ → F2) := by
      funext x
      rcases x with x | x <;> rfl
    rw [this, hammingNorm_sum_elim, hammingNorm_zero, add_zero]
    exact h₁ q
  · have : (dsum P₁ P₂).H.col (Sum.inr q) = Sum.elim (0 : C₁ → F2) (P₂.H.col q) := by
      funext x
      rcases x with x | x <;> rfl
    rw [this, hammingNorm_sum_elim, hammingNorm_zero, zero_add]
    exact h₂ q

/-- The direct sum has the smaller of the two distances. -/
theorem distGE_dsum {P₁ : DistProblem C₁ O₁ ι₁} {P₂ : DistProblem C₂ O₂ ι₂} {d : ℕ}
    (h₁ : P₁.DistGE d) (h₂ : P₂.DistGE d) : (dsum P₁ P₂).DistGE d := by
  rintro f ⟨hH, hL⟩
  rw [dsum_H_mulVec] at hH
  rw [dsum_L_mulVec] at hL
  have hH₁ : P₁.H *ᵥ (f ∘ Sum.inl) = 0 := funext fun j => congrFun hH (Sum.inl j)
  have hH₂ : P₂.H *ᵥ (f ∘ Sum.inr) = 0 := funext fun j => congrFun hH (Sum.inr j)
  by_cases hL₁ : P₁.L *ᵥ (f ∘ Sum.inl) = 0
  · have hL₂ : P₂.L *ᵥ (f ∘ Sum.inr) ≠ 0 := by
      intro h
      exact hL (funext fun o => by rcases o with o | o <;> simp [hL₁, h])
    exact (h₂ _ ⟨hH₂, hL₂⟩).trans (hammingNorm_comp_inr_le f)
  · exact (h₁ _ ⟨hH₁, hL₁⟩).trans (hammingNorm_comp_inl_le f)

end DirectSum

section Stages

/-- The locations of stage `k` spreading onto the bit `b` of stage `k`: at most as many as in one
stage. -/
theorem card_filter_sigma_map_le {L ι : Type*} [Fintype L] [DecidableEq ι] {N : ℕ} (sp : L → Finset
    ι)
    (b : Σ _ : Fin N, ι) :
    #(univ.filter fun l : Σ _ : Fin N, L => b ∈ (sp l.2).map (Function.Embedding.sigmaMk l.1)) ≤
      #(univ.filter fun l => b.2 ∈ sp l) := by
  classical
  obtain ⟨k, b⟩ := b
  have hmem : ∀ l : Σ _ : Fin N, L,
      (⟨k, b⟩ : Σ _ : Fin N, ι) ∈ (sp l.2).map (Function.Embedding.sigmaMk l.1) →
        l.1 = k ∧ b ∈ sp l.2 := by
    rintro ⟨k', l⟩ h
    obtain ⟨a, ha, hak⟩ := mem_map.mp h
    rw [Function.Embedding.sigmaMk, Function.Embedding.coeFn_mk, Sigma.mk.inj_iff] at hak
    obtain ⟨rfl, hab⟩ := hak
    exact ⟨rfl, eq_of_heq hab ▸ ha⟩
  refine card_le_card_of_injOn (fun l : Σ _ : Fin N, L => l.2) ?_ ?_
  · intro l hl
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (hmem l (mem_filter.mp hl).2).2⟩)
  · intro l hl l' hl' hll
    have h1 := (hmem l (mem_filter.mp hl).2).1
    have h2 := (hmem l' (mem_filter.mp hl').2).1
    exact Sigma.ext (h1.trans h2.symm) (heq_of_eq hll)

variable {Q Cp Cb : Type*} [Fintype Q] [DecidableEq Q] [Fintype Cp] [DecidableEq Cp]
  [Fintype Cb] [DecidableEq Cb] {S T N : ℕ}

/-- Decidable equality of the bits of both sectors (stated in steps, as for `SecLoc`). -/
instance instDecidableEqBitSum {C C' : Type*} [DecidableEq C] [DecidableEq C'] :
    DecidableEq (Bit Q C T ⊕ Bit Q C' T) :=
  have : DecidableEq (Bit Q C T) := inferInstance
  have : DecidableEq (Bit Q C' T) := inferInstance
  inferInstance

/-- The bits of both sectors flipped by the realized errors `g` of one block-round. -/
def cssBits (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin S) (Hb : Matrix Cb Q F2)
    (τb : Cb → Q → Fin S) (g : CSSLoc Q Cp Cb S T → Pauli2) : Finset (Bit Q Cp T ⊕ Bit Q Cb T) :=
  (F2.support (bitVec Hp τp (phaseVec Hp τp Hb τb g))).disjSum
    (F2.support (bitVec Hb τb (bitSecVec Hp τp Hb τb g)))

/-- The bits of both sectors an error at a location can flip. -/
def cssSpread (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin S) (Hb : Matrix Cb Q F2)
    (τb : Cb → Q → Fin S) (l : CSSLoc Q Cp Cb S T) : Finset (Bit Q Cp T ⊕ Bit Q Cb T) :=
  (phaseSpread Hp τp Hb τb l).disjSum (bitSpread Hp τp Hb τb l)

/-- The errors of stage `k` realized on the fault path `ω` of all stages. -/
def stageReal (ω : Finset (Σ _ : Fin N, CSSLoc Q Cp Cb S T))
    (e : (Σ _ : Fin N, CSSLoc Q Cp Cb S T) → Pauli2) (k : Fin N) :
    CSSLoc Q Cp Cb S T → Pauli2 :=
  fun l => if (⟨k, l⟩ : Σ _ : Fin N, CSSLoc Q Cp Cb S T) ∈ ω then e ⟨k, l⟩ else 0

/-- **The bits flipped in all stages** (block-rounds) of the computation, in both sectors. -/
def cssStageBits (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin S) (Hb : Matrix Cb Q F2)
    (τb : Cb → Q → Fin S) (ω : Finset (Σ _ : Fin N, CSSLoc Q Cp Cb S T))
    (e : (Σ _ : Fin N, CSSLoc Q Cp Cb S T) → Pauli2) :
    Finset (Σ _ : Fin N, Bit Q Cp T ⊕ Bit Q Cb T) :=
  univ.sigma fun k => cssBits Hp τp Hb τb (stageReal ω e k)

/-- The spread of a location of stage `k`: the bits of stage `k` it can flip. -/
def cssStageSpread (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin S) (Hb : Matrix Cb Q F2)
    (τb : Cb → Q → Fin S) (l : Σ _ : Fin N, CSSLoc Q Cp Cb S T) :
    Finset (Σ _ : Fin N, Bit Q Cp T ⊕ Bit Q Cb T) :=
  (cssSpread Hp τp Hb τb l.2).map (Function.Embedding.sigmaMk l.1)

theorem cssBits_subset (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin S) (Hb : Matrix Cb Q F2)
    (τb : Cb → Q → Fin S) (g : CSSLoc Q Cp Cb S T → Pauli2) :
    cssBits Hp τp Hb τb g ⊆
      eventFaultPath (cssSpread Hp τp Hb τb) (univ.filter fun l => g l ≠ 0) := by
  rintro (b | b) hb
  · have hb' := support_phase_subset Hp τp Hb τb g (inl_mem_disjSum.mp hb)
    obtain ⟨l, hl, hbl⟩ := mem_eventFaultPath.mp hb'
    exact mem_eventFaultPath.mpr ⟨l, hl, inl_mem_disjSum.mpr hbl⟩
  · have hb' := support_bit_subset Hp τp Hb τb g (inr_mem_disjSum.mp hb)
    obtain ⟨l, hl, hbl⟩ := mem_eventFaultPath.mp hb'
    exact mem_eventFaultPath.mpr ⟨l, hl, inr_mem_disjSum.mpr hbl⟩

theorem cssStageBits_subset (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin S) (Hb : Matrix Cb Q F2)
    (τb : Cb → Q → Fin S) (ω : Finset (Σ _ : Fin N, CSSLoc Q Cp Cb S T))
    (e : (Σ _ : Fin N, CSSLoc Q Cp Cb S T) → Pauli2) :
    cssStageBits Hp τp Hb τb ω e ⊆ eventFaultPath (cssStageSpread Hp τp Hb τb) ω := by
  rintro ⟨k, b⟩ hb
  have hb' : b ∈ cssBits Hp τp Hb τb (stageReal ω e k) := by simpa [cssStageBits] using hb
  obtain ⟨l, hl, hbl⟩ := mem_eventFaultPath.mp (cssBits_subset Hp τp Hb τb _ hb')
  have hlω : (⟨k, l⟩ : Σ _ : Fin N, CSSLoc Q Cp Cb S T) ∈ ω := by
    by_contra h
    exact (mem_filter.mp hl).2 (by simp [stageReal, h])
  exact mem_eventFaultPath.mpr ⟨⟨k, l⟩, hlω, mem_map.mpr ⟨b, hbl, rfl⟩⟩

theorem card_cssStageSpread_le {Hp : Matrix Cp Q F2} {Hb : Matrix Cb Q F2} {r c : ℕ}
    (hrowp : ∀ j, hammingNorm (Hp.row j) ≤ r) (hcolp : ∀ q, hammingNorm (Hp.col q) ≤ c)
    (hrowb : ∀ j, hammingNorm (Hb.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Hb.col q) ≤ c)
    (τp : Cp → Q → Fin S) (τb : Cb → Q → Fin S) (l : Σ _ : Fin N, CSSLoc Q Cp Cb S T) :
    #(cssStageSpread Hp τp Hb τb l) ≤ 2 * secM r c := by
  rw [cssStageSpread, card_map, cssSpread, card_disjSum, two_mul]
  exact Nat.add_le_add (card_phaseSpread_le hcolp hrowb τp τb l.2)
    (card_bitSpread_le hrowp hcolb τp τb l.2)

theorem card_filter_cssStageSpread_le {Hp : Matrix Cp Q F2} {Hb : Matrix Cb Q F2} {r c : ℕ}
    (hrowp : ∀ j, hammingNorm (Hp.row j) ≤ r) (hcolp : ∀ q, hammingNorm (Hp.col q) ≤ c)
    (hrowb : ∀ j, hammingNorm (Hb.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Hb.col q) ≤ c)
    (τp : Cp → Q → Fin S) (τb : Cb → Q → Fin S) (b : Σ _ : Fin N, Bit Q Cp T ⊕ Bit Q Cb T) :
    #(univ.filter fun l : Σ _ : Fin N, CSSLoc Q Cp Cb S T => b ∈ cssStageSpread Hp τp Hb τb l) ≤
      secK r c S := by
  refine (card_filter_sigma_map_le (cssSpread Hp τp Hb τb) b).trans ?_
  rcases b with ⟨k, b | b⟩
  · simp only [cssSpread, inl_mem_disjSum]
    exact card_filter_phaseSpread_le hrowp hcolp hrowb hcolb τp τb b
  · simp only [cssSpread, inr_mem_disjSum]
    exact card_filter_bitSpread_le hrowp hcolp hrowb hcolb τp τb b

/-- **Circuit noise on all stages gives local stochastic bit flips in both sectors** at the rate
`spRate (secK r c S) (2 secM r c) p`, hooks included. -/
theorem isLocalStochastic_cssStageBits {Hp : Matrix Cp Q F2} {Hb : Matrix Cb Q F2} {r c : ℕ}
    (hrowp : ∀ j, hammingNorm (Hp.row j) ≤ r) (hcolp : ∀ q, hammingNorm (Hp.col q) ≤ c)
    (hrowb : ∀ j, hammingNorm (Hb.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Hb.col q) ≤ c)
    (τp : Cp → Q → Fin S) (τb : Cb → Q → Fin S)
    {w : Finset (Σ _ : Fin N, CSSLoc Q Cp Cb S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (Σ _ : Fin N, CSSLoc Q Cp Cb S T) →
      ((Σ _ : Fin N, CSSLoc Q Cp Cb S T) → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hp1 : (secK r c S : ℝ) * p ≤ 1) :
    IsLocalStochastic (inducedWeight w κ (cssStageBits Hp τp Hb τb))
      fun _ => spRate (secK r c S) (2 * secM r c) p :=
  isLocalStochastic_inducedWeight hw hκ0 hκ1 (cssStageSpread Hp τp Hb τb)
    (cssStageBits_subset Hp τp Hb τb) (by have := secM_pos r c; omega)
    (card_cssStageSpread_le hrowp hcolp hrowb hcolb τp τb) (mul_nonneg (Nat.cast_nonneg _) hp0)
    (fun b => by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_filter_cssStageSpread_le hrowp hcolp hrowb hcolb τp τb b) hp0)
    (spRate_nonneg _ _ hp0) (spRate_le_one _ _ hp0 hp1)
    (spRate_pow _ (by have := secM_pos r c; omega) hp0).ge

end Stages

section Family

open ConstantOverhead

/-- **A constant-rate CSS LDPC family**: for every `m`, a CSS code on the qubits `Q m`, with the
`X`-type checks `Cp m` (the phase-flip problem `Pp m`) and the `Z`-type checks `Cb m` (the
bit-flip problem `Pb m`), all of weight at most `r`, every qubit in at most `c` checks of each
type, at most `C_c n` checks of each type, distance at least `d m` in both sectors (growing
faster than `log n`), rate at least `R`, unbounded `k`, and block lengths growing by at most a
factor `γ`. -/
structure CSSLDPCFamily where
  /-- The data qubits of block `m`. -/
  Q : ℕ → Type
  /-- The `X`-type checks (they detect phase flips). -/
  Cp : ℕ → Type
  /-- The `Z`-type checks (they detect bit flips). -/
  Cb : ℕ → Type
  /-- The logical observables of the phase sector. -/
  Op : ℕ → Type
  /-- The logical observables of the bit sector. -/
  Ob : ℕ → Type
  [instFintypeQ : ∀ m, Fintype (Q m)]
  [instDecEqQ : ∀ m, DecidableEq (Q m)]
  [instFintypeCp : ∀ m, Fintype (Cp m)]
  [instDecEqCp : ∀ m, DecidableEq (Cp m)]
  [instFintypeCb : ∀ m, Fintype (Cb m)]
  [instDecEqCb : ∀ m, DecidableEq (Cb m)]
  [instFintypeOp : ∀ m, Fintype (Op m)]
  [instFintypeOb : ∀ m, Fintype (Ob m)]
  /-- The phase-flip problem: the `X`-type checks and the logical `X` observables. -/
  Pp : ∀ m, DistProblem (Cp m) (Op m) (Q m)
  /-- The bit-flip problem: the `Z`-type checks and the logical `Z` observables. -/
  Pb : ∀ m, DistProblem (Cb m) (Ob m) (Q m)
  /-- Physical qubits per block. -/
  n : ℕ → ℕ
  /-- Logical qubits per block. -/
  k : ℕ → ℕ
  /-- A lower bound on the distance of both sectors. -/
  d : ℕ → ℕ
  /-- The check weight bound. -/
  r : ℕ
  /-- The qubit degree bound in each sector. -/
  c : ℕ
  hrowp : ∀ m j, hammingNorm ((Pp m).H.row j) ≤ r
  hcolp : ∀ m q, hammingNorm ((Pp m).H.col q) ≤ c
  hrowb : ∀ m j, hammingNorm ((Pb m).H.row j) ≤ r
  hcolb : ∀ m q, hammingNorm ((Pb m).H.col q) ≤ c
  /-- At most `C_c n` checks of each type. -/
  C_c : ℝ
  hC_c : 0 ≤ C_c
  card_Q : ∀ m, Fintype.card (Q m) ≤ n m
  card_Cp : ∀ m, (Fintype.card (Cp m) : ℝ) ≤ C_c * n m
  card_Cb : ∀ m, (Fintype.card (Cb m) : ℝ) ≤ C_c * n m
  distp : ∀ m, (Pp m).DistGE (d m)
  distb : ∀ m, (Pb m).DistGE (d m)
  hd_pos : ∀ m, 1 ≤ d m
  /-- The rate. -/
  R : ℝ
  hR_pos : 0 < R
  hk_pos : ∀ m, 0 < k m
  hk_le_n : ∀ m, k m ≤ n m
  rate_ge : ∀ m, R * (n m : ℝ) ≤ (k m : ℝ)
  d_growth : Filter.Tendsto (fun m : ℕ => (d m : ℝ) / Real.log ((n m : ℝ) + 2))
    Filter.atTop Filter.atTop
  k_tendsto : Filter.Tendsto k Filter.atTop Filter.atTop
  /-- The jump ratio of the block lengths. -/
  γ : ℝ
  hγ_ge : 1 ≤ γ
  jump_le : ∀ m, (n (m + 1) : ℝ) ≤ γ * (n m : ℝ)

attribute [instance] CSSLDPCFamily.instFintypeQ CSSLDPCFamily.instDecEqQ
  CSSLDPCFamily.instFintypeCp CSSLDPCFamily.instDecEqCp CSSLDPCFamily.instFintypeCb
  CSSLDPCFamily.instDecEqCb CSSLDPCFamily.instFintypeOp CSSLDPCFamily.instFintypeOb

namespace CSSLDPCFamily

variable (F : CSSLDPCFamily)

/-- The degree bound `(r + 1) max c 2` of the spacetime problems of both sectors. -/
def cssΔ : ℕ := (F.r + 1) * max F.c 2

theorem cssΔ_pos : 1 ≤ F.cssΔ :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by have := le_max_right F.c 2; omega))

/-- **The CSS spacetime family**: `T` noisy rounds of extraction of both sectors and a readout,
as one decoding problem per block (the direct sum of the phase and bit spacetime problems). Its
rate and distance are those of `F`. -/
noncomputable def spacetimeFamily (T : ℕ) : GoodLDPCFamily where
  Con m := (F.Cp m × Fin (T + 1)) ⊕ (F.Cb m × Fin (T + 1))
  Obs m := F.Op m ⊕ F.Ob m
  ι m := Bit (F.Q m) (F.Cp m) T ⊕ Bit (F.Q m) (F.Cb m) T
  instFintypeCon _ := inferInstance
  instFintypeObs _ := inferInstance
  instFintypeIota _ := inferInstance
  instDecEqIota _ := inferInstance
  problem m := dsum (spacetime (F.Pp m) T) (spacetime (F.Pb m) T)
  n := F.n
  k := F.k
  d := F.d
  r := F.r + 2
  c := max F.c 2
  hrow m := dsum_row_le (hammingNorm_stH_row_le (F.hrowp m) T)
    (hammingNorm_stH_row_le (F.hrowb m) T)
  hcol m := dsum_col_le (hammingNorm_stH_col_le (F.hcolp m) T)
    (hammingNorm_stH_col_le (F.hcolb m) T)
  Δ := F.cssΔ
  hΔ_pos := F.cssΔ_pos
  hrc_le := le_of_eq (by rw [cssΔ, show F.r + 2 - 1 = F.r + 1 by omega])
  C_v := 2 * (T + 1) * (1 + F.C_c)
  hCv_pos := by have := F.hC_c; positivity
  card_le m := by
    rw [Fintype.card_sum, card_bit, card_bit]
    push_cast
    have hQ : (Fintype.card (F.Q m) : ℝ) ≤ F.n m := by exact_mod_cast F.card_Q m
    have hp := F.card_Cp m
    have hb := F.card_Cb m
    have hT : (T : ℝ) ≤ T + 1 := by linarith
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ Fintype.card (F.Cp m) := Nat.cast_nonneg _
    have hc1 : (0 : ℝ) ≤ Fintype.card (F.Cb m) := Nat.cast_nonneg _
    have hn0 : (0 : ℝ) ≤ F.n m := Nat.cast_nonneg _
    have := F.hC_c
    nlinarith
  dist_ge m := distGE_dsum (distGE_spacetime (F.distp m) T) (distGE_spacetime (F.distb m) T)
  hd_pos := F.hd_pos
  R := F.R
  hR_pos := F.hR_pos
  hk_pos := F.hk_pos
  hk_le_n := F.hk_le_n
  rate_ge := F.rate_ge
  d_growth := F.d_growth
  k_tendsto := F.k_tendsto
  γ := F.γ
  hγ_ge := F.hγ_ge
  jump_le := F.jump_le

/-- **The circuit-level threshold with both sectors and the hooks**,
`p_th(Δ') ^ (2 secM r c) / secK r c S` with `Δ' = (r + 1) max c 2` and `p_th(Δ) = (2 e Δ)⁻²`. -/
noncomputable def cssThreshold (S : ℕ) : ℝ :=
  peierlsThreshold F.cssΔ ^ (2 * secM F.r F.c) / secK F.r F.c S

theorem cssThreshold_pos (S : ℕ) : 0 < F.cssThreshold S := by
  unfold cssThreshold
  have := peierlsThreshold_pos F.cssΔ_pos
  have := secK_pos F.r F.c S
  positivity

/-- Below the threshold the rate of the bits of both sectors is below the Peierls threshold, and
the rate of faults on any one bit is at most one. -/
theorem spRate_lt_of_lt_cssThreshold {S : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp : p < F.cssThreshold S) :
    spRate (secK F.r F.c S) (2 * secM F.r F.c) p < peierlsThreshold F.cssΔ ∧
      (secK F.r F.c S : ℝ) * p ≤ 1 := by
  have hpth := peierlsThreshold_pos F.cssΔ_pos
  have hK : (0 : ℝ) < secK F.r F.c S := by exact_mod_cast secK_pos F.r F.c S
  have hm : 0 < 2 * secM F.r F.c := by have := secM_pos F.r F.c; omega
  have hpth1 : peierlsThreshold F.cssΔ ≤ 1 := by
    unfold peierlsThreshold
    have hΔ : (1 : ℝ) ≤ F.cssΔ := by exact_mod_cast F.cssΔ_pos
    have he : (2 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (1 : ℝ) ≤ (2 * Real.exp 1 * F.cssΔ) ^ 2 := by
      have : (1 : ℝ) ≤ 2 * Real.exp 1 * F.cssΔ := by nlinarith
      nlinarith
    exact inv_le_one_of_one_le₀ h1
  have hpow1 : peierlsThreshold F.cssΔ ^ (2 * secM F.r F.c) ≤ 1 := pow_le_one₀ hpth.le hpth1
  have hKp : (secK F.r F.c S : ℝ) * p < peierlsThreshold F.cssΔ ^ (2 * secM F.r F.c) := by
    unfold cssThreshold at hp
    rwa [lt_div_iff₀ hK, mul_comm] at hp
  refine ⟨?_, hKp.le.trans hpow1⟩
  unfold spRate
  calc ((secK F.r F.c S : ℝ) * p) ^ ((1 : ℝ) / ((2 * secM F.r F.c : ℕ) : ℝ))
      < (peierlsThreshold F.cssΔ ^ (2 * secM F.r F.c)) ^
          ((1 : ℝ) / ((2 * secM F.r F.c : ℕ) : ℝ)) :=
        Real.rpow_lt_rpow (mul_nonneg hK.le hp0) hKp (by positivity)
    _ = peierlsThreshold F.cssΔ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpth.le]
        have hm' : ((2 * secM F.r F.c : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        rw [mul_one_div_cancel hm', Real.rpow_one]

/-- The threshold is positive: the theorem below is not vacuous. -/
theorem exists_pos_lt_cssThreshold (S : ℕ) : ∃ p : ℝ, 0 < p ∧ p < F.cssThreshold S :=
  ⟨F.cssThreshold S / 2, by have := F.cssThreshold_pos S; positivity,
    by have := F.cssThreshold_pos S; linarith⟩

variable {F}

/-- **Gottesman's constant-overhead theorem with both sectors and hook errors** (Gottesman
`1310.2984v3`, Main Theorem, Sections 3–5, with the bounded-depth extraction circuits of both
types of checks of a CSS LDPC code). Let `F` be a constant-rate CSS LDPC family of
super-logarithmic distance; every block-round is `T` noisy rounds of extraction of the `X`-type
and the `Z`-type checks on a common schedule of depth `S` and a transversal readout. Below the
threshold `F.cssThreshold S > 0`, for every polynomial depth `D ≤ A W ^ β` and every target
`ε > 0`, all sufficiently wide circuits have a block size `m` with spatial overhead at most
`2 κ / R` such that every `(B × D)`-stage protocol that is exact when every block-round avoids
the bad clusters (of either sector) is within total variation `ε` of ideal under **circuit
noise**: local stochastic faults of rate `p` on all locations of all extraction circuits (data,
ancillas of both types, the gates and the readout), each faulty location doing an arbitrary
(adversarially chosen) Pauli error on its qubits, whose phase and bit components propagate
through both circuits, hooks included. -/
theorem css_constant_overhead_threshold (T S : ℕ) {κ : ℕ} {p A β ε : ℝ} (hp0 : 0 ≤ p)
    (hp : p < F.cssThreshold S) (hA : 0 ≤ A) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧ ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m : ℕ, F.k m ≤ W ∧
        ((F.spacetimeFamily T).physQubits κ m W : ℝ) ≤ (2 * (κ : ℝ) / F.R) * (W : ℝ) ∧
        (F.spacetimeFamily T).totalFail m W D (spRate (secK F.r F.c S) (2 * secM F.r F.c) p) ≤
          ε ∧
        ∀ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S) {Out : Type} [Fintype Out]
          (runComposed : Finset (Σ _ : Fin ((F.spacetimeFamily T).numBlocks m W * D),
            Bit (F.Q m) (F.Cp m) T ⊕ Bit (F.Q m) (F.Cb m) T) → ComposableFT.OptionOutLaw Out)
          (ideal : Out → ℝ),
          (∀ E, (∀ k : Fin ((F.spacetimeFamily T).numBlocks m W * D),
              ((F.spacetimeFamily T).blockBad m).Avoiding (ComposableFT.restrictStage k E)) →
            runComposed E = ComposableFT.liftIdeal ideal) →
          (∀ E, IsProbDist (runComposed E)) → IsProbDist ideal →
          ∀ {w : Finset (Σ _ : Fin ((F.spacetimeFamily T).numBlocks m W * D),
              CSSLoc (F.Q m) (F.Cp m) (F.Cb m) S T) → ℝ},
            IsLocalStochastic w (fun _ => p) →
          ∀ {κ' : Finset (Σ _ : Fin ((F.spacetimeFamily T).numBlocks m W * D),
              CSSLoc (F.Q m) (F.Cp m) (F.Cb m) S T) →
              ((Σ _ : Fin ((F.spacetimeFamily T).numBlocks m W * D),
                CSSLoc (F.Q m) (F.Cp m) (F.Cb m) S T) → Pauli2) → ℝ},
            (∀ ω x, 0 ≤ κ' ω x) → (∀ ω, ∑ x, κ' ω x = 1) →
            ComposableFT.tvDist
              (ComposableFT.mixedLaw
                (inducedWeight w κ' (cssStageBits (F.Pp m).H τp (F.Pb m).H τb)) runComposed)
              (ComposableFT.liftIdeal ideal) ≤ ε := by
  obtain ⟨hlt, hK1⟩ := F.spRate_lt_of_lt_cssThreshold hp0 hp
  have hq0 := spRate_nonneg (secK F.r F.c S) (2 * secM F.r F.c) hp0
  obtain ⟨W₀, hW₀, hmain⟩ := gottesman_constant_overhead_threshold
    (F.spacetimeFamily T) (κ := κ) hq0 hlt hA hβ hε
  refine ⟨W₀, hW₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hfail, hphys, -⟩ := hmain W D hW hD
  refine ⟨m, hk, hphys, hfail, fun τp τb Out _ run ideal hstages hrun hideal w hw κ' hκ0 hκ1 => ?_⟩
  have hLS := isLocalStochastic_cssStageBits (N := (F.spacetimeFamily T).numBlocks m W * D)
    (F.hrowp m) (F.hcolp m) (F.hrowb m) (F.hcolb m) τp τb hw hκ0 hκ1 hp0 hK1
  exact ((F.spacetimeFamily T).multiBlock_faultTolerant_tv_le m W D hstages hrun hideal
    hLS hq0 hlt).2.trans hfail

end CSSLDPCFamily

end Family

end ConstantOverheadCSS

/-! ## Part 5: the Tillich–Zémor hypergraph-product instance -/

namespace ConstantOverhead.ClassicalExpanderFamily

open ConstantOverheadCSS

variable (E : ClassicalExpanderFamily)

/-- **The hypergraph-product CSS family** of a classical expander family: the `X`-type checks
`hgpHX` (phase sector) and the `Z`-type checks `hgpHZ` (bit sector) of
`CSSCode.hgp (E.H m) (E.H m)` on the same qubits, with the parameters of
`ClassicalExpanderFamily.toGoodLDPCFamilyX` and `toGoodLDPCFamilyZ`. -/
noncomputable def toCSSLDPCFamily : CSSLDPCFamily where
  Q m := E.HGPQubit m
  Cp m := Fin (E.M m) × Fin (E.N m)
  Cb m := Fin (E.N m) × Fin (E.M m)
  Op m := Fin (Module.finrank F2 (E.hgpCode m).C_Z.dual)
  Ob m := Fin (Module.finrank F2 (E.hgpCode m).C_X.dual)
  Pp m := (E.hgpCode m).zDistProblem (hgpHX (E.H m) (E.H m))
  Pb m := (E.hgpCode m).xDistProblem (hgpHZ (E.H m) (E.H m))
  n := E.hgpN
  k m := (E.hgpCode m).toStabCode.numLogical
  d := E.D
  r := E.r₀ + E.c₀
  c := max E.c₀ E.r₀
  hrowp := E.toGoodLDPCFamilyZ.hrow
  hcolp := E.toGoodLDPCFamilyZ.hcol
  hrowb := E.toGoodLDPCFamilyX.hrow
  hcolb := E.toGoodLDPCFamilyX.hcol
  C_c := 1
  hC_c := zero_le_one
  card_Q m := (E.card_hgpQubit m).le
  card_Cp m := by
    have hMN := E.hM_le_N m
    simp only [Fintype.card_prod, Fintype.card_fin, one_mul, hgpN]
    have : E.M m * E.N m ≤ E.N m ^ 2 + E.M m ^ 2 := by nlinarith
    exact_mod_cast this
  card_Cb m := by
    have hMN := E.hM_le_N m
    simp only [Fintype.card_prod, Fintype.card_fin, one_mul, hgpN]
    have : E.N m * E.M m ≤ E.N m ^ 2 + E.M m ^ 2 := by nlinarith
    exact_mod_cast this
  distp := E.toGoodLDPCFamilyZ.dist_ge
  distb := E.toGoodLDPCFamilyX.dist_ge
  hd_pos := E.hD_pos
  R := E.R₀ ^ 2 / 2
  hR_pos := by have := E.hR₀_pos; positivity
  hk_pos := E.hgp_numLogical_pos
  hk_le_n := E.hgp_numLogical_le_hgpN
  rate_ge := E.hgp_rate_ge
  d_growth := E.toGoodLDPCFamilyX.d_growth
  k_tendsto := E.hgp_numLogical_tendsto
  γ := 2 * E.γ₀ ^ 2
  hγ_ge := by nlinarith [E.hγ₀_ge]
  jump_le := E.hgpN_jump_le

/-- **The constant-overhead theorem for hypergraph-product codes, both sectors, circuit noise
with hooks**: below the positive threshold `(E.toCSSLDPCFamily).cssThreshold S`, every
sufficiently wide polynomial-depth computation runs at spatial overhead `4 κ / R₀²` within total
variation `ε` of ideal under circuit noise on the extraction circuits of both types of checks of
`CSSCode.hgp (E.H m) (E.H m)`. This form states the bound `ε` on the total failure probability
only; `hgp_css_constant_overhead_tv` adds the total variation bound. -/
theorem hgp_css_constant_overhead (T S : ℕ) {κ : ℕ} {p A β ε : ℝ} (hp0 : 0 ≤ p)
    (hp : p < E.toCSSLDPCFamily.cssThreshold S) (hA : 0 ≤ A) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧ ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m : ℕ, (E.hgpCode m).toStabCode.numLogical ≤ W ∧
        ((E.toCSSLDPCFamily.spacetimeFamily T).physQubits κ m W : ℝ) ≤
          (4 * (κ : ℝ) / E.R₀ ^ 2) * (W : ℝ) ∧
        (E.toCSSLDPCFamily.spacetimeFamily T).totalFail m W D
          (spRate (secK (E.r₀ + E.c₀) (max E.c₀ E.r₀) S)
            (2 * secM (E.r₀ + E.c₀) (max E.c₀ E.r₀)) p) ≤ ε := by
  obtain ⟨W₀, hW₀, h⟩ := CSSLDPCFamily.css_constant_overhead_threshold
    (F := toCSSLDPCFamily E) T S (κ := κ) hp0 hp hA hβ hε
  refine ⟨W₀, hW₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hphys, hfail, -⟩ := h W D hW hD
  have hrate : 2 * (κ : ℝ) / E.toCSSLDPCFamily.R = 4 * (κ : ℝ) / E.R₀ ^ 2 := by
    change 2 * (κ : ℝ) / (E.R₀ ^ 2 / 2) = 4 * (κ : ℝ) / E.R₀ ^ 2
    field_simp [(pow_pos E.hR₀_pos 2).ne']
    ring
  rw [hrate] at hphys
  exact ⟨m, hk, hphys, hfail⟩

/-- **The constant-overhead theorem for hypergraph-product codes, with the total variation
bound**: `hgp_css_constant_overhead` together with the conclusion of
`CSSLDPCFamily.css_constant_overhead_threshold` that the output law of every composed protocol
that is ideal off the bad blocks is within total variation `ε` of ideal, under any local
stochastic circuit noise of rate `p` on the extraction circuits of both types of checks. -/
theorem hgp_css_constant_overhead_tv (T S : ℕ) {κ : ℕ} {p A β ε : ℝ} (hp0 : 0 ≤ p)
    (hp : p < E.toCSSLDPCFamily.cssThreshold S) (hA : 0 ≤ A) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧ ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m : ℕ, (E.hgpCode m).toStabCode.numLogical ≤ W ∧
        ((E.toCSSLDPCFamily.spacetimeFamily T).physQubits κ m W : ℝ) ≤
          (4 * (κ : ℝ) / E.R₀ ^ 2) * (W : ℝ) ∧
        (E.toCSSLDPCFamily.spacetimeFamily T).totalFail m W D
          (spRate (secK (E.r₀ + E.c₀) (max E.c₀ E.r₀) S)
            (2 * secM (E.r₀ + E.c₀) (max E.c₀ E.r₀)) p) ≤ ε ∧
        ∀ (τp : E.toCSSLDPCFamily.Cp m → E.toCSSLDPCFamily.Q m → Fin S)
          (τb : E.toCSSLDPCFamily.Cb m → E.toCSSLDPCFamily.Q m → Fin S) {Out : Type}
          [Fintype Out]
          (runComposed : Finset (Σ _ : Fin
              ((E.toCSSLDPCFamily.spacetimeFamily T).numBlocks m W * D),
            Bit (E.toCSSLDPCFamily.Q m) (E.toCSSLDPCFamily.Cp m) T ⊕
              Bit (E.toCSSLDPCFamily.Q m) (E.toCSSLDPCFamily.Cb m) T) →
            ComposableFT.OptionOutLaw Out)
          (ideal : Out → ℝ),
          (∀ e, (∀ k : Fin ((E.toCSSLDPCFamily.spacetimeFamily T).numBlocks m W * D),
              ((E.toCSSLDPCFamily.spacetimeFamily T).blockBad m).Avoiding
                (ComposableFT.restrictStage k e)) →
            runComposed e = ComposableFT.liftIdeal ideal) →
          (∀ e, IsProbDist (runComposed e)) → IsProbDist ideal →
          ∀ {w : Finset (Σ _ : Fin ((E.toCSSLDPCFamily.spacetimeFamily T).numBlocks m W * D),
              CSSLoc (E.toCSSLDPCFamily.Q m) (E.toCSSLDPCFamily.Cp m)
                (E.toCSSLDPCFamily.Cb m) S T) → ℝ},
            IsLocalStochastic w (fun _ => p) →
          ∀ {κ' : Finset (Σ _ : Fin ((E.toCSSLDPCFamily.spacetimeFamily T).numBlocks m W * D),
              CSSLoc (E.toCSSLDPCFamily.Q m) (E.toCSSLDPCFamily.Cp m)
                (E.toCSSLDPCFamily.Cb m) S T) →
              ((Σ _ : Fin ((E.toCSSLDPCFamily.spacetimeFamily T).numBlocks m W * D),
                CSSLoc (E.toCSSLDPCFamily.Q m) (E.toCSSLDPCFamily.Cp m)
                  (E.toCSSLDPCFamily.Cb m) S T) → Pauli2) → ℝ},
            (∀ ω x, 0 ≤ κ' ω x) → (∀ ω, ∑ x, κ' ω x = 1) →
            ComposableFT.tvDist
              (ComposableFT.mixedLaw
                (inducedWeight w κ' (cssStageBits (E.toCSSLDPCFamily.Pp m).H τp
                  (E.toCSSLDPCFamily.Pb m).H τb)) runComposed)
              (ComposableFT.liftIdeal ideal) ≤ ε := by
  obtain ⟨W₀, hW₀, h⟩ := CSSLDPCFamily.css_constant_overhead_threshold
    (F := toCSSLDPCFamily E) T S (κ := κ) hp0 hp hA hβ hε
  refine ⟨W₀, hW₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hphys, hfail, htv⟩ := h W D hW hD
  have hrate : 2 * (κ : ℝ) / E.toCSSLDPCFamily.R = 4 * (κ : ℝ) / E.R₀ ^ 2 := by
    change 2 * (κ : ℝ) / (E.R₀ ^ 2 / 2) = 4 * (κ : ℝ) / E.R₀ ^ 2
    field_simp [(pow_pos E.hR₀_pos 2).ne']
    ring
  rw [hrate] at hphys
  exact ⟨m, hk, hphys, hfail, htv⟩

end ConstantOverhead.ClassicalExpanderFamily
