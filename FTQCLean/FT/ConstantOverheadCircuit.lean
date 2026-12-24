/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead
import FTQCLean.FT.AncillaFactory
import FTQCLean.FT.Assumptions.NoiseModels

/-!
# Constant-overhead fault tolerance with noisy LDPC syndrome extraction

`FTQCLean.FT.ConstantOverhead` proves Gottesman's constant-overhead theorem for decoding problems
whose bits are hit by local stochastic noise. This file supplies the circuit level (Gottesman,
*Fault-tolerant quantum computation with constant overhead*, `arXiv:1310.2984v3`, Sections 3–5;
the "more general notions of fault tolerance" of Section 16.3 of Gottesman's book): the bits are
the errors left by an explicit bounded-depth syndrome-extraction circuit of an LDPC code, the
noise is local stochastic on the locations of that circuit, and logical gates beyond the code's
own are supplied by ancilla factories.

## The model

* **Extraction circuit** (one sector, bit flips). Check `j` of a binary check matrix `H` (row
  weight `≤ r`, column weight `≤ c`) has an ancilla that is the target of a CNOT from each data
  qubit `q` of the check at the time step `τ j q < S`. A round has the locations
  `inl (q, k, t)` (data qubit `q` before step `k ≤ S` of round `t`; a faulty CNOT flips `q` at the
  next of these), `inr (inl (j, t))` (the ancilla of `j`: preparation, idling and measurement),
  and after `T` rounds the transversal readout `inr (inr q)` (`ExtLoc`). The physical record is
  defined from the flips `x` by propagating them through the CNOTs (`measured`, `readout`,
  `record`); the detectors compare consecutive records (`physDet`).
* **Spacetime problem** (`spacetime`): the bits are the data flips of each round and of the
  readout and the outcome flips of each round (`Bit`); the detector `(j, t)` sees the data flips
  of round `t` on the support of `j` and the outcome flips of rounds `t - 1` and `t`.
  `physDet_eq` and `readout_eq` show that the circuit's detectors and readout are those of
  `spacetime` applied to the pattern `bitVec x` of the flips: the spacetime problem is derived,
  not postulated.
* **Spreading**: a fault at a location flips only the bits of its `spread` (the data bit and the
  outcomes of the checks of `q` whose CNOT came earlier, `support_bitVec_subset`), at most `c + 1`
  of them (`card_spread_le`), and every bit is in the spread of at most
  `extK r S = (r + 1) (S + 1) + 1` locations (`card_touch_le`).

## Results

* `isLocalStochastic_inducedWeight`: **bounded spreading preserves local stochasticity** — if
  the fault paths are local stochastic with rate `p`, the faulty locations do anything (an
  adversary's probability kernel), and every fault flips at most `m` bits with at most `K` faults
  able to flip any one bit, then the flipped bits are local stochastic with rate
  `(K p) ^ (1 / m)`. Note that the rate is `O(p ^ (1 / m))`, not `O(p)`: a fault of probability
  `p` flipping `m` bits at once must be paid for by `m` factors of the rate. The threshold is
  still a positive constant.
* `distGE_spacetime`: repeated noisy extraction with a final transversal readout has the distance
  of the code, for every number of rounds (the outcome flips cancel in the sum of a check's
  detectors over time). `hammingNorm_stH_row_le`, `hammingNorm_stH_col_le`: the spacetime problem
  is LDPC, with weights `r + 2` and `max c 2`.
* `prob_logicalFail_circuit_le`: one block, `T` noisy rounds and readout, decoded with any
  cluster-halving decoder from the physical detectors, fails with at most the Peierls probability
  of the spacetime problem at the rate `extRate r c S p = (extK r S * p) ^ (1 / (c + 1))`.
* `spacetimeFamily`, `blockFail_circuit_le`: a constant-rate LDPC family `F` gives a
  `GoodLDPCFamily` of spacetime problems with the same rate and distance;
  `circuitThreshold F S = p_th(Δ') ^ (c + 1) / extK r S > 0` with `Δ' = (r + 1) max c 2`.
* `circuit_constant_overhead_threshold`: **Gottesman's constant-overhead theorem under circuit
  noise**: below `circuitThreshold F S`, polynomial-depth circuits of width `W` run at spatial
  overhead `2 κ / R`, within total variation `ε` of ideal, for adversarial faults on the
  locations of all `B × D` extraction circuits (`isLocalStochastic_stageBits` handles the
  stages).
* `prob_exists_servesBadly_le`, `sum_prod_fail_le`, `constant_overhead_with_factories`: `G`
  ancillas from repeat-until-success factories (`FTQCLean.FT.AncillaFactory`) fail with
  probability at most `G ((1 - a) ^ r + ε_f)`; with factories of `o(W)` qubits whose failure
  vanishes, the whole computation runs at overhead `2 κ / R + η` and accuracy `ε`.

## Not formalized

The phase-flip sector (the CNOT from data to ancilla propagates the ancilla's phase flips back
onto the data, so the spreads include `r` data bits: the same theorems apply with `m = r + 1`),
the construction of the factories themselves (concatenated codes, `FTQCLean.FT.Threshold`), and
the scheduling of the teleported gates. The single-shot decoders of expander codes
(Fawzi–Grospellier–Leverrier), which avoid the final transversal readout, are treated under the
circuit noise of this file in `FTQCLean.FT.SingleShotCircuit` and
`FTQCLean.FT.HGPSingleShotCircuit`.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*, Quantum Inf. Comput.
  14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 3–6;
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Sections
  15.8.1 (correlated faults as local stochastic noise), 16.1 (ancilla factories) and 16.3;
* E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, J. Math. Phys. 43,
  4452 (2002) (repeated noisy syndrome measurement);
* N. Delfosse, A. Paetznick, *Spacetime codes of Clifford circuits*, `arXiv:2304.05943`.
-/

open Finset Matrix

namespace ConstantOverheadCircuit

/-! ## Part 1: faults that spread onto a bounded number of bits -/

section Domination

variable {Loc ι X : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype ι] [DecidableEq ι]
  [Fintype X]

/-- The law of the set of flipped bits when the fault path `ω` of the circuit is drawn with
weight `w`, the adversary then chooses `x` with probability `κ ω x` (what the faulty locations
do), and the flipped bits are `E ω x`. -/
def inducedWeight (w : Finset Loc → ℝ) (κ : Finset Loc → X → ℝ)
    (E : Finset Loc → X → Finset ι) (Φ : Finset ι) : ℝ :=
  ∑ ω, ∑ x, if E ω x = Φ then w ω * κ ω x else 0

omit [DecidableEq Loc] in
private theorem sum_filter_ite_eq (E₀ : Finset ι) (Bad : Finset ι → Prop) [DecidablePred Bad]
    (a : ℝ) : ∑ Φ with Bad Φ, (if E₀ = Φ then a else 0) = if Bad E₀ then a else 0 := by
  rw [sum_filter, Fintype.sum_eq_single E₀]
  · by_cases h : Bad E₀ <;> simp [h]
  · intro Φ hΦ
    rw [ite_eq_right (Ne.symm hΦ), ite_self]

omit [DecidableEq Loc] in
/-- The probability of an event of the flipped bits is computed on the fault paths and choices. -/
theorem sum_inducedWeight_filter (w : Finset Loc → ℝ) (κ : Finset Loc → X → ℝ)
    (E : Finset Loc → X → Finset ι) (Bad : Finset ι → Prop) [DecidablePred Bad] :
    ∑ Φ with Bad Φ, inducedWeight w κ E Φ =
      ∑ ω, ∑ x, if Bad (E ω x) then w ω * κ ω x else 0 := by
  unfold inducedWeight
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_filter_ite_eq _ _ _

omit [DecidableEq Loc] in
/-- The superset sums of the induced law, computed on the fault paths. -/
theorem sum_superset_inducedWeight (w : Finset Loc → ℝ) (κ : Finset Loc → X → ℝ)
    (E : Finset Loc → X → Finset ι) (S : Finset ι) :
    ∑ Φ with S ⊆ Φ, inducedWeight w κ E Φ =
      ∑ ω, ∑ x, if S ⊆ E ω x then w ω * κ ω x else 0 :=
  sum_inducedWeight_filter w κ E (S ⊆ ·)

/-- **Bounded spreading preserves local stochasticity** (Gottesman `1310.2984v3`, Section 4;
Gottesman's book, Section 15.8.1). Let the fault paths of a circuit be local stochastic with rates
`π`, let the adversary choose what the faulty locations do (a probability kernel `κ`), and let the
flipped bits `E ω x` lie in the union of the spreads `spread l` of the faulty locations `l ∈ ω`.
If every spread has at most `m ≥ 1` bits and the locations spreading onto any one bit have total
rate at most `P ≤ r ^ m`, `0 ≤ r ≤ 1`, the law of the flipped bits is local stochastic with rate
`r`. -/
theorem isLocalStochastic_inducedWeight {w : Finset Loc → ℝ} {π : Loc → ℝ}
    (hw : IsLocalStochastic w π) {κ : Finset Loc → X → ℝ} (hκ0 : ∀ ω x, 0 ≤ κ ω x)
    (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (spread : Loc → Finset ι) {E : Finset Loc → X → Finset ι}
    (hE : ∀ ω x, E ω x ⊆ eventFaultPath spread ω) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ l, #(spread l) ≤ m) {P r : ℝ} (hP0 : 0 ≤ P)
    (hP : ∀ b, ∑ l with b ∈ spread l, π l ≤ P) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hPr : P ≤ r ^ m) :
    IsLocalStochastic (inducedWeight w κ E) fun _ => r where
  nonneg Φ := sum_nonneg fun ω _ => sum_nonneg fun x _ => by
    split_ifs
    · exact mul_nonneg (hw.nonneg ω) (hκ0 ω x)
    · exact le_rfl
  sum_eq_one := by
    have h := sum_superset_inducedWeight w κ E ∅
    rw [filter_true_of_mem fun Φ _ => empty_subset Φ] at h
    simp only [empty_subset, ↓reduceIte] at h
    rw [h, ← hw.sum_eq_one]
    refine sum_congr rfl fun ω _ => ?_
    rw [← mul_sum, hκ1, mul_one]
  sum_superset_le S := by
    have hpw := hw.pathWeight spread hm0 hm hP0 hP hr0 hr1 hPr
    have hS := hpw.sum_superset_le S
    rw [sum_superset_eventPathWeight] at hS
    rw [sum_superset_inducedWeight]
    refine le_trans ?_ hS
    rw [sum_filter]
    refine sum_le_sum fun ω _ => ?_
    by_cases hω : S ⊆ eventFaultPath spread ω
    · rw [ite_eq_left hω]
      calc ∑ x, (if S ⊆ E ω x then w ω * κ ω x else 0) ≤ ∑ x, w ω * κ ω x :=
            sum_le_sum fun x _ => by
              split_ifs
              · exact le_rfl
              · exact mul_nonneg (hw.nonneg ω) (hκ0 ω x)
        _ = w ω := by rw [← mul_sum, hκ1, mul_one]
    · rw [ite_eq_right hω]
      refine le_of_eq (sum_eq_zero fun x _ => ?_)
      rw [ite_eq_right fun h => hω (h.trans (hE ω x))]

end Domination


/-! ## Part 2: the spacetime problem of repeated noisy syndrome extraction -/

section Spacetime

variable {Q C O : Type*} [Fintype Q] [Fintype C] [Fintype O] [DecidableEq C]

/-- The elementary error bits of `T` rounds of noisy syndrome extraction followed by a transversal
readout of the data: `inl (q, t)` is a flip of data bit `q` introduced in round `t` (for `t = T`,
a flip of the readout of `q`), and `inr (j, t)` is a flip of the outcome of check `j` in round
`t < T` (the discrepancy between the measured and the true syndrome). -/
abbrev Bit (Q C : Type*) (T : ℕ) : Type _ := (Q × Fin (T + 1)) ⊕ (C × Fin T)

/-- The detector matrix: detector `(j, t)` compares the outcome of check `j` in round `t` with the
one of round `t - 1` (round `T` is the syndrome computed from the readout, round `-1` the
initial noiseless syndrome). It sees the data flips of round `t` on the support of check `j` and
the outcome flips of check `j` in rounds `t` and `t - 1`. -/
def stH (H : Matrix C Q F2) (T : ℕ) : Matrix (C × Fin (T + 1)) (Bit Q C T) F2 :=
  fun x b => match b with
  | .inl y => if y.2 = x.2 then H x.1 y.1 else 0
  | .inr y => if y.1 = x.1 ∧ (y.2.val = x.2.val ∨ y.2.val + 1 = x.2.val) then 1 else 0

/-- The logical observables are read off the total data flip. -/
def stL (L : Matrix O Q F2) (T : ℕ) : Matrix O (Bit Q C T) F2 :=
  fun o b => match b with
  | .inl y => L o y.1
  | .inr _ => 0

/-- The spacetime distance problem of `T` noisy rounds of the checks of `P` followed by a
transversal readout (the phenomenological model of repeated extraction, Dennis–Kitaev–Landahl–
Preskill; Gottesman `1310.2984v3`, Section 4, for the bounded-depth extraction of an LDPC
code). -/
def spacetime (P : DistProblem C O Q) (T : ℕ) : DistProblem (C × Fin (T + 1)) O (Bit Q C T) :=
  ⟨stH P.H T, stL P.L T⟩

/-- The total data flip of a spacetime error pattern. -/
def totalData (T : ℕ) (f : Bit Q C T → F2) : Q → F2 := fun q => ∑ t, f (.inl (q, t))

omit [Fintype Q] [Fintype C] [DecidableEq C] in
/-- A round `t` of check `j` is seen by exactly two detectors, which cancel. -/
private theorem sum_detectors_synd (T : ℕ) (t' : Fin T) :
    ∑ t : Fin (T + 1), (if t'.val = t.val ∨ t'.val + 1 = t.val then (1 : F2) else 0) = 0 := by
  rw [sum_boole]
  have hset : (univ.filter fun t : Fin (T + 1) => t'.val = t.val ∨ t'.val + 1 = t.val) =
      {t'.castSucc, t'.succ} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
    omega
  have hne : t'.castSucc ≠ t'.succ := Fin.castSucc_lt_succ.ne
  rw [hset, card_insert_of_notMem (by simpa using hne), card_singleton]
  decide

omit [Fintype O] in
/-- Summing all detectors of check `j` gives the check of the total data flip: the outcome flips
cancel in pairs. -/
theorem sum_stH_mulVec (H : Matrix C Q F2) (T : ℕ) (f : Bit Q C T → F2) (j : C) :
    ∑ t, (stH H T *ᵥ f) (j, t) = (H *ᵥ totalData T f) j := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, totalData,
    Finset.mul_sum]
  rw [sum_add_distrib]
  have h1 : ∑ t : Fin (T + 1), ∑ q, ∑ t', stH H T (j, t) (.inl (q, t')) * f (.inl (q, t')) =
      ∑ q, ∑ t, H j q * f (.inl (q, t)) := by
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t' _ => ?_
    rw [Fintype.sum_eq_single t']
    · simp [stH]
    · intro t ht
      simp [stH, Ne.symm ht]
  have h2 : ∑ t : Fin (T + 1), ∑ j', ∑ t', stH H T (j, t) (.inr (j', t')) * f (.inr (j', t')) =
      0 := by
    rw [sum_comm]
    refine sum_eq_zero fun j' _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun t' _ => ?_
    by_cases hj : j' = j
    · subst hj
      simp only [stH, true_and]
      rw [← sum_mul, sum_detectors_synd, zero_mul]
    · simp [stH, hj]
  rw [h1, h2, add_zero]


omit [Fintype O] [DecidableEq C] in
/-- The total data flip changes the observables as the spacetime pattern does. -/
theorem stL_mulVec (L : Matrix O Q F2) (T : ℕ) (f : Bit Q C T → F2) :
    stL (C := C) L T *ᵥ f = L *ᵥ totalData T f := by
  funext o
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, totalData, stL,
    zero_mul, sum_const_zero, add_zero, Finset.mul_sum]

omit [Fintype O] [DecidableEq C] in
/-- The total data flip has at most as many flipped bits as the spacetime pattern. -/
theorem hammingNorm_totalData_le (T : ℕ) (f : Bit Q C T → F2) :
    hammingNorm (totalData T f) ≤ hammingNorm f := by
  classical
  let S : Finset (Q × Fin (T + 1)) := univ.filter fun y => f (.inl y) ≠ 0
  have h1 : (univ.filter fun q => totalData T f q ≠ 0) ⊆ S.image Prod.fst := by
    intro q hq
    have hq' : ∑ t, f (.inl (q, t)) ≠ 0 := (mem_filter.mp hq).2
    obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hq'
    exact mem_image.mpr ⟨(q, t), mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩
  have h2 : S.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ univ.filter fun b => f b ≠ 0 := by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
  calc hammingNorm (totalData T f) = #(univ.filter fun q => totalData T f q ≠ 0) := rfl
    _ ≤ #(S.image Prod.fst) := card_le_card h1
    _ ≤ #S := card_image_le
    _ = #(S.map ⟨Sum.inl, Sum.inl_injective⟩) := (card_map _).symm
    _ ≤ hammingNorm f := card_le_card h2

/-- **Repeated noisy extraction keeps the distance** (the phenomenological model with a final
transversal readout). Every undetectable logical spacetime pattern of `spacetime P T` has a total
data flip that is a logical operator of `P`, hence at least `d` flipped bits: the distance of the
code bounds the distance of the spacetime problem, for every number `T` of rounds. -/
theorem distGE_spacetime {P : DistProblem C O Q} {d : ℕ} (hd : P.DistGE d) (T : ℕ) :
    (spacetime P T).DistGE d := by
  intro f ⟨hH, hL⟩
  have hHt : P.H *ᵥ totalData T f = 0 := by
    funext j
    rw [← sum_stH_mulVec]
    change ∑ t, ((spacetime P T).H *ᵥ f) (j, t) = 0
    rw [hH]
    simp
  have hLt : P.L *ᵥ totalData T f ≠ 0 := by
    rw [← stL_mulVec (C := C)]
    exact hL
  exact (hd _ ⟨hHt, hLt⟩).trans (hammingNorm_totalData_le T f)

omit [Fintype O] in
/-- A detector involves at most `r + 2` bits when every check has weight at most `r`. -/
theorem hammingNorm_stH_row_le {H : Matrix C Q F2} {r : ℕ} (hrow : ∀ j, hammingNorm (H.row j) ≤ r)
    (T : ℕ) (x : C × Fin (T + 1)) : hammingNorm ((stH H T).row x) ≤ r + 2 := by
  classical
  let A : Finset (Bit Q C T) :=
    (univ.filter fun q => H x.1 q ≠ 0).image fun q => Sum.inl (q, x.2)
  let B : Finset (Bit Q C T) :=
    (univ.filter fun t' : Fin T => t'.val = x.2.val ∨ t'.val + 1 = x.2.val).image
      fun t' => Sum.inr (x.1, t')
  have hsub : (univ.filter fun b => (stH H T).row x b ≠ 0) ⊆ A ∪ B := by
    intro b hb
    have hb' := (mem_filter.mp hb).2
    rcases b with ⟨q, t⟩ | ⟨j', t'⟩
    · simp only [row, stH] at hb'
      split_ifs at hb' with ht
      · subst ht
        exact mem_union_left _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hb'⟩, rfl⟩)
      · exact absurd rfl hb'
    · simp only [row, stH] at hb'
      split_ifs at hb' with ht
      · obtain ⟨rfl, ht⟩ := ht
        exact mem_union_right _ (mem_image.mpr ⟨t', mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩)
      · exact absurd rfl hb'
  have hA : #A ≤ r := card_image_le.trans (hrow x.1)
  have hB : #B ≤ 2 := by
    refine card_image_le.trans ?_
    have hval : ((univ.filter fun t' : Fin T => t'.val = x.2.val ∨ t'.val + 1 = x.2.val).image
        Fin.val) ⊆ {x.2.val, x.2.val - 1} := by
      intro v hv
      obtain ⟨t', ht', rfl⟩ := mem_image.mp hv
      have := (mem_filter.mp ht').2
      simp only [mem_insert, mem_singleton]
      omega
    rw [← card_image_of_injective _ Fin.val_injective]
    exact (card_le_card hval).trans card_le_two
  calc hammingNorm ((stH H T).row x) = #(univ.filter fun b => (stH H T).row x b ≠ 0) := rfl
    _ ≤ #(A ∪ B) := card_le_card hsub
    _ ≤ #A + #B := card_union_le _ _
    _ ≤ r + 2 := by omega

omit [Fintype O] [Fintype Q] in
/-- A bit is seen by at most `max c 2` detectors when every data bit lies in at most `c`
checks. -/
theorem hammingNorm_stH_col_le {H : Matrix C Q F2} {c : ℕ} (hcol : ∀ q, hammingNorm (H.col q) ≤ c)
    (T : ℕ) (b : Bit Q C T) : hammingNorm ((stH H T).col b) ≤ max c 2 := by
  classical
  rcases b with ⟨q, t⟩ | ⟨j, t'⟩
  · have hsub : (univ.filter fun x => (stH H T).col (.inl (q, t)) x ≠ 0) ⊆
        (univ.filter fun j => H j q ≠ 0).image fun j => (j, t) := by
      intro x hx
      have hx' := (mem_filter.mp hx).2
      simp only [col, transpose_apply, stH] at hx'
      split_ifs at hx' with ht
      · exact mem_image.mpr ⟨x.1, mem_filter.mpr ⟨mem_univ _, hx'⟩, by rw [ht]⟩
      · exact absurd rfl hx'
    calc hammingNorm ((stH H T).col (.inl (q, t)))
        = #(univ.filter fun x => (stH H T).col (.inl (q, t)) x ≠ 0) := rfl
      _ ≤ _ := card_le_card hsub
      _ ≤ #(univ.filter fun j => H j q ≠ 0) := card_image_le
      _ ≤ c := hcol q
      _ ≤ max c 2 := le_max_left _ _
  · have hsub : (univ.filter fun x => (stH H T).col (.inr (j, t')) x ≠ 0) ⊆
        {(j, t'.castSucc), (j, t'.succ)} := by
      intro x hx
      have hx' := (mem_filter.mp hx).2
      simp only [col, transpose_apply, stH] at hx'
      split_ifs at hx' with ht
      · obtain ⟨hj, ht⟩ := ht
        obtain ⟨j₀, t₀⟩ := x
        simp only at hj ht
        subst hj
        simp only [mem_insert, mem_singleton, Prod.mk.injEq, true_and, Fin.ext_iff,
          Fin.val_castSucc, Fin.val_succ]
        omega
      · exact absurd rfl hx'
    calc hammingNorm ((stH H T).col (.inr (j, t')))
        = #(univ.filter fun x => (stH H T).col (.inr (j, t')) x ≠ 0) := rfl
      _ ≤ _ := card_le_card hsub
      _ ≤ 2 := card_le_two
      _ ≤ max c 2 := le_max_right _ _

omit [Fintype O] [DecidableEq C] in
/-- The number of bits of `T` rounds. -/
theorem card_bit (T : ℕ) :
    Fintype.card (Bit Q C T) = (T + 1) * Fintype.card Q + T * Fintype.card C := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

end Spacetime


/-! ## Part 3: the extraction circuit of an LDPC code -/

section Extraction

variable {Q C O : Type*} [Fintype Q] [Fintype C] [Fintype O] [DecidableEq Q] [DecidableEq C]
  {S T : ℕ}

/-- The locations of `T` rounds of bit-flip syndrome extraction with a schedule of depth `S`,
followed by a transversal readout: `inl (q, k, t)` is data qubit `q` just before time step `k` of
round `t` (`k = S`: after the last step), `inr (inl (j, t))` the ancilla of check `j` in round
`t` (its preparation, its idling and its measurement), and `inr (inr q)` the readout of `q`. A
faulty CNOT between data qubit `q` and the ancilla of check `j` flips `q` after the gate (the
location `inl (q, τ j q + 1, t)`) and the ancilla of `j` (the location `inr (inl (j, t))`). -/
abbrev ExtLoc (Q C : Type*) (S T : ℕ) : Type _ := (Q × Fin (S + 1) × Fin T) ⊕ (C × Fin T) ⊕ Q

/-- The data flips of round `t` on data qubit `q`. -/
def roundFlip (x : ExtLoc Q C S T → F2) (q : Q) (t : Fin T) : F2 :=
  ∑ k, x (.inl (q, k, t))

/-- The data flips of the rounds before `t`. -/
def dataBefore (x : ExtLoc Q C S T → F2) (t : ℕ) (q : Q) : F2 :=
  ∑ t' : Fin T with t'.val < t, roundFlip x q t'

/-- The measured outcome of check `j` in round `t` when the locations flip as `x`: the ancilla of
`j` is the target of a CNOT from each data qubit `q` of the check at the time step `τ j q`, and
sees the data flips of the earlier rounds and those of round `t` before that step, plus its own
flip. -/
def measured (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2) (t : Fin T)
    (j : C) : F2 :=
  (∑ q, H j q * (dataBefore x t q + ∑ k with k.val ≤ (τ j q).val, x (.inl (q, k, t)))) +
    x (.inr (.inl (j, t)))

/-- The transversal readout of the data after the `T` rounds. -/
def readout (x : ExtLoc Q C S T → F2) (q : Q) : F2 :=
  dataBefore x T q + x (.inr (.inr q))

/-- The syndrome record of round `t ≤ T`: the measured outcomes for `t < T`, and the syndrome
computed from the readout for `t = T`. -/
def record (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2) (t : Fin (T + 1))
    (j : C) : F2 :=
  if h : t.val < T then measured H τ x ⟨t.val, h⟩ j else (H *ᵥ readout x) j

/-- The physical detectors: consecutive records compared, the first one with the noiseless
initial syndrome `0`. -/
def physDet (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2) :
    C × Fin (T + 1) → F2 := fun y =>
  record H τ x y.2 y.1 + if h : y.2.val = 0 then 0 else record H τ x ⟨y.2.val - 1, by omega⟩ y.1

/-- The spacetime error pattern of the flips `x`: the data flips of each round and of the
readout, and the outcome flips, which come from the ancilla and from the data flips of the round
after the CNOT of the check. -/
def bitVec (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2) :
    Bit Q C T → F2
  | .inl y => if h : y.2.val < T then roundFlip x y.1 ⟨y.2.val, h⟩ else x (.inr (.inr y.1))
  | .inr y => (∑ q, H y.1 q * ∑ k with (τ y.1 q).val < k.val, x (.inl (q, k, y.2))) +
      x (.inr (.inl y))

omit [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem dataBefore_zero (x : ExtLoc Q C S T → F2) (q : Q) : dataBefore x 0 q = 0 := by
  simp [dataBefore]

omit [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem dataBefore_succ (x : ExtLoc Q C S T → F2) (t : Fin T) (q : Q) :
    dataBefore x (t.val + 1) q = dataBefore x t.val q + roundFlip x q t := by
  unfold dataBefore
  have hset : (univ.filter fun t' : Fin T => t'.val < t.val + 1) =
      insert t (univ.filter fun t' : Fin T => t'.val < t.val) := by
    ext t'
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [hset, sum_insert (by simp), add_comm]

omit [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem roundFlip_split (x : ExtLoc Q C S T → F2) (q : Q) (t : Fin T) (a : Fin S) :
    roundFlip x q t = (∑ k with k.val ≤ a.val, x (.inl (q, k, t))) +
      ∑ k with a.val < k.val, x (.inl (q, k, t)) := by
  unfold roundFlip
  rw [← sum_filter_add_sum_filter_not univ fun k : Fin (S + 1) => k.val ≤ a.val]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp

omit [Fintype C] [DecidableEq Q] [DecidableEq C] in
private theorem f2_add_add_self (a b : F2) : a + b + b = a := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

omit [Fintype C] [DecidableEq Q] [DecidableEq C] in
/-- The outcome of round `t` is the true syndrome of the data after the round, flipped by the
outcome flip of the round. -/
theorem measured_eq (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2)
    (t : Fin T) (j : C) :
    measured H τ x t j = (H *ᵥ dataBefore x (t.val + 1)) j + bitVec H τ x (.inr (j, t)) := by
  simp only [measured, bitVec, mulVec, dotProduct]
  rw [← add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [dataBefore_succ, roundFlip_split x q t (τ j q), ← mul_add, ← add_assoc, f2_add_add_self]

/-- The data flips up to and including round `t ≤ T` (round `T`: the readout). -/
def acc (x : ExtLoc Q C S T → F2) (t : Fin (T + 1)) (q : Q) : F2 :=
  if t.val < T then dataBefore x (t.val + 1) q else readout x q

/-- The outcome flip of check `j` in round `t ≤ T` (none in the readout round). -/
def syndAt (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2) (t : Fin (T + 1))
    (j : C) : F2 :=
  if h : t.val < T then bitVec H τ x (.inr (j, ⟨t.val, h⟩)) else 0

omit [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem record_eq (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2)
    (t : Fin (T + 1)) (j : C) :
    record H τ x t j = (H *ᵥ acc x t) j + syndAt H τ x t j := by
  unfold record acc syndAt
  by_cases h : t.val < T
  · simp only [h, ↓reduceDIte, ↓reduceIte, measured_eq]
  · simp [h]

omit [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem acc_zero (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2) (q : Q) :
    acc x 0 q = bitVec H τ x (.inl (q, 0)) := by
  unfold acc bitVec
  by_cases h : 0 < T
  · simp only [Fin.val_zero, h, ↓reduceIte, ↓reduceDIte]
    rw [show (0 : ℕ) + 1 = (⟨0, h⟩ : Fin T).val + 1 from rfl, dataBefore_succ]
    simp [dataBefore_zero]
  · simp [readout, show T = 0 by omega, dataBefore]

omit [Fintype C] [DecidableEq Q] [DecidableEq C] in
theorem acc_pred (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2)
    (t : Fin (T + 1)) (ht : t.val ≠ 0) (q : Q) :
    acc x t q = acc x ⟨t.val - 1, by omega⟩ q + bitVec H τ x (.inl (q, t)) := by
  unfold acc bitVec
  have hlt : t.val - 1 < T := by omega
  simp only [hlt, ↓reduceIte]
  by_cases h : t.val < T
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    rw [show t.val - 1 + 1 = t.val by omega]
    exact dataBefore_succ x ⟨t.val, h⟩ q
  · simp only [h, ↓reduceIte, ↓reduceDIte, readout]
    rw [show t.val - 1 + 1 = T by omega]

omit [DecidableEq Q] in
/-- The detector side of `stH`: the outcome flips seen by the detector `(j, t)`. -/
private theorem sum_stH_synd (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2)
    (j : C) (t : Fin (T + 1)) :
    ∑ y : C × Fin T, stH H T (j, t) (.inr y) * bitVec H τ x (.inr y) =
      syndAt H τ x t j +
        if h : t.val = 0 then 0 else syndAt H τ x ⟨t.val - 1, by omega⟩ j := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single j]
  · simp only [stH, true_and, ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    unfold syndAt
    by_cases h0 : t.val = 0
    · simp only [h0, ↓reduceDIte, add_zero]
      by_cases hT : 0 < T
      · have hset : (univ.filter fun t' : Fin T => t'.val = 0 ∨ t'.val + 1 = 0) =
            {⟨0, hT⟩} := by
          ext t'
          simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
          omega
        rw [hset, sum_singleton, dite_eq_left hT]
      · have hset : (univ.filter fun t' : Fin T => t'.val = 0 ∨ t'.val + 1 = 0) = ∅ := by
          ext t'
          have := t'.isLt
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          omega
        rw [hset, sum_empty, dite_eq_right hT]
    · simp only [h0, ↓reduceDIte]
      have hlt : t.val - 1 < T := by omega
      rw [dite_eq_left hlt]
      by_cases hT : t.val < T
      · have hset : (univ.filter fun t' : Fin T => t'.val = t.val ∨ t'.val + 1 = t.val) =
            {⟨t.val, hT⟩, ⟨t.val - 1, hlt⟩} := by
          ext t'
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
          omega
        rw [hset, sum_pair (by simp [Fin.ext_iff]; omega), dite_eq_left hT]
      · have hset : (univ.filter fun t' : Fin T => t'.val = t.val ∨ t'.val + 1 = t.val) =
            {⟨t.val - 1, hlt⟩} := by
          ext t'
          have := t'.isLt
          simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
          omega
        rw [hset, sum_singleton, dite_eq_right hT, zero_add]
  · intro j' hj'
    refine sum_eq_zero fun t' _ => ?_
    simp [stH, hj']

omit [DecidableEq Q] in
/-- **The spacetime problem models the circuit** (Gottesman `1310.2984v3`, Section 4;
Delfosse–Paetznick, *Spacetime codes of Clifford circuits*, Proposition 1, in this sector): the
physical detectors of the noisy extraction circuit are the detectors of `spacetime` applied to
the spacetime pattern of the flips. -/
theorem physDet_eq (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2) :
    physDet H τ x = stH H T *ᵥ bitVec H τ x := by
  funext ⟨j, t⟩
  have hdata : ∑ y : Q × Fin (T + 1), stH H T (j, t) (.inl y) * bitVec H τ x (.inl y) =
      ∑ q, H j q * bitVec H τ x (.inl (q, t)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_eq_single t]
    · simp [stH]
    · intro t' ht'
      simp [stH, ht']
  change physDet H τ x (j, t) = ∑ b, stH H T (j, t) b * bitVec H τ x b
  rw [Fintype.sum_sum_type, hdata, sum_stH_synd]
  unfold physDet
  simp only
  rw [record_eq]
  by_cases h0 : t.val = 0
  · have ht0 : t = 0 := Fin.ext h0
    subst ht0
    simp only [Fin.val_zero, ↓reduceDIte, add_zero]
    congr 1
    simp only [mulVec, dotProduct]
    exact sum_congr rfl fun q _ => by rw [acc_zero H τ]
  · simp only [h0, ↓reduceDIte]
    rw [record_eq]
    have hsplit : (H *ᵥ acc x t) j = (H *ᵥ acc x ⟨t.val - 1, by omega⟩) j +
        ∑ q, H j q * bitVec H τ x (.inl (q, t)) := by
      simp only [mulVec, dotProduct]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun q _ => by rw [acc_pred H τ x t h0, mul_add]
    rw [hsplit]
    ring_nf
    rw [show (2 : F2) = 0 from rfl]
    ring

omit [Fintype C] [DecidableEq Q] [DecidableEq C] in
/-- The readout is the total data flip of the spacetime pattern. -/
theorem readout_eq (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2) :
    readout x = totalData T (bitVec H τ x) := by
  funext q
  simp only [totalData, bitVec]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_irrefl]
  unfold readout dataBefore
  congr 1
  rw [filter_true_of_mem fun t _ => t.isLt]


/-- The bits of the spacetime pattern that a fault at a location can flip: a data fault flips its
data bit and the outcomes of the checks of `q` whose CNOT came before it; an ancilla fault flips
its outcome; a readout fault flips its readout bit. -/
def spread (H : Matrix C Q F2) (τ : C → Q → Fin S) : ExtLoc Q C S T → Finset (Bit Q C T)
  | .inl (q, k, t) => insert (.inl (q, t.castSucc))
      ((univ.filter fun j => H j q ≠ 0 ∧ (τ j q).val < k.val).image fun j => .inr (j, t))
  | .inr (.inl y) => {.inr y}
  | .inr (.inr q) => {.inl (q, Fin.last T)}

/-- The flips realized on the fault path `ω`: a faulty location does what the adversary chose,
the other locations do nothing. -/
def restrictTo (ω : Finset (ExtLoc Q C S T)) (x : ExtLoc Q C S T → F2) : ExtLoc Q C S T → F2 :=
  fun l => if l ∈ ω then x l else 0

omit [Fintype C] [DecidableEq Q] in
private theorem ne_zero_or_ne_zero_of_add_ne_zero {a b : F2} (h : a + b ≠ 0) :
    a ≠ 0 ∨ b ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (by rw [hc.1, hc.2, add_zero])

/-- **Every flipped bit is in the spread of a faulty location.** -/
theorem support_bitVec_subset (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : ExtLoc Q C S T → F2) :
    F2.support (bitVec H τ x) ⊆ eventFaultPath (spread H τ) (F2.support x) := by
  intro b hb
  rw [F2.mem_support] at hb
  rw [mem_eventFaultPath]
  rcases b with ⟨q, t⟩ | ⟨j, t⟩
  · simp only [bitVec] at hb
    split_ifs at hb with h
    · obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hb
      refine ⟨.inl (q, k, ⟨t.val, h⟩), F2.mem_support.mpr hk, ?_⟩
      simp only [spread]
      exact mem_insert.mpr (Or.inl (by rw [show (⟨t.val, h⟩ : Fin T).castSucc = t from rfl]))
    · refine ⟨.inr (.inr q), F2.mem_support.mpr hb, ?_⟩
      have ht : t = Fin.last T := Fin.ext (by have := t.isLt; simp only [Fin.val_last]; omega)
      simp [spread, ht]
  · simp only [bitVec] at hb
    rcases ne_zero_or_ne_zero_of_add_ne_zero hb with hs | ha
    · obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero hs
      have hHq : H j q ≠ 0 := left_ne_zero_of_mul hq
      obtain ⟨k, hk, hxk⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hq)
      refine ⟨.inl (q, k, t), F2.mem_support.mpr hxk, ?_⟩
      simp only [spread]
      refine mem_insert_of_mem (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hHq, ?_⟩, rfl⟩)
      exact (mem_filter.mp hk).2
    · exact ⟨.inr (.inl (j, t)), F2.mem_support.mpr ha, by simp [spread]⟩

theorem support_restrictTo_subset (ω : Finset (ExtLoc Q C S T)) (x : ExtLoc Q C S T → F2) :
    F2.support (restrictTo ω x) ⊆ ω := by
  intro l hl
  rw [F2.mem_support, restrictTo] at hl
  by_contra h
  exact hl (by rw [ite_eq_right h])

/-- On a fault path `ω`, the flipped bits lie in the spreads of the locations of `ω`. -/
theorem support_bitVec_restrictTo_subset (H : Matrix C Q F2) (τ : C → Q → Fin S)
    (ω : Finset (ExtLoc Q C S T)) (x : ExtLoc Q C S T → F2) :
    F2.support (bitVec H τ (restrictTo ω x)) ⊆ eventFaultPath (spread H τ) ω :=
  (support_bitVec_subset H τ _).trans
    (biUnion_subset_biUnion_of_subset_left _ (support_restrictTo_subset ω x))

omit [Fintype Q] in
/-- **A fault spreads onto at most `c + 1` bits** when every data qubit lies in at most `c`
checks. -/
theorem card_spread_le {H : Matrix C Q F2} {c : ℕ} (hcol : ∀ q, hammingNorm (H.col q) ≤ c)
    (τ : C → Q → Fin S) (l : ExtLoc Q C S T) : #(spread H τ l) ≤ c + 1 := by
  rcases l with ⟨q, k, t⟩ | ⟨j, t⟩ | q
  · simp only [spread]
    refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
    refine (card_le_card fun j hj => ?_).trans (hcol q)
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩
  · simp [spread]
  · simp [spread]

/-- The number of locations that can flip a given bit, `(r + 1) (S + 1) + 1`. -/
def extK (r S : ℕ) : ℕ := (r + 1) * (S + 1) + 1

/-- **A bit is flipped by at most `extK r S` locations** when every check has weight at most
`r`. -/
theorem card_touch_le {H : Matrix C Q F2} {r : ℕ} (hrow : ∀ j, hammingNorm (H.row j) ≤ r)
    (τ : C → Q → Fin S) (b : Bit Q C T) :
    #(univ.filter fun l : ExtLoc Q C S T => b ∈ spread H τ l) ≤ extK r S := by
  classical
  unfold extK
  rcases b with ⟨q, t⟩ | ⟨j, t⟩
  · let A : Finset (Fin (S + 1) × Fin T) := univ.filter fun kt => kt.2.castSucc = t
    have hsub : (univ.filter fun l : ExtLoc Q C S T => Sum.inl (q, t) ∈ spread H τ l) ⊆
        A.image (fun kt => Sum.inl (q, kt.1, kt.2)) ∪ {Sum.inr (Sum.inr q)} := by
      intro l hl
      have hl' := (mem_filter.mp hl).2
      rcases l with ⟨q', k, t'⟩ | ⟨j, t'⟩ | q'
      · simp only [spread, mem_insert, Sum.inl.injEq, Prod.mk.injEq, mem_image, reduceCtorEq,
          and_false, exists_false, or_false] at hl'
        obtain ⟨rfl, rfl⟩ := hl'
        exact mem_union_left _ (mem_image.mpr ⟨(k, t'), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
      · simp [spread] at hl'
      · simp only [spread, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hl'
        obtain ⟨rfl, -⟩ := hl'
        exact mem_union_right _ (mem_singleton_self _)
    have hA : #A ≤ S + 1 := by
      have := card_le_card_of_injOn (fun kt : Fin (S + 1) × Fin T => kt.1)
        (s := A) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _)) (by
          intro a ha b hb hab
          have h1 := (mem_filter.mp ha).2
          have h2 := (mem_filter.mp hb).2
          exact Prod.ext hab (Fin.castSucc_injective _ (h1.trans h2.symm)))
      simpa using this
    calc #(univ.filter fun l : ExtLoc Q C S T => Sum.inl (q, t) ∈ spread H τ l)
        ≤ #(A.image (fun kt => Sum.inl (q, kt.1, kt.2)) ∪ {Sum.inr (Sum.inr q)}) :=
          card_le_card hsub
      _ ≤ #(A.image (fun kt => (Sum.inl (q, kt.1, kt.2) : ExtLoc Q C S T))) + 1 :=
          card_union_le _ _
      _ ≤ #A + 1 := Nat.add_le_add_right card_image_le 1
      _ ≤ (r + 1) * (S + 1) + 1 := by nlinarith
  · let B : Finset (Q × Fin (S + 1)) := (univ.filter fun q => H j q ≠ 0) ×ˢ univ
    have hsub : (univ.filter fun l : ExtLoc Q C S T => Sum.inr (j, t) ∈ spread H τ l) ⊆
        B.image (fun qk => Sum.inl (qk.1, qk.2, t)) ∪ {Sum.inr (Sum.inl (j, t))} := by
      intro l hl
      have hl' := (mem_filter.mp hl).2
      rcases l with ⟨q, k, t'⟩ | ⟨j', t'⟩ | q'
      · simp only [spread, mem_insert, reduceCtorEq, mem_image, mem_filter, mem_univ, true_and,
          Sum.inr.injEq, Prod.mk.injEq, false_or] at hl'
        obtain ⟨j', ⟨hH, -⟩, rfl, rfl⟩ := hl'
        exact mem_union_left _ (mem_image.mpr ⟨(q, k),
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hH⟩, mem_univ _⟩, rfl⟩)
      · simp only [spread, mem_singleton, Sum.inr.injEq] at hl'
        rw [hl']
        exact mem_union_right _ (mem_singleton_self _)
      · simp [spread] at hl'
    have hB : #B ≤ r * (S + 1) := by
      rw [card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (hrow j)
    calc #(univ.filter fun l : ExtLoc Q C S T => Sum.inr (j, t) ∈ spread H τ l)
        ≤ #(B.image (fun qk => Sum.inl (qk.1, qk.2, t)) ∪ {Sum.inr (Sum.inl (j, t))}) :=
          card_le_card hsub
      _ ≤ #(B.image (fun qk => (Sum.inl (qk.1, qk.2, t) : ExtLoc Q C S T))) + 1 :=
          card_union_le _ _
      _ ≤ #B + 1 := Nat.add_le_add_right card_image_le 1
      _ ≤ (r + 1) * (S + 1) + 1 := by nlinarith

omit [DecidableEq Q] [DecidableEq C] in
/-- The number of locations of `T` rounds of extraction. -/
theorem card_extLoc (S T : ℕ) :
    Fintype.card (ExtLoc Q C S T) =
      Fintype.card Q * (S + 1) * T + Fintype.card C * T + Fintype.card Q := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The rate `(extK r S * p) ^ (1 / (c + 1))` of the spacetime pattern under circuit noise of
rate `p`. -/
noncomputable def extRate (r c S : ℕ) (p : ℝ) : ℝ :=
  ((extK r S : ℝ) * p) ^ ((1 : ℝ) / (c + 1))

theorem extRate_nonneg (r c S : ℕ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ extRate r c S p :=
  Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) _

theorem extRate_le_one (r c S : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : (extK r S : ℝ) * p ≤ 1) :
    extRate r c S p ≤ 1 :=
  Real.rpow_le_one (mul_nonneg (Nat.cast_nonneg _) hp) hp1 (by positivity)

theorem extRate_pow (r c S : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    extRate r c S p ^ (c + 1) = (extK r S : ℝ) * p := by
  unfold extRate
  rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (Nat.cast_nonneg _) hp)]
  have : (1 : ℝ) / (c + 1) * ((c + 1 : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp
  rw [this, Real.rpow_one]

/-- The circuit rate is strictly increasing in the physical rate. -/
theorem extRate_lt_extRate (r c S : ℕ) {p p' : ℝ} (hp : 0 ≤ p) (hpp : p < p') :
    extRate r c S p < extRate r c S p' := by
  unfold extRate
  have hK : (0 : ℝ) < extK r S := by unfold extK; positivity
  exact Real.rpow_lt_rpow (mul_nonneg hK.le hp) (mul_lt_mul_of_pos_left hpp hK) (by positivity)


/-- **Circuit-level decoding of an LDPC block with noisy syndrome extraction** (Gottesman
`1310.2984v3`, Sections 3–4: the Peierls bound applied to the errors left by a bounded-depth
syndrome-extraction circuit). Run `T` rounds of the extraction circuit of the checks of `P`
(each of weight at most `r`, each data qubit in at most `c` checks, schedule `τ` of depth `S`)
and a transversal readout, under circuit noise: the fault path `ω` of the locations is local
stochastic with rate `p`, and the faulty locations flip arbitrarily (an adversary choosing `x`
with probability `κ ω x`). Decode the physical detectors with a cluster-halving decoder of the
spacetime problem. Then the probability that the decoded readout has a logical error is at most
the Peierls bound of the spacetime problem (degree `(r + 1) max c 2`, the distance `d` of the
code) at the rate `extRate r c S p = (extK r S * p) ^ (1 / (c + 1))`. -/
theorem prob_logicalFail_circuit_le (P : DistProblem C O Q) (τ : C → Q → Fin S)
    {dec : Decoder (spacetime P T)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset (ExtLoc Q C S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (ExtLoc Q C S T) → (ExtLoc Q C S T → F2) → ℝ} (hκ0 : ∀ ω x, 0 ≤ κ ω x)
    (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p) (hp1 : (extK r S : ℝ) * p ≤ 1)
    (hr : 2 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt (extRate r c S p) < 1) :
    ∑ ω, ∑ x, (if P.L *ᵥ readout (restrictTo ω x) +
        stL P.L T *ᵥ dec.decode (physDet P.H τ (restrictTo ω x)) ≠ 0
        then w ω * κ ω x else 0) ≤
      (Fintype.card (Bit Q C T) : ℝ) / (Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt (extRate r c S p)) ^ d /
        (1 - 2 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt (extRate r c S p)) := by
  classical
  set E : Finset (ExtLoc Q C S T) → (ExtLoc Q C S T → F2) → Finset (Bit Q C T) :=
    fun ω x => F2.support (bitVec P.H τ (restrictTo ω x))
  let Bad : Finset (Bit Q C T) → Prop := fun Φ => (spacetime P T).L *ᵥ
    (F2.indicator Φ + dec.decode ((spacetime P T).H *ᵥ F2.indicator Φ)) ≠ 0
  have hevent : ∀ ω x, (P.L *ᵥ readout (restrictTo ω x) +
      stL P.L T *ᵥ dec.decode (physDet P.H τ (restrictTo ω x)) ≠ 0) ↔ Bad (E ω x) := by
    intro ω x
    simp only [Bad, E, F2.indicator_support, spacetime]
    rw [readout_eq P.H τ, ← stL_mulVec (C := C), physDet_eq, mulVec_add]
  have hsum : (∑ ω, ∑ x, (if P.L *ᵥ readout (restrictTo ω x) +
      stL P.L T *ᵥ dec.decode (physDet P.H τ (restrictTo ω x)) ≠ 0
      then w ω * κ ω x else 0)) = ∑ Φ with Bad Φ, inducedWeight w κ E Φ := by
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
  have hLS : IsLocalStochastic (inducedWeight w κ E) fun _ => extRate r c S p :=
    isLocalStochastic_inducedWeight hw hκ0 hκ1 (spread P.H τ)
      (fun ω x => support_bitVec_restrictTo_subset P.H τ ω x) (Nat.succ_pos c)
      (card_spread_le hcol τ) (mul_nonneg (Nat.cast_nonneg _) hp0)
      (fun b => by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_touch_le hrow τ b) hp0)
      (extRate_nonneg r c S hp0) (extRate_le_one r c S hp0 hp1) (extRate_pow r c S hp0).ge
  exact hdec.prob_logicalFail_le hΔ hΔ1 (distGE_spacetime hd T) hd1 hLS hr

end Extraction


/-! ## Part 4: stages of the multi-block computation -/

section Stages

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {S T N : ℕ}

/-- The spread of a location of stage `k`: the bits of stage `k` it can flip. -/
def stageSpread (H : Matrix C Q F2) (τ : C → Q → Fin S) :
    (Σ _ : Fin N, ExtLoc Q C S T) → Finset (Σ _ : Fin N, Bit Q C T) :=
  fun l => (spread H τ l.2).map (Function.Embedding.sigmaMk l.1)

/-- The flips of stage `k` realized on the fault path `ω`. -/
def stageConfig (ω : Finset (Σ _ : Fin N, ExtLoc Q C S T)) (x : (Σ _ : Fin N, ExtLoc Q C S T) → F2)
    (k : Fin N) : ExtLoc Q C S T → F2 :=
  fun l => if (⟨k, l⟩ : Σ _ : Fin N, ExtLoc Q C S T) ∈ ω then x ⟨k, l⟩ else 0

/-- The bits flipped in all stages when the fault path is `ω` and the adversary chooses `x`. -/
def stageBits (H : Matrix C Q F2) (τ : C → Q → Fin S) (ω : Finset (Σ _ : Fin N, ExtLoc Q C S T))
    (x : (Σ _ : Fin N, ExtLoc Q C S T) → F2) : Finset (Σ _ : Fin N, Bit Q C T) :=
  univ.sigma fun k => F2.support (bitVec H τ (stageConfig ω x k))

theorem stageBits_subset (H : Matrix C Q F2) (τ : C → Q → Fin S)
    (ω : Finset (Σ _ : Fin N, ExtLoc Q C S T)) (x : (Σ _ : Fin N, ExtLoc Q C S T) → F2) :
    stageBits H τ ω x ⊆ eventFaultPath (stageSpread H τ) ω := by
  intro b hb
  obtain ⟨k, b⟩ := b
  have hb' : b ∈ F2.support (bitVec H τ (stageConfig ω x k)) := by
    simpa [stageBits] using hb
  obtain ⟨l, hl, hbl⟩ := mem_eventFaultPath.mp (support_bitVec_subset H τ _ hb')
  rw [F2.mem_support] at hl
  have hlω : (⟨k, l⟩ : Σ _ : Fin N, ExtLoc Q C S T) ∈ ω := by
    by_contra h
    exact hl (by simp [stageConfig, h])
  exact mem_eventFaultPath.mpr ⟨⟨k, l⟩, hlω, mem_map.mpr ⟨b, hbl, rfl⟩⟩

omit [Fintype Q] in
theorem card_stageSpread_le {H : Matrix C Q F2} {c : ℕ} (hcol : ∀ q, hammingNorm (H.col q) ≤ c)
    (τ : C → Q → Fin S) (l : Σ _ : Fin N, ExtLoc Q C S T) : #(stageSpread H τ l) ≤ c + 1 := by
  rw [stageSpread, card_map]
  exact card_spread_le hcol τ l.2

theorem card_stageTouch_le {H : Matrix C Q F2} {r : ℕ} (hrow : ∀ j, hammingNorm (H.row j) ≤ r)
    (τ : C → Q → Fin S) (b : Σ _ : Fin N, Bit Q C T) :
    #(univ.filter fun l : Σ _ : Fin N, ExtLoc Q C S T => b ∈ stageSpread H τ l) ≤ extK r S := by
  obtain ⟨k, b⟩ := b
  have hmem : ∀ l : Σ _ : Fin N, ExtLoc Q C S T,
      (⟨k, b⟩ : Σ _ : Fin N, Bit Q C T) ∈ stageSpread H τ l → l.1 = k ∧ b ∈ spread H τ l.2 := by
    rintro ⟨k', l⟩ h
    obtain ⟨a, ha, hak⟩ := mem_map.mp h
    rw [Function.Embedding.sigmaMk, Function.Embedding.coeFn_mk, Sigma.mk.inj_iff] at hak
    obtain ⟨rfl, hab⟩ := hak
    exact ⟨rfl, eq_of_heq hab ▸ ha⟩
  refine (card_le_card_of_injOn (fun l : Σ _ : Fin N, ExtLoc Q C S T => l.2) ?_ ?_).trans
    (card_touch_le hrow τ b)
  · intro l hl
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (hmem l (mem_filter.mp hl).2).2⟩)
  · intro l hl l' hl' hll
    have h1 := (hmem l (mem_filter.mp hl).2).1
    have h2 := (hmem l' (mem_filter.mp hl').2).1
    exact Sigma.ext (h1.trans h2.symm) (heq_of_eq hll)

/-- **Circuit noise on all stages gives local stochastic bit flips** at the rate
`extRate r c S p`. -/
theorem isLocalStochastic_stageBits {H : Matrix C Q F2} {r c : ℕ}
    (hrow : ∀ j, hammingNorm (H.row j) ≤ r) (hcol : ∀ q, hammingNorm (H.col q) ≤ c)
    (τ : C → Q → Fin S) {w : Finset (Σ _ : Fin N, ExtLoc Q C S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (Σ _ : Fin N, ExtLoc Q C S T) → ((Σ _ : Fin N, ExtLoc Q C S T) → F2) → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p)
    (hp1 : (extK r S : ℝ) * p ≤ 1) :
    IsLocalStochastic (inducedWeight w κ (stageBits H τ)) fun _ => extRate r c S p :=
  isLocalStochastic_inducedWeight hw hκ0 hκ1 (stageSpread H τ) (stageBits_subset H τ)
    (Nat.succ_pos c) (card_stageSpread_le hcol τ) (mul_nonneg (Nat.cast_nonneg _) hp0)
    (fun b => by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_stageTouch_le hrow τ b) hp0)
    (extRate_nonneg r c S hp0) (extRate_le_one r c S hp0 hp1) (extRate_pow r c S hp0).ge

end Stages

/-! ## Part 5: the constant-overhead threshold for circuit noise -/

section Family

open ConstantOverhead

variable (F : GoodLDPCFamily)

/-- **The spacetime family**: `T` rounds of noisy syndrome extraction and a transversal readout
of the blocks of a constant-rate LDPC family `F` (Gottesman `1310.2984v3`, Sections 4–5). The
block length, rate and distance are those of `F`; the checks have weight at most `r + 2`, every
bit is in at most `max c 2` detectors, and a block-round has at most
`(T + 1) (C_v + C_c) n` bits when `F` has at most `C_c n` checks. -/
noncomputable def spacetimeFamily [∀ m, DecidableEq (F.Con m)] (T : ℕ) {C_c : ℝ} (hC_c : 0 ≤ C_c)
    (hcon : ∀ m, (Fintype.card (F.Con m) : ℝ) ≤ C_c * F.n m) : GoodLDPCFamily where
  Con m := F.Con m × Fin (T + 1)
  Obs := F.Obs
  ι m := Bit (F.ι m) (F.Con m) T
  instFintypeCon _ := inferInstance
  instFintypeObs := F.instFintypeObs
  instFintypeIota _ := inferInstance
  instDecEqIota _ := inferInstance
  problem m := spacetime (F.problem m) T
  n := F.n
  k := F.k
  d := F.d
  r := F.r + 2
  c := max F.c 2
  hrow m j := hammingNorm_stH_row_le (F.hrow m) T j
  hcol m v := hammingNorm_stH_col_le (F.hcol m) T v
  Δ := (F.r + 1) * max F.c 2
  hΔ_pos := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  hrc_le := le_of_eq (by rw [show F.r + 2 - 1 = F.r + 1 by omega])
  C_v := (T + 1) * (F.C_v + C_c)
  hCv_pos := by have := F.hCv_pos; positivity
  card_le m := by
    rw [card_bit]
    push_cast
    have h1 := F.card_le m
    have h2 := hcon m
    have hT : (T : ℝ) ≤ T + 1 := by linarith
    have hc0 : (0 : ℝ) ≤ Fintype.card (F.Con m) := Nat.cast_nonneg _
    nlinarith
  dist_ge m := distGE_spacetime (F.dist_ge m) T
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

/-- The degree bound of the spacetime family. -/
def spacetimeΔ : ℕ := (F.r + 1) * max F.c 2

/-- **The circuit-level threshold** `p_th^circ = p_th(Δ') ^ (c + 1) / extK r S` with
`Δ' = (r + 1) max c 2` and `p_th(Δ) = (2 e Δ)⁻²` the Peierls threshold: below it, the spacetime
pattern left by the extraction circuit is below the Peierls threshold of the spacetime family. -/
noncomputable def circuitThreshold (S : ℕ) : ℝ :=
  peierlsThreshold (spacetimeΔ F) ^ (F.c + 1) / extK F.r S

theorem spacetimeΔ_pos : 1 ≤ spacetimeΔ F :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by have := le_max_right F.c 2; omega))

theorem circuitThreshold_pos (S : ℕ) : 0 < circuitThreshold F S := by
  unfold circuitThreshold extK
  have := peierlsThreshold_pos (spacetimeΔ_pos F)
  positivity

/-- Below the circuit-level threshold the spacetime rate is below the Peierls threshold, and the
rate of faults on any one bit is at most one. -/
theorem extRate_lt_of_lt_circuitThreshold {S : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < circuitThreshold F S) :
    extRate F.r F.c S p < peierlsThreshold (spacetimeΔ F) ∧ (extK F.r S : ℝ) * p ≤ 1 := by
  have hpth := peierlsThreshold_pos (spacetimeΔ_pos F)
  have hK : (0 : ℝ) < extK F.r S := by unfold extK; positivity
  have hpth1 : peierlsThreshold (spacetimeΔ F) ≤ 1 := by
    unfold peierlsThreshold
    have hΔ : (1 : ℝ) ≤ spacetimeΔ F := by exact_mod_cast spacetimeΔ_pos F
    have he : (2 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (1 : ℝ) ≤ (2 * Real.exp 1 * spacetimeΔ F) ^ 2 := by
      have : (1 : ℝ) ≤ 2 * Real.exp 1 * spacetimeΔ F := by nlinarith
      nlinarith
    exact inv_le_one_of_one_le₀ h1
  have hpow1 : peierlsThreshold (spacetimeΔ F) ^ (F.c + 1) ≤ 1 :=
    pow_le_one₀ hpth.le hpth1
  have hKp : (extK F.r S : ℝ) * p < peierlsThreshold (spacetimeΔ F) ^ (F.c + 1) := by
    unfold circuitThreshold at hp
    rwa [lt_div_iff₀ hK, mul_comm] at hp
  refine ⟨?_, hKp.le.trans hpow1⟩
  unfold extRate
  calc ((extK F.r S : ℝ) * p) ^ ((1 : ℝ) / (F.c + 1))
      < (peierlsThreshold (spacetimeΔ F) ^ (F.c + 1)) ^ ((1 : ℝ) / (F.c + 1)) :=
        Real.rpow_lt_rpow (mul_nonneg hK.le hp0) hKp (by positivity)
    _ = peierlsThreshold (spacetimeΔ F) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpth.le]
        have : ((F.c + 1 : ℕ) : ℝ) * ((1 : ℝ) / (F.c + 1)) = 1 := by
          push_cast
          field_simp
        rw [this, Real.rpow_one]

variable {F}

/-- **One block-round under circuit noise** (Gottesman `1310.2984v3`, Sections 3–4): `T` noisy
rounds of syndrome extraction with a schedule of depth `S` and a transversal readout of block
`m`, with circuit noise of rate `p` and arbitrary faults, decoded by a cluster-halving decoder of
the spacetime problem, fail with probability at most the Peierls block bound of the spacetime
family at the rate `extRate r c S p`. -/
theorem blockFail_circuit_le [∀ m, DecidableEq (F.Con m)] (T : ℕ) {C_c : ℝ} (hC_c : 0 ≤ C_c)
    (hcon : ∀ m, (Fintype.card (F.Con m) : ℝ) ≤ C_c * F.n m) (m : ℕ) {S : ℕ}
    (τ : F.Con m → F.ι m → Fin S)
    {dec : Decoder ((spacetimeFamily F T hC_c hcon).problem m)} (hdec : dec.IsClusterHalving)
    {w : Finset (ExtLoc (F.ι m) (F.Con m) S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (ExtLoc (F.ι m) (F.Con m) S T) → (ExtLoc (F.ι m) (F.Con m) S T → F2) → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p)
    (hp : p < circuitThreshold F S) :
    ∑ ω, ∑ x, (if (F.problem m).L *ᵥ readout (restrictTo ω x) +
        stL (F.problem m).L T *ᵥ dec.decode (physDet (F.problem m).H τ (restrictTo ω x)) ≠ 0
        then w ω * κ ω x else 0) ≤
      (spacetimeFamily F T hC_c hcon).blockFail m (extRate F.r F.c S p) := by
  obtain ⟨hlt, hK1⟩ := extRate_lt_of_lt_circuitThreshold F hp0 hp
  have hq0 := extRate_nonneg F.r F.c S hp0
  have hr : peierlsRatio (spacetimeΔ F) (extRate F.r F.c S p) < 1 :=
    (peierlsRatio_lt_one_iff (spacetimeΔ_pos F) hq0).mpr hlt
  have h := prob_logicalFail_circuit_le (F.problem m) τ hdec (F.hrow m) (F.hcol m)
    (F.dist_ge m) (F.hd_pos m) hw hκ0 hκ1 hp0 hK1 hr
  refine h.trans ?_
  exact peierlsBlockFail_mono_vol (d := F.d m) ((spacetimeFamily F T hC_c hcon).card_le m)
    (spacetimeΔ_pos F) hq0 hlt


/-- **Gottesman's constant-overhead theorem with noisy LDPC syndrome extraction** (Gottesman
`1310.2984v3`, Main Theorem, Sections 3–5, with the bounded-depth syndrome-extraction circuits of
Section 4 in place of ideal decoding). Let `F` be a constant-rate LDPC family of super-logarithmic
distance, with at most `C_c n` checks per block; every block-round is `T` noisy rounds of
syndrome extraction with schedules of depth `S` and a transversal readout. Below the
circuit-level threshold `circuitThreshold F S > 0`, for every polynomial depth `D ≤ A W ^ β` and
every target `ε > 0`, all sufficiently wide circuits have a block size `m` with spatial overhead
at most `2 κ / R` such that every `(B × D)`-stage protocol that is exact when every block-round
avoids the bad clusters is within total variation `ε` of ideal under **circuit noise**: local
stochastic faults of rate `p` on the locations of the extraction circuits, with arbitrary
(adversarially chosen) faulty operations. -/
theorem circuit_constant_overhead_threshold [∀ m, DecidableEq (F.Con m)] (T S : ℕ) {C_c : ℝ}
    (hC_c : 0 ≤ C_c) (hcon : ∀ m, (Fintype.card (F.Con m) : ℝ) ≤ C_c * F.n m) {κ : ℕ}
    {p A β ε : ℝ} (hp0 : 0 ≤ p) (hp : p < circuitThreshold F S) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧ ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m : ℕ, F.k m ≤ W ∧ (F.physQubits κ m W : ℝ) ≤ (2 * (κ : ℝ) / F.R) * (W : ℝ) ∧
        (spacetimeFamily F T hC_c hcon).totalFail m W D (extRate F.r F.c S p) ≤ ε ∧
        ∀ (τ : F.Con m → F.ι m → Fin S) {Out : Type} [Fintype Out]
          (runComposed : Finset (Σ _ : Fin ((spacetimeFamily F T hC_c hcon).numBlocks m W * D),
            Bit (F.ι m) (F.Con m) T) → ComposableFT.OptionOutLaw Out)
          (ideal : Out → ℝ),
          (∀ E, (∀ k : Fin ((spacetimeFamily F T hC_c hcon).numBlocks m W * D),
              ((spacetimeFamily F T hC_c hcon).blockBad m).Avoiding
                (ComposableFT.restrictStage k E)) →
            runComposed E = ComposableFT.liftIdeal ideal) →
          (∀ E, IsProbDist (runComposed E)) → IsProbDist ideal →
          ∀ {w : Finset (Σ _ : Fin ((spacetimeFamily F T hC_c hcon).numBlocks m W * D),
              ExtLoc (F.ι m) (F.Con m) S T) → ℝ},
            IsLocalStochastic w (fun _ => p) →
          ∀ {κ' : Finset (Σ _ : Fin ((spacetimeFamily F T hC_c hcon).numBlocks m W * D),
              ExtLoc (F.ι m) (F.Con m) S T) →
              ((Σ _ : Fin ((spacetimeFamily F T hC_c hcon).numBlocks m W * D),
                ExtLoc (F.ι m) (F.Con m) S T) → F2) → ℝ},
            (∀ ω x, 0 ≤ κ' ω x) → (∀ ω, ∑ x, κ' ω x = 1) →
            ComposableFT.tvDist
              (ComposableFT.mixedLaw (inducedWeight w κ' (stageBits (F.problem m).H τ))
                runComposed)
              (ComposableFT.liftIdeal ideal) ≤ ε := by
  obtain ⟨hlt, hK1⟩ := extRate_lt_of_lt_circuitThreshold F hp0 hp
  have hq0 := extRate_nonneg F.r F.c S hp0
  obtain ⟨W₀, hW₀, hmain⟩ := gottesman_constant_overhead_threshold
    (spacetimeFamily F T hC_c hcon) (κ := κ) hq0 hlt hA hβ hε
  refine ⟨W₀, hW₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hfail, hphys, -⟩ := hmain W D hW hD
  refine ⟨m, hk, hphys, hfail, fun τ Out _ run ideal hstages hrun hideal w hw κ' hκ0 hκ1 => ?_⟩
  have hLS := isLocalStochastic_stageBits (N := (spacetimeFamily F T hC_c hcon).numBlocks m W * D)
    (F.hrow m) (F.hcol m) τ hw hκ0 hκ1 hp0 hK1
  exact ((spacetimeFamily F T hC_c hcon).multiBlock_faultTolerant_tv_le m W D hstages hrun hideal
    hLS hq0 hlt).2.trans hfail

/-- The circuit-level threshold is positive: the theorem above is not vacuous. -/
theorem exists_pos_lt_circuitThreshold (S : ℕ) : ∃ p : ℝ, 0 < p ∧ p < circuitThreshold F S :=
  ⟨circuitThreshold F S / 2, by have := circuitThreshold_pos F S; positivity,
    by have := circuitThreshold_pos F S; linarith⟩

end Family

/-! ## Part 6: logical gates supplied by ancilla factories -/

section Factories

open AncillaFactory

/-- **Union bound for independent parts.** If a run of two independent parts fails only when the
first part fails (`A`) or the second part fails (`B`), the failure probability is at most the sum
of the two. -/
theorem sum_prod_fail_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] {v₁ : Ω₁ → ℝ} {v₂ : Ω₂ → ℝ}
    (h₁ : ∀ a, 0 ≤ v₁ a) (h₂ : ∀ b, 0 ≤ v₂ b) (hs₁ : ∑ a, v₁ a = 1) (hs₂ : ∑ b, v₂ b = 1)
    (Fail : Ω₁ → Ω₂ → Prop) [∀ a b, Decidable (Fail a b)] (A : Ω₁ → Prop) (B : Ω₂ → Prop)
    [DecidablePred A] [DecidablePred B] (hF : ∀ a b, Fail a b → A a ∨ B b) :
    ∑ a, ∑ b, (if Fail a b then v₁ a * v₂ b else 0) ≤
      ∑ a with A a, v₁ a + ∑ b with B b, v₂ b := by
  have hterm : ∀ a b, (if Fail a b then v₁ a * v₂ b else 0) ≤
      (if A a then v₁ a * v₂ b else 0) + (if B b then v₁ a * v₂ b else 0) := by
    intro a b
    have h0 := mul_nonneg (h₁ a) (h₂ b)
    by_cases hf : Fail a b
    · rw [ite_eq_left hf]
      rcases hF a b hf with ha | hb
      · rw [ite_eq_left ha]
        split_ifs <;> linarith
      · rw [ite_eq_left hb]
        split_ifs <;> linarith
    · rw [ite_eq_right hf]
      split_ifs <;> linarith
  calc ∑ a, ∑ b, (if Fail a b then v₁ a * v₂ b else 0)
      ≤ ∑ a, ∑ b, ((if A a then v₁ a * v₂ b else 0) + (if B b then v₁ a * v₂ b else 0)) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => hterm a b
    _ = ∑ a with A a, v₁ a + ∑ b with B b, v₂ b := by
        simp only [sum_add_distrib]
        congr 1
        · rw [sum_filter]
          refine sum_congr rfl fun a _ => ?_
          split_ifs
          · rw [← mul_sum, hs₂, mul_one]
          · simp
        · rw [sum_comm, sum_filter]
          refine sum_congr rfl fun b _ => ?_
          split_ifs
          · rw [← sum_mul, hs₁, one_mul]
          · simp

/-- A factory run serves its gate badly: no attempt is accepted, or the delivered ancilla is
bad. -/
def ServesBadly {r : ℕ} (ω : Fin r → Outcome) : Prop := ¬ Succeeds ω ∨ DeliversBad ω

instance {r : ℕ} (ω : Fin r → Outcome) : Decidable (ServesBadly ω) := by
  unfold ServesBadly; infer_instance

/-- **Supplying `G` gates from factories** (Gottesman, Section 16.1; Knill, *Quantum computing
with realistically noisy devices*): if each of `G` gates consumes an ancilla delivered by an
independent repeat-until-success factory of `r` attempts, each accepted with probability at least
`a` and delivering a bad ancilla with probability at most `ε` (`IsFactory`), some gate is served
badly with probability at most `G ((1 - a) ^ r + ε)`. -/
theorem prob_exists_servesBadly_le {G r : ℕ} {q : Fin G → Fin r → Outcome → ℝ} {a ε : ℝ}
    (hq : ∀ g i, IsFactory (q g i) a ε) (hε : 0 ≤ ε) :
    ∑ ω with ∃ g, ServesBadly (ω g), runWeight (fun g => runWeight (q g)) ω ≤
      G * ((1 - a) ^ r + ε) := by
  have hq1 : ∀ g, ∑ o, runWeight (q g) o = 1 := fun g => sum_runWeight fun i => (hq g i).sum_eq_one
  have hq0 : ∀ g o, 0 ≤ runWeight (q g) o := fun g o =>
    runWeight_nonneg (fun i => (hq g i).nonneg) o
  have hone : ∀ g, ∑ o with ServesBadly o, runWeight (q g) o ≤ (1 - a) ^ r + ε := by
    intro g
    calc ∑ o with ServesBadly o, runWeight (q g) o
        ≤ ∑ o with ¬ Succeeds o, runWeight (q g) o +
            ∑ o with DeliversBad o, runWeight (q g) o := by
          rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
          refine sum_le_sum fun o _ => ?_
          unfold ServesBadly
          have := hq0 g o
          split_ifs <;> first | linarith | (exfalso; tauto)
      _ ≤ (1 - a) ^ r + ε :=
          add_le_add (prob_not_succeeds_le (hq g)) (prob_deliversBad_le' (hq g) hε)
  have hmarg : ∀ g, ∑ ω with ServesBadly (ω g), runWeight (fun g => runWeight (q g)) ω ≤
      (1 - a) ^ r + ε := by
    intro g
    rw [sum_runWeight_of_iff _ (fun i o => i = g → ServesBadly o) _ fun ω => by
      constructor
      · intro h i hi; subst hi; exact h
      · intro h; exact h g rfl]
    rw [prod_eq_single g]
    · simpa using hone g
    · intro i _ hi
      rw [filter_true_of_mem fun o _ h => absurd h hi]
      exact hq1 i
    · intro h; exact absurd (mem_univ g) h
  calc ∑ ω with ∃ g, ServesBadly (ω g), runWeight (fun g => runWeight (q g)) ω
      ≤ ∑ g, ∑ ω with ServesBadly (ω g), runWeight (fun g => runWeight (q g)) ω := by
        rw [sum_filter]
        simp_rw [sum_filter]
        rw [sum_comm]
        refine sum_le_sum fun ω _ => ?_
        split_ifs with h
        · obtain ⟨g, hg⟩ := h
          exact single_le_sum (f := fun g => if ServesBadly (ω g) then
            runWeight (fun g => runWeight (q g)) ω else 0)
            (fun g _ => by split_ifs; exacts [runWeight_nonneg (fun g o => hq0 g o) ω, le_rfl])
            (mem_univ g) |>.trans' (by rw [ite_eq_left hg])
        · exact sum_nonneg fun g _ => by
            split_ifs; exacts [runWeight_nonneg (fun g o => hq0 g o) ω, le_rfl]
    _ ≤ ∑ _g : Fin G, ((1 - a) ^ r + ε) := sum_le_sum fun g _ => hmarg g
    _ = G * ((1 - a) ^ r + ε) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]


/-- **Constant overhead with logical gates from ancilla factories** (Gottesman `1310.2984v3`,
Sections 5–6: the gates that the LDPC blocks do not implement directly are teleported in with
ancillas prepared by separate fault-tolerant factories; Gottesman's book, Section 16.1, for the
factories). Assume, for all sufficiently wide circuits of width `W`, that the factories use at
most `N_f W ≤ η W` qubits and that the `G W` ancillas they supply, each by repeat-until-success
with `r W` attempts of acceptance at least `a` and output error at most `ε_f W`, fail with total
probability `G W ((1 - a) ^ r W + ε_f W) ≤ ε / 2`. Then below the circuit-level threshold, every
sufficiently wide polynomial-depth circuit runs with spatial overhead at most `2 κ / R + η` and
fails with probability at most `ε`: the LDPC part (circuit noise on the extraction circuits)
and the factory part (independent of it) fail with probability at most `ε / 2` each.

This is the probabilistic part of the statement. Two facts about the protocol are premises in the
conclusion and are not derived here from a circuit:

* `Bad`, the failure of the LDPC part, has probability at most `totalFail`;
* **soundness of the teleported gates**: the protocol fails (`Fail`) only if `Bad` occurs or some
  gate is served badly by its factories (`ServesBadly`).

The existence of factories of this size and quality (`hfact`, `hN`) is a hypothesis as well.
Soundness of teleportation is proved in a separate model, with other noise assumptions, in
`ConstantOverheadTeleport.run_eq_of_good` and
`ConstantOverheadTeleport.teleported_computation_threshold`; the two are not connected.
`ConstantOverheadProtocol.constant_overhead_teleported` has neither of the two premises. -/
theorem constant_overhead_with_factories {F : ConstantOverhead.GoodLDPCFamily}
    [∀ m, DecidableEq (F.Con m)] (T S : ℕ) {C_c : ℝ}
    (hC_c : 0 ≤ C_c) (hcon : ∀ m, (Fintype.card (F.Con m) : ℝ) ≤ C_c * F.n m) {κ : ℕ}
    {p A β ε η a : ℝ} (hp0 : 0 ≤ p) (hp : p < circuitThreshold F S) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hε : 0 < ε) {G r N_f : ℕ → ℕ} {ε_f : ℕ → ℝ} (hε_f : ∀ W, 0 ≤ ε_f W)
    (hfact : ∀ᶠ W in Filter.atTop, (G W : ℝ) * ((1 - a) ^ r W + ε_f W) ≤ ε / 2)
    (hN : ∀ᶠ W in Filter.atTop, (N_f W : ℝ) ≤ η * W) :
    ∃ W₀ : ℕ, ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m : ℕ, F.k m ≤ W ∧
        (F.physQubits κ m W : ℝ) + N_f W ≤ (2 * (κ : ℝ) / F.R + η) * W ∧
        ∀ {Ω : Type} [Fintype Ω] (v : Ω → ℝ) (Bad : Ω → Prop) [DecidablePred Bad]
          (q : Fin (G W) → Fin (r W) → Outcome → ℝ)
          (Fail : Ω → (Fin (G W) → Fin (r W) → Outcome) → Prop) [∀ x y, Decidable (Fail x y)],
          (∀ x, 0 ≤ v x) → ∑ x, v x = 1 →
          ∑ x with Bad x, v x ≤
            (spacetimeFamily F T hC_c hcon).totalFail m W D (extRate F.r F.c S p) →
          (∀ g i, IsFactory (q g i) a (ε_f W)) →
          (∀ x y, Fail x y → Bad x ∨ ∃ g, ServesBadly (y g)) →
          ∑ x, ∑ y, (if Fail x y then v x * runWeight (fun g => runWeight (q g)) y else 0) ≤
            ε := by
  obtain ⟨W₀, -, hmain⟩ := circuit_constant_overhead_threshold (F := F) T S hC_c hcon (κ := κ)
    hp0 hp hA hβ (half_pos hε)
  obtain ⟨W₁, hW₁⟩ := Filter.eventually_atTop.mp (hfact.and hN)
  refine ⟨max W₀ W₁, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hphys, hfail, -⟩ := hmain W D (le_of_max_le_left hW) hD
  obtain ⟨hf, hNW⟩ := hW₁ W (le_of_max_le_right hW)
  refine ⟨m, hk, by linarith, fun {Ω} _ v Bad _ q Fail _ hv0 hv1 hBad hq hF => ?_⟩
  have hq0 : ∀ y, 0 ≤ runWeight (fun g => runWeight (q g)) y :=
    runWeight_nonneg fun g o => runWeight_nonneg (fun i => (hq g i).nonneg) o
  have hq1 : ∑ y, runWeight (fun g => runWeight (q g)) y = 1 :=
    sum_runWeight fun g => sum_runWeight fun i => (hq g i).sum_eq_one
  have hu := sum_prod_fail_le hv0 hq0 hv1 hq1 Fail Bad (fun y => ∃ g, ServesBadly (y g)) hF
  have hfac := prob_exists_servesBadly_le hq (hε_f W)
  linarith

end Factories

end ConstantOverheadCircuit
