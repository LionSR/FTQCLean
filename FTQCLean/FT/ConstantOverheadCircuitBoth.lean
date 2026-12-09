/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadMemoryHandoff

/-!
# Interleaved extraction of both check types under one circuit-noise law

`FTQCLean.FT.ConstantOverheadCircuit` models one sector: the bit flips seen by one check matrix,
with bit-valued faults. A CSS code is protected by measuring its `X`-checks and its `Z`-checks in
one extraction circuit, and a fault at a location of that circuit is a Pauli operator, with an
`X`-part and a `Z`-part. This file models one such interleaved circuit and derives the bit
patterns of **both** sectors from one local stochastic law on its locations.

## The circuit

Following Gottesman (`arXiv:1310.2984v3`, `References/arXiv/1310.2984/src/main.tex`, line 432:
"a single ancilla qubit for each syndrome bit and … the same set of controlled-Pauli gates all
controlled by that ancilla qubit"; for an `(r, c)`-LDPC code "the error can never propagate to
more than `r` physical qubits") and Fawzi–Grospellier–Leverrier (`arXiv:1808.03821`,
`References/arXiv/1808.03821/src/main.tex`, the error correction cycle of Section 2.5,
lines 463–465: a Hadamard on a fresh ancilla, a controlled-`X` or controlled-`Z` gate from the
ancilla to every qubit of the generator, a Hadamard and a measurement), every check `j` has one
ancilla prepared in `|+⟩`, which controls a gate with each data qubit `q` of `j` at the time step
`τ j q < S` of the round, and is measured in the `X` basis. The gate is a `CNOT` for an
`X`-check and a `CZ` for a `Z`-check. The Heisenberg action of these gates on Paulis is

* `CNOT` (control `a`, target `b`): `X_a ↦ X_a X_b`, `Z_b ↦ Z_a Z_b`, `Z_a` and `X_b` fixed;
* `CZ`: `X_a ↦ X_a Z_b`, `X_b ↦ Z_a X_b`, `Z_a` and `Z_b` fixed.

Hence, for the `Z`-errors of the data (the sector decoded with the `X`-checks):

* a `Z` on data qubit `q` before the `CNOT` of an `X`-check `j` is copied onto the ancilla of
  `j`, where it flips the `X`-measurement (`Z_b ↦ Z_a Z_b`): the data flips of the one-sector
  model, with the `X`-checks as checks;
* a `Z` on the ancilla of an `X`-check flips its outcome and spreads nowhere;
* an `X` on the ancilla of a `Z`-check `j'` before step `k'` puts a `Z` on every data qubit `q`
  of `j'` whose `CZ` is at a step `τ' j' q ≥ k'` (`X_a ↦ X_a Z_b`), just after that step (a
  *hook* error); from there it flips the `X`-checks of `q` whose `CNOT` comes later;
* nothing else produces `Z` on the data or flips an `X`-check outcome.

The `X`-errors of the data (decoded with the `Z`-checks) are symmetric: a data `X` before the
`CZ` of a `Z`-check flips its outcome (`X_b ↦ Z_a X_b`), the `Z`-part of a `Z`-check ancilla
flips its outcome, and the `X`-part of an `X`-check ancilla hooks `X` onto the data of the check
at the later `CNOT`s (`X_a ↦ X_a X_b`). The closure is one step deep: a hook error on the data
only meets controlled gates as a target, where it reaches an ancilla as an outcome flip of its
own sector and goes no further.

## The model

* `SecLoc Q C C' S T`: the locations of `T` rounds seen from one sector with checks `C` (its
  own) and `C'` (the other type): data qubit `q` before step `k ≤ S` of round `t`, the ancilla of
  a check before step `k` of round `t` (`k = S`: its measurement; `k = 0` includes its
  preparation), and the final transversal readout of `q`. `BothLoc Q CX CZ S T` is the instance
  with own checks `CX`; the `X`-sector reads it through `swapLoc`.
* `sectorConfig H' τ' y`: the flips of the one-sector model (`ConstantOverheadCircuit.ExtLoc`)
  produced by the bits `y` of one sector: the data flips plus the hook flips (`hookSum`), the
  ancilla flips summed over the steps, and the readout flips. The bit pattern of a sector is
  `bitVec H τ (sectorConfig H' τ' y)`: the circuit's detectors and readout are those of the
  spacetime problem of that sector (`ConstantOverheadCircuit.physDet_eq`).
* `sectorPart`: the part of a Pauli fault `(x, z)` seen by a sector: the sector's own part on
  the data and the readout, `z` on its own ancillas, `x` on the other type's ancillas.
* `BothSample`: the sample space of a fault path on the locations of `N` stages and the Pauli
  faults chosen at them.
* `zStageBits`, `xStageBits`: the bit patterns of the two sectors on `N` stages, from the same
  fault path and the same adversarial Pauli faults.

## Main statements

* `support_bitVec_sectorConfig_subset`, `card_sectorSpread_le`, `card_sectorTouch_le`: a fault
  spreads onto at most `(r' + 1) (c + 1)` bits of its sector, and every bit is in the spread of
  at most `bothK r c' S = (r + 1) (c' + 1) (S + 1) + 1` locations (`r`, `c`: the row and column
  weights of the sector's checks; `r'`, `c'`: those of the other type).
* `bitVec_sectorConfig_liftExt`: the one-sector model is the restriction of the interleaved
  model to faults without hooks (`liftExt`).
* `isLocalStochastic_secStageBits`: bounded spreading for one sector, by
  `ConstantOverheadCircuit.isLocalStochastic_inducedWeight`.
* `isLocalStochasticSet_both`: **under one local stochastic law of rate `p` on the locations
  and one adversarial kernel choosing Pauli faults, the stage bits of both sectors are local
  stochastic on the same sample space**, at the rates `ρ_Z` and `ρ_X` whenever
  `bothK r_X c_Z S · p ≤ ρ_Z ^ ((r_Z + 1) (c_X + 1))` and
  `bothK r_Z c_X S · p ≤ ρ_X ^ ((r_X + 1) (c_Z + 1))`. No independence between the sectors is
  claimed or needed.

**Scope restriction (locations and readout):** every location may fail; data idling between
steps and the gate faults are the data locations and the ancilla locations of the step, and the
preparation and measurement of an ancilla are its first and last locations; a faulty two-qubit
gate is modelled by the faults of its two qubits after the gate. The final transversal readout
is given both a `Z`-error bit and an `X`-error bit, although one physical readout reads one
basis; the memory theorems do not use the readout bits. The schedule is not required to be
valid (two gates on one qubit at one step); the model is a definition for any schedule.
-/

open Finset Matrix

namespace ConstantOverheadCircuitBoth

open ConstantOverheadCircuit SmallSetFlip CircuitMemory

/-! ## One sector of the interleaved circuit -/

section Sector

variable {Q C C' : Type*} [Fintype Q] [Fintype C] [Fintype C'] [DecidableEq Q] [DecidableEq C]
  [DecidableEq C'] {S T : ℕ}

/-- The locations of `T` rounds of interleaved extraction, seen from the sector with checks `C`:
`inl (q, k, t)` is data qubit `q` before step `k` of round `t`, `inr (inl (inl j, k, t))` the
ancilla of the own check `j` before step `k` of round `t` (`k = S`: its measurement),
`inr (inl (inr j', k, t))` the ancilla of the check `j'` of the other type, and `inr (inr q)` the
final readout of `q`. -/
abbrev SecLoc (Q C C' : Type*) (S T : ℕ) : Type _ :=
  (Q × Fin (S + 1) × Fin T) ⊕ ((C ⊕ C') × Fin (S + 1) × Fin T) ⊕ Q

/-- Decidable equality of the locations, named so that instance search on the fault
configurations of many stages stays within its size limit. -/
instance instDecidableEqSecLoc : DecidableEq (SecLoc Q C C' S T) :=
  inferInstanceAs (DecidableEq ((Q × Fin (S + 1) × Fin T) ⊕ ((C ⊕ C') × Fin (S + 1) × Fin T) ⊕ Q))

/-- The faults chosen at the locations of `N` stages, named for the same reason. -/
instance instFintypeSecLocFault {N : ℕ} {V : Type*} [Fintype V] :
    Fintype ((Σ _ : Fin N, SecLoc Q C C' S T) → V) :=
  inferInstance

/-- The hook flips arriving on data qubit `q` just before step `k` of round `t`: the ancilla of a
check `j'` of the other type on `q`, faulty before step `k' ≤ τ' j' q`, puts a flip on `q` just
after the gate at step `τ' j' q`. -/
def hookSum (H' : Matrix C' Q F2) (τ' : C' → Q → Fin S) (y : SecLoc Q C C' S T → F2) (q : Q)
    (k : Fin (S + 1)) (t : Fin T) : F2 :=
  ∑ j', H' j' q * if (τ' j' q).succ = k then
    ∑ k' with k'.val ≤ (τ' j' q).val, y (.inr (.inl (.inr j', k', t))) else 0

/-- **The flips of one sector in the one-sector model**: the data flips plus the hook flips, the
outcome flips of the own ancillas (a flip at any step reaches the measurement), and the readout
flips. -/
def sectorConfig (H' : Matrix C' Q F2) (τ' : C' → Q → Fin S) (y : SecLoc Q C C' S T → F2) :
    ExtLoc Q C S T → F2
  | .inl (q, k, t) => y (.inl (q, k, t)) + hookSum H' τ' y q k t
  | .inr (.inl (j, t)) => ∑ k, y (.inr (.inl (.inl j, k, t)))
  | .inr (.inr q) => y (.inr (.inr q))

/-- The bits of a sector that a fault at a location can flip: those of the one-sector model for
a data location, the outcome of an own ancilla, the data bits and later outcome flips of every
qubit of a check of the other type reached by its hook, and the readout bit. -/
def sectorSpread (H : Matrix C Q F2) (τ : C → Q → Fin S) (H' : Matrix C' Q F2)
    (τ' : C' → Q → Fin S) : SecLoc Q C C' S T → Finset (Bit Q C T)
  | .inl l => spread H τ (.inl l)
  | .inr (.inl (.inl j, _, t)) => {.inr (j, t)}
  | .inr (.inl (.inr j', k', t)) =>
      (univ.filter fun q => H' j' q ≠ 0 ∧ k'.val ≤ (τ' j' q).val).biUnion
        fun q => spread H τ (.inl (q, (τ' j' q).succ, t))
  | .inr (.inr q) => {.inl (q, Fin.last T)}

private theorem ne_zero_or_of_add_ne_zero' {a b : F2} (h : a + b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (by rw [hc.1, hc.2, add_zero])

omit [DecidableEq C'] in
/-- Every flip of the one-sector configuration comes from a faulty location whose spread
contains the spread of the flipped location. -/
theorem exists_of_sectorConfig_ne_zero (H : Matrix C Q F2) (τ : C → Q → Fin S)
    (H' : Matrix C' Q F2) (τ' : C' → Q → Fin S) (y : SecLoc Q C C' S T → F2)
    (l : ExtLoc Q C S T) (hl : sectorConfig H' τ' y l ≠ 0) :
    ∃ l', y l' ≠ 0 ∧ spread H τ l ⊆ sectorSpread H τ H' τ' l' := by
  rcases l with ⟨q, k, t⟩ | ⟨j, t⟩ | q
  · rcases ne_zero_or_of_add_ne_zero' hl with h | h
    · exact ⟨.inl (q, k, t), h, subset_rfl⟩
    · obtain ⟨j', -, hj'⟩ := exists_ne_zero_of_sum_ne_zero h
      have hH : H' j' q ≠ 0 := left_ne_zero_of_mul hj'
      have hi := right_ne_zero_of_mul hj'
      split_ifs at hi with hs
      · obtain ⟨k', hk', hy⟩ := exists_ne_zero_of_sum_ne_zero hi
        refine ⟨.inr (.inl (.inr j', k', t)), hy, fun b hb => ?_⟩
        subst hs
        exact mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_univ _, hH, (mem_filter.1 hk').2⟩, hb⟩
      · exact absurd rfl hi
  · obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hl
    exact ⟨.inr (.inl (.inl j, k, t)), hk, by simp [spread, sectorSpread]⟩
  · exact ⟨.inr (.inr q), hl, by simp [spread, sectorSpread]⟩

omit [DecidableEq C'] in
/-- **Every flipped bit of a sector is in the spread of a faulty location of that sector.** -/
theorem support_bitVec_sectorConfig_subset (H : Matrix C Q F2) (τ : C → Q → Fin S)
    (H' : Matrix C' Q F2) (τ' : C' → Q → Fin S) (y : SecLoc Q C C' S T → F2) :
    F2.support (bitVec H τ (sectorConfig H' τ' y)) ⊆
      eventFaultPath (sectorSpread H τ H' τ') (F2.support y) := by
  intro b hb
  obtain ⟨l, hl, hbl⟩ := mem_eventFaultPath.1 (support_bitVec_subset H τ _ hb)
  obtain ⟨l', hl', hsub⟩ := exists_of_sectorConfig_ne_zero H τ H' τ' y l (F2.mem_support.1 hl)
  exact mem_eventFaultPath.2 ⟨l', F2.mem_support.2 hl', hsub hbl⟩

private theorem one_le_mul_succ (a b : ℕ) : 1 ≤ (a + 1) * (b + 1) :=
  Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))

omit [Fintype C'] [DecidableEq C'] in
/-- **A fault spreads onto at most `(r' + 1) (c + 1)` bits of its sector** when every qubit is in
at most `c` own checks and every check of the other type has weight at most `r'`. -/
theorem card_sectorSpread_le {H : Matrix C Q F2} {c : ℕ} (hcol : ∀ q, hammingNorm (H.col q) ≤ c)
    (τ : C → Q → Fin S) {H' : Matrix C' Q F2} {r' : ℕ}
    (hrow' : ∀ j, hammingNorm (H'.row j) ≤ r') (τ' : C' → Q → Fin S) (l : SecLoc Q C C' S T) :
    #(sectorSpread H τ H' τ' l) ≤ (r' + 1) * (c + 1) := by
  rcases l with l | ⟨j | j', k, t⟩ | q
  · exact (card_spread_le hcol τ (T := T) (.inl l)).trans (Nat.le_mul_of_pos_left _ (by omega))
  · simpa [sectorSpread] using one_le_mul_succ r' c
  · refine (card_biUnion_le_card_mul _ _ (c + 1) fun q _ => card_spread_le hcol τ _).trans ?_
    refine Nat.mul_le_mul_right _ (((card_le_card fun q hq => ?_).trans (hrow' j')).trans
      (Nat.le_succ r'))
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2.1⟩
  · simpa [sectorSpread] using one_le_mul_succ r' c

private theorem card_union3_le {α : Type*} [DecidableEq α] (A B D : Finset α) :
    #(A ∪ B ∪ D) ≤ #A + #B + #D :=
  (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

/-- The number of locations that can flip a given bit of a sector,
`(r + 1) (c' + 1) (S + 1) + 1`. -/
def bothK (r c' S : ℕ) : ℕ := (r + 1) * (c' + 1) * (S + 1) + 1

omit [Fintype Q] in
theorem mem_spread_inl_inl {H : Matrix C Q F2} {τ : C → Q → Fin S} {q q' : Q} {k : Fin (S + 1)}
    {t : Fin T} {t' : Fin (T + 1)} :
    (.inl (q', t') : Bit Q C T) ∈ spread H τ (.inl (q, k, t)) ↔ q' = q ∧ t' = t.castSucc := by
  simp [spread]

omit [Fintype Q] in
theorem mem_spread_inl_inr {H : Matrix C Q F2} {τ : C → Q → Fin S} {q : Q} {j : C}
    {k : Fin (S + 1)} {t t' : Fin T} :
    (.inr (j, t') : Bit Q C T) ∈ spread H τ (.inl (q, k, t)) ↔
      (H j q ≠ 0 ∧ (τ j q).val < k.val) ∧ t' = t := by
  simp only [spread, mem_insert, reduceCtorEq, mem_image, mem_filter, mem_univ, true_and,
    Sum.inr.injEq, Prod.mk.injEq, false_or]
  constructor
  · rintro ⟨j₀, h, rfl, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨j, h, rfl, rfl⟩

omit [DecidableEq C'] in
/-- **A bit of a sector is flipped by at most `bothK r c' S` locations** when every own check
has weight at most `r` and every qubit is in at most `c'` checks of the other type. -/
theorem card_sectorTouch_le {H : Matrix C Q F2} {r : ℕ} (hrow : ∀ j, hammingNorm (H.row j) ≤ r)
    (τ : C → Q → Fin S) {H' : Matrix C' Q F2} {c' : ℕ}
    (hcol' : ∀ q, hammingNorm (H'.col q) ≤ c') (τ' : C' → Q → Fin S) (b : Bit Q C T) :
    #(univ.filter fun l : SecLoc Q C C' S T => b ∈ sectorSpread H τ H' τ' l) ≤
      bothK r c' S := by
  classical
  have hK : (r + 1) * (c' + 1) * (S + 1) =
      r * (S + 1) + (S + 1) + r * c' * (S + 1) + c' * (S + 1) := by ring
  unfold bothK
  rcases b with ⟨q, t⟩ | ⟨j, t⟩
  · have h1 : #(univ.filter fun t'' : Fin T => t''.castSucc = t) ≤ 1 :=
      card_le_one.2 fun a ha b hb =>
        Fin.castSucc_injective _ ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
    have hA : #((univ : Finset (Fin (S + 1))) ×ˢ univ.filter fun t'' : Fin T => t''.castSucc = t)
        ≤ S + 1 := by
      rw [card_product, card_univ, Fintype.card_fin]
      exact (Nat.mul_le_mul_left _ h1).trans (by rw [Nat.mul_one])
    have hB : #(univ.filter fun j' => H' j' q ≠ 0) ≤ c' := hcol' q
    have hsub : (univ.filter fun l : SecLoc Q C C' S T =>
          (Sum.inl (q, t) : Bit Q C T) ∈ sectorSpread H τ H' τ' l) ⊆
        (((univ : Finset (Fin (S + 1))) ×ˢ univ.filter fun t'' : Fin T => t''.castSucc = t).image
            fun kt => (Sum.inl (q, kt.1, kt.2) : SecLoc Q C C' S T)) ∪
          (((univ.filter fun j' => H' j' q ≠ 0) ×ˢ ((univ : Finset (Fin (S + 1))) ×ˢ
              univ.filter fun t'' : Fin T => t''.castSucc = t)).image
            fun x => (Sum.inr (Sum.inl (Sum.inr x.1, x.2.1, x.2.2)) : SecLoc Q C C' S T)) ∪
          {Sum.inr (Sum.inr q)} := by
      intro l hl
      have hl' := (mem_filter.1 hl).2
      rcases l with ⟨q'', k, t''⟩ | ⟨j | j', k, t''⟩ | q''
      · obtain ⟨hq, ht⟩ := mem_spread_inl_inl.1 hl'
        refine mem_union_left _ (mem_union_left _ (mem_image.2 ⟨(k, t''), ?_, by rw [hq]⟩))
        exact mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ht.symm⟩⟩
      · simp [sectorSpread] at hl'
      · obtain ⟨q₀, hq₀, hb⟩ := mem_biUnion.1 hl'
        obtain ⟨hq, ht⟩ := mem_spread_inl_inl.1 hb
        refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨(j', k, t''), ?_, rfl⟩))
        refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩,
          mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ht.symm⟩⟩⟩
        rw [hq]
        exact (mem_filter.1 hq₀).2.1
      · simp only [sectorSpread, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hl'
        rw [hl'.1]
        exact mem_union_right _ (mem_singleton_self _)
    have hBA : #((univ.filter fun j' => H' j' q ≠ 0) ×ˢ ((univ : Finset (Fin (S + 1))) ×ˢ
        univ.filter fun t'' : Fin T => t''.castSucc = t)) ≤ c' * (S + 1) := by
      rw [card_product]
      exact Nat.mul_le_mul hB hA
    refine (card_le_card hsub).trans ((card_union3_le _ _ _).trans ?_)
    refine (Nat.add_le_add (Nat.add_le_add (card_image_le.trans hA) (card_image_le.trans hBA))
      (card_singleton _).le).trans ?_
    have := Nat.mul_le_mul_right (S + 1) (Nat.le_mul_of_pos_left c' (Nat.succ_pos r))
    nlinarith
  · have hP : #(univ.filter fun q => H j q ≠ 0) ≤ r := hrow j
    have hJ : #((univ.filter fun q => H j q ≠ 0).biUnion fun q => univ.filter fun j' =>
        H' j' q ≠ 0) ≤ r * c' :=
      (card_biUnion_le_card_mul _ _ c' fun q _ => hcol' q).trans (Nat.mul_le_mul_right _ hP)
    have hsub : (univ.filter fun l : SecLoc Q C C' S T =>
          (Sum.inr (j, t) : Bit Q C T) ∈ sectorSpread H τ H' τ' l) ⊆
        (((univ.filter fun q => H j q ≠ 0) ×ˢ (univ : Finset (Fin (S + 1)))).image
            fun x => (Sum.inl (x.1, x.2, t) : SecLoc Q C C' S T)) ∪
          ((univ : Finset (Fin (S + 1))).image
            fun k => (Sum.inr (Sum.inl (Sum.inl j, k, t)) : SecLoc Q C C' S T)) ∪
          ((((univ.filter fun q => H j q ≠ 0).biUnion fun q => univ.filter fun j' =>
              H' j' q ≠ 0) ×ˢ (univ : Finset (Fin (S + 1)))).image
            fun x => (Sum.inr (Sum.inl (Sum.inr x.1, x.2, t)) : SecLoc Q C C' S T)) := by
      intro l hl
      have hl' := (mem_filter.1 hl).2
      rcases l with ⟨q, k, t''⟩ | ⟨j₀ | j', k, t''⟩ | q
      · obtain ⟨⟨hH, -⟩, ht⟩ := mem_spread_inl_inr.1 hl'
        refine mem_union_left _ (mem_union_left _ (mem_image.2 ⟨(q, k), ?_, by rw [ht]⟩))
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hH⟩, mem_univ _⟩
      · simp only [sectorSpread, mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hl'
        obtain ⟨hj, ht⟩ := hl'
        refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨k, mem_univ _, ?_⟩))
        rw [hj, ht]
      · obtain ⟨q₀, hq₀, hb⟩ := mem_biUnion.1 hl'
        obtain ⟨⟨hH, -⟩, ht⟩ := mem_spread_inl_inr.1 hb
        refine mem_union_right _ (mem_image.2 ⟨(j', k), ?_, by rw [ht]⟩)
        refine mem_product.2 ⟨mem_biUnion.2 ⟨q₀, mem_filter.2 ⟨mem_univ _, hH⟩, ?_⟩, mem_univ _⟩
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq₀).2.1⟩
      · simp [sectorSpread] at hl'
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have h1 := (card_image_le (s := (univ.filter fun q => H j q ≠ 0) ×ˢ
      (univ : Finset (Fin (S + 1)))) (f := fun x => (Sum.inl (x.1, x.2, t) : SecLoc Q C C' S T)))
    have h2 := (card_image_le (s := (univ : Finset (Fin (S + 1))))
      (f := fun k => (Sum.inr (Sum.inl (Sum.inl j, k, t)) : SecLoc Q C C' S T)))
    have h3 := (card_image_le (s := ((univ.filter fun q => H j q ≠ 0).biUnion fun q =>
        univ.filter fun j' => H' j' q ≠ 0) ×ˢ (univ : Finset (Fin (S + 1))))
      (f := fun x => (Sum.inr (Sum.inl (Sum.inr x.1, x.2, t)) : SecLoc Q C C' S T)))
    rw [card_product, card_univ, Fintype.card_fin] at h1 h3
    rw [card_univ, Fintype.card_fin] at h2
    have h4 := card_union_le
      (((univ.filter fun q => H j q ≠ 0) ×ˢ (univ : Finset (Fin (S + 1)))).image
        fun x => (Sum.inl (x.1, x.2, t) : SecLoc Q C C' S T))
      ((univ : Finset (Fin (S + 1))).image
        fun k => (Sum.inr (Sum.inl (Sum.inl j, k, t)) : SecLoc Q C C' S T))
    have h5 := Nat.mul_le_mul_right (S + 1) hP
    have h6 := Nat.mul_le_mul_right (S + 1) hJ
    nlinarith

/-- The one-sector faults `z` as faults of the interleaved model: the ancilla fault of a check
at its first location, no fault at the ancillas of the other type. -/
def liftExt (z : ExtLoc Q C S T → F2) : SecLoc Q C C' S T → F2
  | .inl l => z (.inl l)
  | .inr (.inl (.inl j, k, t)) => if k = 0 then z (.inr (.inl (j, t))) else 0
  | .inr (.inl (.inr _, _, _)) => 0
  | .inr (.inr q) => z (.inr (.inr q))

omit [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] [DecidableEq C'] in
/-- **The one-sector model is the restriction of the interleaved model** to faults without hooks:
the configuration of a lifted one-sector fault is that fault. -/
theorem sectorConfig_liftExt (H' : Matrix C' Q F2) (τ' : C' → Q → Fin S)
    (z : ExtLoc Q C S T → F2) : sectorConfig H' τ' (liftExt (C' := C') z) = z := by
  funext l
  rcases l with ⟨q, k, t⟩ | ⟨j, t⟩ | q
  · simp [sectorConfig, liftExt, hookSum]
  · simp [sectorConfig, liftExt]
  · rfl

omit [Fintype C] [DecidableEq Q] [DecidableEq C] [DecidableEq C'] in
/-- The bit pattern of a lifted one-sector fault is its one-sector bit pattern. -/
theorem bitVec_sectorConfig_liftExt (H : Matrix C Q F2) (τ : C → Q → Fin S)
    (H' : Matrix C' Q F2) (τ' : C' → Q → Fin S) (z : ExtLoc Q C S T → F2) :
    bitVec H τ (sectorConfig H' τ' (liftExt (C' := C') z)) = bitVec H τ z := by
  rw [sectorConfig_liftExt]

end Sector

/-! ## Stages, and the sector of a Pauli fault -/

section Stages

variable {Q C C' : Type*} [Fintype Q] [Fintype C] [Fintype C'] [DecidableEq Q] [DecidableEq C]
  [DecidableEq C'] {S T N : ℕ} {L V : Type*} [Fintype L] [DecidableEq L]

/-- The bits of one sector at stage `k` realized on the fault path `ω`: the location `l` of the
sector is the location `e l` of the circuit, and when it is faulty it contributes the part
`part l` of the adversary's fault there. -/
def secStageConfig (e : SecLoc Q C C' S T ≃ L) (part : SecLoc Q C C' S T → V → F2)
    (ω : Finset (Σ _ : Fin N, L)) (x : (Σ _ : Fin N, L) → V) (k : Fin N) :
    SecLoc Q C C' S T → F2 :=
  fun l => if (⟨k, e l⟩ : Σ _ : Fin N, L) ∈ ω then part l (x ⟨k, e l⟩) else 0

/-- The bits of one sector flipped in all stages when the fault path is `ω` and the adversary
chooses the faults `x`. -/
def secStageBits (H : Matrix C Q F2) (τ : C → Q → Fin S) (H' : Matrix C' Q F2)
    (τ' : C' → Q → Fin S) (e : SecLoc Q C C' S T ≃ L) (part : SecLoc Q C C' S T → V → F2)
    (ω : Finset (Σ _ : Fin N, L)) (x : (Σ _ : Fin N, L) → V) :
    Finset (Σ _ : Fin N, Bit Q C T) :=
  univ.sigma fun k => F2.support (bitVec H τ (sectorConfig H' τ' (secStageConfig e part ω x k)))

/-- The spread of a location of stage `k` in one sector: the bits of stage `k` it can flip. -/
def secStageSpread (H : Matrix C Q F2) (τ : C → Q → Fin S) (H' : Matrix C' Q F2)
    (τ' : C' → Q → Fin S) (e : SecLoc Q C C' S T ≃ L) :
    (Σ _ : Fin N, L) → Finset (Σ _ : Fin N, Bit Q C T) :=
  fun l => (sectorSpread H τ H' τ' (e.symm l.2)).map (Function.Embedding.sigmaMk l.1)

omit [Fintype L] [DecidableEq C'] in
theorem secStageBits_subset (H : Matrix C Q F2) (τ : C → Q → Fin S) (H' : Matrix C' Q F2)
    (τ' : C' → Q → Fin S) (e : SecLoc Q C C' S T ≃ L) (part : SecLoc Q C C' S T → V → F2)
    (ω : Finset (Σ _ : Fin N, L)) (x : (Σ _ : Fin N, L) → V) :
    secStageBits H τ H' τ' e part ω x ⊆ eventFaultPath (secStageSpread H τ H' τ' e) ω := by
  intro b hb
  obtain ⟨k, b⟩ := b
  have hb' : b ∈ F2.support (bitVec H τ (sectorConfig H' τ' (secStageConfig e part ω x k))) := by
    simpa [secStageBits] using hb
  obtain ⟨l, hl, hbl⟩ :=
    mem_eventFaultPath.1 (support_bitVec_sectorConfig_subset H τ H' τ' _ hb')
  rw [F2.mem_support] at hl
  have hlω : (⟨k, e l⟩ : Σ _ : Fin N, L) ∈ ω := by
    by_contra h
    exact hl (by simp [secStageConfig, h])
  exact mem_eventFaultPath.2 ⟨⟨k, e l⟩, hlω, mem_map.2 ⟨b, by simpa using hbl, rfl⟩⟩

omit [Fintype L] [DecidableEq L] [Fintype C'] [DecidableEq C'] in
theorem card_secStageSpread_le {H : Matrix C Q F2} {c : ℕ}
    (hcol : ∀ q, hammingNorm (H.col q) ≤ c) (τ : C → Q → Fin S) {H' : Matrix C' Q F2} {r' : ℕ}
    (hrow' : ∀ j, hammingNorm (H'.row j) ≤ r') (τ' : C' → Q → Fin S)
    (e : SecLoc Q C C' S T ≃ L) (l : Σ _ : Fin N, L) :
    #(secStageSpread H τ H' τ' e l) ≤ (r' + 1) * (c + 1) := by
  rw [secStageSpread, card_map]
  exact card_sectorSpread_le hcol τ hrow' τ' _

omit [DecidableEq L] [DecidableEq C'] in
theorem card_secStageTouch_le {H : Matrix C Q F2} {r : ℕ}
    (hrow : ∀ j, hammingNorm (H.row j) ≤ r) (τ : C → Q → Fin S) {H' : Matrix C' Q F2} {c' : ℕ}
    (hcol' : ∀ q, hammingNorm (H'.col q) ≤ c') (τ' : C' → Q → Fin S)
    (e : SecLoc Q C C' S T ≃ L) (b : Σ _ : Fin N, Bit Q C T) :
    #(univ.filter fun l : Σ _ : Fin N, L => b ∈ secStageSpread H τ H' τ' e l) ≤
      bothK r c' S := by
  obtain ⟨k, b⟩ := b
  have hmem : ∀ l : Σ _ : Fin N, L, (⟨k, b⟩ : Σ _ : Fin N, Bit Q C T) ∈
      secStageSpread H τ H' τ' e l → l.1 = k ∧ b ∈ sectorSpread H τ H' τ' (e.symm l.2) := by
    rintro ⟨k', l⟩ h
    obtain ⟨a, ha, hak⟩ := mem_map.mp h
    rw [Function.Embedding.sigmaMk, Function.Embedding.coeFn_mk, Sigma.mk.inj_iff] at hak
    obtain ⟨rfl, hab⟩ := hak
    exact ⟨rfl, eq_of_heq hab ▸ ha⟩
  refine (card_le_card_of_injOn (fun l : Σ _ : Fin N, L => e.symm l.2) ?_ ?_).trans
    (card_sectorTouch_le hrow τ hcol' τ' b)
  · intro l hl
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (hmem l (mem_filter.mp hl).2).2⟩)
  · intro l hl l' hl' hll
    have h1 := (hmem l (mem_filter.mp hl).2).1
    have h2 := (hmem l' (mem_filter.mp hl').2).1
    exact Sigma.ext (h1.trans h2.symm) (heq_of_eq (e.symm.injective hll))

omit [DecidableEq C'] in
/-- **Bounded spreading for one sector of the interleaved circuit** (Gottesman `1310.2984v3`,
line 432 and Section 4; Gottesman's book, Section 15.8.1): if the fault paths of the `N` stages
are local stochastic of rate `p` and the adversary chooses the faults with a probability kernel,
the bits of the sector are local stochastic of every rate `ρ ∈ [0, 1]` with
`bothK r c' S · p ≤ ρ ^ ((r' + 1) (c + 1))`. -/
theorem isLocalStochastic_secStageBits [Fintype V] {H : Matrix C Q F2} {r c : ℕ}
    (hrow : ∀ j, hammingNorm (H.row j) ≤ r) (hcol : ∀ q, hammingNorm (H.col q) ≤ c)
    (τ : C → Q → Fin S) {H' : Matrix C' Q F2} {r' c' : ℕ}
    (hrow' : ∀ j, hammingNorm (H'.row j) ≤ r') (hcol' : ∀ q, hammingNorm (H'.col q) ≤ c')
    (τ' : C' → Q → Fin S) (e : SecLoc Q C C' S T ≃ L) (part : SecLoc Q C C' S T → V → F2)
    {w : Finset (Σ _ : Fin N, L) → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (Σ _ : Fin N, L) → ((Σ _ : Fin N, L) → V) → ℝ} (hκ0 : ∀ ω x, 0 ≤ κ ω x)
    (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hKρ : (bothK r c' S : ℝ) * p ≤ ρ ^ ((r' + 1) * (c + 1))) :
    IsLocalStochastic (inducedWeight w κ (secStageBits H τ H' τ' e part)) fun _ => ρ :=
  isLocalStochastic_inducedWeight hw hκ0 hκ1 (secStageSpread H τ H' τ' e)
    (secStageBits_subset H τ H' τ' e part) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (card_secStageSpread_le hcol τ hrow' τ' e) (mul_nonneg (Nat.cast_nonneg _) hp0)
    (fun b => by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_secStageTouch_le hrow τ hcol' τ' e b) hp0)
    hρ0 hρ1 hKρ

/-- The part of a Pauli fault `(x, z)` seen by a sector: `own` (the sector's part) on the data
and the readout, the `Z`-part on its own ancillas (it flips their `X`-measurement), and the
`X`-part on the ancillas of the other type (it hooks onto the data). -/
def sectorPart (own : F2 × F2 → F2) : SecLoc Q C C' S T → F2 × F2 → F2
  | .inr (.inl (.inl _, _, _)) => Prod.snd
  | .inr (.inl (.inr _, _, _)) => Prod.fst
  | _ => own

end Stages

/-- The bits of stage `k` of a random bit pattern built from the fault path and the adversary's
choice are local stochastic on the pairs `(ω, x)` when the pattern is under the induced law. -/
theorem isLocalStochasticSet_pair_stageBitsAt {Loc X β : Type*} [Fintype Loc] [Fintype X]
    [Fintype β] [DecidableEq β] {N : ℕ} {w : Finset Loc → ℝ} {κ : Finset Loc → X → ℝ}
    {E : Finset Loc → X → Finset (Σ _ : Fin N, β)} {ρ : ℝ}
    (hLS : IsLocalStochastic (inducedWeight w κ E) fun _ => ρ) (hρ0 : 0 ≤ ρ) (k : ℕ) :
    IsLocalStochasticSet (fun a : Finset Loc × X => w a.1 * κ a.1 a.2)
      (fun a => stageBitsAt (E a.1 a.2) k) ρ := by
  have hfib : (fun B => ∑ a : Finset Loc × X with E a.1 a.2 = B, w a.1 * κ a.1 a.2) =
      inducedWeight w κ E :=
    funext fun B => by rw [sum_filter, Fintype.sum_prod_type]; rfl
  refine isLocalStochasticSet_comp (X := fun B => stageBitsAt B k)
    (fun a : Finset Loc × X => E a.1 a.2) ?_
  rw [hfib]
  exact isLocalStochasticSet_stageBitsAt hLS hρ0 k

/-! ## Both sectors from one law -/

section Both

variable {Q CX CZ : Type*} [Fintype Q] [Fintype CX] [Fintype CZ] [DecidableEq Q]
  [DecidableEq CX] [DecidableEq CZ] {S T N : ℕ}

/-- **The locations of `T` rounds of interleaved extraction** of the `X`-checks `CX` and the
`Z`-checks `CZ` on the data qubits `Q`, with a schedule of depth `S`: the locations of the
`Z`-error sector (`SecLoc` with own checks `CX`). -/
abbrev BothLoc (Q CX CZ : Type*) (S T : ℕ) : Type _ := SecLoc Q CX CZ S T

/-- **The sample space of the circuit noise on `N` stages**: a fault path on the locations of
all stages, and the Pauli faults `(X-part, Z-part)` the adversary chooses at the locations. -/
abbrev BothSample (Q CX CZ : Type*) (S T N : ℕ) : Type _ :=
  Finset (Σ _ : Fin N, BothLoc Q CX CZ S T) × ((Σ _ : Fin N, BothLoc Q CX CZ S T) → F2 × F2)

/-- The locations of the `X`-error sector (own checks `CZ`) as locations of the circuit. -/
def swapLoc : SecLoc Q CZ CX S T ≃ BothLoc Q CX CZ S T :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.prodCongr (Equiv.sumComm CZ CX) (Equiv.refl _)) (Equiv.refl _))

/-- **The bits of the `Z`-error sector** (decoded with the `X`-checks `HX`) flipped in the `N`
stages when the fault path is `ω` and the adversary chooses the Pauli faults `x = (X-part,
Z-part)`. -/
def zStageBits (HX : Matrix CX Q F2) (τX : CX → Q → Fin S) (HZ : Matrix CZ Q F2)
    (τZ : CZ → Q → Fin S) (ω : Finset (Σ _ : Fin N, BothLoc Q CX CZ S T))
    (x : (Σ _ : Fin N, BothLoc Q CX CZ S T) → F2 × F2) : Finset (Σ _ : Fin N, Bit Q CX T) :=
  secStageBits HX τX HZ τZ (Equiv.refl _) (sectorPart Prod.snd) ω x

/-- **The bits of the `X`-error sector** (decoded with the `Z`-checks `HZ`) flipped in the `N`
stages by the same fault path and the same Pauli faults. -/
def xStageBits (HX : Matrix CX Q F2) (τX : CX → Q → Fin S) (HZ : Matrix CZ Q F2)
    (τZ : CZ → Q → Fin S) (ω : Finset (Σ _ : Fin N, BothLoc Q CX CZ S T))
    (x : (Σ _ : Fin N, BothLoc Q CX CZ S T) → F2 × F2) : Finset (Σ _ : Fin N, Bit Q CZ T) :=
  secStageBits HZ τZ HX τX swapLoc (sectorPart Prod.fst) ω x

/-- **Both sectors of one interleaved extraction circuit under one circuit-noise law**
(Gottesman `1310.2984v3`, Main Theorem, line 150: one adversarial local stochastic noise model
on the whole circuit, and line 432; FGL `1808.03821`, line 380: an error is a pair `(E_X, E_Z)`
of a Pauli error, and the error correction cycle, lines 463–465). Let `HX` (rows of weight at
most `r_X`, columns at most `c_X`) and `HZ` (`r_Z`, `c_Z`) be the checks of a CSS code, measured
in `N` stages of `T` interleaved rounds with schedules `τX`, `τZ` of depth `S`. Let the fault
path `ω` of the locations be local stochastic of rate `p`, and let an adversary choose the Pauli
faults `x` at the locations with a probability kernel `κ ω`. On the one sample space of the pairs
`(ω, x)`, for every stage `k`,

* the bits of the `Z`-error sector are local stochastic of rate `ρ_Z` when
  `bothK r_X c_Z S · p ≤ ρ_Z ^ ((r_Z + 1) (c_X + 1))`, and
* the bits of the `X`-error sector are local stochastic of rate `ρ_X` when
  `bothK r_Z c_X S · p ≤ ρ_X ^ ((r_X + 1) (c_Z + 1))`.

The two random sets are functions of the same sample; no independence between them is claimed.

**Scope restriction (locations and readout):** see the module docstring. -/
theorem isLocalStochasticSet_both {HX : Matrix CX Q F2} {HZ : Matrix CZ Q F2} {rX cX rZ cZ : ℕ}
    (hrX : ∀ j, hammingNorm (HX.row j) ≤ rX) (hcX : ∀ q, hammingNorm (HX.col q) ≤ cX)
    (hrZ : ∀ j, hammingNorm (HZ.row j) ≤ rZ) (hcZ : ∀ q, hammingNorm (HZ.col q) ≤ cZ)
    (τX : CX → Q → Fin S) (τZ : CZ → Q → Fin S)
    {w : Finset (Σ _ : Fin N, BothLoc Q CX CZ S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (Σ _ : Fin N, BothLoc Q CX CZ S T) →
      ((Σ _ : Fin N, BothLoc Q CX CZ S T) → F2 × F2) → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p) {ρZ ρX : ℝ}
    (hρZ0 : 0 ≤ ρZ) (hρZ1 : ρZ ≤ 1) (hρX0 : 0 ≤ ρX) (hρX1 : ρX ≤ 1)
    (hKZ : (bothK rX cZ S : ℝ) * p ≤ ρZ ^ ((rZ + 1) * (cX + 1)))
    (hKX : (bothK rZ cX S : ℝ) * p ≤ ρX ^ ((rX + 1) * (cZ + 1))) (k : ℕ) :
    IsLocalStochasticSet (fun a : BothSample Q CX CZ S T N => w a.1 * κ a.1 a.2)
      (fun a => stageBitsAt (zStageBits HX τX HZ τZ a.1 a.2) k) ρZ ∧
    IsLocalStochasticSet (fun a : BothSample Q CX CZ S T N => w a.1 * κ a.1 a.2)
      (fun a => stageBitsAt (xStageBits HX τX HZ τZ a.1 a.2) k) ρX :=
  ⟨isLocalStochasticSet_pair_stageBitsAt (isLocalStochastic_secStageBits hrX hcX τX hrZ hcZ τZ
      (Equiv.refl _) (sectorPart Prod.snd) hw hκ0 hκ1 hp0 hρZ0 hρZ1 hKZ) hρZ0 k,
    isLocalStochasticSet_pair_stageBitsAt (isLocalStochastic_secStageBits hrZ hcZ τZ hrX hcX τX
      swapLoc (sectorPart Prod.fst) hw hκ0 hκ1 hp0 hρX0 hρX1 hKX) hρX0 k⟩

end Both

end ConstantOverheadCircuitBoth
