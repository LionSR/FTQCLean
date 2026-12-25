/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.PhaseCodeGadgets
import FTQCLean.FT.Assumptions.NoiseModels

/-!
# Fault tolerance of the phase-code gadgets, and the threshold surface for biased noise

Gottesman's Section 15.7.2 builds a fault-tolerant protocol for dominant phase errors from the
phase repetition code of length `n = 2 t + 1` and bias-preserving locations only (preparation of
`|+⟩`, `X` measurement, `C-Z`, and a bias-preserving `CNOT` where available). This file proves the
fault-tolerance properties of these gadgets for phase faults, for every `t`, and derives from
them the threshold surface in the plane of phase and non-phase error rates which
`PhaseRepetition.InThresholdRegion` (in `FTQCLean.FT.Assumptions.NoiseModels`) assumed.

**The fault model.** In these circuits phase faults never propagate: `C-Z` fixes every phase
error, and an `X` measurement is flipped by the phase errors on its qubit
(`PhaseCodeGadgets.zFrame_eq`, `PhaseCodeGadgets.inner_zFrame_X`). So a phase fault at a location
is a pair of bits `Pat = F2 × F2`, the phase errors it leaves on the (at most two) qubits of the
location; at a preparation or measurement only the first bit is used (a phase error on the
prepared `|+⟩`, a flip of the measured bit). A realization of the phase faults of a gadget is a
function `ρ : L → Pat` on its locations `L`, and `count ρ` is the number of faulty locations. The
effect of the faults is read off by summing (`sum_roundPattern_anc`, `sum_roundPattern_data`):
data blocks carry phase-error patterns `Fin n → F2` of weight `wt`; measured bits are flipped.
The outcomes of the ideal circuit are parameters (`x`, `m`, `m'`, `z`), as the gadgets are
correct for every value of them.

**The gadgets** (the logical basis is that of the book: `|0̄⟩ = |+⟩^{⊗n}`, `X̄ = Z^{⊗n}`):

* *logical `X̄` measurement* (Figure 15.8): `2 t + 1` rounds, each with a fresh ancilla in `|+⟩`,
  one `C-Z` per data qubit of each measured block, and an `X` measurement; majority vote
  (`measDecode_eq`, `wt_measData_le`). With `X̄ ⊗ X̄` on several blocks (`β` blocks).
* *logical `|+⟩`* (p. 302): transversal `|+⟩` and the `X̄` measurement; Pauli-frame update.
* *logical `Z̄` measurement and `|0⟩`*: transversal `X` measurement with majority, and
  transversal `|+⟩`.
* *error correction* (p. 302): one-bit teleportation, with an ancilla block in `|0̄⟩`, `2 t + 1`
  rounds of `X̄ ⊗ X̄`, and a transversal `X` measurement of the data block
  (`wt_ecOut_le`: the output error is at most the number of faults whatever the input;
  `ecGood_of`: the decoded outcomes are right when input errors plus faults are at most `t`).
* *logical `CNOT`*: the transversal `CNOT` in the opposite direction (p. 302), for a physical
  `CNOT` preserving the bias; or, without one, the measurement-based gadget of Figure 15.9
  encoded in the phase code (`measCnot`, the frames of `BiasGadgets.cnotFrame4_eq_map_cnot`).

**Extended rectangles.** For each gadget its extended rectangle (leading error corrections, the
gadget, trailing error corrections) is correct, in the sense that every decoded outcome equals
the ideal one, whenever it contains at most `t` phase faults (`memGood_of`, `prepZeroGood_of`,
`prepPlusGood_of`, `measZGood_of`, `measXGood_of`, `cnotGood_of`, `measCnotGood_of`): these are
the gadget properties of the book for numbers of phase errors (p. 302). The extended rectangles
have `2 n² + 5 n` up to `13 n² + 24 n` locations (`card_measCnotExRec`).

**The threshold surface.** With faults of two kinds (phase faults with rate `p_Z`, any other
fault with rate `p_X`, local stochastic jointly, `biasedRate`), an extended rectangle is *bad*
if it contains a non-phase fault or if some realization of its phase faults is incorrect
(`IsBad`). The gadget analysis gives the probability bound
`P(bad) ≤ C(A, t + 1) p_Z^{t+1} + A p_X` for an extended rectangle of `A` locations
(`sum_isBad_le`), by the malignant family `malFamily` (the input of
`LevelReduction.rate`). A bad level-1 location can fail with any logical Pauli error: both
`X̄` and `Z̄` failures arise from `t + 1` phase faults (`exists_ecM'_ne`, `exists_ecM_ne`), so the
level-1 noise is not biased and the next level is a code for general errors, as in the book
("concatenate a phase-error-correcting code with another more general QECC"). The *derived
threshold region* `InDerivedRegion bp p_T p_Z p_X` asks for some `t` with
`C(A_t, t + 1) p_Z^{t+1} + A_t p_X < p_T`, with `A_t = exRecSize bp t` computed from the gadgets
(`bp` says whether a bias-preserving `CNOT` is available) and `p_T` the threshold of the outer
code. In it every extended rectangle of the protocol is bad with probability below `p_T`
(`sum_isBad_lt_of_inDerivedRegion`, the main theorem). Its shape:

* it is closed downwards (`InDerivedRegion.mono_pX`, `InDerivedRegion.mono_pZ`), and below a
  phase threshold it contains a strip of positive non-phase rates (`exists_pos_inDerivedRegion`);
* for `t = 1` it is the region `PhaseRepetition.InThresholdRegion C A p_T p_Z p_X` at its first
  level, with the constants `C = C(A_1, 2)` and `A = A_1` now derived
  (`inThresholdRegion_of_failBound_one`);
* non-phase errors are amplified: `A_0 p_X < p_T` in the whole region (`pX_lt_of_inDerivedRegion`,
  `A_0 = 25` or `37`), whereas the outer code alone tolerates `p_X` up to `p_T`;
* phase errors beyond the outer threshold are tolerated when `p_T` is small:
  `(p_Z, 0)` is in the region for some `p_Z > p_T` (`exists_inDerivedRegion_pT_lt`).

So the protocol helps only when phase errors dominate (Gottesman, p. 304).

*Simplifications.* Wait locations are not included here; `FTQCLean.FT.Assumptions.PhaseCodeWaits`
schedules the gadgets in time steps and adds them (the region has the same shape). The counts are
the crude union bounds (the book's `2.5 × 10⁻³` and `3.5 × 10⁻³` come from a finer analysis
with Knill's post-selected outer code), and the outer code is abstract: its threshold `p_T` is a
parameter.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (Figure 15.8, pp. 301-304; the threshold surface, p. 304); Section 14.3
(Definition 14.7, Theorem 14.6) for extended rectangles and malignant sets; Lemma 1.2 for the
counting.

## Main definitions

* `PhaseCodeThreshold.wt`, `PhaseCodeThreshold.count`: weights of errors and numbers of faults.
* `PhaseCodeThreshold.roundFlip`, `PhaseCodeThreshold.measDecode`, `PhaseCodeThreshold.ecOut`,
  `PhaseCodeThreshold.ecM`, `PhaseCodeThreshold.ecM'`: the gadgets under phase faults.
* `PhaseCodeThreshold.ExRec`: an extended rectangle (locations and correctness);
  `PhaseCodeThreshold.gateSet`.
* `PhaseCodeThreshold.biasedRate`, `PhaseCodeThreshold.IsBad`, `PhaseCodeThreshold.malFamily`.
* `PhaseCodeThreshold.exRecSize`, `PhaseCodeThreshold.failBound`,
  `PhaseCodeThreshold.InDerivedRegion`.

## Main statements

* `PhaseCodeThreshold.measDecode_eq`, `PhaseCodeThreshold.ecGood_of`,
  `PhaseCodeThreshold.wt_ecOut_le`: fault tolerance of the gadgets.
* `PhaseCodeThreshold.ExRec.isFT_of_mem_gateSet`: every extended rectangle of the protocol with
  at most `t` phase faults is correct.
* `PhaseCodeThreshold.sum_isBad_le`: the probability bound for a bad extended rectangle.
* `PhaseCodeThreshold.sum_isBad_lt_of_inDerivedRegion`: the derived threshold surface.
* `PhaseCodeThreshold.inThresholdRegion_of_failBound_one`,
  `PhaseCodeThreshold.pX_lt_of_inDerivedRegion`,
  `PhaseCodeThreshold.exists_inDerivedRegion_pT_lt`: its shape.
* `PhaseCodeThreshold.exists_ecM_ne`, `PhaseCodeThreshold.exists_ecM'_ne`: level-1 failures are
  not biased.
-/

open Finset PhaseRepetition

namespace PhaseCodeThreshold

/-! ### Weights and numbers of faults -/

section Counting

/-- The phase fault at a location: the phase errors it leaves on its (at most two) qubits. At a
preparation or a measurement only the first bit is used. -/
abbrev Pat : Type := F2 × F2

/-- The weight of a phase-error pattern on a block. -/
def wt {m : ℕ} (e : Fin m → F2) : ℕ := #{i | e i = 1}

theorem wt_zero {m : ℕ} : wt (0 : Fin m → F2) = 0 := by
  simp [wt]

theorem wt_add_le {m : ℕ} (e f : Fin m → F2) : wt (e + f) ≤ wt e + wt f := by
  unfold wt
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at hi ⊢
  rcases F2.eq_zero_or_eq_one (e i) with h | h <;> simp_all

theorem wt_sum_le {m : ℕ} {T : Type*} (s : Finset T) (e : T → Fin m → F2) :
    wt (∑ k ∈ s, e k) ≤ ∑ k ∈ s, wt (e k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wt_zero]
  | insert k s hk ih =>
    rw [sum_insert hk, sum_insert hk]
    exact (wt_add_le _ _).trans (Nat.add_le_add_left ih _)

variable {L : Type*} [Fintype L]

/-- The number of faulty locations of a realization of phase faults. -/
def count (ρ : L → Pat) : ℕ := #{l | ρ l ≠ 0}

theorem count_eq_sum (ρ : L → Pat) : count ρ = ∑ l, if ρ l ≠ 0 then 1 else 0 :=
  card_filter _ _

theorem count_sum {α β : Type*} [Fintype α] [Fintype β] (ρ : α ⊕ β → Pat) :
    count ρ = count (fun a => ρ (.inl a)) + count (fun b => ρ (.inr b)) := by
  simp only [count_eq_sum, Fintype.sum_sum_type]

theorem count_prod {α β : Type*} [Fintype α] [Fintype β] (ρ : α × β → Pat) :
    count ρ = ∑ a, count (fun b => ρ (a, b)) := by
  simp only [count_eq_sum, Fintype.sum_prod_type]

theorem eq_zero_of_count_eq_zero {ρ : L → Pat} (h : count ρ = 0) (l : L) : ρ l = 0 := by
  by_contra hl
  have : l ∈ ({l | ρ l ≠ 0} : Finset L) := by simpa using hl
  rw [count, card_eq_zero] at h
  simp [h] at this

/-- The phase errors left by faulty locations on distinct qubits weigh at most the number of
faults. -/
theorem wt_le_count {m : ℕ} (ρ : L → Pat) (f : Fin m → L) (hf : Function.Injective f)
    (g : Pat → F2) (hg : g 0 = 0) : wt (fun i => g (ρ (f i))) ≤ count ρ := by
  unfold wt count
  refine card_le_card_of_injOn f (fun i hi => ?_) hf.injOn
  have hi' : g (ρ (f i)) = 1 := by simpa using hi
  have h0 : ρ (f i) ≠ 0 := fun h0 => by rw [h0, hg] at hi'; exact zero_ne_one hi'
  simpa using h0

end Counting

/-! ### One round of Figure 15.8 and its repetition -/

section Rounds

/-- The locations of one round of the measurement of `X̄^{⊗β}` (Figure 15.8): the preparation of
the ancilla in `|+⟩`, one `C-Z` from each qubit of each block `b : β` to the ancilla, and the
`X` measurement of the ancilla. A `C-Z` fault is `(phase on the data qubit, phase on the
ancilla)`. -/
abbrev RoundLoc (β : Type) (n : ℕ) : Type := Unit ⊕ (β × Fin n) ⊕ Unit

instance (β : Type) [DecidableEq β] (n : ℕ) : DecidableEq (RoundLoc β n) := instDecidableEqSum

variable {β : Type} [Fintype β] {n : ℕ}

/-- The flip of the outcome of a round: the phase errors that reach the ancilla before its `X`
measurement, and the flip of the measurement itself. -/
def roundFlip (ρ : RoundLoc β n → Pat) : F2 :=
  (ρ (.inl ())).1 + ∑ p : β × Fin n, (ρ (.inr (.inl p))).2 + (ρ (.inr (.inr ()))).1

/-- The phase errors a round leaves on the block `b`. -/
def roundData (ρ : RoundLoc β n → Pat) (b : β) : Fin n → F2 :=
  fun i => (ρ (.inr (.inl (b, i)))).1

/-- The phase errors deposited by the locations of a round on the data qubits `inl (b, i)` and
the ancilla `inr ()` (the measurement flip is classical and deposits nothing). -/
def roundPattern [DecidableEq β] (ρ : RoundLoc β n → Pat) :
    RoundLoc β n → (β × Fin n) ⊕ Unit → F2
  | .inl () => Pi.single (.inr ()) (ρ (.inl ())).1
  | .inr (.inl p) => Pi.single (.inl p) (ρ (.inr (.inl p))).1 +
      Pi.single (.inr ()) (ρ (.inr (.inl p))).2
  | .inr (.inr ()) => 0

/-- **The flip of a round is read off the Pauli frame.** Since the `C-Z` gates fix the phase
errors, the frame at the measurement is the sum of the deposited phase errors
(`PhaseCodeGadgets.zFrame_eq`), and the `X` measurement of the ancilla is flipped by its ancilla
component and by the measurement fault (`PhaseCodeGadgets.inner_zFrame_X`). -/
theorem sum_roundPattern_anc [DecidableEq β] (ρ : RoundLoc β n → Pat) :
    (∑ l, roundPattern ρ l) (.inr ()) + (ρ (.inr (.inr ()))).1 = roundFlip ρ := by
  simp [roundPattern, roundFlip, Fintype.sum_sum_type, Finset.sum_apply]

/-- The phase errors on the data qubits are those of the `C-Z` faults on them: nothing
propagates from the ancilla. -/
theorem sum_roundPattern_data [DecidableEq β] (ρ : RoundLoc β n → Pat) (b : β) (i : Fin n) :
    (∑ l, roundPattern ρ l) (.inl (b, i)) = roundData ρ b i := by
  simp [roundPattern, roundData, Fintype.sum_sum_type, Finset.sum_apply, Pi.single_apply]

theorem roundFlip_eq_zero {ρ : RoundLoc β n → Pat} (h : count ρ = 0) : roundFlip ρ = 0 := by
  simp [roundFlip, eq_zero_of_count_eq_zero h]

theorem wt_roundData_le (ρ : RoundLoc β n → Pat) (b : β) : wt (roundData ρ b) ≤ count ρ :=
  wt_le_count ρ (fun i => .inr (.inl (b, i))) (fun i j h => by simpa using h) Prod.fst rfl

/-- The locations of the repeated measurement: `2 t + 1` rounds. -/
abbrev MeasLoc (β : Type) (n t : ℕ) : Type := Fin (2 * t + 1) × RoundLoc β n

instance (β : Type) [DecidableEq β] (n t : ℕ) : DecidableEq (MeasLoc β n t) :=
  instDecidableEqProd

variable {t : ℕ}

/-- The outcomes of the rounds, when the ideal outcome is `(-1)^x`. -/
def measOut (ρ : MeasLoc β n t → Pat) (x : F2) : Fin (2 * t + 1) → F2 :=
  fun k => x + roundFlip fun l => ρ (k, l)

/-- The decoded outcome: the majority of the rounds. -/
def measDecode (ρ : MeasLoc β n t → Pat) (x : F2) : F2 := majority t (measOut ρ x)

/-- The phase errors the repeated measurement leaves on the block `b`. -/
def measData (ρ : MeasLoc β n t → Pat) (b : β) : Fin n → F2 :=
  ∑ k, roundData (fun l => ρ (k, l)) b

theorem card_flipped_le (ρ : MeasLoc β n t → Pat) :
    #{k | (roundFlip fun l => ρ (k, l)) = 1} ≤ count ρ := by
  rw [count_prod, card_filter]
  refine sum_le_sum fun k _ => ?_
  split_ifs with h
  · exact Nat.one_le_iff_ne_zero.2 fun h0 => by simp [roundFlip_eq_zero h0] at h
  · exact Nat.zero_le _

/-- **The repeated `X̄` measurement gives the right outcome with at most `t` faults** (Gottesman,
Section 15.7.2, p. 302): only faults on the ancilla side flip a round, and the majority of
`2 t + 1` rounds is right when at most `t` rounds are flipped. Phase errors on the data commute
with `X̄` and do not matter. -/
theorem measDecode_eq {ρ : MeasLoc β n t → Pat} (h : count ρ ≤ t) (x : F2) :
    measDecode ρ x = x :=
  (majority_add_eq_iff t x _).2 ((card_flipped_le ρ).trans h)

/-- **The repeated `X̄` measurement adds at most one phase error per fault to each block**: a
`C-Z` fault touches one data qubit, and phase errors on the ancilla do not propagate. -/
theorem wt_measData_le (ρ : MeasLoc β n t → Pat) (b : β) : wt (measData ρ b) ≤ count ρ := by
  refine (wt_sum_le _ _).trans ?_
  rw [count_prod]
  exact sum_le_sum fun k _ => wt_roundData_le _ b

end Rounds

/-! ### Majority decoding -/

section Majority

variable {t : ℕ}

/-- Majority decoding recovers a bit from its copies flipped on at most `t` of `2 t + 1`
positions. -/
theorem majority_add_of_wt_le (z : F2) {v : Fin (2 * t + 1) → F2} (h : wt v ≤ t) :
    majority t (fun i => z + v i) = z :=
  (majority_add_eq_iff t z v).2 h

/-- Majority decoding commutes with a constant flip: the decoded bit is the ideal one plus the
decoding of the errors. -/
theorem majority_add (z : F2) (v : Fin (2 * t + 1) → F2) :
    majority t (fun i => z + v i) = z + majority t v := by
  have h0 : majority t v = majority t (fun i => 0 + v i) := by simp
  by_cases h : wt v ≤ t
  · rw [majority_add_of_wt_le z h, h0, majority_add_of_wt_le 0 h, add_zero]
  · have h1 : majority t (fun i => z + v i) ≠ z := fun he => h ((majority_add_eq_iff t z v).1 he)
    have h2 : majority t v ≠ 0 := fun he => h ((majority_add_eq_iff t 0 v).1 (h0 ▸ he))
    rw [F2.eq_one_of_ne_zero h2]
    rcases F2.eq_zero_or_eq_one z with rfl | rfl
    · simpa using F2.eq_one_of_ne_zero h1
    · rcases F2.eq_zero_or_eq_one (majority t (fun i => 1 + v i)) with h3 | h3
      · rw [h3]; decide
      · exact absurd h3 h1

end Majority

/-! ### Error correction by one-bit teleportation -/

section EC

variable {t : ℕ}

/-- The locations of the error-correction gadget: the transversal preparation of the ancilla
block in `|0̄⟩ = |+⟩^{⊗n}`, the `2 t + 1` rounds of the `X̄ ⊗ X̄` measurement (block `0` is the
data, block `1` the ancilla block), and the transversal `X` measurement of the data block. -/
abbrev ECLoc (t : ℕ) : Type :=
  Fin (2 * t + 1) ⊕ MeasLoc (Fin 2) (2 * t + 1) t ⊕ Fin (2 * t + 1)

instance (t : ℕ) : DecidableEq (ECLoc t) := instDecidableEqSum

/-- The rounds of the `X̄ ⊗ X̄` measurement. -/
def ecRounds (ρ : ECLoc t → Pat) : MeasLoc (Fin 2) (2 * t + 1) t → Pat :=
  fun l => ρ (.inr (.inl l))

/-- The phase errors on the output (the ancilla block): those of its preparation and of the
`C-Z` faults on it. The errors of the input are measured out with the data block. -/
def ecOut (ρ : ECLoc t → Pat) : Fin (2 * t + 1) → F2 :=
  fun i => (ρ (.inl i)).1 + measData (ecRounds ρ) 1 i

/-- The flips of the `X` outcomes of the data block caused by the faults of the gadget. -/
def ecDataFlip (ρ : ECLoc t → Pat) : Fin (2 * t + 1) → F2 :=
  fun i => measData (ecRounds ρ) 0 i + (ρ (.inr (.inr i))).1

/-- The decoded outcome of `X̄ ⊗ X̄`; the ideal one is `(-1)^m`. -/
def ecM (ρ : ECLoc t → Pat) (m : F2) : F2 := measDecode (ecRounds ρ) m

/-- The decoded `Z̄` outcome of the data block with input error `e`; the ideal one is `(-1)^{m'}`.
-/
def ecM' (ρ : ECLoc t → Pat) (e : Fin (2 * t + 1) → F2) (m' : F2) : F2 :=
  majority t fun i => m' + (e i + ecDataFlip ρ i)

/-- The gadget decodes both outcomes correctly: the update `Z̄^m X̄^{m'}` of the Pauli frame of
`PhaseCodeGadgets.ecFrame_logical` is the right one, and the logical qubit is teleported
unchanged. A wrong `m` leaves a logical `Z̄`, a wrong `m'` a logical `X̄`
(`PhaseCodeGadgets.ecFrame2_logical`). -/
def ECGood (ρ : ECLoc t → Pat) (e : Fin (2 * t + 1) → F2) : Prop :=
  ∀ m m', ecM ρ m = m ∧ ecM' ρ e m' = m'

theorem count_ecLoc (ρ : ECLoc t → Pat) :
    count ρ = count (fun i => ρ (.inl i)) + count (ecRounds ρ) +
      count (fun i => ρ (.inr (.inr i))) := by
  rw [count_sum, count_sum (fun b => ρ (.inr b)), add_assoc]
  rfl

/-- **The output error of error correction is at most the number of its faults, whatever the
input** (the error-correction recovery property for phase errors). -/
theorem wt_ecOut_le (ρ : ECLoc t → Pat) : wt (ecOut ρ) ≤ count ρ := by
  have h1 := wt_le_count (fun i => ρ (.inl i)) id Function.injective_id Prod.fst rfl
  have h2 := wt_measData_le (ecRounds ρ) 1
  have h3 := wt_add_le (fun i => (ρ (.inl i)).1) (measData (ecRounds ρ) 1)
  have := count_ecLoc ρ
  simp only [id] at h1
  unfold ecOut
  change wt ((fun i => (ρ (.inl i)).1) + measData (ecRounds ρ) 1) ≤ _
  omega

theorem wt_ecDataFlip_le (ρ : ECLoc t → Pat) : wt (ecDataFlip ρ) ≤ count ρ := by
  have h1 := wt_le_count (fun i => ρ (.inr (.inr i))) id Function.injective_id Prod.fst rfl
  have h2 := wt_measData_le (ecRounds ρ) 0
  have h3 := wt_add_le (measData (ecRounds ρ) 0) (fun i => (ρ (.inr (.inr i))).1)
  have := count_ecLoc ρ
  simp only [id] at h1
  unfold ecDataFlip
  change wt (measData (ecRounds ρ) 0 + fun i => (ρ (.inr (.inr i))).1) ≤ _
  omega

/-- The decoded `Z̄` outcome is the ideal one plus the majority of the errors: an input error of
weight more than `t` decodes to a logical `X̄`, which the gadget then teleports. -/
theorem ecM'_eq_add (ρ : ECLoc t → Pat) (e : Fin (2 * t + 1) → F2) (m' : F2) :
    ecM' ρ e m' = m' + majority t (e + ecDataFlip ρ) :=
  majority_add m' (e + ecDataFlip ρ)

/-- **Error correction is correct when input errors and faults are at most `t`** (the
error-correction correctness property for phase errors, Gottesman, Section 15.7.2, p. 302: "the
transversal `X` measurement will pick up any pre-existing or new `Z` errors, but only ones in the
data block"). -/
theorem ecGood_of {ρ : ECLoc t → Pat} {e : Fin (2 * t + 1) → F2} (h : wt e + count ρ ≤ t) :
    ECGood ρ e := by
  intro m m'
  refine ⟨measDecode_eq ?_ m, majority_add_of_wt_le m' ?_⟩
  · have := count_ecLoc ρ
    omega
  · exact (wt_add_le e (ecDataFlip ρ)).trans (by have := wt_ecDataFlip_le ρ; omega)

end EC

/-! ### The other gadgets -/

section Gadgets

variable {t : ℕ}

/-- The logical `|+⟩` gadget: transversal `|+⟩` and the repeated `X̄` measurement. -/
abbrev PlusLoc (t : ℕ) : Type := Fin (2 * t + 1) ⊕ MeasLoc (Fin 1) (2 * t + 1) t

instance (t : ℕ) : DecidableEq (PlusLoc t) := instDecidableEqSum

/-- The output error of the `|+⟩` gadget. -/
def plusOut (ρ : PlusLoc t → Pat) : Fin (2 * t + 1) → F2 :=
  fun i => (ρ (.inl i)).1 + measData (fun l => ρ (.inr l)) 0 i

theorem wt_plusOut_le (ρ : PlusLoc t → Pat) : wt (plusOut ρ) ≤ count ρ := by
  have h1 := wt_le_count (fun i => ρ (.inl i)) id Function.injective_id Prod.fst rfl
  have h2 := wt_measData_le (fun l => ρ (.inr l)) 0
  have h3 := wt_add_le (fun i => (ρ (.inl i)).1) (measData (fun l => ρ (.inr l)) 0)
  have := count_sum ρ
  simp only [id] at h1
  unfold plusOut
  change wt ((fun i => (ρ (.inl i)).1) + measData (fun l => ρ (.inr l)) 0) ≤ _
  omega

/-- The output of the `CNOT` gadget on the block `A` (the physical target): its input error and
the faults on it. -/
def cnotOutA (ρ : Fin (2 * t + 1) → Pat) (eA : Fin (2 * t + 1) → F2) : Fin (2 * t + 1) → F2 :=
  eA + fun i => (ρ i).1

/-- The output of the `CNOT` gadget on the block `B` (the physical control): a phase error on
the target is copied to the control (`PhaseCodeGadgets.cnot_ofZ`,
`PhaseCodeGadgets.revCnot_ofZ`). -/
def cnotOutB (ρ : Fin (2 * t + 1) → Pat) (eA eB : Fin (2 * t + 1) → F2) : Fin (2 * t + 1) → F2 :=
  eB + eA + fun i => (ρ i).2

theorem wt_cnotOutA_le (ρ : Fin (2 * t + 1) → Pat) (eA : Fin (2 * t + 1) → F2) :
    wt (cnotOutA ρ eA) ≤ wt eA + count ρ :=
  (wt_add_le _ _).trans (Nat.add_le_add_left (wt_le_count ρ id Function.injective_id Prod.fst rfl)
    _)

theorem wt_cnotOutB_le (ρ : Fin (2 * t + 1) → Pat) (eA eB : Fin (2 * t + 1) → F2) :
    wt (cnotOutB ρ eA eB) ≤ wt eA + wt eB + count ρ := by
  have h1 := wt_add_le (eB + eA) (fun i => (ρ i).2)
  have h2 := wt_add_le eB eA
  have h3 := wt_le_count ρ id Function.injective_id Prod.snd rfl
  simp only [id] at h3
  unfold cnotOutB
  omega

/-- The locations of the measurement-based `CNOT` of Figure 15.9 encoded in the phase code:
the transversal preparations of the ancilla blocks `1` and `2` in `|0̄⟩`, the rounds of
`X̄_B X̄_2` (blocks `B, 2`) and of `X̄_A X̄_B X̄_1` (blocks `A, B, 1`), and the transversal `X`
measurements of the data blocks `A` and `B` (their `Z̄`). -/
abbrev MCLoc (t : ℕ) : Type :=
  Fin (2 * t + 1) ⊕ Fin (2 * t + 1) ⊕ MeasLoc (Fin 2) (2 * t + 1) t ⊕
    MeasLoc (Fin 3) (2 * t + 1) t ⊕ Fin (2 * t + 1) ⊕ Fin (2 * t + 1)

instance (t : ℕ) : DecidableEq (MCLoc t) := instDecidableEqSum

section MC

variable (ρ : MCLoc t → Pat)

/-- The rounds of `X̄_B X̄_2`. -/
def mcRounds1 : MeasLoc (Fin 2) (2 * t + 1) t → Pat := fun l => ρ (.inr (.inr (.inl l)))

/-- The rounds of `X̄_A X̄_B X̄_1`. -/
def mcRounds2 : MeasLoc (Fin 3) (2 * t + 1) t → Pat := fun l => ρ (.inr (.inr (.inr (.inl l))))

/-- The output error of the ancilla block `1`, which receives the data `A`. -/
def mcOut1 : Fin (2 * t + 1) → F2 := fun i => (ρ (.inl i)).1 + measData (mcRounds2 ρ) 2 i

/-- The output error of the ancilla block `2`, which receives the data `B`. -/
def mcOut2 : Fin (2 * t + 1) → F2 := fun i => (ρ (.inr (.inl i))).1 + measData (mcRounds1 ρ) 1 i

/-- The flips of the transversal `X` measurement of the data block `A`. -/
def mcFlipA : Fin (2 * t + 1) → F2 :=
  fun i => measData (mcRounds2 ρ) 0 i + (ρ (.inr (.inr (.inr (.inr (.inl i)))))).1

/-- The flips of the transversal `X` measurement of the data block `B`. -/
def mcFlipB : Fin (2 * t + 1) → F2 :=
  fun i => measData (mcRounds1 ρ) 0 i + measData (mcRounds2 ρ) 1 i +
    (ρ (.inr (.inr (.inr (.inr (.inr i)))))).1

/-- All four decoded outcomes of Figure 15.9 are the ideal ones, for inputs with errors `eA`,
`eB`: the frame updates of `BiasGadgets.cnotFrame4` are then the right ones. -/
def MCGood (eA eB : Fin (2 * t + 1) → F2) : Prop :=
  (∀ x, measDecode (mcRounds1 ρ) x = x) ∧ (∀ x, measDecode (mcRounds2 ρ) x = x) ∧
    (∀ z, majority t (fun i => z + (eA i + mcFlipA ρ i)) = z) ∧
    ∀ z, majority t (fun i => z + (eB i + mcFlipB ρ i)) = z

theorem count_mcLoc : count ρ = count (fun i => ρ (.inl i)) + count (fun i => ρ (.inr (.inl i))) +
    count (mcRounds1 ρ) + count (mcRounds2 ρ) + count (fun i => ρ (.inr (.inr (.inr (.inr
      (.inl i)))))) + count (fun i => ρ (.inr (.inr (.inr (.inr (.inr i)))))) := by
  rw [count_sum, count_sum (fun b => ρ (.inr b)), count_sum (fun b => ρ (.inr (.inr b))),
    count_sum (fun b => ρ (.inr (.inr (.inr b)))),
    count_sum (fun b => ρ (.inr (.inr (.inr (.inr b)))))]
  unfold mcRounds1 mcRounds2
  omega

theorem wt_mcOut1_le : wt (mcOut1 ρ) ≤ count ρ := by
  have h1 := wt_le_count (fun i => ρ (.inl i)) id Function.injective_id Prod.fst rfl
  have h2 := wt_measData_le (mcRounds2 ρ) 2
  have h3 := wt_add_le (fun i => (ρ (.inl i)).1) (measData (mcRounds2 ρ) 2)
  have := count_mcLoc ρ
  simp only [id] at h1
  change wt ((fun i => (ρ (.inl i)).1) + measData (mcRounds2 ρ) 2) ≤ _
  omega

theorem wt_mcOut2_le : wt (mcOut2 ρ) ≤ count ρ := by
  have h1 := wt_le_count (fun i => ρ (.inr (.inl i))) id Function.injective_id Prod.fst rfl
  have h2 := wt_measData_le (mcRounds1 ρ) 1
  have h3 := wt_add_le (fun i => (ρ (.inr (.inl i))).1) (measData (mcRounds1 ρ) 1)
  have := count_mcLoc ρ
  simp only [id] at h1
  change wt ((fun i => (ρ (.inr (.inl i))).1) + measData (mcRounds1 ρ) 1) ≤ _
  omega

/-- **Fault tolerance of the encoded Figure 15.9** for phase faults: with input errors and
faults at most `t` in total, all four decoded outcomes are right. -/
theorem mcGood_of {eA eB : Fin (2 * t + 1) → F2} (h : wt eA + wt eB + count ρ ≤ t) :
    MCGood ρ eA eB := by
  have hc := count_mcLoc ρ
  have hA1 := wt_le_count (fun i => ρ (.inr (.inr (.inr (.inr (.inl i)))))) id
    Function.injective_id Prod.fst rfl
  have hB1 := wt_le_count (fun i => ρ (.inr (.inr (.inr (.inr (.inr i)))))) id
    Function.injective_id Prod.fst rfl
  simp only [id] at hA1 hB1
  have hA2 := wt_measData_le (mcRounds2 ρ) 0
  have hB2 := wt_measData_le (mcRounds1 ρ) 0
  have hB3 := wt_measData_le (mcRounds2 ρ) 1
  refine ⟨fun x => measDecode_eq (by omega) x, fun x => measDecode_eq (by omega) x,
    fun z => majority_add_of_wt_le z ?_, fun z => majority_add_of_wt_le z ?_⟩
  · change wt (eA + mcFlipA ρ) ≤ t
    have h1 := wt_add_le eA (mcFlipA ρ)
    have h2 : wt (mcFlipA ρ) ≤ wt (measData (mcRounds2 ρ) 0) +
        wt (fun i => (ρ (.inr (.inr (.inr (.inr (.inl i)))))).1) := wt_add_le _ _
    omega
  · change wt (eB + mcFlipB ρ) ≤ t
    have h1 := wt_add_le eB (mcFlipB ρ)
    have h2 : wt (mcFlipB ρ) ≤ wt (measData (mcRounds1 ρ) 0 + measData (mcRounds2 ρ) 1) +
        wt (fun i => (ρ (.inr (.inr (.inr (.inr (.inr i)))))).1) := wt_add_le _ _
    have h3 := wt_add_le (measData (mcRounds1 ρ) 0) (measData (mcRounds2 ρ) 1)
    omega

end MC

end Gadgets

/-! ### Correctness of the extended rectangles -/

section ExRecGood

variable {t : ℕ}

/-- **Memory**: two error corrections with at most `t` faults in total; the second decodes
correctly, whatever the input of the first. -/
theorem memGood_of (ρ : ECLoc t ⊕ ECLoc t → Pat) (h : count ρ ≤ t) :
    ECGood (fun l => ρ (.inr l)) (ecOut fun l => ρ (.inl l)) := by
  rw [count_sum] at h
  exact ecGood_of (by have := wt_ecOut_le fun l => ρ (.inl l); omega)

/-- **Logical `|0⟩`** followed by error correction. -/
theorem prepZeroGood_of (ρ : Fin (2 * t + 1) ⊕ ECLoc t → Pat) (h : count ρ ≤ t) :
    ECGood (fun l => ρ (.inr l)) fun i => (ρ (.inl i)).1 := by
  rw [count_sum] at h
  have := wt_le_count (fun i => ρ (.inl i)) id Function.injective_id Prod.fst rfl
  simp only [id] at this
  exact ecGood_of (by omega)

/-- **Logical `|+⟩`** followed by error correction: the frame update is right and the error
correction decodes correctly. -/
theorem prepPlusGood_of (ρ : PlusLoc t ⊕ ECLoc t → Pat) (h : count ρ ≤ t) :
    (∀ x, measDecode (fun l => ρ (.inl (.inr l))) x = x) ∧
      ECGood (fun l => ρ (.inr l)) (plusOut fun l => ρ (.inl l)) := by
  have hp := wt_plusOut_le fun l => ρ (.inl l)
  rw [count_sum] at h
  rw [count_sum (fun l => ρ (.inl l))] at h hp
  exact ⟨fun x => measDecode_eq (by omega) x, ecGood_of (by omega)⟩

/-- **Logical `Z̄` measurement** after error correction: the decoded outcome is right. -/
theorem measZGood_of (ρ : ECLoc t ⊕ Fin (2 * t + 1) → Pat) (h : count ρ ≤ t) (z : F2) :
    majority t (fun i => z + ((ecOut fun l => ρ (.inl l)) i + (ρ (.inr i)).1)) = z := by
  rw [count_sum] at h
  refine majority_add_of_wt_le z ?_
  have h1 := wt_ecOut_le fun l => ρ (.inl l)
  have h2 := wt_le_count (fun i => ρ (.inr i)) id Function.injective_id Prod.fst rfl
  simp only [id] at h2
  have h3 := wt_add_le (ecOut fun l => ρ (.inl l)) fun i => (ρ (.inr i)).1
  change wt ((ecOut fun l => ρ (.inl l)) + fun i => (ρ (.inr i)).1) ≤ t
  omega

/-- **Logical `X̄` measurement** (Figure 15.8, repeated) between error corrections. -/
theorem measXGood_of (ρ : ECLoc t ⊕ MeasLoc (Fin 1) (2 * t + 1) t ⊕ ECLoc t → Pat)
    (h : count ρ ≤ t) :
    (∀ x, measDecode (fun l => ρ (.inr (.inl l))) x = x) ∧
      ECGood (fun l => ρ (.inr (.inr l)))
        ((ecOut fun l => ρ (.inl l)) + measData (fun l => ρ (.inr (.inl l))) 0) := by
  rw [count_sum, count_sum (fun l => ρ (.inr l))] at h
  refine ⟨fun x => measDecode_eq (by omega) x, ecGood_of ?_⟩
  have h1 := wt_ecOut_le fun l => ρ (.inl l)
  have h2 := wt_measData_le (fun l => ρ (.inr (.inl l))) 0
  have h3 := wt_add_le (ecOut fun l => ρ (.inl l)) (measData (fun l => ρ (.inr (.inl l))) 0)
  omega

theorem count_fin2_prod (ρ : Fin 2 × ECLoc t → Pat) :
    count ρ = count (fun l => ρ (0, l)) + count (fun l => ρ (1, l)) := by
  rw [count_prod, Fin.sum_univ_two]

/-- **Logical `CNOT`** (transversal, from `B` to `A`) between error corrections on both blocks:
the phase errors copied from `A` to `B` are counted in the error correction of `B`. -/
theorem cnotGood_of (ρ : (Fin 2 × ECLoc t) ⊕ Fin (2 * t + 1) ⊕ (Fin 2 × ECLoc t) → Pat)
    (h : count ρ ≤ t) :
    ECGood (fun l => ρ (.inr (.inr (0, l))))
        (cnotOutA (fun i => ρ (.inr (.inl i))) (ecOut fun l => ρ (.inl (0, l)))) ∧
      ECGood (fun l => ρ (.inr (.inr (1, l))))
        (cnotOutB (fun i => ρ (.inr (.inl i))) (ecOut fun l => ρ (.inl (0, l)))
          (ecOut fun l => ρ (.inl (1, l)))) := by
  rw [count_sum, count_sum (fun l => ρ (.inr l)), count_fin2_prod, count_fin2_prod] at h
  have hA := wt_ecOut_le fun l => ρ (.inl (0, l))
  have hB := wt_ecOut_le fun l => ρ (.inl (1, l))
  have h1 := wt_cnotOutA_le (fun i => ρ (.inr (.inl i))) (ecOut fun l => ρ (.inl (0, l)))
  have h2 := wt_cnotOutB_le (fun i => ρ (.inr (.inl i))) (ecOut fun l => ρ (.inl (0, l)))
    (ecOut fun l => ρ (.inl (1, l)))
  exact ⟨ecGood_of (by omega), ecGood_of (by omega)⟩

/-- **The measurement-based `CNOT`** (Figure 15.9 encoded) between error corrections. -/
theorem measCnotGood_of (ρ : (Fin 2 × ECLoc t) ⊕ MCLoc t ⊕ (Fin 2 × ECLoc t) → Pat)
    (h : count ρ ≤ t) :
    MCGood (fun l => ρ (.inr (.inl l))) (ecOut fun l => ρ (.inl (0, l)))
        (ecOut fun l => ρ (.inl (1, l))) ∧
      ECGood (fun l => ρ (.inr (.inr (0, l)))) (mcOut1 fun l => ρ (.inr (.inl l))) ∧
      ECGood (fun l => ρ (.inr (.inr (1, l)))) (mcOut2 fun l => ρ (.inr (.inl l))) := by
  rw [count_sum, count_sum (fun l => ρ (.inr l)), count_fin2_prod, count_fin2_prod] at h
  have hA := wt_ecOut_le fun l => ρ (.inl (0, l))
  have hB := wt_ecOut_le fun l => ρ (.inl (1, l))
  have h1 := wt_mcOut1_le fun l => ρ (.inr (.inl l))
  have h2 := wt_mcOut2_le fun l => ρ (.inr (.inl l))
  exact ⟨mcGood_of _ (by omega), ecGood_of (by omega), ecGood_of (by omega)⟩

end ExRecGood

/-! ### Extended rectangles -/

section ExRec

/-- An extended rectangle of the phase-code protocol: its locations, and the property of a
realization of phase faults that every decoded outcome is the ideal one. -/
structure ExRec where
  /-- The locations. -/
  Loc : Type
  [fintype : Fintype Loc]
  [decEq : DecidableEq Loc]
  /-- The realization of phase faults is correct. -/
  Good : (Loc → Pat) → Prop

attribute [instance] ExRec.fintype ExRec.decEq

namespace ExRec

/-- The extended rectangle tolerates `t` phase faults. -/
def IsFT (E : ExRec) (t : ℕ) : Prop := ∀ ρ : E.Loc → Pat, count ρ ≤ t → E.Good ρ

variable (t : ℕ)

/-- Memory: two error corrections; correct when the second decodes correctly. -/
def mem : ExRec where
  Loc := ECLoc t ⊕ ECLoc t
  Good ρ := ECGood (fun l => ρ (.inr l)) (ecOut fun l => ρ (.inl l))

/-- Logical `|0⟩` (transversal `|+⟩`) followed by error correction. -/
def prepZero : ExRec where
  Loc := Fin (2 * t + 1) ⊕ ECLoc t
  Good ρ := ECGood (fun l => ρ (.inr l)) fun i => (ρ (.inl i)).1

/-- Logical `|+⟩` followed by error correction: the `X̄` outcome is right (so the frame update
is right) and the error correction decodes correctly. -/
def prepPlus : ExRec where
  Loc := PlusLoc t ⊕ ECLoc t
  Good ρ := (∀ x, measDecode (fun l => ρ (.inl (.inr l))) x = x) ∧
    ECGood (fun l => ρ (.inr l)) (plusOut fun l => ρ (.inl l))

/-- Error correction followed by the logical `Z̄` measurement (transversal `X`, majority). -/
def measZ : ExRec where
  Loc := ECLoc t ⊕ Fin (2 * t + 1)
  Good ρ := ∀ z, majority t (fun i => z + ((ecOut fun l => ρ (.inl l)) i + (ρ (.inr i)).1)) = z

/-- Error correction, the non-destructive logical `X̄` measurement (Figure 15.8, repeated), and
error correction. -/
def measX : ExRec where
  Loc := ECLoc t ⊕ MeasLoc (Fin 1) (2 * t + 1) t ⊕ ECLoc t
  Good ρ := (∀ x, measDecode (fun l => ρ (.inr (.inl l))) x = x) ∧
    ECGood (fun l => ρ (.inr (.inr l)))
      ((ecOut fun l => ρ (.inl l)) + measData (fun l => ρ (.inr (.inl l))) 0)

/-- Error corrections on both blocks, the transversal `CNOT` from `B` to `A` (the logical `CNOT`
from `A` to `B`), and error corrections on both blocks. -/
def cnot : ExRec where
  Loc := (Fin 2 × ECLoc t) ⊕ Fin (2 * t + 1) ⊕ (Fin 2 × ECLoc t)
  Good ρ :=
    ECGood (fun l => ρ (.inr (.inr (0, l))))
        (cnotOutA (fun i => ρ (.inr (.inl i))) (ecOut fun l => ρ (.inl (0, l)))) ∧
      ECGood (fun l => ρ (.inr (.inr (1, l))))
        (cnotOutB (fun i => ρ (.inr (.inl i))) (ecOut fun l => ρ (.inl (0, l)))
          (ecOut fun l => ρ (.inl (1, l))))

/-- Error corrections on both data blocks, the encoded measurement-based `CNOT` of Figure 15.9,
and error corrections on the two blocks that receive the data. -/
def measCnot : ExRec where
  Loc := (Fin 2 × ECLoc t) ⊕ MCLoc t ⊕ (Fin 2 × ECLoc t)
  Good ρ :=
    MCGood (fun l => ρ (.inr (.inl l))) (ecOut fun l => ρ (.inl (0, l)))
        (ecOut fun l => ρ (.inl (1, l))) ∧
      ECGood (fun l => ρ (.inr (.inr (0, l)))) (mcOut1 fun l => ρ (.inr (.inl l))) ∧
      ECGood (fun l => ρ (.inr (.inr (1, l)))) (mcOut2 fun l => ρ (.inr (.inl l)))

theorem isFT_mem : (mem t).IsFT t := fun ρ h => memGood_of ρ h

theorem isFT_prepZero : (prepZero t).IsFT t := fun ρ h => prepZeroGood_of ρ h

theorem isFT_prepPlus : (prepPlus t).IsFT t := fun ρ h => prepPlusGood_of ρ h

theorem isFT_measZ : (measZ t).IsFT t := fun ρ h => measZGood_of ρ h

theorem isFT_measX : (measX t).IsFT t := fun ρ h => measXGood_of ρ h

theorem isFT_cnot : (cnot t).IsFT t := fun ρ h => cnotGood_of ρ h

theorem isFT_measCnot : (measCnot t).IsFT t := fun ρ h => measCnotGood_of ρ h

/-- The extended rectangles of the protocol: with a bias-preserving `CNOT` (`bp = true`) the
transversal one, otherwise the measurement-based one of Figure 15.9. -/
def gateSet (bp : Bool) (t : ℕ) : List ExRec :=
  [mem t, prepZero t, prepPlus t, measZ t, measX t, if bp then cnot t else measCnot t]

/-- **Every extended rectangle of the phase-code protocol with at most `t` phase faults is
correct** (Gottesman, Section 15.7.2: the gadgets "satisf[y] the usual fault-tolerant
properties, but for numbers of phase errors instead of numbers of general Pauli errors"). -/
theorem isFT_of_mem_gateSet {bp : Bool} {t : ℕ} {E : ExRec} (hE : E ∈ gateSet bp t) :
    E.IsFT t := by
  simp only [gateSet, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isFT_mem t
  · exact isFT_prepZero t
  · exact isFT_prepPlus t
  · exact isFT_measZ t
  · exact isFT_measX t
  · cases bp
    · exact isFT_measCnot t
    · exact isFT_cnot t

end ExRec

/-! ### Sizes of the extended rectangles -/

/-- The number of locations of the largest extended rectangle of the protocol, with
`n = 2 t + 1`: `8 n² + 17 n` with a bias-preserving `CNOT`, `13 n² + 24 n` without. -/
def exRecSize (bp : Bool) (t : ℕ) : ℕ :=
  if bp then 8 * (2 * t + 1) ^ 2 + 17 * (2 * t + 1) else 13 * (2 * t + 1) ^ 2 + 24 * (2 * t + 1)

theorem card_ecLoc (t : ℕ) : Fintype.card (ECLoc t) = 2 * (2 * t + 1) ^ 2 + 4 * (2 * t + 1) := by
  simp only [ECLoc, MeasLoc, RoundLoc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unique]
  ring

theorem card_mcLoc (t : ℕ) : Fintype.card (MCLoc t) = 5 * (2 * t + 1) ^ 2 + 8 * (2 * t + 1) := by
  simp only [MCLoc, MeasLoc, RoundLoc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unique]
  ring

/-- The extended rectangle of the measurement-based `CNOT` has `13 n² + 24 n` locations: `189`
for `t = 1`, against `123` for the transversal `CNOT`. -/
theorem card_measCnotExRec (t : ℕ) :
    Fintype.card (ExRec.measCnot t).Loc = 13 * (2 * t + 1) ^ 2 + 24 * (2 * t + 1) := by
  change Fintype.card ((Fin 2 × ECLoc t) ⊕ MCLoc t ⊕ (Fin 2 × ECLoc t)) = _
  simp only [ECLoc, MCLoc, MeasLoc, RoundLoc, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_unique]
  ring

theorem card_cnotExRec (t : ℕ) :
    Fintype.card (ExRec.cnot t).Loc = 8 * (2 * t + 1) ^ 2 + 17 * (2 * t + 1) := by
  change Fintype.card ((Fin 2 × ECLoc t) ⊕ Fin (2 * t + 1) ⊕ (Fin 2 × ECLoc t)) = _
  simp only [ECLoc, MeasLoc, RoundLoc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unique]
  ring

theorem card_le_exRecSize {bp : Bool} {t : ℕ} {E : ExRec} (hE : E ∈ ExRec.gateSet bp t) :
    Fintype.card E.Loc ≤ exRecSize bp t := by
  simp only [ExRec.gateSet, List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl
  · change Fintype.card (ECLoc t ⊕ ECLoc t) ≤ _
    simp only [ECLoc, MeasLoc, RoundLoc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unique]
    cases bp <;> simp only [exRecSize, Bool.false_eq_true, ↓reduceIte] <;> ring_nf <;> omega
  · change Fintype.card (Fin (2 * t + 1) ⊕ ECLoc t) ≤ _
    simp only [ECLoc, MeasLoc, RoundLoc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unique]
    cases bp <;> simp only [exRecSize, Bool.false_eq_true, ↓reduceIte] <;> ring_nf <;> omega
  · change Fintype.card (PlusLoc t ⊕ ECLoc t) ≤ _
    simp only [PlusLoc, ECLoc, MeasLoc, RoundLoc, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_unique]
    cases bp <;> simp only [exRecSize, Bool.false_eq_true, ↓reduceIte] <;> ring_nf <;> omega
  · change Fintype.card (ECLoc t ⊕ Fin (2 * t + 1)) ≤ _
    simp only [ECLoc, MeasLoc, RoundLoc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unique]
    cases bp <;> simp only [exRecSize, Bool.false_eq_true, ↓reduceIte] <;> ring_nf <;> omega
  · change Fintype.card (ECLoc t ⊕ MeasLoc (Fin 1) (2 * t + 1) t ⊕ ECLoc t) ≤ _
    simp only [ECLoc, MeasLoc, RoundLoc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unique]
    cases bp <;> simp only [exRecSize, Bool.false_eq_true, ↓reduceIte] <;> ring_nf <;> omega
  · cases bp
    · simp only [Bool.false_eq_true, ↓reduceIte, card_measCnotExRec, exRecSize, le_refl]
    · simp only [↓reduceIte, card_cnotExRec, exRecSize, le_refl]

end ExRec

/-! ### Two kinds of faults, and bad extended rectangles -/

section Noise

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The rates of the two-kind noise model on the locations `L`: `inl l` is a phase fault at `l`,
with rate `p_Z`, and `inr l` a fault of any other kind at `l`, with rate `p_X`. -/
def biasedRate (pZ pX : ℝ) : L ⊕ L → ℝ := Sum.elim (fun _ => pZ) fun _ => pX

/-- The realization `ρ` of phase faults is allowed by the fault path `Φ`: its faulty locations
are phase-faulty in `Φ`. -/
def Within (Φ : Finset (L ⊕ L)) (ρ : L → Pat) : Prop := ∀ l, ρ l ≠ 0 → Sum.inl l ∈ Φ

/-- An extended rectangle is *bad* for the fault path `Φ` when `Φ` has a non-phase fault in it,
or when some realization of its phase faults allowed by `Φ` is incorrect. A non-phase fault is
counted as a failure whatever it does: the protocol is not designed to correct it. -/
def IsBad (Good : (L → Pat) → Prop) (Φ : Finset (L ⊕ L)) : Prop :=
  (∃ l, Sum.inr l ∈ Φ) ∨ ∃ ρ, Within Φ ρ ∧ ¬ Good ρ

/-- The malignant family: `t + 1` phase-faulty locations, or one location with a non-phase
fault. -/
def malFamily (t : ℕ) : Finset (Finset (L ⊕ L)) :=
  (univ.powersetCard (t + 1)).image (fun S => S.map Function.Embedding.inl) ∪
    univ.image fun l => {Sum.inr l}

/-- **Every bad fault path contains a malignant set**, when the extended rectangle tolerates `t`
phase faults. -/
theorem exists_malFamily_subset {Good : (L → Pat) → Prop} {t : ℕ}
    (hG : ∀ ρ, count ρ ≤ t → Good ρ) {Φ : Finset (L ⊕ L)} (hΦ : IsBad Good Φ) :
    ∃ S ∈ malFamily t, S ⊆ Φ := by
  rcases hΦ with ⟨l, hl⟩ | ⟨ρ, hρ, hbad⟩
  · exact ⟨{Sum.inr l}, mem_union_right _ (mem_image_of_mem _ (mem_univ l)),
      singleton_subset_iff.2 hl⟩
  · have hc : t + 1 ≤ #({l | ρ l ≠ 0} : Finset L) := by
      by_contra h
      exact hbad (hG ρ (by unfold count; omega))
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hc
    refine ⟨S.map Function.Embedding.inl, mem_union_left _ (mem_image_of_mem _
      (mem_powersetCard.2 ⟨subset_univ _, hcard⟩)), fun x hx => ?_⟩
    obtain ⟨l, hl, rfl⟩ := mem_map.1 hx
    exact hρ l (by simpa using hS hl)

/-- The rate of the malignant family is at most `C(A, t + 1) p_Z^{t+1} + A p_X`, for `A` the
number of locations: the level-1 rate of Gottesman's Theorem 14.6 (`LevelReduction.rate`) for
this family. -/
theorem sum_malFamily_le (t : ℕ) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) :
    ∑ S ∈ malFamily (L := L) t, ∏ l ∈ S, biasedRate pZ pX l ≤
      ((Fintype.card L).choose (t + 1) : ℝ) * pZ ^ (t + 1) + Fintype.card L * pX := by
  have hnn : ∀ S : Finset (L ⊕ L), 0 ≤ ∏ l ∈ S, biasedRate pZ pX l := fun S =>
    prod_nonneg fun l _ => by cases l <;> simp [biasedRate, hZ, hX]
  have hU : ∀ A B : Finset (Finset (L ⊕ L)),
      ∑ S ∈ A ∪ B, ∏ l ∈ S, biasedRate pZ pX l ≤
        ∑ S ∈ A, ∏ l ∈ S, biasedRate pZ pX l + ∑ S ∈ B, ∏ l ∈ S, biasedRate pZ pX l :=
    fun A B => (le_add_of_nonneg_right (sum_nonneg fun S _ => hnn S)).trans_eq sum_union_inter
  refine (hU _ _).trans (add_le_add ?_ ?_)
  · refine (sum_image_le_sum_of_nonneg _ _ _ hnn).trans (le_of_eq ?_)
    have h1 : ∀ S ∈ (univ : Finset L).powersetCard (t + 1),
        ∏ l ∈ S.map Function.Embedding.inl, biasedRate pZ pX l = pZ ^ (t + 1) := fun S hS => by
      rw [prod_map, ← (mem_powersetCard.1 hS).2]
      simp [biasedRate]
    rw [sum_congr rfl h1, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  · refine (sum_image_le_sum_of_nonneg _ _ _ hnn).trans (le_of_eq ?_)
    simp [biasedRate]

/-- **The probability that an extended rectangle is bad** (the derived recursion of Section
15.7.2): if it tolerates `t` phase faults and has `A` locations, then under local stochastic
noise with rate `p_Z` for phase faults and `p_X` for other faults the probability that it is bad
is at most `C(A, t + 1) p_Z^{t+1} + A p_X`. -/
theorem sum_isBad_le {w : Finset (L ⊕ L) → ℝ} {pZ pX : ℝ}
    (hw : IsLocalStochastic w (biasedRate pZ pX)) (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    {Good : (L → Pat) → Prop} {t : ℕ} (hG : ∀ ρ, count ρ ≤ t → Good ρ)
    [DecidablePred (IsBad Good)] :
    ∑ Φ with IsBad Good Φ, w Φ ≤
      ((Fintype.card L).choose (t + 1) : ℝ) * pZ ^ (t + 1) + Fintype.card L * pX :=
  (hw.sum_le_sum_of_exists_subset _ (malFamily t) fun _ hΦ =>
    exists_malFamily_subset hG hΦ).trans (sum_malFamily_le t hZ hX)

end Noise

/-! ### The derived threshold surface -/

section Region

/-- The bound `C(A, t + 1) p_Z^{t+1} + A p_X` on the probability that an extended rectangle of
`A` locations tolerating `t` phase faults is bad. -/
def failBound (A t : ℕ) (pZ pX : ℝ) : ℝ := (A.choose (t + 1) : ℝ) * pZ ^ (t + 1) + A * pX

theorem failBound_mono {A A' t : ℕ} (hA : A ≤ A') {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) :
    failBound A t pZ pX ≤ failBound A' t pZ pX := by
  unfold failBound
  gcongr

/-- **The derived threshold region** in the plane of phase and non-phase error rates (Gottesman,
Section 15.7.2, p. 304: "instead of a threshold value, there is a threshold surface in the space
of phase and non-phase error rates"): for some `t`, the extended rectangles of the phase code of
length `2 t + 1` are bad with probability below the threshold `p_T` of the outer code. The
constants are those of the gadgets, not assumed. -/
def InDerivedRegion (bp : Bool) (pT pZ pX : ℝ) : Prop :=
  ∃ t, failBound (exRecSize bp t) t pZ pX < pT

/-- **The main theorem: below the derived threshold surface every extended rectangle is good
with probability above `1 - p_T`.** For `(p_Z, p_X)` in the derived region there is a length
`2 t + 1` of the phase code such that, under any local stochastic noise with rates `p_Z` for
phase faults and `p_X` for other faults, each extended rectangle of the protocol is bad with
probability less than `p_T`. The logical failures are then faults of the next level, of any
kind, which an outer code with threshold `p_T` corrects. -/
theorem sum_isBad_lt_of_inDerivedRegion {bp : Bool} {pT pZ pX : ℝ}
    (h : InDerivedRegion bp pT pZ pX) (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) :
    ∃ t, ∀ E ∈ ExRec.gateSet bp t, E.IsFT t ∧
      ∀ w : Finset (E.Loc ⊕ E.Loc) → ℝ, IsLocalStochastic w (biasedRate pZ pX) →
        ∀ [DecidablePred (IsBad E.Good)], ∑ Φ with IsBad E.Good Φ, w Φ < pT := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, fun E hE => ⟨ExRec.isFT_of_mem_gateSet hE, fun w hw _ => ?_⟩⟩
  exact ((sum_isBad_le hw hZ hX (ExRec.isFT_of_mem_gateSet hE)).trans
    (failBound_mono (card_le_exRecSize hE) hZ hX)).trans_lt ht

theorem InDerivedRegion.mono_pX {bp : Bool} {pT pZ pX pX' : ℝ}
    (h : InDerivedRegion bp pT pZ pX) (hle : pX' ≤ pX) : InDerivedRegion bp pT pZ pX' := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, lt_of_le_of_lt ?_ ht⟩
  unfold failBound
  gcongr

theorem InDerivedRegion.mono_pZ {bp : Bool} {pT pZ pZ' pX : ℝ}
    (h : InDerivedRegion bp pT pZ pX) (hZ : 0 ≤ pZ') (hle : pZ' ≤ pZ) :
    InDerivedRegion bp pT pZ' pX := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, lt_of_le_of_lt ?_ ht⟩
  unfold failBound
  gcongr

/-- **Below the phase threshold of some length, small non-phase rates are tolerated.** -/
theorem exists_pos_inDerivedRegion {bp : Bool} {pT pZ : ℝ} {t : ℕ}
    (h : ((exRecSize bp t).choose (t + 1) : ℝ) * pZ ^ (t + 1) < pT) :
    ∃ δ > 0, ∀ pX, pX < δ → InDerivedRegion bp pT pZ pX := by
  set A : ℝ := (exRecSize bp t : ℝ)
  set g := pT - ((exRecSize bp t).choose (t + 1) : ℝ) * pZ ^ (t + 1)
  have hg : 0 < g := sub_pos.2 h
  have hA : 0 ≤ A := Nat.cast_nonneg _
  refine ⟨g / (A + 1), div_pos hg (by linarith), fun pX hpX => ⟨t, ?_⟩⟩
  have h1 : A * pX ≤ A * (g / (A + 1)) := mul_le_mul_of_nonneg_left hpX.le hA
  have h2 : A * (g / (A + 1)) < g := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  unfold failBound
  linarith

/-- **For `t = 1` the derived region is the first level of `PhaseRepetition.InThresholdRegion`**,
with the constants `C = C(A₁, 2)` and `A = A₁` of the recursion `p ↦ C p²` and of the
amplification of non-phase errors derived from the gadgets instead of assumed. Only the first
level is derived: a failed level-1 location has logical errors of both kinds
(`exists_ecM_ne`, `exists_ecM'_ne`), so the next level is a code for general errors. -/
theorem inThresholdRegion_of_failBound_one {bp : Bool} {pT pZ pX : ℝ}
    (h : failBound (exRecSize bp 1) 1 pZ pX < pT) :
    InThresholdRegion ((exRecSize bp 1).choose 2) (exRecSize bp 1) pT pZ pX := by
  refine ⟨1, ?_⟩
  have hC : ((exRecSize bp 1).choose 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by cases bp <;> decide)).ne'
  unfold failBound at h
  convert h using 2
  · rw [pow_one, mul_pow, ← mul_assoc, sq, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
  · rw [pow_one]

theorem exRecSize_zero_le (bp : Bool) (t : ℕ) : exRecSize bp 0 ≤ exRecSize bp t := by
  cases bp <;> simp only [exRecSize, Bool.false_eq_true, ↓reduceIte] <;> gcongr <;> omega

/-- **Non-phase errors are amplified**: in the derived region `A₀ p_X < p_T`, with `A₀ = 25`
(bias-preserving `CNOT`) or `37` (Figure 15.9) the smallest extended rectangle, whereas the
outer code alone tolerates non-phase rates up to `p_T`. The protocol does not help unless phase
errors dominate (Gottesman, p. 304). -/
theorem pX_lt_of_inDerivedRegion {bp : Bool} {pT pZ pX : ℝ} (h : InDerivedRegion bp pT pZ pX)
    (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) : (exRecSize bp 0 : ℝ) * pX < pT := by
  obtain ⟨t, ht⟩ := h
  unfold failBound at ht
  have h1 : (exRecSize bp 0 : ℝ) * pX ≤ exRecSize bp t * pX :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast exRecSize_zero_le bp t) hX
  have h2 : 0 ≤ ((exRecSize bp t).choose (t + 1) : ℝ) * pZ ^ (t + 1) := by positivity
  linarith

theorem exRecSize_zero (bp : Bool) : exRecSize bp 0 = if bp then 25 else 37 := by
  cases bp <;> rfl

/-- **Phase errors above the outer threshold are tolerated** when the outer threshold is small:
if `C(A₁, 2) p_T < 1`, then `(p_Z, 0)` is in the derived region for some `p_Z > p_T`. -/
theorem exists_inDerivedRegion_pT_lt {bp : Bool} {pT : ℝ} (hpT : 0 < pT)
    (hC : ((exRecSize bp 1).choose 2 : ℝ) * pT < 1) :
    ∃ pZ, pT < pZ ∧ InDerivedRegion bp pT pZ 0 := by
  set C : ℝ := ((exRecSize bp 1).choose 2 : ℝ)
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have ha0 : 0 ≤ C * pT := mul_nonneg hC0 hpT.le
  refine ⟨2 * pT / (1 + C * pT), ?_, 1, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith
  · unfold failBound
    rw [show (1 : ℕ) + 1 = 2 from rfl, mul_zero, add_zero, div_pow, mul_div_assoc',
      div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hpT (pow_pos (sub_pos.2 hC) 2)]

end Region

/-! ### Level-1 failures are not biased -/

section Unbiased

variable {t : ℕ}

theorem card_filter_val_le (t : ℕ) : #{i : Fin (2 * t + 1) | i.val < t + 1} = t + 1 := by
  rw [Fin.card_filter_val_lt]
  omega

/-- The realization with measurement faults in the first `t + 1` rounds of `X̄ ⊗ X̄`. -/
def badRoundsFault (t : ℕ) : ECLoc t → Pat
  | .inr (.inl (k, .inr (.inr ()))) => if k.val < t + 1 then (1, 0) else 0
  | _ => 0

/-- The realization with faults in `t + 1` of the `X` measurements of the data block. -/
def badDataFault (t : ℕ) : ECLoc t → Pat
  | .inr (.inr i) => if i.val < t + 1 then (1, 0) else 0
  | _ => 0

/-- **`t + 1` phase faults can leave a logical `Z̄`**: measurement faults in `t + 1` of the
`2 t + 1` rounds of `X̄ ⊗ X̄` make the decoded outcome wrong. -/
theorem exists_ecM_ne (t : ℕ) (m : F2) :
    ∃ ρ : ECLoc t → Pat, count ρ = t + 1 ∧ ecM ρ m ≠ m := by
  refine ⟨badRoundsFault t, ?_, fun h => ?_⟩
  · have hs : ({l | badRoundsFault t l ≠ 0} : Finset (ECLoc t)) =
        ({k | k.val < t + 1} : Finset (Fin (2 * t + 1))).image
          fun k => .inr (.inl (k, .inr (.inr ()))) := by
      ext l
      rcases l with i | ⟨k, u | p | u⟩ | i <;> simp [badRoundsFault]
    rw [count, hs, card_image_of_injective _ fun a b h => by simpa using h, card_filter_val_le]
  · have h1 := (majority_add_eq_iff t m _).1 h
    have hf : ∀ k : Fin (2 * t + 1), (roundFlip fun l => ecRounds (badRoundsFault t) (k, l)) =
        if k.val < t + 1 then 1 else 0 := by
      intro k
      simp only [roundFlip, ecRounds, badRoundsFault]
      split_ifs <;> simp
    simp only [hf, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at h1
    rw [card_filter_val_le] at h1
    omega

/-- **`t + 1` phase faults can leave a logical `X̄`**: faults in `t + 1` of the `X`
measurements of the data block make the decoded `Z̄` outcome wrong. -/
theorem exists_ecM'_ne (t : ℕ) (m' : F2) :
    ∃ ρ : ECLoc t → Pat, count ρ = t + 1 ∧ ecM' ρ 0 m' ≠ m' := by
  refine ⟨badDataFault t, ?_, fun h => ?_⟩
  · have hs : ({l | badDataFault t l ≠ 0} : Finset (ECLoc t)) =
        ({i | i.val < t + 1} : Finset (Fin (2 * t + 1))).image fun i => .inr (.inr i) := by
      ext l
      rcases l with i | ⟨k, u | p | u⟩ | i <;> simp [badDataFault]
    rw [count, hs, card_image_of_injective _ fun a b h => by simpa using h, card_filter_val_le]
  · have h1 := (majority_add_eq_iff t m' _).1 h
    have hf : ∀ i : Fin (2 * t + 1), (0 : Fin (2 * t + 1) → F2) i + ecDataFlip (badDataFault t) i =
        if i.val < t + 1 then 1 else 0 := by
      intro i
      simp only [ecDataFlip, ecRounds, badDataFault, measData]
      split_ifs <;> simp [roundData]
    simp only [hf, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at h1
    rw [card_filter_val_le] at h1
    omega

end Unbiased

end PhaseCodeThreshold
