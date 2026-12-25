/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Crypto.AuthenticationKeyLength
import FTQCLean.FT.Sweep.HilbertMemory
import FTQCLean.Quantum.Channel.DiamondBounds

/-!
# The physical toric memory with Pauli channels

* `IsLocalStochastic.of_independent`: independent labels, each different from zero with probability
  at most `p`, give local stochastic faults.
* `history`: the faults of an assignment of Pauli labels to the locations of the circuit.
* `decodedState`: the state after the noisy circuit and the correction, as a mixture over all
  assignments and a sum over all measured records.
* `traceDistance_decodedState_le`: its trace distance to the encoded state is at most the
  probability of the sets of faulty locations for which the memory fails.
* `pauli_channel_memory`: **independent Pauli channels at all locations of the circuit**, each with
  an error probability of at most `exp(-A)`, `A ≥ 828`: the decoded state has trace distance at most
  `2 (T+1) L² exp(-A L^(1/7) / 63)` to every encoded pure state.

## Limits

The channels are Pauli channels; the channels of different locations are independent, or, in
`traceDistance_decodedState_le`, correlated in any way. Channels that are not mixtures of Pauli
operators are treated in `ChannelMemory.lean`. The other limits are those of `HilbertMemory.lean`.
-/

open Finset Peeling UnionFind Matrix QAuth IndependentNoise
open scoped ComplexOrder

/-- **Independent labels give local stochastic faults.** Every location has a label with the
distribution `q l`, and is faulty if the label is not zero. -/
theorem IsLocalStochastic.of_independent {Loc Lab : Type*} [Fintype Loc] [DecidableEq Loc]
    [Fintype Lab] [DecidableEq Lab] [Zero Lab] {q : Loc → Lab → ℝ} {p : Loc → ℝ}
    (hq : ∀ l a, 0 ≤ q l a) (hq1 : ∀ l, ∑ a, q l a = 1)
    (hp : ∀ l, ∑ a with a ≠ 0, q l a ≤ p l) :
    IsLocalStochastic (fun Φ : Finset Loc =>
      ∑ ω : Loc → Lab with univ.filter (fun l => ω l ≠ 0) = Φ, ∏ l, q l (ω l)) p where
  nonneg Φ := sum_nonneg fun ω _ => prod_nonneg fun l _ => hq l _
  sum_eq_one := by
    rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) fun ω : Loc → Lab => ∏ l, q l (ω l),
      ← Fintype.piFinset_univ, ← prod_univ_sum]
    exact prod_eq_one fun l _ => hq1 l
  sum_superset_le S := by
    have h1 : ∑ Φ : Finset Loc with S ⊆ Φ,
        ∑ ω : Loc → Lab with univ.filter (fun l => ω l ≠ 0) = Φ, ∏ l, q l (ω l) =
        ∑ ω ∈ Fintype.piFinset fun l => if l ∈ S then univ.filter (fun a : Lab => a ≠ 0) else univ,
          ∏ l, q l (ω l) := by
      rw [← sum_fiberwise_of_maps_to (s := Fintype.piFinset fun l =>
        if l ∈ S then univ.filter (fun a : Lab => a ≠ 0) else univ)
        (t := univ.filter fun Φ : Finset Loc => S ⊆ Φ) (g := fun ω => univ.filter fun l => ω l ≠ 0)]
      · refine sum_congr rfl fun Φ hΦ => sum_congr ?_ fun _ _ => rfl
        ext ω
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, iff_and_self]
        rintro rfl l
        split_ifs with hl
        · have := (mem_filter.1 hΦ).2 hl
          simpa using this
        · exact mem_univ _
      · intro ω hω
        refine mem_filter.2 ⟨mem_univ _, fun l hl => mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        have := Fintype.mem_piFinset.1 hω l
        rw [ite_eq_left hl] at this
        exact (mem_filter.1 this).2
    rw [h1, ← prod_univ_sum, ← prod_subset (subset_univ S) fun l _ hl => by
      rw [ite_eq_right hl, hq1]]
    refine prod_le_prod₀ (fun l _ => sum_nonneg fun a _ => hq l a) fun l hl => ?_
    rw [ite_eq_left hl]
    exact hp l

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Slot records evolved memoryOperator)

variable {L T : ℕ}

/-- The label of an error at a location: the `X` and the `Z` part on at most two qubits, the ancilla
`false` and the data qubit `true` for a gate. At other locations only the entry `false` counts. For
a readout the `X` part flips the outcome. -/
abbrev Label : Type := (Bool → F2) × (Bool → F2)

/-- The fault with a given label. -/
def faultOf (s : Slot L) (a : Label) : Toric.Extraction.Fault L :=
  match s with
  | .prep w => .prep w ⟨fun _ => a.1 false, fun _ => a.2 false, 0⟩
  | .cnot d b => .cnot d b ⟨a.1, a.2, 0⟩
  | .read b => .read b (a.1 false)
  | .readIdle e => .readIdle e ⟨fun _ => a.1 false, fun _ => a.2 false, 0⟩
  | .finalIdle e => .finalIdle e ⟨fun _ => a.1 false, fun _ => a.2 false, 0⟩

theorem slot_faultOf (s : Slot L) (a : Label) : (faultOf s a).slot = s := by cases s <;> rfl

/-- The faulty locations of an assignment of labels. -/
def faulty (ω : Fin T × Slot L → Label) : Finset (Fin T × Slot L) := univ.filter fun l => ω l ≠ 0

/-- **The history of an assignment of labels.** Faults of one round are at different locations; the
order of the list is not important, because the fault of a gate acts in the step of the gate. -/
noncomputable def history (ω : Fin T × Slot L → Label) : List (List (Toric.Extraction.Fault L)) :=
  List.ofFn fun t : Fin T =>
    ((univ.toList : List (Slot L)).filter fun s => ω (t, s) ≠ 0).map fun s => faultOf s (ω (t, s))

theorem at_history (ω : Fin T × Slot L → Label) : At (faulty ω) (history ω) where
  length_eq := List.length_ofFn
  mem s f hf := by
    have h1 : (history ω).getD s [] =
        (univ.toList.filter fun s' : Slot L => ω (s, s') ≠ 0).map
          fun s' => faultOf s' (ω (s, s')) := by
      simp [history, List.getD]
    rw [h1] at hf
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hf
    rw [slot_faultOf]
    exact mem_filter.2 ⟨mem_univ _, of_decide_eq_true (List.mem_filter.1 hs').2⟩

variable [NeZero L]

/-- The operator of the circuit for the history `hs` and the records `rs`, and the correction that
two copies of the machine compute from `rs`. -/
noncomputable def decodedKraus {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ)
    (hs : List (List (Toric.Extraction.Fault L))) (rs : Fin (T + 1) → Anc L → F2) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  Pauli.toMatrix (correction M ℓ T (List.ofFn rs)) * memoryOperator hs (List.ofFn rs)

/-- The decoded state for one history: the sum over all records. -/
noncomputable def historyState {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ)
    (hs : List (List (Toric.Extraction.Fault L))) (ψ : (Toric.Edge L → F2) → ℂ) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  ∑ rs, decodedKraus M ℓ T hs rs * vecMulVec ψ (star ψ) * (decodedKraus M ℓ T hs rs)ᴴ

/-- **The decoded state** if the labels have the distribution `P`. -/
noncomputable def decodedState {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (P : (Fin T × Slot L → Label) → ℝ) (ψ : (Toric.Edge L → F2) → ℂ) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  ∑ ω, (P ω : ℂ) • historyState M ℓ T (history ω) ψ

omit [NeZero L] in
theorem length_records (hL : 2 ≤ L) (hs : List (List (Toric.Extraction.Fault L))) :
    ∀ E, (records hL hs E).length = hs.length + 1 := by
  induction hs with
  | nil => exact fun _ => rfl
  | cons fs hs ih => exact fun E => congrArg Nat.succ (ih _)

theorem sandwich_vecMulVec {n : Type*} [Fintype n] (A : Matrix n n ℂ) (ψ : n → ℂ) :
    A * vecMulVec ψ (star ψ) * Aᴴ = vecMulVec (A *ᵥ ψ) (star (A *ᵥ ψ)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- If all records but one give zero, and one gives `c φ` with `‖c‖ = 1`, the state is `φ`. -/
theorem historyState_eq (hL : 2 ≤ L) {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    {hs : List (List (Toric.Extraction.Fault L))} (hT : hs.length = T)
    {ψ φ : (Toric.Edge L → F2) → ℂ}
    (h : ∀ rs : Fin (T + 1) → Anc L → F2, ∃ c : ℂ, decodedKraus M ℓ T hs rs *ᵥ ψ = c • φ ∧
      ‖c‖ = if List.ofFn rs = records hL hs 1 then 1 else 0) :
    historyState M ℓ T hs ψ = vecMulVec φ (star φ) := by
  have hlen : (records hL hs 1).length = T + 1 := by rw [length_records, hT]
  let r0 : Fin (T + 1) → Anc L → F2 := fun i => (records hL hs 1).get (i.cast hlen.symm)
  have hr0 : List.ofFn r0 = records hL hs 1 := by
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i h1 h2 => ?_
    rw [List.getElem_ofFn]
    rfl
  unfold historyState
  simp only [sandwich_vecMulVec]
  rw [Fintype.sum_eq_single r0]
  · obtain ⟨c, h1, h2⟩ := h r0
    rw [ite_eq_left hr0] at h2
    rw [h1, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
    have h3 : c * star c = 1 := by
      change c * (starRingEnd ℂ) c = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]; norm_num
    rw [h3, one_smul]
  · intro rs hrs
    obtain ⟨c, h1, h2⟩ := h rs
    rw [ite_eq_right fun h3 => hrs (List.ofFn_injective (h3.trans hr0.symm)), norm_eq_zero] at h2
    rw [h1, h2, zero_smul, star_zero, vecMulVec_zero]

/-- The decoded state of a history is a pure state. -/
theorem exists_historyState (hL : 2 ≤ L) {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    {hs : List (List (Toric.Extraction.Fault L))} (hT : hs.length = T)
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace)
    (h1 : star ψ ⬝ᵥ ψ = 1) :
    ∃ φ, star φ ⬝ᵥ φ = 1 ∧ historyState M ℓ T hs ψ = vecMulVec φ (star φ) := by
  set U := Pauli.toMatrix (correction M ℓ T (records hL hs 1)) * Pauli.toMatrix (evolved hs 1)
    with hU
  have hUU : star U * U = 1 := by
    have h2 := (mul_mem (Pauli.toMatrix_mem_unitaryGroup (correction M ℓ T (records hL hs 1)))
      (Pauli.toMatrix_mem_unitaryGroup (evolved hs 1)))
    exact (Unitary.mem_iff.1 h2).1
  refine ⟨U *ᵥ ψ, ?_, historyState_eq hL M ℓ hT fun rs => ?_⟩
  · rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    rw [star_eq_conjTranspose] at hUU
    rw [hUU, one_mulVec, h1]
  · obtain ⟨c, hc, h2⟩ := Toric.Extraction.memoryOperator_on_encoded hL hs 1 (List.ofFn rs) hψ
    rw [map_one, one_mulVec] at h2
    by_cases h : List.ofFn rs = records hL hs 1
    · refine ⟨c, ?_, by rw [ite_eq_left h, hc]⟩
      rw [ite_eq_left h] at h2
      rw [decodedKraus, ← mulVec_mulVec, h2, mulVec_smul, h, hU, mulVec_mulVec]
    · refine ⟨0, ?_, by rw [ite_eq_right h, norm_zero]⟩
      rw [ite_eq_right h] at h2
      rw [decodedKraus, ← mulVec_mulVec, h2, mulVec_zero, zero_smul]

/-- If the memory does not fail, the decoded state is the encoded state. -/
theorem historyState_of_restores (hL : 2 ≤ L) {B : Type} {M : InvariantMachine 2 B} {ℓ : ℕ}
    {hs : List (List (Toric.Extraction.Fault L))} (hT : hs.length = T)
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace)
    (h : Restores hL M ℓ T hs) : historyState M ℓ T hs ψ = vecMulVec ψ (star ψ) :=
  historyState_eq hL M ℓ hT fun rs => by
    obtain ⟨c, h1, h2⟩ := h ψ hψ (List.ofFn rs)
    exact ⟨c, by rw [decodedKraus, ← mulVec_mulVec, h1], h2⟩

open Classical in
/-- **The trace distance of the decoded state to the encoded state** is at most the probability of
the failing sets of locations, for every distribution `P` of the labels, also a correlated one. -/
theorem traceDistance_decodedState_le (hL : 2 ≤ L) {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    {P : (Fin T × Slot L → Label) → ℝ} (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace)
    (h1 : star ψ ⬝ᵥ ψ = 1) :
    traceDistance (vecMulVec ψ (star ψ)) (decodedState M ℓ P ψ) ≤
      ∑ Φ with PhysicalFails hL M ℓ Φ, ∑ ω with faulty ω = Φ, P ω := by
  have hpos : ∀ φ : (Toric.Edge L → F2) → ℂ, (vecMulVec φ (star φ)).PosSemidef :=
    fun φ => posSemidef_vecMulVec_self_star φ
  have htr : ∀ φ : (Toric.Edge L → F2) → ℂ, star φ ⬝ᵥ φ = 1 →
      (vecMulVec φ (star φ)).trace = 1 := fun φ h => by
    rw [trace_vecMulVec, dotProduct_comm, h]
  choose φ hφ1 hφ using fun ω : Fin T × Slot L → Label =>
    exists_historyState hL M ℓ (at_history ω).length_eq hψ h1
  have key : ∀ ω, P ω * traceDistance (vecMulVec ψ (star ψ))
      (historyState M ℓ T (history ω) ψ) ≤
        if PhysicalFails hL M ℓ (faulty ω) then P ω else 0 := by
    intro ω
    split_ifs with hf
    · refine mul_le_of_le_one_right (hP ω) ?_
      rw [hφ]
      refine (traceDistance_le_re_trace (hpos ψ) (hpos _) ?_).trans ?_
      · rw [htr _ h1, htr _ (hφ1 ω)]
      · rw [htr _ h1, Complex.one_re]
    · have h2 : Restores hL M ℓ T (history ω) := by
        by_contra hno
        exact hf ⟨_, at_history ω, hno⟩
      rw [historyState_of_restores hL (at_history ω).length_eq hψ h2,
        traceDistance_self_eq_zero, mul_zero]
  refine (traceDistance_sum_smul_le (hpos ψ).isHermitian (fun ω => ?_) (fun ω => ?_) hP
    hP1).trans ((sum_le_sum fun ω _ => key ω).trans (le_of_eq ?_))
  · rw [hφ]; exact (hpos _).isHermitian
  · rw [hφ, htr _ h1, htr _ (hφ1 ω)]
  · rw [← sum_filter]
    refine (sum_fiberwise_of_maps_to (t := univ.filter fun Φ => PhysicalFails hL M ℓ Φ)
      (g := faulty) (fun ω hω => by simpa using hω) P).symm.trans (sum_congr rfl fun Φ hΦ => ?_)
    rw [filter_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact (mem_filter.1 hΦ).2

/-- **A translation-invariant memory for the toric code with Pauli channels.** For every
`L ≥ 5000` there is one machine without positions and without a clock, with at most `2 (log₂ L)²`
bits for every site and latency at most `L`, such that for every number `T` of rounds: if after
every location of the physical syndrome extraction a Pauli channel acts, independent of the others
and with an error probability of at most `exp(-A)`, `A ≥ 828`, then the state decoded by two copies
of the machine has trace distance at most `2 (T+1) L² exp(-A L^(1/7) / 63)` to the encoded
state `ψ`, for every pure `ψ` in the code. -/
theorem pauli_channel_memory (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 828 ≤ A → ∀ q : Fin T × Slot L → Label → ℝ,
        (∀ l a, 0 ≤ q l a) → (∀ l, ∑ a, q l a = 1) →
        (∀ l, ∑ a with a ≠ 0, q l a ≤ Real.exp (-A)) →
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
          traceDistance (vecMulVec ψ (star ψ))
            (decodedState M ℓ (fun ω => ∏ l, q l (ω l)) ψ) ≤
              2 * ((T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 63))) := by
  classical
  obtain ⟨B, hB, M, ℓ, h1, h2, h3⟩ := physical_invariant_memory hL
  refine ⟨B, hB, M, ℓ, h1, h2, fun T A hA q hq hq1 hp ψ hψ hψ1 => ?_⟩
  have hw := IsLocalStochastic.of_independent hq hq1 hp
  refine (traceDistance_decodedState_le _ M ℓ (fun ω => prod_nonneg fun l _ => hq l _) ?_ hψ
    hψ1).trans ?_
  · rw [← Fintype.piFinset_univ, ← prod_univ_sum]
    exact prod_eq_one fun l _ => hq1 l
  · refine le_trans (le_of_eq (sum_congr (by congr) fun Φ _ => sum_congr ?_ fun _ _ => rfl))
      (h3 T A hA _ hw)
    ext ω
    exact ⟨fun h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩,
      fun h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩⟩

end LocalDecoder.Sweep.Circuit
