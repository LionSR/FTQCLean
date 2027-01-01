/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.IndependentChannels
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.BoxMemory
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.ChannelCircuit
import FTQCLean.Quantum.Register.MatrixIdentities

/-!
# A translation-invariant memory for the toric code with general noise channels

After every location of the physical syndrome extraction (preparations, CNOT gates, readouts,
waiting data qubits) an arbitrary channel acts on the qubits of the location. It need not be a
mixture of Pauli operators, for example a small rotation of every qubit in every step is allowed.

* `channelState`: the decoded state, a sum over the Kraus operators of all locations and over all
  records, with the noisy circuit of `ChannelCircuit.lean` and the correction of two copies of the
  machine.
* `traceDistance_channelState_le`: the bound at a fixed scale.
* `general_channel_memory`: **for every `L ≥ 5000 · 128^20` there is one machine without positions
  and without a clock, with at most `2 (log₂ L)²` bits for every site, such that for every number
  `T` of rounds the decoded state has trace distance at most `2 (T+1) L² exp(-A L^(1/140) / 8)` to
  the encoded state**, if every channel differs from the identity by at most `exp(-A)`, `A ≥ 2526`.

## Method

For stochastic noise one adds the probabilities of all reasons for a failure. Here the
contributions of the fault paths are operators, and only sums over all fault paths that contain a
given set are small. The bad fault paths are described by boxes of a fixed grid, for which the
indicator of a failure has an expansion with small coefficients (`SignedNoise.lean`), similar to
the level reduction of P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218.
Faults without bad boxes are hierarchical (`BoxHierarchy.lean`), and the machine corrects them. The
exponent `1/140 = log 2 / log 128^20` is smaller than `1/7` for stochastic noise.

## Comparison

Tamiya and Koashi, arXiv:2609.20708, prove a threshold for coherent `Z` rotations of the data
qubits, with maximum-likelihood recovery and correct syndromes, for a class of codes that includes
the surface code; they name errors at the level of the circuit and practical decoders as open
problems. Kim and McGinley, arXiv:2607.21706, treat general local channels on the code state
of two-dimensional codes. Z. Han et al., arXiv:2609.20537, prove a threshold for general local
channels, correct syndromes and minimum-weight decoding, for all codes with sparse checks. Y. Zhao,
Z. Han and Z.-W. Liu, arXiv:2612.22323, have general channels at all locations of the circuit, for
codes with linear confinement, which the toric code does not have. Here the noise acts at every
location of repeated rounds, and the decoder is local, but the threshold is far smaller.

## Limits

The size of a channel is measured in amplitudes: a rotation by a small angle `θ` counts as about
`2 θ`. The channels of different locations are independent, without a common environment. The input
is a pure state of the code without a reference system, prepared without errors. The last syndrome
measurement is perfect, and its outcome is repeated for the machines in the last rounds. The
correction is applied once, at the end, without faults, and the processors have no faults. The
numbers `5000 · 128^20` and `exp(-2526)` only show that there is a threshold. That every channel on
the qubits of a location has Kraus operators of the given form is the usual expansion in Pauli
operators; it is not proved here, and the theorem is stated with the coefficients.
-/

open Finset Peeling UnionFind Matrix QAuth IndependentNoise SignedNoise LocationChannels
open scoped ComplexOrder

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Slot memoryOperator)

variable {L T : ℕ} [NeZero L]

/-- The decoded operator for the operators `v` at the locations and the records `rs`: the noisy
circuit, and the correction that two copies of the machine compute from the records. -/
noncomputable def channelKraus {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (v : Fin T × Slot L → Coef) (rs : Fin (T + 1) → Anc L → F2) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  Pauli.toMatrix (correction M ℓ T (List.ofFn rs)) *
    noisyMemory (List.ofFn fun t s => v (t, s)) (List.ofFn rs)

/-- **The decoded state** if the location `l` has the channel with the Kraus operators `a l j`. -/
noncomputable def channelState {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {J : Type}
    [Fintype J] [DecidableEq J] (a : Fin T × Slot L → J → Coef) (ψ : (Toric.Edge L → F2) → ℂ) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  ∑ j : Fin T × Slot L → J, ∑ rs, channelKraus M ℓ (fun l => a l (j l)) rs *
    vecMulVec ψ (star ψ) * (channelKraus M ℓ (fun l => a l (j l)) rs)ᴴ

/-- The vector after the circuit with one Pauli operator at every location, and the correction. -/
noncomputable def pauliVector {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (ψ : (Toric.Edge L → F2) → ℂ) (ω : Fin T × Slot L → Label) (rs : Fin (T + 1) → Anc L → F2) :
    (Toric.Edge L → F2) → ℂ :=
  Pauli.toMatrix (correction M ℓ T (List.ofFn rs)) *ᵥ
    (memoryOperator (List.ofFn fun t => roundFaults fun s => ω (t, s)) (List.ofFn rs) *ᵥ ψ)

theorem channelKraus_mulVec {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (ψ : (Toric.Edge L → F2) → ℂ) (v : Fin T × Slot L → Coef) (rs : Fin (T + 1) → Anc L → F2) :
    channelKraus M ℓ v rs *ᵥ ψ = out (pauliVector M ℓ ψ) v rs := by
  unfold channelKraus out pauliVector
  rw [← mulVec_mulVec, noisyMemory_expand, sum_mulVec, mulVec_sum,
    ← (Equiv.curry (Fin T) (Slot L) Label).sum_comp]
  refine sum_congr rfl fun ω _ => ?_
  rw [smul_mulVec, mulVec_smul, Fintype.prod_prod_type]
  rfl

theorem channelState_eq {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {J : Type}
    [Fintype J] [DecidableEq J] (a : Fin T × Slot L → J → Coef) (ψ : (Toric.Edge L → F2) → ℂ) :
    channelState M ℓ a ψ = outState (pauliVector M ℓ ψ) a := by
  unfold channelState outState
  refine sum_congr rfl fun j _ => sum_congr rfl fun rs _ => ?_
  rw [Matrix.mul_vecMulVec_star_mul_conjTranspose, channelKraus_mulVec]

omit [NeZero L] in
/-- An isometry on the left does not change norms. -/
theorem isometry_dotProduct {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : Uᴴ * U = 1) (X : Matrix n n ℂ) (ψ : n → ℂ) :
    star ((U * X) *ᵥ ψ) ⬝ᵥ ((U * X) *ᵥ ψ) = star ψ ⬝ᵥ ((Xᴴ * X) *ᵥ ψ) := by
  have h : (U * X)ᴴ * (U * X) = Xᴴ * X := by
    calc _ = Xᴴ * (Uᴴ * U) * X := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h]

/-- **Channels at all locations give a normalized output.** -/
theorem normalized_pauliVector {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {J : Type}
    [Fintype J] [Nonempty J] {ψ : (Toric.Edge L → F2) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {b : Fin T × Slot L → J → Coef} (hb : ∀ l, IsChannelAt l.2 (b l)) :
    Normalized (pauliVector M ℓ ψ) b := by
  classical
  unfold Normalized
  have h1 : ∀ (v : Fin T × Slot L → Coef) (rs : Fin (T + 1) → Anc L → F2),
      star (out (pauliVector M ℓ ψ) v rs) ⬝ᵥ out (pauliVector M ℓ ψ) v rs =
        star ψ ⬝ᵥ (((noisyMemory (List.ofFn fun t s => v (t, s)) (List.ofFn rs))ᴴ *
          noisyMemory (List.ofFn fun t s => v (t, s)) (List.ofFn rs)) *ᵥ ψ) := by
    intro v rs
    rw [← channelKraus_mulVec]
    refine isometry_dotProduct ?_ _ ψ
    have hU := (Unitary.mem_iff.1 (Pauli.toMatrix_mem_unitaryGroup
      (correction M ℓ T (List.ofFn rs)))).1
    rwa [star_eq_conjTranspose] at hU
  simp only [h1, ← dotProduct_sum, ← sum_mulVec]
  have h2 := complete_noisyMemory (T := T) (a := fun t s => b (t, s)) fun t s => hb (t, s)
  rw [← (Equiv.curry (Fin T) (Slot L) J).sum_comp] at h2
  have h3 : ∑ j : Fin T × Slot L → J, ∑ rs : Fin (T + 1) → Anc L → F2,
      (noisyMemory (List.ofFn fun t s => b (t, s) (j (t, s))) (List.ofFn rs))ᴴ *
        noisyMemory (List.ofFn fun t s => b (t, s) (j (t, s))) (List.ofFn rs) = 1 := h2
  rw [h3, one_mulVec, hψ]

omit [NeZero L] in
theorem isChannelAt_single {J : Type} [Fintype J] [DecidableEq J] (j₀ : J) (s : Slot L)
    (y : Label) : IsChannelAt s (pauliFamily j₀ y) := by
  have hU : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pauli ι),
      (Pauli.toMatrix P)ᴴ * Pauli.toMatrix P = 1 := fun P => by
    have h := (Unitary.mem_iff.1 (Pauli.toMatrix_mem_unitaryGroup P)).1
    rwa [star_eq_conjTranspose] at h
  unfold IsChannelAt
  split_ifs
  · rw [sum_eq_single_of_mem j₀ (mem_univ _) fun j _ hj => by simp [pauliFamily, hj, dataOp]]
    have h : dataOp s (pauliFamily j₀ y j₀) =
        Pauli.toMatrix (Toric.Extraction.dataPauli (wirePauli s y)) := by
      unfold dataOp pauliFamily
      rw [sum_eq_single_of_mem y (mem_univ _) fun x _ hx => by simp [hx]]
      simp
    rw [h, hU]
  · rw [sum_eq_single_of_mem j₀ (mem_univ _) fun j _ hj => by simp [pauliFamily, hj, slotOp]]
    have h : slotOp s (pauliFamily j₀ y j₀) = Pauli.toMatrix (wirePauli s y) := by
      unfold slotOp pauliFamily
      rw [sum_eq_single_of_mem y (mem_univ _) fun x _ hx => by simp [hx]]
      simp
    rw [h, hU]

/-! ### Boxes and locations -/

omit [NeZero L] in
theorem at_roundFaults {Φ : Finset (Fin T × Slot L)} {ω : Fin T × Slot L → Label}
    (h : ∀ l ∉ Φ, ω l = 0) : At Φ (List.ofFn fun t => roundFaults fun s => ω (t, s)) where
  length_eq := List.length_ofFn
  mem s f hf := by
    have h1 : (List.ofFn fun t => roundFaults fun s => ω (t, s)).getD s [] =
        roundFaults fun s' => ω (s, s') := by simp [List.getD]
    rw [h1] at hf
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hf
    rw [slot_faultOf]
    by_contra hno
    have h2 := (List.mem_filter.1 hs').2
    simp [h _ hno] at h2

/-- At most `boxRatio ^ 3` locations have the same point. -/
theorem card_place_le (b : ℕ × ℕ × ℕ) : ∃ B : Finset (Fin T × Slot L), #B ≤ boxRatio ^ 3 ∧
    ∀ l, boxOf (placeOf l) = b → l ∈ B := by
  classical
  refine ⟨univ.filter fun l => boxOf (placeOf l) = b, ?_, fun l hl =>
    mem_filter.2 ⟨mem_univ _, hl⟩⟩
  have h1 : #(univ.filter fun l : Fin T × Slot L => boxOf (placeOf l) = b) ≤
      #(univ : Finset (Op × Bool)) := by
    refine card_le_card_of_injOn (fun l => ((locOf l).2.2, isFinal l.2)) (fun _ _ => mem_univ _)
      fun l hl l' hl' heq => locOf_injective ?_
    have e := ((mem_filter.1 hl).2).trans ((mem_filter.1 hl').2).symm
    obtain ⟨e1, e2⟩ := Prod.mk.inj heq
    obtain ⟨e3, e4⟩ := Prod.mk.inj e
    obtain ⟨e4, e5⟩ := Prod.mk.inj e4
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ e1)) e2
    · change (locOf l).1 = (locOf l').1
      rw [round_locOf, round_locOf]
      exact Fin.ext e3
    · change (locOf l).2.1 = (locOf l').2.1
      rw [site_locOf, site_locOf]
      funext i
      fin_cases i
      · exact ZMod.val_injective L e4
      · exact ZMod.val_injective L e5
  refine h1.trans ?_
  rw [card_univ, Fintype.card_prod, card_op, Fintype.card_bool]
  calc 16 * 2 ≤ 128 := by norm_num
    _ = 128 ^ 1 := (pow_one _).symm
    _ ≤ 128 ^ 60 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    _ = boxRatio ^ 3 := by rw [boxRatio, ← pow_mul]

/-- A bad box contains a faulty location. -/
theorem exists_of_isBad {Loc β : Type*} {cell : Loc → β} {up : β → β} {Φ : Finset Loc} {k : ℕ} :
    ∀ {b}, IsBad cell up k b Φ → ∃ l ∈ Φ, up^[k] (cell l) = b := by
  induction k with
  | zero => exact fun h => h
  | succ k ih =>
    rintro b ⟨c, -, -, hc, -, h, -⟩
    obtain ⟨l, hl, h1⟩ := ih h
    exact ⟨l, hl, by rw [Function.iterate_succ_apply', h1, hc]⟩

/-- The boxes that contain locations. -/
def topBoxes (L T : ℕ) : Finset (ℕ × ℕ × ℕ) := range (T + 1) ×ˢ range L ×ˢ range L

theorem mem_topBoxes {Φ : Finset (Fin T × Slot L)} {K : ℕ} {b : ℕ × ℕ × ℕ}
    (h : IsBad (fun l => boxOf (placeOf l)) boxUp K b Φ) : b ∈ topBoxes L T := by
  obtain ⟨l, -, rfl⟩ := exists_of_isBad h
  rw [boxUp_iterate]
  refine mem_product.2 ⟨mem_range.2 ?_, mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩⟩
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.1.isLt.trans (Nat.lt_succ_self _))
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)

omit [NeZero L] in
/-- The number of states of the sweeping machine. -/
theorem card_planeState_le {m : ℕ} (h2 : 5000 * 128 ^ m ≤ L) :
    Fintype.card (PlaneState m) ≤ 2 ^ (2 * Nat.log 2 L ^ 2) := by
  have hone : 1 ≤ 128 ^ m := Nat.one_le_pow _ _ (by norm_num)
  rw [card_planeState]
  set l := Nat.log 2 L with hl
  have hpow : (128 : ℕ) ^ m = 2 ^ (7 * m) := by rw [pow_mul]; norm_num
  have h5 : 2 ^ (7 * m + 12) ≤ L := by rw [pow_add, ← hpow]; omega
  have h6 : 7 * m + 12 ≤ l := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 h5
  have h7 : bound₂ m + 2 ≤ 2 ^ (7 * m + 10) := by
    rw [pow_add, ← hpow]; unfold bound₂; omega
  have h8 : 2 * (bound₂ m + 1) + 1 ≤ 2 ^ (7 * m + 11) := by
    have e : 2 ^ (7 * m + 11) = 2 ^ (7 * m + 10) * 2 := pow_succ 2 (7 * m + 10)
    omega
  have h9 : bound₂ m + 1 ≤ 2 ^ (7 * m + 10) := by omega
  calc (64 * (bound₂ m + 1) ^ 7 * (2 * (bound₂ m + 1) + 1) * (bound₂ m + 2) ^ 2) ^ (m + 1) * 2
      ≤ (2 ^ 6 * (2 ^ (7 * m + 10)) ^ 7 * 2 ^ (7 * m + 11) * (2 ^ (7 * m + 10)) ^ 2) ^ (m + 1) *
          2 := by gcongr; norm_num
    _ = 2 ^ ((6 + (7 * m + 10) * 7 + (7 * m + 11) + (7 * m + 10) * 2) * (m + 1) + 1) := by
        generalize 7 * m + 10 = u
        generalize 7 * m + 11 = v
        have e : 2 ^ 6 * (2 ^ u) ^ 7 * 2 ^ v * (2 ^ u) ^ 2 = 2 ^ (6 + u * 7 + v + u * 2) := by
          rw [pow_add, pow_add, pow_add, pow_mul, pow_mul]
        rw [e, ← pow_mul, ← pow_succ]
    _ ≤ 2 ^ (2 * l ^ 2) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h10 : (7 * m + 12) ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left h6 2
        nlinarith

/-- **The memory with general channels**, at a fixed scale. -/
theorem traceDistance_channelState_le (h2 : 2 ≤ L) {K m : ℕ} (hm : m + 1 = 20 * K)
    (hL : 5000 * 128 ^ m ≤ L) (hK : boxRatio ^ K ≤ L) {J : Type} [Fintype J] [DecidableEq J]
    [Nonempty J] {a : Fin T × Slot L → J → Coef} (ha : ∀ l, IsChannelAt l.2 (a l)) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp : ∀ l, ∑ q, ‖gram (a l) (a l) q - idGram q‖ ≤ p) (hδ : δ ≤ 1)
    (hpδ : 8 * ((boxRatio ^ 3 : ℕ) : ℝ) ^ 3 * p ≤ δ)
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L h2).toStabCode.codeSpace)
    (h1 : star ψ ⬝ᵥ ψ = 1) :
    traceDistance (vecMulVec ψ (star ψ))
      (channelState (planeSweeper m) (2000 * 128 ^ m + 30) a ψ) ≤
        2 * ((T + 1) * (L : ℝ) ^ 2 * δ ^ 2 ^ K) := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  set M := planeSweeper m
  set ℓ := 2000 * 128 ^ m + 30
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hpδ
  have hcard : ((#(topBoxes L T) : ℕ) : ℝ) = (T + 1) * (L : ℝ) ^ 2 := by
    rw [topBoxes, card_product, card_product, card_range, card_range]
    push_cast; ring
  have hnorm : ∀ (S : Finset (Fin T × Slot L)) (y : Fin T × Slot L → Label),
      Normalized (pauliVector M ℓ ψ) fun l => if l ∈ S then pauliFamily j₀ (y l) else a l := by
    intro S y
    have : Nonempty J := ⟨j₀⟩
    refine normalized_pauliVector M ℓ h1 fun l => ?_
    by_cases hl : l ∈ S
    · rw [ite_eq_left hl]; exact isChannelAt_single j₀ _ _
    · rw [ite_eq_right hl]; exact ha l
  rw [channelState_eq]
  by_cases hbig : ((#(topBoxes L T) : ℕ) : ℝ) * δ ^ 2 ^ K ≤ 1
  · rw [← hcard]
    refine traceDistance_le_of_expands j₀ h1 hnorm hp (expands_exists_isBad hp0
      (Nat.one_le_pow _ _ (by positivity)) card_place_le card_boxUp_le hδ hpδ K _ hbig) ?_
    intro Φ hΦ ω hω rs
    have h3 := restores_of_no_bad h2 hm hL hK (Φ := Φ) fun b hb => hΦ ⟨b, mem_topBoxes hb, hb⟩
    have h4 : Restores h2 M ℓ T (List.ofFn fun t => roundFaults fun s => ω (t, s)) := by
      by_contra hno
      exact h3 ⟨_, at_roundFaults hω, hno⟩
    obtain ⟨c, hc, -⟩ := h4 ψ hψ (List.ofFn rs)
    exact ⟨c, hc⟩
  · -- the bound is trivial
    rw [hcard, not_le] at hbig
    have htr : (vecMulVec ψ (star ψ)).trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, h1]
    have htr' : (outState (pauliVector M ℓ ψ) a).trace = 1 := by
      have h5 := hnorm ∅ 0
      simp only [notMem_empty, ite_false] at h5
      unfold outState
      simp only [trace_sum, trace_vecMulVec]
      refine Eq.trans (sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_) h5
      rw [dotProduct_comm]
    have hpos : (outState (pauliVector M ℓ ψ) a).PosSemidef :=
      posSemidef_sum _ fun j _ => posSemidef_sum _ fun r _ => posSemidef_vecMulVec_self_star _
    refine (traceDistance_le_re_trace (posSemidef_vecMulVec_self_star ψ) hpos
      (htr.trans htr'.symm)).trans ?_
    rw [htr, Complex.one_re]
    linarith

/-- **A translation-invariant memory for the toric code with general noise channels.** For every
`L ≥ 5000 · 128^20` there is one machine without positions and without a clock, with at most
`2 (log₂ L)²` bits for every site and latency at most `L`, such that for every number `T` of rounds
the following holds. After every location of the physical syndrome extraction an arbitrary channel
acts on the qubits of the location, with Kraus operators `∑ x, a l j x • P x`, `P x` the Pauli
operators, which may be coherent. If in the basis of the Pauli operators the matrix of every channel
differs from that of the identity by at most `exp(-A)`, `A ≥ 2526`, in the sum of the absolute
values of the entries, the state decoded by two copies of the machine has trace distance at most
`2 (T+1) L² exp(-A L^(1/140) / 8)` to the encoded pure state `ψ`. -/
theorem general_channel_memory (hL : 5000 * 128 ^ 20 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 2526 ≤ A → ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
        (a : Fin T × Slot L → J → Coef), (∀ l, IsChannelAt l.2 (a l)) →
        (∀ l, ∑ q, ‖gram (a l) (a l) q - idGram q‖ ≤ Real.exp (-A)) →
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
          traceDistance (vecMulVec ψ (star ψ)) (channelState M ℓ a ψ) ≤
            2 * ((T + 1) * (L : ℝ) ^ 2 *
              Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 140) / 8))) := by
  have hR : 1 < boxRatio := Nat.one_lt_pow (by norm_num) (by norm_num)
  set K := Nat.log boxRatio (L / 5000) with hK
  have hdiv : boxRatio ≤ L / 5000 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by
    rw [mul_comm]; exact hL)
  have hpos : L / 5000 ≠ 0 := by omega
  have hK1 : 1 ≤ K := (Nat.le_log_iff_pow_le hR hpos).2 (by rw [pow_one]; exact hdiv)
  have h1 : boxRatio ^ K ≤ L / 5000 := Nat.pow_log_le_self _ hpos
  have h2 : 5000 * boxRatio ^ K ≤ L := by omega
  have h3 : L < 5000 * boxRatio ^ (K + 1) := by
    have : L / 5000 < boxRatio ^ (K + 1) := Nat.lt_pow_succ_log_self hR _
    omega
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 20 * K := ⟨20 * K - 1, by omega⟩
  have hpowm : 128 ^ (m + 1) = boxRatio ^ K := by rw [hm, pow_mul]
  have h4 : 5000 * 128 ^ m ≤ L := by
    have : 128 ^ m ≤ 128 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
    omega
  have hone : 1 ≤ 128 ^ m := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨PlaneState m, inferInstance, planeSweeper m, 2000 * 128 ^ m + 30, card_planeState_le h4,
    by omega, fun T A hA J _ _ _ a ha hp ψ hψ hψ1 => ?_⟩
  refine (traceDistance_channelState_le _ hm h4 (by omega) ha (Real.exp_nonneg _) hp
    (δ := Real.exp (-(A / 2))) (Real.exp_le_one_iff.2 (by linarith)) ?_ hψ hψ1).trans ?_
  · -- the constant
    have h5 : 8 * ((boxRatio ^ 3 : ℕ) : ℝ) ^ 3 = 2 ^ 1263 := by
      rw [show ((boxRatio ^ 3 : ℕ) : ℝ) = ((2 : ℝ) ^ 7) ^ 60 by
        rw [boxRatio, ← pow_mul]; push_cast; norm_num]
      rw [← pow_mul, ← pow_mul, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
    have h6 : (2 : ℝ) ^ 1263 ≤ Real.exp (A / 2) := by
      have h7 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
      calc (2 : ℝ) ^ 1263 ≤ Real.exp 1 ^ 1263 := pow_le_pow_left₀ (by norm_num) h7 _
        _ = Real.exp 1263 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    rw [h5]
    calc (2 : ℝ) ^ 1263 * Real.exp (-A) ≤ Real.exp (A / 2) * Real.exp (-A) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · -- the exponent
    have h6 : (L : ℝ) ^ ((1 : ℝ) / 140) ≤ 4 * 2 ^ K := by
      have h8 : (L : ℝ) ≤ (4 * 2 ^ K) ^ (140 : ℕ) := by
        have h9 : L ≤ (4 * 2 ^ K) ^ 140 := by
          have e1 : boxRatio = 2 ^ 140 := by rw [boxRatio, show 128 = 2 ^ 7 by norm_num, ← pow_mul]
          have e2 : (4 * 2 ^ K) ^ 140 = 2 ^ 140 * boxRatio ^ (K + 1) := by
            rw [e1, ← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_add, ← pow_mul, ← pow_add]
            congr 1; ring
          rw [e2]
          refine h3.le.trans (Nat.mul_le_mul_right _ ?_)
          calc 5000 ≤ 2 ^ 13 := by norm_num
            _ ≤ 2 ^ 140 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
        exact_mod_cast h9
      calc (L : ℝ) ^ ((1 : ℝ) / 140) ≤ ((4 * 2 ^ K) ^ (140 : ℕ)) ^ ((1 : ℝ) / 140) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) h8 (by norm_num)
        _ = 4 * 2 ^ K := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    have h7 : Real.exp (-(A / 2)) ^ 2 ^ K ≤ Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 140) / 8)) := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith
    gcongr

end LocalDecoder.Sweep.Circuit
