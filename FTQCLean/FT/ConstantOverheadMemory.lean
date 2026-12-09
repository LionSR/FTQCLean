/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadCircuit
import FTQCLean.Stabilizer.SmallSetFlipSingleShot
import FTQCLean.Stabilizer.SmallSetFlipStochastic

/-!
# A memory gadget for quantum expander codes under circuit noise

Gottesman's constant-overhead scheme stores the logical qubits that wait during a time step in
an LDPC code, and runs rounds of syndrome extraction and decoding on them (Gottesman,
`arXiv:1310.2984v3`, Main Theorem 1 (line 150) and Section 5; condition (iv) asks that the residual
error after error correction is again local stochastic). For quantum expander codes the decoder
is small-set-flip, which is single-shot (Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`, §4,
Theorem 2, and the proof of Theorem 1, §5). This file composes the two halves the library proves
separately:

* `ConstantOverheadCircuit.isLocalStochastic_inducedWeight`: the faults of a bounded-depth
  extraction circuit induce a local stochastic law on the spacetime bits (`Bit Q C T`: the data
  flips of each round and the outcome flips of each check in each round);
* `SmallSetFlip.residual_rounds_isLocalStochastic`: under local stochastic data and syndrome
  errors, the residual left by `T` rounds of small-set-flip lies, up to stabilizers and except
  with probability `T` times the Peierls bound, in a region with a local stochastic law whose
  rate does not depend on `T`.

## The model

A spacetime bit pattern `Φ : Finset (Bit Q C T)` gives the data error `memData Φ r` of round `r`
(the data bits `(q, r)` in `Φ`) and the syndrome error `memSynd Φ r` (the outcome bits `(j, r)`
in `Φ`). `ConstantOverheadCircuit.measured_eq` shows that the outcome of check `j` in round `t`
of the extraction circuit is the syndrome of the data flips up to round `t` plus the outcome flip
`(j, t)`; the small-set-flip corrections are Pauli operators, so the decoder of round `t` reads
`H (R_t + E_t) + u_t` with `R_t` the corrected residual of the earlier rounds, which is the
recursion `FTQC.MultiRound.residual`.

## Results

* `CircuitMemory.memory_residual_rounds`: the composite for any extraction circuit whose bit law
  is local stochastic, generic in the decoder data of `SmallSetFlip`.
* `CircuitMemory.memory_residual_rounds_circuit`: the same for the bit-flip extraction circuit of
  `ConstantOverheadCircuit` under circuit-level local stochastic noise with adversarial faults.
* `CircuitMemory.memRates_spec`, `CircuitMemory.memThreshold`: explicit rates, and the explicit
  circuit threshold.
* `CSSCode.hgp_memory_circuit`: the memory gadget of the `Z`-errors of a quantum expander code
  `hgp H₁ H₂`: for every physical rate `0 ≤ p ≤ hgpMemoryThreshold`, after any number `T` of
  rounds of circuit-level extraction and small-set-flip, the residual is, except with probability
  at most `2 T n / (e D) · 2^{-d}`, supported (up to `Z`-stabilizers) in a region with a local
  stochastic law of rate `memResRate D k`, which depends neither on `T` nor on `p`.

**Scope restriction (FGL single-shot, constants and radius):** the rates are those of
`SmallSetFlip.residual_rounds_isLocalStochastic` (BE-17 in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`): the threshold depends on the cluster radius
`d` through `V = ⌈d² (e D)^d⌉`, so it is uniform over a family only when `d` is held fixed, in
which case the failure bound `2 T n / (e D) · 2^{-d}` does not decay with the block length. FGL's
Theorem 2 has a threshold independent of the block and a failure probability `e^{-Ω(√n)}`. Only
the bit-flip sector of the extraction circuit is modelled (`ConstantOverheadCircuit`, "Not
formalized").
-/

open Finset Matrix ConstantOverheadCircuit SmallSetFlip

namespace CircuitMemory

/-! ## Part 1: the data and syndrome errors of a spacetime bit pattern -/

section Bits

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {T : ℕ}

/-- The data qubits flipped in round `r` by the spacetime bit pattern `Φ` (none for `r ≥ T`). -/
def dataSet (Φ : Finset (Bit Q C T)) (r : ℕ) : Finset Q :=
  univ.filter fun q => ∃ h : r < T, (Sum.inl (q, ⟨r, Nat.lt_succ_of_lt h⟩) : Bit Q C T) ∈ Φ

/-- The checks whose outcome is flipped in round `r` by the spacetime bit pattern `Φ`. -/
def syndSet (Φ : Finset (Bit Q C T)) (r : ℕ) : Finset C :=
  univ.filter fun j => ∃ h : r < T, (Sum.inr (j, ⟨r, h⟩) : Bit Q C T) ∈ Φ

/-- The data error of round `r`. -/
def memData (Φ : Finset (Bit Q C T)) (r : ℕ) : Q → F2 := F2.indicator (dataSet Φ r)

/-- The syndrome error of round `r`. -/
def memSynd (Φ : Finset (Bit Q C T)) (r : ℕ) : C → F2 := F2.indicator (syndSet Φ r)

theorem mem_dataSet_of_memData_ne_zero {Φ : Finset (Bit Q C T)} {r : ℕ} {q : Q}
    (h : memData Φ r q ≠ 0) : q ∈ dataSet Φ r := by
  by_contra hq
  exact h (by simp [memData, hq])

/-- The data error of round `r < T` of the bit pattern of the flips `f` is the data flip of
round `r`. -/
theorem memData_support (f : Bit Q C T → F2) {r : ℕ} (hr : r < T) (q : Q) :
    memData (F2.support f) r q = f (Sum.inl (q, ⟨r, Nat.lt_succ_of_lt hr⟩)) := by
  by_cases h : f (Sum.inl (q, ⟨r, Nat.lt_succ_of_lt hr⟩)) = 0
  · simp [memData, dataSet, hr, h]
  · simp [memData, dataSet, hr, F2.eq_one_of_ne_zero h]

/-- The syndrome error of round `r < T` of the bit pattern of the flips `f` is the outcome flip
of round `r`. -/
theorem memSynd_support (f : Bit Q C T → F2) {r : ℕ} (hr : r < T) (j : C) :
    memSynd (F2.support f) r j = f (Sum.inr (j, ⟨r, hr⟩)) := by
  by_cases h : f (Sum.inr (j, ⟨r, hr⟩)) = 0
  · simp [memSynd, syndSet, hr, h]
  · simp [memSynd, syndSet, hr, F2.eq_one_of_ne_zero h]

/-- A random set whose members are carried injectively into a random set with a local stochastic
law has a local stochastic law with the same rate. -/
theorem isLocalStochasticSet_of_embedding {β β' : Type*} [Fintype β] [DecidableEq β]
    [Fintype β'] [DecidableEq β'] {W : Finset β → ℝ} {p : ℝ} (hW : IsLocalStochastic W fun _ => p)
    (X : Finset β → Finset β') (e : β' ↪ β) (hX : ∀ Φ, ∀ b ∈ X Φ, e b ∈ Φ) :
    IsLocalStochasticSet W X p := by
  intro A
  calc ∑ Φ with A ⊆ X Φ, W Φ ≤ ∑ Φ with A.map e ⊆ Φ, W Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _, ?_⟩)
          fun Φ _ _ => hW.nonneg Φ
        intro b hb
        obtain ⟨a, ha, rfl⟩ := mem_map.1 hb
        exact hX Φ a ((mem_filter.1 hΦ).2 ha)
    _ ≤ ∏ _b ∈ A.map e, p := hW.sum_superset_le _
    _ = p ^ #A := by rw [prod_const, card_map]

/-- **The data errors of a local stochastic bit pattern are local stochastic**, round by round,
with the rate of the bits. -/
theorem isLocalStochasticSet_dataSet {W : Finset (Bit Q C T) → ℝ} {p : ℝ}
    (hW : IsLocalStochastic W fun _ => p) (hp : 0 ≤ p) (r : ℕ) :
    IsLocalStochasticSet W (fun Φ => dataSet Φ r) p := by
  by_cases hr : r < T
  · refine isLocalStochasticSet_of_embedding hW _
      ⟨fun q => Sum.inl (q, ⟨r, Nat.lt_succ_of_lt hr⟩), fun a b h => by simpa using h⟩ ?_
    intro Φ q hq
    obtain ⟨_, h⟩ := (mem_filter.1 hq).2
    exact h
  · have h : (fun Φ : Finset (Bit Q C T) => dataSet Φ r) = fun _ => ∅ := by
      funext Φ
      ext q
      simp [dataSet, hr]
    rw [h]
    exact isLocalStochasticSet_empty hW.sum_eq_one hp

/-- **The syndrome errors of a local stochastic bit pattern are local stochastic**, round by
round, with the rate of the bits. -/
theorem isLocalStochasticSet_syndSet {W : Finset (Bit Q C T) → ℝ} {p : ℝ}
    (hW : IsLocalStochastic W fun _ => p) (hp : 0 ≤ p) (r : ℕ) :
    IsLocalStochasticSet W (fun Φ => syndSet Φ r) p := by
  by_cases hr : r < T
  · refine isLocalStochasticSet_of_embedding hW _
      ⟨fun j => Sum.inr (j, ⟨r, hr⟩), fun a b h => by simpa using h⟩ ?_
    intro Φ j hj
    obtain ⟨_, h⟩ := (mem_filter.1 hj).2
    exact h
  · have h : (fun Φ : Finset (Bit Q C T) => syndSet Φ r) = fun _ => ∅ := by
      funext Φ
      ext j
      simp [syndSet, hr]
    rw [h]
    exact isLocalStochasticSet_empty hW.sum_eq_one hp

/-- The qubits of the checks with a syndrome error are the qubits whose checks meet the set of
erroneous checks. -/
theorem syndQubits_memSynd (H : Matrix C Q F2) (Φ : Finset (Bit Q C T)) (r : ℕ) :
    syndQubits H (memSynd Φ r) =
      univ.filter fun q => ∃ j ∈ syndSet Φ r, j ∈ univ.filter fun j => H j q ≠ 0 := by
  ext q
  simp only [mem_syndQubits, memSynd, F2.indicator_apply, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hjq⟩
    exact ⟨j, by by_contra h; exact hj (by simp [h]), hjq⟩
  · rintro ⟨j, hj, hjq⟩
    exact ⟨j, by simp [hj], hjq⟩

/-- **The syndrome-error qubits of a local stochastic bit pattern are local stochastic.** If every
qubit lies in at most `V'` checks and every check has at most `V'` qubits, and the bits have rate
`p ≤ s' ^ V'`, the qubits of the erroneous checks of round `r` have rate `2 ^ V' s'`. -/
theorem isLocalStochasticSet_syndQubits (H : Matrix C Q F2) {V' : ℕ} (hV' : 1 ≤ V')
    (hcolH : ∀ q, #{j | H j q ≠ 0} ≤ V') (hrowH : ∀ j, #{q | H j q ≠ 0} ≤ V')
    {W : Finset (Bit Q C T) → ℝ} {p s' : ℝ} (hW : IsLocalStochastic W fun _ => p) (hp : 0 ≤ p)
    (hs'0 : 0 ≤ s') (hs'1 : s' ≤ 1) (hps' : p ≤ s' ^ V') (r : ℕ) :
    IsLocalStochasticSet W (fun Φ => syndQubits H (memSynd Φ r)) (2 ^ V' * s') := by
  have h := (isLocalStochasticSet_syndSet hW hp r).nbhd hW.nonneg hW.sum_eq_one
    (fun q => univ.filter fun j => H j q ≠ 0) hV' hcolH
    (fun j => le_of_eq_of_le (by simp) (hrowH j)) hs'0 hs'1 hps'
  simpa only [syndQubits_memSynd] using h

end Bits

/-! ## Part 2: the composite -/

section Composite

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {T : ℕ}

open Classical in
/-- **Small-set-flip memory under circuit noise, generic form** (Gottesman `1310.2984v3`, Main
Theorem 1 condition (iv) and Section 5; FGL `1808.03821`, §4, Theorem 2 and its iteration in the
proof of Theorem 1). Let the spacetime bit pattern `Φ` of `T` rounds of syndrome extraction of
the checks `H` have a local stochastic law `W` with rate `pb` (the output of
`ConstantOverheadCircuit.isLocalStochastic_inducedWeight` for any extraction circuit of bounded
spreading), and let `pb ≤ s' ^ V'`, where every qubit lies in at most `V'` checks and every check
has at most `V'` qubits. Under the hypotheses of `SmallSetFlip.residual_rounds_isLocalStochastic`
with data rate `pb` and syndrome-qubit rate `ps = 2 ^ V' s' ≤ s ^ V`, `V = ⌈d² (e D)^d⌉`:

* except with probability at most `T` times the Peierls bound, the residual of `T` rounds of
  small-set-flip is equivalent modulo `S` to a vector supported in the region left by the last
  round; and
* that region has a local stochastic law with rate `2 ^ V s`, independent of `T`.

**Scope restriction (FGL single-shot, constants):** see the module docstring; BE-17 in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`. -/
theorem memory_residual_rounds (H : Matrix C Q F2)
    (𝓕 : Finset (Q → F2)) (S : Submodule F2 (Q → F2)) (G : SimpleGraph Q) [DecidableRel G.Adj]
    {c W M Δ D d V' : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (hrob : ∀ ε : Q → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : Q → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hS : ∀ x ∈ S, H *ᵥ x = 0) (hdW : d ≤ W + 1) (hd1 : 1 ≤ d)
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D)
    (hV' : 1 ≤ V') (hcolH : ∀ q, #{j | H j q ≠ 0} ≤ V') (hrowH : ∀ j, #{q | H j q ≠ 0} ≤ V')
    {Wt : Finset (Bit Q C T) → ℝ} {pb s' s q : ℝ} (hW : IsLocalStochastic Wt fun _ => pb)
    (hpb : 0 ≤ pb) (hs'0 : 0 ≤ s') (hs'1 : s' ≤ 1) (hpbs' : pb ≤ s' ^ V')
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hps : 2 ^ V' * s' ≤ s ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊) (hq0 : 0 ≤ q)
    (hpq : Real.sqrt (Real.sqrt (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s) +
      Real.sqrt pb) + Real.sqrt (2 ^ V' * s') ≤ q ^ (1 + M * Δ))
    (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1) :
    ∑ Φ with ¬ ∃ x ∈ S, ∀ q,
        (FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) (memData Φ) (memSynd Φ) 0 T + x) q ≠
          0 → q ∈ prevNbhd H G d (memSynd Φ) T, Wt Φ ≤
      T * ((Fintype.card Q : ℝ) / (Real.exp 1 * (D : ℝ)) * (2 * Real.exp 1 * (D : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (D : ℝ) * q)) ∧
    IsLocalStochasticSet Wt (fun Φ ↦ prevNbhd H G d (memSynd Φ) T)
      (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s) :=
  residual_rounds_isLocalStochastic H 𝓕 S G hcheck hflip hM hcol hrob hdist hS hdW hd1 hD hD1
    hW.nonneg hW.sum_eq_one memData memSynd dataSet
    (fun _ _ _ h => mem_dataSet_of_memData_ne_zero h) hpb (by positivity)
    (isLocalStochasticSet_dataSet hW hpb)
    (isLocalStochasticSet_syndQubits H hV' hcolH hrowH hW hpb hs'0 hs'1 hpbs') hs0 hs1 hps hq0
    hpq hr T

end Composite

end CircuitMemory
