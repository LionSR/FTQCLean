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

omit [Fintype C] in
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
    [DecidableEq β'] {W : Finset β → ℝ} {p : ℝ} (hW : IsLocalStochastic W fun _ => p)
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

/-- The memory gadget **fails** on the spacetime bit pattern `Φ` of `T` rounds: the residual of
`T` rounds of the decoder `decoder H 𝓕` is not equivalent modulo `Z` to a vector supported in the
region `prevNbhd H G d (memSynd Φ) T` left by the last round. -/
def MemFails (H : Matrix C Q F2) (𝓕 : Finset (Q → F2)) (Z : Submodule F2 (Q → F2))
    (G : SimpleGraph Q) (d : ℕ) (Φ : Finset (Bit Q C T)) : Prop :=
  ¬ ∃ z ∈ Z, ∀ i,
    (FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) (memData Φ) (memSynd Φ) 0 T + z) i ≠ 0 →
      i ∈ prevNbhd H G d (memSynd Φ) T

open Classical in
noncomputable instance (H : Matrix C Q F2) (𝓕 : Finset (Q → F2)) (Z : Submodule F2 (Q → F2))
    (G : SimpleGraph Q) (d : ℕ) : DecidablePred (MemFails (T := T) H 𝓕 Z G d) :=
  fun _ => inferInstance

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
    ∑ Φ with MemFails H 𝓕 S G d Φ, Wt Φ ≤
      T * ((Fintype.card Q : ℝ) / (Real.exp 1 * (D : ℝ)) * (2 * Real.exp 1 * (D : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (D : ℝ) * q)) ∧
    IsLocalStochasticSet Wt (fun Φ ↦ prevNbhd H G d (memSynd Φ) T)
      (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s) := by
  classical
  have h := residual_rounds_isLocalStochastic H 𝓕 S G hcheck hflip hM hcol hrob hdist hS hdW hd1
    hD hD1 hW.nonneg hW.sum_eq_one memData memSynd dataSet
    (fun _ _ _ h => mem_dataSet_of_memData_ne_zero h) hpb (by positivity)
    (isLocalStochasticSet_dataSet hW hpb)
    (isLocalStochasticSet_syndQubits H hV' hcolH hrowH hW hpb hs'0 hs'1 hpbs') hs0 hs1 hps hq0
    hpq hr T
  refine ⟨le_of_eq_of_le ?_ h.1, h.2⟩
  unfold MemFails
  congr 1
  exact Finset.filter_congr_decidable _ _ _

end Composite

/-! ## Part 3: explicit rates -/

section Rates

/-- The rate parameter `q = (4 e D)⁻¹` of the Peierls bound, at which `2 e D q = 1 / 2`. -/
noncomputable def memQ (D : ℕ) : ℝ := (4 * Real.exp 1 * D)⁻¹

/-- The rate `((q ^ k) / 3) ^ 4` of the region left by the memory gadget. -/
noncomputable def memResRate (D k : ℕ) : ℝ := (memQ D ^ k / 3) ^ 4

/-- The parameter `s = memResRate / 2 ^ V` of the syndrome-error region. -/
noncomputable def memS (D k V : ℕ) : ℝ := memResRate D k / 2 ^ V

/-- The parameter `s' = s ^ V / 2 ^ V'` of the qubits of the erroneous checks. -/
noncomputable def memS' (D k V V' : ℕ) : ℝ := memS D k V ^ V / 2 ^ V'

/-- The admissible rate `s' ^ V'` of the spacetime bits. -/
noncomputable def memBitRate (D k V V' : ℕ) : ℝ := memS' D k V V' ^ V'

/-- **The circuit threshold of the memory gadget**: `memBitRate ^ (c + 1) / K`, where every fault
of the circuit flips at most `c + 1` bits and every bit is flipped by at most `K` locations. -/
noncomputable def memThreshold (D k V V' c K : ℕ) : ℝ := memBitRate D k V V' ^ (c + 1) / K

theorem two_mul_memQ {D : ℕ} (hD : 1 ≤ D) : 2 * Real.exp 1 * D * memQ D = 1 / 2 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have he := Real.exp_pos 1
  unfold memQ
  field_simp
  ring

theorem memResRate_pos {D : ℕ} (hD : 1 ≤ D) (k : ℕ) : 0 < memResRate D k := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have := Real.exp_pos 1
  unfold memResRate memQ
  positivity

theorem memThreshold_pos {D : ℕ} (hD : 1 ≤ D) (k V V' c : ℕ) {K : ℕ} (hK : 0 < K) :
    0 < memThreshold D k V V' c K := by
  have h := memResRate_pos hD k
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  unfold memThreshold memBitRate memS' memS
  positivity

/-- **The explicit rates satisfy the hypotheses of `memory_residual_rounds`**: with
`q = memQ D`, `s = memS D k V`, `s' = memS' D k V V'` and bit rate `memBitRate D k V V'`. -/
theorem memRates_spec {D k V V' : ℕ} (hD : 1 ≤ D) (hV : 1 ≤ V) (hV' : 1 ≤ V') :
    2 * Real.exp 1 * D * memQ D < 1 ∧ 0 ≤ memQ D ∧ 0 ≤ memS D k V ∧ memS D k V ≤ 1 ∧
      0 ≤ memS' D k V V' ∧ memS' D k V V' ≤ 1 ∧ 0 ≤ memBitRate D k V V' ∧
      memBitRate D k V V' ≤ 1 ∧ memBitRate D k V V' ≤ memS' D k V V' ^ V' ∧
      2 ^ V' * memS' D k V V' ≤ memS D k V ^ V ∧ 2 ^ V * memS D k V = memResRate D k ∧
      Real.sqrt (Real.sqrt (2 ^ V * memS D k V) + Real.sqrt (memBitRate D k V V')) +
        Real.sqrt (2 ^ V' * memS' D k V V') ≤ memQ D ^ k := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq0 : 0 ≤ memQ D := by unfold memQ; positivity
  have hq1 : memQ D ≤ 1 := by
    unfold memQ
    exact inv_le_one_of_one_le₀ (by nlinarith)
  set b := memQ D ^ k / 3 with hb
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b ≤ 1 := by
    have := pow_le_one₀ hq0 hq1 (n := k)
    rw [hb]
    linarith
  have ha : memResRate D k = b ^ 4 := rfl
  have ha0 : 0 ≤ b ^ 4 := by positivity
  have ha1 : b ^ 4 ≤ 1 := pow_le_one₀ hb0 hb1
  have h2V : (1 : ℝ) ≤ 2 ^ V := one_le_pow₀ (by norm_num)
  have h2V' : (1 : ℝ) ≤ 2 ^ V' := one_le_pow₀ (by norm_num)
  have hs : memS D k V = b ^ 4 / 2 ^ V := rfl
  have hs0 : 0 ≤ memS D k V := by rw [hs]; positivity
  have hsa : memS D k V ≤ b ^ 4 := by rw [hs]; exact div_le_self ha0 h2V
  have hs1 : memS D k V ≤ 1 := hsa.trans ha1
  have hsV : memS D k V ^ V ≤ memS D k V := pow_le_of_le_one hs0 hs1 (by omega)
  have hsV0 : 0 ≤ memS D k V ^ V := pow_nonneg hs0 V
  have hs' : memS' D k V V' = memS D k V ^ V / 2 ^ V' := rfl
  have hs'0 : 0 ≤ memS' D k V V' := by rw [hs']; positivity
  have hs'le : memS' D k V V' ≤ memS D k V ^ V := by rw [hs']; exact div_le_self hsV0 h2V'
  have hs'1 : memS' D k V V' ≤ 1 := hs'le.trans (hsV.trans hs1)
  have hpb : memBitRate D k V V' = memS' D k V V' ^ V' := rfl
  have hpb0 : 0 ≤ memBitRate D k V V' := by rw [hpb]; positivity
  have hpbs : memBitRate D k V V' ≤ memS' D k V V' := by
    rw [hpb]; exact pow_le_of_le_one hs'0 hs'1 (by omega)
  have hpb1 : memBitRate D k V V' ≤ 1 := hpbs.trans hs'1
  have h2s' : 2 ^ V' * memS' D k V V' = memS D k V ^ V := by
    rw [hs']; field_simp
  have h2s : 2 ^ V * memS D k V = memResRate D k := by
    rw [hs, ha]; field_simp
  have hsqrt : Real.sqrt (b ^ 4) = b ^ 2 := by
    rw [show b ^ 4 = (b ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hpbq : Real.sqrt (memBitRate D k V V') ≤ b ^ 2 := by
    rw [← hsqrt]
    exact Real.sqrt_le_sqrt (hpbs.trans (hs'le.trans (hsV.trans hsa)))
  have hsVq : Real.sqrt (2 ^ V' * memS' D k V V') ≤ b ^ 2 := by
    rw [← hsqrt, h2s']
    exact Real.sqrt_le_sqrt (hsV.trans hsa)
  have hinner : Real.sqrt (2 ^ V * memS D k V) + Real.sqrt (memBitRate D k V V') ≤
      (2 * b) ^ 2 := by
    rw [h2s, ha, hsqrt]
    nlinarith
  have hout : Real.sqrt (Real.sqrt (2 ^ V * memS D k V) + Real.sqrt (memBitRate D k V V')) ≤
      2 * b := (Real.sqrt_le_sqrt hinner).trans_eq (Real.sqrt_sq (by positivity))
  refine ⟨?_, hq0, hs0, hs1, hs'0, hs'1, hpb0, hpb1, le_of_eq hpb, h2s'.le, h2s, ?_⟩
  · rw [two_mul_memQ hD]; norm_num
  · have hbb : b ^ 2 ≤ b := by nlinarith
    have : memQ D ^ k = 3 * b := by rw [hb]; ring
    rw [this]
    linarith

end Rates

/-! ## Part 4: the bit-flip extraction circuit -/

section Circuit

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {L T : ℕ}

/-- Equality of locations is decidable (stated once, so that instance search stays small for
nested qubit types such as those of hypergraph products). -/
instance instDecidableEqExtLoc (Q C : Type*) [DecidableEq Q] [DecidableEq C] (L T : ℕ) :
    DecidableEq (ExtLoc Q C L T) :=
  inferInstanceAs (DecidableEq ((Q × Fin (L + 1) × Fin T) ⊕ (C × Fin T) ⊕ Q))

/-- The locations form a finite type. -/
instance instFintypeExtLoc (Q C : Type*) [Fintype Q] [Fintype C] (L T : ℕ) :
    Fintype (ExtLoc Q C L T) :=
  inferInstanceAs (Fintype ((Q × Fin (L + 1) × Fin T) ⊕ (C × Fin T) ⊕ Q))

/-- The spacetime bit pattern of the extraction circuit when the fault path is `ω` and the
faulty locations flip as `x`. -/
def circuitBits (H : Matrix C Q F2) (τ : C → Q → Fin L) (ω : Finset (ExtLoc Q C L T))
    (x : ExtLoc Q C L T → F2) : Finset (Bit Q C T) :=
  F2.support (bitVec H τ (restrictTo ω x))

/-- **Small-set-flip memory with the bit-flip extraction circuit under circuit noise**
(Gottesman `1310.2984v3`, Main Theorem 1 condition (iv) and Sections 4–5; FGL `1808.03821`, §4,
Theorem 2). Run `T` rounds of the extraction circuit of `ConstantOverheadCircuit` for the checks
`H` (each qubit in at most `Δ` checks, each check on at most `rw` qubits, schedule `τ` of depth
`L`), each followed by one round of the small-set-flip decoder, under local stochastic faults of
rate `p` on the locations with adversarial faulty operations (a kernel `κ`). If
`extK rw L * p ≤ pb ^ (Δ + 1)` and the rates `pb, s', s, q` satisfy the hypotheses of
`memory_residual_rounds` with `V' = max Δ rw`, then:

* except with probability at most `T` times the Peierls bound, the residual is equivalent modulo
  `Z` to a vector supported in the region left by the last round; and
* the region has a local stochastic law with rate `2 ^ V s`, which does not depend on `T`.

**Scope restriction (FGL single-shot, constants):** see the module docstring. -/
theorem memory_residual_rounds_circuit (H : Matrix C Q F2) (τ : C → Q → Fin L)
    (𝓕 : Finset (Q → F2)) (Z : Submodule F2 (Q → F2)) (G : SimpleGraph Q) [DecidableRel G.Adj]
    {c W M Δ rw D d : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcolH : ∀ q, hammingNorm (H.col q) ≤ Δ) (hrowH : ∀ j, hammingNorm (H.row j) ≤ rw)
    (hrob : ∀ ε : Q → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : Q → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ Z)
    (hZ : ∀ x ∈ Z, H *ᵥ x = 0) (hdW : d ≤ W + 1) (hd1 : 1 ≤ d)
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D) (hV' : 1 ≤ max Δ rw)
    {w : Finset (ExtLoc Q C L T) → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (ExtLoc Q C L T) → (ExtLoc Q C L T → F2) → ℝ} (hκ0 : ∀ ω x, 0 ≤ κ ω x)
    (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p)
    {pb s' s q : ℝ} (hpb0 : 0 ≤ pb) (hpb1 : pb ≤ 1) (hKp : (extK rw L : ℝ) * p ≤ pb ^ (Δ + 1))
    (hs'0 : 0 ≤ s') (hs'1 : s' ≤ 1) (hpbs' : pb ≤ s' ^ max Δ rw)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hps : 2 ^ max Δ rw * s' ≤ s ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊) (hq0 : 0 ≤ q)
    (hpq : Real.sqrt (Real.sqrt (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s) +
      Real.sqrt pb) + Real.sqrt (2 ^ max Δ rw * s') ≤ q ^ (1 + M * Δ))
    (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1) :
    ∑ ω, ∑ x, (if MemFails H 𝓕 Z G d (circuitBits H τ ω x) then w ω * κ ω x else 0) ≤
      T * ((Fintype.card Q : ℝ) / (Real.exp 1 * (D : ℝ)) * (2 * Real.exp 1 * (D : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (D : ℝ) * q)) ∧
    IsLocalStochasticSet (inducedWeight w κ (circuitBits H τ))
      (fun Φ ↦ prevNbhd H G d (memSynd Φ) T)
      (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s) := by
  have hLS : IsLocalStochastic (inducedWeight w κ (circuitBits H τ)) fun _ => pb :=
    isLocalStochastic_inducedWeight hw hκ0 hκ1 (spread H τ)
      (fun ω x => support_bitVec_restrictTo_subset H τ ω x) (Nat.succ_pos Δ)
      (card_spread_le hcolH τ) (mul_nonneg (Nat.cast_nonneg _) hp0)
      (fun b => by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_touch_le hrowH τ b) hp0)
      hpb0 hpb1 hKp
  obtain ⟨h1, h2⟩ := memory_residual_rounds H 𝓕 Z G hcheck hflip hM hcolH hrob hdist hZ hdW
    hd1 hD hD1 hV' (fun q => (hcolH q).trans (le_max_left _ _))
    (fun j => (hrowH j).trans (le_max_right _ _)) hLS hpb0 hs'0 hs'1 hpbs' hs0 hs1 hps hq0 hpq hr
  refine ⟨?_, h2⟩
  rw [← sum_inducedWeight_filter w κ (circuitBits H τ) (MemFails H 𝓕 Z G d)]
  exact h1

end Circuit

end CircuitMemory

/-! ## Part 5: quantum expander codes -/

namespace CSSCode

open CircuitMemory

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- The degree bound `max(Δ₁, Δ₂)(w₁ + w₂) + max(w₂, w₁)(Δ₂ + Δ₁)` of the adjacency graph of
`hgp H₁ H₂` (`SmallSetFlip.card_neighborFinset_checkGraph_le`). -/
def hgpDeg (Δ₁ Δ₂ w₁ w₂ : ℕ) : ℕ := max Δ₁ Δ₂ * (w₁ + w₂) + max w₂ w₁ * (Δ₂ + Δ₁)

/-- **The circuit threshold of the memory gadget of a quantum expander code** with cluster
radius `d` and extraction schedule of depth `L`: `memThreshold` at the degree `D = hgpDeg`, the
density `k = 1 + (Δ₁ + Δ₂) max(Δ₁, Δ₂)`, `V = ⌈d² (e D)^d⌉`, `V' = max(max(Δ₁, Δ₂), w₁ + w₂)`,
spreads of at most `max(Δ₁, Δ₂) + 1` bits and `K = extK (w₁ + w₂) L`. -/
noncomputable def hgpMemoryThreshold (Δ₁ Δ₂ w₁ w₂ d L : ℕ) : ℝ :=
  memThreshold (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
    ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℕ)) ^ d⌉₊
    (max (max Δ₁ Δ₂) (w₁ + w₂)) (max Δ₁ Δ₂) (extK (w₁ + w₂) L)

theorem one_le_hgpDeg {Δ₁ Δ₂ w₁ w₂ : ℕ} (hΔ : 1 ≤ Δ₁) (hw : 1 ≤ w₁) :
    1 ≤ hgpDeg Δ₁ Δ₂ w₁ w₂ := by
  have h1 : 1 ≤ max Δ₁ Δ₂ := le_max_of_le_left hΔ
  have h2 : 1 ≤ w₁ + w₂ := by omega
  have := Nat.mul_le_mul h1 h2
  unfold hgpDeg
  omega

theorem hgpMemoryThreshold_pos {Δ₁ Δ₂ w₁ w₂ : ℕ} (hΔ : 1 ≤ Δ₁) (hw : 1 ≤ w₁) (d L : ℕ) :
    0 < hgpMemoryThreshold Δ₁ Δ₂ w₁ w₂ d L :=
  memThreshold_pos (one_le_hgpDeg hΔ hw) _ _ _ _ (by unfold extK; positivity)

/-- **The memory gadget of a quantum expander code for any local stochastic bit law** (FGL
`1808.03821`, §4, Theorem 2 and its iteration, for the `Z`-errors of the hypergraph product).
Under `IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂`, rows of `H₁` of weight at most `w₁ ≥ 1` and
columns of `H₂` of weight at most `w₂`, `1 ≤ d ≤ min(m₁, m₂) + 1` and `D = hgpDeg Δ₁ Δ₂ w₁ w₂`:
if the spacetime bits of `T` rounds of extraction of the `X`-checks have a local stochastic law
`W` of rate `0 ≤ r ≤ memBitRate`, then small-set-flip fails with probability at most
`T · n / (e D) · (1/2)^d / (1 - 1/2)`, and the region left by the last round has a local
stochastic law of rate `memResRate D k`, independent of `T` and `r`.

**Scope restriction (FGL single-shot, constants and radius):** see the module docstring. -/
theorem hgp_memory_bitLaw {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) {w₁ w₂ : ℕ}
    (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁) {d : ℕ} (hd1 : 1 ≤ d)
    (hdm : d ≤ min m₁ m₂ + 1) {T : ℕ}
    {W : Finset (Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) → ℝ} {r : ℝ}
    (hW : IsLocalStochastic W fun _ => r) (hr0 : 0 ≤ r)
    (hr : r ≤ memBitRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
      ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℕ)) ^ d⌉₊
      (max (max Δ₁ Δ₂) (w₁ + w₂))) :
    ∑ Φ with MemFails (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z
        (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d Φ, W Φ ≤
      T * ((Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) : ℝ) /
        (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2)) ∧
    IsLocalStochasticSet W
      (fun Φ ↦ prevNbhd (hgpHX H₁ H₂) (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d (memSynd Φ) T)
      (memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)) := by
  classical
  have hZ := zDistGE_hgp_of_isLTZExpanding hL
  rw [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hZ
  have hcX : (hgpHX H₁ H₂).ColWeightLe (max Δ₁ Δ₂) :=
    colWeightLe_hgpHX (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  have hrX : (hgpHX H₁ H₂).RowWeightLe (w₁ + w₂) := rowWeightLe_hgpHX hw₁ hw₂
  have hcZ : (hgpHZ H₁ H₂).ColWeightLe (max w₂ w₁) := colWeightLe_hgpHZ hw₁ hw₂
  have hrZ : (hgpHZ H₁ H₂).RowWeightLe (Δ₂ + Δ₁) :=
    rowWeightLe_hgpHZ (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  have hD1 := one_le_hgpDeg (Δ₂ := Δ₂) (w₂ := w₂) hL.pos₁ hw₁0
  have hV := one_le_clusterBound hD1 hd1
  have hV' : 1 ≤ max (max Δ₁ Δ₂) (w₁ + w₂) := le_max_of_le_right (by omega)
  obtain ⟨hrq, hq0, hs0, hs1, hs'0, hs'1, -, -, hpbs', hps, h2s, hpq⟩ :=
    memRates_spec (k := 1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂) hD1 hV hV'
  have hpq' := (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_right
    (Real.sqrt_le_sqrt hr) _)) _).trans_eq (add_comm _ _) |>.trans
    ((add_comm _ _).trans_le hpq)
  have h := memory_residual_rounds (hgpHX H₁ H₂) (hgpFlips H₁ H₂)
    (LinearCode.ofGenerator (hgpHZ H₁ H₂)) (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂))
    (c := 3) (W := min m₁ m₂) (M := Δ₁ + Δ₂) (Δ := max Δ₁ Δ₂)
    (D := hgpDeg Δ₁ Δ₂ w₁ w₂) (d := d) (V' := max (max Δ₁ Δ₂) (w₁ + w₂))
    (fun i q q' hne h1 h2 ↦ ⟨hne, Or.inl ⟨i, h1, h2⟩⟩)
    (fun F hF q q' hne h1 h2 ↦ by
      simp only [hgpFlips, mem_filter, mem_univ, true_and] at hF
      obtain ⟨g, hg⟩ := hF
      exact ⟨hne, Or.inr ⟨g, hg q h1, hg q' h2⟩⟩)
    (fun F hF ↦ hammingNorm_le_of_mem_hgpFlips hL.col_weight₁ hL.row_weight₂ hF)
    hcX (exists_flip_hgp hL) (fun ε hε h0 ↦ hZ ε h0 (by omega))
    (fun x hx ↦ hgpHX_mulVec_eq_zero_of_mem H₁ H₂ hx) hdm hd1
    (card_neighborFinset_checkGraph_le _ _ hcX hrX hcZ hrZ) hD1 hV'
    (fun q => (hcX q).trans (le_max_left _ _)) (fun j => (hrX j).trans (le_max_right _ _))
    hW hr0 hs'0 hs'1 (hr.trans hpbs') hs0 hs1 hps hq0 hpq' hrq
  rw [h2s, two_mul_memQ hD1] at h
  exact h

/-- **A memory gadget for quantum expander codes under circuit noise** (Gottesman
`1310.2984v3`, Main Theorem 1 condition (iv) and Section 5; FGL `1808.03821`, §4, Theorem 2 and
the proof of Theorem 1, for the `Z`-errors of the hypergraph product; Breuckmann–Eberhardt
`2103.06309v2`, §5, L724). Under `IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂`, rows of `H₁` of weight
at most `w₁ ≥ 1` and columns of `H₂` of weight at most `w₂`, run `T` rounds of the bit-flip
extraction circuit of the `X`-checks `hgpHX H₁ H₂` (schedule `τ` of depth `L`), each followed by
small-set-flip, under local stochastic circuit faults of rate `0 ≤ p ≤ hgpMemoryThreshold` (a
positive constant depending on `Δ₁, Δ₂, w₁, w₂, d, L` only) with adversarial faulty operations.
Let `1 ≤ d ≤ min(m₁, m₂) + 1` and `D = hgpDeg Δ₁ Δ₂ w₁ w₂`. Then for every `T`:

* except with probability at most `T · n / (e D) · (1/2)^d / (1 - 1/2)`, the residual is
  equivalent modulo the `Z`-stabilizers to a vector supported in the region left by the last
  round; and
* that region has a local stochastic law with rate `memResRate D k`, which depends neither on
  `T` nor on `p`.

**Scope restriction (FGL single-shot, constants and radius):** see the module docstring; the
threshold depends on `d`, and FGL's failure bound `e^{-Ω(√n)}` is not obtained. -/
theorem hgp_memory_circuit {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) {w₁ w₂ : ℕ}
    (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁) {d : ℕ} (hd1 : 1 ≤ d)
    (hdm : d ≤ min m₁ m₂ + 1) {L T : ℕ} (τ : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    {w : Finset (ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) →
      (ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T → F2) → ℝ} (hκ0 : ∀ ω x, 0 ≤ κ ω x)
    (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p) (hp : p ≤ hgpMemoryThreshold Δ₁ Δ₂ w₁ w₂ d L) :
    ∑ ω, ∑ x, (if MemFails (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z
        (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d (circuitBits (hgpHX H₁ H₂) τ ω x)
        then w ω * κ ω x else 0) ≤
      T * ((Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) : ℝ) /
        (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2)) ∧
    IsLocalStochasticSet (inducedWeight w κ (circuitBits (hgpHX H₁ H₂) τ))
      (fun Φ ↦ prevNbhd (hgpHX H₁ H₂) (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d (memSynd Φ) T)
      (memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)) := by
  have hcX : (hgpHX H₁ H₂).ColWeightLe (max Δ₁ Δ₂) :=
    colWeightLe_hgpHX (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  have hrX : (hgpHX H₁ H₂).RowWeightLe (w₁ + w₂) := rowWeightLe_hgpHX hw₁ hw₂
  have hD1 := one_le_hgpDeg (Δ₂ := Δ₂) (w₂ := w₂) hL.pos₁ hw₁0
  have hV := one_le_clusterBound hD1 hd1
  have hV' : 1 ≤ max (max Δ₁ Δ₂) (w₁ + w₂) := le_max_of_le_right (by omega)
  obtain ⟨-, -, -, -, -, -, hpb0, hpb1, -⟩ :=
    memRates_spec (k := 1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂) hD1 hV hV'
  have hK : (0 : ℝ) < extK (w₁ + w₂) L := by unfold extK; positivity
  have hKp : (extK (w₁ + w₂) L : ℝ) * p ≤
      memBitRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
        ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℕ)) ^ d⌉₊
        (max (max Δ₁ Δ₂) (w₁ + w₂)) ^ (max Δ₁ Δ₂ + 1) := by
    unfold hgpMemoryThreshold memThreshold at hp
    rw [le_div_iff₀ hK] at hp
    linarith
  have hLS : IsLocalStochastic (inducedWeight w κ (circuitBits (hgpHX H₁ H₂) τ)) fun _ =>
      memBitRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
        ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℕ)) ^ d⌉₊
        (max (max Δ₁ Δ₂) (w₁ + w₂)) :=
    isLocalStochastic_inducedWeight hw hκ0 hκ1 (spread (hgpHX H₁ H₂) τ)
      (fun ω x => support_bitVec_restrictTo_subset (hgpHX H₁ H₂) τ ω x)
      (Nat.succ_pos (max Δ₁ Δ₂)) (card_spread_le hcX τ) (mul_nonneg (Nat.cast_nonneg _) hp0)
      (fun b => by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_touch_le hrX τ b) hp0)
      hpb0 hpb1 hKp
  obtain ⟨h1, h2⟩ := hgp_memory_bitLaw hL hw₁ hw₂ hw₁0 hd1 hdm hLS hpb0 le_rfl
  refine ⟨?_, h2⟩
  rw [← sum_inducedWeight_filter w κ (circuitBits (hgpHX H₁ H₂) τ)]
  exact h1

end CSSCode
