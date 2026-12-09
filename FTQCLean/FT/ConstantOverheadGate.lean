/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadMemoryHandoff

/-!
# Teleported gates on LDPC blocks at the level of Pauli errors

In Gottesman's constant-overhead scheme a logical gate on a block of the LDPC code is applied by
teleportation (Gottesman, `arXiv:1310.2984v3`, Section 6, after Knill): an encoded ancilla block
pair carrying the gate is prepared, the data block and the first ancilla block undergo a
transversal Bell measurement (a transversal CNOT followed by transversal single-qubit
measurements), the outcomes are decoded classically, and the logical Pauli correction read off the
decoded outcomes is applied to the second ancilla block, which becomes the new data block. This
file treats that gadget at the level of the Pauli errors of one sector of a CSS code (binary
vectors), the level of the memory theorems of `FT/ConstantOverheadMemoryHandoff.lean`, and
composes it with the memory stages (link 6 of the chain in `docs/coverage/constant_overhead.md`).

## The model, in one sector

* The data residual `R` is supported, up to stabilizers, in a random region `P`; the residual
  `A` of the ancilla pair, with halves `A₁, A₂`, is supported, up to an element of the
  stabilizer subspace `Sp` of the pair, in one random region `J` of the disjoint union of the two
  blocks. All these are random variables on one probability space, with no independence assumed
  among them.
* The transversal CNOT acts on the error vectors of the two blocks by the explicit linear maps
  `transversalCNOT` (bit flips spread from control to target) and `transversalCNOTDual` (phase
  flips spread from target to control). In either sector the measured block carries `R + A₁`
  after the CNOT; the readout adds flips `m` supported in a random set.
* The outcome string is the ideal outcome `o` (with zero syndrome) plus that error; it is decoded
  by small-set-flip on its classically computed syndrome, and the correction applied to the
  output block is a function of the decoded string.
* The ancilla pair is taken modulo a subspace `Sp` of the error vectors of the two blocks, not
  modulo the product of the stabilizers of each block: the encoded Bell pair of the teleportation
  (Gottesman `1310.2984v3`, Section 6, lines 441–449) is stabilized by `Z̄ ⊗ Z̄`, a logical
  operator on each block. The logical action of the gate enters through one algebraic hypothesis,
  `CircuitMemory.IsPairStab`: the elements of `Sp` have zero syndrome on the measured block, and
  shifting the decoded outcome by the measured half of an element of `Sp` (and by a stabilizer)
  changes the correction by its output half, up to a stabilizer. For the Bell pair carrying a
  Pauli-frame correction `L`, `Sp` is `CircuitMemory.graphStab` (`L = id` for the identity gate).

## Main statements

* `CircuitMemory.IsSSFSector.not_gateFails`: deterministically, if the data residual is
  supported in its region, the ancilla pair modulo `Sp` in its region, and the union of the data
  region, the first ancilla region and the readout flips is sparse, then the decoded outcome
  equals the ideal one up to a stabilizer and the measured half of an element of `Sp`, and the
  output residual is supported, up to a stabilizer, in the output region.
* `CircuitMemory.isPairStab_graphStab`: the graph subspace of a linear correction that preserves
  the stabilizers satisfies `IsPairStab`.
* `CircuitMemory.IsSSFSector.gate_stage`: the gate stage fails with probability at most the
  probability that the data residual is not supported plus the probability that the ancilla
  pair is not supported modulo `Sp` plus one Peierls bound, for regions of rates `a`, `b`, `pd` with
  `√(√a + √b) + √pd ≤ q ^ (1 + M Δ)`; the output region is the second half of `J` and keeps the
  ancilla rate `b`.
* `CircuitMemory.IsSSFSector.gate_stage_memRates`: at the explicit rates, every region of one
  rate `ρ ≤ memResRate D k` (such as the rate the memory stages leave), the Peierls bound is
  `n / (e D) · (1/2)^d / (1 - 1/2)`, and the output region has rate `ρ` again.
* `CircuitMemory.memResRate_anti`: the memory residual rate decreases with the density `k`, so a
  region of the rate of a larger density is sparse enough for the readout.
* In `FT/ConstantOverheadGateChain.lean`, `CircuitMemory.GateChain` and
  `CircuitMemory.IsSSFSector.gateChain_fails_le`: a sequence of stages, each `T` rounds of
  extraction and small-set-flip, every stage of a set `gate` followed by a teleported gate with
  its own ancillas, every stage starting from the output of the previous one. The probability
  that some stage fails is at most the initial failure probability plus `N T` Peierls bounds
  plus, for every gate stage, the ancilla failure probability and one Peierls bound.

**Scope restriction (FGL single-shot, constants and radius; supplied ancilla blocks):** the
measured block is decoded with a noiseless syndrome at the memory residual rate `memResRate D k`,
which involves no cluster radius; the cluster radius `d` enters the Peierls bound of the readout
only, which decays with the block length when `d` grows with it (BE-17 in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex` for the radius-dependent memory rates, which
the chain no longer uses). The ancilla blocks are supplied,
not prepared: it is assumed that the residual of each ancilla block pair is supported, up to an
element of its stabilizer subspace `Sp`, in a random region `J` of the two blocks whose law is
local stochastic at a rate at most the memory residual rate `memResRate D k` (on the same
probability space as all other errors, no independence assumed), and that this support fails
with a given probability `δ` (`CircuitMemory.AncillaQuality`). Their preparation by a
concatenated code and unencoding (Gottesman Section 6, lines 449–502; FGL `1808.03821`, Lemma 5)
is link 7, in `FT/Tower/Unencode*.lean` and `FT/ConstantOverheadAncillaTower.lean`.
The statements are about Pauli errors and decoded outcomes; the logical action of the gate
enters only through `IsPairStab`, and a protocol is called exact when every stage succeeds in
this sense.

**Scope restriction (one sector):** each statement treats one sector, and `IsPairStab.corr_mem`
asks that the correction in this sector be a function of this sector's outcomes only. This holds
for gates whose Pauli-frame correction maps `X`-type to `X`-type and `Z`-type to `Z`-type
operators (Pauli and CNOT corrections, the encoded Bell pair, CSS-preserving Clifford gates), but
not for gates such as the Hadamard or phase gate, whose correction in one sector depends on the
outcomes of the other.
-/

open Finset Matrix

namespace SmallSetFlip

section Probability

variable {Ω β : Type*} [Fintype Ω]

/-- **Union bound from an implication**: if `A` implies `B ∨ C`, then `P(A) ≤ P(B) + P(C)`. -/
theorem sum_filter_le_of_imp {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) {A B C : Ω → Prop}
    [DecidablePred A] [DecidablePred B] [DecidablePred C] (h : ∀ ω, A ω → B ω ∨ C ω) :
    ∑ ω with A ω, w ω ≤ ∑ ω with B ω, w ω + ∑ ω with C ω, w ω := by
  classical
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (t := univ.filter (fun ω ↦ B ω) ∪ univ.filter (fun ω ↦ C ω)) ?_ fun ω _ _ ↦ hw0 ω)
    (sum_union_le_of_nonneg hw0 _ _)
  intro ω hω
  rcases h ω (mem_filter.1 hω).2 with h | h
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)

/-- An event that never happens has probability zero. -/
theorem sum_filter_eq_zero_of_forall {w : Ω → ℝ} {A : Ω → Prop} [DecidablePred A]
    (h : ∀ ω, ¬ A ω) :
    ∑ ω with A ω, w ω = 0 :=
  sum_eq_zero fun ω hω ↦ absurd (mem_filter.1 hω).2 (h ω)

variable [DecidableEq β]

/-- A local stochastic law of rate `p ≥ 0` is local stochastic of every larger rate. -/
theorem IsLocalStochasticSet.mono_rate {w : Ω → ℝ} {X : Ω → Finset β} {p p' : ℝ}
    (hX : IsLocalStochasticSet w X p) (hp : 0 ≤ p) (hpp : p ≤ p') :
    IsLocalStochasticSet w X p' :=
  fun A ↦ (hX A).trans (pow_le_pow_left₀ hp hpp _)

/-- **The part of a random set lying in a block.** If a random set `Y` of `γ` has a local
stochastic law of rate `p`, so does the set of `b : β` with `e b ∈ Y`, for an embedding
`e : β ↪ γ` (for instance one of the two blocks of a disjoint union). -/
theorem IsLocalStochasticSet.comap [Fintype β] {γ : Type*} [DecidableEq γ] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) {Y : Ω → Finset γ} {p : ℝ} (hY : IsLocalStochasticSet w Y p)
    (e : β ↪ γ) : IsLocalStochasticSet w (fun ω ↦ univ.filter fun b ↦ e b ∈ Y ω) p := by
  intro A
  calc ∑ ω with A ⊆ univ.filter (fun b ↦ e b ∈ Y ω), w ω ≤ ∑ ω with A.map e ⊆ Y ω, w ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ mem_filter.2 ⟨mem_univ _, ?_⟩)
          fun ω _ _ ↦ hw0 ω
        intro c hc
        obtain ⟨b, hb, rfl⟩ := mem_map.1 hc
        exact (mem_filter.1 ((mem_filter.1 hω).2 hb)).2
    _ ≤ p ^ #(A.map e) := hY _
    _ = p ^ #A := by rw [card_map]

end Probability

section Support

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- The zero vector is supported in every region. -/
theorem isSupportedMod_zero (S : Submodule F2 (ι → F2)) (P : Finset ι) :
    IsSupportedMod S 0 P :=
  ⟨0, S.zero_mem, fun q hq ↦ absurd (by simp) hq⟩

/-- Supports add: if `X` is supported (up to `S`) in `P` and `Y` in `P'`, then `X + Y` is
supported (up to `S`) in `P ∪ P'`. -/
theorem IsSupportedMod.add {S : Submodule F2 (ι → F2)} {X Y : ι → F2} {P P' : Finset ι}
    (hX : IsSupportedMod S X P) (hY : IsSupportedMod S Y P') :
    IsSupportedMod S (X + Y) (P ∪ P') := by
  obtain ⟨x, hx, hxP⟩ := hX
  obtain ⟨y, hy, hyP⟩ := hY
  refine ⟨x + y, S.add_mem hx hy, fun q hq ↦ ?_⟩
  by_cases h : (X + x) q = 0
  · have h' : (Y + y) q ≠ 0 := by
      intro h'
      apply hq
      have e : (X + Y + (x + y)) q = (X + x) q + (Y + y) q := by
        simp only [Pi.add_apply]
        ring
      rw [e, h, h', add_zero]
    exact mem_union_right _ (hyP q h')
  · exact mem_union_left _ (hxP q h)

end Support

/-- A set `Φ` of qubits is **not sparse** (for the cluster radius `d` and the density `1 / k`)
when some connected set `C` of at least `d` qubits has `|C| ≤ k |C ∩ Φ|`: the event bounded by the
Peierls bound `IsLocalStochasticSet.sum_not_sparse_le`. -/
def NotSparse {ι : Type*} [DecidableEq ι] (G : SimpleGraph ι) (d k : ℕ) (Φ : Finset ι) : Prop :=
  ∃ C : Finset ι, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ k * (C ∩ Φ).card

end SmallSetFlip

/-! ## The transversal CNOT on error vectors -/

section TransversalCNOT

variable {ι : Type*}

/-- **The transversal CNOT on bit-flip errors**: a bit flip on a control qubit spreads to its
target, `(a, b) ↦ (a, a + b)` on the error vectors of the control and target blocks. -/
def transversalCNOT : ((ι → F2) × (ι → F2)) →ₗ[F2] (ι → F2) × (ι → F2) :=
  (LinearMap.fst F2 (ι → F2) (ι → F2)).prod
    (LinearMap.fst F2 (ι → F2) (ι → F2) + LinearMap.snd F2 (ι → F2) (ι → F2))

/-- **The transversal CNOT on phase-flip errors**: a phase flip on a target qubit spreads to its
control, `(a, b) ↦ (a + b, b)`. -/
def transversalCNOTDual : ((ι → F2) × (ι → F2)) →ₗ[F2] (ι → F2) × (ι → F2) :=
  (LinearMap.fst F2 (ι → F2) (ι → F2) + LinearMap.snd F2 (ι → F2) (ι → F2)).prod
    (LinearMap.snd F2 (ι → F2) (ι → F2))

@[simp]
theorem transversalCNOT_apply (a b : ι → F2) : transversalCNOT (a, b) = (a, a + b) := rfl

@[simp]
theorem transversalCNOTDual_apply (a b : ι → F2) : transversalCNOTDual (a, b) = (a + b, b) := rfl

/-- In both sectors the measured block of a Bell measurement carries the sum of the two input
errors: the target in the bit-flip sector, the control in the phase-flip sector. -/
theorem transversalCNOTDual_fst (a b : ι → F2) :
    (transversalCNOTDual (a, b)).1 = (transversalCNOT (a, b)).2 := rfl

end TransversalCNOT

namespace CircuitMemory

open SmallSetFlip ConstantOverheadCircuit

/-! ## Explicit rates -/

section Rates

/-- The Peierls bound `n / (e D) · (1/2)^d / (1 - 1/2)` at the rate `q = memQ D`. -/
noncomputable def memPeierls (n D d : ℕ) : ℝ :=
  (n : ℝ) / (Real.exp 1 * (D : ℝ)) * (1 / 2) ^ d / (1 - 1 / 2)

theorem memPeierls_nonneg (n D d : ℕ) : 0 ≤ memPeierls n D d := by
  have := Real.exp_pos 1
  unfold memPeierls
  positivity

/-- **Three regions at the memory residual rate are sparse enough for the readout**:
`√(√a + √a) + √a ≤ memQ D ^ k` for `a = memResRate D k`. -/
theorem memResRate_gate_spec {D : ℕ} (hD : 1 ≤ D) (k : ℕ) :
    Real.sqrt (Real.sqrt (memResRate D k) + Real.sqrt (memResRate D k)) +
      Real.sqrt (memResRate D k) ≤ memQ D ^ k := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq0 : 0 ≤ memQ D := by unfold memQ; positivity
  have hq1 : memQ D ≤ 1 := by
    unfold memQ
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hk1 : memQ D ^ k ≤ 1 := pow_le_one₀ hq0 hq1
  set b := memQ D ^ k / 3 with hb
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b ≤ 1 := by rw [hb]; linarith
  have hm : memResRate D k = (b ^ 2) ^ 2 := by
    rw [hb]
    unfold memResRate
    ring
  have hsq : Real.sqrt (memResRate D k) = b ^ 2 := by
    rw [hm]
    exact Real.sqrt_sq (by positivity)
  have hin : Real.sqrt (b ^ 2 + b ^ 2) ≤ 2 * b :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
  have h3 : memQ D ^ k = 3 * b := by rw [hb]; ring
  rw [hsq, h3]
  nlinarith

/-- **The memory residual rate decreases with the density**: for `1 ≤ D` and `k ≤ k'`,
`memResRate D k' ≤ memResRate D k`, since `memQ D ≤ 1`. -/
theorem memResRate_anti {D k k' : ℕ} (hD : 1 ≤ D) (h : k ≤ k') :
    memResRate D k' ≤ memResRate D k := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq0 : 0 ≤ memQ D := by unfold memQ; positivity
  have hq1 : memQ D ≤ 1 := by
    unfold memQ
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hk : memQ D ^ k' ≤ memQ D ^ k := pow_le_pow_of_le_one hq0 hq1 h
  have h0 : 0 ≤ memQ D ^ k' / 3 := by positivity
  unfold memResRate
  exact pow_le_pow_left₀ h0 (by linarith) 4

/-- The bit rate of the memory stages is below their residual rate. -/
theorem memBitRate_le_memResRate {D k V V' : ℕ} (hD : 1 ≤ D) (hV : 1 ≤ V) (hV' : 1 ≤ V') :
    memBitRate D k V V' ≤ memResRate D k := by
  obtain ⟨-, -, hs0, hs1, hs'0, hs'1, -, -, hpb, h2s', h2s, -⟩ :=
    memRates_spec (k := k) hD hV hV'
  have h2V : (1 : ℝ) ≤ 2 ^ V := one_le_pow₀ (by norm_num)
  have h2V' : (1 : ℝ) ≤ 2 ^ V' := one_le_pow₀ (by norm_num)
  have h1 : memS' D k V V' ^ V' ≤ memS' D k V V' := pow_le_of_le_one hs'0 hs'1 (by omega)
  have h2 : memS' D k V V' ≤ memS D k V ^ V := le_trans (by nlinarith) h2s'
  have h3 : memS D k V ^ V ≤ memS D k V := pow_le_of_le_one hs0 hs1 (by omega)
  have h4 : memS D k V ≤ memResRate D k := le_trans (by nlinarith) h2s.le
  linarith

end Rates

/-! ## Readout of a transversally measured block -/

section Readout

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q]
  {H : Matrix C Q F2} {𝓕 : Finset (Q → F2)} {S : Submodule F2 (Q → F2)} {G : SimpleGraph Q}
  [DecidableRel G.Adj] {c W M Δ D V' : ℕ}

/-- **Deterministic readout** (FGL `1808.03821`, §4, Theorem 2 with a noiseless syndrome): if the
error `R₀` of a measured block is supported (up to `S`) in `P₀`, the readout flips `m` lie in
`Fm`, and `P₀ ∪ Fm` is sparse, then the outcome error corrected by small-set-flip on its
syndrome is a stabilizer. -/
theorem IsSSFSector.readout_mem (hH : IsSSFSector H 𝓕 S G c W M Δ D V') {d : ℕ}
    (hdW : d ≤ W + 1) {R₀ m : Q → F2} {P₀ Fm : Finset Q} (h₀ : IsSupportedMod S R₀ P₀)
    (hm : ∀ q, m q ≠ 0 → q ∈ Fm) (hsp : ¬ NotSparse G d (1 + M * Δ) (P₀ ∪ Fm)) :
    R₀ + m + decoder H 𝓕 (H *ᵥ (R₀ + m)) ∈ S := by
  have hR : roundFaultsFrom P₀ H G d (fun _ ↦ Fm) (fun _ ↦ (0 : C → F2)) 0 = P₀ ∪ Fm := by
    simp only [roundFaultsFrom, prevNbhdFrom, syndQubits_zero, union_empty]
  have h := isSupportedMod_residual_of_sparse H 𝓕 S G hH.check hH.flip hH.flip_le hH.col
    hH.robust hH.dist hH.stab hdW (fun _ ↦ m) (fun _ ↦ (0 : C → F2)) (fun _ ↦ Fm)
    (fun _ ↦ hm) R₀ P₀ h₀ 1 (fun r hr ↦ by
      obtain rfl : r = 0 := by omega
      rw [hR]
      exact hsp)
  have hP : prevNbhdFrom P₀ H G d (fun _ ↦ (0 : C → F2)) 1 = ∅ := syndNbhd_zero H G d
  have hres : FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) (fun _ ↦ m)
      (fun _ ↦ (0 : C → F2)) R₀ 1 = R₀ + m + decoder H 𝓕 (H *ᵥ (R₀ + m)) := by
    simp only [FTQC.MultiRound.residual, add_zero]
    rfl
  rwa [hP, hres, isSupportedMod_empty_iff] at h

open Classical in
/-- The Peierls bound for the event `NotSparse` of a random set of rate at most `q ^ (1 + M Δ)`. -/
theorem IsSSFSector.prob_notSparse_le (hH : IsSSFSector H 𝓕 S G c W M Δ D V') {d : ℕ}
    (hd1 : 1 ≤ d) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) {Φ : Ω → Finset Q} {ρ q : ℝ} (hΦ : IsLocalStochasticSet w Φ ρ)
    (hq0 : 0 ≤ q) (hρ : ρ ≤ q ^ (1 + M * Δ)) (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1) :
    ∑ ω with NotSparse G d (1 + M * Δ) (Φ ω), w ω ≤
      (Fintype.card Q : ℝ) / (Real.exp 1 * (D : ℝ)) * (2 * Real.exp 1 * (D : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (D : ℝ) * q) := by
  refine le_of_eq_of_le (sum_congr ?_ fun _ _ ↦ rfl)
    (IsLocalStochasticSet.sum_not_sparse_le hw0 hw1 G (by omega) hH.deg hH.one_le_deg hd1 hΦ hq0
      hρ hr)
  unfold NotSparse
  congr

end Readout

/-! ## One gate stage in one sector -/

section GateStage

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The qubits of the first block lying in a region of the disjoint union of two blocks. -/
def inlPart (J : Finset (Q ⊕ Q)) : Finset Q := univ.filter fun q ↦ Sum.inl q ∈ J

/-- The qubits of the second block lying in a region of the disjoint union of two blocks. -/
def inrPart (J : Finset (Q ⊕ Q)) : Finset Q := univ.filter fun q ↦ Sum.inr q ∈ J

omit [Fintype Q] [DecidableEq Q] in
/-- The error vector of the first of two blocks. -/
def fstBlock : (Q ⊕ Q → F2) →ₗ[F2] (Q → F2) := LinearMap.funLeft F2 F2 Sum.inl

omit [Fintype Q] [DecidableEq Q] in
/-- The error vector of the second of two blocks. -/
def sndBlock : (Q ⊕ Q → F2) →ₗ[F2] (Q → F2) := LinearMap.funLeft F2 F2 Sum.inr

omit [Fintype Q] [DecidableEq Q] in
@[simp]
theorem fstBlock_apply (p : Q ⊕ Q → F2) (q : Q) : fstBlock p q = p (Sum.inl q) := rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp]
theorem sndBlock_apply (p : Q ⊕ Q → F2) (q : Q) : sndBlock p q = p (Sum.inr q) := rfl

/-- **The stabilizer subspace `Sp` of an ancilla pair matches the correction rule `corr`**
(Gottesman `1310.2984v3`, Section 6, lines 441–449: the data is teleported through the encoded
state `(I ⊗ U)(|00⟩ + |11⟩)` and a correction depending on the Bell measurement is applied to the
second block). An element `p` of `Sp` is an error of the pair that acts trivially on the ideal
ancilla state; it may be a logical operator on each block, such as `Z̄ ⊗ Z̄` on the encoded Bell
pair. The two conditions:

* `synd`: the measured half `fstBlock p` has zero syndrome, so the decoder does not see it;
* `corr_mem`: shifting an outcome `x` by `fstBlock p` and a stabilizer `s` changes the
  correction by `sndBlock p`, up to a stabilizer: the shift of the outcome is a shift of the
  Bell measurement result that the correction compensates on the output block. -/
structure IsPairStab {C : Type*} [Fintype C] (H : Matrix C Q F2) (S : Submodule F2 (Q → F2))
    (Sp : Submodule F2 (Q ⊕ Q → F2)) (corr : (Q → F2) → Q → F2) : Prop where
  /-- The measured half of an element of `Sp` has zero syndrome. -/
  synd : ∀ p ∈ Sp, H *ᵥ fstBlock p = 0
  /-- Shifting the outcome by the measured half of an element of `Sp` and a stabilizer changes
  the correction by its output half, up to a stabilizer. -/
  corr_mem : ∀ x, ∀ p ∈ Sp, ∀ s ∈ S, corr (x + fstBlock p + s) + corr x + sndBlock p ∈ S

/-- **The graph subspace of a Pauli-frame correction** `L`: the errors `p` of a pair of blocks
whose measured half has zero syndrome and whose output half equals `L` of the measured half up to
a stabilizer. For a correction `L` that preserves the stabilizers it satisfies `IsPairStab`
(`isPairStab_graphStab`); for `L = id` it contains the stabilizers of the encoded Bell pair
(Gottesman `1310.2984v3`, Section 6, lines 441–449), `Z̄ ⊗ Z̄` in the bit-flip sector. -/
def graphStab {C : Type*} [Fintype C] (H : Matrix C Q F2) (S : Submodule F2 (Q → F2))
    (L : (Q → F2) →ₗ[F2] (Q → F2)) : Submodule F2 (Q ⊕ Q → F2) where
  carrier := {p | H *ᵥ fstBlock p = 0 ∧ sndBlock p + L (fstBlock p) ∈ S}
  add_mem' {p p'} hp hp' := by
    refine ⟨by rw [map_add, mulVec_add, hp.1, hp'.1, add_zero], ?_⟩
    have e : sndBlock (p + p') + L (fstBlock (p + p')) =
        (sndBlock p + L (fstBlock p)) + (sndBlock p' + L (fstBlock p')) := by
      simp only [map_add]
      abel
    rw [e]
    exact S.add_mem hp.2 hp'.2
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c p hp := by
    refine ⟨by rw [map_smul, mulVec_smul, hp.1, smul_zero], ?_⟩
    have e : sndBlock (c • p) + L (fstBlock (c • p)) = c • (sndBlock p + L (fstBlock p)) := by
      simp only [map_smul, smul_add]
    rw [e]
    exact S.smul_mem c hp.2

omit [DecidableEq Q] in
/-- **The graph subspace satisfies `IsPairStab`** for the correction `L` when `L` maps
stabilizers to stabilizers (Gottesman `1310.2984v3`, Section 6, lines 441–449; `L = id` is the
encoded Bell pair). -/
theorem isPairStab_graphStab {C : Type*} [Fintype C] {H : Matrix C Q F2}
    {S : Submodule F2 (Q → F2)} {L : (Q → F2) →ₗ[F2] (Q → F2)} (hL : ∀ s ∈ S, L s ∈ S) :
    IsPairStab H S (graphStab H S L) L where
  synd _ hp := hp.1
  corr_mem x p hp s hs := by
    have e : L (x + fstBlock p + s) + L x + sndBlock p = (sndBlock p + L (fstBlock p)) + L s := by
      simp only [map_add]
      ext q
      simp only [Pi.add_apply]
      ring_nf
      simp [CharTwo.two_eq_zero]
    rw [e]
    exact S.add_mem hp.2 (hL s hs)

/-- The data of **one teleported-gate stage in one sector** (Gottesman `1310.2984v3`, Section 6),
as random variables on a probability space `Ω`:

* `data`, `dataReg`: the residual of the data block and the region in which it should lie;
* `anc`, `ancReg`: the residual of the encoded ancilla pair carrying the gate, on the disjoint
  union of the two blocks (its halves `anc₁`, `anc₂` on the measured and the output block), and
  one region of the disjoint union for both;
* `readFlip`, `readReg`: the flips of the transversal readout of the measured block, and a set
  containing them;
* `ideal`: the outcome string of the measured block in the absence of errors. -/
structure GateStage (Ω Q : Type*) where
  /-- The residual of the data block. -/
  data : Ω → Q → F2
  /-- The region of the data residual. -/
  dataReg : Ω → Finset Q
  /-- The residual of the ancilla pair: the first block is measured with the data block, the
  second becomes the output. -/
  anc : Ω → Q ⊕ Q → F2
  /-- One region for both ancilla blocks. -/
  ancReg : Ω → Finset (Q ⊕ Q)
  /-- The readout flips. -/
  readFlip : Ω → Q → F2
  /-- A set containing the readout flips. -/
  readReg : Ω → Finset Q
  /-- The ideal outcome string. -/
  ideal : Ω → Q → F2

namespace GateStage

variable {Ω C : Type*} [Fintype C] (g : GateStage Ω Q)

omit [Fintype Q] [DecidableEq Q] in
/-- The residual of the ancilla block measured with the data block. -/
def anc₁ (ω : Ω) : Q → F2 := fstBlock (g.anc ω)

omit [Fintype Q] [DecidableEq Q] in
/-- The residual of the ancilla block that becomes the output. -/
def anc₂ (ω : Ω) : Q → F2 := sndBlock (g.anc ω)

/-- The region of the measured ancilla block. -/
def ancReg₁ (ω : Ω) : Finset Q := inlPart (g.ancReg ω)

/-- The region of the output ancilla block. -/
def ancReg₂ (ω : Ω) : Finset Q := inrPart (g.ancReg ω)

/-- The error of the outcome string: the error of the measured block after the transversal CNOT
(`transversalCNOT`, equal in the other sector to `transversalCNOTDual_fst`) plus the readout
flips. -/
def measured (ω : Ω) : Q → F2 := (transversalCNOT (g.data ω, g.anc₁ ω)).2 + g.readFlip ω

/-- The outcome string decoded by small-set-flip on its classically computed syndrome. -/
noncomputable def decoded (H : Matrix C Q F2) (𝓕 : Finset (Q → F2)) (ω : Ω) : Q → F2 :=
  g.ideal ω + g.measured ω + decoder H 𝓕 (H *ᵥ (g.ideal ω + g.measured ω))

/-- The residual of the output block relative to the ideal: the residual of the second ancilla
block plus the difference between the correction `corr` read off the decoded outcomes and the
one read off the ideal outcomes. -/
noncomputable def output (H : Matrix C Q F2) (𝓕 : Finset (Q → F2))
    (corr : (Q → F2) → Q → F2) (ω : Ω) : Q → F2 :=
  g.anc₂ ω + corr (g.decoded H 𝓕 ω) + corr (g.ideal ω)

/-- The region that the readout must handle: the data region, the measured ancilla region and
the readout flips. -/
def readFaults (ω : Ω) : Finset Q := g.dataReg ω ∪ g.ancReg₁ ω ∪ g.readReg ω

/-- The residual of the ancilla pair is not supported, up to an element of the stabilizer
subspace `Sp` of the pair, in its region. -/
def AncFails (Sp : Submodule F2 (Q ⊕ Q → F2)) (ω : Ω) : Prop :=
  ¬ IsSupportedMod Sp (g.anc ω) (g.ancReg ω)

/-- **The gate stage fails**: the decoded outcomes differ from the ideal ones by more than a
stabilizer plus the measured half of an element of `Sp` (a shift of the Bell measurement result
that the correction compensates, `IsPairStab`), or the output residual is not supported (up to
`S`) in the output region. -/
def Fails (H : Matrix C Q F2) (𝓕 : Finset (Q → F2)) (S : Submodule F2 (Q → F2))
    (Sp : Submodule F2 (Q ⊕ Q → F2)) (corr : (Q → F2) → Q → F2) (ω : Ω) : Prop :=
  g.decoded H 𝓕 ω + g.ideal ω ∉ S ⊔ Sp.map fstBlock ∨
    ¬ IsSupportedMod S (g.output H 𝓕 corr ω) (g.ancReg₂ ω)

omit [Fintype Q] [DecidableEq Q] in
theorem measured_eq (ω : Ω) : g.measured ω = g.data ω + g.anc₁ ω + g.readFlip ω := rfl

omit [Fintype Q] [DecidableEq Q] in
theorem add_self_eq_zero (x : Q → F2) : x + x = 0 := by
  ext q
  exact CharTwo.add_self_eq_zero _

omit [DecidableEq Q] in
/-- The decoded outcomes minus the ideal ones are the outcome error corrected by small-set-flip
on its syndrome, when the ideal outcome string has zero syndrome. -/
theorem decoded_add_ideal (H : Matrix C Q F2) (𝓕 : Finset (Q → F2)) {ω : Ω}
    (hideal : H *ᵥ g.ideal ω = 0) :
    g.decoded H 𝓕 ω + g.ideal ω = g.measured ω + decoder H 𝓕 (H *ᵥ g.measured ω) := by
  unfold decoded
  rw [mulVec_add, hideal, zero_add]
  calc g.ideal ω + g.measured ω + decoder H 𝓕 (H *ᵥ g.measured ω) + g.ideal ω =
      (g.ideal ω + g.ideal ω) + (g.measured ω + decoder H 𝓕 (H *ᵥ g.measured ω)) := by abel
    _ = _ := by rw [add_self_eq_zero, zero_add]

omit [DecidableEq Q] in
/-- If the decoded outcomes equal the ideal ones up to a stabilizer `s` and the measured half of
an element `p` of `Sp`, the output residual equals the residual of the second ancilla block plus
the output half of `p`, up to a stabilizer (`IsPairStab.corr_mem` at the ideal outcomes). -/
theorem output_add_mem (H : Matrix C Q F2) (𝓕 : Finset (Q → F2)) {S : Submodule F2 (Q → F2)}
    {Sp : Submodule F2 (Q ⊕ Q → F2)} {corr : (Q → F2) → Q → F2} (hSp : IsPairStab H S Sp corr)
    {ω : Ω} {p : Q ⊕ Q → F2} {s : Q → F2} (hp : p ∈ Sp) (hs : s ∈ S)
    (h : g.decoded H 𝓕 ω + g.ideal ω = s + fstBlock p) :
    g.output H 𝓕 corr ω + (g.anc₂ ω + sndBlock p) ∈ S := by
  have he : g.decoded H 𝓕 ω = g.ideal ω + fstBlock p + s := by
    rw [add_assoc, add_comm (fstBlock p), ← h, add_comm (g.decoded H 𝓕 ω), ← add_assoc,
      add_self_eq_zero, zero_add]
  have e : g.output H 𝓕 corr ω + (g.anc₂ ω + sndBlock p) =
      corr (g.ideal ω + fstBlock p + s) + corr (g.ideal ω) + sndBlock p := by
    rw [output, he]
    ext q
    simp only [Pi.add_apply]
    ring_nf
    simp [CharTwo.two_eq_zero]
  rw [e]
  exact hSp.corr_mem _ p hp s hs

end GateStage

variable {C : Type*} [Fintype C] {H : Matrix C Q F2} {𝓕 : Finset (Q → F2)}
  {S : Submodule F2 (Q → F2)} {G : SimpleGraph Q} [DecidableRel G.Adj] {c W M Δ D V' : ℕ}

/-- **A gate stage succeeds when its regions are sparse, deterministically** (Gottesman
`1310.2984v3`, Section 6, lines 441–449; FGL `1808.03821`, §4, Theorem 2 with a noiseless
syndrome). If the data residual is supported (up to `S`) in the data region, the residual of the
ancilla pair is supported, up to an element `p` of its stabilizer subspace `Sp`, in its region,
`Sp` matches the correction (`IsPairStab`), the readout flips lie in `readReg`, the ideal
outcomes have zero syndrome, and the union of the data region, the measured ancilla region and
the readout region is sparse, then the gate stage does not fail: the decoded outcomes are the
ideal ones up to a stabilizer and `fstBlock p`, and the output residual is the second ancilla
residual plus `sndBlock p` up to a stabilizer, supported in the output region. -/
theorem IsSSFSector.not_gateFails (hH : IsSSFSector H 𝓕 S G c W M Δ D V') {d : ℕ}
    (hdW : d ≤ W + 1) {Ω : Type*} (g : GateStage Ω Q) {Sp : Submodule F2 (Q ⊕ Q → F2)}
    {corr : (Q → F2) → Q → F2} (hSp : IsPairStab H S Sp corr) {ω : Ω}
    (hm : ∀ q, g.readFlip ω q ≠ 0 → q ∈ g.readReg ω) (hideal : H *ᵥ g.ideal ω = 0)
    (hR : IsSupportedMod S (g.data ω) (g.dataReg ω)) (hA : ¬ g.AncFails Sp ω)
    (hsp : ¬ NotSparse G d (1 + M * Δ) (g.readFaults ω)) : ¬ g.Fails H 𝓕 S Sp corr ω := by
  simp only [GateStage.AncFails, not_not] at hA
  obtain ⟨p, hp, hpJ⟩ := hA
  -- the two halves of the ancilla pair, shifted by `p`, lie in the two halves of its region
  have h₁ : IsSupportedMod S (g.anc₁ ω + fstBlock p) (g.ancReg₁ ω) :=
    ⟨0, S.zero_mem, fun q hq ↦ mem_filter.2 ⟨mem_univ _, hpJ _ (by
      simpa [GateStage.anc₁] using hq)⟩⟩
  have h₂ : IsSupportedMod S (g.anc₂ ω + sndBlock p) (g.ancReg₂ ω) :=
    ⟨0, S.zero_mem, fun q hq ↦ mem_filter.2 ⟨mem_univ _, hpJ _ (by
      simpa [GateStage.anc₂] using hq)⟩⟩
  have hmem := hH.readout_mem hdW (hR.add h₁) hm hsp
  set s := g.data ω + (g.anc₁ ω + fstBlock p) + g.readFlip ω +
    decoder H 𝓕 (H *ᵥ (g.data ω + (g.anc₁ ω + fstBlock p) + g.readFlip ω)) with hs
  -- the measured half of `p` has zero syndrome, so the decoder does not see it
  have hsyn : H *ᵥ g.measured ω =
      H *ᵥ (g.data ω + (g.anc₁ ω + fstBlock p) + g.readFlip ω) := by
    simp only [g.measured_eq, mulVec_add, hSp.synd p hp, add_zero]
  have hdec : g.decoded H 𝓕 ω + g.ideal ω = s + fstBlock p := by
    rw [g.decoded_add_ideal H 𝓕 hideal, hsyn, hs, g.measured_eq]
    ext q
    simp only [Pi.add_apply]
    ring_nf
    simp [CharTwo.two_eq_zero]
  have hout := g.output_add_mem H 𝓕 hSp hp hmem hdec
  rintro (h | h)
  · rw [hdec] at h
    exact h (Submodule.add_mem_sup hmem (Submodule.mem_map_of_mem hp))
  · obtain ⟨x, hx, hxP⟩ := h₂
    have e : g.output H 𝓕 corr ω + (g.output H 𝓕 corr ω + (g.anc₂ ω + sndBlock p) + x) =
        g.anc₂ ω + sndBlock p + x := by
      ext q
      simp only [Pi.add_apply]
      ring_nf
      simp [CharTwo.two_eq_zero]
    refine h ⟨g.output H 𝓕 corr ω + (g.anc₂ ω + sndBlock p) + x, S.add_mem hout hx,
      fun q hq ↦ hxP q ?_⟩
    rwa [e] at hq

open Classical in
/-- **One teleported-gate stage in one sector** (Gottesman `1310.2984v3`, Section 6, the Knill
teleportation of a logical gate with an encoded ancilla pair; FGL `1808.03821`, §4, Theorem 2 for
the decoding of the measured block). Let the data region have a local stochastic law of rate `a`,
the ancilla region `J` (one region of the disjoint union of the two ancilla blocks) a local
stochastic law of rate `b`, and the readout region a local stochastic law of rate `pd`, all on
one probability space with no independence assumed, with
`√(√a + √b) + √pd ≤ q ^ (1 + M Δ)` and `2 e D q < 1`. Then

* the gate stage fails (the decoded outcomes are not the ideal ones up to a stabilizer and the
  measured half of an element of `Sp`, or the output residual is not supported in the output
  region) with probability at most the probability that the data residual is not supported in
  its region, plus the probability that the residual of the ancilla pair is not supported in its
  region modulo `Sp`, plus one Peierls bound, when `Sp` matches the correction (`IsPairStab`);
  and
* the output region (the half of `J` in the second ancilla block) has a local stochastic law of
  the ancilla rate `b`: the transversal CNOT does not touch the output block.

**Scope restriction (FGL single-shot, constants and radius; supplied ancilla blocks):** see the
module docstring. -/
theorem IsSSFSector.gate_stage (hH : IsSSFSector H 𝓕 S G c W M Δ D V') {d : ℕ} (hd1 : 1 ≤ d)
    (hdW : d ≤ W + 1) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (g : GateStage Ω Q) {Sp : Submodule F2 (Q ⊕ Q → F2)}
    {corr : (Q → F2) → Q → F2} (hSp : IsPairStab H S Sp corr)
    (hm : ∀ ω q, g.readFlip ω q ≠ 0 → q ∈ g.readReg ω) (hideal : ∀ ω, H *ᵥ g.ideal ω = 0)
    {a b pd q : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hpd0 : 0 ≤ pd)
    (hP : IsLocalStochasticSet w g.dataReg a) (hJ : IsLocalStochasticSet w g.ancReg b)
    (hF : IsLocalStochasticSet w g.readReg pd) (hq0 : 0 ≤ q)
    (hpq : Real.sqrt (Real.sqrt a + Real.sqrt b) + Real.sqrt pd ≤ q ^ (1 + M * Δ))
    (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1) :
    ∑ ω with g.Fails H 𝓕 S Sp corr ω, w ω ≤
      ∑ ω with ¬ IsSupportedMod S (g.data ω) (g.dataReg ω), w ω +
        ∑ ω with g.AncFails Sp ω, w ω +
        (Fintype.card Q : ℝ) / (Real.exp 1 * (D : ℝ)) * (2 * Real.exp 1 * (D : ℝ) * q) ^ d /
          (1 - 2 * Real.exp 1 * (D : ℝ) * q) ∧
    IsLocalStochasticSet w g.ancReg₂ b := by
  have hJ1 : IsLocalStochasticSet w g.ancReg₁ b := hJ.comap hw0 (Function.Embedding.inl)
  have hΦ : IsLocalStochasticSet w g.readFaults
      (Real.sqrt (Real.sqrt a + Real.sqrt b) + Real.sqrt pd) :=
    (hP.union hw0 ha0 hb0 hJ1).union hw0 (by positivity) hpd0 hF
  have hbad := hH.prob_notSparse_le hd1 hw0 hw1 hΦ hq0 hpq hr
  refine ⟨?_, hJ.comap hw0 (Function.Embedding.inr)⟩
  have h1 := sum_filter_le_of_imp hw0 (A := fun ω ↦ g.Fails H 𝓕 S Sp corr ω)
    (B := fun ω ↦ ¬ IsSupportedMod S (g.data ω) (g.dataReg ω))
    (C := fun ω ↦ g.AncFails Sp ω ∨ NotSparse G d (1 + M * Δ) (g.readFaults ω)) fun ω hf ↦ by
      by_contra hn
      simp only [not_or, not_not] at hn
      exact hH.not_gateFails hdW g hSp (hm ω) (hideal ω) hn.1 hn.2.1 hn.2.2 hf
  have h2 := sum_filter_le_of_imp hw0
    (A := fun ω ↦ g.AncFails Sp ω ∨ NotSparse G d (1 + M * Δ) (g.readFaults ω))
    (B := fun ω ↦ g.AncFails Sp ω) (C := fun ω ↦ NotSparse G d (1 + M * Δ) (g.readFaults ω))
    fun _ h ↦ h
  linarith

open Classical in
/-- **One teleported-gate stage at the explicit rates** (Gottesman `1310.2984v3`, Section 6).
Under the hypotheses of `IsSSFSector.gate_stage` with the data region, the ancilla region and
the readout region all local stochastic at one rate `0 ≤ ρ ≤ memResRate D (1 + M Δ)` (such as
the rate that the memory stages leave, `IsSSFSector.memory_stages`, or the smaller rate of the
witnessed regions, `IsSSFSector.memory_stages_witnessed`), the gate stage fails with probability
at most the two initial failure probabilities plus `n / (e D) · (1/2)^d / (1 - 1/2)`, and the
output region is local stochastic at rate `ρ` again: the rate does not degrade. -/
theorem IsSSFSector.gate_stage_memRates (hH : IsSSFSector H 𝓕 S G c W M Δ D V') {d : ℕ}
    (hd1 : 1 ≤ d) (hdW : d ≤ W + 1) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (g : GateStage Ω Q)
    {Sp : Submodule F2 (Q ⊕ Q → F2)} {corr : (Q → F2) → Q → F2} (hSp : IsPairStab H S Sp corr)
    (hm : ∀ ω q, g.readFlip ω q ≠ 0 → q ∈ g.readReg ω) (hideal : ∀ ω, H *ᵥ g.ideal ω = 0)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ memResRate D (1 + M * Δ))
    (hP : IsLocalStochasticSet w g.dataReg ρ) (hJ : IsLocalStochasticSet w g.ancReg ρ)
    (hF : IsLocalStochasticSet w g.readReg ρ) :
    ∑ ω with g.Fails H 𝓕 S Sp corr ω, w ω ≤
      ∑ ω with ¬ IsSupportedMod S (g.data ω) (g.dataReg ω), w ω +
        ∑ ω with g.AncFails Sp ω, w ω + memPeierls (Fintype.card Q) D d ∧
    IsLocalStochasticSet w g.ancReg₂ ρ := by
  have hD1 := hH.one_le_deg
  have hq0 : 0 ≤ memQ D := by unfold memQ; positivity
  have hr : 2 * Real.exp 1 * (D : ℝ) * memQ D < 1 := by rw [two_mul_memQ hD1]; norm_num
  have hpq : Real.sqrt (Real.sqrt ρ + Real.sqrt ρ) + Real.sqrt ρ ≤ memQ D ^ (1 + M * Δ) :=
    le_trans (by gcongr) (memResRate_gate_spec hD1 _)
  have h := hH.gate_stage hd1 hdW hw0 hw1 g hSp hm hideal hρ0 hρ0 hρ0 hP hJ hF hq0 hpq hr
  rw [two_mul_memQ hD1] at h
  exact h

end GateStage

end CircuitMemory
