/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SteaneMagicTGadget
import FTQCLean.Codes.Quantum.DistillationHilbert

/-!
# Protocol 13.4: encoded magic-state distillation from fault-tolerant gadgets

Gottesman's Protocol 13.4 (p. 239) runs the magic-state distillation of Protocol 13.2 (the
15-qubit code `QRM15`) on encoded magic states. Steps 2 and later are built from fault-tolerant
gadgets of the code `Q` used for fault tolerance. This file proves the operator identities and
the PPP/PCP statement in Hilbert space, for a general code `Q` and then for the Steane code.

## Model

Everything is stated for one Kraus branch, with arbitrary (non-Pauli) faults, in the
corrupted-encoder calculus of `GeneralCode/OneBitTeleport`. There are 15 blocks of `Q` for the
magic states and 15 blocks for the outer 15-qubit code.
* **Step 2.** An EC branch `ec j` with `e j` faults acts on each magic block (`IsFTEC`).
* **Step 3.** A preparation `ΨP` of `|+̄⟩` of the 15-qubit code, encoded in `Q` blockwise. It is
  the abstract hypothesis `IsFTBlockPrep`: PPP and PCP on the blocks, with error weight `rP j` on
  block `j`.
* **Steps 4–5.** Each block `j` of the outer code runs one teleportation slot (`TeleSlot`):
  * a fault-tolerant two-block gate (`IsFTBlockGate`, the transversal `CNOT`);
  * a fault-tolerant measurement (`IsFTMeas`) of the magic block, with the kept row `ρ` of its
    residual;
  * a fault-tolerant correction gate (`IsFTGate`).
* **Steps 6–7.** The detection of the 15-qubit code and its decoding are an abstract gadget
  `IsBlockToOne Dop M sD` from 15 blocks to one, in corrupted-encoder form.
* **Fault count.** Each fault is counted once. The budget is
  `∑ j, (rP j + e j + faults of slot j) + sD ≤ t`.

## Results

General code:
* `IdealDecoder.distillOp_mul_blockEnc` is the encoded circuit on a corrupted encoder of the magic
  blocks. It equals `G enc` after the logical circuit `distillLogical`, with `G` an error on at
  most the number of faults and input errors (the per-block weights are tracked through
  `zipPairs` and `pairErrors`).
* `IdealDecoder.distillOp_isFTPrep` gives PPP and PCP of the output for the magic state `m`
  whenever every branch of the ideal decoders after step 2 lies in a subspace `V` on which the
  logical circuit outputs a multiple of `m`.
* `IdealDecoder.piKron_ec_mul_blockEnc` and `blockDec_piKron_ec_mem` handle step 2 on corrupted
  encoders.
* `IdealDecoder.isFTBlockPrep_ideal` and `isBlockToOne_ideal` show that the abstract hypotheses
  of steps 3 and 6–7 are satisfiable.
* `IdealDecoder.IsFTBlockGate.isFTBlockPrep_blockVec`: noisy fault-tolerant preparations followed
  by a fault-tolerant block gate prepare the blocks fault-tolerantly. An example is the Bell pair
  `CNOT (|0̄⟩ ⊗ |+̄⟩)` of Knill EC, built from Lemma 13.5 preparations; the output on every block
  has weight at most the total number of faults.

Steane code (`DistillGadget`, `t = 1`):
* The slots are concrete gadgets of the library (`SlotBranch.toSlot`):
  * the transversal `CNOT`;
  * the Lemma 13.5 measurement of `Z̄` by cat states with Knill EC (`isFTMeas_zMeasOp`);
  * the transversal correction `S^⊗7` (outcome `0`) or `1` (outcome `1`).
* `distillLogical_mulVec`: the logical circuit of the slots is exactly `kappa b •` the Kraus
  operator `protocol132Kraus b` of Protocol 13.2 (`DistillationHilbert`), where `kappa b` is a
  global phase. The proof is a per-slot phase computation (`slot_phase`): teleportation, the
  correction and step 5's `R_{-π/4}` combine to the book's circuit.
* `steane_distillOp_mulVec` gives the encoded branch on corrupted encoders.
* `steane_distill_isFTPrep` and `steane_distill_isFTPrep_of_enc` are the **FT preparation of
  `|T⟩`**. The hypotheses are:
  * the magic states after step 2 have logical errors on at most two blocks (arbitrary, even
    entangled, errors, `localMagic`);
  * at most one fault, together with the input error weights, in steps 2–7.

  Two bad magic states plus one fault later satisfy PPP and PCP, which is the book's claim and a
  little more (the book states one bad state with one later fault).
* `steane_distillOp_ofZ` connects to the `O(ε³)` analysis. With logical `Z^e` errors on the magic
  states, the accepted output is a corrupted encoding of `Z^{e·1} |T⟩` when `e ∈ C_X⊥` and is `0`
  otherwise. It composes with `protocol132_output_error` / `logicalZErrProb` of
  `DistillationHilbert`: the logical error probability of the accepted output is the `O(ε³)`
  polynomial, and the encoded faults add an `O(#faults)` physical error that the code corrects.
* `steane_distill_hypotheses` shows that every hypothesis is satisfiable: frames, slot and Knill
  branches, the ideal steps 3 and 6–7, and encoded perfect magic inputs.

## Restrictions

* Steps 3 and 6–7 are abstract hypotheses (with ideal instances), not concrete circuits.
  Concrete circuits would be a Lemma 13.5 preparation of `|+̄⟩` on 15 blocks of `Q` and a
  syndrome measurement of `QRM15` on blocks of `Q`.
* Step 1 is arbitrary, and step 8 (iteration) is not formalized.
* The composition of the branch-level statements with a stochastic noise model is left to the
  existing `logicalZErrProb` bound. There is no theorem combining both in one probability.
-/

open Finset Matrix

namespace QCode

/-! ### Pairing two families of blocks -/

section Zip

variable {J : Type} [Fintype J]

/-- **Pairing the blocks**: the data blocks `J` in the state `Ψ` next to the blocks `J` given
as input, as pairs `(data j, input j)`: the operator `y ↦ zip(Ψ, y)` from `J → Y` to
`J → Fin 2 → Y`. -/
def zipPairs {Y : Type*} [DecidableEq Y] (Ψ : (J → Y) → ℂ) : Matrix (J → Fin 2 → Y) (J → Y) ℂ :=
  Matrix.of fun σ y => Ψ (fun j => σ j 0) * if (fun j => σ j 1) = y then 1 else 0

theorem zipPairs_add {Y : Type*} [DecidableEq Y] (Ψ Ψ' : (J → Y) → ℂ) :
    zipPairs (Ψ + Ψ') = zipPairs Ψ + zipPairs Ψ' := by
  ext σ y
  simp only [zipPairs, Matrix.of_apply, Pi.add_apply, Matrix.add_apply, add_mul]

@[simp] theorem zipPairs_zero {Y : Type*} [DecidableEq Y] :
    zipPairs (0 : (J → Y) → ℂ) = 0 := by
  ext σ y
  simp [zipPairs]

theorem zipPairs_smul {Y : Type*} [DecidableEq Y] (c : ℂ) (Ψ : (J → Y) → ℂ) :
    zipPairs (c • Ψ) = c • zipPairs Ψ := by
  ext σ y
  simp only [zipPairs, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- The configurations of the pairs as pairs of configurations. -/
def pairEquiv (J Y : Type*) : (J → Fin 2 → Y) ≃ (J → Y) × (J → Y) where
  toFun σ := (fun j => σ j 0, fun j => σ j 1)
  invFun p j := ![p.1 j, p.2 j]
  left_inv σ := by
    funext j c
    fin_cases c <;> rfl
  right_inv p := rfl

/-- **Pairing commutes with product operators**: `zip((⨂ A) x, ·) (⨂ B) = (⨂ (A ⊗ B)) zip(x, ·)`. -/
theorem zipPairs_mulVec_mul_piKron [DecidableEq J] {Y Z : Type*} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]
    (A B : J → Matrix Y Z ℂ) (x : (J → Z) → ℂ) :
    zipPairs (Matrix.piKron A *ᵥ x) * Matrix.piKron B =
      Matrix.piKron (fun j => Matrix.piKron ![A j, B j]) * zipPairs x := by
  ext σ z
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [zipPairs, Matrix.of_apply, ite_mul, mul_ite, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← (pairEquiv J Z).symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single z]
  · simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Matrix.piKron_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h0 : ∀ j, ((pairEquiv J Z).symm (u, z)) j 0 = u j := fun j => rfl
    have h1 : ∀ j, ((pairEquiv J Z).symm (u, z)) j 1 = z j := fun j => rfl
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1,
      Finset.prod_mul_distrib, ite_true]
    ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun u _ => ?_
    have : (fun j => ((pairEquiv J Z).symm (u, b)) j 1) ≠ z := hb
    simp [this]
  · simp

end Zip

/-! ### Errors on pairs of blocks -/

section PairErrors

variable {J : Type} [Fintype J] [DecidableEq J] {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The errors on the pairs of blocks `J → Fin 2`, on at most `w j c` sites of block `c` of the
pair `j`: the span of the products of errors. -/
def pairErrors (X : ι → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (w : J → Fin 2 → ℕ) :
    Submodule ℂ (Matrix (J → Fin 2 → ∀ i, X i) (J → Fin 2 → ∀ i, X i) ℂ) :=
  Submodule.span ℂ
    {M | ∃ E : J → Fin 2 → Matrix (∀ i, X i) (∀ i, X i) ℂ,
      (∀ j c, E j c ∈ siteErrors X (w j c)) ∧ M = Matrix.piKron fun j => Matrix.piKron (E j)}

variable {L : Type} [Fintype L] [DecidableEq L]

/-- **Pairing corrupted encoders of the data and of the input blocks** gives a corrupted encoder
of the pairs. -/
theorem zipPairs_mul_mem_pairErrors (U : Matrix (∀ i, X i) L ℂ) {rP rM : J → ℕ}
    {WP : Matrix (J → ∀ i, X i) (J → ∀ i, X i) ℂ} (hWP : WP ∈ blockErrors X rP)
    {WM : Matrix (J → ∀ i, X i) (J → ∀ i, X i) ℂ} (hWM : WM ∈ blockErrors X rM)
    (x : (J → L) → ℂ) :
    ∃ W ∈ pairErrors X (fun j => ![rP j, rM j]),
      zipPairs ((WP * Matrix.piKron fun _ : J => U) *ᵥ x) * (WM * Matrix.piKron fun _ : J => U) =
        W * Matrix.piKron (fun _ : J => Matrix.piKron fun _ : Fin 2 => U) * zipPairs x := by
  induction hWP using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨EP, hEP, rfl⟩ := hM
    induction hWM using Submodule.span_induction with
    | mem N hN =>
      obtain ⟨EM, hEM, rfl⟩ := hN
      refine ⟨Matrix.piKron fun j => Matrix.piKron ![EP j, EM j],
        Submodule.subset_span ⟨fun j => ![EP j, EM j], fun j c => ?_, rfl⟩, ?_⟩
      · fin_cases c
        · exact hEP j
        · exact hEM j
      · rw [Matrix.piKron_mul, Matrix.piKron_mul, zipPairs_mulVec_mul_piKron, Matrix.piKron_mul]
        congr 2
        funext j
        exact (piKron_fin_two_mul _ _ _).symm
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add N N' _ _ hN hN' =>
      obtain ⟨W, hW, hWe⟩ := hN
      obtain ⟨W', hW', hWe'⟩ := hN'
      exact ⟨W + W', add_mem hW hW', by rw [Matrix.add_mul, Matrix.mul_add, hWe, hWe',
        Matrix.add_mul, Matrix.add_mul]⟩
    | smul c N _ hN =>
      obtain ⟨W, hW, hWe⟩ := hN
      exact ⟨c • W, Submodule.smul_mem _ _ hW, by rw [Matrix.smul_mul, Matrix.mul_smul, hWe,
        Matrix.smul_mul, Matrix.smul_mul]⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add M M' _ _ hM hM' =>
    obtain ⟨W, hW, hWe⟩ := hM
    obtain ⟨W', hW', hWe'⟩ := hM'
    refine ⟨W + W', add_mem hW hW', ?_⟩
    rw [Matrix.add_mul, Matrix.add_mulVec, zipPairs_add, Matrix.add_mul, hWe, hWe',
      Matrix.add_mul, Matrix.add_mul]
  | smul c M _ hM =>
    obtain ⟨W, hW, hWe⟩ := hM
    refine ⟨c • W, Submodule.smul_mem _ _ hW, ?_⟩
    rw [Matrix.smul_mul, Matrix.smul_mulVec, zipPairs_smul, Matrix.smul_mul, hWe,
      Matrix.smul_mul, Matrix.smul_mul]

omit [DecidableEq L] in
/-- **A layer of pair gadgets on corrupted encoders.** If each `P j` (from the pair `j` to one
block) maps the corrupted encoders `E (enc ⊗ enc)` (`E` on at most `w j c` sites of block `c`)
to corrupted encoders `F enc (M j)` with `F` on at most `g j` sites, then the product `⨂ P j`
maps every corrupted encoder of the pairs to a corrupted encoder of the blocks `J`. -/
theorem piKron_mul_pairErrors (U : Matrix (∀ i, X i) L ℂ)
    (P : J → Matrix (∀ i, X i) (Fin 2 → ∀ i, X i) ℂ) (M : J → Matrix L (Fin 2 → L) ℂ)
    {w : J → Fin 2 → ℕ} {g : J → ℕ}
    (hP : ∀ j, ∀ E : Fin 2 → Matrix (∀ i, X i) (∀ i, X i) ℂ, (∀ c, E c ∈ siteErrors X (w j c)) →
      ∃ F ∈ siteErrors X (g j), P j * Matrix.piKron E * Matrix.piKron (fun _ : Fin 2 => U) =
        F * U * M j)
    {W : Matrix (J → Fin 2 → ∀ i, X i) (J → Fin 2 → ∀ i, X i) ℂ} (hW : W ∈ pairErrors X w) :
    ∃ F ∈ blockErrors X g, Matrix.piKron P * W *
        Matrix.piKron (fun _ : J => Matrix.piKron fun _ : Fin 2 => U) =
      F * Matrix.piKron (fun _ : J => U) * Matrix.piKron M := by
  induction hW using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨E, hE, rfl⟩ := hN
    choose F hF hPF using fun j => hP j (E j) (hE j)
    refine ⟨Matrix.piKron F, piKron_mem_blockErrors hF, ?_⟩
    rw [Matrix.piKron_mul, Matrix.piKron_mul, Matrix.piKron_mul, Matrix.piKron_mul]
    congr 1
    funext j
    exact hPF j
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add N N' _ _ hN hN' =>
    obtain ⟨F, hF, hFe⟩ := hN
    obtain ⟨F', hF', hFe'⟩ := hN'
    exact ⟨F + F', add_mem hF hF', by rw [Matrix.mul_add, Matrix.add_mul, hFe, hFe',
      Matrix.add_mul, Matrix.add_mul]⟩
  | smul c N _ hN =>
    obtain ⟨F, hF, hFe⟩ := hN
    exact ⟨c • F, Submodule.smul_mem _ _ hF, by rw [Matrix.mul_smul, Matrix.smul_mul, hFe,
      Matrix.smul_mul, Matrix.smul_mul]⟩

end PairErrors

/-! ### Fault-tolerant gadgets on several blocks -/

section Gadgets

variable {J : Type} [Fintype J] [DecidableEq J] {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ}
  {L : Type} [Fintype L] [DecidableEq L]

namespace IdealDecoder

variable (D : IdealDecoder C t L)

/-- **Definitions 10.13–10.14 for a preparation of several blocks.** The state `Ψ` of the blocks
`J` is the output of a Kraus branch of a preparation gadget for the logical state `v` of the
blocks whose output errors have weight at most `r a` on the block `a` (for a gadget with `s`
faults, typically `r a ≤ s`, and `∑ a, r a` bounded by a multiple of `s`). Whenever `r a ≤ t`
for every block:
* **PPP**: `Ψ` passes the filter `r a` on every block `a`;
* **PCP**: every Kraus branch of the ideal decoders of the blocks returns a multiple of `v`. -/
structure IsFTBlockPrep (v : (J → L) → ℂ) (Ψ : (J → ∀ i, X i) → ℂ) (r : J → ℕ) : Prop where
  /-- FT Preparation Error Propagation Property on the blocks. -/
  ppp : (∀ a, r a ≤ t) → Ψ ∈ blockFilterSpace C r
  /-- FT Preparation Correctness Property on the blocks. -/
  pcp : (∀ a, r a ≤ t) → ∀ k, ∃ c : ℂ, (D.blockDec J).op k *ᵥ Ψ = c • v

/-- **A prepared state of the blocks is a corrupted encoded state**:
`Ψ = W (⨂ enc) v` with `W` acting on at most `r a` sites of each block `a`. -/
theorem IsFTBlockPrep.exists_eq [Nonempty L] {v : (J → L) → ℂ} {Ψ : (J → ∀ i, X i) → ℂ}
    {r : J → ℕ} (h : D.IsFTBlockPrep v Ψ r) (hr : ∀ a, r a ≤ t) :
    ∃ W ∈ blockErrors X r, Ψ = (W * blockEnc D.enc J) *ᵥ v := by
  obtain ⟨Y, hY, hrec⟩ := D.exists_block_reconstruct hr
  choose E hE hEY using hY
  choose c hc using h.pcp hr
  refine ⟨∑ k, c k • Matrix.piKron (fun a => E a (k a)),
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (piKron_mem_blockErrors
      fun a => hE a (k a)), ?_⟩
  conv_lhs => rw [hrec Ψ (h.ppp hr)]
  rw [Matrix.sum_mul, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc k, Matrix.mulVec_smul, Matrix.smul_mul, Matrix.smul_mulVec, blockEnc, Matrix.piKron_mul,
    show (fun a => Y a (k a)) = fun a => E a (k a) * D.enc.toMatrix from
      funext fun a => hEY a (k a)]

/-- **A gadget from the blocks `J` to one block** (for example the detection of errors of an
outer code and its decoding, steps 6–7 of Protocol 13.4) with `s` faults, implementing the
logical map `M`, in the form of the calculus of corrupted encoders: for input errors of weight
`r a` on the blocks with `∑ a, r a + s ≤ t`, `op E (⨂ enc) = F enc M` with `F` an error on at most
`∑ a, r a + s` sites. For one block this is equivalent to GPP and GCP
(`QCode.IdealDecoder.IsFTGate.exists_mul_enc`, `QCode.IdealDecoder.isFTGate_of_forall_mul_enc`);
here it is the definition, with the GPP form proved in `IsBlockToOne.mapsTo`. -/
def IsBlockToOne (op : Matrix (∀ i, X i) (J → ∀ i, X i) ℂ) (M : Matrix L (J → L) ℂ)
    (s : ℕ) : Prop :=
  ∀ r : J → ℕ, ∑ a, r a + s ≤ t → ∀ E ∈ blockErrors X r,
    ∃ F ∈ siteErrors X (∑ a, r a + s), op * E * blockEnc D.enc J = F * D.enc.toMatrix * M

/-- **GPP of a gadget from several blocks to one**: it maps the states passing the filters `r a`
of the blocks into the `(∑ a, r a + s)`-filter. -/
theorem IsBlockToOne.mapsTo {op : Matrix (∀ i, X i) (J → ∀ i, X i) ℂ} {M : Matrix L (J → L) ℂ}
    {s : ℕ} (h : D.IsBlockToOne op M s) {r : J → ℕ} (hr : ∑ a, r a + s ≤ t)
    {Ψ : (J → ∀ i, X i) → ℂ} (hΨ : Ψ ∈ blockFilterSpace C r) :
    op *ᵥ Ψ ∈ filterSpace C (∑ a, r a + s) := by
  rw [blockFilterSpace_eq_errorRange D.enc] at hΨ
  induction hΨ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨E, hE, x, rfl⟩ := hφ
    obtain ⟨F, hF, hFe⟩ := h r hr E hE
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hFe, ← Matrix.mulVec_mulVec]
    exact D.mul_enc_mulVec_mem hF _
  | zero => simp
  | add v w _ _ hv hw =>
    rw [Matrix.mulVec_add]
    exact add_mem hv hw
  | smul a v _ hv =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ a hv

/-- On the codewords of the blocks, errors of weight at most `t` on every block are scalars. -/
theorem blockEnc_conjTranspose_mul_mul_blockEnc {r : J → ℕ} (hr : ∀ a, r a ≤ t)
    {E : Matrix (J → ∀ i, X i) (J → ∀ i, X i) ℂ} (hE : E ∈ blockErrors X r) :
    ∃ c : ℂ, (blockEnc D.enc J)ᴴ * E * blockEnc D.enc J = c • 1 := by
  refine exists_mul_mul_eq_smul_of_mem_span (fun M hM => ?_) hE
  obtain ⟨E, hE, rfl⟩ := hM
  choose c hc using fun a => D.exists_conjTranspose_enc_mul_mul_enc
    (siteErrors_mono (hr a) (hE a))
  refine ⟨∏ a, c a, ?_⟩
  rw [blockEnc, Matrix.piKron_conjTranspose, Matrix.piKron_mul, Matrix.piKron_mul]
  simp only [hc]
  exact piKron_smul_one c

/-- **The ideal gadget from several blocks to one**: decode the blocks ideally, apply `M`,
re-encode (`enc M (⨂ enc)†`, no faults). It satisfies `IsBlockToOne`, so that hypothesis is
satisfiable for every logical map. -/
theorem isBlockToOne_ideal (M : Matrix L (J → L) ℂ) :
    D.IsBlockToOne (D.enc.toMatrix * M * (blockEnc D.enc J)ᴴ) M 0 := by
  intro r hr E hE
  have hra : ∀ a, r a ≤ t := fun a =>
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) (by omega)
  obtain ⟨c, hc⟩ := D.blockEnc_conjTranspose_mul_mul_blockEnc hra hE
  refine ⟨c • (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ), Submodule.smul_mem _ _ (one_mem_siteErrors _),
    ?_⟩
  calc D.enc.toMatrix * M * (blockEnc D.enc J)ᴴ * E * blockEnc D.enc J
      = D.enc.toMatrix * M * ((blockEnc D.enc J)ᴴ * E * blockEnc D.enc J) := by
        simp only [Matrix.mul_assoc]
    _ = c • (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ) * D.enc.toMatrix * M := by
        rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.one_mul]

/-- **The ideal preparation of several blocks** satisfies `IsFTBlockPrep` with no faults. -/
theorem isFTBlockPrep_ideal [Nonempty L] (v : (J → L) → ℂ) :
    D.IsFTBlockPrep v (blockEnc D.enc J *ᵥ v) (fun _ => 0) := by
  refine ⟨fun _ => ?_, fun _ k => ?_⟩
  · rw [blockFilterSpace_eq_errorRange D.enc]
    simpa using mulVec_mem_errorRange (piKron_mem_blockErrors (r := fun _ : J => 0)
      (E := fun _ => 1) fun _ => one_mem_siteErrors 0) v
  · obtain ⟨c, hc⟩ := D.blockDec_exists_scalar (B := J) (r := fun _ => 0) (fun _ => Nat.zero_le _)
      (piKron_mem_blockErrors (E := fun _ => 1) fun _ => one_mem_siteErrors 0) k
    refine ⟨c, ?_⟩
    rw [Matrix.piKron_one, Matrix.mul_one] at hc
    rw [Matrix.mulVec_mulVec, hc, Matrix.smul_mulVec, Matrix.one_mulVec]


/-- **A corrupted encoder of the blocks is a fault-tolerant preparation**: if, within the budget,
`Ψ = W (⨂ enc) v` with `W` an error of weight `r a` on block `a`, then `Ψ` satisfies PPP and PCP
for `v` on the blocks. -/
theorem isFTBlockPrep_of_exists [Nonempty L] {v : (J → L) → ℂ} {Ψ : (J → ∀ i, X i) → ℂ}
    {r : J → ℕ}
    (h : (∀ a, r a ≤ t) → ∃ W ∈ blockErrors X r, Ψ = (W * blockEnc D.enc J) *ᵥ v) :
    D.IsFTBlockPrep v Ψ r := by
  refine ⟨fun hr => ?_, fun hr k => ?_⟩
  · obtain ⟨W, hW, rfl⟩ := h hr
    rw [blockFilterSpace_eq_errorRange D.enc, ← Matrix.mulVec_mulVec]
    exact mulVec_mem_errorRange hW v
  · obtain ⟨W, hW, rfl⟩ := h hr
    obtain ⟨c, hc⟩ := D.blockDec_exists_scalar hr hW k
    refine ⟨c, ?_⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hc, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **Noisy fault-tolerant preparations followed by a fault-tolerant block gate prepare the
blocks fault-tolerantly** (e.g. the Bell pair `CNOT (|0̄⟩ ⊗ |+̄⟩)` of Knill EC, from noisy
preparations of `|0̄⟩` and `|+̄⟩`, as in Lemma 13.5, and a transversal `CNOT`): with preparations
of `v a` with `sP a` faults and a block gate with `s` faults, the output on every block has
errors of weight at most the total number of faults. -/
theorem IsFTBlockGate.isFTBlockPrep_blockVec [Nonempty L] [Nonempty J]
    {U : Matrix (J → L) (J → L) ℂ} {op : Matrix (J → ∀ i, X i) (J → ∀ i, X i) ℂ} {s : ℕ}
    (h : D.IsFTBlockGate U op s) {v : J → L → ℂ} {ψ : J → (∀ i, X i) → ℂ} {sP : J → ℕ}
    (hP : ∀ a, D.IsFTPrep (v a) (ψ a) (sP a)) :
    D.IsFTBlockPrep (U *ᵥ blockVec v) (op *ᵥ blockVec ψ) (fun _ => ∑ a, sP a + s) := by
  refine D.isFTBlockPrep_of_exists fun hr => ?_
  have hb := hr (Classical.arbitrary J)
  have hsa : ∀ a, sP a ≤ t := fun a =>
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) (by omega)
  choose G hG hGψ using fun a => (hP a).exists_eq D (hsa a)
  obtain ⟨W, hW, hWe⟩ := h.exists_mul_blockEnc D hb (piKron_mem_blockErrors hG)
  refine ⟨W, hW, ?_⟩
  have hψ : blockVec ψ = (Matrix.piKron G * blockEnc D.enc J) *ᵥ blockVec v := by
    rw [blockEnc, Matrix.piKron_mul, piKron_mulVec_blockVec]
    exact congrArg blockVec (funext hGψ)
  rw [hψ, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hWe, ← Matrix.mulVec_mulVec]

/-- **EC on every block maps every state into the filters of the blocks** (ECRP, Definition 10.17,
on each block): a product of operators each mapping every state into the `e j`-filter maps every
state of the blocks, entangled or not, into the filter `e j` on every block `j`. -/
theorem piKron_mulVec_mem_blockFilterSpace (ec : J → Matrix (∀ i, X i) (∀ i, X i) ℂ)
    {e : J → ℕ} (hec : ∀ j, ∀ ψ, ec j *ᵥ ψ ∈ filterSpace C (e j)) (Ψ : (J → ∀ i, X i) → ℂ) :
    Matrix.piKron ec *ᵥ Ψ ∈ blockFilterSpace C e := by
  rw [eq_sum_blockVec Ψ, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Matrix.mulVec_smul, piKron_mulVec_blockVec]
  exact Submodule.smul_mem _ _ (blockVec_mem_blockFilterSpace fun j => hec j _)

/-- **A sum of corrupted encodings of one logical state is a fault-tolerant preparation** of it:
if `ψ = ∑ k, G k enc (c k • m)` with every `G k` an error on at most `s ≤ t` sites, then `ψ`
satisfies PPP and PCP for `m` with `s` faults. -/
theorem isFTPrep_of_eq_sum {K : Type*} [Fintype K] {m : L → ℂ} {s : ℕ}
    {G : K → Matrix (∀ i, X i) (∀ i, X i) ℂ} (hG : ∀ k, G k ∈ siteErrors X s) (c : K → ℂ)
    {ψ : (∀ i, X i) → ℂ} (hψ : ψ = ∑ k, (G k * D.enc.toMatrix) *ᵥ (c k • m)) :
    D.IsFTPrep m ψ s := by
  subst hψ
  refine ⟨fun _ => Submodule.sum_mem _ fun k _ => D.mul_enc_mulVec_mem (hG k) _,
    fun hs k' => ?_⟩
  choose a ha using fun k => D.exists_scalar_of_le hs (hG k) k'
  refine ⟨∑ k, a k * c k, ?_⟩
  rw [Matrix.mulVec_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ha k, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul]

/-- **EC on every block of a corrupted encoder** (step 2 of Protocol 13.4 on encoded inputs):
EC branches `ec j` with `e j` faults, after an error of weight `r j` on block `j` with
`r j + e j ≤ t`, leave a corrupted encoder with errors of weight `e j` on block `j`. -/
theorem piKron_ec_mul_blockEnc [Nonempty L] {ec : J → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {e : J → ℕ} (hec : ∀ j, D.IsFTEC (ec j) (e j)) {r : J → ℕ} (hre : ∀ j, r j + e j ≤ t)
    {W : Matrix (J → ∀ i, X i) (J → ∀ i, X i) ℂ} (hW : W ∈ blockErrors X r) :
    ∃ W' ∈ blockErrors X e, Matrix.piKron ec * W * blockEnc D.enc J = W' * blockEnc D.enc J := by
  induction hW using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨E, hE, rfl⟩ := hM
    choose G hG hGe using fun j => D.exists_ec_mul_enc (hec j) (hE j) (hre j)
    refine ⟨Matrix.piKron G, piKron_mem_blockErrors hG, ?_⟩
    rw [blockEnc, Matrix.piKron_mul, Matrix.piKron_mul, Matrix.piKron_mul]
    congr 1
    funext j
    exact hGe j
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add M N _ _ hM hN =>
    obtain ⟨W, hW, hWe⟩ := hM
    obtain ⟨W', hW', hWe'⟩ := hN
    exact ⟨W + W', add_mem hW hW', by rw [Matrix.mul_add, Matrix.add_mul, hWe, hWe',
      Matrix.add_mul]⟩
  | smul c M _ hM =>
    obtain ⟨W, hW, hWe⟩ := hM
    exact ⟨c • W, Submodule.smul_mem _ _ hW, by rw [Matrix.mul_smul, Matrix.smul_mul, hWe,
      Matrix.smul_mul]⟩

/-- **The logical content after step 2 of encoded inputs**: if the magic blocks are a corrupted
encoder of the logical state `y` and `y ∈ V`, then every branch of the ideal decoders of the
blocks after the EC branches lies in `V` (the hypothesis `hV` of `distillOp_isFTPrep`). -/
theorem blockDec_piKron_ec_mem [Nonempty L] {ec : J → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {e : J → ℕ} (hec : ∀ j, D.IsFTEC (ec j) (e j)) {r : J → ℕ} (hre : ∀ j, r j + e j ≤ t)
    {W : Matrix (J → ∀ i, X i) (J → ∀ i, X i) ℂ} (hW : W ∈ blockErrors X r)
    {V : Submodule ℂ ((J → L) → ℂ)} {y : (J → L) → ℂ} (hy : y ∈ V) (k : J → D.dec.Index) :
    (D.blockDec J).op k *ᵥ (Matrix.piKron ec *ᵥ ((W * blockEnc D.enc J) *ᵥ y)) ∈ V := by
  obtain ⟨W', hW', hWe⟩ := D.piKron_ec_mul_blockEnc hec hre hW
  obtain ⟨a, ha⟩ := D.blockDec_exists_scalar (fun j => le_trans (Nat.le_add_left _ _) (hre j))
    hW' k
  have h : (D.blockDec J).op k *ᵥ (Matrix.piKron ec *ᵥ ((W * blockEnc D.enc J) *ᵥ y)) =
      ((D.blockDec J).op k * (Matrix.piKron ec * W * blockEnc D.enc J)) *ᵥ y := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h, hWe, ← Matrix.mul_assoc, ha, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact V.smul_mem a hy

/-! ### One teleportation slot (steps 4–5 of Protocol 13.4 on one block of the outer code) -/

/-- **One slot of the teleportation layer of Protocol 13.4** (steps 4–5 on one block of the
outer code): the data block (`0`) and the block of the magic state (`1`) of a pair, a two-block
gate branch `gate` for `U₂` (the transversal `CNOT` into the magic block), a measurement branch
`meas` of block `1` for the projector `|l⟩⟨l|` (the outcome `l` of the logical `Z̄` measurement)
of which the row `ρ` of the residual is kept, and a gate branch `corr` for `Uc` on block `0`
(the Clifford correction `R X^b R† X^b` of compressed teleportation followed by the `R_{-π/4}` of
step 5, merged into one gate). Every component satisfies its fault-tolerance properties
(Definitions 10.10–10.15) with arbitrary faults. -/
structure TeleSlot (O : Type) where
  /-- The logical two-block gate. -/
  U₂ : Matrix (Fin 2 → L) (Fin 2 → L) ℂ
  /-- The two-block gate branch. -/
  gate : Matrix (Fin 2 → ∀ i, X i) (Fin 2 → ∀ i, X i) ℂ
  /-- Its faults. -/
  sG : ℕ
  isFT_gate : D.IsFTBlockGate U₂ gate sG
  /-- The measured logical outcome. -/
  l : L
  /-- The measurement branch. -/
  meas : Matrix O (∀ i, X i) ℂ
  /-- Its faults. -/
  sM : ℕ
  isFT_meas : D.IsFTMeas (Matrix.single l l 1) meas sM
  /-- The kept row of the residual of the measurement. -/
  ρ : O
  /-- The logical correction. -/
  Uc : Matrix L L ℂ
  /-- The correction branch. -/
  corr : Matrix (∀ i, X i) (∀ i, X i) ℂ
  /-- Its faults. -/
  sC : ℕ
  isFT_corr : D.IsFTGate Uc corr sC

variable {D}

/-- The Kraus operator of a slot, from the pair to the data block. -/
noncomputable def TeleSlot.op {O : Type} (S : D.TeleSlot O) :
    Matrix (∀ i, X i) (Fin 2 → ∀ i, X i) ℂ :=
  S.corr * contractTwo (S.meas S.ρ) * S.gate

/-- The logical map of a slot. -/
noncomputable def TeleSlot.logical {O : Type} (S : D.TeleSlot O) : Matrix L (Fin 2 → L) ℂ :=
  S.Uc * contractTwo (Pi.single S.l 1) * S.U₂

/-- The number of faults of a slot. -/
def TeleSlot.faults {O : Type} (S : D.TeleSlot O) : ℕ := S.sG + S.sM + S.sC

/-- **A slot on a corrupted encoder of the pair is a corrupted encoder of the data block**: with
errors on at most `w 0` sites of the data block and `w 1` sites of the magic block, and
`w 0 + w 1 + faults ≤ t`, `op (E₀ ⊗ E₁)(enc ⊗ enc) = F enc logical` with `F` on at most
`w 0 + w 1 + sG + sC` sites. The magic block is an arbitrary (noisy, possibly entangled) encoded
state; it is not assumed to be a fault-tolerant preparation. -/
theorem TeleSlot.mul_piKron [Nonempty L] {O : Type} (S : D.TeleSlot O) {w : Fin 2 → ℕ}
    (hw : w 0 + w 1 + S.faults ≤ t) (E : Fin 2 → Matrix (∀ i, X i) (∀ i, X i) ℂ)
    (hE : ∀ c, E c ∈ siteErrors X (w c)) :
    ∃ F ∈ siteErrors X (w 0 + w 1 + S.sG + S.sC),
      S.op * Matrix.piKron E * Matrix.piKron (fun _ : Fin 2 => D.enc.toMatrix) =
        F * D.enc.toMatrix * S.logical := by
  unfold TeleSlot.faults at hw
  have hsum : ∑ a, w a = w 0 + w 1 := Fin.sum_univ_two w
  obtain ⟨W, hW, hGW⟩ := S.isFT_gate.exists_mul_blockEnc D (w := w) (by rw [hsum]; omega)
    (piKron_mem_blockErrors hE)
  rw [hsum] at hW
  obtain ⟨F, hF, hKF⟩ := S.isFT_meas.contractTwo_mul_blockEnc D S.ρ
    (f := w 0 + w 1 + S.sG) (by omega) hW
  obtain ⟨F', hF', hCF⟩ := S.isFT_corr.exists_mul_enc D (w := w 0 + w 1 + S.sG) (by omega) hF
  refine ⟨F', hF', ?_⟩
  calc S.op * Matrix.piKron E * Matrix.piKron (fun _ : Fin 2 => D.enc.toMatrix)
      = S.corr * (contractTwo (S.meas S.ρ) * (S.gate * Matrix.piKron E *
          blockEnc D.enc (Fin 2))) := by
        simp only [TeleSlot.op, blockEnc, Matrix.mul_assoc]
    _ = S.corr * (contractTwo (S.meas S.ρ) * W * blockEnc D.enc (Fin 2) * S.U₂) := by
        rw [hGW]
        simp only [Matrix.mul_assoc]
    _ = S.corr * F * D.enc.toMatrix * (contractTwo (Pi.single S.l 1) * S.U₂) := by
        rw [hKF]
        simp only [Matrix.mul_assoc]
    _ = F' * D.enc.toMatrix * S.logical := by
        rw [hCF]
        simp only [TeleSlot.logical, Matrix.mul_assoc]

/-! ### The encoded distillation circuit -/

/-- **The Kraus operator of steps 3–7 of Protocol 13.4** (Gottesman, p. 239) on the blocks `J`
of the magic states: pair the prepared data state `ΨP` of the blocks (step 3) with the magic
blocks, apply the teleportation slots (steps 4–5) and the gadget `Dop` from the blocks to one
block (steps 6–7). -/
noncomputable def distillOp {O : Type} (S : J → D.TeleSlot O) (ΨP : (J → ∀ i, X i) → ℂ)
    (Dop : Matrix (∀ i, X i) (J → ∀ i, X i) ℂ) : Matrix (∀ i, X i) (J → ∀ i, X i) ℂ :=
  Dop * Matrix.piKron (fun j => (S j).op) * zipPairs ΨP

/-- **The logical circuit of steps 3–7**: the same circuit on the logical qubits, with the logical
data state `xP`, the logical slot maps and the logical map `Mdec` of the last gadget. -/
noncomputable def distillLogical {O : Type} (S : J → D.TeleSlot O) (xP : (J → L) → ℂ)
    (Mdec : Matrix L (J → L) ℂ) : Matrix L (J → L) ℂ :=
  Mdec * Matrix.piKron (fun j => (S j).logical) * zipPairs xP

omit [DecidableEq J] in
theorem le_of_sum_le {f : J → ℕ} {s t : ℕ} (h : ∑ j, f j + s ≤ t) (j : J) : f j ≤ t :=
  le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (by omega)

/-- The encoded circuit of Protocol 13.4 on a corrupted encoder, for a last stage `Dop` that turns
the errors reaching it into an error in `𝓖`. -/
theorem exists_distillOp_mul_blockEnc [Nonempty L] {O : Type} (S : J → D.TeleSlot O)
    {xP : (J → L) → ℂ} {ΨP : (J → ∀ i, X i) → ℂ} {rP : J → ℕ} (hP : D.IsFTBlockPrep xP ΨP rP)
    {Dop : Matrix (∀ i, X i) (J → ∀ i, X i) ℂ} {Mdec : Matrix L (J → L) ℂ} {rM : J → ℕ} {w : ℕ}
    (hD : ∀ F ∈ blockErrors X (fun j => rP j + rM j + (S j).sG + (S j).sC),
      ∃ G ∈ siteErrors X w, Dop * F * blockEnc D.enc J = G * D.enc.toMatrix * Mdec)
    {WM : Matrix (J → ∀ i, X i) (J → ∀ i, X i) ℂ} (hWM : WM ∈ blockErrors X rM)
    (hblk : ∀ j, rP j + rM j + (S j).faults ≤ t) :
    ∃ G ∈ siteErrors X w, distillOp S ΨP Dop * WM * blockEnc D.enc J =
      G * D.enc.toMatrix * distillLogical S xP Mdec := by
  obtain ⟨WP, hWP, rfl⟩ := hP.exists_eq D fun j => by
    have := hblk j
    omega
  obtain ⟨W, hW, hzip⟩ := zipPairs_mul_mem_pairErrors D.enc.toMatrix hWP hWM xP
  obtain ⟨F, hF, hFe⟩ := piKron_mul_pairErrors D.enc.toMatrix (fun j => (S j).op)
    (fun j => (S j).logical) (g := fun j => rP j + rM j + (S j).sG + (S j).sC) (fun j E hE => by
      have h := (S j).mul_piKron (w := ![rP j, rM j]) (by simpa using hblk j) E hE
      simpa using h) hW
  obtain ⟨G, hG, hGe⟩ := hD F hF
  refine ⟨G, hG, ?_⟩
  calc distillOp S ((WP * blockEnc D.enc J) *ᵥ xP) Dop * WM * blockEnc D.enc J
      = Dop * (Matrix.piKron (fun j => (S j).op) * (zipPairs ((WP * blockEnc D.enc J) *ᵥ xP) *
          (WM * blockEnc D.enc J))) := by
        simp only [distillOp, Matrix.mul_assoc]
    _ = Dop * (Matrix.piKron (fun j => (S j).op) * W *
          Matrix.piKron (fun _ : J => Matrix.piKron fun _ : Fin 2 => D.enc.toMatrix)) *
          zipPairs xP := by
        rw [blockEnc, hzip]
        simp only [Matrix.mul_assoc]
    _ = Dop * F * blockEnc D.enc J * (Matrix.piKron (fun j => (S j).logical) * zipPairs xP) := by
        rw [hFe, blockEnc]
        simp only [Matrix.mul_assoc]
    _ = G * D.enc.toMatrix * distillLogical S xP Mdec := by
        rw [hGe]
        simp only [distillLogical, Matrix.mul_assoc]

/-- **Protocol 13.4 from fault-tolerant gadgets, on corrupted encoders** (Gottesman, p. 239:
"All the steps except for step 1 are built out of fault-tolerant gadgets for `Q`"). Let
* `ΨP` be a preparation of the logical state `xP` of the blocks `J` (step 3) with output errors of
  weight `rP j` on block `j`;
* `S j` be the teleportation slots (steps 4–5), each with `(S j).faults` faults;
* `Dop` be a gadget from the blocks to one block for the logical map `Mdec` (steps 6–7) with `sD`
  faults;
* the magic blocks be the corrupted encoder `WM (⨂ enc)` with `WM` acting on at most `rM j` sites
  of block `j` (for example after the EC of step 2, `rM j` its number of faults).

If the total `∑ j, (rP j + rM j + faults j) + sD ≤ t`, the circuit acts on the magic blocks as the
logical circuit followed by one error: `op WM (⨂ enc) = G enc (logical circuit)` with `G` on at
most `∑ j, (rP j + rM j + sG j + sC j) + sD` sites. The logical input of the magic blocks is
arbitrary: the error correction properties of the noisy magic states are not used. -/
theorem distillOp_mul_blockEnc [Nonempty L] {O : Type} (S : J → D.TeleSlot O)
    {xP : (J → L) → ℂ} {ΨP : (J → ∀ i, X i) → ℂ} {rP : J → ℕ} (hP : D.IsFTBlockPrep xP ΨP rP)
    {Dop : Matrix (∀ i, X i) (J → ∀ i, X i) ℂ} {Mdec : Matrix L (J → L) ℂ} {sD : ℕ}
    (hD : D.IsBlockToOne Dop Mdec sD)
    {rM : J → ℕ} {WM : Matrix (J → ∀ i, X i) (J → ∀ i, X i) ℂ} (hWM : WM ∈ blockErrors X rM)
    (hbud : ∑ j, (rP j + rM j + (S j).faults) + sD ≤ t) :
    ∃ G ∈ siteErrors X (∑ j, (rP j + rM j + (S j).sG + (S j).sC) + sD),
      distillOp S ΨP Dop * WM * blockEnc D.enc J =
        G * D.enc.toMatrix * distillLogical S xP Mdec := by
  refine exists_distillOp_mul_blockEnc S hP (hD _ ?_) hWM fun j => le_of_sum_le hbud j
  refine le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _) hbud
  unfold TeleSlot.faults
  omega

/-- A circuit that acts on every corrupted encoder of the magic blocks as its logical circuit
followed by an error of weight `w` is a fault-tolerant preparation after an EC of the blocks. -/
theorem isFTPrep_of_mul_blockEnc [Nonempty L]
    {op : Matrix (∀ i, X i) (J → ∀ i, X i) ℂ} {M : Matrix L (J → L) ℂ} {w : ℕ}
    {ec : J → Matrix (∀ i, X i) (∀ i, X i) ℂ} {e : J → ℕ} (he : ∀ j, e j ≤ t)
    (hec : ∀ j, D.IsFTEC (ec j) (e j))
    (hop : ∀ W ∈ blockErrors X e, ∃ G ∈ siteErrors X w,
      op * W * blockEnc D.enc J = G * D.enc.toMatrix * M) (Ψin : (J → ∀ i, X i) → ℂ)
    {V : Submodule ℂ ((J → L) → ℂ)}
    (hV : ∀ k, (D.blockDec J).op k *ᵥ (Matrix.piKron ec *ᵥ Ψin) ∈ V) {m : L → ℂ}
    (hm : ∀ y ∈ V, ∃ c : ℂ, M *ᵥ y = c • m) :
    D.IsFTPrep m (op *ᵥ (Matrix.piKron ec *ᵥ Ψin)) w := by
  have hmem := piKron_mulVec_mem_blockFilterSpace ec (C := C) (e := e)
    (fun j ψ => (hec j).ecrp (he j) ψ) Ψin
  obtain ⟨Y, hY, hrec⟩ := D.exists_block_reconstruct he
  choose E hE hEY using hY
  set Ψ' := Matrix.piKron ec *ᵥ Ψin
  have hterm : ∀ k : J → D.dec.Index, ∃ G ∈ siteErrors X w, ∃ c : ℂ,
      op *ᵥ (Matrix.piKron (fun a => Y a (k a)) *ᵥ ((D.blockDec J).op k *ᵥ Ψ')) =
        (G * D.enc.toMatrix) *ᵥ (c • m) := by
    intro k
    obtain ⟨G, hG, hGe⟩ := hop _ (piKron_mem_blockErrors (r := e) fun a => hE a (k a))
    obtain ⟨c, hc⟩ := hm _ (hV k)
    refine ⟨G, hG, c, ?_⟩
    calc op *ᵥ (Matrix.piKron (fun a => Y a (k a)) *ᵥ ((D.blockDec J).op k *ᵥ Ψ'))
        = (op * Matrix.piKron (fun a => E a (k a)) * blockEnc D.enc J) *ᵥ
            ((D.blockDec J).op k *ᵥ Ψ') := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, blockEnc, Matrix.piKron_mul,
            show (fun a => E a (k a) * D.enc.toMatrix) = fun a => Y a (k a) from
              funext fun a => (hEY a (k a)).symm]
      _ = (G * D.enc.toMatrix) *ᵥ (M *ᵥ ((D.blockDec J).op k *ᵥ Ψ')) := by
          rw [hGe]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (G * D.enc.toMatrix) *ᵥ (c • m) := by rw [hc]
  choose G hG c hc using hterm
  refine D.isFTPrep_of_eq_sum hG c ?_
  conv_lhs => rw [hrec Ψ' hmem, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun k _ => hc k

/-- **The output of the distillation gadget from its action on corrupted codewords.** After EC
branches `ec j` with `e j ≤ t` faults on the magic blocks, let the gadget act on encoded blocks with
at most `e j` site errors as the logical distillation circuit, up to an output error on `σ` sites.
If the logical inputs lie in a subspace `V` on which that circuit outputs multiples of `m`, the
output satisfies PPP and PCP for `m`. -/
theorem distillOp_isFTPrep_of_mul_blockEnc [Nonempty L] {O : Type} (S : J → D.TeleSlot O)
    {xP : (J → L) → ℂ} {ΨP : (J → ∀ i, X i) → ℂ}
    {Dop : Matrix (∀ i, X i) (J → ∀ i, X i) ℂ} {Mdec : Matrix L (J → L) ℂ}
    {ec : J → Matrix (∀ i, X i) (∀ i, X i) ℂ} {e : J → ℕ} {σ : ℕ}
    (hec : ∀ j, D.IsFTEC (ec j) (e j)) (he : ∀ j, e j ≤ t)
    (hop : ∀ E : J → Matrix (∀ i, X i) (∀ i, X i) ℂ, (∀ j, E j ∈ siteErrors X (e j)) →
      ∃ G ∈ siteErrors X σ, distillOp S ΨP Dop * Matrix.piKron E * blockEnc D.enc J =
        G * D.enc.toMatrix * distillLogical S xP Mdec)
    (Ψin : (J → ∀ i, X i) → ℂ) {V : Submodule ℂ ((J → L) → ℂ)}
    (hV : ∀ k, (D.blockDec J).op k *ᵥ (Matrix.piKron ec *ᵥ Ψin) ∈ V) {m : L → ℂ}
    (hm : ∀ y ∈ V, ∃ c : ℂ, distillLogical S xP Mdec *ᵥ y = c • m) :
    D.IsFTPrep m (distillOp S ΨP Dop *ᵥ (Matrix.piKron ec *ᵥ Ψin)) σ := by
  have hmem := piKron_mulVec_mem_blockFilterSpace ec (C := C) (e := e)
    (fun j ψ => (hec j).ecrp (he j) ψ) Ψin
  obtain ⟨Y, hY, hrec⟩ := D.exists_block_reconstruct he
  choose E hE hEY using hY
  set Ψ' := Matrix.piKron ec *ᵥ Ψin
  have hterm : ∀ k : J → D.dec.Index, ∃ G ∈ siteErrors X σ, ∃ c : ℂ,
        distillOp S ΨP Dop *ᵥ (Matrix.piKron (fun a => Y a (k a)) *ᵥ
          ((D.blockDec J).op k *ᵥ Ψ')) = (G * D.enc.toMatrix) *ᵥ (c • m) := by
    intro k
    obtain ⟨G, hG, hGe⟩ := hop _ fun a => hE a (k a)
    obtain ⟨c, hc⟩ := hm _ (hV k)
    refine ⟨G, hG, c, ?_⟩
    calc distillOp S ΨP Dop *ᵥ (Matrix.piKron (fun a => Y a (k a)) *ᵥ
          ((D.blockDec J).op k *ᵥ Ψ'))
        = (distillOp S ΨP Dop * Matrix.piKron (fun a => E a (k a)) * blockEnc D.enc J) *ᵥ
            ((D.blockDec J).op k *ᵥ Ψ') := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, blockEnc, Matrix.piKron_mul,
            show (fun a => E a (k a) * D.enc.toMatrix) = fun a => Y a (k a) from
              funext fun a => (hEY a (k a)).symm]
      _ = (G * D.enc.toMatrix) *ᵥ (distillLogical S xP Mdec *ᵥ ((D.blockDec J).op k *ᵥ Ψ')) := by
          rw [hGe]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (G * D.enc.toMatrix) *ᵥ (c • m) := by rw [hc]
  choose G hG c hc using hterm
  refine D.isFTPrep_of_eq_sum hG c ?_
  conv_lhs => rw [hrec Ψ' hmem, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun k _ => hc k

/-- **Protocol 13.4, steps 2–7, as a fault-tolerant preparation gadget** (Gottesman, p. 239:
"one fault ... anywhere in steps 2 or later still has the protocol satisfy the PPP and PCP").
The magic blocks are in an **arbitrary** state `Ψin` (the output of the non-fault-tolerant
encoding of step 1, possibly with errors of any weight and entangled across the blocks); step 2
is an EC branch `ec j` with `e j` faults on every magic block. Let `V` be a subspace of logical
inputs on which the logical circuit outputs multiples of `m` (for distillation: magic states with
at most two bad ones), and assume that every branch of the ideal decoders of the magic blocks
after step 2 lies in `V` (the logical content of the encoded magic states). If the total number
of faults and of output errors of the preparation is at most `t`, the output satisfies PPP and
PCP for `m`. -/
theorem distillOp_isFTPrep [Nonempty L] {O : Type} (S : J → D.TeleSlot O)
    {xP : (J → L) → ℂ} {ΨP : (J → ∀ i, X i) → ℂ} {rP : J → ℕ} (hP : D.IsFTBlockPrep xP ΨP rP)
    {Dop : Matrix (∀ i, X i) (J → ∀ i, X i) ℂ} {Mdec : Matrix L (J → L) ℂ} {sD : ℕ}
    (hD : D.IsBlockToOne Dop Mdec sD) {ec : J → Matrix (∀ i, X i) (∀ i, X i) ℂ} {e : J → ℕ}
    (hec : ∀ j, D.IsFTEC (ec j) (e j)) (Ψin : (J → ∀ i, X i) → ℂ)
    {V : Submodule ℂ ((J → L) → ℂ)}
    (hV : ∀ k, (D.blockDec J).op k *ᵥ (Matrix.piKron ec *ᵥ Ψin) ∈ V) {m : L → ℂ}
    (hm : ∀ y ∈ V, ∃ c : ℂ, distillLogical S xP Mdec *ᵥ y = c • m)
    (hbud : ∑ j, (rP j + e j + (S j).faults) + sD ≤ t) :
    D.IsFTPrep m (distillOp S ΨP Dop *ᵥ (Matrix.piKron ec *ᵥ Ψin))
      (∑ j, (rP j + e j + (S j).sG + (S j).sC) + sD) := by
  refine isFTPrep_of_mul_blockEnc (e := e) (fun j => ?_) hec
    (fun W hW => distillOp_mul_blockEnc S hP hD hW hbud) Ψin hV hm
  have := le_of_sum_le hbud j
  omega

end IdealDecoder

end Gadgets

end QCode

/-! ### The logical circuit: Protocol 13.2 on the logical qubits of the blocks -/

namespace DistillGadget

open QCode DistillationHilbert MagicTwirl GateTeleportation SteaneMagicT

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- The logical system of one block with one logical qubit. -/
abbrev L1 := Fin 1 → F2

/-- The logical qubit of a block as a bit. -/
def e1 : L1 ≃ F2 := Equiv.funUnique (Fin 1) F2

/-- The logical qubits of the 15 blocks as a 15-bit string. -/
def eQ : (Q15 → L1) ≃ (Q15 → F2) := Equiv.piCongrRight fun _ => e1

@[simp] theorem eQ_apply (z : Q15 → L1) (j : Q15) : eQ z j = z j 0 := rfl

/-- The logical data state of step 3: `|+̄⟩` of the 15-qubit code on the logical qubits of the
blocks. -/
noncomputable def plusL : (Q15 → L1) → ℂ := (QRM15.encoder *ᵥ ketPlus) ∘ eQ

/-- The logical map of steps 6–7: projection onto the 15-qubit code space and decoding. -/
noncomputable def decL : Matrix L1 (Q15 → L1) ℂ :=
  (QRM15.decoder * QRM15.toStabCode.projector).submatrix e1 eQ

/-- The magic state `|T⟩ = R_{π/8}|+⟩` as a logical state of one block. -/
noncomputable def magicL : L1 → ℂ := magicStateT ∘ e1

/-- The phase of the transversal correction of a slot of the Steane code: `S^⊗7 = S̄†` after
the outcome `0` (the `R_{-π/4}` of step 5) and nothing after the outcome `1` (where the
teleportation correction `R X R† X ∝ S̄` cancels it). -/
noncomputable def corrS (o : F2) : ℂ := if o = 0 then Complex.I else 1

theorem corrS_pow_four (o : F2) : corrS o ^ 4 = 1 := by
  unfold corrS
  split_ifs
  · exact Complex.I_pow_four
  · simp

theorem star_corrS_mul (o : F2) : star (corrS o) * corrS o = 1 := by
  unfold corrS
  split_ifs
  · rw [Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
  · simp

/-- The logical map of a slot of the Steane code with outcome `o`: `CNOT` from the data to the
magic block, the logical `Z` outcome `o` of the magic block, the correction `diag(1, corrS o ³)`.
-/
noncomputable def slotLogical (o : F2) : Matrix L1 (Fin 2 → L1) ℂ :=
  phL (corrS o ^ 3) * contractTwo (Pi.single (fun _ => o) 1) *
    HilbertMB.Stab.blkCX (0 : Fin 2) 1 L1

theorem slotLogical_apply (o : F2) (x : L1) (σ : Fin 2 → L1) :
    slotLogical o x σ = (if x 0 = 0 then 1 else corrS o ^ 3) *
      (if σ 0 = x ∧ σ 1 = (fun _ => o) + x then 1 else 0) := by
  rw [slotLogical, HilbertMB.Stab.mul_blkCX_apply, phL, Matrix.diagonal_mul]
  have hb0 : HilbertMB.Stab.blkCXBits (0 : Fin 2) 1 σ 0 = σ 0 := by
    simp [HilbertMB.Stab.blkCXBits]
  have hb1 : HilbertMB.Stab.blkCXBits (0 : Fin 2) 1 σ 1 = σ 1 + σ 0 := by
    simp [HilbertMB.Stab.blkCXBits]
  simp only [contractTwo, Matrix.of_apply, hb0, hb1, Pi.single_apply]
  congr 1
  by_cases h0 : σ 0 = x
  · subst h0
    have hiff : σ 1 + σ 0 = (fun _ => o) ↔ σ 1 = (fun _ => o) + σ 0 := by
      constructor
      · intro h
        rw [← h, add_assoc, PauliFrame.f2_add_self, add_zero]
      · intro h
        rw [h, add_assoc, PauliFrame.f2_add_self, add_zero]
    simp only [hiff, true_and, ite_true]
  · simp [h0]

/-- `zip(x, ·)` on a vector. -/
theorem zipPairs_mulVec {J : Type} {Y : Type*} [Fintype J] [DecidableEq J] [Fintype Y]
    [DecidableEq Y]
    (x : (J → Y) → ℂ) (v : (J → Y) → ℂ) (σ : J → Fin 2 → Y) :
    (zipPairs x *ᵥ v) σ = x (fun j => σ j 0) * v (fun j => σ j 1) := by
  simp only [Matrix.mulVec, dotProduct, zipPairs, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem rot_zero_zero (θ : ℝ) :
    Qubit.rot θ 0 0 = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
  rw [rot_apply_self]
  congr 1
  push_cast
  simp

theorem rot_one_one (θ : ℝ) : Qubit.rot θ 1 1 = Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [rot_apply_self]
  congr 1
  simp [ZMod.val_one]

theorem star_exp_ofReal_mul_I (r : ℝ) :
    star (Complex.exp ((r : ℂ) * Complex.I)) = Complex.exp (((-r : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

/-- **The phases of one slot**: the correction of the Steane slot, `diag(1, corrS o ³)`, is the
phase of Protocol 13.2, `R_{-π/4} · R_{π/8} X^o R_{π/8}† X^o`, up to the global phase
`e^{-iπ/4}` when `o = 0`. -/
theorem slot_phase (x o : F2) :
    (if x = 0 then 1 else corrS o ^ 3) =
      (if o = 0 then Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) else 1) *
        (Qubit.rot (-(Real.pi / 4)) x x *
          (Qubit.rot (Real.pi / 8) x x * star (Qubit.rot (Real.pi / 8) (x + o) (x + o)))) := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  have hmI : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one o with rfl | rfl
  · simp only [ite_true, add_zero, rot_zero_zero, star_exp_ofReal_mul_I, ← Complex.exp_add]
    symm
    convert Complex.exp_zero using 2
    push_cast
    ring
  · have h1 : (0 : F2) + 1 = 1 := by decide
    simp only [ite_true, h1, show (1 : F2) ≠ 0 by decide, ite_false, rot_zero_zero,
      rot_one_one, star_exp_ofReal_mul_I, one_mul, ← Complex.exp_add]
    symm
    convert Complex.exp_zero using 2
    push_cast
    ring
  · simp only [show (1 : F2) ≠ 0 by decide, ite_false, ite_true, add_zero, corrS, hI3,
      rot_one_one, star_exp_ofReal_mul_I, ← Complex.exp_add]
    rw [← hmI]
    congr 1
    push_cast
    ring
  · have h1 : (1 : F2) + 1 = 0 := by decide
    simp only [show (1 : F2) ≠ 0 by decide, ite_false, h1, corrS, one_pow, one_mul,
      rot_zero_zero, rot_one_one, star_exp_ofReal_mul_I, ← Complex.exp_add]
    symm
    convert Complex.exp_zero using 2
    push_cast
    ring

/-- A product of matrices vanishing off the diagonal is diagonal. -/
theorem piKron_eq_diagonal {J : Type*} [Fintype J] (A : J → Matrix F2 F2 ℂ)
    (hA : ∀ j a b, a ≠ b → A j a b = 0) :
    Matrix.piKron A = Matrix.diagonal fun x => ∏ j, A j (x j) (x j) := by
  ext x y
  rw [Matrix.piKron_apply, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hA j _ _ hj)

theorem rot_apply_ne (θ : ℝ) {a b : F2} (h : a ≠ b) : Qubit.rot θ a b = 0 := by
  rw [Qubit.rot, Matrix.diagonal_apply_ne _ h]

/-- The diagonal of `R_θ^{⊗ 15}`. -/
noncomputable def rotDiag (θ : ℝ) (x : Q15 → F2) : ℂ := ∏ j, Qubit.rot θ (x j) (x j)

theorem transversalT_eq : Clifford.transversalT Q15 = Matrix.diagonal (rotDiag (Real.pi / 8)) :=
  piKron_eq_diagonal _ fun _ _ _ h => rot_apply_ne _ h

theorem transversalSdg_eq' : transversalSdg Q15 = Matrix.diagonal (rotDiag (-(Real.pi / 4))) :=
  piKron_eq_diagonal _ fun _ _ _ h => rot_apply_ne _ h

theorem star_rotDiag_mul (x : Q15 → F2) :
    star (rotDiag (Real.pi / 8) x) * rotDiag (Real.pi / 8) x = 1 := by
  have hU := Clifford.transversalT_mem_unitaryGroup (ι := Q15)
  rw [transversalT_eq] at hU
  have h1 := Unitary.star_mul_self_of_mem hU
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal] at h1
  simpa using congrFun (congrFun h1 x) x

/-- Steps 2–5 of Protocol 13.2 (encoded `|+̄⟩`, compressed teleportation, `R_{-π/4}`), the part
of `protocol132Kraus` before the projection and the decoding. -/
noncomputable def rest (b : Q15 → F2) : Matrix (Q15 → F2) (Q15 → F2) ℂ :=
  transversalSdg Q15 * extractData b * onData (diagCorr (Clifford.transversalT Q15) b) *
    ancProj b * blockCNOT Q15 * attachData (QRM15.encoder *ᵥ ketPlus)

theorem protocol132Kraus_eq (b : Q15 → F2) :
    protocol132Kraus b = (QRM15.decoder * QRM15.toStabCode.projector) * rest b := by
  simp only [protocol132Kraus, rest, Matrix.mul_assoc]

theorem rest_mulVec (b : Q15 → F2) (y : (Q15 → F2) → ℂ) :
    rest b *ᵥ y = fun x => rotDiag (-(Real.pi / 4)) x * (rotDiag (Real.pi / 8) x *
      (star (rotDiag (Real.pi / 8) (x + b)) * y (x + b) * (QRM15.encoder *ᵥ ketPlus) x)) := by
  set u := rotDiag (Real.pi / 8)
  have hu : ∀ x, star (u x) * u x = 1 := star_rotDiag_mul
  have hy : y = Matrix.diagonal u *ᵥ fun x => star (u x) * y x := by
    funext x
    rw [Matrix.mulVec_diagonal, ← mul_assoc, mul_comm (u x), hu, one_mul]
  have h := teleport_diagonal_mulVec hu (QRM15.encoder *ᵥ ketPlus) (fun x => star (u x) * y x) b
  simp only [rest, ← Matrix.mulVec_mulVec, attachData_mulVec]
  conv_lhs => rw [hy, transversalT_eq, h, extractData_tensorBlock, transversalSdg_eq']
  funext x
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]

/-- The global phase relating the two logical circuits. -/
noncomputable def kappa (b : Q15 → F2) : ℂ :=
  ∏ j, if b j = 0 then Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) else 1

/-- **The logical teleportation layer of the Steane slots is steps 2–5 of Protocol 13.2**, up to
the global phase `kappa b`: on the logical qubits of the 15 data and 15 magic blocks, with the
outcomes `b`, the product of the slot maps after pairing with `|+̄⟩` is `kappa b • rest b`. -/
theorem pairLogical_mulVec (b : Q15 → F2) (y : (Q15 → F2) → ℂ) :
    (Matrix.piKron (fun j => slotLogical (b j)) * zipPairs plusL) *ᵥ (y ∘ eQ) =
      kappa b • ((rest b *ᵥ y) ∘ eQ) := by
  funext z
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  set σs : Q15 → Fin 2 → L1 := fun j => ![z j, (fun _ => b j) + z j]
  rw [Finset.sum_eq_single σs]
  · rw [zipPairs_mulVec, Matrix.piKron_apply]
    simp only [slotLogical_apply, σs, Matrix.cons_val_zero, Matrix.cons_val_one, and_self,
      ite_true, mul_one, Function.comp_apply, Pi.smul_apply, smul_eq_mul, rest_mulVec]
    have hz : (fun j => z j) = z := rfl
    have hx : eQ (fun j => (fun _ => b j) + z j) = eQ z + b := by
      funext j
      simp [add_comm]
    rw [hz, hx]
    have hph : ∏ j, (if z j 0 = 0 then 1 else corrS (b j) ^ 3) =
        kappa b * (rotDiag (-(Real.pi / 4)) (eQ z) * (rotDiag (Real.pi / 8) (eQ z) *
          star (rotDiag (Real.pi / 8) (eQ z + b)))) := by
      simp only [slot_phase, kappa, rotDiag, Finset.prod_mul_distrib, star_prod, eQ_apply,
        Pi.add_apply]
    rw [hph, plusL, Function.comp_apply]
    ring
  · intro σ _ hσ
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hσ
    rw [Matrix.piKron_apply, Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
    rw [slotLogical_apply]
    have : ¬ (σ j 0 = z j ∧ σ j 1 = (fun _ => b j) + z j) := fun h => hj (by
      funext c
      fin_cases c
      · exact h.1
      · exact h.2)
    simp [this]
  · simp

/-- **The logical circuit of Protocol 13.4 with the Steane slots is Protocol 13.2** (the circuit
`protocol132Kraus b` of `FTQCLean.Codes.Quantum.DistillationHilbert`) on the logical qubits, up
to the global phase `kappa b`. -/
theorem distillLogical_mulVec (b : Q15 → F2) (y : (Q15 → F2) → ℂ) :
    (decL * Matrix.piKron (fun j => slotLogical (b j)) * zipPairs plusL) *ᵥ (y ∘ eQ) =
      kappa b • ((protocol132Kraus b *ᵥ y) ∘ e1) := by
  have h : ((rest b *ᵥ y) ∘ eQ) ∘ eQ.symm = rest b *ᵥ y := by
    funext x
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have h2 : (decL * Matrix.piKron (fun j => slotLogical (b j)) * zipPairs plusL) *ᵥ (y ∘ eQ) =
      decL *ᵥ ((Matrix.piKron (fun j => slotLogical (b j)) * zipPairs plusL) *ᵥ (y ∘ eQ)) := by
    rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [h2, pairLogical_mulVec, Matrix.mulVec_smul, decL, Matrix.submatrix_mulVec_equiv, h,
    protocol132Kraus_eq, Matrix.mulVec_mulVec]

/-! ### The Steane code -/

section Steane

open SteaneFTProtocol HilbertStrip.CodeSim PauliFrame CliffordCat

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Steane713.code.Frame (Fin 1) κ}
  {z : F.toLogicalFrame.ZeroState} {hMin : F.IsMinWeight}

/-- **A Kraus branch of one slot of Protocol 13.4 for the Steane code** (steps 4–5 on one block
of the 15-qubit code): the transversal `CNOT` from the data block to the magic block with
arbitrary faults on the pairs of a fault path, the measurement of `Z̄` of the magic block by
Lemma 13.5 (three cat rounds of `Z^⊗7` with Knill EC between them), the kept row of its residual,
and the error after the transversal correction `S^⊗7` (outcome `0`) or `1` (outcome `1`). -/
structure SlotBranch where
  /-- The transversal `CNOT`. -/
  cx : CXBranch
  /-- The cat-state measurement of `Z̄`. -/
  meas : MeasBranch
  /-- The kept row of the residual of the measured block. -/
  ρ : Fin 7 → F2
  /-- The error after the correction. -/
  corr : ErrBranch

variable (hZ : F.zbar 0 = Steane713.logicalZ) (hX : F.xbar 0 = Steane713.logicalX)

/-- A Steane slot branch as a teleportation slot of the general theory: every component is a
fault-tolerant gadget of the Steane code. -/
noncomputable def SlotBranch.toSlot (b : SlotBranch) :
    (F.toIdealDecoder z hMin steane_distGE).TeleSlot (Fin 7 → F2) where
  U₂ := HilbertMB.Stab.blkCX (0 : Fin 2) 1 L1
  gate := b.cx.op
  sG := b.cx.s
  isFT_gate := (F.toIdealDecoder z hMin steane_distGE).transversal_isFTBlockGate
    (fun _ => HilbertMB.Stab.blkCX_unitary PauliFrame.f2_add_self
      (by decide : (0 : Fin 2) ≠ 1))
    (HilbertMB.Stab.blkCX_mul_encoder F hZ hX z (by decide : (0 : Fin 2) ≠ 1)) b.cx.hΦ b.cx.hF
  l := fun _ => b.meas.outcome
  meas := zMeasOp b.meas
  sM := b.meas.faults
  isFT_meas := isFTMeas_zMeasOp hZ hX b.meas
  ρ := b.ρ
  Uc := phL (corrS b.meas.outcome ^ 3)
  corr := b.corr.E * FT.transversal1 (fun _ => phOne (corrS b.meas.outcome))
  sC := b.corr.s
  isFT_corr := F.transversal1_isFTGate z hMin steane_distGE
    (fun _ => phOne_unitary (star_corrS_mul b.meas.outcome))
    (transversal1_phOne_mul_encoderMatrix hZ hX (corrS_pow_four b.meas.outcome)) b.corr.hE

theorem SlotBranch.toSlot_logical (b : SlotBranch) :
    (b.toSlot (z := z) (hMin := hMin) hZ hX).logical = slotLogical b.meas.outcome :=
  rfl

/-- The number of faults of a Steane slot branch. -/
def SlotBranch.faults (b : SlotBranch) : ℕ := b.cx.s + b.meas.faults + b.corr.s

theorem SlotBranch.toSlot_faults (b : SlotBranch) :
    (b.toSlot (z := z) (hMin := hMin) hZ hX).faults = b.faults :=
  rfl

/-- The magic states with errors only on the blocks `E` (arbitrary, even entangled, on `E`):
the logical states `T^{⊗ 15} ξ` with `ξ` depending only on the bits of `E`. -/
def localMagic (E : Finset Q15) : Submodule ℂ ((Q15 → L1) → ℂ) :=
  Submodule.span ℂ {v | ∃ ξ : (Q15 → F2) → ℂ,
    (∀ y y' : Q15 → F2, (∀ j ∈ E, y j = y' j) → ξ y = ξ y') ∧
      v = (Clifford.transversalT Q15 *ᵥ ξ) ∘ eQ}

/-- **The logical circuit tolerates two bad magic states**: on magic states with errors on at
most two blocks, the logical circuit of the Steane slots outputs a multiple of `|T⟩`
(`protocol132Kraus_mulVec_of_local` through `distillLogical_mulVec`). -/
theorem localMagic_distillLogical {E : Finset Q15} (hE : E.card ≤ 2) (b : Q15 → F2) :
    ∀ y ∈ localMagic E, ∃ c : ℂ,
      (decL * Matrix.piKron (fun j => slotLogical (b j)) * zipPairs plusL) *ᵥ y = c • magicL := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨ξ, hξ, rfl⟩ := hv
    obtain ⟨c, hc⟩ := protocol132Kraus_mulVec_of_local b hE hξ
    refine ⟨kappa b * c, ?_⟩
    rw [distillLogical_mulVec, hc]
    funext x
    simp [magicL, mul_assoc]
  | zero => exact ⟨0, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨a, ha⟩ := hv
    obtain ⟨c, hc⟩ := hw
    exact ⟨a + c, by rw [Matrix.mulVec_add, ha, hc, add_smul]⟩
  | smul a v _ hv =>
    obtain ⟨c, hc⟩ := hv
    exact ⟨a * c, by rw [Matrix.mulVec_smul, hc, smul_smul]⟩

/-- **Protocol 13.4 for the Steane code, on corrupted encoders.** With the slots `S j` of the
Steane code (outcomes `b j`), a preparation `ΨP` of `|+̄⟩` of the 15-qubit code on the 15 blocks
with output error weights `rP j`, and a gadget `Dop` for the detection and decoding of the
15-qubit code (`decL`) with `sD` faults, the circuit acts on any corrupted encoder `WM (⨂ enc) y`
of the magic blocks as `G enc` after `kappa b •` Protocol 13.2 on the logical magic states `y`
(`protocol132Kraus`), with `G` an error on at most the total number of faults and input errors.
-/
theorem steane_distillOp_mulVec (S : Q15 → SlotBranch) {ΨP : (Q15 → Fin 7 → F2) → ℂ}
    {rP : Q15 → ℕ} (hP : (F.toIdealDecoder z hMin steane_distGE).IsFTBlockPrep plusL ΨP rP)
    {Dop : Matrix (Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ} {sD : ℕ}
    (hD : (F.toIdealDecoder z hMin steane_distGE).IsBlockToOne Dop decL sD)
    {rM : Q15 → ℕ} {WM : Matrix (Q15 → Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ}
    (hWM : WM ∈ blockErrors (fun _ : Fin 7 => F2) rM)
    (hbud : ∑ j, (rP j + rM j + (S j).faults) + sD ≤ 1) (y : (Q15 → F2) → ℂ) :
    ∃ G ∈ siteErrors (fun _ : Fin 7 => F2)
        (∑ j, (rP j + rM j + (S j).cx.s + (S j).corr.s) + sD),
      IdealDecoder.distillOp (fun j => (S j).toSlot (z := z) (hMin := hMin) hZ hX) ΨP Dop *ᵥ
          ((WM * blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15) *ᵥ (y ∘ eQ)) =
        (G * F.encoderMatrix z) *ᵥ
          (kappa (fun j => (S j).meas.outcome) •
            ((protocol132Kraus (fun j => (S j).meas.outcome) *ᵥ y) ∘ e1)) := by
  obtain ⟨G, hG, hGe⟩ := IdealDecoder.distillOp_mul_blockEnc
    (fun j => (S j).toSlot (z := z) (hMin := hMin) hZ hX) hP hD hWM hbud
  refine ⟨G, hG, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hGe, ← Matrix.mulVec_mulVec]
  exact congrArg _ (distillLogical_mulVec _ y)

/-- **Protocol 13.4 for the Steane code is a fault-tolerant preparation of the magic state**
(Gottesman, p. 239). Steps 2–7 with: Knill EC on each of the 15 magic blocks, which are in an
arbitrary state `Ψin` (step 1, not fault-tolerant); a preparation `ΨP` of `|+̄⟩` (step 3); the 15
Steane slots (steps 4–5: transversal `CNOT`, Lemma 13.5 measurement of `Z̄`, transversal
correction, all with arbitrary faults); a gadget `Dop` for steps 6–7. If after step 2 the logical
magic states (every branch of the ideal decoders) have errors on at most two blocks `E`, and the
total number of faults in steps 2–7 (plus the output errors of the preparation) is at most
`t = 1`, the output satisfies PPP and PCP for `|T⟩`. -/
theorem steane_distill_isFTPrep (S : Q15 → SlotBranch) {ΨP : (Q15 → Fin 7 → F2) → ℂ}
    {rP : Q15 → ℕ} (hP : (F.toIdealDecoder z hMin steane_distGE).IsFTBlockPrep plusL ΨP rP)
    {Dop : Matrix (Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ} {sD : ℕ}
    (hD : (F.toIdealDecoder z hMin steane_distGE).IsBlockToOne Dop decL sD)
    (ec : Q15 → KnillBranch) (Ψin : (Q15 → Fin 7 → F2) → ℂ) {E : Finset Q15}
    (hE : E.card ≤ 2)
    (hV : ∀ k, ((F.toIdealDecoder z hMin steane_distGE).blockDec Q15).op k *ᵥ
      (Matrix.piKron (fun j => (ec j).op) *ᵥ Ψin) ∈ localMagic E)
    (hbud : ∑ j, (rP j + (ec j).Φ.card + (S j).faults) + sD ≤ 1) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL
      (IdealDecoder.distillOp (fun j => (S j).toSlot (z := z) (hMin := hMin) hZ hX) ΨP Dop *ᵥ
        (Matrix.piKron (fun j => (ec j).op) *ᵥ Ψin))
      (∑ j, (rP j + (ec j).Φ.card + (S j).cx.s + (S j).corr.s) + sD) :=
  IdealDecoder.distillOp_isFTPrep (fun j => (S j).toSlot (z := z) (hMin := hMin) hZ hX) hP
    hD
    (fun j => (ec j).isFTEC) Ψin hV (localMagic_distillLogical hE _) hbud

open Classical in
/-- **Phase errors on the magic states** (eqs. (13.23)–(13.26) through the encoded circuit): if
the logical magic states are `Z^e |T⟩^{⊗ 15}`, the output of a branch of the encoded protocol
with at most one fault is `0` (rejected) when `e` has a nonzero `X`-syndrome of the 15-qubit
code, and otherwise a corrupted encoding of `Z^{e · 1} |T⟩`: a logical error survives only if
`e ∈ C_X⊥ \ C_Z`, which needs at least three bad magic states. -/
theorem steane_distillOp_ofZ (S : Q15 → SlotBranch) {ΨP : (Q15 → Fin 7 → F2) → ℂ}
    {rP : Q15 → ℕ} (hP : (F.toIdealDecoder z hMin steane_distGE).IsFTBlockPrep plusL ΨP rP)
    {Dop : Matrix (Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ} {sD : ℕ}
    (hD : (F.toIdealDecoder z hMin steane_distGE).IsBlockToOne Dop decL sD)
    {rM : Q15 → ℕ} {WM : Matrix (Q15 → Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ}
    (hWM : WM ∈ blockErrors (fun _ : Fin 7 => F2) rM)
    (hbud : ∑ j, (rP j + rM j + (S j).faults) + sD ≤ 1) (e : Q15 → F2) :
    ∃ G ∈ siteErrors (fun _ : Fin 7 => F2)
        (∑ j, (rP j + rM j + (S j).cx.s + (S j).corr.s) + sD), ∃ c : ℂ,
      IdealDecoder.distillOp (fun j => (S j).toSlot (z := z) (hMin := hMin) hZ hX) ΨP Dop *ᵥ
          ((WM * blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15) *ᵥ
            ((Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15)) ∘ eQ)) =
        (G * F.encoderMatrix z) *ᵥ
          (if e ∈ QRM15.C_X.dual then c • ((MagicTwirl.xzMat 0 (e ⬝ᵥ 1) *ᵥ magicStateT) ∘ e1)
            else 0) := by
  classical
  obtain ⟨G, hG, hGe⟩ := steane_distillOp_mulVec hZ hX S hP hD hWM hbud
    (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15))
  refine ⟨G, hG, kappa (fun j => (S j).meas.outcome) *
    ((-1 : ℂ) ^ (e ⬝ᵥ fun j => (S j).meas.outcome).val * telNorm Q15), ?_⟩
  rw [hGe, protocol132Kraus_mulVec_ofZ]
  refine congrArg _ ?_
  split_ifs
  · funext x
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, mul_assoc]
  · funext x
    simp

/-- **Protocol 13.4 for the Steane code on encoded noisy magic states**: the magic blocks are a
corrupted encoder `WM (⨂ enc) y` (errors of weight `rM j` on block `j`) of logical magic states
`y` with errors on at most two blocks `E`; then step 2 (Knill EC on every block) and steps 3–7
give a fault-tolerant preparation of `|T⟩` when the total number of faults and input errors
is at most `1`. The hypothesis on the ideal decoders of `steane_distill_isFTPrep` is discharged by
`blockDec_piKron_ec_mem`. -/
theorem steane_distill_isFTPrep_of_enc (S : Q15 → SlotBranch) {ΨP : (Q15 → Fin 7 → F2) → ℂ}
    {rP : Q15 → ℕ} (hP : (F.toIdealDecoder z hMin steane_distGE).IsFTBlockPrep plusL ΨP rP)
    {Dop : Matrix (Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ} {sD : ℕ}
    (hD : (F.toIdealDecoder z hMin steane_distGE).IsBlockToOne Dop decL sD)
    (ec : Q15 → KnillBranch) {rM : Q15 → ℕ}
    {WM : Matrix (Q15 → Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ}
    (hWM : WM ∈ blockErrors (fun _ : Fin 7 => F2) rM) (hrM : ∀ j, rM j + (ec j).Φ.card ≤ 1)
    {E : Finset Q15} (hE : E.card ≤ 2) {y : (Q15 → L1) → ℂ} (hy : y ∈ localMagic E)
    (hbud : ∑ j, (rP j + (ec j).Φ.card + (S j).faults) + sD ≤ 1) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL
      (IdealDecoder.distillOp (fun j => (S j).toSlot (z := z) (hMin := hMin) hZ hX) ΨP Dop *ᵥ
        (Matrix.piKron (fun j => (ec j).op) *ᵥ
          ((WM * blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15) *ᵥ y)))
      (∑ j, (rP j + (ec j).Φ.card + (S j).cx.s + (S j).corr.s) + sD) :=
  steane_distill_isFTPrep hZ hX S hP hD ec _ hE
    (fun k => IdealDecoder.blockDec_piKron_ec_mem _ (fun j => (ec j).isFTEC) hrM hWM hy k) hbud

/-- The perfect magic states lie in `localMagic E` for every `E`. -/
theorem magic_mem_localMagic (E : Finset Q15) :
    (Clifford.transversalT Q15 *ᵥ plusState Q15) ∘ eQ ∈ localMagic E :=
  Submodule.subset_span ⟨plusState Q15, fun _ _ _ => rfl, rfl⟩

/-- **The hypotheses of the Steane theorems are satisfiable**: frames with the transversal
logical operators exist; every slot has a branch (the fault-free one); the ideal preparation of
`|+̄⟩` on the 15 blocks and the ideal detection-and-decoding gadget satisfy the hypotheses of the
stages 3 and 6–7 with no faults; and the encoded perfect magic states satisfy the input
hypothesis, with any Knill EC branch. -/
theorem steane_distill_hypotheses :
    ∃ F : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank),
      ∃ z : F.toLogicalFrame.ZeroState, ∃ hMin : F.IsMinWeight,
        F.zbar 0 = Steane713.logicalZ ∧ F.xbar 0 = Steane713.logicalX ∧ Nonempty SlotBranch ∧
        Nonempty KnillBranch ∧
        (F.toIdealDecoder z hMin steane_distGE).IsFTBlockPrep plusL
          (blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15 *ᵥ plusL) (fun _ => 0) ∧
        (F.toIdealDecoder z hMin steane_distGE).IsBlockToOne
          (F.encoderMatrix z * decL *
            (blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15)ᴴ) decL 0 ∧
        ∀ ec : Q15 → KnillBranch, (∀ j, (ec j).Φ.card ≤ 1) → ∀ k,
          ((F.toIdealDecoder z hMin steane_distGE).blockDec Q15).op k *ᵥ
            (Matrix.piKron (fun j => (ec j).op) *ᵥ
              (blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15 *ᵥ
                ((Clifford.transversalT Q15 *ᵥ plusState Q15) ∘ eQ))) ∈ localMagic ∅ := by
  obtain ⟨F, hZ, hX, hMin⟩ := exists_frame_transversal
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  obtain ⟨-, ⟨mb⟩, ⟨kb⟩, -, ⟨cb⟩, ⟨eb⟩⟩ := nonempty_branches (F := F) (z := z)
  refine ⟨F, z, hMin, hZ, hX, ⟨⟨cb, mb, 0, eb⟩⟩, ⟨kb⟩,
    IdealDecoder.isFTBlockPrep_ideal _ _, IdealDecoder.isBlockToOne_ideal _ _,
    fun ec hec k => ?_⟩
  have h1 : (1 : Matrix (Q15 → Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ) ∈
      blockErrors (fun _ : Fin 7 => F2) (fun _ : Q15 => 0) := by
    have := piKron_mem_blockErrors (X := fun _ : Fin 7 => F2) (r := fun _ : Q15 => 0)
      (E := fun _ => 1) fun _ => one_mem_siteErrors 0
    rwa [Matrix.piKron_one] at this
  have h := IdealDecoder.blockDec_piKron_ec_mem (F.toIdealDecoder z hMin steane_distGE)
    (fun j => (ec j).isFTEC) (r := fun _ => 0) (fun j => by simpa using hec j) h1
    (magic_mem_localMagic ∅) k
  rwa [Matrix.one_mul] at h

end Steane

end DistillGadget
