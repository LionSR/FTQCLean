/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.DistillationStepsSteane

/-!
# Protocol 13.4 for every code with fault-tolerant Clifford gadgets, and every `t`

Gottesman, Protocol 13.4 (p. 239) and the claims printed after it. The protocol distils a magic
state encoded in a code `Q` with the 15-qubit code, and every step after the first is built from
fault-tolerant gadgets of `Q`. This file states the protocol for the class of codes the book
means: `Q` is an arbitrary code with an ideal decoder `D` correcting `t` errors and one logical
qubit, and a round is assembled from Kraus branches of gadgets of `Q` that satisfy the properties
of Chapter 10. The gadgets used are exactly

* error correction (step 2 and before the last gadget);
* preparation of the logical `|0⟩`, the logical Hadamard, and the networks of logical `CNOT`s
  between the 15 blocks that encode and unencode the 15-qubit code (steps 3 and 6–7);
* the logical `CNOT` between two blocks, the measurement of the logical `Z`, and the correction
  by a power of the logical phase gate (steps 4–5).

## Results

* `IsFTBlockGate.piKron_mul`: a gate on several blocks followed by a gate on every block.
* `PlusPrep`, `PlusPrep.isFTBlockPrep`: step 3 from its gadgets.
* `Decode`, `Decode.isBlockToOneLocal`: steps 6–7 from their gadgets, for every outcome of the
  measurements.
* `decodeLogical_mulVec_eq_zero`: the outcomes of the `Z`-type generators of the 15-qubit code are
  trivial with certainty; a round that keeps them loses nothing and needs no correction.
* `Round`, `Round.isFTPrep`, `Round.isFTPrep_of_total`: one round is a fault-tolerant preparation
  of the encoded magic state when at most two of its input magic states are bad, with per-block
  budgets or with the budget of the book (at most `t` faults in steps 2–7).
* `Round.isFTPrep_blockVec`: the inputs of a round as fault-tolerant preparations.
-/

open Finset Matrix

namespace Distill134

open QCode DistillGadget Distillation DistillSteps DistillationHilbert MagicTwirl GateTeleportation

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ}

/-! ### A gate on several blocks followed by a gate on every block -/

section Compose

variable {J : Type} [Fintype J] [DecidableEq J] {L : Type} [Fintype L] [DecidableEq L]
  {D : QCode.IdealDecoder C t L}

/-- **GPP and GCP on the blocks from the corrupted encoders**: if for every error `E` acting on
at most `r a` sites of each block `a`, with `∑ a, r a + s ≤ t`, the operator `op E (⨂ enc)` is a
corrupted encoder `W (⨂ enc) U` with `W` on at most `∑ a, r a + s` sites of every block, then
`op` is a gate branch on the blocks for `U` with `s` faults. -/
theorem isFTBlockGate_of_forall_mul_blockEnc [Nonempty L] {U : Matrix (J → L) (J → L) ℂ}
    {op : Matrix (J → ∀ i, X i) (J → ∀ i, X i) ℂ} {s : ℕ}
    (h : ∀ r : J → ℕ, ∑ a, r a + s ≤ t → ∀ E ∈ blockErrors X r,
      ∃ W ∈ blockErrors X (fun _ : J => ∑ a, r a + s),
        op * E * blockEnc D.enc J = W * blockEnc D.enc J * U) :
    D.IsFTBlockGate U op s := by
  have hle : ∀ r : J → ℕ, ∑ a, r a + s ≤ t → ∀ a, r a ≤ t := fun r hr a =>
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) (by omega)
  refine ⟨fun r hr Ψ hΨ => ?_, fun r hr => D.blockDecodeCorrect_of_forall (hle r hr)
    fun E hE k => ?_⟩
  · rw [blockFilterSpace_eq_errorRange D.enc] at hΨ ⊢
    induction hΨ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨E, hE, x, rfl⟩ := hφ
      obtain ⟨W, hW, hWE⟩ := h r hr E hE
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWE, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      exact mulVec_mem_errorRange hW _
    | zero => simp
    | add v₁ v₂ _ _ h₁ h₂ =>
      rw [Matrix.mulVec_add]
      exact add_mem h₁ h₂
    | smul a v _ hv =>
      rw [Matrix.mulVec_smul]
      exact Submodule.smul_mem _ a hv
  · obtain ⟨W, hW, hWE⟩ := h r hr E hE
    obtain ⟨a, ha⟩ := D.blockDec_exists_scalar (fun _ => hr) hW k
    refine ⟨a, ?_⟩
    have h1 : (D.blockDec J).op k * (op * E * blockEnc D.enc J) = a • U := by
      rw [hWE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.smul_mul, Matrix.one_mul]
    simpa only [Matrix.mul_assoc] using h1

/-- **A fault-tolerant gate on the blocks followed by a fault-tolerant gate on every block** is a
fault-tolerant gate on the blocks, with the faults added (Definitions 10.12 and 10.14 on several
blocks). -/
theorem IsFTBlockGate.piKron_mul [Nonempty L] {U : Matrix (J → L) (J → L) ℂ}
    {G : Matrix (J → ∀ i, X i) (J → ∀ i, X i) ℂ} {s : ℕ} (hG : D.IsFTBlockGate U G s)
    {V : J → Matrix L L ℂ} {g : J → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sg : J → ℕ}
    (hg : ∀ a, D.IsFTGate (V a) (g a) (sg a)) :
    D.IsFTBlockGate (Matrix.piKron V * U) (Matrix.piKron g * G) (s + ∑ a, sg a) := by
  refine isFTBlockGate_of_forall_mul_blockEnc fun r hr E hE => ?_
  obtain ⟨W, hW, hWE⟩ := hG.exists_mul_blockEnc D (w := r) (by omega) hE
  have hsg : ∀ a, (∑ b, r b + s) + sg a ≤ t := fun a => by
    have := Finset.single_le_sum (f := sg) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  have key : ∀ W ∈ blockErrors X (fun _ : J => ∑ b, r b + s),
      ∃ W' ∈ blockErrors X (fun _ : J => ∑ b, r b + (s + ∑ a, sg a)),
        Matrix.piKron g * W * blockEnc D.enc J = W' * blockEnc D.enc J * Matrix.piKron V := by
    intro W hW
    induction hW using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨F, hF, rfl⟩ := hM
      choose F' hF' hF'e using fun a => (hg a).exists_mul_enc D (hsg a) (hF a)
      refine ⟨Matrix.piKron F', piKron_mem_blockErrors fun a =>
        siteErrors_mono ?_ (hF' a), ?_⟩
      · have := Finset.single_le_sum (f := sg) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        omega
      · simp only [blockEnc, Matrix.piKron_mul, hF'e]
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add W₁ W₂ _ _ h₁ h₂ =>
      obtain ⟨W₁', hW₁', e₁⟩ := h₁
      obtain ⟨W₂', hW₂', e₂⟩ := h₂
      exact ⟨W₁' + W₂', add_mem hW₁' hW₂', by
        simp only [Matrix.mul_add, Matrix.add_mul, e₁, e₂]⟩
    | smul c W _ hW =>
      obtain ⟨W', hW', e⟩ := hW
      exact ⟨c • W', Submodule.smul_mem _ c hW', by
        simp only [Matrix.mul_smul, Matrix.smul_mul, e]⟩
  obtain ⟨W', hW', e⟩ := key W hW
  refine ⟨W', by simpa only [add_assoc] using hW', ?_⟩
  rw [Matrix.mul_assoc (Matrix.piKron g), Matrix.mul_assoc (Matrix.piKron g), hWE,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.mul_assoc]

end Compose

variable (D : QCode.IdealDecoder C t L1)

/-! ### Step 3: the logical `|+⟩` of the 15-qubit code on 15 blocks -/

/-- **The gadgets of step 3**: a preparation of the logical `|0⟩` on every block, a logical
Hadamard on the blocks of the information set (the identity gate elsewhere), and the encoding
network of logical `CNOT`s. -/
structure PlusPrep where
  /-- The prepared blocks. -/
  zero : Q15 → (∀ i, X i) → ℂ
  /-- The faults of the preparations. -/
  sZero : Q15 → ℕ
  isFT_zero : ∀ a, D.IsFTPrep (Pi.single 0 1) (zero a) (sZero a)
  /-- The Hadamard branches. -/
  had : Q15 → Matrix (∀ i, X i) (∀ i, X i) ℂ
  /-- Their faults. -/
  sHad : Q15 → ℕ
  isFT_had : ∀ a, D.IsFTGate (if a ∈ infoSet then CliffordCat.hBar else 1) (had a) (sHad a)
  /-- The branch of the encoding network. -/
  net : Matrix (Q15 → ∀ i, X i) (Q15 → ∀ i, X i) ℂ
  /-- Its faults. -/
  sNet : ℕ
  isFT_net : D.IsFTBlockGate (permMat Amat L1) net sNet

variable {D}

/-- The state prepared by step 3. -/
noncomputable def PlusPrep.state (P : PlusPrep D) : (Q15 → ∀ i, X i) → ℂ :=
  P.net *ᵥ blockVec fun a => P.had a *ᵥ P.zero a

/-- The faults of step 3. -/
def PlusPrep.faults (P : PlusPrep D) : ℕ := ∑ a, (P.sZero a + P.sHad a) + P.sNet

/-- The logical state of step 3 before the network. -/
theorem hadOnL_mulVec_blockVec (S : Finset Q15) :
    hadOnL S *ᵥ blockVec (fun _ => (Pi.single 0 1 : L1 → ℂ)) =
      blockVec fun a => (if a ∈ S then CliffordCat.hBar else 1) *ᵥ (Pi.single 0 1 : L1 → ℂ) := by
  rw [hadOnL, QCode.piKron_mulVec_blockVec]

/-- **Step 3 is a fault-tolerant preparation** of the logical `|+⟩` of the 15-qubit code encoded
in the 15 blocks: every block carries errors of weight at most the faults of the step. -/
theorem PlusPrep.isFTBlockPrep (P : PlusPrep D) :
    D.IsFTBlockPrep plusL P.state fun _ => P.faults := by
  have : Nonempty Q15 := ⟨pAll⟩
  have h := P.isFT_net.isFTBlockPrep_blockVec D
    (fun a => (P.isFT_had a).isFTPrep_mulVec D (P.isFT_zero a))
  rwa [← hadOnL_mulVec_blockVec, Matrix.mulVec_mulVec, uPrep_mulVec] at h

/-! ### Steps 6–7: measuring the generators and decoding the 15-qubit code -/

variable (D)

/-- **The gadgets of steps 6–7**: error correction on every block, the unencoding network, a
logical Hadamard on the four blocks that carry the `X`-type generators, and the measurement of
the logical `Z` of the 14 blocks other than the output block, with outcomes `out`. -/
structure Decode (O : Type) where
  /-- The EC branches. -/
  ec : Q15 → Matrix (∀ i, X i) (∀ i, X i) ℂ
  /-- Their faults. -/
  sEC : Q15 → ℕ
  isFT_ec : ∀ a, D.IsFTEC (ec a) (sEC a)
  /-- The branch of the unencoding network. -/
  net : Matrix (Q15 → ∀ i, X i) (Q15 → ∀ i, X i) ℂ
  /-- Its faults. -/
  sNet : ℕ
  isFT_net : D.IsFTBlockGate (permMat Dmat L1) net sNet
  /-- The Hadamard branches. -/
  had : Q15 → Matrix (∀ i, X i) (∀ i, X i) ℂ
  /-- Their faults. -/
  sHad : Q15 → ℕ
  isFT_had : ∀ a, D.IsFTGate (if a ∈ hSet then CliffordCat.hBar else 1) (had a) (sHad a)
  /-- The measured logical outcomes. -/
  out : Q15 → L1
  /-- The measurement branches. -/
  meas : Q15 → Matrix O (∀ i, X i) ℂ
  /-- Their faults. -/
  sMeas : Q15 → ℕ
  isFT_meas : ∀ a, a ≠ pAll → D.IsFTMeas (Matrix.single (out a) (out a) 1) (meas a) (sMeas a)
  /-- The kept rows of the residuals of the measurements. -/
  ρ : Q15 → O

variable {D}

/-- The Kraus operator of steps 6–7, from the 15 blocks to the output block. -/
noncomputable def Decode.op {O : Type} (Dc : Decode D O) :
    Matrix (∀ i, X i) (Q15 → ∀ i, X i) ℂ :=
  contractExcept pAll (fun a => Dc.meas a (Dc.ρ a)) * (Matrix.piKron Dc.had * Dc.net) *
    Matrix.piKron Dc.ec

/-- The faults of steps 6–7 after the error correction. -/
def Decode.faults {O : Type} (Dc : Decode D O) : ℕ :=
  Dc.sNet + ∑ a, Dc.sHad a + ∑ a ∈ univ.erase pAll, Dc.sMeas a

/-- **The logical map of steps 6–7 with the outcomes `out`**: the unencoding network, Hadamards on
the four blocks of the `X`-type generators, and the outcomes `out` on the 14 measured blocks. -/
noncomputable def decodeLogical (out : Q15 → L1) : Matrix L1 (Q15 → L1) ℂ :=
  contractExcept pAll (fun a => (Pi.single (out a) 1 : L1 → ℂ)) * (hadOnL hSet * permMat Dmat L1)

/-- With trivial outcomes the logical map of steps 6–7 is the projection onto the 15-qubit code
followed by decoding. -/
theorem decodeLogical_of_eq_zero {out : Q15 → L1} (h : ∀ a, a ≠ pAll → out a = 0) :
    decodeLogical out = decL := by
  rw [decodeLogical, ← mDec_eq_decL]
  refine congrArg (· * _) ?_
  exact contractExcept_congr pAll fun a ha => by rw [h a ha]

/-- **Steps 6–7 are a gadget from the 15 blocks to the output block** with per-block input
errors, for every outcome of the measurements. -/
theorem Decode.isBlockToOneLocal {O : Type} (Dc : Decode D O) :
    D.IsBlockToOneLocal Dc.op (decodeLogical Dc.out) Dc.sEC Dc.faults := by
  have hG := IsFTBlockGate.piKron_mul Dc.isFT_net Dc.isFT_had
  unfold Decode.op decodeLogical Decode.faults hadOnL
  exact (D.isBlockToOne_contract_gate pAll hG Dc.isFT_meas Dc.ρ).isBlockToOneLocal_ec D
    Dc.isFT_ec

/-! ### The `Z`-type generators never fire -/

/-- **The outcomes of the `Z`-type generators are trivial with certainty**: whatever the magic
states are, the logical state before step 6 is supported on the words of the punctured
Reed–Muller code, so a branch of steps 6–7 with a nontrivial outcome on one of the ten blocks
outside the information set vanishes. -/
theorem decodeLogical_mulVec_eq_zero (b : Q15 → F2) {out : Q15 → L1}
    (hout : ∃ a, a ∉ infoSet ∧ out a ≠ 0) (y : (Q15 → L1) → ℂ) :
    (decodeLogical out * Matrix.piKron (fun j => slotLogical (b j)) * zipPairs plusL) *ᵥ y =
      0 := by
  obtain ⟨a0, ha0, hout0⟩ := hout
  have ha0p : a0 ≠ pAll := fun h => ha0 (h ▸ pAll_mem_infoSet)
  have ha0h : a0 ∉ hSet := fun h => ha0 (Finset.mem_insert_of_mem h)
  have hφ : ∀ σ, (¬ ∃ c a, eQ σ = rmWord c a) →
      ((Matrix.piKron (fun j => slotLogical (b j)) * zipPairs plusL) *ᵥ y) σ = 0 := by
    intro σ hσ
    have hy : y = (y ∘ eQ.symm) ∘ eQ := by
      funext z
      simp
    have h0 : (QRM15.encoder *ᵥ ketPlus) (eQ σ) = 0 := by
      rw [QRM15.encoder_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, logicalKet_apply]
      rw [ite_eq_right fun ⟨a, ha⟩ => hσ ⟨0, a, ha⟩, ite_eq_right fun ⟨a, ha⟩ => hσ ⟨1, a, ha⟩]
      ring
    rw [hy, pairLogical_mulVec, Pi.smul_apply, Function.comp_apply, rest_mulVec]
    simp [h0]
  have hdec : ∀ x σ, (∃ c a, eQ σ = rmWord c a) → decodeLogical out x σ = 0 := by
    rintro x σ ⟨c, a, hv⟩
    have hρ : blkLin Dmat σ a0 = 0 := by
      rw [l1_ext]
      change eQ (blkLin Dmat σ) a0 = 0
      rw [blkLin_Dmat_eQ, qC_eq_off _ ha0p, (qA_eq_zero_off_iff _).2 ⟨c, a, hv⟩ a0 ha0]
    rw [decodeLogical, ← Matrix.mul_assoc, mul_permMat_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [contractExcept_apply, hadOnL, Matrix.piKron_apply]
    by_cases hτ : τ a0 = out a0
    · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a0)
        (by simp [ha0h, hτ, hρ, hout0]))
    · exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ a0)
        (by simp [ha0p, hτ])) _
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  set φ := (Matrix.piKron (fun j => slotLogical (b j)) * zipPairs plusL) *ᵥ y
  funext x
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases h : ∃ c a, eQ σ = rmWord c a
  · rw [hdec x σ h, zero_mul]
  · rw [hφ σ h, mul_zero]

/-- **The logical circuit tolerates two bad magic states, keeping the `Z`-type outcomes**: when the
outcomes of the four `X`-type generators are trivial, the logical circuit maps magic states with
errors on at most two blocks to a multiple of `|T⟩`, for every outcome of the `Z`-type
generators. -/
theorem perfectOff_decodeLogical {E : Finset Q15} (hE : E.card ≤ 2) (b : Q15 → F2)
    {out : Q15 → L1} (hout : ∀ a ∈ hSet, out a = 0) :
    ∀ y ∈ perfectOff magicL E, ∃ c : ℂ,
      (decodeLogical out * Matrix.piKron (fun j => slotLogical (b j)) * zipPairs plusL) *ᵥ y =
        c • magicL := by
  intro y hy
  by_cases h : ∃ a, a ∉ infoSet ∧ out a ≠ 0
  · exact ⟨0, by rw [decodeLogical_mulVec_eq_zero b h y, zero_smul]⟩
  · push Not at h
    have h0 : ∀ a, a ≠ pAll → out a = 0 := fun a ha => by
      by_cases hi : a ∈ infoSet
      · exact hout a (mem_infoSet_of_ne hi ha)
      · exact h a hi
    rw [decodeLogical_of_eq_zero h0]
    exact perfectOff_distillLogical hE b y hy

/-! ### One round -/

variable (D)

/-- **A Kraus branch of one round of Protocol 13.4** (steps 2–7) for a code with an ideal decoder
`D`: the gadgets of step 3, error correction on the 15 magic states (step 2), the 15 teleportation
slots (steps 4–5: two-block gate, measurement of the logical `Z` of the magic block with outcome
`b j`, phase correction), and the gadgets of steps 6–7. -/
structure Round (O : Type) where
  /-- Step 3. -/
  prep : PlusPrep D
  /-- The EC branches of step 2. -/
  ec : Q15 → Matrix (∀ i, X i) (∀ i, X i) ℂ
  /-- Their faults. -/
  sEC : Q15 → ℕ
  isFT_ec : ∀ j, D.IsFTEC (ec j) (sEC j)
  /-- The slots of steps 4–5. -/
  slot : Q15 → D.TeleSlot O
  /-- The outcomes of the slots. -/
  b : Q15 → F2
  slot_logical : ∀ j, (slot j).logical = slotLogical (b j)
  /-- Steps 6–7. -/
  dec : Decode D O

variable {D}

/-- The Kraus operator of a round, from the 15 magic blocks to the output block. -/
noncomputable def Round.op {O : Type} (R : Round D O) : Matrix (∀ i, X i) (Q15 → ∀ i, X i) ℂ :=
  QCode.IdealDecoder.distillOp R.slot R.prep.state R.dec.op * Matrix.piKron R.ec

/-- The faults that can reach block `j` before the error correction of steps 6–7. -/
def Round.blockFaults {O : Type} (R : Round D O) (j : Q15) : ℕ :=
  R.prep.faults + R.sEC j + (R.slot j).faults + R.dec.sEC j

/-- The faults of steps 6–7: the weight of the error of the output. -/
def Round.outFaults {O : Type} (R : Round D O) : ℕ := ∑ j, R.dec.sEC j + R.dec.faults

/-- All the faults of steps 2–7. -/
def Round.totalFaults {O : Type} (R : Round D O) : ℕ :=
  R.prep.faults + ∑ j, (R.sEC j + (R.slot j).faults + R.dec.sEC j) + R.dec.faults

/-- A round is accepted when the outcomes of the four `X`-type generators are trivial. The
outcomes of the `Z`-type generators are kept whatever they are. -/
def Round.Accepted {O : Type} (R : Round D O) : Prop := ∀ a ∈ hSet, R.dec.out a = 0

/-- **Protocol 13.4, one round, for every code with fault-tolerant Clifford gadgets and every
`t`** (per-block budgets). If after step 2 the decoded magic states are good outside a set `E` of
at most two blocks, the round is accepted, the faults that reach each block are at most `t` and the
faults of steps 6–7 are at most `t`, then the output satisfies the Preparation Propagation and
Correctness Properties for `|T⟩`, with an error of weight at most the faults of steps 6–7. -/
theorem Round.isFTPrep {O : Type} (R : Round D O) (Ψin : (Q15 → ∀ i, X i) → ℂ)
    {E : Finset Q15} (hE : E.card ≤ 2)
    (hV : ∀ k, (D.blockDec Q15).op k *ᵥ (Matrix.piKron R.ec *ᵥ Ψin) ∈ perfectOff magicL E)
    (hacc : R.Accepted) (hblk : ∀ j, R.blockFaults j ≤ t) (hout : R.outFaults ≤ t) :
    D.IsFTPrep magicL (R.op *ᵥ Ψin) R.outFaults := by
  have hm : ∀ y ∈ perfectOff magicL E, ∃ c : ℂ, QCode.IdealDecoder.distillLogical R.slot plusL
      (decodeLogical R.dec.out) *ᵥ y = c • magicL := by
    have h := perfectOff_decodeLogical hE R.b hacc
    rwa [show (fun j => slotLogical (R.b j)) = fun j => (R.slot j).logical from
      funext fun j => (R.slot_logical j).symm] at h
  have h := QCode.IdealDecoder.distillOp_isFTPrep_local R.slot R.prep.isFTBlockPrep
    R.dec.isBlockToOneLocal R.isFT_ec Ψin hV hm (fun j => hblk j) hout
  rwa [Round.op, ← Matrix.mulVec_mulVec]

/-- **The budget of the book**: at most `t` faults anywhere in steps 2–7 (one fault, or two if
the code corrects two errors), and at most two bad magic states from step 1. -/
theorem Round.isFTPrep_of_total {O : Type} (R : Round D O) (Ψin : (Q15 → ∀ i, X i) → ℂ)
    {E : Finset Q15} (hE : E.card ≤ 2)
    (hV : ∀ k, (D.blockDec Q15).op k *ᵥ (Matrix.piKron R.ec *ᵥ Ψin) ∈ perfectOff magicL E)
    (hacc : R.Accepted) (htot : R.totalFaults ≤ t) :
    D.IsFTPrep magicL (R.op *ᵥ Ψin) R.outFaults := by
  have hj : ∀ j, R.sEC j + (R.slot j).faults + R.dec.sEC j ≤
      ∑ j, (R.sEC j + (R.slot j).faults + R.dec.sEC j) := fun j =>
    Finset.single_le_sum (f := fun j => R.sEC j + (R.slot j).faults + R.dec.sEC j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hs : ∑ j, R.dec.sEC j ≤ ∑ j, (R.sEC j + (R.slot j).faults + R.dec.sEC j) :=
    Finset.sum_le_sum fun j _ => Nat.le_add_left _ _
  unfold Round.totalFaults at htot
  refine R.isFTPrep Ψin hE hV hacc (fun j => ?_) ?_
  · have := hj j
    unfold Round.blockFaults
    omega
  · unfold Round.outFaults
    omega

/-- **A round with a nontrivial outcome of a `Z`-type generator has no output**: within the
budgets, the branch vanishes on every input, so the `Z`-type generators need not be compared with
anything. -/
theorem Round.op_mulVec_eq_zero {O : Type} (R : Round D O) (Ψin : (Q15 → ∀ i, X i) → ℂ)
    (hz : ∃ a, a ∉ infoSet ∧ R.dec.out a ≠ 0) (hblk : ∀ j, R.blockFaults j ≤ t)
    (hout : R.outFaults ≤ t) : R.op *ᵥ Ψin = 0 := by
  have hm : ∀ y ∈ (⊤ : Submodule ℂ ((Q15 → L1) → ℂ)), ∃ c : ℂ,
      QCode.IdealDecoder.distillLogical R.slot plusL (decodeLogical R.dec.out) *ᵥ y =
        c • (0 : L1 → ℂ) := by
    intro y _
    refine ⟨0, ?_⟩
    have h := decodeLogical_mulVec_eq_zero R.b hz y
    rw [show (fun j => slotLogical (R.b j)) = fun j => (R.slot j).logical from
      funext fun j => (R.slot_logical j).symm] at h
    rw [smul_zero]
    exact h
  have h := QCode.IdealDecoder.distillOp_isFTPrep_local R.slot R.prep.isFTBlockPrep
    R.dec.isBlockToOneLocal R.isFT_ec Ψin (fun _ => Submodule.mem_top) hm (fun j => hblk j) hout
  obtain ⟨G, _, hG⟩ := h.exists_eq D hout
  rw [Round.op, ← Matrix.mulVec_mulVec, hG, Matrix.mulVec_zero]

/-! ### The inputs of a round -/

/-- **The magic states after step 2**: if every block outside `E` is a fault-tolerant preparation
of `|T⟩` whose error together with the faults of its error correction has weight at most `t`, and
the blocks of `E` are arbitrary, the ideal decoding after step 2 lies in `perfectOff magicL E`. -/
theorem blockDec_mem_perfectOff {ψ : Q15 → (∀ i, X i) → ℂ} {E : Finset Q15} {r : Q15 → ℕ}
    (hψ : ∀ j, j ∉ E → D.IsFTPrep magicL (ψ j) (r j))
    {ec : Q15 → Matrix (∀ i, X i) (∀ i, X i) ℂ} {e : Q15 → ℕ} (hec : ∀ j, D.IsFTEC (ec j) (e j))
    (hr : ∀ j, j ∉ E → r j + e j ≤ t) (k : Q15 → D.dec.Index) :
    (D.blockDec Q15).op k *ᵥ (Matrix.piKron ec *ᵥ blockVec ψ) ∈ perfectOff magicL E := by
  rw [QCode.piKron_mulVec_blockVec, QCode.IdealDecoder.blockDec_op, QCode.piKron_mulVec_blockVec]
  refine blockVec_mem_perfectOff fun j hj => ?_
  have hrj := hr j hj
  obtain ⟨G, hG, hψG⟩ := (hψ j hj).exists_eq D (by omega)
  obtain ⟨G', hG', hG'e⟩ := D.exists_ec_mul_enc (hec j) hG hrj
  obtain ⟨a, ha⟩ := D.exists_scalar_of_le (by omega) hG' (k j)
  refine ⟨a, ?_⟩
  rw [Matrix.mul_assoc] at hG'e
  rw [hψG, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hG'e,
    ← Matrix.mul_assoc, ha, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **One round on blocks prepared separately**: the inputs outside a set `E` of at most two
blocks are fault-tolerant preparations of `|T⟩` (for instance outputs of earlier rounds), the
blocks of `E` are arbitrary states. -/
theorem Round.isFTPrep_blockVec {O : Type} (R : Round D O) {ψ : Q15 → (∀ i, X i) → ℂ}
    {E : Finset Q15} (hE : E.card ≤ 2) {r : Q15 → ℕ}
    (hψ : ∀ j, j ∉ E → D.IsFTPrep magicL (ψ j) (r j)) (hr : ∀ j, j ∉ E → r j + R.sEC j ≤ t)
    (hacc : R.Accepted) (hblk : ∀ j, R.blockFaults j ≤ t) (hout : R.outFaults ≤ t) :
    D.IsFTPrep magicL (R.op *ᵥ blockVec ψ) R.outFaults :=
  R.isFTPrep _ hE (blockDec_mem_perfectOff hψ R.isFT_ec hr) hacc hblk hout

end Distill134
