/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.MultiBlock
import FTQCLean.FT.HilbertKnillCircuit

/-!
# Definition 10.5: a fault-tolerant protocol for an arbitrary code, in Hilbert space

Gottesman's Definition 10.5: a fault-tolerant protocol consists of a QECC together with gadgets
for state preparation, measurement, a universal set of gates, storage and error correction, all
satisfying fault-tolerance criteria such as those of Section 10.2; when gadgets use different
codes the protocol also contains a code-switching gadget. The library's protocols
(`PauliFrame.FTProtocol`, `PauliFrame.MBProtocol`) are Pauli-frame objects for stabilizer codes.
This file defines the protocol for an arbitrary code with Hilbert-space gadgets: every gadget is
a family of Kraus branches (`BranchGadget`, `MeasBranchGadget`), each satisfying the general
properties of `FTQCLean.FT.GeneralCode.Gadgets` and `FTQCLean.FT.GeneralCode.MultiBlock`, and the
code switch is an optional field.

## Main definitions

* `QCode.BranchGadget`, `QCode.MeasBranchGadget`: noisy gadgets as families of Kraus branches.
* `QCode.IdealDecoder.IsFTConv`: a fault-tolerant code-switching branch (ECRP into the new code,
  logical state carried over).
* `QCode.CodeSwitch D`: a code-switching gadget out of the code of `D`, to another code.
* `QCode.IsUniversal`: a universal set of logical gates on one and several blocks.
* `QCode.IsUniversalFrom`: a set of gates that is universal on every number `N ≥ N₀` of blocks.
* `QCode.FTProtocol C t L`: **Definition 10.5**, with a set of gates that is universal on every
  number of blocks; `QCode.FTProtocol C t L N₀` with one that is universal on `N₀` or more blocks.
* `QCode.FTProtocol.ideal`: the protocol of ideal gadgets.

## Main statements

* `QCode.IdealDecoder.isFTConv_self_iff`: error correction is code switching to the same code.
* `QCode.IdealDecoder.isFTConv_encode_mul_dec`: the ideal code switch is fault tolerant.
* `QCode.FTProtocol.nonempty_of_distGE`, `QCode.FTProtocol.distGE`: a protocol exists for every
  code of distance at least `2 t + 1`, and only for those.
* `StabCode.Frame.transversal1_isFTGate`, `StabCode.Frame.knillCircuit_isFTEC`,
  `CSSCode.exists_steaneCircuit_isFTEC`, `CSSCode.transversalZ_isFTMeas`: the Hilbert-space
  gadgets of the library (transversal gates, Knill and Steane EC with arbitrary CP faults,
  transversal `Z` measurement) satisfy the general properties, so they are gadgets of such a
  protocol for their codes.

## Left out

No protocol with only non-ideal gadgets is assembled here. Hilbert-space non-Clifford gadgets now
exist elsewhere (`FTQCLean.FT.ExRec.HilbertTInjection` for the Steane code and
`FTQCLean.FT.HilbertMagicInjection` for any `C_3` gate on any stabilizer code); bundling them into
an `FTProtocol` is not done in this file.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.5, Definitions 10.13–10.18, Section 12.4.1 (code conversion), Theorems 11.6, 12.5,
12.6.
-/

open Matrix

namespace QCode

/-! ### Gadgets as families of Kraus branches -/

/-- A noisy gadget in Hilbert space (Gottesman, Definition 10.9 and the remark after it): the
CP map of a noisy realization is given by its Kraus branches, each with the number of faulty
locations of the fault path that produced it. A branch is an operator (gate, error correction,
code switching), a vector (preparation) or a linear map to a residual system (measurement). -/
structure BranchGadget (W : Type*) where
  /-- The Kraus branches of the realizations of the gadget. -/
  Branch : Type
  /-- The operator of each branch. -/
  op : Branch → W
  /-- The number of faulty locations of each branch. -/
  faults : Branch → ℕ

/-- A noisy measurement gadget: its Kraus branches, each reporting a classical outcome. -/
structure MeasBranchGadget (R n O : Type*) where
  /-- The Kraus branches of the realizations of the gadget. -/
  Branch : Type
  /-- The outcome reported by each branch. -/
  outcome : Branch → O
  /-- The Kraus operator of each branch, to the residual system `R`. -/
  op : Branch → Matrix R n ℂ
  /-- The number of faulty locations of each branch. -/
  faults : Branch → ℕ

/-! ### Code switching -/

section CodeSwitch

variable {ι ι₂ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₂] [DecidableEq ι₂]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {X₂ : ι₂ → Type}
  [∀ i, Fintype (X₂ i)] [∀ i, DecidableEq (X₂ i)] {C : QCode (∀ i, X i)}
  {C₂ : QCode (∀ i, X₂ i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]

namespace IdealDecoder

/-- **A fault-tolerant code-switching gadget branch** (Definition 10.5, last sentence, with the
properties of Definitions 10.17–10.18 for a gadget that changes the code): the operator `op` from
a block of `C` to a block of `C₂`, a Kraus branch with `s` faults, satisfies
* **ECRP**: if `s ≤ t`, it maps every state into the `s`-filter space of `C₂`;
* **ECCP**: if `r + s ≤ t`, after the ideal decoder of `C₂` it acts on the states passing the
  `r`-filter of `C` as the ideal decoder of `C`: the logical state is carried over unchanged. -/
structure IsFTConv (D : IdealDecoder C t L) (D₂ : IdealDecoder C₂ t L)
    (op : Matrix (∀ i, X₂ i) (∀ i, X i) ℂ) (s : ℕ) : Prop where
  /-- Recovery into the second code. -/
  ecrp : s ≤ t → ∀ ψ, op *ᵥ ψ ∈ filterSpace C₂ s
  /-- Correctness of the logical state. -/
  eccp : ∀ r, r + s ≤ t → DecodeCorrectWith D.dec (filterProj C r) D₂.dec 1 op

/-- **Error correction is code switching to the same code:** a code-switching branch from `C` to
itself (with the same decoder) is exactly an EC branch. -/
theorem isFTConv_self_iff (D : IdealDecoder C t L) {op : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {s : ℕ} : D.IsFTConv D op s ↔ D.IsFTEC op s :=
  ⟨fun h => ⟨h.ecrp, h.eccp⟩, fun h => ⟨h.ecrp, h.eccp⟩⟩

/-- **The ideal code switch is fault tolerant:** decoding ideally from `C` and re-encoding into
`C₂` (each Kraus branch `enc₂ * dec k`) is a code-switching branch with no faults. -/
theorem isFTConv_encode_mul_dec (D : IdealDecoder C t L) (D₂ : IdealDecoder C₂ t L)
    (k : D.dec.Index) : D.IsFTConv D₂ (D₂.enc.toMatrix * D.dec.op k) 0 := by
  classical
  refine ⟨fun _ ψ => ?_, fun r _ => ?_⟩
  · rw [filterSpace_zero, ← Matrix.mulVec_mulVec]
    exact D₂.enc.mulVec_mem _
  · choose a ha using D₂.exists_scalar (one_mem_siteErrors t)
    refine ⟨fun m j => if j = k then a m else 0, fun m => ?_⟩
    have ha' : D₂.dec.op m * D₂.enc.toMatrix = a m • 1 := by simpa using ha m
    rw [← Matrix.mul_assoc, ha']
    simp

end IdealDecoder

end CodeSwitch

/-- **A code-switching gadget out of the code `C`** (Definition 10.5): a second code `C₂` on a
register `X₂`, with an ideal decoder for `t` errors and the same logical system, and a gadget from
a block of `C` to a block of `C₂` all of whose branches are fault-tolerant code switches. -/
structure CodeSwitch {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {L : Type}
    [Fintype L] [DecidableEq L] (D : IdealDecoder C t L) where
  /-- The sites of the second code. -/
  ι₂ : Type
  [fintype₂ : Fintype ι₂]
  [decEq₂ : DecidableEq ι₂]
  /-- The register of the second code. -/
  X₂ : ι₂ → Type
  [fintypeX₂ : ∀ i, Fintype (X₂ i)]
  [decEqX₂ : ∀ i, DecidableEq (X₂ i)]
  /-- The second code. -/
  C₂ : QCode (∀ i, X₂ i)
  /-- Its ideal decoder. -/
  D₂ : IdealDecoder C₂ t L
  /-- The code-switching gadget. -/
  gadget : BranchGadget (Matrix (∀ i, X₂ i) (∀ i, X i) ℂ)
  /-- Every branch is a fault-tolerant code switch. -/
  ft : ∀ b, D.IsFTConv D₂ (gadget.op b) (gadget.faults b)

attribute [instance] CodeSwitch.fintype₂ CodeSwitch.decEq₂ CodeSwitch.fintypeX₂
  CodeSwitch.decEqX₂

/-! ### Logical gates on several blocks and universality -/

section Universality

variable {L : Type} [DecidableEq L]

/-- The logical operator `U` on `m` blocks applied to the blocks `f` of `N` blocks: it acts as
`U` on the blocks in the range of `f` and as the identity on the others. -/
def applyOnBlocks {m N : ℕ} (f : Fin m ↪ Fin N) (U : Matrix (Fin m → L) (Fin m → L) ℂ) :
    Matrix (Fin N → L) (Fin N → L) ℂ :=
  Matrix.of fun σ τ => U (σ ∘ f) (τ ∘ f) * if ∀ c, c ∉ Set.range f → σ c = τ c then 1 else 0

/-- A logical operator on all `N` blocks, applied to all of them in order, is itself. -/
theorem applyOnBlocks_refl {N : ℕ} (U : Matrix (Fin N → L) (Fin N → L) ℂ) :
    applyOnBlocks (Function.Embedding.refl (Fin N)) U = U := by
  ext σ τ
  simp only [applyOnBlocks, Matrix.of_apply, Set.mem_range, not_exists]
  rw [ite_eq_left_iff.mpr fun h => absurd (fun c hc => absurd rfl (hc c)) h, mul_one]
  rfl

/-- The logical operator `U` on one block applied to the block `c` of `N` blocks. -/
def applyOnBlock {N : ℕ} (c : Fin N) (U : Matrix L L ℂ) : Matrix (Fin N → L) (Fin N → L) ℂ :=
  Matrix.of fun σ τ => U (σ c) (τ c) * if ∀ d, d ≠ c → σ d = τ d then 1 else 0

variable [Fintype L]

open scoped Matrix.Norms.L2Operator in
/-- **A set of logical gates that is universal on `N₀` or more blocks** (Definition 10.5, Theorem
6.9): single-block logical gates `U₁ g` and gates `U g` on `arity g` blocks such that, for every
number `N ≥ N₀` of logical blocks, every unitary of determinant one on the `N` blocks is
approximated to any accuracy by products of the gates applied to blocks.

The number `N₀` is needed for a gate on several blocks: the Clifford gates with one gate on `r`
qubits, such as the Toffoli gate, are dense in `SU(2ⁿ)` only for `n ≥ r`, since the gate cannot be
applied to fewer qubits. With idle blocks such a set approximates the unitaries on any number of
blocks (`IsUniversalFrom.exists_idle_blocks` in `FTQCLean.FT.GeneralCode.UniversalFrom`). -/
def IsUniversalFrom (N₀ : ℕ) {G₁ G : Type*} (U₁ : G₁ → Matrix L L ℂ) (arity : G → ℕ)
    (U : ∀ g, Matrix (Fin (arity g) → L) (Fin (arity g) → L) ℂ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ (W : Matrix.specialUnitaryGroup (Fin N → L) ℂ) (ε : ℝ), 0 < ε →
    ∃ V ∈ Submonoid.closure
        ({M | ∃ (c : Fin N) (g : G₁), M = applyOnBlock c (U₁ g)} ∪
          {M | ∃ (g : G) (f : Fin (arity g) ↪ Fin N), M = applyOnBlocks f (U g)}),
      ‖V - W.val‖ < ε

/-- **A universal set of logical gates** (Definition 10.5): single-block logical gates `U₁ g` and
gates `U g` on `arity g` blocks such that, for every number `N` of logical blocks, every unitary
of determinant one on the `N` blocks is approximated to any accuracy by products of the gates
applied to blocks. -/
def IsUniversal {G₁ G : Type*} (U₁ : G₁ → Matrix L L ℂ) (arity : G → ℕ)
    (U : ∀ g, Matrix (Fin (arity g) → L) (Fin (arity g) → L) ℂ) : Prop :=
  IsUniversalFrom 0 U₁ arity U

/-- Universality on `N₀` or more blocks implies universality on `N₁ ≥ N₀` or more blocks. -/
theorem IsUniversalFrom.mono {N₀ N₁ : ℕ} (hN : N₀ ≤ N₁) {G₁ G : Type*} {U₁ : G₁ → Matrix L L ℂ}
    {arity : G → ℕ} {U : ∀ g, Matrix (Fin (arity g) → L) (Fin (arity g) → L) ℂ}
    (h : IsUniversalFrom N₀ U₁ arity U) : IsUniversalFrom N₁ U₁ arity U :=
  fun N hN' => h N (hN.trans hN')

end Universality

/-! ### Definition 10.5 -/

section Protocol

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- **Definition 10.5: a fault-tolerant protocol** for the code `C` on the register `X`, correcting
`t` errors, with logical system `L` per block (Gottesman, p. 164), with every gadget a Hilbert-space
CP map given by its Kraus branches and satisfying the fault-tolerance properties of Section 10.2
for an arbitrary code. It consists of
* an ideal decoder of `C` for `t` errors (Definition 10.8), relative to which the properties are
  stated;
* a preparation gadget for a nonzero logical state `prepState` (PPP and PCP);
* a measurement gadget for a projective logical measurement `measProj` (MCP);
* gate gadgets for a universal set of gates: single-block gates (GPP and GCP) and gates on several
  blocks (the multi-block GPP and GCP, eqs. (10.12) and (10.14)). The set is universal on every
  number of blocks (`IsUniversal`), or, with the parameter `N₀`, on every number `N ≥ N₀` of blocks
  (`IsUniversalFrom`), as for the Clifford gates with one gate on several blocks (Theorem 6.9);
* a storage gadget (GPP and GCP for the logical identity);
* an error-correction gadget (ECRP and ECCP);
* optionally, a code-switching gadget to another code (`CodeSwitch`). -/
structure FTProtocol (C : QCode (∀ i, X i)) (t : ℕ) (L : Type) [Fintype L] [DecidableEq L]
    (N₀ : ℕ := 0) where
  /-- The ideal decoder. -/
  dec : IdealDecoder C t L
  /-- The prepared logical state. -/
  prepState : L → ℂ
  prepState_ne_zero : prepState ≠ 0
  /-- The preparation gadget. -/
  prep : BranchGadget ((∀ i, X i) → ℂ)
  prep_ft : ∀ b, dec.IsFTPrep prepState (prep.op b) (prep.faults b)
  /-- The outcomes of the measurement. -/
  Outcome : Type
  [fintypeOutcome : Fintype Outcome]
  /-- The projectors of the ideal logical measurement. -/
  measProj : Outcome → Matrix L L ℂ
  measProj_isHermitian : ∀ o, (measProj o).IsHermitian
  measProj_mul_self : ∀ o, measProj o * measProj o = measProj o
  sum_measProj : ∑ o, measProj o = 1
  /-- The residual system of the measurement gadget. -/
  Residual : Type
  /-- The measurement gadget. -/
  meas : MeasBranchGadget Residual (∀ i, X i) Outcome
  meas_ft : ∀ b, dec.IsFTMeas (measProj (meas.outcome b)) (meas.op b) (meas.faults b)
  /-- The single-block gates. -/
  Gate₁ : Type
  /-- The logical single-block gates. -/
  gate₁Logical : Gate₁ → Matrix L L ℂ
  /-- The single-block gate gadgets. -/
  gate₁ : Gate₁ → BranchGadget (Matrix (∀ i, X i) (∀ i, X i) ℂ)
  gate₁_ft : ∀ g b, dec.IsFTGate (gate₁Logical g) ((gate₁ g).op b) ((gate₁ g).faults b)
  /-- The gates on several blocks. -/
  Gate : Type
  /-- The number of blocks of each gate. -/
  arity : Gate → ℕ
  /-- The logical gates on several blocks. -/
  gateLogical : ∀ g, Matrix (Fin (arity g) → L) (Fin (arity g) → L) ℂ
  /-- The gate gadgets on several blocks. -/
  gate : ∀ g, BranchGadget (Matrix (Fin (arity g) → ∀ i, X i) (Fin (arity g) → ∀ i, X i) ℂ)
  gate_ft : ∀ g b, dec.IsFTBlockGate (gateLogical g) ((gate g).op b) ((gate g).faults b)
  /-- The logical gates form a universal set. -/
  universal : IsUniversalFrom N₀ gate₁Logical arity gateLogical
  /-- The storage gadget. -/
  storage : BranchGadget (Matrix (∀ i, X i) (∀ i, X i) ℂ)
  storage_ft : ∀ b, dec.IsFTGate 1 (storage.op b) (storage.faults b)
  /-- The error-correction gadget. -/
  ec : BranchGadget (Matrix (∀ i, X i) (∀ i, X i) ℂ)
  ec_ft : ∀ b, dec.IsFTEC (ec.op b) (ec.faults b)
  /-- The optional code-switching gadget. -/
  switch : Option (CodeSwitch dec)

attribute [instance] FTProtocol.fintypeOutcome

/-- A protocol whose gates are universal on `N₀` or more blocks is one whose gates are universal on
`N₁ ≥ N₀` or more blocks, with the same gadgets. -/
def FTProtocol.mono {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    {N₀ N₁ : ℕ} (hN : N₀ ≤ N₁) (P : FTProtocol C t L N₀) : FTProtocol C t L N₁ :=
  { P with universal := P.universal.mono hN }

/-! ### The protocol of ideal gadgets -/

section Ideal

variable {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L] [Nonempty L]

/-- **The ideal code switch** from `C` to a code `C₂` with an ideal decoder for `t` errors and the
same logical system: decode ideally and re-encode into `C₂`. -/
noncomputable def CodeSwitch.ideal (D : IdealDecoder C t L) {ι₂ : Type} [Fintype ι₂]
    [DecidableEq ι₂] {X₂ : ι₂ → Type} [∀ i, Fintype (X₂ i)] [∀ i, DecidableEq (X₂ i)]
    {C₂ : QCode (∀ i, X₂ i)} (D₂ : IdealDecoder C₂ t L) : CodeSwitch D where
  ι₂ := ι₂
  X₂ := X₂
  C₂ := C₂
  D₂ := D₂
  gadget := ⟨D.dec.Index, fun k => D₂.enc.toMatrix * D.dec.op k, fun _ => 0⟩
  ft k := D.isFTConv_encode_mul_dec D₂ k

omit [Nonempty L] in
/-- The single-site projectors `|x⟩⟨x|` form a projective measurement. -/
theorem sum_single_self : ∑ x : L, Matrix.single x x (1 : ℂ) = 1 := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · simp [Matrix.single_apply, Matrix.one_apply]
  · intro x _ hx
    simp [hx]
  · simp

open scoped Matrix.Norms.L2Operator in
/-- **The protocol of ideal gadgets** for an arbitrary code with an ideal decoder (Definition 10.5,
non-vacuity): the encoded basis state `enc |x₀⟩`, the measurement of the decoded state in the
logical basis, the logical gates `enc U encᴴ` for every logical operator `U` on any number of
blocks, the identity as storage, the ideal recovery `enc * dec k` as error correction, and the
given optional code switch. All gadgets satisfy the fault-tolerance properties with no faults. -/
noncomputable def FTProtocol.ideal (D : IdealDecoder C t L) (sw : Option (CodeSwitch D)) :
    FTProtocol C t L where
  dec := D
  prepState := Pi.single (Classical.arbitrary L) 1
  prepState_ne_zero h := by simpa using congrFun h (Classical.arbitrary L)
  prep := ⟨Unit, fun _ => D.enc.toMatrix *ᵥ Pi.single (Classical.arbitrary L) 1, fun _ => 0⟩
  prep_ft _ := D.isFTPrep_encode _
  Outcome := L
  measProj x := Matrix.single x x 1
  measProj_isHermitian x := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_single, star_one]
  measProj_mul_self x := by rw [Matrix.single_mul_single_same, mul_one]
  sum_measProj := sum_single_self
  Residual := L
  meas := ⟨L × D.dec.Index, Prod.fst, fun b => Matrix.single b.1 b.1 1 * D.dec.op b.2,
    fun _ => 0⟩
  meas_ft b := D.isFTMeas_mul_dec _ b.2
  Gate₁ := Matrix L L ℂ
  gate₁Logical := id
  gate₁ U := ⟨Unit, fun _ => D.enc.toMatrix * U * D.enc.toMatrixᴴ, fun _ => 0⟩
  gate₁_ft U _ := D.isFTGate_encode U
  Gate := Σ m : ℕ, Matrix (Fin m → L) (Fin m → L) ℂ
  arity g := g.1
  gateLogical g := g.2
  gate g := ⟨Unit, fun _ => blockEnc D.enc (Fin g.1) * g.2 * (blockEnc D.enc (Fin g.1))ᴴ,
    fun _ => 0⟩
  gate_ft g _ := D.isFTBlockGate_encode g.2
  universal N _ W ε hε := ⟨W.val, Submonoid.subset_closure
    (Or.inr ⟨⟨N, W.val⟩, Function.Embedding.refl _, (applyOnBlocks_refl _).symm⟩),
    by rw [sub_self, norm_zero]; exact hε⟩
  storage := ⟨Unit, fun _ => 1, fun _ => 0⟩
  storage_ft _ := D.isFTGate_one
  ec := ⟨D.dec.Index, fun k => D.enc.toMatrix * D.dec.op k, fun _ => 0⟩
  ec_ft k := D.isFTEC_encode_mul_dec k
  switch := sw

/-- **A fault-tolerant protocol in the sense of Definition 10.5 exists for every code of distance
at least `2 t + 1`** (with an encoder of a nonempty logical system); its gadgets are ideal. -/
theorem FTProtocol.nonempty_of_distGE (U : Encoder C L) (hd : DistGE C (2 * t + 1)) :
    Nonempty (FTProtocol C t L) :=
  let ⟨D⟩ := IdealDecoder.nonempty_of_distGE U hd
  ⟨FTProtocol.ideal D none⟩

/-- A protocol forces the code to have distance at least `2 t + 1`. -/
theorem FTProtocol.distGE {N₀ : ℕ} (P : FTProtocol C t L N₀) : DistGE C (2 * t + 1) :=
  P.dec.distGE

end Ideal

end Protocol

end QCode

/-! ### The Hilbert-space gadgets of the library for stabilizer codes, as general gadgets -/

section StabilizerGadgets

open QCode PauliFrame PauliFrame.ECCircuit

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ]

/-- **A transversal single-block gate of a stabilizer code is a fault-tolerant gate gadget for the
general definitions** (Proposition 11.1 for one block, through `Gadget.isGa_iff_isFTGate`): a
transversal unitary `⨂ u i` inducing the logical gate `U` on the code space, followed by any error
on at most `s` qubits, satisfies GPP and GCP for the ideal decoder of the code space. -/
theorem StabCode.Frame.transversal1_isFTGate {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t s : ℕ}
    (hd : S.DistGE (2 * t + 1)) {u : ι → Matrix F2 F2 ℂ} (hu : ∀ i, u i ∈ Matrix.unitaryGroup F2 ℂ)
    {U : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : FT.transversal1 u * F.encoderMatrix z = F.encoderMatrix z * U)
    {E : Matrix (ι → F2) (ι → F2) ℂ} (hE : E ∈ siteErrors (fun _ : ι => F2) s) :
    (F.toIdealDecoder z hMin hd).IsFTGate U (E * FT.transversal1 u) s :=
  (Gadget.isGa_iff_isFTGate F z hMin hd).mp
    (Gadget.siteErrors_mul_transversal1_isGa z hMin hd hu hU hE)

/-- **The Knill EC circuit is a fault-tolerant EC gadget for the general definitions**
(Theorem 12.6 in Hilbert space, through `Gadget.isFTECH_iff_isFTEC`): every Kraus operator of the
noisy Knill EC circuit of a stabilizer code of distance at least `2 t + 1`, with arbitrary CP maps
on a fault path `Φ`, satisfies ECRP and ECCP with `#Φ` faults for the ideal decoder of the code
space. -/
theorem StabCode.Frame.knillCircuit_isFTEC (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (mx mz : ι → F2)
    {Φ : Finset (KnillLoc ι (Fin 2 × ι))} {A : KnillLoc ι (Fin 2 × ι) → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (knillCircuit (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
      (idealPrep (bellState S)) mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    (F.toIdealDecoder z hMin hd).IsFTEC ((knillCircuit (Subtype.val : S.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) (idealPrep (bellState S)) mx mz).krausOp K a) Φ.card :=
  (Gadget.isFTECH_iff_isFTEC F z hMin hd).mp
    (knillCircuit_ideal_hilbert_isFTECH S hd F z hMin mx mz hK a)

/-- **The Steane EC circuit is a fault-tolerant EC gadget for the general definitions**
(Theorem 12.5 in Hilbert space, through `Gadget.isFTECH_iff_isFTEC`). -/
theorem CSSCode.exists_steaneCircuit_isFTEC (C : CSSCode ι) {t : ℕ}
    (hd : C.toStabCode.DistGE (2 * t + 1)) :
    ∃ (rX rZ : ℕ) (HX : Matrix (Fin rX) ι F2) (HZ : Matrix (Fin rZ) ι F2),
      LinearCode.ofCheck HX = C.C_X.dual ∧ LinearCode.ofCheck HZ = C.C_Z.dual ∧
      ∀ (F : C.toStabCode.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
        (mA mB : ι → F2) (Φ : Finset (SteaneLoc ι ι ι)) (A : SteaneLoc ι ι ι → Type)
        (K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ),
        (steaneCircuit HX HZ (LinearCode.minWeightDecoder HX) (LinearCode.minWeightDecoder HZ)
          (idealPrep (zeroState C)) (idealPrep (plusState C)) mA mB).IsKrausFault Φ K →
        ∀ a : ∀ l, A l, (F.toIdealDecoder z hMin hd).IsFTEC
          ((steaneCircuit HX HZ (LinearCode.minWeightDecoder HX)
            (LinearCode.minWeightDecoder HZ) (idealPrep (zeroState C))
            (idealPrep (plusState C)) mA mB).krausOp K a) Φ.card := by
  obtain ⟨rX, rZ, HX, HZ, hX, hZ, h⟩ := exists_steaneCircuit_hilbert_isFTECH (lam := lam)
    (κ := κ) C hd
  exact ⟨rX, rZ, HX, HZ, hX, hZ, fun F z hMin mA mB Φ A K hK a =>
    (Gadget.isFTECH_iff_isFTEC F z hMin hd).mp (h F z hMin mA mB Φ A K hK a)⟩

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The ideal logical `Z` measurement of a CSS code is a projector. -/
theorem zParityProj_isHermitian (C : CSSCode ι) (ω : C.C_X.dual → F2) :
    (zParityProj C ω).IsHermitian := by
  rw [Matrix.IsHermitian, zParityProj, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  split_ifs <;> simp_all

omit [Fintype κ] [DecidableEq κ] in
theorem zParityProj_mul_self (C : CSSCode ι) (ω : C.C_X.dual → F2) :
    zParityProj C ω * zParityProj C ω = zParityProj C ω := by
  rw [zParityProj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp_all

/-- **The transversal `Z` measurement is a fault-tolerant measurement gadget for the general
definitions** (Theorem 11.6 in Hilbert space, through `Gadget.isMCPH_iff_isFTMeas`): with any
operators on the measurement locations of a fault path `Φ`, the branch reporting the decoded
logical `Z` parities satisfies the MCP with `#Φ` faults for the logical projector
`encᴴ Π_ω enc` of the ideal measurement. -/
theorem CSSCode.transversalZ_isFTMeas {ρ : Type} (C : CSSCode ι)
    {H : Matrix ρ ι F2} {t : ℕ} {δ : (ρ → F2) → ι → F2} (hH : LinearCode.ofCheck H = C.C_Z.dual)
    (hd : C.toStabCode.DistGE (2 * t + 1)) (hδ : IsWordDecoder H t δ)
    (F : C.toStabCode.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (m : ι → F2) {Φ : Finset ι} {N : ι → Matrix (ι → F2) (ι → F2) ℂ}
    (hN : (transversalZCircuit m).IsFaultFamily Φ N) :
    (F.toIdealDecoder z hMin hd).IsFTMeas
      ((F.encoderMatrix z)ᴴ * zParityProj C (zOutcome C H δ m) * F.encoderMatrix z)
      ((transversalZCircuit m).eval N) Φ.card :=
  (Gadget.isMCPH_iff_isFTMeas F z hMin hd (zParityProj_isHermitian C _)
    (zParityProj_mul_self C _)).mp (transversalZ_hilbert_isMCPH C hH hd hδ F z hMin m hN)

end StabilizerGadgets
