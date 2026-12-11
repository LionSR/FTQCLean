/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotPhysGuarantee

/-!
# Simulating logical CNOT circuits with the constant-overhead protocol

Gottesman (`arXiv:1310.2984v3`, Theorem 1) asserts that every sequential logical circuit has a
fault-tolerant simulation with constant space overhead whose output law is close to the output
law of the logical circuit. `SingleShotCSSFamily.constant_overhead_protocol_phys` bounds the law
of the physical circuit of a protocol of the family against the Born law of the logical circuit of
that protocol (`SingleShotCSS.CSSProtocol.PhysBound`). This file turns a logical circuit of a
fixed class into a protocol of the family and proves that this Born law, read out, is the output
law of the logical circuit.

The class: sequential circuits of logical controlled-NOT gates, each between two logical qubits
of one block (`SingleShotCSS.InBlockCnot`), on `2 Np` data blocks of `hgp(H, H)` with the logical
qubits of a logical basis (`CSSCode.LogicalBasis`; every CSS code has one, by
`CSSCode.exists_logicalVectors` and `CSSCode.LogicalBasis.ofPairing`), started from a product of
logical `|0⟩` and `|+⟩` states (`inp i k = true` for `|+⟩`) and measured at the end in the logical
`Z` basis. Its output law `SingleShotCSS.cnotLaw inp C` is the Born law of the permutation
`SingleShotCSS.cnotCirc C` of the logical bits applied to the logical CSS state
`SingleShotCSS.inputSpace inp`.

The compiled protocol (`SingleShotCSSFamily.cnotProtocol`) holds data block `i` on block `i`,
initialised in the pairs `(2 j, 2 j + 1)` by the pair code of the two input states, and keeps the
blocks `2 Np` and `2 Np + 1` free. Gate `n` of the circuit takes two steps: its data block is
teleported through the ancilla of the logical CNOT onto block `2 Np + 1` (Gottesman §6,
lines 441–443), then teleported back through an encoded Bell pair. A final identity gate on
block `0` makes the number `2 (|C| + 1)` of steps positive.

## Main definitions

* `SingleShotCSS.InBlockCnot`, `SingleShotCSS.cnotCirc`, `SingleShotCSS.inputSpace`,
  `SingleShotCSS.cnotLaw`: in-block logical CNOT circuits and their output laws.
* `SingleShotCSS.logZRead`: the logical `Z` read-out of a logical basis on `C_Z^⊥ / C_X`.
* `SingleShotCSS.CnotCompile.tele`, `SingleShotCSS.CnotCompile.gate`,
  `SingleShotCSS.CnotCompile.initCode`: the schedule, gates and initial pairs of the compiled
  protocol; `SingleShotCSSFamily.cnotProtocol`: the compiled protocol.

## Main statements

* `SingleShotCSS.CnotCompile.isWellScheduled_tele`: the compiled schedule is well formed.
* `SingleShotCSS.CnotCompile.pushforward_readData_born`: the Born law of the logical circuit of
  the compiled protocol, read by `logZRead` on the data blocks, is `cnotLaw inp C`.
* `SingleShotCSSFamily.exists_protocol_of_cnotCircuit`: for every circuit of the class within the
  budget, the compiled protocol is well scheduled, has syndrome-free initial pairs, satisfies
  `PhysGuarantee`, and the ideal law of `PhysBound`, read by `logZRead` on the data blocks, is
  `cnotLaw inp C`.

**Scope restriction (in-block CNOT circuits, `|0⟩`/`|+⟩` product inputs, `Z` read-out, tower
budget):** the logical circuits are those above, a strict subclass of the sequential circuits of
Gottesman's Theorem 1 (only logical CNOT gates, each within one block). The
circuit acts on the `2 Np k` logical qubits of `2 Np ≤ B - 2` data blocks, which can be chosen to
be at least `W - 3 k` of the `W ≤ B k` logical qubits; the `2 (|C| + 1)` gate towers and the `Np`
initial towers must satisfy `2 (|C| + 1) + Np ≤ W ^ βt`. The restrictions of
`constant_overhead_protocol_phys` stated in `FTQCLean/FT/HGPSingleShotPhysGuarantee.lean` apply.
Documented in `docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §§5–7.
-/

open Finset Matrix

namespace SingleShotCSS

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF CircuitMemory FTQCLean FTQCLean.Tower
  ComposableFT

/-- **A logical controlled-NOT within one block** (Gottesman `arXiv:1310.2984v3`, §6, line 443):
between the distinct logical qubits `ctrl` and `tgt` of the data block `blk`. -/
structure InBlockCnot (Bd : ℕ) (K : Type) where
  /-- The block. -/
  blk : Fin Bd
  /-- The control qubit. -/
  ctrl : K
  /-- The target qubit. -/
  tgt : K
  /-- The control and the target are distinct. -/
  ctrl_ne_tgt : ctrl ≠ tgt

namespace InBlockCnot

variable {Bd : ℕ} {K : Type} [DecidableEq K]

/-- **The action of an in-block CNOT on the logical bits**: `x ↦ x + x_{blk, ctrl} e_{blk, tgt}`. -/
def bits (g : InBlockCnot Bd K) : (Fin Bd → K → F2) ≃ₗ[F2] (Fin Bd → K → F2) :=
  cnotEquiv (f := LinearMap.proj g.ctrl ∘ₗ LinearMap.proj g.blk)
    (t := Pi.single g.blk (Pi.single g.tgt 1)) (by simp [g.ctrl_ne_tgt])

/-- The action of an in-block CNOT on the logical bits, block by block. -/
theorem bits_apply (g : InBlockCnot Bd K) (x : Fin Bd → K → F2) (i : Fin Bd) :
    g.bits x i =
      if i = g.blk then cnotLin (LinearMap.proj g.ctrl) (Pi.single g.tgt 1) (x i) else x i := by
  rw [bits, ← LinearEquiv.coe_toLinearMap, cnotEquiv_toLinearMap, cnotLin_apply]
  split_ifs with h
  · subst h
    simp [cnotLin_apply]
  · simp [h]

end InBlockCnot

section Circuit

variable {Bd : ℕ} {K : Type} [DecidableEq K]

/-- The action on the logical bits of an optional gate; `none` acts as the identity. -/
def optBits : Option (InBlockCnot Bd K) → (Fin Bd → K → F2) ≃ₗ[F2] (Fin Bd → K → F2)
  | none => LinearEquiv.refl F2 _
  | some g => g.bits

/-- **The logical CNOT circuit** of a list of gates: their actions on the logical bits, applied in
order. -/
def cnotCirc (C : List (InBlockCnot Bd K)) : (Fin Bd → K → F2) ≃ₗ[F2] (Fin Bd → K → F2) :=
  C.foldl (fun e g => e.trans g.bits) (LinearEquiv.refl F2 _)

/-- The circuit of the first `n + 1` gates is gate `n` after the circuit of the first `n`. -/
theorem cnotCirc_take_succ (C : List (InBlockCnot Bd K)) (n : ℕ) (x : Fin Bd → K → F2) :
    cnotCirc (C.take (n + 1)) x = optBits C[n]? (cnotCirc (C.take n) x) := by
  rw [List.take_add_one, cnotCirc, cnotCirc, List.foldl_append]
  cases C[n]? <;> rfl

/-- **The logical input state** as a subspace of logical bit strings: the strings vanishing on the
logical qubits prepared in `|0⟩` (`inp i k = false`). Its logical CSS state is the product of the
`|0⟩` and `|+⟩` states. -/
def inputSpace (inp : Fin Bd → K → Bool) : Submodule F2 (Fin Bd → K → F2) :=
  Submodule.pi Set.univ fun i => Submodule.pi {k | inp i k = false} fun _ => ⊥

omit [DecidableEq K] in
/-- Membership in the input subspace, coordinatewise. -/
theorem mem_inputSpace {inp : Fin Bd → K → Bool} {x : Fin Bd → K → F2} :
    x ∈ inputSpace inp ↔ ∀ i k, inp i k = false → x i k = 0 := by
  simp [inputSpace, Submodule.mem_pi]

/-- **The output law of a logical CNOT circuit**: the Born law, in the logical computational
basis, of the circuit `cnotCirc C` applied to the logical CSS state of `inputSpace inp`. -/
noncomputable def cnotLaw [Fintype K] (inp : Fin Bd → K → Bool) (C : List (InBlockCnot Bd K)) :
    (Fin Bd → K → F2) → ℝ :=
  fun x => ‖LogicalCSS.permVec (cnotCirc C) (LogicalCSS.cssVec (inputSpace inp)) x‖ ^ 2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} [Fintype K]

/-- **The logical `Z` read-out of a logical basis** on the logical `X` space `C_Z^⊥ / C_X`: the
class of `c` gives the bits `lz k ⬝ c`. -/
def logZRead (LB : (hgpEngineCode H).LogicalBasis K) : LogX H →ₗ[F2] (K → F2) :=
  Submodule.liftQ _ (zReadoutX LB.lz ∘ₗ (hgpEngineCode H).C_Z.dual.subtype) fun c hc => by
    rw [LinearMap.mem_ker]
    funext k
    change LB.lz k ⬝ᵥ (c : Qb κ ι → F2) = 0
    rw [dotProduct_comm]
    exact LB.dotProduct_lz_eq_zero hc k

omit [DecidableEq K] in
/-- The logical `Z` read-out of a class. -/
theorem logZRead_mk (LB : (hgpEngineCode H).LogicalBasis K) (c : ↥(hgpEngineCode H).C_Z.dual) :
    logZRead LB (Submodule.Quotient.mk c) = fun k => LB.lz k ⬝ᵥ (c : Qb κ ι → F2) :=
  rfl

/-- **The logical CSS gate of an optional in-block CNOT** (Gottesman `arXiv:1310.2984v3`, §6,
line 443): `HGPCSSGate.logicalCnot` with the logical `X` operator of the target and the logical
`Z` operator of the control; the identity for `none`. -/
def cnotGate (LB : (hgpEngineCode H).LogicalBasis K) : Option (InBlockCnot Bd K) → HGPCSSGate H
  | none => HGPCSSGate.identity H
  | some g => HGPCSSGate.logicalCnot (LB.lx_mem g.tgt) (LB.lz_mem g.ctrl)
      (LB.dotProduct_of_ne g.tgt g.ctrl g.ctrl_ne_tgt.symm)

/-- The identity gate acts trivially on the logical `X` space. -/
theorem logMe_identity (x : LogX H) : logMe (HGPCSSGate.identity H) x = x := by
  induction x using Submodule.Quotient.induction_on with
  | _ c => rfl

/-- **The logical CNOT acts on the read logical bits as a controlled-NOT** from the control to the
target. -/
theorem logZRead_logMe_cnotGate (LB : (hgpEngineCode H).LogicalBasis K) (g : InBlockCnot Bd K)
    (x : LogX H) :
    logZRead LB (logMe (cnotGate LB (some g)) x) =
      cnotLin (LinearMap.proj g.ctrl) (Pi.single g.tgt 1) (logZRead LB x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ c =>
  rw [logMe_mk, logZRead_mk, logZRead_mk]
  funext k
  simp [cnotGate, HGPCSSGate.logicalCnot, logicalCnotX_apply, cnotLin_apply, dotProduct_add,
    dotProduct_smul, LB.lz_dotProduct_lx, Pi.single_apply]


end Circuit

namespace CnotCompile

variable {K : Type} {B Np : ℕ}

/-- The first data block of initial pair `j`. -/
def pairFst (j : Fin Np) : Fin (2 * Np) := ⟨2 * j, by omega⟩

/-- The second data block of initial pair `j`. -/
def pairSnd (j : Fin Np) : Fin (2 * Np) := ⟨2 * j + 1, by omega⟩

/-- Every data block belongs to an initial pair. -/
theorem exists_pair (i : Fin (2 * Np)) : ∃ j, i = pairFst j ∨ i = pairSnd j :=
  ⟨⟨i / 2, by omega⟩, by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · exact Or.inl (Fin.ext (by simp [pairFst]; omega))
    · exact Or.inr (Fin.ext (by simp [pairSnd]; omega))⟩

/-- The data block of gate `n` of the circuit; block `0` after the last gate. -/
def blkAt (hNp : 0 < Np) (C : List (InBlockCnot (2 * Np) K)) (n : ℕ) : Fin (2 * Np) :=
  (C[n]?).elim ⟨0, by omega⟩ InBlockCnot.blk

variable (hB : 2 * Np + 2 ≤ B)

/-- The block holding data block `i`. -/
def dataBlock (i : Fin (2 * Np)) : Fin B := ⟨i, by omega⟩

/-- The first free block, the measured ancilla block of every teleportation. -/
def spare₁ : Fin B := ⟨2 * Np, by omega⟩

/-- The second free block, where a gated data block is held between two steps. -/
def spare₂ : Fin B := ⟨2 * Np + 1, by omega⟩

/-- The teleportation of data block `b` onto the second free block. -/
def outGate (b : Fin (2 * Np)) : TeleGate B where
  data := dataBlock hB b
  anc₁ := spare₁ hB
  anc₂ := spare₂ hB
  data_ne_anc₁ := by simp [dataBlock, spare₁, Fin.ext_iff]; omega
  data_ne_anc₂ := by simp [dataBlock, spare₂, Fin.ext_iff]; omega
  anc₁_ne_anc₂ := by simp [spare₁, spare₂, Fin.ext_iff]

/-- The teleportation from the second free block back onto data block `b`. -/
def backGate (b : Fin (2 * Np)) : TeleGate B where
  data := spare₂ hB
  anc₁ := spare₁ hB
  anc₂ := dataBlock hB b
  data_ne_anc₁ := by simp [spare₁, spare₂, Fin.ext_iff]
  data_ne_anc₂ := by simp [dataBlock, spare₂, Fin.ext_iff]; omega
  anc₁_ne_anc₂ := by simp [dataBlock, spare₁, Fin.ext_iff]; omega

/-- Distinct data blocks are held on distinct blocks. -/
theorem dataBlock_injective : Function.Injective (dataBlock hB) := fun a b h =>
  Fin.ext (by simpa [dataBlock, Fin.ext_iff] using h)

/-- The first block of initial pair `j`. -/
def initL (j : Fin Np) : Fin B := dataBlock hB (pairFst j)

/-- The second block of initial pair `j`. -/
def initR (j : Fin Np) : Fin B := dataBlock hB (pairSnd j)

/-- The blocks of the initial pairs are distinct. -/
theorem injective_init : Function.Injective (Sum.elim (initL hB) (initR hB)) := by
  rintro (a | a) (b | b) h <;>
    simp [initL, initR, dataBlock, pairFst, pairSnd, Fin.ext_iff] at h ⊢ <;> omega

/-- The blocks of the initial pairs are not free blocks. -/
theorem init_ne_spare (j : Fin Np) :
    initL hB j ≠ spare₁ hB ∧ initR hB j ≠ spare₁ hB ∧ initL hB j ≠ spare₂ hB ∧
      initR hB j ≠ spare₂ hB := by
  simp only [initL, initR, dataBlock, pairFst, pairSnd, spare₁, spare₂, ne_eq, Fin.ext_iff]
  omega

/-- The data blocks are not free blocks. -/
theorem dataBlock_ne_spare (i : Fin (2 * Np)) :
    dataBlock hB i ≠ spare₁ hB ∧ dataBlock hB i ≠ spare₂ hB := by
  simp only [dataBlock, spare₁, spare₂, ne_eq, Fin.ext_iff]
  omega

variable (hNp : 0 < Np)

/-- **The schedule of the compiled protocol**: step `2 n` teleports the data block of gate `n`
onto the second free block, step `2 n + 1` teleports it back. -/
def tele (C : List (InBlockCnot (2 * Np) K)) (k : Fin (2 * (C.length + 1))) : TeleGate B :=
  if (k : ℕ) % 2 = 0 then outGate hB (blkAt hNp C (k / 2)) else backGate hB (blkAt hNp C (k / 2))

/-- The even steps teleport out. -/
theorem tele_even (C : List (InBlockCnot (2 * Np) K)) {m : ℕ} (h : 2 * m < 2 * (C.length + 1)) :
    tele hB hNp C ⟨2 * m, h⟩ = outGate hB (blkAt hNp C m) := by
  simp [tele]

/-- The odd steps teleport back. -/
theorem tele_odd (C : List (InBlockCnot (2 * Np) K)) {m : ℕ}
    (h : 2 * m + 1 < 2 * (C.length + 1)) :
    tele hB hNp C ⟨2 * m + 1, h⟩ = backGate hB (blkAt hNp C m) := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp only [tele, h1, h2]
  rfl

/-- The occupied blocks at the start: the data blocks. -/
theorem schedOcc_zero (C : List (InBlockCnot (2 * Np) K)) (i : Fin B) :
    schedOcc (tele hB hNp C) (initL hB) (initR hB) 0 i = if (i : ℕ) < 2 * Np then 1 else 0 := by
  simp only [schedOcc]
  congr 1
  apply propext
  constructor
  · rintro ⟨j, h | h⟩ <;> subst h <;> simp [initL, initR, dataBlock, pairFst, pairSnd]
    omega
  · intro h
    obtain ⟨j, hj | hj⟩ := exists_pair (⟨i, h⟩ : Fin (2 * Np))
    · exact ⟨j, Or.inl (Fin.ext (by simp [initL, dataBlock, ← hj]))⟩
    · exact ⟨j, Or.inr (Fin.ext (by simp [initR, dataBlock, ← hj]))⟩

/-- The occupied blocks after step `2 m`: the data blocks other than that of gate `m`, and the
second free block. -/
theorem schedOcc_odd (C : List (InBlockCnot (2 * Np) K)) {m : ℕ} (hm : m ≤ C.length)
    (heven : ∀ i : Fin B, schedOcc (tele hB hNp C) (initL hB) (initR hB) (2 * m) i =
      if (i : ℕ) < 2 * Np then 1 else 0) (i : Fin B) :
    schedOcc (tele hB hNp C) (initL hB) (initR hB) (2 * m + 1) i =
      if (i : ℕ) = 2 * Np + 1 then 1
      else if (i : ℕ) = blkAt hNp C m ∨ (i : ℕ) = 2 * Np then 0
      else if (i : ℕ) < 2 * Np then 1 else 0 := by
  rw [schedOcc_succ _ _ _ (by omega : 2 * m < 2 * (C.length + 1)), tele_even, heven]
  simp only [outGate, spare₁, spare₂, dataBlock, Fin.ext_iff]

/-- **After every even number of steps the occupied blocks are the data blocks.** -/
theorem schedOcc_even (C : List (InBlockCnot (2 * Np) K)) :
    ∀ m, m ≤ C.length + 1 → ∀ i : Fin B,
      schedOcc (tele hB hNp C) (initL hB) (initR hB) (2 * m) i =
        if (i : ℕ) < 2 * Np then 1 else 0
  | 0, _, i => schedOcc_zero hB hNp C i
  | m + 1, hm, i => by
    have hodd := schedOcc_odd hB hNp C (by omega) (schedOcc_even C m (by omega))
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      schedOcc_succ _ _ _ (by omega : 2 * m + 1 < 2 * (C.length + 1)), tele_odd, hodd]
    simp only [backGate, spare₁, spare₂, dataBlock, Fin.ext_iff]
    have := (blkAt hNp C m).isLt
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **The compiled schedule is well formed**: distinct initial blocks, and every step teleports
an occupied block through two free blocks. -/
theorem isWellScheduled_tele (C : List (InBlockCnot (2 * Np) K)) :
    IsWellScheduled (tele hB hNp C) (initL hB) (initR hB) := by
  refine ⟨injective_init hB, fun k => ?_⟩
  obtain ⟨k, hk⟩ := k
  obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
  · have := (blkAt hNp C m).isLt
    simp only [tele_even, outGate, schedOcc_even hB hNp C m (by omega), spare₁, spare₂,
      dataBlock]
    simp
  · have := (blkAt hNp C m).isLt
    simp only [tele_odd, backGate, schedOcc_odd hB hNp C (by omega)
      (schedOcc_even hB hNp C m (by omega)), spare₁, spare₂, dataBlock]
    simp
    omega

section Logical

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} [Fintype K] [DecidableEq K] (LB : (hgpEngineCode H).LogicalBasis K)

/-- **The gates of the compiled protocol**: step `2 n` applies the logical CNOT of gate `n`
(`cnotGate`), step `2 n + 1` the identity. -/
def gate (C : List (InBlockCnot (2 * Np) K)) (k : Fin (2 * (C.length + 1))) : HGPCSSGate H :=
  if (k : ℕ) % 2 = 0 then cnotGate LB C[(k : ℕ) / 2]? else HGPCSSGate.identity H

omit [DecidableEq K] in
/-- The gates of the even steps. -/
theorem gate_even (C : List (InBlockCnot (2 * Np) K)) {m : ℕ} (h : 2 * m < 2 * (C.length + 1)) :
    gate LB C ⟨2 * m, h⟩ = cnotGate LB C[m]? := by
  simp [gate]

omit [DecidableEq K] in
/-- The gates of the odd steps. -/
theorem gate_odd (C : List (InBlockCnot (2 * Np) K)) {m : ℕ}
    (h : 2 * m + 1 < 2 * (C.length + 1)) :
    gate LB C ⟨2 * m + 1, h⟩ = HGPCSSGate.identity H := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  simp only [gate, h1]
  rfl

/-- **The input state of data block `i`** as a logical CSS state of one block: the `X`
stabilizers `C_X` and the logical `X` operators of the logical qubits prepared in `|+⟩`. -/
def inputCode (inp : Fin (2 * Np) → K → Bool) (i : Fin (2 * Np)) : LinearCode F2 (Qb κ ι) :=
  (hgpEngineCode H).C_X ⊔ Submodule.span F2 (LB.lx '' {k | inp i k = true})

omit [DecidableEq K] in
/-- The input state of a data block is a logical CSS state. -/
theorem isLogicalCSS_inputCode (inp : Fin (2 * Np) → K → Bool) (i : Fin (2 * Np)) :
    IsLogicalCSS H (inputCode LB inp i) :=
  ⟨le_sup_left, sup_le (hgpEngineCode H).orth
    (Submodule.span_le.2 (by rintro _ ⟨k, -, rfl⟩; exact LB.lx_mem k))⟩

omit [DecidableEq K] in
/-- The logical `Z` operator of a logical qubit prepared in `|0⟩` is orthogonal to the input code
of its block. -/
theorem lz_dotProduct_eq_zero_of_mem_inputCode {inp : Fin (2 * Np) → K → Bool}
    {i : Fin (2 * Np)} {k : K} (hk : inp i k = false) {c : Qb κ ι → F2}
    (hc : c ∈ inputCode LB inp i) : LB.lz k ⬝ᵥ c = 0 := by
  classical
  let f : (Qb κ ι → F2) →ₗ[F2] F2 := dotProductBilin F2 F2 (LB.lz k)
  have hle : inputCode LB inp i ≤ LinearMap.ker f := by
    refine sup_le (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · rw [LinearMap.mem_ker]
      change LB.lz k ⬝ᵥ x = 0
      rw [dotProduct_comm]
      exact LB.dotProduct_lz_eq_zero hx k
    · rintro _ ⟨k', hk', rfl⟩
      have hne : k ≠ k' := fun h => by subst h; simp_all
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change LB.lz k ⬝ᵥ LB.lx k' = 0
      rw [LB.lz_dotProduct_lx, ite_eq_right hne]
  exact hle hc

/-- **The code of initial pair `j`**: the pair code of the input states of its two blocks. -/
def initCode (inp : Fin (2 * Np) → K → Bool) (j : Fin Np) : LinearCode F2 (Qb κ ι ⊕ Qb κ ι) :=
  pairCode (inputCode LB inp (pairFst j)) (inputCode LB inp (pairSnd j))

/-- **The logical bits of the data blocks**: `logZRead` of every data block. -/
def readData : (Fin B → LogX H) →ₗ[F2] (Fin (2 * Np) → K → F2) :=
  LinearMap.pi fun i => logZRead LB ∘ₗ LinearMap.proj (dataBlock hB i)

omit [DecidableEq K] in
/-- The logical bits of one data block. -/
theorem readData_apply (y : Fin B → LogX H) (i : Fin (2 * Np)) :
    readData hB LB y i = logZRead LB (y (dataBlock hB i)) :=
  rfl

/-- Applying the logical action of a gate to its data block applies the gate to the logical
bits. -/
theorem readData_update (o : Option (InBlockCnot (2 * Np) K)) (z : Fin B → LogX H) :
    readData hB LB (Function.update z (dataBlock hB (o.elim ⟨0, by omega⟩ InBlockCnot.blk))
        (logMe (cnotGate LB o) (z (dataBlock hB (o.elim ⟨0, by omega⟩ InBlockCnot.blk))))) =
      optBits o (readData hB LB z) := by
  cases o with
  | none =>
    simp only [cnotGate, logMe_identity, Function.update_eq_self]
    rfl
  | some g =>
    funext i
    simp only [readData_apply, Option.elim_some, optBits, InBlockCnot.bits_apply]
    by_cases hi : i = g.blk
    · subst hi
      rw [Function.update_self, logZRead_logMe_cnotGate, ite_eq_left rfl]
    · rw [Function.update_of_ne (fun h => hi (dataBlock_injective hB h)), ite_eq_right hi]

variable {T : ℕ} (C : List (InBlockCnot (2 * Np) K)) (Ch : TeleChain B T (2 * (C.length + 1)))

omit [DecidableEq K] in
/-- **Two steps of the logical circuit of the compiled protocol** apply the logical action of gate
`m` to its data block, when the second free block carries `0` and the chain has no link. -/
theorem circStep_two (hCh : Ch.gate = tele hB hNp C) (hl : ∀ k, Ch.link k = none) {m : ℕ}
    (hm : m < C.length + 1)
    (z : Fin B → LogX H) (h2 : z (spare₂ hB) = 0) :
    Ch.circStep (fun k => logMe (gate LB C k)) (2 * m + 1)
        (Ch.circStep (fun k => logMe (gate LB C k)) (2 * m) z) =
      Function.update z (dataBlock hB (blkAt hNp C m))
        (logMe (cnotGate LB C[m]?) (z (dataBlock hB (blkAt hNp C m)))) := by
  have hd := dataBlock_ne_spare hB (blkAt hNp C m)
  funext i
  simp only [TeleChain.circStep, (by omega : 2 * m < 2 * (C.length + 1)),
    (by omega : 2 * m + 1 < 2 * (C.length + 1)), dite_true, TeleChain.swapStep_apply, hCh,
    tele_even, tele_odd, gate_even, gate_odd, outGate, backGate, logMe_identity, h2, map_zero,
    Function.update_apply, LinearEquiv.trans_apply, TeleChain.linkStep_apply, TeleChain.linkApply,
    hl, Option.elim_none]
  by_cases hi : i = dataBlock hB (blkAt hNp C m)
  · simp [hi]
  · by_cases hi2 : i = spare₂ hB
    · subst hi2
      simp only [hi, ↓reduceIte, h2, EmbeddingLike.map_eq_zero_iff, ite_eq_right_iff]
      exact fun h => absurd h hd.2
    · simp [hi, hi2]

/-- **The logical circuit of the compiled protocol simulates the logical CNOT circuit**: after
`2 m` steps the free blocks carry `0` and the logical bits of the data blocks are those of the
first `m` gates, from logical values vanishing on the free blocks. -/
theorem logicalCirc_two_mul (hCh : Ch.gate = tele hB hNp C) (hl : ∀ k, Ch.link k = none)
    (y : Fin B → LogX H)
    (h1 : y (spare₁ hB) = 0) (h2 : y (spare₂ hB) = 0) :
    ∀ m, m ≤ C.length + 1 →
      Ch.logicalCirc (fun k => logMe (gate LB C k)) (2 * m) y (spare₁ hB) = 0 ∧
      Ch.logicalCirc (fun k => logMe (gate LB C k)) (2 * m) y (spare₂ hB) = 0 ∧
      readData hB LB (Ch.logicalCirc (fun k => logMe (gate LB C k)) (2 * m) y) =
        cnotCirc (C.take m) (readData hB LB y)
  | 0, _ => ⟨h1, h2, rfl⟩
  | m + 1, hm => by
    obtain ⟨ih1, ih2, ih3⟩ := logicalCirc_two_mul hCh hl y h1 h2 m (by omega)
    have hd := dataBlock_ne_spare hB (blkAt hNp C m)
    have e : Ch.logicalCirc (fun k => logMe (gate LB C k)) (2 * (m + 1)) y =
        Ch.circStep (fun k => logMe (gate LB C k)) (2 * m + 1)
          (Ch.circStep (fun k => logMe (gate LB C k)) (2 * m)
            (Ch.logicalCirc (fun k => logMe (gate LB C k)) (2 * m) y)) := rfl
    rw [e, circStep_two hB hNp LB C Ch hCh hl (by omega) _ ih2, cnotCirc_take_succ, ← ih3]
    refine ⟨?_, ?_, readData_update hB hNp LB C[m]? _⟩
    · rw [Function.update_of_ne (Ne.symm hd.1), ih1]
    · rw [Function.update_of_ne (Ne.symm hd.2), ih2]

omit [DecidableEq K] in
/-- The initial logical values vanish on the free blocks. -/
theorem spare_eq_zero_of_mem {inp : Fin (2 * Np) → K → Bool} {y : Fin B → LogX H}
    (hy : y ∈ initReadSpace (logRead H) (initL hB) (initR hB) (initCode LB inp)) :
    y (spare₁ hB) = 0 ∧ y (spare₂ hB) = 0 := by
  have h := ((mem_initReadSpace_iff_pairRead (injective_init hB)).1 hy).2
  exact ⟨h _ fun j => ⟨(init_ne_spare hB j).1, (init_ne_spare hB j).2.1⟩,
    h _ fun j => ⟨(init_ne_spare hB j).2.2.1, (init_ne_spare hB j).2.2.2⟩⟩

omit [DecidableEq K] in
/-- The initial logical values read as logical bit strings of the input subspace. -/
theorem readData_mem {inp : Fin (2 * Np) → K → Bool} {y : Fin B → LogX H}
    (hy : y ∈ initReadSpace (logRead H) (initL hB) (initR hB) (initCode LB inp)) :
    readData hB LB y ∈ inputSpace inp := by
  rw [mem_inputSpace]
  intro i k hk
  have h := ((mem_initReadSpace_iff_pairRead (injective_init hB)).1 hy).1
  obtain ⟨j, rfl | rfl⟩ := exists_pair i
  · obtain ⟨p, hp, hpy⟩ := h j
    rw [pairRead_apply, Prod.mk.injEq] at hpy
    have hx : Symp.x (halfL p) ∈ inputCode LB inp (pairFst j) := hp.1.1
    rw [readData_apply, show dataBlock hB (pairFst j) = initL hB j from rfl, ← hpy.1,
      logRead_of_mem ((isLogicalCSS_inputCode LB inp _).2 hx), logZRead_mk]
    exact lz_dotProduct_eq_zero_of_mem_inputCode LB hk hx
  · obtain ⟨p, hp, hpy⟩ := h j
    rw [pairRead_apply, Prod.mk.injEq] at hpy
    have hx : Symp.x (halfR p) ∈ inputCode LB inp (pairSnd j) := hp.1.2
    rw [readData_apply, show dataBlock hB (pairSnd j) = initR hB j from rfl, ← hpy.2,
      logRead_of_mem ((isLogicalCSS_inputCode LB inp _).2 hx), logZRead_mk]
    exact lz_dotProduct_eq_zero_of_mem_inputCode LB hk hx

omit [DecidableEq K] in
/-- Every logical bit string of the input subspace is read from an initial logical value. -/
theorem exists_readData_eq {inp : Fin (2 * Np) → K → Bool} {w : Fin (2 * Np) → K → F2}
    (hw : w ∈ inputSpace inp) :
    ∃ y ∈ initReadSpace (logRead H) (initL hB) (initR hB) (initCode LB inp),
      readData hB LB y = w := by
  rw [mem_inputSpace] at hw
  have hvec : ∀ i, ∑ k, w i k • LB.lx k ∈ inputCode LB inp i := fun i =>
    Submodule.sum_mem _ fun k _ => by
      by_cases hk : inp i k = true
      · exact Submodule.smul_mem _ _
          (Submodule.mem_sup_right (Submodule.subset_span ⟨k, hk, rfl⟩))
      · rw [hw i k (by simpa using hk), zero_smul]
        exact Submodule.zero_mem _
  have hvec' : ∀ i, ∑ k, w i k • LB.lx k ∈ (hgpEngineCode H).C_Z.dual := fun i =>
    (isLogicalCSS_inputCode LB inp i).2 (hvec i)
  let y : Fin B → LogX H := fun b =>
    if h : (b : ℕ) < 2 * Np then Submodule.Quotient.mk ⟨_, hvec' ⟨b, h⟩⟩ else 0
  have hy : ∀ i, y (dataBlock hB i) = Submodule.Quotient.mk ⟨_, hvec' i⟩ := fun i => by
    simp [y, dataBlock]
  refine ⟨y, (mem_initReadSpace_iff_pairRead (injective_init hB)).2 ⟨fun j => ?_, fun b hb => ?_⟩,
    funext fun i => ?_⟩
  · refine ⟨Symp.mk (Sum.elim (∑ k, w (pairFst j) k • LB.lx k) (∑ k, w (pairSnd j) k • LB.lx k)) 0,
      ⟨⟨hvec _, hvec _⟩, by
        change (0 : Qb κ ι ⊕ Qb κ ι → F2) ∈ (initCode LB inp j).dual
        exact Submodule.zero_mem _⟩, ?_⟩
    rw [pairRead_apply, logRead_of_mem (v := halfL _) (hvec' (pairFst j)),
      logRead_of_mem (v := halfR _) (hvec' (pairSnd j)), initL, initR, hy, hy]
    rfl
  · refine dite_eq_right_iff.2 fun h => absurd h ?_
    intro h
    obtain ⟨j, hj | hj⟩ := exists_pair (⟨b, h⟩ : Fin (2 * Np))
    · exact (hb j).1 (Fin.ext (by simp [initL, dataBlock, ← hj]))
    · exact (hb j).2 (Fin.ext (by simp [initR, dataBlock, ← hj]))
  · rw [readData_apply, hy, logZRead_mk]
    funext k
    rw [dotProduct_comm]
    exact LB.sum_smul_dotProduct (w i) k

/-- **The ideal law of the compiled protocol is the output law of the logical CNOT circuit**: for
every chain without links whose gates are the compiled schedule, the Born law of its logical
circuit, with the logical actions of the compiled gates, on the logical CSS state of the initial
pairs, read by `logZRead` on the data blocks, is `cnotLaw inp C`. -/
theorem pushforward_readData_born (hCh : Ch.gate = tele hB hNp C)
    (hl : ∀ k, Ch.link k = none)
    (inp : Fin (2 * Np) → K → Bool) :
    pushforward (readData hB LB)
        (fun y => ‖LogicalCSS.permVec (Ch.logicalCirc (fun k => logMe (gate LB C k))
          (2 * (C.length + 1)))
          (LogicalCSS.cssVec (initReadSpace (logRead H) (initL hB) (initR hB)
            (initCode LB inp))) y‖ ^ 2) =
      cnotLaw inp C := by
  unfold cnotLaw
  rw [LogicalCSS.born_permVec_cssVec, LogicalCSS.pushforward_unifOn,
    LogicalCSS.born_permVec_cssVec]
  congr 1
  ext x
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := spare_eq_zero_of_mem hB LB hy
    obtain ⟨-, -, h3⟩ := logicalCirc_two_mul hB hNp LB C Ch hCh hl y h1 h2 _ le_rfl
    rw [List.take_of_length_le (by omega)] at h3
    exact ⟨_, readData_mem hB LB hy, h3.symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨y, hy, rfl⟩ := exists_readData_eq hB LB hw
    obtain ⟨h1, h2⟩ := spare_eq_zero_of_mem hB LB hy
    obtain ⟨-, -, h3⟩ := logicalCirc_two_mul hB hNp LB C Ch hCh hl y h1 h2 _ le_rfl
    rw [List.take_of_length_le (by omega)] at h3
    exact ⟨_, ⟨y, hy, rfl⟩, h3⟩

end Logical

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} [Fintype K]

/-- **The read-out points at the end**: the data blocks at the last round `T`. -/
def finData (T : ℕ) : Finset (Fin (T + 1) × Fin B) :=
  univ.image fun i : Fin (2 * Np) => (Fin.last T, dataBlock hB i)

/-- The data blocks at the last round are read-out points. -/
theorem mem_finData (T : ℕ) (i : Fin (2 * Np)) : (Fin.last T, dataBlock hB i) ∈ finData hB T :=
  mem_image_of_mem _ (mem_univ i)

/-- **The logical bits read at the end**: `logZRead` of every data block. -/
def readFin (LB : (hgpEngineCode H).LogicalBasis K) (T : ℕ) :
    (finData hB T → LogX H) → Fin (2 * Np) → K → F2 :=
  fun r i => logZRead LB (r ⟨_, mem_finData hB T i⟩)

/-- Reading the read-out points of a law on block values is reading its data blocks. -/
theorem pushforward_readFin (LB : (hgpEngineCode H).LogicalBasis K) (T : ℕ)
    (μ : (Fin B → LogX H) → ℝ) :
    pushforward (readFin hB LB T) (pushforward (fun y : Fin B → LogX H => fun x : finData hB T =>
      y x.1.2) μ) = pushforward (readData hB LB) μ := by
  rw [← pushforward_comp]
  rfl

omit [Fintype K] in
/-- The read-out points lie at the last round on blocks occupied at the end of the schedule. -/
theorem finData_occ (hNp : 0 < Np) (C : List (InBlockCnot (2 * Np) K)) (T : ℕ) :
    ∀ x ∈ finData hB T, x.1 = Fin.last T ∧
      schedOcc (tele hB hNp C) (initL hB) (initR hB) (2 * (C.length + 1)) x.2 = 1 := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  refine ⟨rfl, ?_⟩
  rw [schedOcc_even hB hNp C _ le_rfl]
  simp [dataBlock]

end CnotCompile

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower
  ExtractionSchedule SingleShotSpace ComposableFT

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- **The protocol of a logical CNOT circuit**: the protocol `F.protocol` of the family with the
compiled schedule, gates and initial pairs. -/
def cnotProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s) (S₀ βt W m B : ℕ)
    {K : Type} [Fintype K] (LB : (hgpEngineCode (F.H m)).LogicalBasis K) {Np : ℕ}
    (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B) (inp : Fin (2 * Np) → K → Bool)
    (C : List (InBlockCnot (2 * Np) K)) : CSSProtocol (F.H m) B (2 * (C.length + 1)) Np :=
  F.protocol s hs S₀ βt W m B _ Np (CnotCompile.tele hB hNp C) (CnotCompile.gate LB C)
    (CnotCompile.initL hB) (CnotCompile.initR hB) (CnotCompile.initCode LB inp)

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of in-block logical CNOT circuits with constant space overhead** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, for the circuits of this file): with the constants of
`constant_overhead_protocol_phys`, for every `W` from some point on there are a member `m` and a
number `B ≥ 4` of blocks with `W ≤ B k_m` logical qubits on at most `η W / R` physical qubits, such
that for every logical basis, every `Np` with `2 Np + 2 ≤ B`, every input pattern and every
in-block CNOT circuit `C` with `2 (|C| + 1) + Np ≤ W ^ βt`, the compiled protocol is well
scheduled, has syndrome-free initial pairs, admits physical data, has its read-out points at the
end on occupied blocks, satisfies `PhysGuarantee` with the bounds of
`constant_overhead_protocol_phys`, and the ideal law of `PhysBound` on the data blocks, read by
`logZRead`, is the output law `cnotLaw inp C` of the circuit. -/
theorem exists_protocol_of_cnotCircuit (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η)
    (βt : ℕ) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (W₀ : ℕ), ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧ 4 ≤ B ∧
        ∀ (K : Type) [Fintype K] [DecidableEq K] (LB : (hgpEngineCode (F.H m)).LogicalBasis K)
          (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B) (inp : Fin (2 * Np) → K → Bool)
          (Cc : List (InBlockCnot (2 * Np) K)), 2 * (Cc.length + 1) + Np ≤ W ^ βt →
          IsWellScheduled (CnotCompile.tele hB hNp Cc) (CnotCompile.initL hB)
            (CnotCompile.initR hB) ∧
          (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B LB hNp hB inp Cc).InitSynFree ∧
          Nonempty (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B LB hNp hB inp
            Cc).PhysData ∧
          (∀ x ∈ CnotCompile.finData hB (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B
              LB hNp hB inp Cc).rounds,
            x.1 = Fin.last _ ∧ schedOcc (CnotCompile.tele hB hNp Cc) (CnotCompile.initL hB)
              (CnotCompile.initR hB) (2 * (Cc.length + 1)) x.2 = 1) ∧
          (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B LB hNp hB inp Cc).PhysGuarantee
            (η / R * W) (C * (Nat.log 2 W + 1) ^ 13) (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ 13)
            (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          pushforward (CnotCompile.readFin hB LB
              (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B LB hNp hB inp Cc).rounds)
            (pushforward (fun y : Fin B → LogX (F.H m) =>
                fun x : CnotCompile.finData hB (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt
                  W m B LB hNp hB inp Cc).rounds => y x.1.2)
              fun y => ‖LogicalCSS.permVec
                ((F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B LB hNp hB inp
                  Cc).chain.logicalCirc
                  (fun j => logMe ((F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B LB hNp
                    hB inp Cc).gate j)) (2 * (Cc.length + 1)))
                (LogicalCSS.cssVec (initReadSpace (logRead (F.H m))
                  (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B LB hNp hB inp Cc).init₁
                  (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B LB hNp hB inp Cc).init₂
                  (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B LB hNp hB inp
                    Cc).initCode)) y‖ ^ 2) =
            cnotLaw inp Cc := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.constant_overhead_protocol_phys hη βt
  refine ⟨s, hs, pT, hpT, fun ε hε => ?_⟩
  obtain ⟨C, C', K₀, W₀, h2⟩ := h ε hε
  obtain ⟨W₁, hW₁⟩ := Filter.eventually_atTop.1
    (eventually_mul_log_sq_le (3 * K₀) (δ := 1 / 2) (by norm_num))
  refine ⟨C, C', max W₀ (max W₁ 2), fun W hW => ?_⟩
  have hW0 : W₀ ≤ W := le_of_max_le_left hW
  have hW1 : W₁ ≤ W := le_of_max_le_left (le_of_max_le_right hW)
  have hW2 : 2 ≤ W := le_of_max_le_right (le_of_max_le_right hW)
  obtain ⟨m, B, hk, hN, hBN, h3⟩ := h2 W hW0
  have hB4 : 4 ≤ B := by
    by_contra hB
    have hkN : (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ≤
        Fintype.card (Qb (κ m) (ι m)) := Nat.sub_le _ _
    have h1 : W ≤ 3 * (K₀ * (Nat.log 2 W + 1) ^ 2) :=
      hk.trans (Nat.mul_le_mul (by omega) (hkN.trans hN))
    have h1' : (W : ℝ) ≤ ((3 * (K₀ * (Nat.log 2 W + 1) ^ 2) : ℕ) : ℝ) := by exact_mod_cast h1
    have h4 := hW₁ W hW1
    have hW2' : (2 : ℝ) ≤ W := by exact_mod_cast hW2
    push_cast at h1' h4
    linarith
  refine ⟨m, B, hk, hBN, hB4, fun K _ _ LB Np hNp hB inp Cc hbud => ?_⟩
  obtain ⟨hd, g⟩ := h3 _ _ hbud (CnotCompile.tele hB hNp Cc) (CnotCompile.gate LB Cc)
    (CnotCompile.initL hB) (CnotCompile.initR hB) (CnotCompile.initCode LB inp)
  refine ⟨CnotCompile.isWellScheduled_tele hB hNp Cc,
    CSSProtocol.initSynFree_of_pairCode _ _ _ (fun _ => rfl)
      (fun _ => CnotCompile.isLogicalCSS_inputCode LB inp _)
      (fun _ => CnotCompile.isLogicalCSS_inputCode LB inp _),
    hd, CnotCompile.finData_occ hB hNp Cc _, g, ?_⟩
  rw [CnotCompile.pushforward_readFin]
  exact CnotCompile.pushforward_readData_born hB hNp LB Cc _ rfl (fun _ => rfl) inp

end SingleShotCSSFamily
