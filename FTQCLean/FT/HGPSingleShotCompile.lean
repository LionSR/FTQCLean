/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotPhysGuarantee
import FTQCLean.Stabilizer.CSSLogicalBasis

/-!
# Simulating logical CNOT circuits with the constant-overhead protocol

Gottesman (`arXiv:1310.2984v3`, Theorem 1) asserts that every sequential logical circuit has a
fault-tolerant simulation with constant space overhead whose output law is close to the output
law of the logical circuit. `SingleShotCSSFamily.constant_overhead_protocol_phys` bounds the law
of the physical circuit of a protocol of the family against the Born law of the logical circuit of
that protocol (`SingleShotCSS.CSSProtocol.PhysBound`). This file turns a logical circuit of a
fixed class into a protocol of the family and proves that this Born law, read out, is the output
law of the logical circuit.

The class: sequential circuits of logical controlled-NOT gates, each between two distinct logical
qubits of the data blocks, in one block or in two (`SingleShotCSS.LogicalCnot`), on `2 Np` data
blocks of `hgp(H, H)` with the logical qubits of a logical basis (`CSSCode.IsLogicalBasis`; every
CSS code has one, by `CSSCode.exists_logicalVectors` and `CSSCode.IsLogicalBasis.ofPairing`),
started from a product of logical `|0⟩` and `|+⟩` states (`inp i k = true` for `|+⟩`) and
measured at the end block by block, every block in the logical `Z` basis or in the logical `X`
basis. Its output law `SingleShotCSS.cnotLaw inp bas C` is the Born law of the permutation
`SingleShotCSS.cnotCirc C` of the logical bits applied to the logical CSS state
`SingleShotCSS.inputSpace inp`, block `i` measured in the basis `bas i`
(`LogicalCSS.mixedAmp`). The logical outcomes of a block are read from the logical read-outs of
the protocol by the logical basis: `SingleShotCSS.logZRead` (the bits `lz k ⬝ c`) after a
measurement in the `Z` basis and `SingleShotCSS.logXRead` (the bits `lx k ⬝ a`) after a
measurement in the `X` basis; the pairing of the read-outs becomes the dot product of the bits
(`SingleShotCSS.logPair_eq_dotProduct`).

Every logical CNOT is first written as a list of steps (`SingleShotCSS.LogicalCnot.steps`), each
a logical CNOT within one block or the transversal CNOT between two blocks
(`SingleShotCSS.CnotStep`; Gottesman §6, line 439: a transversal CNOT between two blocks of a CSS
code is a logical CNOT between corresponding logical qubits). Between two blocks `a ≠ b` the CNOT
from qubit `i` of `a` to qubit `j ≠ i` of `b` is the transversal CNOT, the in-block CNOT from `i`
to `j` on `a`, the transversal CNOT and the in-block CNOT again (`SingleShotCSS.crossSteps`);
from qubit `i` to qubit `i` it is the same through another qubit `k` of `a`
(`SingleShotCSS.sameSteps`), or the transversal CNOT alone when `i` is the only logical qubit.
A logical CNOT takes at most ten steps.

The compiled protocol (`SingleShotCSSFamily.cnotProtocol`) holds data block `i` on block `i`,
initialised in the pairs `(2 j, 2 j + 1)` by the pair code of the two input states, and keeps the
blocks `2 Np` and `2 Np + 1` free. Step `n` takes two protocol steps: its block is teleported
through the ancilla of its in-block CNOT, or of the identity for a transversal CNOT, onto block
`2 Np + 1` (Gottesman §6, lines 441–443), then teleported back through an encoded Bell pair,
followed by the link of the transversal CNOT between the two data blocks, if any. A final
identity step on block `0` makes the number of protocol steps positive.

## Main definitions

* `SingleShotCSS.LogicalCnot`, `SingleShotCSS.cnotCirc`, `SingleShotCSS.inputSpace`,
  `SingleShotCSS.bitPair`, `SingleShotCSS.cnotLaw`: logical CNOT circuits and their output laws.
* `SingleShotCSS.InBlockCnot`, `SingleShotCSS.CnotStep`, `SingleShotCSS.stepCirc`,
  `SingleShotCSS.LogicalCnot.steps`: the steps of the compiled circuits.
* `SingleShotCSS.logZRead`, `SingleShotCSS.logXRead`: the logical `Z` and `X` read-outs of a
  logical basis on `C_Z^⊥ / C_X` and on `C_X^⊥ / C_Z`.
* `SingleShotCSS.CnotCompile.tele`, `SingleShotCSS.CnotCompile.link`,
  `SingleShotCSS.CnotCompile.gate`, `SingleShotCSS.CnotCompile.initCode`: the schedule, links,
  gates and initial pairs of the compiled protocol; `SingleShotCSSFamily.cnotProtocol`: the
  compiled protocol.

## Main statements

* `SingleShotCSS.stepCirc_flatMap_steps`: the steps of a circuit act as the circuit.
* `SingleShotCSS.CnotCompile.isWellScheduled_tele`: the compiled schedule is well formed.
* `SingleShotCSS.CnotCompile.map_readData_logicalCirc`: the logical subspace of the compiled
  protocol at the end, read on the data blocks, is the input subspace after the steps.
* `SingleShotCSS.CnotCompile.pushforward_readPairData_born`: the Born law of the logical circuit
  of the compiled protocol in any final bases, read by `logZRead` and `logXRead` on the data
  blocks, is the Born law of the steps in the same bases.
* `SingleShotCSSFamily.exists_protocol_of_cnotCircuit`: for every circuit of the class within the
  budget, the compiled protocol is well scheduled, has syndrome-free initial pairs, satisfies
  `PhysGuarantee`, and for every choice `fb` of the final bases the ideal law of `PhysBound`,
  read by `logZRead` and `logXRead` on the data blocks, is `cnotLaw inp (fb ∘ dataBlock) C`.

**Scope restriction (CNOT circuits, `|0⟩`/`|+⟩` product inputs, tower budget):**
the logical circuits are those above, a strict subclass of the sequential circuits of Gottesman's
Theorem 1 (only logical CNOT gates). The circuit acts on the `2 Np k` logical qubits of
`2 Np ≤ B - 2` data blocks, which can be chosen to be at least `W - 3 k` of the `W ≤ B k` logical
qubits; the at most `20 |C| + 2` gate towers and the `Np` initial towers must satisfy
`20 |C| + 2 + Np ≤ W ^ βt`. The restrictions of `constant_overhead_protocol_phys` stated in
`FTQCLean/FT/HGPSingleShotPhysGuarantee.lean` apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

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

/-- The action of an in-block CNOT on one logical bit. -/
theorem bits_apply_apply (g : InBlockCnot Bd K) (x : Fin Bd → K → F2) (i : Fin Bd) (k : K) :
    g.bits x i k = if i = g.blk ∧ k = g.tgt then x i k + x g.blk g.ctrl else x i k := by
  rw [bits_apply]
  by_cases hi : i = g.blk
  · subst hi
    by_cases hk : k = g.tgt
    · subst hk
      simp [cnotLin_apply]
    · simp [cnotLin_apply, hk]
  · simp [hi]

end InBlockCnot

/-- **A step of a compiled CNOT circuit**: a logical controlled-NOT within one block, or the
transversal CNOT from block `a` to block `b`, which applies the logical controlled-NOT from every
logical qubit of `a` to the same logical qubit of `b` (Gottesman `arXiv:1310.2984v3`, §6,
line 439). -/
inductive CnotStep (Bd : ℕ) (K : Type) where
  /-- A logical controlled-NOT within one block. -/
  | inBlock (g : InBlockCnot Bd K)
  /-- The transversal CNOT from block `a` to block `b`. -/
  | trans (a b : Fin Bd) (hab : a ≠ b)

namespace CnotStep

variable {Bd : ℕ} {K : Type}

/-- The block teleported by a step: the block of an in-block CNOT, the control block of a
transversal CNOT. -/
def blk : CnotStep Bd K → Fin Bd
  | inBlock g => g.blk
  | trans a _ _ => a

/-- The control and target blocks of the transversal CNOT of a step, if any. -/
def link : CnotStep Bd K → Option (Fin Bd × Fin Bd)
  | inBlock _ => none
  | trans a b _ => some (a, b)

/-- The two blocks of a transversal CNOT are distinct. -/
theorem link_ne : ∀ (s : CnotStep Bd K) (e : Fin Bd × Fin Bd), s.link = some e → e.1 ≠ e.2
  | inBlock _, _, h => nomatch h
  | trans _ _ hab, _, h => by
    cases h
    exact hab

variable [DecidableEq K]

/-- **The action of a step on the logical bits.** -/
def bits : CnotStep Bd K → (Fin Bd → K → F2) ≃ₗ[F2] (Fin Bd → K → F2)
  | inBlock g => g.bits
  | trans a b hab => LinearEquiv.ofInvolutive (TeleChain.linkLin false (a, b))
      (TeleChain.linkLin_involutive false (e := (a, b)) hab)

/-- The action of a transversal CNOT on one logical bit. -/
theorem bits_trans_apply (a b : Fin Bd) (hab : a ≠ b) (x : Fin Bd → K → F2) (i : Fin Bd)
    (k : K) : (trans a b hab).bits x i k = if i = b then x i k + x a k else x i k := by
  have e : (trans a b hab).bits x = TeleChain.linkAdd false (a, b) x := rfl
  rw [e]
  simp only [TeleChain.linkAdd, TeleChain.linkPair, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

/-- The action of an in-block step on one logical bit. -/
theorem bits_inBlock_apply (g : InBlockCnot Bd K) (x : Fin Bd → K → F2) (i : Fin Bd) (k : K) :
    (inBlock g).bits x i k = if i = g.blk ∧ k = g.tgt then x i k + x g.blk g.ctrl else x i k :=
  g.bits_apply_apply x i k

end CnotStep

/-- **A logical controlled-NOT** between two distinct logical qubits of the data blocks
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and §6, lines 439–443): from the logical qubit `ctrl`
of block `cblk` to the logical qubit `tgt` of block `tblk`. -/
structure LogicalCnot (Bd : ℕ) (K : Type) where
  /-- The block of the control. -/
  cblk : Fin Bd
  /-- The control qubit. -/
  ctrl : K
  /-- The block of the target. -/
  tblk : Fin Bd
  /-- The target qubit. -/
  tgt : K
  /-- The control and the target are distinct. -/
  ne : (cblk, ctrl) ≠ (tblk, tgt)

namespace LogicalCnot

variable {Bd : ℕ} {K : Type} [DecidableEq K]

/-- **The action of a logical CNOT on the logical bits**:
`x ↦ x + x_{cblk, ctrl} e_{tblk, tgt}`. -/
def bits (g : LogicalCnot Bd K) : (Fin Bd → K → F2) ≃ₗ[F2] (Fin Bd → K → F2) :=
  cnotEquiv (f := LinearMap.proj g.ctrl ∘ₗ LinearMap.proj g.cblk)
    (t := Pi.single g.tblk (Pi.single g.tgt 1)) (by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval]
      by_cases h : g.cblk = g.tblk
      · have hk : g.ctrl ≠ g.tgt := fun hk => g.ne (Prod.ext h hk)
        rw [h, Pi.single_eq_same, Pi.single_eq_of_ne hk]
      · rw [Pi.single_eq_of_ne h, Pi.zero_apply])

/-- The action of a logical CNOT on one logical bit. -/
theorem bits_apply (g : LogicalCnot Bd K) (x : Fin Bd → K → F2) (i : Fin Bd) (k : K) :
    g.bits x i k = if i = g.tblk ∧ k = g.tgt then x i k + x g.cblk g.ctrl else x i k := by
  rw [bits, ← LinearEquiv.coe_toLinearMap, cnotEquiv_toLinearMap, cnotLin_apply]
  by_cases hi : i = g.tblk
  · subst hi
    by_cases hk : k = g.tgt
    · subst hk
      simp
    · simp [hk]
  · simp [hi]

end LogicalCnot

section Circuit

variable {Bd : ℕ} {K : Type} [DecidableEq K]

/-- **The action of a list of steps on the logical bits**, applied in order. -/
def stepCirc : List (CnotStep Bd K) → (Fin Bd → K → F2) ≃ₗ[F2] (Fin Bd → K → F2)
  | [] => LinearEquiv.refl F2 _
  | s :: l => s.bits.trans (stepCirc l)

/-- The action of a concatenation of lists of steps. -/
theorem stepCirc_append (l₁ l₂ : List (CnotStep Bd K)) (x : Fin Bd → K → F2) :
    stepCirc (l₁ ++ l₂) x = stepCirc l₂ (stepCirc l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons s l ih => exact ih (s.bits x)

/-- The action on the logical bits of an optional step; `none` acts as the identity. -/
def optBits : Option (CnotStep Bd K) → (Fin Bd → K → F2) ≃ₗ[F2] (Fin Bd → K → F2)
  | none => LinearEquiv.refl F2 _
  | some s => s.bits

/-- The first `n + 1` steps are step `n` after the first `n`. -/
theorem stepCirc_take_succ (C : List (CnotStep Bd K)) (n : ℕ) (x : Fin Bd → K → F2) :
    stepCirc (C.take (n + 1)) x = optBits C[n]? (stepCirc (C.take n) x) := by
  rw [List.take_add_one, stepCirc_append]
  cases C[n]? <;> rfl

/-- **The logical CNOT circuit** of a list of logical CNOTs: their actions on the logical bits,
applied in order. -/
def cnotCirc : List (LogicalCnot Bd K) → (Fin Bd → K → F2) ≃ₗ[F2] (Fin Bd → K → F2)
  | [] => LinearEquiv.refl F2 _
  | g :: C => g.bits.trans (cnotCirc C)

/-- Close an identity of sums of bits in `F2` in which every summand occurs once on one side
and the others cancel in pairs. -/
local macro "f2_cancel" : tactic =>
  `(tactic| (ring_nf; simp only [show (2 : F2) = 0 from rfl, show (3 : F2) = 1 from rfl,
    show (4 : F2) = 0 from rfl, mul_zero, mul_one, add_zero, zero_add]))

/-- **The steps of a logical CNOT between two blocks**, from qubit `i` of block `a` to qubit
`j ≠ i` of block `b ≠ a`: the transversal CNOT from `a` to `b`, the in-block CNOT from `i` to `j`
on `a`, the transversal CNOT again and the in-block CNOT again. The two transversal CNOTs add
block `a` before and after the change of its qubit `j` to block `b`, so that only qubit `i` of
`a` is added, to qubit `j` of `b`. -/
def crossSteps (a b : Fin Bd) (hab : a ≠ b) (i j : K) (hij : i ≠ j) : List (CnotStep Bd K) :=
  [.trans a b hab, .inBlock ⟨a, i, j, hij⟩, .trans a b hab, .inBlock ⟨a, i, j, hij⟩]

/-- In `F2` adding a bit twice is adding nothing. -/
private theorem f2_add_add_self (u v : F2) : u + v + v = u := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The steps `crossSteps` act as the logical CNOT from qubit `i` of `a` to qubit `j` of `b`. -/
theorem stepCirc_crossSteps (a b : Fin Bd) (hab : a ≠ b) (i j : K) (hij : i ≠ j)
    (x : Fin Bd → K → F2) (c : Fin Bd) (k : K) :
    stepCirc (crossSteps a b hab i j hij) x c k =
      if c = b ∧ k = j then x c k + x a i else x c k := by
  simp only [crossSteps, stepCirc, LinearEquiv.trans_apply, LinearEquiv.refl_apply,
    CnotStep.bits_trans_apply, CnotStep.bits_inBlock_apply]
  split_ifs <;> subst_vars <;>
  simp_all only [and_false, and_self, and_true, false_and, implies_true, ne_eq, not_and,
    not_false_eq_true, not_true_eq_false, true_and] <;>
  f2_cancel

/-- **The steps of a logical CNOT between two blocks and one qubit** `i`, from block `a` to block
`b ≠ a`, through another qubit `k ≠ i`: the in-block CNOT from `i` to `k` on `a`, the steps
`crossSteps` from qubit `k` of `a` to qubit `i` of `b`, the in-block CNOT again and `crossSteps`
again. The first pass adds the old and the new value of qubit `k` of `a` to qubit `i` of `b`, the
second the old value only. -/
def sameSteps (a b : Fin Bd) (hab : a ≠ b) (i k : K) (hk : k ≠ i) : List (CnotStep Bd K) :=
  [.inBlock ⟨a, i, k, hk.symm⟩] ++ crossSteps a b hab k i hk ++
    ([.inBlock ⟨a, i, k, hk.symm⟩] ++ crossSteps a b hab k i hk)

/-- The steps `sameSteps` act as the logical CNOT from qubit `i` of `a` to qubit `i` of `b`. -/
theorem stepCirc_sameSteps (a b : Fin Bd) (hab : a ≠ b) (i k' : K) (hk : k' ≠ i)
    (x : Fin Bd → K → F2) (c : Fin Bd) (k : K) :
    stepCirc (sameSteps a b hab i k' hk) x c k =
      if c = b ∧ k = i then x c k + x a i else x c k := by
  simp only [sameSteps, stepCirc_append, stepCirc_crossSteps, stepCirc, LinearEquiv.trans_apply,
    LinearEquiv.refl_apply, CnotStep.bits_inBlock_apply]
  split_ifs <;>
  simp_all only [and_self, and_true, implies_true, ne_eq, not_and, not_false_eq_true,
    not_true_eq_false, true_and] <;>
  f2_cancel

variable [Fintype K]

/-- **The steps of a logical CNOT**: one in-block CNOT within one block; `crossSteps` between
two blocks and two qubits `i ≠ j`; `sameSteps` through another qubit between two blocks and one
qubit, or the transversal CNOT when that qubit is the only logical qubit. -/
noncomputable def LogicalCnot.steps (g : LogicalCnot Bd K) : List (CnotStep Bd K) :=
  if h : g.cblk = g.tblk then [.inBlock ⟨g.cblk, g.ctrl, g.tgt, fun e => g.ne (Prod.ext h e)⟩]
  else if hk : g.ctrl = g.tgt then
    if hK : ∃ k, k ≠ g.tgt then sameSteps g.cblk g.tblk h g.tgt hK.choose hK.choose_spec
    else [.trans g.cblk g.tblk h]
  else crossSteps g.cblk g.tblk h g.ctrl g.tgt hk

/-- A logical CNOT takes at most ten steps. -/
theorem LogicalCnot.length_steps_le (g : LogicalCnot Bd K) : g.steps.length ≤ 10 := by
  unfold LogicalCnot.steps
  split_ifs <;> simp [crossSteps, sameSteps]

/-- **The steps of a logical CNOT act as the logical CNOT.** -/
theorem LogicalCnot.stepCirc_steps (g : LogicalCnot Bd K) (x : Fin Bd → K → F2) :
    stepCirc g.steps x = g.bits x := by
  funext c k
  rw [LogicalCnot.bits_apply]
  obtain ⟨cb, i, tb, j, hne⟩ := g
  by_cases h : cb = tb
  · subst h
    simp only [LogicalCnot.steps, ↓reduceDIte, stepCirc, LinearEquiv.trans_apply,
      LinearEquiv.refl_apply, CnotStep.bits_inBlock_apply]
  · by_cases hij : i = j
    · subst hij
      by_cases hK : ∃ k', k' ≠ i
      · simp only [LogicalCnot.steps, h, hK, ↓reduceDIte]
        rw [stepCirc_sameSteps]
      · have hall : ∀ k', k' = i := fun k' => by_contra fun hki => hK ⟨k', hki⟩
        simp only [LogicalCnot.steps, h, hK, ↓reduceDIte, stepCirc, LinearEquiv.trans_apply,
          LinearEquiv.refl_apply, CnotStep.bits_trans_apply]
        by_cases hc : c = tb
        · simp [hc, hall k]
        · simp [hc]
    · simp only [LogicalCnot.steps, h, hij, ↓reduceDIte]
      rw [stepCirc_crossSteps]

/-- **The compiled steps of a logical CNOT circuit act as the circuit.** -/
theorem stepCirc_flatMap_steps (C : List (LogicalCnot Bd K)) :
    stepCirc (C.flatMap LogicalCnot.steps) = cnotCirc C := by
  refine LinearEquiv.ext fun x => ?_
  induction C generalizing x with
  | nil => rfl
  | cons g C ih =>
    rw [List.flatMap_cons, stepCirc_append, g.stepCirc_steps]
    exact ih (g.bits x)

/-- A logical CNOT circuit compiles to at most ten steps per gate. -/
theorem length_flatMap_steps_le (C : List (LogicalCnot Bd K)) :
    (C.flatMap LogicalCnot.steps).length ≤ 10 * C.length := by
  induction C with
  | nil => simp
  | cons g C ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := g.length_steps_le
    omega

/-- **The logical input state** as a subspace of logical bit strings: the strings vanishing on the
logical qubits prepared in `|0⟩` (`inp i k = false`). Its logical CSS state is the product of the
`|0⟩` and `|+⟩` states. -/
def inputSpace (inp : Fin Bd → K → Bool) : Submodule F2 (Fin Bd → K → F2) :=
  Submodule.pi Set.univ fun i => Submodule.pi {k | inp i k = false} fun _ => ⊥

omit [DecidableEq K] [Fintype K] in
/-- Membership in the input subspace, coordinatewise. -/
theorem mem_inputSpace {inp : Fin Bd → K → Bool} {x : Fin Bd → K → F2} :
    x ∈ inputSpace inp ↔ ∀ i k, inp i k = false → x i k = 0 := by
  simp [inputSpace, Submodule.mem_pi]

/-- **The dot product of the logical bits of one block**: it pairs the outcomes of a measurement
of the logical qubits in the `Z` basis with those in the `X` basis. -/
def bitPair (K : Type) [Fintype K] : (K → F2) →ₗ[F2] (K → F2) →ₗ[F2] F2 :=
  LinearMap.mk₂ F2 (· ⬝ᵥ ·) (fun _ _ _ => add_dotProduct _ _ _)
    (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => dotProduct_add _ _ _)
    (fun _ _ _ => dotProduct_smul _ _ _)

omit [DecidableEq K] in
/-- The dot product of logical bits is nondegenerate on the left. -/
theorem bitPair_nondeg_left (x : K → F2) (h : ∀ y, bitPair K x y = 0) : x = 0 :=
  funext fun k => by classical simpa [bitPair, dotProduct_single] using h (Pi.single k 1)

omit [DecidableEq K] in
/-- The dot product of logical bits is nondegenerate on the right. -/
theorem bitPair_nondeg_right (y : K → F2) (h : ∀ x, bitPair K x y = 0) : y = 0 :=
  funext fun k => by classical simpa [bitPair, single_dotProduct] using h (Pi.single k 1)

/-- **The output law of a logical CNOT circuit**: the Born law of the circuit `cnotCirc C` applied
to the logical CSS state of `inputSpace inp`, every block `i` measured in the logical `Z` basis
(`bas i = false`, with the outcome in the first component) or in the logical `X` basis
(`bas i = true`, with the outcome in the second component), the outcomes of the two bases paired
by the dot product (`LogicalCSS.mixedAmp`). -/
noncomputable def cnotLaw (inp : Fin Bd → K → Bool) (bas : Fin Bd → Bool)
    (C : List (LogicalCnot Bd K)) : (Fin Bd → (K → F2) × (K → F2)) → ℝ :=
  fun y => ‖LogicalCSS.mixedAmp (bitPair K) bas
    (LogicalCSS.permVec (cnotCirc C) (LogicalCSS.cssVec (inputSpace inp))) y‖ ^ 2

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-- **The logical `Z` read-out of a logical basis** on the logical `X` space `C_Z^⊥ / C_X`: the
class of `c` gives the bits `lz k ⬝ c`. -/
def logZRead {lx lz : K → Qb κ ι → F2} (LB : (hgpEngineCode H).IsLogicalBasis lx lz) :
    LogX H →ₗ[F2] (K → F2) :=
  Submodule.liftQ _ (zReadoutX lz ∘ₗ (hgpEngineCode H).C_Z.dual.subtype) fun c hc => by
    rw [LinearMap.mem_ker]
    funext k
    change lz k ⬝ᵥ (c : Qb κ ι → F2) = 0
    rw [dotProduct_comm]
    exact LB.dotProduct_lz_eq_zero hc k

omit [DecidableEq K] in
/-- The logical `Z` read-out of a class. -/
theorem logZRead_mk {lx lz : K → Qb κ ι → F2} (LB : (hgpEngineCode H).IsLogicalBasis lx lz)
    (c : ↥(hgpEngineCode H).C_Z.dual) :
    logZRead LB (Submodule.Quotient.mk c) = fun k => lz k ⬝ᵥ (c : Qb κ ι → F2) :=
  rfl

/-- **The logical `X` read-out of a logical basis** on the logical `Z` space `C_X^⊥ / C_Z`: the
class of `a` gives the bits `lx k ⬝ a`. -/
def logXRead {lx lz : K → Qb κ ι → F2} (LB : (hgpEngineCode H).IsLogicalBasis lx lz) :
    LogZ H →ₗ[F2] (K → F2) :=
  Submodule.liftQ _ (zReadoutX lx ∘ₗ (hgpEngineCode H).C_X.dual.subtype) fun a ha => by
    rw [LinearMap.mem_ker]
    funext k
    exact (dotProduct_comm _ _).trans (LB.dotProduct_lx_eq_zero ha k)

omit [DecidableEq K] in
/-- The logical `X` read-out of a class. -/
theorem logXRead_mk {lx lz : K → Qb κ ι → F2} (LB : (hgpEngineCode H).IsLogicalBasis lx lz)
    (a : ↥(hgpEngineCode H).C_X.dual) :
    logXRead LB (Submodule.Quotient.mk a) = fun k => lx k ⬝ᵥ (a : Qb κ ι → F2) :=
  rfl

omit [DecidableEq K] in
/-- **The pairing of the two logical read-outs is the dot product of the logical bits**: for
`c ∈ C_Z^⊥` and `a ∈ C_X^⊥`, `c ⬝ a = ∑_k (lz k ⬝ c) (lx k ⬝ a)`, since `c` is
`∑_k (c ⬝ lz k) lx k` up to an `X` stabilizer (`CSSCode.IsLogicalBasis.sub_sum_mem`). -/
theorem logPair_eq_dotProduct {lx lz : K → Qb κ ι → F2}
    (LB : (hgpEngineCode H).IsLogicalBasis lx lz) (x : LogX H)
    (y : LogZ H) : logPair H x y = logZRead LB x ⬝ᵥ logXRead LB y := by
  induction x using Submodule.Quotient.induction_on with
  | _ c =>
  induction y using Submodule.Quotient.induction_on with
  | _ a =>
  rw [logPair_mk, logZRead_mk, logXRead_mk]
  have h := LinearCode.mem_dual.1 a.property _ (LB.sub_sum_mem c.property)
  rw [sub_dotProduct, sub_eq_zero, sum_dotProduct] at h
  refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
  simp only [smul_dotProduct, smul_eq_mul, dotProduct_comm (c : Qb κ ι → F2)]

omit [DecidableEq K] in
/-- Every string of logical bits is the logical `X` read-out of a class: the class of
`∑_k w k • lz k`. -/
theorem exists_logXRead_eq {lx lz : K → Qb κ ι → F2}
    (LB : (hgpEngineCode H).IsLogicalBasis lx lz) (w : K → F2) :
    ∃ y, logXRead LB y = w :=
  ⟨Submodule.Quotient.mk ⟨∑ k, w k • lz k,
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (LB.lz_mem k)⟩, by
    rw [logXRead_mk]
    funext k
    rw [dotProduct_comm]
    exact LB.dual.sum_smul_dotProduct w k⟩

/-- **The logical CSS gate of an optional step** (Gottesman `arXiv:1310.2984v3`, §6, line 443):
for an in-block CNOT, `HGPCSSGate.logicalCnot` with the logical `X` operator of the target and
the logical `Z` operator of the control; the identity for a transversal CNOT, which is applied by
a link, and for `none`. -/
def cnotGate {lx lz : K → Qb κ ι → F2} (LB : (hgpEngineCode H).IsLogicalBasis lx lz) :
    Option (CnotStep Bd K) → HGPCSSGate H
  | some (.inBlock g) => HGPCSSGate.logicalCnot (LB.lx_mem g.tgt) (LB.lz_mem g.ctrl)
      (LB.dotProduct_of_ne g.tgt g.ctrl g.ctrl_ne_tgt.symm)
  | _ => HGPCSSGate.identity H

/-- The identity gate acts trivially on the logical `X` space. -/
theorem logMe_identity (x : LogX H) : logMe (HGPCSSGate.identity H) x = x := by
  induction x using Submodule.Quotient.induction_on with
  | _ c => rfl

/-- **The logical CNOT acts on the read logical bits as a controlled-NOT** from the control to the
target. -/
theorem logZRead_logMe_cnotGate {lx lz : K → Qb κ ι → F2}
    (LB : (hgpEngineCode H).IsLogicalBasis lx lz) (g : InBlockCnot Bd K)
    (x : LogX H) :
    logZRead LB (logMe (cnotGate LB (some (.inBlock g))) x) =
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

/-- The data block teleported by step `n` of the compiled circuit; block `0` after the last
step. -/
def blkAt (hNp : 0 < Np) (C : List (CnotStep (2 * Np) K)) (n : ℕ) : Fin (2 * Np) :=
  (C[n]?).elim ⟨0, by omega⟩ CnotStep.blk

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
def tele (C : List (CnotStep (2 * Np) K)) (k : Fin (2 * (C.length + 1))) : TeleGate B :=
  if (k : ℕ) % 2 = 0 then outGate hB (blkAt hNp C (k / 2)) else backGate hB (blkAt hNp C (k / 2))

/-- The even steps teleport out. -/
theorem tele_even (C : List (CnotStep (2 * Np) K)) {m : ℕ} (h : 2 * m < 2 * (C.length + 1)) :
    tele hB hNp C ⟨2 * m, h⟩ = outGate hB (blkAt hNp C m) := by
  simp [tele]

/-- The odd steps teleport back. -/
theorem tele_odd (C : List (CnotStep (2 * Np) K)) {m : ℕ}
    (h : 2 * m + 1 < 2 * (C.length + 1)) :
    tele hB hNp C ⟨2 * m + 1, h⟩ = backGate hB (blkAt hNp C m) := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp only [tele, h1, h2]
  rfl

/-- **The links of the compiled protocol**: after step `2 n + 1`, which returns the block of step
`n` of the compiled circuit, the transversal CNOT of that step between the blocks holding its two
data blocks, if it is a transversal CNOT; no link after the even steps. -/
def link (C : List (CnotStep (2 * Np) K)) (k : Fin (2 * (C.length + 1))) :
    Option (Fin B × Fin B) :=
  if (k : ℕ) % 2 = 0 then none
  else ((C[(k : ℕ) / 2]?).bind CnotStep.link).map fun e => (dataBlock hB e.1, dataBlock hB e.2)

/-- The two blocks of every link are distinct. -/
theorem link_ne (C : List (CnotStep (2 * Np) K)) (k : Fin (2 * (C.length + 1)))
    (e : Fin B × Fin B) (h : link hB C k = some e) : e.1 ≠ e.2 := by
  unfold link at h
  split_ifs at h
  rcases hc : C[(k : ℕ) / 2]? with _ | s
  · simp [hc] at h
  · rcases hs : s.link with _ | e'
    · simp [hc, hs] at h
    · simp only [hc, hs, Option.bind_some, Option.map_some, Option.some.injEq] at h
      subst h
      exact fun h' => s.link_ne e' hs (dataBlock_injective hB h')

/-- No link after the even steps. -/
theorem link_even (C : List (CnotStep (2 * Np) K)) {m : ℕ} (h : 2 * m < 2 * (C.length + 1)) :
    link hB C ⟨2 * m, h⟩ = none := by
  simp [link]

/-- The link after step `2 m + 1`: the transversal CNOT of step `m` of the compiled circuit. -/
theorem link_odd (C : List (CnotStep (2 * Np) K)) {m : ℕ}
    (h : 2 * m + 1 < 2 * (C.length + 1)) :
    link hB C ⟨2 * m + 1, h⟩ =
      ((C[m]?).bind CnotStep.link).map fun e => (dataBlock hB e.1, dataBlock hB e.2) := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp only [link, h1, h2]
  rfl

/-- The occupied blocks at the start: the data blocks. -/
theorem schedOcc_zero (C : List (CnotStep (2 * Np) K)) (i : Fin B) :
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
theorem schedOcc_odd (C : List (CnotStep (2 * Np) K)) {m : ℕ} (hm : m ≤ C.length)
    (heven : ∀ i : Fin B, schedOcc (tele hB hNp C) (initL hB) (initR hB) (2 * m) i =
      if (i : ℕ) < 2 * Np then 1 else 0) (i : Fin B) :
    schedOcc (tele hB hNp C) (initL hB) (initR hB) (2 * m + 1) i =
      if (i : ℕ) = 2 * Np + 1 then 1
      else if (i : ℕ) = blkAt hNp C m ∨ (i : ℕ) = 2 * Np then 0
      else if (i : ℕ) < 2 * Np then 1 else 0 := by
  rw [schedOcc_succ _ _ _ (by omega : 2 * m < 2 * (C.length + 1)), tele_even, heven]
  simp only [outGate, spare₁, spare₂, dataBlock, Fin.ext_iff]

/-- **After every even number of steps the occupied blocks are the data blocks.** -/
theorem schedOcc_even (C : List (CnotStep (2 * Np) K)) :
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

/-- **The compiled schedule is well formed**: distinct initial blocks, every step teleports an
occupied block through two free blocks, and the two blocks of every link are data blocks, occupied
after the step of the link. -/
theorem isWellScheduled_tele (C : List (CnotStep (2 * Np) K)) :
    IsWellScheduled (tele hB hNp C) (link hB C) (initL hB) (initR hB) := by
  refine ⟨injective_init hB, fun k => ?_, fun k e he => ?_⟩
  · obtain ⟨k, hk⟩ := k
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
  · obtain ⟨k, hk⟩ := k
    obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
    · rw [link_even] at he
      exact nomatch he
    · rw [link_odd] at he
      rcases hs : (C[m]?).bind CnotStep.link with _ | e'
      · simp [hs] at he
      · simp only [hs, Option.map_some, Option.some.injEq] at he
        subst he
        have e2 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
        simp only [e2, schedOcc_even hB hNp C (m + 1) (by omega), dataBlock]
        simp

section Logical

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} [Fintype K] [DecidableEq K] {lx lz : K → Qb κ ι → F2}
  (LB : (hgpEngineCode H).IsLogicalBasis lx lz)

/-- **The gates of the compiled protocol**: step `2 n` applies the logical CNOT of gate `n`
(`cnotGate`), step `2 n + 1` the identity. -/
def gate (C : List (CnotStep (2 * Np) K)) (k : Fin (2 * (C.length + 1))) : HGPCSSGate H :=
  if (k : ℕ) % 2 = 0 then cnotGate LB C[(k : ℕ) / 2]? else HGPCSSGate.identity H

omit [DecidableEq K] in
/-- The gates of the even steps. -/
theorem gate_even (C : List (CnotStep (2 * Np) K)) {m : ℕ} (h : 2 * m < 2 * (C.length + 1)) :
    gate LB C ⟨2 * m, h⟩ = cnotGate LB C[m]? := by
  simp [gate]

omit [DecidableEq K] in
/-- The gates of the odd steps. -/
theorem gate_odd (C : List (CnotStep (2 * Np) K)) {m : ℕ}
    (h : 2 * m + 1 < 2 * (C.length + 1)) :
    gate LB C ⟨2 * m + 1, h⟩ = HGPCSSGate.identity H := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  simp only [gate, h1]
  rfl

/-- **The input state of data block `i`** as a logical CSS state of one block: the `X`
stabilizers `C_X` and the logical `X` operators of the logical qubits prepared in `|+⟩`. -/
def inputCode (_LB : (hgpEngineCode H).IsLogicalBasis lx lz) (inp : Fin (2 * Np) → K → Bool)
    (i : Fin (2 * Np)) : LinearCode F2 (Qb κ ι) :=
  (hgpEngineCode H).C_X ⊔ Submodule.span F2 (lx '' {k | inp i k = true})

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
    (hc : c ∈ inputCode LB inp i) : lz k ⬝ᵥ c = 0 := by
  classical
  let f : (Qb κ ι → F2) →ₗ[F2] F2 := dotProductBilin F2 F2 (lz k)
  have hle : inputCode LB inp i ≤ LinearMap.ker f := by
    refine sup_le (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · rw [LinearMap.mem_ker]
      change lz k ⬝ᵥ x = 0
      rw [dotProduct_comm]
      exact LB.dotProduct_lz_eq_zero hx k
    · rintro _ ⟨k', hk', rfl⟩
      have hne : k ≠ k' := fun h => by subst h; simp_all
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change lz k ⬝ᵥ lx k' = 0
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

include hNp in
/-- **The logical effect of the two protocol steps of an optional step of the compiled
circuit**: the logical action of its gate on its block, then its transversal CNOT, if any. -/
noncomputable def twoSteps (o : Option (CnotStep (2 * Np) K)) (z : Fin B → LogX H) :
    Fin B → LogX H :=
  ((o.bind CnotStep.link).elim id fun e =>
      TeleChain.linkAdd false (dataBlock hB e.1, dataBlock hB e.2))
    (Function.update z (dataBlock hB (o.elim ⟨0, by omega⟩ CnotStep.blk))
      (logMe (cnotGate LB o) (z (dataBlock hB (o.elim ⟨0, by omega⟩ CnotStep.blk)))))

/-- **The two protocol steps of a step act on the logical bits as the step**, and keep `0` on the
free blocks. -/
theorem twoSteps_spec (o : Option (CnotStep (2 * Np) K)) (z : Fin B → LogX H)
    (h1 : z (spare₁ hB) = 0) (h2 : z (spare₂ hB) = 0) :
    twoSteps hB hNp LB o z (spare₁ hB) = 0 ∧ twoSteps hB hNp LB o z (spare₂ hB) = 0 ∧
      readData hB LB (twoSteps hB hNp LB o z) = optBits o (readData hB LB z) := by
  rcases o with _ | (g | ⟨a, b, hab⟩)
  · simp only [twoSteps, Option.bind_none, Option.elim_none, id, cnotGate, logMe_identity,
      Function.update_eq_self]
    exact ⟨h1, h2, rfl⟩
  · have hd := dataBlock_ne_spare hB g.blk
    simp only [twoSteps, Option.bind_some, CnotStep.link, Option.elim_none, Option.elim_some,
      CnotStep.blk, id]
    refine ⟨by rw [Function.update_of_ne (Ne.symm hd.1), h1],
      by rw [Function.update_of_ne (Ne.symm hd.2), h2], ?_⟩
    funext i
    simp only [readData_apply, optBits, CnotStep.bits, InBlockCnot.bits_apply]
    by_cases hi : i = g.blk
    · subst hi
      rw [Function.update_self, logZRead_logMe_cnotGate, ite_eq_left rfl]
    · rw [Function.update_of_ne (fun h => hi (dataBlock_injective hB h)), ite_eq_right hi]
  · have hd := dataBlock_ne_spare hB b
    simp only [twoSteps, Option.bind_some, CnotStep.link, Option.elim_some, CnotStep.blk,
      cnotGate, logMe_identity, Function.update_eq_self, TeleChain.linkAdd, TeleChain.linkPair,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨by rw [ite_eq_right (Ne.symm hd.1), h1], by rw [ite_eq_right (Ne.symm hd.2), h2], ?_⟩
    funext i k
    simp only [readData_apply, optBits, CnotStep.bits_trans_apply, TeleChain.linkAdd,
      TeleChain.linkPair, Bool.false_eq_true, ↓reduceIte, (dataBlock_injective hB).eq_iff]
    by_cases hi : i = b
    · rw [ite_eq_left hi, ite_eq_left hi, map_add, Pi.add_apply]
    · rw [ite_eq_right hi, ite_eq_right hi]

variable {T : ℕ} (C : List (CnotStep (2 * Np) K)) (Ch : TeleChain B T (2 * (C.length + 1)))

omit [DecidableEq K] in
/-- **Two protocol steps of the logical circuit of the compiled protocol** are `twoSteps` of
step `m` of the compiled circuit, when the second free block carries `0`. -/
theorem circStep_two (hCh : Ch.gate = tele hB hNp C) (hl : Ch.link = link hB C) {m : ℕ}
    (hm : m < C.length + 1) (z : Fin B → LogX H) (h2 : z (spare₂ hB) = 0) :
    Ch.circStep false (fun k => logMe (gate LB C k)) (2 * m + 1)
        (Ch.circStep false (fun k => logMe (gate LB C k)) (2 * m) z) =
      twoSteps hB hNp LB C[m]? z := by
  have hm0 : 2 * m < 2 * (C.length + 1) := by omega
  have hm1 : 2 * m + 1 < 2 * (C.length + 1) := by omega
  have hsw : TeleChain.swapStep (logMe (gate LB C ⟨2 * m + 1, hm1⟩)) (Ch.gate ⟨2 * m + 1, hm1⟩)
      (TeleChain.swapStep (logMe (gate LB C ⟨2 * m, hm0⟩)) (Ch.gate ⟨2 * m, hm0⟩) z) =
      Function.update z (dataBlock hB (blkAt hNp C m))
        (logMe (cnotGate LB C[m]?) (z (dataBlock hB (blkAt hNp C m)))) := by
    have hd := dataBlock_ne_spare hB (blkAt hNp C m)
    funext i
    simp only [TeleChain.swapStep_apply, hCh, tele_even, tele_odd, gate_even, gate_odd, outGate,
      backGate, logMe_identity, h2, map_zero, Function.update_apply]
    by_cases hi : i = dataBlock hB (blkAt hNp C m)
    · simp [hi]
    · by_cases hi2 : i = spare₂ hB
      · subst hi2
        simp only [hi, ↓reduceIte, h2, EmbeddingLike.map_eq_zero_iff, ite_eq_right_iff]
        exact fun h => absurd h hd.2
      · simp [hi, hi2]
  simp only [TeleChain.circStep, hm0, hm1, dite_true, LinearEquiv.trans_apply,
    TeleChain.linkStep_apply, TeleChain.linkApply, hl, link_even, link_odd, Option.elim_none]
  rw [hsw, twoSteps, blkAt]
  generalize (C[m]?).bind CnotStep.link = o
  cases o <;> rfl

/-- **The logical circuit of the compiled protocol simulates the compiled circuit**: after
`2 m` protocol steps the free blocks carry `0` and the logical bits of the data blocks are those
of the first `m` steps of the compiled circuit, from logical values vanishing on the free
blocks. -/
theorem logicalCirc_two_mul (hCh : Ch.gate = tele hB hNp C) (hl : Ch.link = link hB C)
    (y : Fin B → LogX H) (h1 : y (spare₁ hB) = 0) (h2 : y (spare₂ hB) = 0) :
    ∀ m, m ≤ C.length + 1 →
      Ch.logicalCirc false (fun k => logMe (gate LB C k)) (2 * m) y (spare₁ hB) = 0 ∧
      Ch.logicalCirc false (fun k => logMe (gate LB C k)) (2 * m) y (spare₂ hB) = 0 ∧
      readData hB LB (Ch.logicalCirc false (fun k => logMe (gate LB C k)) (2 * m) y) =
        stepCirc (C.take m) (readData hB LB y)
  | 0, _ => ⟨h1, h2, rfl⟩
  | m + 1, hm => by
    obtain ⟨ih1, ih2, ih3⟩ := logicalCirc_two_mul hCh hl y h1 h2 m (by omega)
    have e : Ch.logicalCirc false (fun k => logMe (gate LB C k)) (2 * (m + 1)) y =
        Ch.circStep false (fun k => logMe (gate LB C k)) (2 * m + 1)
          (Ch.circStep false (fun k => logMe (gate LB C k)) (2 * m)
            (Ch.logicalCirc false (fun k => logMe (gate LB C k)) (2 * m) y)) := rfl
    rw [e, circStep_two hB hNp LB C Ch hCh hl (by omega) _ ih2, stepCirc_take_succ, ← ih3]
    exact twoSteps_spec hB hNp LB C[m]? _ ih1 ih2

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
  have hvec : ∀ i, ∑ k, w i k • lx k ∈ inputCode LB inp i := fun i =>
    Submodule.sum_mem _ fun k _ => by
      by_cases hk : inp i k = true
      · exact Submodule.smul_mem _ _
          (Submodule.mem_sup_right (Submodule.subset_span ⟨k, hk, rfl⟩))
      · rw [hw i k (by simpa using hk), zero_smul]
        exact Submodule.zero_mem _
  have hvec' : ∀ i, ∑ k, w i k • lx k ∈ (hgpEngineCode H).C_Z.dual := fun i =>
    (isLogicalCSS_inputCode LB inp i).2 (hvec i)
  let y : Fin B → LogX H := fun b =>
    if h : (b : ℕ) < 2 * Np then Submodule.Quotient.mk ⟨_, hvec' ⟨b, h⟩⟩ else 0
  have hy : ∀ i, y (dataBlock hB i) = Submodule.Quotient.mk ⟨_, hvec' i⟩ := fun i => by
    simp [y, dataBlock]
  refine ⟨y, (mem_initReadSpace_iff_pairRead (injective_init hB)).2 ⟨fun j => ?_, fun b hb => ?_⟩,
    funext fun i => ?_⟩
  · refine ⟨Symp.mk (Sum.elim (∑ k, w (pairFst j) k • lx k) (∑ k, w (pairSnd j) k • lx k)) 0,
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

/-- **The logical subspace of the compiled protocol at the end, read on the data blocks, is the
input subspace after the compiled circuit**: the image under `readData` of the logical circuit of
the compiled protocol applied to the logical subspace of the initial pairs is `stepCirc C` of
`inputSpace inp`. -/
theorem map_readData_logicalCirc (hCh : Ch.gate = tele hB hNp C) (hl : Ch.link = link hB C)
    (inp : Fin (2 * Np) → K → Bool) :
    ((initReadSpace (logRead H) (initL hB) (initR hB) (initCode LB inp)).map
        (Ch.logicalCirc false (fun k => logMe (gate LB C k)) (2 * (C.length + 1))).toLinearMap).map
      (readData hB LB) = (inputSpace inp).map (stepCirc C).toLinearMap := by
  ext x
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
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

omit [DecidableEq K] in
/-- The two protocol steps of an optional step leave the blocks other than the data blocks
unchanged. -/
theorem twoSteps_offData (o : Option (CnotStep (2 * Np) K)) (z : Fin B → LogX H) {b : Fin B}
    (hb : ∀ i, dataBlock hB i ≠ b) : twoSteps hB hNp LB o z b = z b := by
  have hb' : ∀ i, b ≠ dataBlock hB i := fun i h => hb i h.symm
  rcases o with _ | (g | ⟨a, c, hac⟩) <;>
    simp [twoSteps, CnotStep.link, CnotStep.blk, TeleChain.linkAdd, TeleChain.linkPair, hb']

omit [DecidableEq K] in
/-- The logical circuit of the compiled protocol leaves the blocks other than the data blocks
unchanged, from logical values vanishing on the free blocks. -/
theorem logicalCirc_offData (hCh : Ch.gate = tele hB hNp C) (hl : Ch.link = link hB C)
    (y : Fin B → LogX H) (h1 : y (spare₁ hB) = 0) (h2 : y (spare₂ hB) = 0) {b : Fin B}
    (hb : ∀ i, dataBlock hB i ≠ b) :
    ∀ m, m ≤ C.length + 1 →
      Ch.logicalCirc false (fun k => logMe (gate LB C k)) (2 * m) y b = y b
  | 0, _ => rfl
  | m + 1, hm => by
    classical
    obtain ⟨-, ih2, -⟩ := logicalCirc_two_mul hB hNp LB C Ch hCh hl y h1 h2 m (by omega)
    have e : Ch.logicalCirc false (fun k => logMe (gate LB C k)) (2 * (m + 1)) y =
        Ch.circStep false (fun k => logMe (gate LB C k)) (2 * m + 1)
          (Ch.circStep false (fun k => logMe (gate LB C k)) (2 * m)
            (Ch.logicalCirc false (fun k => logMe (gate LB C k)) (2 * m) y)) := rfl
    rw [e, circStep_two hB hNp LB C Ch hCh hl (by omega) _ ih2, twoSteps_offData hB hNp LB _ _ hb]
    exact logicalCirc_offData hCh hl y h1 h2 hb m (by omega)

omit [DecidableEq K] in
/-- The initial logical values vanish on the blocks other than the data blocks. -/
theorem offData_of_mem {inp : Fin (2 * Np) → K → Bool} {y : Fin B → LogX H}
    (hy : y ∈ initReadSpace (logRead H) (initL hB) (initR hB) (initCode LB inp)) {b : Fin B}
    (hb : ∀ i, dataBlock hB i ≠ b) : y b = 0 :=
  ((mem_initReadSpace_iff_pairRead (injective_init hB)).1 hy).2 b fun _ => ⟨hb _, hb _⟩

/-- **The logical outcomes of the data blocks**: `logZRead` of the outcome of the `Z` basis and
`logXRead` of the outcome of the `X` basis, on every data block. -/
def readPairData : (Fin B → LogX H × LogZ H) →ₗ[F2] (Fin (2 * Np) → (K → F2) × (K → F2)) :=
  LinearMap.pi fun i => (logZRead LB).prodMap (logXRead LB) ∘ₗ LinearMap.proj (dataBlock hB i)

omit [DecidableEq K] in
/-- The logical outcomes of one data block. -/
theorem readPairData_apply (y : Fin B → LogX H × LogZ H) (i : Fin (2 * Np)) :
    readPairData hB LB y i =
      (logZRead LB (y (dataBlock hB i)).1, logXRead LB (y (dataBlock hB i)).2) :=
  rfl

/-- **The ideal law of the compiled protocol is the output law of the compiled circuit**: for
every chain whose gates and links are the compiled schedule and every choice `fb` of the final
bases of the blocks, the Born law of its logical circuit, with the logical actions of the
compiled gates, on the logical CSS state of the initial pairs, measured block by block in the
bases `fb` with the outcomes paired by `logPair`, and read by `logZRead` and `logXRead` on the
data blocks, is the Born law of `stepCirc C` on the logical CSS state of `inputSpace inp`,
measured in the bases `fb` of the data blocks with the outcomes paired by the dot product. -/
theorem pushforward_readPairData_born (hCh : Ch.gate = tele hB hNp C)
    (hl : Ch.link = link hB C) (inp : Fin (2 * Np) → K → Bool) (fb : Fin B → Bool) :
    pushforward (readPairData hB LB)
        (fun y => ‖LogicalCSS.mixedAmp (logPair H) fb
          (LogicalCSS.permVec (Ch.logicalCirc false (fun k => logMe (gate LB C k))
            (2 * (C.length + 1)))
          (LogicalCSS.cssVec (initReadSpace (logRead H) (initL hB) (initR hB)
            (initCode LB inp)))) y‖ ^ 2) =
      fun x => ‖LogicalCSS.mixedAmp (bitPair K) (fun i => fb (dataBlock hB i))
        (LogicalCSS.permVec (stepCirc C) (LogicalCSS.cssVec (inputSpace inp))) x‖ ^ 2 := by
  rw [LogicalCSS.norm_mixedAmp_permVec_cssVec_sq _ logPair_nondeg_left logPair_nondeg_right,
    LogicalCSS.norm_mixedAmp_permVec_cssVec_sq _ bitPair_nondeg_left bitPair_nondeg_right,
    LogicalCSS.pushforward_unifOn]
  congr 1
  have hcomm : (readPairData hB LB).comp (LogicalCSS.selLin fb) =
      (LogicalCSS.selLin fun i => fb (dataBlock hB i)).comp (readPairData hB LB) := by
    refine LinearMap.ext fun p => funext fun i => ?_
    simp only [LinearMap.comp_apply, readPairData_apply, LogicalCSS.selLin_apply,
      LogicalCSS.selPair]
    split_ifs <;> simp
  rw [← Submodule.map_comp, hcomm, Submodule.map_comp, ← map_readData_logicalCirc hB hNp LB C Ch
    hCh hl inp]
  congr 1
  have hoff : ∀ x ∈ (initReadSpace (logRead H) (initL hB) (initR hB) (initCode LB inp)).map
      (Ch.logicalCirc false (fun k => logMe (gate LB C k)) (2 * (C.length + 1))).toLinearMap,
      ∀ b, (∀ i, dataBlock hB i ≠ b) → x b = 0 := by
    rintro _ ⟨y, hy, rfl⟩ b hb
    obtain ⟨h1, h2⟩ := spare_eq_zero_of_mem hB LB hy
    rw [LinearEquiv.coe_toLinearMap, logicalCirc_offData hB hNp LB C Ch hCh hl y h1 h2 hb _ le_rfl]
    exact offData_of_mem hB LB hy hb
  have hsum : ∀ x ∈ (initReadSpace (logRead H) (initL hB) (initR hB) (initCode LB inp)).map
      (Ch.logicalCirc false (fun k => logMe (gate LB C k)) (2 * (C.length + 1))).toLinearMap,
      ∀ z : Fin B → LogZ H, LogicalCSS.piPair (logPair H) x z =
        LogicalCSS.piPair (bitPair K) (readData hB LB x)
          (fun i => logXRead LB (z (dataBlock hB i))) := by
    intro x hx z
    rw [LogicalCSS.piPair_apply, LogicalCSS.piPair_apply]
    refine (Fintype.sum_of_injective (dataBlock hB) (dataBlock_injective hB) _ _ (fun b hb => ?_)
      fun i => (logPair_eq_dotProduct LB _ _).symm).symm
    rw [hoff x hx b fun i h => hb ⟨i, h⟩, map_zero, LinearMap.zero_apply]
  apply le_antisymm
  · rintro _ ⟨p, ⟨hpx, hpz⟩, rfl⟩
    exact ⟨⟨LogicalCSS.xPart p, hpx, rfl⟩, LogicalCSS.mem_annih.2 fun _ ⟨x, hx, hxe⟩ =>
      hxe ▸ (hsum x hx (LogicalCSS.zPart p)).symm.trans (LogicalCSS.mem_annih.1 hpz x hx)⟩
  · rintro q ⟨⟨x, hx, hxq⟩, hqz⟩
    choose g hg using exists_logXRead_eq LB
    let z : Fin B → LogZ H := fun b => if h : (b : ℕ) < 2 * Np then g (q ⟨b, h⟩).2 else 0
    have hz : ∀ i, z (dataBlock hB i) = g (q i).2 := fun i => by simp [z, dataBlock]
    refine ⟨fun b => (x b, z b), ⟨hx, LogicalCSS.mem_annih.2 fun x' hx' => ?_⟩,
      funext fun i => ?_⟩
    · have e : (fun i => logXRead LB (LogicalCSS.zPart (fun b => (x b, z b)) (dataBlock hB i))) =
          LogicalCSS.zPart q := funext fun i => by
        simp only [LogicalCSS.zPart_apply, hz, hg]
      rw [hsum x' hx', e]
      exact LogicalCSS.mem_annih.1 hqz _ ⟨x', hx', rfl⟩
    · have h1 := congrFun hxq i
      rw [readData_apply, LogicalCSS.xPart_apply] at h1
      simp only [readPairData_apply, hz, hg, h1]

end Logical

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} [Fintype K]

/-- **The read-out points at the end**: the data blocks at the last round `T`. -/
def finData (T : ℕ) : Finset (Fin (T + 1) × Fin B) :=
  univ.image fun i : Fin (2 * Np) => (Fin.last T, dataBlock hB i)

/-- The data blocks at the last round are read-out points. -/
theorem mem_finData (T : ℕ) (i : Fin (2 * Np)) : (Fin.last T, dataBlock hB i) ∈ finData hB T :=
  mem_image_of_mem _ (mem_univ i)

/-- **The logical outcomes read at the end**: `logZRead` of the outcome of the `Z` basis and
`logXRead` of the outcome of the `X` basis of every data block. -/
def readPairFin {lx lz : K → Qb κ ι → F2} (LB : (hgpEngineCode H).IsLogicalBasis lx lz) (T : ℕ) :
    (finData hB T → LogX H × LogZ H) → Fin (2 * Np) → (K → F2) × (K → F2) :=
  fun r i => (logZRead LB (r ⟨_, mem_finData hB T i⟩).1, logXRead LB (r ⟨_, mem_finData hB T i⟩).2)

/-- Reading the read-out points of a law on block outcomes is reading its data blocks. -/
theorem pushforward_readPairFin {lx lz : K → Qb κ ι → F2}
    (LB : (hgpEngineCode H).IsLogicalBasis lx lz) (T : ℕ)
    (μ : (Fin B → LogX H × LogZ H) → ℝ) :
    pushforward (readPairFin hB LB T)
      (pushforward (fun y : Fin B → LogX H × LogZ H => fun x : finData hB T => y x.val.2) μ) =
        pushforward (readPairData hB LB) μ := by
  rw [← pushforward_comp]
  rfl

omit [Fintype K] in
/-- The read-out points lie at the last round on blocks occupied at the end of the schedule. -/
theorem finData_occ (hNp : 0 < Np) (C : List (CnotStep (2 * Np) K)) (T : ℕ) :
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
open FTQCLean.Tower.Steane (pairBudgetExp)

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- **The protocol of a logical CNOT circuit**: the protocol `F.protocol` of the family with the
schedule, links, gates and initial pairs compiled from the steps `LogicalCnot.steps` of the
circuit. -/
noncomputable def cnotProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt eT W m B : ℕ) {K : Type} [Fintype K] [DecidableEq K]
    {lx lz : K → Qb (κ m) (ι m) → F2} (LB : (hgpEngineCode (F.H m)).IsLogicalBasis lx lz)
    {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → K → Bool) (C : List (LogicalCnot (2 * Np) K)) :
    CSSProtocol (F.H m) B (2 * ((C.flatMap LogicalCnot.steps).length + 1)) Np :=
  F.protocol s hs S₀ βt eT W m B _ Np (CnotCompile.tele hB hNp (C.flatMap LogicalCnot.steps))
    (CnotCompile.link hB (C.flatMap LogicalCnot.steps))
    (CnotCompile.link_ne hB (C.flatMap LogicalCnot.steps))
    (CnotCompile.gate LB (C.flatMap LogicalCnot.steps))
    (CnotCompile.initL hB) (CnotCompile.initR hB) (CnotCompile.initCode LB inp)

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical CNOT circuits with constant space overhead** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, for the circuits of this file): with the constants of
`constant_overhead_protocol_phys`, chosen before the target `ε`, for every `ε > 0` and every `W`
from some point `W₀(ε)` on there are a member `m` and a number `B ≥ 4` of blocks with
`W ≤ B k_m` logical qubits on at most `η W / R` physical qubits, such that for every logical
basis, every `Np` with `2 Np + 2 ≤ B`, every input pattern and every circuit `C` of logical CNOTs
between arbitrary logical qubits of the data blocks with `20 |C| + 2 + Np ≤ W ^ βt`, the compiled
protocol, with the steps `S` of `C` (`LogicalCnot.steps`), is well scheduled, has syndrome-free
initial pairs, admits physical data, has its read-out points at the end on occupied blocks,
satisfies `PhysGuarantee` with the bounds of `constant_overhead_protocol_phys`, and for every choice
`fb` of the final bases of the blocks the ideal law of `PhysBound` on the data blocks, read by
`logZRead` after a measurement in the `Z` basis and by `logXRead` after a measurement in the `X`
basis, is the output law `cnotLaw inp (fb ∘ dataBlock) C` of the circuit, every data block measured
in its basis. -/
theorem exists_protocol_of_cnotCircuit (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ), ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧ 4 ≤ B ∧
        ∀ (K : Type) [Fintype K] [DecidableEq K] (lx lz : K → Qb (κ m) (ι m) → F2)
          (LB : (hgpEngineCode (F.H m)).IsLogicalBasis lx lz)
          (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B) (inp : Fin (2 * Np) → K → Bool)
          (Cc : List (LogicalCnot (2 * Np) K)), 20 * Cc.length + 2 + Np ≤ W ^ βt →
          IsWellScheduled (CnotCompile.tele hB hNp (Cc.flatMap LogicalCnot.steps))
            (CnotCompile.link hB (Cc.flatMap LogicalCnot.steps)) (CnotCompile.initL hB)
            (CnotCompile.initR hB) ∧
          (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B LB hNp hB inp
              Cc).InitSynFree ∧
          Nonempty (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B LB hNp hB
            inp Cc).PhysData ∧
          (∀ x ∈ CnotCompile.finData hB (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt
              pairBudgetExp W m B LB hNp hB inp Cc).rounds,
            x.1 = Fin.last _ ∧ schedOcc (CnotCompile.tele hB hNp (Cc.flatMap LogicalCnot.steps))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * ((Cc.flatMap LogicalCnot.steps).length + 1)) x.2 = 1) ∧
          (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B LB hNp hB inp
            Cc).PhysGuarantee
            (η / R * W) (C * (Nat.log 2 W + 1) ^ pairBudgetExp)
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ pairBudgetExp)
            (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          ∀ fb : Fin B → Bool, pushforward (CnotCompile.readPairFin hB LB
              (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B LB hNp hB inp
                  Cc).rounds)
            (pushforward (fun y : Fin B → LogX (F.H m) × LogZ (F.H m) =>
                fun x : CnotCompile.finData hB (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt
                  pairBudgetExp W m B LB hNp hB inp Cc).rounds => y x.val.2)
              fun y => ‖LogicalCSS.mixedAmp (logPair (F.H m)) fb (LogicalCSS.permVec
                ((F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B LB hNp hB inp
                  Cc).chain.logicalCirc false
                  (fun j => logMe (CnotCompile.gate LB (Cc.flatMap LogicalCnot.steps) j))
                  (2 * ((Cc.flatMap LogicalCnot.steps).length + 1)))
                (LogicalCSS.cssVec (initReadSpace (logRead (F.H m))
                  (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B LB hNp hB
                      inp Cc).init₁
                  (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B LB hNp hB
                      inp Cc).init₂
                  (CnotCompile.initCode LB inp)))) y‖ ^ 2) =
            cnotLaw inp (fun i => fb (CnotCompile.dataBlock hB i)) Cc := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.constant_overhead_protocol_phys hη
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h2⟩ := h βt
  obtain ⟨W₁, hW₁⟩ := Filter.eventually_atTop.1
    (eventually_mul_log_sq_le (3 * K₀) (δ := 1 / 2) (by norm_num))
  refine ⟨C, C', fun ε hε => ?_⟩
  obtain ⟨W₀, h2⟩ := SingleShotCSS.exists_threshold_of_scale h2 ε hε
  refine ⟨max W₀ (max W₁ 2), fun W hW => ?_⟩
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
  refine ⟨m, B, hk, hBN, hB4, fun K _ _ lx lz LB Np hNp hB inp Cc hbud => ?_⟩
  have hlen := length_flatMap_steps_le Cc
  obtain ⟨hd, g⟩ := h3 _ _ (by omega) (CnotCompile.tele hB hNp (Cc.flatMap LogicalCnot.steps))
    (CnotCompile.link hB (Cc.flatMap LogicalCnot.steps))
    (CnotCompile.link_ne hB (Cc.flatMap LogicalCnot.steps))
    (CnotCompile.gate LB (Cc.flatMap LogicalCnot.steps))
    (CnotCompile.initL hB) (CnotCompile.initR hB) (CnotCompile.initCode LB inp)
  refine ⟨CnotCompile.isWellScheduled_tele hB hNp _,
    CSSProtocol.initSynFree_of_pairCode _ _ _
      (CSSProtocol.scaf_cssPrep_natAdd (CnotCompile.gate LB _) (CnotCompile.initCode LB inp))
      (fun _ => CnotCompile.isLogicalCSS_inputCode LB inp _)
      (fun _ => CnotCompile.isLogicalCSS_inputCode LB inp _),
    hd, CnotCompile.finData_occ hB hNp _ _, g, fun fb => ?_⟩
  rw [CnotCompile.pushforward_readPairFin]
  refine (CnotCompile.pushforward_readPairData_born hB hNp LB _
    (F.cnotProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B LB hNp hB inp Cc).chain
        rfl rfl
    inp fb).trans ?_
  rw [stepCirc_flatMap_steps]
  rfl

end SingleShotCSSFamily
