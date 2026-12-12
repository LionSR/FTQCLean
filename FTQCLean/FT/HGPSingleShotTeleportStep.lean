/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotOverheadTowerNoise

/-!
# Chains of teleported gates on the single-shot engine

Gottesman (`arXiv:1310.2984v3`, Sections 6–7, eqs. (28)–(29)) performs a logical gate `U` on a
block by teleporting the block through an encoded ancilla pair `(I ⊗ U)|Φ⟩` prepared elsewhere:
the pair is placed on two fresh blocks, a transversal CNOT couples the data block to the first
ancilla block, both are measured transversally, and the second ancilla block carries `U` of the
data up to a Pauli correction read off the outcomes. This file writes a sequence of such steps as
a circuit of the single-shot engine of `FTQCLean/FT/HGPSingleShotTeleport.lean`:

* `SingleShotBlocks.TeleGate`: one teleported gate, given by the data block and the two ancilla
  blocks.
* `SingleShotBlocks.TeleChain`: `Nt` teleported gates run one after the other after `o` steps
  without gates (`TeleChain.off`, the steps in which the initial pairs are injected and wait,
  error-corrected; Gottesman `arXiv:1310.2984v3`, Section 7, line 517), gate `k` in the rounds
  `t₀ + g k, …, t₀ + g k + g - 1` of period `g ≥ 4`, `t₀ = g o` (`TeleChain.start`): before round
  `t₀ + g k` the two ancilla blocks are reset (`resetSetMat`), and the ancilla pair is injected
  on their data locations at the first time step of that round (`TeleChain.pl`); before round
  `t₀ + g k + 1` the transversal CNOT from the data block to the first ancilla block acts
  (`cnotLayerMat`); after that round both blocks are measured transversally (`TeleChain.meas`),
  and before round `t₀ + g k + 2` they are reset, the second ancilla block carrying the output.
  Before round `t₀ + g k + 3` the **link** of step `k`, if any, acts: a transversal CNOT between
  two blocks (`TeleChain.link`, `TeleChain.linkMat`), the logical CNOT between them (Gottesman
  `arXiv:1310.2984v3`, Section 6, lines 439–443). The rounds before `t₀` have no gate step.

Every gate step of a chain is a `TeleStep` (`TeleChain.teleStep_mat`), its transpose is the chain
with the CNOT reversed (`TeleChain.mat_transpose`: the sector of `Z` errors sees the CNOT from the
first ancilla block to the data block), and the placements of the ancilla pairs are injective, so
at most one tower qubit sits on any elementary location (`TeleChain.card_filter_pl_le`). Hence the
failure bound `SingleShotCSS.TeleTowerBound` of `FTQCLean/FT/HGPSingleShotOverheadTowerNoise.lean`
applies to every chain with the placements of the chain
(`SingleShotCSS.TeleTowerBound.teleChain`), which replaces the placements as data.

The second half of the file follows the errors on the blocks at the start and the errors injected by
the ancilla pairs through the gates of the chain (`TeleChain.injRun`): before step `k` each block
holds its initial error, if it has not been measured, and the second halves of the pairs of the
earlier steps whose output it is, moved by the links of the earlier steps (`TeleChain.blockRun`,
with the action `TeleChain.linkAdd` of a link on one sector), and the block measured in either
sector after the CNOT holds the error of the data block plus the first half of the pair of step `k`
(`TeleChain.injRun_measTime_tgt`). These are the propagation facts used at frame level in
`FTQCLean/FT/HGPSingleShotTeleportFrame.lean`.

## Main statements

* `SingleShotBlocks.TeleChain.teleStep_mat`, `SingleShotBlocks.TeleChain.mat_transpose`.
* `SingleShotBlocks.TeleChain.card_filter_pl_le`: the placements have fibres of size at most `1`.
* `SingleShotCSS.TeleTowerBound.teleChain`: the failure bound for chains of teleported gates.
* `SingleShotBlocks.TeleChain.injRun_period_mul`, `SingleShotBlocks.TeleChain.injRun_measTime_tgt`,
  `SingleShotBlocks.TeleChain.injRun_of_le`, `SingleShotBlocks.TeleChain.injRun_mem_bker`.
* `SingleShotBlocks.TeleChain.blockRun_inv`, `SingleShotBlocks.TeleChain.blockRun_add`: invariants
  and additivity of a carried quantity.

**Scope restriction (sequential steps; one teleported block per step):** the steps of a chain run
one after the other, each teleporting one data block and applying at most one link; Gottesman's
simultaneous gates on many blocks (Section 8) are not modelled. The logical gate of a step enters
only through its ancilla pair and its link. See `docs/paper-gaps/gottesman_unencoding.tex` for the
frame-level reading of the pairs.
-/

open Finset Matrix

namespace SingleShotBlocks

variable {B : ℕ}

/-- **One teleported gate** (Gottesman `arXiv:1310.2984v3`, Section 6, eqs. (28)–(29)): the data
block, the ancilla block measured with it, and the ancilla block that becomes the output. -/
structure TeleGate (B : ℕ) where
  /-- The data block. -/
  data : Fin B
  /-- The first ancilla block, measured with the data block. -/
  anc₁ : Fin B
  /-- The second ancilla block, carrying the output. -/
  anc₂ : Fin B
  data_ne_anc₁ : data ≠ anc₁
  data_ne_anc₂ : data ≠ anc₂
  anc₁_ne_anc₂ : anc₁ ≠ anc₂

namespace TeleGate

variable (G : TeleGate B)

/-- The control of the transversal CNOT in the sector of `X` errors (`rev = false`: the data
block) or of `Z` errors (`rev = true`: the first ancilla block). -/
def ctl (rev : Bool) : Fin B := if rev then G.anc₁ else G.data

/-- The target of the transversal CNOT in either sector: the block whose measured outcome sees
both blocks. -/
def tgt (rev : Bool) : Fin B := if rev then G.data else G.anc₁

theorem ctl_ne_tgt (rev : Bool) : G.ctl rev ≠ G.tgt rev := by
  cases rev
  · exact G.data_ne_anc₁
  · exact Ne.symm G.data_ne_anc₁

/-- The gate step of the teleported gate before its `r`-th round, in the sector `rev`: the reset
of the ancilla blocks, the transversal CNOT, the reset of the measured blocks, and no gate. -/
def stepMat (rev : Bool) (r : ℕ) : Matrix (Fin B) (Fin B) F2 :=
  if r = 0 then resetSetMat {G.anc₁, G.anc₂}
  else if r = 1 then cnotLayerMat {(G.ctl rev, G.tgt rev)}
  else if r = 2 then resetSetMat {G.data, G.anc₁}
  else resetSetMat ∅

/-- Every gate step of a teleported gate is a CNOT layer or a reset. -/
theorem teleStep_stepMat (rev : Bool) (r : ℕ) : TeleStep (G.stepMat rev r) := by
  unfold stepMat
  split_ifs
  · exact teleStep_resetSetMat _
  · exact Or.inl ⟨_, isCnotLayer_singleton (G.ctl_ne_tgt rev), rfl⟩
  · exact teleStep_resetSetMat _
  · exact teleStep_resetSetMat _

/-- The sector of `Z` errors sees the transposed steps: the CNOT is reversed. -/
theorem stepMat_transpose (r : ℕ) : (G.stepMat false r)ᵀ = G.stepMat true r := by
  unfold stepMat
  split_ifs
  · exact resetSetMat_transpose _
  · rw [cnotLayerMat_transpose, image_singleton]
    rfl
  · exact resetSetMat_transpose _
  · exact resetSetMat_transpose _

theorem stepMat_zero (rev : Bool) : G.stepMat rev 0 = resetSetMat {G.anc₁, G.anc₂} := by
  simp [stepMat]

theorem stepMat_one (rev : Bool) : G.stepMat rev 1 = cnotLayerMat {(G.ctl rev, G.tgt rev)} := by
  simp [stepMat]

theorem stepMat_two (rev : Bool) : G.stepMat rev 2 = resetSetMat {G.data, G.anc₁} := by
  simp [stepMat]

theorem stepMat_of_three_le (rev : Bool) {r : ℕ} (hr : 3 ≤ r) :
    G.stepMat rev r = resetSetMat ∅ := by
  simp only [stepMat, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega,
    ↓reduceIte]

end TeleGate

/-- **A chain of teleported gates** on `B` blocks with `T` rounds: `off` steps of `period` rounds
without gates (in which the initial pairs are injected and wait under error correction;
Gottesman `arXiv:1310.2984v3`, Section 7, line 517), then `Nt` teleported gates, gate `k`
occupying the rounds `period * off + period * k, …, period * off + period * k + period - 1`
(Gottesman `arXiv:1310.2984v3`, Sections 6–7). Step `k` may end with a **link**: a transversal
CNOT from block `c` to block `t` (`link k = some (c, t)`), acting before the fourth round of the
step, after the teleported gate of the step; for CSS codes a transversal CNOT is the logical CNOT
between the two blocks (Gottesman `arXiv:1310.2984v3`, Section 6). -/
structure TeleChain (B T Nt : ℕ) where
  /-- The teleported gates. -/
  gate : Fin Nt → TeleGate B
  /-- The link of each step: a transversal CNOT `(control, target)` between two blocks, or none.
  -/
  link : Fin Nt → Option (Fin B × Fin B)
  link_ne : ∀ k e, link k = some e → e.1 ≠ e.2
  /-- The number of rounds of one step. -/
  period : ℕ
  four_le_period : 4 ≤ period
  /-- The number of steps without gates before the first gate. -/
  off : ℕ
  period_mul_le : period * off + period * Nt ≤ T

namespace TeleChain

variable {T Nt : ℕ} (C : TeleChain B T Nt)

theorem three_le_period : 3 ≤ C.period := by
  have := C.four_le_period
  omega

theorem period_pos : 0 < C.period := by
  have := C.four_le_period
  omega

/-- **The first round of the first gate**, after the `off` steps without gates. -/
def start : ℕ := C.period * C.off

theorem start_add_le : C.start + C.period * Nt ≤ T := C.period_mul_le

/-- The rounds of the gates are rounds of the chain counted from round `0`. -/
theorem start_add_mul (k : ℕ) : C.start + C.period * k = C.period * (C.off + k) := by
  rw [start, mul_add]

/-- The (control, target) pair of the link `e` in the sector `rev`: in the sector of `Z` errors
the transversal CNOT is reversed. -/
def linkPair (rev : Bool) (e : Fin B × Fin B) : Fin B × Fin B :=
  if rev then e.swap else e

theorem linkPair_ne {rev : Bool} {e : Fin B × Fin B} (h : e.1 ≠ e.2) :
    (linkPair rev e).1 ≠ (linkPair rev e).2 := by
  cases rev
  · exact h
  · exact Ne.symm h

/-- **The link of step `k` as a gate step**, in the sector `rev`: the transversal CNOT of the
link, or no gate. -/
def linkMat (rev : Bool) (k : Fin Nt) : Matrix (Fin B) (Fin B) F2 :=
  (C.link k).elim (resetSetMat ∅) fun e => cnotLayerMat {linkPair rev e}

theorem linkMat_of_none (rev : Bool) {k : Fin Nt} (h : C.link k = none) :
    C.linkMat rev k = resetSetMat ∅ := by
  simp [linkMat, h]

theorem linkMat_of_some (rev : Bool) {k : Fin Nt} {e : Fin B × Fin B} (h : C.link k = some e) :
    C.linkMat rev k = cnotLayerMat {linkPair rev e} := by
  simp [linkMat, h]

theorem teleStep_linkMat (rev : Bool) (k : Fin Nt) : TeleStep (C.linkMat rev k) := by
  rcases h : C.link k with _ | e
  · rw [C.linkMat_of_none rev h]
    exact teleStep_resetSetMat _
  · rw [C.linkMat_of_some rev h]
    exact Or.inl ⟨_, isCnotLayer_singleton (linkPair_ne (C.link_ne k e h)), rfl⟩

theorem linkMat_transpose (k : Fin Nt) : (C.linkMat false k)ᵀ = C.linkMat true k := by
  rcases h : C.link k with _ | e
  · rw [C.linkMat_of_none false h, C.linkMat_of_none true h]
    exact resetSetMat_transpose _
  · rw [C.linkMat_of_some false h, C.linkMat_of_some true h, cnotLayerMat_transpose,
      image_singleton]
    rfl

/-- **The gate step of the chain before round `s`**, in the sector `rev`: the step of the
teleported gate, and the link of the step before its fourth round; no gate before the first
gate. -/
def mat (rev : Bool) (s : ℕ) : Matrix (Fin B) (Fin B) F2 :=
  if h : C.start ≤ s ∧ (s - C.start) / C.period < Nt then
    if (s - C.start) % C.period = 3 then C.linkMat rev ⟨(s - C.start) / C.period, h.2⟩
    else (C.gate ⟨(s - C.start) / C.period, h.2⟩).stepMat rev ((s - C.start) % C.period)
  else resetSetMat ∅

/-- Every gate step of a chain is a CNOT layer or a reset. -/
theorem teleStep_mat (rev : Bool) (s : ℕ) : TeleStep (C.mat rev s) := by
  unfold mat
  split_ifs
  · exact C.teleStep_linkMat _ _
  · exact TeleGate.teleStep_stepMat _ _ _
  · exact teleStep_resetSetMat _

/-- The sector of `Z` errors sees the chain with every CNOT reversed. -/
theorem mat_transpose (s : ℕ) : (C.mat false s)ᵀ = C.mat true s := by
  unfold mat
  split_ifs
  · exact C.linkMat_transpose _
  · exact TeleGate.stepMat_transpose _ _
  · exact resetSetMat_transpose _

private theorem div_mod_mul_add {k r : ℕ} (hr : r < C.period) :
    (C.start + C.period * k + r - C.start) / C.period = k ∧
      (C.start + C.period * k + r - C.start) % C.period = r := by
  rw [show C.start + C.period * k + r - C.start = C.period * k + r by omega]
  exact ⟨by rw [Nat.mul_add_div C.period_pos, Nat.div_eq_of_lt hr, add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

/-- The gate step in round `r ≠ 3` of step `k`. -/
theorem mat_mul_add (rev : Bool) {k : ℕ} (hk : k < Nt) {r : ℕ} (hr : r < C.period)
    (hr3 : r ≠ 3) : C.mat rev (C.start + C.period * k + r) = (C.gate ⟨k, hk⟩).stepMat rev r := by
  obtain ⟨h1, h2⟩ := C.div_mod_mul_add (k := k) hr
  have hk' : C.start ≤ C.start + C.period * k + r ∧
      (C.start + C.period * k + r - C.start) / C.period < Nt := ⟨by omega, by rw [h1]; exact hk⟩
  simp only [mat, hk', and_self, dite_true, h2, hr3, ↓reduceIte]
  simp only [h1]

/-- The gate step before round `3` of step `k` is its link. -/
theorem mat_mul_add_three (rev : Bool) {k : ℕ} (hk : k < Nt) :
    C.mat rev (C.start + C.period * k + 3) = C.linkMat rev ⟨k, hk⟩ := by
  obtain ⟨h1, h2⟩ := C.div_mod_mul_add (k := k) (r := 3) (by have := C.four_le_period; omega)
  have hk' : C.start ≤ C.start + C.period * k + 3 ∧
      (C.start + C.period * k + 3 - C.start) / C.period < Nt := ⟨by omega, by rw [h1]; exact hk⟩
  simp only [mat, hk', and_self, dite_true, h2, ↓reduceIte]
  simp only [h1]

/-- After the last step there is no gate. -/
theorem mat_of_le (rev : Bool) {s : ℕ} (hs : C.start + C.period * Nt ≤ s) :
    C.mat rev s = resetSetMat ∅ := by
  have h : ¬ (C.start ≤ s ∧ (s - C.start) / C.period < Nt) := by
    rw [not_and, not_lt, Nat.le_div_iff_mul_le C.period_pos, mul_comm]
    intro _
    omega
  simp only [mat, h, dite_false]

/-- Before the first gate there is no gate. -/
theorem mat_of_lt_start (rev : Bool) {s : ℕ} (hs : s < C.start) : C.mat rev s = resetSetMat ∅ := by
  have h : ¬ (C.start ≤ s ∧ (s - C.start) / C.period < Nt) := fun h => by omega
  simp only [mat, h, dite_false]

/-- The round in which the ancilla pair of step `k` is injected. -/
def round (k : Fin Nt) : Fin T :=
  ⟨C.start + C.period * k, by
    have := Nat.mul_lt_mul_of_pos_left k.isLt C.period_pos
    have := C.start_add_le
    omega⟩

/-- The time of the transversal measurements of step `k`: after its first two rounds. -/
def measTime (k : Fin Nt) : Fin (T + 1) :=
  ⟨C.start + C.period * k + 2, by
    have h1 := C.three_le_period
    have h2 := C.start_add_le
    have h3 : C.period * (k + 1) ≤ C.period * Nt := Nat.mul_le_mul_left _ k.isLt
    rw [mul_add, mul_one] at h3
    omega⟩

/-- The transversal measurements of the chain: the data block and the first ancilla block of
every step, after the CNOT. -/
def meas : Finset (Fin (T + 1) × Fin B) :=
  univ.biUnion fun k => {(C.measTime k, (C.gate k).data), (C.measTime k, (C.gate k).anc₁)}

theorem mem_meas_data (k : Fin Nt) : (C.measTime k, (C.gate k).data) ∈ C.meas :=
  mem_biUnion.2 ⟨k, mem_univ _, mem_insert_self _ _⟩

theorem mem_meas_anc₁ (k : Fin Nt) : (C.measTime k, (C.gate k).anc₁) ∈ C.meas :=
  mem_biUnion.2 ⟨k, mem_univ _, mem_insert_of_mem (mem_singleton_self _)⟩

/-- **The placement of the ancilla pair of step `k`**: the qubit `q` of the first (second) block
of the pair sits on the data location of qubit `q` of the first (second) ancilla block at the
first time step of round `start + period * k`, right after the reset. -/
def pl {P D : Type*} {S : ℕ} (k : Fin Nt) (o : P ⊕ P) :
    ConstantOverheadCircuit.ExtLoc (Fin B × P) D S T :=
  .inl ((Sum.elim (fun _ => (C.gate k).anc₁) (fun _ => (C.gate k).anc₂) o, Sum.elim id id o), 0,
    C.round k)

/-- The placements of the ancilla pairs are injective. -/
theorem pl_injective {P D : Type*} {S : ℕ} :
    Function.Injective fun ko : Σ _ : Fin Nt, P ⊕ P => (C.pl (D := D) (S := S) ko.1 ko.2) := by
  rintro ⟨k, o⟩ ⟨k', o'⟩ h
  simp only [pl, Sum.inl.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨hb, hq⟩, -, hr⟩ := h
  have hk : k = k' := by
    have := congrArg Fin.val hr
    simp only [round] at this
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left C.period_pos (by omega))
  subst hk
  have := (C.gate k).anc₁_ne_anc₂
  rcases o with q | q <;> rcases o' with q' | q' <;>
    simp_all [Sum.elim_inl, Sum.elim_inr]

/-- **At most one tower qubit on any elementary location.** -/
theorem card_filter_pl_le {P D : Type*} [Fintype P] [DecidableEq P] [DecidableEq D] {S : ℕ}
    (e : ConstantOverheadCircuit.ExtLoc (Fin B × P) D S T) :
    #(univ.filter fun ko : Σ _ : Fin Nt, P ⊕ P => C.pl ko.1 ko.2 = e) ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => C.pl_injective (D := D) (S := S) ?_
  exact (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm


/-! ### The injected errors along the chain -/

section Run

variable {Q : Type*}

/-- **The injected errors of round `t` on block `i`**: if `t = start + period * j`, the error
`f₁ j` on the first and `f₂ j` on the second ancilla block of step `j`, and zero otherwise. -/
def injBlock (f₁ f₂ : Fin Nt → Q → F2) (t : ℕ) (i : Fin B) : Q → F2 :=
  ∑ j : Fin Nt, if C.start + C.period * j = t then
    (if i = (C.gate j).anc₁ then f₁ j else 0) + (if i = (C.gate j).anc₂ then f₂ j else 0)
  else 0

/-- The injected errors of round `t` on all blocks. -/
def injSlice (f₁ f₂ : Fin Nt → Q → F2) (t : ℕ) : Fin B × Q → F2 :=
  fun iq => C.injBlock f₁ f₂ t iq.1 iq.2

/-- **The errors on the blocks after `t` rounds**, in the sector `rev`: block `i` starts with the
error `u i`, the gate steps of the chain act on the errors, and the errors injected in round `t`
are added. With `u = 0` these are the errors injected by the ancilla pairs; with `f₁ = f₂ = 0`
the errors present at the start, moved by the gate steps. -/
def injRun (rev : Bool) (u : Fin B → Q → F2) (f₁ f₂ : Fin Nt → Q → F2) : ℕ → Fin B × Q → F2
  | 0 => fun iq => u iq.1 iq.2
  | t + 1 => blin (C.mat rev t) (injRun rev u f₁ f₂ t) + C.injSlice f₁ f₂ t

/-- **The action of a link on values carried by the blocks**, in the sector `rev`: the
transversal CNOT `e = (c, t)` adds the value of `c` to `t` in the sector of `X` errors
(`rev = false`) and the value of `t` to `c` in the sector of `Z` errors. -/
def linkAdd {V : Type*} [Add V] (rev : Bool) (e : Fin B × Fin B) (F : Fin B → V) :
    Fin B → V :=
  fun i => if i = (linkPair rev e).2 then F i + F (linkPair rev e).1 else F i

theorem linkAdd_add {V : Type*} [AddCommMonoid V] (rev : Bool) (e : Fin B × Fin B)
    (F G : Fin B → V) : linkAdd rev e (F + G) = linkAdd rev e F + linkAdd rev e G := by
  funext i
  simp only [linkAdd, Pi.add_apply]
  split_ifs <;> abel

/-- A property closed under addition is preserved by the links acting additively. -/
theorem linkAdd_inv {V : Type*} [Add V] (P : V → Prop) (hP : ∀ a b, P a → P b → P (a + b))
    (rev : Bool) (e : Fin B × Fin B) (F : Fin B → V) (hF : ∀ i, P (F i)) (i : Fin B) :
    P (linkAdd rev e F i) := by
  unfold linkAdd
  split_ifs
  · exact hP _ _ (hF _) (hF _)
  · exact hF i

/-- **The action of a link on Pauli errors** `Q ⊕ Q → F2` carried by the blocks (the `X` part
first): the `X` part of the control is added to the target, and the `Z` part of the target to the
control. -/
def linkSymp {Q : Type*} (e : Fin B × Fin B) (F : Fin B → Q ⊕ Q → F2) : Fin B → Q ⊕ Q → F2 :=
  fun i => Sum.elim (linkAdd false e (fun j q => F j (.inl q)) i)
    (linkAdd true e (fun j q => F j (.inr q)) i)

theorem linkSymp_inl {Q : Type*} (e : Fin B × Fin B) (F : Fin B → Q ⊕ Q → F2) (i : Fin B) :
    linkSymp e F i ∘ Sum.inl = linkAdd false e (fun j => F j ∘ Sum.inl) i := rfl

theorem linkSymp_inr {Q : Type*} (e : Fin B × Fin B) (F : Fin B → Q ⊕ Q → F2) (i : Fin B) :
    linkSymp e F i ∘ Sum.inr = linkAdd true e (fun j => F j ∘ Sum.inr) i := rfl

theorem linkSymp_add {Q : Type*} (e : Fin B × Fin B) (F G : Fin B → Q ⊕ Q → F2) :
    linkSymp e (F + G) = linkSymp e F + linkSymp e G := by
  funext i o
  rcases o with q | q <;>
  · simp only [linkSymp, linkAdd, Pi.add_apply, Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · change F i _ + G i _ + (F _ _ + G _ _) = F i _ + F _ _ + (G i _ + G _ _)
      abel
    · rfl

/-- **The link of step `k` applied to values carried by the blocks**, by the action `lk` of a
transversal CNOT `(c, t)`; nothing happens if step `k` has no link. -/
def linkApply {V : Type*} (lk : Fin B × Fin B → (Fin B → V) → Fin B → V) (k : Fin Nt)
    (F : Fin B → V) : Fin B → V :=
  (C.link k).elim F fun e => lk e F

theorem linkApply_of_none {V : Type*} (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)
    {k : Fin Nt} (h : C.link k = none) (F : Fin B → V) : C.linkApply lk k F = F := by
  simp [linkApply, h]

theorem linkApply_of_some {V : Type*} (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)
    {k : Fin Nt} {e : Fin B × Fin B} (h : C.link k = some e) (F : Fin B → V) :
    C.linkApply lk k F = lk e F := by
  simp [linkApply, h]

theorem linkApply_add {V : Type*} [Add V] (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)
    (hadd : ∀ e F G, lk e (F + G) = lk e F + lk e G) (k : Fin Nt) (F G : Fin B → V) :
    C.linkApply lk k (F + G) = C.linkApply lk k F + C.linkApply lk k G := by
  rcases hl : C.link k with _ | e
  · simp only [C.linkApply_of_none _ hl]
  · simp only [C.linkApply_of_some _ hl, hadd]

/-- **A quantity carried by the blocks along the chain**: starting from `init`, step `k` writes
`out k` (a function of the values before the step) on its output block and clears its data
block and its first ancilla block; the other blocks keep their values; then the link of step
`k` acts by `lk`. -/
def blockRun {V : Type*} [Zero V] (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)
    (init : Fin B → V) (out : Fin Nt → (Fin B → V) → V) : ℕ → Fin B → V
  | 0 => init
  | k + 1 =>
    if h : k < Nt then C.linkApply lk ⟨k, h⟩ fun i =>
      if i = (C.gate ⟨k, h⟩).anc₂ then out ⟨k, h⟩ (blockRun lk init out k)
      else if i = (C.gate ⟨k, h⟩).data ∨ i = (C.gate ⟨k, h⟩).anc₁ then 0
      else blockRun lk init out k i
    else blockRun lk init out k

theorem blockRun_succ {V : Type*} [Zero V] (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)
    (init : Fin B → V) (out : Fin Nt → (Fin B → V) → V) {k : ℕ} (hk : k < Nt) :
    C.blockRun lk init out (k + 1) = C.linkApply lk ⟨k, hk⟩ fun i =>
      if i = (C.gate ⟨k, hk⟩).anc₂ then out ⟨k, hk⟩ (C.blockRun lk init out k)
      else if i = (C.gate ⟨k, hk⟩).data ∨ i = (C.gate ⟨k, hk⟩).anc₁ then 0
      else C.blockRun lk init out k i := by
  simp [blockRun, hk]

/-- A step without a link. -/
theorem blockRun_succ_of_none {V : Type*} [Zero V]
    (lk : Fin B × Fin B → (Fin B → V) → Fin B → V) (init : Fin B → V)
    (out : Fin Nt → (Fin B → V) → V) {k : ℕ} (hk : k < Nt) (hl : C.link ⟨k, hk⟩ = none)
    (i : Fin B) :
    C.blockRun lk init out (k + 1) i =
      if i = (C.gate ⟨k, hk⟩).anc₂ then out ⟨k, hk⟩ (C.blockRun lk init out k)
      else if i = (C.gate ⟨k, hk⟩).data ∨ i = (C.gate ⟨k, hk⟩).anc₁ then 0
      else C.blockRun lk init out k i := by
  rw [C.blockRun_succ lk init out hk, C.linkApply_of_none lk hl]

theorem blockRun_of_le {V : Type*} [Zero V] (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)
    (init : Fin B → V) (out : Fin Nt → (Fin B → V) → V) {k : ℕ} (hk : ¬ k < Nt) :
    C.blockRun lk init out (k + 1) = C.blockRun lk init out k := by
  simp [blockRun, hk]

/-- Without links, the action of the links does not matter. -/
theorem blockRun_congr_lk {V : Type*} [Zero V] (hl : ∀ k, C.link k = none)
    (lk lk' : Fin B × Fin B → (Fin B → V) → Fin B → V) (init : Fin B → V)
    (out : Fin Nt → (Fin B → V) → V) : C.blockRun lk init out = C.blockRun lk' init out := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n < Nt
    · rw [C.blockRun_succ _ _ _ hn, C.blockRun_succ _ _ _ hn, C.linkApply_of_none _ (hl _),
        C.linkApply_of_none _ (hl _), ih]
    · rw [C.blockRun_of_le _ _ _ hn, C.blockRun_of_le _ _ _ hn, ih]

/-- A map vanishing at `0` and commuting with the links commutes with a carried quantity whose
outputs do not depend on the earlier values. -/
theorem blockRun_map {V W : Type*} [Zero V] [Zero W] (φ : V → W) (hφ : φ 0 = 0)
    (lk : Fin B × Fin B → (Fin B → V) → Fin B → V) (lk' : Fin B × Fin B → (Fin B → W) → Fin B → W)
    (hlk : ∀ e F i, φ (lk e F i) = lk' e (fun j => φ (F j)) i)
    (init : Fin B → V) (out : Fin Nt → V) :
    ∀ k i, φ (C.blockRun lk init (fun k _ => out k) k i) =
      C.blockRun lk' (fun i => φ (init i)) (fun k _ => φ (out k)) k i := by
  intro k
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    by_cases hk : k < Nt
    · rw [blockRun_succ _ _ _ _ hk, blockRun_succ _ _ _ _ hk]
      have hw : (fun j => φ (if j = (C.gate ⟨k, hk⟩).anc₂ then out ⟨k, hk⟩
          else if j = (C.gate ⟨k, hk⟩).data ∨ j = (C.gate ⟨k, hk⟩).anc₁ then 0
          else C.blockRun lk init (fun k _ => out k) k j)) = fun j =>
          if j = (C.gate ⟨k, hk⟩).anc₂ then φ (out ⟨k, hk⟩)
          else if j = (C.gate ⟨k, hk⟩).data ∨ j = (C.gate ⟨k, hk⟩).anc₁ then 0
          else C.blockRun lk' (fun i => φ (init i)) (fun k _ => φ (out k)) k j := by
        funext j
        split_ifs
        · rfl
        · exact hφ
        · exact ih j
      rcases hl : C.link ⟨k, hk⟩ with _ | e
      · rw [C.linkApply_of_none _ hl, C.linkApply_of_none _ hl]
        exact congrFun hw i
      · rw [C.linkApply_of_some _ hl, C.linkApply_of_some _ hl, hlk, hw]
    · simp only [blockRun, hk, dite_false]
      exact ih i

/-- **An invariant of a carried quantity**: a property of single blocks that holds at `0`, at
every initial value, for every output computed from values with the property, and is preserved
by the links, holds for every block at every step. -/
theorem blockRun_inv {V : Type*} [Zero V] (P : V → Prop) (h0 : P 0)
    (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)
    (hlk : ∀ e F, (∀ i, P (F i)) → ∀ i, P (lk e F i)) (init : Fin B → V)
    (hinit : ∀ i, P (init i)) (out : Fin Nt → (Fin B → V) → V)
    (hout : ∀ k F, (∀ i, P (F i)) → P (out k F)) :
    ∀ n i, P (C.blockRun lk init out n i) := by
  intro n
  induction n with
  | zero => exact hinit
  | succ n ih =>
    by_cases hn : n < Nt
    · rw [blockRun_succ _ _ _ _ hn]
      have hw : ∀ i, P (if i = (C.gate ⟨n, hn⟩).anc₂ then out ⟨n, hn⟩ (C.blockRun lk init out n)
          else if i = (C.gate ⟨n, hn⟩).data ∨ i = (C.gate ⟨n, hn⟩).anc₁ then 0
          else C.blockRun lk init out n i) := by
        intro i
        split_ifs
        · exact hout _ _ ih
        · exact h0
        · exact ih i
      rcases hl : C.link ⟨n, hn⟩ with _ | e
      · rw [C.linkApply_of_none _ hl]
        exact hw
      · rw [C.linkApply_of_some _ hl]
        exact hlk e _ hw
    · simp only [blockRun, hn, dite_false]
      exact ih

/-- **A carried quantity with additive outputs and links is additive**: if `out k (F + G)` is
`out₁ k F + out₂ k G` and the links act additively, the run of `out` from `init₁ + init₂` is the
sum of the runs of `out₁` from `init₁` and of `out₂` from `init₂`. -/
theorem blockRun_add {V : Type*} [AddCommGroup V]
    (lk lk₁ lk₂ : Fin B × Fin B → (Fin B → V) → Fin B → V)
    (hlk : ∀ e F G, lk e (F + G) = lk₁ e F + lk₂ e G) (init₁ init₂ : Fin B → V)
    (out out₁ out₂ : Fin Nt → (Fin B → V) → V)
    (h : ∀ k F G, out k (F + G) = out₁ k F + out₂ k G) :
    ∀ n i, C.blockRun lk (init₁ + init₂) out n i =
      C.blockRun lk₁ init₁ out₁ n i + C.blockRun lk₂ init₂ out₂ n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    by_cases hn : n < Nt
    · rw [blockRun_succ _ _ _ _ hn, blockRun_succ _ _ _ _ hn, blockRun_succ _ _ _ _ hn]
      have hF : C.blockRun lk (init₁ + init₂) out n =
          C.blockRun lk₁ init₁ out₁ n + C.blockRun lk₂ init₂ out₂ n := funext ih
      have hw : (fun j => if j = (C.gate ⟨n, hn⟩).anc₂ then
            out ⟨n, hn⟩ (C.blockRun lk (init₁ + init₂) out n)
          else if j = (C.gate ⟨n, hn⟩).data ∨ j = (C.gate ⟨n, hn⟩).anc₁ then 0
          else C.blockRun lk (init₁ + init₂) out n j) =
          (fun j => if j = (C.gate ⟨n, hn⟩).anc₂ then
            out₁ ⟨n, hn⟩ (C.blockRun lk₁ init₁ out₁ n)
          else if j = (C.gate ⟨n, hn⟩).data ∨ j = (C.gate ⟨n, hn⟩).anc₁ then 0
          else C.blockRun lk₁ init₁ out₁ n j) +
          (fun j => if j = (C.gate ⟨n, hn⟩).anc₂ then
            out₂ ⟨n, hn⟩ (C.blockRun lk₂ init₂ out₂ n)
          else if j = (C.gate ⟨n, hn⟩).data ∨ j = (C.gate ⟨n, hn⟩).anc₁ then 0
          else C.blockRun lk₂ init₂ out₂ n j) := by
        funext j
        simp only [Pi.add_apply]
        split_ifs
        · rw [hF, h]
        · rw [add_zero]
        · exact ih j
      rcases hl : C.link ⟨n, hn⟩ with _ | e
      · rw [C.linkApply_of_none _ hl, C.linkApply_of_none _ hl, C.linkApply_of_none _ hl]
        exact congrFun hw i
      · rw [C.linkApply_of_some _ hl, C.linkApply_of_some _ hl, C.linkApply_of_some _ hl, hw,
          hlk]
        rfl
    · simp only [blockRun, hn, dite_false]
      exact ih i

theorem injBlock_period_mul (f₁ f₂ : Fin Nt → Q → F2) {k : ℕ} (hk : k < Nt) (i : Fin B) :
    C.injBlock f₁ f₂ (C.start + C.period * k) i =
      (if i = (C.gate ⟨k, hk⟩).anc₁ then f₁ ⟨k, hk⟩ else 0) +
        (if i = (C.gate ⟨k, hk⟩).anc₂ then f₂ ⟨k, hk⟩ else 0) := by
  unfold injBlock
  rw [Fintype.sum_eq_single ⟨k, hk⟩ fun j hj => ?_]
  · simp
  · have : C.start + C.period * j ≠ C.start + C.period * k := fun h =>
      hj (Fin.ext (Nat.eq_of_mul_eq_mul_left C.period_pos (Nat.add_left_cancel h)))
    exact ite_eq_right_iff.2 fun h => absurd h this

theorem injBlock_eq_zero (f₁ f₂ : Fin Nt → Q → F2) {t : ℕ}
    (ht : ∀ j : Fin Nt, C.start + C.period * j ≠ t) (i : Fin B) : C.injBlock f₁ f₂ t i = 0 :=
  sum_eq_zero fun j _ => by simp [ht j]

/-- No errors are injected in the rounds `start + period * k + r` with `0 < r < period`. -/
theorem injBlock_mul_add (f₁ f₂ : Fin Nt → Q → F2) (k : ℕ) {r : ℕ} (hr0 : 0 < r)
    (hr : r < C.period) (i : Fin B) : C.injBlock f₁ f₂ (C.start + C.period * k + r) i = 0 := by
  refine C.injBlock_eq_zero f₁ f₂ (fun j h => ?_) i
  have h' : C.period * j = C.period * k + r := by omega
  have h1 := congrArg (· % C.period) h'
  simp only [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at h1
  omega

/-- No errors are injected after the last step. -/
theorem injBlock_of_le (f₁ f₂ : Fin Nt → Q → F2) {t : ℕ} (ht : C.start + C.period * Nt ≤ t)
    (i : Fin B) : C.injBlock f₁ f₂ t i = 0 := by
  refine C.injBlock_eq_zero f₁ f₂ (fun j h => ?_) i
  have := Nat.mul_lt_mul_of_pos_left j.isLt C.period_pos
  omega

/-- No errors are injected before the first gate. -/
theorem injBlock_of_lt_start (f₁ f₂ : Fin Nt → Q → F2) {t : ℕ} (ht : t < C.start) (i : Fin B) :
    C.injBlock f₁ f₂ t i = 0 :=
  C.injBlock_eq_zero f₁ f₂ (fun j h => by omega) i

theorem injRun_succ (rev : Bool) (u : Fin B → Q → F2) (f₁ f₂ : Fin Nt → Q → F2) (t : ℕ) :
    C.injRun rev u f₁ f₂ (t + 1) = blin (C.mat rev t) (C.injRun rev u f₁ f₂ t) +
      C.injSlice f₁ f₂ t := rfl

/-- Nothing is injected by zero pairs. -/
theorem injSlice_zero (t : ℕ) : C.injSlice (0 : Fin Nt → Q → F2) 0 t = 0 := by
  funext iq
  simp [injSlice, injBlock]

theorem blin_resetSetMat_empty (u : Fin B × Q → F2) :
    blin (resetSetMat (∅ : Finset (Fin B))) u = u := by
  funext ⟨i, q⟩
  rw [blin_resetSetMat]
  simp

/-- **Before the first gate the errors are those at the start**: the rounds before `start` have
no gate step and no injection. -/
theorem injRun_of_le_start (rev : Bool) (u : Fin B → Q → F2) (f₁ f₂ : Fin Nt → Q → F2) :
    ∀ t ≤ C.start, C.injRun rev u f₁ f₂ t = fun iq => u iq.1 iq.2 := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [injRun_succ, C.mat_of_lt_start rev (by omega), blin_resetSetMat_empty, ih (by omega)]
    funext iq
    simp only [Pi.add_apply, injSlice, C.injBlock_of_lt_start f₁ f₂ (show t < C.start by omega),
      Pi.zero_apply, add_zero]

/-- After the reset and the injection of step `k`, the ancilla blocks hold the pair. -/
theorem injRun_period_mul_add_one (rev : Bool) (u : Fin B → Q → F2)
    (f₁ f₂ : Fin Nt → Q → F2) {k : ℕ} (hk : k < Nt)
    (i : Fin B) (q : Q) :
    C.injRun rev u f₁ f₂ (C.start + C.period * k + 1) (i, q) =
      if i = (C.gate ⟨k, hk⟩).anc₁ then f₁ ⟨k, hk⟩ q
      else if i = (C.gate ⟨k, hk⟩).anc₂ then f₂ ⟨k, hk⟩ q
      else C.injRun rev u f₁ f₂ (C.start + C.period * k) (i, q) := by
  have hm := C.mat_mul_add rev hk (r := 0) C.period_pos (by decide)
  rw [add_zero] at hm
  rw [injRun_succ, hm, Pi.add_apply, injSlice]
  simp only
  rw [injBlock_period_mul _ _ _ hk, TeleGate.stepMat_zero, blin_resetSetMat]
  have h12 := (C.gate ⟨k, hk⟩).anc₁_ne_anc₂
  by_cases h1 : i = (C.gate ⟨k, hk⟩).anc₁
  · subst h1
    simp [h12]
  · by_cases h2 : i = (C.gate ⟨k, hk⟩).anc₂
    · subst h2
      simp [Ne.symm h12]
    · simp [h1, h2]

/-- After the CNOT of step `k`, the target holds the error of the data block plus the first half
of the pair, in either sector. -/
theorem injRun_period_mul_add_two_tgt (rev : Bool) (u : Fin B → Q → F2)
    (f₁ f₂ : Fin Nt → Q → F2) {k : ℕ}
    (hk : k < Nt) (q : Q) :
    C.injRun rev u f₁ f₂ (C.start + C.period * k + 2) ((C.gate ⟨k, hk⟩).tgt rev, q) =
      C.injRun rev u f₁ f₂ (C.start + C.period * k) ((C.gate ⟨k, hk⟩).data, q) + f₁ ⟨k, hk⟩ q := by
  have hm := C.mat_mul_add rev hk (r := 1) (by have := C.three_le_period; omega) (by decide)
  rw [show C.start + C.period * k + 2 = (C.start + C.period * k + 1) + 1 from rfl, injRun_succ,
    hm, Pi.add_apply, injSlice]
  simp only
  rw [injBlock_mul_add _ _ _ _ one_pos (by have := C.three_le_period; omega), Pi.zero_apply,
    add_zero, TeleGate.stepMat_one,
    blin_cnotLayerMat_target (isCnotLayer_singleton ((C.gate ⟨k, hk⟩).ctl_ne_tgt rev))
      (mem_singleton_self _),
    injRun_period_mul_add_one _ _ _ _ _ hk, injRun_period_mul_add_one _ _ _ _ _ hk]
  have h01 := (C.gate ⟨k, hk⟩).data_ne_anc₁
  have h02 := (C.gate ⟨k, hk⟩).data_ne_anc₂
  cases rev
  · simp [TeleGate.ctl, TeleGate.tgt, h01, h02, add_comm]
  · simp [TeleGate.ctl, TeleGate.tgt, h01, h02]

/-- After the CNOT of step `k`, the blocks other than the target are unchanged. -/
theorem injRun_period_mul_add_two_ne (rev : Bool) (u : Fin B → Q → F2)
    (f₁ f₂ : Fin Nt → Q → F2) {k : ℕ}
    (hk : k < Nt) {i : Fin B} (hi : i ≠ (C.gate ⟨k, hk⟩).tgt rev) (q : Q) :
    C.injRun rev u f₁ f₂ (C.start + C.period * k + 2) (i, q) =
      C.injRun rev u f₁ f₂ (C.start + C.period * k + 1) (i, q) := by
  have hm := C.mat_mul_add rev hk (r := 1) (by have := C.three_le_period; omega) (by decide)
  rw [show C.start + C.period * k + 2 = (C.start + C.period * k + 1) + 1 from rfl, injRun_succ,
    hm, Pi.add_apply, injSlice]
  simp only
  rw [injBlock_mul_add _ _ _ _ one_pos (by have := C.three_le_period; omega), Pi.zero_apply,
    add_zero, TeleGate.stepMat_one]
  refine blin_cnotLayerMat_ne (fun c h => hi ?_) _ q
  exact (congrArg Prod.snd (mem_singleton.1 h))

/-- After the reset of the measured blocks of step `k`. -/
theorem injRun_period_mul_add_three (rev : Bool) (u : Fin B → Q → F2)
    (f₁ f₂ : Fin Nt → Q → F2) {k : ℕ}
    (hk : k < Nt) (i : Fin B) (q : Q) :
    C.injRun rev u f₁ f₂ (C.start + C.period * k + 3) (i, q) =
      if i = (C.gate ⟨k, hk⟩).data ∨ i = (C.gate ⟨k, hk⟩).anc₁ then 0
      else C.injRun rev u f₁ f₂ (C.start + C.period * k + 1) (i, q) := by
  by_cases h3 : C.period = 3
  · -- the reset is the last gate step of the step `k`
    have hm := C.mat_mul_add rev hk (r := 2) (by omega) (by decide)
    rw [show C.start + C.period * k + 3 = (C.start + C.period * k + 2) + 1 from rfl, injRun_succ,
      hm, Pi.add_apply, injSlice]
    simp only
    rw [injBlock_mul_add _ _ _ _ two_pos (by omega), Pi.zero_apply, add_zero,
      TeleGate.stepMat_two, blin_resetSetMat]
    simp only [mem_insert, mem_singleton]
    split_ifs with h
    · rfl
    · refine C.injRun_period_mul_add_two_ne rev u f₁ f₂ hk (fun e => h ?_) q
      cases rev
      · exact Or.inr e
      · exact Or.inl e
  · have hm := C.mat_mul_add rev hk (r := 2) (by have := C.three_le_period; omega) (by decide)
    rw [show C.start + C.period * k + 3 = (C.start + C.period * k + 2) + 1 from rfl, injRun_succ,
      hm, Pi.add_apply, injSlice]
    simp only
    rw [injBlock_mul_add _ _ _ _ two_pos (by have := C.three_le_period; omega), Pi.zero_apply,
      add_zero, TeleGate.stepMat_two, blin_resetSetMat]
    simp only [mem_insert, mem_singleton]
    split_ifs with h
    · rfl
    · refine C.injRun_period_mul_add_two_ne rev u f₁ f₂ hk (fun e => h ?_) q
      cases rev
      · exact Or.inr e
      · exact Or.inl e

/-- The link of step `k` on errors, in the sector `rev`. -/
theorem blin_linkMat (rev : Bool) (k : Fin Nt) (X : Fin B × Q → F2) (i : Fin B)
    (q : Q) : blin (C.linkMat rev k) X (i, q) =
      C.linkApply (linkAdd rev) k (fun i q => X (i, q)) i q := by
  rcases hl : C.link k with _ | e
  · rw [C.linkMat_of_none rev hl, C.linkApply_of_none _ hl, blin_resetSetMat_empty]
  · rw [C.linkMat_of_some rev hl, C.linkApply_of_some _ hl]
    have hL := isCnotLayer_singleton (linkPair_ne (rev := rev) (C.link_ne k e hl))
    simp only [linkAdd]
    split_ifs with h
    · subst h
      rw [blin_cnotLayerMat_target hL (mem_singleton_self _), Pi.add_apply]
    · rw [blin_cnotLayerMat_ne (fun c hc => h ?_)]
      exact congrArg Prod.snd (mem_singleton.1 hc)

/-- After the link of step `k`. -/
theorem injRun_period_mul_add_four (rev : Bool) (u : Fin B → Q → F2)
    (f₁ f₂ : Fin Nt → Q → F2) {k : ℕ} (hk : k < Nt) (i : Fin B) (q : Q) :
    C.injRun rev u f₁ f₂ (C.start + C.period * k + 4) (i, q) =
      C.linkApply (linkAdd rev) ⟨k, hk⟩
        (fun i q => C.injRun rev u f₁ f₂ (C.start + C.period * k + 3) (i, q)) i q := by
  rw [show C.start + C.period * k + 4 = (C.start + C.period * k + 3) + 1 from rfl, injRun_succ,
    C.mat_mul_add_three rev hk, Pi.add_apply, injSlice]
  simp only
  rw [injBlock_mul_add _ _ _ _ (by norm_num) (by have := C.four_le_period; omega), Pi.zero_apply,
    add_zero, blin_linkMat]

/-- The rounds `4, …, period` of step `k` have no gate and no injection. -/
theorem injRun_period_mul_add_of_le (rev : Bool) (u : Fin B → Q → F2)
    (f₁ f₂ : Fin Nt → Q → F2) {k : ℕ}
    (hk : k < Nt) : ∀ r, 4 ≤ r → r ≤ C.period →
      C.injRun rev u f₁ f₂ (C.start + C.period * k + r) =
        C.injRun rev u f₁ f₂ (C.start + C.period * k + 4) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro h3 hr
    rcases Nat.eq_or_lt_of_le h3 with h | h
    · rw [← h]
    · have hr' : r < C.period := by omega
      rw [← add_assoc, injRun_succ, C.mat_mul_add rev hk hr' (by omega),
        TeleGate.stepMat_of_three_le _ _ (by omega), blin_resetSetMat_empty,
        ih (by omega) hr'.le]
      funext iq
      rw [Pi.add_apply, injSlice]
      rw [injBlock_mul_add _ _ _ _ (by omega) hr', Pi.zero_apply, add_zero]

/-- **One step of the chain on the injected errors**: after step `k` the output block holds the
second half of the pair, the data block and the first ancilla block are clear, and the other
blocks are unchanged; then the link of step `k` acts. -/
theorem injRun_period_mul_succ (rev : Bool) (u : Fin B → Q → F2)
    (f₁ f₂ : Fin Nt → Q → F2) {k : ℕ} (hk : k < Nt)
    (i : Fin B) (q : Q) :
    C.injRun rev u f₁ f₂ (C.start + C.period * (k + 1)) (i, q) =
      C.linkApply (linkAdd rev) ⟨k, hk⟩ (fun i q =>
        if i = (C.gate ⟨k, hk⟩).anc₂ then f₂ ⟨k, hk⟩ q
        else if i = (C.gate ⟨k, hk⟩).data ∨ i = (C.gate ⟨k, hk⟩).anc₁ then 0
        else C.injRun rev u f₁ f₂ (C.start + C.period * k) (i, q)) i q := by
  rw [mul_add, mul_one, ← add_assoc,
    C.injRun_period_mul_add_of_le rev u f₁ f₂ hk C.period C.four_le_period
    le_rfl, injRun_period_mul_add_four _ _ _ _ _ hk]
  refine congrArg (fun F : Fin B → Q → F2 => C.linkApply (linkAdd rev) ⟨k, hk⟩ F i q)
    (funext fun i => funext fun q => ?_)
  rw [injRun_period_mul_add_three _ _ _ _ _ hk, injRun_period_mul_add_one _ _ _ _ _ hk]
  have h01 := (C.gate ⟨k, hk⟩).data_ne_anc₁
  have h02 := (C.gate ⟨k, hk⟩).data_ne_anc₂
  have h12 := (C.gate ⟨k, hk⟩).anc₁_ne_anc₂
  by_cases h2 : i = (C.gate ⟨k, hk⟩).anc₂
  · subst h2
    simp [Ne.symm h02, Ne.symm h12]
  · by_cases h0 : i = (C.gate ⟨k, hk⟩).data ∨ i = (C.gate ⟨k, hk⟩).anc₁
    · simp [h2, h0]
    · have h1 : i ≠ (C.gate ⟨k, hk⟩).anc₁ := fun e => h0 (Or.inr e)
      simp [h2, h1]

/-- **The errors at the start of step `k`** are the initial errors and the second halves of the
pairs carried along the chain (`blockRun`), the links acting additively. -/
theorem injRun_period_mul (rev : Bool) (u : Fin B → Q → F2) (f₁ f₂ : Fin Nt → Q → F2) :
    ∀ k ≤ Nt, ∀ i q, C.injRun rev u f₁ f₂ (C.start + C.period * k) (i, q) =
      C.blockRun (linkAdd rev) u (fun k _ => f₂ k) k i q := by
  intro k
  induction k with
  | zero => intro _ i q; simp [C.injRun_of_le_start rev u f₁ f₂ _ le_rfl, blockRun]
  | succ k ih =>
    intro hk i q
    have hk' : k < Nt := hk
    rw [C.injRun_period_mul_succ rev u f₁ f₂ hk', C.blockRun_succ _ _ _ hk']
    refine congrArg (fun F : Fin B → Q → F2 => C.linkApply (linkAdd rev) ⟨k, hk'⟩ F i q)
      (funext fun i => funext fun q => ?_)
    split_ifs
    · rfl
    · rfl
    · exact ih hk'.le i q

/-- **The measured outcome of step `k`**, in either sector: the target of the CNOT holds the
error carried by the data block plus the first half of the pair. -/
theorem injRun_measTime_tgt (rev : Bool) (u : Fin B → Q → F2)
    (f₁ f₂ : Fin Nt → Q → F2) (k : Fin Nt) (q : Q) :
    C.injRun rev u f₁ f₂ (C.measTime k) ((C.gate k).tgt rev, q) =
      C.blockRun (linkAdd rev) u (fun k _ => f₂ k) k (C.gate k).data q + f₁ k q := by
  have h := C.injRun_period_mul_add_two_tgt rev u f₁ f₂ k.isLt q
  simp only [Fin.eta] at h
  rw [measTime, h, C.injRun_period_mul rev u f₁ f₂ k k.isLt.le]

/-- **After the last step** the errors are those carried along the chain. -/
theorem injRun_of_le (rev : Bool) (u : Fin B → Q → F2) (f₁ f₂ : Fin Nt → Q → F2) :
    ∀ t, C.start + C.period * Nt ≤ t → ∀ i q, C.injRun rev u f₁ f₂ t (i, q) =
      C.blockRun (linkAdd rev) u (fun k _ => f₂ k) Nt i q := by
  intro t
  induction t with
  | zero =>
    intro ht i q
    have h := C.injRun_period_mul rev u f₁ f₂ Nt le_rfl i q
    have hN : C.start + C.period * Nt = 0 := by omega
    rwa [hN] at h
  | succ t ih =>
    intro ht i q
    rcases Nat.eq_or_lt_of_le ht with h | h
    · rw [← h]
      exact C.injRun_period_mul rev u f₁ f₂ Nt le_rfl i q
    · rw [injRun_succ, C.mat_of_le rev (by omega), blin_resetSetMat_empty, Pi.add_apply,
        injSlice]
      simp only
      rw [injBlock_of_le _ _ _ (by omega), Pi.zero_apply, add_zero]
      exact ih (by omega) i q

/-- **The errors on the blocks have zero syndrome** when the initial errors and every half of
every pair have. -/
theorem injRun_mem_bker [Fintype Q] {K : Type*} {HX : Matrix K Q F2}
    (rev : Bool) {u : Fin B → Q → F2} (hu : (fun iq : Fin B × Q => u iq.1 iq.2) ∈ bker (Fin B) HX)
    {f₁ f₂ : Fin Nt → Q → F2} (h₁ : ∀ j, HX *ᵥ f₁ j = 0)
    (h₂ : ∀ j, HX *ᵥ f₂ j = 0) : ∀ t, C.injRun rev u f₁ f₂ t ∈ bker (Fin B) HX := by
  have hslice : ∀ t, C.injSlice f₁ f₂ t ∈ bker (Fin B) HX := by
    intro t
    rw [mem_bker]
    funext ⟨i, c⟩
    rw [mulVec_bdiag]
    have e : blk (C.injSlice f₁ f₂ t) i = C.injBlock f₁ f₂ t i := rfl
    rw [e, injBlock, mulVec_sum]
    simp only [Finset.sum_apply, Pi.zero_apply]
    refine sum_eq_zero fun j _ => ?_
    split_ifs <;> simp [mulVec_add, h₁, h₂]
  intro t
  induction t with
  | zero => exact hu
  | succ t ih => exact (bker (Fin B) HX).add_mem (blin_mem_bker _ ih) (hslice t)

end Run

end TeleChain

end SingleShotBlocks

namespace SingleShotCSS

open Relation SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc SingleShotBlocks
  HGPSSF CircuitMemory ConstantOverheadJointNoise SmallSetFlip FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The failure bound for chains of teleported gates** (Gottesman `arXiv:1310.2984v3`,
Theorem `thm:main` and Sections 6–7, eqs. (28)–(29)). Let `TeleTowerBound` hold with placement
degree `Vd ≥ 1`. For every chain `C` of `Nt` teleported gates on `B` blocks of `hgp H H` with
`T` rounds, every set `fin` of further transversal measurements (such as the final read-out),
and all schedules, stopped decoders, physical circuits, Steane-tower ancilla pairs `V k` with
stabilizer subspaces `Sp k`, laws and adversaries as in `TeleTowerBound`: the probability that
some tower fails or the chain fails on the run with the injected representatives is at most
`ε`. The gate steps are those of the chain, the measurements those of the chain and `fin`, and
the ancilla pair of step `k` is placed on the two ancilla blocks of step `k` right after their
reset (`TeleChain.pl`). -/
theorem TeleTowerBound.teleChain {H : Matrix κ ι F2} {S T B s K' Vd ℓ Nt : ℕ} {p ε : ℝ}
    (h : TeleTowerBound H S T B s K' Vd ℓ Nt p ε) (hVd : 1 ≤ Vd) (C : TeleChain B T Nt)
    (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    (V : Fin Nt → LinearCode F2 (Qb κ ι ⊕ Qb κ ι))
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (h0 : ∀ k, ∀ v : Symp (cssState (V k)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (cssState (V k)).out ((cssState (V k)).circ.frag.outFrame v 0)) ∈
        Sp k)
    (w : Finset (JointLoc (steaneTowers (fun k => cssState (V k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κ' : Finset (JointLoc (steaneTowers (fun k => cssState (V k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers (fun k => cssState (V k)) fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κ' Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ' Ψ x = 1) :
    (∑ ω : JointSampleOf (steaneTowers (fun k => cssState (V k)) fun _ => ℓ)
          (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
          (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) with
        ((∃ k, ¬ IsSupportedMod (Sp k) (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k)
            (pairRegion (towerReg (fun k => cssState (V k)) (fun _ => ℓ) ω k))) ∨
          BlockCircFail H τX τZ (C.mat false) (C.meas ∪ fin) decS decS₁
            (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 +
              towerInjX C.pl Sp (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω)
                (towerReg (fun k => cssState (V k)) (fun _ => ℓ) ω),
            readFlip ω.1.1.toLeft ω.1.2.1.1.2)
            (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 +
              towerInjZ C.pl Sp (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω)
                (towerReg (fun k => cssState (V k)) (fun _ => ℓ) ω),
            readFlip ω.1.1.toLeft ω.1.2.1.2.2)),
        jointWeight w κ' ω) ≤ ε :=
  h (C.mat false) (C.teleStep_mat false) (C.meas ∪ fin) τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ
    hsX hsZ hKX hKZ V Sp h0 w hw κ' hκ0 hκ1 C.pl C.pl
    (fun e => (C.card_filter_pl_le e).trans hVd) (fun e => (C.card_filter_pl_le e).trans hVd)

end SingleShotCSS
