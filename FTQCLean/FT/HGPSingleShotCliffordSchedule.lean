/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCliffordRead
import FTQCLean.FT.HGPSingleShotCompile
import FTQCLean.FT.Schema.CliffordTTeleport
import FTQCLean.FT.Schema.CliffordWordCompile

/-!
# The protocol of a compiled logical Clifford circuit

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–447) performs a logical Clifford circuit on
blocks of logical qubits by teleporting one block at a time through the encoded ancilla
`(I ⊗ Ū)|Φ̄⟩` of a gate `U` acting on that block, and by transversal CNOTs between blocks.
`CliffordWord.compileCliff` compiles a logical Clifford circuit on `2 Np` data blocks into a list of
out-and-back pairs on a register of `2 Np + 2` blocks, the data blocks followed by two spare
blocks; `CliffordWord.ttPairs` compiles a logical Clifford+T circuit in the same way, every `T`
gate into two pairs with no gate of their own. This file places that register on the first
`2 Np + 2` of the `B` blocks of the constant-overhead protocol and builds the protocol of a list
of pairs whose steps carry circuits of at most one Hadamard, phase or CNOT gate
(`SingleShotCSSFamily.pairsProtocol`), and from it the protocols of the two compiled circuits.

The schedule (`SingleShotCSS.CliffCompile.tele`, `SingleShotCSS.CliffCompile.link`) is the image
of the schedule `CliffordWord.outPairTele`, `CliffordWord.outPairLink` of the pairs under the
embedding `Fin (2 Np + 2) ↪ Fin B`; data block `i` sits on block `i`, the initial pairs on the
blocks `(2 j, 2 j + 1)`, and the blocks `2 Np` and `2 Np + 1` stay free. A quantity carried by the
blocks along a chain with this schedule is, on the embedded blocks, the quantity carried along the
chain of the pairs on the register (`SingleShotBlocks.TeleChain.blockRun_emb`,
`SingleShotCSS.CliffCompile.blockRun_logChain`). The gates of the pairs are Hadamard, phase and
CNOT gates, at most one per pair, so they are lists of encoded gates
(`FTQCLean.Tower.EncGate.encOfCirc`).

## Main definitions

* `SingleShotBlocks.TeleGate.map`: a teleported gate on embedded blocks.
* `FTQCLean.Tower.EncGate.ofCliff?`, `FTQCLean.Tower.EncGate.encOfCirc`: the encoded gates of a
  circuit of Hadamard, phase and CNOT gates.
* `SingleShotCSS.CliffCompile.tele`, `SingleShotCSS.CliffCompile.link`: the schedule of the pairs
  on the blocks of the protocol; `SingleShotCSS.CliffCompile.logChain`: the chain of the pairs on
  the register of the compile theorem.
* `SingleShotCSS.CliffCompile.initCode`: the codes of the initial pairs, encoded products of
  logical `|0⟩` and `|+⟩` states.
* `CliffordWord.IsEncPairs`: the gate of every pair is at most one Hadamard, phase or CNOT gate.
* `SingleShotCSSFamily.pairsProtocol`: the protocol of a list of pairs with circuits of at most
  one such gate at its steps;
  `SingleShotCSSFamily.cliffCircuitProtocol`, `SingleShotCSSFamily.ctTeleProtocol`: the protocols
  of a compiled logical Clifford circuit and of a compiled logical Clifford+T circuit.

## Main statements

* `SingleShotBlocks.TeleChain.blockRun_emb`: a chain whose gates and links are images under an
  embedding carries the same quantities on the embedded blocks.
* `SingleShotCSS.CliffCompile.isWellScheduled_tele`: the schedule is well formed;
  `SingleShotCSS.CliffCompile.finData_occ`: the data blocks are occupied at the end.
* `CliffordWord.isEncPairs_compileCliff`, `CliffordWord.isEncPairs_ttPairs`,
  `CliffordWord.IsEncPairs.map_toCliff_encOfCirc_outPairGate`: the gates of the compiled pairs
  are encoded gates.
* `CliffordWord.length_compileCliff_le`, `CliffordWord.length_ttPairs_le`: a circuit of `n` steps
  compiles into at most `8 n + 1` pairs; `CliffordWord.budget_compileCliff`,
  `CliffordWord.budget_ttPairs`: the towers of a circuit of `n` steps on `Np` initial pairs number
  at most `16 n + 2 + Np`.
* `SingleShotCSSFamily.isWellScheduled_pairsProtocol`,
  `SingleShotCSSFamily.synFree_pairsProtocol`: the protocol is well scheduled and its pairs have
  no syndrome; the same for `cliffCircuitProtocol` and `ctTeleProtocol`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Section 6,
lines 441–447.
-/

open Finset Matrix

namespace SingleShotBlocks

variable {B B' : ℕ}

/-- **A teleported gate on embedded blocks**: the image of its three blocks under an embedding. -/
def TeleGate.map (emb : Fin B' ↪ Fin B) (G : TeleGate B') : TeleGate B where
  data := emb G.data
  anc₁ := emb G.anc₁
  anc₂ := emb G.anc₂
  data_ne_anc₁ := fun h => G.data_ne_anc₁ (emb.injective h)
  data_ne_anc₂ := fun h => G.data_ne_anc₂ (emb.injective h)
  anc₁_ne_anc₂ := fun h => G.anc₁_ne_anc₂ (emb.injective h)

namespace TeleChain

/-- The additive action of a link between embedded blocks, on an embedded block, is the action of
the link on the restriction to the embedded blocks. -/
theorem linkAdd_map {V : Type*} [Add V] (emb : Fin B' ↪ Fin B) (rev : Bool)
    (e : Fin B' × Fin B') (F : Fin B → V) (i : Fin B') :
    linkAdd rev (Prod.map emb emb e) F (emb i) = linkAdd rev e (F ∘ emb) i := by
  cases rev <;> simp [linkAdd, linkPair, emb.injective.eq_iff]

/-- The action `linkSymp` of a link between embedded blocks commutes with the restriction to the
embedded blocks. -/
theorem linkSymp_map {Q : Type*} (emb : Fin B' ↪ Fin B) (e : Fin B' × Fin B')
    (F : Fin B → Q ⊕ Q → F2) (i : Fin B') :
    linkSymp (Prod.map emb emb e) F (emb i) = linkSymp e (F ∘ emb) i := by
  simp only [linkSymp, linkAdd_map]
  rfl

/-- The action `linkXZ` of a link between embedded blocks commutes with the restriction to the
embedded blocks. -/
theorem linkXZ_map {X0 Y0 : Type*} [AddCommGroup X0] [Module F2 X0] [AddCommGroup Y0]
    [Module F2 Y0] (emb : Fin B' ↪ Fin B) (e : Fin B' × Fin B') (F : Fin B → X0 × Y0)
    (i : Fin B') : linkXZ (Prod.map emb emb e) F (emb i) = linkXZ e (F ∘ emb) i := by
  simp only [linkXZ, linkAdd_map]
  rfl

/-- **A chain on embedded blocks carries the same quantities** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–447): if the gates and links of `C` are the images under `emb` of those of
`C'`, the action `lk` of the links commutes with the restriction to the embedded blocks, and the
outputs `out k F` depend only on the restriction of `F`, then on every embedded block the quantity
carried along `C` from `init` is the quantity carried along `C'` from the restriction of
`init`. -/
theorem blockRun_emb {T T' Nt : ℕ} (C : TeleChain B T Nt) (C' : TeleChain B' T' Nt)
    (emb : Fin B' ↪ Fin B) (hg : ∀ k, C.gate k = (C'.gate k).map emb)
    (hl : ∀ k, C.link k = (C'.link k).map (Prod.map emb emb)) {V : Type*} [Zero V]
    (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)
    (lk' : Fin B' × Fin B' → (Fin B' → V) → Fin B' → V)
    (hlk : ∀ e F i, lk (Prod.map emb emb e) F (emb i) = lk' e (F ∘ emb) i)
    (init : Fin B → V) (out : Fin Nt → (Fin B → V) → V) (out' : Fin Nt → (Fin B' → V) → V)
    (hout : ∀ k F, out k F = out' k (F ∘ emb)) :
    ∀ n i, C.blockRun lk init out n (emb i) = C'.blockRun lk' (init ∘ emb) out' n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    by_cases hn : n < Nt
    · rw [blockRun_succ _ _ _ _ hn, blockRun_succ _ _ _ _ hn]
      have hF : C.blockRun lk init out n ∘ emb = C'.blockRun lk' (init ∘ emb) out' n := funext ih
      have hw : (fun j => if j = (C.gate ⟨n, hn⟩).anc₂ then out ⟨n, hn⟩ (C.blockRun lk init out n)
          else if j = (C.gate ⟨n, hn⟩).data ∨ j = (C.gate ⟨n, hn⟩).anc₁ then 0
          else C.blockRun lk init out n j) ∘ emb = fun j =>
          if j = (C'.gate ⟨n, hn⟩).anc₂ then out' ⟨n, hn⟩ (C'.blockRun lk' (init ∘ emb) out' n)
          else if j = (C'.gate ⟨n, hn⟩).data ∨ j = (C'.gate ⟨n, hn⟩).anc₁ then 0
          else C'.blockRun lk' (init ∘ emb) out' n j := by
        funext j
        simp only [Function.comp_apply, hg, TeleGate.map, emb.injective.eq_iff, hout, hF, ih]
      rcases hl' : C'.link ⟨n, hn⟩ with _ | e
      · rw [C.linkApply_of_none _ (by rw [hl, hl']; rfl), C'.linkApply_of_none _ hl']
        exact congrFun hw i
      · rw [C.linkApply_of_some _ (by rw [hl, hl']; rfl), C'.linkApply_of_some _ hl', hlk, hw]
    · simp only [blockRun, hn, dite_false]
      exact ih i

end TeleChain

end SingleShotBlocks

/-! ### Encoded gates of a circuit -/

namespace FTQCLean.Tower.EncGate

variable {I : Type}

/-- **The encoded gate of an elementary Clifford gate**: a Hadamard, a phase or a CNOT gate is an
encoded gate; a controlled-`Z` or a Pauli gate is not. -/
def ofCliff? : CliffordGate I → Option (EncGate I)
  | .H p => some (.H p)
  | .S p => some (.S p)
  | .CNOT c t h => some (.CX c t h)
  | .CZ _ _ _ => none
  | .pauli _ => none

/-- **The encoded gates of a circuit**: its Hadamard, phase and CNOT gates, in order. -/
def encOfCirc (c : CliffordCircuit I) : List (EncGate I) :=
  c.filterMap ofCliff?

/-- A circuit has at least as many gates as encoded gates. -/
theorem length_encOfCirc_le (c : CliffordCircuit I) : (encOfCirc c).length ≤ c.length :=
  List.length_filterMap_le _ _

/-- A circuit of Hadamard, phase and CNOT gates is the circuit of its encoded gates. -/
theorem map_toCliff_encOfCirc {R : Type} {L : Finset R} {c : CliffordCircuit L}
    (h : ∀ g ∈ c, (ofCliff? g).isSome) : (encOfCirc c).map toCliff = c := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    have hc := ih fun g' hg' => h g' (List.mem_cons_of_mem g hg')
    have hg := h g List.mem_cons_self
    cases g <;> simp_all [encOfCirc, ofCliff?, toCliff]

end FTQCLean.Tower.EncGate

/-! ### The gates and the length of the compiled pairs -/

namespace CliffordWord

open FTQCLean.Tower

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **Pairs with encoded gates**: the gate of every pair is a single Hadamard, phase or CNOT gate,
or no gate. -/
def IsEncPairs (P : List (OutPair Bd K)) : Prop :=
  ∀ p ∈ P, p.gate.length ≤ 1 ∧ ∀ g ∈ p.gate, (EncGate.ofCliff? g).isSome

/-- The gates of the pairs of a step are single Hadamard, phase or CNOT gates, or no gate. -/
theorem isEncPairs_compileStep (s : CliffStep Bd K) : IsEncPairs (compileStep s) := by
  cases s with
  | had q => simp [IsEncPairs, compileStep, EncGate.ofCliff?]
  | phase q => simp [IsEncPairs, compileStep, EncGate.ofCliff?]
  | cnot c t h =>
    simp only [IsEncPairs, compileStep]
    split_ifs <;> simp [samePairs, crossPairs, EncGate.ofCliff?]

/-- **The gates of the compiled pairs** are single Hadamard, phase or CNOT gates, or no gate. -/
theorem isEncPairs_compileCliff (hBd : 0 < Bd) (Cl : List (CliffStep Bd K)) :
    IsEncPairs (compileCliff hBd Cl) := by
  intro p hp
  simp only [compileCliff, List.mem_append, List.mem_flatMap, List.mem_singleton] at hp
  rcases hp with ⟨s, -, hs⟩ | rfl
  · exact isEncPairs_compileStep s p hs
  · simp

/-- **The gates of the pairs of a compiled Clifford+T circuit** are single Hadamard, phase or
CNOT gates, or no gate: the `T` and the correction pairs carry the empty circuit. -/
theorem isEncPairs_ttPairs (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) :
    IsEncPairs (ttPairs hBd Ct) := by
  intro p hp
  simp only [ttPairs, List.mem_append, List.mem_flatMap, List.mem_singleton] at hp
  rcases hp with ⟨s | q, -, hs⟩ | rfl
  · exact isEncPairs_compileStep s p hs
  · simp only [ttStepPairs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp
  · simp

omit [Fintype K] [DecidableEq K] in
/-- **The gate of every step of the chain of pairs with encoded gates** is a list of at most one
encoded gate. -/
theorem IsEncPairs.gate_outPairGate {P : List (OutPair Bd K)} (hP : IsEncPairs P)
    (k : Fin (2 * P.length)) :
    (outPairGate P k).length ≤ 1 ∧ ∀ g ∈ outPairGate P k, (EncGate.ofCliff? g).isSome := by
  unfold CliffordWord.outPairGate
  split_ifs
  · exact hP _ (List.getElem_mem _)
  · simp

omit [Fintype K] [DecidableEq K] in
/-- The gates of the chain of pairs with encoded gates are the circuits of their encoded gates. -/
theorem IsEncPairs.map_toCliff_encOfCirc_outPairGate {R : Type} {L : Finset R}
    {P : List (OutPair Bd L)} (hP : IsEncPairs P) (k : Fin (2 * P.length)) :
    (EncGate.encOfCirc (outPairGate P k)).map EncGate.toCliff = outPairGate P k :=
  EncGate.map_toCliff_encOfCirc (hP.gate_outPairGate k).2

omit [Fintype K] [DecidableEq K] in
/-- The gates of the chain of the compiled pairs are the circuits of their encoded gates. -/
theorem map_toCliff_encOfCirc_outPairGate {R : Type} [DecidableEq R] {L : Finset R}
    (hBd : 0 < Bd) (Cl : List (CliffStep Bd L))
    (k : Fin (2 * (compileCliff hBd Cl).length)) :
    (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)).map EncGate.toCliff =
      outPairGate (compileCliff hBd Cl) k :=
  (isEncPairs_compileCliff hBd Cl).map_toCliff_encOfCirc_outPairGate k

/-- A step of a logical Clifford circuit compiles into at most eight pairs. -/
theorem length_compileStep_le (s : CliffStep Bd K) : (compileStep s).length ≤ 8 := by
  cases s with
  | had q => simp [compileStep]
  | phase q => simp [compileStep]
  | cnot c t h =>
    simp only [compileStep]
    split_ifs <;> simp [samePairs, crossPairs]

omit [Fintype K] [DecidableEq K] in
/-- A list of steps, each compiled into at most eight pairs, with one final pair, compiles into
at most `8 n + 1` pairs. -/
theorem length_flatMap_append_le {α : Type*} (f : α → List (OutPair Bd K))
    (hf : ∀ a, (f a).length ≤ 8) (L : List α) (p : OutPair Bd K) :
    (L.flatMap f ++ [p]).length ≤ 8 * L.length + 1 := by
  rw [List.length_append, List.length_singleton, add_le_add_iff_right]
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := hf a
    omega

/-- **A logical Clifford circuit of `n` gates compiles into at most `8 n + 1` pairs.** -/
theorem length_compileCliff_le (hBd : 0 < Bd) (Cl : List (CliffStep Bd K)) :
    (compileCliff hBd Cl).length ≤ 8 * Cl.length + 1 :=
  length_flatMap_append_le _ length_compileStep_le Cl _

/-- **A logical Clifford+T circuit of `n` steps compiles into at most `8 n + 1` pairs**: a
Clifford step into at most eight, a `T` gate into two. -/
theorem length_ttPairs_le (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) :
    (ttPairs hBd Ct).length ≤ 8 * Ct.length + 1 :=
  length_flatMap_append_le _ (fun s => by
    cases s with
    | cliff s => exact length_compileStep_le s
    | t q => simp [ttStepPairs]) Ct _

omit [Fintype K] [DecidableEq K] in
/-- **The tower budget of a nonempty list of at most `8 n + 1` pairs**: `2 |P|` gate towers and
`Np` initial towers are at most `16 n + 2 + Np` towers, and there is a gate tower. -/
theorem budget_of_length_le {P : List (OutPair Bd K)} {n : ℕ} (hP : P ≠ [])
    (hn : P.length ≤ 8 * n + 1) (Np : ℕ) :
    2 * P.length + Np ≤ 16 * n + 2 + Np ∧ 0 < 2 * P.length := by
  have := List.length_pos_of_ne_nil hP
  omega

/-- **The tower budget of a compiled circuit**: `2 |P|` gate towers and `Np` initial towers,
`P` the compiled pairs, are at most `16 |Cl| + 2 + Np` towers, and there is a gate tower. -/
theorem budget_compileCliff (hBd : 0 < Bd) (Cl : List (CliffStep Bd K)) (Np : ℕ) :
    2 * (compileCliff hBd Cl).length + Np ≤ 16 * Cl.length + 2 + Np ∧
      0 < 2 * (compileCliff hBd Cl).length :=
  budget_of_length_le (compileCliff_ne_nil hBd Cl) (length_compileCliff_le hBd Cl) Np

/-- **The tower budget of a compiled Clifford+T circuit**: `2 |P|` gate towers and `Np` initial
towers, `P = ttPairs Ct`, are at most `16 |Ct| + 2 + Np` towers, and there is a gate tower. -/
theorem budget_ttPairs (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) (Np : ℕ) :
    2 * (ttPairs hBd Ct).length + Np ≤ 16 * Ct.length + 2 + Np ∧
      0 < 2 * (ttPairs hBd Ct).length :=
  budget_of_length_le (ttPairs_ne_nil hBd Ct) (length_ttPairs_le hBd Ct) Np

end CliffordWord

/-! ### The schedule of the compiled pairs on the blocks of the protocol -/

namespace SingleShotCSS

namespace CliffCompile

open SingleShotBlocks SingleShotBlocks.TeleChain CliffordWord CnotCompile

variable {K : Type} {B Np : ℕ} (hB : 2 * Np + 2 ≤ B)

/-- **The register of the compile theorem on the blocks of the protocol**: block `i` of the
register of `2 Np` data blocks and two spare blocks is block `i` of the protocol. -/
def regEmb : Fin (2 * Np + 2) ↪ Fin B :=
  Fin.castLEEmb hB

/-- **The schedule of the compiled pairs**: the teleported gates `outPairTele P` of the pairs on
the embedded register. -/
def tele (P : List (OutPair (2 * Np) K)) (k : Fin (2 * P.length)) : TeleGate B :=
  (outPairTele P k).map (regEmb hB)

/-- **The links of the compiled pairs**: the links `outPairLink P` of the pairs on the embedded
register. -/
def link (P : List (OutPair (2 * Np) K)) (k : Fin (2 * P.length)) : Option (Fin B × Fin B) :=
  (outPairLink P k).map (Prod.map (regEmb hB) (regEmb hB))

/-- The two blocks of every link are distinct. -/
theorem link_ne (P : List (OutPair (2 * Np) K)) (k : Fin (2 * P.length)) (e : Fin B × Fin B)
    (h : link hB P k = some e) : e.1 ≠ e.2 := by
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 h
  exact fun h' => (outPairLink_spec P he').1 ((regEmb hB).injective h')

/-- The even steps teleport the block of their pair out to the second free block. -/
theorem tele_even (P : List (OutPair (2 * Np) K)) {m : ℕ} (h : 2 * m < 2 * P.length) :
    tele hB P ⟨2 * m, h⟩ = outGate hB (P[m]'(by omega)).blk := by
  rw [tele, outPairTele_even]
  rfl

/-- The odd steps teleport the block of their pair back. -/
theorem tele_odd (P : List (OutPair (2 * Np) K)) {m : ℕ} (h : 2 * m + 1 < 2 * P.length) :
    tele hB P ⟨2 * m + 1, h⟩ = backGate hB (P[m]'(by omega)).blk := by
  rw [tele, outPairTele_odd]
  rfl

/-- No link after the even steps. -/
theorem link_even (P : List (OutPair (2 * Np) K)) {m : ℕ} (h : 2 * m < 2 * P.length) :
    link hB P ⟨2 * m, h⟩ = none := by
  rw [link, outPairLink_even]
  rfl

/-- The link after step `2 m + 1`: the link of pair `m` between the blocks of its data blocks. -/
theorem link_odd (P : List (OutPair (2 * Np) K)) {m : ℕ} (h : 2 * m + 1 < 2 * P.length) :
    link hB P ⟨2 * m + 1, h⟩ =
      (P[m]'(by omega)).link.map fun e => (dataBlock hB e.1, dataBlock hB e.2) := by
  rw [link, outPairLink_odd, Option.map_map]
  rfl

/-- The occupied blocks at the start: the data blocks. -/
theorem schedOcc_zero (P : List (OutPair (2 * Np) K)) (i : Fin B) :
    schedOcc (tele hB P) (initL hB) (initR hB) 0 i = if (i : ℕ) < 2 * Np then 1 else 0 := by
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

/-- The occupied blocks after step `2 m`: the data blocks other than that of pair `m`, and the
second free block. -/
theorem schedOcc_odd (P : List (OutPair (2 * Np) K)) {m : ℕ} (hm : m < P.length)
    (heven : ∀ i : Fin B, schedOcc (tele hB P) (initL hB) (initR hB) (2 * m) i =
      if (i : ℕ) < 2 * Np then 1 else 0) (i : Fin B) :
    schedOcc (tele hB P) (initL hB) (initR hB) (2 * m + 1) i =
      if (i : ℕ) = 2 * Np + 1 then 1
      else if (i : ℕ) = (P[m]'hm).blk ∨ (i : ℕ) = 2 * Np then 0
      else if (i : ℕ) < 2 * Np then 1 else 0 := by
  rw [schedOcc_succ _ _ _ (by omega : 2 * m < 2 * P.length), tele_even, heven]
  simp only [outGate, spare₁, spare₂, dataBlock, Fin.ext_iff]

/-- **After every even number of steps the occupied blocks are the data blocks.** -/
theorem schedOcc_even (P : List (OutPair (2 * Np) K)) :
    ∀ m, m ≤ P.length → ∀ i : Fin B,
      schedOcc (tele hB P) (initL hB) (initR hB) (2 * m) i = if (i : ℕ) < 2 * Np then 1 else 0
  | 0, _, i => schedOcc_zero hB P i
  | m + 1, hm, i => by
    have hodd := schedOcc_odd hB P (by omega) (schedOcc_even P m (by omega))
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      schedOcc_succ _ _ _ (by omega : 2 * m + 1 < 2 * P.length), tele_odd, hodd]
    simp only [backGate, spare₁, spare₂, dataBlock, Fin.ext_iff]
    have := (P[m]'(by omega)).blk.isLt
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **The schedule of the compiled pairs is well formed** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–447): distinct initial blocks, every step teleports an occupied block
through two free blocks, and the two blocks of every link are data blocks, occupied after the
step of the link. -/
theorem isWellScheduled_tele (P : List (OutPair (2 * Np) K)) :
    IsWellScheduled (tele hB P) (link hB P) (initL hB) (initR hB) := by
  refine ⟨injective_init hB, fun k => ?_, fun k e he => ?_⟩
  · obtain ⟨k, hk⟩ := k
    obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
    · have := (P[m]'(by omega)).blk.isLt
      simp only [tele_even, outGate, schedOcc_even hB P m (by omega), spare₁, spare₂, dataBlock]
      simp
    · have := (P[m]'(by omega)).blk.isLt
      simp only [tele_odd, backGate, schedOcc_odd hB P (by omega)
        (schedOcc_even hB P m (by omega)), spare₁, spare₂, dataBlock]
      simp
      omega
  · obtain ⟨k, hk⟩ := k
    obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
    · rw [link_even] at he
      exact nomatch he
    · rw [link_odd] at he
      obtain ⟨e', -, rfl⟩ := Option.map_eq_some_iff.1 he
      have e2 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      simp only [e2, schedOcc_even hB P (m + 1) (by omega), dataBlock]
      simp

/-- The read-out points `CnotCompile.finData` lie at the last round on blocks occupied at the end
of the schedule of the compiled pairs. -/
theorem finData_occ (P : List (OutPair (2 * Np) K)) (T : ℕ) :
    ∀ x ∈ finData hB T, x.1 = Fin.last T ∧
      schedOcc (tele hB P) (initL hB) (initR hB) (2 * P.length) x.2 = 1 := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  refine ⟨rfl, ?_⟩
  rw [schedOcc_even hB P _ le_rfl]
  simp [dataBlock]

/-- **The chain of the pairs on the register of the compile theorem**: the teleported gates
`outPairTele P` and the links `outPairLink P` on the `2 Np + 2` blocks of the register, with the
period and the steps without gates of a chain `Ch` on the blocks of the protocol. -/
def logChain {T : ℕ} (P : List (OutPair (2 * Np) K)) (Ch : TeleChain B T (2 * P.length)) :
    TeleChain (2 * Np + 2) T (2 * P.length) where
  gate := outPairTele P
  link := outPairLink P
  link_ne _ _ h := (outPairLink_spec P h).1
  period := Ch.period
  four_le_period := Ch.four_le_period
  off := Ch.off
  period_mul_le := Ch.period_mul_le

omit hB in
/-- The teleported gates of the chain of the pairs are `outPairTele P`. -/
theorem logChain_gate {T : ℕ} (P : List (OutPair (2 * Np) K))
    (Ch : TeleChain B T (2 * P.length)) : (logChain P Ch).gate = outPairTele P :=
  rfl

omit hB in
/-- The links of the chain of the pairs are `outPairLink P`. -/
theorem logChain_link {T : ℕ} (P : List (OutPair (2 * Np) K))
    (Ch : TeleChain B T (2 * P.length)) : (logChain P Ch).link = outPairLink P :=
  rfl

/-- **The run of a chain with the schedule of the compiled pairs is the run of the chain of the
pairs** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–447): on the blocks of the register,
a quantity carried along `Ch` (with the links acting compatibly with the embedding, as
`linkSymp_map` and `linkXZ_map` state) is the quantity carried along `logChain P Ch` from the
restriction of the initial values. -/
theorem blockRun_logChain {T : ℕ} (P : List (OutPair (2 * Np) K))
    (Ch : TeleChain B T (2 * P.length)) (hg : Ch.gate = tele hB P) (hl : Ch.link = link hB P)
    {V : Type*} [Zero V] (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)
    (lk' : Fin (2 * Np + 2) × Fin (2 * Np + 2) → (Fin (2 * Np + 2) → V) → Fin (2 * Np + 2) → V)
    (hlk : ∀ e F i, lk (Prod.map (regEmb hB) (regEmb hB) e) F (regEmb hB i) =
      lk' e (F ∘ regEmb hB) i)
    (init : Fin B → V) (out : Fin (2 * P.length) → (Fin B → V) → V)
    (out' : Fin (2 * P.length) → (Fin (2 * Np + 2) → V) → V)
    (hout : ∀ k F, out k F = out' k (F ∘ regEmb hB)) :
    ∀ n i, Ch.blockRun lk init out n (regEmb hB i) =
      (logChain P Ch).blockRun lk' (init ∘ regEmb hB) out' n i :=
  blockRun_emb Ch (logChain P Ch) (regEmb hB) (fun k => by rw [hg]; rfl)
    (fun k => by rw [hl]; rfl) lk lk' hlk init out out' hout

/-! ### The initial pairs -/

open FTQCLean.Tower HGPSSF

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

omit hB in
/-- **The code of initial pair `j`** (Gottesman `arXiv:1310.2984v3`, Section 6): the pair code of
the encoded products of logical `|0⟩` and `|+⟩` states of its two data blocks, `inp i p = true`
for `|+⟩`. -/
noncomputable def initCode (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode H) → Bool)
    (j : Fin Np) : LinearCode F2 (Qb κ ι ⊕ Qb κ ι) :=
  pairCode (cssInCode (hgpEngineCode H) (inp (pairFst j)))
    (cssInCode (hgpEngineCode H) (inp (pairSnd j)))

omit hB in
/-- The codes of the initial pairs have no syndrome on either block. -/
theorem pairCodeSynFree_initCode (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode H) → Bool)
    (j : Fin Np) : PairCodeSynFree H (initCode inp j) :=
  pairCodeSynFree_pairCode (isLogicalCSS_cssInCode _) (isLogicalCSS_cssInCode _)

end CliffCompile

open FTQCLean.Tower HGPSSF in
/-- **The pairs of teleported logical Clifford gates on CSS initial pairs have no syndrome** when
the codes of the initial pairs have none: the encoded ancillas (`PairPrep.synFree_ofGates`) and
the CSS states of the initial pairs (`PairPrep.synFree_ofCSS`). -/
theorem CSSProtocol.synFree_cliffPrep {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] {H : Matrix κ ι F2} {Nt Ni : ℕ}
    (gs : Fin Nt → List (EncGate (cssLogPiv (hgpEngineCode H))))
    (hgs : ∀ k, 2 * #(cssLogPiv (hgpEngineCode H)) + (gs k).length ≤ 2 * Fintype.card (Qb κ ι))
    (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) (hV : ∀ j, PairCodeSynFree H (V0 j))
    (c : Fin (Nt + Ni)) : (CSSProtocol.cliffPrep gs hgs V0 c).SynFree := by
  refine Fin.addCases (fun k => ?_) (fun j => ?_) c
  · rw [CSSProtocol.cliffPrep, Fin.append_left]
    exact PairPrep.synFree_ofGates _ _
  · rw [CSSProtocol.cliffPrep, Fin.append_right]
    exact PairPrep.synFree_ofCSS (hV j)

end SingleShotCSS

/-! ### The protocol of a compiled circuit -/

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks HGPSSF FTQCLean FTQCLean.Tower CliffordWord

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- **The ancilla of a circuit of at most one gate fits a tower**: `2 k + |gs| ≤ 2 N` for the
encoded gates `gs` of a circuit with at most one gate, since `k < N` (`card_cssLogPiv_lt`). -/
theorem hgs_of_length_le_one (F : SingleShotCSSFamily κ ι D R) (m : ℕ)
    {g : CliffordCircuit (cssLogPiv (hgpEngineCode (F.H m)))} (hg : g.length ≤ 1) :
    2 * #(cssLogPiv (hgpEngineCode (F.H m))) + (EncGate.encOfCirc g).length ≤
      2 * Fintype.card (Qb (κ m) (ι m)) := by
  have h1 := F.card_cssLogPiv_lt m
  have h2 := (EncGate.length_encOfCirc_le g).trans hg
  omega

/-- **The ancilla of every step fits a tower**: the steps of pairs with encoded gates have at
most one gate. -/
theorem hgs_of_isEncPairs (F : SingleShotCSSFamily κ ι D R) (m : ℕ) {Bd : ℕ}
    {P : List (OutPair Bd (cssLogPiv (hgpEngineCode (F.H m))))} (hP : IsEncPairs P)
    (k : Fin (2 * P.length)) :
    2 * #(cssLogPiv (hgpEngineCode (F.H m))) + (EncGate.encOfCirc (outPairGate P k)).length ≤
      2 * Fintype.card (Qb (κ m) (ι m)) :=
  F.hgs_of_length_le_one m (hP.gate_outPairGate k).1

/-- **The ancilla of every step of the compiled pairs of a Clifford circuit fits a tower.** -/
theorem hgs_compileCliff (F : SingleShotCSSFamily κ ι D R) (m : ℕ) {Bd : ℕ} (hBd : 0 < Bd)
    (Cl : List (CliffStep Bd (cssLogPiv (hgpEngineCode (F.H m)))))
    (k : Fin (2 * (compileCliff hBd Cl).length)) :
    2 * #(cssLogPiv (hgpEngineCode (F.H m))) +
        (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)).length ≤
      2 * Fintype.card (Qb (κ m) (ι m)) :=
  F.hgs_of_isEncPairs m (isEncPairs_compileCliff hBd Cl) k

/-- **The ancilla of every step of the compiled pairs of a Clifford+T circuit fits a tower.** -/
theorem hgs_ttPairs (F : SingleShotCSSFamily κ ι D R) (m : ℕ) {Bd : ℕ} (hBd : 0 < Bd)
    (Ct : List (CTStep Bd (cssLogPiv (hgpEngineCode (F.H m)))))
    (k : Fin (2 * (ttPairs hBd Ct).length)) :
    2 * #(cssLogPiv (hgpEngineCode (F.H m))) +
        (EncGate.encOfCirc (outPairGate (ttPairs hBd Ct) k)).length ≤
      2 * Fintype.card (Qb (κ m) (ι m)) :=
  F.hgs_of_isEncPairs m (isEncPairs_ttPairs hBd Ct) k

/-- **The protocol of a list of out-and-back pairs with gates of at most one gate each**
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and Section 6, lines 441–447): the protocol
`cliffProtocol` of the family with the schedule and the links of the pairs `P` on the first
`2 Np + 2` blocks, the encoded gates of the circuits `g k` of the steps, and the initial pairs
`CliffCompile.initCode inp j` on the blocks `(2 j, 2 j + 1)`. The gates of the pairs themselves
are `g = outPairGate P`. -/
noncomputable def pairsProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt W m B : ℕ) {Np : ℕ} (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (P : List (OutPair (2 * Np) (cssLogPiv (hgpEngineCode (F.H m)))))
    (g : Fin (2 * P.length) → CliffordCircuit (cssLogPiv (hgpEngineCode (F.H m))))
    (hg : ∀ k, (g k).length ≤ 1) : CSSProtocol (F.H m) B (2 * P.length) Np :=
  F.cliffProtocol s hs S₀ βt W m B _ Np (CliffCompile.tele hB P) (CliffCompile.link hB P)
    (CliffCompile.link_ne hB P) (fun k => EncGate.encOfCirc (g k))
    (fun k => F.hgs_of_length_le_one m (hg k)) (CnotCompile.initL hB) (CnotCompile.initR hB)
    (CliffCompile.initCode inp)

/-- **The protocol of a compiled logical Clifford circuit** (Gottesman `arXiv:1310.2984v3`,
Theorem 1 and Section 6, lines 441–447): the protocol `pairsProtocol` of the pairs
`compileCliff Cl` with their own gates. -/
noncomputable def cliffCircuitProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) :
    CSSProtocol (F.H m) B (2 * (compileCliff (by omega) Cl).length) Np :=
  F.pairsProtocol s hs S₀ βt W m B hB inp _ (outPairGate _)
    fun k => ((isEncPairs_compileCliff _ Cl).gate_outPairGate k).1

/-- **The protocol of a compiled logical Clifford+T circuit** (Gottesman `arXiv:1310.2984v3`,
Theorem 1 and Section 6, lines 441–449): the protocol `pairsProtocol` of the pairs `ttPairs Ct`
with their own gates, in which every `T` gate is two pairs with the empty circuit, the `T` pair
and its correction pair. -/
noncomputable def ctTeleProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) :
    CSSProtocol (F.H m) B (2 * (ttPairs (by omega) Ct).length) Np :=
  F.pairsProtocol s hs S₀ βt W m B hB inp _ (outPairGate _)
    fun k => ((isEncPairs_ttPairs _ Ct).gate_outPairGate k).1

/-- **The chain of the protocol of a list of pairs** has the schedule and the links of the pairs
on the embedded register, so `CliffCompile.blockRun_logChain` applies to it. -/
theorem chain_pairsProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt W m B : ℕ) {Np : ℕ} (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (P : List (OutPair (2 * Np) (cssLogPiv (hgpEngineCode (F.H m)))))
    (g : Fin (2 * P.length) → CliffordCircuit (cssLogPiv (hgpEngineCode (F.H m))))
    (hg : ∀ k, (g k).length ≤ 1) :
    (F.pairsProtocol s hs S₀ βt W m B hB inp P g hg).chain.gate = CliffCompile.tele hB P ∧
      (F.pairsProtocol s hs S₀ βt W m B hB inp P g hg).chain.link = CliffCompile.link hB P :=
  ⟨rfl, rfl⟩

/-- **The chain of the protocol of a compiled circuit** has the schedule and the links of the
compiled pairs on the embedded register, so `CliffCompile.blockRun_logChain` applies to it. -/
theorem chain_cliffCircuitProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) :
    (F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).chain.gate =
        CliffCompile.tele hB (compileCliff (by omega) Cl) ∧
      (F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).chain.link =
        CliffCompile.link hB (compileCliff (by omega) Cl) :=
  F.chain_pairsProtocol s hs S₀ βt W m B hB inp _ _ _

/-- **The chain of the protocol of a compiled Clifford+T circuit** has the schedule and the links
of the pairs `ttPairs Ct` on the embedded register. -/
theorem chain_ctTeleProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) :
    (F.ctTeleProtocol s hs S₀ βt W m B hNp hB inp Ct).chain.gate =
        CliffCompile.tele hB (ttPairs (by omega) Ct) ∧
      (F.ctTeleProtocol s hs S₀ βt W m B hNp hB inp Ct).chain.link =
        CliffCompile.link hB (ttPairs (by omega) Ct) :=
  F.chain_pairsProtocol s hs S₀ βt W m B hB inp _ _ _

/-- **The protocol of a list of pairs is well scheduled.** -/
theorem isWellScheduled_pairsProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt W m B : ℕ) {Np : ℕ} (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (P : List (OutPair (2 * Np) (cssLogPiv (hgpEngineCode (F.H m)))))
    (g : Fin (2 * P.length) → CliffordCircuit (cssLogPiv (hgpEngineCode (F.H m))))
    (hg : ∀ k, (g k).length ≤ 1) :
    IsWellScheduled (F.pairsProtocol s hs S₀ βt W m B hB inp P g hg).tele
      (F.pairsProtocol s hs S₀ βt W m B hB inp P g hg).link
      (F.pairsProtocol s hs S₀ βt W m B hB inp P g hg).init₁
      (F.pairsProtocol s hs S₀ βt W m B hB inp P g hg).init₂ :=
  CliffCompile.isWellScheduled_tele hB P

/-- **The protocol of a compiled circuit is well scheduled.** -/
theorem isWellScheduled_cliffCircuitProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ)
    (hs : 0 < s) (S₀ βt W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) :
    IsWellScheduled (F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).tele
      (F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).link
      (F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).init₁
      (F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).init₂ :=
  F.isWellScheduled_pairsProtocol s hs S₀ βt W m B hB inp _ _ _

/-- **The protocol of a compiled Clifford+T circuit is well scheduled.** -/
theorem isWellScheduled_ctTeleProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ)
    (hs : 0 < s) (S₀ βt W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) :
    IsWellScheduled (F.ctTeleProtocol s hs S₀ βt W m B hNp hB inp Ct).tele
      (F.ctTeleProtocol s hs S₀ βt W m B hNp hB inp Ct).link
      (F.ctTeleProtocol s hs S₀ βt W m B hNp hB inp Ct).init₁
      (F.ctTeleProtocol s hs S₀ βt W m B hNp hB inp Ct).init₂ :=
  F.isWellScheduled_pairsProtocol s hs S₀ βt W m B hB inp _ _ _

/-- **The pairs of the protocol of a list of pairs have no syndrome**: the encoded ancillas of
the gates (`PairPrep.synFree_ofGates`) and the CSS states of the initial pairs
(`CliffCompile.pairCodeSynFree_initCode`). -/
theorem synFree_pairsProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt W m B : ℕ) {Np : ℕ} (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (P : List (OutPair (2 * Np) (cssLogPiv (hgpEngineCode (F.H m)))))
    (g : Fin (2 * P.length) → CliffordCircuit (cssLogPiv (hgpEngineCode (F.H m))))
    (hg : ∀ k, (g k).length ≤ 1) (c : Fin (2 * P.length + Np)) :
    ((F.pairsProtocol s hs S₀ βt W m B hB inp P g hg).prep c).SynFree :=
  CSSProtocol.synFree_cliffPrep (fun k => EncGate.encOfCirc (g k))
    (fun k => F.hgs_of_length_le_one m (hg k)) (CliffCompile.initCode inp)
    (CliffCompile.pairCodeSynFree_initCode inp) c

/-- **The pairs of the protocol of a compiled circuit have no syndrome.** -/
theorem synFree_cliffCircuitProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m)))))
    (c : Fin (2 * (compileCliff (by omega) Cl).length + Np)) :
    ((F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).prep c).SynFree :=
  F.synFree_pairsProtocol s hs S₀ βt W m B hB inp _ _ _ c

/-- **The pairs of the protocol of a compiled Clifford+T circuit have no syndrome.** -/
theorem synFree_ctTeleProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m)))))
    (c : Fin (2 * (ttPairs (by omega) Ct).length + Np)) :
    ((F.ctTeleProtocol s hs S₀ βt W m B hNp hB inp Ct).prep c).SynFree :=
  F.synFree_pairsProtocol s hs S₀ βt W m B hB inp _ _ _ c

end SingleShotCSSFamily
