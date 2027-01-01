/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.Teleport

/-!
# The branch protocols of the teleported Clifford+T protocol

Gottesman (`arXiv:1310.2984v3`, §6, lines 441–449, line 573 and line 580) teleports a `T` gate
through `(I ⊗ T)|Φ⟩` and then the Clifford correction `S^b` through `(I ⊗ S^b)|Φ⟩`, the bit `b`
chosen from the Bell outcome of the `T` step. Only the state `(I ⊗ T)|Φ⟩` is a magic state; the
correction pair `(I ⊗ S)|Φ⟩` is a stabilizer state that the towers of the protocol prepare
themselves, as encoded ancillas of the phase gate.

This file describes, for the compiled chain `CliffordWord.ttPairs Ct` of a logical Clifford+T
circuit `Ct`, the choice between two honest preparations at every gate slot. The preparation of
`SingleShotCSSFamily.ctTeleProtocol` at gate `k` is the encoded ancilla of the circuit of the
pair, empty at the `T` and the correction pairs; the alternate preparation
`SingleShotCSSFamily.ttAlt` is the encoded ancilla of the circuit of the step when every
correction bit is `1`, so `(I ⊗ S_q)|Φ⟩` at a correction pair. On the correction bits `c`, gate
`k` uses the alternate preparation exactly when `CliffordWord.ttUse c Ct k` holds, that is at the
correction pair of a `T` gate whose bit is `1`. The chosen preparations are those of the branch
protocol `SingleShotCSSFamily.ctBranchProtocol`, the protocol of the pairs with the circuits
`ttCirc c Ct k` of the steps on the branch `c`. Only the gate slots of the `T` pairs
(`CliffordWord.ttMagic`) still need a supplied state: at every other gate slot the state of the
chosen preparation is the state `suppliedRho` of the supply of `T` and correction pairs of
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Teleport.lean`.

## Main definitions

* `CliffordWord.ttUse`: the gate slots that use the alternate preparation on the branch `c`.
* `CliffordWord.ttMagic`: the gate slots of the `T` pairs.
* `CliffordWord.TTSlot.tQubit`, `CliffordWord.ttTQubit`: the qubit of the `T` gate at the slot of
  a `T` pair.
* `SingleShotCSSFamily.ttAlt`: the alternate preparation of every gate slot.
* `SingleShotCSSFamily.ctBranchProtocol`: the protocol of the branch `c`.

## Main statements

* `CliffordWord.ttCirc_eq_ite`: the circuit of a step on the branch `c` is the circuit with every
  correction bit `1` where `ttUse` holds and the circuit of the pairs otherwise.
* `CliffordWord.ttUse_ttRule_congr`: the choice is causal.
* `SingleShotCSSFamily.prep_castAdd_ctBranchProtocol`: the preparations of the branch protocol are
  the chosen ones.
* `SingleShotCSSFamily.rho_ite_ttUse_eq_suppliedRho`: outside the `T` pairs the state of the
  chosen preparation is the supplied state.
* `CliffordWord.mem_ttMagic_iff_isSome`, `CliffordWord.ttPairState_of_ttTQubit_eq_some`: the
  slots of the `T` pairs are those with a `T` qubit `q`, and their supplied state is the
  vectorization state of `T_q`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §6.
-/

open Finset

namespace CliffordWord

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- A slot is the `T` pair of a `T` gate. -/
def TTSlot.isTOut : TTSlot K → Bool
  | .tOut _ _ => true
  | _ => false

/-- **The steps that use the alternate preparation on the correction bits `c`**: the even step of
the correction pair of the `i`-th `T` gate when `c i` holds. -/
noncomputable def ttUse (c : ℕ → Bool) (Ct : List (CTStep Bd K)) (k : ℕ) : Bool :=
  if k % 2 = 0 then
    match ttSlot Ct 0 (k / 2) with
    | .corr i _ => c i
    | _ => false
  else false

/-- **The circuit of a step on the correction bits `c`** is the circuit with every correction bit
`1` at the steps of `ttUse c`, and the circuit with every correction bit `0` (the circuit of the
pairs, `outPairGate_ttPairs`) at the other steps. -/
theorem ttCirc_eq_ite (c : ℕ → Bool) (Ct : List (CTStep Bd K)) (k : ℕ) :
    ttCirc c Ct k =
      if ttUse c Ct k then ttCirc (fun _ => true) Ct k else ttCirc (fun _ => false) Ct k := by
  by_cases hk : k % 2 = 0
  · rcases hs : ttSlot Ct 0 (k / 2) with g | ⟨i, q⟩ | ⟨i, q⟩
    · simp [ttUse, ttCirc, hk, hs, slotCirc]
    · simp [ttUse, ttCirc, hk, hs, slotCirc]
    · cases hc : c i <;> simp [ttUse, ttCirc, hk, hs, slotCirc, hc]
  · simp [ttUse, ttCirc, hk]

/-- **The choice of the alternate preparation is causal**: on the correction bits `ttRule` of a
history of Bell outcomes, whether step `k` uses the alternate preparation depends only on the
Bell outcomes of the steps before `k` (`ttCirc_ttRule_congr`). -/
theorem ttUse_ttRule_congr (hBd : 0 < Bd) (Ct : List (CTStep Bd K))
    {hist hist' : Fin (2 * (ttPairs hBd Ct).length) → Symp K F2} (k : ℕ)
    (h : ∀ k' : Fin (2 * (ttPairs hBd Ct).length), (k' : ℕ) < k → hist k' = hist' k') :
    ttUse (ttRule hBd Ct hist) Ct k = ttUse (ttRule hBd Ct hist') Ct k := by
  have e := ttCirc_ttRule_congr hBd Ct k h
  unfold ttUse
  unfold ttCirc at e
  split_ifs with hk
  · rw [ite_eq_left hk, ite_eq_left hk] at e
    rcases hs : ttSlot Ct 0 (k / 2) with g | ⟨i, q⟩ | ⟨i, q⟩
    · rfl
    · rfl
    · rw [hs] at e
      simp only [slotCirc] at e ⊢
      cases h1 : ttRule hBd Ct hist i <;> cases h2 : ttRule hBd Ct hist' i <;> simp_all
  · rfl

/-- **The gate slots of the `T` pairs**: the gate slots of the even steps whose slot is the `T`
pair of a `T` gate, among the `2 (ttPairs Ct).length + Ni` preparations of the protocol. These
are the slots whose state `(I ⊗ T)|Φ⟩` is supplied. -/
noncomputable def ttMagic (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) (Ni : ℕ) :
    Finset (Fin (2 * (ttPairs hBd Ct).length + Ni)) :=
  (univ.filter fun k : Fin (2 * (ttPairs hBd Ct).length) =>
    (k : ℕ) % 2 = 0 ∧ (ttSlot Ct 0 ((k : ℕ) / 2)).isTOut = true).map (Fin.castAddEmb Ni)

/-- A gate slot is a slot of a `T` pair exactly when it is an even step whose slot is a `T`
pair. -/
theorem castAdd_mem_ttMagic_iff (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) (Ni : ℕ)
    (k : Fin (2 * (ttPairs hBd Ct).length)) :
    Fin.castAdd Ni k ∈ ttMagic hBd Ct Ni ↔
      (k : ℕ) % 2 = 0 ∧ (ttSlot Ct 0 ((k : ℕ) / 2)).isTOut = true := by
  rw [ttMagic, ← Fin.castAddEmb_apply, Finset.mem_map', Finset.mem_filter]
  simp

/-- **The slots of the `T` pairs are supplied slots.** -/
theorem ttMagic_subset_ttSupplied (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) (Ni : ℕ) :
    ttMagic hBd Ct Ni ⊆ ttSupplied hBd Ct Ni := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hx
  rw [Fin.castAddEmb_apply] at hx ⊢
  obtain ⟨hk, ht⟩ := (castAdd_mem_ttMagic_iff hBd Ct Ni k).1 hx
  refine (castAdd_mem_ttSupplied_iff hBd Ct Ni k).2 ⟨hk, ?_⟩
  rcases hs : ttSlot Ct 0 ((k : ℕ) / 2) with g | ⟨i, q⟩ | ⟨i, q⟩ <;>
    rw [hs] at ht <;> first | rfl | exact absurd ht (by simp [TTSlot.isTOut])

/-- **The qubit of the `T` pair of a slot**: `q` at the `T` pair of a `T` gate on the qubit `q`,
none at the other slots. -/
def TTSlot.tQubit : TTSlot K → Option K
  | .tOut _ q => some q
  | _ => none

/-- **The qubit of the `T` pair at every slot of the protocol**: at the gate slot of an even step
whose slot is the `T` pair of a `T` gate on the qubit `q`, the qubit `q`; none at the other gate
slots and at the initial slots. -/
noncomputable def ttTQubit (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) (Ni : ℕ) :
    Fin (2 * (ttPairs hBd Ct).length + Ni) → Option K :=
  Fin.append (fun k => if (k : ℕ) % 2 = 0 then (ttSlot Ct 0 ((k : ℕ) / 2)).tQubit else none)
    fun _ => none

/-- **The slots of the `T` pairs are the slots with a `T` qubit.** -/
theorem mem_ttMagic_iff_isSome (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) (Ni : ℕ)
    (x : Fin (2 * (ttPairs hBd Ct).length + Ni)) :
    x ∈ ttMagic hBd Ct Ni ↔ (ttTQubit hBd Ct Ni x).isSome := by
  induction x using Fin.addCases with
  | left k =>
    rw [castAdd_mem_ttMagic_iff, ttTQubit, Fin.append_left]
    split_ifs with hk
    · rcases ttSlot Ct 0 ((k : ℕ) / 2) with g | ⟨i, q⟩ | ⟨i, q⟩ <;>
        simp [TTSlot.isTOut, TTSlot.tQubit, hk]
    · simp [hk]
  | right j =>
    rw [ttTQubit, Fin.append_right, ttMagic, Finset.mem_map]
    simp only [Option.isSome_none, Bool.false_eq_true, iff_false, not_exists, not_and]
    intro k _ h
    have := congrArg Fin.val h
    simp at this
    omega

/-- **The supplied state at a `T` pair is the vectorization state of `T_q`**, on every choice of
the correction bits. -/
theorem ttPairState_of_ttTQubit_eq_some (hBd : 0 < Bd) (c : ℕ → Bool) (Ct : List (CTStep Bd K))
    (Ni : ℕ) {x : Fin (2 * (ttPairs hBd Ct).length + Ni)} {q : K}
    (hq : ttTQubit hBd Ct Ni x = some q) :
    ttPairState hBd c Ct Ni x = PhaseTeleport.teleState (Clifford.tGate q) := by
  induction x using Fin.addCases with
  | left k =>
    rw [ttTQubit, Fin.append_left] at hq
    rw [ttPairState, Fin.append_left, ttMat]
    by_cases hk : (k : ℕ) % 2 = 0
    · rw [ite_eq_left hk] at hq ⊢
      rcases hs : ttSlot Ct 0 ((k : ℕ) / 2) with g | ⟨i, q'⟩ | ⟨i, q'⟩ <;>
        rw [hs] at hq <;> simp only [TTSlot.tQubit, reduceCtorEq, Option.some.injEq] at hq
      rw [← hq]
      rfl
    · rw [ite_eq_right hk] at hq
      exact absurd hq (by simp)
  | right j =>
    rw [ttTQubit, Fin.append_right] at hq
    exact absurd hq (by simp)

/-- **No slot of a `T` pair uses the alternate preparation.** -/
theorem ttUse_eq_false_of_mem_ttMagic (hBd : 0 < Bd) (c : ℕ → Bool) (Ct : List (CTStep Bd K))
    (Ni : ℕ) {k : Fin (2 * (ttPairs hBd Ct).length)} (hk : Fin.castAdd Ni k ∈ ttMagic hBd Ct Ni) :
    ttUse c Ct k = false := by
  obtain ⟨h2, ht⟩ := (castAdd_mem_ttMagic_iff hBd Ct Ni k).1 hk
  unfold ttUse
  rw [ite_eq_left h2]
  rcases hs : ttSlot Ct 0 ((k : ℕ) / 2) with g | ⟨i, q⟩ | ⟨i, q⟩
  · rfl
  · rfl
  · rw [hs] at ht
    exact absurd ht (by simp [TTSlot.isTOut])

/-- **Outside the `T` pairs the gate of a step is the matrix of its circuit**, on every choice of
the correction bits. -/
theorem toMatrix_ttCirc_of_not_isTOut (c : ℕ → Bool) (Ct : List (CTStep Bd K)) (k : ℕ)
    (hk : ¬ (k % 2 = 0 ∧ (ttSlot Ct 0 (k / 2)).isTOut = true)) :
    CliffordCircuit.toMatrix (ttCirc c Ct k) = ttMat c Ct k := by
  unfold ttCirc ttMat
  split_ifs with h2
  · rcases hs : ttSlot Ct 0 (k / 2) with g | ⟨i, q⟩ | ⟨i, q⟩
    · rfl
    · exact absurd ⟨h2, by rw [hs]; rfl⟩ hk
    · rfl
  · rfl

end CliffordWord

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCSS.CliffCompile HGPSSF FTQCLean.Tower CliffordWord CSSTower
  PhaseTeleport

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- **The alternate preparation of gate slot `k`** (Gottesman `arXiv:1310.2984v3`, §6,
lines 441–449 and line 580): the encoded ancilla `PairPrep.ofGates` of the circuit of step `k`
when every correction bit is `1`, so the encoded pair `(I ⊗ S_q)|Φ⟩` at the correction pair of a
`T` gate on the qubit `q`. -/
noncomputable def ttAlt (F : SingleShotCSSFamily κ ι D R) (m : ℕ) {Bd : ℕ} (hBd : 0 < Bd)
    (Ct : List (CTStep Bd (cssLogPiv (hgpEngineCode (F.H m)))))
    (k : Fin (2 * (ttPairs hBd Ct).length)) : PairPrep (F.H m) :=
  PairPrep.ofGates (EncGate.encOfCirc (ttCirc (fun _ => true) Ct k))
    (F.hgs_of_length_le_one m (ttCirc_isEnc hBd Ct _ k).1)

/-- **The alternate preparation carries the label of the preparation it replaces**: both are
labelled by the ancilla code of the identity gate. -/
theorem scaf_ttAlt (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt eT W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m)))))
    (k : Fin (2 * (ttPairs (by omega) Ct).length)) :
    (F.ttAlt m (by omega) Ct k).scaf =
      (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).code (Fin.castAdd Np k) := by
  have hp : (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).prep = CSSProtocol.cliffPrep
      (fun k => EncGate.encOfCirc (outPairGate (ttPairs (by omega) Ct) k))
      (F.hgs_ttPairs m _ Ct) (initCode inp) := rfl
  rw [CSSProtocol.code, hp, CSSProtocol.cliffPrep, Fin.append_left]
  rfl

/-- **The protocol of the branch `c`** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §6,
lines 441–449): the protocol `pairsProtocol` of the pairs `ttPairs Ct`, with the circuit
`ttCirc c Ct k` of every step on the correction bits `c`, so `S_q` at the correction pair of the
`i`-th `T` gate when `c i` holds. It has the schedule, the links and the initial pairs of
`ctTeleProtocol`. -/
noncomputable def ctBranchProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt eT W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) (c : ℕ → Bool) :
    CSSProtocol (F.H m) B (2 * (ttPairs (by omega) Ct).length) Np :=
  F.pairsProtocol s hs S₀ βt eT W m B hB inp _ (fun k => ttCirc c Ct k)
    fun k => (ttCirc_isEnc _ Ct c k).1

/-- **The preparations of the branch protocol are the chosen ones**: gate `k` of
`ctBranchProtocol c` is the alternate preparation `ttAlt` where `ttUse c` holds, and the
preparation of `ctTeleProtocol` otherwise (`ttCirc_eq_ite`). -/
theorem prep_castAdd_ctBranchProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt eT W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) (c : ℕ → Bool)
    (k : Fin (2 * (ttPairs (by omega) Ct).length)) :
    (F.ctBranchProtocol s hs S₀ βt eT W m B hNp hB inp Ct c).prep (Fin.castAdd Np k) =
      if ttUse c Ct k then F.ttAlt m (by omega) Ct k
      else (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).prep (Fin.castAdd Np k) := by
  have hb : (F.ctBranchProtocol s hs S₀ βt eT W m B hNp hB inp Ct c).prep = CSSProtocol.cliffPrep
      (fun k => EncGate.encOfCirc (ttCirc c Ct k))
      (fun k => F.hgs_of_length_le_one m (ttCirc_isEnc _ Ct c k).1) (initCode inp) := rfl
  have ht : (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).prep = CSSProtocol.cliffPrep
      (fun k => EncGate.encOfCirc (outPairGate (ttPairs (by omega) Ct) k))
      (F.hgs_ttPairs m _ Ct) (initCode inp) := rfl
  rw [hb, ht, CSSProtocol.cliffPrep, CSSProtocol.cliffPrep, Fin.append_left, Fin.append_left, ttAlt]
  split_ifs with hu
  · congr 2
    exact (ttCirc_eq_ite c Ct k).trans (ite_eq_left hu)
  · congr 2
    rw [outPairGate_ttPairs]
    exact (ttCirc_eq_ite c Ct k).trans (ite_eq_right hu)

/-- **Outside the `T` pairs the chosen preparation has the supplied state** (Gottesman
`arXiv:1310.2984v3`, §6, lines 441–449, line 573 and line 580). At a gate slot `k` that is not
the slot of a `T` pair, the state of the preparation chosen on the correction bits `c` (the
alternate preparation `ttAlt` where `ttUse c` holds, the preparation of `ctTeleProtocol`
otherwise) is the state `suppliedRho` of the supply `ttPairState c` of the `T` and the correction
pairs: the encoding of the vectorization state of `S_q^{c i}` at the correction pair of the
`i`-th `T` gate, that of the circuit of the pair at the other gate slots. -/
theorem rho_ite_ttUse_eq_suppliedRho (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt eT W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) (c : ℕ → Bool)
    (k : Fin (2 * (ttPairs (Nat.mul_pos Nat.zero_lt_two hNp) Ct).length))
    (hk : Fin.castAdd Np k ∉ ttMagic _ Ct Np) :
    (if ttUse c Ct k then F.ttAlt m _ Ct k
      else (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).prep (Fin.castAdd Np k)).ρ =
      (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).suppliedRho (ttSupplied _ Ct Np)
        (ttPairState _ c Ct Np) (Fin.castAdd Np k) := by
  rw [← F.prep_castAdd_ctBranchProtocol s hs S₀ βt eT W m B hNp hB inp Ct c k]
  refine (F.prep_castAdd_pairsProtocol s hs S₀ βt eT W m B hB inp _ (fun k => ttCirc c Ct k) _ k
    (ttCirc_isEnc _ Ct c k).2).trans ?_
  rw [toMatrix_ttCirc_of_not_isTOut c Ct k ((castAdd_mem_ttMagic_iff _ Ct Np k).not.1 hk),
    CSSProtocol.suppliedRho]
  split_ifs with hsup
  · rw [ttPairState, Fin.append_left]
  · rw [prep_castAdd_ctTeleProtocol, outPairGate_ttPairs,
      toMatrix_ttCirc_of_notMem _ _ _ _ ((castAdd_mem_ttSupplied_iff _ Ct Np k).not.1 hsup)]

end SingleShotCSSFamily
