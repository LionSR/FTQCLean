/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.AdaptiveCompile
import FTQCLean.FT.Gadget.LogicalCircuits.CliffordTCompile

/-!
# Logical Clifford+T circuits with supplied magic states

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that every sequential logical
circuit has a fault-tolerant simulation with constant space overhead whose output law is within
`ε` of the output law of the logical circuit. A `T` gate is performed by teleportation through a
magic ancilla, with a Clifford correction chosen from the result of an earlier measurement (§6,
lines 441–449, and lines 573–583).

This file proves that statement for logical Clifford+T circuits `Ct` on `2 Npd` data blocks. The
compiled Clifford circuit `ctCliff q₀ Ct` of
`FTQCLean/FT/Gadget/LogicalCircuits/CliffordTCompile.lean` acts on `2 Npd + 2 tCount Ct` blocks, the
last two blocks of every `T` gate holding its magic state; `CliffordWord.ctCliffPairs` carries it to
the register of `Npd + tCount Ct` pairs of the protocol `SingleShotCSSFamily.cliffCircuitProtocol`.
The last `tCount Ct` pairs are supplied with the magic state `CliffordWord.magicPair q₀`, the final
bases of the data blocks are chosen by the rule `ctBas` of the compiled circuit, and the logical
outcomes are post-processed by `ctPost`. `CliffordWord.fiberWeight_ctPostPairs` identifies the
post-processed adaptive Born law of the compiled circuit on the pair states with the output law
`ctLaw` of `Ct`, and the end theorem of `FTQCLean/FT/ConstantOverhead/HGP/AdaptiveCompile.lean`
bounds the intermediate law `physAdaptLawIn` against that Born law.

## Main statements

* `CliffordWord.fiberWeight_ctPostPairs`: the compiled circuit on the pairs simulates `Ct`.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_magicSupply`: the end theorem for
  logical Clifford+T circuits with supplied magic states.

**Scope restriction (supplied magic states, one pair per `T` gate, adaptive final read-out
only):** (a) the magic states are supplied, not produced: `MagicSupply` asks that each arrive
encoded at the output of the tower of its pair with a Pauli error supported, up to the
stabilizers of the code on both blocks, in the bad region of that tower, outside an event of
weight at most `δ`, a condition on the fault-set law and the adversary's kernel jointly; the bound
is then `ε + δ`. The fault-free delivery is the special case `MagicSupply.of_quiet`, with `δ = 0`;
no other instance is exhibited. In the source the magic ancilla comes from
a noisy concatenated-code preparation (§6, lines 447–449, and line 573), which fails with a small
probability and otherwise leaves local stochastic noise; that production is not formalised.
(b) Every `T` gate uses its own initial pair, so the number of pairs grows with the number of `T`
gates; this is not universality at constant overhead for an unbounded number of `T` gates.
(c) Only the bases of the final read-outs are adaptive, chosen with no time step, location or
noise. (d) The restrictions of `FTQCLean/FT/ConstantOverhead/HGP/AdaptiveCompile.lean` and
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/CliffordCompile.lean` otherwise apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §6.
-/

open scoped ComplexOrder
open Finset Matrix CSSTower CSSInput PhaseTeleport

/-! ### The compiled circuit on the register of pairs -/

namespace CliffordWord


variable {K : Type} [Fintype K] [DecidableEq K]

/-- A logical Clifford step transported along an equality of the numbers of blocks. -/
def CliffStep.castBlocks {n n' : ℕ} (h : n = n') (s : CliffStep n K) : CliffStep n' K := h ▸ s

omit [Fintype K] [DecidableEq K] in
/-- The entries of the tensor product of the states of the pairs, as a product over the pairs. -/
theorem pairTensor_apply {Np : ℕ} (σin : Fin Np → Matrix (K ⊕ K → F2) (K ⊕ K → F2) ℂ)
    (u v : Fin (2 * Np) × K → F2) :
    pairTensor σin u v = ∏ j, σin j (fun o => u (pairSplit Np K (j, o)))
      (fun o => v (pairSplit Np K (j, o))) := by
  simp [pairTensor, sigmaTensor, pairSigma, Equiv.arrowCongr_apply]

omit [Fintype K] [DecidableEq K] in
/-- The tensor product of the states of `N + 1` pairs splits off the state of the last pair. -/
theorem pairTensor_succ_apply {N : ℕ} (σin : Fin (N + 1) → Matrix (K ⊕ K → F2) (K ⊕ K → F2) ℂ)
    (u v : Fin (2 * (N + 1)) × K → F2) :
    pairTensor σin u v = pairTensor (fun j => σin j.castSucc)
        (fun p => u (Fin.castAdd 2 p.1, p.2)) (fun p => v (Fin.castAdd 2 p.1, p.2)) *
      σin (Fin.last N) (fun o => u (pairSplit (N + 1) K (Fin.last N, o)))
        (fun o => v (pairSplit (N + 1) K (Fin.last N, o))) := by
  rw [pairTensor_apply, pairTensor_apply, Fin.prod_univ_castSucc]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1 <;> funext o <;> rcases o with q | q <;> rfl

/-- The two blocks of one pair, indexed by `Fin 2`, as the two halves of `K ⊕ K`. -/
def pairHalfEquiv (K : Type) : Fin 2 × K ≃ K ⊕ K :=
  (finTwoEquiv.prodCongr (Equiv.refl K)).trans (Equiv.boolProdEquivSum K)

/-- **The magic state of one pair** (Gottesman arXiv:1310.2984, §6, lines 447–449): the
logical state `T cssRho (inCode (magicInp q₀)) T†` of the two ancilla blocks of a `T` gate, with
`T` on the qubit `q₀` of the first block, written on the logical qubits `K ⊕ K` of a pair. -/
noncomputable def magicPair (q₀ : K) : Matrix (K ⊕ K → F2) (K ⊕ K → F2) ℂ :=
  (Clifford.tGate ((0 : Fin 2), q₀) * cssRho (inCode (magicInp q₀)) *
    (Clifford.tGate ((0 : Fin 2), q₀))ᴴ).submatrix
    ((pairHalfEquiv K).symm.arrowCongr (Equiv.refl F2))
    ((pairHalfEquiv K).symm.arrowCongr (Equiv.refl F2))

/-- The input pattern of the compiled register of pairs: `inp` on the first `2 Npd` blocks and
the `|0⟩` pattern on the remaining blocks, whose pairs carry supplied magic states. -/
def ctInp {Npd Np : ℕ} (inp : Fin (2 * Npd) → K → Bool) (i : Fin (2 * Np)) :
    K → Bool :=
  if h : (i : ℕ) < 2 * Npd then inp ⟨i, h⟩ else fun _ => false

/-- The logical state of each pair of the compiled register: the magic state `magicPair q₀` on
the pairs from `Npd` on, and the logical `|0⟩`/`|+⟩` state of `ctInp inp` on the first `Npd`
pairs. -/
noncomputable def ctPairState {Npd Np : ℕ} (q₀ : K) (inp : Fin (2 * Npd) → K → Bool)
    (j : Fin Np) : Matrix (K ⊕ K → F2) (K ⊕ K → F2) ℂ :=
  if Npd ≤ (j : ℕ) then magicPair q₀ else cssRho (pairInCode (ctInp inp) j)

omit [Fintype K] [DecidableEq K] in
/-- Appending one pair to a register of pairs: if the tensor product of the first `N` pair states
is `A` up to reindexing and the last pair state is `τ` read on `K ⊕ K`, the tensor product of all
`N + 1` pair states is `regTensor A τ` up to reindexing. -/
theorem pairTensor_eq_regTensor_apply {M N : ℕ} (h : M = 2 * N) (h' : M + 2 = 2 * (N + 1))
    (σin : Fin (N + 1) → Matrix (K ⊕ K → F2) (K ⊕ K → F2) ℂ)
    (A : Matrix (Fin M × K → F2) (Fin M × K → F2) ℂ)
    (τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ)
    (hA : ∀ u v, pairTensor (fun j => σin j.castSucc) u v =
      A (fun p => u (Fin.cast h p.1, p.2)) (fun p => v (Fin.cast h p.1, p.2)))
    (hτ : σin (Fin.last N) = τ.submatrix ((pairHalfEquiv K).symm.arrowCongr (Equiv.refl F2))
      ((pairHalfEquiv K).symm.arrowCongr (Equiv.refl F2)))
    (u v : Fin (2 * (N + 1)) × K → F2) :
    pairTensor σin u v =
      regTensor A τ (fun p => u (Fin.cast h' p.1, p.2)) (fun p => v (Fin.cast h' p.1, p.2)) := by
  rw [pairTensor_succ_apply, regTensor_apply, hA, hτ, submatrix_apply]
  congr 1
  congr 1 <;> funext p <;> obtain ⟨i, q⟩ := p <;> fin_cases i <;>
    simp [pairHalfEquiv, Equiv.arrowCongr_apply] <;> congr 1

/-- **The pair states of the compiled register are the compiled input state** `ctState`
of the Clifford+T circuit `C` on the input `inp`, up to the identification
`2 (Npd + tCount C) = 2 Npd + 2 tCount C` of the blocks. -/
theorem pairTensor_ctPairState_apply (q₀ : K) {Npd : ℕ} (inp : Fin (2 * Npd) → K → Bool) :
    ∀ (C : List (CTStep (2 * Npd) K)) (u v : Fin (2 * (Npd + tCount C)) × K → F2),
      pairTensor (ctPairState q₀ inp) u v =
        ctState q₀ C (vecMulVec (inputVec inp) (star (inputVec inp)))
          (fun p => u (Fin.cast (Nat.mul_add 2 Npd (tCount C)).symm p.1, p.2))
          (fun p => v (Fin.cast (Nat.mul_add 2 Npd (tCount C)).symm p.1, p.2))
  | [], u, v => by
    have h1 : (ctPairState q₀ inp : Fin (Npd + tCount ([] : List (CTStep (2 * Npd) K))) → _) =
        fun j => cssRho (pairInCode inp j) := by
      funext j
      have hj : ¬ Npd ≤ (j : ℕ) := by
        have := j.isLt
        simp only [tCount, add_zero] at this
        omega
      rw [ctPairState, ite_eq_right hj]
      congr 2
      funext i
      rw [ctInp, dite_eq_left (by have := i.isLt; simp only [tCount, add_zero] at this; omega)]
      rfl
    rw [h1]
    exact congrFun (congrFun (pairTensor_cssRho_pairInCode inp) u) v
  | .cliff _ :: C, u, v => pairTensor_ctPairState_apply q₀ inp C u v
  | .t _ :: C, u, v => pairTensor_eq_regTensor_apply _ _ (ctPairState q₀ inp) _ _
      (pairTensor_ctPairState_apply q₀ inp C) (by
        rw [vecMulVec_magicVec]
        exact ite_eq_left (Nat.le_add_right _ _)) u v

/-- The adaptive Born law is invariant under transporting the circuit, the state and the rule
along an equality of the numbers of blocks. -/
theorem adaptBorn_castBlocks {n n' : ℕ} (h : n = n') (C : List (CliffStep n K))
    (σ : Matrix (Fin n × K → F2) (Fin n × K → F2) ℂ)
    (σ' : Matrix (Fin n' × K → F2) (Fin n' × K → F2) ℂ)
    (hσ : ∀ u v, σ' u v = σ (fun p => u (Fin.cast h p.1, p.2)) (fun p => v (Fin.cast h p.1, p.2)))
    (χ : (Fin n → (K → F2) × (K → F2)) → Fin n → Bool) (y : Fin n' → (K → F2) × (K → F2)) :
    adaptBorn (cliffWord (C.map (CliffStep.castBlocks h)) * σ' *
        (cliffWord (C.map (CliffStep.castBlocks h)))ᴴ)
      (fun y i => χ (fun j => y (Fin.cast h j)) (Fin.cast h.symm i)) y =
      adaptBorn (cliffWord C * σ * (cliffWord C)ᴴ) χ (fun j => y (Fin.cast h j)) := by
  subst h
  have e : σ' = σ := by
    ext u v
    exact hσ u v
  subst e
  have hC : C.map (CliffStep.castBlocks (rfl : n = n)) = C := List.map_id' C
  rw [hC]
  rfl

/-- Pushing a law read through a reindexing of the blocks back along that reindexing recovers the
law. -/
theorem fiberWeight_finCast {n n' : ℕ} (h : n = n') {V : Type} [Fintype V] [DecidableEq V]
    (A : (Fin n → V) → ℝ) :
    fiberWeight (fun (y : Fin n' → V) j => y (Fin.cast h j))
      (fun y => A fun j => y (Fin.cast h j)) = A := by
  funext b
  unfold fiberWeight
  rw [Finset.sum_eq_single_of_mem (fun i => b (Fin.cast h.symm i))]
  · simp
  · simp
  · intro y hy hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact absurd (funext fun i => by simp [← hy]) hne

/-- The magic state of a pair is a density matrix. -/
theorem isDensity_magicPair (q₀ : K) : MTower.IsDensity (magicPair q₀) where
  psd := (posSemidef_submatrix_equiv _).2 (isDensity_unitary_conj
    (Clifford.tGate_mem_unitaryGroup _) (isDensity_cssRho _)).psd
  trace_eq := by
    rw [magicPair, ← (isDensity_unitary_conj (Clifford.tGate_mem_unitaryGroup ((0 : Fin 2), q₀))
      (isDensity_cssRho (inCode (magicInp q₀)))).trace_eq]
    exact Equiv.sum_comp _ fun u => (Clifford.tGate ((0 : Fin 2), q₀) *
      cssRho (inCode (magicInp q₀)) * (Clifford.tGate ((0 : Fin 2), q₀))ᴴ) u u

variable {Npd : ℕ}

/-- **The compiled Clifford circuit on the register of pairs**: the compiled circuit
`ctCliff q₀ Ct` of the Clifford+T circuit `Ct`, on the `2 (Npd + tCount Ct)` blocks of the
pairs. -/
def ctCliffPairs (q₀ : K) (Ct : List (CTStep (2 * Npd) K)) :
    List (CliffStep (2 * (Npd + tCount Ct)) K) :=
  (ctCliff q₀ Ct).map (CliffStep.castBlocks (Nat.mul_add 2 Npd (tCount Ct)).symm)

/-- The adaptive bases `ctBas` of the compiled circuit, on the register of pairs. -/
def ctBasPairs (q₀ : K) (bas : Fin (2 * Npd) → Bool) (Ct : List (CTStep (2 * Npd) K))
    (y : Fin (2 * (Npd + tCount Ct)) → (K → F2) × (K → F2)) (i : Fin (2 * (Npd + tCount Ct))) :
    Bool :=
  ctBas q₀ bas Ct 0 (fun j => y (Fin.cast (Nat.mul_add 2 Npd (tCount Ct)).symm j))
    (Fin.cast (Nat.mul_add 2 Npd (tCount Ct)) i)

/-- The ranks `ctRank` of the compiled circuit, on the register of pairs. -/
def ctRankPairs (Ct : List (CTStep (2 * Npd) K)) (i : Fin (2 * (Npd + tCount Ct))) : ℕ :=
  ctRank Ct (Fin.cast (Nat.mul_add 2 Npd (tCount Ct)) i)

/-- The classical post-processing `ctPost` of the compiled circuit, on the register of
pairs. -/
def ctPostPairs (q₀ : K) (bas : Fin (2 * Npd) → Bool) (Ct : List (CTStep (2 * Npd) K))
    (y : Fin (2 * (Npd + tCount Ct)) → (K → F2) × (K → F2)) : Fin (2 * Npd) → (K → F2) × (K → F2) :=
  ctPost q₀ bas Ct 0 fun j => y (Fin.cast (Nat.mul_add 2 Npd (tCount Ct)).symm j)

/-- The adaptive bases of the compiled circuit are causal for its ranks. -/
theorem causalBlocks_ctBasPairs (q₀ : K) (bas : Fin (2 * Npd) → Bool)
    (Ct : List (CTStep (2 * Npd) K)) : CausalBlocks (ctBasPairs q₀ bas Ct) (ctRankPairs Ct) :=
  ⟨fun y y' i h => (causalBlocks_ctBas q₀ bas Ct 0).causal _ _ _ fun j hj => by
    have := h (Fin.cast (Nat.mul_add 2 Npd (tCount Ct)).symm j) (by simpa [ctRankPairs] using hj)
    simpa using this⟩

/-- **The compiled circuit on the pairs simulates the Clifford+T circuit** (Gottesman
arXiv:1310.2984, §6, lines 441–449): the post-processing `ctPostPairs` of the adaptive Born law of
`ctCliffPairs q₀ Ct` on the pair states `ctPairState q₀ inp`, read in the bases `ctBasPairs`, is
the output law `ctLaw inp bas Ct`. -/
theorem fiberWeight_ctPostPairs (q₀ : K) (inp : Fin (2 * Npd) → K → Bool)
    (bas : Fin (2 * Npd) → Bool) (Ct : List (CTStep (2 * Npd) K)) :
    fiberWeight (ctPostPairs q₀ bas Ct)
      (adaptBorn (cliffWord (ctCliffPairs q₀ Ct) * pairTensor (ctPairState q₀ inp) *
        (cliffWord (ctCliffPairs q₀ Ct))ᴴ) (ctBasPairs q₀ bas Ct)) = ctLaw inp bas Ct := by
  have hA : adaptBorn (cliffWord (ctCliffPairs q₀ Ct) * pairTensor (ctPairState q₀ inp) *
      (cliffWord (ctCliffPairs q₀ Ct))ᴴ) (ctBasPairs q₀ bas Ct) = fun y =>
      adaptBorn (cliffWord (ctCliff q₀ Ct) *
        ctState q₀ Ct (vecMulVec (inputVec inp) (star (inputVec inp))) *
          (cliffWord (ctCliff q₀ Ct))ᴴ) (ctBas q₀ bas Ct 0)
        (fun j => y (Fin.cast (Nat.mul_add 2 Npd (tCount Ct)).symm j)) :=
    funext fun y => adaptBorn_castBlocks _ (ctCliff q₀ Ct) _ _
      (pairTensor_ctPairState_apply q₀ inp Ct) _ y
  have hP : ctPostPairs q₀ bas Ct = ctPost q₀ bas Ct 0 ∘
      fun y j => y (Fin.cast (Nat.mul_add 2 Npd (tCount Ct)).symm j) := rfl
  rw [hA, ← fiberWeight_ctCompile q₀ inp bas Ct, hP, ← fiberWeight_comp,
    fiberWeight_finCast]

end CliffordWord

/-! ### The end theorem -/

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower
  CliffordWord ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport
open FTQCLean.Tower.Steane (pairBudgetExp)

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits on supplied magic states, with constant space
overhead** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford+T
circuits; `T` gates by teleportation through magic ancillas with corrections chosen from earlier
outcomes, §6, lines 441–449 and lines 573–583).

In words: the stagger period `s`, threshold `pT`, constants and code member of
`exists_protocol_of_adaptiveCliffordCircuit_of_magicSupply`, and for every `Npd`, qubit `q₀`,
input pattern `inp`, final bases `bas` and Clifford+T circuit `Ct` on `2 Npd` blocks whose
compiled circuit fits the tower budget, the protocol `Pr` of the compiled circuit
`ctCliffPairs q₀ Ct` on `Npd + tCount Ct` pairs with the structural properties listed there,
satisfy in addition: at every rate `p ≤ pT`, for every choice `d` of the data of the physical
circuit, every fault-set law `w` local stochastic of rate `p`, every `δ` and every adversary's
kernel `κP` under which the magic states `magicPair q₀` arrive at the last `tCount Ct` initial
pairs (their image `Fin.natAddEmb` among all pairs is the supplied set) with an error supported,
up to the stabilizers of the code on both blocks, in the bad region of the tower of their pair
outside an event of weight at most `δ` (`MagicSupply`), the law of `ctPostPairs` of the logical
outcomes `readFin` of the final read-outs under the intermediate law `physAdaptLawIn` on the
supplied pair states, with the final bases chosen by the rule `ctBasPairs`, is within `ε + δ` in
total variation of the output law `ctLaw inp bas Ct` of the logical circuit.
The scope restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordTCircuit_of_magicSupply
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Npd : ℕ) (q₀ : cssLogPiv (hgpEngineCode (F.H m)))
          (inp : Fin (2 * Npd) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (bas : Fin (2 * Npd) → Bool)
          (Ct : List (CTStep (2 * Npd) (cssLogPiv (hgpEngineCode (F.H m)))))
          (hNp : 0 < Npd + tCount Ct) (hB : 2 * (Npd + tCount Ct) + 2 ≤ B),
          16 * (ctCliff q₀ Ct).length + 2 + (Npd + tCount Ct) ≤ W ^ βt →
          let Pr := F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
            hB (ctInp inp) (ctCliffPairs q₀ Ct)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega)
              (ctCliffPairs q₀ Ct))) (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) (ctCliffPairs q₀ Ct)).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * W) (C * (Nat.log 2 W + 1) ^ pairBudgetExp)
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ pairBudgetExp) (2 * D)
            (2 * (D + D + D - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset Pr.Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) → ∀ δ : ℝ,
            Pr.MagicSupply ((univ.filter fun j : Fin (Npd + tCount Ct) => Npd ≤ (j : ℕ)).map
              (Fin.natAddEmb _)) w (fun Φ _ => κP Φ) δ →
            tvDist
              (fiberWeight (ctPostPairs q₀ bas Ct ∘ CliffCompile.readFin hB Pr.rounds)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).physAdaptLawIn
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m)) Pr.frame
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds)
                  (CliffCompile.adaptRule hB Pr.rounds (ctBasPairs q₀ bas Ct) d.finalBasis)
                  (fun k => (Pr.prep k).X) (fun _ => Pr.level)
                  (Pr.suppliedRho ((univ.filter fun j : Fin (Npd + tCount Ct) =>
                    Npd ≤ (j : ℕ)).map (Fin.natAddEmb _)) fun _ => magicPair q₀)
                  (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ))))
              (ctLaw inp bas Ct) ≤ ε + δ := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_adaptiveCliffordCircuit_of_magicSupply hη
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, h2⟩ := h βt
  refine ⟨C, C', K₀, fun ε hε => ?_⟩
  obtain ⟨W₀, h2⟩ := h2 ε hε
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨m, B, hk, hBN, hN, hB4, h3⟩ := h2 W hW
  refine ⟨m, B, hk, hBN, hN, hB4, fun Npd q₀ inp bas Ct hNp hB hbud => ?_⟩
  obtain ⟨hsch, hsyn, hd, hocc, g, hlaw⟩ := h3 (Npd + tCount Ct) hNp hB (ctInp inp)
    (ctCliffPairs q₀ Ct) (by simpa [ctCliffPairs] using hbud)
  refine ⟨hsch, hsyn, hd, hocc, g, fun p hp d w hw κP hκ0 hκ1 δ hq => ?_⟩
  have key := hlaw p hp d w hw _ (fun _ => magicPair q₀) (fun _ _ => isDensity_magicPair q₀) κP
    hκ0 hκ1 δ hq (ctBasPairs q₀ bas Ct) (ctRankPairs Ct) (causalBlocks_ctBasPairs q₀ bas Ct)
  have hσ : (fun j : Fin (Npd + tCount Ct) =>
      if j ∈ univ.filter (fun j : Fin (Npd + tCount Ct) => Npd ≤ (j : ℕ)) then magicPair q₀
      else cssRho (pairInCode (ctInp inp) j)) = ctPairState q₀ inp := by
    funext j
    simp [ctPairState]
  have hρ : ∀ {Nt : ℕ} (Pr : CSSProtocol (F.H m) B Nt (Npd + tCount Ct)),
      Pr.suppliedRho ((univ.filter fun j : Fin (Npd + tCount Ct) =>
        Npd ≤ (j : ℕ)).map (Fin.natAddEmb Nt)) (Fin.append 0 fun _ => magicPair q₀) =
      Pr.suppliedRho ((univ.filter fun j : Fin (Npd + tCount Ct) =>
        Npd ≤ (j : ℕ)).map (Fin.natAddEmb Nt)) fun _ => magicPair q₀ := by
    intro Nt Pr
    funext c
    rw [CSSProtocol.suppliedRho, CSSProtocol.suppliedRho]
    split_ifs with hc
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hc
      rw [Fin.natAddEmb_apply, Fin.append_right]
    · rfl
  rw [hσ, hρ] at key
  rw [← fiberWeight_comp, ← fiberWeight_ctPostPairs q₀ inp bas Ct]
  exact (tvDist_fiberWeight_le _ _ _).trans key

end SingleShotCSSFamily
