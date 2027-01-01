/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.MagicSupply

/-!
# Logical Clifford circuits with supplied states and adaptive final read-outs

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that every sequential logical
circuit has a fault-tolerant simulation with constant space overhead whose output law is within
`ε` of the output law of the logical circuit. Logical gates are teleported through encoded
ancillas `(I ⊗ U)|Φ̄⟩` (§6, lines 441–449); a non-Clifford gate needs a magic ancilla and a
correction chosen from the result of an earlier measurement (§6, line 441, and lines 573–583).

This file proves that statement for the protocol `SingleShotCSSFamily.cliffCircuitProtocol` of a
logical Clifford circuit on `2 Np` data blocks with two additions: at a set `Mg` of initial pairs
the protocol is fed supplied logical states `σ j` (`SingleShotCSS.CSSProtocol.suppliedRho` at the
image `Mg.map (Fin.natAddEmb _)` of `Mg` among all pairs, with the states `Fin.append 0 σ`, under
the supply hypothesis `SingleShotCSS.CSSProtocol.MagicSupply`), and the final read-out basis of
every data block is chosen by a rule `χ` on the logical outcomes of the data blocks read before it
(`PhaseTeleport.CausalBlocks`). The logical law is the law `PhaseTeleport.adaptBorn` of reading
the blocks of the output state of the circuit one after another in the bases of `χ`.

The rule `χ` acts on logical outcomes; the controller reads joint read-outs. The physical rule
`SingleShotCSS.CliffCompile.adaptRule` applies `χ` to the logical outcomes `readFin o` of the
read-outs `o` and keeps the final bases of the physical data on the other blocks, so that it
factors through `readFin` by construction; it is causal for the ranks of `χ` placed on the data
blocks (`SingleShotCSS.CliffCompile.causalRead_adaptRule`). On the read-outs `o` with
`readFin o = y` it chooses the bases `χ y`, so the pushforward along `readFin` of the comparison
law of `SingleShotCSS.CSSProtocol.tvDist_physAdaptLawIn_suppliedRho_le` is, at `y`, the Born law
of the circuit with the bases `χ y`, which is `adaptBorn` at `y`
(`SingleShotCSS.CliffCompile.fiberWeight_readFin_adaptRule`).

## Main statements

* `SingleShotCSS.CliffCompile.fiberWeight_readFin_adaptRule`: the readout `readFin` of the
  comparison law with the final bases of `adaptRule χ` is the adaptive Born law of the circuit.
* `SingleShotCSSFamily.exists_protocol_of_adaptiveCliffordCircuit_of_magicSupply`: the end
  theorem, with supplied states and adaptive final bases.
* `SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_magicSupply`: its case of the
  constant rule, the read-out of each data block in the final basis of its block.

**Scope restriction (supplied states, adaptive final read-out only, Clifford circuits):** the
supplied states `σ j` are assumed, not produced: `MagicSupply` asks that each arrive encoded at
the output of the tower of its pair with a Pauli error supported, up to the stabilizers of the
code on both blocks, in the bad region of that tower, outside an event of weight at most `δ`, a
condition on the fault-set law and the adversary's kernel jointly; the bound is then `ε + δ`. The
fault-free delivery is the special case `MagicSupply.of_quiet`, with `δ = 0`; no other instance
is exhibited. In the source the magic ancilla comes from a noisy concatenated-code
preparation (§6, lines 447–449, and line 573), which fails with a small probability and otherwise
leaves local stochastic noise; that production is not formalised. Only the bases of the final
read-outs are adaptive, chosen with no time step, location or noise; mid-circuit read-outs and
gates are fixed. The logical circuit is a sequential circuit of logical Hadamard, phase and
controlled-NOT gates on the logical pivot qubits of the data blocks. The restrictions of
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/CliffordCompile.lean` otherwise apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §§5–7.
-/

open Finset Matrix

/-! ### Tensor products of pairs -/

namespace CliffordWord

open CSSInput
open scoped ComplexOrder

variable {Np : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The tensor product of states of the pairs is a state**: if every `σin j` is a density
matrix, so is `pairTensor σin`. -/
theorem isDensity_pairTensor {σin : Fin Np → Matrix (K ⊕ K → F2) (K ⊕ K → F2) ℂ}
    (h : ∀ j, MTower.IsDensity (σin j)) : MTower.IsDensity (pairTensor σin) where
  psd := (posSemidef_submatrix_equiv _).2 (isDensity_sigmaTensor h).psd
  trace_eq := by
    rw [pairTensor, ← (isDensity_sigmaTensor h).trace_eq]
    exact Equiv.sum_comp _ fun u => sigmaTensor (B := fun _ : Fin Np => K ⊕ K) σin u u

end CliffordWord

/-! ### The rule of final bases on the joint read-outs -/

namespace SingleShotCSS

namespace CliffCompile

open SingleShotBlocks SingleShotBlocks.Phys CliffordWord CnotCompile FTQCLean.Tower HGPSSF
  ComposableFT PhaseTeleport CSSInput

variable {B Np : ℕ}

/-- **Values on the blocks from values on the data blocks**: the value `b i` on data block `i`
(block `i` of the first `2 Np`), and `b₀ j` on every other block `j`. -/
def extData {α : Type*} (b : Fin (2 * Np) → α) (b₀ : Fin B → α) (j : Fin B) : α :=
  if h : (j : ℕ) < 2 * Np then b ⟨j, h⟩ else b₀ j

variable (hB : 2 * Np + 2 ≤ B)

theorem extData_dataBlock {α : Type*} (b : Fin (2 * Np) → α) (b₀ : Fin B → α)
    (i : Fin (2 * Np)) : extData b b₀ (dataBlock hB i) = b i := by
  simp [extData, dataBlock]

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-- **The physical rule of final bases of a logical rule** `χ` on the outcomes of the data blocks:
on the joint read-outs `o` at the end, data block `i` is read in the basis `χ (readFin o) i`, and
every other block `j` in the basis `b₀ j`. -/
noncomputable def adaptRule (T : ℕ)
    (χ : (Fin (2 * Np) → (cssLogPiv (hgpEngineCode H) → F2) ×
      (cssLogPiv (hgpEngineCode H) → F2)) → Fin (2 * Np) → Bool) (b₀ : Fin B → Bool)
    (o : finData hB T → LogX H × LogZ H) : Fin B → Bool :=
  extData (χ (readFin hB T o)) b₀

/-- **The physical rule of a constant logical rule is constant.** -/
theorem adaptRule_const (T : ℕ) (b₀ : Fin B → Bool) :
    adaptRule (H := H) hB T (fun _ i => b₀ (dataBlock hB i)) b₀ = fun _ => b₀ := by
  funext o j
  unfold adaptRule extData
  split_ifs <;> rfl

/-- **The physical rule of a causal logical rule is causal**: if the basis `χ y i` of data block
`i` depends only on the outcomes of the data blocks of smaller rank `rk`, then the basis of every
block under `adaptRule χ b₀` depends only on the read-outs of the blocks of smaller rank
`extData rk 0`. -/
theorem causalRead_adaptRule (T : ℕ)
    {χ : (Fin (2 * Np) → (cssLogPiv (hgpEngineCode H) → F2) ×
      (cssLogPiv (hgpEngineCode H) → F2)) → Fin (2 * Np) → Bool} {rk : Fin (2 * Np) → ℕ}
    (hχ : CausalBlocks χ rk) (b₀ : Fin B → Bool) :
    CausalRead (adaptRule hB T χ b₀) (extData rk fun _ => 0) := by
  intro o o' j h
  unfold adaptRule extData
  split_ifs with hj
  · refine hχ.causal _ _ _ fun i hi => ?_
    have hm := h ⟨_, mem_finData hB T i⟩ (by
      rw [extData_dataBlock]
      simpa [extData, hj] using hi)
    simp only [readFin, hm]
  · rfl

set_option synthInstance.maxSize 4096 in
/-- **The readout of the comparison law with adaptive final bases is the adaptive Born law of the
circuit** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §6, lines 441–449, with the final bases
chosen from earlier outcomes as in line 441). Let the protocol `Pr` and the pair states `ρ` be as
in `fiberWeight_readFin_cliffProtocolOn`, the initial pair `j` encoding a matrix `σin j`. Let the
read-outs `o` be reduced, each final read-out to the component of the basis that
`adaptRule χ d.finalBasis` assigns on `o` to its block. Then pushing this law forward along the
readout `readFin` of the data blocks gives the adaptive Born law `adaptBorn` of the output
`U σ U†` of `Cl` on `σ = pairTensor σin`, read in the bases of `χ`: on the read-outs `o` with
`readFin o = y` the bases are those of `χ y`, and the law of the read-outs in fixed bases is the
Born law of the circuit (`fiberWeight_readFin_cliffProtocolOn`). -/
theorem fiberWeight_readFin_adaptRule (hBd : 0 < 2 * Np)
    (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode H))))
    (σin : Fin Np → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (Pr : CSSProtocol H B (2 * (compileCliff hBd Cl).length) Np)
    (ρ : Fin (2 * (compileCliff hBd Cl).length + Np) →
      Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρg : ∀ k, ρ (Fin.castAdd Np k) = cssPairRho (hgpEngineCode H)
      (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
    (hρin : ∀ j, ρ (Fin.natAdd _ j) = cssPairInRho (hgpEngineCode H) (σin j))
    (hframe : Pr.frame = fun k => cssCliffFrame (hgpEngineCode H)
      (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
    (htele : Pr.tele = tele hB (compileCliff hBd Cl))
    (hlink : Pr.link = link hB (compileCliff hBd Cl))
    (hi₁ : Pr.init₁ = initL hB) (hi₂ : Pr.init₂ = initR hB)
    (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData)
    (χ : (Fin (2 * Np) → (cssLogPiv (hgpEngineCode H) → F2) ×
      (cssLogPiv (hgpEngineCode H) → F2)) → Fin (2 * Np) → Bool) :
    fiberWeight (readFin hB Pr.rounds) (fun o => ppPush (sigmaTensor ρ) (fun x z =>
      fun m : finData hB Pr.rounds =>
        LogicalCSS.selPair (adaptRule hB Pr.rounds χ d.finalBasis o m.val.2)
          ((Pr.physSpec hinj d).pairLogicalOut Pr.frame ((logRead H).prod (logReadZ H))
            TeleChain.linkXZ
            (fun k => cliffLogAct H (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
            (bitPairVec x z) m.val.2)) o) =
      adaptBorn (cliffWord Cl * pairTensor σin * (cliffWord Cl)ᴴ) χ := by
  funext y
  have hb := congrFun (fiberWeight_readFin_cliffProtocolOn hB hBd Cl σin Pr ρ hρg hρin hframe
    htele hlink hi₁ hi₂ hinj { d with finalBasis := extData (χ y) d.finalBasis }) y
  have e : (fun i => extData (χ y) d.finalBasis (dataBlock hB i)) = χ y :=
    funext fun i => extData_dataBlock hB _ _ i
  refine Eq.trans ?_ (hb.trans (congrArg (fun b => cliffLawOn (pairTensor σin) b Cl y) e))
  unfold fiberWeight
  refine Finset.sum_congr rfl fun o ho => ?_
  simp only [adaptRule, (Finset.mem_filter.1 ho).2]
  rfl

end CliffCompile

end SingleShotCSS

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
/-- **Simulation of logical Clifford circuits on supplied logical states with adaptive final
read-outs, with constant space overhead** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines
139–154, for logical Clifford circuits; gates teleported through encoded ancillas as in §6, lines
441–449; logical states that need not be stabilizer states supplied at some initial pairs, as
magic states are in §6, lines 447–449; final bases chosen from earlier outcomes, as the
corrections of §6, line 441, and lines 573–583).

In words: the stagger period `s`, threshold `pT`, constants and code member of
`exists_protocol_of_cliffordCircuit`, and for every `Np`, input pattern `inp` and circuit `Cl`
within the tower budget, the protocol `cliffCircuitProtocol` with the structural properties listed
there, satisfy in addition: at every rate `p ≤ pT`, for every choice `d` of the data of the physical
circuit, every fault-set law `w` local stochastic of rate `p`, every set `Mg` of initial pairs,
every family `σ` of density matrices of the logical qubits of the two blocks of the pairs `j ∈ Mg`,
every adversary's kernel `κP` of the fault set and every `δ` under the supply hypothesis
`MagicSupply (Mg.map (Fin.natAddEmb _)) w (fun Φ _ => κP Φ) δ` (outside an event of weight at
most `δ`, the tower of every pair of `Mg` leaves an error supported, up to the stabilizers of the
code on both blocks, in its bad region), and every rule `χ` of the bases of the data blocks on
their logical outcomes, causal for some ranks `rk` (`CausalBlocks`): the law of the controller's
read-outs of the data blocks at the end, read by `CliffCompile.readFin`, under the intermediate law
`physAdaptLawIn` on the delivered states `suppliedRho (Mg.map (Fin.natAddEmb _)) (Fin.append 0 σ)`
(the encoding of `σ j` at the initial pair `j ∈ Mg`) with the final bases chosen by the physical
rule `CliffCompile.adaptRule χ d.finalBasis`, is within `ε + δ` in total variation of the adaptive
Born law `adaptBorn` of the output of `Cl` on the tensor product of the logical states of the
pairs (`σ j` at the pairs `j ∈ Mg`, the logical `|0⟩`/`|+⟩` product of `inp` at the other pairs),
the data blocks read one after another in the bases of `χ`.
The scope restriction of the module docstring applies. -/
theorem exists_protocol_of_adaptiveCliffordCircuit_of_magicSupply
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Cl.length + 2 + Np ≤ W ^ βt →
          IsWellScheduled (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W
              m B hNp hB inp Cl).tele
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
                Cl).link
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
                Cl).init₁
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
              Cl).init₂ ∧
          (∀ c, ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
            hB inp Cl).prep c).SynFree) ∧
          Nonempty (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
            hB inp Cl).PhysData ∧
          (∀ x ∈ CnotCompile.finData hB (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt
              pairBudgetExp W m B hNp hB inp Cl).rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega) Cl))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) Cl).length) x.2 = 1) ∧
          (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
            Cl).Guarantee
            (η / R * W) (C * (Nat.log 2 W + 1) ^ pairBudgetExp)
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ pairBudgetExp)
            (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT →
          ∀ (d : (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
              hB inp Cl).PhysData)
            (w : Finset (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m
              B hNp hB inp Cl).Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (Mg : Finset (Fin Np))
            (σ : Fin Np → Matrix
              (cssLogPiv (hgpEngineCode (F.H m)) ⊕ cssLogPiv (hgpEngineCode (F.H m)) → F2)
              (cssLogPiv (hgpEngineCode (F.H m)) ⊕ cssLogPiv (hgpEngineCode (F.H m)) → F2) ℂ),
            (∀ j ∈ Mg, MTower.IsDensity (σ j)) →
          ∀ (κP : Finset (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m
              B hNp hB inp Cl).Loc →
            ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB
              inp Cl).Cells → Fault) ×
              TowerChoice (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W
                m B hNp hB inp Cl).jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) → ∀ δ : ℝ,
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
              Cl).MagicSupply (Mg.map (Fin.natAddEmb _)) w (fun Φ _ => κP Φ) δ →
          ∀ (χ : (Fin (2 * Np) → (cssLogPiv (hgpEngineCode (F.H m)) → F2) ×
              (cssLogPiv (hgpEngineCode (F.H m)) → F2)) → Fin (2 * Np) → Bool)
            (rk : Fin (2 * Np) → ℕ), CausalBlocks χ rk →
            tvDist
              (fiberWeight (CliffCompile.readFin hB (F.cliffCircuitProtocol s hs
                  (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp Cl).rounds)
                (((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
                    hB inp Cl).physSpec (CnotCompile.injective_init hB) d).physAdaptLawIn
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
                    hB inp Cl).frame
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2)
                    βt pairBudgetExp W m B hNp hB inp Cl).rounds)
                  (CliffCompile.adaptRule hB (F.cliffCircuitProtocol s hs
                    (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp Cl).rounds χ
                        d.finalBasis)
                  (fun k => ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp
                    W m B hNp hB inp Cl).prep k).X)
                  (fun _ => (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp
                    W m B hNp hB inp Cl).level)
                  ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
                    hB inp Cl).suppliedRho (Mg.map (Fin.natAddEmb _)) (Fin.append 0 σ))
                  (fun Φ => w ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt
                    pairBudgetExp W m B hNp hB inp Cl).protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt
                    pairBudgetExp W m B hNp hB inp Cl).protocolLocEquiv.finsetCongr Φ))))
              (adaptBorn (cliffWord Cl * pairTensor (fun j =>
                  if j ∈ Mg then σ j else cssRho (pairInCode inp j)) * (cliffWord Cl)ᴴ) χ) ≤
              ε + δ := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordCircuit hη
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, h2⟩ := h βt
  refine ⟨C, C', K₀, fun ε hε => ?_⟩
  obtain ⟨W₀, h2⟩ := h2 ε hε
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨m, B, hk, hBN, hN, hB4, h3⟩ := h2 W hW
  refine ⟨m, B, hk, hBN, hN, hB4, fun Np hNp hB inp Cl hbud => ?_⟩
  obtain ⟨hsch, hsyn, hd, hocc, g, -⟩ := h3 Np hNp hB inp Cl hbud
  refine ⟨hsch, hsyn, hd, hocc, g, fun p hp d w hw Mg σ hσ κP hκ0 hκ1 δ hq χ rk hχ =>
    ?_⟩
  have hBd : 0 < 2 * Np := by omega
  have hprep : (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB
      inp Cl).prep = CSSProtocol.cliffPrep
      (fun k => EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k))
      (hgs_compileCliff F m hBd Cl) (CliffCompile.initCode inp) := rfl
  have hσd : ∀ j, MTower.IsDensity (if j ∈ Mg then σ j else cssRho (pairInCode inp j)) :=
    fun j => by
      split_ifs with hj
      · exact hσ j hj
      · exact isDensity_cssRho _
  have hσM : ∀ c ∈ Mg.map (Fin.natAddEmb (2 * (compileCliff hBd Cl).length)),
      MTower.IsDensity (Fin.append 0 σ c) :=
    Finset.forall_mem_map.2 fun j hj => by
      rw [Fin.natAddEmb_apply, Fin.append_right]
      exact hσ j hj
  have hχP := CliffCompile.causalRead_adaptRule (H := F.H m) hB
    (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
        Cl).rounds hχ
    d.finalBasis
  by_cases hε1 : ε + δ < 1
  · have hb := ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB
      inp Cl).tvDist_physAdaptLawIn_suppliedRho_le F.one_le_deg (F.card_cn_le m)
      (F.card_rn_le m) (g.towerBound p hp) hε1 hsch (budget_compileCliff hBd Cl Np).2 hsyn d
      (CnotCompile.finData hB (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt
        pairBudgetExp W m B hNp hB inp Cl).rounds) (CliffCompile.finData_occ hB _ _) hχP
      (fun k => cliffLogAct (F.H m) (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
      (fun _ _ hv => logRead_prod_cssCliffFrame _ hv) _ _ hσM w hw κP hκ0 hκ1 hq).2
    rw [← CliffCompile.fiberWeight_readFin_adaptRule hB hBd Cl _ _ _ (fun k => ?_)
      (fun j => ?_) rfl rfl rfl rfl rfl (CnotCompile.injective_init hB) d χ]
    · exact (tvDist_fiberWeight_le _ _ _).trans hb
    · have hk : Fin.castAdd Np k ∉ Mg.map (Fin.natAddEmb (2 * (compileCliff hBd Cl).length)) := by
        simp only [Finset.mem_map, Fin.natAddEmb_apply, not_exists, not_and]
        exact fun j _ h => by simp [Fin.ext_iff] at h; omega
      rw [CSSProtocol.suppliedRho, ite_eq_right hk, hprep, CSSProtocol.cliffPrep, Fin.append_left]
      rfl
    · have hj' : Fin.natAdd _ j ∈ Mg.map (Fin.natAddEmb (2 * (compileCliff hBd Cl).length)) ↔
          j ∈ Mg := Finset.mem_map' _
      rw [CSSProtocol.suppliedRho]
      by_cases hj : j ∈ Mg
      · rw [ite_eq_left (hj'.2 hj), ite_eq_left hj, Fin.append_right]
      · rw [ite_eq_right (mt hj'.1 hj), ite_eq_right hj, hprep, CSSProtocol.cliffPrep,
          Fin.append_right]
        exact (cssRho_pairCode_cssInCode _ _ _).trans (congrArg _ (cssRho_logInPair _ _))
  · refine (tvDist_le_one (isProbDist_fiberWeight _ ?_) (isProbDist_adaptBorn
      (isDensity_unitary_conj (CliffordCircuit.toMatrix_mem_unitaryGroup _)
        (isDensity_pairTensor hσd)) hχ)).trans (not_lt.1 hε1)
    exact Spec.isProbDist_physAdaptLawIn _ _ _ _ _ _ hχP _ _
      (CSSProtocol.isDensity_suppliedRho _ hσM) (CSSProtocol.isLocalStochastic_protocolLoc _ hw)
      (fun Ψ x => hκ0 _ x) fun Ψ => hκ1 _

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford circuits on supplied logical states, with constant space
overhead** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford
circuits; gates teleported through encoded ancillas as in §6, lines 441–449; logical states that
need not be stabilizer states supplied at some initial pairs, as magic states are in §6).

The case of `exists_protocol_of_adaptiveCliffordCircuit_of_magicSupply` for the constant rule: data
block `i` read in the final basis of its block. With the same constants, every protocol within the
tower budget satisfies, at every rate `p ≤ pT`, for every `d`, `w`, `Mg`, `σ`, `κP` and `δ` as
there, under `MagicSupply (Mg.map (Fin.natAddEmb _)) w (fun Φ _ => κP Φ) δ`:
the law of the controller's
read-outs of the data blocks at the end, read by `CliffCompile.readFin`, under the intermediate
law `physLawIn` on the delivered states `suppliedRho (Mg.map (Fin.natAddEmb _)) (Fin.append 0 σ)`
is within `ε + δ` in total variation of the Born law `cliffLawOn` of `Cl` on the tensor product of
the logical states of the pairs (`σ j` at the pairs `j ∈ Mg`, the logical `|0⟩`/`|+⟩` product of
`inp` at the other pairs), data block `i` measured in the final basis of its block. The scope
restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordCircuit_of_magicSupply (F : SingleShotCSSFamily κ ι D R)
    {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Cl.length + 2 + Np ≤ W ^ βt →
          IsWellScheduled (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W
              m B hNp hB inp Cl).tele
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
                Cl).link
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
                Cl).init₁
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
              Cl).init₂ ∧
          (∀ c, ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
            hB inp Cl).prep c).SynFree) ∧
          Nonempty (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
            hB inp Cl).PhysData ∧
          (∀ x ∈ CnotCompile.finData hB (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt
              pairBudgetExp W m B hNp hB inp Cl).rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega) Cl))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) Cl).length) x.2 = 1) ∧
          (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
            Cl).Guarantee
            (η / R * W) (C * (Nat.log 2 W + 1) ^ pairBudgetExp)
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ pairBudgetExp)
            (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT →
          ∀ (d : (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
              hB inp Cl).PhysData)
            (w : Finset (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m
              B hNp hB inp Cl).Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (Mg : Finset (Fin Np))
            (σ : Fin Np → Matrix
              (cssLogPiv (hgpEngineCode (F.H m)) ⊕ cssLogPiv (hgpEngineCode (F.H m)) → F2)
              (cssLogPiv (hgpEngineCode (F.H m)) ⊕ cssLogPiv (hgpEngineCode (F.H m)) → F2) ℂ),
            (∀ j ∈ Mg, MTower.IsDensity (σ j)) →
          ∀ (κP : Finset (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m
              B hNp hB inp Cl).Loc →
            ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB
              inp Cl).Cells → Fault) ×
              TowerChoice (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W
                m B hNp hB inp Cl).jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) → ∀ δ : ℝ,
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp
              Cl).MagicSupply (Mg.map (Fin.natAddEmb _)) w (fun Φ _ => κP Φ) δ →
            tvDist
              (fiberWeight (CliffCompile.readFin hB (F.cliffCircuitProtocol s hs
                  (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp hB inp Cl).rounds)
                (((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
                    hB inp Cl).physSpec (CnotCompile.injective_init hB) d).physLawIn
                  (fun k => ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp
                    W m B hNp hB inp Cl).prep k).X)
                  (fun _ => (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp
                    W m B hNp hB inp Cl).level)
                  (((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B
                      hNp hB inp
                      Cl).physSpec (CnotCompile.injective_init hB) d).ctrl (ssfDecS (F.H m) B)
                    (ssfDecS₁ (F.H m))
                    (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B
                      hNp hB inp Cl).frame
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2)
                      βt pairBudgetExp W m B hNp hB inp Cl).rounds))
                  ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt pairBudgetExp W m B hNp
                    hB inp Cl).suppliedRho (Mg.map (Fin.natAddEmb _)) (Fin.append 0 σ))
                  (fun Φ => w ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt
                    pairBudgetExp W m B hNp hB inp Cl).protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt
                    pairBudgetExp W m B hNp hB inp Cl).protocolLocEquiv.finsetCongr Φ))))
              (cliffLawOn (pairTensor fun j =>
                  if j ∈ Mg then σ j else cssRho (pairInCode inp j))
                (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Cl) ≤ ε + δ := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_adaptiveCliffordCircuit_of_magicSupply hη
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, h2⟩ := h βt
  refine ⟨C, C', K₀, fun ε hε => ?_⟩
  obtain ⟨W₀, h2⟩ := h2 ε hε
  refine ⟨W₀, fun W hW => ?_⟩
  obtain ⟨m, B, hk, hBN, hN, hB4, h3⟩ := h2 W hW
  refine ⟨m, B, hk, hBN, hN, hB4, fun Np hNp hB inp Cl hbud => ?_⟩
  obtain ⟨hsch, hsyn, hd, hocc, g, hb⟩ := h3 Np hNp hB inp Cl hbud
  refine ⟨hsch, hsyn, hd, hocc, g, fun p hp d w hw Mg σ hσ κP hκ0 hκ1 δ hq => ?_⟩
  have key := hb p hp d w hw Mg σ hσ κP hκ0 hκ1 δ hq
    (fun _ i => d.finalBasis (CnotCompile.dataBlock hB i)) (fun _ => 0) ⟨fun _ _ _ _ => rfl⟩
  rw [CliffCompile.adaptRule_const] at key
  erw [Spec.physAdaptLawIn_const] at key
  exact key

end SingleShotCSSFamily
