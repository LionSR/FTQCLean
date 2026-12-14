/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SpaceTimeOverhead
import FTQCLean.FT.Threshold.ThresholdSurface
import FTQCLean.FT.ExRec.MultiBlockSimulation
import FTQCLean.FT.HilbertKnillCircuit

/-!
# Overhead bookkeeping: multi-block layouts, polylogarithmic overhead on the threshold surface,
and the efficiency of EC gadgets

**Definition 10.6 for multi-block circuits.** `PauliFrame.MBGadgetLayout` places the locations of
the gadgets of a multi-block protocol (`PauliFrame.MBProtocol`) on the register `Fin m × Q` of `m`
code blocks with their ancillas: the one-block gadgets on the register `Q` of their block, the
two-block gadgets on `Bool × Q` (first and second block). `MBGadgetLayout.ftLayout` lays out the
multi-block `FT(C)` (`PauliFrame.MBProtocol.ftCircuit`) as in Definition 10.6: the gadget of the
location of `C` at time step `τ` (preparation `τ = 0`, gate `i` at `τ = i + 1`, measurement at
`τ = n + 1`) runs in the slot `[τ (d + e), τ (d + e) + d)`, the EC gadgets of its output links in
`[τ (d + e) + d, (τ + 1)(d + e))`. `MBGadgetLayout.ftSim` shows that this is a simulation of the
layout of `C` (`PauliFrame.mbLogLayout`: block `b` is the qubit `b`) with qubit expansion `|Q|`
and time dilation `d + e`, so the qubit and depth overheads of the multi-block `FT(C)` are at most
`|Q|` and `d + e` (`MBGadgetLayout.qubitOverhead_le`, `MBGadgetLayout.depthOverhead_le`), and its
circuit size overhead is at most the size of the largest rectangle
(`MBProtocol.sizeOverhead_le`).

**Section 10.3: polylogarithmic overhead on the whole threshold surface.** If every level of a
tower maps the rate profile `r` to `F r`, with `F` quadratic near `0` (`F (q, …, q) ≤ c q²` for
`q ≤ p < 1 / c`), then for every profile `x` inside the threshold surface of `F` there is a number
of levels `l₀`, depending on `x` but not on the accuracy, such that every accuracy `ε` is reached
at a level whose size, qubit and depth overheads are `B^{l₀}`, `W^{l₀}`, `D^{l₀}` times the
polylogarithmic factors of Theorem 10.4
(`CircuitLayout.exists_level_statDist_le_and_overheads_le_of_inside`). So the overhead is
polylogarithmic everywhere inside the surface, not only in the box below the scalar threshold.

**Section 12.5.1: efficiency of EC gadgets.** Under independent phase errors of probability `p`
on each of its `m` qubits, a cat state has no phase error with probability `(1 - p)^m ≤ e^{-mp}`
(`CatState.prob_noPhaseError`, `CatState.prob_noPhaseError_le`), and the parity read from it is
wrong with probability `(1 - (1 - 2p)^m) / 2` (`CatState.prob_odd`): the bias
`(1 - 2p)^m ≤ e^{-2mp}` of the measured syndrome bit vanishes when `m p ≳ 1`
(`CatState.bias_le`). In the Hilbert-space Steane EC circuit each data qubit is touched by
exactly two `CNOT`s, in the Knill EC circuit by exactly one
(`PauliFrame.ECCircuit.card_steane_cnot_data`, `PauliFrame.ECCircuit.card_knill_cnot_data`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Definition 10.6 (p. 165), Section 10.3 (p. 172), Theorem 10.4 (p. 173), Section 12.5.1 and
Figure 12.15 (pp. 220–222).

## Main definitions

* `PauliFrame.MBGadgetLayout`, `MBGadgetLayout.ftLayout`, `PauliFrame.mbLogLayout`.
* `CatState.iidWeight`: independent errors of probability `p` on `m` qubits.

## Main statements

* `PauliFrame.MBGadgetLayout.ftSim`, `MBGadgetLayout.qubitOverhead_le`,
  `MBGadgetLayout.depthOverhead_le`, `MBProtocol.sizeOverhead_le`: Definition 10.6 for
  multi-block `FT(C)`.
* `CircuitLayout.exists_level_statDist_le_and_overheads_le_of_inside`: Section 10.3.
* `CatState.prob_noPhaseError`, `CatState.prob_noPhaseError_le`, `CatState.prob_odd`,
  `CatState.bias_le`, `PauliFrame.ECCircuit.card_steane_cnot_data`,
  `PauliFrame.ECCircuit.card_knill_cnot_data`: Section 12.5.1.
-/

open Finset

/-! ### Section 10.3: polylogarithmic overhead inside the threshold surface -/

namespace CircuitLayout

variable {K : Type*} {Loc : ℕ → Type*} [∀ k, Fintype (Loc k)] [∀ k, DecidableEq (Loc k)]
  {Q : ℕ → Type*} [∀ k, DecidableEq (Q k)] {Out : Type*} [Fintype Out] {I : Type*} [Fintype I]

/-- **Polylogarithmic overhead on the whole threshold surface** (Gottesman, Section 10.3, with
Theorem 10.4 and Definition 10.6). Let every level of a tower reduce the rate profile `r` to `F r`
(rates indexed by the finite set `K` of kinds of location), with `F (q, …, q) ≤ c q²` for
`0 ≤ q ≤ p < 1 / c`; let every level multiply the number of locations by at most `B` and be a
simulation of layouts with qubit expansion `W` and time dilation `D`. Then for every rate profile
`x` inside the threshold surface of `F` there is `l₀` (depending only on `x`) such that for every
accuracy `ε > 0` some level `l` is `ε`-close to the ideal outcome distribution under every noise
with profile `x`, and its size, number of qubits and depth are at most `B^{l₀} B X^{log₂ B}`,
`W^{l₀} W X^{log₂ W}` and `D^{l₀} D X^{log₂ D}` times those of the original circuit, where
`X = max 1 (log (T p_T / ε) / log (p_T / p))`. -/
theorem exists_level_statDist_le_and_overheads_le_of_inside [Finite K]
    (S : ∀ k, CircuitLayout (Loc k) (Q k)) (N : ∀ k, NoisyCircuit (Loc k) Out)
    (kind : ∀ k, Loc k → K) {F : (K → ℝ) → (K → ℝ)} (hmaps : Set.MapsTo F {x | 0 ≤ x} {x | 0 ≤ x})
    (hred : ∀ k r, 0 ≤ r → ProfileReduces I (N (k + 1)) (N k) (kind (k + 1)) (kind k) r (F r))
    {c p : ℝ} (hc : 0 < c) (hp0 : 0 < p) (hp : p < 1 / c)
    (hquad : ∀ q, 0 ≤ q → q ≤ p → ∀ k, F (fun _ => q) k ≤ c * q ^ 2)
    {B W D : ℕ} (hB1 : 1 ≤ B) (hB : ∀ k, Fintype.card (Loc (k + 1)) ≤ B * Fintype.card (Loc k))
    (hW : 1 ≤ W) (hD : 1 ≤ D) (σ : ∀ k, Sim (S (k + 1)) (S k) W D)
    {x : K → ℝ} (hx : 0 ≤ x) (hin : InsideThresholdSurface F x) :
    ∃ l₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∃ l : ℕ,
      (∀ ν : AdvNoise (N l) I, (∀ L, ν.rate L ≤ x (kind l L)) → totalVariationDistance ν.out (N
          0).ideal ≤ ε) ∧
      let X := max 1 (Real.log (Fintype.card (Loc 0) / (c * ε)) / Real.log (1 / (c * p)))
      (Fintype.card (Loc l) : ℝ) ≤ B ^ l₀ * (B * X ^ Real.logb 2 B) * Fintype.card (Loc 0) ∧
      ((S l).qubitCount : ℝ) ≤ W ^ l₀ * (W * X ^ Real.logb 2 W) * (S 0).qubitCount ∧
      ((S l).depth : ℝ) ≤ D ^ l₀ * (D * X ^ Real.logb 2 D) * (S 0).depth := by
  -- the profile enters the box `[0, p]^K` after `l₀` levels
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, ∀ k, (F^[l₀] x) k ≤ p := by
    have h : ∀ k, ∀ᶠ l in Filter.atTop, (F^[l] x) k ≤ p := fun k =>
      ((continuous_apply k).tendsto 0 |>.comp hin).eventually (ge_mem_nhds hp0)
    obtain ⟨l₀, hl⟩ := Filter.eventually_atTop.1 (Filter.eventually_all.2 h)
    exact ⟨l₀, hl l₀ le_rfl⟩
  -- below the box, the tower is a scalar tower with `q ↦ c q²`
  have hLR : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ 2) :=
    fun k q hq0 hqp ν hν => by
      obtain ⟨ν', hout, hrate⟩ := hred k (fun _ => q) (fun _ => hq0) ν hν
      exact ⟨ν', hout, fun L => (hrate L).trans (hquad q hq0 hqp _)⟩
  refine ⟨l₀, fun ε hε => ?_⟩
  obtain ⟨m, hacc, hcard, hqub, hdep⟩ :=
    exists_level_statDist_le_and_overheads_le S N hc hp0 hp hLR hB1 hB hW hD σ hε
  refine ⟨m + l₀, fun ν hν => ?_, ?_, ?_, ?_⟩
  · obtain ⟨ν₀, hout, hrate⟩ := exists_advNoise_zero_of_profileReduces
      (N := fun k => N (m + k)) (kind := fun k => kind (m + k)) hmaps
      (fun k r hr => hred (m + k) r hr) l₀ x hx ν hν
    rw [← hout]
    exact hacc ν₀ fun L => (hrate L).trans (hl₀ _)
  · have h1 := card_loc_le_pow_mul (Loc := fun k => Loc (m + k)) (fun k => hB (m + k)) l₀
    have h1' : (Fintype.card (Loc (m + l₀)) : ℝ) ≤ B ^ l₀ * Fintype.card (Loc m) := by
      exact_mod_cast h1
    refine h1'.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  · have h1 := qubitCount_le_pow_mul (fun k => S (m + k)) (fun k => σ (m + k)) l₀
    have h1' : ((S (m + l₀)).qubitCount : ℝ) ≤ W ^ l₀ * (S m).qubitCount := by
      exact_mod_cast h1
    refine h1'.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hqub (by positivity)
  · have h1 := depth_le_pow_mul (fun k => S (m + k)) (fun k => σ (m + k)) l₀
    have h1' : ((S (m + l₀)).depth : ℝ) ≤ D ^ l₀ * (S m).depth := by
      exact_mod_cast h1
    refine h1'.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hdep (by positivity)

end CircuitLayout

/-! ### Definition 10.6 for multi-block circuits -/

namespace PauliFrame

open CircuitLayout DagExRec MBCircuit

/-- **The layout of the gadgets of a multi-block protocol**: the one-block gadgets (EC,
preparation, one-block gates, measurement) on the register `Q` of one code block and its
ancillas, as in `GadgetLayout`, and the two-block gate gadgets on `Bool × Q` (`false`: the block
of the first input, `true`: the block of the second), with times relative to the start of the
gadget. -/
structure MBGadgetLayout (Q : Type*) (Le Lp Lm : Type) {G₁ G₂ : Type} (Lg₁ : G₁ → Type)
    (Lg₂ : G₂ → Type) extends GadgetLayout Q Le Lp Lm Lg₁ where
  /-- The qubits of a location of a two-block gate gadget. -/
  gate₂Qubits : ∀ g, Lg₂ g → Finset (Bool × Q)
  /-- The time step of a location of a two-block gate gadget. -/
  gate₂Time : ∀ g, Lg₂ g → ℕ

namespace MBGadgetLayout

variable {Q : Type*} {Le Lp Lm G₁ G₂ : Type} {Lg₁ : G₁ → Type} {Lg₂ : G₂ → Type}
  (G : MBGadgetLayout Q Le Lp Lm Lg₁ Lg₂) {m n : ℕ} (op : Fin n → MBGate m G₁ G₂) (d e : ℕ)

/-- The gate gadgets take fewer than `d` time steps, the EC gadget fewer than `e`, and the
measurement gadget fewer than `d + e`. -/
def DurationsLE : Prop :=
  G.toGadgetLayout.DurationsLE d e ∧ ∀ g a, G.gate₂Time g a < d

variable [DecidableEq Q]

/-- The qubits of a location of the gadget of a gate of `C`. -/
def gadQubits : (o : MBGate m G₁ G₂) → o.locTy Lg₁ Lg₂ → Finset (Fin m × Q)
  | .one g b, a => (G.gateQubits g a).image fun q => (b, q)
  | .two g b₁ b₂ _, a => (G.gate₂Qubits g a).image fun p => (if p.1 then b₂ else b₁, p.2)

/-- The time step of a location of the gadget of a gate of `C`, from the start of the gadget. -/
def gadTime : (o : MBGate m G₁ G₂) → o.locTy Lg₁ Lg₂ → ℕ
  | .one g _, a => G.gateTime g a
  | .two g _ _ _, a => G.gate₂Time g a

/-- The qubits of a location of the gadget of the location `j` of `C`. -/
def locQubits : (j : MBLoc m n) → locTy op Lp Lm Lg₁ Lg₂ j → Finset (Fin m × Q)
  | Sum.inl b, a => (G.prepQubits a).image fun q => (b, q)
  | Sum.inr (Sum.inl i), a => G.gadQubits (op i) a
  | Sum.inr (Sum.inr b), a => (G.measQubits a).image fun q => (b, q)

/-- The time step of a location of the gadget of the location `j` of `C`, from the start of the
gadget. -/
def locTime : (j : MBLoc m n) → locTy op Lp Lm Lg₁ Lg₂ j → ℕ
  | Sum.inl _, a => G.prepTime a
  | Sum.inr (Sum.inl i), a => G.gadTime (op i) a
  | Sum.inr (Sum.inr _), a => G.measTime a

/-- The qubits of the locations of the multi-block `FT(C)`: the EC gadget of a link acts on the
block the link carries. -/
def ftQubits : Sites op Le Lp Lm Lg₁ Lg₂ → Finset (Fin m × Q)
  | Sum.inl (k, a) => (G.ecQubits a).image fun q => (k.blk, q)
  | Sum.inr ⟨j, a⟩ => G.locQubits op j a

/-- The time steps of the multi-block `FT(C)` (Definition 10.6): the gadget of the location `j`
of `C` at time step `τ = rk j` runs in `[τ (d + e), τ (d + e) + d)` (the measurement until
`(τ + 1)(d + e)`), the EC gadgets of the links it produces in `[τ (d + e) + d, (τ + 1)(d + e))`. -/
def ftTime : Sites op Le Lp Lm Lg₁ Lg₂ → ℕ
  | Sum.inl (k, a) => MBLoc.rk k.prod * (d + e) + d + G.ecTime a
  | Sum.inr ⟨j, a⟩ => MBLoc.rk j * (d + e) + G.locTime op j a

/-- **The layout of the multi-block `FT(C)`** (Gottesman, Definition 10.6) on the register
`Fin m × Q` of the `m` code blocks and their ancillas. -/
def ftLayout : CircuitLayout (Sites op Le Lp Lm Lg₁ Lg₂) (Fin m × Q) :=
  ⟨G.ftQubits op, G.ftTime op d e⟩

/-- The location of `C` whose rectangle (gadget and trailing EC gadgets) a location of `FT(C)`
belongs to. -/
def rect : Sites op Le Lp Lm Lg₁ Lg₂ → MBLoc m n
  | Sum.inl (k, _) => k.prod
  | Sum.inr ⟨j, _⟩ => j

end MBGadgetLayout

/-- The layout of a circuit `C` on `m` blocks with `n` gates: block `b` is the qubit `b`, the
preparations at time `0`, the gate `i` at time `i + 1` on its blocks, the measurements at time
`n + 1`. -/
def mbLogLayout {m n : ℕ} {G₁ G₂ : Type*} (op : Fin n → MBGate m G₁ G₂) :
    CircuitLayout (MBLoc m n) (Fin m) where
  qubits
    | Sum.inl b => {b}
    | Sum.inr (Sum.inl i) => (op i).blocks
    | Sum.inr (Sum.inr b) => {b}
  time := MBLoc.rk

section LogLayout

variable {m n : ℕ} {G₁ G₂ : Type*} (op : Fin n → MBGate m G₁ G₂)

theorem mbLogLayout_qubitCount : (mbLogLayout op).qubitCount = m := by
  have : (mbLogLayout op).usedQubits = univ :=
    Finset.eq_univ_of_forall fun b => (mbLogLayout op).mem_usedQubits.2 ⟨Sum.inl b, by
      simp [mbLogLayout]⟩
  rw [qubitCount, this, Finset.card_univ, Fintype.card_fin]

theorem mbLogLayout_depth_le : (mbLogLayout op).depth ≤ n + 2 :=
  (mbLogLayout op).depth_le_iff.2 fun j => Nat.lt_succ_of_le (MBLoc.rk_le j)

theorem mbLogLayout_depth (hm : 0 < m) : (mbLogLayout op).depth = n + 2 :=
  le_antisymm (mbLogLayout_depth_le op)
    ((mbLogLayout op).time_lt_depth (MBLoc.meas ⟨0, hm⟩ : MBLoc m n))

end LogLayout

namespace MBGadgetLayout

variable {Q : Type*} {Le Lp Lm G₁ G₂ : Type} {Lg₁ : G₁ → Type} {Lg₂ : G₂ → Type}
  (G : MBGadgetLayout Q Le Lp Lm Lg₁ Lg₂) {m n : ℕ} (op : Fin n → MBGate m G₁ G₂) {d e : ℕ}

theorem gadTime_lt (hG : G.DurationsLE d e) :
    ∀ (o : MBGate m G₁ G₂) (a : o.locTy Lg₁ Lg₂), G.gadTime o a < d
  | .one g _, a => hG.1.2.1 g a
  | .two g _ _ _, a => hG.2 g a

theorem locTime_lt (hG : G.DurationsLE d e) :
    ∀ (j : MBLoc m n) (a : locTy op Lp Lm Lg₁ Lg₂ j), G.locTime op j a < d + e
  | Sum.inl _, a => by have := hG.1.1 a; simp only [locTime]; omega
  | Sum.inr (Sum.inl i), a => by have := G.gadTime_lt hG (op i) a; simp only [locTime]; omega
  | Sum.inr (Sum.inr _), a => hG.1.2.2.2 a

theorem ftTime_lt (hG : G.DurationsLE d e) (l : Sites op Le Lp Lm Lg₁ Lg₂) :
    G.ftTime op d e l < (d + e) * (MBLoc.rk (rect op l) + 1) := by
  rcases l with ⟨k, a⟩ | ⟨j, a⟩
  · have := hG.1.2.2.1 a
    simp only [ftTime, rect]
    nlinarith
  · have := G.locTime_lt op hG j a
    simp only [ftTime, rect]
    nlinarith

variable [DecidableEq Q]

theorem fst_mem_blocks_of_mem_gadQubits : ∀ (o : MBGate m G₁ G₂) (a : o.locTy Lg₁ Lg₂)
    (x : Fin m × Q), x ∈ G.gadQubits o a → x.1 ∈ o.blocks
  | .one g b, a, x, hx => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    simp [MBGate.mem_blocks, MBGate.acts]
  | .two g b₁ b₂ _, a, x, hx => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
    split_ifs <;> simp [MBGate.mem_blocks, MBGate.acts]

theorem qubits_owner (l : Sites op Le Lp Lm Lg₁ Lg₂) (x : Fin m × Q)
    (hx : x ∈ G.ftQubits op l) : x.1 ∈ (mbLogLayout op).qubits (rect op l) := by
  rcases l with ⟨k, a⟩ | ⟨j, a⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    rcases k with b | ⟨⟨i, b⟩, hib⟩
    · simp [rect, Link.prod, Link.blk, MBLoc.prep, mbLogLayout]
    · simpa [rect, Link.prod, Link.blk, MBLoc.gate, mbLogLayout, MBGate.mem_blocks] using hib
  · rcases j with b | i | b
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
      simp [rect, mbLogLayout]
    · exact G.fst_mem_blocks_of_mem_gadQubits (op i) a x hx
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
      simp [rect, mbLogLayout]

variable [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg₁ g)] [∀ g, Fintype (Lg₂ g)]

/-- **The depth of the multi-block `FT(C)`**: at most `(d + e)(n + 2)`. -/
theorem depth_ftLayout_le (hG : G.DurationsLE d e) :
    (G.ftLayout op d e).depth ≤ (d + e) * (n + 2) :=
  (G.ftLayout op d e).depth_le_iff.2 fun l =>
    (G.ftTime_lt op hG l).trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_succ (MBLoc.rk_le _)))

/-- **The depth overhead of the multi-block `FT(C)`** (Definition 10.6): at most the length
`d + e` of a slot holding a gadget and its EC. -/
theorem depthOverhead_le (hG : G.DurationsLE d e) (hm : 0 < m) :
    depthOverhead (G.ftLayout op d e) (mbLogLayout op) ≤ (d + e : ℕ) := by
  rw [depthOverhead, mbLogLayout_depth op hm, div_le_iff₀ (by positivity)]
  exact_mod_cast G.depth_ftLayout_le op hG

variable [Fintype Q]

/-- **The multi-block `FT(C)` simulates `C` in space and time** (Definition 10.6): every location
of `FT(C)` belongs to the rectangle of a location of `C`, every physical qubit to its code block,
and the rectangle of a location at time step `τ` ends before `(d + e)(τ + 1)`: qubit expansion
`|Q|`, time dilation `d + e`. -/
def ftSim (hG : G.DurationsLE d e) :
    Sim (G.ftLayout op d e) (mbLogLayout op) (Fintype.card Q) (d + e) where
  owner := rect op
  qOwner := Prod.fst
  qubits_owner l x hx := G.qubits_owner op l x hx
  card_fiber_le b := by
    refine (Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) ?_).trans
      (Finset.card_univ.trans_le le_rfl)
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) hxy
  time_lt l := G.ftTime_lt op hG l

/-- **The qubits of the multi-block `FT(C)`**: at most `|Q|` per code block. -/
theorem qubitCount_ftLayout_le (hG : G.DurationsLE d e) :
    (G.ftLayout op d e).qubitCount ≤ Fintype.card Q * m :=
  (G.ftSim op hG).qubitCount_le.trans_eq (by rw [mbLogLayout_qubitCount])

/-- **The qubit overhead of the multi-block `FT(C)`** (Definition 10.6): at most the size of the
register of one code block and its ancillas. -/
theorem qubitOverhead_le (hG : G.DurationsLE d e) (hm : 0 < m) :
    qubitOverhead (G.ftLayout op d e) (mbLogLayout op) ≤ Fintype.card Q :=
  (G.ftSim op hG).qubitOverhead_le (by rw [mbLogLayout_qubitCount]; exact hm)


end MBGadgetLayout

/-- Every *rectangle* of a multi-block protocol has at most `A` locations: a preparation gadget
and the EC on its output, a one-block gate gadget and the EC on its output, a two-block gate
gadget and the two ECs on its outputs, and a measurement gadget. -/
def MBRectSizeLE (Le Lp Lm : Type) {G₁ G₂ : Type} (Lg₁ : G₁ → Type) (Lg₂ : G₂ → Type)
    [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg₁ g)] [∀ g, Fintype (Lg₂ g)]
    (A : ℕ) : Prop :=
  Fintype.card Lp + Fintype.card Le ≤ A ∧ (∀ g, Fintype.card (Lg₁ g) + Fintype.card Le ≤ A) ∧
    (∀ g, Fintype.card (Lg₂ g) + 2 * Fintype.card Le ≤ A) ∧ Fintype.card Lm ≤ A

theorem MBGate.card_blocks_one {m : ℕ} {G₁ G₂ : Type*} (g : G₁) (b : Fin m) :
    (MBGate.one g b : MBGate m G₁ G₂).blocks.card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨b, Finset.ext fun b' => by simp [MBGate.mem_blocks, MBGate.acts]⟩

theorem MBGate.card_blocks_two {m : ℕ} {G₁ G₂ : Type*} (g : G₂) {b₁ b₂ : Fin m} (h : b₁ ≠ b₂) :
    (MBGate.two g b₁ b₂ h : MBGate m G₁ G₂).blocks.card = 2 := by
  have : (MBGate.two g b₁ b₂ h : MBGate m G₁ G₂).blocks = {b₁, b₂} :=
    Finset.ext fun b' => by simp [MBGate.mem_blocks, MBGate.acts]
  rw [this, Finset.card_pair h]

section Size

variable {Le Lp Lm G₁ G₂ : Type} {Lg₁ : G₁ → Type} {Lg₂ : G₂ → Type} [Fintype Le] [Fintype Lp]
  [Fintype Lm] [∀ g, Fintype (Lg₁ g)] [∀ g, Fintype (Lg₂ g)] {m n : ℕ}

theorem card_gate_rect_le {A : ℕ} (hA : MBRectSizeLE Le Lp Lm Lg₁ Lg₂ A) :
    ∀ o : MBGate m G₁ G₂,
      Fintype.card (o.locTy Lg₁ Lg₂) + o.blocks.card * Fintype.card Le ≤ A
  | .one g b => by
    rw [MBGate.card_blocks_one, one_mul]; exact hA.2.1 g
  | .two g b₁ b₂ h => by
    rw [MBGate.card_blocks_two g h]; exact hA.2.2.1 g

theorem card_link (op : Fin n → MBGate m G₁ G₂) :
    Fintype.card (Link op) = m + ∑ i, (op i).blocks.card := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  simp only [MBGate.blocks, Finset.card_filter]

/-- **The size of the multi-block `FT(C)`** (Definition 10.6 and Section 14.7.5): if every
rectangle has at most `A` locations, `FT(C)` has at most `A` locations per location of `C`. -/
theorem card_mbSites_le {A : ℕ} (hA : MBRectSizeLE Le Lp Lm Lg₁ Lg₂ A)
    (op : Fin n → MBGate m G₁ G₂) :
    Fintype.card (Sites op Le Lp Lm Lg₁ Lg₂) ≤ (2 * m + n) * A := by
  have hp := hA.1
  have hm := hA.2.2.2
  have hsum : ∀ (f : MBLoc m n → ℕ), ∑ j, f j =
      ∑ b, f (Sum.inl b) + ∑ i, f (Sum.inr (Sum.inl i)) + ∑ b, f (Sum.inr (Sum.inr b)) :=
    fun f => by rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  have hg := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) =>
    card_gate_rect_le hA (op i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hg
  have e1 : ∑ b : Fin m, Fintype.card (locTy op Lp Lm Lg₁ Lg₂ (Sum.inl b)) =
      m * Fintype.card Lp :=
    (Finset.sum_const_nat fun b _ =>
      (rfl : Fintype.card (locTy op Lp Lm Lg₁ Lg₂ (Sum.inl b)) = Fintype.card Lp)).trans
        (by rw [Finset.card_univ (α := Fin m), Fintype.card_fin])
  have e2 : ∑ i : Fin n, Fintype.card (locTy op Lp Lm Lg₁ Lg₂ (Sum.inr (Sum.inl i))) =
      ∑ i, Fintype.card ((op i).locTy Lg₁ Lg₂) :=
    Finset.sum_congr rfl fun i _ => rfl
  have e3 : ∑ b : Fin m, Fintype.card (locTy op Lp Lm Lg₁ Lg₂ (Sum.inr (Sum.inr b))) =
      m * Fintype.card Lm :=
    (Finset.sum_const_nat fun b _ =>
      (rfl : Fintype.card (locTy op Lp Lm Lg₁ Lg₂ (Sum.inr (Sum.inr b))) =
        Fintype.card Lm)).trans (by rw [Finset.card_univ (α := Fin m), Fintype.card_fin])
  rw [Fintype.card_sum, Fintype.card_prod, card_link, Fintype.card_sigma, hsum, e1, e2, e3,
    add_mul, Finset.sum_mul]
  nlinarith

/-- **The circuit size overhead of the multi-block `FT(C)`** (Definition 10.6): at most the size
`A` of the largest rectangle. -/
theorem MBProtocol.sizeOverhead_le {ι : Type} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ}
    (_P : MBProtocol ι V t G₁ G₂ Le Lp Lm Lg₁ Lg₂) (op : Fin n → MBGate m G₁ G₂) {A : ℕ}
    (hA : MBRectSizeLE Le Lp Lm Lg₁ Lg₂ A) (h0 : 0 < 2 * m + n) :
    sizeOverhead (Sites op Le Lp Lm Lg₁ Lg₂) (MBLoc m n) ≤ A :=
  CircuitLayout.sizeOverhead_le (by rw [MBLoc.card_eq, mul_comm]; exact card_mbSites_le hA op)
    (by rw [MBLoc.card_eq]; exact h0)

end Size

end PauliFrame

/-! ### Section 12.5.1: cat states and the number of `CNOT`s on the data -/

namespace CatState

/-- The probability of the error pattern `e` (`e i` = a phase error on qubit `i`) under
independent errors of probability `p` on each of `m` qubits. -/
noncomputable def iidWeight (p : ℝ) {m : ℕ} (e : Fin m → Bool) : ℝ :=
  ∏ i, if e i then p else 1 - p

theorem sum_iidWeight_mul (p : ℝ) (m : ℕ) (f : Bool → ℝ) :
    ∑ e : Fin m → Bool, iidWeight p e * ∏ i, f (e i) = (p * f true + (1 - p) * f false) ^ m := by
  simp only [iidWeight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => (if b then p else 1 - p) * f b)]
  simp [Finset.prod_const]

/-- The weights are a probability distribution. -/
theorem sum_iidWeight (p : ℝ) (m : ℕ) : ∑ e : Fin m → Bool, iidWeight p e = 1 := by
  have := sum_iidWeight_mul p m fun _ => 1
  simpa using this

/-- **An `m`-qubit cat state has no phase error with probability `(1 - p)^m`** (Gottesman,
Section 12.5.1, p. 221). -/
theorem prob_noPhaseError (p : ℝ) (m : ℕ) :
    ∑ e : Fin m → Bool, (if ∀ i, e i = false then iidWeight p e else 0) = (1 - p) ^ m := by
  have := sum_iidWeight_mul p m fun b => if b then 0 else 1
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add] at this
  rw [← this]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : ∀ i, e i = false
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    simp only [show ¬∀ i, e i = false from fun h => by simp [h i] at hi, ↓reduceIte]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

/-- The probability `(1 - p)^m` is at most `e^{-m p}`: for `m p ≥ 1` a cat state has a phase
error with probability at least `1 - 1/e`. -/
theorem prob_noPhaseError_le {p : ℝ} (hp1 : p ≤ 1) (m : ℕ) :
    (1 - p) ^ m ≤ Real.exp (-(m * p)) := by
  have h := Real.add_one_le_exp (-p)
  calc (1 - p) ^ m ≤ Real.exp (-p) ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith) m
    _ = Real.exp (-(m * p)) := by rw [← Real.exp_natCast_mul]; ring_nf

theorem prob_noPhaseError_le_exp_neg_one {p : ℝ} (hp1 : p ≤ 1) {m : ℕ} (hmp : 1 ≤ m * p) :
    (1 - p) ^ m ≤ Real.exp (-1) :=
  (prob_noPhaseError_le hp1 m).trans (Real.exp_le_exp.2 (by linarith))

/-- **The parity measured with a cat state is wrong with probability `(1 - (1 - 2p)^m) / 2`**:
the measured syndrome bit is flipped by an odd number of phase errors. -/
theorem prob_odd (p : ℝ) (m : ℕ) :
    ∑ e : Fin m → Bool, iidWeight p e * (if Odd #{i | e i = true} then 1 else 0) =
      (1 - (1 - 2 * p) ^ m) / 2 := by
  have hsign := sum_iidWeight_mul p m fun b => if b then -1 else 1
  have hprod : ∀ e : Fin m → Bool,
      (∏ i, if e i then (-1 : ℝ) else 1) = (-1) ^ #{i | e i = true} := by
    intro e
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hodd : ∀ n : ℕ, (if Odd n then (1 : ℝ) else 0) = (1 - (-1) ^ n) / 2 := fun n => by
    rcases Nat.even_or_odd n with h | h
    · simp [Nat.not_odd_iff_even.2 h, h.neg_one_pow]
    · simp only [h, ↓reduceIte, h.neg_one_pow]; norm_num
  simp only [hprod, Bool.false_eq_true, ↓reduceIte] at hsign
  calc ∑ e : Fin m → Bool, iidWeight p e * (if Odd #{i | e i = true} then 1 else 0)
      = ∑ e : Fin m → Bool, (iidWeight p e - iidWeight p e * (-1) ^ #{i | e i = true}) / 2 :=
        Finset.sum_congr rfl fun e _ => by rw [hodd]; ring
    _ = (1 - (1 - 2 * p) ^ m) / 2 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_iidWeight, hsign]; ring_nf

/-- **The bias of the measured syndrome bit** is `(1 - 2p)^m ≤ e^{-2 m p}`: when `m p ≳ 1` the
outcome is nearly uniformly random (Gottesman, Section 12.5.1, p. 222). -/
theorem bias_le {p : ℝ} (hp : p ≤ 1 / 2) (m : ℕ) :
    (1 - 2 * p) ^ m ≤ Real.exp (-(2 * m * p)) := by
  have h := prob_noPhaseError_le (p := 2 * p) (by linarith) m
  have e : -((m : ℝ) * (2 * p)) = -(2 * m * p) := by ring
  rwa [e] at h

end CatState

namespace PauliFrame.ECCircuit

variable {ι L0 Lp Lb : Type*} [Fintype ι] [DecidableEq ι] [Fintype L0] [Fintype Lp] [Fintype Lb]

/-- **Steane EC uses two `CNOT`s per data qubit** (Gottesman, Section 12.5.1, Figure 12.15): in
the Hilbert-space Steane EC circuit (`steaneCircuit`, whose locations have the supports
`steaneSupp`) exactly two two-qubit locations act on each data qubit `(0, i)`: the transversal
`CNOT`s from the `|0̄⟩` ancilla and to the `|+̄⟩` ancilla. -/
theorem card_steane_cnot_data (P0 : LocGadget ι L0 ((ι → F2) → ℂ))
    (Pp : LocGadget ι Lp ((ι → F2) → ℂ)) (i : ι) :
    #{l : SteaneLoc ι L0 Lp | (0, i) ∈ steaneSupp P0 Pp l ∧ 2 ≤ #(steaneSupp P0 Pp l)} = 2 := by
  classical
  have : ({l : SteaneLoc ι L0 Lp | (0, i) ∈ steaneSupp P0 Pp l ∧ 2 ≤ #(steaneSupp P0 Pp l)} :
      Finset _) = {(Sum.inr (Sum.inl i) : SteaneLoc ι L0 Lp),
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) : SteaneLoc ι L0 Lp)} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rcases l with (l | l) | j | j | j | j | j <;> simp [steaneSupp, eq_comm]
  rw [this, card_pair (by simp)]

/-- **Knill EC uses one `CNOT` per data qubit** (Gottesman, Section 12.5.1, Figure 12.15): in the
Hilbert-space Knill EC circuit (`knillCircuit`, supports `knillSupp`) exactly one two-qubit
location acts on each data qubit `(0, i)`: the transversal `CNOT` of the Bell measurement. -/
theorem card_knill_cnot_data (Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ)) (i : ι) :
    #{l : KnillLoc ι Lb | (0, i) ∈ knillSupp Pb l ∧ 2 ≤ #(knillSupp Pb l)} = 1 := by
  classical
  have : ({l : KnillLoc ι Lb | (0, i) ∈ knillSupp Pb l ∧ 2 ≤ #(knillSupp Pb l)} :
      Finset _) = {(Sum.inr (Sum.inl i) : KnillLoc ι Lb)} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases l with l | j | j | j | j <;> simp [knillSupp, eq_comm]
  rw [this, card_singleton]

end PauliFrame.ECCircuit
