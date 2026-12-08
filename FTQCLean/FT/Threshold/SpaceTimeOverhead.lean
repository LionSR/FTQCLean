/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GenericThreshold

/-!
# Circuit size, qubit and depth overheads of fault-tolerant simulations

Gottesman's Definition 10.6 defines, besides the fault-tolerant simulation `FT(C)` of a circuit
`C`, three overheads: the *circuit size overhead* (locations of `FT(C)` per location of `C`), the
*space* or *qubit overhead* (physical qubits of `FT(C)` per qubit of `C`) and the *depth* or *time
overhead* (depth of `FT(C)` per time step of `C`). The library's noisy circuits
(`NoisyCircuit`) have locations but no qubits or time steps, so this file adds that structure as
a separate *layout* and proves the overhead bounds for the abstract towers of the threshold
theorem and for the one-block simulation `FT(C)` of `FTQCLean.FT.ExRec.Simulation`.

## The model

* A `CircuitLayout Loc Q` places every location of a circuit at a time step and on a finite set of
  qubits of type `Q`. Its qubit count is the number of qubits some location acts on, its depth one
  more than the last time step used.
* A simulation of layouts (`CircuitLayout.Sim S₁ S₀ W D`) records what Definition 10.6 does to
  space and time: every location of the simulation `S₁` belongs to (the gadget of) a location of
  `S₀`, every physical qubit to a qubit of `S₀` (the block that replaces it, together with the
  ancillas of its gadgets), at most `W` physical qubits belong to each logical qubit, a location
  acts only on qubits of the logical qubits of its owner, and the gadget of a location at time `τ`
  is executed during the time steps `[0, D * (τ + 1))`. In the usual layout it occupies the window
  `[D * τ, D * (τ + 1))`; only the upper end matters for the bounds.
* For the one-block circuits of `PauliFrame.LocatedProtocol`, a `GadgetLayout` places the
  locations of each gadget on a register `Q` (one code block and its ancillas) at times relative to
  the start of the gadget, and `GadgetLayout.ftLayout` lays out `FT(C)` as in Definition 10.6:
  preparation gadget, EC, then for each gate its gadget and an EC, then the measurement, each
  gadget-plus-EC in a slot of `d + e` time steps. Idle qubits during a slot are waits; they are not
  locations of `Sites` and do not change the depth.

## Main definitions

* `CircuitLayout`, `CircuitLayout.qubitCount`, `CircuitLayout.depth`.
* `CircuitLayout.sizeOverhead`, `CircuitLayout.qubitOverhead`, `CircuitLayout.depthOverhead`:
  the three overheads of Definition 10.6.
* `CircuitLayout.Sim`: a simulation of layouts with qubit expansion `W` and time dilation `D`.
* `PauliFrame.RectSizeLE`: every rectangle (gadget and trailing EC) has at most `A` locations.
* `PauliFrame.GadgetLayout`, `PauliFrame.GadgetLayout.ftLayout`, `PauliFrame.logLayout`: the
  layouts of `FT(C)` and of `C` for one-block circuits.

## Main statements

* `CircuitLayout.Sim.qubitCount_le`, `CircuitLayout.Sim.depth_le`: one level multiplies the
  qubit count by at most `W` and the depth by at most `D`.
* `CircuitLayout.qubitCount_le_pow_mul`, `CircuitLayout.depth_le_pow_mul`: `W ^ l` and `D ^ l`
  for `l` levels of a tower.
* `CircuitLayout.exists_level_statDist_le_and_overheads_le` (**Theorem 10.4 with the three
  overheads of Definition 10.6**): accuracy `ε` at a level whose size, qubit and depth overheads
  are all polylogarithmic.
* `PauliFrame.card_site_le_rect`: the circuit size overhead of `FT(C)` is at most the size of the
  largest *rectangle* (the count `B` of Section 14.7.5), sharper than `card_sites_le`.
* `PauliFrame.GadgetLayout.ftSim`: `FT(C)` simulates `C` with `W = |Q|` and `D = d + e`.
* `PauliFrame.GadgetLayout.qubitOverhead_le`, `PauliFrame.GadgetLayout.depthOverhead_le`,
  `PauliFrame.LocatedProtocol.sizeOverhead_le`: the three overheads of `FT(C)` for a located
  one-block protocol.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Definition 10.6 (p. 165), Theorem 10.4 (p. 173), Section 14.7.1 (eqs. (14.58)–(14.60), p. 272)
and Section 14.7.5 (p. 275).
-/

open Finset

/-! ### Layouts and the overheads of Definition 10.6 -/

/-- A circuit laid out in space and time: every location acts on a finite set of qubits of type
`Q` at a time step (Gottesman, Definition 10.1: a location is a gate, preparation, measurement or
wait at a given time step on given qubits). -/
structure CircuitLayout (Loc : Type*) (Q : Type*) where
  /-- The qubits a location acts on. -/
  qubits : Loc → Finset Q
  /-- The time step of a location. -/
  time : Loc → ℕ

namespace CircuitLayout

section Basic

variable {Loc Q : Type*} [Fintype Loc] [DecidableEq Q] (S : CircuitLayout Loc Q)

/-- The qubits involved in the circuit: those some location acts on. -/
def usedQubits : Finset Q :=
  univ.biUnion S.qubits

/-- The number of qubits involved in the circuit (Gottesman, Definition 10.6). -/
def qubitCount : ℕ :=
  #S.usedQubits

/-- The depth of the circuit: one more than the last time step of a location, `0` for a circuit
without locations (Gottesman, Definition 10.6). -/
def depth : ℕ :=
  univ.sup fun l => S.time l + 1

theorem mem_usedQubits {q : Q} : q ∈ S.usedQubits ↔ ∃ l, q ∈ S.qubits l := by
  simp [usedQubits]

theorem qubits_subset_usedQubits (l : Loc) : S.qubits l ⊆ S.usedQubits :=
  fun _ hq => S.mem_usedQubits.mpr ⟨l, hq⟩

omit [DecidableEq Q] in
theorem time_lt_depth (l : Loc) : S.time l < S.depth :=
  Nat.lt_of_succ_le (le_sup (f := fun l => S.time l + 1) (mem_univ l))

omit [DecidableEq Q] in
theorem depth_le_iff {D : ℕ} : S.depth ≤ D ↔ ∀ l, S.time l < D := by
  simp only [depth, Finset.sup_le_iff, mem_univ, true_implies, Nat.succ_le_iff]

end Basic

section Overheads

variable {Loc₁ Loc₀ Q₁ Q₀ : Type*} [Fintype Loc₁] [Fintype Loc₀] [DecidableEq Q₁]
  [DecidableEq Q₀]

/-- The circuit size overhead: locations of the simulation per location of the simulated
circuit (Gottesman, Definition 10.6). -/
noncomputable def sizeOverhead (Loc₁ Loc₀ : Type*) [Fintype Loc₁] [Fintype Loc₀] : ℝ :=
  Fintype.card Loc₁ / Fintype.card Loc₀

/-- The space or qubit overhead: physical qubits of the simulation per qubit of the simulated
circuit (Gottesman, Definition 10.6). -/
noncomputable def qubitOverhead (S₁ : CircuitLayout Loc₁ Q₁) (S₀ : CircuitLayout Loc₀ Q₀) : ℝ :=
  S₁.qubitCount / S₀.qubitCount

/-- The depth or time overhead: depth of the simulation per time step of the simulated circuit
(Gottesman, Definition 10.6). -/
noncomputable def depthOverhead (S₁ : CircuitLayout Loc₁ Q₁) (S₀ : CircuitLayout Loc₀ Q₀) : ℝ :=
  S₁.depth / S₀.depth

theorem sizeOverhead_le {A : ℕ} (h : Fintype.card Loc₁ ≤ A * Fintype.card Loc₀)
    (h0 : 0 < Fintype.card Loc₀) : sizeOverhead Loc₁ Loc₀ ≤ A := by
  rw [sizeOverhead, div_le_iff₀ (by exact_mod_cast h0)]
  exact_mod_cast h

end Overheads

/-! ### Simulations of layouts -/

variable {Loc₁ Loc₀ Q₁ Q₀ : Type*} [Fintype Loc₁] [Fintype Loc₀] [DecidableEq Q₁]
  [DecidableEq Q₀]

/-- The layout `S₁` of a fault-tolerant simulation of the circuit with layout `S₀`, with qubit
expansion `W` and time dilation `D` (Gottesman, Definition 10.6): every location of the
simulation belongs to a location of the simulated circuit (the gadget replacing it, with its EC
steps), every physical qubit to a qubit of the simulated circuit (its code block or an ancilla of
its gadgets), a location acts only on qubits belonging to qubits of its owner, at most `W` of the
qubits involved belong to the same qubit, and the gadget of a location at time `τ` ends before the
time step `D * (τ + 1)`. -/
structure Sim (S₁ : CircuitLayout Loc₁ Q₁) (S₀ : CircuitLayout Loc₀ Q₀) (W D : ℕ) where
  /-- The location of the simulated circuit whose gadget a location belongs to. -/
  owner : Loc₁ → Loc₀
  /-- The qubit of the simulated circuit a physical qubit belongs to. -/
  qOwner : Q₁ → Q₀
  /-- A location acts on qubits belonging to the qubits of its owner. -/
  qubits_owner : ∀ l, ∀ q ∈ S₁.qubits l, qOwner q ∈ S₀.qubits (owner l)
  /-- At most `W` of the qubits involved belong to the same qubit. -/
  card_fiber_le : ∀ q₀, #{q ∈ S₁.usedQubits | qOwner q = q₀} ≤ W
  /-- A gadget ends before the time step `D * (τ + 1)`, `τ` the time step of its owner. -/
  time_lt : ∀ l, S₁.time l < D * (S₀.time (owner l) + 1)

namespace Sim

variable {S₁ : CircuitLayout Loc₁ Q₁} {S₀ : CircuitLayout Loc₀ Q₀} {W D : ℕ}

/-- One level of simulation multiplies the number of qubits by at most `W`. -/
theorem qubitCount_le (σ : Sim S₁ S₀ W D) : S₁.qubitCount ≤ W * S₀.qubitCount := by
  refine card_le_mul_card_image_of_maps_to (f := σ.qOwner) (fun q hq => ?_) W
    fun q₀ _ => σ.card_fiber_le q₀
  obtain ⟨l, hl⟩ := S₁.mem_usedQubits.mp hq
  exact S₀.qubits_subset_usedQubits (σ.owner l) (σ.qubits_owner l q hl)

/-- One level of simulation multiplies the depth by at most `D`. -/
theorem depth_le (σ : Sim S₁ S₀ W D) : S₁.depth ≤ D * S₀.depth := by
  refine S₁.depth_le_iff.mpr fun l => (σ.time_lt l).trans_le ?_
  exact Nat.mul_le_mul_left D (S₀.time_lt_depth (σ.owner l))

/-- The qubit overhead of one level of simulation is at most `W`. -/
theorem qubitOverhead_le (σ : Sim S₁ S₀ W D) (h0 : 0 < S₀.qubitCount) :
    qubitOverhead S₁ S₀ ≤ W := by
  rw [qubitOverhead, div_le_iff₀ (by exact_mod_cast h0)]
  exact_mod_cast σ.qubitCount_le

/-- The depth overhead of one level of simulation is at most `D`. -/
theorem depthOverhead_le (σ : Sim S₁ S₀ W D) (h0 : 0 < S₀.depth) : depthOverhead S₁ S₀ ≤ D := by
  rw [depthOverhead, div_le_iff₀ (by exact_mod_cast h0)]
  exact_mod_cast σ.depth_le

variable {Loc₂ Q₂ : Type*} [Fintype Loc₂] [DecidableEq Q₂] {S₂ : CircuitLayout Loc₂ Q₂}
  {W' D' : ℕ}

/-- Simulations compose: two levels of simulation are a simulation with qubit expansion
`W' * W` and time dilation `D' * D` (the concatenation `FT(FT(C))` of Section 10.2). -/
def comp (σ' : Sim S₂ S₁ W' D') (σ : Sim S₁ S₀ W D) : Sim S₂ S₀ (W' * W) (D' * D) where
  owner := σ.owner ∘ σ'.owner
  qOwner := σ.qOwner ∘ σ'.qOwner
  qubits_owner l q hq := σ.qubits_owner _ _ (σ'.qubits_owner l q hq)
  card_fiber_le q₀ := by
    have h := card_le_mul_card_image_of_maps_to (f := σ'.qOwner)
      (s := {q ∈ S₂.usedQubits | (σ.qOwner ∘ σ'.qOwner) q = q₀})
      (t := {q ∈ S₁.usedQubits | σ.qOwner q = q₀}) (fun q hq => ?_) W' fun q₁ _ => ?_
    · exact h.trans (Nat.mul_le_mul_left W' (σ.card_fiber_le q₀))
    · obtain ⟨hq, hq₀⟩ := mem_filter.mp hq
      obtain ⟨l, hl⟩ := S₂.mem_usedQubits.mp hq
      exact mem_filter.mpr ⟨S₁.qubits_subset_usedQubits _ (σ'.qubits_owner l q hl), hq₀⟩
    · refine (card_le_card fun q hq => ?_).trans (σ'.card_fiber_le q₁)
      simp only [mem_filter] at hq ⊢
      exact ⟨hq.1.1, hq.2⟩
  time_lt l := by
    calc S₂.time l < D' * (S₁.time (σ'.owner l) + 1) := σ'.time_lt l
      _ ≤ D' * (D * (S₀.time (σ.owner (σ'.owner l)) + 1)) :=
          Nat.mul_le_mul_left D' (σ.time_lt _)
      _ = D' * D * (S₀.time ((σ.owner ∘ σ'.owner) l) + 1) := by
          rw [Function.comp_apply, Nat.mul_assoc]

end Sim

/-! ### Towers -/

section Tower

variable {Loc : ℕ → Type*} [∀ k, Fintype (Loc k)] {Q : ℕ → Type*} [∀ k, DecidableEq (Q k)]
  (S : ∀ k, CircuitLayout (Loc k) (Q k)) {W D : ℕ}

/-- `l` levels of simulation multiply the number of qubits by at most `W ^ l`. -/
theorem qubitCount_le_pow_mul (σ : ∀ k, Sim (S (k + 1)) (S k) W D) (l : ℕ) :
    (S l).qubitCount ≤ W ^ l * (S 0).qubitCount := by
  induction l with
  | zero => simp
  | succ l ih =>
    calc (S (l + 1)).qubitCount ≤ W * (S l).qubitCount := (σ l).qubitCount_le
      _ ≤ W * (W ^ l * (S 0).qubitCount) := Nat.mul_le_mul_left W ih
      _ = W ^ (l + 1) * (S 0).qubitCount := by ring

/-- `l` levels of simulation multiply the depth by at most `D ^ l`. -/
theorem depth_le_pow_mul (σ : ∀ k, Sim (S (k + 1)) (S k) W D) (l : ℕ) :
    (S l).depth ≤ D ^ l * (S 0).depth := by
  induction l with
  | zero => simp
  | succ l ih =>
    calc (S (l + 1)).depth ≤ D * (S l).depth := (σ l).depth_le
      _ ≤ D * (D ^ l * (S 0).depth) := Nat.mul_le_mul_left D ih
      _ = D ^ (l + 1) * (S 0).depth := by ring

/-- The `⌈log₂ x⌉` levels of a tower with per-level factor `B ≥ 1` multiply by at most
`B * x ^ log₂ B` (the polylogarithmic overhead, eq. (14.60)). -/
theorem pow_natCeil_logb_two_le {B : ℕ} (hB : 1 ≤ B) {x : ℝ} (hx : 1 ≤ x) {n m : ℕ}
    (h : n ≤ B ^ ⌈Real.logb 2 x⌉₊ * m) : (n : ℝ) ≤ B * x ^ Real.logb 2 B * m := by
  have h1 : (n : ℝ) ≤ (B : ℝ) ^ ⌈Real.logb 2 x⌉₊ * m := by exact_mod_cast h
  exact h1.trans (mul_le_mul_of_nonneg_right
    (pow_natCeil_logb_le one_lt_two (by exact_mod_cast hB) hx) (Nat.cast_nonneg _))

variable {Out : Type*} [Fintype Out] [∀ k, DecidableEq (Loc k)] {I : Type*} [Fintype I]

/-- **Theorem 10.4 with the three overheads of Definition 10.6.** Let every level of a tower
reduce the rate `q ≤ p` to `c * q ^ 2`, multiply the number of locations by at most `B`, and be a
simulation of layouts with qubit expansion `W` and time dilation `D`, and let
`0 < p < p_T = 1 / c`. Then for every `ε > 0` some level `l` is `ε`-close to the ideal outcome
distribution under every noise of rate `p`, and its circuit size, number of qubits and depth are at
most `B * x ^ log₂ B`, `W * x ^ log₂ W` and `D * x ^ log₂ D` times those of the original circuit,
where `x = max 1 (log (T p_T / ε) / log (p_T / p))`: all three overheads are polylogarithmic in
`T / ε` (Gottesman, Theorem 10.4, p. 173, eq. (14.60), p. 272, and Section 14.7.1: "you can
separately count the space overhead"). -/
theorem exists_level_statDist_le_and_overheads_le (N : ∀ k, NoisyCircuit (Loc k) Out) {c p : ℝ}
    (hc : 0 < c) (hp0 : 0 < p) (hp : p < 1 / c)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ 2))
    {B : ℕ} (hB1 : 1 ≤ B) (hB : ∀ k, Fintype.card (Loc (k + 1)) ≤ B * Fintype.card (Loc k))
    (hW : 1 ≤ W) (hD : 1 ≤ D) (σ : ∀ k, Sim (S (k + 1)) (S k) W D) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (N l) I, (∀ L, ν.rate L ≤ p) → totalVariationDistance ν.out (N
        0).ideal ≤ ε) ∧
      let x := max 1 (Real.log (Fintype.card (Loc 0) / (c * ε)) / Real.log (1 / (c * p)))
      (Fintype.card (Loc l) : ℝ) ≤ B * x ^ Real.logb 2 B * Fintype.card (Loc 0) ∧
      ((S l).qubitCount : ℝ) ≤ W * x ^ Real.logb 2 W * (S 0).qubitCount ∧
      ((S l).depth : ℝ) ≤ D * x ^ Real.logb 2 D * (S 0).depth := by
  set x : ℝ := max 1 (Real.log (Fintype.card (Loc 0) / (c * ε)) / Real.log (1 / (c * p)))
    with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  refine ⟨⌈Real.logb 2 x⌉₊, fun ν hν => ?_, ?_, ?_, ?_⟩
  · refine totalVariationDistance_out_ideal_le_of_log_div_log_le N hc hp0 hp hred hε ?_ ν hν
    calc Real.log (Fintype.card (Loc 0) / (c * ε)) / Real.log (1 / (c * p)) ≤ x :=
          le_max_right _ _
      _ = (2 : ℝ) ^ Real.logb 2 x :=
          (Real.rpow_logb two_pos (by norm_num) (lt_of_lt_of_le one_pos hx1)).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = 2 ^ ⌈Real.logb 2 x⌉₊ := Real.rpow_natCast 2 _
  · exact pow_natCeil_logb_two_le hB1 hx1 (card_loc_le_pow_mul hB _)
  · exact pow_natCeil_logb_two_le hW hx1 (qubitCount_le_pow_mul S σ _)
  · exact pow_natCeil_logb_two_le hD hx1 (depth_le_pow_mul S σ _)

end Tower

end CircuitLayout

/-! ### The overheads of the one-block simulation `FT(C)` -/

namespace PauliFrame

open CircuitLayout StripExRec

/-- Every *rectangle* of the protocol has at most `A` locations: the preparation gadget with its
trailing EC, every gate gadget with its trailing EC, and the measurement gadget. The rectangles
partition the locations of `FT(C)`, so this is the per-location size `B` of Section 14.7.5
(`B = 490` for the 7-qubit code; the book says `492`,
see `Steane7Threshold.rectangle_totals`), smaller than the exRec size of `ExRecSizeLE`. -/
def RectSizeLE {Gt : Type*} (Le Lp Lm : Type*) (Lg : Gt → Type*) [Fintype Le] [Fintype Lp]
    [Fintype Lm] [∀ g, Fintype (Lg g)] (A : ℕ) : Prop :=
  Fintype.card Lp + Fintype.card Le ≤ A ∧ (∀ g, Fintype.card (Lg g) + Fintype.card Le ≤ A) ∧
    Fintype.card Lm ≤ A

/-- **The circuit size overhead of `FT(C)` from the rectangles** (Definition 10.6 and
Section 14.7.5): if every rectangle has at most `A` locations, `FT(C)` has at most `A` locations
per location of `C`. -/
theorem card_site_le_rect {Gt : Type*} {Le Lp Lm : Type*} {Lg : Gt → Type*} [Fintype Le]
    [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg g)] {A : ℕ} (hA : RectSizeLE Le Lp Lm Lg A)
    {n : ℕ} (c : Fin n → Gt) :
    Fintype.card (Site n Le Lp Lm fun i => Lg (c i)) ≤ (n + 2) * A := by
  classical
  obtain ⟨hp, hg, hm⟩ := hA
  simp only [Site, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  have hsum : ∑ i : Fin n, (Fintype.card (Lg (c i)) + Fintype.card Le) ≤ ∑ _i : Fin n, A :=
    Finset.sum_le_sum fun i _ => hg (c i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hsum
  have e1 : (n + 1) * Fintype.card Le = n * Fintype.card Le + Fintype.card Le := by ring
  have e2 : (n + 2) * A = n * A + 2 * A := by ring
  omega

/-- **The layout of the gadgets of a one-block protocol** on a register `Q` (a code block and the
ancillas of the gadgets): the qubits of every location of every gadget and its time step counted
from the start of the gadget. -/
structure GadgetLayout (Q : Type*) (Le Lp Lm : Type*) {Gt : Type*} (Lg : Gt → Type*) where
  /-- The qubits of a location of the EC gadget. -/
  ecQubits : Le → Finset Q
  /-- The time step of a location of the EC gadget. -/
  ecTime : Le → ℕ
  /-- The qubits of a location of the preparation gadget. -/
  prepQubits : Lp → Finset Q
  /-- The time step of a location of the preparation gadget. -/
  prepTime : Lp → ℕ
  /-- The qubits of a location of a gate gadget. -/
  gateQubits : ∀ g, Lg g → Finset Q
  /-- The time step of a location of a gate gadget. -/
  gateTime : ∀ g, Lg g → ℕ
  /-- The qubits of a location of the measurement gadget. -/
  measQubits : Lm → Finset Q
  /-- The time step of a location of the measurement gadget. -/
  measTime : Lm → ℕ

namespace GadgetLayout

variable {Q Le Lp Lm Gt : Type*} {Lg : Gt → Type*} (G : GadgetLayout Q Le Lp Lm Lg)

/-- The preparation and gate gadgets take fewer than `d` time steps, the EC gadget fewer than
`e`, and the measurement gadget fewer than `d + e`. -/
def DurationsLE (d e : ℕ) : Prop :=
  (∀ a, G.prepTime a < d) ∧ (∀ g a, G.gateTime g a < d) ∧ (∀ a, G.ecTime a < e) ∧
    ∀ a, G.measTime a < d + e

variable {n : ℕ} (d e : ℕ) (c : Fin n → Gt)

/-- The time steps of `FT(C)` (Definition 10.6): the gadget of the `j`-th location of `C` and the
EC gadget following it run in the slot `[j * (d + e), (j + 1) * (d + e))`, the gadget during the
first `d` steps and the EC during the last `e`. -/
def ftTime : Site n Le Lp Lm (fun i => Lg (c i)) → ℕ
  | Sum.inl (k, a) => k * (d + e) + d + G.ecTime a
  | Sum.inr (Sum.inl a) => G.prepTime a
  | Sum.inr (Sum.inr (Sum.inl ⟨i, a⟩)) => (i + 1) * (d + e) + G.gateTime (c i) a
  | Sum.inr (Sum.inr (Sum.inr a)) => (n + 1) * (d + e) + G.measTime a

/-- The qubits of the locations of `FT(C)`. -/
def ftQubits : Site n Le Lp Lm (fun i => Lg (c i)) → Finset Q
  | Sum.inl (_, a) => G.ecQubits a
  | Sum.inr (Sum.inl a) => G.prepQubits a
  | Sum.inr (Sum.inr (Sum.inl ⟨i, a⟩)) => G.gateQubits (c i) a
  | Sum.inr (Sum.inr (Sum.inr a)) => G.measQubits a

/-- The layout of the fault-tolerant simulation `FT(C)` of the one-block circuit `C` with gates
`c` (Gottesman, Definition 10.6). -/
def ftLayout : CircuitLayout (Site n Le Lp Lm fun i => Lg (c i)) Q :=
  ⟨G.ftQubits c, G.ftTime d e c⟩

/-- The rectangle of a location of `FT(C)`: the location of `C` whose gadget, or whose trailing
EC, it belongs to. -/
def rect : Site n Le Lp Lm (fun i => Lg (c i)) → Fin (n + 2)
  | Sum.inl (k, _) => k.castSucc
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl ⟨i, _⟩)) => i.succ.castSucc
  | Sum.inr (Sum.inr (Sum.inr _)) => Fin.last (n + 1)

end GadgetLayout

/-- The layout of a one-block circuit `C` with `n` gates: one logical qubit, the preparation at
time `0`, the gate `i` at time `i + 1`, the measurement at time `n + 1`. -/
def logLayout (n : ℕ) : CircuitLayout (Fin (n + 2)) Unit :=
  ⟨fun _ => {()}, fun j => j⟩

theorem logLayout_qubitCount (n : ℕ) : (logLayout n).qubitCount = 1 := by
  rw [qubitCount, Finset.card_eq_one]
  exact ⟨(), Finset.eq_singleton_iff_unique_mem.mpr
    ⟨(logLayout n).mem_usedQubits.mpr ⟨0, mem_singleton_self _⟩, fun _ _ => rfl⟩⟩

theorem logLayout_depth (n : ℕ) : (logLayout n).depth = n + 2 := by
  refine le_antisymm ((logLayout n).depth_le_iff.mpr fun j => j.isLt) ?_
  exact (logLayout n).time_lt_depth (Fin.last (n + 1))

namespace GadgetLayout

variable {Q Le Lp Lm Gt : Type*} {Lg : Gt → Type*} (G : GadgetLayout Q Le Lp Lm Lg)
  {n : ℕ} {d e : ℕ} (c : Fin n → Gt)

/-- Every location of `FT(C)` lies in the slot of its rectangle. -/
theorem ftTime_lt (hG : G.DurationsLE d e) (l : Site n Le Lp Lm fun i => Lg (c i)) :
    G.ftTime d e c l < (d + e) * ((rect c l : ℕ) + 1) := by
  obtain ⟨hp, hg, he, hm⟩ := hG
  rcases l with ⟨k, a⟩ | a | ⟨i, a⟩ | a
  · have := he a
    simp only [ftTime, rect, Fin.val_castSucc]
    nlinarith
  · have := hp a
    simp only [ftTime, rect, Fin.val_zero]
    omega
  · have := hg (c i) a
    simp only [ftTime, rect, Fin.val_castSucc, Fin.val_succ]
    nlinarith
  · have := hm a
    simp only [ftTime, rect, Fin.val_last]
    nlinarith

variable [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg g)]

/-- **The depth of `FT(C)`**: at most `(d + e) * (n + 2)`. -/
theorem depth_ftLayout_le (hG : G.DurationsLE d e) :
    (G.ftLayout d e c).depth ≤ (d + e) * (n + 2) :=
  (G.ftLayout d e c).depth_le_iff.mpr fun l =>
    (G.ftTime_lt c hG l).trans_le (Nat.mul_le_mul_left _ (rect c l).isLt)

/-- **The depth overhead of `FT(C)`** (Definition 10.6): at most the length `d + e` of a slot
holding a gadget and an EC step. -/
theorem depthOverhead_le (hG : G.DurationsLE d e) :
    depthOverhead (G.ftLayout d e c) (logLayout n) ≤ (d + e : ℕ) := by
  rw [depthOverhead, logLayout_depth, div_le_iff₀ (by positivity)]
  exact_mod_cast G.depth_ftLayout_le c hG

variable [Fintype Q] [DecidableEq Q]

/-- **`FT(C)` simulates `C` in space and time** (Definition 10.6): every location of `FT(C)`
belongs to its rectangle, every physical qubit to the one logical qubit, and the rectangle of the
location `j` of `C` ends before `(d + e) * (j + 1)`. So the qubit expansion is `|Q|` and the time
dilation `d + e`. -/
def ftSim (hG : G.DurationsLE d e) : Sim (G.ftLayout d e c) (logLayout n) (Fintype.card Q) (d + e)
    where
  owner := rect c
  qOwner _ := ()
  qubits_owner _ _ _ := mem_singleton_self ()
  card_fiber_le _ := (card_le_univ _).trans_eq rfl
  time_lt l := G.ftTime_lt c hG l

/-- **The qubits of `FT(C)`**: at most the size of the register. -/
theorem qubitCount_ftLayout_le (hG : G.DurationsLE d e) :
    (G.ftLayout d e c).qubitCount ≤ Fintype.card Q :=
  (G.ftSim c hG).qubitCount_le.trans_eq (by rw [logLayout_qubitCount, mul_one])

/-- **The qubit overhead of `FT(C)`** (Definition 10.6): at most the size of the register of one
code block and its ancillas. -/
theorem qubitOverhead_le (hG : G.DurationsLE d e) :
    qubitOverhead (G.ftLayout d e c) (logLayout n) ≤ Fintype.card Q :=
  (G.ftSim c hG).qubitOverhead_le (by rw [logLayout_qubitCount]; exact one_pos)

end GadgetLayout

namespace LocatedProtocol

variable {ι : Type} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ}
  {Gt Le Lp Lm : Type} {Lg : Gt → Type} [Fintype Le] [Fintype Lp] [Fintype Lm]
  [∀ g, Fintype (Lg g)]

/-- **The circuit size overhead of `FT(C)`** for a located one-block protocol (Definition 10.6):
at most the size `A` of the largest rectangle. -/
theorem sizeOverhead_le (_P : LocatedProtocol ι V t Gt Le Lp Lm Lg) {n : ℕ} (c : Fin n → Gt)
    {A : ℕ} (hA : RectSizeLE Le Lp Lm Lg A) :
    sizeOverhead (Sites Le Lp Lm Lg c) (Fin (n + 2)) ≤ A :=
  CircuitLayout.sizeOverhead_le (by rw [Fintype.card_fin, mul_comm]; exact card_site_le_rect hA c)
    (by rw [Fintype.card_fin]; omega)

omit [Fintype ι] in
/-- The rectangle bound implies the exRec bound with `A + card Le` (an exRec is a rectangle with
its leading EC), so `RectSizeLE` is the sharper hypothesis. -/
theorem exRecSizeLE_of_rectSizeLE {A : ℕ} (hA : RectSizeLE Le Lp Lm Lg A) :
    ExRecSizeLE Le Lp Lm Lg (A + Fintype.card Le) := by
  obtain ⟨hp, hg, hm⟩ := hA
  exact ⟨by omega, fun g => by have := hg g; omega, by omega⟩

end LocatedProtocol

end PauliFrame
