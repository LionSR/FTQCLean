/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertChannelCircuit

/-!
# Locations ideal up to coherent sums over their labels (Section 15.3.1)

Gottesman, Section 15.3.1, p. 287: phase errors on classical data do not matter, so a classical
code suffices for the classical part of a measurement-free protocol. A repetition code does not
correct phase errors: one fault in a gadget acting on an encoded bit leaves an operator diagonal
in the encoded bit, correlated with the environment. A location simulated by a good rectangle
is therefore not an ideal location in the sense of `HilbertStrip.KFam.IdealOn`.

Here the ideal channel of a location acting on classical data carries a label for every value of
the data it reads (its Kraus operators are `U P_s`, `P_s` the projector on the value `s`), and a
location of a realization is **coherently ideal** when each of its Kraus operators is a sum over
the labels `∑ₐ G a ⊗ A a` of the ideal Kraus operators times operators on the environment. For a
unitary gate this is `gate ⊗ A`; for a gate reading bits it allows every operator diagonal in
these bits (with the environment) before the gate, and never dephases anything.

Such realizations have the ideal outcome distribution when the circuit keeps a *classical
record*: a configuration `cfg x` of every basis state (the values of its bits) which the Kraus
operators of the locations transform injectively, and which distinguishes the outputs of two
labels of a location with orthogonal ranges (`ChCircuit.IsClassical`).

## Main definitions

* `KFam.CohIdealOn G K`, `KFam.SpanLE G G'`.
* `ChCircuit.CohRealization`, `ChCircuit.CohLocalRealization`, `ChCircuit.AnyCohRealization`.
* `ChCircuit.IsClassical C cfg inv`.

## Main statements

* `KFam.IdealOn.cohIdealOn`, `KFam.CohIdealOn.of_spanLE`, `KFam.cohIdealOn_extOne_of_spanLE`.
* `KFam.CohIdealOn.gram` (the environment operators of the labels: normalized, and orthogonal
  for two labels whose Kraus operators do not have orthogonal ranges).
* `KFam.CohIdealOn.idealOn_unitFam`: for a unitary gate the two notions agree.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.2, 10.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace KFam

variable {L R : Type}

/-- **A coherently ideal location of the channel `G` with an environment `R`**: every Kraus
operator of `K` is a sum over the labels of `G` of the Kraus operator of the label times an
operator on the environment. -/
def CohIdealOn (G : KFam L) (K : KFam (L × R)) : Prop :=
  ∀ k, ∃ A : G.idx → Matrix R R ℂ, K.op k = ∑ a, G.op a ⊗ₖ A a

/-- Every Kraus operator of `G` is a combination of Kraus operators of `G'`: `G'` has the finer
labels. -/
def SpanLE (G G' : KFam L) : Prop :=
  ∀ k, G.op k ∈ Submodule.span ℂ (Set.range G'.op)

theorem SpanLE.refl (G : KFam L) : SpanLE G G :=
  fun k => Submodule.subset_span ⟨k, rfl⟩

theorem SpanLE.trans {G G' G'' : KFam L} (h : SpanLE G G') (h' : SpanLE G' G'') :
    SpanLE G G'' := fun k =>
  Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact h' a) (h k)

-- SKEL unit=g15.mw_sound size=S route=A a := if a = lab k then A k else 0; Finset.sum_eq_single
/-- **An ideal location is coherently ideal.** -/
theorem IdealOn.cohIdealOn [Fintype R] [DecidableEq R] {G : KFam L} {K : KFam (L × R)}
    (h : IdealOn G K) : CohIdealOn G K := by
  sorry

-- SKEL unit=g15.mw_sound size=S route=mem_span_range_iff_exists_fun on each G a; reorder the sums
/-- **A coherently ideal location stays coherently ideal for finer labels.** -/
theorem CohIdealOn.of_spanLE {G G' : KFam L} {K : KFam (L × R)} (h : CohIdealOn G K)
    (hG : SpanLE G G') : CohIdealOn G' K := by
  sorry

-- SKEL unit=g15.mw_sound size=S route=coefficients c a of G k in the span; A a := c a • 1
/-- **The channel `G` with the identity on the environment is a coherently ideal location of a
channel with finer labels.** -/
theorem cohIdealOn_extOne_of_spanLE [DecidableEq R] {G G' : KFam L} (hG : SpanLE G G') :
    CohIdealOn G' (extOne (R := R) G) := by
  sorry

-- SKEL unit=g15.mw_sound size=M route=multiply the TP identity by G b† G b ⊗ 1 on both sides
/-- **The environment operators of a coherently ideal trace-preserving location of a projective
instrument**: for every label they form a trace-preserving family, and for two labels whose
Kraus operators do not have orthogonal ranges they are orthogonal. -/
theorem CohIdealOn.gram [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] {G : KFam L}
    {K : KFam (L × R)} (hG : G.IsProj) (hK : K.IsTP) (A : K.idx → G.idx → Matrix R R ℂ)
    (hA : ∀ k, K.op k = ∑ a, G.op a ⊗ₖ A k a) :
    (∀ a, ∑ k, (A k a)ᴴ * A k a = 1) ∧
      ∀ a b, a ≠ b → (G.op a)ᴴ * G.op b ≠ 0 → ∑ k, (A k a)ᴴ * A k b = 0 := by
  sorry

-- SKEL unit=g15.mw_sound size=S route=one label; the TP family from CohIdealOn.gram
/-- **For a unitary gate, coherently ideal trace-preserving locations are ideal locations.** -/
theorem CohIdealOn.idealOn_unitFam [Fintype L] [DecidableEq L] [Nonempty L] [Fintype R]
    [DecidableEq R] {U : Matrix L L ℂ} (hU : Uᴴ * U = 1) {K : KFam (L × R)} (hK : K.IsTP)
    (h : CohIdealOn (unitFam U) K) : IdealOn (unitFam U) K := by
  sorry

end KFam

namespace ChCircuit

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] (C : ChCircuit n L Out)

/-- **A realization of the channel circuit `C` whose locations outside the fault path `F` are
coherently ideal**, with the environment `R`. -/
structure CohRealization (R : Type) [Fintype R] [DecidableEq R] (F : Finset (Fin (n + 2))) where
  /-- The initial state of the environment. -/
  env : Matrix R R ℂ
  env_psd : env.PosSemidef
  env_trace : env.trace = 1
  /-- The map applied at each location. -/
  loc : Fin (n + 2) → KFam (L × R)
  loc_tp : ∀ j, (loc j).IsTP
  /-- Locations outside the fault path are coherently ideal locations of their channels. -/
  loc_ideal : ∀ j ∉ F, KFam.CohIdealOn (C.gate j) (loc j)

namespace CohRealization

variable {C} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}
  (r : C.CohRealization R F)

/-- The same maps as a realization of the shadow circuit with every location faulty. -/
def toShadow : C.shadow.Realization R univ where
  env := r.env
  env_psd := r.env_psd
  env_trace := r.env_trace
  loc := r.loc
  loc_tp := r.loc_tp
  loc_ideal j hj := absurd (mem_univ j) hj

/-- The state after the first `m` locations. -/
def state (m : ℕ) : Matrix (L × R) (L × R) ℂ :=
  r.toShadow.state m

/-- **The outcome distribution of the realization.** -/
def out [DecidableEq Out] (o : Out) : ℝ :=
  C.shadow.readout (r.state (n + 2)) o

theorem isProbDist_out [Fintype Out] [DecidableEq Out] : IsProbDist r.out :=
  r.toShadow.isProbDist_out

end CohRealization

/-- **A realization with ideal locations is a realization with coherently ideal locations.** -/
def Realization.toCoh {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}
    (r : C.Realization R F) : C.CohRealization R F where
  env := r.env
  env_psd := r.env_psd
  env_trace := r.env_trace
  loc := r.loc
  loc_tp := r.loc_tp
  loc_ideal j hj := (r.loc_ideal j hj).cohIdealOn

theorem Realization.toCoh_out [DecidableEq Out] {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin (n + 2))} (r : C.Realization R F) : r.toCoh.out = r.out :=
  rfl

/-- **A classical record of the circuit `C`**: a configuration `cfg x` of every basis state and
sets `inv m` of configurations containing those that occur before the location `m`, such that

* the Kraus operators of the ideal channels are injective on configurations: two transitions
  `x → y`, `x' → y'` of one Kraus operator with `cfg y = cfg y'` have `cfg x = cfg x'`;
* two different labels of a location whose Kraus operators have orthogonal ranges lead from
  configurations of `inv` to different configurations.

For a circuit acting on bits by classical gates, `cfg` is the value of the bits. -/
structure IsClassical {S : Type} (cfg : L → S) (inv : ℕ → S → Prop) : Prop where
  inv_input : ∀ x, C.input x ≠ 0 → inv 0 (cfg x)
  inv_step : ∀ (j : Fin (n + 2)) (a : (C.gate j).idx) (x y : L), inv j (cfg x) →
    (C.gate j).op a y x ≠ 0 → inv (j + 1) (cfg y)
  inj : ∀ (j : Fin (n + 2)) (a : (C.gate j).idx) (x y x' y' : L), (C.gate j).op a y x ≠ 0 →
    (C.gate j).op a y' x' ≠ 0 → cfg y = cfg y' → cfg x = cfg x'
  sep : ∀ (j : Fin (n + 2)) (a b : (C.gate j).idx), a ≠ b →
    ((C.gate j).op a)ᴴ * (C.gate j).op b = 0 → ∀ x y x' y' : L, inv j (cfg x) →
    inv j (cfg x') → (C.gate j).op a y x ≠ 0 → (C.gate j).op b y' x' ≠ 0 → cfg y ≠ cfg y'

section Local

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : ChCircuit n (B → Lb) Out) (blk : Fin (n + 2) → Finset B)

/-- **A realization of `C` with block-local faults and coherently ideal locations**: every
location, faulty or not, acts only on its blocks and their environments. -/
structure CohLocalRealization (Eb : Type) [Fintype Eb] [DecidableEq Eb]
    (F : Finset (Fin (n + 2))) extends C.CohRealization (B → Eb) F where
  /-- Every location acts on its blocks and their environments only. -/
  loc_local : ∀ j k, HilbertMB.IsBlockLocal ((loc j).op k) (blk j)

/-- **A realization of `C` with block-local faults, coherently ideal locations and an
environment of any type.** -/
structure AnyCohRealization (F : Finset (Fin (n + 2))) : Type 1 where
  /-- The environment of a block. -/
  Eb : Type
  [instFintype : Fintype Eb]
  [instDecEq : DecidableEq Eb]
  /-- The realization. -/
  real : C.CohLocalRealization blk Eb F

attribute [instance] AnyCohRealization.instFintype AnyCohRealization.instDecEq

variable {C blk}

/-- **A block-local realization with ideal locations is one with coherently ideal locations.** -/
def AnyLocalRealization.toCoh {F : Finset (Fin (n + 2))} (r : C.AnyLocalRealization blk F) :
    C.AnyCohRealization blk F :=
  ⟨r.Eb, { r.real.toRealization.toCoh with loc_local := r.real.loc_local }⟩

end Local

end ChCircuit

end HilbertStrip
