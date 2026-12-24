/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.FrameRefinement
import FTQCLean.FT.PermutationGadgets

/-!
# Local fault-tolerant architectures: nearest-neighbour conversion as a location refinement

Gottesman's Sections 15.2.1–15.2.3 convert a fault-tolerant protocol with arbitrary two-qubit
gates into one with nearest-neighbour gates only: SWAP gates bring the two qubits of a gate
together, the gate is done, and SWAP gates take the qubit back. A plain SWAP between two data
qubits of a block is not fault-tolerant (a fault damages both), so the SWAP gates must each touch
at most one data qubit: the *safe SWAP* through ancillas (Figures 11.2, 15.1), and the line of
ancillas "used only for level-1 SWAP gates" of the one-dimensional architecture (Figure 15.3).
This needs triangles of neighbours or extra ancillas: two parallel lines offset by half a site
in one dimension, or a square lattice with an extra ancilla in two dimensions (Figure 15.1b).

This file constructs this conversion in the frame model of
`FTQCLean.FT.Assumptions.FrameRefinement` and proves that it is a `LocationRefinement`, so that
the threshold theorems of `FTQCLean.FT.Assumptions.Architecture` (`toleratesRate_of_refine_of_lt`,
`accuracy_of_refinement`) hold *without* the refinement as a hypothesis.

**Routed blocks.** For a route `r` of SWAP gates moving the content of the wires along a
permutation `π`, a gate `L` on data qubits becomes the block `routed home r L`: the SWAPs of
`r`, the gate `L` conjugated by `π` (acting where `π` has moved its qubits), and the SWAPs of `r`
in reverse order. If `r` touches no home wire of a data qubit outside the support of `L`
(`absorbs_routed`), the block implements `L` and every fault in it ends, on the data, inside the
support of `L`: a faulty SWAP damages a data qubit of `L` and an ancilla, ancilla errors are only
moved around by the ideal SWAPs and never return to the data, and the data errors are those of a
fault of `L`. A SWAP of two data qubits of `L` would also be allowed; a SWAP with a data qubit
outside `L` is what the condition excludes (this is why the plain SWAP-chain conversion of
Proposition 15.3 is not fault-tolerant).

**Layouts.** A `Layout` places the data qubits on physical wires and gives, for every pair of
data qubits, a route of nearest-neighbour SWAPs that avoids the other data qubits and ends next to
the partner. Two layouts are constructed:

* `Layout.strip` (one dimension, Figure 15.3): two lines offset by half a site, numbered
  alternately (`Geometry.StripAdj`); data qubit `d` sits at `2 d` on the bottom line, the top line
  `2 d + 1` holds ancillas used only for SWAPs. To bring `b` next to `a`, `b` steps up to the top
  line and moves along it to `2 a + 1`, a neighbour of `2 a`: `1 + |a - b|` SWAPs.
* `Layout.grid` (two dimensions, Figure 15.2): a square lattice (`Geometry.GridAdj`) with data
  qubit `(x, y)` at `(2 x, 2 y)`, all other sites ancillas. To bring `b` next to `a`, `b` moves
  along an odd row and an odd column to `(2 x_a + 1, 2 y_a)`: at most
  `2 |x_a - x_b| + 2 |y_a - y_b| + 3` SWAPs.

The number of locations of the block of a gate is `2 * (route length) + 1`. For gadgets whose
gates act within a local block of qubits at distance at most `R` (Section 15.2.2: a constant `N`
qubits per pair of adjacent logical qubits, at distance `N` in one dimension and `~√N` in two),
this is at most `A = 2 R + 3` on the strip and `A = 8 R + 7` on the grid, independent of the
size of the circuit, and the thresholds become `p_th / A ^ 2` for concatenated towers whose every
level is converted (`Layout.toleratesRate_localTower`) and `p_th / A` for a converted physical
level (`Layout.accuracy_localize`), as in Section 15.2.3.

**Figure 15.1b.** On a square lattice two adjacent data qubits `i`, `j` and the ancillas `A`, `B`
above them are exchanged by the four SWAPs `(i, A)`, `(i, j)`, `(A, B)`, `(B, j)`: each touches
exactly one data qubit, the data are swapped and so are the ancillas, a single fault damages at
most one data qubit, and the four SWAPs form a valid block for a SWAP location of the data
(`SquareSafeSwap`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.2.1 (eq. (15.4), Figures 11.2 and 15.1), Section 15.2.2 (Figures 15.2, 15.3),
Section 15.2.3.

## Main definitions

* `LocalFrame.reindex`, `LocalFrame.Op.swapOp`, `LocalFrame.Op.conj`, `LocalFrame.Op.ext`,
  `LocalFrame.readout`: moving frames, SWAP locations, transported locations, data read-out.
* `LocalFrame.routed`: the block of a routed gate.
* `LocalFrame.Gate2`, `LocalFrame.Layout`, `LocalFrame.Layout.localize`,
  `LocalFrame.Layout.source`: gates on at most two data qubits, layouts, and the conversion.
* `LocalFrame.Layout.strip`, `LocalFrame.Layout.grid`: the one- and two-dimensional layouts.
* `LocalFrame.Layout.localTower`: a tower whose every level is the conversion of a simulation.

## Main statements

* `LocalFrame.prop_routed`, `LocalFrame.absorbs_routed`: routed blocks implement their gate and
  absorb their faults; `LocalFrame.not_absorbs_plainSwap`: a SWAP chain through another data
  qubit does not.
* `LocalFrame.Layout.refinement`, `LocalFrame.Layout.card_fiber_refinement`,
  `LocalFrame.Layout.isNN_localize`: the conversion is a location refinement with blocks of
  `2 * (route length) + 1` locations, made of nearest-neighbour locations.
* `LocalFrame.Layout.strip_length_route`, `LocalFrame.Layout.grid_length_route_le`: route
  lengths.
* `LocalFrame.Layout.toleratesRate_localTower`, `LocalFrame.Layout.accuracy_localize`: local
  thresholds `p_th / A ^ 2` and `p_th / A`; `LocalFrame.Layout.strip_toleratesRate_localTower`,
  `LocalFrame.Layout.grid_toleratesRate_localTower`: with `A = 2 R + 3` and `A = 8 R + 7`.
* `LocalFrame.SquareSafeSwap.netPerm_swaps`, `LocalFrame.SquareSafeSwap.gridAdj_of_mem`,
  `LocalFrame.SquareSafeSwap.faultTolerant`, `LocalFrame.SquareSafeSwap.absorbs`,
  `LocalFrame.SquareSafeSwap.readout_prop`: Figure 15.1b.
-/

open Finset SwapCircuit

namespace LocalFrame

variable {P G : Type*} [AddCommGroup G]

/-! ### Moving frames -/

/-- Move the content of every wire `p` to the wire `σ p`. -/
def reindex (σ : Equiv.Perm P) : (P → G) →+ (P → G) where
  toFun F := F ∘ σ.symm
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem reindex_apply (σ : Equiv.Perm P) (F : P → G) (p : P) : reindex σ F p = F (σ.symm p) :=
  rfl

theorem reindex_mul (σ τ : Equiv.Perm P) :
    (reindex (σ * τ) : (P → G) →+ (P → G)) = (reindex σ).comp (reindex τ) := by
  refine AddMonoidHom.ext fun F => funext fun p => ?_
  simp [Equiv.Perm.mul_def]

theorem reindex_one : (reindex (1 : Equiv.Perm P) : (P → G) →+ (P → G)) = AddMonoidHom.id _ :=
  rfl

theorem reindex_symm_reindex (σ : Equiv.Perm P) (F : P → G) : reindex σ.symm (reindex σ F) = F :=
  funext fun p => by simp

theorem reindex_reindex_symm (σ : Equiv.Perm P) (F : P → G) : reindex σ (reindex σ.symm F) = F :=
  funext fun p => by simp

/-! ### Data on physical wires -/

variable {D : Type*}

/-- Read the frame of the data qubits, placed on the wires `home d`, out of a physical frame. -/
def readout (home : D ↪ P) : (P → G) →+ (D → G) where
  toFun F := F ∘ home
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem readout_apply (home : D ↪ P) (F : P → G) (d : D) : readout home F d = F (home d) := rfl

namespace Op

/-- A location `L` of the data, done on the home wires of its qubits. -/
noncomputable def ext (home : D ↪ P) (L : Op D G) : Op P G where
  supp := L.supp.map home
  act :=
    { toFun := fun F => Function.extend home (L.act (F ∘ home)) F
      map_zero' := by
        funext p
        by_cases h : ∃ d, home d = p
        · obtain ⟨d, rfl⟩ := h
          rw [home.injective.extend_apply]
          exact congrFun (map_zero L.act) d
        · rw [Function.extend_apply' _ _ _ h]
      map_add' := by
        intro F F'
        funext p
        by_cases h : ∃ d, home d = p
        · obtain ⟨d, rfl⟩ := h
          simp only [Pi.add_apply, home.injective.extend_apply]
          exact congrFun (map_add L.act (F ∘ home) (F' ∘ home)) d
        · simp only [Pi.add_apply, Function.extend_apply' _ _ _ h] }
  act_of_notMem F q hq := by
    change Function.extend home (L.act (F ∘ home)) F q = F q
    by_cases h : ∃ d, home d = q
    · obtain ⟨d, rfl⟩ := h
      rw [home.injective.extend_apply, L.act_of_notMem _ _ fun hd => hq (mem_map_of_mem _ hd)]
      rfl
    · exact Function.extend_apply' _ _ _ h
  act_eq_zero F h q hq := by
    obtain ⟨d, hd, rfl⟩ := mem_map.mp hq
    change Function.extend home (L.act (F ∘ home)) F (home d) = 0
    rw [home.injective.extend_apply]
    exact L.act_eq_zero _ (fun x hx => h _ (mem_map_of_mem _ hx)) d hd

theorem ext_act_home (home : D ↪ P) (L : Op D G) (F : P → G) (d : D) :
    (ext home L).act F (home d) = L.act (F ∘ home) d :=
  home.injective.extend_apply _ _ _

end Op

theorem readout_comp_ext (home : D ↪ P) (L : Op D G) :
    (readout home).comp (Op.ext home L).act = L.act.comp (readout home) :=
  AddMonoidHom.ext fun F => funext fun d => Op.ext_act_home home L F d

variable [DecidableEq P]

namespace Op

/-- The SWAP location of the wires `a` and `b`: it exchanges their frames. -/
def swapOp (a b : P) : Op P G where
  supp := {a, b}
  act := reindex (Equiv.swap a b)
  act_of_notMem F q hq := by
    simp only [mem_insert, mem_singleton, not_or] at hq
    simp [Equiv.swap_apply_of_ne_of_ne hq.1 hq.2]
  act_eq_zero F h q hq := by
    simp only [mem_insert, mem_singleton] at hq
    simp only [reindex_apply, Equiv.symm_swap]
    rcases hq with rfl | rfl
    · rw [Equiv.swap_apply_left]; exact h _ (by simp)
    · rw [Equiv.swap_apply_right]; exact h _ (by simp)

/-- The location `o` transported along the permutation `σ` of the wires: it acts on `σ` of the
support of `o` as `o` acts on its support. -/
def conj (σ : Equiv.Perm P) (o : Op P G) : Op P G where
  supp := o.supp.map σ.toEmbedding
  act := (reindex σ).comp (o.act.comp (reindex σ.symm))
  act_of_notMem F q hq := by
    have hq' : σ.symm q ∉ o.supp := fun h =>
      hq (mem_map.mpr ⟨_, h, by simp⟩)
    simp only [AddMonoidHom.comp_apply, reindex_apply]
    rw [o.act_of_notMem _ _ hq']
    simp
  act_eq_zero F h q hq := by
    obtain ⟨q', hq', rfl⟩ := mem_map.mp hq
    simp only [AddMonoidHom.comp_apply, reindex_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply]
    refine o.act_eq_zero _ (fun x hx => ?_) q' hq'
    simpa using h (σ x) (mem_map.mpr ⟨x, hx, rfl⟩)

end Op

/-! ### Routed blocks -/

/-- The SWAP locations of a route. -/
def swaps (r : List (P × P)) : List (Op P G) :=
  r.map fun x => Op.swapOp x.1 x.2

theorem prop_swaps (r : List (P × P)) :
    Op.prop (swaps r : List (Op P G)) = reindex (netPerm r) := by
  induction r with
  | nil => rfl
  | cons g r ih =>
    rw [swaps, List.map_cons, Op.prop_cons, ← swaps, ih, netPerm, reindex_mul]
    rfl

theorem netPerm_append (r r' : List (P × P)) : netPerm (r ++ r') = netPerm r' * netPerm r := by
  induction r with
  | nil => simp [netPerm]
  | cons g r ih => rw [List.cons_append, netPerm, ih, netPerm, mul_assoc]

theorem netPerm_reverse (r : List (P × P)) : netPerm r.reverse = (netPerm r)⁻¹ := by
  induction r with
  | nil => rfl
  | cons g r ih =>
    rw [List.reverse_cons, netPerm_append, ih, netPerm, netPerm, netPerm, one_mul, mul_inv_rev,
      Equiv.swap_inv]

/-- **The block of a routed gate**: the SWAPs of the route `r`, the gate `L` where the route has
moved its qubits, and the SWAPs of the route in reverse order. -/
noncomputable def routed (home : D ↪ P) (r : List (P × P)) (L : Op D G) : List (Op P G) :=
  swaps r ++ Op.conj (netPerm r) (Op.ext home L) :: swaps r.reverse

theorem length_routed (home : D ↪ P) (r : List (P × P)) (L : Op D G) :
    (routed home r L).length = 2 * r.length + 1 := by
  simp [routed, swaps]
  omega

/-- A routed block performs the gate on the home wires of its qubits. -/
theorem prop_routed (home : D ↪ P) (r : List (P × P)) (L : Op D G) :
    Op.prop (routed home r L) = (Op.ext home L).act := by
  refine AddMonoidHom.ext fun F => ?_
  rw [routed, Op.prop_append, Op.prop_cons, prop_swaps, prop_swaps, netPerm_reverse,
    Equiv.Perm.inv_def]
  simp only [AddMonoidHom.comp_apply, Op.conj, reindex_symm_reindex]

/-- **A routed block implements its gate** on the data. -/
theorem readout_prop_routed (home : D ↪ P) (r : List (P × P)) (L : Op D G) :
    (readout home).comp (Op.prop (routed home r L)) = L.act.comp (readout home) := by
  rw [prop_routed, readout_comp_ext]

/-- The wires touched by a route. -/
def touched (r : List (P × P)) : Set P :=
  {p | ∃ x ∈ r, p = x.1 ∨ p = x.2}

theorem netPerm_apply_of_notMem {r r' : List (P × P)} (h : ∀ x ∈ r', x ∈ r) {p : P}
    (hp : p ∉ touched r) : netPerm r' p = p := by
  induction r' with
  | nil => rfl
  | cons g r' ih =>
    have hg := h g List.mem_cons_self
    have h1 : p ≠ g.1 := fun e => hp ⟨g, hg, Or.inl e⟩
    have h2 : p ≠ g.2 := fun e => hp ⟨g, hg, Or.inr e⟩
    rw [netPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem suppIn_reindex_netPerm {r r' : List (P × P)} (h : ∀ x ∈ r', x ∈ r) {F : P → G}
    (hF : SuppIn F (touched r)) : SuppIn (reindex (netPerm r') F) (touched r) := fun p hp => by
  rw [reindex_apply]
  have : (netPerm r').symm p = p := by
    rw [Equiv.symm_apply_eq]
    exact (netPerm_apply_of_notMem h hp).symm
  rw [this]
  exact hF p hp

theorem suppIn_reindex_netPerm_symm {r r' : List (P × P)} (h : ∀ x ∈ r', x ∈ r) {F : P → G}
    (hF : SuppIn F (touched r)) : SuppIn (reindex (netPerm r').symm F) (touched r) :=
  fun p hp => by
    rw [reindex_apply, Equiv.symm_symm, netPerm_apply_of_notMem h hp]
    exact hF p hp

/-- A list of SWAPs from the route `r` absorbs its faults through any read-out `W` that maps
frames supported on the wires touched by `r` to frames supported in `s`. -/
theorem absorbs_swaps {r : List (P × P)} {s : Set D} (W : (P → G) →+ (D → G))
    (hW : ∀ F, SuppIn F (touched r) → SuppIn (W F) s) :
    ∀ r' : List (P × P), (∀ x ∈ r', x ∈ r) → Absorbs W s (swaps r')
  | [], _ => trivial
  | g :: r', h => by
    refine ⟨fun e he => ?_, absorbs_swaps W hW r' fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    change SuppIn (W (Op.prop (swaps r') e)) s
    rw [prop_swaps]
    refine hW _ (suppIn_reindex_netPerm (fun x hx => h x (List.mem_cons_of_mem _ hx))
      fun p hp => he p fun hp' => hp ?_)
    have hg := h g List.mem_cons_self
    simp only [Op.swapOp, coe_insert, coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp'
    exact ⟨g, hg, hp'⟩

/-- **A routed block absorbs its faults** into the support of its gate, provided its route
touches no home wire of a data qubit outside that support: every fault in the block, propagated
to the end of the block, has a data part supported on the qubits of the gate. -/
theorem absorbs_routed (home : D ↪ P) (r : List (P × P)) (L : Op D G)
    (hr : ∀ x ∈ r, ∀ d, (home d = x.1 ∨ home d = x.2) → d ∈ L.supp) :
    Absorbs (readout home) (L.supp : Set D) (routed home r L) := by
  have hro : ∀ F : P → G, SuppIn F (touched r) → SuppIn (readout home F) (L.supp : Set D) := by
    intro F hF d hd
    refine hF _ fun ⟨x, hx, hdx⟩ => hd (hr x hx d hdx)
  have hrev : ∀ x ∈ r.reverse, x ∈ r := fun x hx => List.mem_reverse.mp hx
  rw [routed, absorbs_append, absorbs_cons]
  refine ⟨absorbs_swaps _ (fun F hF => ?_) r fun x hx => hx, fun e he => ?_,
    absorbs_swaps _ hro _ hrev⟩
  · rw [Op.prop_cons, prop_swaps, netPerm_reverse, Equiv.Perm.inv_def]
    simp only [AddMonoidHom.comp_apply, Op.conj, reindex_symm_reindex]
    rw [← AddMonoidHom.comp_apply (readout home), readout_comp_ext, AddMonoidHom.comp_apply]
    exact L.suppIn_act subset_rfl (hro _ (suppIn_reindex_netPerm_symm (fun x hx => hx) hF))
  · rw [prop_swaps, netPerm_reverse, Equiv.Perm.inv_def]
    intro d hd
    simp only [readout_apply, reindex_apply, Equiv.symm_symm]
    refine he _ fun h => hd ?_
    simp only [Op.conj, Op.ext, coe_map, Set.mem_image, mem_coe, Equiv.toEmbedding_apply,
      EmbeddingLike.apply_eq_iff_eq] at h
    obtain ⟨_, ⟨d', hd', rfl⟩, h⟩ := h
    rw [home.injective.eq_iff] at h
    exact h ▸ hd'

/-- **Why the SWAPs must avoid the other data qubits.** Converting a SWAP gate between the data
qubits `0` and `2` of a line by first swapping `2` with its neighbour `1` (the SWAP chain of
Proposition 15.3) does not give an absorbing block: a fault in that first SWAP can leave an error
on the data qubit `1`, which the gate does not touch, so the fault cannot be charged to the gate.
This is the failure that the safe SWAP and the SWAP ancillas of Figures 15.1 and 15.3 avoid. -/
theorem not_absorbs_plainSwap :
    ¬Absorbs (readout (Function.Embedding.refl (Fin 3)) : (Fin 3 → ZMod 2) →+ (Fin 3 → ZMod 2))
      ((Op.swapOp 0 2 : Op (Fin 3) (ZMod 2)).supp : Set (Fin 3))
      (routed (Function.Embedding.refl (Fin 3)) [(2, 1)] (Op.swapOp 0 2)) := by
  intro h
  have hsupp : SuppIn (Pi.single 2 1 : Fin 3 → ZMod 2)
      ((Op.swapOp (2 : Fin 3) 1 : Op (Fin 3) (ZMod 2)).supp : Set (Fin 3)) := by
    intro q hq
    simp only [Op.swapOp, coe_insert, coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hq
    simp [hq.1]
  have h1 := h.1 (Pi.single 2 1) hsupp 1 (by decide)
  change (Op.conj (netPerm [(2, 1)]) (Op.ext (Function.Embedding.refl (Fin 3))
    (Op.swapOp 0 2))).act (Pi.single 2 1) ((Equiv.swap (2 : Fin 3) 1).symm 1) = 0 at h1
  have hσ : netPerm [((2 : Fin 3), (1 : Fin 3))] = Equiv.swap 2 1 := by decide
  simp only [Op.conj, hσ, AddMonoidHom.comp_apply, reindex_apply, Equiv.symm_swap,
    Equiv.swap_apply_self] at h1
  have hext := Op.ext_act_home (Function.Embedding.refl (Fin 3))
    (Op.swapOp 0 2 : Op (Fin 3) (ZMod 2)) (reindex (Equiv.swap (2 : Fin 3) 1) (Pi.single 2 1)) 1
  simp only [Function.Embedding.refl_apply] at hext
  rw [hext] at h1
  simp only [Op.swapOp, reindex_apply, Equiv.symm_swap, Function.comp_apply,
    Function.Embedding.refl_apply] at h1
  revert h1
  decide

/-! ### Gates on at most two data qubits, and layouts -/

/-- A location of the data acting on the qubits `a` and `b`; a single-qubit location (a
preparation, a single-qubit gate, a wait, a measurement) when `a = b`. -/
structure Gate2 (D G : Type*) [AddCommGroup G] [DecidableEq D] where
  /-- The first qubit. -/
  a : D
  /-- The second qubit. -/
  b : D
  /-- The location. -/
  op : Op D G
  /-- The location acts on `a` and `b`. -/
  supp_eq : op.supp = {a, b}

/-- The location `o` acts on nearest neighbours: any two distinct wires of its support are
adjacent. -/
def IsNN (adj : P → P → Prop) (o : Op P G) : Prop :=
  ∀ x ∈ o.supp, ∀ y ∈ o.supp, x ≠ y → adj x y

/-- A *layout*: the data qubits `D` sit on the physical wires `P` (at `home d`), the wires have a
symmetric nearest-neighbour relation `adj`, and for every pair of data qubits `a`, `b` there is
a route of nearest-neighbour SWAPs that touches no home wire of a data qubit other than `a` and
`b`, does not move `a`, and moves `b` next to `a`. -/
structure Layout (D P : Type*) [DecidableEq P] where
  /-- The wire of a data qubit. -/
  home : D ↪ P
  /-- Nearest neighbours. -/
  adj : P → P → Prop
  adj_symm : ∀ x y, adj x y → adj y x
  /-- The route bringing `b` next to `a`. -/
  route : D → D → List (P × P)
  adj_of_mem_route : ∀ a b, ∀ x ∈ route a b, adj x.1 x.2
  eq_of_home_mem_route :
    ∀ a b, ∀ x ∈ route a b, ∀ d, (home d = x.1 ∨ home d = x.2) → d = a ∨ d = b
  netPerm_route_home : ∀ a b, a ≠ b → netPerm (route a b) (home a) = home a
  adj_route : ∀ a b, a ≠ b → adj (home a) (netPerm (route a b) (home b))

namespace Layout

variable [DecidableEq D] (Λ : Layout D P)

/-- The block replacing a gate: the gate routed along the route of its qubits. -/
noncomputable def block (g : Gate2 D G) : List (Op P G) :=
  routed Λ.home (Λ.route g.a g.b) g.op

theorem length_block (g : Gate2 D G) :
    (Λ.block g).length = 2 * (Λ.route g.a g.b).length + 1 :=
  length_routed _ _ _

theorem absorbs_block (g : Gate2 D G) :
    Absorbs (readout Λ.home) (g.op.supp : Set D) (Λ.block g) :=
  absorbs_routed _ _ _ fun x hx d hd => by
    rw [g.supp_eq]
    rcases Λ.eq_of_home_mem_route g.a g.b x hx d hd with rfl | rfl <;> simp

/-- Every location of the block of a gate acts on nearest neighbours. -/
theorem isNN_of_mem_block (g : Gate2 D G) {o : Op P G} (ho : o ∈ Λ.block g) : IsNN Λ.adj o := by
  have hswap : ∀ x ∈ Λ.route g.a g.b, IsNN Λ.adj (Op.swapOp x.1 x.2 : Op P G) := by
    intro x hx u hu v hv huv
    simp only [Op.swapOp, mem_insert, mem_singleton] at hu hv
    have h := Λ.adj_of_mem_route g.a g.b x hx
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact h
    · exact Λ.adj_symm _ _ h
    · exact absurd rfl huv
  simp only [block, routed, swaps, List.mem_append, List.mem_map, List.mem_cons,
    List.mem_reverse] at ho
  rcases ho with ⟨x, hx, rfl⟩ | rfl | ⟨x, hx, rfl⟩
  · exact hswap x hx
  · intro u hu v hv huv
    simp only [Op.conj, Op.ext, g.supp_eq, map_insert, map_singleton, mem_insert,
      mem_singleton, Equiv.toEmbedding_apply] at hu hv
    by_cases hab : g.a = g.b
    · rw [hab] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact absurd rfl huv
    · have h := Λ.adj_route g.a g.b hab
      rw [Λ.netPerm_route_home g.a g.b hab] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact h
      · exact Λ.adj_symm _ _ h
      · exact absurd rfl huv
  · exact hswap x hx

variable {Out : Type*} {m : ℕ}

/-- The circuit of the gates `S` on the data, with outcome `obs`. -/
def source (S : Fin m → Gate2 D G) (obs : (D → G) → Out) : Circuit (Fin m) D G Out :=
  Circuit.ofFn (fun k => (S k).op) obs

/-- **The nearest-neighbour conversion** of the circuit of the gates `S`: every gate is replaced
by its routed block on the layout. -/
noncomputable def localize (S : Fin m → Gate2 D G) (obs : (D → G) → Out) :
    Circuit (Σ k : Fin m, Fin (Λ.block (S k)).length) P G Out :=
  Circuit.ofBlocks (fun k => Λ.block (S k)) (obs ∘ readout Λ.home)

/-- **Every location of the converted circuit acts on nearest neighbours.** -/
theorem isNN_localize (S : Fin m → Gate2 D G) (obs : (D → G) → Out)
    (x : Σ k : Fin m, Fin (Λ.block (S k)).length) : IsNN Λ.adj ((Λ.localize S obs).op x) :=
  Λ.isNN_of_mem_block (S x.1) (List.get_mem _ _)

/-- The converted circuit implements the same ideal frame action on the data. -/
theorem ideal_localize (S : Fin m → Gate2 D G) (obs : (D → G) → Out) :
    (readout Λ.home).comp (Λ.localize S obs).ideal = (source S obs).ideal.comp (readout Λ.home) :=
  ideal_ofBlocks _ _ _ obs fun _ => readout_prop_routed _ _ _

variable [Fintype Out] [DecidableEq Out]

/-- **The nearest-neighbour conversion is a location refinement** (Gottesman, Sections 15.2.1 and
15.2.2), with the locations of the block of a gate attributed to the gate: its field `sim` is
proved, not assumed. -/
noncomputable def refinement (S : Fin m → Gate2 D G) (obs : (D → G) → Out) :
    LocationRefinement (Λ.localize S obs).toNoisy (source S obs).toNoisy :=
  LocalFrame.refinement (fun k => (S k).op) (fun k => Λ.block (S k)) (readout Λ.home) obs
    (fun _ => readout_prop_routed _ _ _) fun k => Λ.absorbs_block (S k)

/-- The number of locations attributed to a gate is the size of its block. -/
theorem card_fiber_refinement (S : Fin m → Gate2 D G) (obs : (D → G) → Out) (k : Fin m) :
    #((Λ.refinement S obs).fiber k) = 2 * (Λ.route (S k).a (S k).b).length + 1 := by
  exact (LocalFrame.card_fiber_refinement _ _ _ obs _ _ k).trans (Λ.length_block (S k))

/-- **One level of the conversion**: noise of rate `q` on the converted circuit is simulated by
noise of rate `A * q` on the original circuit, where `A` bounds the sizes of the blocks. -/
theorem levelReduces (S : Fin m → Gate2 D G) (obs : (D → G) → Out) {A : ℕ}
    (hA : ∀ k, 2 * (Λ.route (S k).a (S k).b).length + 1 ≤ A) {I : Type*} [Fintype I] {q : ℝ}
    (hq : 0 ≤ q) : LevelReduces I (Λ.localize S obs).toNoisy (source S obs).toNoisy q (A * q) :=
  (Λ.refinement S obs).levelReduces (fun k => (Λ.card_fiber_refinement S obs k).trans_le (hA k))
    hq

/-- **Threshold `p_th / A` for converted physical circuits** (Gottesman, Section 15.2.3): if a
tower of circuits of gates on the data tolerates the rate `A * p`, where `A` bounds the sizes of
the blocks of the conversion, then the converted circuits, with nearest-neighbour gates only,
reach every accuracy at the rate `p`. -/
theorem accuracy_localize {m : ℕ → ℕ} (S : ∀ l, Fin (m l) → Gate2 D G)
    (obs : ℕ → (D → G) → Out) {A : ℕ}
    (hA : ∀ l k, 2 * (Λ.route (S l k).a (S l k).b).length + 1 ≤ A) {I : Type*} [Fintype I]
    {p : ℝ} (hp : 0 ≤ p)
    (htol : ToleratesRate I (fun l => (source (S l) (obs l)).toNoisy) (A * p)) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (Λ.localize (S l) (obs l)).toNoisy I,
      (∀ x, ν.rate x ≤ p) → statDist ν.out (source (S 0) (obs 0)).toNoisy.ideal ≤ ε :=
  accuracy_of_refinement (fun l => (source (S l) (obs l)).toNoisy)
    (fun l => (Λ.localize (S l) (obs l)).toNoisy) (fun l => Λ.refinement (S l) (obs l))
    (fun l k => (Λ.card_fiber_refinement (S l) (obs l) k).trans_le (hA l k)) hp htol

end Layout

/-! ### Towers whose every level is converted -/

namespace Layout

section Tower

variable {D P G Out : Type} [AddCommGroup G] [DecidableEq D] [DecidableEq P] [Fintype Out]
  [DecidableEq Out] (Λ : Layout D P) (Loc₀ : Type) {m : ℕ → ℕ} (S : ∀ k, Fin (m k) → Gate2 D G)

/-- The locations of the levels of a local tower: those of the circuit `M₀` to be computed at
level `0`, and those of the conversion of the gates `S k` at level `k + 1`. -/
def towerLoc : ℕ → Type
  | 0 => Loc₀
  | k + 1 => Σ i : Fin (m k), Fin (Λ.block (S k i)).length

noncomputable instance towerLoc.instFintype [Fintype Loc₀] : ∀ k, Fintype (Λ.towerLoc Loc₀ S k)
  | 0 => ‹Fintype Loc₀›
  | k + 1 => inferInstanceAs (Fintype (Σ i : Fin (m k), Fin (Λ.block (S k i)).length))

noncomputable instance towerLoc.instDecidableEq [DecidableEq Loc₀] :
    ∀ k, DecidableEq (Λ.towerLoc Loc₀ S k)
  | 0 => ‹DecidableEq Loc₀›
  | k + 1 => inferInstanceAs (DecidableEq (Σ i : Fin (m k), Fin (Λ.block (S k i)).length))

/-- **A local tower** (Gottesman, Section 15.2.2, Figures 15.2 and 15.3): the circuit `M₀` to be
computed, and at level `k + 1` the nearest-neighbour conversion of the circuit of the gates
`S k`, a fault-tolerant simulation of the level `k` with gates between arbitrary qubits. -/
noncomputable def localTower (M₀ : NoisyCircuit Loc₀ Out) (obs : ℕ → (D → G) → Out) :
    ∀ k, NoisyCircuit (Λ.towerLoc Loc₀ S k) Out
  | 0 => M₀
  | k + 1 => (Λ.localize (S k) (obs k)).toNoisy

/-- **Threshold of a local tower** (Gottesman, Sections 15.2.2 and 15.2.3). Let every level
`k + 1` of a tower be the nearest-neighbour conversion of a simulation `S k` of the level `k`
(arbitrary two-qubit gates), whose level reduction `R k` has malignant sets of pairs of
locations of extended rectangles of at most `A₀` locations, and let the blocks of the conversion
have at most `A` locations. Then the tower tolerates every rate `p < p_th / A ^ 2`, with
`p_th = 1 / A₀.choose 2` the threshold without the geometric constraint. Unlike
`toleratesRate_of_refine_of_lt`, the location refinements are constructed here. -/
theorem toleratesRate_localTower [Finite Loc₀] [DecidableEq Loc₀] (M₀ : NoisyCircuit Loc₀ Out)
    (obs : ℕ → (D → G) → Out)
    (R : ∀ k, LevelReduction (source (S k) (obs k)).toNoisy (Λ.localTower Loc₀ S M₀ obs k))
    {A₀ A : ℕ} (hA₀2 : 2 ≤ A₀) (hA1 : 1 ≤ A) (E : ∀ k, Λ.towerLoc Loc₀ S k → Finset (Fin (m k)))
    (hE : ∀ k L, (R k).malignant L ⊆ (E k L).powersetCard 2) (hA₀ : ∀ k L, #(E k L) ≤ A₀)
    (hA : ∀ k i, 2 * (Λ.route (S k i).a (S k i).b).length + 1 ≤ A) {I : Type*} [Fintype I]
    {p : ℝ} (hp : 0 ≤ p) (hlt : p < (A₀.choose 2 : ℝ)⁻¹ / (A : ℝ) ^ 2) :
    ToleratesRate I (Λ.localTower Loc₀ S M₀ obs) p :=
  haveI := Fintype.ofFinite Loc₀
  toleratesRate_of_refine_of_lt (Λ.localTower Loc₀ S M₀ obs)
    (fun k => (source (S k) (obs k)).toNoisy) R (fun k => Λ.refinement (S k) (obs k)) hA₀2 hA1 E
    hE hA₀ (fun k L => (Λ.card_fiber_refinement (S k) (obs k) L).trans_le (hA k L)) hp hlt

end Tower

end Layout

/-! ### Walks -/

section Walks

variable {α β : Type*}

/-- The SWAPs moving the content of `p` along the walk visiting `qs` in order. -/
def walkSwaps : α → List α → List (α × α)
  | _, [] => []
  | p, q :: qs => (p, q) :: walkSwaps q qs

/-- The last point of the walk from `p` along `qs`. -/
def walkEnd : α → List α → α
  | p, [] => p
  | _, q :: qs => walkEnd q qs

/-- Consecutive points of the walk from `p` along `qs` are related by `R`. -/
def Walk (R : α → α → Prop) : α → List α → Prop
  | _, [] => True
  | p, q :: qs => R p q ∧ Walk R q qs

theorem length_walkSwaps (p : α) (qs : List α) : (walkSwaps p qs).length = qs.length := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => simp [walkSwaps, ih]

/-- The SWAPs of a walk move the content of its start to its end. -/
theorem netPerm_walkSwaps [DecidableEq α] (p : α) (qs : List α) :
    netPerm (walkSwaps p qs) p = walkEnd p qs := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => rw [walkSwaps, netPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_left, ih]; rfl

/-- The steps of a walk are the pairs of consecutive points. -/
theorem walkSwaps_eq_zip (p : α) (qs : List α) : walkSwaps p qs = (p :: qs).zip qs := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => rw [walkSwaps, ih, List.zip_cons_cons]

/-- The end of a walk is its last point. -/
theorem walkEnd_eq_getLast (p d : α) (qs : List α) :
    walkEnd p qs = (p :: qs).getLast?.getD d := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => rw [walkEnd, ih, List.getLast?_cons_cons]

theorem mem_walkSwaps {p : α} {qs : List α} {x : α × α} (h : x ∈ walkSwaps p qs) :
    (x.1 = p ∨ x.1 ∈ qs) ∧ x.2 ∈ qs := by
  induction qs generalizing p with
  | nil => simp [walkSwaps] at h
  | cons q qs ih =>
    rw [walkSwaps, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨Or.inl rfl, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := ih h
      refine ⟨Or.inr ?_, List.mem_cons_of_mem _ h2⟩
      rcases h1 with h1 | h1
      · exact h1 ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ h1

theorem Walk.rel_of_mem {R : α → α → Prop} {p : α} {qs : List α} (hw : Walk R p qs) {x : α × α}
    (hx : x ∈ walkSwaps p qs) : R x.1 x.2 := by
  induction qs generalizing p with
  | nil => simp [walkSwaps] at hx
  | cons q qs ih =>
    rw [walkSwaps, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hw.1
    · exact ih hw.2 hx

theorem walk_append {R : α → α → Prop} {p : α} {l₁ l₂ : List α} :
    Walk R p (l₁ ++ l₂) ↔ Walk R p l₁ ∧ Walk R (walkEnd p l₁) l₂ := by
  induction l₁ generalizing p with
  | nil => simp [Walk, walkEnd]
  | cons q l₁ ih => simp only [List.cons_append, Walk, walkEnd, ih, and_assoc]

theorem walkEnd_append (p : α) (l₁ l₂ : List α) :
    walkEnd p (l₁ ++ l₂) = walkEnd (walkEnd p l₁) l₂ := by
  induction l₁ generalizing p with
  | nil => rfl
  | cons q l₁ ih => exact ih q

theorem Walk.map {R : α → α → Prop} {R' : β → β → Prop} (f : α → β)
    (hf : ∀ x y, R x y → R' (f x) (f y)) {p : α} {qs : List α} (hw : Walk R p qs) :
    Walk R' (f p) (qs.map f) := by
  induction qs generalizing p with
  | nil => trivial
  | cons q qs ih => exact ⟨hf _ _ hw.1, ih hw.2⟩

theorem walkEnd_map (f : α → β) (p : α) (qs : List α) :
    walkEnd (f p) (qs.map f) = f (walkEnd p qs) := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => exact ih q

end Walks

/-! ### Unit steps on a line -/

/-- The `n` points after `u` going up. -/
def stepsUp : ℕ → ℕ → List ℕ
  | _, 0 => []
  | u, n + 1 => (u + 1) :: stepsUp (u + 1) n

/-- The `n` points after `u` going down. -/
def stepsDown : ℕ → ℕ → List ℕ
  | _, 0 => []
  | u, n + 1 => (u - 1) :: stepsDown (u - 1) n

/-- The points after `u` up to `v`, by unit steps. -/
def steps (u v : ℕ) : List ℕ :=
  if u ≤ v then stepsUp u (v - u) else stepsDown u (u - v)

open Geometry

theorem walk_stepsUp (u n : ℕ) : Walk LineAdj u (stepsUp u n) := by
  induction n generalizing u with
  | zero => trivial
  | succ n ih => exact ⟨Or.inl rfl, ih (u + 1)⟩

theorem walkEnd_stepsUp (u n : ℕ) : walkEnd u (stepsUp u n) = u + n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [stepsUp, walkEnd, ih]; ring

theorem length_stepsUp (u n : ℕ) : (stepsUp u n).length = n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp [stepsUp, ih]

theorem walk_stepsDown (u n : ℕ) (h : n ≤ u) : Walk LineAdj u (stepsDown u n) := by
  induction n generalizing u with
  | zero => trivial
  | succ n ih => exact ⟨Or.inr (by omega), ih (u - 1) (by omega)⟩

theorem walkEnd_stepsDown (u n : ℕ) (h : n ≤ u) : walkEnd u (stepsDown u n) = u - n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [stepsDown, walkEnd, ih (u - 1) (by omega)]; omega

theorem length_stepsDown (u n : ℕ) : (stepsDown u n).length = n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp [stepsDown, ih]

theorem walk_steps (u v : ℕ) : Walk LineAdj u (steps u v) := by
  unfold steps
  split_ifs with h
  · exact walk_stepsUp u _
  · exact walk_stepsDown u _ (by omega)

theorem walkEnd_steps (u v : ℕ) : walkEnd u (steps u v) = v := by
  unfold steps
  split_ifs with h
  · rw [walkEnd_stepsUp]; omega
  · rw [walkEnd_stepsDown u _ (by omega)]; omega

theorem length_steps (u v : ℕ) : (steps u v).length = (v - u) + (u - v) := by
  unfold steps
  split_ifs with h
  · rw [length_stepsUp]; omega
  · rw [length_stepsDown]; omega

theorem stepsUp_eq_range' (u n : ℕ) : stepsUp u n = List.range' (u + 1) n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [stepsUp, ih, List.range'_succ]

theorem stepsDown_eq_range' (u n : ℕ) (h : n ≤ u) :
    stepsDown u n = (List.range' (u - n) n).reverse := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [stepsDown, ih (u - 1) (by omega), List.range'_1_concat, List.reverse_append,
      List.reverse_singleton, List.singleton_append, show u - 1 - n = u - (n + 1) by omega,
      show u - (n + 1) + n = u - 1 by omega]

/-- The points of the unit steps from `u` to `v` lie between them, `u` excluded. -/
theorem mem_steps_iff {u v x : ℕ} : x ∈ steps u v ↔ u < x ∧ x ≤ v ∨ v ≤ x ∧ x < u := by
  unfold steps
  split_ifs with h
  · rw [stepsUp_eq_range', List.mem_range'_1]; omega
  · rw [stepsDown_eq_range' _ _ (by omega), List.mem_reverse, List.mem_range'_1]; omega

/-- Unit steps in one direction visit no point twice, nor their start again. -/
theorem nodup_steps (u v : ℕ) : (u :: steps u v).Nodup := by
  refine List.nodup_cons.2 ⟨fun h => ?_, ?_⟩
  · have := mem_steps_iff.1 h; omega
  · unfold steps
    split_ifs with h
    · rw [stepsUp_eq_range']; exact List.nodup_range'
    · rw [stepsDown_eq_range' _ _ (by omega), List.nodup_reverse]; exact List.nodup_range'

/-! ### The one-dimensional layout on two offset lines (Figure 15.3) -/

namespace Layout

/-- Data qubit `d` on the wire `2 d` of the bottom line. -/
def stripHome : ℕ ↪ ℕ :=
  ⟨fun d => 2 * d, fun a b h => by simp only at h; omega⟩

theorem stripHome_apply (d : ℕ) : stripHome d = 2 * d := rfl

/-- The walk of the qubit `b` to the neighbour `2 a + 1` of `a`: up to the top line, then along
the top line. -/
def stripPath (a b : ℕ) : List ℕ :=
  (2 * b + 1) :: (steps b a).map fun k => 2 * k + 1

/-- The route of the strip layout. -/
def stripRoute (a b : ℕ) : List (ℕ × ℕ) :=
  if a = b then [] else walkSwaps (2 * b) (stripPath a b)

theorem walk_stripPath (a b : ℕ) : Walk StripAdj (2 * b) (stripPath a b) :=
  ⟨Or.inl (Or.inl rfl), (walk_steps b a).map (fun k => 2 * k + 1) fun x y h => by
    unfold LineAdj at h; unfold StripAdj LineAdj; omega⟩

theorem walkEnd_stripPath (a b : ℕ) : walkEnd (2 * b) (stripPath a b) = 2 * a + 1 := by
  rw [stripPath, walkEnd, walkEnd_map (fun k => 2 * k + 1) b, walkEnd_steps]

theorem odd_of_mem_stripPath {a b q : ℕ} (h : q ∈ stripPath a b) : q % 2 = 1 := by
  rw [stripPath, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨k, -, rfl⟩ <;> omega

theorem eq_of_mem_stripRoute {a b : ℕ} {x : ℕ × ℕ} (hx : x ∈ stripRoute a b) {q : ℕ}
    (hq : q = x.1 ∨ q = x.2) : q = 2 * b ∨ q % 2 = 1 := by
  unfold stripRoute at hx
  split_ifs at hx
  · simp at hx
  · obtain ⟨h1, h2⟩ := mem_walkSwaps hx
    rcases hq with rfl | rfl
    · rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (odd_of_mem_stripPath h1)
    · exact Or.inr (odd_of_mem_stripPath h2)

/-- **The one-dimensional layout** (Gottesman, Section 15.2.2, Figure 15.3): two lines offset by
half a site, numbered alternately (`Geometry.StripAdj`), data on the bottom line, SWAP ancillas
on the top line. -/
def strip : Layout ℕ ℕ where
  home := stripHome
  adj := StripAdj
  adj_symm x y h := by unfold StripAdj LineAdj at h ⊢; omega
  route := stripRoute
  adj_of_mem_route a b x hx := by
    unfold stripRoute at hx
    split_ifs at hx
    · simp at hx
    · exact (walk_stripPath a b).rel_of_mem hx
  eq_of_home_mem_route a b x hx d hd := by
    have := eq_of_mem_stripRoute hx hd
    rw [stripHome_apply] at this
    omega
  netPerm_route_home a b hab := by
    refine netPerm_apply_of_notMem (fun x hx => hx) fun ⟨x, hx, hq⟩ => ?_
    have := eq_of_mem_stripRoute hx hq
    rw [stripHome_apply] at this
    omega
  adj_route a b hab := by
    change StripAdj (2 * a) (netPerm (stripRoute a b) (2 * b))
    simp only [stripRoute, hab, ↓reduceIte]
    rw [netPerm_walkSwaps, walkEnd_stripPath]
    exact Or.inl (Or.inl rfl)

/-- A route of the strip layout has `1 + |a - b|` SWAPs (none for a single-qubit location). -/
theorem strip_length_route (a b : ℕ) :
    (strip.route a b).length = if a = b then 0 else 1 + ((a - b) + (b - a)) := by
  change (stripRoute a b).length = _
  unfold stripRoute
  split_ifs
  · rfl
  · rw [length_walkSwaps, stripPath, List.length_cons, List.length_map, length_steps]
    omega

/-- The blocks of the strip layout for gates on qubits at distance at most `R` have at most
`2 R + 3` locations. -/
theorem strip_length_block_le {G : Type*} [AddCommGroup G] (g : Gate2 ℕ G) {R : ℕ}
    (hR : (g.a - g.b) + (g.b - g.a) ≤ R) : (strip.block g).length ≤ 2 * R + 3 := by
  rw [length_block, strip_length_route]
  split_ifs <;> omega

/-! ### The two-dimensional layout on a square lattice (Figure 15.2) -/

/-- Data qubit `(x, y)` on the site `(2 x, 2 y)` of the square lattice. -/
def gridHome : ℕ × ℕ ↪ ℕ × ℕ :=
  ⟨fun d => (2 * d.1, 2 * d.2), fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)⟩

theorem gridHome_apply (d : ℕ × ℕ) : gridHome d = (2 * d.1, 2 * d.2) := rfl

/-- The walk of the qubit `b` to the neighbour `(2 x_a + 1, 2 y_a)` of `a`: up to the odd row
`2 y_b + 1`, along it to the odd column `2 x_a + 1`, then along that column. -/
def gridPath (a b : ℕ × ℕ) : List (ℕ × ℕ) :=
  (2 * b.1, 2 * b.2 + 1) :: ((steps (2 * b.1) (2 * a.1 + 1)).map (fun x => (x, 2 * b.2 + 1)) ++
    (steps (2 * b.2 + 1) (2 * a.2)).map fun y => (2 * a.1 + 1, y))

/-- The route of the grid layout. -/
def gridRoute (a b : ℕ × ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  if a = b then [] else walkSwaps (2 * b.1, 2 * b.2) (gridPath a b)

theorem walk_gridPath (a b : ℕ × ℕ) : Walk GridAdj (2 * b.1, 2 * b.2) (gridPath a b) := by
  refine ⟨Or.inl ⟨rfl, Or.inl rfl⟩, walk_append.mpr ⟨?_, ?_⟩⟩
  · exact (walk_steps _ _).map (fun x => (x, 2 * b.2 + 1)) fun x y h => Or.inr ⟨rfl, h⟩
  · rw [walkEnd_map (fun x => (x, 2 * b.2 + 1)), walkEnd_steps]
    exact (walk_steps _ _).map (fun y => (2 * a.1 + 1, y)) fun x y h => Or.inl ⟨rfl, h⟩

theorem walkEnd_gridPath (a b : ℕ × ℕ) :
    walkEnd (2 * b.1, 2 * b.2) (gridPath a b) = (2 * a.1 + 1, 2 * a.2) := by
  rw [gridPath, walkEnd, walkEnd_append, walkEnd_map (fun x => (x, 2 * b.2 + 1)),
    walkEnd_steps, walkEnd_map (fun y => (2 * a.1 + 1, y)), walkEnd_steps]

/-- **The path visits no site twice.** -/
theorem nodup_gridPath (a b : ℕ × ℕ) : (gridPath a b).Nodup := by
  rw [gridPath, List.nodup_cons, List.nodup_append]
  refine ⟨?_, (nodup_steps _ _).of_cons.map fun _ _ h => (Prod.mk.inj h).1,
    (nodup_steps _ _).of_cons.map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
  · simp only [List.mem_append, List.mem_map, mem_steps_iff, Prod.mk.injEq, not_or, not_exists,
      not_and]
    constructor <;> intros <;> omega
  · intro p hp q hq
    simp only [List.mem_map, mem_steps_iff] at hp hq
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := hq
    intro h
    have := (Prod.mk.inj h).2
    omega

/-- **The sites of the path** lie in the rectangle of the start and the end of the path. -/
theorem mem_gridPath_bounds {a b p : ℕ × ℕ} (h : p ∈ gridPath a b) :
    min (2 * b.1) (2 * a.1 + 1) ≤ p.1 ∧ p.1 ≤ max (2 * b.1) (2 * a.1 + 1) ∧
      min (2 * a.2) (2 * b.2 + 1) ≤ p.2 ∧ p.2 ≤ max (2 * a.2) (2 * b.2 + 1) ∧
        (p.2 = 2 * b.2 + 1 ∨ p.1 = 2 * a.1 + 1) := by
  simp only [gridPath, List.mem_cons, List.mem_append, List.mem_map, mem_steps_iff] at h
  rcases h with rfl | ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-- The number of sites of the path. -/
theorem length_gridPath (a b : ℕ × ℕ) :
    (gridPath a b).length = 1 + ((2 * a.1 + 1 - 2 * b.1) + (2 * b.1 - (2 * a.1 + 1))) +
      ((2 * a.2 - (2 * b.2 + 1)) + (2 * b.2 + 1 - 2 * a.2)) := by
  rw [gridPath, List.length_cons, List.length_append, List.length_map, List.length_map,
    length_steps, length_steps]
  omega

theorem odd_of_mem_gridPath {a b q : ℕ × ℕ} (h : q ∈ gridPath a b) :
    q.1 % 2 = 1 ∨ q.2 % 2 = 1 := by
  have := (mem_gridPath_bounds h).2.2.2.2
  omega

theorem eq_of_mem_gridRoute {a b : ℕ × ℕ} {x : (ℕ × ℕ) × (ℕ × ℕ)} (hx : x ∈ gridRoute a b)
    {q : ℕ × ℕ} (hq : q = x.1 ∨ q = x.2) :
    q = (2 * b.1, 2 * b.2) ∨ q.1 % 2 = 1 ∨ q.2 % 2 = 1 := by
  unfold gridRoute at hx
  split_ifs at hx
  · simp at hx
  · obtain ⟨h1, h2⟩ := mem_walkSwaps hx
    rcases hq with rfl | rfl
    · rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (odd_of_mem_gridPath h1)
    · exact Or.inr (odd_of_mem_gridPath h2)

/-- **The two-dimensional layout** (Gottesman, Section 15.2.2, Figure 15.2): a square lattice
(`Geometry.GridAdj`) with the data on the sites with two even coordinates, and SWAP ancillas on
all other sites. -/
def grid : Layout (ℕ × ℕ) (ℕ × ℕ) where
  home := gridHome
  adj := GridAdj
  adj_symm x y h := by unfold GridAdj at h ⊢; omega
  route := gridRoute
  adj_of_mem_route a b x hx := by
    unfold gridRoute at hx
    split_ifs at hx
    · simp at hx
    · exact (walk_gridPath a b).rel_of_mem hx
  eq_of_home_mem_route a b x hx d hd := by
    have := eq_of_mem_gridRoute hx hd
    simp only [gridHome_apply, Prod.mk.injEq] at this
    right
    exact Prod.ext (by omega) (by omega)
  netPerm_route_home a b hab := by
    refine netPerm_apply_of_notMem (fun x hx => hx) fun ⟨x, hx, hq⟩ => ?_
    have := eq_of_mem_gridRoute hx hq
    simp only [gridHome_apply, Prod.mk.injEq] at this
    exact hab (Prod.ext (by omega) (by omega))
  adj_route a b hab := by
    change GridAdj (2 * a.1, 2 * a.2) (netPerm (gridRoute a b) (2 * b.1, 2 * b.2))
    simp only [gridRoute, hab, ↓reduceIte]
    rw [netPerm_walkSwaps, walkEnd_gridPath]
    exact Or.inr ⟨rfl, Or.inl rfl⟩

/-- A route of the grid layout has at most `2 |x_a - x_b| + 2 |y_a - y_b| + 3` SWAPs. -/
theorem grid_length_route_le (a b : ℕ × ℕ) :
    (grid.route a b).length ≤
      2 * ((a.1 - b.1) + (b.1 - a.1)) + 2 * ((a.2 - b.2) + (b.2 - a.2)) + 3 := by
  change (gridRoute a b).length ≤ _
  unfold gridRoute
  split_ifs
  · exact Nat.zero_le _
  · rw [length_walkSwaps, gridPath, List.length_cons, List.length_append, List.length_map,
      List.length_map, length_steps, length_steps]
    omega

/-- The blocks of the grid layout for gates on qubits whose coordinates differ by at most `R`
have at most `8 R + 7` locations. -/
theorem grid_length_block_le {G : Type*} [AddCommGroup G] (g : Gate2 (ℕ × ℕ) G) {R : ℕ}
    (hR1 : (g.a.1 - g.b.1) + (g.b.1 - g.a.1) ≤ R) (hR2 : (g.a.2 - g.b.2) + (g.b.2 - g.a.2) ≤ R) :
    (grid.block g).length ≤ 8 * R + 7 := by
  rw [length_block]
  have := grid_length_route_le g.a g.b
  omega

/-! ### Local thresholds in one and two dimensions -/

section Thresholds

variable {G Out : Type} [AddCommGroup G] [Fintype Out] [DecidableEq Out] (Loc₀ : Type)
  [Finite Loc₀] [DecidableEq Loc₀] {m : ℕ → ℕ}

/-- **Threshold for nearest-neighbour gates on two lines of qubits** (Gottesman, Sections 15.2.2
and 15.2.3, Figure 15.3). A tower whose every level `k + 1` is the strip conversion of a
simulation `S k` of the level `k`, with gates between qubits at distance at most `R` (a local
block of the code and its ancillas), tolerates every rate `p < p_th / (2 R + 3) ^ 2`, where
`p_th = 1 / A₀.choose 2` is the threshold of the simulations with arbitrary gates. -/
theorem strip_toleratesRate_localTower (S : ∀ k, Fin (m k) → Gate2 ℕ G)
    (M₀ : NoisyCircuit Loc₀ Out) (obs : ℕ → (ℕ → G) → Out)
    (R : ∀ k, LevelReduction (source (S k) (obs k)).toNoisy (strip.localTower Loc₀ S M₀ obs k))
    {A₀ : ℕ} (hA₀2 : 2 ≤ A₀) (E : ∀ k, strip.towerLoc Loc₀ S k → Finset (Fin (m k)))
    (hE : ∀ k L, (R k).malignant L ⊆ (E k L).powersetCard 2) (hA₀ : ∀ k L, #(E k L) ≤ A₀)
    {r : ℕ} (hr : ∀ k i, ((S k i).a - (S k i).b) + ((S k i).b - (S k i).a) ≤ r)
    {I : Type*} [Fintype I] {p : ℝ} (hp : 0 ≤ p)
    (hlt : p < (A₀.choose 2 : ℝ)⁻¹ / ((2 * r + 3 : ℕ) : ℝ) ^ 2) :
    ToleratesRate I (strip.localTower Loc₀ S M₀ obs) p :=
  strip.toleratesRate_localTower Loc₀ S M₀ obs R hA₀2 (by omega) E hE hA₀
    (fun k i => (length_block _ _).symm.trans_le (strip_length_block_le (S k i) (hr k i))) hp hlt

/-- **Threshold for nearest-neighbour gates in two dimensions** (Gottesman, Sections 15.2.2 and
15.2.3, Figure 15.2). A tower whose every level `k + 1` is the grid conversion of a simulation
`S k` of the level `k`, with gates between qubits whose coordinates differ by at most `R`,
tolerates every rate `p < p_th / (8 R + 7) ^ 2`. For a local block of `N` qubits arranged in a
square, `R ≤ 2 √N` (`Geometry.square_block`). -/
theorem grid_toleratesRate_localTower (S : ∀ k, Fin (m k) → Gate2 (ℕ × ℕ) G)
    (M₀ : NoisyCircuit Loc₀ Out) (obs : ℕ → (ℕ × ℕ → G) → Out)
    (R : ∀ k, LevelReduction (source (S k) (obs k)).toNoisy (grid.localTower Loc₀ S M₀ obs k))
    {A₀ : ℕ} (hA₀2 : 2 ≤ A₀) (E : ∀ k, grid.towerLoc Loc₀ S k → Finset (Fin (m k)))
    (hE : ∀ k L, (R k).malignant L ⊆ (E k L).powersetCard 2) (hA₀ : ∀ k L, #(E k L) ≤ A₀)
    {r : ℕ} (hr1 : ∀ k i, ((S k i).a.1 - (S k i).b.1) + ((S k i).b.1 - (S k i).a.1) ≤ r)
    (hr2 : ∀ k i, ((S k i).a.2 - (S k i).b.2) + ((S k i).b.2 - (S k i).a.2) ≤ r)
    {I : Type*} [Fintype I] {p : ℝ} (hp : 0 ≤ p)
    (hlt : p < (A₀.choose 2 : ℝ)⁻¹ / ((8 * r + 7 : ℕ) : ℝ) ^ 2) :
    ToleratesRate I (grid.localTower Loc₀ S M₀ obs) p :=
  grid.toleratesRate_localTower Loc₀ S M₀ obs R hA₀2 (by omega) E hE hA₀
    (fun k i => (length_block _ _).symm.trans_le
      (grid_length_block_le (S k i) (hr1 k i) (hr2 k i))) hp hlt

end Thresholds

end Layout

/-! ### Figure 15.1b: the safe SWAP on a square lattice -/

namespace SquareSafeSwap

/-- The four SWAPs of Figure 15.1b on the wires `0 = i` and `1 = j` (adjacent data qubits),
`2 = A` (the ancilla next to `i`) and `3 = B` (the extra ancilla, next to `A` and `j`): in
order `(i, A)`, `(i, j)`, `(A, B)`, `(B, j)`. -/
def swapsFin : List (Fin 4 × Fin 4) := [(0, 2), (0, 1), (2, 3), (3, 1)]

/-- Figure 15.1b exchanges the data qubits, and exchanges the two ancillas. -/
theorem netPerm_swapsFin : netPerm swapsFin = Equiv.swap 0 1 * Equiv.swap 2 3 := by
  decide

/-- **A single fault in the safe SWAP of Figure 15.1b damages at most one data qubit**
(Gottesman, Section 15.2.1): with one faulty SWAP, the errors at the end of the circuit touch at
most one of the data wires `0`, `1`. -/
theorem faultTolerant (t : ℕ) :
    #((propagate (singleFault swapsFin t) ∅).filter fun w => w = 0 ∨ w = 1) ≤ 1 := by
  rcases lt_or_ge t 4 with ht | ht
  · interval_cases t <;> decide
  · have h : singleFault swapsFin t = swapsFin.map fun g => (g, false) := by
      simp only [singleFault, swapsFin, List.mapIdx_cons, List.mapIdx_nil, List.map_cons,
        List.map_nil]
      simp only [Prod.mk.injEq, List.cons.injEq, true_and, decide_eq_false_iff_not, and_true]
      omega
    rw [h, propagate_noFault]
    simp

/-- With a single faulty SWAP, `r` errors on the four wires become at most `r + 1` errors on the
data, as the fault-tolerance conditions of a gadget require. -/
theorem card_data_le (t : ℕ) (A : Finset (Fin 4)) :
    #((propagate (singleFault swapsFin t) A).filter fun w => w = 0 ∨ w = 1) ≤ #A + 1 := by
  rw [propagate_eq_image_union, filter_union]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (faultTolerant t))
  exact (card_filter_le _ _).trans card_image_le

section General

variable {α : Type*} [DecidableEq α]

/-- The four SWAPs of Figure 15.1b on the wires `i`, `j`, `A`, `B`. -/
def swapsOf (i j A B : α) : List (α × α) := [(i, A), (i, j), (A, B), (B, j)]

/-- The safe SWAP of Figure 15.1b exchanges `i` with `j` and `A` with `B`. -/
theorem netPerm_swapsOf {i j A B : α} (hij : i ≠ j) (hiA : i ≠ A) (hiB : i ≠ B) (hjA : j ≠ A)
    (hjB : j ≠ B) (hAB : A ≠ B) :
    netPerm (swapsOf i j A B) = Equiv.swap i j * Equiv.swap A B := by
  ext x
  simp only [swapsOf, netPerm, one_mul, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- Figure 15.1b on the square lattice: the data qubits at `(x, y)` and `(x + 1, y)`, the
ancillas at `(x, y + 1)` and `(x + 1, y + 1)`. -/
def gridSwaps (x y : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  swapsOf (x, y) (x + 1, y) (x, y + 1) (x + 1, y + 1)

/-- Every SWAP of Figure 15.1b on the square lattice is between nearest neighbours: the extra
ancilla replaces the triangle that the lattice lacks (`Geometry.not_hasTriangle_grid`). -/
theorem gridAdj_of_mem {x y : ℕ} {z : (ℕ × ℕ) × (ℕ × ℕ)} (hz : z ∈ gridSwaps x y) :
    Geometry.GridAdj z.1 z.2 := by
  simp only [gridSwaps, swapsOf, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold Geometry.GridAdj
  rcases hz with rfl | rfl | rfl | rfl <;> simp

theorem netPerm_gridSwaps (x y : ℕ) :
    netPerm (gridSwaps x y) = Equiv.swap (x, y) (x + 1, y) * Equiv.swap (x, y + 1) (x + 1, y + 1) :=
  netPerm_swapsOf (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

variable {D G : Type*} [AddCommGroup G] [DecidableEq D]

/-- **Figure 15.1b as a block for a SWAP of two data qubits**: if the data qubits `di`, `dj` sit
on the distinct wires `i`, `j` and the distinct wires `A`, `B` hold no data, the four SWAPs
implement the SWAP of `di` and `dj` on the data. -/
theorem readout_prop (home : D ↪ α) {di dj : D} {i j A B : α} (hi : home di = i)
    (hj : home dj = j) (hA : ∀ d, home d ≠ A) (hB : ∀ d, home d ≠ B) (hij : i ≠ j)
    (hAB : A ≠ B) :
    (readout home).comp (Op.prop (swaps (swapsOf i j A B) : List (Op α G))) =
      (Op.swapOp di dj : Op D G).act.comp (readout home) := by
  have hiA : i ≠ A := hi ▸ hA di
  have hiB : i ≠ B := hi ▸ hB di
  have hjA : j ≠ A := hj ▸ hA dj
  have hjB : j ≠ B := hj ▸ hB dj
  rw [prop_swaps, netPerm_swapsOf hij hiA hiB hjA hjB hAB]
  refine AddMonoidHom.ext fun F => funext fun d => ?_
  simp only [AddMonoidHom.comp_apply, readout_apply, reindex_apply, Op.swapOp,
    Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
  by_cases hdi : d = di
  · subst hdi
    rw [Equiv.swap_apply_left, hi, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hjA hjB, hj]
  · by_cases hdj : d = dj
    · subst hdj
      rw [Equiv.swap_apply_right, hj, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hiA hiB, hi]
    · have h1 : home d ≠ i := fun h => hdi (home.injective (h.trans hi.symm))
      have h2 : home d ≠ j := fun h => hdj (home.injective (h.trans hj.symm))
      rw [Equiv.swap_apply_of_ne_of_ne hdi hdj, Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne (hA d) (hB d)]

/-- **A fault in Figure 15.1b damages only the two data qubits it exchanges**: the four SWAPs
absorb their faults into the SWAP location of `di` and `dj`, so that, with `readout_prop`, they
form a valid block of `LocalFrame.refinement` for that location. -/
theorem absorbs (home : D ↪ α) {di dj : D} {i j A B : α} (hi : home di = i) (hj : home dj = j)
    (hA : ∀ d, home d ≠ A) (hB : ∀ d, home d ≠ B) :
    Absorbs (readout home : (α → G) →+ (D → G)) ((Op.swapOp di dj : Op D G).supp : Set D)
      (swaps (swapsOf i j A B)) := by
  refine absorbs_swaps (r := swapsOf i j A B) _ (fun (F : α → G) hF d hd => hF _ ?_) _
    fun x hx => hx
  rintro ⟨x, hx, hdx⟩
  apply hd
  simp only [Op.swapOp, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [swapsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
  have key : home d = i ∨ home d = j := by
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hdx with h | h <;> simp_all
  rcases key with h | h
  · exact Or.inl (home.injective (h.trans hi.symm))
  · exact Or.inr (home.injective (h.trans hj.symm))

end General

end SquareSafeSwap

end LocalFrame
