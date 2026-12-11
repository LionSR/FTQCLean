/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.LocalArchitecture
import FTQCLean.FT.Tower.Repetition

/-!
# Gadgets with a spread, and fault tolerance on a single line of qubits

Gottesman's Section 15.2.2 ends with a protocol on a *single* line of qubits with
nearest-neighbour gates: "we give up on the safe SWAP concept and simply accept that a single
faulty SWAP gate can create two errors in a block. We'll need to be able to correct both of those
errors, which means we need to concatenate a QECC that corrects two errors per block (i.e., a
distance 5 code). [...] rigorously proving that this works requires the concept of gadgets with a
spread" (deferred to Section 16.3, a heading only in the 2026 draft). On one line there is no
triangle of neighbours (`Geometry.not_hasTriangle_line`), so the safe SWAP of
`FTQCLean.FT.Assumptions.LocalArchitecture` is impossible, and a routed gate must move its qubit
through the other data qubits with plain SWAPs (`LocalFrame.not_absorbs_plainSwap`: such a block
does not absorb its faults into its gate).

## The model and the main construction

The frame model of `FTQCLean.FT.Assumptions.FrameRefinement`. Every site of the line `ℕ` holds a
qubit of the simulation (data and ancillas alike). A gate on `a` and `b` is converted to the
block `LineSpread.refOp` (position by position): the SWAPs moving `b` next to `a` along the line
(`lineRoute`), the gate, and the SWAPs in reverse order.

**Moving frames** (`runPairs_moving`). If a refined location `r i`, acting on the frame moved by
a permutation `σ i`, is a coarse location `k i` followed by the move to `σ (i + 1)`
(`MovesAt`), the run of the refined locations is the run of the coarse ones with the errors
moved back. For a routed block, with `σ i` the permutation done by the SWAPs so far, the coarse
location of a SWAP is a *spectator*: the identity on the two qubits whose contents the SWAP
holds (`specOp`), and the coarse location of the gate is the gate itself.

**The single-line conversion is an exact relabelling** (`lineRefinement`). The converted circuit
`lineCircuit S obs` is a `LocationRefinement` of the *spectator circuit* `specCircuit S obs` (the
gates of `S` with spectator locations added) in which every location has exactly one location
attributed to it (`card_fiber_lineRefinement`): a fault in a SWAP is a fault of a two-qubit
identity location on the moving qubit `b` and on the qubit `d` it passes
(`specOp_supp_line`: `d` lies strictly between `a` and `b`). So the faults of the line protocol
are exactly those of a non-local protocol whose gadgets contain such spectator locations. The
spectators are not transversal: a spectator can act on two qubits of one code block
(`exists_spectator_two_in_block`); this is the *spread* of the gadget.

## Gadgets with a spread

A location has *spread `σ`* relative to a partition of the qubits into code blocks
(`HasSpread`) when it acts on at most `σ` qubits of every block: one fault at such a location
leaves at most `σ` errors in every block (`wtIn_le_of_hasSpread`), and `f` faults at most
`σ f` (`wtIn_sum_le`). Transversal gates have spread `1`; spectators have spread `2`.
With the repetition code of length `2 t + 1` and majority decoding:

* `maj_eq_of_spread`: `f` faults of spread `σ` with `σ f ≤ t` are corrected. For a distance-5
  code (`t = 2`) and spread `2`, a single fault is corrected, so the malignant sets of an
  extended rectangle are pairs, as for the usual `t = 1` analysis.
* `exists_single_fault_maj_ne`: **a distance-3 code is not enough**: for `t = 1` a single fault of
  a spectator of the line conversion, acting on two qubits of a block, defeats majority decoding.

## The threshold on one line

`lineTower` is a tower whose level `k + 1` is the single-line conversion of a simulation `S k`
of the level `k`; all its locations act on nearest neighbours of one line (`isNN_lineCircuit`).
`toleratesRate_lineTower`: if the spectator circuits (the simulations with their spread gadgets)
have level reductions with malignant pairs in extended rectangles of at most `A₀` locations, the
tower tolerates every rate below `p_th = 1 / A₀.choose 2`; the conversion costs no factor
`A ^ 2` because the refinement is one-to-one (the spectators are counted in `A₀`). The hypothesis
on the level reductions is the fault tolerance of the simulation *with spread gadgets*, which a
distance-5 code supplies by `maj_eq_of_spread` (a single spread fault per extended rectangle is
corrected); it is not constructed here for a quantum code.

## Restrictions (explicit)

* The level reductions `R k` of the spectator circuits are hypotheses of
  `toleratesRate_lineTower`, as for the two-line architecture of `LocalArchitecture`.
* The decoding statements are for the repetition code with majority decoding (bit flips in the
  frame), the code for which the counting is exact.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.2.1 (eq. (15.4), SWAPs move errors), Section 15.2.2 (p. 284: a single line of qubits
and a distance-5 code), Section 16.3 (heading), Definitions 10.6, 14.7.
-/

open Finset LocalFrame SwapCircuit Geometry

namespace LineSpread

/-! ### Identity locations and moving frames -/

section Moving

variable {P G : Type*} [AddCommGroup G]

/-- The identity location on the wires `s` (a spectator): it does nothing, and a fault there is
an arbitrary error on `s`. -/
def idOn (s : Finset P) : Op P G where
  supp := s
  act := AddMonoidHom.id _
  act_of_notMem _ _ _ := rfl
  act_eq_zero _ h q hq := h q hq

@[simp]
theorem idOn_supp (s : Finset P) : (idOn s : Op P G).supp = s := rfl

@[simp]
theorem idOn_act (s : Finset P) : (idOn s : Op P G).act = AddMonoidHom.id _ := rfl

variable (r k : ℕ → Op P G) (σ : ℕ → Equiv.Perm P)

/-- At the position `i`, the refined location `r i`, acting on the frame moved by `σ i`, is the
coarse location `k i` followed by the move to `σ (i + 1)`, and the support of `r i` is the moved
support of `k i`. -/
def MovesAt (i : ℕ) : Prop :=
  (r i).act.comp (reindex (σ i)) = (reindex (σ (i + 1))).comp (k i).act ∧
    (r i).supp = (k i).supp.map (σ (i + 1)).toEmbedding

/-- **Moving frames**: the run of refined locations from the frame moved by `σ s` is the run of
the coarse locations with the errors moved back, moved by the final permutation. -/
theorem runPairs_moving (e : ℕ → P → G) :
    ∀ (n s : ℕ) (F : P → G), (∀ i, s ≤ i → i < s + n → MovesAt r k σ i) →
      runPairs ((List.range' s n).map fun i => (r i, e i)) (reindex (σ s) F) =
        reindex (σ (s + n))
          (runPairs ((List.range' s n).map fun i => (k i, reindex (σ (i + 1)).symm (e i))) F)
  | 0, s, F, _ => by simp
  | n + 1, s, F, h => by
    rw [List.range'_succ, List.map_cons, List.map_cons, runPairs_cons, runPairs_cons]
    have h0 := (h s le_rfl (by omega)).1
    have e1 : (r s).act (reindex (σ s) F) + e s =
        reindex (σ (s + 1)) ((k s).act F + reindex (σ (s + 1)).symm (e s)) := by
      rw [map_add, reindex_reindex_symm, ← AddMonoidHom.comp_apply, h0, AddMonoidHom.comp_apply]
    rw [e1, runPairs_moving e n (s + 1) _ fun i hi1 hi2 => h i (by omega) (by omega),
      show s + 1 + n = s + (n + 1) by omega]

/-- Errors on the support of a refined location, moved back, are on the support of the coarse
location. -/
theorem suppIn_reindex_symm {τ : Equiv.Perm P} {s : Finset P} {e : P → G}
    (h : SuppIn e ((s.map τ.toEmbedding : Finset P) : Set P)) :
    SuppIn (reindex τ.symm e) (s : Set P) := fun q hq => by
  rw [reindex_apply, Equiv.symm_symm]
  exact h _ fun h' => hq (by simpa using h')

end Moving

/-! ### Routed blocks on a line, position by position -/

section Block

variable {G : Type*} [AddCommGroup G]

/-- The permutation done by the SWAPs of the route `r` before the position `i` of its block
(`2 m + 1` positions for a route of `m` SWAPs: forward SWAPs, the gate, backward SWAPs). -/
def perm (r : List (ℕ × ℕ)) (i : ℕ) : Equiv.Perm ℕ :=
  netPerm (r.take (if i ≤ r.length then i else 2 * r.length + 1 - i))

/-- The SWAP of the route serving the position `i` of the block. -/
def swapAt (r : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ :=
  r.getD (if i < r.length then i else 2 * r.length - i) (0, 0)

/-- The refined location at the position `i` of the block of the gate `L` routed along `r`. -/
noncomputable def refOp (r : List (ℕ × ℕ)) (L : Op ℕ G) (i : ℕ) : Op ℕ G :=
  if i = r.length then Op.conj (netPerm r) L else Op.swapOp (swapAt r i).1 (swapAt r i).2

/-- The coarse location at the position `i`: the gate, or the spectator of a SWAP, the identity
on the two qubits whose contents the SWAP holds. -/
noncomputable def specOp (r : List (ℕ × ℕ)) (L : Op ℕ G) (i : ℕ) : Op ℕ G :=
  if i = r.length then L
  else idOn (({(swapAt r i).1, (swapAt r i).2} : Finset ℕ).map
    (perm r (if i < r.length then i else 2 * r.length - i)).symm.toEmbedding)

theorem netPerm_take_succ (r : List (ℕ × ℕ)) {j : ℕ} (hj : j < r.length) :
    netPerm (r.take (j + 1)) = Equiv.swap (r.getD j (0, 0)).1 (r.getD j (0, 0)).2 *
      netPerm (r.take j) := by
  rw [List.take_add_one, netPerm_append, List.getElem?_eq_getElem hj, Option.toList_some,
    List.getD_eq_getElem _ _ hj]
  simp [netPerm]

theorem perm_of_le {r : List (ℕ × ℕ)} {i : ℕ} (hi : i ≤ r.length) :
    perm r i = netPerm (r.take i) := by
  simp [perm, hi]

theorem perm_of_gt {r : List (ℕ × ℕ)} {i : ℕ} (hi : r.length < i) :
    perm r i = netPerm (r.take (2 * r.length + 1 - i)) := by
  simp [perm, show ¬i ≤ r.length by omega]

theorem perm_zero (r : List (ℕ × ℕ)) : perm r 0 = 1 := by
  simp [perm]
  rfl

theorem perm_last (r : List (ℕ × ℕ)) : perm r (2 * r.length + 1) = 1 := by
  rw [perm_of_gt (by omega), show 2 * r.length + 1 - (2 * r.length + 1) = 0 by omega]
  rfl

theorem map_swap_pair (x y : ℕ) :
    (({x, y} : Finset ℕ).map (Equiv.swap x y).toEmbedding) = {x, y} := by
  ext z
  simp only [mem_map_equiv, Equiv.symm_swap, mem_insert, mem_singleton]
  by_cases h1 : z = x
  · subst h1; simp
  · by_cases h2 : z = y
    · subst h2; simp
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **Every position of a routed block moves as its coarse location.** -/
theorem movesAt_block (r : List (ℕ × ℕ)) (L : Op ℕ G) {i : ℕ} (hi : i < 2 * r.length + 1) :
    MovesAt (refOp r L) (specOp r L) (perm r) i := by
  rcases lt_trichotomy i r.length with h | h | h
  · -- a forward SWAP
    have hne : i ≠ r.length := by omega
    have hsw : swapAt r i = r.getD i (0, 0) := by simp [swapAt, h]
    have hp1 : perm r (i + 1) = Equiv.swap (swapAt r i).1 (swapAt r i).2 * perm r i := by
      rw [perm_of_le (by omega), perm_of_le h.le, hsw, netPerm_take_succ r h]
    simp only [MovesAt, refOp, specOp, hne, ↓reduceIte, h, idOn_act, idOn_supp]
    refine ⟨?_, ?_⟩
    · rw [hp1, reindex_mul]
      rfl
    · rw [map_map, hp1]
      have : ((perm r i).symm.toEmbedding.trans
          (Equiv.swap (swapAt r i).1 (swapAt r i).2 * perm r i).toEmbedding) =
          (Equiv.swap (swapAt r i).1 (swapAt r i).2).toEmbedding := by
        ext z; simp
      rw [this, map_swap_pair]
      rfl
  · -- the gate
    subst h
    simp only [MovesAt, refOp, specOp, ↓reduceIte]
    rw [perm_of_le le_rfl, perm_of_gt (by omega), show 2 * r.length + 1 - (r.length + 1) =
      r.length by omega, List.take_length]
    refine ⟨AddMonoidHom.ext fun F => ?_, rfl⟩
    simp [Op.conj, reindex_symm_reindex]
  · -- a backward SWAP
    set j := 2 * r.length - i with hj
    have hjl : j < r.length := by omega
    have hne : i ≠ r.length := by omega
    have hnlt : ¬i < r.length := by omega
    have hsw : swapAt r i = r.getD j (0, 0) := by simp [swapAt, hnlt, hj]
    have hpi : perm r i = netPerm (r.take (j + 1)) := by
      rw [perm_of_gt h]; congr 2; omega
    have hpi1 : perm r (i + 1) = netPerm (r.take j) := by
      rw [perm_of_gt (by omega)]; congr 2; omega
    have hpj : perm r j = netPerm (r.take j) := perm_of_le hjl.le
    simp only [MovesAt, refOp, specOp, hne, ↓reduceIte, hnlt, idOn_act, idOn_supp]
    rw [← hj, hpi, hpi1, hpj, netPerm_take_succ r hjl, ← hsw]
    refine ⟨?_, ?_⟩
    · rw [reindex_mul, ← AddMonoidHom.comp_assoc]
      change (reindex (Equiv.swap (swapAt r i).1 (swapAt r i).2 *
        Equiv.swap (swapAt r i).1 (swapAt r i).2)).comp _ = _
      rw [Equiv.swap_mul_self, reindex_one]
      rfl
    · rw [map_map]
      have : ((netPerm (r.take j)).symm.toEmbedding.trans (netPerm (r.take j)).toEmbedding) =
          Function.Embedding.refl ℕ := by
        ext z; simp
      rw [this, map_refl]
      rfl

end Block

/-! ### Unit steps on a line -/

section Steps

theorem mem_stepsUp {u n x : ℕ} (h : x ∈ stepsUp u n) : u < x ∧ x ≤ u + n := by
  induction n generalizing u with
  | zero => simp [stepsUp] at h
  | succ n ih =>
    rw [stepsUp, List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem mem_stepsDown {u n x : ℕ} (hn : n ≤ u) (h : x ∈ stepsDown u n) : u - n ≤ x ∧ x < u := by
  induction n generalizing u with
  | zero => simp [stepsDown] at h
  | succ n ih =>
    rw [stepsDown, List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · have := ih (by omega) h; omega

theorem nodup_stepsUp (u n : ℕ) : (u :: stepsUp u n).Nodup := by
  induction n generalizing u with
  | zero => simp [stepsUp]
  | succ n ih =>
    rw [stepsUp, List.nodup_cons]
    refine ⟨fun h => ?_, ih (u + 1)⟩
    rw [List.mem_cons] at h
    rcases h with h | h
    · omega
    · have := mem_stepsUp h; omega

theorem nodup_stepsDown (u n : ℕ) (hn : n ≤ u) : (u :: stepsDown u n).Nodup := by
  induction n generalizing u with
  | zero => simp [stepsDown]
  | succ n ih =>
    rw [stepsDown, List.nodup_cons]
    refine ⟨fun h => ?_, ih (u - 1) (by omega)⟩
    rw [List.mem_cons] at h
    rcases h with h | h
    · omega
    · have := mem_stepsDown (by omega) h; omega

/-- The points of the unit steps from `u` to `v` lie between them, `u` excluded. -/
theorem mem_steps {u v x : ℕ} (h : x ∈ steps u v) : (u < x ∧ x ≤ v) ∨ (v ≤ x ∧ x < u) := by
  unfold steps at h
  split_ifs at h with huv
  · have := mem_stepsUp h; omega
  · have := mem_stepsDown (by omega) h; omega

theorem nodup_steps (u v : ℕ) : (u :: steps u v).Nodup := by
  unfold steps
  split_ifs with huv
  · exact nodup_stepsUp u _
  · exact nodup_stepsDown u _ (by omega)

end Steps

/-! ### Spectators of a walk -/

/-- **The spectator of the `j`-th SWAP of a walk** acts on the moving qubit `p` and on the `j`-th
point `qs[j]` of the walk, which holds its own content when it is passed. -/
theorem map_symm_walkSwaps (p : ℕ) (qs : List ℕ) (hnd : (p :: qs).Nodup) {j : ℕ}
    (hj : j < qs.length) :
    ({((walkSwaps p qs).getD j (0, 0)).1, ((walkSwaps p qs).getD j (0, 0)).2} : Finset ℕ).map
      (netPerm ((walkSwaps p qs).take j)).symm.toEmbedding = {p, qs.getD j 0} := by
  induction qs generalizing p j with
  | nil => simp at hj
  | cons q qs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hp, hnd'⟩ := hnd
    cases j with
    | zero =>
      simp [walkSwaps, netPerm]
      rfl
    | succ j =>
      have hj' : j < qs.length := by simpa using hj
      have hIH := ih q hnd' hj'
      have hq : q ∉ qs := (List.nodup_cons.mp hnd').1
      have hqj : qs.getD j 0 ∈ qs := by
        rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem _
      have h1 : qs.getD j 0 ≠ p := fun h => hp (List.mem_cons_of_mem _ (h ▸ hqj))
      have h2 : qs.getD j 0 ≠ q := fun h => hq (h ▸ hqj)
      rw [walkSwaps, List.getD_cons_succ, List.take_succ_cons, netPerm, List.getD_cons_succ]
      ext x
      rw [mem_map_equiv, Equiv.symm_symm, Equiv.Perm.mul_apply]
      have hx := congrArg (fun s => Equiv.swap p q x ∈ s) hIH
      simp only [mem_map_equiv, Equiv.symm_symm, eq_iff_iff] at hx
      rw [hx]
      simp only [mem_insert, mem_singleton, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h1 h2]

/-! ### The single-line conversion -/

section Circuits

variable {G : Type*} [AddCommGroup G]

/-- **The route of the single-line conversion** of a gate on `a` and `b`: `b` moves along the
line, with plain SWAPs through the qubits in between, to the neighbour of `a` on its side. -/
def lineRoute (a b : ℕ) : List (ℕ × ℕ) :=
  if a = b then [] else walkSwaps b (steps b (if a < b then a + 1 else a - 1))

/-- The number of positions of the block of the gate `g`. -/
def len (g : Gate2 ℕ G) : ℕ := 2 * (lineRoute g.a g.b).length + 1

theorem length_lineRoute (a b : ℕ) :
    (lineRoute a b).length = (a - b) + (b - a) - 1 := by
  unfold lineRoute
  split_ifs with h h'
  · subst h; simp
  · rw [length_walkSwaps, length_steps]; omega
  · rw [length_walkSwaps, length_steps]; omega

variable {m : ℕ}

/-- The locations of the converted circuit and of the spectator circuit: a gate and a position
in its block. -/
abbrev BLoc (S : Fin m → Gate2 ℕ G) : Type := Σ k : Fin m, Fin (len (S k))

/-- A circuit whose block `k` has the locations `o k 0, …, o k (len (S k) - 1)`. -/
def blockCircuit {Out : Type*} (S : Fin m → Gate2 ℕ G) (o : Fin m → ℕ → Op ℕ G)
    (obs : (ℕ → G) → Out) : Circuit (BLoc S) ℕ G Out where
  op x := o x.1 x.2
  order := (List.finRange m).sigma fun k => List.finRange (len (S k))
  nodup := (List.nodup_finRange m).sigma fun _ => List.nodup_finRange _
  mem_order _ := List.mem_sigma.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
  obs := obs

/-- **The single-line conversion** of the circuit of the gates `S` (on the qubits of a line): every
gate is replaced by its routed block of plain SWAPs. -/
noncomputable def lineCircuit {Out : Type*} (S : Fin m → Gate2 ℕ G) (obs : (ℕ → G) → Out) :
    Circuit (BLoc S) ℕ G Out :=
  blockCircuit S (fun k => refOp (lineRoute (S k).a (S k).b) (S k).op) obs

/-- **The spectator circuit**: every gate preceded and followed by the spectator locations of
the SWAPs of its route. -/
noncomputable def specCircuit {Out : Type*} (S : Fin m → Gate2 ℕ G) (obs : (ℕ → G) → Out) :
    Circuit (BLoc S) ℕ G Out :=
  blockCircuit S (fun k => specOp (lineRoute (S k).a (S k).b) (S k).op) obs

/-- The error after the position `i` of the block `k`. -/
def errAt (S : Fin m → Gate2 ℕ G) (E : BLoc S → ℕ → G) (k : Fin m) (i : ℕ) : ℕ → G :=
  if h : i < len (S k) then E ⟨k, ⟨i, h⟩⟩ else 0

theorem map_finRange_eq {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.finRange n).map (fun i : Fin n => f i) = (List.range n).map f := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem run_blockCircuit {Out : Type*} (S : Fin m → Gate2 ℕ G) (o : Fin m → ℕ → Op ℕ G)
    (obs : (ℕ → G) → Out) (E : BLoc S → ℕ → G) :
    (blockCircuit S o obs).run E = runPairs ((List.finRange m).flatMap fun k =>
      (List.range (len (S k))).map fun i => (o k i, errAt S E k i)) 0 := by
  unfold Circuit.run blockCircuit
  congr 1
  simp only [List.sigma, List.map_flatMap, List.map_map]
  congr 1
  funext k
  rw [← map_finRange_eq]
  refine List.map_congr_left fun i _ => ?_
  simp [errAt, i.isLt]

theorem runPairs_flatMap_congr {ι : Type*} (f g : ι → List (Op ℕ G × (ℕ → G)))
    (h : ∀ k F, runPairs (f k) F = runPairs (g k) F) :
    ∀ (ks : List ι) (F : ℕ → G), runPairs (ks.flatMap f) F = runPairs (ks.flatMap g) F
  | [], _ => rfl
  | k :: ks, F => by
    rw [List.flatMap_cons, List.flatMap_cons, runPairs_append, runPairs_append, h k F]
    exact runPairs_flatMap_congr f g h ks _

/-- **One block of the converted circuit runs as its spectator block**, with the errors moved
back by the SWAPs done so far. -/
theorem runPairs_block (r : List (ℕ × ℕ)) (L : Op ℕ G) (e : ℕ → ℕ → G) (F : ℕ → G) :
    runPairs ((List.range (2 * r.length + 1)).map fun i => (refOp r L i, e i)) F =
      runPairs ((List.range (2 * r.length + 1)).map fun i =>
        (specOp r L i, reindex (perm r (i + 1)).symm (e i))) F := by
  have h := runPairs_moving (refOp r L) (specOp r L) (perm r) e (2 * r.length + 1) 0 F
    fun i _ hi => movesAt_block r L (by omega)
  rw [perm_zero, reindex_one, zero_add, perm_last, reindex_one] at h
  simpa [List.range_eq_range'] using h

variable {Out : Type*} [Fintype Out] [DecidableEq Out]

/-- **The single-line conversion is an exact relabelling of the spectator circuit**: a
location refinement in which every location of the converted circuit is attributed to the
location of the spectator circuit at the same position. A fault in a SWAP acts as a fault of its
spectator. -/
noncomputable def lineRefinement (S : Fin m → Gate2 ℕ G) (obs : (ℕ → G) → Out) :
    LocationRefinement (lineCircuit S obs).toNoisy (specCircuit S obs).toNoisy where
  parent := id
  sim {Φ} E := by
    obtain ⟨E, hE⟩ := E
    let E' : BLoc S → ℕ → G := fun x =>
      reindex (perm (lineRoute (S x.1).a (S x.1).b) (x.2 + 1)).symm (E x)
    have hconf : (specCircuit S obs).Confined (Φ.image id) E' := by
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · have hm := (movesAt_block (lineRoute (S x.1).a (S x.1).b) (S x.1).op x.2.isLt).2
        have hE1 := hE.1 x
        change SuppIn (E x) ((refOp _ _ x.2 : Op ℕ G).supp : Set ℕ) at hE1
        rw [hm] at hE1
        exact suppIn_reindex_symm hE1
      · have : E x = 0 := hE.2 x fun h => hx (mem_image_of_mem _ h)
        simp [E', this]
    refine ⟨⟨E', hconf⟩, ?_⟩
    change pointMass (obs _) = pointMass (obs _)
    congr 2
    change (blockCircuit S _ obs).run E' = (blockCircuit S _ obs).run E
    rw [run_blockCircuit, run_blockCircuit]
    refine (runPairs_flatMap_congr _ _ (fun k F => ?_) _ _).symm
    rw [show len (S k) = 2 * (lineRoute (S k).a (S k).b).length + 1 from rfl, runPairs_block]
    congr 2
    funext i
    by_cases hi : i < len (S k) <;> simp [errAt, hi, E']

theorem card_fiber_lineRefinement (S : Fin m → Gate2 ℕ G) (obs : (ℕ → G) → Out) (x : BLoc S) :
    #((lineRefinement S obs).fiber x) = 1 := by
  rw [card_eq_one]
  exact ⟨x, by ext y; simp [LocationRefinement.mem_fiber, lineRefinement]⟩

end Circuits

/-! ### Nearest neighbours and spectators on the line -/

section Line

variable {G : Type*} [AddCommGroup G]

theorem lineAdj_symm {u v : ℕ} (h : LineAdj u v) : LineAdj v u := by
  unfold LineAdj at h ⊢; omega

theorem swapAt_mem {r : List (ℕ × ℕ)} {i : ℕ} (hi : i < 2 * r.length + 1) (hne : i ≠ r.length) :
    swapAt r i ∈ r := by
  unfold swapAt
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
  · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _

/-- The target of the moving qubit: the neighbour of `a` on the side of `b`. -/
def tgt (a b : ℕ) : ℕ := if a < b then a + 1 else a - 1

theorem lineRoute_of_ne {a b : ℕ} (h : a ≠ b) : lineRoute a b = walkSwaps b (steps b (tgt a b)) :=
  by simp [lineRoute, h, tgt]

theorem lineAdj_of_mem_lineRoute {a b : ℕ} {x : ℕ × ℕ} (hx : x ∈ lineRoute a b) :
    LineAdj x.1 x.2 := by
  by_cases h : a = b
  · simp [lineRoute, h] at hx
  · rw [lineRoute_of_ne h] at hx
    exact (walk_steps _ _).rel_of_mem hx

/-- The points passed by the moving qubit lie strictly between `a` and `b`, or at the target. -/
theorem mem_steps_tgt {a b x : ℕ} (hab : a ≠ b) (hx : x ∈ steps b (tgt a b)) :
    min a b < x ∧ x < max a b := by
  have := mem_steps hx
  unfold tgt at this
  split_ifs at this with h <;> omega

theorem netPerm_lineRoute_b {a b : ℕ} (h : a ≠ b) : netPerm (lineRoute a b) b = tgt a b := by
  rw [lineRoute_of_ne h, netPerm_walkSwaps, walkEnd_steps]

theorem netPerm_lineRoute_a {a b : ℕ} (h : a ≠ b) : netPerm (lineRoute a b) a = a := by
  refine netPerm_apply_of_notMem (r := lineRoute a b) (fun x hx => hx) ?_
  rintro ⟨x, hx, hax⟩
  rw [lineRoute_of_ne h] at hx
  obtain ⟨h1, h2⟩ := mem_walkSwaps hx
  rcases hax with hax | hax
  · rcases h1 with h1 | h1
    · exact h (hax.trans h1)
    · have h1' : a ∈ steps b (tgt a b) := by convert h1 using 1
      have := mem_steps_tgt h h1'; omega
  · have h2' : a ∈ steps b (tgt a b) := by convert h2 using 1
    have := mem_steps_tgt h h2'; omega

/-- **Every location of the single-line conversion acts on nearest neighbours of the line.** -/
theorem isNN_refOp (g : Gate2 ℕ G) {i : ℕ} (hi : i < len g) :
    IsNN LineAdj (refOp (lineRoute g.a g.b) g.op i) := by
  unfold refOp
  split_ifs with h
  · intro u hu v hv huv
    simp only [Op.conj, g.supp_eq, map_insert, map_singleton, mem_insert, mem_singleton,
      Equiv.toEmbedding_apply] at hu hv
    by_cases hab : g.a = g.b
    · rw [hab] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact absurd rfl huv
    · rw [netPerm_lineRoute_a hab, netPerm_lineRoute_b hab] at hu hv
      have hadj : LineAdj g.a (tgt g.a g.b) := by
        unfold LineAdj tgt; split_ifs <;> omega
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact hadj
      · exact lineAdj_symm hadj
      · exact absurd rfl huv
  · have hx := lineAdj_of_mem_lineRoute (swapAt_mem hi h)
    intro u hu v hv huv
    simp only [Op.swapOp, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hx
    · exact lineAdj_symm hx
    · exact absurd rfl huv

variable {m : ℕ} {Out : Type*}

/-- **The single-line conversion uses only nearest-neighbour gates on one line.** -/
theorem isNN_lineCircuit (S : Fin m → Gate2 ℕ G) (obs : (ℕ → G) → Out) (x : BLoc S) :
    IsNN LineAdj ((lineCircuit S obs).op x) :=
  isNN_refOp (S x.1) x.2.isLt

/-- **The spectator of a SWAP of the line conversion** acts on the moving qubit `b` and on a
qubit `d` strictly between `a` and `b`, the one the SWAP passes: a fault in that SWAP is a fault
on `b` and `d`. -/
theorem specOp_supp_line (g : Gate2 ℕ G) {i : ℕ} (hi : i < len g)
    (hne : i ≠ (lineRoute g.a g.b).length) :
    ∃ d, (specOp (lineRoute g.a g.b) g.op i).supp = {g.b, d} ∧
      min g.a g.b < d ∧ d < max g.a g.b := by
  have hab : g.a ≠ g.b := by
    rintro hab
    have h0 : lineRoute g.a g.b = [] := by simp [lineRoute, hab]
    simp only [len, h0, List.length_nil] at hi hne
    omega
  set r := lineRoute g.a g.b with hr
  set j := if i < r.length then i else 2 * r.length - i with hj
  have hi' : i < 2 * r.length + 1 := hi
  have hjl : j < r.length := by
    rw [hj]; split_ifs <;> omega
  have hqs : r.length = (steps g.b (tgt g.a g.b)).length := by
    rw [hr, lineRoute_of_ne hab, length_walkSwaps]
  refine ⟨(steps g.b (tgt g.a g.b)).getD j 0, ?_, ?_⟩
  · simp only [specOp, hne, ↓reduceIte, idOn_supp]
    rw [← hj, perm_of_le hjl.le, show swapAt r i = r.getD j (0, 0) from rfl, hr,
      lineRoute_of_ne hab]
    exact map_symm_walkSwaps _ _ (nodup_steps _ _) (hqs ▸ hjl)
  · refine mem_steps_tgt hab ?_
    rw [List.getD_eq_getElem _ _ (hqs ▸ hjl)]
    exact List.getElem_mem _

end Line

/-! ### Gadgets with a spread -/

section Spread

variable {G : Type*} [AddCommGroup G]

/-- **A location has spread `σ` on the code block `cb`**: it acts on at most `σ` qubits of the
block, so that a fault there leaves at most `σ` errors in the block. A transversal location has
spread `1` on every block. -/
def HasSpread (cb : Finset ℕ) (σ : ℕ) (o : Op ℕ G) : Prop := #(o.supp ∩ cb) ≤ σ

/-- The number of qubits of the block `cb` with an error in the frame `e`. -/
def wtIn [DecidableEq G] (cb : Finset ℕ) (e : ℕ → G) : ℕ := #(cb.filter fun q => e q ≠ 0)

/-- **One fault of spread `σ` leaves at most `σ` errors in the block.** -/
theorem wtIn_le_of_hasSpread [DecidableEq G] {cb : Finset ℕ} {σ : ℕ} {o : Op ℕ G} {e : ℕ → G}
    (he : SuppIn e (o.supp : Set ℕ)) (hs : HasSpread cb σ o) : wtIn cb e ≤ σ := by
  refine (card_le_card fun q hq => ?_).trans hs
  simp only [mem_filter] at hq
  refine mem_inter.2 ⟨?_, hq.1⟩
  by_contra h
  exact hq.2 (he q h)

/-- **`f` faults of spread `σ` leave at most `σ f` errors in the block.** -/
theorem wtIn_sum_le [DecidableEq G] {ι : Type*} {cb : Finset ℕ} {σ : ℕ} (T : Finset ι)
    (o : ι → Op ℕ G) (e : ι → ℕ → G) (he : ∀ j ∈ T, SuppIn (e j) ((o j).supp : Set ℕ))
    (hs : ∀ j ∈ T, HasSpread cb σ (o j)) : wtIn cb (∑ j ∈ T, e j) ≤ σ * #T := by
  classical
  have hsub : cb.filter (fun q => (∑ j ∈ T, e j) q ≠ 0) ⊆ T.biUnion fun j => (o j).supp ∩ cb := by
    intro q hq
    simp only [mem_filter, Finset.sum_apply] at hq
    obtain ⟨j, hj, hjq⟩ := exists_ne_zero_of_sum_ne_zero hq.2
    refine mem_biUnion.2 ⟨j, hj, mem_inter.2 ⟨?_, hq.1⟩⟩
    by_contra h
    exact hjq (he j hj q h)
  calc wtIn cb (∑ j ∈ T, e j) ≤ #(T.biUnion fun j => (o j).supp ∩ cb) := card_le_card hsub
    _ ≤ ∑ j ∈ T, #((o j).supp ∩ cb) := card_biUnion_le
    _ ≤ ∑ _j ∈ T, σ := sum_le_sum hs
    _ = σ * #T := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Spectators have spread `2`**: they act on two qubits. -/
theorem hasSpread_specOp (cb : Finset ℕ) (r : List (ℕ × ℕ)) (L : Op ℕ G) {i : ℕ}
    (hne : i ≠ r.length) : HasSpread cb 2 (specOp r L i) := by
  simp only [HasSpread, specOp, hne, ↓reduceIte, idOn_supp]
  refine (card_le_card inter_subset_left).trans ?_
  rw [card_map]
  exact (card_insert_le _ _).trans (by simp)

/-- A location acting on qubits of distinct code blocks has spread `1` on every block (it is
transversal). -/
theorem hasSpread_one_of_gate (cb : Finset ℕ) (g : Gate2 ℕ G)
    (h : g.a ∈ cb → g.b ∈ cb → g.a = g.b) : HasSpread cb 1 g.op := by
  rw [HasSpread, g.supp_eq, card_le_one]
  intro x hx y hy
  simp only [mem_inter, mem_insert, mem_singleton] at hx hy
  rcases hx with ⟨rfl | rfl, hx⟩ <;> rcases hy with ⟨rfl | rfl, hy⟩
  · rfl
  · exact h hx hy
  · exact (h hy hx).symm
  · rfl

/-- **Majority decoding with spread gadgets**: on the repetition code of length `2 t + 1` (on the
qubits `c`), the errors of `f` faults of spread `σ` on the block, with `σ f ≤ t`, are corrected.
With a distance-5 code (`t = 2`) and the spread `2` of the spectators, one fault is corrected. -/
theorem maj_eq_of_spread [DecidableEq G] {t σ : ℕ} (c : Fin (2 * t + 1) ↪ ℕ) {ι : Type*}
    (T : Finset ι) (o : ι → Op ℕ G) (e : ι → ℕ → G)
    (he : ∀ j ∈ T, SuppIn (e j) ((o j).supp : Set ℕ))
    (hs : ∀ j ∈ T, HasSpread (univ.map c) σ (o j)) (hσ : σ * #T ≤ t) (β : Bool) :
    BitTower.maj t (fun i => xor β (decide ((∑ j ∈ T, e j) (c i) ≠ 0))) = β := by
  classical
  refine BitTower.maj_eq_of_subset (W := univ.filter fun i => (∑ j ∈ T, e j) (c i) ≠ 0)
    (fun i hi => ?_) ?_
  · simp only [mem_filter, mem_univ, true_and]
    by_contra h
    simp [h] at hi
  · have : #(univ.filter fun i => (∑ j ∈ T, e j) (c i) ≠ 0) = wtIn (univ.map c) (∑ j ∈ T, e j) := by
      rw [wtIn, filter_map, card_map]
      rfl
    rw [this]
    exact (wtIn_sum_le T o e he hs).trans hσ

/-- **A single fault of spread `2` is corrected by a distance-5 code.** -/
theorem maj_eq_of_single_spread_fault [DecidableEq G] (c : Fin (2 * 2 + 1) ↪ ℕ) {o : Op ℕ G}
    {e : ℕ → G} (he : SuppIn e (o.supp : Set ℕ)) (hs : HasSpread (univ.map c) 2 o) (β : Bool) :
    BitTower.maj 2 (fun i => xor β (decide (e (c i) ≠ 0))) = β := by
  have := maj_eq_of_spread c {()} (fun _ => o) (fun _ => e) (fun _ _ => he) (fun _ _ => hs)
    (by simp) β
  simpa using this

/-- The spectator of the first SWAP of the line conversion of a gate on the qubits `0` and `3`
acts on the qubits `3` and `2`. -/
theorem specOp_zero_three (L : Op ℕ G) : (specOp (lineRoute 0 3) L 0).supp = {3, 2} := by
  have hr : lineRoute 0 3 = [(3, 2), (2, 1)] := rfl
  rw [hr]
  simp [specOp, swapAt, perm_zero]
  rfl

/-- **The spread of the line conversion is real**: for a gate on the qubits `0` and `3` with a
code block on the qubits `1, 2, 3`, the spectator of the first SWAP acts on two qubits of the
block. -/
theorem exists_spectator_two_in_block (L : Op ℕ G) :
    #((specOp (lineRoute 0 3) L 0).supp ∩ {1, 2, 3}) = 2 := by
  rw [specOp_zero_three]
  decide

/-- **A distance-3 code is not enough on one line** (Gottesman, p. 284): with the code block of the
3-bit repetition code on the qubits `1, 2, 3` in the logical state `0`, a single fault of the
spectator of the first SWAP of the line conversion of a gate on `0` and `3` (a faulty SWAP,
damaging the moving qubit and the qubit it passes) defeats majority decoding. -/
theorem exists_single_fault_maj_ne (L : Op ℕ (ZMod 2)) :
    ∃ e : ℕ → ZMod 2, SuppIn e ((specOp (lineRoute 0 3) L 0).supp : Set ℕ) ∧
      BitTower.maj 1 (fun i : Fin 3 => xor false (decide (e (i + 1) ≠ 0))) = true := by
  refine ⟨Pi.single 2 1 + Pi.single 3 1, fun q hq => ?_, ?_⟩
  · rw [specOp_zero_three] at hq
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at hq
    simp [hq.1, hq.2]
  · decide

end Spread

/-! ### The threshold on a single line -/

section Tower

variable {G Out : Type} [AddCommGroup G] [Fintype Out] [DecidableEq Out] (Loc₀ : Type)
  {m : ℕ → ℕ} (S : ∀ k, Fin (m k) → Gate2 ℕ G)

/-- The locations of the levels of a single-line tower. -/
def lineTowerLoc : ℕ → Type
  | 0 => Loc₀
  | k + 1 => BLoc (S k)

noncomputable instance lineTowerLoc.instFintype [Fintype Loc₀] :
    ∀ k, Fintype (lineTowerLoc Loc₀ S k)
  | 0 => ‹Fintype Loc₀›
  | k + 1 => inferInstanceAs (Fintype (BLoc (S k)))

instance lineTowerLoc.instDecidableEq [DecidableEq Loc₀] :
    ∀ k, DecidableEq (lineTowerLoc Loc₀ S k)
  | 0 => ‹DecidableEq Loc₀›
  | k + 1 => inferInstanceAs (DecidableEq (BLoc (S k)))

/-- **A tower on a single line of qubits**: the circuit `M₀` to be computed, and at level `k + 1`
the single-line conversion of a simulation `S k` of the level `k`. -/
noncomputable def lineTower (M₀ : NoisyCircuit Loc₀ Out) (obs : ℕ → (ℕ → G) → Out) :
    ∀ k, NoisyCircuit (lineTowerLoc Loc₀ S k) Out
  | 0 => M₀
  | k + 1 => (lineCircuit (S k) (obs k)).toNoisy

/-- **The threshold of a fault-tolerant protocol on a single line of qubits** (Gottesman,
Section 15.2.2, p. 284). Let every level `k + 1` of a tower be the single-line conversion (plain
SWAPs, nearest-neighbour gates on one line) of a simulation `S k` of the level `k`, and let the
spectator circuits of the simulations (the simulations whose gadgets contain the spectators, the
gadgets with a spread) have level reductions `R k` whose malignant sets are pairs of locations
of extended rectangles of at most `A₀` locations; with a distance-5 code this is what
`maj_eq_of_spread` gives, one spread fault per extended rectangle being corrected. Then the tower
tolerates every rate below `p_th = 1 / A₀.choose 2`. -/
theorem toleratesRate_lineTower [Finite Loc₀] [DecidableEq Loc₀] (M₀ : NoisyCircuit Loc₀ Out)
    (obs : ℕ → (ℕ → G) → Out)
    (R : ∀ k, LevelReduction (specCircuit (S k) (obs k)).toNoisy (lineTower Loc₀ S M₀ obs k))
    {A₀ : ℕ} (hA₀2 : 2 ≤ A₀) (E : ∀ k, lineTowerLoc Loc₀ S k → Finset (BLoc (S k)))
    (hE : ∀ k L, (R k).malignant L ⊆ (E k L).powersetCard 2) (hA₀ : ∀ k L, #(E k L) ≤ A₀)
    {I : Type*} [Fintype I] {p : ℝ} (hp : 0 ≤ p) (hlt : p < (A₀.choose 2 : ℝ)⁻¹) :
    ToleratesRate I (lineTower Loc₀ S M₀ obs) p :=
  haveI := Fintype.ofFinite Loc₀
  toleratesRate_of_refine_of_lt (lineTower Loc₀ S M₀ obs)
    (fun k => (specCircuit (S k) (obs k)).toNoisy) R (fun k => lineRefinement (S k) (obs k))
    hA₀2 le_rfl E hE hA₀ (fun k L => (card_fiber_lineRefinement _ _ L).le) hp
    (by simpa using hlt)

end Tower

end LineSpread
