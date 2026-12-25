/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CodeCounting
import FTQCLean.Stabilizer.GraphState

/-!
# Local complementation of graph states

Gottesman's Chapter 20 ("Graph states", only titled in the 2026 draft); the library already has
graph states, their stabilizers, and the theorem that every stabilizer state is locally Clifford
equivalent to a graph state (`StabCode.exists_localClifford_eq_ofGraph` in
`FTQCLean.Stabilizer.GraphState`). This file adds the graph operation that generates local
Clifford equivalences between graph states.

The *local complement* `G * v` of a graph at a vertex `v` complements the subgraph induced by the
neighbourhood of `v` (`SimpleGraph.localComplement`); it is an involution
(`SimpleGraph.localComplement_localComplement`). The local Clifford operation
`√(-i X_v) ∏_{u ~ v} √(i Z_u)`, written with Hadamard and phase gates as `PauliAut.lcGate G v`,
acts on symplectic vectors by `x_v ↦ x_v + z_v` and `z_u ↦ z_u + x_u` for the neighbours `u`
(`PauliAut.lcGate_x_z`). It maps the generator `K_w` of the graph state of `G` to the generator
`K'_w` of `G * v` when `w` is not a neighbour of `v`, and to `K'_w K'_v` when it is, up to signs
(`StabCode.toSymp_graphGen_localComplement_mem`); the signs are fixed by a Pauli operator
(`StabCode.exists_inner_mapAut_eq_ofGraph`). Hence the graph states of `G` and `G * v` are
locally Clifford equivalent (`StabCode.exists_localClifford_ofGraph_localComplement`), and so are
the graph states of graphs related by any sequence of local complementations
(`StabCode.lcEquiv_ofGraph_of_reflTransGen`).

Sources: A. Bouchet, *Graphic presentations of isotropic systems*, J. Combin. Theory B 45 (1988);
M. Van den Nest, J. Dehaene and B. De Moor, *Graphical description of the action of local
Clifford transformations on graph states*, Phys. Rev. A 69, 022316 (2004), Theorem 2;
M. Hein, J. Eisert and H. J. Briegel, *Multiparty entanglement in graph states*, Phys. Rev. A
69, 062311 (2004); D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026
draft), Chapter 20 (titled only) and Section 5.3.

## Main definitions

* `SimpleGraph.localComplement`: the local complement `G * v`.
* `PauliAut.lcGate`: the local Clifford operation realizing it.
* `StabCode.LCEquiv`: local Clifford equivalence of stabilizers.

## Main statements

* `SimpleGraph.localComplement_adj_self`, `SimpleGraph.localComplement_adj_of_not_adj`,
  `SimpleGraph.localComplement_localComplement`.
* `PauliAut.lcGate_mem_localClifford`, `PauliAut.lcGate_x_z`.
* `StabCode.exists_inner_mapAut_eq_ofGraph`: fixing the signs of a graph state stabilizer.
* `StabCode.exists_localClifford_ofGraph_localComplement`: local complementation is a local
  Clifford equivalence.
* `StabCode.LCEquiv.refl`, `StabCode.LCEquiv.symm`, `StabCode.LCEquiv.trans`,
  `StabCode.lcEquiv_ofGraph_of_reflTransGen`, `StabCode.exists_lcEquiv_ofGraph_localComplement`.

## Not formalized

The converse theorem of Van den Nest, Dehaene and De Moor (locally Clifford equivalent graph
states have graphs related by a sequence of local complementations), Bouchet's polynomial
algorithm for deciding it, and the rules for Pauli measurements on graph states.
-/

open Matrix

namespace SimpleGraph

variable {ι : Type*}

/-- The *local complement* `G * v` of a simple graph at a vertex `v`: the neighbourhood of `v`
is complemented, every pair of distinct neighbours of `v` being joined exactly when it was not
joined in `G`; all other adjacencies are unchanged (Bouchet 1988; Van den Nest, Dehaene and
De Moor 2004). Two distinct vertices `a`, `b` are adjacent in `G * v` when they are adjacent in
`G` exactly if they are not both neighbours of `v`. -/
def localComplement (G : SimpleGraph ι) (v : ι) : SimpleGraph ι where
  Adj a b := a ≠ b ∧ (G.Adj a b ↔ ¬ (G.Adj v a ∧ G.Adj v b))
  symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by rw [G.adj_comm, and_comm]; exact h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (G : SimpleGraph ι) [DecidableRel G.Adj] [DecidableEq ι] (v : ι) :
    DecidableRel (G.localComplement v).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ (G.Adj a b ↔ ¬ (G.Adj v a ∧ G.Adj v b))))

theorem localComplement_adj {G : SimpleGraph ι} {v a b : ι} :
    (G.localComplement v).Adj a b ↔ a ≠ b ∧ (G.Adj a b ↔ ¬ (G.Adj v a ∧ G.Adj v b)) :=
  Iff.rfl

/-- Local complementation does not change the neighbourhood of `v`. -/
theorem localComplement_adj_self {G : SimpleGraph ι} {v u : ι} :
    (G.localComplement v).Adj v u ↔ G.Adj v u := by
  have hvv : ¬ G.Adj v v := G.loopless.irrefl v
  rw [localComplement_adj]
  constructor
  · rintro ⟨_, h⟩
    exact h.2 fun h' => hvv h'.1
  · intro h
    exact ⟨G.ne_of_adj h, ⟨fun _ h' => hvv h'.1, fun _ => h⟩⟩

/-- Local complementation does not change the adjacencies of a vertex outside the neighbourhood
of `v`. -/
theorem localComplement_adj_of_not_adj {G : SimpleGraph ι} {v a b : ι} (ha : ¬ G.Adj v a) :
    (G.localComplement v).Adj a b ↔ G.Adj a b := by
  rw [localComplement_adj]
  constructor
  · rintro ⟨_, h⟩
    exact h.2 fun h' => ha h'.1
  · intro h
    exact ⟨G.ne_of_adj h, ⟨fun _ h' => ha h'.1, fun _ => h⟩⟩

/-- **Local complementation is an involution**: `(G * v) * v = G`. -/
theorem localComplement_localComplement (G : SimpleGraph ι) (v : ι) :
    (G.localComplement v).localComplement v = G := by
  ext a b
  rw [localComplement_adj, localComplement_adj_self, localComplement_adj_self,
    localComplement_adj]
  by_cases hab : a = b
  · subst hab
    simp only [ne_eq, not_true_eq_false, false_and, false_iff]
    exact G.loopless.irrefl a
  · simp only [ne_eq, hab, not_false_eq_true, true_and]
    tauto

end SimpleGraph

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The local Clifford operation realizing local complementation at `v`:
`√(-i X_v) ∏_{u ~ v} √(i Z_u)` up to Pauli corrections, written as `H_v S_v H_v` on `v` and the
phase gate on each neighbour of `v`. On symplectic vectors it adds `z_v` to `x_v` and `x_u` to
`z_u` for every neighbour `u` of `v`. -/
def lcGate (G : SimpleGraph ι) [DecidableRel G.Adj] (v : ι) : PauliAut ι :=
  hadamardOn {v} * phaseGateOn {v} * hadamardOn {v} *
    phaseGateOn (Finset.univ.filter (G.Adj v))

theorem lcGate_mem_localClifford (G : SimpleGraph ι) [DecidableRel G.Adj] (v : ι) :
    lcGate G v ∈ localClifford ι :=
  mul_mem (mul_mem (mul_mem (hadamardOn_mem_localClifford _) (phaseGateOn_mem_localClifford _))
    (hadamardOn_mem_localClifford _)) (phaseGateOn_mem_localClifford _)

/-- The action of `lcGate G v` on the `X` and `Z` parts of a Pauli operator. -/
theorem lcGate_x_z (G : SimpleGraph ι) [DecidableRel G.Adj] (v : ι) (P : Pauli ι) (j : ι) :
    (lcGate G v P).x j = (if j = v then P.x v + P.z v else P.x j) ∧
      (lcGate G v P).z j = (if j = v then P.z v else
        if G.Adj v j then P.z j + P.x j else P.z j) := by
  simp only [lcGate, mul_apply]
  have hS := fun j => phaseGateOn_x_z (Finset.univ.filter (G.Adj v)) P j
  set P₁ := phaseGateOn (Finset.univ.filter (G.Adj v)) P
  have hH1 := fun j => hadamardOn_x_z {v} P₁ j
  set P₂ := hadamardOn {v} P₁
  have hS2 := fun j => phaseGateOn_x_z {v} P₂ j
  set P₃ := phaseGateOn {v} P₂
  have hH2 := fun j => hadamardOn_x_z {v} P₃ j
  have hvv : ¬ G.Adj v v := G.loopless.irrefl v
  by_cases hj : j = v
  · subst hj
    simp only [(hH2 j).1, (hH2 j).2, (hS2 j).1, (hS2 j).2, (hH1 j).1, (hH1 j).2, (hS j).1,
      (hS j).2, Finset.mem_singleton, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
      hvv]
  · simp only [(hH2 j).1, (hH2 j).2, (hS2 j).1, (hS2 j).2, (hH1 j).1, (hH1 j).2, (hS j).1,
      (hS j).2, Finset.mem_singleton, hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
      true_and]

end PauliAut

namespace StabCode

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Fixing the signs.** A stabilizer with the same classes as a graph state stabilizer is
mapped to it by conjugation with a `Z`-type Pauli operator. -/
theorem exists_inner_mapAut_eq_ofGraph (S : StabCode ι) (H : SimpleGraph ι) [DecidableRel H.Adj]
    (hS : S.hat = (ofGraph H).hat) :
    ∃ b : ι → F2, S.mapAut (PauliAut.inner (ofZ b)) = ofGraph H := by
  classical
  let b : ι → F2 := fun u => if graphGen H u ∈ S then 0 else 1
  refine ⟨b, ?_⟩
  let φ : PauliAut ι := PauliAut.inner (ofZ b)
  have hform : ∀ u : ι, Symp.form (ofZ b : Pauli ι).toSymp (graphGen H u).toSymp = b u := by
    intro u
    rw [GenPauli.toSymp_ofZ, Symp.form_apply]
    simp
  have hgen_mem : ∀ u : ι, graphGen H u ∈ S.mapAut φ := by
    intro u
    by_cases hu : graphGen H u ∈ S
    · have hb : b u = 0 := by simp [b, hu]
      have hfix : φ (graphGen H u) = graphGen H u :=
        PauliAut.inner_apply_of_form_eq_zero ((hform u).trans hb)
      rw [← hfix]
      exact map_mem_map hu
    · have hneg : -(graphGen H u) ∈ S := by
        have hor := S.mem_or_neg_mem_of_isHermitian (isHermitian_graphGen H u)
          (hS ▸ toSymp_mem_hat ((isBasis_graphGen_ofGraph H).isGeneratedBy.mem u))
        exact hor.resolve_left hu
      have hb : b u = 1 := by simp [b, hu]
      have hflip : φ (-(graphGen H u)) = graphGen H u := by
        rw [PauliAut.apply_neg, PauliAut.inner_apply_of_form_eq_one ((hform u).trans hb),
          neg_neg]
      rw [← hflip]
      exact map_mem_map hneg
  have hle : ofGraph H ≤ S.mapAut φ := by
    change (ofGraph H).toSubgroup ≤ (S.mapAut φ).toSubgroup
    rw [← (isBasis_graphGen_ofGraph H).isGeneratedBy, Subgroup.closure_le]
    rintro _ ⟨u, rfl⟩
    exact hgen_mem u
  have hhat : (ofGraph H).hat = (S.mapAut φ).hat := by
    refine Submodule.eq_of_le_of_finrank_eq (hat_mono hle) ?_
    change (ofGraph H).rank = (S.mapAut φ).rank
    rw [rank_mapAut]
    change (ofGraph H).rank = Module.finrank F2 S.hat
    rw [hS]
    rfl
  exact (eq_of_le_of_hat_le hle hhat.ge).symm

/-- The classes of the generators of the locally complemented graph state lie in the image of
the graph state under `lcGate`. -/
theorem toSymp_graphGen_localComplement_mem (G : SimpleGraph ι) [DecidableRel G.Adj] (v w : ι) :
    (graphGen (G.localComplement v) w).toSymp ∈
      ((ofGraph G).mapAut (PauliAut.lcGate G v)).hat := by
  have hmem : ∀ u, (PauliAut.lcGate G v (graphGen G u)).toSymp ∈
      ((ofGraph G).mapAut (PauliAut.lcGate G v)).hat := fun u =>
    toSymp_mem_hat (map_mem_map ((isBasis_graphGen_ofGraph G).isGeneratedBy.mem u))
  have hx := fun u j => (PauliAut.lcGate_x_z G v (graphGen G u) j).1
  have hz := fun u j => (PauliAut.lcGate_x_z G v (graphGen G u) j).2
  have hvv : ¬ G.Adj v v := G.loopless.irrefl v
  by_cases hw : G.Adj v w
  · -- `w` is a neighbour of `v`: the new generator is the image of `K_w K_v`.
    have hwv : w ≠ v := G.ne_of_adj hw |>.symm
    have heq : (graphGen (G.localComplement v) w).toSymp =
        (PauliAut.lcGate G v (graphGen G w)).toSymp +
          (PauliAut.lcGate G v (graphGen G v)).toSymp := by
      refine Symp.ext_xz ?_ ?_
      · funext j
        simp only [map_add, Pi.add_apply, GenPauli.x_toSymp, hx, graphGen_x, graphGen_z]
        by_cases hj : j = v
        · subst hj
          simp [hwv, G.adj_comm w j, hw, F2.add_self]
        · by_cases hjw : j = w
          · subst hjw; simp [hj]
          · simp [hj, hjw]
      · funext j
        simp only [map_add, Pi.add_apply, GenPauli.z_toSymp, hz, graphGen_x, graphGen_z]
        by_cases hj : j = v
        · subst hj
          have : (G.localComplement j).Adj w j := by
            rw [(G.localComplement j).adj_comm, SimpleGraph.localComplement_adj_self]
            exact hw
          simp [this, G.adj_comm w j, hw]
        · by_cases hjw : j = w
          · subst hjw
            simp [hj, hw, F2.add_self]
          · have hlc : (G.localComplement v).Adj w j ↔ (G.Adj w j ↔ ¬ G.Adj v j) := by
              rw [SimpleGraph.localComplement_adj]
              simp only [hw, true_and]
              exact ⟨fun h => h.2, fun h => ⟨Ne.symm hjw, h⟩⟩
            simp only [hj, ↓reduceIte, Pi.single_apply, hjw]
            by_cases h1 : G.Adj w j <;> by_cases h2 : G.Adj v j <;>
              simp [hlc, h1, h2, F2.add_self]
    rw [heq]
    exact add_mem (hmem w) (hmem v)
  · -- otherwise the new generator is the image of `K_w`.
    have heq : (graphGen (G.localComplement v) w).toSymp =
        (PauliAut.lcGate G v (graphGen G w)).toSymp := by
      refine Symp.ext_xz ?_ ?_
      · funext j
        simp only [GenPauli.x_toSymp, hx, graphGen_x, graphGen_z]
        by_cases hj : j = v
        · subst hj
          by_cases hwj : w = j
          · subst hwj; simp
          · simp [Ne.symm hwj, G.adj_comm w j, hw]
        · simp [hj]
      · funext j
        simp only [GenPauli.z_toSymp, hz, graphGen_x, graphGen_z]
        by_cases hwv : w = v
        · subst hwv
          by_cases hj : j = w
          · subst hj; simp
          · simp [hj, SimpleGraph.localComplement_adj_self]
        · have hlc : (G.localComplement v).Adj w j ↔ G.Adj w j :=
            SimpleGraph.localComplement_adj_of_not_adj hw
          by_cases hj : j = v
          · subst hj
            simp [hlc, G.adj_comm w j, hw]
          · by_cases hjw : j = w
            · subst hjw; simp [hj, hw]
            · simp [hj, hlc, hjw]
    rw [heq]
    exact hmem w

/-- **Local complementation is realized by a local Clifford operation** (Van den Nest, Dehaene and
De Moor 2004, Theorem 2; Hein, Eisert and Briegel 2004): the graph state of the local complement
`G * v` is obtained from the graph state of `G` by the local Clifford operation `lcGate G v`
followed by a Pauli correction. -/
theorem exists_localClifford_ofGraph_localComplement (G : SimpleGraph ι) [DecidableRel G.Adj]
    (v : ι) : ∃ φ : PauliAut ι, φ.IsLocalClifford ∧
      (ofGraph G).mapAut φ = ofGraph (G.localComplement v) := by
  set S := (ofGraph G).mapAut (PauliAut.lcGate G v)
  have hle : (ofGraph (G.localComplement v)).hat ≤ S.hat := by
    rw [(isBasis_graphGen_ofGraph _).isGeneratedBy.hat_eq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact toSymp_graphGen_localComplement_mem G v w
  have hhat : S.hat = (ofGraph (G.localComplement v)).hat := by
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    change (ofGraph _).rank = S.rank
    rw [rank_mapAut, rank_ofGraph, rank_ofGraph]
  obtain ⟨b, hb⟩ := exists_inner_mapAut_eq_ofGraph S (G.localComplement v) hhat
  refine ⟨PauliAut.inner (ofZ b) * PauliAut.lcGate G v, ?_, ?_⟩
  · exact PauliAut.isLocalClifford_mul (PauliAut.inner_mem_localClifford _)
      (PauliAut.lcGate_mem_localClifford G v)
  · rw [← mapAut_mul]
    exact hb

/-! ### Local Clifford equivalence -/

/-- Two stabilizers are *locally Clifford equivalent* when a local Clifford operation maps one to
the other. -/
def LCEquiv (S T : StabCode ι) : Prop :=
  ∃ φ : PauliAut ι, φ.IsLocalClifford ∧ S.mapAut φ = T

theorem LCEquiv.refl (S : StabCode ι) : LCEquiv S S :=
  ⟨1, PauliAut.isLocalClifford_one, mapAut_one_eq_self S⟩

theorem LCEquiv.symm {S T : StabCode ι} (h : LCEquiv S T) : LCEquiv T S := by
  obtain ⟨φ, hφ, rfl⟩ := h
  refine ⟨φ⁻¹, PauliAut.isLocalClifford_inv hφ, ?_⟩
  rw [mapAut_mul, inv_mul_cancel, mapAut_one_eq_self]

theorem LCEquiv.trans {S T U : StabCode ι} (h₁ : LCEquiv S T) (h₂ : LCEquiv T U) :
    LCEquiv S U := by
  obtain ⟨φ, hφ, rfl⟩ := h₁
  obtain ⟨ψ, hψ, rfl⟩ := h₂
  exact ⟨ψ * φ, PauliAut.isLocalClifford_mul hψ hφ, (mapAut_mul ψ φ _).symm⟩

/-- Locally Clifford equivalent stabilizers encode the same number of qubits. -/
theorem LCEquiv.numLogical_eq {S T : StabCode ι} (h : LCEquiv S T) :
    S.numLogical = T.numLogical := by
  obtain ⟨φ, _, rfl⟩ := h
  rw [numLogical_mapAut]

/-- The graph state stabilizer does not depend on the decidability instance of the adjacency. -/
theorem ofGraph_congr_inst (G : SimpleGraph ι) (i₁ i₂ : DecidableRel G.Adj) :
    @ofGraph ι _ _ G i₁ = @ofGraph ι _ _ G i₂ := by
  rw [Subsingleton.elim i₁ i₂]

/-- The graph states of a graph and of its local complement are locally Clifford equivalent. -/
theorem lcEquiv_ofGraph_localComplement (G : SimpleGraph ι) [DecidableRel G.Adj] (v : ι) :
    LCEquiv (ofGraph G) (ofGraph (G.localComplement v)) :=
  exists_localClifford_ofGraph_localComplement G v

/-- **Graphs related by a sequence of local complementations have locally Clifford equivalent
graph states** (Van den Nest, Dehaene and De Moor 2004). (The converse, that locally Clifford
equivalent graph states have graphs related by local complementations, is also their theorem; it
is not formalized here.) -/
theorem lcEquiv_ofGraph_of_reflTransGen {G H : SimpleGraph ι} [DecidableRel G.Adj]
    [DecidableRel H.Adj]
    (h : Relation.ReflTransGen (fun G₁ G₂ : SimpleGraph ι => ∃ v, G₂ = G₁.localComplement v) G H) :
    LCEquiv (ofGraph G) (ofGraph H) := by
  have key : ∀ K : SimpleGraph ι,
      Relation.ReflTransGen (fun G₁ G₂ : SimpleGraph ι => ∃ v, G₂ = G₁.localComplement v) G K →
      LCEquiv (ofGraph G) (@ofGraph ι _ _ K (Classical.decRel K.Adj)) := by
    intro K hK
    induction hK with
    | refl =>
      rw [ofGraph_congr_inst G (Classical.decRel G.Adj) ‹DecidableRel G.Adj›]
      exact LCEquiv.refl _
    | @tail K L _ hKL ih =>
      obtain ⟨v, rfl⟩ := hKL
      refine ih.trans ?_
      have h2 := @lcEquiv_ofGraph_localComplement ι _ _ K (Classical.decRel K.Adj) v
      rwa [ofGraph_congr_inst (K.localComplement v) _
        (Classical.decRel (K.localComplement v).Adj)] at h2
  convert key H h using 2

/-- Every stabilizer state is locally Clifford equivalent to a graph state, and then to the graph
state of every graph obtained from it by local complementations. -/
theorem exists_lcEquiv_ofGraph_localComplement (S : StabCode ι) (hS : S.numLogical = 0) :
    ∃ (G : SimpleGraph ι) (_ : DecidableRel G.Adj), LCEquiv S (ofGraph G) ∧
      ∀ v, LCEquiv S (ofGraph (G.localComplement v)) := by
  obtain ⟨φ, hφ, G, hG, h⟩ := exists_localClifford_eq_ofGraph S hS
  exact ⟨G, hG, ⟨φ, hφ, h⟩, fun v =>
    (show LCEquiv S (ofGraph G) from ⟨φ, hφ, h⟩).trans (lcEquiv_ofGraph_localComplement G v)⟩

end StabCode
