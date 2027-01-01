/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.Limits.BravyiKoenig

/-!
# Constant-depth local circuits are locality preserving

The Bravyi–König theorem is about logical gates implemented by constant-depth circuits of
geometrically local gates. This file shows that such a circuit is locality preserving in the
sense of `BravyiKoenig.IsLocal`, with the enlargement of a set of qubits to its neighbourhood of
radius `depth × gate diameter`, so the theorems of `FTQCLean.FT.Transversal.Limits.BravyiKoenig`
apply to it.

## Model

* A `BravyiKoenig.Gate` is a unitary supported on a set of qubits.
* A layer is a list of gates with pairwise disjoint supports; its unitary is their product
  (`BravyiKoenig.layerMat`). A circuit is a list of layers (`BravyiKoenig.circuitMat`).
* The qubits carry a distance `dist` (reflexive, symmetric, triangle inequality), and
  `BravyiKoenig.ball dist r S` is the set of qubits at distance at most `r` from `S`.

## Main results

* `BravyiKoenig.isLocal_gate`: a gate supported on `T` maps an operator supported on `S` to one
  supported on `S` if `S` and `T` are disjoint, and on `S ∪ T` otherwise.
* `BravyiKoenig.isLocal_layerMat`: a layer maps `S` into `S` together with the supports of the
  gates that meet `S`.
* `BravyiKoenig.isLocal_circuitMat`: a circuit of depth `D` whose gates have diameter at most `r`
  is locality preserving with the enlargement `ball dist (D * r)`.
* `BravyiKoenig.logicalLevel_two_of_circuit`: **Bravyi–König for circuits** — if the regions
  `A`, `B` and `ball (D r) Aᶜ ∩ ball (2 D r) Bᶜ` of a stabilizer code are correctable, every
  logical gate implemented by a depth-`D` circuit of gates of diameter at most `r` is a logical
  Clifford gate.

Source: S. Bravyi and R. König, *Classification of topologically protected gates for local
stabilizer codes*, Phys. Rev. Lett. 110, 170503 (2013), arXiv:1206.1609.
-/

open Matrix

namespace BravyiKoenig

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Enlargements -/

theorem IsLocal.mono {U : QubitOp ι} {e e' : Finset ι → Finset ι} (hU : IsLocal U e)
    (h : ∀ S, e S ⊆ e' S) : IsLocal U e' :=
  ⟨fun S => (hU.subset S).trans (h S), fun S A hA => (hU.conj S A hA).mono (h S),
    fun S A hA => (hU.conj' S A hA).mono (h S)⟩

/-- The product of locality-preserving unitaries is locality preserving. -/
theorem IsLocal.mul {U V : QubitOp ι} {e₁ e₂ : Finset ι → Finset ι} (hU : IsLocal U e₁)
    (hV : IsLocal V e₂) : IsLocal (U * V) fun S => e₁ (e₂ S) ∪ e₂ (e₁ S) := by
  refine ⟨fun S => (hV.subset S).trans ((hU.subset _).trans Finset.subset_union_left),
    fun S A hA => ?_, fun S A hA => ?_⟩
  · have h := hU.conj _ _ (hV.conj S A hA)
    rw [Matrix.conjTranspose_mul, show U * V * A * (Vᴴ * Uᴴ) = U * (V * A * Vᴴ) * Uᴴ by
      simp only [Matrix.mul_assoc]]
    exact h.mono Finset.subset_union_left
  · have h := hV.conj' _ _ (hU.conj' S A hA)
    rw [Matrix.conjTranspose_mul, show Vᴴ * Uᴴ * A * (U * V) = Vᴴ * (Uᴴ * A * U) * V by
      simp only [Matrix.mul_assoc]]
    exact h.mono Finset.subset_union_right

theorem isLocal_one : IsLocal (1 : QubitOp ι) id :=
  ⟨fun _ => subset_rfl, fun _ A hA => by simpa using hA, fun _ A hA => by simpa using hA⟩

/-! ### Gates and layers -/

/-- A gate: a unitary supported on a set of qubits. -/
structure Gate (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The unitary of the gate. -/
  mat : QubitOp ι
  /-- The qubits the gate acts on. -/
  supp : Finset ι
  unitary : mat ∈ Matrix.unitaryGroup (ι → F2) ℂ
  isSupportedOn : mat.IsSupportedOn supp

/-- The set `S` enlarged by the support `T` of a gate, if the gate meets it. -/
def gateEnl (T S : Finset ι) : Finset ι := if Disjoint S T then S else S ∪ T

omit [Fintype ι] in
theorem subset_gateEnl (T S : Finset ι) : S ⊆ gateEnl T S := by
  unfold gateEnl
  split_ifs
  exacts [subset_rfl, Finset.subset_union_left]

/-- **A gate is locality preserving.** -/
theorem isLocal_gate (g : Gate ι) : IsLocal g.mat (gateEnl g.supp) := by
  have hGG : g.mat * g.matᴴ = 1 := Unitary.mul_star_self_of_mem g.unitary
  have hGG' : g.matᴴ * g.mat = 1 := Unitary.star_mul_self_of_mem g.unitary
  refine ⟨subset_gateEnl g.supp, fun S A hA => ?_, fun S A hA => ?_⟩
  · unfold gateEnl
    split_ifs with h
    · have hc : g.mat * A = A * g.mat := g.isSupportedOn.commute_of_disjoint hA h.symm
      rwa [hc, Matrix.mul_assoc, hGG, Matrix.mul_one]
    · exact ((g.isSupportedOn.mono Finset.subset_union_right).mul
        (hA.mono Finset.subset_union_left)).mul
        (g.isSupportedOn.mono Finset.subset_union_right).conjTranspose
  · unfold gateEnl
    split_ifs with h
    · have hc : g.matᴴ * A = A * g.matᴴ :=
        g.isSupportedOn.conjTranspose.commute_of_disjoint hA h.symm
      rwa [hc, Matrix.mul_assoc, hGG', Matrix.mul_one]
    · exact ((g.isSupportedOn.mono Finset.subset_union_right).conjTranspose.mul
        (hA.mono Finset.subset_union_left)).mul (g.isSupportedOn.mono Finset.subset_union_right)

/-- The unitary of a layer: the product of its gates. -/
def layerMat : List (Gate ι) → QubitOp ι
  | [] => 1
  | g :: gs => g.mat * layerMat gs

/-- The set `S` together with the supports of the gates of the layer that meet it. -/
def touchSet : List (Gate ι) → Finset ι → Finset ι
  | [], S => S
  | g :: gs, S => (if Disjoint S g.supp then ∅ else g.supp) ∪ touchSet gs S

theorem mem_touchSet {gs : List (Gate ι)} {S : Finset ι} {i : ι} :
    i ∈ touchSet gs S ↔ i ∈ S ∨ ∃ g ∈ gs, ¬ Disjoint S g.supp ∧ i ∈ g.supp := by
  induction gs with
  | nil => simp [touchSet]
  | cons g gs ih =>
    simp only [touchSet, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]
    split_ifs with h
    · simp [h]
    · simp [h]
      tauto

theorem subset_touchSet (gs : List (Gate ι)) (S : Finset ι) : S ⊆ touchSet gs S :=
  fun _ hi => mem_touchSet.mpr (Or.inl hi)

/-- The supports of the gates of a layer are pairwise disjoint. -/
def IsLayer (gs : List (Gate ι)) : Prop := gs.Pairwise fun g h => Disjoint g.supp h.supp

/-- In a layer, a gate meets `touchSet` of the other gates only if it meets `S`. -/
theorem not_disjoint_of_touchSet {g : Gate ι} {gs : List (Gate ι)}
    (hg : ∀ h ∈ gs, Disjoint g.supp h.supp) {S : Finset ι}
    (hS : ¬ Disjoint (touchSet gs S) g.supp) : ¬ Disjoint S g.supp := by
  intro hd
  apply hS
  rw [Finset.disjoint_left]
  intro i hi hig
  rcases mem_touchSet.mp hi with hiS | ⟨h, hh, -, hih⟩
  · exact Finset.disjoint_left.mp hd hiS hig
  · exact Finset.disjoint_left.mp (hg h hh) hig hih

/-- **A layer is locality preserving**, with the enlargement `touchSet`. -/
theorem isLocal_layerMat : ∀ {gs : List (Gate ι)}, IsLayer gs → IsLocal (layerMat gs) (touchSet gs)
  | [], _ => isLocal_one
  | g :: gs, hgs => by
    rw [IsLayer, List.pairwise_cons] at hgs
    have ih := isLocal_layerMat hgs.2
    have hG := isLocal_gate g
    refine ⟨subset_touchSet _, fun S A hA => ?_, fun S A hA => ?_⟩
    · have h := hG.conj _ _ (ih.conj S A hA)
      rw [show layerMat (g :: gs) = g.mat * layerMat gs from rfl, Matrix.conjTranspose_mul,
        show g.mat * layerMat gs * A * ((layerMat gs)ᴴ * g.matᴴ) =
          g.mat * (layerMat gs * A * (layerMat gs)ᴴ) * g.matᴴ by simp only [Matrix.mul_assoc]]
      refine h.mono ?_
      unfold gateEnl
      split_ifs with hd
      · exact fun i hi => by
          simp only [touchSet, Finset.mem_union]
          exact Or.inr hi
      · have hgS := not_disjoint_of_touchSet hgs.1 hd
        intro i hi
        simp only [touchSet, hgS, ite_false, Finset.mem_union] at hi ⊢
        tauto
    · have h := ih.conj' _ _ (hG.conj' S A hA)
      rw [show layerMat (g :: gs) = g.mat * layerMat gs from rfl, Matrix.conjTranspose_mul,
        show (layerMat gs)ᴴ * g.matᴴ * A * (g.mat * layerMat gs) =
          (layerMat gs)ᴴ * (g.matᴴ * A * g.mat) * layerMat gs by simp only [Matrix.mul_assoc]]
      refine h.mono fun i hi => ?_
      unfold gateEnl at hi
      split_ifs at hi with hd
      · simp only [touchSet, hd, ite_true, Finset.empty_union]
        exact hi
      · simp only [touchSet, hd, ite_false, Finset.mem_union]
        rcases mem_touchSet.mp hi with hi | ⟨h', hh', hm, hih⟩
        · rcases Finset.mem_union.mp hi with hi | hi
          · exact Or.inr (subset_touchSet _ _ hi)
          · exact Or.inl hi
        · refine Or.inr (mem_touchSet.mpr (Or.inr ⟨h', hh', fun hd' => hm ?_, hih⟩))
          rw [Finset.disjoint_union_left]
          exact ⟨hd', (hgs.1 h' hh')⟩

/-! ### Distances and circuits -/

/-- A distance on the qubits: reflexive, symmetric and with the triangle inequality. -/
structure IsDist (dist : ι → ι → ℕ) : Prop where
  refl : ∀ i, dist i i = 0
  symm : ∀ i j, dist i j = dist j i
  triangle : ∀ i j k, dist i k ≤ dist i j + dist j k

/-- The qubits at distance at most `r` from the set `S`. -/
def ball (dist : ι → ι → ℕ) (r : ℕ) (S : Finset ι) : Finset ι :=
  Finset.univ.filter fun i => ∃ j ∈ S, dist i j ≤ r

variable {dist : ι → ι → ℕ}

omit [DecidableEq ι] in
theorem mem_ball {r : ℕ} {S : Finset ι} {i : ι} : i ∈ ball dist r S ↔ ∃ j ∈ S, dist i j ≤ r := by
  simp [ball]

omit [DecidableEq ι] in
theorem subset_ball (hd : IsDist dist) (r : ℕ) (S : Finset ι) : S ⊆ ball dist r S :=
  fun i hi => mem_ball.mpr ⟨i, hi, by rw [hd.refl]; exact Nat.zero_le r⟩

omit [DecidableEq ι] in
theorem ball_monotone (r : ℕ) : Monotone (ball dist r) := fun _ _ h _ hi => by
  obtain ⟨j, hj, hij⟩ := mem_ball.mp hi
  exact mem_ball.mpr ⟨j, h hj, hij⟩

omit [DecidableEq ι] in
theorem ball_ball (hd : IsDist dist) (a b : ℕ) (S : Finset ι) :
    ball dist a (ball dist b S) ⊆ ball dist (a + b) S := fun i hi => by
  obtain ⟨j, hj, hij⟩ := mem_ball.mp hi
  obtain ⟨k, hk, hjk⟩ := mem_ball.mp hj
  exact mem_ball.mpr ⟨k, hk, (hd.triangle i j k).trans (Nat.add_le_add hij hjk)⟩

/-- The gates of a layer have diameter at most `r`. -/
def HasDiam (dist : ι → ι → ℕ) (r : ℕ) (gs : List (Gate ι)) : Prop :=
  ∀ g ∈ gs, ∀ i ∈ g.supp, ∀ j ∈ g.supp, dist i j ≤ r

theorem touchSet_subset_ball (hd : IsDist dist) {r : ℕ} {gs : List (Gate ι)}
    (hr : HasDiam dist r gs) (S : Finset ι) : touchSet gs S ⊆ ball dist r S := fun i hi => by
  rcases mem_touchSet.mp hi with hi | ⟨g, hg, hgS, hig⟩
  · exact subset_ball hd r S hi
  · obtain ⟨j, hjS, hjg⟩ := Finset.not_disjoint_iff.mp hgS
    exact mem_ball.mpr ⟨j, hjS, hr g hg i hig j hjg⟩

/-- The unitary of a circuit: the product of its layers. -/
def circuitMat : List (List (Gate ι)) → QubitOp ι
  | [] => 1
  | L :: Ls => layerMat L * circuitMat Ls

/-- **A depth-`D` circuit of gates of diameter at most `r` is locality preserving** with the
enlargement to the ball of radius `D r`. -/
theorem isLocal_circuitMat (hd : IsDist dist) {r : ℕ} :
    ∀ {Ls : List (List (Gate ι))}, (∀ L ∈ Ls, IsLayer L ∧ HasDiam dist r L) →
      IsLocal (circuitMat Ls) (ball dist (Ls.length * r))
  | [], _ => by
    refine (isLocal_one : IsLocal (1 : QubitOp ι) id).mono fun S => ?_
    exact subset_ball hd _ S
  | L :: Ls, hLs => by
    have hL := (isLocal_layerMat (hLs L List.mem_cons_self).1).mono
      (touchSet_subset_ball hd (hLs L List.mem_cons_self).2)
    have ih := isLocal_circuitMat hd fun L' hL' => hLs L' (List.mem_cons_of_mem L hL')
    refine (hL.mul ih).mono fun S => Finset.union_subset ?_ ?_
    · refine (ball_ball hd _ _ S).trans (le_of_eq ?_)
      rw [List.length_cons, add_mul, one_mul, add_comm]
    · refine (ball_ball hd _ _ S).trans (le_of_eq ?_)
      rw [List.length_cons, add_mul, one_mul]

/-- **Bravyi–König for constant-depth local circuits.** Let `U` be the unitary of a circuit of
depth `D` whose gates have diameter at most `r`, implementing a logical gate of a stabilizer
code. If the regions `A`, `B` and `ball (D r) Aᶜ ∩ ball (2 D r) Bᶜ` are correctable, then `U`
acts on the code as a logical Clifford gate. -/
theorem logicalLevel_two_of_circuit (hd : IsDist dist) {r : ℕ} {S : StabCode ι}
    {Ls : List (List (Gate ι))} (hLs : ∀ L ∈ Ls, IsLayer L ∧ HasDiam dist r L)
    (hUl : IsLogical S.codeSpace (circuitMat Ls)) (A B : Finset ι) (hA : S.CorrectsErasure A)
    (hB : S.CorrectsErasure B)
    (hAB : S.CorrectsErasure (ball dist (Ls.length * r) (Finset.univ \ A) ∩
      ball dist (Ls.length * r) (ball dist (Ls.length * r) (Finset.univ \ B)))) :
    LogicalLevel S.codeSpace (logicalPaulis S) 2 (circuitMat Ls) :=
  logicalLevel_two_of_correctsErasure hUl (isLocal_circuitMat hd hLs) (ball_monotone _) A B hA
    hB hAB

/-- **Bravyi–König for constant-depth local circuits, one dimension.** If the regions `A` and
`ball (D r) Aᶜ` are correctable, the circuit acts on the code as a logical Pauli operator up to
phase. -/
theorem logicalLevel_one_of_circuit (hd : IsDist dist) {r : ℕ} {S : StabCode ι}
    {Ls : List (List (Gate ι))} (hLs : ∀ L ∈ Ls, IsLayer L ∧ HasDiam dist r L)
    (hUl : IsLogical S.codeSpace (circuitMat Ls)) (A : Finset ι) (hA : S.CorrectsErasure A)
    (hA' : S.CorrectsErasure (ball dist (Ls.length * r) (Finset.univ \ A))) :
    LogicalLevel S.codeSpace (logicalPaulis S) 1 (circuitMat Ls) :=
  logicalLevel_one_of_correctsErasure hUl (isLocal_circuitMat hd hLs) (ball_monotone _) A hA hA'

end BravyiKoenig
