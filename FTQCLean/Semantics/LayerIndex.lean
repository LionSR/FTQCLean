/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Circuit.Core.Parallel

/-!
# Outcomes of layers with one gate and of onsite layers

A branch of a `QICLean` layer is a family of outcomes indexed by its cells and by its free sites.
For a layer with one gate the branches are the outcomes of the gate, and for an onsite layer they
are the families of one outcome per site.

## Main definitions

* `QuantumCircuit.Layer.singleIndexEquiv`: the branches of a layer with one gate.
* `QuantumCircuit.Layer.ofOnsiteIndexEquiv`: the branches of an onsite layer.

## Main statements

* `QuantumCircuit.Layer.forall_isTP_single`: a layer with one trace-preserving gate is
  trace-preserving.
* `QuantumCircuit.Layer.kraus_ofOnsite_eq_single`: a branch of an onsite layer with rank-one
  basis operators at every site is a rank-one basis operator.
-/

open Matrix ManyBody

namespace QuantumCircuit.Layer

variable {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
  {G : Finset S → (S → Type) → (S → Type) → Type 1} [GateFamily G] {X Y : S → Type}

/-- The branches of a layer with one gate are the outcomes of the gate. -/
def singleIndexEquiv [∀ s, DecidableEq (X s)] (b : Γ.Cell) (g : G (Γ.cell b) X X) :
    (single b g).Index ≃ GateFamily.Outcome g where
  toFun i := i.1 ⟨b, Finset.mem_singleton_self b⟩
  invFun o := (fun ⟨c, hc⟩ => by
    obtain rfl : c = b := Finset.mem_singleton.1 hc
    exact o, fun _ => ())
  left_inv i := Prod.ext (funext fun ⟨c, hc⟩ => by
    obtain rfl : c = b := Finset.mem_singleton.1 hc
    rfl) rfl
  right_inv _ := rfl

omit [Fintype S] in
/-- A layer with one trace-preserving gate is trace-preserving. -/
theorem forall_isTP_single [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] {ev : Interpretation G}
    (b : Γ.Cell) (g : G (Γ.cell b) X X)
    (h : KrausFamily.IsTP ⟨GateFamily.Outcome g, ev g⟩) :
    (single b g).Forall ev KrausFamily.IsTP := by
  refine ⟨fun ⟨c, hc⟩ => ?_, fun _ => (KrausFamily.isUnitary_single (one_mem _)).isTP⟩
  obtain rfl : c = b := Finset.mem_singleton.1 hc
  exact h

/-- The branches of an onsite layer are the families of one outcome per site. -/
def ofOnsiteIndexEquiv (o : (s : S) → KrausFamily (X s) (Y s)) :
    (ofOnsite (Γ := Γ) (G := G) o).Index ≃ ((s : S) → (o s).Index) where
  toFun i s := i.2 ⟨s, by simp [ofOnsite]⟩
  invFun j := (fun b => absurd b.property (Finset.notMem_empty _), fun s => j s.val)
  left_inv _ := Prod.ext (funext fun b => absurd b.property (Finset.notMem_empty _)) rfl
  right_inv _ := rfl

/-- If the operator at every site is the matrix unit `|y s⟩⟨x s|`, the operator of the branch is
the matrix unit `|y⟩⟨x|`. -/
theorem kraus_ofOnsite_eq_single [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)] (ev : Interpretation G)
    (o : (s : S) → KrausFamily (X s) (Y s)) (i : (ofOnsite (Γ := Γ) (G := G) o).Index)
    {y : Config Y} {x : Config X}
    (h : ∀ s, (o s).op (ofOnsiteIndexEquiv o i s) = Matrix.single (y s) (x s) 1) :
    (ofOnsite (Γ := Γ) (G := G) o).kraus ev i = Matrix.single y x 1 := by
  have hK : (ofOnsite (Γ := Γ) (G := G) o).kraus ev i =
      piKronecker fun s => Matrix.single (y s) (x s) 1 :=
    (kraus_ofOnsite ev o i).trans (congrArg _ (funext h))
  ext y' x'
  rw [hK, piKronecker_apply, Matrix.single_apply]
  simp_rw [Matrix.single_apply]
  rw [Fintype.prod_boole]
  exact if_congr (by simp only [funext_iff, forall_and]) rfl rfl

end QuantumCircuit.Layer
