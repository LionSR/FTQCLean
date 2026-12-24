/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitHamiltonianModel
import FTQCLean.FT.Generic.KitKraus
import FTQCLean.FT.Noise.Hamiltonian

/-!
# The Hamiltonian noise model on circuits over any alphabet of gates

The model `HilbertMB.Kit.ACircuit.HamModel C H r` of a circuit `C` over a gate alphabet is the
general model `HamNoise.HamModel` of Definition 15.2 on the data of `C`, with terms continuous
during each time step. The statement is an equivalence that keeps the evolution of computer and
bath; the initial value of the cells is part of the data. With `HamNoise.HamModel.IsRegular` in
place of continuity the general model also covers circuits over an alphabet with a Hamiltonian
that is only integrable in time.

## Main definitions

* `HamNoise.kitData C b`: the data of a circuit over an alphabet, with the initial cells `b`.
* `HamNoise.ofKit C`: **the equivalence** of `HilbertMB.Kit.ACircuit.HamModel C H r` with the
  models on these data continuous during each time step.

## Main statements

* `HamNoise.ideal_kitData`: the ideal instrument of a location is that of its letter.
* `HamNoise.evolution_ofKit`: the evolutions agree.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308).
-/

open Matrix Finset

namespace HamNoise

open HilbertMB HilbertMB.Kit QHam CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B Mm Out : Type}
  [Fintype B] [DecidableEq B] (C : ACircuit A n B Mm Out)

/-- **The data of a circuit over an alphabet**, with the initial cells `b`: a location applies the
instrument of its letter for the parameter that the classical computer reads from the outcomes of
the earlier time steps. -/
noncomputable abbrev kitData (b : C.Rec) : Interface where
  X := C.Rec × (B → Lb)
  Loc := Fin (n + 2)
  prog := List.finRange (n + 2)
  Sys := B
  supp := C.blk
  P i := A.P (C.prog.sh i)
  O i := A.O (C.prog.sh i)
  Y i := Fin (A.ar (C.prog.sh i)) → Lb
  gate i := A.gate (C.prog.sh i)
  blank := b
  cell time i := (C.locCell time b i).mapCtl (C.selAt i)
  IsTerm _ _ := True
  coup time i := C.locAlg time b i
  Reads i S := ∀ o o' : C.Rec, (∀ j ∈ S, o j = o' j) → C.selAt i o = C.selAt i o'

/-- **The ideal instrument of a location is the Kraus family of its letter.** -/
theorem ideal_kitData (b : C.Rec) (i : Fin (n + 2)) (p : A.P (C.prog.sh i)) :
    (kitData C b).ideal i p = A.kraus (C.prog.sh i) p :=
  rfl

/-- A schedule respects the order of the locations exactly when it is monotone. -/
theorem pairwise_finRange_le_iff {N : ℕ} {time : Fin N → ℕ} :
    ((List.finRange N).Pairwise fun i j => time i ≤ time j) ↔ Monotone time := by
  refine ⟨fun h i j hij => ?_, fun h => (List.pairwise_lt_finRange N).imp fun hij => h hij.le⟩
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  · simpa using List.pairwise_iff_getElem.1 h i j (by simp) (by simp) hij

/-- A symmetric relation holds between distinct locations exactly when it holds between the
locations of the program. -/
theorem pairwise_finRange_iff {N : ℕ} {R : Fin N → Fin N → Prop} (hR : ∀ i j, R i j → R j i) :
    (List.finRange N).Pairwise R ↔ ∀ i j, i ≠ j → R i j := by
  refine ⟨fun h i j hij => ?_, fun h => (List.nodup_finRange N).imp fun hij => h _ _ hij⟩
  have : Std.Symm R := ⟨hR⟩
  exact h.forall (List.mem_finRange i) (List.mem_finRange j) hij

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℕ)

/-- **The Hamiltonian models of a circuit over an alphabet** (`HilbertMB.Kit.ACircuit.HamModel`)
are the models continuous during each time step on the data of the circuit, for some initial value
of the cells. -/
noncomputable def ofKit :
    C.HamModel H r ≃ (b : C.Rec) × {M : HamModel (kitData C b) H r // M.IsStepwise} where
  toFun M := ⟨M.blank,
    { steps := M.steps
      one_le_steps := M.one_le_steps
      time := M.time
      time_lt := M.time_lt
      time_sorted := pairwise_finRange_le_iff.2 M.time_mono
      disjoint := (pairwise_finRange_iff fun _ _ h e => (h e.symm).symm).2 M.disjoint
      causal := M.causal
      k := M.k
      k_isHermitian := M.k_isHermitian
      k_isTerm := fun _ _ _ => trivial
      k_ideal := fun i p a x y => by
        rw [cellDyson_eq_cellEvol (M.k_continuousOn i p)]
        exact M.k_ideal i p a x y
      HB := M.HB
      HB_isSelfAdjoint := M.HB_isSelfAdjoint
      hSB := M.hSB
      hSB_isSelfAdjoint := M.hSB_isSelfAdjoint
      cloc := M.cloc
      cloc_some := M.cloc_some
      cloc_none := M.cloc_none },
    { k_continuousOn := M.k_continuousOn
      HB_stepwise := M.HB_stepwise
      hSB_stepwise := M.hSB_stepwise }⟩
  invFun M :=
    { steps := M.2.val.steps
      one_le_steps := M.2.val.one_le_steps
      time := M.2.val.time
      time_lt := M.2.val.time_lt
      time_mono := pairwise_finRange_le_iff.1 M.2.val.time_sorted
      disjoint := (pairwise_finRange_iff fun _ _ h e => (h e.symm).symm).1 M.2.val.disjoint
      causal := M.2.val.causal
      blank := M.1
      k := M.2.val.k
      k_isHermitian := M.2.val.k_isHermitian
      k_continuousOn := M.2.property.k_continuousOn
      k_ideal := fun i p a x y => by
        rw [← cellDyson_eq_cellEvol (M.2.property.k_continuousOn i p)]
        exact M.2.val.k_ideal i p a x y
      HB := M.2.val.HB
      HB_isSelfAdjoint := M.2.val.HB_isSelfAdjoint
      HB_stepwise := M.2.property.HB_stepwise
      hSB := M.2.val.hSB
      hSB_isSelfAdjoint := M.2.val.hSB_isSelfAdjoint
      hSB_stepwise := M.2.property.hSB_stepwise
      cloc := M.2.val.cloc
      cloc_some := M.2.val.cloc_some
      cloc_none := M.2.val.cloc_none }
  left_inv _ := rfl
  right_inv _ := rfl

variable {C H r}

/-- **The evolution of computer and bath is the same.** -/
theorem evolution_ofKit (M : C.HamModel H r) :
    (ofKit C H r M).2.val.evolution = M.evolution := by
  rw [(ofKit C H r M).2.property.evolution_eq]
  have hHS : ∀ s, (ofKit C H r M).2.val.HS s = M.toSpan.HS s := fun s => by
    rw [HamModel.HS, SpanHam.HS]
    refine sum_congr rfl fun i _ => ?_
    rw [HamModel.term, Cell.op_mapCtl]
    rfl
  simp only [hHS]
  rfl

end HamNoise
