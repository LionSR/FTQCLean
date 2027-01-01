/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Scheduling.Prefix
import FTQCLean.FT.Generic.CoherentNoise.Register
import FTQCLean.FT.Generic.Scheduling.RegisterPlacement

/-!
# The runs of a circuit on registers, slice by slice

Gottesman, Definition 10.1 and Section 13.5. A circuit over an alphabet `A`, written on registers
with every system at the place `j₀` of its own register (`Kit.Prog.toReg`), performs on the places
`j₀` what the given circuit performs, and nothing on the unused places; a faulty location performs
any operator on the whole registers of its systems. Fix basis states `z` and `z'` of the unused
places: the block of an operator of a location between `z` and `z'` is an operator the location of
the given circuit may perform, with the same faults. So, from an arbitrary initial state, every
slice of a vector reached by the runs on registers, at a fixed basis state of the unused places, is
reached by the runs of the given circuit.

## Main statements

* `Kit.block_mem_locSp_toReg`: the blocks of the operators of a location on registers.
* `Kit.act_ops_toReg_le`: **the runs on registers, slice by slice.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 13.5.
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip CMCircuit Compile

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] [Inhabited Lb] {lam : Type} [Fintype lam]
  [DecidableEq lam] {A : Alphabet Lb} {V M : Type} [Fintype V] [DecidableEq V] {n : ℕ}
  (P : Prog A V M n) (j₀ : lam)

/-- **The blocks of the operators of a location on registers**, between two basis states of the
unused places, are operators of the location of the given circuit, with the same faults. -/
theorem block_mem_locSp_toReg {F : Prop} (i : Fin (n + 2)) (m : M) (v : A.Ov (P.sh i))
    {N : Matrix (V → lam → Lb) (V → lam → Lb) ℂ}
    (hN : N ∈ (locSp (A := A.reg lam) ((P.toReg j₀).sh i) F ((P.toReg j₀).sel i m) v).map
      (liftA ((P.toReg j₀).pos i)).toLinearMap) (z z' : V → Unused Lb j₀) :
    block (splitRegs V Lb j₀) N z z' ∈
      (locSp (P.sh i) F (P.sel i m) v).map (liftA (P.pos i)).toLinearMap := by
  by_cases hF : F
  · have h1 := (mem_locSp_map_iff_of_fault (A := A.reg lam) ((P.toReg j₀).pos i) hF _ v N).1 hN
    exact (mem_locSp_map_iff_of_fault (P.pos i) hF _ v _).2 (isSupportedOn_splitRegs h1 z z')
  · obtain ⟨G, hG, rfl⟩ := hN
    refine Submodule.span_induction (p := fun G _ => block (splitRegs V Lb j₀)
      ((liftA (Lb := lam → Lb) ((P.toReg j₀).pos i)).toLinearMap G) z z' ∈
        (locSp (P.sh i) F (P.sel i m) v).map (liftA (P.pos i)).toLinearMap) (fun G hG => ?_) ?_
      (fun G G' _ _ h h' => ?_) (fun c G _ h => ?_) hG
    · obtain ⟨o, ho, rfl⟩ := hG.resolve_left hF
      have h1 : (liftA (Lb := lam → Lb) ((P.toReg j₀).pos i)).toLinearMap
          ((A.reg lam).gate ((P.toReg j₀).sh i) ((P.toReg j₀).sel i m) o) =
            idleOp (splitRegs V Lb j₀) (lift (P.pos i) (A.gate (P.sh i) (P.sel i m) o)) :=
        lift_toReg P j₀ i m o
      rw [h1, block_idleOp]
      split_ifs
      · exact ⟨_, Submodule.subset_span (Or.inr ⟨o, ho, rfl⟩), rfl⟩
      · exact Submodule.zero_mem _
    · rw [map_zero]
      exact Submodule.zero_mem _
    · rw [map_add]
      exact Submodule.add_mem _ h h'
    · rw [map_smul]
      exact Submodule.smul_mem _ c h

/-- **The runs on registers, slice by slice**: from vectors whose slices at the basis states of the
unused places lie in `W`, the runs on registers reach vectors whose slices are reached from `W` by
the runs of the given circuit. -/
theorem act_ops_toReg_sliceSub (F : Fin (n + 2) → Prop) (v : ∀ i, A.Ov (P.sh i)) :
    ∀ (l : List (Fin (n + 2))) (m : M) (W : Submodule ℂ ((V → Lb) → ℂ)),
      act ((P.toReg j₀).data.ops F v l m) (sliceSub (splitRegs V Lb j₀) W) ≤
        sliceSub (splitRegs V Lb j₀) (act (P.data.ops F v l m) W)
  | [], m, W => by
    change act (1 : Submodule ℂ (Matrix (V → lam → Lb) (V → lam → Lb) ℂ)) _ ≤
      sliceSub _ (act (1 : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ)) W)
    rw [act_one, act_one]
  | i :: l, m, W => by
    change act ((P.toReg j₀).data.ops F v l (P.upd i m (v i)) *
      (locSp (A := A.reg lam) ((P.toReg j₀).sh i) (F i) ((P.toReg j₀).sel i m) (v i)).map
        (liftA ((P.toReg j₀).pos i)).toLinearMap) _ ≤ sliceSub _ (act (P.data.ops F v l
          (P.upd i m (v i)) * (locSp (P.sh i) (F i) (P.sel i m) (v i)).map
            (liftA (P.pos i)).toLinearMap) W)
    rw [← act_act, ← act_act]
    exact (act_mono le_rfl (act_sliceSub_le _ (fun N hN z z' =>
      block_mem_locSp_toReg P j₀ i m (v i) hN z z') W)).trans
        (act_ops_toReg_sliceSub F v l _ _)

/-- **The runs on registers from an arbitrary initial state, slice by slice.** -/
theorem act_ops_toReg_le (F : Fin (n + 2) → Prop) (v : ∀ i, A.Ov (P.sh i))
    (l : List (Fin (n + 2))) (m : M) :
    act ((P.toReg j₀).data.ops F v l m) ⊤ ≤
      sliceSub (splitRegs V Lb j₀) (act (P.data.ops F v l m) ⊤) := by
  have h : sliceSub (splitRegs V Lb j₀) (⊤ : Submodule ℂ ((V → Lb) → ℂ)) = ⊤ :=
    eq_top_iff.2 fun _ _ => (mem_sliceSub _).2 fun _ => Submodule.mem_top
  exact (act_mono le_rfl h.ge).trans (act_ops_toReg_sliceSub P j₀ F v l m ⊤)

end Kit

end HilbertMB
