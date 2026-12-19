/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitFT
import FTQCSkel.FT.Generic.KitLevel

/-!
# The gadgets inside the circuit compiled from a kit are the gadgets alone, placed

In a realization of the compiled circuit whose faulty locations act on the blocks of their
location and the environments of these, the Kraus operators of the locations of one gadget are
operators on the systems of the gadget and their environments, placed. They form a realization
of the gadget alone, with as many faulty locations, whose Kraus operators and outcomes along
the gadget are those of the compiled circuit.

## Main statements

* `Kit.place_mul`, `Kit.place_one`, `Kit.exists_place_of_isBlockLocal`: placement.
* `Kit.exists_alone_gad`, `Kit.exists_alone_ec`: the gadget of a location and the EC gadget of
  a link inside the compiled circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 10.10–10.18, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

section LiftPlace

variable {α β X : Type} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq X]

/-- The configurations of the systems `α` as those of their image in `β`. -/
private noncomputable def liftEquiv (ι : α ↪ β) : (α → X) ≃ ({b // b ∈ univ.map ι} → X) :=
  Equiv.arrowCongr (Equiv.ofBijective (fun a => ⟨ι a, mem_map_of_mem ι (mem_univ a)⟩)
    ⟨fun a a' h => ι.injective (congrArg Subtype.val h), fun ⟨b, hb⟩ => by
      obtain ⟨a, -, rfl⟩ := mem_map.1 hb
      exact ⟨a, rfl⟩⟩) (Equiv.refl X)

/-- An operator placed along an embedding is the operator placed on the image of the
embedding. -/
private theorem lift_eq_placeOn (ι : α ↪ β) (N : Matrix (α → X) (α → X) ℂ) :
    lift ι N = Matrix.placeOn (X := fun _ : β => X) (univ.map ι)
      (N.submatrix (liftEquiv ι).symm (liftEquiv ι).symm) := by
  ext σ τ
  rw [lift_apply, Matrix.placeOn_apply]
  simp only [mem_map, mem_univ, true_and, not_exists, submatrix_apply]
  rfl

end LiftPlace

section Place

variable {V V' E : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype E]
  [DecidableEq E]

/-- Placement is multiplicative. -/
theorem place_mul (ι : V ↪ V') (N N' : Matrix ((V → Lb) × (V → E)) ((V → Lb) × (V → E)) ℂ) :
    place ι (N * N') = place ι N * place ι N' := by
  simp only [place, lift_eq_placeOn, submatrix_mul_equiv, ← Matrix.placeOn_mul]

omit [DecidableEq V] [Fintype Lb] [Fintype E] in
/-- The identity placed is the identity. -/
theorem place_one (ι : V ↪ V') :
    place ι (1 : Matrix ((V → Lb) × (V → E)) ((V → Lb) × (V → E)) ℂ) = 1 := by
  simp only [place, lift_eq_placeOn, submatrix_one_equiv, Matrix.placeOn_one]

omit [DecidableEq V] [Fintype Lb] [Fintype E] in
/-- **A block-local operator is a placed operator.** -/
theorem exists_place_of_isBlockLocal (ι : V ↪ V')
    {X : Matrix ((V' → Lb) × (V' → E)) ((V' → Lb) × (V' → E)) ℂ} {S : Finset V'}
    (h : IsBlockLocal X S) (hS : S ⊆ univ.map ι) : ∃ N, X = place ι N := by
  obtain ⟨K, hK⟩ := Matrix.isSupportedOn_iff_exists_placeOn.1 (Matrix.IsSupportedOn.mono h hS)
  refine ⟨(K.submatrix (liftEquiv ι) (liftEquiv ι)).submatrix (BlockCode.pairEquiv V Lb E).symm
    (BlockCode.pairEquiv V Lb E).symm, ?_⟩
  have hX : X = (regroupOp X).submatrix (BlockCode.pairEquiv V' Lb E).symm
      (BlockCode.pairEquiv V' Lb E).symm := by
    ext x y
    simp [regroupOp]
  rw [hX, hK, place, lift_eq_placeOn]
  congr 2
  ext x y
  simp only [submatrix_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

end Place

variable {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] (K : Kit A W Sc Rb)
  [Inhabited Lb]
variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (K.nc C + 2))}
  (r : (K.compile C).cm.ViewLocalRealization (K.compile C).blk Eb F')

-- SKEL unit=g14.tk_cut size=L route=gadList j is the list of locE.symm (inl ⟨j, i⟩); the
--   instrument of the i-th of them at a memory with first component m.1 is the instrument of
--   the gadget alone placed along pos j × id; by loc_local and exists_place_of_isBlockLocal
--   its Kraus operators are placed operators N; take them as the realization of the gadget
--   alone (same Kraus indices, outcomes transported along the equality of shapes, any state of
--   the environments; tp and ideal by injectivity of placement); induction along the list with
--   place_mul, the scratch of the blocks of j following runMem of the gadget alone; the last
--   clause by fin_indep and vis_rep
/-- **The gadget of `j` inside a realization of the compiled circuit is the gadget alone,
placed** (Gottesman, Definitions 10.2, 10.5): there is a realization of the gadget of the shape
of `j` alone, for the parameter selected by the memory, with the environments of its systems,
as many faulty locations, locations acting on their systems, whose Kraus operators and outcomes
along the gadget are those of the realization of the compiled circuit, and whose visible
outcome is that of the decoded outcome of the gadget. -/
theorem exists_alone_gad (j : Fin (n + 2)) (m : M × (B → Sc)) :
    ∃ (F : Finset (Fin (K.ng (C.prog.sh j) + 2)))
      (rs : (K.gadC (C.prog.sh j) (C.prog.sel j m.1)).ViewRealization
        (Fin (A.ar (C.prog.sh j)) × W → Eb) F)
      (φ : r.toViewRealization.PIdx (gadList (K.ce C) j) ≃
        rs.PIdx (List.finRange (K.ng (C.prog.sh j) + 2)))
      (ψ : (K.compile C).cm.OPath (gadList (K.ce C) j) ≃
        (K.gadC (C.prog.sh j) (C.prog.sel j m.1)).OPath
          (List.finRange (K.ng (C.prog.sh j) + 2))),
      #F = nFaults F' (gadList (K.ce C) j) ∧
      (∀ i m' k, RegLocal (rs.op i ((K.gadC (C.prog.sh j) (C.prog.sel j m.1)).gate i m') k)
        ((K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).blk i)) ∧
      (∀ pth, r.toViewRealization.pOp (gadList (K.ce C) j) m pth =
        place ((C.prog.pos j).prodMap (Function.Embedding.refl W))
          (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c))
            (φ pth))) ∧
      (∀ pth, rs.pOut (List.finRange (K.ng (C.prog.sh j) + 2))
          (fun c => m.2 (C.prog.pos j c)) (φ pth) =
        ψ (r.toViewRealization.pOut (gadList (K.ce C) j) m pth)) ∧
      ∀ o, K.fin (C.prog.sh j) ((K.gadC (C.prog.sh j) (C.prog.sel j m.1)).runMem
          (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c)) (ψ o)) =
        A.vis (C.prog.sh j) (K.dlab C j o) := by
  sorry

-- SKEL unit=g14.tk_cut size=L route=as exists_alone_gad for the list of locE.symm (inr (k, i)),
--   the instruments read the scratch of the block of k only
/-- **The EC gadget of a link inside a realization of the compiled circuit is the EC gadget
alone, placed on the block of the link.** -/
theorem exists_alone_ec (k : Layout.ULink C.blk) (m : M × (B → Sc)) :
    ∃ (F : Finset (Fin (K.ne + 2))) (rs : K.ecC.ViewRealization (W → Eb) F)
      (φ : r.toViewRealization.PIdx (ecList (K.ce C) k) ≃
        rs.PIdx (List.finRange (K.ne + 2))),
      #F = nFaults F' (ecList (K.ce C) k) ∧
      (∀ i m' k', RegLocal (rs.op i (K.ecC.gate i m') k') (K.ec.blk i)) ∧
      ∀ pth, r.toViewRealization.pOp (ecList (K.ce C) k) m pth =
        place ⟨fun w => (k.val.2, w), Prod.mk_right_injective _⟩
          (rs.pOp (List.finRange (K.ne + 2)) (m.2 k.val.2) (φ pth)) := by
  sorry

end Kit

end HilbertMB
