/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.BornOperators

/-!
# The state after the factories

## Main statement

* `ConstantOverheadProtocol.sum_facState`: on every record the outputs of the factories are in a
  product state with the known correction and the error of each factory (`outAll`), and the
  probability is the product of the weights.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 2–7. The source does not state these lemmas.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule CSSTower
  STower MTower MagicRealize CDist DistillTower QCoh
open scoped ComplexOrder

namespace ConstantOverheadProtocol

section Factories

theorem ite_apply_zero {I : Type} {p : Prop} [Decidable p] (hp : ¬ p) (A : Matrix I I ℂ) (i j : I) :
    (if p then A else 0) i j = 0 := by rw [ite_eq_right hp]; rfl

theorem skprod_eq {L A : Type} [Fintype A] [DecidableEq A] (b had ph dg : L → Bool)
    (F : L → Fault) (P : List (L × Op A)) (m : L → Bool) : skprod b had ph dg F P m =
      (P.reverse.map fun x => skraus (b x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1)
        (m x.1)).prod := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P x ih => rw [skprod_snoc, ih]; simp


variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob]
  {S D a : ℕ} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
  {G : ∀ x, List (RGate (FacReg act Q D a x))} {k : ℕ} {pt : β → Fin D}
  {clk : JointClock G k pt} {Z : Type} [Fintype Z] [DecidableEq Z] {d : Z → RegLoc β Q Cp Cb S D}
  {Φ : Finset (Z ⊕ Σ x, FacLoc G k x)}

/-- The operators of all factories are the product of the Kraus operators of the factories. -/
theorem facProd_eq (s : FacRecord G k) (F : ∀ x, FacLoc G k x → Fault) (m : FacRecord G k) :
    ((facL G k).reverse.map (facOp G k s F m)).prod =
      piMat fun x => ((facC G k x).slice ((facC G k x).dec (s x))).krausOf (F x) (m x) := by
  classical
  have h1 : (facL G k).reverse = (univ : Finset ((Fin D × Fin a) ⊕ β)).toList.reverse.flatMap
      fun x => ((facC G k x).C.prog.map Prod.fst).reverse.map (Sigma.mk x) := by
    simp only [facL, List.reverse_flatMap, Function.comp_def, List.map_reverse, List.map_map]
  rw [h1]
  refine (prod_liftM_mk (fun x => ((facC G k x).C.prog.map Prod.fst).reverse) (fun x l =>
    skraus (((facC G k x).slice ((facC G k x).dec (s x))).basis l)
      (((facC G k x).slice ((facC G k x).dec (s x))).had l)
      (((facC G k x).slice ((facC G k x).dec (s x))).ph l)
      (((facC G k x).slice ((facC G k x).dec (s x))).dg l) ((facC G k x).C.opAt l) (F x l) (m x l))
    _ (List.nodup_reverse.2 (nodup_toList _))).trans ?_
  refine congrArg _ (funext fun x => ?_)
  rw [ite_eq_left (by simp)]
  refine Eq.trans ?_ (skprod_eq _ _ _ _ _ _ _).symm
  rw [← List.map_reverse, List.map_map]
  refine congrArg _ (List.map_congr_left fun p hp => ?_)
  have h2 : (facC G k x).C.opAt p.1 = p.2 := by
    exact (facC G k x).C.opAt_eq (List.mem_reverse.1 hp)
  simp only [Function.comp_apply, h2]

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Z] in
/-- **The state after the factories.** On every record the expectation value of an operator on the
outputs is the product of the weights times that in the product of the outputs. -/
theorem sum_facState (E : JointStrategy clk d Φ) (B : ∀ x, Branch (G x).get k k (inPart Φ x))
    (y : JointRecord G k Cp Cb)
    (M : Matrix (OutReg act Q D a → F2) (OutReg act Q D a → F2) ℂ) :
    (open Classical in ∑ m : FacRecord G k,
      if ∀ x, ((facC G k x).slice ((facC G k x).dec (y.1 x))).qrecord (E.fac y x) (m x) = y.1 x
        then trace (facState E y m * DistillTower.liftM (outPl G k) M) else 0) =
      ((∏ x, (B x).weight (E.fac y x) (y.1 x) : ℝ) : ℂ) *
        (star (outAll G (corO G k y.1) (errO E B y)) ⬝ᵥ
          (M *ᵥ outAll G (corO G k y.1) (errO E B y))) := by
  classical
  let ρ := fun x => (facC G k x).physState sigmaT (E.fac y x) (y.1 x)
  have h1 : (∑ m : FacRecord G k,
      if ∀ x, ((facC G k x).slice ((facC G k x).dec (y.1 x))).qrecord (E.fac y x) (m x) = y.1 x
        then facState E y m else 0) = piMat ρ := by
    refine Eq.trans (sum_congr rfl fun m _ => ?_) (sum_piMat fun x (i : FacLoc G k x → Bool) =>
      if ((facC G k x).slice ((facC G k x).dec (y.1 x))).qrecord (E.fac y x) i = y.1 x then
        ((facC G k x).slice ((facC G k x).dec (y.1 x))).krausOf (E.fac y x) i *
          MInj.embed (facC G k x).ι sigmaT *
            (((facC G k x).slice ((facC G k x).dec (y.1 x))).krausOf (E.fac y x) i)ᴴ else 0)
    have h2 : facState E y m = piMat fun x =>
        ((facC G k x).slice ((facC G k x).dec (y.1 x))).krausOf (E.fac y x) (m x) *
          MInj.embed (facC G k x).ι sigmaT *
            (((facC G k x).slice ((facC G k x).dec (y.1 x))).krausOf (E.fac y x) (m x))ᴴ := by
      rw [facState, facProd_eq, piMat_conjTranspose]
      exact (congrArg (· * _) (piMat_mul _ _)).trans (piMat_mul _ _)
    split_ifs with h
    · rw [h2]
      exact congrArg _ (funext fun x => (ite_eq_left (h x)).symm)
    · push Not at h
      obtain ⟨x, hx⟩ := h
      funext u v
      refine (prod_eq_zero (mem_univ x) ?_).symm
      exact ite_apply_zero hx _ _ _
  have h3 : ∀ x M, trace (ρ x * DistillTower.liftM (facC G k x).o M) =
      ((B x).weight (E.fac y x) (y.1 x) : ℂ) *
        (star (outS G (corO G k y.1) (errO E B y) x) ⬝ᵥ
          (M *ᵥ outS G (corO G k y.1) (errO E B y) x)) := fun x M => by
    have h4 := (B x).trace_physState (F := E.fac y x) (y.1 x) (fun l hl => E.fac_eq y x l
      fun h => hl (mem_filter.2 ⟨mem_univ _, h⟩)) M
    refine h4.trans ?_
    have h6 : pmat (toF ((B x).pauli (E.fac y x) (y.1 x)).1)
        (toF ((B x).pauli (E.fac y x) (y.1 x)).2) *ᵥ wordState (G x).get =
          outS G (corO G k y.1) (errO E B y) x := by
      unfold outS
      refine congrArg (· *ᵥ _) (congrArg₂ pmat ?_ ?_) <;> funext q <;> exact bf_add _ _
    rw [h6]
  have h5 := trace_piMat_mul_liftM (fun x => (facC G k x).oinj) h3 M
  rw [Complex.ofReal_prod]
  refine Eq.trans ?_ h5
  rw [← h1, Finset.sum_mul, trace_sum]
  refine sum_congr rfl fun m _ => ?_
  split_ifs
  · rfl
  · simp

end Factories

end ConstantOverheadProtocol
