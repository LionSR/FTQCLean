/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.JointLaw

/-!
# A forward recursion for the pruned interaction network

In a feedback circuit an atom's next contact is unknown when it leaves a
gate. Carry a function of the possible future endpoint on that atom. At
the next contact, evaluate the function and start a fresh one. A complete
dephasing discards the pending weight. The recursion equals the original
network product path by path, before any averaging.
-/

open Finset AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {κ : JointLaw A}

/-- A mask at the current intervention acts on the outgoing segment. -/
noncomputable def advanceWeight (g : Link → ℝ) (c : Conf A) (o : Op A) (j : A → F2)
    (w : A → Point → ℝ) (i : A) (p : Point) : ℝ :=
  if j i = 0 then (if i ∈ coupled o then g (c.pos i, p) else w i p) else 1

open scoped Classical in
/-- Product of the weights of surviving links, including incoming segments
with arbitrary endpoint-dependent weights `w`. -/
noncomputable def liveProduct (params : Params) (g : Link → ℝ) (w : A → Point → ℝ)
    (c : Conf A) (σ : List (Op A)) (R : List (MaskedLayer A)) : ℝ :=
  (∏ i, if intactFuture R i then w i (nextContact params c σ i) else 1) *
    ((wireNetwork params c σ R).map g).prod

theorem liveProduct_one (params : Params) (g : Link → ℝ) (c : Conf A) (σ : List (Op A))
    (R : List (MaskedLayer A)) :
    liveProduct params g (fun _ _ => 1) c σ R = ((wireNetwork params c σ R).map g).prod := by
  simp [liveProduct]

theorem liveProduct_nil (params : Params) (g : Link → ℝ) (w : A → Point → ℝ) (c : Conf A) :
    liveProduct params g w c [] [] = ∏ i, w i (c.pos i) := by
  simp [liveProduct, intactFuture, nextContact, wireNetwork]

/-- Close the segments meeting this pulse, then propagate the remaining weights. -/
theorem JointLaw.Records.liveProduct_cons (K : κ.Records params) (g : Link → ℝ)
    (hg : ∀ p, g (p, p) = 1) (w : A → Point → ℝ)
    (c : Conf A) (o : Op A) (j : A → F2) (r : List (Op A)) (R : List (MaskedLayer A)) :
    liveProduct params g w c (o :: r) (K.layer c o j :: R) =
      ((contacts c.pos o).map g).prod * (∏ i ∈ coupled o, w i (c.pos i)) *
        liveProduct params g (advanceWeight g c o j w) ((Machine params A).next c o) r R := by
  classical
  let p := nextContact params c (o :: r)
  let f (i : A) (P : Prop) := if P then w i (p i) else 1
  have h := SiteLaw.step_product c g hg o r f j (K.emits c o j) (K.mask_eq c o j) R
  refine h.trans ?_
  unfold liveProduct
  rw [mul_assoc, ← mul_assoc (∏ _i ∈ coupled o, _), ← univ_inter (coupled o),
    ← filter_mem_eq_inter, prod_filter, ← prod_mul_distrib]
  congr 2
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ coupled o <;> by_cases hj : j i = 0 <;>
    by_cases hf : intactFuture R i <;>
    simp [SiteLaw.wireStep, f, advanceWeight, p, nextContact, hi, hj, hf]

end AtomArray.Transport.PhaseNoise
