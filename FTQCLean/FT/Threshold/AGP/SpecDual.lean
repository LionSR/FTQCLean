/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSDualEC
import FTQCLean.FT.Threshold.AGP.SwitchRates

/-!
# The dual of a one-block exRec

Conjugation by the transversal Hadamard exchanges the preparations and measurements of the two
bases, reverses every `CNOT` and exchanges the two pictures (AGP, arXiv:quant-ph/0504218, §8.1:
the analysis of `Z` errors is that of `X` errors in the dual circuit). The dual
`AGP.OneBlock.Spec.dual` of an exRec has the dual locations (`AGP.Op.dual`) in the same order, and
reads in each picture the features of the other. Its final state in one picture is the final state
of the exRec in the other, once the two flips of each `CNOT` fault are exchanged
(`AGP.OneBlock.Spec.final_dual`), so it has the same malignant sets of locations
(`AGP.OneBlock.Spec.isMalignant_dual`) and the same count of malignant pairs.

For the rest, measurement and preparation exRecs with switch locations, whose EC gadgets couple the
data block first to the `|0̄⟩` ancilla, the duals have EC gadgets that couple it first to the
`|+̄⟩` ancilla: up to the names of the ancilla blocks and the order of commuting locations, the EC
gadget `AGP.ecS` with the other order (`AGP.Compile.ecS_false_eq`, `AGP.Compile.run_ecS_dual`).
The counts of their malignant pairs are those of the originals (`AGP.OneBlock.card_restSDual` and
its companions); the dual of a measurement exRec measures in the other basis, the dual of a
preparation exRec prepares the other state.

**Scope restriction (switch location):** the instances are the exRecs of AGP's gadgets with a
switch location after every verification, not AGP's circuit.

## Main statements

* `AGP.OneBlock.Spec.final_dual`: the final states of the dual exRec.
* `AGP.OneBlock.Spec.isMalignant_dual`: **the dual exRec has the same malignant sets**.
* `AGP.OneBlock.Spec.card_malignantPairs_dual`: and the same count of malignant pairs.
* `AGP.OneBlock.card_restSDual`, `AGP.OneBlock.card_measSDual`, `AGP.OneBlock.card_prepSDual`:
  the counts for the duals of the exRecs with switch locations.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§8.1–8.3, Figs. 7,
11, 12; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Definition 14.7.
-/

namespace AGP

open Finset FrameCircuit

/-- The dual of a location is the location. -/
@[simp]
theorem Op.dual_dual (o : Op) : o.dual.dual = o := by
  cases o <;> rfl

/-- The other picture of the other picture. -/
@[simp]
theorem Pic.swap_swap (p : Pic) : p.swap.swap = p := by
  cases p <;> rfl

/-- The fault component of the dual of a location: the two flips of a `CNOT` exchanged, every
other component unchanged. -/
def Op.dualComp : Op → ℕ → ℕ
  | .cnot _ _, f => (if f.testBit 1 then 1 else 0) + (if f.testBit 0 then 2 else 0)
  | _, f => f

/-- The dual of the zero fault component is zero. -/
@[simp]
theorem Op.dualComp_zero (o : Op) : o.dualComp 0 = 0 := by
  cases o <;> rfl

/-- The two flips of a `CNOT` fault, exchanged, flip the two qubits exchanged. -/
theorem combine_dualComp (a b f : ℕ) :
    combine [b, a] ((if f.testBit 1 then 1 else 0) + (if f.testBit 0 then 2 else 0)) =
      combine [a, b] f := by
  simp only [combine_cons, combine_nil, Nat.testBit_shiftRight, Nat.xor_zero]
  cases f.testBit 0 <;> cases f.testBit 1 <;> simp +decide [Nat.xor_comm]

/-- **The steps of the dual of a location** in the other picture have the run of those of the
location, with the two flips of a `CNOT` fault exchanged. -/
theorem Op.run_steps_dual (o : Op) (l : ℕ) (p : Pic) {φ ψ : ℕ → ℕ}
    (h : ψ l = o.dualComp (φ l)) (s : ℕ) :
    run ψ (o.dual.steps l p.swap) s = run φ (o.steps l p) s := by
  cases o <;> cases p <;>
    simp only [Op.dual, Pic.swap, Op.steps, run_cons, run_nil, Step.apply, h, Op.dualComp,
      List.map_cons, List.map_nil, combine_dualComp]

/-- The dual of a list of locations in the other picture has the run of the list. -/
theorem run_stepsFrom_dual (p : Pic) (os : List Op) (l : ℕ) {φ ψ : ℕ → ℕ}
    (h : ∀ i (hi : i < os.length), ψ (l + i) = os[i].dualComp (φ (l + i))) (s : ℕ) :
    run ψ (stepsFrom p.swap l (os.map Op.dual)) s = run φ (stepsFrom p l os) s := by
  induction os generalizing l s with
  | nil => rfl
  | cons o os ih =>
    simp only [List.map_cons, stepsFrom, run_append]
    have h0 := h 0 (by simp)
    rw [Nat.add_zero] at h0
    rw [Op.run_steps_dual o l p h0 s]
    refine ih (l + 1) (fun i hi => ?_) _
    have := h (i + 1) (by simpa using hi)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- Steps without fault points run without the fault components. -/
theorem run_of_forall_lin {ss : List Step} (h : ∀ st ∈ ss, ∃ i t, st = .lin i t) (φ ψ : ℕ → ℕ)
    (s : ℕ) : run φ ss s = run ψ ss s := by
  induction ss generalizing s with
  | nil => rfl
  | cons st ss ih =>
    obtain ⟨i, t, rfl⟩ := h st List.mem_cons_self
    exact ih (fun st' hst' => h st' (List.mem_cons_of_mem _ hst')) _

namespace OneBlock

namespace Spec

variable (D : Spec)

/-- **The dual exRec**: the dual locations in the same order, and in each picture the features,
verifier fields and decision of the other picture. -/
def dual : Spec where
  w := D.w
  Q := D.Q
  pre := D.pre.map Op.dual
  post := D.post.map Op.dual
  feats p := D.feats p.swap
  nacc p := D.nacc p.swap
  fl p := D.fl p.swap

/-- The dual of the dual exRec is the exRec. -/
@[simp]
theorem dual_dual : D.dual.dual = D := by
  cases D
  simp only [dual, List.map_map, Pic.swap_swap]
  congr <;> simp [Function.comp_def]

/-- The dual exRec has the locations of the exRec. -/
theorem n_dual : D.dual.n = D.n := by
  simp [n, dual]

/-- The fault components of the dual exRec: the two flips of each `CNOT` exchanged. -/
def dualφ (φ : ℕ → ℕ) (l : ℕ) : ℕ :=
  ((D.pre ++ D.post).getD l (.restG 0)).dualComp (φ l)

/-- **The final state of the dual exRec** in the other picture is the final state of the exRec,
with the two flips of each `CNOT` fault exchanged. -/
theorem final_dual (p : Pic) (φ : ℕ → ℕ) (u : ℕ) :
    D.dual.final p.swap (D.dualφ φ) u = D.final p φ u := by
  have h1 : ∀ i (hi : i < D.pre.length),
      D.dualφ φ (0 + i) = D.pre[i].dualComp (φ (0 + i)) := by
    intro i hi
    rw [dualφ, List.getD_eq_getElem?_getD, Nat.zero_add, List.getElem?_append_left hi,
      List.getElem?_eq_getElem hi, Option.getD_some]
  have h2 : ∀ i (hi : i < D.post.length),
      D.dualφ φ (D.pre.length + i) = D.post[i].dualComp (φ (D.pre.length + i)) := by
    intro i hi
    rw [dualφ, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi, Option.getD_some]
  have hs : ∀ st ∈ snap D.Q D.w, ∃ i t, st = .lin i t := by
    simp [snap]
  simp only [final, steps, dual, List.length_map, run_append]
  rw [run_stepsFrom_dual p D.pre 0 h1, run_of_forall_lin hs (D.dualφ φ) φ,
    run_stepsFrom_dual p D.post _ h2]

/-- The dual exRec accepts the ancillas of a picture as the exRec does those of the other. -/
theorem accepts_dual (p : Pic) (s : ℕ) : D.dual.Accepts p s ↔ D.Accepts p.swap s :=
  Iff.rfl

/-- The dual rectangle is incorrect in a picture when the rectangle is in the other. -/
theorem fails_dual (p : Pic) (s : ℕ) : D.dual.Fails p s ↔ D.Fails p.swap s :=
  Iff.rfl

variable {D}

/-- A malignant set of the exRec is malignant for the dual exRec. -/
theorem IsMalignant.dual {S : Finset ℕ} (h : D.IsMalignant S) : D.dual.IsMalignant S := by
  obtain ⟨p, u, hu, φ, hφ, hA, hF⟩ := h
  refine ⟨p.swap, u, hu, D.dualφ φ, fun l hl => by simp [dualφ, hφ l hl], ?_⟩
  rw [final_dual, accepts_dual, fails_dual, Pic.swap_swap]
  exact ⟨hA, hF⟩

variable (D)

/-- **The dual exRec has the malignant sets of the exRec.** -/
theorem isMalignant_dual (S : Finset ℕ) : D.dual.IsMalignant S ↔ D.IsMalignant S :=
  ⟨fun h => by simpa using h.dual, IsMalignant.dual⟩

open scoped Classical in
/-- **The dual exRec has the malignant pairs of the exRec.** -/
theorem card_malignantPairs_dual (n : ℕ) :
    ((range n ×ˢ range n).filter fun q => q.1 < q.2 ∧ D.dual.IsMalignant {q.1, q.2}).card =
      ((range n ×ˢ range n).filter fun q => q.1 < q.2 ∧ D.IsMalignant {q.1, q.2}).card := by
  simp only [isMalignant_dual]

end Spec

/-! ### The duals of the exRecs with switch locations -/

open scoped Classical in
/-- The dual of the rest exRec with switch locations has `14 617` malignant pairs. -/
theorem card_restSDual :
    ((range 319 ×ˢ range 319).filter fun q =>
      q.1 < q.2 ∧ restSSpec.dual.IsMalignant {q.1, q.2}).card = 14617 := by
  rw [Spec.card_malignantPairs_dual, card_restS]

open scoped Classical in
/-- The duals of the measurement exRecs with switch locations have the malignant pairs of the
originals: `577` for the dual of the `X` measurement, `409` for that of the `Z` measurement. -/
theorem card_measSDual (x : Bool) :
    ((range 163 ×ˢ range 163).filter fun q =>
      q.1 < q.2 ∧ (measSSpec x).dual.IsMalignant {q.1, q.2}).card = if x then 577 else 409 := by
  rw [Spec.card_malignantPairs_dual]
  cases x
  · exact card_measSZ
  · exact card_measSX

open scoped Classical in
/-- The duals of the preparation exRecs with switch locations have the malignant pairs of the
originals: `3 648` for the dual of the `|+̄⟩` preparation, `4 152` for that of the `|0̄⟩`
preparation. -/
theorem card_prepSDual (plus : Bool) :
    ((range 220 ×ˢ range 220).filter fun q =>
      q.1 < q.2 ∧ (prepSSpec plus).dual.IsMalignant {q.1, q.2}).card =
      if plus then 3648 else 4152 := by
  rw [Spec.card_malignantPairs_dual]
  cases plus
  · exact card_prepS0
  · exact card_prepSP

/-- The dual of a measurement exRec with switch locations measures in the other basis. -/
theorem measSSpec_dual_post (x : Bool) : (measSSpec x).dual.post = (measSpec (!x)).post := by
  cases x <;> decide +kernel

/-- The dual of a preparation exRec with switch locations runs the preparation gadget of the
other state. -/
theorem prepSSpec_dual_pre (plus : Bool) :
    (prepSSpec plus).dual.pre = prepGadget (!plus) ++ tr switchOp := by
  cases plus <;> decide +kernel

end OneBlock

end AGP
