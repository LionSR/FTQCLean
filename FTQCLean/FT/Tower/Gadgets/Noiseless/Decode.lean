/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Compile
import FTQCLean.FT.Tower.Gadgets.Noiseless.Run

/-!
# Noiseless simulation of one level of encoding from a simulation relation

The branch operator of the encoded circuit `G.compile C` is the product, in the time order of
`C`, of the branch operators of the rectangles (`Gadgets.locOp_compile`), and the decoder
`G.decode C` runs along the locations of `C`, reading the record of one rectangle at a time
(`Gadgets.decode_eq_run`). So the noiseless simulation of `C` by `G.compile C` (the hypothesis
`hlaw` of `Gadgets.levelReduces_compile_of_frame`) follows from a *simulation relation*
(`Gadgets.SimRel`) between the tracked frames of the decoder, the encoded vector and the
simulated vector, preserved by every rectangle: `Gadgets.SimRel.sum_decode_recLaw`.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218, §3 (correctness of rectangles: a
rectangle followed by the ideal decoder equals the ideal decoder followed by the ideal gate);
Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.1.3 and
Section 14.3.

## Main definitions

* `FTQCLean.Tower.Gadgets.rectOp`: the branch operator of a rectangle.
* `FTQCLean.Tower.Gadgets.frameStep`: one step of the decoder on the record of one rectangle.
* `FTQCLean.Tower.Gadgets.SimRel`: a simulation relation of one level of encoding.

## Main statements

* `FTQCLean.Tower.Gadgets.locOp_compile`, `FTQCLean.Tower.Gadgets.decode_eq_run`.
* `FTQCLean.Tower.Gadgets.SimRel.sum_decode_recLaw`: noiseless simulation from a simulation
  relation.
-/

open Finset Matrix

namespace FTQCLean.Tower

open Noiseless

namespace Gadgets

variable (G : Gadgets) {Out : Type} (C : Circ Out)

/-- The branch operator of the rectangle of `L` with record `x`: the branch operators of its
locations in time order. -/
noncomputable def rectOp (L : C.Loc) (x : G.RectLoc (C.frag.op L).kind → F2) :
    Matrix (G.EncQ C → F2) (G.EncQ C → F2) ℂ :=
  ((G.rectOrder (C.frag.op L).kind).map fun r =>
    instrMat (G.encOp C ⟨L, r⟩).instr (x r)).reverse.prod

/-- The record of the rectangle of `L` in a record of the encoded circuit. -/
def rectRec (s : G.EncLoc C → F2) (L : C.Loc) : G.RectLoc (C.frag.op L).kind → F2 :=
  fun r => s ⟨L, r⟩

theorem sigma_map_reverse_prod {α : Type} {β : α → Type} {M : Type} [Monoid M]
    (ℓ : List α) (f : ∀ a, List (β a)) (g : (Σ a, β a) → M) :
    ((ℓ.sigma f).map g).reverse.prod =
      (ℓ.map fun a => ((f a).map fun b => g ⟨a, b⟩).reverse.prod).reverse.prod := by
  induction ℓ with
  | nil => rfl
  | cons a ℓ ih => simp [List.sigma_cons, ih, Function.comp_def]

/-- **The branch operator of the encoded circuit** is the product of the branch operators of
the rectangles, in the time order of `C`. -/
theorem locOp_compile (s : G.EncLoc C → F2) :
    (G.compile C).frag.locOp s = listOp (fun L => G.rectOp C L (G.rectRec C s L)) C.frag.order :=
  sigma_map_reverse_prod C.frag.order _ fun l => instrMat (G.encOp C l).instr (s l)

/-- One step of the decoder on the record `x` of the rectangle of `L`, from the tracked frames
`f`: the tracked frames after the rectangle and the decoded outcome of `L`. -/
noncomputable def frameStep (L : C.Loc) (f : C.Q → Symp G.B F2)
    (x : G.RectLoc (C.frag.op L).kind → F2) : (C.Q → Symp G.B F2) × F2 :=
  let o := C.frag.op L
  let fin : Symp (Fin o.kind.arity × G.B) F2 := gatherFrame fun j => f (o.qubit j)
  let g : (G.gate o.kind).Loc → F2 := fun y => x (.inl y)
  let mid := G.track o.kind fin g
  let fout : Fin o.kind.arity → Symp G.B F2 := fun j =>
    if h : j.val < o.kind.outArity then
      G.ecTrack (blockFrame mid j) fun e => x (.inr (⟨j.val, h⟩, e))
    else blockFrame mid j
  (Function.extend o.qubit fout f, if o.kind.IsMeas then G.readout o.kind fin g else 0)

/-- **The decoder runs along the locations of `C`**, one rectangle at a time. -/
theorem decode_eq_run (s : G.EncLoc C → F2) :
    G.decode C s = (run (G.frameStep C) (G.rectRec C s) C.frag.order (fun _ => 0, fun _ => 0)).2 :=
  rfl

/-- The initial vector `|0…0⟩`. -/
noncomputable abbrev vac (Q : Type) [Fintype Q] : (Q → F2) → ℂ := Pi.single 0 1

/-- A *simulation relation* of one level of encoding for the circuit `C`: a relation
`Rel ℓ f c Φ ψ`, for the list `ℓ` of the locations still to come, between the tracked frames
`f` of the decoder, a weight `c`, a vector `Φ` of the encoded circuit and a vector `ψ` of `C`,
with weights `wt L f x` of the records of the rectangles, such that

* it holds initially, for all locations, the untracked frames, weight `1` and the initial
  vectors;
* the rectangle of the next location `L` with record `x` maps related vectors to related
  vectors, the encoded
  vector by its branch operator and the simulated one by the branch operator of `L` for the
  decoded outcome, multiplying the weight by `wt L f x`;
* at the end, related vectors have squared norms in the ratio of the weight;
* the weights of the records of a rectangle decoded to an outcome `b` sum to `1` whenever the
  branch operator of `L` for `b` is not zero.

This is the correctness of rectangles of Aliferis–Gottesman–Preskill (quant-ph/0504218, §3),
stated on the whole register. -/
structure SimRel where
  /-- The relation. -/
  Rel : List C.Loc → (C.Q → Symp G.B F2) → ℝ → ((G.EncQ C → F2) → ℂ) → ((C.Q → F2) → ℂ) →
    Prop
  /-- The weights of the records of the rectangles. -/
  wt : ∀ L : C.Loc, (C.Q → Symp G.B F2) → (G.RectLoc (C.frag.op L).kind → F2) → ℝ
  init : Rel C.frag.order (fun _ => 0) 1 (vac (G.EncQ C)) (vac C.Q)
  step : ∀ L ℓ f c Φ ψ x, Rel (L :: ℓ) f c Φ ψ →
    Rel ℓ (G.frameStep C L f x).1 (c * wt L f x) (G.rectOp C L x *ᵥ Φ)
      ((C.frag.op L).locMat (G.frameStep C L f x).2 *ᵥ ψ)
  vecNormSq_eq : ∀ f c Φ ψ, Rel [] f c Φ ψ → vecNormSq Φ = c * vecNormSq ψ
  sum_wt : ∀ L f b, (C.frag.op L).locMat b ≠ 0 →
    ∑ x with (G.frameStep C L f x).2 = b, wt L f x = 1

variable {G C}

/-- **Noiseless simulation from a simulation relation**: the ideal law of the records of
`G.compile C` decoded to `s₀` is the ideal law of `s₀` in `C`. This is the hypothesis `hlaw` of
`Gadgets.levelReduces_compile_of_frame`. -/
theorem SimRel.sum_decode_recLaw (R : G.SimRel C) (s₀ : C.Loc → F2) :
    ∑ s₁ with G.decode C s₁ = s₀, (G.compile C).frag.recLaw s₁ = C.frag.recLaw s₀ := by
  have hrun := sum_run (G.frameStep C) (fun L b => (C.frag.op L).locMat b) (G.rectOp C) R.wt
    R.Rel R.step R.vecNormSq_eq R.sum_wt C.frag.order C.frag.nodup _ _ _ _ R.init (fun _ => 0) s₀
    (fun _ _ => 0)
  have hall : agreeOff C.frag.order (fun _ _ => 0 : ∀ L : C.Loc,
      G.RectLoc (C.frag.op L).kind → F2) = univ :=
    eq_univ_of_forall fun s => mem_filter.2 ⟨mem_univ _, fun L hL => absurd (C.frag.mem_order L) hL⟩
  rw [hall, ite_eq_left fun L hL => absurd (C.frag.mem_order L) hL, one_mul] at hrun
  rw [Frag.recLaw_eq_vecNormSq]
  refine (Finset.sum_filter _ _).trans (Eq.trans ?_ hrun)
  refine Fintype.sum_equiv (Equiv.piCurry fun (L : C.Loc) (_ : G.RectLoc (C.frag.op L).kind) => F2)
    _ _ fun s => ?_
  have h1 := (G.compile C).frag.recLaw_eq_vecNormSq s
  have h2 := G.locOp_compile C s
  exact if_congr (by rw [decode_eq_run]; rfl) (h1.trans (by rw [h2]; rfl)) rfl

end Gadgets

end FTQCLean.Tower
