/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.ExRec.Shared146Base

/-!
# Theorem 14.6 with an environment shared by the gadgets: the simulating noise stays in the class

The noisy locations that Lemma 14.5 puts on the simulated circuit are decoded rectangles. When
the realization of the compiled circuit reaches the environment blocks through their
environments only, so do its decoded rectangles: the \*-decoder is a product over the blocks,
and the environments of the systems of a block sit in the syndrome register of the block. The
simulating realization of `CMCircuit.simView` is therefore in the class of the simulated
circuit with the same environment blocks, whose shared environment is the syndrome register of
these blocks.

## Main statements

* `HilbertMB.regOff_one`, `HilbertMB.regOff_zero`, `HilbertMB.RegOff.mul`: the operators leaving
  the registers of some blocks alone are closed under products.
* `CMCircuit.EnvRealization.regOff_pOp`: the Kraus operators of the paths of a realization of
  the class.
* `Compile.regOff_dconj`: decoding keeps the registers of the environment blocks alone.
* `SegLevel.rectOp_regOff`: the decoded rectangles.
* `CMCircuit.DecWitness.exists_envView` (Lemma 14.5 into the class).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.1, Section 14.4.2, Section 14.4.3, Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

section RegOff

variable {B Lb Eb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype Eb]
  [DecidableEq Eb]

omit [Fintype Lb] [Fintype Eb] in
-- SKEL unit=g14.s6_view size=S route=the slice of 1 is 1 or 0; Matrix.isSupportedOn_one
/-- The identity leaves every register alone. -/
theorem regOff_one (T : Finset B) :
    RegOff (1 : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) T := by
  sorry

omit [Fintype Lb] [DecidableEq Lb] [Fintype Eb] [DecidableEq Eb] in
/-- The zero operator leaves every register alone. -/
theorem regOff_zero (T : Finset B) :
    RegOff (0 : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) T :=
  fun _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

omit [DecidableEq Lb] [DecidableEq Eb] in
-- SKEL unit=g14.s6_view size=S route=a slice of M * N is a sum of products of slices
/-- The operators leaving the registers of the blocks of `T` alone are closed under products. -/
theorem RegOff.mul {M N : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ} {T : Finset B}
    (hM : RegOff M T) (hN : RegOff N T) : RegOff (M * N) T := by
  sorry

end RegOff

end HilbertMB

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C : CMCircuit n (B → Lb) M Out} {blk : Fin (n + 2) → Finset B}

-- SKEL unit=g14.s6_view size=S route=induction on the list; regOff_one, RegOff.mul, reg_off
/-- **The Kraus operators of the paths of a realization of the class leave the registers of the
environment blocks alone.** -/
theorem EnvRealization.regOff_pOp {En : Finset B} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F : Finset (Fin (n + 2))} (r : C.EnvRealization blk En Eb F) (l : List (Fin (n + 2)))
    (m : M) (p : r.toViewRealization.PIdx l) :
    HilbertMB.RegOff (r.toViewRealization.pOp l m p) En := by
  sorry

-- SKEL unit=g14.s6_view size=M route=simView; bad location: hop; good one: gate ⊗ A and hgate
/-- **Lemma 14.5 into the class with environment blocks**: if the decoded rectangles leave the
registers of the blocks of `En` alone, the ideal instruments of the circuit do not act on these
blocks, and the rectangles outside `Bd` are correct, the distribution `out` is the outcome
distribution of a realization of `C` with block-local faults seeing the selected gate, confined
to `Bd`, that reaches the blocks of `En` through their environments only. -/
theorem DecWitness.exists_envView [Fintype M] [DecidableEq M] [DecidableEq Out]
    {out : Out → ℝ} (w : DecWitness C blk out) (En : Finset B) (Bd : Finset (Fin (n + 2)))
    (hgate : C.GateLocal fun j => blk j \ En)
    (hop : ∀ j m p, HilbertMB.RegOff (w.R.op j m p) En) (h : ∀ j, j ∉ Bd → w.CorrectAt j) :
    ∃ r0 : C.AnyEnvRealization blk En Bd, r0.real.toViewRealization.out = out := by
  sorry

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip Compile

namespace Compile

variable {B B' W Lb Lb' Rb Eb : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
  [Fintype W] [DecidableEq W] [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb']
  [Fintype Rb] [DecidableEq Rb] [Fintype Eb] [DecidableEq Eb]
  (Q : BlockCode (W → Lb') Lb Rb) (eb : B' ≃ B × W) (e₀ : W → Eb)

-- SKEL unit=g14.s6_view size=L route=dconj_eq_conj_gDec; the decoder of a block is D ⊗ 1
/-- **Decoding keeps the registers of the environment blocks alone**: an operator on the
physical systems and their environments that does not act on the registers of the systems of
the blocks of `T` is, in decoded coordinates, an operator that does not act on the logical
registers of the blocks of `T`. -/
theorem regOff_dconj {X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ}
    {T : Finset B} (hX : RegOff X (univ.filter fun p => (eb p).1 ∈ T)) :
    RegOff (dconj Q eb e₀ X) T := by
  sorry

end Compile

namespace SegLevel

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)
  {En : Finset B} {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}

/-- **The decoded rectangles of a realization of the class leave the logical registers of the
environment blocks alone.** -/
theorem rectOp_regOff (r : C'.EnvRealization blk' (H.envSys En) Eb F') (e₀ : W → Eb)
    (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (d : M)
    (q : M × r.toViewRealization.PIdx (rectList H.e Λ Bd j)) :
    RegOff (H.rectOp r.toViewLocalRealization e₀ Bd j d q) En := by
  unfold rectOp
  split_ifs
  · exact regOff_dconj H.code H.eb e₀ (r.regOff_pOp _ _ _)
  · exact regOff_zero _

end SegLevel

end HilbertMB
