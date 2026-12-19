/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.CompileBase
import FTQCLean.FT.ExRec.HilbertMemorySim

/-!
# A level compiled from gadgets: the decoded rectangles

The rectangles of a realization of a compiled level, conjugated by the \*-decoder of all the
blocks with the environments of a block in its syndrome register, are decoded rectangles of the
simulated circuit in the sense of `CMCircuit.DecRect` (Gottesman, Lemma 14.5 in the coordinates
of Section 14.4.2).

## Main definitions

* `SegLevel.canon`: a memory of the compiled circuit decoding to a given memory.
* `SegLevel.rectOp`, `SegLevel.rectLab`, `SegLevel.decRect`: the decoded rectangles of a
  realization for a truncation.
* `SegLevel.env0`: the initial state of the syndrome registers.

## Main statements

* `Compile.wd_mul_conjTranspose`, `Compile.conjTranspose_mul_wd`: the \*-decoder is unitary.
* `Compile.isBlockLocal_dconj`: decoding sends the operators on the systems of some blocks to
  operators on these blocks and their syndrome registers.
* `SegLevel.dconj_initState`: the decoded initial state is the input of the simulated circuit
  with the syndromes `env0`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.2, 14.3, Section 14.4.2, Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

namespace Compile

variable {B B' W Lb Lb' Rb Eb : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
  [Fintype W] [DecidableEq W] [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb']
  [Fintype Rb] [DecidableEq Rb] [Fintype Eb] [DecidableEq Eb]
  (Q : BlockCode (W → Lb') Lb Rb) (eb : B' ≃ B × W) (e₀ : W → Eb)

omit [DecidableEq B] in
/-- The \*-decoder of the compiled circuit is a coisometry. -/
theorem wd_mul_conjTranspose : wd Q eb e₀ * (wd Q eb e₀)ᴴ = 1 := by
  classical
  rw [wd, conjTranspose_submatrix, submatrix_mul_equiv, BlockCode.gDec_unitary, submatrix_id_id]

omit [DecidableEq B'] in
/-- The \*-decoder of the compiled circuit is an isometry. -/
theorem conjTranspose_mul_wd : (wd Q eb e₀)ᴴ * wd Q eb e₀ = 1 := by
  rw [wd, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    BlockCode.gDec_isometry, submatrix_one_equiv]

/-- Decoding is multiplicative. -/
theorem dconj_mul (X Y : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    dconj Q eb e₀ (X * Y) = dconj Q eb e₀ X * dconj Q eb e₀ Y := by
  unfold dconj
  calc wd Q eb e₀ * (X * Y) * (wd Q eb e₀)ᴴ
      = wd Q eb e₀ * X * (1 : Matrix _ _ ℂ) * (Y * (wd Q eb e₀)ᴴ) := by
        simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = wd Q eb e₀ * X * (wd Q eb e₀)ᴴ * (wd Q eb e₀ * Y * (wd Q eb e₀)ᴴ) := by
        rw [← conjTranspose_mul_wd Q eb e₀]
        simp only [Matrix.mul_assoc]

-- SKEL unit=g14.tc_decode size=M route=regroup block by block: wd is piKron of the block
--   decoders D ⊗ 1 up to regE, an operator supported on the systems of the blocks of T is
--   supported on T after grouping the systems by eb; conjugation by a piKron keeps the support
omit [DecidableEq B] in
/-- **Decoding sends the operators on the systems of the blocks of `T` to operators on the blocks
of `T` and their syndrome registers.** -/
theorem isBlockLocal_dconj {X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ}
    {T' : Finset B'} {T : Finset B} (hT : ∀ p ∈ T', (eb p).1 ∈ T) (hX : IsBlockLocal X T') :
    IsBlockLocal (dconj Q eb e₀ X) T := by
  sorry

end Compile

open Compile

namespace SegLevel

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
  (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) (Bd : Finset (Fin (n + 2)))

/-- A memory of the compiled circuit decoding to the memory `d`. -/
noncomputable def canon (d : M) : M' :=
  Function.surjInv H.mdec_surj d

theorem mdec_canon (d : M) : H.mdec (H.canon d) = d :=
  Function.surjInv_eq H.mdec_surj d

/-- **The initial state of the syndrome registers**: the syndromes of the encoded input and the
environments of the realization. -/
noncomputable def env0 : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ :=
  (H.syn0 ⊗ₖ r.env).submatrix (synE H.eb Rb Eb) (synE H.eb Rb Eb)

theorem env0_psd : (H.env0 r).PosSemidef :=
  (H.syn0_psd.kronecker r.env_psd).submatrix _

theorem env0_trace : (H.env0 r).trace = 1 := by
  rw [env0, trace_submatrix_equiv, trace_kronecker, H.syn0_trace, r.env_trace, mul_one]

-- SKEL unit=g14.tc_decode size=M route=input_eq; wd = (gDec of code ⊗ 1 on the environments)
--   regrouped, so wd (gdᴴ X gd ⊗ env) wdᴴ = X ⊗ env regrouped by gDec unitary; entrywise after
--   BlockCode.gDec_conj
/-- **The decoded initial state** is the input of the simulated circuit with the syndromes
`env0`. -/
theorem dconj_initState [Fintype M'] [DecidableEq M'] :
    dconj H.code H.eb e₀ r.toViewRealization.toRealization.initState =
      C.inState ⊗ₖ H.env0 r := by
  sorry

/-- The initial syndromes pass the `0`-filter of every block. -/
theorem place1_filt_mul_env0 (b : B) :
    BlockCode.place1 b ((H.code.envExt (W → Eb) e₀).filt 0) * H.env0 r = H.env0 r := by
  have h1 : BlockCode.place1 b ((H.code.envExt (W → Eb) e₀).filt 0) =
      (BlockCode.place1 b (H.code.filt 0) ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ)).submatrix
        (synE H.eb Rb Eb) (synE H.eb Rb Eb) := by
    ext x y
    have hc : ∀ c, Function.update (fun _ => (1 : Matrix (Rb × (W → Eb)) _ ℂ)) b
        ((H.code.envExt (W → Eb) e₀).filt 0) c =
        Function.update (fun _ => (1 : Matrix Rb Rb ℂ)) b (H.code.filt 0) c ⊗ₖ
          (1 : Matrix (W → Eb) (W → Eb) ℂ) := by
      intro c
      by_cases hcb : c = b
      · subst hcb
        simp [BlockCode.envExt_filt]
      · simp [hcb]
    have h1 : (1 : Matrix (B' → Eb) (B' → Eb) ℂ) (cur H.eb Eb fun c => (x c).2)
        (cur H.eb Eb fun c => (y c).2) = ∏ c, (1 : Matrix (W → Eb) (W → Eb) ℂ) (x c).2 (y c).2 := by
      rw [← EnvCode.one_apply_pi]
      exact congrFun (congrFun (submatrix_one_equiv (cur H.eb Eb)) _) _
    simp only [BlockCode.place1, piKron_apply, submatrix_apply, kroneckerMap_apply, hc]
    change _ = (∏ c, _) * (1 : Matrix (B' → Eb) (B' → Eb) ℂ) (cur H.eb Eb fun c => (x c).2)
      (cur H.eb Eb fun c => (y c).2)
    rw [h1, ← Finset.prod_mul_distrib]
    rfl
  rw [h1, env0, submatrix_mul_equiv, ← mul_kronecker_mul, H.syn0_filt, Matrix.one_mul]

section Rect

variable [DecidableEq M]

/-- **The Kraus operators of the decoded rectangle of `j`**, indexed by a memory of `C` and a
path through the rectangle: for the memory `d`, the decoded paths from the memory of the compiled
circuit chosen for the instrument that `d` selects at `j`. -/
noncomputable def rectOp (j : Fin (n + 2)) (d : M)
    (q : M × r.toViewRealization.PIdx (rectList H.e Λ Bd j)) :
    Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ :=
  if q.1 = C.rep j (C.gate j d) then
    dconj H.code H.eb e₀
      (r.toViewRealization.pOp (rectList H.e Λ Bd j) (H.canon q.1) q.2)
  else 0

/-- **The outcome reported by a Kraus operator of the decoded rectangle of `j`**: the decoded
outcome of its gadget. -/
noncomputable def rectLab (j : Fin (n + 2))
    (q : M × r.toViewRealization.PIdx (rectList H.e Λ Bd j)) : C.O j :=
  H.dlab j (CMCircuit.OPath.right C' (l₁ := movedList H.e Λ Bd j)
    (CMCircuit.OPath.left C' (l₂ := keptList H.e Λ Bd j)
      (r.toViewRealization.pOut (rectList H.e Λ Bd j) (H.canon q.1) q.2)))

-- SKEL unit=g14.tc_decode size=M route=only the paths with q.1 = rep contribute; the paths of a
--   list are trace preserving by induction on the list (ViewRealization.tp at each location);
--   dconj of a trace preserving family is trace preserving by wd unitary
/-- The decoded rectangles are trace preserving. -/
theorem rectOp_tp [Fintype M] (j : Fin (n + 2)) (d : M) :
    ∑ q, (H.rectOp r e₀ Bd j d q)ᴴ * H.rectOp r e₀ Bd j d q = 1 := by
  sorry

-- SKEL unit=g14.tc_decode size=M route=every location of the rectangle of j acts on blocks of
--   j: fb_gad for the gadget, fb_ec with lblk_prod and lblk_cons for the EC gadgets; products
--   of block-local operators; isBlockLocal_dconj with blk_sub
/-- The decoded rectangle of `j` acts on the blocks of `j` and their syndrome registers. -/
theorem rectOp_local (j : Fin (n + 2)) (d : M)
    (q : M × r.toViewRealization.PIdx (rectList H.e Λ Bd j)) :
    IsBlockLocal (H.rectOp r e₀ Bd j d q) (Λ.blk j) := by
  sorry

/-- **The decoded rectangles of a realization of a compiled level** for the truncation `Bd`
(Gottesman, Definitions 14.2, 14.3 and Lemma 14.5 in decoded coordinates). -/
noncomputable def decRect [Fintype M] : C.DecRect Λ.blk (Rb × (W → Eb)) where
  P j := M × r.toViewRealization.PIdx (rectList H.e Λ Bd j)
  op := H.rectOp r e₀ Bd
  lab := H.rectLab r Bd
  tp := H.rectOp_tp r e₀ Bd
  congr j m m' h := by
    funext q
    unfold rectOp
    rw [h]
  loc_local := H.rectOp_local r e₀ Bd

end Rect

end SegLevel

end HilbertMB
