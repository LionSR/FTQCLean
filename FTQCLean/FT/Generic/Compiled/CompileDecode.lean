/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.CompileBase
import FTQCLean.FT.ExRec.Hilbert.Memory.Sim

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
* `Compile.dconj_eq_conj_gDec`: decoding is conjugation by the product \*-decoder of the code
  with the environments in the syndrome registers, the systems regrouped block by block.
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

/-- **Grouping the sites into blocks keeps supports.** Let the sites `B'` be the sites `W` of
the blocks `B`, and let a configuration of a block, in `V`, be read on its sites through the
injective `f`. An operator on the sites supported on sites `T'` lying in the blocks of `T` is,
read block by block, supported on `T`. -/
theorem isSupportedOn_submatrix_group {B B' W V Y : Type} (eb : B' ≃ B × W) (f : V → W → Y)
    (hf : Function.Injective f) {Z : Matrix (B' → Y) (B' → Y) ℂ} {T' : Finset B'}
    {T : Finset B} (hT : ∀ p ∈ T', (eb p).1 ∈ T)
    (hZ : Matrix.IsSupportedOn (X := fun _ : B' => Y) Z T') :
    Matrix.IsSupportedOn (X := fun _ : B => V)
      (Z.submatrix (fun σ p => f (σ (eb p).1) (eb p).2) fun σ p => f (σ (eb p).1) (eb p).2)
      T := by
  refine ⟨fun σ τ ⟨b, hb, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · obtain ⟨w, hw⟩ : ∃ w, f (σ b) w ≠ f (τ b) w := by
      by_contra hc
      push Not at hc
      exact hne (hf (funext hc))
    have he : eb (eb.symm (b, w)) = (b, w) := eb.apply_symm_apply _
    refine hZ.1 _ _ ⟨eb.symm (b, w), fun hp => hb ?_, ?_⟩
    · simpa [he] using hT _ hp
    · change f (σ (eb (eb.symm (b, w))).1) (eb (eb.symm (b, w))).2 ≠
        f (τ (eb (eb.symm (b, w))).1) (eb (eb.symm (b, w))).2
      rw [he]
      exact hw
  · refine hZ.apply_eq (fun p hp => ?_) (fun p hp => ?_) fun p _ => ?_
    · simp only [h1 _ (hT p hp)]
    · simp only [h2 _ (hT p hp)]
    · by_cases hb : (eb p).1 ∈ T
      · simp only [h1 _ hb, h2 _ hb]
      · simp only [h3 _ hb, h4 _ hb]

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

/-- **Decoding is conjugation by the product \*-decoder of the code with environments**, the
register of the compiled circuit and its environments regrouped block by block. -/
theorem dconj_eq_conj_gDec (X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    dconj Q eb e₀ X = (Q.envExt (W → Eb) e₀).gDec B *
      X.submatrix (regE eb Lb' Eb) (regE eb Lb' Eb) * ((Q.envExt (W → Eb) e₀).gDec B)ᴴ := by
  have hX : X = (X.submatrix (regE eb Lb' Eb) (regE eb Lb' Eb)).submatrix (regE eb Lb' Eb).symm
      (regE eb Lb' Eb).symm := by
    simp [submatrix_submatrix]
  rw [dconj, wd]
  conv_lhs => rw [hX]
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

omit [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype W] [DecidableEq W]
  [Fintype Lb'] [DecidableEq Lb'] [Fintype Eb] [DecidableEq Eb] in
/-- **An operator on the systems of the blocks of `T`, regrouped block by block, is supported on
`T`.** -/
theorem isSupportedOn_submatrix_regE
    {X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ} {T' : Finset B'}
    {T : Finset B} (hT : ∀ p ∈ T', (eb p).1 ∈ T) (hX : IsBlockLocal X T') :
    Matrix.IsSupportedOn (X := fun _ : B => (W → Lb') × (W → Eb))
      (X.submatrix (regE eb Lb' Eb) (regE eb Lb' Eb)) T := by
  have hf : Function.Injective fun (v : (W → Lb') × (W → Eb)) (w : W) => (v.1 w, v.2 w) :=
    fun v v' h => Prod.ext (funext fun w => congrArg Prod.fst (congrFun h w))
      (funext fun w => congrArg Prod.snd (congrFun h w))
  exact isSupportedOn_submatrix_group eb _ hf hT hX

omit [DecidableEq B] in
/-- **Decoding sends the operators on the systems of the blocks of `T` to operators on the blocks
of `T` and their syndrome registers.** -/
theorem isBlockLocal_dconj {X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ}
    {T' : Finset B'} {T : Finset B} (hT : ∀ p ∈ T', (eb p).1 ∈ T) (hX : IsBlockLocal X T') :
    IsBlockLocal (dconj Q eb e₀ X) T := by
  classical
  rw [dconj_eq_conj_gDec]
  exact isBlockLocal_gDec_conj _ (isSupportedOn_submatrix_regE eb hT hX)

omit [Fintype B'] [DecidableEq B'] in
/-- **Encoding by the \*-decoder of the register of the compiled circuit**: the encoded operator
`gd† Ψ gd` is `D† Ψ D` for the product \*-decoder of the code, the physical systems grouped into
blocks. -/
theorem conjTranspose_gd_mul_mul_gd (Ψ : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ) :
    (gd Q eb)ᴴ * Ψ * gd Q eb =
      ((Q.gDec B)ᴴ * Ψ * Q.gDec B).submatrix (cur eb Lb').symm (cur eb Lb').symm := by
  ext σ τ
  simp only [gd, Matrix.mul_apply, submatrix_apply, conjTranspose_apply, id]

end Compile

open Compile

section Paths

variable {n : ℕ} {M Out R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- **The paths through a list of locations are trace preserving.** -/
private theorem sum_pOp_conjTranspose_mul_pOp {L : Type} [Fintype L] [DecidableEq L]
    {C : CMCircuit n L M Out} (r : C.ViewRealization R F) :
    ∀ (l : List (Fin (n + 2))) (m : M), ∑ p : r.PIdx l, (r.pOp l m p)ᴴ * r.pOp l m p = 1
  | [], _ => by
    change ∑ _p : Unit, (1 : Matrix (L × R) (L × R) ℂ)ᴴ * 1 = 1
    simp
  | x :: l, m => by
    change ∑ p : r.I x × r.PIdx l, (r.pOp l _ p.2 * r.op x (C.gate x m) p.1)ᴴ *
      (r.pOp l _ p.2 * r.op x (C.gate x m) p.1) = 1
    rw [Fintype.sum_prod_type, ← r.tp x m]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul]
    rw [sum_pOp_conjTranspose_mul_pOp r l, Matrix.mul_one]

/-- **A path through locations acting on the blocks of `T` acts on these blocks** and their
environments. -/
private theorem isBlockLocal_pOp_of_subset {B Lb Eb : Type} [Fintype B] [DecidableEq B]
    [Fintype Lb] [DecidableEq Lb] [Fintype Eb] [DecidableEq Eb] {C : CMCircuit n (B → Lb) M Out}
    {blk : Fin (n + 2) → Finset B} (r : C.ViewLocalRealization blk Eb F) {T : Finset B} :
    ∀ l : List (Fin (n + 2)), (∀ x ∈ l, blk x ⊆ T) → ∀ (m : M) (p : r.toViewRealization.PIdx l),
      IsBlockLocal (r.toViewRealization.pOp l m p) T
  | [], _, _, _ => MemTower.isBlockLocal_one' T
  | x :: l, h, m, p =>
    (isBlockLocal_pOp_of_subset r l (fun y hy => h y (List.mem_cons_of_mem x hy)) _ p.2).mul
      (Matrix.IsSupportedOn.mono (r.loc_local x m p.1) (h x List.mem_cons_self))

end Paths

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

/-- The initial state of the syndrome registers is positive semidefinite. -/
theorem env0_psd : (H.env0 r).PosSemidef :=
  (H.syn0_psd.kronecker r.env_psd).submatrix _

/-- The initial state of the syndrome registers has trace one. -/
theorem env0_trace : (H.env0 r).trace = 1 := by
  rw [env0, trace_submatrix_equiv, trace_kronecker, H.syn0_trace, r.env_trace, mul_one]

/-- **The decoded initial state** is the input of the simulated circuit with the syndromes
`env0`. -/
theorem dconj_initState [Fintype M'] [DecidableEq M'] :
    dconj H.code H.eb e₀ r.toViewRealization.toRealization.initState =
      C.inState ⊗ₖ H.env0 r := by
  set G := (H.code.envExt (W → Eb) e₀).gDec B
  set Ψ := C.inState ⊗ₖ H.syn0
  set ε := r.env.submatrix (cur H.eb Eb) (cur H.eb Eb)
  have h1 : r.toViewRealization.toRealization.initState.submatrix (regE H.eb Lb' Eb)
      (regE H.eb Lb' Eb) = Gᴴ * (Ψ ⊗ₖ ε).submatrix (EnvCode.eD B (W → Eb) Lb Rb)
        (EnvCode.eD B (W → Eb) Lb Rb) * G := by
    rw [BlockCode.conjTranspose_gDec_envExt_mul]
    ext σ τ
    change C'.inState (cur H.eb Lb' fun b => (σ b).1) (cur H.eb Lb' fun b => (τ b).1) *
        r.env (cur H.eb Eb fun b => (σ b).2) (cur H.eb Eb fun b => (τ b).2) =
      ((H.code.gDec B)ᴴ * Ψ * H.code.gDec B) (fun b => (σ b).1) (fun b => (τ b).1) *
        r.env (cur H.eb Eb fun b => (σ b).2) (cur H.eb Eb fun b => (τ b).2)
    rw [H.input_eq, conjTranspose_gd_mul_mul_gd, submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  have h2 : (Ψ ⊗ₖ ε).submatrix (EnvCode.eD B (W → Eb) Lb Rb) (EnvCode.eD B (W → Eb) Lb Rb) =
      C.inState ⊗ₖ H.env0 r := by
    ext ⟨x, q⟩ ⟨x', q'⟩
    exact mul_assoc _ _ _
  rw [dconj_eq_conj_gDec, h1, ← h2]
  simp only [← Matrix.mul_assoc]
  rw [BlockCode.gDec_unitary, Matrix.one_mul, Matrix.mul_assoc, BlockCode.gDec_unitary,
    Matrix.mul_one]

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

/-- The decoded rectangles are trace preserving. -/
theorem rectOp_tp [Fintype M] (j : Fin (n + 2)) (d : M) :
    ∑ q, (H.rectOp r e₀ Bd j d q)ᴴ * H.rectOp r e₀ Bd j d q = 1 := by
  have hd : ∀ X, (dconj H.code H.eb e₀ X)ᴴ * dconj H.code H.eb e₀ X =
      dconj H.code H.eb e₀ (Xᴴ * X) := fun X => by
    have hc : (dconj H.code H.eb e₀ X)ᴴ = dconj H.code H.eb e₀ Xᴴ := by
      simp only [dconj, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hc, dconj_mul]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (C.rep j (C.gate j d))
    (fun m _ hm => by simp [rectOp, hm]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [rectOp, ite_true, hd]
  simp only [dconj, ← Matrix.sum_mul, ← Matrix.mul_sum]
  rw [sum_pOp_conjTranspose_mul_pOp, Matrix.mul_one, wd_mul_conjTranspose]

/-- The decoded rectangle of `j` acts on the blocks of `j` and their syndrome registers. -/
theorem rectOp_local (j : Fin (n + 2)) (d : M)
    (q : M × r.toViewRealization.PIdx (rectList H.e Λ Bd j)) :
    IsBlockLocal (H.rectOp r e₀ Bd j d q) (Λ.blk j) := by
  have hfb : ∀ x ∈ rectList H.e Λ Bd j, H.fb x ⊆ Λ.blk j := by
    intro x hx
    simp only [rectList, movedList, gadList, keptList, List.mem_append, List.mem_filter,
      decide_eq_true_eq, List.mem_finRange, true_and] at hx
    rcases hx with (⟨_, k, hk, rfl⟩ | hg) | ⟨k, hk, rfl, _⟩
    · rw [H.fb_ec x k hk, Finset.singleton_subset_iff]
      exact Λ.lblk_cons k
    · exact H.fb_gad x j hg
    · rw [H.fb_ec x k hk, Finset.singleton_subset_iff]
      exact Λ.lblk_prod k
  unfold rectOp
  split_ifs
  · refine isBlockLocal_dconj H.code H.eb e₀
      (T' := Finset.univ.filter fun p => (H.eb p).1 ∈ Λ.blk j)
      (fun p hp => (Finset.mem_filter.1 hp).2) ?_
    refine isBlockLocal_pOp_of_subset r _ (fun x hx p hp => ?_) _ _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfb x hx (H.blk_sub x p hp)⟩
  · exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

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
