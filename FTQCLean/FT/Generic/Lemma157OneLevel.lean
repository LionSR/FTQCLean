/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157Level

/-!
# Lemma 15.7 for a general protocol: one level of the simulation

Gottesman, Section 15.8.3, Lemma 15.7. The circuit `C` is compiled with a kit of gadgets that is
fault tolerant for a code correcting `t` errors (Definition 10.5). Then every fault run of the
compiled circuit on a fault path `F'` is, after the \*-decoder of all blocks, a fault run of `C`
on the set of the bad locations of `F'` (Procedure 14.1), for every value of the syndromes: at
the good locations it performs the gate of `C`, and at the bad ones it may do anything.

## Main definitions

* `Kit.dvisC`: the decoded visible outcomes of a record of the compiled circuit.

## Main statements

* `Kit.seg_step`: the step of the segment of a location: its gadget and the EC gadgets after it.
* `Kit.slice_mem_runV`: **Lemma 15.7 for one level**, for every fault run and every value of the
  syndromes.
* `Kit.memL_compile_fst`: the decoded memory at the end of the compiled circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7, eqs. (15.62), (15.63); Definitions 10.5, 10.6; Procedure 14.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] {K : Kit A' A W Sc Rb}
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] {C : ACircuit A' n B M Out}

/-! ### Operators in sequence -/

section Maps

variable {Q : BlockCode (W → Lb) Lb' Rb}

/-- The operators of `S`, in decoded coordinates, map the states `I` to the states `J`. -/
def Maps (Q : BlockCode (W → Lb) Lb' Rb) (S : Submodule ℂ (Matrix (B × W → Lb) (B × W → Lb) ℂ))
    (I J : Submodule ℂ ((B → Lb') × (B → Rb) → ℂ)) : Prop :=
  ∀ N ∈ S, ∀ x ∈ I, bdec Q N *ᵥ x ∈ J

theorem Maps.one (I : Submodule ℂ ((B → Lb') × (B → Rb) → ℂ)) :
    Maps Q (1 : Submodule ℂ (Matrix (B × W → Lb) (B × W → Lb) ℂ)) I I := by
  intro N hN x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hN
  have h1 : bdec Q (algebraMap ℂ (Matrix (B × W → Lb) (B × W → Lb) ℂ) a) = a • 1 := by
    rw [Algebra.algebraMap_eq_smul_one, bdec, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, gd_unitary]
  rw [h1, smul_mulVec, one_mulVec]
  exact I.smul_mem _ hx

theorem Maps.mul {S₁ S₂ : Submodule ℂ (Matrix (B × W → Lb) (B × W → Lb) ℂ)}
    {I₁ I₂ I₃ : Submodule ℂ ((B → Lb') × (B → Rb) → ℂ)} (h₂ : Maps Q S₂ I₂ I₃)
    (h₁ : Maps Q S₁ I₁ I₂) : Maps Q (S₂ * S₁) I₁ I₃ := by
  intro N hN x hx
  induction hN using Submodule.mul_induction_on' with
  | mem_mul_mem N₂ hN₂ N₁ hN₁ =>
    rw [bdec_mul, ← mulVec_mulVec]
    exact h₂ N₂ hN₂ _ (h₁ N₁ hN₁ x hx)
  | add N _ N' _ h h' =>
    have h1 : bdec Q (N + N') = bdec Q N + bdec Q N' := by
      simp only [bdec, Matrix.mul_add, Matrix.add_mul]
    rw [h1, Matrix.add_mulVec]
    exact I₃.add_mem h h'

/-- **The vectors reached from the vectors `V` by the operators of `S`.** -/
def act {X : Type} [Fintype X] (S : Submodule ℂ (Matrix X X ℂ)) (V : Submodule ℂ (X → ℂ)) :
    Submodule ℂ (X → ℂ) :=
  Submodule.map₂ (Matrix.mulVecBilin ℂ ℂ) S V

theorem mem_act {X : Type} [Fintype X] {S : Submodule ℂ (Matrix X X ℂ)} {V : Submodule ℂ (X → ℂ)}
    {N : Matrix X X ℂ} {x : X → ℂ} (hN : N ∈ S) (hx : x ∈ V) : N *ᵥ x ∈ act S V :=
  Submodule.apply_mem_map₂ _ hN hx

theorem act_le {X : Type} [Fintype X] {S : Submodule ℂ (Matrix X X ℂ)}
    {V J : Submodule ℂ (X → ℂ)} : act S V ≤ J ↔ ∀ N ∈ S, ∀ x ∈ V, N *ᵥ x ∈ J :=
  Submodule.map₂_le

theorem act_mono {X : Type} [Fintype X] {S S' : Submodule ℂ (Matrix X X ℂ)}
    {V V' : Submodule ℂ (X → ℂ)} (hS : S ≤ S') (hV : V ≤ V') : act S V ≤ act S' V' :=
  Submodule.map₂_le_map₂ hS hV

/-- The operators of `T` followed by those of `S`. -/
theorem act_act {X : Type} [Fintype X] [DecidableEq X] (S T : Submodule ℂ (Matrix X X ℂ))
    (V : Submodule ℂ (X → ℂ)) : act S (act T V) = act (S * T) V := by
  refine le_antisymm (act_le.2 fun N hN y hy => ?_) (act_le.2 fun N hN x hx => ?_)
  · have h : act T V ≤ (act (S * T) V).comap N.mulVecLin := act_le.2 fun N' hN' x hx => by
      change N *ᵥ (N' *ᵥ x) ∈ act (S * T) V
      rw [mulVec_mulVec]
      exact mem_act (Submodule.mul_mem_mul hN hN') hx
    exact h hy
  · induction hN using Submodule.mul_induction_on' with
    | mem_mul_mem N₁ hN₁ N₂ hN₂ =>
      rw [← mulVec_mulVec]
      exact mem_act hN₁ (mem_act hN₂ hx)
    | add N _ N' _ h h' =>
      rw [add_mulVec]
      exact Submodule.add_mem _ h h'

/-- The vectors reached from one vector. -/
theorem act_span_singleton {X : Type} [Fintype X] (S : Submodule ℂ (Matrix X X ℂ))
    (x : X → ℂ) :
    act S (Submodule.span ℂ {x}) = S.map ((Matrix.mulVecBilin ℂ ℂ).flip x) :=
  Submodule.map₂_span_singleton_eq_map_flip _ _ _

/-- An operator on some systems after all operators on these systems. -/
theorem lift_mem_act {α X : Type} [Fintype α] [DecidableEq α] [Fintype X] [DecidableEq X]
    (pos : α ↪ B) {S : Submodule ℂ (Matrix (α → X) (α → X) ℂ)} (hS : S = ⊤)
    (N : Matrix (α → X) (α → X) ℂ) {V : Submodule ℂ ((B → X) → ℂ)} {w : (B → X) → ℂ}
    (hw : w ∈ act (S.map (liftA pos).toLinearMap) V) :
    lift pos N *ᵥ w ∈ act (S.map (liftA pos).toLinearMap) V := by
  subst hS
  have h : act (Submodule.map (liftA pos).toLinearMap ⊤) V ≤
      (act (Submodule.map (liftA pos).toLinearMap ⊤) V).comap (lift pos N).mulVecLin :=
    act_le.2 fun N' hN' x hx => by
      obtain ⟨Y, -, rfl⟩ := hN'
      change lift pos N *ᵥ (lift pos Y *ᵥ x) ∈ act _ V
      rw [mulVec_mulVec, ← lift_mul]
      exact mem_act ⟨N * Y, trivial, rfl⟩ hx
  exact h hw

end Maps

variable [DecidableEq Out] [Inhabited Lb] {t : ℕ} {F' : Finset (Fin (K.nc C + 2))}
  {D : Finset (Fin (n + 2))} (hD : Covers K C t F' D) (hec : K.ECFT t)
  (hK : ∀ j p, j ∉ D → K.GadFTAt t (C.prog.sh j) p ∨
    #(gF K C F' j) = 0 ∧ K.GadFT0 t (C.prog.sh j) p)
  (v : ∀ x, A.Ov ((K.cdata C).sh x))

include hD hec in
/-- The EC gadgets after `j`. -/
theorem maps_ecs (j : Fin (n + 2)) {V : Submodule ℂ ((B → Lb') → ℂ)}
    (hV : j ∈ D → ∀ (N : Matrix (Fin (A'.ar (C.prog.sh j)) → Lb') _ ℂ), ∀ w ∈ V,
      lift (C.prog.pos j) N *ᵥ w ∈ V) (m : M × (B → Sc)) :
    ∀ c ≤ A'.ar (C.prog.sh j), Maps K.code ((K.cdata C).ops (Fc K C F') v
      (((List.finRange (A'.ar (C.prog.sh j))).take c).flatMap (K.ecAtL C j)) m)
      (Inv K.code V (Pj C D j 0) (Rj K C F' D j 0))
      (Inv K.code V (Pj C D j c) (Rj K C F' D j c))
  | 0, _ => Maps.one _
  | c + 1, hc => by
    have hfr : (List.finRange (A'.ar (C.prog.sh j)))[c]? = some ⟨c, hc⟩ := by
      rw [List.getElem?_eq_getElem (by simpa using hc)]
      simp
    rw [List.take_add_one, hfr, List.flatMap_append, LocData.ops_append]
    refine Maps.mul (fun N hN x hx => ?_) (maps_ecs j hV m c (Nat.le_of_succ_le hc))
    exact ec_step hD hec v j ⟨c, hc⟩ _ hV (by simpa using hN) hx

include hD hec hK in
/-- **The step of the segment of `j`**: its gadget and the EC gadgets after it. -/
theorem seg_step (j : Fin (n + 2)) (m : M × (B → Sc)) {V V' : Submodule ℂ ((B → Lb') → ℂ)}
    (hV : ∀ N ∈ locSp (C.prog.sh j) (j ∈ D) (C.prog.sel j m.1) (K.dvis C v j),
      ∀ w ∈ V, lift (C.prog.pos j) N *ᵥ w ∈ V')
    (hV' : j ∈ D → ∀ (N : Matrix (Fin (A'.ar (C.prog.sh j)) → Lb') _ ℂ), ∀ w ∈ V',
      lift (C.prog.pos j) N *ᵥ w ∈ V') :
    Maps K.code ((K.cdata C).ops (Fc K C F') v (K.segL C j) m)
      (Inv K.code V (Pk C D j.val) (Rk K C F' D j.val))
      (Inv K.code V' (Pk C D (j.val + 1)) (Rk K C F' D (j.val + 1))) := by
  unfold segL
  rw [LocData.ops_append]
  have h := maps_ecs hD hec v j hV' ((K.cdata C).memL v (K.gadL C j) m) _ le_rfl
  rw [List.take_of_length_le List.length_finRange.le] at h
  refine Maps.mul (fun N hN x hx => ?_) fun N hN x hx => gad_step hD hK v j m hV hN hx
  exact inv_mono le_rfl (fun b hb => hb.2) (fun b r hr => Or.inl ⟨not_pend_top, hr⟩) (h N hN x hx)

/-! ### The memory of the segments -/

omit [DecidableEq Out] [Inhabited Lb] in
theorem memL_segL_fst (j : Fin (n + 2)) (m : M × (B → Sc)) :
    ((K.cdata C).memL v (K.segL C j) m).1 = C.prog.upd j m.1 (K.dvis C v j) := by
  unfold segL
  rw [LocData.memL_append, ← memL_gadL_fst]
  generalize (K.cdata C).memL v (K.gadL C j) m = m'
  generalize List.finRange (A'.ar (C.prog.sh j)) = l
  induction l generalizing m' with
  | nil => rfl
  | cons c l ih =>
    rw [List.flatMap_cons, LocData.memL_append, ih]
    unfold ecAtL
    split_ifs with h
    · exact K.memL_ecL_fst C v _ m'
    · rfl

omit [DecidableEq Out] [Inhabited Lb] in
/-- **The decoded memory along the compiled circuit** is that of `C` with the decoded outcomes. -/
theorem memL_flatMap_segL_fst (l : List (Fin (n + 2))) (m : M × (B → Sc)) :
    ((K.cdata C).memL v (l.flatMap (K.segL C)) m).1 = C.prog.data.memL (K.dvis C v) l m.1 := by
  induction l generalizing m with
  | nil => rfl
  | cons j l ih =>
    rw [List.flatMap_cons, LocData.memL_append, ih, memL_segL_fst]
    rfl

/-! ### The whole circuit -/

omit [DecidableEq Out] [Inhabited Lb] in
/-- The consecutive locations `a`, ..., `a + c`. -/
theorem drop_take_succ {a c : ℕ} (h : a + c < n + 2) :
    ((List.finRange (n + 2)).drop a).take (c + 1) =
      ((List.finRange (n + 2)).drop a).take c ++ [⟨a + c, h⟩] := by
  have hfr : ((List.finRange (n + 2)).drop a)[c]? = some ⟨a + c, h⟩ := by
    rw [List.getElem?_drop, List.getElem?_eq_getElem (by simpa using h)]
    simp
  rw [List.take_add_one, hfr]
  rfl

include hD hec hK in
/-- **The segments of consecutive locations** map the states of the simulation over the logical
vectors `V` to those over the vectors reached from `V` by the fault runs of `C` through these
locations. -/
theorem maps_range (V : Submodule ℂ ((B → Lb') → ℂ)) (m : M × (B → Sc)) (a : ℕ) :
    ∀ c, a + c ≤ n + 2 → Maps K.code ((K.cdata C).ops (Fc K C F') v
      ((((List.finRange (n + 2)).drop a).take c).flatMap (K.segL C)) m)
      (Inv K.code V (Pk C D a) (Rk K C F' D a))
      (Inv K.code (act (C.prog.data.ops (· ∈ D) (K.dvis C v)
        (((List.finRange (n + 2)).drop a).take c) m.1) V) (Pk C D (a + c)) (Rk K C F' D (a + c)))
  | 0, _ => fun N hN x hx => by
    refine inv_mono (fun y hy => ?_) (fun _ h => h) (fun _ _ h => h) (Maps.one _ N hN x hx)
    have h1 := mem_act (S := (1 : Submodule ℂ (Matrix (B → Lb') (B → Lb') ℂ)))
      (Submodule.one_le.1 le_rfl) hy
    rw [one_mulVec] at h1
    exact h1
  | c + 1, hc => by
    rw [drop_take_succ (by omega), List.flatMap_append, LocData.ops_append,
      show C.prog.data.ops (· ∈ D) (K.dvis C v) (_ ++ _) m.1 = _ from
        LocData.ops_append _ _ _ _ _ _, ← act_act]
    refine Maps.mul (fun N hN x hx => ?_) (maps_range V m a c (by omega))
    have h1 : C.prog.data.ops (· ∈ D) (K.dvis C v) [⟨a + c, by omega⟩] = fun m => (locSp
        (C.prog.sh ⟨a + c, by omega⟩) (⟨a + c, by omega⟩ ∈ D) (C.prog.sel ⟨a + c, by omega⟩ m)
          (K.dvis C v ⟨a + c, by omega⟩)).map (liftA (C.prog.pos ⟨a + c, by omega⟩)).toLinearMap :=
      funext fun _ => one_mul _
    rw [h1]
    refine seg_step hD hec hK v ⟨a + c, by omega⟩ _ ?_ ?_ N (by simpa using hN) x hx
    · rw [memL_flatMap_segL_fst]
      intro N₁ hN₁ w hw
      exact mem_act ⟨N₁, hN₁, rfl⟩ hw
    · intro hb N₁ w hw
      exact lift_mem_act _ (locSp_of_fault hb _ _) N₁ hw

/-- The visible outcomes of the locations of the compiled circuit, named by the gadgets. -/
noncomputable def toC (w : ∀ x, A.Ov ((K.compile C).prog.sh x)) (c : K.CLoc C) :
    A.Ov ((K.cdata C).sh c) :=
  Equiv.piCongrLeft (fun c => A.Ov (K.csh C c)) (K.locE C) w c

omit [DecidableEq Out] [Inhabited Lb] in
theorem toC_locE (w : ∀ x, A.Ov ((K.compile C).prog.sh x)) (x : Fin (K.nc C + 2)) :
    toC w (K.locE C x) = w x :=
  Equiv.piCongrLeft_apply_apply (fun c => A.Ov (K.csh C c)) (K.locE C) w x

/-- **The decoded visible outcomes** of the locations of `C`, for the visible outcomes `w` of the
compiled circuit. -/
noncomputable def dvisC (w : ∀ x, A.Ov ((K.compile C).prog.sh x)) (j : Fin (n + 2)) :
    A'.Ov (C.prog.sh j) :=
  K.dvis C (toC w) j

omit [DecidableEq Out] [Inhabited Lb] in
/-- **The decoded memory at the end of the compiled circuit.** -/
theorem memL_compile_fst (w : ∀ x, A.Ov ((K.compile C).prog.sh x)) :
    ((K.compile C).prog.data.memL w (List.finRange (K.nc C + 2)) (K.compile C).m0).1 =
      C.prog.data.memL (dvisC w) (List.finRange (n + 2)) C.m0 := by
  have h := (K.cdata C).memL_comap (K.locE C) (toC w) (List.finRange (K.nc C + 2))
    (C.m0, fun _ => K.s0)
  rw [K.map_locE C, funext (toC_locE w)] at h
  refine (congrArg Prod.fst h).trans ?_
  exact memL_flatMap_segL_fst (toC w) _ _

omit [Inhabited Lb] in
/-- **The encoded input in decoded coordinates** is a state of the simulation. -/
theorem input_mem_inv : gd K.code (Equiv.refl (B × W)) *ᵥ (K.compile C).input ∈
    Inv K.code (Submodule.span ℂ {C.input}) (Pk C D 0) (Rk K C F' D 0) := by
  refine Submodule.subset_span ⟨fun _ => 1, C.input, Pi.single (fun _ => K.code.zero) 1,
    fun _ _ => rfl, Submodule.mem_span_singleton_self _, fun b r _ => ?_, ?_⟩
  · have h1 : BlockCode.place1 b (K.code.filt r) = K.code.gFilt {b} fun _ => r := by
      rw [BlockCode.place1, BlockCode.gFilt]
      refine congrArg piKron (funext fun b' => ?_)
      by_cases hb : b' = b
      · subst hb
        simp
      · simp [hb]
    rw [h1, BlockCode.gFilt_mulVec_single]
  · change gd K.code (Equiv.refl (B × W)) *ᵥ K.encIn C.input = _
    rw [encIn, mulVec_mulVec, gd_unitary, one_mulVec, piKron_one, one_mulVec]
    funext x
    rw [OperatorQEC.tensorVec, Pi.single_apply]

include hD hec hK in
/-- **Lemma 15.7 for one level** (Gottesman, Section 15.8.3), for one fault path: a fault run of
the compiled circuit on `F'` with the visible outcomes `w` is, in decoded coordinates and for
every value `s` of the syndromes, a fault run of `C` on a set `D` that covers `F'`, such as the bad
locations of `F'`, with the decoded visible outcomes. -/
theorem slice_mem_runV {w : ∀ x, A.Ov ((K.compile C).prog.sh x)} {ξ : (B × W → Lb) → ℂ}
    (hξ : ξ ∈ (K.compile C).runV F' w) (s : B → Rb) :
    (fun l => (gd K.code (Equiv.refl (B × W)) *ᵥ ξ) (l, s)) ∈
      C.runV (D) (dvisC w) := by
  obtain ⟨N, hN, rfl⟩ := hξ
  have h := (K.cdata C).ops_comap (K.locE C) (F := Fc K C F') (F' := (· ∈ F'))
    (fun x => by rw [Fc, Equiv.symm_apply_apply]) (toC w) (List.finRange (K.nc C + 2))
    (C.m0, fun _ => K.s0)
  rw [K.map_locE C, funext (toC_locE w)] at h
  have hN' : N ∈ (K.cdata C).ops (Fc K C F') (toC w)
      ((((List.finRange (n + 2)).drop 0).take (n + 2)).flatMap (K.segL C))
        (C.m0, fun _ => K.s0) := by
    rw [List.drop_zero, List.take_of_length_le List.length_finRange.le]
    exact h.le hN
  have h1 := maps_range hD hec hK (toC w) _ _ 0 (n + 2) (zero_add _).le N hN' _
    input_mem_inv
  have h2 := slice_mem_of_mem_inv (fun b ⟨u, hu, _⟩ =>
    absurd u.isLt (((zero_add _).symm.le.trans hu.1).not_gt)) h1 s
  have h3 : bdec K.code N *ᵥ (gd K.code (Equiv.refl (B × W)) *ᵥ (K.compile C).input) =
      gd K.code (Equiv.refl (B × W)) *ᵥ (K.compile C).onInput N := by
    rw [ACircuit.onInput_apply, mulVec_mulVec, mulVec_mulVec, bdec, Matrix.mul_assoc,
      gd_isometry, Matrix.mul_one]
  rw [h3] at h2
  rw [act_span_singleton, List.drop_zero, List.take_of_length_le List.length_finRange.le] at h2
  exact h2

end Kit

end HilbertMB
