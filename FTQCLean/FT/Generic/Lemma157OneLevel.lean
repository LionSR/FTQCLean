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

end Maps

variable [DecidableEq Out] [Inhabited Lb] {t : ℕ} {F' : Finset (Fin (K.nc C + 2))}
  (hec : K.ECFT t) (hK : ∀ j p, j ∉ Bd K C t F' → K.GadFTAt t (C.prog.sh j) p ∨
    #(gF K C F' j) = 0 ∧ K.GadFT0 t (C.prog.sh j) p)
  (v : ∀ x, A.Ov ((K.cdata C).sh x))

include hec in
/-- The EC gadgets after `j`. -/
theorem maps_ecs (j : Fin (n + 2)) {V : Submodule ℂ ((B → Lb') → ℂ)}
    (hV : j ∈ Bd K C t F' → ∀ (N : Matrix (Fin (A'.ar (C.prog.sh j)) → Lb') _ ℂ), ∀ w ∈ V,
      lift (C.prog.pos j) N *ᵥ w ∈ V) (m : M × (B → Sc)) :
    ∀ c ≤ A'.ar (C.prog.sh j), Maps K.code ((K.cdata C).ops (Fc K C F') v
      (((List.finRange (A'.ar (C.prog.sh j))).take c).flatMap (K.ecAtL C j)) m)
      (Inv K.code V (Pj K C t F' j 0) (Rj K C t F' j 0))
      (Inv K.code V (Pj K C t F' j c) (Rj K C t F' j c))
  | 0, _ => Maps.one _
  | c + 1, hc => by
    have hfr : (List.finRange (A'.ar (C.prog.sh j)))[c]? = some ⟨c, hc⟩ := by
      rw [List.getElem?_eq_getElem (by simpa using hc)]
      simp
    rw [List.take_add_one, hfr, List.flatMap_append, LocData.ops_append]
    refine Maps.mul (fun N hN x hx => ?_) (maps_ecs j hV m c (Nat.le_of_succ_le hc))
    exact ec_step hec v j ⟨c, hc⟩ _ hV (by simpa using hN) hx

include hec hK in
/-- **The step of the segment of `j`**: its gadget and the EC gadgets after it. -/
theorem seg_step (j : Fin (n + 2)) (m : M × (B → Sc)) {V V' : Submodule ℂ ((B → Lb') → ℂ)}
    (hV : ∀ N ∈ locSp (C.prog.sh j) (j ∈ Bd K C t F') (C.prog.sel j m.1) (K.dvis C v j),
      ∀ w ∈ V, lift (C.prog.pos j) N *ᵥ w ∈ V')
    (hV' : j ∈ Bd K C t F' → ∀ (N : Matrix (Fin (A'.ar (C.prog.sh j)) → Lb') _ ℂ), ∀ w ∈ V',
      lift (C.prog.pos j) N *ᵥ w ∈ V') :
    Maps K.code ((K.cdata C).ops (Fc K C F') v (K.segL C j) m)
      (Inv K.code V (Pk K C t F' j.val) (Rk K C t F' j.val))
      (Inv K.code V' (Pk K C t F' (j.val + 1)) (Rk K C t F' (j.val + 1))) := by
  unfold segL
  rw [LocData.ops_append]
  have h := maps_ecs hec v j hV' ((K.cdata C).memL v (K.gadL C j) m) _ le_rfl
  rw [List.take_of_length_le List.length_finRange.le] at h
  refine Maps.mul (fun N hN x hx => ?_) fun N hN x hx => gad_step hK v j m hV hN hx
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

/-- The vectors of the register of `C` reached by the fault runs on the bad locations before the
location `k`. -/
noncomputable def Vk (K : Kit A' A W Sc Rb) (C : ACircuit A' n B M Out) (t : ℕ)
    (F' : Finset (Fin (K.nc C + 2))) (v : ∀ x, A.Ov ((K.cdata C).sh x)) (k : ℕ) :
    Submodule ℂ ((B → Lb') → ℂ) :=
  (C.prog.data.ops (· ∈ Bd K C t F') (K.dvis C v) ((List.finRange (n + 2)).take k) C.m0).map
    C.onInput

omit [Inhabited Lb] in
theorem vk_succ (j : Fin (n + 2)) : Vk K C t F' v (j.val + 1) =
    ((locSp (C.prog.sh j) (j ∈ Bd K C t F') (C.prog.sel j (C.prog.data.memL (K.dvis C v)
        ((List.finRange (n + 2)).take j.val) C.m0)) (K.dvis C v j)).map
          (liftA (C.prog.pos j)).toLinearMap *
      C.prog.data.ops (· ∈ Bd K C t F') (K.dvis C v) ((List.finRange (n + 2)).take j.val)
        C.m0).map C.onInput := by
  have hfr : (List.finRange (n + 2))[j.val]? = some j := by
    rw [List.getElem?_eq_getElem (by simp)]
    simp
  unfold Vk
  rw [List.take_add_one, hfr]
  refine congrArg (Submodule.map C.onInput)
    ((LocData.ops_append _ _ _ _ _ _).trans (congrArg₂ (· * ·) ?_ rfl))
  exact one_mul _

include hec hK in
theorem maps_all : ∀ k ≤ n + 2, Maps K.code ((K.cdata C).ops (Fc K C F') v
      (((List.finRange (n + 2)).take k).flatMap (K.segL C)) (C.m0, fun _ => K.s0))
      (Inv K.code (Vk K C t F' v 0) (Pk K C t F' 0) (Rk K C t F' 0))
      (Inv K.code (Vk K C t F' v k) (Pk K C t F' k) (Rk K C t F' k))
  | 0, _ => Maps.one _
  | k + 1, hk => by
    have hfr : (List.finRange (n + 2))[k]? = some ⟨k, hk⟩ := by
      rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hk)]
      simp
    rw [List.take_add_one, hfr, List.flatMap_append, LocData.ops_append]
    refine Maps.mul (fun N hN x hx => ?_) (maps_all k (Nat.le_of_succ_le hk))
    refine seg_step hec hK v ⟨k, hk⟩ _ ?_ ?_ N (by simpa using hN) x hx
    · rw [memL_flatMap_segL_fst]
      rintro N₁ hN₁ _ ⟨N₂, hN₂, rfl⟩
      rw [vk_succ v ⟨k, hk⟩]
      exact ⟨lift _ N₁ * N₂, Submodule.mul_mem_mul ⟨N₁, hN₁, rfl⟩ hN₂,
        (mulVec_mulVec _ _ _).symm⟩
    · rw [vk_succ v ⟨k, hk⟩]
      rintro hb N₁ _ ⟨N₂, hN₂, rfl⟩
      refine ⟨lift _ N₁ * N₂, ?_, (mulVec_mulVec _ _ _).symm⟩
      have h : (Submodule.span ℂ {(liftA (C.prog.pos ⟨k, hk⟩) N₁ : Matrix (B → Lb') _ ℂ)}) *
          (locSp (C.prog.sh ⟨k, hk⟩) (⟨k, hk⟩ ∈ Bd K C t F') (C.prog.sel ⟨k, hk⟩
            (C.prog.data.memL (K.dvis C v) ((List.finRange (n + 2)).take k) C.m0))
              (K.dvis C v ⟨k, hk⟩)).map (liftA (C.prog.pos ⟨k, hk⟩)).toLinearMap ≤
          (locSp (C.prog.sh ⟨k, hk⟩) (⟨k, hk⟩ ∈ Bd K C t F') (C.prog.sel ⟨k, hk⟩
            (C.prog.data.memL (K.dvis C v) ((List.finRange (n + 2)).take k) C.m0))
              (K.dvis C v ⟨k, hk⟩)).map (liftA (C.prog.pos ⟨k, hk⟩)).toLinearMap := by
        rw [locSp_of_fault hb]
        refine Submodule.mul_le.2 fun X hX Y hY => ?_
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hX
        obtain ⟨Y', -, rfl⟩ := hY
        exact ⟨a • N₁ * Y', trivial, by
          simp only [AlgHom.toLinearMap_apply, map_mul, map_smul]⟩
      have h2 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
        (R := ℂ) (liftA (C.prog.pos ⟨k, hk⟩) N₁ : Matrix (B → Lb') _ ℂ)) hN₂
      rw [← mul_assoc] at h2
      exact Submodule.mul_le.2 (fun X hX Y hY => Submodule.mul_mem_mul (h hX) hY) h2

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

include hec hK in
/-- **Lemma 15.7 for one level** (Gottesman, Section 15.8.3), for one fault path: a fault run of
the compiled circuit on `F'` with the visible outcomes `w` is, in decoded coordinates and for
every value `s` of the syndromes, a fault run of `C` on the bad locations of `F'`, with the
decoded visible outcomes. -/
theorem slice_mem_runV {w : ∀ x, A.Ov ((K.compile C).prog.sh x)} {ξ : (B × W → Lb) → ℂ}
    (hξ : ξ ∈ (K.compile C).runV F' w) (s : B → Rb) :
    (fun l => (gd K.code (Equiv.refl (B × W)) *ᵥ ξ) (l, s)) ∈
      C.runV (Bd K C t F') (dvisC w) := by
  obtain ⟨N, hN, rfl⟩ := hξ
  have h := (K.cdata C).ops_comap (K.locE C) (F := Fc K C F') (F' := (· ∈ F'))
    (fun x => by rw [Fc, Equiv.symm_apply_apply]) (toC w) (List.finRange (K.nc C + 2))
    (C.m0, fun _ => K.s0)
  rw [K.map_locE C, funext (toC_locE w)] at h
  have hN' : N ∈ (K.cdata C).ops (Fc K C F') (toC w)
      (((List.finRange (n + 2)).take (n + 2)).flatMap (K.segL C)) (C.m0, fun _ => K.s0) := by
    rw [List.take_of_length_le List.length_finRange.le]
    exact h.le hN
  have hstart : gd K.code (Equiv.refl (B × W)) *ᵥ (K.compile C).input ∈
      Inv K.code (Vk K C t F' (toC w) 0) (Pk K C t F' 0) (Rk K C t F' 0) := by
    refine Submodule.subset_span ⟨fun _ => 1, C.input, Pi.single (fun _ => K.code.zero) 1,
      fun _ _ => rfl, ⟨1, Submodule.one_le.1 le_rfl, one_mulVec _⟩, fun b r _ => ?_, ?_⟩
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
      rw [tens, Pi.single_apply]
  have h1 := maps_all hec hK (toC w) (n + 2) le_rfl N hN' _ hstart
  have h2 := slice_mem_of_mem_inv (fun b ⟨u, hu, _⟩ => absurd u.isLt hu.1.not_gt) h1 s
  have h3 : bdec K.code N *ᵥ (gd K.code (Equiv.refl (B × W)) *ᵥ (K.compile C).input) =
      gd K.code (Equiv.refl (B × W)) *ᵥ (K.compile C).onInput N := by
    rw [ACircuit.onInput_apply, mulVec_mulVec, mulVec_mulVec, bdec, Matrix.mul_assoc,
      gd_isometry, Matrix.mul_one]
  rw [h3] at h2
  unfold Vk at h2
  rw [List.take_of_length_le List.length_finRange.le] at h2
  exact h2

end Kit

end HilbertMB
