/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Step

/-!
# Lemma 15.7 for a general protocol: the fault runs of the compiled circuit, gadget by gadget

Gottesman, Section 15.8.3 with Definitions 10.5, 10.6. The locations of the compiled circuit in
time order are, location by location of the simulated circuit, those of the gadget and then those
of the EC gadgets of the links leaving the location, one EC gadget after the other. So the space
of the operators of the fault runs is a product of the spaces of the gadgets, each of them placed
on the systems of its blocks.

## Main definitions

* `Kit.cdata`: the locations of the compiled circuit, named by the gadgets.
* `Kit.gadL`, `Kit.ecL`, `Kit.segL`, `Kit.allL`: the locations of a gadget, of an EC gadget, of
  the segment of a location, and all locations.
* `Kit.dvis`: the decoded visible outcome of a location.

## Main statements

* `Kit.map_locE`: the locations of the compiled circuit in time order.
* `Kit.ops_gadL`, `Kit.ops_ecL`: the fault runs of the gadgets inside the compiled circuit.
* `Kit.memL_gadL_fst`, `Kit.memL_ecL_fst`: the decoded memory along the compiled circuit.
* `Kit.bdec_unit`: the \*-decoder on one block.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7; Definitions 10.5, 10.6.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)

/-- **The locations of the compiled circuit, named by the gadgets.** -/
noncomputable def cdata : LocData A (B × W) (M × (B → Sc)) (K.CLoc C) :=
  ⟨K.csh C, K.cpos C, K.csel C, K.cupd C⟩

/-! ### The list of the locations -/

/-- The locations of the gadget of `j`. -/
def gadL (j : Fin (n + 2)) : List (K.CLoc C) :=
  (List.finRange (K.ng (C.prog.sh j) + 2)).map fun i => .inl ⟨j, i⟩

/-- The locations of the EC gadget of the link `k`. -/
def ecL (k : Layout.ULink C.blk) : List (K.CLoc C) :=
  (List.finRange (K.ne + 2)).map fun i => .inr (k, i)

/-- The link leaving `j` on its block with index `c`, when a later location acts on it. -/
def lk (j : Fin (n + 2)) (c : Fin (A'.ar (C.prog.sh j)))
    (h : Layout.HasNext C.blk j.val (C.prog.pos j c)) : Layout.ULink C.blk :=
  ⟨(j, C.prog.pos j c), mem_map_of_mem _ (mem_univ c), h⟩

/-- The locations of the EC gadget after `j` on its block with index `c`, if there is one. -/
def ecAtL (j : Fin (n + 2)) (c : Fin (A'.ar (C.prog.sh j))) : List (K.CLoc C) :=
  if h : Layout.HasNext C.blk j.val (C.prog.pos j c) then K.ecL C (lk C j c h) else []

/-- The locations of the segment of `j`: its gadget and the EC gadgets after it. -/
def segL (j : Fin (n + 2)) : List (K.CLoc C) :=
  K.gadL C j ++ (List.finRange (A'.ar (C.prog.sh j))).flatMap (K.ecAtL C j)

/-- The locations of the compiled circuit, segment by segment. -/
def allL : List (K.CLoc C) :=
  (List.finRange (n + 2)).flatMap (K.segL C)

variable {K C} in
theorem mem_gadL {j : Fin (n + 2)} {x : K.CLoc C} :
    x ∈ K.gadL C j ↔ ∃ i, Sum.inl ⟨j, i⟩ = x := by
  simp [gadL]

variable {K C} in
theorem mem_ecAtL {j : Fin (n + 2)} {c : Fin (A'.ar (C.prog.sh j))} {x : K.CLoc C} :
    x ∈ K.ecAtL C j c ↔ ∃ h i, Sum.inr (lk C j c h, i) = x := by
  unfold ecAtL
  split_ifs with h
  · simp [ecL, h]
  · simp [h]

theorem pairwise_segL (j : Fin (n + 2)) :
    (K.segL C j).Pairwise fun x y => K.ckey C x < K.ckey C y := by
  refine List.pairwise_append.2 ⟨?_, List.pairwise_flatMap.2 ⟨fun c _ => ?_, ?_⟩, ?_⟩
  · refine List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun h => ?_)
    simpa [ckey, Prod.Lex.toLex_lt_toLex] using h
  · unfold ecAtL
    split_ifs with h
    · refine List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun h => ?_)
      simpa [ckey, Prod.Lex.toLex_lt_toLex] using h
    · exact List.Pairwise.nil
  · refine (List.pairwise_lt_finRange _).imp fun {c c'} h x hx y hy => ?_
    obtain ⟨_, i, rfl⟩ := mem_ecAtL.1 hx
    obtain ⟨_, i', rfl⟩ := mem_ecAtL.1 hy
    simp only [ckey, lk, bidx_pos, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨trivial, Or.inl (Nat.succ_lt_succ h)⟩
  · intro x hx y hy
    obtain ⟨i, rfl⟩ := mem_gadL.1 hx
    obtain ⟨c, -, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨_, i', rfl⟩ := mem_ecAtL.1 hy
    simp only [ckey, lk, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨trivial, Or.inl (Nat.succ_pos _)⟩

variable {K C} in
theorem ckey_of_mem_segL {j : Fin (n + 2)} {x : K.CLoc C} (hx : x ∈ K.segL C j) :
    (ofLex (K.ckey C x)).1 = j.val := by
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨i, rfl⟩ := mem_gadL.1 hx
    rfl
  · obtain ⟨c, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨_, i, rfl⟩ := mem_ecAtL.1 hx
    rfl

/-- **The locations of the compiled circuit in time order** are the gadget of the first location,
the EC gadgets after it, the gadget of the second location, and so on. -/
theorem map_locE : (List.finRange (K.nc C + 2)).map (K.locE C) = K.allL C := by
  have : Std.Irrefl fun x y : K.CLoc C => K.ckey C x < K.ckey C y := ⟨fun _ => lt_irrefl _⟩
  refine List.Pairwise.eq_of_mem_iff (r := fun x y => K.ckey C x < K.ckey C y)
    (List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun h => (K.ckey_locE_lt C _ _).2 h))
    (List.pairwise_flatMap.2 ⟨fun j _ => K.pairwise_segL C j,
      (List.pairwise_lt_finRange _).imp fun {j j'} h x hx y hy => ?_⟩) fun x => ?_
  · refine Prod.Lex.lt_iff.2 (Or.inl ?_)
    rw [ckey_of_mem_segL hx, ckey_of_mem_segL hy]
    exact h
  · refine ⟨fun _ => ?_, fun _ => List.mem_map.2
      ⟨(K.locE C).symm x, List.mem_finRange _, (K.locE C).apply_symm_apply x⟩⟩
    rcases x with ⟨j, i⟩ | ⟨⟨⟨j, b⟩, hb, h⟩, i⟩
    · exact List.mem_flatMap.2 ⟨j, List.mem_finRange _,
        List.mem_append_left _ (mem_gadL.2 ⟨i, rfl⟩)⟩
    · obtain ⟨c, -, hc⟩ := mem_map.1 hb
      refine List.mem_flatMap.2 ⟨j, List.mem_finRange _, List.mem_append_right _
        (List.mem_flatMap.2 ⟨c, List.mem_finRange _, mem_ecAtL.2 ⟨?_, i, ?_⟩⟩)⟩
      · rw [hc]
        exact h
      · exact congrArg Sum.inr (Prod.ext (Subtype.ext (Prod.ext rfl hc)) rfl)

/-! ### The memory -/

variable (v : ∀ x, A.Ov ((K.cdata C).sh x))

/-- **The decoded visible outcome of `j`**: the visible outcome read off the scratch after its
gadget (`Kit.fin`), for the visible outcomes `v` of the locations of the gadget. -/
def dvis (j : Fin (n + 2)) : A'.Ov (C.prog.sh j) :=
  K.fin (C.prog.sh j) ((K.gadAt (C.prog.sh j) (C.prog.sel j C.m0)).data.memL
    (fun i => v (.inl ⟨j, i⟩)) (List.finRange _) fun _ => K.s0)

theorem fin_memL_eq_dvis (j : Fin (n + 2)) (p : A'.P (C.prog.sh j))
    (s : Fin (A'.ar (C.prog.sh j)) → Sc) :
    K.fin (C.prog.sh j) ((K.gadAt (C.prog.sh j) p).data.memL
      (fun i => v (.inl ⟨j, i⟩)) (List.finRange _) s) = K.dvis C v j := by
  have h := K.fin_indep (C.prog.sh j) p (C.prog.sel j C.m0) s (fun _ => K.s0)
    fun i => v (.inl ⟨j, i⟩)
  have hN : (List.finRange (K.ng (C.prog.sh j) + 2)).take (K.ng (C.prog.sh j) + 2) =
      List.finRange (K.ng (C.prog.sh j) + 2) :=
    List.take_of_length_le List.length_finRange.le
  unfold Prog.runTo at h
  rw [hN] at h
  exact h

/-- **The gadget of `j` updates the memory of `C` as `j` with its decoded outcome.** -/
theorem memL_gadL_fst (j : Fin (n + 2)) (m : M × (B → Sc)) :
    ((K.cdata C).memL v (K.gadL C j) m).1 = C.prog.upd j m.1 (K.dvis C v j) := by
  have hN : (List.finRange (K.ng (C.prog.sh j) + 2)).take (K.ng (C.prog.sh j) + 2) =
      List.finRange (K.ng (C.prog.sh j) + 2) :=
    List.take_of_length_le List.length_finRange.le
  obtain ⟨h1, -⟩ := K.foldl_take_gad C j (fun i => v (.inl ⟨j, i⟩)) m _ le_rfl
  rw [ite_eq_left rfl] at h1
  unfold Prog.runTo at h1
  rw [hN] at h1
  rw [← K.fin_memL_eq_dvis C v j (C.prog.sel j m.1) fun c => m.2 (C.prog.pos j c)]
  unfold LocData.memL gadL
  rw [List.foldl_map]
  exact h1

/-- **An EC gadget keeps the memory of `C`.** -/
theorem memL_ecL_fst (k : Layout.ULink C.blk) (m : M × (B → Sc)) :
    ((K.cdata C).memL v (K.ecL C k) m).1 = m.1 := by
  unfold ecL
  generalize List.finRange (K.ne + 2) = l
  induction l generalizing m with
  | nil => rfl
  | cons i l ih => exact ih _

/-! ### The operators -/

variable (F : K.CLoc C → Prop)

/-- **The fault runs of the gadget of `j` inside the compiled circuit** are those of the gadget
alone, for the parameter selected by the memory, placed on the systems of the blocks of `j`. -/
theorem ops_gadL (j : Fin (n + 2)) (m : M × (B → Sc)) :
    (K.cdata C).ops F v (K.gadL C j) m =
      ((K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).data.ops (fun i => F (.inl ⟨j, i⟩))
        (fun i => v (.inl ⟨j, i⟩)) (List.finRange _) fun c => m.2 (C.prog.pos j c)).map
        (liftA ((C.prog.pos j).prodMap (Function.Embedding.refl W))).toLinearMap := by
  have h : ∀ (l : List (Fin (K.ng (C.prog.sh j) + 2))), l.Pairwise (· < ·) →
      ∀ m : M × (B → Sc), (K.cdata C).ops F v (l.map fun i => .inl ⟨j, i⟩) m =
      ((K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).data.ops (fun i => F (.inl ⟨j, i⟩))
        (fun i => v (.inl ⟨j, i⟩)) l fun c => m.2 (C.prog.pos j c)).map
        (liftA ((C.prog.pos j).prodMap (Function.Embedding.refl W))).toLinearMap := by
    intro l
    induction l with
    | nil => exact fun _ m => (Submodule.map_one _).symm
    | cons i l ih =>
      intro hl m
      obtain ⟨hi, hl⟩ := List.pairwise_cons.1 hl
      have h2 : (fun c => (K.cupd C (.inl ⟨j, i⟩) m (v (.inl ⟨j, i⟩))).2 (C.prog.pos j c)) =
          K.gupd (C.prog.sh j) i (C.prog.sel j m.1) (fun c => m.2 (C.prog.pos j c))
            (v (.inl ⟨j, i⟩)) :=
        funext fun c => (C.prog.pos j).injective.extend_apply _ _ c
      have h3 := congrArg (Submodule.map (liftA (Lb := Lb)
        ((C.prog.pos j).prodMap (Function.Embedding.refl W))).toLinearMap)
        ((K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).data.ops_cons (fun i => F (.inl ⟨j, i⟩))
          (fun i => v (.inl ⟨j, i⟩)) i l fun c => m.2 (C.prog.pos j c))
      rw [List.map_cons, LocData.ops_cons]
      refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) (h3.trans (Submodule.map_mul _ _ _)).symm
      · refine (ih hl _).trans ?_
        cases l with
        | nil => rfl
        | cons i' l =>
          have hne : i ≠ Fin.last _ := fun h =>
            absurd (hi i' List.mem_cons_self) (by rw [h]; exact (Fin.le_last _).not_gt)
          have h1 : (K.cupd C (.inl ⟨j, i⟩) m (v (.inl ⟨j, i⟩))).1 = m.1 := ite_eq_right hne
          change (((K.gadAt (C.prog.sh j) (C.prog.sel j
            (K.cupd C (.inl ⟨j, i⟩) m (v (.inl ⟨j, i⟩))).1)).data.ops _ _ _
              fun c => (K.cupd C (.inl ⟨j, i⟩) m (v (.inl ⟨j, i⟩))).2 (C.prog.pos j c)).map _) = _
          rw [h2, h1]
          rfl
      · rw [← Submodule.map_comp]
        refine congrArg (fun f => Submodule.map f _) ?_
        exact congrArg AlgHom.toLinearMap (liftA_trans (K.gpos (C.prog.sh j) i)
          ((C.prog.pos j).prodMap (Function.Embedding.refl W)))
  exact h _ (List.pairwise_lt_finRange _) m

/-- The systems of a block. -/
def blkEmb (W : Type) (b : B) : W ↪ B × W := ⟨fun w => (b, w), Prod.mk_right_injective _⟩

/-- **The fault runs of the EC gadget of a link inside the compiled circuit** are those of the EC
gadget alone, placed on the systems of the block of the link. -/
theorem ops_ecL (k : Layout.ULink C.blk) (m : M × (B → Sc)) :
    (K.cdata C).ops F v (K.ecL C k) m =
      (K.ec.data.ops (fun i => F (.inr (k, i))) (fun i => v (.inr (k, i))) (List.finRange _)
        (m.2 k.val.2)).map (liftA (blkEmb W k.val.2)).toLinearMap := by
  unfold ecL
  generalize List.finRange (K.ne + 2) = l
  induction l generalizing m with
  | nil => exact (Submodule.map_one _).symm
  | cons i l ih =>
    have h2 : (K.cupd C (.inr (k, i)) m (v (.inr (k, i)))).2 k.val.2 =
        K.ec.upd i (m.2 k.val.2) (v (.inr (k, i))) := Function.update_self _ _ _
    have h3 := congrArg (Submodule.map (liftA (Lb := Lb) (blkEmb W k.val.2)).toLinearMap)
      (K.ec.data.ops_cons (fun i => F (.inr (k, i))) (fun i => v (.inr (k, i))) i l
        (m.2 k.val.2))
    rw [List.map_cons, LocData.ops_cons]
    refine Eq.trans (congrArg₂ (· * ·) ((ih _).trans ?_) ?_)
      (h3.trans (Submodule.map_mul _ _ _)).symm
    · change ((K.ec.data.ops _ _ _ ((K.cupd C (.inr (k, i)) m (v (.inr (k, i)))).2 k.val.2)).map
        _) = _
      rw [h2]
      rfl
    · rw [← Submodule.map_comp]
      exact congrArg (fun f => Submodule.map f _)
        (congrArg AlgHom.toLinearMap (liftA_trans (K.ec.pos i) (blkEmb W k.val.2)))

/-! ### One block -/

section OneBlock

variable (Q : BlockCode (W → Lb) Lb' Rb)

/-- The systems of a block as those of one block among one. -/
def unitEmb (W : Type) : W ↪ Unit × W := ⟨fun w => ((), w), Prod.mk_right_injective _⟩

/-- The coordinates of one block. -/
def uE (Lb Rb : Type) : (Unit → Lb) × (Unit → Rb) ≃ Lb × Rb :=
  Equiv.prodCongr (Equiv.funUnique Unit Lb) (Equiv.funUnique Unit Rb)

/-- **An operator on the systems of one block in decoded coordinates.** -/
theorem bdec_unit (N : Matrix (W → Lb) (W → Lb) ℂ) :
    bdec Q (lift (unitEmb W) N) = (Q.D * N * Q.Dᴴ).submatrix (uE Lb' Rb) (uE Lb' Rb) := by
  let e : (Unit × W → Lb) ≃ (W → Lb) :=
    ⟨fun σ w => σ ((), w), fun σ p => σ p.2, fun _ => rfl, fun _ => rfl⟩
  have h1 : gd Q (Equiv.refl (Unit × W)) = Q.D.submatrix (uE Lb' Rb) e := by
    ext x y
    change ∏ _ : Unit, _ = _
    rw [Fintype.prod_unique]
    rfl
  have h2 : lift (unitEmb W) N = N.submatrix e e := by
    ext σ τ
    rw [lift_apply]
    exact ite_eq_left fun b hb => absurd rfl (hb b.2)
  rw [bdec, h1, h2, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

/-- The filter of one block. -/
theorem gFilt_unit (r : ℕ) : Q.gFilt (univ : Finset Unit) (fun _ => r) =
    (Q.filt r).submatrix (Equiv.funUnique Unit Rb) (Equiv.funUnique Unit Rb) := by
  ext x y
  rw [BlockCode.gFilt, piKron_apply, Fintype.prod_unique]
  rfl

theorem one_kronecker_gFilt_unit (r : ℕ) :
    (1 : Matrix (Unit → Lb') (Unit → Lb') ℂ) ⊗ₖ Q.gFilt (univ : Finset Unit) (fun _ => r) =
      ((1 : Matrix Lb' Lb' ℂ) ⊗ₖ Q.filt r).submatrix (uE Lb' Rb) (uE Lb' Rb) := by
  rw [gFilt_unit, ← submatrix_one_equiv (Equiv.funUnique Unit Lb')]
  rfl

end OneBlock

end Kit

end HilbertMB
