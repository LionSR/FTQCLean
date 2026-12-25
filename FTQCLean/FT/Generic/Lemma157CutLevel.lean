/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157Cut

/-!
# Lemma 15.7 for fault runs with a logical operator between two locations: one level

Gottesman, Section 15.8.3, Lemma 15.7. Let the logical operator `U`, in decoded coordinates of all
blocks, act on the systems of the simulation between the segments of the locations `k - 1` and `k`
of the circuit `C`. If the first location after the cut on every block, if there is one, has a
shape whose gadget can idle (`Kit.Idle`), a fault run of the simulation with this operator is, after
the decoder, a fault run of `C` with the operator `U` before the location `k`.

Before the cut there may be operators on the systems whose next location is faulty. On the blocks
whose next location is bad they are a part of this location. On a block whose next location is good
these operators are a fault run of the gadget of this location when it idles, on a state that passes
the filter for the faults of the last EC gadget; the gadget is fault tolerant, so the operators
act on the syndromes alone, and commute with `U`.

## Main definitions

* `Kit.Idle`: a shape whose gadget can idle and acts on every system of its block.
* `Kit.logOp`: a logical operator acting on the systems of the blocks.

## Main statements

* `Kit.nxt_flatMap_segL`: the first location of the simulation on a system.
* `Kit.slice_mem_cutOps`: **Lemma 15.7 for one level, with a logical operator between two
  locations.**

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
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]

/-- **A shape whose gadget can idle**: it acts on one block; for some parameter its gate is the
identity and every location of its gadget may perform the identity; and the gadget acts on every
system of the block, first with a location of a shape in `Q`. -/
def Idle (K : Kit A' A W Sc Rb) (Q : A.Sh → Prop) (σ : A'.Sh) : Prop :=
  A'.ar σ = 1 ∧ (∃ p, (∀ o, A'.gate σ p o ∈ Submodule.span ℂ {1}) ∧
    ∃ v : ∀ i, A.Ov (K.gsh σ i), ∀ i m, 1 ∈ locSp (K.gsh σ i) False (K.gsel σ i p m) (v i)) ∧
      ∀ p x, ∃ i, (K.gadAt σ p).data.nxt (List.finRange _) x = some i ∧ Q (K.gsh σ i)

/-- **A logical operator acting on the systems of the blocks**, through the \*-decoder. -/
noncomputable def logOp (K : Kit A' A W Sc Rb) {B : Type} [Fintype B] [DecidableEq B]
    (U : Matrix (B → Lb') (B → Lb') ℂ) : Matrix (B × W → Lb) (B × W → Lb) ℂ :=
  (gd K.code (Equiv.refl (B × W)))ᴴ * (U ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) *
    gd K.code (Equiv.refl (B × W))

theorem bdec_logOp (K : Kit A' A W Sc Rb) {B : Type} [Fintype B] [DecidableEq B]
    (U : Matrix (B → Lb') (B → Lb') ℂ) :
    bdec K.code (K.logOp U) = U ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ) := by
  have h := gd_unitary (B := B) K.code
  unfold bdec logOp
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_assoc, h,
    Matrix.mul_one]

/-! ### Products of operators, block by block -/

section Blocks

variable {B : Type} [Fintype B] [DecidableEq B]

/-- A product operator on some systems, as a placed operator. -/
theorem piKron_eq_lift {α β X : Type} [Fintype α] [Fintype β] [DecidableEq β] [Finite X]
    [DecidableEq X] (pos : α ↪ β) {f : β → Matrix X X ℂ} (hf : ∀ b ∉ univ.map pos, f b = 1) :
    piKron f = lift pos (piKron fun a => f (pos a)) := by
  classical
  have := Fintype.ofFinite X
  have h := lift_mul_piKron pos 1 f
  rw [lift_one, Matrix.one_mul, Matrix.one_mul] at h
  rw [h, show (fun b => if b ∈ univ.map pos then 1 else f b) = fun _ => 1 from funext fun b => by
    split_ifs with hb
    · rfl
    · exact hf b hb, piKron_one, Matrix.one_mul]

theorem dplace_mul {α : Type} [Fintype α] [DecidableEq α] (pos : α ↪ B)
    (M N : Matrix ((α → Lb) × (α → Rb)) ((α → Lb) × (α → Rb)) ℂ) :
    dplace pos (M * N) = dplace pos M * dplace pos N :=
  klift_mul _ _ _

/-- The factors of a product operator on the systems of the blocks `S`. -/
def blkPart (S : Finset B) (f : B × W → Matrix Lb Lb ℂ) (x : B × W) : Matrix Lb Lb ℂ :=
  if x.1 ∈ S then f x else 1

theorem piKron_blkPart_insert {S : Finset B} {b : B} (hb : b ∉ S) (f : B × W → Matrix Lb Lb ℂ) :
    piKron (blkPart (insert b S) f) = piKron (blkPart {b} f) * piKron (blkPart S f) := by
  rw [piKron_mul]
  refine congrArg piKron (funext fun x => ?_)
  unfold blkPart
  by_cases h : x.1 = b
  · simp [h, hb]
  · simp [h]

theorem piKron_eq_blkPart (S : Finset B) (f : B × W → Matrix Lb Lb ℂ) :
    piKron f = piKron (blkPart Sᶜ f) * piKron (blkPart S f) := by
  rw [piKron_mul]
  refine congrArg piKron (funext fun x => ?_)
  unfold blkPart
  by_cases h : x.1 ∈ S <;> simp [h]

end Blocks

variable (K : Kit A' A W Sc Rb) {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  (C : ACircuit A' n B M Out)

/-! ### The first location on a system -/

/-- The first location of `C` on a block from the time `k` on. -/
theorem nxt_eq_some_iff {C : ACircuit A' n B M Out} {k : ℕ} {b : B} {u : Fin (n + 2)} :
    C.nxt k b = some u ↔ FU C k b u := by
  unfold ACircuit.nxt LocData.nxt
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hb, i, hi, h1, h2⟩
    simp only [List.getElem_drop, List.getElem_finRange, Fin.cast_mk] at h1 h2
    subst h1
    refine ⟨Nat.le_add_right _ _, of_decide_eq_true hb, fun u' h3 h4 h5 => ?_⟩
    have h6 := h2 (u'.val - k) (by
      have : u'.val < k + i := h4
      omega)
    have h7 : ((List.finRange (n + 2)).drop k)[u'.val - k]'(by simp; omega) = u' :=
      Fin.ext (by simp [Nat.add_sub_cancel' h3])
    rw [h7] at h6
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at h6
    exact h6 h5
  · rintro ⟨h1, h2, h3⟩
    refine ⟨decide_eq_true h2, u.val - k, by simp; omega, by simp [Nat.add_sub_cancel' h1],
      fun j hj => ?_⟩
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    refine h3 _ (by simp) (Fin.lt_def.2 ?_)
    simp only [List.getElem_drop, List.getElem_finRange, Fin.cast_mk]
    omega

theorem nxt_gadL (j : Fin (n + 2)) (p : A'.P (C.prog.sh j)) (c : Fin (A'.ar (C.prog.sh j)))
    (w : W) : (K.cdata C).nxt (K.gadL C j) (C.prog.pos j c, w) =
      ((K.gadAt (C.prog.sh j) p).data.nxt (List.finRange _) (c, w)).map fun i =>
        .inl ⟨j, i⟩ := by
  refine List.find?_map.trans (congrArg (Option.map _) ?_)
  refine congrArg (List.find? · _) (funext fun i => decide_eq_decide.2 ?_)
  change (C.prog.pos j c, w) ∈ univ.map ((K.gpos (C.prog.sh j) i).trans
    ((C.prog.pos j).prodMap (Function.Embedding.refl W))) ↔ (c, w) ∈ univ.map (K.gpos _ i)
  rw [← Finset.map_map]
  exact mem_map' ((C.prog.pos j).prodMap (Function.Embedding.refl W)) (a := (c, w))

/-- The segment of `j` acts on the blocks of `j` only. -/
theorem nxt_segL_eq_none {j : Fin (n + 2)} {b : B} (hb : b ∉ univ.map (C.prog.pos j)) (w : W) :
    (K.cdata C).nxt (K.segL C j) (b, w) = none := by
  refine List.find?_eq_none.2 fun x hx hbx => ?_
  obtain ⟨a, -, ha⟩ := mem_map.1 (of_decide_eq_true hbx)
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨i, rfl⟩ := mem_gadL.1 hx
    exact hb (mem_map.2 ⟨_, mem_univ _, congrArg Prod.fst ha⟩)
  · obtain ⟨c, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨_, i, rfl⟩ := mem_ecAtL.1 hx
    exact hb (mem_map.2 ⟨c, mem_univ _, congrArg Prod.fst ha⟩)

/-- If no location of a list acts on a block, no location of the simulation of the list does. -/
theorem nxt_flatMap_segL_eq_none {l : List (Fin (n + 2))} {b : B}
    (h : C.prog.data.nxt l b = none) (w : W) :
    (K.cdata C).nxt (l.flatMap (K.segL C)) (b, w) = none := by
  refine List.find?_eq_none.2 fun x hx => ?_
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
  exact List.find?_eq_none.1 (K.nxt_segL_eq_none C
    (fun hb => List.find?_eq_none.1 h j hj (decide_eq_true hb)) w) x hx

/-- **The first location of the simulation on a system** is in the gadget of the first location
on its block, if this gadget acts on the system. -/
theorem nxt_flatMap_segL {l : List (Fin (n + 2))} {u : Fin (n + 2)}
    {c : Fin (A'.ar (C.prog.sh u))} (h : C.prog.data.nxt l (C.prog.pos u c) = some u) (w : W)
    (p : A'.P (C.prog.sh u)) {i : Fin (K.ng (C.prog.sh u) + 2)}
    (hi : (K.gadAt (C.prog.sh u) p).data.nxt (List.finRange _) (c, w) = some i) :
    (K.cdata C).nxt (l.flatMap (K.segL C)) (C.prog.pos u c, w) = some (.inl ⟨u, i⟩) := by
  induction l with
  | nil => exact absurd h (by simp [LocData.nxt])
  | cons j l ih =>
    rw [List.flatMap_cons]
    refine List.find?_append.trans ?_
    by_cases hb : C.prog.pos u c ∈ univ.map (C.prog.pos j)
    · rw [C.prog.data.nxt_cons_of_mem hb, Option.some_inj] at h
      subst h
      have h1 : (K.cdata C).nxt (K.segL C j) (C.prog.pos j c, w) = some (.inl ⟨j, i⟩) := by
        refine List.find?_append.trans ?_
        have h2 := K.nxt_gadL C j p c w
        rw [hi] at h2
        exact congrArg (Option.or · _) h2
      exact congrArg (Option.or · _) h1
    · rw [C.prog.data.nxt_cons_of_notMem hb] at h
      exact (congrArg (Option.or · _) (K.nxt_segL_eq_none C hb w)).trans (ih h)

/-! ### Operators before a good location -/

variable [DecidableEq Out] [Inhabited Lb] {K C} {t : ℕ} {F' : Finset (Fin (K.nc C + 2))}
  {D : Finset (Fin (n + 2))} (hD : Covers K C t F' D) (hec : K.ECFT t)
  (hK : ∀ j p, j ∉ D → K.GadFTAt t (C.prog.sh j) p ∨
    #(gF K C F' j) = 0 ∧ K.GadFT0 t (C.prog.sh j) p) {Q : A.Sh → Prop}

include hD hK in
/-- **Operators on the systems whose first location in the gadget of a good location is faulty**
act on the syndromes alone, on the states that pass the filters for the faults of the EC gadgets
before this location. -/
theorem exists_syndrome_of_idle {u : Fin (n + 2)} (hu : u ∉ D) (hQ : K.Idle Q (C.prog.sh u))
    {g : Fin (A'.ar (C.prog.sh u)) × W → Matrix Lb Lb ℂ}
    (hg : ∀ p x, g x ≠ 1 → (K.gadAt (C.prog.sh u) p).data.Hits (fun i => i ∈ gF K C F' u)
      (List.finRange _) x) :
    ∃ Y, bdec K.code (piKron g) * ((1 : Matrix (Fin (A'.ar (C.prog.sh u)) → Lb') _ ℂ) ⊗ₖ
      K.code.gFilt univ fun c => lead K C F' u (C.prog.pos u c)) =
        (1 : Matrix (Fin (A'.ar (C.prog.sh u)) → Lb') (Fin (A'.ar (C.prog.sh u)) → Lb') ℂ) ⊗ₖ
          Y := by
  obtain ⟨-, ⟨p, hp, v, hv⟩, -⟩ := hQ
  have h1 : ∀ l s, (1 : Matrix (Fin (A'.ar (C.prog.sh u)) × W → Lb) _ ℂ) ∈
      (K.gadAt (C.prog.sh u) p).data.ops (fun i => i ∈ gF K C F' u) v l s := by
    intro l
    induction l with
    | nil => exact fun _ => Submodule.one_le.1 le_rfl
    | cons i l ih =>
      intro s
      have h2 := Submodule.mul_mem_mul (ih ((K.gadAt (C.prog.sh u) p).data.upd i s (v i)))
        (Submodule.mem_map_of_mem (f := (liftA (K.gpos (C.prog.sh u) i)).toLinearMap)
          (locSp_mono (F' := i ∈ gF K C F' u) False.elim _ _ (hv i s)))
      rw [AlgHom.toLinearMap_apply, map_one, Matrix.one_mul] at h2
      exact h2
  have h2 := (K.gadAt (C.prog.sh u) p).data.mul_piKron_mem_ops _ v _ (fun _ => K.s0)
    (h1 (List.finRange _) fun _ => K.s0) (hg p)
  rw [Matrix.one_mul] at h2
  obtain ⟨Y, -, -, hY⟩ := K.mem_prodSub_of_or (hK u p hu) v (fun _ => K.s0)
    (fun c => lead K C F' u (C.prog.pos u c)) (tot_le hD hu) h2
  choose a ha using fun o => Submodule.mem_span_singleton.1 (hp o)
  refine ⟨∑ o, a o • Y o, hY.trans ?_⟩
  ext x y
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, mul_sum, ← ha, smul_eq_mul]
  exact sum_congr rfl fun o _ => by ring

/-- The locations after a cut, on the blocks of a set. -/
abbrev aft (K : Kit A' A W Sc Rb) (C : ACircuit A' n B M Out) (k : ℕ) : List (K.CLoc C) :=
  ((List.finRange (n + 2)).drop k).flatMap (K.segL C)

include hD hK in
/-- **Operators before the good locations after a cut** act on the syndromes alone. -/
theorem exists_passes_of_idle {k : ℕ} {f : B × W → Matrix Lb Lb ℂ}
    (hf : ∀ x, f x ≠ 1 → (K.cdata C).Hits (Fc K C F') (aft K C k) x) {s : (B → Rb) → ℂ}
    (hs : Passes K.code (Rk K C F' D k) s) (S : Finset B)
    (hS : ∀ b ∈ S, ∃ u, FU C k b u ∧ u ∉ D ∧ K.Idle Q (C.prog.sh u)) :
    ∃ s', (∀ φ, bdec K.code (piKron (blkPart S f)) *ᵥ OperatorQEC.tensorVec φ s =
        OperatorQEC.tensorVec φ s') ∧
      Passes K.code (fun b r => b ∉ S ∧ Rk K C F' D k b r) s' := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨s, fun φ => ?_, fun b r h => hs b r h.2⟩
    have h1 : blkPart (∅ : Finset B) f = fun _ => 1 := funext fun x => by simp [blkPart]
    rw [h1, piKron_one, bdec, Matrix.mul_one, gd_unitary, one_mulVec]
  | insert b S hb ih =>
    obtain ⟨s₁, h1, h2⟩ := ih fun b hb => hS b (mem_insert_of_mem hb)
    obtain ⟨u, hu, huD, hQ⟩ := hS b (mem_insert_self _ _)
    obtain ⟨c, -, rfl⟩ := mem_map.1 hu.2.1
    have hc : ∀ c' : Fin (A'.ar (C.prog.sh u)), c' = c := fun c' => Fin.ext (by
      have h3 := c'.isLt.trans_eq hQ.1
      have h4 := c.isLt.trans_eq hQ.1
      omega)
    have hbl : ∀ x ∉ univ.map ((C.prog.pos u).prodMap (Function.Embedding.refl W)),
        blkPart {C.prog.pos u c} f x = 1 := fun x hx => ite_eq_right fun h => hx
      (mem_map.2 ⟨(c, x.2), mem_univ _, Prod.ext (mem_singleton.1 h).symm rfl⟩)
    obtain ⟨Y, hY⟩ := exists_syndrome_of_idle hD hK huD hQ
      (g := fun x => blkPart {C.prog.pos u c} f ((C.prog.pos u x.1), x.2)) (by
        rintro p ⟨c', w⟩ hx
        obtain rfl := hc c'
        have hx' : f (C.prog.pos u c', w) ≠ 1 := fun h => hx (by simp [blkPart, h])
        obtain ⟨i, hi, -⟩ := hQ.2.2 p (c', w)
        obtain ⟨i', h3, h4⟩ := hf _ hx'
        have h5 := K.nxt_flatMap_segL C (nxt_eq_some_iff.2 hu) w p hi
        obtain rfl := Option.some_injective _ (h3.symm.trans h5)
        exact ⟨i, hi, mem_filter.2 ⟨mem_univ _, h4⟩⟩)
    refine ⟨lift (C.prog.pos u) Y *ᵥ s₁, fun φ => ?_, fun b' r h => ?_⟩
    · have h3 : lift (C.prog.pos u) (K.code.gFilt univ fun c => lead K C F' u (C.prog.pos u c)) *ᵥ
          s₁ = s₁ := lift_gFilt_mulVec _ _ fun c' => h2 _ _ (by
        rw [hc c']
        exact ⟨hb, u, hu, huD, rfl⟩)
      have h4 := congrArg (dplace (B := B) (C.prog.pos u)) hY
      rw [dplace_mul, dplace_kronecker, dplace_kronecker, lift_one] at h4
      rw [piKron_blkPart_insert hb, bdec_mul, ← mulVec_mulVec, h1, piKron_eq_lift _ hbl, bdec_lift]
      have h6 : OperatorQEC.tensorVec φ s₁ =
          ((1 : Matrix (B → Lb') (B → Lb') ℂ) ⊗ₖ lift (C.prog.pos u)
            (K.code.gFilt univ fun c => lead K C F' u (C.prog.pos u c))) *ᵥ
              OperatorQEC.tensorVec φ s₁ := by
        rw [kronecker_mulVec_tens, one_mulVec, h3]
      rw [h6, mulVec_mulVec]
      refine (congrArg (· *ᵥ OperatorQEC.tensorVec φ s₁) h4).trans ?_
      rw [kronecker_mulVec_tens, one_mulVec]
    · have hb' : b' ≠ C.prog.pos u c := fun h' => h.1 (h' ▸ mem_insert_self _ _)
      have h5 : BlockCode.place1 b' (K.code.filt r) * lift (C.prog.pos u) Y =
          lift (C.prog.pos u) Y * BlockCode.place1 b' (K.code.filt r) :=
        (lift_mul_piKron_comm _ Y fun a => Function.update_of_ne
          (fun h => hb' (by rw [← h, hc a])) _ _).symm
      rw [mulVec_mulVec, h5, ← mulVec_mulVec,
        h2 b' r ⟨fun h' => h.1 (mem_insert_of_mem h'), h.2⟩]

omit [Inhabited Lb] in
/-- **Operators before the bad locations after a cut** are a part of these locations. -/
theorem mem_inv_of_bad {k : ℕ} (f : B × W → Matrix Lb Lb ℂ) (S : Finset B)
    (hS : ∀ b ∈ S, Pk C D k b) {V : Submodule ℂ ((B → Lb') → ℂ)}
    {x : (B → Lb') × (B → Rb) → ℂ} (hx : x ∈ Inv K.code V (Pk C D k) (Rk K C F' D k)) :
    bdec K.code (piKron (blkPart S f)) *ᵥ x ∈ Inv K.code V (Pk C D k) (Rk K C F' D k) := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : blkPart (∅ : Finset B) f = fun _ => 1 := funext fun x => by simp [blkPart]
    rw [h1, piKron_one, bdec, Matrix.mul_one, gd_unitary, one_mulVec]
    exact hx
  | insert b S hb ih =>
    let pos : Unit ↪ B := ⟨fun _ => b, fun _ _ _ => rfl⟩
    have h1 : ∀ x ∉ univ.map (pos.prodMap (Function.Embedding.refl W)), blkPart {b} f x = 1 :=
      fun x hx => ite_eq_right fun h => hx
        (mem_map.2 ⟨((), x.2), mem_univ _, Prod.ext (mem_singleton.1 h).symm rfl⟩)
    rw [piKron_blkPart_insert hb, bdec_mul, ← mulVec_mulVec, piKron_eq_lift _ h1, bdec_lift]
    refine inv_step_ec_bad pos _ (hS b (mem_insert_self _ _)) (fun _ h => h) (fun b' r h => ?_)
      (ih fun b hb => hS b (mem_insert_of_mem hb))
    refine ⟨fun hbb => ?_, h⟩
    obtain ⟨u, hu, huD⟩ := hS b (mem_insert_self _ _)
    obtain ⟨u', hu', huD', -⟩ := h
    exact huD' (hu.unique (hbb ▸ hu') ▸ huD)

/-- The operators that map, in decoded coordinates, the states `I` to the states `J`. -/
def mapsSub (Q : BlockCode (W → Lb) Lb' Rb) (I J : Submodule ℂ ((B → Lb') × (B → Rb) → ℂ)) :
    Submodule ℂ (Matrix (B × W → Lb) (B × W → Lb) ℂ) where
  carrier := {N | ∀ x ∈ I, bdec Q N *ᵥ x ∈ J}
  add_mem' {N N'} h h' x hx := by
    have h1 : bdec Q (N + N') = bdec Q N + bdec Q N' := by
      simp only [bdec, Matrix.mul_add, Matrix.add_mul]
    rw [h1, Matrix.add_mulVec]
    exact J.add_mem (h x hx) (h' x hx)
  zero_mem' x _ := by
    rw [bdec, Matrix.mul_zero, Matrix.zero_mul, zero_mulVec]
    exact J.zero_mem
  smul_mem' c N h x hx := by
    rw [bdec, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec]
    exact J.smul_mem c (h x hx)

omit [Inhabited Lb] in
theorem mem_mapsSub {Q : BlockCode (W → Lb) Lb' Rb}
    {I J : Submodule ℂ ((B → Lb') × (B → Rb) → ℂ)} {N : Matrix (B × W → Lb) (B × W → Lb) ℂ} :
    N ∈ mapsSub Q I J ↔ ∀ x ∈ I, bdec Q N *ᵥ x ∈ J := Iff.rfl

include hD hK in
/-- Operators before the good locations after a cut commute with a logical operator, on the states
of the simulation. -/
theorem logical_comm_of_idle {k : ℕ} {f : B × W → Matrix Lb Lb ℂ}
    (hf : ∀ x, f x ≠ 1 → (K.cdata C).Hits (Fc K C F') (aft K C k) x) (S : Finset B)
    (hS : ∀ b ∈ S, ∃ u, FU C k b u ∧ u ∉ D ∧ K.Idle Q (C.prog.sh u))
    (U : Matrix (B → Lb') (B → Lb') ℂ) {V : Submodule ℂ ((B → Lb') → ℂ)}
    {y : (B → Lb') × (B → Rb) → ℂ} (hy : y ∈ Inv K.code V (Pk C D k) (Rk K C F' D k)) :
    (U ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) *ᵥ (bdec K.code (piKron (blkPart S f)) *ᵥ y) =
      bdec K.code (piKron (blkPart S f)) *ᵥ ((U ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) *ᵥ y) := by
  generalize hX : bdec K.code (piKron (blkPart S f)) = X
  have h2 : Inv K.code V (Pk C D k) (Rk K C F' D k) ≤ LinearMap.eqLocus
      ((U ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) * X).mulVecLin
      (X * (U ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ))).mulVecLin := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, v, s, hg, hv, hs, rfl⟩
    obtain ⟨s', h3, -⟩ := exists_passes_of_idle hD hK hf hs S hS
    rw [hX] at h3
    change ((U ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) * X) *ᵥ _ = (X * _) *ᵥ _
    rw [← mulVec_mulVec, ← mulVec_mulVec, h3, kronecker_mulVec_tens, kronecker_mulVec_tens,
      one_mulVec, one_mulVec, h3]
  have h3 : ((U ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) * X) *ᵥ y =
      (X * (U ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ))) *ᵥ y := h2 hy
  rwa [← mulVec_mulVec, ← mulVec_mulVec] at h3

omit [Inhabited Lb] in
/-- **A logical operator after a cut**: the operators on the blocks whose next location is bad stay
before it. -/
theorem logical_mem_inv {k : ℕ} (U : Matrix (B → Lb') (B → Lb') ℂ)
    {V : Submodule ℂ ((B → Lb') → ℂ)} {y : (B → Lb') × (B → Rb) → ℂ}
    (hy : y ∈ Inv K.code V (Pk C D k) (Rk K C F' D k)) :
    (U ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) *ᵥ y ∈
      Inv K.code (act (Submodule.span ℂ {U} * C.prog.data.jn (· ∈ D)
        ((List.finRange (n + 2)).drop k)) V) (Pk C D k) (Rk K C F' D k) := by
  have h : Inv K.code V (Pk C D k) (Rk K C F' D k) ≤
      (Inv K.code (act (Submodule.span ℂ {U} * C.prog.data.jn (· ∈ D)
        ((List.finRange (n + 2)).drop k)) V) (Pk C D k) (Rk K C F' D k)).comap
          (U ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)).mulVecLin := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, v, s, hg, hv, hs, rfl⟩
    change (U ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) *ᵥ _ ∈ Inv _ _ _ _
    rw [kronecker_mulVec_tens, one_mulVec, mulVec_mulVec]
    refine Submodule.subset_span ⟨fun _ => 1, (U * piKron g) *ᵥ v, s, fun _ _ => rfl, mem_act
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self U)
        (Submodule.subset_span ⟨g, fun b hb => ?_, rfl⟩)) hv, hs, by rw [piKron_one, one_mulVec]⟩
    obtain ⟨u, hu, huD⟩ := by_contra fun h => hb (hg b h)
    exact ⟨u, nxt_eq_some_iff.2 hu, huD⟩
  exact h hy

include hD hK in
/-- **The step of the simulation across a logical operator**, followed by operators `S` that absorb
the products of operators before the faulty locations. -/
theorem maps_cut {k : ℕ} (hQ : ∀ b u, C.nxt k b = some u → K.Idle Q (C.prog.sh u))
    (U : Matrix (B → Lb') (B → Lb') ℂ) {S : Submodule ℂ (Matrix (B × W → Lb) (B × W → Lb) ℂ)}
    (hS : ∀ N ∈ S, ∀ f : B × W → Matrix Lb Lb ℂ,
      (∀ x, f x ≠ 1 → (K.cdata C).Hits (Fc K C F') (aft K C k) x) → N * piKron f ∈ S)
    {V : Submodule ℂ ((B → Lb') → ℂ)} {J : Submodule ℂ ((B → Lb') × (B → Rb) → ℂ)}
    (hJ : Maps K.code S
      (Inv K.code (act (Submodule.span ℂ {U} * C.prog.data.jn (· ∈ D)
        ((List.finRange (n + 2)).drop k)) V) (Pk C D k) (Rk K C F' D k)) J) :
    Maps K.code (S *
      (Submodule.span ℂ {K.logOp U} * (K.cdata C).jn (Fc K C F') (aft K C k)))
      (Inv K.code V (Pk C D k) (Rk K C F' D k)) J := by
  classical
  have key : ∀ N ∈ S, ∀ f : B × W → Matrix Lb Lb ℂ,
      (∀ x, f x ≠ 1 → (K.cdata C).Hits (Fc K C F') (aft K C k) x) →
        ∀ x ∈ Inv K.code V (Pk C D k) (Rk K C F' D k),
          bdec K.code (N * (K.logOp U * piKron f)) *ᵥ x ∈ J := by
    intro N hN f hf x hx
    set P : Finset B := univ.filter (Pk C D k) with hP
    set G : Finset B := univ.filter fun b => ∃ u, FU C k b u ∧ u ∉ D ∧ K.Idle Q (C.prog.sh u)
    have hG : ∀ b ∈ G, ∃ u, FU C k b u ∧ u ∉ D ∧ K.Idle Q (C.prog.sh u) := fun b hb =>
      (mem_filter.1 hb).2
    -- there is no operator on the blocks on which no location acts
    have hPG : blkPart Pᶜ f = blkPart G f := funext fun ⟨b, w⟩ => by
      unfold blkPart
      cases hu : C.nxt k b with
      | none =>
        have h1 : f (b, w) = 1 := by
          by_contra h
          obtain ⟨i, hi, -⟩ := hf _ h
          rw [aft, K.nxt_flatMap_segL_eq_none C hu w] at hi
          cases hi
        simp [h1]
      | some u =>
        have hu' := nxt_eq_some_iff.1 hu
        refine if_congr ?_ rfl rfl
        rw [mem_compl, mem_filter, mem_filter]
        exact ⟨fun h => ⟨mem_univ _, u, hu', fun hD => h ⟨mem_univ _, u, hu', hD⟩, hQ b u hu⟩,
          fun ⟨_, u', h1, h2, _⟩ ⟨_, u'', h3, h4⟩ => h2 (h1.unique h3 ▸ h4)⟩
    have hy := mem_inv_of_bad (K := K) (F' := F') f P (fun b hb => (mem_filter.1 hb).2) hx
    have h4 := hJ _ (hS N hN (blkPart G f) fun x hx => hf x fun h => hx (by simp [blkPart, h])) _
      (logical_mem_inv U hy)
    rw [bdec_mul, ← mulVec_mulVec, ← logical_comm_of_idle hD hK hf G hG U hy] at h4
    rw [bdec_mul, bdec_mul, bdec_logOp, piKron_eq_blkPart P f, hPG, bdec_mul, ← mulVec_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec]
    exact h4
  have h : S *
      (Submodule.span ℂ {K.logOp U} * (K.cdata C).jn (Fc K C F') (aft K C k)) ≤
      mapsSub K.code (Inv K.code V (Pk C D k) (Rk K C F' D k)) J := by
    refine Submodule.mul_le.2 fun N hN Z hZ => ?_
    unfold LocData.jn at hZ
    rw [Submodule.span_mul_span] at hZ
    induction hZ using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨_, hU, _, ⟨f, hf, rfl⟩, rfl⟩ := hZ
      rw [Set.mem_singleton_iff.1 hU]
      exact mem_mapsSub.2 (key N hN f hf)
    | zero =>
      rw [Matrix.mul_zero]
      exact Submodule.zero_mem _
    | add X Y _ _ hX hY =>
      rw [Matrix.mul_add]
      exact Submodule.add_mem _ hX hY
    | smul a X _ hX =>
      rw [Matrix.mul_smul]
      exact Submodule.smul_mem _ a hX
  exact fun N hN => h hN

end Kit

end HilbertMB
