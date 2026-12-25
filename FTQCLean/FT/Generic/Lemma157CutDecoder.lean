/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157CutLevel
import FTQCLean.FT.Generic.Lemma157Fragile

/-!
# Lemma 15.7 from an arbitrary initial state, with a logical operator between two locations

Gottesman, Section 15.8.3, Lemma 15.7. The first locations of a circuit on its systems
(`Kit.ACircuit.startSet`) are counted as bad, so that the state before them is arbitrary
(`Kit.ACircuit.cutSpan`). If the gadgets of these locations act on every system of their blocks,
the first locations of the simulation are in these gadgets, and the decoder of one level maps the
fault runs of the simulation on a fault path from an arbitrary initial state to fault runs of the
circuit on its bad locations from an arbitrary initial state.

## Main definitions

* `Kit.cutPos`: the first location of the segment of a location in the simulation.
* `Kit.ACircuit.FirstIn`: the first locations from a time on have shapes in a given set.

## Main statements

* `Kit.slice_mem_cutOps`: one fault run, with a logical operator between two locations.
* `Kit.covers_union`: the bad locations with the first locations of the circuit.
* `Kit.isSpanDecoder_runDec_cut`: **the decoder of one level** from an arbitrary initial state, with
  a logical operator between two locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Theorem 15.5, Lemma 15.7, eqs. (15.62), (15.63); Procedure 14.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip Compile QHam

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]

/-- **The first location from the time `k` on, on every system on which there is one, has a shape in
`Q`.** -/
def ACircuit.FirstIn {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
    (C : ACircuit A n B M Out) (Q : A.Sh → Prop) (k : ℕ) : Prop :=
  ∀ b j, C.nxt k b = some j → Q (C.prog.sh j)

variable (K : Kit A' A W Sc Rb) {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  (C : ACircuit A' n B M Out)

/-! ### The cut of the simulation -/

/-- **The number of the locations of the simulation before the segment of the location `k`.** -/
noncomputable def cutPos (k : ℕ) : ℕ :=
  (((List.finRange (n + 2)).take k).flatMap (K.segL C)).length

theorem map_locE_eq (k : ℕ) : (List.finRange (K.nc C + 2)).map (K.locE C) =
    ((List.finRange (n + 2)).take k).flatMap (K.segL C) ++ aft K C k := by
  rw [K.map_locE C, aft, ← List.flatMap_append, List.take_append_drop]
  rfl

theorem take_cutPos (k : ℕ) : ((List.finRange (K.nc C + 2)).take (K.cutPos C k)).map (K.locE C) =
    ((List.finRange (n + 2)).take k).flatMap (K.segL C) := by
  rw [List.map_take, K.map_locE_eq C k, cutPos, List.take_left]

theorem drop_cutPos (k : ℕ) : ((List.finRange (K.nc C + 2)).drop (K.cutPos C k)).map (K.locE C) =
    aft K C k := by
  rw [List.map_drop, K.map_locE_eq C k, cutPos, List.drop_left]

variable {K C}

/-- **The first location of the simulation on a system after a cut** is in the gadget of the first
location of the circuit on its block. -/
theorem nxt_compile {k : ℕ} {b : B} {u : Fin (n + 2)} (hu : C.nxt k b = some u) {Q : A.Sh → Prop}
    (hQ : K.Idle Q (C.prog.sh u)) (w : W) :
    ∃ i, (K.compile C).nxt (K.cutPos C k) (b, w) = some ((K.locE C).symm (.inl ⟨u, i⟩)) ∧
      Q (K.gsh (C.prog.sh u) i) := by
  obtain ⟨c, -, rfl⟩ := mem_map.1 (nxt_eq_some_iff.1 hu).2.1
  obtain ⟨-, ⟨p, -⟩, h⟩ := hQ
  obtain ⟨i, hi, hQi⟩ := h p (c, w)
  refine ⟨i, ?_, hQi⟩
  have h1 := K.nxt_flatMap_segL C hu w p hi
  rw [← aft, ← K.drop_cutPos C k] at h1
  have h2 := (K.cdata C).nxt_comap (K.locE C) ((List.finRange (K.nc C + 2)).drop (K.cutPos C k))
    (C.prog.pos u c, w)
  rw [h1] at h2
  obtain ⟨x, hx, h3⟩ := Option.map_eq_some_iff.1 h2.symm
  rw [← h3, Equiv.symm_apply_apply]
  exact hx

/-- If a location of the simulation after a cut acts on a system, a location of the circuit acts on
its block. -/
theorem exists_nxt_of_compile {k : ℕ} {b : B} {w : W} {x : Fin (K.nc C + 2)}
    (hx : (K.compile C).nxt (K.cutPos C k) (b, w) = some x) : ∃ u, C.nxt k b = some u := by
  refine Option.ne_none_iff_exists'.1 fun hb => ?_
  have h2 := (K.cdata C).nxt_comap (K.locE C) ((List.finRange (K.nc C + 2)).drop (K.cutPos C k))
    (b, w)
  rw [K.drop_cutPos C k, aft, K.nxt_flatMap_segL_eq_none C hb w] at h2
  have h3 : ((K.cdata C).comap (K.locE C)).nxt
      ((List.finRange (K.nc C + 2)).drop (K.cutPos C k)) (b, w) = some x := hx
  rw [h3] at h2
  cases h2

/-- The first locations of the simulation have shapes that idle, if those of the circuit do. -/
theorem firstIn_compile {k : ℕ} {Q : A.Sh → Prop} (h : C.FirstIn (K.Idle Q) k) :
    (K.compile C).FirstIn Q (K.cutPos C k) := by
  rintro ⟨b, w⟩ x hx
  obtain ⟨u, hu⟩ := exists_nxt_of_compile hx
  obtain ⟨i, h1, h2⟩ := nxt_compile hu (h b u hu) w
  obtain rfl := Option.some_injective _ (h1.symm.trans hx)
  change Q (K.csh C (K.locE C ((K.locE C).symm (.inl ⟨u, i⟩))))
  rw [Equiv.apply_symm_apply]
  exact h2

/-- The first locations of the simulation are in the gadgets of the first locations of the
circuit. -/
theorem exists_of_mem_startSet {Q : A.Sh → Prop} (h : C.FirstIn (K.Idle Q) 0)
    {x : Fin (K.nc C + 2)} (hx : x ∈ (K.compile C).startSet) :
    ∃ u ∈ C.startSet, ∃ i, K.locE C x = .inl ⟨u, i⟩ := by
  obtain ⟨⟨b, w⟩, hbw⟩ := (mem_filter.1 hx).2
  have h0 : K.cutPos C 0 = 0 := by
    rw [cutPos, List.take_zero, List.flatMap_nil, List.length_nil]
  obtain ⟨u, hu⟩ := exists_nxt_of_compile (k := 0) (h0.symm ▸ hbw)
  obtain ⟨i, h1, -⟩ := nxt_compile hu (h b u hu) w
  rw [cutPos, List.take_zero, List.flatMap_nil, List.length_nil, hbw, Option.some_inj] at h1
  exact ⟨u, mem_filter.2 ⟨mem_univ _, b, hu⟩, i, by rw [h1, Equiv.apply_symm_apply]⟩

variable [DecidableEq Out] {t : ℕ}

omit [DecidableEq Out] in
theorem nFaults_union_of_notMem {F' S : Finset (Fin (K.nc C + 2))} {l : List (Fin (K.nc C + 2))}
    (h : ∀ x ∈ S, x ∉ l) : nFaults (F' ∪ S) l = nFaults F' l := by
  unfold nFaults
  rw [filter_union, filter_false_of_mem h, union_empty]

omit [DecidableEq Out] in
theorem gF_union_of_notMem {F' S : Finset (Fin (K.nc C + 2))} {S₀ : Finset (Fin (n + 2))}
    (hS : ∀ x ∈ S, ∃ u ∈ S₀, ∃ i, K.locE C x = .inl ⟨u, i⟩) {j : Fin (n + 2)} (hj : j ∉ S₀) :
    gF K C (F' ∪ S) j = gF K C F' j := by
  ext i
  constructor
  · intro hi
    refine mem_filter.2 ⟨mem_univ _, (mem_union.1 (mem_filter.1 hi).2).resolve_right fun hx => ?_⟩
    obtain ⟨u, hu, i', h1⟩ := hS _ hx
    rw [Equiv.apply_symm_apply] at h1
    cases h1
    exact hj hu
  · exact fun hi => mem_filter.2 ⟨mem_univ _, mem_union_left _ (mem_filter.1 hi).2⟩

/-- **Faults in the gadgets of some locations, which are counted as bad**, do not count for the
other locations. -/
theorem covers_union {F' S : Finset (Fin (K.nc C + 2))} {D S₀ : Finset (Fin (n + 2))}
    (hD : Covers K C t F' D) (hS : ∀ x ∈ S, ∃ u ∈ S₀, ∃ i, K.locE C x = .inl ⟨u, i⟩) :
    Covers K C t (F' ∪ S) (D ∪ S₀) := by
  intro j hj
  rw [mem_union, not_or] at hj
  have hec : ∀ k, ∀ x ∈ S, x ∉ ecList (K.ce C) k := by
    intro k x hx hxk
    obtain ⟨u, -, i, h1⟩ := hS x hx
    rw [K.ecList_eq C k] at hxk
    obtain ⟨i', -, rfl⟩ := List.mem_map.1 hxk
    rw [K.locE_ecLoc] at h1
    cases h1
  have hg := gF_union_of_notMem (F' := F') hS hj.2
  have hl : ∀ b, lead K C (F' ∪ S) j b = lead K C F' j b := fun b =>
    sum_congr rfl fun k _ => nFaults_union_of_notMem (hec k)
  refine le_trans (Nat.add_le_add ?_ ?_) (hD j hj.1)
  · unfold tot
    rw [hg]
    simp only [hl, le_refl]
  · refine card_le_card fun x hx => ?_
    obtain ⟨hx, hxk⟩ := mem_filter.1 hx
    obtain ⟨k, h1, h2, h3⟩ := (mem_keptList _ _).1 hxk
    refine mem_filter.2 ⟨(mem_union.1 hx).resolve_right fun h => hec k x h ((mem_ecList _).2 h1),
      (mem_keptList _ _).2 ⟨k, h1, h2, fun h => h3 (mem_union_left _ h)⟩⟩

/-! ### One fault run -/

variable [Inhabited Lb] {F' : Finset (Fin (K.nc C + 2))}
  {D : Finset (Fin (n + 2))} (hD : Covers K C t F' D) (hec : K.ECFT t)
  (hK : ∀ j p, j ∉ D → K.GadFTAt t (C.prog.sh j) p ∨
    #(gF K C F' j) = 0 ∧ K.GadFT0 t (C.prog.sh j) p) {Q : A.Sh → Prop}

omit [Inhabited Lb] in
/-- **Every state is a state of the simulation from an arbitrary logical state**, if the first
locations are counted as bad. -/
theorem mem_inv_top (hst : C.startSet ⊆ D) (x : (B → Lb') × (B → Rb) → ℂ) :
    x ∈ Inv K.code ⊤ (Pk C D 0) (Rk K C F' D 0) := by
  classical
  rw [pi_eq_sum_univ x]
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun _ => 1, Pi.single p.1 1, Pi.single p.2 1, fun _ _ => rfl, trivial, ?_, ?_⟩)
  · rintro b r ⟨u, hu, hu', -⟩
    exact absurd (hst (mem_filter.2 ⟨mem_univ _, b, nxt_eq_some_iff.2 hu⟩)) hu'
  · rw [piKron_one, one_mulVec]
    funext ⟨q₁, q₂⟩
    obtain ⟨p₁, p₂⟩ := p
    by_cases h1 : q₁ = p₁
    · subst h1
      by_cases h2 : q₂ = p₂
      · subst h2
        simp [OperatorQEC.tensorVec]
      · simp [OperatorQEC.tensorVec, h2, Ne.symm h2]
    · simp [OperatorQEC.tensorVec, h1, Ne.symm h1]

include hD hec hK in
/-- **Lemma 15.7 for one level, with a logical operator between two locations** (Gottesman, Section
15.8.3): from an arbitrary initial state, a fault run of the compiled circuit on `F'` with the
logical operator `U` before the segment of the location `k` is, in decoded coordinates and for every
value `s` of the syndromes, a fault run of `C` on `D` with `U` before `k`, if the first locations
after the cut have shapes that idle. -/
theorem slice_mem_cutOps {k : ℕ} (hk : k ≤ n + 2) (hQ : C.FirstIn (K.Idle Q) k)
    (U : Matrix (B → Lb') (B → Lb') ℂ) {w : ∀ x, A.Ov ((K.compile C).prog.sh x)}
    (hst : C.startSet ⊆ D) {ξ : (B × W → Lb) → ℂ}
    (hξ : ξ ∈ act ((K.compile C).prog.data.cutOps (· ∈ F') w (K.logOp U)
      ((List.finRange (K.nc C + 2)).take (K.cutPos C k))
      ((List.finRange (K.nc C + 2)).drop (K.cutPos C k)) (K.compile C).m0) ⊤) (s : B → Rb) :
    (fun l => (gd K.code (Equiv.refl (B × W)) *ᵥ ξ) (l, s)) ∈
      act (C.prog.data.cutOps (· ∈ D) (dvisC w) U ((List.finRange (n + 2)).take k)
        ((List.finRange (n + 2)).drop k) C.m0) ⊤ := by
  have h := (K.cdata C).cutOps_comap (K.locE C) (F := Fc K C F') (F' := (· ∈ F'))
    (fun x => by rw [Fc, Equiv.symm_apply_apply]) (toC w) (K.logOp U)
    ((List.finRange (K.nc C + 2)).take (K.cutPos C k))
    ((List.finRange (K.nc C + 2)).drop (K.cutPos C k)) (C.m0, fun _ => K.s0)
  rw [K.take_cutPos C k, K.drop_cutPos C k, funext (toC_locE w)] at h
  have h1 := maps_range hD hec hK (toC w) ⊤ (C.m0, fun _ => K.s0) 0 k
    (by omega)
  rw [List.drop_zero, zero_add] at h1
  have h2 := maps_range hD hec hK (toC w) (act (Submodule.span ℂ {U} * C.prog.data.jn (· ∈ D)
      ((List.finRange (n + 2)).drop k)) (act (C.prog.data.ops (· ∈ D) (dvisC w)
        ((List.finRange (n + 2)).take k) C.m0) ⊤))
    ((K.cdata C).memL (toC w) (((List.finRange (n + 2)).take k).flatMap (K.segL C))
      (C.m0, fun _ => K.s0)) k (n + 2 - k) (by omega)
  rw [List.take_of_length_le (by simp), memL_flatMap_segL_fst] at h2
  have h3 := Maps.mul (maps_cut hD hK hQ U
    (fun N hN f hf => (K.cdata C).mul_piKron_mem_ops _ _ _ _ hN hf) h2) h1
  have h4 : ∀ N ∈ (K.compile C).prog.data.cutOps (· ∈ F') w (K.logOp U)
      ((List.finRange (K.nc C + 2)).take (K.cutPos C k))
      ((List.finRange (K.nc C + 2)).drop (K.cutPos C k)) (K.compile C).m0, ∀ x,
      (fun l => (gd K.code (Equiv.refl (B × W)) *ᵥ (N *ᵥ x)) (l, s)) ∈
        act (C.prog.data.cutOps (· ∈ D) (dvisC w) U ((List.finRange (n + 2)).take k)
          ((List.finRange (n + 2)).drop k) C.m0) ⊤ := by
    intro N hN x
    have h4 := slice_mem_of_mem_inv (fun b ⟨u, hu, _⟩ =>
      absurd u.isLt (((Nat.add_sub_cancel' hk).symm.le.trans hu.1).not_gt))
        (h3 N (h.le hN) _ (mem_inv_top hst (gd K.code (Equiv.refl (B × W)) *ᵥ x))) s
    have h5 : bdec K.code N *ᵥ (gd K.code (Equiv.refl (B × W)) *ᵥ x) =
        gd K.code (Equiv.refl (B × W)) *ᵥ (N *ᵥ x) := by
      rw [mulVec_mulVec, mulVec_mulVec, bdec, Matrix.mul_assoc, gd_isometry, Matrix.mul_one]
    rw [h5, act_act, act_act] at h4
    exact h4
  exact (act_le (J := (act _ ⊤).comap ({
    toFun := fun ξ l => (gd K.code (Equiv.refl (B × W)) *ᵥ ξ) (l, s)
    map_add' := fun ξ ξ' => funext fun l => congrFun (mulVec_add _ ξ ξ') (l, s)
    map_smul' := fun c ξ => funext fun l => congrFun (mulVec_smul _ c ξ) (l, s) } :
      ((B × W → Lb) → ℂ) →ₗ[ℂ] (B → Lb') → ℂ))).2 (fun N hN x _ => h4 N hN x) hξ

/-! ### The decoder of one level -/

variable {fr' : A'.Sh → Bool}

omit [DecidableEq Out] in
/-- **Lemma 15.7 for one level, from an arbitrary initial state and with a logical operator between
two locations** (Gottesman, Section 15.8.3 with Section 13.5). Let the kit be fault tolerant with
the fragile shapes `fr'` for a code correcting `t` errors, the gadgets of the fragile shapes having
at least `t + 1` locations, and let the first locations of `C` on every block, from the beginning
and from the location `k` on, have shapes that idle. The decoder `runDec` maps the fault runs of the
compiled circuit on a fault path, from an arbitrary initial state and with the logical operator `U`
before the segment of `k`, to such fault runs of `C` on its bad locations with `U` before `k`. -/
theorem isSpanDecoder_runDec_cut (hK : K.IsFTF t fr')
    (hsz : ∀ σ, fr' σ = true → t + 1 ≤ K.ng σ + 2) {k : ℕ} (hk : k ≤ n + 2)
    (h0 : C.FirstIn (K.Idle Q) 0) (hQ : C.FirstIn (K.Idle Q) k)
    (U : Matrix (B → Lb') (B → Lb') ℂ) :
    IsSpanDecoder ((K.compile C).cutSpan (K.logOp U) (K.cutPos C k)) (C.cutSpan U k)
      (K.badF C fr' t) (K.compile C).readR C.readR ((K.compile C).Rec × (B → Rb))
        (K.runDec C) where
  isRec := isRecDecoder_runDec
  mem Φ ξ hξ := by
    classical
    obtain ⟨Φ', h1, h2, h3⟩ := exists_superset_badF (C := C) hsz Φ
    have hS := fun x => exists_of_mem_startSet (K := K) (C := C) h0 (x := x)
    have hD := covers_union (covers_bd K C t Φ') hS
    have hG : ∀ j p, j ∉ Bd K C t Φ' ∪ C.startSet → K.GadFTAt t (C.prog.sh j) p ∨
        #(gF K C (Φ' ∪ (K.compile C).startSet) j) = 0 ∧ K.GadFT0 t (C.prog.sh j) p := by
      intro j p hj
      rw [mem_union, not_or] at hj
      cases hf : fr' (C.prog.sh j)
      · exact Or.inl (hK.gad _ hf p)
      · exact Or.inr ⟨by rw [gF_union_of_notMem hS hj.2, h3 j hf hj.1], hK.gad0 _ hf p⟩
    rintro ⟨o', s⟩ o
    by_cases ho : o = K.decR C o'
    · have h := slice_mem_cutOps hD hK.ec hG hk hQ U subset_union_right (act_mono
        (LocData.cutOps_mono _ (fun i hi => union_subset_union_left h1 hi) _ _ _ _ _) le_rfl
          (hξ o')) s
      rw [h2, ← visR_decR, ← ho] at h
      exact (congrArg (· ∈ _) (funext fun l => ite_eq_left ho)).mpr h
    · exact (congrArg (· ∈ _) (funext fun l => ite_eq_right ho)).mpr (Submodule.zero_mem _)

end Kit

end HilbertMB
