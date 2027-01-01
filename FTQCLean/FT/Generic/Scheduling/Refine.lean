/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Scheduling.Reorder

/-!
# A circuit whose locations are performed by several locations

Gottesman, Section 15.2.2 with Lemma 15.7: a location of a circuit that cannot be performed directly
is replaced by several locations, which use further systems. Every location of the new circuit
belongs to at most one location of the old one; those that belong to none act only on the further
systems. If a location `j` of the old circuit has no fault among its own locations, these perform
`j` on the old systems and leave the further systems as they are, so that nothing is assumed about
the state of the further systems. If one of them is faulty, they perform some operator on the
systems of `j` and on further systems. Hence the fault runs of the new circuit are fault runs of the
old one, a location being faulty if one of its own locations is.

## Main definitions

* `Kit.LocData.Refines`: a family of locations that performs the locations of another one.

## Main statements

* `Kit.LocData.Refines.cutOps_le`: the fault runs of the new locations.
* `Kit.LocData.Refines.exists_isSpanDecoder`: **the decoder from the new circuit to the old one**
  (Lemma 15.7, eqs. (15.62), (15.63)).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.2, Section 15.8.3, Lemma 15.7, eqs. (15.62), (15.63).
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip Compile QHam

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

/-! ### Operators on few systems -/

section Support

variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] (ι : V ↪ V')

omit [Fintype Lb] [DecidableEq Lb] [DecidableEq V] in
/-- The blocks of a product operator are multiples of the product of its factors on `V`. -/
theorem piKron_mem_slicesM {S : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ)}
    {f : V' → Matrix Lb Lb ℂ} (h : piKron (fun a => f (ι a)) ∈ S) :
    piKron f ∈ slicesM (splitEmb ι) S := by
  intro z z'
  convert S.smul_mem (∏ b : {b // b ∉ univ.map ι}, f b (z b) (z' b)) h using 1
  ext x x'
  change ∏ b, f b ((splitEmb ι).symm (x, z) b) ((splitEmb ι).symm (x', z') b) =
    (∏ b : {b // b ∉ univ.map ι}, f b (z b) (z' b)) * ∏ a, f (ι a) (x a) (x' a)
  have h1 : ∀ g : V' → ℂ, ∏ b ∈ (univ.map ι)ᶜ, g b = ∏ b : {b // b ∉ univ.map ι}, g b := fun g =>
    Finset.prod_subtype _ (fun _ => mem_compl) g
  rw [← Finset.prod_mul_prod_compl (univ.map ι), Finset.prod_map, mul_comm, h1]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Fintype.prod_congr _ _ fun b => ?_
    rw [splitEmb_symm_of_notMem ι _ b.property, splitEmb_symm_of_notMem ι _ b.property]
  · refine Fintype.prod_congr _ _ fun a => ?_
    rw [splitEmb_symm_apply, splitEmb_symm_apply]

omit [Fintype V'] in
/-- The operators on `V'` whose blocks act on the systems `S`. -/
theorem mem_slicesM_of_isSupportedOn {N : Matrix (V' → Lb) (V' → Lb) ℂ} {R : Finset V'}
    (hN : Matrix.IsSupportedOn (X := fun _ : V' => Lb) N R) {σ : A.Sh} {pos : Fin (A.ar σ) ↪ V}
    (hR : ∀ v, ι v ∈ R → v ∈ univ.map pos) (p : A.P σ) (v : A.Ov σ) :
    N ∈ slicesM (splitEmb ι) ((locSp σ True p v).map (liftA pos).toLinearMap) := fun z z' =>
  (mem_locSp_map_iff_of_fault pos trivial p v _).2 (isSupportedOn_block ι hN hR z z')

/-- Two sets of operators whose blocks lie in `S` and in `S'`, one after the other. -/
theorem mul_le_slicesM {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Finite Z] (E : P ≃ X × Z) {S S' : Submodule ℂ (Matrix X X ℂ)}
    {N N' : Submodule ℂ (Matrix P P ℂ)} (h : N ≤ slicesM E S) (h' : N' ≤ slicesM E S') :
    N * N' ≤ slicesM E (S * S') :=
  (mul_le_mul' h h').trans (slicesM_mul_le E S S')

end Support

/-! ### Locations that perform other locations -/

namespace LocData

variable {V V' Mm I J : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype I]
  [DecidableEq J]

/-- The location to which a location belongs, or the location itself. -/
def blockOf (own : I → Option J) (x : I) : J ⊕ I := (own x).elim (.inr x) .inl

/-- The place in time of the locations that belong to `j`, for a place `key j`, and of a location
that belongs to none. -/
def blockKey (T : I → ℕ) (key : J → ℕ) : J ⊕ I → ℕ :=
  Sum.elim (fun j => 2 * key j) fun x => 2 * T x + 1

/-- **A family of locations `D'` with times `T` that performs the locations of `D`** (Gottesman,
Section 15.2.2), the systems `V` of `D` being among those of `D'`: the location `x` belongs to the
location `own x`, if any, and `out j` is the outcome of the location `j`. -/
structure Refines (D' : LocData A V' Mm I) (T : I → ℕ) (h2 : 2 ≤ Fintype.card I)
    (D : LocData A V Mm J) (key : J → ℕ) (ι : V ↪ V') (own : I → Option J)
    (out : ∀ j, (∀ x, A.Ov (D'.sh x)) → A.Ov (D.sh j)) : Prop where
  /-- The locations of `j` act on the systems of `j` and on systems outside `V`. -/
  mem_blk : ∀ x j b, own x = some j → ι b ∈ univ.map (D'.pos x) → b ∈ univ.map (D.pos j)
  /-- On every system of `j` one of the locations of `j` acts. -/
  exists_blk : ∀ j, ∀ b ∈ univ.map (D.pos j), ∃ x, own x = some j ∧ ι b ∈ univ.map (D'.pos x)
  /-- The other locations act outside `V` and do not change the memory. -/
  free : ∀ x, own x = none → (∀ b, ι b ∉ univ.map (D'.pos x)) ∧ ∀ m o, D'.upd x m o = m
  /-- Different locations of one time are independent, and so are two locations whose order in time
  is not that of the locations of `D` they belong to. -/
  indep : ∀ x y, x ≠ y → T x ≤ T y → (T y ≤ T x ∨ blockOf own x ≠ blockOf own y ∧
    blockKey T key (blockOf own y) ≤ blockKey T key (blockOf own x)) → D'.Indep x y
  /-- The first location on a system outside `V` belongs to no location. -/
  lane : ∀ z ∉ univ.map ι, ∀ y, z ∈ univ.map (D'.pos y) → own y ≠ none →
    ∃ x, z ∈ univ.map (D'.pos x) ∧ T x < T y
  /-- The memory after the locations of `j`. -/
  memL : ∀ j v m, D'.memL v (timeList T h2 fun x => own x = some j) m = D.upd j m (out j v)
  /-- Without faults the locations of `j` perform `j`. -/
  ops : ∀ j v m, D'.ops (fun _ => False) v (timeList T h2 fun x => own x = some j) m ≤
    slicesM (splitEmb ι) ((locSp (D.sh j) False (D.sel j m) (out j v)).map
      (liftA (D.pos j)).toLinearMap)

namespace Refines

/-- The locations that belong to `j`, in the order of their times, or the location itself. -/
noncomputable def blk (T : I → ℕ) (h2 : 2 ≤ Fintype.card I) (own : I → Option J) :
    J ⊕ I → List I :=
  Sum.elim (fun j => timeList T h2 fun x => own x = some j) fun x =>
    (own x).elim [x] fun _ => []

/-- The locations of `D` in a list of blocks. -/
def olds : J ⊕ I → List J := Sum.elim (fun j => [j]) fun _ => []

variable {T : I → ℕ} {h2 : 2 ≤ Fintype.card I} {key : J → ℕ} {ι : V ↪ V'} {own : I → Option J}

omit [Fintype I] [DecidableEq J] in
theorem blockOf_eq_inl {x : I} {j : J} : blockOf own x = .inl j ↔ own x = some j := by
  cases h : own x <;> simp [blockOf, h]

omit [Fintype I] [DecidableEq J] in
theorem blockOf_eq_inr {x y : I} : blockOf own x = .inr y ↔ own x = none ∧ x = y := by
  cases h : own x <;> simp [blockOf, h]

theorem mem_blk_iff {k : J ⊕ I} {x : I} : x ∈ blk T h2 own k ↔ blockOf own x = k := by
  cases k with
  | inl j => exact (mem_timeList T h2).trans blockOf_eq_inl.symm
  | inr y =>
    rw [blockOf_eq_inr]
    change x ∈ (own y).elim [y] (fun _ => []) ↔ _
    cases h : own y with
    | none =>
      rw [Option.elim_none, List.mem_singleton]
      exact ⟨fun h' => ⟨h' ▸ h, h'⟩, And.right⟩
    | some j =>
      rw [Option.elim_some]
      exact ⟨fun h' => absurd h' List.not_mem_nil, fun h' =>
        absurd (h.symm.trans (h'.2 ▸ h'.1)) (Option.some_ne_none j)⟩

theorem pairwise_blk (k : J ⊕ I) : (blk T h2 own k).Pairwise fun x y => T x ≤ T y := by
  cases k with
  | inl j => exact pairwise_timeList T h2 _
  | inr y =>
    change ((own y).elim [y] fun _ => []).Pairwise _
    cases own y
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil

theorem nodup_blk (k : J ⊕ I) : (blk T h2 own k).Nodup := by
  cases k with
  | inl j => exact nodup_timeList T h2 _
  | inr y =>
    change ((own y).elim [y] fun _ => []).Nodup
    cases own y
    · exact List.nodup_singleton y
    · exact List.nodup_nil

variable [Fintype J] (h3 : 2 ≤ Fintype.card (J ⊕ I)) (p : J ⊕ I → Prop) [DecidablePred p]

/-- **The locations in time order and block by block** are the same ones. -/
theorem perm_flatMap : (timeList T h2 fun x => p (blockOf own x)).Perm
    ((timeList (blockKey T key) h3 p).flatMap (blk T h2 own)) := by
  refine (List.perm_ext_iff_of_nodup (nodup_timeList T h2 _) (List.nodup_flatMap.2
    ⟨fun k _ => nodup_blk k, (nodup_timeList _ h3 p).imp fun hk => ?_⟩)).2 fun x => ?_
  · exact fun x hx hx' => hk ((mem_blk_iff.1 hx).symm.trans (mem_blk_iff.1 hx'))
  · rw [mem_timeList, List.mem_flatMap]
    exact ⟨fun h => ⟨_, (mem_timeList _ h3).2 h, mem_blk_iff.2 rfl⟩,
      fun ⟨k, hk, hx⟩ => mem_blk_iff.1 hx ▸ (mem_timeList _ h3).1 hk⟩

theorem pairwise_flatMap : ((timeList (blockKey T key) h3 p).flatMap (blk T h2 own)).Pairwise
    fun x y => T x ≤ T y ∨ blockOf own y ≠ blockOf own x ∧
      blockKey T key (blockOf own x) ≤ blockKey T key (blockOf own y) := by
  refine List.pairwise_flatMap.2 ⟨fun k _ => (pairwise_blk k).imp .inl,
    ((nodup_timeList _ h3 p).and (pairwise_timeList _ h3 p)).imp fun {k k'} hk x hx y hy => ?_⟩
  rw [mem_blk_iff.1 hx, mem_blk_iff.1 hy]
  exact .inr ⟨hk.1.symm, hk.2⟩

variable {D' : LocData A V' Mm I} {n : ℕ} {D : LocData A V Mm (Fin n)} {key : Fin n → ℕ}
  {own : I → Option (Fin n)} {out : ∀ j, (∀ x, A.Ov (D'.sh x)) → A.Ov (D.sh j)}
  (h : D'.Refines T h2 D key ι own out) (hD : ∀ i j, i < j → key j ≤ key i → D.Indep i j)
  (p : Fin n ⊕ I → Prop) [DecidablePred p] {l : List (Fin n)} (hl : l.Pairwise (· < ·))
  (hp : ∀ j, j ∈ l ↔ p (.inl j))

include h2 in
theorem two_le_card : 2 ≤ Fintype.card (Fin n ⊕ I) := by
  rw [Fintype.card_sum]
  exact h2.trans (Nat.le_add_left _ _)

omit [Fintype I] in
theorem mem_olds {k : Fin n ⊕ I} {j : Fin n} : j ∈ olds k ↔ k = .inl j := by
  cases k <;> simp [olds, eq_comm]

include hl hp in
/-- The old locations in their order and in the order of the blocks. -/
theorem perm_olds (h3 : 2 ≤ Fintype.card (Fin n ⊕ I)) :
    l.Perm ((timeList (blockKey T key) h3 p).flatMap olds) := by
  refine (List.perm_ext_iff_of_nodup (hl.imp ne_of_lt) (List.nodup_flatMap.2
    ⟨fun k _ => ?_, (nodup_timeList _ h3 p).imp fun hk => ?_⟩)).2 fun x => ?_
  · cases k
    · exact List.nodup_singleton _
    · exact List.nodup_nil
  · exact fun x hx hx' => hk ((mem_olds.1 hx).trans (mem_olds.1 hx').symm)
  · rw [hp, List.mem_flatMap]
    exact ⟨fun h => ⟨_, (mem_timeList _ h3).2 h, mem_olds.2 rfl⟩,
      fun ⟨k, hk, hx⟩ => mem_olds.1 hx ▸ (mem_timeList _ h3).1 hk⟩

theorem pairwise_olds (h3 : 2 ≤ Fintype.card (Fin n ⊕ I)) :
    ((timeList (blockKey T key) h3 p).flatMap olds).Pairwise fun i j => key i ≤ key j := by
  refine List.pairwise_flatMap.2 ⟨fun k _ => ?_, (pairwise_timeList _ h3 p).imp
    fun {k k'} hk x hx y hy => ?_⟩
  · cases k
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  · rw [mem_olds.1 hx, mem_olds.1 hy] at hk
    exact Nat.le_of_mul_le_mul_left hk Nat.zero_lt_two

variable {F : I → Prop} {G : Fin n → Prop} (hG : ∀ x j, own x = some j → F x → G j)
  (v : ∀ x, A.Ov (D'.sh x))

include h

/-- The runs of the locations in time order are those block by block. -/
theorem reorder (h3 : 2 ≤ Fintype.card (Fin n ⊕ I)) (F : I → Prop) (m : Mm) :
    D'.memL v (timeList T h2 fun x => p (blockOf own x)) m =
        D'.memL v ((timeList (blockKey T key) h3 p).flatMap (blk T h2 own)) m ∧
      D'.ops F v (timeList T h2 fun x => p (blockOf own x)) m =
        D'.ops F v ((timeList (blockKey T key) h3 p).flatMap (blk T h2 own)) m :=
  memL_ops_eq_of_perm (perm_flatMap h3 p) (nodup_timeList T h2 _)
    ((nodup_timeList T h2 _).and (pairwise_timeList T h2 _)) (pairwise_flatMap h3 p)
    (fun a b hab hba => h.indep a b hab.1 hab.2 hba) F v m

include hG in
/-- **The runs of one block.** -/
theorem ops_blk_le (k : Fin n ⊕ I) (m : Mm) : D'.ops F v (blk T h2 own k) m ≤
    slicesM (splitEmb ι) (D.ops G (fun j => out j v) (olds k) m) := by
  cases k with
  | inl j =>
    have h1 : D.ops G (fun j => out j v) (olds (I := I) (.inl j)) m =
        (locSp (D.sh j) (G j) (D.sel j m) (out j v)).map (liftA (D.pos j)).toLinearMap := by
      change D.ops G _ [j] m = _
      rw [ops_cons, ops_nil, one_mul]
    rw [h1]
    by_cases hF : ∃ x, own x = some j ∧ F x
    · obtain ⟨x, hx, hFx⟩ := hF
      -- every operator of the block acts on the systems of `j` and outside `V`
      set S := (locSp (D.sh j) True (D.sel j m) (out j v)).map (liftA (D.pos j)).toLinearMap
      have hS : S * S ≤ S := by
        refine Submodule.mul_le.2 ?_
        rintro _ ⟨N, -, rfl⟩ _ ⟨N', -, rfl⟩
        exact ⟨N * N', (locSp_of_fault trivial _ _).ge trivial, map_mul (liftA (D.pos j)) N N'⟩
      have key : ∀ (l : List I), (∀ y ∈ l, own y = some j) → ∀ m₁, D'.ops F v l m₁ ≤
          slicesM (splitEmb ι) S := by
        intro l
        induction l with
        | nil =>
          intro _ _
          exact (one_le_slicesM _).trans (slicesM_mono _ (Submodule.one_le.2
            ⟨1, (locSp_of_fault trivial _ _).ge trivial, map_one (liftA (D.pos j))⟩))
        | cons y l ih =>
          intro hy _
          rw [ops_cons]
          refine (mul_le_slicesM (splitEmb ι) (ih (fun y' hy' =>
            hy y' (List.mem_cons_of_mem _ hy')) _) ?_).trans (slicesM_mono (splitEmb ι) hS)
          rintro _ ⟨N, -, rfl⟩
          exact mem_slicesM_of_isSupportedOn ι (isSupportedOn_lift (D'.pos y) N)
            (fun b hb => h.mem_blk y j b (hy y List.mem_cons_self) hb) _ _
      exact (key _ (fun y hy => (mem_timeList T h2).1 hy) m).trans
        (slicesM_mono _ (Submodule.map_mono (locSp_mono (fun _ => hG x j hx hFx) _ _)))
    · refine ((D'.ops_congr_fault v _ m fun x hx => ?_).trans_le (h.ops j v m)).trans
        (slicesM_mono _ (Submodule.map_mono (locSp_mono (fun hc => hc.elim) _ _)))
      exact ⟨fun hx' => hF ⟨x, (mem_timeList T h2).1 hx, hx'⟩, False.elim⟩
  | inr x =>
    change D'.ops F v ((own x).elim [x] fun _ => []) m ≤
      slicesM (splitEmb ι) (1 : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ))
    cases hx : own x with
    | none =>
      rw [Option.elim_none, ops_cons, ops_nil, one_mul]
      rintro _ ⟨N, -, rfl⟩
      exact mem_slicesM_one_of_isSupportedOn ι (isSupportedOn_lift (D'.pos x) N) (h.free x hx).1
    | some j => exact one_le_slicesM _

theorem memL_blk (k : Fin n ⊕ I) (m : Mm) : D'.memL v (blk T h2 own k) m =
    D.memL (fun j => out j v) (olds k) m := by
  cases k with
  | inl j => exact h.memL j v m
  | inr x =>
    change D'.memL v ((own x).elim [x] fun _ => []) m = m
    cases hx : own x with
    | none => exact (h.free x hx).2 m (v x)
    | some j => rfl

include hD hl hp in
/-- **The memory after the new locations** is that after the old ones. -/
theorem memL_eq (m : Mm) : D'.memL v (timeList T h2 fun x => p (blockOf own x)) m =
    D.memL (fun j => out j v) l m := by
  have h3 := two_le_card (n := n) (h2 := h2)
  rw [(h.reorder p v h3 (fun _ => False) m).1, (memL_ops_eq_of_perm (perm_olds p hl hp h3)
    (hl.imp ne_of_lt) hl (pairwise_olds p h3) hD (fun _ => False) _ m).1]
  exact memL_flatMap id (fun k _ m => h.memL_blk v k m) m

include hD hl hp hG in
/-- **The fault runs of the new locations** are fault runs of the old ones. -/
theorem ops_le (m : Mm) : D'.ops F v (timeList T h2 fun x => p (blockOf own x)) m ≤
    slicesM (splitEmb ι) (D.ops G (fun j => out j v) l m) := by
  have h3 := two_le_card (n := n) (h2 := h2)
  rw [(h.reorder p v h3 F m).2, (memL_ops_eq_of_perm (perm_olds p hl hp h3)
    (hl.imp ne_of_lt) hl (pairwise_olds p h3) hD G _ m).2]
  exact ops_flatMap_le (splitEmb ι) id (fun k _ m => h.memL_blk v k m)
    (fun k _ m => h.ops_blk_le hG v k m) m

include hD hl hp in
/-- **The first new location on a system of `V`** belongs to the first old one. -/
theorem nxt_eq {b : V} {y : I} (hy : D'.nxt (timeList T h2 fun x => p (blockOf own x)) (ι b) =
    some y) : ∃ j, own y = some j ∧ D.nxt l b = some j := by
  have h3 := two_le_card (n := n) (h2 := h2)
  rw [nxt_eq_of_perm (perm_flatMap (key := key) h3 p)
    ((nodup_timeList T h2 _).and (pairwise_timeList T h2 _)) (pairwise_flatMap h3 p)
    (fun a b hab hba => h.indep a b hab.1 hab.2 hba)] at hy
  rw [nxt_eq_of_perm (perm_olds (T := T) p hl hp h3) hl (pairwise_olds p h3) hD]
  generalize timeList (blockKey T key) h3 p = ks at hy ⊢
  induction ks with
  | nil => cases hy
  | cons k ks ih =>
    rw [List.flatMap_cons] at hy ⊢
    rw [nxt, List.find?_append] at hy
    cases hk : D'.nxt (blk T h2 own k) (ι b) with
    | none =>
      rw [nxt] at hk
      rw [hk, Option.none_or] at hy
      obtain ⟨j, hj, hj'⟩ := ih hy
      refine ⟨j, hj, ?_⟩
      cases k with
      | inr _ => exact hj'
      | inl i =>
        refine (D.nxt_cons_of_notMem (fun hb => ?_) _).trans hj'
        obtain ⟨x, hx, hb'⟩ := h.exists_blk i b hb
        exact List.find?_eq_none.1 hk x (mem_blk_iff.2 (blockOf_eq_inl.2 hx))
          (decide_eq_true hb')
    | some y' =>
      rw [nxt] at hk
      rw [hk, Option.some_or] at hy
      obtain rfl := Option.some_injective _ hy
      have h4 := mem_blk_iff.1 (List.mem_of_find?_eq_some hk)
      have h5 : ι b ∈ univ.map (D'.pos y') := of_decide_eq_true
        (List.find?_some (p := fun i => decide (ι b ∈ univ.map (D'.pos i))) hk)
      cases k with
      | inl i =>
        exact ⟨i, blockOf_eq_inl.1 h4,
          D.nxt_cons_of_mem (h.mem_blk _ _ _ (blockOf_eq_inl.1 h4) h5) _⟩
      | inr x => exact absurd h5 ((h.free _ (blockOf_eq_inr.1 h4).1).1 b)

include hD hG in
/-- **The fault runs with an operator on `V` between two times** are fault runs of the old
locations with the operator between them. -/
theorem cutOps_le {T₀ k : ℕ} (hk : ∀ x j, own x = some j → (T x < T₀ ↔ j.val < k))
    (U : Matrix (V → Lb) (V → Lb) ℂ) (m : Mm) :
    D'.cutOps F v (lift ι U) (timeList T h2 fun x => T x < T₀) (timeList T h2 fun x => ¬T x < T₀) m
      ≤ slicesM (splitEmb ι) (D.cutOps G (fun j => out j v) U ((List.finRange n).take k)
        ((List.finRange n).drop k) m) := by
  classical
  let p : Fin n ⊕ I → Prop := Sum.elim (fun j => j.val < k) fun x => T x < T₀
  have hpT : ∀ x, p (blockOf own x) ↔ T x < T₀ := fun x => by
    cases hx : own x with
    | none => rw [blockOf_eq_inr.2 ⟨hx, rfl⟩]; exact Iff.rfl
    | some j => rw [blockOf_eq_inl.2 hx]; exact (hk x j hx).symm
  have e₁ : (timeList T h2 fun x => T x < T₀) = timeList T h2 fun x => p (blockOf own x) := by
    unfold timeList
    simp only [hpT]
  have e₂ : (timeList T h2 fun x => ¬T x < T₀) = timeList T h2 fun x => ¬p (blockOf own x) := by
    unfold timeList
    simp only [hpT]
  have hl := List.pairwise_lt_finRange n
  have hl₁ := hl.sublist (List.take_sublist k _)
  have hl₂ := hl.sublist (List.drop_sublist k _)
  have hp₁ : ∀ j, j ∈ (List.finRange n).take k ↔ p (.inl j) := fun j => mem_take_finRange
  have hp₂ : ∀ j, j ∈ (List.finRange n).drop k ↔ ¬p (.inl j) := fun j =>
    mem_drop_finRange.trans not_lt.symm
  have h1 := h.ops_le hD p hl₁ hp₁ hG v m
  have h5 := h.ops_le hD (fun k => ¬p k) hl₂ hp₂ hG v
    (D.memL (fun j => out j v) ((List.finRange n).take k) m)
  have h3 : Submodule.span ℂ {lift ι U} ≤ slicesM (splitEmb ι) (Submodule.span ℂ {U}) := by
    refine (Eq.le ?_).trans (map_liftA_le_slicesM ι (Submodule.span ℂ {U}))
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  have h4 : D'.jn F (timeList T h2 fun x => ¬p (blockOf own x)) ≤
      slicesM (splitEmb ι) (D.jn G ((List.finRange n).drop k)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    refine piKron_mem_slicesM ι (Submodule.subset_span ⟨_, fun b hb => ?_, rfl⟩)
    obtain ⟨y, hy, hFy⟩ := hf (ι b) hb
    obtain ⟨j, hj, hj'⟩ := h.nxt_eq hD (fun k => ¬p k) hl₂ hp₂ hy
    exact ⟨j, hj', hG y j hj hFy⟩
  unfold cutOps
  rw [e₁, e₂, h.memL_eq hD p hl₁ hp₁]
  exact mul_le_slicesM _ (mul_le_slicesM _ h5 (mul_le_slicesM _ h3 h4)) h1

end Refines

end LocData

/-! ### The decoder -/

section Decoder

variable [Inhabited Lb] {Out B' I : Type} [Fintype B'] [DecidableEq B'] [Nonempty B'] [Fintype I]
  {s : KSpec A Out} {D' : LocData A B' s.M I} {T : I → ℕ} {h2 : 2 ≤ Fintype.card I}
  {key : Fin (s.n + 2) → ℕ} {ι : s.B ↪ B'} {own : I → Option (Fin (s.n + 2))}
  {out : ∀ j, (∀ x, A.Ov (D'.sh x)) → A.Ov (s.circ.prog.data.sh j)}

/-- **The circuit of the new locations** in the order of their times, with the readout of the old
circuit. -/
noncomputable def KSpec.refined (s : KSpec A Out) (D' : LocData A B' s.M I) (T : I → ℕ)
    (h2 : 2 ≤ Fintype.card I) (ι : s.B ↪ B') : KSpec A Out :=
  KSpec.timed D' T h2 s.circ.m0 fun m σ => s.circ.read m (σ ∘ ι)

/-- **The faulty locations of the old circuit**: those to which a faulty location belongs. -/
noncomputable def ownBad (T : I → ℕ) (h2 : 2 ≤ Fintype.card I) (own : I → Option (Fin (s.n + 2)))
    (Φ : Finset (Fin (Fintype.card I - 2 + 2))) : Finset (Fin (s.n + 2)) :=
  univ.filter fun j => ∃ x ∈ Φ, own (timeEnum T h2 x) = some j

omit [Inhabited Lb] in
theorem mem_ownBad {Φ : Finset (Fin (Fintype.card I - 2 + 2))} {j : Fin (s.n + 2)} :
    j ∈ ownBad T h2 own Φ ↔ ∃ x ∈ Φ, own (timeEnum T h2 x) = some j := by
  rw [ownBad, mem_filter, and_iff_right (mem_univ j)]

/-- **The decoder from the new circuit to the old one** (Gottesman, Lemma 15.7, eqs. (15.62),
(15.63)): it maps the fault runs on `Φ` with an operator on the old systems between two times to
fault runs of the old circuit with this operator, on the locations to which a faulty location
belongs, and keeps the readout. -/
theorem LocData.Refines.exists_isSpanDecoder (h : D'.Refines T h2 s.circ.prog.data key ι own out)
    (hD : ∀ i j, i < j → key j ≤ key i → s.circ.prog.data.Indep i j) {T₀ k : ℕ}
    (hk : ∀ x j, own x = some j → (T x < T₀ ↔ j.val < k)) :
    ∃ (J : Type) (_ : Fintype J) (Dec : ((s.refined D' T h2 ι).circ.Rec × (B' → Lb) → ℂ) →ₗ[ℂ]
        ((s.circ.Rec × (s.B → Lb)) × J → ℂ)), ∀ U : Matrix (s.B → Lb) (s.B → Lb) ℂ,
      IsSpanDecoder ((s.refined D' T h2 ι).circ.cutSpan (lift ι U) (timeCut T h2 T₀))
        (s.circ.cutSpan U k) (ownBad T h2 own) (s.refined D' T h2 ι).circ.readR s.circ.readR J
          Dec := by
  let w : (s.refined D' T h2 ι).circ.Rec → ∀ x, A.Ov (D'.sh x) := fun o =>
    Equiv.piCongrLeft (fun x => A.Ov (D'.sh x)) (timeEnum T h2) ((s.refined D' T h2 ι).circ.visR o)
  have hw : ∀ o, (s.refined D' T h2 ι).circ.visR o = fun i => w o (timeEnum T h2 i) := fun o =>
    funext fun i => (Equiv.piCongrLeft_apply_apply (fun x => A.Ov (D'.sh x)) (timeEnum T h2)
      ((s.refined D' T h2 ι).circ.visR o) i).symm
  let ρ : (s.refined D' T h2 ι).circ.Rec → s.circ.Rec := fun o j => A.rep _ (out j (w o))
  have hρ : ∀ o, s.circ.visR (ρ o) = fun j => out j (w o) := fun o =>
    funext fun j => A.vis_rep _ (out j (w o))
  have hl := List.pairwise_lt_finRange (s.n + 2)
  obtain ⟨Dec, hDec⟩ := (s.refined D' T h2 ι).circ.exists_isSpanDecoder_of_slice s.circ
    (splitEmb ι) ρ (ownBad T h2 own) fun o σ => by
      change s.circ.read (s.circ.prog.data.memL (s.circ.visR (ρ o)) _ s.circ.m0) _ =
        s.circ.read ((s.refined D' T h2 ι).circ.prog.data.memL
          ((s.refined D' T h2 ι).circ.visR o) _ s.circ.m0) _
      rw [hw, hρ]
      refine congrArg₂ s.circ.read ?_ rfl
      refine Eq.trans ?_ (KSpec.memL_timed h2 s.circ.m0 (fun m σ => s.circ.read m (σ ∘ ι)) (w o)
        s.circ.m0).symm
      exact (h.memL_eq hD (fun _ => True) hl (fun j => iff_of_true (List.mem_finRange j) trivial)
        (w o) s.circ.m0).symm
  refine ⟨_, inferInstance, Dec, fun U => hDec fun Φ ξ hξ o z => ?_⟩
  rw [ACircuit.mem_cutSpan]
  intro o₂
  by_cases h4 : o₂ = ρ o
  · subst h4
    simp only [ite_true]
    -- the first locations on the systems
    have hG : ∀ x j, own x = some j →
        x ∈ (Φ ∪ (s.refined D' T h2 ι).circ.startSet).map (timeEnum T h2).toEmbedding →
          j ∈ ownBad T h2 own Φ ∪ s.circ.startSet := by
      intro x j hx hx'
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hx'
      refine (mem_union.1 hi).elim (fun hi => mem_union_left _ (mem_ownBad.2 ⟨i, hi, hx⟩))
        fun hi => mem_union_right _ ?_
      obtain ⟨(z : B'), hz⟩ := (mem_filter.1 hi).2
      have h5 : D'.nxt (timeList T h2 fun _ => True) z = some (timeEnum T h2 i) := by
        rw [← map_timeEnum]
        exact (D'.nxt_comap (timeEnum T h2) _ z).trans (congrArg (Option.map (timeEnum T h2)) hz)
      have h6 : z ∈ univ.map (D'.pos (timeEnum T h2 i)) := of_decide_eq_true
        (List.find?_some (p := fun y => decide (z ∈ univ.map (D'.pos y))) h5)
      by_cases hzι : z ∈ univ.map ι
      · obtain ⟨b, -, rfl⟩ := mem_map.1 hzι
        obtain ⟨j', h7, h8⟩ := h.nxt_eq hD (fun _ => True) hl
          (fun j => iff_of_true (List.mem_finRange j) trivial) h5
        obtain rfl := Option.some_injective _ (hx.symm.trans h7)
        exact mem_filter.2 ⟨mem_univ _, b, h8⟩
      · obtain ⟨y, h7, h8⟩ := h.lane z hzι _ h6 fun hc =>
          Option.some_ne_none j (hx.symm.trans hc)
        exact absurd h8 (not_lt.2 (LocData.le_of_nxt_timeList T h2 h5 trivial h7))
    have h5 := h.cutOps_le hD hG (w o) hk U s.circ.m0
    have h9 : ∀ i, i ∈ Φ ∪ (s.refined D' T h2 ι).circ.startSet → timeEnum T h2 i ∈
        (Φ ∪ (s.refined D' T h2 ι).circ.startSet).map (timeEnum T h2).toEmbedding :=
      fun i hi => mem_map_of_mem _ hi
    have h6 := (LocData.cutOps_mono (D := (s.refined D' T h2 ι).circ.prog.data) h9
      (fun i => w o (timeEnum T h2 i)) (lift ι U) _ _ s.circ.m0).trans
        (KSpec.cutOps_timed (D := D') (T := T) h2 s.circ.m0 (fun m σ => s.circ.read m (σ ∘ ι))
          (· ∈ (Φ ∪ (s.refined D' T h2 ι).circ.startSet).map (timeEnum T h2).toEmbedding) (w o)
          (lift ι U) T₀ s.circ.m0).le
    have h7 := hξ o
    rw [ACircuit.cutV, hw] at h7
    rw [ACircuit.cutV, hρ]
    have h8 := act_sliceSub_le (splitEmb ι) (S := D'.cutOps _ (w o) (lift ι U) _ _ s.circ.m0)
      (fun N hN z z' => h5 hN z z') ⊤
    refine (mem_sliceSub _).1 (h8 (act_mono h6 (fun y _ => ?_) h7)) z
    exact (mem_sliceSub _).2 fun _ => trivial
  · simp only [h4, ite_false]
    exact Submodule.zero_mem _

end Decoder

end Kit

end HilbertMB
