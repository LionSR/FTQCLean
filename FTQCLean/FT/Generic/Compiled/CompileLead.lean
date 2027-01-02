/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.CompilePaths
/-!
# A level compiled from gadgets: the inputs of the good rectangles

A location `j` that Procedure 14.1 leaves good has at most `t` faults in its truncated exRec:
in the EC gadgets of the links entering it, in its gadget, and in the EC gadgets of the links
leaving it whose consumer is good. By the ECRP, the EC gadget of a link entering `j`, the last
to act on its block before `j`, leaves the block in the filter of its number of faults whatever
it received; a block not fed by a link carries the syndromes of the encoded input. Hence the
decoded state before a good `j` passes the filters `leadRho` of the blocks of `j`.

## Main definitions

* `SegLevel.bad`: the bad locations of Procedure 14.1 for a fault path of the compiled circuit.
* `SegLevel.leadRho`: the numbers of faults of the EC gadgets entering a location.

## Main statements

* `SegLevel.nFaults_exRec_le`: the faults of a good truncated exRec.
* `SegLevel.rectOp_filt_of_link`: the ECRP for the rectangle of the producer of a link.
* `SegLevel.decRect_state_filt`: the decoded state before a good location passes the filters.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.7, 10.17, 14.2–14.4, Procedure 14.1, Theorem 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Compile

/-- **Splitting a filtered increasing list around a convex part.** In a strictly increasing list,
let `q` imply `p`, and let every element satisfying `p` between two elements satisfying `q`
satisfy `q`. Then the elements satisfying `p` are some elements below every element satisfying
`q`, then the elements satisfying `q`, then elements satisfying `p` but not `q`, each above some
element satisfying `q`. -/
theorem exists_filter_eq_append {α : Type*} [Preorder α] {p q : α → Bool} :
    ∀ {l : List α}, l.Pairwise (· < ·) → (∀ x ∈ l, q x = true → p x = true) →
      (∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, q x = true → p y = true → q z = true → x < y → y < z →
        q y = true) →
      ∃ l₁ l₂, l.filter p = l₁ ++ l.filter q ++ l₂ ∧
        (∀ y ∈ l₁, ∀ x ∈ l, q x = true → y < x) ∧
        ∀ y ∈ l₂, p y = true ∧ q y = false ∧ ∃ x ∈ l, q x = true ∧ x < y
  | [], _, _, _ => ⟨[], [], rfl, by simp, by simp⟩
  | a :: l, hl, hqp, hconv => by
    rw [List.pairwise_cons] at hl
    obtain ⟨l₁, l₂, heq, h₁, h₂⟩ := exists_filter_eq_append hl.2
      (fun x hx => hqp x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy z hz => hconv x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) z
        (List.mem_cons_of_mem _ hz))
    have h₂' : ∀ y ∈ l₂, p y = true ∧ q y = false ∧ ∃ x ∈ a :: l, q x = true ∧ x < y :=
      fun y hy => by
        obtain ⟨hpy, hqy, x, hx, hqx, hxy⟩ := h₂ y hy
        exact ⟨hpy, hqy, x, List.mem_cons_of_mem _ hx, hqx, hxy⟩
    by_cases hqa : q a = true
    · rw [List.filter_cons_of_pos (hqp a List.mem_cons_self hqa), List.filter_cons_of_pos hqa]
      by_cases hnil : l.filter q = []
      · refine ⟨[], l₁ ++ l₂, by rw [heq, hnil]; simp, by simp, fun y hy => ?_⟩
        have hyl : y ∈ l.filter p := by
          rw [heq, hnil]
          simpa using hy
        obtain ⟨hyl, hpy⟩ := List.mem_filter.mp hyl
        exact ⟨hpy, Bool.eq_false_iff.mpr (List.filter_eq_nil_iff.mp hnil y hyl), a,
          List.mem_cons_self, hqa, hl.1 y hyl⟩
      · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hnil
        obtain ⟨hzl, hqz⟩ := List.mem_filter.mp hz
        have hl₁ : l₁ = [] := by
          refine List.eq_nil_iff_forall_not_mem.mpr fun y hy => ?_
          have hyl : y ∈ l.filter p := by
            rw [heq]
            exact List.mem_append_left _ (List.mem_append_left _ hy)
          obtain ⟨hyl, hpy⟩ := List.mem_filter.mp hyl
          have hqy := hconv a List.mem_cons_self y (List.mem_cons_of_mem _ hyl) z
            (List.mem_cons_of_mem _ hzl) hqa hpy hqz (hl.1 y hyl) (h₁ y hy z hzl hqz)
          exact lt_irrefl y (h₁ y hy y hyl hqy)
        subst hl₁
        exact ⟨[], l₂, by rw [heq]; simp, by simp, h₂'⟩
    · have h₁' : ∀ y ∈ l₁, ∀ x ∈ a :: l, q x = true → y < x := by
        intro y hy x hx hqx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hqx hqa
        · exact h₁ y hy x hx hqx
      rw [List.filter_cons_of_neg hqa]
      by_cases hpa : p a = true
      · rw [List.filter_cons_of_pos hpa]
        refine ⟨a :: l₁, l₂, by rw [heq]; simp, fun y hy x hx hqx => ?_, h₂'⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd hqx hqa
          · exact hl.1 x hx
        · exact h₁' y hy x hx hqx
      · rw [List.filter_cons_of_neg hpa]
        exact ⟨l₁, l₂, heq, h₁', h₂'⟩

section Lists

variable {n n' : ℕ} {B Lk Le Lg : Type} (e : Fin (n' + 2) → Site n Lk Le Lg) (Λ : Layout n B Lk)

/-- A location is in the list of the EC gadget of `k` exactly when it belongs to this gadget. -/
theorem mem_ecList [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [DecidableEq Lg] {k : Lk}
    {x : Fin (n' + 2)} : x ∈ ecList e k ↔ IsEC e x k := by
  simp [ecList]

/-- A location is in the list of the gadget of `j` exactly when it belongs to this gadget. -/
theorem mem_gadList [DecidableEq Lk] [DecidableEq Le] [DecidableEq Lg] [Fintype Lg]
    {j : Fin (n + 2)} {x : Fin (n' + 2)} : x ∈ gadList e j ↔ IsGad e x j := by
  simp [gadList]

/-- The kept trailing EC gadgets of `j`: the EC gadgets of the links leaving `j` whose consumer
is not in `Bd`. -/
theorem mem_keptList [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [DecidableEq Lg]
    [Fintype Lk] {Bd : Finset (Fin (n + 2))} {j : Fin (n + 2)} {x : Fin (n' + 2)} :
    x ∈ keptList e Λ Bd j ↔ ∃ k, IsEC e x k ∧ Λ.W.prod k = j ∧ Λ.W.cons k ∉ Bd := by
  simp [keptList]

variable {e}

/-- A location belongs to the EC gadget of at most one link. -/
theorem IsEC.unique {x : Fin (n' + 2)} {k k' : Lk} (h : IsEC e x k) (h' : IsEC e x k') :
    k = k' := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨a', ha'⟩ := h'
  exact (DagExRec.Site.ec_injective2 (ha.symm.trans ha')).1

/-- No location belongs both to an EC gadget and to the gadget of a location. -/
theorem IsEC.not_isGad [Fintype Lg] {x : Fin (n' + 2)} {k : Lk} {j : Fin (n + 2)}
    (h : IsEC e x k) : ¬ IsGad e x j := by
  rintro ⟨b, hb⟩
  obtain ⟨a, ha⟩ := h
  exact DagExRec.Site.ec_ne_gad (Lg := fun _ => Lg) k a j b (ha.symm.trans hb)

/-- A location of the EC gadget of `k` runs in the segment of the producer of `k`. -/
theorem IsEC.segOf_eq {x : Fin (n' + 2)} {k : Lk} (h : IsEC e x k) :
    segOf e Λ x = Λ.W.prod k := by
  obtain ⟨a, ha⟩ := h
  rw [segOf, ha]
  rfl

end Lists

end Compile

namespace SegLevel

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] {Fr : Type} [Fintype Fr] [DecidableEq Fr]
  [Inhabited Fr] (H : SegLevel C Λ C' blk' W Le Lg Rb Fr)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
  (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) {t : ℕ}

/-- **The bad locations of Procedure 14.1** for the fault path `F'` of the compiled circuit,
an exRec being bad when it has more than `t` faults (Definition 14.4). -/
abbrev bad (t : ℕ) (F' : Finset (Fin (n' + 2))) : Finset (Fin (n + 2)) :=
  Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map H.e)

/-- The number of faults of the EC gadgets of the links entering `j` on the block `b`. -/
def leadRho (F' : Finset (Fin (n' + 2))) (j : Fin (n + 2)) (b : B) : ℕ :=
  ∑ k with Λ.W.cons k = j ∧ Λ.lblk k = b, nFaults F' (ecList H.e k)

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The faults of a good truncated exRec** (Gottesman, Definition 14.4, Procedure 14.1): the
leading EC gadgets, the gadget and the kept trailing EC gadgets of a location that the procedure
leaves good have at most `t` faults in all. -/
theorem nFaults_exRec_le {j : Fin (n + 2)} (hj : j ∉ H.bad t F') :
    ∑ b ∈ Λ.blk j, H.leadRho F' j b + nFaults F' (gadList H.e j) +
      nFaults F' (keptList H.e Λ (H.bad t F') j) ≤ t := by
  set cut := Λ.W.cutBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
    (F'.map H.e) j
  have hcard : #(F'.filter fun x => Λ.W.inExRec j cut (H.e x) = true) ≤ t := by
    have h : ¬ t + 1 ≤ #(Λ.W.faultsIn (F'.map H.e) j cut) := Λ.W.mem_badBy_iff.not.mp hj
    rw [DagExRec.Wiring.faultsIn, filter_map, card_map] at h
    exact Nat.le_of_lt_succ (Nat.lt_of_not_le h)
  have hlead : ∑ b ∈ Λ.blk j, H.leadRho F' j b =
      ∑ k with Λ.W.cons k = j, nFaults F' (ecList H.e k) := by
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun k => Λ.W.cons k = j) (g := Λ.lblk)
      (t := Λ.blk j) fun k hk => by rw [← (mem_filter.mp hk).2]; exact Λ.lblk_cons k]
    refine sum_congr rfl fun b _ => ?_
    rw [leadRho, filter_filter]
  have hS1 : ∑ k with Λ.W.cons k = j, #(F'.filter fun x => x ∈ ecList H.e k) =
      #((univ.filter fun k => Λ.W.cons k = j).biUnion
        fun k => F'.filter fun x => x ∈ ecList H.e k) := by
    refine (card_biUnion ?_).symm
    intro k _ k' _ hkk'
    refine disjoint_filter.mpr fun x _ hx hx' => hkk' ?_
    exact ((mem_ecList _).mp hx).unique ((mem_ecList _).mp hx')
  rw [hlead]
  unfold nFaults
  rw [hS1, ← card_union_of_disjoint, ← card_union_of_disjoint]
  · refine (card_le_card fun x hx => ?_).trans hcard
    rw [mem_filter]
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · obtain ⟨k, hk, hx⟩ := mem_biUnion.mp hx
        obtain ⟨hxF, hxk⟩ := mem_filter.mp hx
        obtain ⟨a, ha⟩ := (mem_ecList _).mp hxk
        refine ⟨hxF, ?_⟩
        rw [ha, DagExRec.Wiring.inExRec_ec]
        exact Or.inl (mem_filter.mp hk).2
      · obtain ⟨hxF, hxj⟩ := mem_filter.mp hx
        obtain ⟨a, ha⟩ := (mem_gadList _).mp hxj
        refine ⟨hxF, ?_⟩
        rw [ha, DagExRec.Wiring.inExRec_gad]
    · obtain ⟨hxF, hxk⟩ := mem_filter.mp hx
      obtain ⟨k, ⟨a, ha⟩, hp, hc⟩ := (mem_keptList _ _).mp hxk
      refine ⟨hxF, ?_⟩
      rw [ha, DagExRec.Wiring.inExRec_ec]
      exact Or.inr ⟨hp, Bool.eq_false_iff.mpr fun h => hc (Λ.W.cutBy_eq_true_iff.mp h).2⟩
  · refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨k', hk', hp, -⟩ := (mem_keptList _ _).mp (mem_filter.mp hx').2
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨k, hk, hx⟩ := mem_biUnion.mp hx
      obtain rfl := ((mem_ecList _).mp (mem_filter.mp hx).2).unique hk'
      have := Λ.prod_lt_cons k
      rw [hp, (mem_filter.mp hk).2] at this
      exact lt_irrefl _ this
    · exact hk'.not_isGad ((mem_gadList _).mp (mem_filter.mp hx).2)
  · refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨k, -, hx⟩ := mem_biUnion.mp hx
    exact ((mem_ecList _).mp (mem_filter.mp hx).2).not_isGad
      ((mem_gadList _).mp (mem_filter.mp hx').2)

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **An operator on the syndrome register of one block commutes with a decoded operator acting
on the other blocks**, decoded in frames that agree on this block. -/
theorem commute_dconjF {b : B} (X : Matrix (Rb × (W → Eb)) (Rb × (W → Eb)) ℂ) {f' f : B → Fr}
    (hf : f' b = f b) {Y : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ}
    (hY : IsBlockLocal Y (univ.filter fun p => (H.eb p).1 ∈ univ.erase b)) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 b X) * H.dconjF e₀ f' f Y =
      H.dconjF e₀ f' f Y * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 b X) := by
  have hT : ∀ c ∉ univ.erase b, c = b := fun c hc => by
    by_contra h
    exact hc (mem_erase.mpr ⟨h, mem_univ c⟩)
  rw [H.dconjF_piecewise e₀ (fun c hc => by rw [hT c hc, hf]) hY]
  exact AdaptiveCM.isBlockLocal_commute
    (isBlockLocal_kronecker (Matrix.isSupportedOn_one _) (BlockCode.isSupportedOn_place1 b _))
    (H.isBlockLocal_dconjF e₀ (fun c hc => Finset.piecewise_eq_of_notMem _ _ _ hc)
      (fun c hc => Finset.piecewise_eq_of_notMem _ _ _ hc) hY)
    (disjoint_singleton_left.mpr (notMem_erase b univ))

omit [Fintype Out] [Fintype M] [Fintype M'] [DecidableEq M'] in
/-- **The ECRP in the rectangle of the producer of a link** (Gottesman, Definition 10.17): if
the EC gadget of the link `k` stays with its producer and has at most `t` faults, every Kraus
operator of the decoded rectangle of the producer outputs states passing, on the block of `k`,
the filter of the number of faults of this EC gadget. -/
theorem rectOp_filt_of_link (Bd : Finset (Fin (n + 2))) {k : Lk} (hec : H.ECMeetsF r e₀ t k)
    (hk : Λ.W.cons k ∉ Bd) (hs : nFaults F' (ecList H.e k) ≤ t) (d : M)
    (q : M × (B → Fr) × r.toViewRealization.PIdx (rectList H.e Λ Bd (Λ.W.prod k))) :
    frK ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
        ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k)))) 1 *
      H.rectOp r e₀ Bd (Λ.W.prod k) d q = H.rectOp r e₀ Bd (Λ.W.prod k) d q := by
  unfold rectOp
  split_ifs
  swap
  · exact Matrix.mul_zero _
  rw [frK_mul, Matrix.one_mul]
  congr 1
  obtain ⟨K₁, K₂, hkept, -, hK₂⟩ := exists_filter_eq_append (l := List.finRange (n' + 2))
    (p := fun x => decide (∃ k', IsEC H.e x k' ∧ Λ.W.prod k' = Λ.W.prod k ∧ Λ.W.cons k' ∉ Bd))
    (q := fun x => decide (IsEC H.e x k)) (List.sortedLT_finRange _).pairwise
    (fun x _ hx => decide_eq_true ⟨k, of_decide_eq_true hx, rfl, hk⟩)
    (fun x _ y _ z _ hx hy hz hxy hyz => by
      obtain ⟨k', hk', hp, -⟩ := of_decide_eq_true hy
      obtain rfl := H.ec_sep x y z k k' (of_decide_eq_true hx) hk' (of_decide_eq_true hz) hp.symm
        hxy hyz
      exact decide_eq_true hk')
  have hkept' : keptList H.e Λ Bd (Λ.W.prod k) = K₁ ++ ecList H.e k ++ K₂ := hkept
  have hoff : ∀ y ∈ K₂, Λ.lblk k ∉ H.fb y := fun y hy => by
    obtain ⟨hpy, hqy, x, -, hqx, hxy⟩ := hK₂ y hy
    obtain ⟨k', hk', hp, -⟩ := of_decide_eq_true hpy
    exact H.ec_last x y k (of_decide_eq_true hqx) hxy ((hk'.segOf_eq Λ).trans hp)
      fun h => by simp [h] at hqy
  set T := Λ.blk (Λ.W.prod k)
  set b := Λ.lblk k
  have hblk : ∀ (l : List (Fin (n' + 2))) (S : Finset B), (∀ x ∈ l, H.fb x ⊆ S) →
      ∀ x ∈ l, blk' x ⊆ univ.filter fun p => (H.eb p).1 ∈ S :=
    fun l S hl x hx p hp => mem_filter.mpr ⟨mem_univ _, hl x hx (H.blk_sub x p hp)⟩
  have key : ∀ l : List (Fin (n' + 2)), l = movedList H.e Λ Bd (Λ.W.prod k) ++
      gadList H.e (Λ.W.prod k) ++ K₁ ++ ecList H.e k ++ K₂ → (∀ x ∈ l, H.fb x ⊆ T) → ∀ m p,
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 b
          ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k)))) *
        H.dconjF e₀ (frOn T (H.fr (r.toViewRealization.pNxt l m p))) (frOn T (H.fr m))
          (r.toViewRealization.pOp l m p) =
      H.dconjF e₀ (frOn T (H.fr (r.toViewRealization.pNxt l m p))) (frOn T (H.fr m))
          (r.toViewRealization.pOp l m p) := by
    rintro l rfl hl m p
    obtain ⟨p₁, p₂, rfl⟩ : ∃ p₁ p₂, p = r.toViewRealization.pJoin _ K₂ p₁ p₂ :=
      ⟨((r.toViewRealization.pJoinEquiv _ _).symm p).1,
        ((r.toViewRealization.pJoinEquiv _ _).symm p).2,
        ((r.toViewRealization.pJoinEquiv _ _).apply_symm_apply p).symm⟩
    obtain ⟨p₃, p₄, rfl⟩ : ∃ p₃ p₄, p₁ = r.toViewRealization.pJoin _ (ecList H.e k) p₃ p₄ :=
      ⟨((r.toViewRealization.pJoinEquiv _ _).symm p₁).1,
        ((r.toViewRealization.pJoinEquiv _ _).symm p₁).2,
        ((r.toViewRealization.pJoinEquiv _ _).apply_symm_apply p₁).symm⟩
    simp only [CMCircuit.ViewRealization.pOp_pJoin, CMCircuit.ViewRealization.pNxt_pJoin]
    have hlE : ∀ x ∈ ecList H.e k, H.fb x ⊆ T := fun x hx =>
      hl x (List.mem_append_left _ (List.mem_append_right _ hx))
    have hl₂ : ∀ x ∈ K₂, H.fb x ⊆ univ.erase b := fun x hx c hc =>
      mem_erase.mpr ⟨fun h => hoff x hx (h ▸ hc), mem_univ c⟩
    generalize r.toViewRealization.pNxt _ m p₃ = m₁
    have hE := (hec m₁ p₄).1 hs
    rw [dPath, H.dconjF_piecewise e₀
      (f' := H.fr (r.toViewRealization.pNxt (ecList H.e k) m₁ p₄))
      (fun c hc => H.fr_runMem_of_notMem _ hlE m₁ (r.toViewRealization.pOut _ m₁ p₄) c hc)
      (r.isBlockLocal_pOp _ (hblk _ _ hlE) m₁ p₄)] at hE
    generalize r.toViewRealization.pNxt (ecList H.e k) m₁ p₄ = m₂ at hE ⊢
    have hf : frOn T (H.fr (r.toViewRealization.pNxt K₂ m₂ p₂)) b = frOn T (H.fr m₂) b := by
      have h := H.fr_runMem_of_notMem K₂ hl₂ m₂ (r.toViewRealization.pOut K₂ m₂ p₂) b
        (notMem_erase b univ)
      by_cases hbT : b ∈ T
      · rw [frOn_of_mem _ hbT, frOn_of_mem _ hbT]
        exact h
      · rw [frOn_of_notMem _ hbT, frOn_of_notMem _ hbT]
    rw [← H.dconjF_mul e₀ _ (frOn T (H.fr m₂)), ← H.dconjF_mul e₀ _ (frOn T (H.fr m₁)),
      ← Matrix.mul_assoc, H.commute_dconjF e₀ _ hf (r.isBlockLocal_pOp _ (hblk _ _ hl₂) m₂ p₂),
      Matrix.mul_assoc, ← Matrix.mul_assoc _ (H.dconjF e₀ _ _ _) (H.dconjF e₀ _ _ _), hE]
  exact key _ (by rw [rectList, hkept']; simp only [List.append_assoc])
    (H.fb_rectList_subset Bd _) _ _

omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
/-- **The decoded state before a good location passes the filters of its leading EC gadgets**
(Gottesman, Definitions 10.7, 10.17, in the proof of Theorem 14.1) on every set `T` of its blocks
whose leading EC gadgets satisfy the ECRP and whose fresh blocks do not have a raw input. -/
theorem decRect_state_filt {j : Fin (n + 2)} (hj : j ∉ H.bad t F') {T : Finset B}
    (hT : T ⊆ Λ.blk j) (hraw : ∀ b ∈ T, Λ.Fresh j b → H.frRaw (H.frIn b) = false)
    (hec : ∀ k, Λ.W.cons k = j → Λ.lblk k ∈ T → H.ECMeetsF r e₀ t k) (d : M) :
    frK ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        (H.code.envExt (W → Eb) e₀).gFilt T (H.leadRho F' j)) 1 *
      (H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0F r) j.val d =
      (H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0F r) j.val d := by
  let w : CMCircuit.DecWitness C Λ.blk fun o => ∑ m, ∑ x with C.read m x = o, ∑ s,
      ((H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0F r) (n + 2) m (x, s)
        (x, s)).re :=
    { S := (Rb × (W → Eb)) × Fr
      R := H.decRect r e₀ (H.bad t F')
      env0 := H.env0F r
      env0_psd := H.env0F_psd r
      env0_trace := H.env0F_trace r
      out_eq := fun _ => rfl }
  rw [← one_kronecker_gFilt_envExt_eq_frK _ default]
  refine w.mul_state_of_lead ((H.code.envExt (W → Eb) e₀).envExt Fr default) j T
    (H.leadRho F' j) (fun b hb => ?_) d
  have hsum := H.nFaults_exRec_le hj
  have hle : H.leadRho F' j b ≤ t :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (hT hb)).trans (by omega)
  rcases H.fed j b (hT hb) with ⟨k, hk, rfl⟩ | hfr
  · subst hk
    have hρ : H.leadRho F' (Λ.W.cons k) (Λ.lblk k) = nFaults F' (ecList H.e k) := by
      rw [leadRho, Finset.sum_eq_single_of_mem k (mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩)]
      intro k' hk' hne
      obtain ⟨h1, h2⟩ := (mem_filter.mp hk').2
      exact absurd h2 (Λ.lblk_ne_of_live (Λ.live_of_cons_eq h1) (Λ.live_of_cons_eq rfl) hne)
    refine Or.inr ⟨Λ.W.prod k, Λ.prod_lt_cons k, fun j₁ h1 h2 => Λ.lblk_between k j₁ h1 h2,
      fun m p => ?_⟩
    rw [hρ, one_kronecker_place1_envExt_eq_frK]
    exact H.rectOp_filt_of_link r e₀ (H.bad t F') (hec k rfl hb) hj (hρ ▸ hle) m p
  · refine Or.inl ⟨fun j₀ h => hfr j₀ h, ?_⟩
    have hρ : H.leadRho F' j b = 0 := by
      refine sum_eq_zero fun k hk => absurd hfr ?_
      obtain ⟨h1, rfl⟩ := (mem_filter.mp hk).2
      exact Λ.not_fresh_lblk h1
    rw [hρ, ← mul_kronecker_mul, Matrix.one_mul, H.place1_filt_mul_env0F r e₀ b (hraw b hb hfr)]

end SegLevel

end HilbertMB
