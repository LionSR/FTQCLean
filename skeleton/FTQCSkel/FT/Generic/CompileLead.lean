/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.CompileFibre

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
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
  (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) {t : ℕ} {frag : Fin (n + 2) → Finset Lg}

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

-- SKEL unit=g14.tc_lead size=L route=the EC of k is in keptList of prod k; split the path of
--   the rectangle at the locations of this EC: by ec_last and ec_sep the later locations of
--   the rectangle act on other blocks, and by mem_comm the path operator is (operators on
--   other blocks) * (a path of ecList k) * (earlier operators); the filter of the block of k
--   commutes with the first factor (commute_of_isBlockLocal after isBlockLocal_dconj);
--   IsFTF.ec gives the ECRP for every memory and path
omit [Fintype Out] [Fintype M] [Fintype M'] [DecidableEq M'] in
/-- **The ECRP in the rectangle of the producer of a link** (Gottesman, Definition 10.17): if
the EC gadget of the link `k` stays with its producer and has at most `t` faults, every Kraus
operator of the decoded rectangle of the producer outputs states passing, on the block of `k`,
the filter of the number of faults of this EC gadget. -/
theorem rectOp_filt_of_link (hft : H.IsFTF t frag) (Bd : Finset (Fin (n + 2))) (k : Lk)
    (hk : Λ.W.cons k ∉ Bd) (hs : nFaults F' (ecList H.e k) ≤ t) (d : M)
    (q : M × r.toViewRealization.PIdx (rectList H.e Λ Bd (Λ.W.prod k))) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
        ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k)))) *
      H.rectOp r e₀ Bd (Λ.W.prod k) d q = H.rectOp r e₀ Bd (Λ.W.prod k) d q := by
  sorry

omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
/-- **The decoded state before a good location passes the filters of its leading EC gadgets**
(Gottesman, Definitions 10.7, 10.17, in the proof of Theorem 14.1). -/
theorem decRect_state_filt (hft : H.IsFTF t frag) {j : Fin (n + 2)} (hj : j ∉ H.bad t F')
    (d : M) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) (H.leadRho F' j)) *
      (H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0 r) j.val d =
      (H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0 r) j.val d := by
  let w : CMCircuit.DecWitness C Λ.blk fun o => ∑ m, ∑ x with C.read m x = o, ∑ s,
      ((H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0 r) (n + 2) m (x, s)
        (x, s)).re :=
    { S := Rb × (W → Eb)
      R := H.decRect r e₀ (H.bad t F')
      env0 := H.env0 r
      env0_psd := H.env0_psd r
      env0_trace := H.env0_trace r
      out_eq := fun _ => rfl }
  refine w.mul_state_of_lead (H.code.envExt (W → Eb) e₀) j (H.leadRho F' j) (fun b hb => ?_) d
  have hsum := H.nFaults_exRec_le hj
  have hle : H.leadRho F' j b ≤ t :=
    (single_le_sum (fun _ _ => Nat.zero_le _) hb).trans (by omega)
  rcases H.fed j b hb with ⟨k, hk, rfl⟩ | hfr
  · subst hk
    have hρ : H.leadRho F' (Λ.W.cons k) (Λ.lblk k) = nFaults F' (ecList H.e k) := by
      rw [leadRho, Finset.sum_eq_single_of_mem k (mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩)]
      intro k' hk' hne
      obtain ⟨h1, h2⟩ := (mem_filter.mp hk').2
      exact absurd h2 (Λ.lblk_ne_of_live (Λ.live_of_cons_eq h1) (Λ.live_of_cons_eq rfl) hne)
    refine Or.inr ⟨Λ.W.prod k, Λ.prod_lt_cons k, fun j₁ h1 h2 => Λ.lblk_between k j₁ h1 h2,
      fun m p => ?_⟩
    rw [hρ]
    exact H.rectOp_filt_of_link r e₀ hft (H.bad t F') k hj (hρ ▸ hle) m p
  · refine Or.inl ⟨fun j₀ h => hfr j₀ h, ?_⟩
    have hρ : H.leadRho F' j b = 0 := by
      refine sum_eq_zero fun k hk => absurd hfr ?_
      obtain ⟨h1, rfl⟩ := (mem_filter.mp hk).2
      exact Λ.not_fresh_lblk h1
    rw [hρ, ← mul_kronecker_mul, Matrix.one_mul, H.place1_filt_mul_env0 r e₀ b]

end SegLevel

end HilbertMB
