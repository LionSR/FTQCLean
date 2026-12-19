/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Meas146Base
/-!
# Level reduction with measurement gadgets: the good rectangles

The rectangle of a location that Procedure 14.1 leaves good is its gadget followed by the EC
gadgets of its outgoing links that are kept. With the gadget hypotheses of `SegLevel.IsFTM`
the gadget, on the inputs passing the filters of the leading EC gadgets, acts as an ideal
location with outputs filtered on the blocks that go on, and the kept EC gadgets, which act on
these blocks, are then the logical identity (ECCP). A measurement gadget is its whole
rectangle.

## Main statements

* `SegLevel.chanIdeal_meas_of_kraus`: the hypothesis `SegLevel.IsFTM.gad` at a measurement
  location from the MCP for every Kraus operator of the gadget.
* `SegLevel.kept_eccp_out`: the kept EC gadgets are the logical identity on the inputs
  filtered on the blocks that go on.
* `SegLevel.exists_goodLoc_meas`: a good rectangle is an ideal location on filtered inputs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.10–10.18, 14.4–14.8, Procedure 14.1, Theorem 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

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
  (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) {t : ℕ}

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- The gadget of `j` acts on the blocks of `j` and their syndrome registers. -/
theorem isBlockLocal_dconj_gad (j : Fin (n + 2)) (m : M')
    (p : r.toViewRealization.PIdx (gadList H.e j)) :
    IsBlockLocal (dconj H.code H.eb e₀ (r.toViewRealization.pOp (gadList H.e j) m p))
      (Λ.blk j) := by
  refine isBlockLocal_dconj H.code H.eb e₀ (T' := univ.filter fun q => (H.eb q).1 ∈ Λ.blk j)
    (fun q hq => (Finset.mem_filter.1 hq).2) (r.isBlockLocal_pOp _ (fun x hx q hq => ?_) m p)
  rw [gadList, List.mem_filter, decide_eq_true_eq] at hx
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, H.fb_gad x j hx.2 (H.blk_sub x q hq)⟩

open scoped Classical in
omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The measurement gadget hypothesis from the MCP of every Kraus operator** (Gottesman,
Definition 10.15 in decoded coordinates): at a location `j` with no outgoing link, if every
Kraus operator of the gadget of `j` acts, on the inputs passing the filters `ρ` of the blocks
of `j`, as the Kraus operator of `j` of its decoded outcome times an operator on the syndrome
registers, the gadget acts as an ideal location in the sense of `SegLevel.IsFTM.gad`, for every
number `N` in the output filter (there is no output filter). -/
theorem chanIdeal_meas_of_kraus {j : Fin (n + 2)} (hj : ∀ k, Λ.W.prod k ≠ j) (m : M')
    (ρ : B → ℕ) (N : ℕ)
    (hmcp : ∀ p : r.toViewRealization.PIdx (gadList H.e j),
      ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
        dconj H.code H.eb e₀ (r.toViewRealization.pOp (gadList H.e j) m p) *
            ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
              (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) ρ) =
          C.gate j (H.mdec m) (H.dlab j (r.toViewRealization.pOut (gadList H.e j) m p)) ⊗ₖ A) :
    ChanIdeal C Λ j (H.mdec m) ((H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) ρ)
      ((H.code.envExt (W → Eb) e₀).gFilt (Λ.outBlk j) fun _ => N)
      (fun p => dconj H.code H.eb e₀ (r.toViewRealization.pOp (gadList H.e j) m p))
      (fun p => r.toViewRealization.pOut (gadList H.e j) m p) (H.dlab j) := by
  choose A hA using hmcp
  set Φ := H.code.envExt (W → Eb) e₀
  have hFo : Φ.gFilt (Λ.outBlk j) (fun _ => N) = 1 := by
    rw [Λ.outBlk_eq_empty hj, BlockCode.gFilt]
    simp
  refine chanIdeal_of_kraus H.gateLocal (Φ.gFilt_isHermitian _ _) (Φ.gFilt_mul_self _ _)
    (Matrix.isSupportedOn_piKron_ite (Λ.blk j) fun b => Φ.filt (ρ b))
    (sum_dconj_conjTranspose_mul H.code H.eb e₀ _
      (r.toViewRealization.sum_pOp_conjTranspose_mul _ _))
    (H.isBlockLocal_dconj_gad r e₀ j m) A hA fun p => ?_
  rw [hFo, one_kronecker_one, Matrix.one_mul]

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The EC gadgets of a set of links leaving `j`, in time order, are the logical identity on
filtered inputs** (Gottesman, Definition 10.18): with `r₀` errors in each block of a set `S`
containing the blocks of these links and `r₀` plus their faults at most `t`, every Kraus
operator of their paths acts on the syndrome registers only. -/
theorem eccp_ecs_of_subset (hec : H.IsECFT t) (j : Fin (n + 2)) (S : Finset B) (Ks : Finset Lk)
    (hKs : ∀ k ∈ Ks, Λ.W.prod k = j) (hS : ∀ k ∈ Ks, Λ.lblk k ∈ S)
    (l : List (Fin (n' + 2)))
    (hl : l = (List.finRange (n' + 2)).filter fun x => decide (∃ k ∈ Ks, IsEC H.e x k))
    (m : M') (r₀ : ℕ) (hr : r₀ + nFaults F' l ≤ t) (p : r.toViewRealization.PIdx l) :
    ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj H.code H.eb e₀ (r.toViewRealization.pOp l m p) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
            (H.code.envExt (W → Eb) e₀).gFilt S fun _ => r₀) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A := by
  induction Ks using Finset.strongInduction generalizing l m p with
  | H Ks ih =>
  by_cases hne : l = []
  · subst hne
    refine ⟨(H.code.envExt (W → Eb) e₀).gFilt S fun _ => r₀, ?_⟩
    change dconj H.code H.eb e₀ 1 * _ = _
    rw [dconj_one, Matrix.one_mul]
  have hmem : ∀ x, x ∈ l ↔ ∃ k ∈ Ks, IsEC H.e x k := fun x => by
    rw [hl]
    simp
  have hlne : l.toFinset.Nonempty := ⟨l.head hne, List.mem_toFinset.2 (List.head_mem hne)⟩
  have hzl : l.toFinset.max' hlne ∈ l := List.mem_toFinset.1 (Finset.max'_mem _ _)
  have hle : ∀ y ∈ l, y ≤ l.toFinset.max' hlne := fun y hy =>
    Finset.le_max' _ y (List.mem_toFinset.2 hy)
  obtain ⟨k₀, hk₀, hz⟩ := (hmem _).1 hzl
  obtain ⟨l', hl'⟩ : ∃ l', l' = (List.finRange (n' + 2)).filter
      fun x => decide (∃ k ∈ Ks.erase k₀, IsEC H.e x k) := ⟨_, rfl⟩
  have hsplit : l = l' ++ ecList H.e k₀ := by
    rw [hl, hl', ecList, ← filter_or_eq_append_of_lt (List.pairwise_lt_finRange _)]
    · refine List.filter_congr fun x _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨k, hk, hx⟩
        by_cases hkk : k = k₀
        · exact Or.inr (hkk ▸ hx)
        · exact Or.inl ⟨k, Finset.mem_erase.2 ⟨hkk, hk⟩, hx⟩
      · rintro (⟨k, hk, hx⟩ | hx)
        · exact ⟨k, Finset.mem_of_mem_erase hk, hx⟩
        · exact ⟨k₀, hk₀, hx⟩
    · intro x _ y _ hx hy
      simp only [decide_eq_true_eq] at hx hy
      obtain ⟨k, hk, hy⟩ := hy
      have hkk : k ≠ k₀ := Finset.ne_of_mem_erase hk
      by_contra hxy
      have hxy' : x < y := lt_of_le_of_ne (not_lt.1 hxy) fun h =>
        hkk (H.isEC_unique (h ▸ hy) hx)
      have hyz : y < l.toFinset.max' hlne := lt_of_le_of_ne
        (hle y ((hmem y).2 ⟨k, Finset.mem_of_mem_erase hk, hy⟩)) fun h =>
          hkk (H.isEC_unique hy (h ▸ hz))
      exact hkk (H.ec_sep x y _ k₀ k hx hy hz
        ((hKs k₀ hk₀).trans (hKs k (Finset.mem_of_mem_erase hk)).symm) hxy' hyz).symm
    · intro x _ hx hx₀
      simp only [decide_eq_true_eq] at hx hx₀
      obtain ⟨k, hk, hx⟩ := hx
      exact Finset.ne_of_mem_erase hk (H.isEC_unique hx hx₀)
  revert p hr
  rw [hsplit]
  intro hr p
  obtain ⟨⟨p', p₀⟩, rfl⟩ := (r.toViewRealization.pJoinEquiv l' (ecList H.e k₀)).surjective p
  change ∃ A, dconj H.code H.eb e₀ (r.toViewRealization.pOp (l' ++ ecList H.e k₀) m
    (r.toViewRealization.pJoin l' (ecList H.e k₀) p' p₀)) * _ = _
  rw [CMCircuit.ViewRealization.pOp_pJoin, dconj_mul]
  have hnf' : nFaults F' l' ≤ nFaults F' (l' ++ ecList H.e k₀) :=
    nFaults_le_of_subset F' fun x hx => List.mem_append_left _ hx
  have hnf₀ : nFaults F' (ecList H.e k₀) ≤ nFaults F' (l' ++ ecList H.e k₀) :=
    nFaults_le_of_subset F' fun x hx => List.mem_append_right _ hx
  obtain ⟨A', hA'⟩ := ih (Ks.erase k₀) (Finset.erase_ssubset hk₀)
    (fun k hk => hKs k (Finset.mem_of_mem_erase hk))
    (fun k hk => hS k (Finset.mem_of_mem_erase hk)) l' hl' m (by omega) p'
  obtain ⟨A₀, hA₀⟩ := (hec r e₀ k₀ (r.toViewRealization.pNxt l' m p') p₀).2 r₀ (by omega)
  refine ⟨A₀ * A', ?_⟩
  set Φ := H.code.envExt (W → Eb) e₀
  have hP : Φ.gFilt S (fun _ => r₀) =
      BlockCode.place1 (Λ.lblk k₀) (Φ.filt r₀) * Φ.gFilt S fun _ => r₀ := by
    have e := MemTower.gFilt_insert Φ (Finset.notMem_erase (Λ.lblk k₀) S) fun _ => r₀
    rw [Finset.insert_erase (hS k₀ hk₀)] at e
    rw [e, ← Matrix.mul_assoc, BlockCode.place1_mul, Φ.filt_mul_self]
  have hloc : IsBlockLocal (dconj H.code H.eb e₀ (r.toViewRealization.pOp l' m p'))
      ((Ks.erase k₀).image Λ.lblk) := by
    refine isBlockLocal_dconj H.code H.eb e₀
      (T' := univ.filter fun q => (H.eb q).1 ∈ (Ks.erase k₀).image Λ.lblk)
      (fun q hq => (Finset.mem_filter.1 hq).2) (r.isBlockLocal_pOp l' (fun x hx q hq => ?_) m p')
    rw [hl', List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨k, hk, hxk⟩ := hx.2
    have h1 := H.blk_sub x q hq
    rw [H.fb_ec x k hxk, Finset.mem_singleton] at h1
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image.2 ⟨k, hk, h1.symm⟩⟩
  have hcomm := MemTower.QSpec.commute_of_isBlockLocal hloc
    (isBlockLocal_kronecker (Matrix.isSupportedOn_one _)
      (BlockCode.isSupportedOn_place1 (Λ.lblk k₀) (Φ.filt r₀)))
    (Finset.disjoint_singleton_right.2 fun hb => by
      obtain ⟨k, hk, hkb⟩ := Finset.mem_image.1 hb
      exact Finset.ne_of_mem_erase hk (Λ.lblk_inj k k₀
        ((hKs k (Finset.mem_of_mem_erase hk)).trans (hKs k₀ hk₀).symm) hkb))
  have hG : ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Φ.gFilt S fun _ => r₀) =
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k₀) (Φ.filt r₀)) *
        ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Φ.gFilt S fun _ => r₀) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, ← hP]
  set Q₀ := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k₀) (Φ.filt r₀)
  set E := dconj H.code H.eb e₀
    (r.toViewRealization.pOp (ecList H.e k₀) (r.toViewRealization.pNxt l' m p') p₀)
  set P := dconj H.code H.eb e₀ (r.toViewRealization.pOp l' m p')
  calc E * P * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Φ.gFilt S fun _ => r₀)
      = E * Q₀ * (P * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Φ.gFilt S fun _ => r₀)) := by
        conv_lhs => rw [hG]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P Q₀, hcomm, Matrix.mul_assoc]
    _ = 1 ⊗ₖ (A₀ * A') := by
      rw [hA', hA₀, ← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The kept EC gadgets of a rectangle are the logical identity on the inputs filtered on the
blocks that go on** (Gottesman, Definition 10.18): with `r₀` errors in each block leaving `j`
through a link and `r₀` plus the faults of the kept EC gadgets at most `t`, every Kraus operator
of their paths acts on the syndrome registers only. -/
theorem kept_eccp_out (hec : H.IsECFT t) (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (m : M')
    (r₀ : ℕ) (hr : r₀ + nFaults F' (keptList H.e Λ Bd j) ≤ t)
    (p : r.toViewRealization.PIdx (keptList H.e Λ Bd j)) :
    ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj H.code H.eb e₀ (r.toViewRealization.pOp (keptList H.e Λ Bd j) m p) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
            (H.code.envExt (W → Eb) e₀).gFilt (Λ.outBlk j) fun _ => r₀) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A := by
  refine H.eccp_ecs_of_subset r e₀ hec j (Λ.outBlk j)
    (univ.filter fun k => Λ.W.prod k = j ∧ Λ.W.cons k ∉ Bd)
    (fun k hk => (Finset.mem_filter.1 hk).2.1)
    (fun k hk => Λ.mem_outBlk.2 ⟨k, (Finset.mem_filter.1 hk).2.1, rfl⟩) _ ?_ m r₀ hr p
  refine List.filter_congr fun x _ => decide_eq_decide.2 ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, h1, h2, h3⟩ => ⟨k, ⟨h2, h3⟩, h1⟩, fun ⟨k, ⟨h2, h3⟩, h1⟩ => ⟨k, h1, h2, h3⟩⟩

-- SKEL unit=g14.m6_rect size=L route=as SegLevel.exists_goodLoc (CompileRect) with
--   IsFTM.gad in place of IsFTF.gad and kept_eccp_out in place of kept_eccp:
--   rectList_of_notMem; at the chosen memory canon (rep j (gate j m)) and ρ = leadRho (budget
--   from nFaults_exRec_le) the gadget has ideal operators K k in branches of gadget outcomes,
--   with outputs in the filter of outBlk j; kept_eccp_out with r₀ = ∑ ρ + faults of the gadget
--   gives 1 ⊗ A x q after each branch; the good location has the operators
--   gate (outc k) ⊗ (A x q * A k * Pf), the K k in no branch, and gate a ⊗ (1 - Pf)
omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
/-- **A good rectangle is an ideal location on the inputs passing the filters of its leading EC
gadgets** (Gottesman, Definitions 14.5–14.8 with the properties of Definitions 10.10–10.18),
for a level with measurement gadgets: for a location that Procedure 14.1 leaves good. -/
theorem exists_goodLoc_meas (hft : H.IsFTM t) {j : Fin (n + 2)} (hj : j ∉ H.bad t F') :
    ∃ G : CMCircuit.GoodLoc (H.decRect r e₀ (H.bad t F')) j,
      G.Pf = (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j) (H.leadRho F' j) := by
  sorry

end SegLevel

end HilbertMB
