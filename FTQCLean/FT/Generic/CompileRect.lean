/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CompileLead
import FTQCLean.FT.Generic.CompilePaths

/-!
# A level compiled from gadgets: Theorem 14.1

The rectangle of a location `j` that Procedure 14.1 leaves good is its gadget followed by the
EC gadgets of its outgoing links that are kept. On the inputs passing the filters of the leading
EC gadgets, the gadget acts as an ideal location with outputs in the filters of the number of
errors and faults so far (GPP and GCP, PPP and PCP, MCP), and the kept EC gadgets then act as
the logical identity (ECCP), the faults of the truncated exRec being at most `t`. With the
filters passed by the decoded state before `j`, this is Theorem 14.1 for the level: the good
rectangles are correct.

## Main statements

* `SegLevel.kept_eccp`: the kept EC gadgets are the logical identity on filtered inputs.
* `SegLevel.exists_goodLoc`: a good rectangle is an ideal location on filtered inputs.
* `SegLevel.correctAt_of`: **Theorem 14.1** for one rectangle, the filters being those of any set
  of its blocks.
* `SegLevel.correctAt`, `SegLevel.decSim_correctBy`: **Theorem 14.1** for a compiled level.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.10–10.18, 14.4–14.8, Procedure 14.1, Theorem 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

open Compile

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
/-- The rectangle of a location outside the truncation is its gadget followed by its kept EC
gadgets. -/
theorem rectList_of_notMem {Bd : Finset (Fin (n + 2))} {j : Fin (n + 2)} (hj : j ∉ Bd) :
    rectList H.e Λ Bd j = gadList H.e j ++ keptList H.e Λ Bd j := by
  simp [rectList, movedList, hj]

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- A location of the compiled circuit belongs to the EC gadget of at most one link. -/
theorem isEC_unique {x : Fin (n' + 2)} {k k' : Lk} (hk : IsEC H.e x k) (hk' : IsEC H.e x k') :
    k = k' := by
  obtain ⟨a, ha⟩ := hk
  obtain ⟨a', ha'⟩ := hk'
  exact (DagExRec.Site.ec_injective2 (ha.symm.trans ha')).1

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The EC gadgets of a set of links leaving `j`, in time order, are the logical identity on
filtered inputs** (Gottesman, Definition 10.18): with `r₀` errors in each block of a set `S`
containing the blocks of these links and `r₀` plus their faults at most `t`, every Kraus operator
of their paths acts on the syndrome registers only. -/
theorem eccp_ecs (j : Fin (n + 2)) (S : Finset B) (Ks : Finset Lk)
    (hec : ∀ k ∈ Ks, H.ECMeets r e₀ t k) (hKs : ∀ k ∈ Ks, Λ.W.prod k = j)
    (hS : ∀ k ∈ Ks, Λ.lblk k ∈ S) (l : List (Fin (n' + 2)))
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
    (fun k hk => hec k (Finset.mem_of_mem_erase hk))
    (fun k hk => hKs k (Finset.mem_of_mem_erase hk))
    (fun k hk => hS k (Finset.mem_of_mem_erase hk)) l' hl' m (by omega) p'
  obtain ⟨A₀, hA₀⟩ := (hec k₀ hk₀ (r.toViewRealization.pNxt l' m p') p₀).2 r₀ (by omega)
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
      (fun q hq => (Finset.mem_filter.1 hq).2)
        (isBlockLocal_pOp_of_subset r l' (fun x hx q hq => ?_) m p')
    rw [hl', List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨k, hk, hxk⟩ := hx.2
    have h1 := H.blk_sub x q hq
    rw [H.fb_ec x k hxk, Finset.mem_singleton] at h1
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image.2 ⟨k, hk, h1.symm⟩⟩
  have hcomm := AdaptiveCM.isBlockLocal_commute hloc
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
/-- **The kept EC gadgets of a rectangle are the logical identity on filtered inputs**
(Gottesman, Definition 10.18): with `r₀` errors in each block of a set `S` containing the blocks
of the links leaving `j` that carry an EC gadget, and `r₀` plus the faults of the kept EC gadgets
at most `t`, every Kraus operator of their paths acts on the syndrome registers only. -/
theorem kept_eccp {j : Fin (n + 2)} {S : Finset B}
    (hec : ∀ k x, Λ.W.prod k = j → IsEC H.e x k → Λ.lblk k ∈ S ∧ H.ECMeets r e₀ t k)
    (Bd : Finset (Fin (n + 2))) (m : M') (r₀ : ℕ)
    (hr : r₀ + nFaults F' (keptList H.e Λ Bd j) ≤ t)
    (p : r.toViewRealization.PIdx (keptList H.e Λ Bd j)) :
    ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj H.code H.eb e₀ (r.toViewRealization.pOp (keptList H.e Λ Bd j) m p) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
            (H.code.envExt (W → Eb) e₀).gFilt S fun _ => r₀) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A := by
  classical
  refine H.eccp_ecs r e₀ j S
    (univ.filter fun k => Λ.W.prod k = j ∧ Λ.W.cons k ∉ Bd ∧ ∃ x, IsEC H.e x k)
    (fun k hk => ?_) (fun k hk => (mem_filter.1 hk).2.1) (fun k hk => ?_) _ ?_ m r₀ hr p
  · obtain ⟨-, h1, -, x, h3⟩ := mem_filter.1 hk
    exact (hec k x h1 h3).2
  · obtain ⟨-, h1, -, x, h3⟩ := mem_filter.1 hk
    exact (hec k x h1 h3).1
  · refine List.filter_congr fun x _ => decide_eq_decide.2 ?_
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨k, h1, h2, h3⟩ => ⟨k, ⟨h2, h3, x, h1⟩, h1⟩,
      fun ⟨k, ⟨h2, h3, _⟩, h1⟩ => ⟨k, h1, h2, h3⟩⟩

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- The kept EC gadgets of `j` act on the blocks of `j` and their syndrome registers. -/
theorem isBlockLocal_dconj_kept (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (m : M')
    (p : r.toViewRealization.PIdx (keptList H.e Λ Bd j)) :
    IsBlockLocal (dconj H.code H.eb e₀ (r.toViewRealization.pOp (keptList H.e Λ Bd j) m p))
      (Λ.blk j) := by
  refine isBlockLocal_dconj H.code H.eb e₀ (T' := univ.filter fun q => (H.eb q).1 ∈ Λ.blk j)
    (fun q hq => (Finset.mem_filter.1 hq).2) (isBlockLocal_pOp_of_subset r _ (fun x hx q hq => ?_) m
    p)
  rw [keptList, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨k, hxk, hkj, -⟩ := hx.2
  have h1 := H.blk_sub x q hq
  rw [H.fb_ec x k hxk, Finset.mem_singleton] at h1
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 ▸ hkj ▸ Λ.lblk_prod k⟩

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The paths through the rectangle of a location outside the truncation** are the paths
through its gadget followed by the paths through its kept EC gadgets, the decoded outcome being
that of the gadget part. -/
theorem sum_rect_ite {Bd : Finset (Fin (n + 2))} {j : Fin (n + 2)} (hj : j ∉ Bd) (m₀ : M')
    (P : C.O j → Prop) [DecidablePred P] {X : Type} [AddCommMonoid X]
    (f : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ → X) :
    ∑ p : r.toViewRealization.PIdx (rectList H.e Λ Bd j),
      (if P (H.dlab j (CMCircuit.OPath.right C' (l₁ := movedList H.e Λ Bd j)
          (CMCircuit.OPath.left C' (l₂ := keptList H.e Λ Bd j)
            (r.toViewRealization.pOut (rectList H.e Λ Bd j) m₀ p)))) then
        f (r.toViewRealization.pOp (rectList H.e Λ Bd j) m₀ p) else 0) =
    ∑ pg : r.toViewRealization.PIdx (gadList H.e j),
      ∑ pk : r.toViewRealization.PIdx (keptList H.e Λ Bd j),
        if P (H.dlab j (r.toViewRealization.pOut (gadList H.e j) m₀ pg)) then
          f (r.toViewRealization.pOp (keptList H.e Λ Bd j)
            (r.toViewRealization.pNxt (gadList H.e j) m₀ pg) pk *
            r.toViewRealization.pOp (gadList H.e j) m₀ pg) else 0 := by
  have hmv : movedList H.e Λ Bd j = [] := by simp [movedList, hj]
  unfold rectList
  generalize movedList H.e Λ Bd j = mv at hmv ⊢
  subst hmv
  rw [← (r.toViewRealization.pJoinEquiv ([] ++ gadList H.e j) (keptList H.e Λ Bd j)).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pg _ => Finset.sum_congr rfl fun pk _ => ?_
  change (if P (H.dlab j (CMCircuit.OPath.right C' (l₁ := [])
      (CMCircuit.OPath.left C' (l₂ := keptList H.e Λ Bd j)
        (r.toViewRealization.pOut ([] ++ gadList H.e j ++ keptList H.e Λ Bd j) m₀
          (r.toViewRealization.pJoin _ _ pg pk))))) then
      f (r.toViewRealization.pOp ([] ++ gadList H.e j ++ keptList H.e Λ Bd j) m₀
        (r.toViewRealization.pJoin _ _ pg pk)) else 0) = _
  rw [CMCircuit.ViewRealization.pOp_pJoin, CMCircuit.ViewRealization.left_pOut_pJoin]
  rfl

open scoped Classical in
omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
/-- **A rectangle outside the truncation is an ideal location on filtered inputs when its gadget
acts as one and its kept EC gadgets are the logical identity on the filtered outputs of the
gadget** (Gottesman, Definitions 14.5–14.8 with the properties of Definitions 10.10–10.18). The
filters `Fi` of the inputs, on the blocks of `j`, and `Fo` of the outputs of the gadget are any
projections on the syndrome registers. -/
theorem exists_goodLoc {Bd : Finset (Fin (n + 2))} {j : Fin (n + 2)} (hj : j ∉ Bd)
    {Fi Fo : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ} (hFiH : Fi.IsHermitian)
    (hFF : Fi * Fi = Fi) (hFl : Matrix.IsSupportedOn (X := fun _ : B => Rb × (W → Eb)) Fi (Λ.blk j))
    (hFoH : Fo.IsHermitian) (hFoo : Fo * Fo = Fo)
    (hgad : ∀ d : M, ChanIdeal C Λ j (H.mdec (H.canon d)) Fi Fo
      (fun p => dconj H.code H.eb e₀ (r.toViewRealization.pOp (gadList H.e j) (H.canon d) p))
      (fun p => r.toViewRealization.pOut (gadList H.e j) (H.canon d) p) (H.dlab j))
    (hkept : ∀ m p, ∃ A, dconj H.code H.eb e₀
        (r.toViewRealization.pOp (keptList H.e Λ Bd j) m p) *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) = (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A) :
    ∃ G : CMCircuit.GoodLoc (H.decRect r e₀ Bd) j,
      G.Pf = (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi := by
  choose Ik hIkF hIkD K outc kbr hK using fun d => (hgad d).2
  let Kx : ∀ d : M, C'.OPath (gadList H.e j) →
      r.toViewRealization.PIdx (keptList H.e Λ Bd j) →
        Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ :=
    fun d x pk => dconj H.code H.eb e₀ (r.toViewRealization.pOp (keptList H.e Λ Bd j)
      (C'.runMem (gadList H.e j) (H.canon d) x) pk)
  have hKtp : ∀ d x, ∑ pk, (Kx d x pk)ᴴ * Kx d x pk = 1 := fun d x =>
    sum_dconj_conjTranspose_mul H.code H.eb e₀ _
      (sum_pOp_conjTranspose_mul_pOp r.toViewRealization _ _)
  let J : M → Type := fun d => (Ik d × r.toViewRealization.PIdx (keptList H.e Λ Bd j)) ⊕ Ik d
  let nK : ∀ d, J d →
      Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ :=
    fun d => Sum.elim (fun q => (kbr d q.1).elim 0 fun x =>
        Kx d x q.2 * K d q.1 * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi))
      fun k => K d k * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ (1 - Fi))
  let nO : ∀ d, J d → C.O j := fun d => Sum.elim (fun q => outc d q.1) (outc d)
  have hgd : ∀ m : M, C.gate j (H.mdec (H.canon (C.rep j (C.gate j m)))) = C.gate j m :=
    fun m => by rw [H.mdec_canon, C.gate_rep]
  refine ⟨{ Pf := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi
            I := Σ d : M, J d
            K := fun g q => if q.1 = C.rep j g then nK q.1 q.2 else 0
            outc := fun _ q => nO q.1 q.2
            ideal := fun m => ?_
            loc_local := fun m q => ?_
            agree := fun m m' σ hσ hH => ?_ }, rfl⟩
  · refine idealCM_sigma_ite (G := C.gateK j m) nK nO (C.rep j (C.gate j m)) ?_
    have hI := (hK (C.rep j (C.gate j m))).1
    unfold CMCircuit.gateK at hI ⊢
    rw [hgd m] at hI
    exact idealCM_follow (G := ⟨C.O j, C.gate j m⟩) (fun a => (C.gate_proj j m).ne a) hI hFiH
      hFF hFoH hFoo _ _ (hKtp _) (fun _ _ => hkept _ _) (hK _).2.2.1 (hK _).2.2.2.1
  · obtain ⟨d, z⟩ := q
    change IsBlockLocal (if d = C.rep j (C.gate j m) then nK d z else 0) (Λ.blk j)
    have hQl : IsBlockLocal ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi) (Λ.blk j) :=
      isBlockLocal_kronecker (Matrix.isSupportedOn_one _) hFl
    split_ifs
    · rcases z with ⟨k, pk⟩ | k
      · change IsBlockLocal ((kbr d k).elim 0 fun x =>
          Kx d x pk * K d k * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fi)) (Λ.blk j)
        cases kbr d k with
        | none => exact CMCircuit.isBlockLocal_zero _
        | some x =>
          exact ((H.isBlockLocal_dconj_kept r e₀ Bd j _ pk).mul ((hK d).2.1 k)).mul hQl
      · exact ((hK d).2.1 k).mul (isBlockLocal_kronecker (Matrix.isSupportedOn_one _)
          ((Matrix.isSupportedOn_one _).sub hFl))
    · exact CMCircuit.isBlockLocal_zero _
  · set d₀ := C.rep j (C.gate j m)
    rw [Finset.sum_filter, Fintype.sum_sigma,
      Finset.sum_eq_single d₀ (fun d _ hd => by simp [hd]) (by simp)]
    simp only [↓reduceIte]
    rw [← Finset.sum_filter]
    refine (sum_follow_agree hFiH (kbr d₀) (Kx d₀) hσ hH ((hK d₀).2.2.2.2.2 · σ hσ hH)
      (outc d₀) (fun o => C.upd j m o = m') (fun x => C.upd j m (H.dlab j x) = m')
      fun k x hk => ?_).trans ?_
    · rw [(hK d₀).2.2.2.2.1 k x hk m (hgd m).symm]
    · symm
      rw [Finset.sum_filter]
      change ∑ a : M × r.toViewRealization.PIdx (rectList H.e Λ Bd j), _ = _
      rw [Fintype.sum_prod_type, Finset.sum_eq_single d₀ ?_ (by simp)]
      · change ∑ p, (if C.upd j m (H.dlab j (CMCircuit.OPath.right C' (l₁ := movedList H.e Λ Bd j)
            (CMCircuit.OPath.left C' (l₂ := keptList H.e Λ Bd j)
              (r.toViewRealization.pOut (rectList H.e Λ Bd j) (H.canon d₀) p)))) = m' then
            (if d₀ = d₀ then dconj H.code H.eb e₀
              (r.toViewRealization.pOp (rectList H.e Λ Bd j) (H.canon d₀) p) else 0) * σ *
            (if d₀ = d₀ then dconj H.code H.eb e₀
              (r.toViewRealization.pOp (rectList H.e Λ Bd j) (H.canon d₀) p) else 0)ᴴ
            else 0) = _
        simp only [↓reduceIte]
        rw [H.sum_rect_ite r hj (H.canon d₀) (fun o => C.upd j m o = m')
          (fun Y => dconj H.code H.eb e₀ Y * σ * (dconj H.code H.eb e₀ Y)ᴴ)]
        refine Finset.sum_congr rfl fun pg _ => Finset.sum_congr rfl fun pk _ => ?_
        simp only [dconj_mul]
        rfl
      · intro d _ hd
        have hd' : d ≠ C.rep j (C.gate j m) := hd
        simp [decRect, rectOp, hd']

open scoped Classical in
omit [Fintype Out] in
/-- **Theorem 14.1 for a rectangle of a level compiled from gadgets, on any set of filtered
blocks** (Gottesman, Theorem 14.1): the rectangle of a location `j` that Procedure 14.1 leaves
good is correct when

* the EC gadgets of the links entering `j` on the blocks of a set `T` of blocks of `j` satisfy
  the ECRP;
* the gadget of `j` acts as an ideal location on the inputs passing, on the blocks of `T`, the
  filters of the numbers of faults of these EC gadgets, with outputs passing the filters of the
  number of faults so far on the blocks of a set `S`;
* the EC gadgets of the links leaving `j` act on blocks of `S` and satisfy the ECCP.

For `T` and `S` all the blocks of `j` this is the hypothesis of the book; `S` may leave out the
blocks that no link carries on, as after a measurement, and `T` and `S` blocks about whose state
nothing is claimed. -/
theorem correctAt_of {j : Fin (n + 2)} (hj : j ∉ H.bad t F') {T S : Finset B}
    (hT : T ⊆ Λ.blk j) (hin : ∀ k, Λ.W.cons k = j → Λ.lblk k ∈ T → H.ECMeets r e₀ t k)
    (hgad : ∀ m : M', ∑ b ∈ T, H.leadRho F' j b + nFaults F' (gadList H.e j) ≤ t →
      ChanIdeal C Λ j (H.mdec m) ((H.code.envExt (W → Eb) e₀).gFilt T (H.leadRho F' j))
        ((H.code.envExt (W → Eb) e₀).gFilt S
          fun _ => ∑ b ∈ T, H.leadRho F' j b + nFaults F' (gadList H.e j))
        (fun p => dconj H.code H.eb e₀ (r.toViewRealization.pOp (gadList H.e j) m p))
        (fun p => r.toViewRealization.pOut (gadList H.e j) m p) (H.dlab j))
    (hout : ∀ k x, Λ.W.prod k = j → IsEC H.e x k → Λ.lblk k ∈ S ∧ H.ECMeets r e₀ t k) :
    (H.decWitness r e₀ (H.bad t F')).CorrectAt j := by
  have hbud := H.nFaults_exRec_le hj
  have hsub : ∑ b ∈ T, H.leadRho F' j b ≤ ∑ b ∈ Λ.blk j, H.leadRho F' j b :=
    sum_le_sum_of_subset hT
  set Φ := H.code.envExt (W → Eb) e₀
  obtain ⟨G, hG⟩ := H.exists_goodLoc r e₀ hj (Φ.gFilt_isHermitian _ _) (Φ.gFilt_mul_self _ _)
    ((Matrix.isSupportedOn_piKron_ite T fun b => Φ.filt (H.leadRho F' j b)).mono hT)
    (Φ.gFilt_isHermitian _ _) (Φ.gFilt_mul_self _ _) (fun d => hgad (H.canon d) (by omega))
    fun m p => H.kept_eccp r e₀ hout (H.bad t F') m _ (by omega) p
  refine ⟨G, fun m => ?_⟩
  rw [hG]
  exact H.decRect_state_filt r e₀ hj hT hin m

omit [Fintype Out] in
/-- **Theorem 14.1 for a level compiled from gadgets** (Gottesman, Theorem 14.1): the rectangle
of a location that Procedure 14.1 leaves good, none of whose fragile gadget locations is faulty,
is correct. -/
theorem correctAt {frag : Fin (n + 2) → Finset Lg} (hft : H.IsFTF t frag) {j : Fin (n + 2)}
    (hj : j ∉ H.bad t F') (hfr : j ∉ fragBad H.e frag F') :
    (H.decWitness r e₀ (H.bad t F')).CorrectAt j :=
  H.correctAt_of r e₀ hj subset_rfl (fun k _ _ => hft.ec r e₀ k)
    (fun m => hft.gad r e₀ j m _ fun a ha _ hx he => hfr (mem_filter.2
      ⟨mem_univ _, a, ha, he ▸ mem_map_of_mem H.e hx⟩))
    fun k _ hk _ => ⟨hk ▸ Λ.lblk_prod k, hft.ec r e₀ k⟩

omit [Fintype Out] in
/-- **Theorem 14.1 for the decoded simulation of a level compiled from fault-tolerant gadgets**
(Gottesman, Theorem 14.1 with Definition 10.5): the exRecs with at most `t` faults are
correct. -/
theorem decSim_correctBy [Nonempty B'] (hft : H.IsFT t) :
    H.decSim.CorrectBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) := by
  intro F' r j hj
  exact H.correctAt r.real _ hft hj (by simp [fragBad])

end SegLevel

end HilbertMB
