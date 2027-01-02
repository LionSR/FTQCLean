/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.CompileLead
import FTQCLean.FT.Generic.Compiled.CompilePaths

/-!
# A level compiled from gadgets: Theorem 14.1

The rectangle of a location `j` that Procedure 14.1 leaves good is its gadget followed by the
EC gadgets of its outgoing links that are kept. On the inputs passing the filters of the leading
EC gadgets, the gadget acts as an ideal location with outputs in the filters of the number of
errors and faults so far (GPP and GCP, PPP and PCP, MCP), and the kept EC gadgets then act as
the logical identity (ECCP), the faults of the truncated exRec being at most `t`. With the
filters passed by the decoded state before `j`, this is Theorem 14.1 for the level: the good
rectangles are correct.

Every operator is decoded in the frames of the level (Section 12.5.2): the frames of the memory
before and after it, the frame registers of the decoded rectangle recording the frames of the
blocks. The blocks of `j` on which no earlier location acts are in the state in which the input
of the circuit leaves them, and the gadget of `j` is only asked to act on such inputs
(Definitions 10.12–10.14).

## Main statements

* `SegLevel.kept_eccp`: the kept EC gadgets are the logical identity on filtered inputs.
* `SegLevel.decRect_state_inF`: the state before `j` passes the logical filter of the blocks of
  `j` on which no earlier location acts.
* `SegLevel.exists_goodLocF`: a good rectangle is an ideal location on filtered inputs.
* `SegLevel.correctAtF_of`: **Theorem 14.1** for one rectangle, in the frames of the level.
* `SegLevel.correctAt_of`, `SegLevel.correctAt`, `SegLevel.decSim_correctBy`: **Theorem 14.1**
  for a level with the trivial frame.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.10–10.18, 14.4–14.8, Procedure 14.1, Theorem 14.1,
Section 12.5.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

namespace Compile

variable {n : ℕ} {B Lb M Out Lk S : Type} [Fintype B] [DecidableEq B] [Fintype Lb]
  [DecidableEq Lb] [Fintype S] [DecidableEq S]

/-- **A smaller output filter**: an ideal location whose outputs pass `1 ⊗ Fo` has outputs
passing `1 ⊗ Fo'` when `Fo' * Fo = Fo`. -/
theorem ChanIdealL.mono_out {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
    {j : Fin (n + 2)} {d : M} {Li : Matrix (B → Lb) (B → Lb) ℂ}
    {Fi Fo Fo' : Matrix (B → S) (B → S) ℂ} {I X : Type} [Fintype I] [DecidableEq X]
    {G : I → Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ} {gbr : I → X}
    {lab : X → C.O j} (h : ChanIdealL C Λ j d Li Fi Fo G gbr lab) (hF : Fo' * Fo = Fo) :
    ChanIdealL C Λ j d Li Fi Fo' G gbr lab := by
  have key : ∀ Y : Matrix ((B → Lb) × (B → S)) ((B → Lb) × (B → S)) ℂ,
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) * Y = Y →
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo') * Y = Y := fun Y hY => by
    rw [← hY, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hF]
  obtain ⟨hout, Ik, i1, i2, K, outc, kbr, hid, hloc, hKo, hKz, hlab, hagr⟩ := h
  exact ⟨fun i => key _ (hout i), Ik, i1, i2, K, outc, kbr, hid, hloc, fun k => key _ (hKo k),
    hKz, hlab, hagr⟩

end Compile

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
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] {Fr : Type} [Fintype Fr] [DecidableEq Fr]
  [Inhabited Fr] (H : SegLevel C Λ C' blk' W Le Lg Rb Fr)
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
/-- The decoded operator of a path through `l₁ ++ l₂` is the decoded operator of its part
through `l₂` after that of its part through `l₁`, in the frames of the memory between them. -/
theorem dPath_pJoin (l₁ l₂ : List (Fin (n' + 2))) (m : M')
    (p₁ : r.toViewRealization.PIdx l₁) (p₂ : r.toViewRealization.PIdx l₂) :
    H.dPath r.toViewRealization e₀ (l₁ ++ l₂) m (r.toViewRealization.pJoin l₁ l₂ p₁ p₂) =
      H.dPath r.toViewRealization e₀ l₂ (r.toViewRealization.pNxt l₁ m p₁) p₂ *
        H.dPath r.toViewRealization e₀ l₁ m p₁ := by
  rw [dPath, dPath, dPath, CMCircuit.ViewRealization.pOp_pJoin,
    CMCircuit.ViewRealization.pNxt_pJoin, H.dconjF_mul]

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The decoded operator of a path through locations acting on blocks of `T` only sees the
frames of the blocks of `T`.** -/
theorem dPath_eq_frOn {T : Finset B} (l : List (Fin (n' + 2))) (hl : ∀ x ∈ l, H.fb x ⊆ T)
    (m : M') (p : r.toViewRealization.PIdx l) :
    H.dPath r.toViewRealization e₀ l m p =
      H.dconjF e₀ (frOn T (H.fr (r.toViewRealization.pNxt l m p))) (frOn T (H.fr m))
        (r.toViewRealization.pOp l m p) :=
  H.dconjF_piecewise e₀ (fun b hb => H.fr_runMem_of_notMem l hl m _ b hb)
    (r.isBlockLocal_pOp l (fun x hx q hq => Finset.mem_filter.2
      ⟨Finset.mem_univ _, hl x hx (H.blk_sub x q hq)⟩) m p)

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- The decoded operator of a path through locations acting on blocks of `T` acts on the blocks
of `T` and their syndrome and frame registers. -/
theorem isBlockLocal_dPath {T : Finset B} (l : List (Fin (n' + 2)))
    (hl : ∀ x ∈ l, H.fb x ⊆ T) (m : M') (p : r.toViewRealization.PIdx l) :
    IsBlockLocal (H.dPath r.toViewRealization e₀ l m p) T := by
  rw [H.dPath_eq_frOn r e₀ l hl]
  exact H.isBlockLocal_dconjF e₀ (fun b hb => frOn_of_notMem _ hb)
    (fun b hb => frOn_of_notMem _ hb) (r.isBlockLocal_pOp l (fun x hx q hq => Finset.mem_filter.2
      ⟨Finset.mem_univ _, hl x hx (H.blk_sub x q hq)⟩) m p)

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The EC gadgets of a set of links leaving `j`, in time order, are the logical identity on
filtered inputs** (Gottesman, Definition 10.18, in the frames of the level): with `r₀` errors
in each block of a set `S` containing the blocks of these links and `r₀` plus their faults at
most `t`, every Kraus operator of their paths acts on the syndrome registers only. -/
theorem eccp_ecs (j : Fin (n + 2)) (S : Finset B) (Ks : Finset Lk)
    (hec : ∀ k ∈ Ks, H.ECMeetsF r e₀ t k) (hKs : ∀ k ∈ Ks, Λ.W.prod k = j)
    (hS : ∀ k ∈ Ks, Λ.lblk k ∈ S) (l : List (Fin (n' + 2)))
    (hl : l = (List.finRange (n' + 2)).filter fun x => decide (∃ k ∈ Ks, IsEC H.e x k))
    (m : M') (r₀ : ℕ) (hr : r₀ + nFaults F' l ≤ t) (p : r.toViewRealization.PIdx l) :
    ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      H.dPath r.toViewRealization e₀ l m p *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
            (H.code.envExt (W → Eb) e₀).gFilt S fun _ => r₀) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A := by
  induction Ks using Finset.strongInduction generalizing l m p with
  | H Ks ih =>
  by_cases hne : l = []
  · subst hne
    refine ⟨(H.code.envExt (W → Eb) e₀).gFilt S fun _ => r₀, ?_⟩
    change H.dconjF e₀ (H.fr m) (H.fr m) 1 * _ = _
    rw [H.dconjF_one, Matrix.one_mul]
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
  change ∃ A, H.dPath r.toViewRealization e₀ (l' ++ ecList H.e k₀) m
    (r.toViewRealization.pJoin l' (ecList H.e k₀) p' p₀) * _ = _
  rw [H.dPath_pJoin]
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
  have hloc : IsBlockLocal (H.dPath r.toViewRealization e₀ l' m p')
      ((Ks.erase k₀).image Λ.lblk) := by
    refine H.isBlockLocal_dPath r e₀ l' (fun x hx => ?_) m p'
    rw [hl', List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨k, hk, hxk⟩ := hx.2
    rw [H.fb_ec x k hxk, Finset.singleton_subset_iff]
    exact Finset.mem_image.2 ⟨k, hk, rfl⟩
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
  set E := H.dPath r.toViewRealization e₀ (ecList H.e k₀) (r.toViewRealization.pNxt l' m p') p₀
  set P := H.dPath r.toViewRealization e₀ l' m p'
  calc E * P * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Φ.gFilt S fun _ => r₀)
      = E * Q₀ * (P * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Φ.gFilt S fun _ => r₀)) := by
        conv_lhs => rw [hG]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P Q₀, hcomm, Matrix.mul_assoc]
    _ = 1 ⊗ₖ (A₀ * A') := by
      rw [hA', hA₀, ← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The kept EC gadgets of a rectangle are the logical identity on filtered inputs**
(Gottesman, Definition 10.18, in the frames of the level): with `r₀` errors in each block of a
set `S` containing the blocks of the links leaving `j` that carry an EC gadget, and `r₀` plus the
faults of the kept EC gadgets at most `t`, every Kraus operator of their paths acts on the
syndrome registers only. -/
theorem kept_eccp {j : Fin (n + 2)} {S : Finset B}
    (hec : ∀ k x, Λ.W.prod k = j → IsEC H.e x k → Λ.lblk k ∈ S ∧ H.ECMeetsF r e₀ t k)
    (Bd : Finset (Fin (n + 2))) (m : M') (r₀ : ℕ)
    (hr : r₀ + nFaults F' (keptList H.e Λ Bd j) ≤ t)
    (p : r.toViewRealization.PIdx (keptList H.e Λ Bd j)) :
    ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      H.dPath r.toViewRealization e₀ (keptList H.e Λ Bd j) m p *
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
/-- **The paths through the rectangle of a location outside the truncation** are the paths
through its gadget followed by the paths through its kept EC gadgets, the decoded outcome being
that of the gadget part, read with the memory before it. -/
theorem sum_rect_ite {Bd : Finset (Fin (n + 2))} {j : Fin (n + 2)} (hj : j ∉ Bd) (m₀ : M')
    (P : M' → C'.OPath (gadList H.e j) → Prop) [∀ m o, Decidable (P m o)] {X : Type}
    [AddCommMonoid X]
    (f : M' → Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ → X) :
    ∑ p : r.toViewRealization.PIdx (rectList H.e Λ Bd j),
      (if P (C'.runMem (movedList H.e Λ Bd j) m₀ (CMCircuit.OPath.left C'
          (l₂ := gadList H.e j) (CMCircuit.OPath.left C' (l₂ := keptList H.e Λ Bd j)
            (r.toViewRealization.pOut (rectList H.e Λ Bd j) m₀ p))))
          (CMCircuit.OPath.right C' (l₁ := movedList H.e Λ Bd j)
            (CMCircuit.OPath.left C' (l₂ := keptList H.e Λ Bd j)
              (r.toViewRealization.pOut (rectList H.e Λ Bd j) m₀ p))) then
        f (r.toViewRealization.pNxt (rectList H.e Λ Bd j) m₀ p)
          (r.toViewRealization.pOp (rectList H.e Λ Bd j) m₀ p) else 0) =
    ∑ pg : r.toViewRealization.PIdx (gadList H.e j),
      ∑ pk : r.toViewRealization.PIdx (keptList H.e Λ Bd j),
        if P m₀ (r.toViewRealization.pOut (gadList H.e j) m₀ pg) then
          f (r.toViewRealization.pNxt (keptList H.e Λ Bd j)
              (r.toViewRealization.pNxt (gadList H.e j) m₀ pg) pk)
            (r.toViewRealization.pOp (keptList H.e Λ Bd j)
              (r.toViewRealization.pNxt (gadList H.e j) m₀ pg) pk *
              r.toViewRealization.pOp (gadList H.e j) m₀ pg) else 0 := by
  have hmv : movedList H.e Λ Bd j = [] := by simp [movedList, hj]
  unfold rectList
  generalize movedList H.e Λ Bd j = mv at hmv ⊢
  subst hmv
  rw [← (r.toViewRealization.pJoinEquiv ([] ++ gadList H.e j) (keptList H.e Λ Bd j)).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pg _ => Finset.sum_congr rfl fun pk _ => ?_
  change (if P (C'.runMem [] m₀ (CMCircuit.OPath.left C' (l₂ := gadList H.e j)
      (CMCircuit.OPath.left C' (l₂ := keptList H.e Λ Bd j)
        (r.toViewRealization.pOut ([] ++ gadList H.e j ++ keptList H.e Λ Bd j) m₀
          (r.toViewRealization.pJoin _ _ pg pk)))))
      (CMCircuit.OPath.right C' (l₁ := [])
        (CMCircuit.OPath.left C' (l₂ := keptList H.e Λ Bd j)
          (r.toViewRealization.pOut ([] ++ gadList H.e j ++ keptList H.e Λ Bd j) m₀
            (r.toViewRealization.pJoin _ _ pg pk)))) then
      f (r.toViewRealization.pNxt ([] ++ gadList H.e j ++ keptList H.e Λ Bd j) m₀
          (r.toViewRealization.pJoin _ _ pg pk))
        (r.toViewRealization.pOp ([] ++ gadList H.e j ++ keptList H.e Λ Bd j) m₀
          (r.toViewRealization.pJoin _ _ pg pk)) else 0) = _
  rw [CMCircuit.ViewRealization.pOp_pJoin, CMCircuit.ViewRealization.pNxt_pJoin,
    CMCircuit.ViewRealization.left_pOut_pJoin]
  rfl

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- The logical filter of the fresh blocks of `j` is Hermitian. -/
theorem inF_isHermitian (j : Fin (n + 2)) : (H.inF j).IsHermitian := by
  unfold inF
  rw [IsHermitian, piKron_conjTranspose]
  congr 1
  funext b
  split_ifs
  · exact (H.inP_herm b).eq
  · exact conjTranspose_one

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- The logical filter of the fresh blocks of `j` is a projection. -/
theorem inF_mul_self (j : Fin (n + 2)) : H.inF j * H.inF j = H.inF j := by
  unfold inF
  rw [piKron_mul]
  congr 1
  funext b
  split_ifs
  · exact H.inP_idem b
  · exact Matrix.one_mul 1

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- The logical filter of the fresh blocks of `j` acts on the blocks of `j`. -/
theorem isSupportedOn_inF (j : Fin (n + 2)) :
    Matrix.IsSupportedOn (X := fun _ : B => Lb) (H.inF j) (Λ.blk j) := by
  have hF : H.inF j = piKron fun b => if b ∈ (Λ.blk j).filter (Λ.Fresh j) then H.inP b else 1 := by
    unfold inF
    congr 1
    funext b
    exact if_congr Finset.mem_filter.symm rfl rfl
  rw [hF]
  exact (Matrix.isSupportedOn_piKron_ite _ _).mono (Finset.filter_subset _ _)

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- The logical filters of the blocks of a set pass the input of the circuit. -/
theorem piKron_inP_mul_inState (F : Finset B) :
    (piKron fun b => if b ∈ F then H.inP b else 1) * C.inState = C.inState := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, ↓reduceIte, piKron_one, Matrix.one_mul]
  | insert a F ha ih =>
    have e : (piKron fun b => if b ∈ insert a F then H.inP b else 1) =
        BlockCode.place1 a (H.inP a) * piKron fun b => if b ∈ F then H.inP b else 1 := by
      rw [BlockCode.place1_mul_piKron]
      congr 1
      funext b
      by_cases hb : b = a
      · subst hb
        simp [ha]
      · simp [hb]
    rw [e, Matrix.mul_assoc, ih, H.inP_in]

omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
/-- **The state before `j` passes the logical filter of the fresh blocks of `j`** (Gottesman,
Definitions 10.12–10.14): no rectangle before `j` acts on these blocks, and the input of the
circuit passes their filter. -/
theorem decRect_state_inF (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (d : M) :
    frK (H.inF j ⊗ₖ (1 : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ))
        (1 : Matrix (B → Fr) (B → Fr) ℂ) *
      (H.decRect r e₀ Bd).state (C.inState ⊗ₖ H.env0F r) j.val d =
    (H.decRect r e₀ Bd).state (C.inState ⊗ₖ H.env0F r) j.val d := by
  classical
  rw [frK_kronecker, one_kronecker_one, submatrix_one_equiv]
  have hF : H.inF j = piKron fun b => if b ∈ (Λ.blk j).filter (Λ.Fresh j) then H.inP b else 1 := by
    unfold inF
    congr 1
    funext b
    exact if_congr Finset.mem_filter.symm rfl rfl
  refine (H.decRect r e₀ Bd).mul_state_eq _ (Nat.zero_le _) (fun t _ ht h m p => ?_)
    (Or.inl ⟨rfl, ?_⟩) d
  · rw [hF]
    exact AdaptiveCM.isBlockLocal_commute
      (isBlockLocal_kronecker (Matrix.isSupportedOn_piKron_ite _ _) (Matrix.isSupportedOn_one _))
      (H.rectOp_local r e₀ Bd ⟨t, h⟩ m p)
      (Finset.disjoint_left.2 fun b hb hb' => (Finset.mem_filter.1 hb).2 ⟨t, h⟩ ht hb')
  · rw [← mul_kronecker_mul, hF, H.piKron_inP_mul_inState, Matrix.one_mul]

open scoped Classical in
omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
/-- **A rectangle outside the truncation is an ideal location on filtered inputs when its gadget
acts as one and its kept EC gadgets are the logical identity on the filtered outputs of the
gadget** (Gottesman, Definitions 14.5–14.8 with the properties of Definitions 10.10–10.18, in
the frames of the level, Section 12.5.2). The inputs pass the filter `Li` of the decoded
register and the filter `Fi` of the syndrome registers, the outputs of the gadget the filter
`Fo` of the syndrome registers of the blocks of `j`; the gadget is asked to act as an ideal
location from every memory, in the frames of that memory. -/
theorem exists_goodLocF {Bd : Finset (Fin (n + 2))} {j : Fin (n + 2)} (hj : j ∉ Bd)
    {Li : Matrix (B → Lb) (B → Lb) ℂ} (hLiH : Li.IsHermitian)
    {Fi Fo : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ} (hFiH : Fi.IsHermitian)
    (hFoH : Fo.IsHermitian) (hFoo : Fo * Fo = Fo)
    (hFol : Matrix.IsSupportedOn (X := fun _ : B => Rb × (W → Eb)) Fo (Λ.blk j))
    (hgad : ∀ m : M', ChanIdealL C Λ j (H.mdec m) Li Fi Fo
      (fun p => H.dPath r.toViewRealization e₀ (gadList H.e j) m p)
      (fun p => r.toViewRealization.pOut (gadList H.e j) m p) (H.dlabF j (H.fr m)))
    (hkept : ∀ m p, ∃ A, H.dPath r.toViewRealization e₀ (keptList H.e Λ Bd j) m p *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) = (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A) :
    ∃ G : CMCircuit.GoodLoc (H.decRect r e₀ Bd) j,
      G.Pf = frK (Li ⊗ₖ Fi) (1 : Matrix (B → Fr) (B → Fr) ℂ) := by
  set T := Λ.blk j with hT
  have hPin : (Li ⊗ₖ Fi).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, hLiH.eq, hFiH.eq]
  choose Ik hIkF hIkD K outc kbr hK using fun m => (hgad m).2
  have hgl : ∀ x ∈ gadList H.e j, H.fb x ⊆ T := fun x hx =>
    H.fb_rectList_subset Bd j x (List.mem_append_left _ (List.mem_append_right _ hx))
  have hkl : ∀ x ∈ keptList H.e Λ Bd j, H.fb x ⊆ T := fun x hx =>
    H.fb_rectList_subset Bd j x (List.mem_append_right _ hx)
  let Kx : M' → C'.OPath (gadList H.e j) → r.toViewRealization.PIdx (keptList H.e Λ Bd j) →
      Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ :=
    fun m x pk => H.dPath r.toViewRealization e₀ (keptList H.e Λ Bd j)
      (C'.runMem (gadList H.e j) m x) pk
  have hKtp : ∀ m x, ∑ pk, (Kx m x pk)ᴴ * Kx m x pk = 1 := fun m x => by
    simp only [Kx, dPath, dconjF_conjTranspose, dconjF_mul]
    rw [← dconjF_sum, CMCircuit.ViewRealization.sum_pOp_conjTranspose_mul, dconjF_one]
  let J : M → (B → Fr) → Type := fun d g =>
    (Ik (H.mrep j d g) × r.toViewRealization.PIdx (keptList H.e Λ Bd j)) ⊕ Ik (H.mrep j d g)
  let nK : ∀ d g, J d g →
      Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ :=
    fun d g => followK Fo (K (H.mrep j d g)) (kbr (H.mrep j d g)) (Kx (H.mrep j d g))
  let φ : ∀ d g, J d g → B → Fr := fun d g => Sum.elim
    (fun q => (kbr (H.mrep j d g) q.1).elim g fun x => frOn T (H.fr (r.toViewRealization.pNxt
      (keptList H.e Λ Bd j) (C'.runMem (gadList H.e j) (H.mrep j d g) x) q.2))) fun _ => g
  let Φf : ∀ d g, J d g → Matrix (B → Fr) (B → Fr) ℂ := fun d g z =>
    if ∀ b ∉ T, g b = default then frShift T g (φ d g z) else 0
  let nO : ∀ d g, J d g → C.O j := fun d g =>
    Sum.elim (fun q => outc (H.mrep j d g) q.1) (outc (H.mrep j d g))
  have hgd : ∀ (m : M) (g : B → Fr),
      C.gate j (H.mdec (H.mrep j (C.rep j (C.gate j m)) g)) = C.gate j m :=
    fun m g => by rw [H.gate_mrep, C.gate_rep]
  refine ⟨{ Pf := frK (Li ⊗ₖ Fi) 1
            I := Σ d : M, Σ g : B → Fr, J d g
            K := fun gt q => if q.1 = C.rep j gt then frK (nK q.1 q.2.1 q.2.2) (Φf q.1 q.2.1 q.2.2)
              else 0
            outc := fun _ q => nO q.1 q.2.1 q.2.2
            ideal := fun m => ?_
            loc_local := fun m q => ?_
            agree := fun m m' σ hσ hH => ?_ }, rfl⟩
  · refine idealCM_sigma_ite (G := C.gateK j m)
      (fun d (q : Σ g, J d g) => frK (nK d q.1 q.2) (Φf d q.1 q.2)) (fun d q => nO d q.1 q.2)
      (C.rep j (C.gate j m)) ?_
    refine idealCM_frK (G := C.gateK j m) (nK (C.rep j (C.gate j m)))
      (nO (C.rep j (C.gate j m))) (fun g => ?_)
      (Φf (C.rep j (C.gate j m))) (fun g => if ∀ b ∉ T, g b = default then frShift T g g else 0)
      (fun g z => ?_) (sum_frShift_self T)
    · have hI := (hK (H.mrep j (C.rep j (C.gate j m)) g)).1
      unfold CMCircuit.gateK at hI ⊢
      rw [hgd m g] at hI
      exact idealCM_followK (G := ⟨C.O j, C.gate j m⟩) (fun a => (C.gate_proj j m).ne a) hI hFoH
        hFoo _ _ (hKtp _) fun _ p => hkept _ p
    · by_cases hg : ∀ b ∉ T, g b = default
      · rw [show Φf (C.rep j (C.gate j m)) g z = frShift T g (φ (C.rep j (C.gate j m)) g z) from
          ite_eq_left hg, ite_eq_left hg]
        exact conjTranspose_frShift_mul_frShift _ _ _
      · rw [show Φf (C.rep j (C.gate j m)) g z = 0 from ite_eq_right hg, ite_eq_right hg,
          Matrix.mul_zero]
  · obtain ⟨d, g, z⟩ := q
    change IsBlockLocal (if d = C.rep j (C.gate j m) then frK (nK d g z) (Φf d g z) else 0) T
    split_ifs
    · refine isBlockLocal_frK ?_ ?_
      · rcases z with ⟨k, pk⟩ | k
        · change IsBlockLocal ((kbr (H.mrep j d g) k).elim 0 fun x => Kx (H.mrep j d g) x pk *
            (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) * K (H.mrep j d g) k)) T
          cases kbr (H.mrep j d g) k with
          | none => exact CMCircuit.isBlockLocal_zero _
          | some x =>
            exact (H.isBlockLocal_dPath r e₀ _ hkl _ pk).mul
              ((isBlockLocal_kronecker (Matrix.isSupportedOn_one _) hFol).mul ((hK _).2.1 k))
        · change IsBlockLocal ((kbr (H.mrep j d g) k).elim (K (H.mrep j d g) k) fun _ =>
            ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ (1 - Fo)) * K (H.mrep j d g) k) T
          cases kbr (H.mrep j d g) k with
          | none => exact (hK _).2.1 k
          | some x =>
            exact (isBlockLocal_kronecker (Matrix.isSupportedOn_one _)
              ((Matrix.isSupportedOn_one _).sub hFol)).mul ((hK _).2.1 k)
      · change Matrix.IsSupportedOn (if ∀ b ∉ T, g b = default then frShift T g (φ d g z) else 0) T
        split_ifs
        · exact isSupportedOn_frShift _ _ _
        · exact Matrix.IsSupportedOn.zero _
    · exact CMCircuit.isBlockLocal_zero _
  · set d₀ := C.rep j (C.gate j m) with hd₀
    rw [Finset.sum_filter, Fintype.sum_sigma,
      Finset.sum_eq_single d₀ (fun d _ hd => by simp [hd]) (by simp)]
    simp only [↓reduceIte]
    rw [Fintype.sum_sigma]
    symm
    rw [Finset.sum_filter]
    change ∑ a : M × (B → Fr) × r.toViewRealization.PIdx (rectList H.e Λ Bd j),
      (if C.upd j m (H.rectLab r Bd j a) = m' then
        H.rectOp r e₀ Bd j m a * σ * (H.rectOp r e₀ Bd j m a)ᴴ else 0) = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single d₀ ?_ (by simp), Fintype.sum_prod_type]
    swap
    · intro d _ hd
      refine Finset.sum_eq_zero fun q _ => ?_
      have hr : H.rectOp r e₀ Bd j m (d, q) = 0 := ite_eq_right fun h => hd h.1
      simp [hr]
    symm
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : ∀ b ∉ T, g b = default
    · have hΦg : ∀ z, Φf d₀ g z = frShift T g (φ d₀ g z) := fun z => ite_eq_left hg
      simp only [hΦg]
      rw [← Finset.sum_filter]
      refine (sum_followK_frK_agree hPin hFoo (hK (H.mrep j d₀ g)).2.2.1
        (kbr (H.mrep j d₀ g)) (hK (H.mrep j d₀ g)).2.2.2.1 (Kx (H.mrep j d₀ g))
        (fun x pk => frShift T g (frOn T (H.fr (r.toViewRealization.pNxt (keptList H.e Λ Bd j)
          (C'.runMem (gadList H.e j) (H.mrep j d₀ g) x) pk))))
        (fun z => frShift T g (φ d₀ g z)) (fun k pk x hk => ?_) (hK (H.mrep j d₀ g)).2.2.2.2.2
        hσ hH (outc (H.mrep j d₀ g)) (fun o => C.upd j m o = m')
        (fun x => C.upd j m (H.dlabF j (H.fr (H.mrep j d₀ g)) x) = m') fun k x hk => ?_).trans
        (Eq.trans ?_ ((H.sum_rect_ite r hj (H.mrep j d₀ g)
          (fun m₁ o => C.upd j m (H.dlabF j (H.fr m₁) o) = m')
          (fun m₁ X => frK (H.dconjF e₀ (frOn T (H.fr m₁)) (frOn T (H.fr (H.mrep j d₀ g))) X)
              (frShift T g (frOn T (H.fr m₁))) * σ *
            (frK (H.dconjF e₀ (frOn T (H.fr m₁)) (frOn T (H.fr (H.mrep j d₀ g))) X)
              (frShift T g (frOn T (H.fr m₁))))ᴴ)).symm.trans ?_))
      · change frShift T g ((kbr (H.mrep j d₀ g) k).elim g _) = _
        rw [hk]
        rfl
      · rw [(hK (H.mrep j d₀ g)).2.2.2.2.1 k x hk m (hgd m g).symm]
      · refine Finset.sum_congr rfl fun pg _ => Finset.sum_congr rfl fun pk _ => ?_
        have key : Kx (H.mrep j d₀ g) (r.toViewRealization.pOut (gadList H.e j)
              (H.mrep j d₀ g) pg) pk *
            H.dPath r.toViewRealization e₀ (gadList H.e j) (H.mrep j d₀ g) pg =
            H.dconjF e₀ (frOn T (H.fr (r.toViewRealization.pNxt (keptList H.e Λ Bd j)
                (r.toViewRealization.pNxt (gadList H.e j) (H.mrep j d₀ g) pg) pk)))
              (frOn T (H.fr (H.mrep j d₀ g)))
              (r.toViewRealization.pOp (keptList H.e Λ Bd j)
                (r.toViewRealization.pNxt (gadList H.e j) (H.mrep j d₀ g) pg) pk *
                r.toViewRealization.pOp (gadList H.e j) (H.mrep j d₀ g) pg) := by
          rw [← H.dconjF_mul e₀ _ (frOn T (H.fr (r.toViewRealization.pNxt (gadList H.e j)
            (H.mrep j d₀ g) pg))), ← H.dPath_eq_frOn r e₀ _ hkl, ← H.dPath_eq_frOn r e₀ _ hgl]
          rfl
        rw [key]
        rfl
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [show H.rectOp r e₀ Bd j m (d₀, g, p) = _ from ite_eq_left ⟨rfl, hg⟩]
        rfl
    · rw [Finset.sum_eq_zero fun z _ => ?_, Finset.sum_eq_zero fun p _ => ?_]
      · have hr : H.rectOp r e₀ Bd j m (d₀, g, p) = 0 := ite_eq_right fun h => hg h.2
        simp [hr]
      · have hz : Φf d₀ g z = 0 := ite_eq_right hg
        simp [hz, frK_zero_right]

open scoped Classical in
omit [Fintype Out] in
/-- **Theorem 14.1 for a rectangle of a level compiled from gadgets, on any set of filtered
blocks, in the frames of the level** (Gottesman, Theorem 14.1 with the frames of Section
12.5.2): the rectangle of a location `j` that Procedure 14.1 leaves good is correct when

* the EC gadgets of the links entering `j` on the blocks of a set `T` of blocks of `j`, none
  of them a fresh block with a raw input, satisfy the ECRP;
* the gadget of `j` acts as an ideal location on the inputs passing the logical filter of the
  fresh blocks of `j` and, on the blocks of `T`, the filters of the numbers of faults of these EC
  gadgets, with outputs passing the filters of the number of faults so far on the blocks of a
  set `S`;
* the EC gadgets of the links leaving `j` act on blocks of `S` and satisfy the ECCP.

For `T` and `S` all the blocks of `j` this is the hypothesis of the book; `S` may leave out the
blocks that no link carries on, as after a measurement, and `T` and `S` blocks about whose state
nothing is claimed, such as the fresh blocks with a raw input (`SegLevel.inBlk`). -/
theorem correctAtF_of {j : Fin (n + 2)} (hj : j ∉ H.bad t F') {T S : Finset B}
    (hT : T ⊆ Λ.blk j) (hraw : ∀ b ∈ T, Λ.Fresh j b → H.frRaw (H.frIn b) = false)
    (hin : ∀ k, Λ.W.cons k = j → Λ.lblk k ∈ T → H.ECMeetsF r e₀ t k)
    (hgad : ∀ m : M', ∑ b ∈ T, H.leadRho F' j b + nFaults F' (gadList H.e j) ≤ t →
      ChanIdealL C Λ j (H.mdec m) (H.inF j)
        ((H.code.envExt (W → Eb) e₀).gFilt T (H.leadRho F' j))
        ((H.code.envExt (W → Eb) e₀).gFilt S
          fun _ => ∑ b ∈ T, H.leadRho F' j b + nFaults F' (gadList H.e j))
        (fun p => H.dPath r.toViewRealization e₀ (gadList H.e j) m p)
        (fun p => r.toViewRealization.pOut (gadList H.e j) m p) (H.dlabF j (H.fr m)))
    (hout : ∀ k x, Λ.W.prod k = j → IsEC H.e x k → Λ.lblk k ∈ S ∧ H.ECMeetsF r e₀ t k) :
    (H.decWitness r e₀ (H.bad t F')).CorrectAt j := by
  have hbud := H.nFaults_exRec_le hj
  have hsub : ∑ b ∈ T, H.leadRho F' j b ≤ ∑ b ∈ Λ.blk j, H.leadRho F' j b :=
    sum_le_sum_of_subset hT
  set Φ := H.code.envExt (W → Eb) e₀
  set r₀ := ∑ b ∈ T, H.leadRho F' j b + nFaults F' (gadList H.e j) with hr₀
  have hSS : Φ.gFilt (S ∩ Λ.blk j) (fun _ => r₀) * Φ.gFilt S (fun _ => r₀) =
      Φ.gFilt S fun _ => r₀ := by
    rw [BlockCode.gFilt, BlockCode.gFilt, piKron_mul]
    congr 1
    funext b
    by_cases hb : b ∈ S <;> by_cases hb' : b ∈ Λ.blk j <;> simp [hb, hb', Φ.filt_mul_self]
  obtain ⟨G, hG⟩ := H.exists_goodLocF r e₀ hj (H.inF_isHermitian j) (Φ.gFilt_isHermitian _ _)
    (Φ.gFilt_isHermitian _ _) (Φ.gFilt_mul_self _ _)
    ((Matrix.isSupportedOn_piKron_ite (S ∩ Λ.blk j) fun _ => Φ.filt r₀).mono inter_subset_right)
    (fun m => (hgad m (by omega)).mono_out hSS)
    fun m p => H.kept_eccp r e₀ (S := S ∩ Λ.blk j)
      (fun k x h1 h2 => ⟨mem_inter.2 ⟨(hout k x h1 h2).1, h1 ▸ Λ.lblk_prod k⟩,
        (hout k x h1 h2).2⟩) (H.bad t F') m _ (by omega) p
  refine ⟨G, fun m => ?_⟩
  rw [hG]
  change frK (H.inF j ⊗ₖ Φ.gFilt T (H.leadRho F' j)) 1 *
      (H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0F r) j.val m =
    (H.decRect r e₀ (H.bad t F')).state (C.inState ⊗ₖ H.env0F r) j.val m
  have hsplit : frK (H.inF j ⊗ₖ Φ.gFilt T (H.leadRho F' j)) (1 : Matrix (B → Fr) (B → Fr) ℂ) =
      frK (H.inF j ⊗ₖ (1 : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ)) 1 *
        frK ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Φ.gFilt T (H.leadRho F' j)) 1 := by
    rw [frK_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rw [hsplit]
  refine (Matrix.mul_assoc _ _ _).trans ?_
  refine (congrArg (fun X => frK (H.inF j ⊗ₖ
    (1 : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ)) (1 : Matrix (B → Fr) (B → Fr) ℂ) * X)
    (H.decRect_state_filt r e₀ hj hT hraw hin m)).trans ?_
  exact H.decRect_state_inF r e₀ _ j m

end SegLevel

/-! ### The trivial frame -/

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

open scoped Classical in
omit [Fintype Out] in
/-- **Theorem 14.1 for a rectangle of a level compiled from gadgets, on any set of filtered
blocks** (Gottesman, Theorem 14.1; `SegLevel.correctAtF_of` with the trivial frame): the
rectangle of a location `j` that Procedure 14.1 leaves good is correct when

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
    (H.decWitness r e₀ (H.bad t F')).CorrectAt j :=
  H.correctAtF_of r e₀ hj hT (fun b _ _ => H.frRaw_frIn_unit b)
    (fun k h1 h2 => (H.ecMeetsF_iff_unit r e₀ t k).2 (hin k h1 h2))
    (fun m hm => by
      simpa only [dPath_unit, dlabF_fr_unit] using
        (hgad m hm).chanIdealL (BlockCode.gFilt_mul_self _ _ _) (H.inF j))
    fun k x h1 h2 => ⟨(hout k x h1 h2).1, (H.ecMeetsF_iff_unit r e₀ t k).2 (hout k x h1 h2).2⟩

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
