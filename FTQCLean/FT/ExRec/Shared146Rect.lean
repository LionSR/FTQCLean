/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Shared146Base
/-!
# Theorem 14.6 with an environment shared by the gadgets: the good rectangles

Theorem 14.1 for a level compiled from gadgets with environment blocks
(`SegLevel.IsFTEF`): inside a realization that reaches the environment blocks through their
environments only, the decoded state before a location that Procedure 14.1 leaves good passes
the filters of the leading EC gadgets on the blocks outside the environment blocks, and the
rectangle of the location is an ideal location on the inputs passing these filters. The
arguments are those of `FTQCLean.FT.ExRec.Meas146Lead` and `FTQCLean.FT.ExRec.Meas146Rect`
with the filters of the environment blocks left out.

## Main statements

* `HilbertStrip.CMCircuit.DecWitness.mul_state_of_lead_on`: the filter invariant on any set of
  blocks.
* `SegLevel.rectOp_filt_of_link_env`, `SegLevel.decRect_state_filt_env`: the ECRP in the
  rectangle of the producer of a link, and the filters passed by the state before a good
  location.
* `SegLevel.eccp_ecs_env`, `SegLevel.kept_eccp_env`: the kept EC gadgets are the logical
  identity on filtered inputs.
* `SegLevel.exists_goodLoc_env`: a good rectangle none of whose fragile gadget locations is faulty
  is an ideal location on filtered inputs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.7, 10.10–10.18, 14.1, 14.4–14.8, Procedure 14.1,
Theorem 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace CMCircuit

namespace DecWitness

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M] [DecidableEq Out] {C : CMCircuit n (B → Lb) M Out}
  {blk : Fin (n + 2) → Finset B} {out : Out → ℝ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The filter invariant on a set of blocks** (Gottesman, proof of Theorem 14.1, from the ECRP
of the leading EC gadgets): let every block `b` of a set `T` either be acted on by no location
before `j`, the initial state passing its `s b`-filter, or be last acted on before `j` by a
location `j₀` all of whose rectangle's Kraus operators land in the range of its `s b`-filter.
Then the decoded state before `j` passes the filters of all the blocks of `T`. -/
theorem mul_state_of_lead_on (w : DecWitness C blk out) (Q : HilbertMB.BlockCode Y Lb w.S)
    (j : Fin (n + 2)) (T : Finset B) (s : B → ℕ)
    (hlead : ∀ b ∈ T,
      ((∀ j₀ : Fin (n + 2), j₀ < j → b ∉ blk j₀) ∧
        ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ HilbertMB.BlockCode.place1 b (Q.filt (s b))) *
          (C.inState ⊗ₖ w.env0) = C.inState ⊗ₖ w.env0) ∨
      ∃ j₀ : Fin (n + 2), j₀ < j ∧ (∀ j₁ : Fin (n + 2), j₀ < j₁ → j₁ < j → b ∉ blk j₁) ∧
        ∀ m p, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ HilbertMB.BlockCode.place1 b (Q.filt (s b))) *
          w.R.op j₀ m p = w.R.op j₀ m p)
    (m : M) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt T s) *
        w.R.state (C.inState ⊗ₖ w.env0) j.val m = w.R.state (C.inState ⊗ₖ w.env0) j.val m := by
  refine HilbertMB.MemTower.gFilt_mul_eq Q T s _ fun b hb => ?_
  set P := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ HilbertMB.BlockCode.place1 b (Q.filt (s b))
  have hPl : HilbertMB.IsBlockLocal P {b} := HilbertMB.isBlockLocal_kronecker
    (Matrix.isSupportedOn_one _) (HilbertMB.BlockCode.isSupportedOn_place1 b _)
  have hcomm : ∀ t, (∀ ht : t < n + 2, b ∉ blk ⟨t, ht⟩) → ∀ (h : t < n + 2) m p,
      P * w.R.op ⟨t, h⟩ m p = w.R.op ⟨t, h⟩ m p * P := fun t ht h m p =>
    HilbertMB.MemTower.QSpec.commute_of_isBlockLocal hPl (w.R.loc_local ⟨t, h⟩ m p)
      (disjoint_singleton_left.2 (ht h))
  rcases hlead b hb with ⟨hfresh, h0⟩ | ⟨j₀, hj₀, hbet, hran⟩
  · exact w.R.mul_state_eq _ (j₀ := 0) (Nat.zero_le _)
      (fun t _ h2 => hcomm t fun ht => hfresh ⟨t, ht⟩ h2) (Or.inl ⟨rfl, h0⟩) m
  · exact w.R.mul_state_eq _ (j₀ := j₀.val + 1) hj₀
      (fun t h1 h2 => hcomm t fun ht => hbet ⟨t, ht⟩ h1 h2)
      (Or.inr ⟨j₀.val, j₀.isLt, rfl, fun ρ m' => CKFam.mul_step_of_range _ ρ hran m'⟩) m

end DecWitness

end CMCircuit

end HilbertStrip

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
  {En : Finset B} {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
  (r : C'.EnvRealization blk' (H.envSys En) Eb F') (e₀ : W → Eb) {t : ℕ}
  {frag : Fin (n + 2) → Finset Lg}

omit [Fintype Out] [Fintype M] [Fintype M'] [DecidableEq M'] in
/-- **The ECRP in the rectangle of the producer of a link** (Gottesman, Definition 10.17) on a
block outside the environment blocks: if the EC gadget of the link `k` stays with its producer
and has at most `t` faults, every Kraus operator of the decoded rectangle of the producer
outputs states passing, on the block of `k`, the filter of the number of faults of this EC
gadget. -/
theorem rectOp_filt_of_link_env (hft : H.IsFTEF t frag En) (Bd : Finset (Fin (n + 2))) (k : Lk)
    (hkE : Λ.lblk k ∉ En) (hk : Λ.W.cons k ∉ Bd) (hs : nFaults F' (ecList H.e k) ≤ t) (d : M)
    (q : M × r.toViewRealization.PIdx (rectList H.e Λ Bd (Λ.W.prod k))) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
        ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k)))) *
      H.rectOp r.toViewLocalRealization e₀ Bd (Λ.W.prod k) d q =
        H.rectOp r.toViewLocalRealization e₀ Bd (Λ.W.prod k) d q := by
  unfold rectOp
  split_ifs
  swap
  · exact Matrix.mul_zero _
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
  have key : ∀ l : List (Fin (n' + 2)), l = movedList H.e Λ Bd (Λ.W.prod k) ++
      gadList H.e (Λ.W.prod k) ++ K₁ ++ ecList H.e k ++ K₂ → ∀ m p,
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
          ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k)))) *
        dconj H.code H.eb e₀ (r.toViewRealization.pOp l m p) =
      dconj H.code H.eb e₀ (r.toViewRealization.pOp l m p) := by
    rintro l rfl m p
    obtain ⟨m₂, p₁, p₂, h₁⟩ := r.toViewRealization.exists_pOp_append _ _ m p
    obtain ⟨m₁, p₃, p₄, h₂⟩ := r.toViewRealization.exists_pOp_append _ _ m p₁
    rw [h₁, h₂, dconj_mul, dconj_mul, ← Matrix.mul_assoc,
      H.commute_dconj_pOp r.toViewLocalRealization e₀ _ K₂ hoff, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (dconj _ _ _ _), (hft.ec r e₀ k hkE m₁ p₄).1 hs]
  exact key _ (by rw [rectList, hkept']; simp only [List.append_assoc]) _ _

omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
/-- **The decoded state before a good location passes the filters of its leading EC gadgets**
on the blocks outside the environment blocks (Gottesman, Definitions 10.7, 10.17, in the proof
of Theorem 14.1). -/
theorem decRect_state_filt_env (hft : H.IsFTEF t frag En) {j : Fin (n + 2)} (hj : j ∉ H.bad t F')
    (d : M) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j \ En) (H.leadRho F' j)) *
      (H.decRect r.toViewLocalRealization e₀ (H.bad t F')).state
        (C.inState ⊗ₖ H.env0 r.toViewLocalRealization) j.val d =
      (H.decRect r.toViewLocalRealization e₀ (H.bad t F')).state
        (C.inState ⊗ₖ H.env0 r.toViewLocalRealization) j.val d := by
  let w : CMCircuit.DecWitness C Λ.blk fun o => ∑ m, ∑ x with C.read m x = o, ∑ s,
      ((H.decRect r.toViewLocalRealization e₀ (H.bad t F')).state
        (C.inState ⊗ₖ H.env0 r.toViewLocalRealization) (n + 2) m (x, s) (x, s)).re :=
    { S := Rb × (W → Eb)
      R := H.decRect r.toViewLocalRealization e₀ (H.bad t F')
      env0 := H.env0 r.toViewLocalRealization
      env0_psd := H.env0_psd r.toViewLocalRealization
      env0_trace := H.env0_trace r.toViewLocalRealization
      out_eq := fun _ => rfl }
  refine w.mul_state_of_lead_on (H.code.envExt (W → Eb) e₀) j (Λ.blk j \ En) (H.leadRho F' j)
    (fun b hb => ?_) d
  obtain ⟨hbj, hbE⟩ := mem_sdiff.1 hb
  have hsum := H.nFaults_exRec_le hj
  have hle : H.leadRho F' j b ≤ t :=
    (single_le_sum (fun _ _ => Nat.zero_le _) hbj).trans (by omega)
  rcases H.fed j b hbj with ⟨k, hk, rfl⟩ | hfr
  · subst hk
    have hρ : H.leadRho F' (Λ.W.cons k) (Λ.lblk k) = nFaults F' (ecList H.e k) := by
      rw [leadRho, Finset.sum_eq_single_of_mem k (mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩)]
      intro k' hk' hne
      obtain ⟨h1, h2⟩ := (mem_filter.mp hk').2
      exact absurd h2 (Λ.lblk_ne_of_live (Λ.live_of_cons_eq h1) (Λ.live_of_cons_eq rfl) hne)
    refine Or.inr ⟨Λ.W.prod k, Λ.prod_lt_cons k, fun j₁ h1 h2 => Λ.lblk_between k j₁ h1 h2,
      fun m p => ?_⟩
    rw [hρ]
    exact H.rectOp_filt_of_link_env r e₀ hft (H.bad t F') k hbE hj (hρ ▸ hle) m p
  · refine Or.inl ⟨fun j₀ h => hfr j₀ h, ?_⟩
    have hρ : H.leadRho F' j b = 0 := by
      refine sum_eq_zero fun k hk => absurd hfr ?_
      obtain ⟨h1, rfl⟩ := (mem_filter.mp hk).2
      exact Λ.not_fresh_lblk h1
    rw [hρ, ← mul_kronecker_mul, Matrix.one_mul,
      H.place1_filt_mul_env0 r.toViewLocalRealization e₀ b]

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **The EC gadgets of a set of links leaving `j`, on blocks outside the environment blocks,
are the logical identity on filtered inputs** (Gottesman, Definition 10.18): with `r₀` errors
in each block of a set `S` containing the blocks of these links and `r₀` plus their faults at
most `t`, every Kraus operator of their paths acts on the syndrome registers only. -/
theorem eccp_ecs_env (hft : H.IsFTEF t frag En) (j : Fin (n + 2)) (S : Finset B) (Ks : Finset Lk)
    (hKs : ∀ k ∈ Ks, Λ.W.prod k = j) (hS : ∀ k ∈ Ks, Λ.lblk k ∈ S)
    (hE : ∀ k ∈ Ks, Λ.lblk k ∉ En) (l : List (Fin (n' + 2)))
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
    (fun k hk => hS k (Finset.mem_of_mem_erase hk))
    (fun k hk => hE k (Finset.mem_of_mem_erase hk)) l' hl' m (by omega) p'
  obtain ⟨A₀, hA₀⟩ :=
    (hft.ec r e₀ k₀ (hE k₀ hk₀) (r.toViewRealization.pNxt l' m p') p₀).2 r₀ (by omega)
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
      (r.toViewLocalRealization.isBlockLocal_pOp l' (fun x hx q hq => ?_) m p')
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
blocks that go on** outside the environment blocks (Gottesman, Definition 10.18). -/
theorem kept_eccp_env (hft : H.IsFTEF t frag En) (hlay : H.IsEnvLayout En)
    (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (m : M') (r₀ : ℕ)
    (hr : r₀ + nFaults F' (keptList H.e Λ Bd j) ≤ t)
    (p : r.toViewRealization.PIdx (keptList H.e Λ Bd j)) :
    ∃ A : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj H.code H.eb e₀ (r.toViewRealization.pOp (keptList H.e Λ Bd j) m p) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
            (H.code.envExt (W → Eb) e₀).gFilt (Λ.outBlk j \ En) fun _ => r₀) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A := by
  refine H.eccp_ecs_env r e₀ hft j (Λ.outBlk j \ En)
    (univ.filter fun k => Λ.W.prod k = j ∧ Λ.W.cons k ∉ Bd ∧ Λ.lblk k ∉ En)
    (fun k hk => (mem_filter.1 hk).2.1)
    (fun k hk => mem_sdiff.2
      ⟨Λ.mem_outBlk.2 ⟨k, (mem_filter.1 hk).2.1, rfl⟩, (mem_filter.1 hk).2.2.2⟩)
    (fun k hk => (mem_filter.1 hk).2.2.2) _ ?_ m r₀ hr p
  refine List.filter_congr fun x _ => decide_eq_decide.2 ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, h1, h2, h3⟩ => ⟨k, ⟨h2, h3, hlay.no_ec x k h1⟩, h1⟩,
    fun ⟨k, ⟨h2, h3, _⟩, h1⟩ => ⟨k, h1, h2, h3⟩⟩

omit [Fintype Out] [Fintype M'] [DecidableEq M'] in
/-- **A good rectangle is an ideal location on the inputs passing the filters of its leading EC
gadgets** on the blocks outside the environment blocks (Gottesman, Definitions 14.5–14.8 with
the properties of Definitions 10.10–10.18): for a location that Procedure 14.1 leaves good and
none of whose fragile gadget locations is faulty, inside a realization that reaches the environment
blocks through their environments only. -/
theorem exists_goodLoc_env (hft : H.IsFTEF t frag En) (hlay : H.IsEnvLayout En)
    {j : Fin (n + 2)} (hj : j ∉ H.bad t F')
    (hfr : ∀ a ∈ frag j, ∀ x ∈ F', H.e x ≠ DagExRec.Site.gad (Lg := fun _ => Lg) j a) :
    ∃ G : CMCircuit.GoodLoc (H.decRect r.toViewLocalRealization e₀ (H.bad t F')) j,
      G.Pf = (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        (H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j \ En) (H.leadRho F' j) := by
  classical
  have hbud := H.nFaults_exRec_le hj
  have hsub : ∑ b ∈ Λ.blk j \ En, H.leadRho F' j b ≤ ∑ b ∈ Λ.blk j, H.leadRho F' j b :=
    sum_le_sum_of_subset sdiff_subset
  have hci := fun d : M => hft.gad r e₀ j (H.canon d) (H.leadRho F' j) hfr (by omega)
  choose Ik hIkF hIkD K outc kbr hK using fun d => (hci d).2
  set Φ := H.code.envExt (W → Eb) e₀
  set s := ∑ b ∈ Λ.blk j \ En, H.leadRho F' j b + nFaults F' (gadList H.e j)
  set Fi := Φ.gFilt (Λ.blk j \ En) (H.leadRho F' j)
  set Fo := Φ.gFilt (Λ.outBlk j \ En) fun _ => s
  set Bd := H.bad t F'
  have hFiH : Fi.IsHermitian := Φ.gFilt_isHermitian _ _
  have hFoH : Fo.IsHermitian := Φ.gFilt_isHermitian _ _
  have hFF : Fi * Fi = Fi := Φ.gFilt_mul_self _ _
  have hFoo : Fo * Fo = Fo := Φ.gFilt_mul_self _ _
  have hFl : Matrix.IsSupportedOn (X := fun _ : B => Rb × (W → Eb)) Fi (Λ.blk j) :=
    (Matrix.isSupportedOn_piKron_ite (Λ.blk j \ En) fun b => Φ.filt (H.leadRho F' j b)).mono
      sdiff_subset
  let Kx : ∀ d : M, C'.OPath (gadList H.e j) →
      r.toViewRealization.PIdx (keptList H.e Λ Bd j) →
        Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ :=
    fun d x pk => dconj H.code H.eb e₀ (r.toViewRealization.pOp (keptList H.e Λ Bd j)
      (C'.runMem (gadList H.e j) (H.canon d) x) pk)
  have hKtp : ∀ d x, ∑ pk, (Kx d x pk)ᴴ * Kx d x pk = 1 := fun d x =>
    sum_dconj_conjTranspose_mul H.code H.eb e₀ _
      (r.toViewRealization.sum_pOp_conjTranspose_mul _ _)
  have hA : ∀ d x pk, ∃ A, Kx d x pk * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Fo) =
      (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A := fun d x pk =>
    H.kept_eccp_env r e₀ hft hlay Bd j (C'.runMem (gadList H.e j) (H.canon d) x) s
      (by omega) pk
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
      hFF hFoH hFoo _ _ (hKtp _) (hA _) (hK _).2.2.1 (hK _).2.2.2.1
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
          exact ((H.isBlockLocal_dconj_kept r.toViewLocalRealization e₀ Bd j _ pk).mul
            ((hK d).2.1 k)).mul hQl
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
        rw [H.sum_rect_ite r.toViewLocalRealization hj (H.canon d₀) (fun o => C.upd j m o = m')
          (fun Y => dconj H.code H.eb e₀ Y * σ * (dconj H.code H.eb e₀ Y)ᴴ)]
        refine Finset.sum_congr rfl fun pg _ => Finset.sum_congr rfl fun pk _ => ?_
        simp only [dconj_mul]
        rfl
      · intro d _ hd
        have hd' : d ≠ C.rep j (C.gate j m) := hd
        simp [decRect, rectOp, hd']

end SegLevel

end HilbertMB
