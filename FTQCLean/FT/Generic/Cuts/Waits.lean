/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Cuts.Strip
import FTQCLean.FT.Generic.Scheduling.IdleWaits

/-!
# Wait locations in a circuit with operators at several cuts

Gottesman, Definition 10.1 with Section 15.8.3, for circuits with measurements between the gates:
the statements of `FTQCLean.FT.Generic.Scheduling.Mix` and
`FTQCLean.FT.Generic.Scheduling.IdleWaits` with operators inserted before several locations of the
circuit. On the fault paths without faults at the wait locations the fault runs of the circuit with
wait locations are fault runs of the circuit.

If every system has a location before the location `k`, and `k` has a shape in `Q`, as the wait
locations have, then the first location on every system from the time step `k` on has a shape in
`Q`: the systems that are not in the location `k` have a wait location in this time step.

## Main statements

* `Kit.KSpec.cutsOps_mix_le`, `Kit.KSpec.exists_slice_cuts_mix`: **the fault runs with wait
  locations are fault runs of the circuit.**
* `Kit.KSpec.firstIn_withWaits`: the first locations from a time step on.
* `Kit.KSpec.inStepsCuts_withWaits`: the time steps of the circuit with wait locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1, Section 15.8.3, eqs. (15.59), (15.60).
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip CMCircuit Compile

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

namespace KSpec

/-! ### Wait locations -/

section Mix

variable {Out J : Type} {s : KSpec A Out} {q : J → Σ σ : A.Sh, (Fin (A.ar σ) ↪ s.B) × A.P σ}
  {n' : ℕ} {E : Fin (n' + 2) ≃ J ⊕ Fin (s.n + 2)}

/-- The position `k'` of the circuit with wait locations is that of the position `k` of the
circuit. -/
def SamePos (E : Fin (n' + 2) ≃ J ⊕ Fin (s.n + 2)) (k' k : ℕ) : Prop :=
  ∀ i, (E.symm (.inr i)).val < k' ↔ i.val < k

/-- The locations of the circuit between two positions. -/
theorem filterMap_drop_take (hE : ∀ i j, i < j → E.symm (.inr i) < E.symm (.inr j))
    {p' p k' k : ℕ} (hp : SamePos E p' p) (hk : SamePos E k' k) :
    ((((List.finRange (n' + 2)).map E).take k').drop p').filterMap Sum.getRight? =
      ((List.finRange (s.n + 2)).take k).drop p := by
  rw [← List.map_take, ← List.map_drop]
  refine filterMap_map_eq hE
    ((List.pairwise_lt_finRange _).sublist ((List.drop_sublist _ _).trans (List.take_sublist _ _)))
    ((List.pairwise_lt_finRange _).sublist ((List.drop_sublist _ _).trans (List.take_sublist _ _)))
    fun i => ?_
  rw [mem_drop_take_finRange, mem_drop_take_finRange]
  exact and_congr (not_lt.symm.trans ((not_congr (hp i)).trans not_lt)) (hk i)

/-- The locations of the circuit from a position on. -/
theorem filterMap_drop (hE : ∀ i j, i < j → E.symm (.inr i) < E.symm (.inr j)) {p' p : ℕ}
    (hp : SamePos E p' p) : (((List.finRange (n' + 2)).map E).drop p').filterMap Sum.getRight? =
      (List.finRange (s.n + 2)).drop p := by
  rw [← List.map_drop]
  refine filterMap_map_eq hE ((List.pairwise_lt_finRange _).sublist (List.drop_sublist _ _))
    ((List.pairwise_lt_finRange _).sublist (List.drop_sublist _ _)) fun i => ?_
  rw [mem_drop_finRange, mem_drop_finRange]
  exact not_lt.symm.trans ((not_congr (hp i)).trans not_lt)

variable (hE : ∀ i j, i < j → E.symm (.inr i) < E.symm (.inr j))
  (hq : ∀ j w, (locSp (q j).1 False (q j).2.2 w).map
    (liftA (q j).2.1).toLinearMap ≤ (1 : Submodule ℂ (Matrix (s.B → Lb) (s.B → Lb) ℂ)))

include hE hq in
/-- **The runs with operators at several cuts through the circuit with wait locations** that are not
faulty are runs through the circuit. -/
theorem cutsOps_mix_le {F : J ⊕ Fin (s.n + 2) → Prop} {G : Fin (s.n + 2) → Prop}
    (hF : ∀ j, ¬ F (.inl j)) (hG : ∀ i, F (.inr i) → G i)
    (w : ∀ x, A.Ov ((s.circ.prog.data.before q).sh x))
    {cs' cs : List (ℕ × Matrix (s.B → Lb) (s.B → Lb) ℂ)}
    (hc : List.Forall₂ (fun c' c => SamePos E c'.1 c.1 ∧ c'.2 = c.2) cs' cs) :
    ∀ {p' p : ℕ}, SamePos E p' p → ∀ m : s.M,
      (s.circ.prog.data.before q).cutsOps F w ((List.finRange (n' + 2)).map E) p' cs' m ≤
        s.circ.prog.data.cutsOps G (fun i => w (.inr i)) (List.finRange (s.n + 2)) p cs m := by
  induction hc with
  | nil =>
    intro p' p hp m
    refine (LocData.ops_before_le _ q w hq hF hG _ m).trans_eq ?_
    rw [filterMap_drop hE hp]
    rfl
  | @cons c' c cs' cs h _ ih =>
    intro p' p hp m
    have hm : (s.circ.prog.data.before q).memL w
        ((((List.finRange (n' + 2)).map E).take c'.1).drop p') m =
          s.circ.prog.data.memL (fun i => w (.inr i))
            (((List.finRange (s.n + 2)).take c.1).drop p) m :=
      (LocData.memL_before _ q w _ m).trans
        (congrArg (s.circ.prog.data.memL (fun i => w (.inr i)) · m)
          (filterMap_drop_take hE hp h.1))
    refine le_trans (mul_le_mul' (mul_le_mul' ((ih h.1 _).trans_eq
      (congrArg (s.circ.prog.data.cutsOps G (fun i => w (.inr i)) _ _ cs) hm)) (mul_le_mul'
        (congrArg (fun U => Submodule.span ℂ {U}) h.2).le ?_)) ?_)
      (LocData.cutsOps_cons s.circ.prog.data G (fun i => w (.inr i)) _ p c cs m).ge
    · refine (LocData.jn_before_le _ q hF hG _).trans_eq ?_
      rw [filterMap_drop hE h.1]
    · refine (LocData.ops_before_le _ q w hq hF hG _ m).trans_eq ?_
      rw [filterMap_drop_take hE hp h.1]

variable (hb : ∀ j, ∀ b ∈ univ.map (q j).2.1, ∃ i, E.symm (.inr i) < E.symm (.inl j) ∧
    b ∈ s.circ.prog.blk i) {Φ : Finset (Fin (n' + 2))} (hΦ : ∀ j, E.symm (.inl j) ∉ Φ)

include hE hb hq hΦ in
/-- **The fault runs of the circuit with wait locations and with operators at several cuts** on a
fault path without faults at the wait locations, at every record, are fault runs of the circuit with
the same readout. -/
theorem exists_slice_cuts_mix (o' : (s.mix q E).circ.Rec) :
    ∃ o : s.circ.Rec, (∀ x, (s.mix q E).circ.readR (o', x) = s.circ.readR (o, x)) ∧
      ∀ {cs' cs : List (ℕ × Matrix (s.B → Lb) (s.B → Lb) ℂ)},
        List.Forall₂ (fun c' c => SamePos E c'.1 c.1 ∧ c'.2 = c.2) cs' cs →
        ∀ ξ ∈ (s.mix q E).circ.cutsSpan cs' Φ,
          (fun x : s.circ.Rec × (s.B → Lb) => if x.1 = o then ξ (o', x.2) else 0) ∈
            s.circ.cutsSpan cs (pull E Φ) := by
  classical
  let D' := s.circ.prog.data.before q
  let v₀ := (s.mix q E).circ.visR o'
  let w : ∀ x, A.Ov (D'.sh x) := Equiv.piCongrLeft (fun x => A.Ov (D'.sh x)) E v₀
  have hw : v₀ = fun i => w (E i) :=
    funext fun i => (Equiv.piCongrLeft_apply_apply (fun x => A.Ov (D'.sh x)) E v₀ i).symm
  let v : ∀ i, A.Ov (s.circ.prog.sh i) := fun i => w (.inr i)
  let o : s.circ.Rec := fun i => A.rep _ (v i)
  have ho : s.circ.visR o = v := funext fun i => A.vis_rep _ (v i)
  have hp : ∀ n, (List.finRange n).Pairwise (· < ·) := fun n => List.pairwise_lt_finRange n
  refine ⟨o, fun x => ?_, fun {cs' cs} hc ξ hξ => ?_⟩
  · have h1 : (s.mix q E).circ.prog.data.memL v₀ (List.finRange (n' + 2)) s.circ.m0 =
        s.circ.prog.data.memL v (List.finRange (s.n + 2)) s.circ.m0 := by
      rw [hw]
      refine (D'.memL_comap E w _ _).trans ?_
      rw [LocData.memL_before, filterMap_map_eq hE (hp _) (hp _) fun i => by simp]
    change s.circ.read ((s.mix q E).circ.prog.data.memL v₀ (List.finRange (n' + 2)) s.circ.m0) _ =
      s.circ.read (s.circ.prog.data.memL (s.circ.visR o) _ _) _
    rw [h1, ho]
    rfl
  · rw [ACircuit.mem_cutsSpan]
    intro o₂
    by_cases h2 : o₂ = o
    · subst h2
      simp only [ite_true]
      refine act_mono ?_ le_rfl (hξ o')
      rw [ho]
      change (D'.comap E).cutsOps _ v₀ _ _ _ _ ≤ _
      rw [hw]
      refine (D'.cutsOps_comap E (F := fun x => E.symm x ∈ Φ ∪ (s.mix q E).circ.startSet)
        (fun i => by rw [Equiv.symm_apply_apply]; exact Iff.rfl) w _ _ _ _).trans_le ?_
      refine cutsOps_mix_le hE hq (fun j hj => ?_) (fun i hi => ?_) w hc
        (fun _ => by simp only [Nat.not_lt_zero]) _
      · refine (mem_union.1 hj).elim (hΦ j) fun h => ?_
        obtain ⟨b, h⟩ := (mem_filter.1 h).2
        obtain ⟨i, h, -⟩ := nxt_zero_mix hE hb h
        exact Sum.inl_ne_inr (E.symm.injective h)
      · refine (mem_union.1 hi).elim
          (fun h => mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)) fun h => ?_
        obtain ⟨b, h⟩ := (mem_filter.1 h).2
        obtain ⟨i', h, h'⟩ := nxt_zero_mix hE hb h
        obtain rfl := Sum.inr_injective (E.symm.injective h)
        exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, b, h'⟩)
    · simp only [h2, ite_false]
      exact Submodule.zero_mem _

end Mix

/-! ### The circuit with a wait location on every idle system -/

variable {Out : Type} {s : KSpec A Out} {w : s.B → Σ σ : A.Sh, (Fin (A.ar σ) ↪ s.B) × A.P σ}

/-- **The first locations on the systems from the time step `k` on** have shapes in `Q`, if the
location `k` of the circuit and the wait locations have such shapes and every system in use has a
location before `k`: every system that is not in the location `k` waits in this time step. -/
theorem firstIn_withWaits (hw : ∀ b, univ.map (w b).2.1 = {b}) {Q : A.Sh → Prop}
    (hQ : ∀ b, Q (w b).1) {k : Fin (s.n + 2)} (hk : Q (s.circ.prog.sh k))
    (hb : ∀ i, ∀ b ∈ s.circ.blk i, ∃ j < k, b ∈ s.circ.blk j) :
    (s.withWaits w).circ.FirstIn Q (s.wcut k) := by
  intro b x hx
  obtain ⟨h0, h1, h2⟩ := nxt_eq_some_iff.1 hx
  obtain ⟨y, rfl⟩ := s.word.symm.surjective x
  change Q ((s.circ.prog.data.before fun x : s.Waits => w x.val.2).sh (s.word (s.word.symm y)))
  rw [Equiv.apply_symm_apply]
  cases y with
  | inl j => exact hQ _
  | inr i =>
    have h3 : k ≤ i := not_lt.1 fun h => absurd ((s.word_symm_lt_wcut k i).2 h) (not_lt.2 h0)
    rcases eq_or_lt_of_le h3 with rfl | h3
    · exact hk
    · have h4 := mem_blk_mix_inr.1 h1
      have hcut : ∀ y : s.Waits ⊕ Fin (s.n + 2), s.wstep y = k.val →
          s.wcut k ≤ (s.word.symm y).val := fun y hy =>
        not_lt.1 fun h => absurd ((s.lt_wcut_iff k _).1 h) (by
          rw [Equiv.apply_symm_apply, hy]
          exact lt_irrefl _)
      by_cases h5 : b ∈ s.circ.blk k
      · exact absurd (mem_blk_mix_inr.2 h5)
          (h2 _ (hcut (.inr k) rfl) (s.word_symm_strictMono _ _ h3))
      · refine absurd (mem_blk_mix_inl.2 ?_) (h2 (s.word.symm (.inl ⟨(k, b), h5, hb i b h4⟩))
          (hcut _ rfl) (s.word_symm_lt_iff.2 (wkey_lt h3)))
        rw [hw]
        exact mem_singleton_self _

/-- **The circuit with the wait locations in time steps, with several cuts** between the time
steps. -/
theorem inStepsCuts_withWaits (hw : ∀ b, univ.map (w b).2.1 = {b}) {ks : List ℕ}
    (hks : ks.Pairwise (· ≤ ·)) :
    (s.withWaits w).InStepsCuts (ks.map fun k => s.wcut k) (s.n + 2) := by
  refine ⟨_, ks, (isSched_withWaits hw).1, (isSched_withWaits hw).2, hks, ?_, fun _ => wstep_lt _⟩
  rw [List.forall₂_map_left_iff, List.forall₂_same]
  exact fun k _ => ⟨s.wcut_le k, s.lt_wcut_iff k⟩

end KSpec

end Kit

end HilbertMB
