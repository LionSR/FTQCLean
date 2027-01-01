/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Cuts.Close
import FTQCLean.FT.Generic.Scheduling.Refine

/-!
# Locations that perform other locations, with operators at several cuts

Gottesman, Section 15.2.2, Figure 15.3, with Section 15.8.3. If the locations of a new family
perform those of a circuit, one after the other (`Kit.LocData.Refines`), the fault runs of the new
family with operators between several times are fault runs of the circuit with operators at several
cuts. The decoder is that for one operator (`Kit.LocData.Refines.exists_isSpanDecoder`).

## Main statements

* `Kit.LocData.Refines.cutsOps_le`: the fault runs with operators at several cuts.
* `Kit.LocData.Refines.exists_isSpanDecoder_cuts`: **the decoder.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2, Figure 15.3, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip Compile QHam

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

/-! ### The times of a list of positions -/

section Times

variable {I : Type} [Fintype I] (T : I → ℕ) (h2 : 2 ≤ Fintype.card I)

theorem drop_timeList (c : ℕ) : (timeList T h2 fun _ => True).drop (timeCut T h2 c) =
    timeList T h2 fun x => ¬ T x < c := by
  rw [← map_timeEnum, ← List.map_drop, map_drop_timeEnum]

theorem drop_take_timeList (c c' : ℕ) :
    ((timeList T h2 fun _ => True).take (timeCut T h2 c')).drop (timeCut T h2 c) =
      timeList T h2 fun x => ¬ T x < c ∧ T x < c' := by
  rw [← map_timeEnum, ← List.map_take, ← List.map_drop, timeList, List.filter_map]
  refine congrArg (List.map (timeEnum T h2)) (List.Pairwise.eq_of_mem_iff (r := (· < ·))
    ((List.pairwise_lt_finRange _).sublist
      ((List.drop_sublist _ _).trans (List.take_sublist _ _)))
    ((List.pairwise_lt_finRange _).filter _) fun i => ?_)
  rw [mem_drop_take_finRange, lt_timeCut_iff, ← not_lt, lt_timeCut_iff]
  simp

/-- **The runs of the circuit of a family of locations with times.** -/
theorem KSpec.cutsOps_timed {V M Out : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype M] [DecidableEq M] [Inhabited Lb] (D : LocData A V M I) (m0 : M)
    (read : M → (V → A.Rd) → Out) (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (p : ℕ)
    (cs : List (ℕ × Matrix (V → Lb) (V → Lb) ℂ)) (m : M) :
    (KSpec.timed D T h2 m0 read).circ.prog.data.cutsOps (fun i => F (timeEnum T h2 i))
      (fun i => v (timeEnum T h2 i)) (List.finRange (Fintype.card I - 2 + 2)) p cs m =
        D.cutsOps F v (timeList T h2 fun _ => True) p cs m := by
  rw [← map_timeEnum]
  exact D.cutsOps_comap (timeEnum T h2) (fun _ => Iff.rfl) v _ p cs m

end Times

/-! ### The runs of the locations that perform others -/

namespace LocData.Refines

variable {V V' Mm I : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype I]
  {T : I → ℕ} {h2 : 2 ≤ Fintype.card I} {ι : V ↪ V'} {D' : LocData A V' Mm I} {n : ℕ}
  {D : LocData A V Mm (Fin n)} {key : Fin n → ℕ} {own : I → Option (Fin n)}
  {out : ∀ j, (∀ x, A.Ov (D'.sh x)) → A.Ov (D.sh j)}
  (h : D'.Refines T h2 D key ι own out) (hD : ∀ i j, i < j → key j ≤ key i → D.Indep i j)
  {F : I → Prop} {G : Fin n → Prop} (hG : ∀ x j, own x = some j → F x → G j)
  (v : ∀ x, A.Ov (D'.sh x))

include h hD hG in
/-- **The fault runs with operators on `V` between the times `cs`** are fault runs of the old
locations with the operators at the positions `ks`. -/
theorem cutsOps_le {ks cs : List ℕ} (hk : List.Forall₂ (fun k c => ∀ x j, own x = some j →
      (T x < c ↔ j.val < k)) ks cs) (k₀ c₀ : ℕ)
    (h₀ : ∀ x j, own x = some j → (T x < c₀ ↔ j.val < k₀))
    (Us : List (Matrix (V → Lb) (V → Lb) ℂ)) (m : Mm) :
    D'.cutsOps F v (timeList T h2 fun _ => True) (timeCut T h2 c₀)
        ((cs.map (timeCut T h2)).zip (Us.map (lift ι))) m ≤
      slicesM (splitEmb ι)
        (D.cutsOps G (fun j => out j v) (List.finRange n) k₀ (ks.zip Us) m) := by
  classical
  have hl := List.pairwise_lt_finRange n
  -- the runs of the locations between two times
  have seg : ∀ (l : List (Fin n)) (_ : l.Pairwise (· < ·)) (P : I → Prop) (_ : DecidablePred P)
      (_ : ∀ x j, own x = some j → (P x ↔ j ∈ l)) (m : Mm),
      (D'.memL v (timeList T h2 P) m = D.memL (fun j => out j v) l m ∧
        D'.ops F v (timeList T h2 P) m ≤ slicesM (splitEmb ι)
          (D.ops G (fun j => out j v) l m)) ∧
      D'.jn F (timeList T h2 P) ≤ slicesM (splitEmb ι) (D.jn G l) := by
    intro l hl P _ hP m
    let p : Fin n ⊕ I → Prop := Sum.elim (· ∈ l) P
    have hpT : ∀ x, p (blockOf own x) ↔ P x := fun x => by
      cases hx : own x with
      | none => rw [blockOf_eq_inr.2 ⟨hx, rfl⟩]; exact Iff.rfl
      | some j => rw [blockOf_eq_inl.2 hx]; exact (hP x j hx).symm
    have e : timeList T h2 P = timeList T h2 fun x => p (blockOf own x) := by
      unfold timeList
      simp only [hpT]
    have hp : ∀ j, j ∈ l ↔ p (.inl j) := fun _ => Iff.rfl
    rw [e]
    refine ⟨⟨h.memL_eq hD p hl hp v m, h.ops_le hD p hl hp hG v m⟩, Submodule.span_le.2 ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    refine piKron_mem_slicesM ι (Submodule.subset_span ⟨_, fun b hb => ?_, rfl⟩)
    obtain ⟨y, hy, hFy⟩ := hf (ι b) hb
    obtain ⟨j, hj, hj'⟩ := h.nxt_eq hD p hl hp hy
    exact ⟨j, hj', hG y j hj hFy⟩
  have last : ∀ k c : ℕ, (∀ x j, own x = some j → (T x < c ↔ j.val < k)) → ∀ x j,
      own x = some j → (¬ T x < c ↔ j ∈ (List.finRange n).drop k) := fun k c h x j hx => by
    rw [mem_drop_finRange, h x j hx, not_lt]
  induction hk generalizing k₀ c₀ Us m with
  | nil =>
    rw [List.map_nil, List.zip_nil_left, List.zip_nil_left, cutsOps_nil, cutsOps_nil,
      drop_timeList]
    exact (seg _ (hl.sublist (List.drop_sublist _ _)) _ inferInstance (last k₀ c₀ h₀) m).1.2
  | @cons k c ks cs hkc _ ih =>
    cases Us with
    | nil =>
      rw [List.map_nil, List.zip_nil_right, List.zip_nil_right, cutsOps_nil, cutsOps_nil,
        drop_timeList]
      exact (seg _ (hl.sublist (List.drop_sublist _ _)) _ inferInstance (last k₀ c₀ h₀) m).1.2
    | cons U Us =>
      have h1 := seg _ (hl.sublist ((List.drop_sublist k₀ _).trans (List.take_sublist k _)))
        (fun x => ¬ T x < c₀ ∧ T x < c) inferInstance (fun x j hx => by
          rw [mem_drop_take_finRange, h₀ x j hx, hkc x j hx, not_lt]) m
      have h2' := (seg _ (hl.sublist (List.drop_sublist k _)) (fun x => ¬ T x < c) inferInstance
        (last k c hkc) m).2
      have h3 : Submodule.span ℂ {lift ι U} ≤ slicesM (splitEmb ι) (Submodule.span ℂ {U}) := by
        refine (Eq.le ?_).trans (map_liftA_le_slicesM ι (Submodule.span ℂ {U}))
        rw [Submodule.map_span, Set.image_singleton]
        rfl
      rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.zip_cons_cons, cutsOps_cons,
        cutsOps_cons, drop_take_timeList, drop_timeList, h1.1.1]
      exact mul_le_slicesM _ (mul_le_slicesM _ (ih k c hkc Us _) (mul_le_slicesM _ h3 h2')) h1.1.2

end LocData.Refines

/-! ### The decoder -/

section Decoder

variable [Inhabited Lb] {Out B' I : Type} [Fintype B'] [DecidableEq B'] [Nonempty B'] [Fintype I]
  {s : KSpec A Out} {D' : LocData A B' s.M I} {T : I → ℕ} {h2 : 2 ≤ Fintype.card I}
  {key : Fin (s.n + 2) → ℕ} {ι : s.B ↪ B'} {own : I → Option (Fin (s.n + 2))}
  {out : ∀ j, (∀ x, A.Ov (D'.sh x)) → A.Ov (s.circ.prog.data.sh j)}

/-- **The decoder from the new circuit to the old one** (Gottesman, Lemma 15.7, eqs. (15.62),
(15.63)), with operators on the old systems between several times. -/
theorem LocData.Refines.exists_isSpanDecoder_cuts
    (h : D'.Refines T h2 s.circ.prog.data key ι own out)
    (hD : ∀ i j, i < j → key j ≤ key i → s.circ.prog.data.Indep i j) {ks cs : List ℕ}
    (hk : List.Forall₂ (fun k c => ∀ x j, own x = some j → (T x < c ↔ j.val < k)) ks cs) :
    ∃ (J : Type) (_ : Fintype J) (Dec : ((s.refined D' T h2 ι).circ.Rec × (B' → Lb) → ℂ) →ₗ[ℂ]
        ((s.circ.Rec × (s.B → Lb)) × J → ℂ)), ∀ Us : List (Matrix (s.B → Lb) (s.B → Lb) ℂ),
      IsSpanDecoder ((s.refined D' T h2 ι).circ.cutsSpan
          ((cs.map (timeCut T h2)).zip (Us.map (lift ι))))
        (s.circ.cutsSpan (ks.zip Us)) (ownBad T h2 own) (s.refined D' T h2 ι).circ.readR
          s.circ.readR J Dec := by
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
  refine ⟨_, inferInstance, Dec, fun Us => hDec fun Φ ξ hξ o z => ?_⟩
  rw [ACircuit.mem_cutsSpan]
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
    have h5 := h.cutsOps_le hD hG (w o) hk 0 0 (fun _ _ _ => by simp) Us s.circ.m0
    rw [timeCut_zero] at h5
    have h9 : ∀ i, i ∈ Φ ∪ (s.refined D' T h2 ι).circ.startSet → timeEnum T h2 i ∈
        (Φ ∪ (s.refined D' T h2 ι).circ.startSet).map (timeEnum T h2).toEmbedding :=
      fun i hi => mem_map_of_mem _ hi
    have h6 := (LocData.cutsOps_mono (D := (s.refined D' T h2 ι).circ.prog.data) h9
      (fun i => w o (timeEnum T h2 i)) _ 0 ((cs.map (timeCut T h2)).zip (Us.map (lift ι)))
        s.circ.m0).trans (KSpec.cutsOps_timed T h2 D' s.circ.m0
          (fun m σ => s.circ.read m (σ ∘ ι))
          (· ∈ (Φ ∪ (s.refined D' T h2 ι).circ.startSet).map (timeEnum T h2).toEmbedding) (w o)
          0 _ s.circ.m0).le
    have h7 := hξ o
    rw [ACircuit.cutsV, hw] at h7
    rw [ACircuit.cutsV, hρ]
    have h8 := act_sliceSub_le (splitEmb ι) (S := D'.cutsOps _ (w o) _ 0
      ((cs.map (timeCut T h2)).zip (Us.map (lift ι))) s.circ.m0) (fun N hN z z' => h5 hN z z') ⊤
    refine (mem_sliceSub _).1 (h8 (act_mono h6 (fun y _ => ?_) h7)) z
    exact (mem_sliceSub _).2 fun _ => trivial
  · simp only [h4, ite_false]
    exact Submodule.zero_mem _

end Decoder

end Kit

end HilbertMB
