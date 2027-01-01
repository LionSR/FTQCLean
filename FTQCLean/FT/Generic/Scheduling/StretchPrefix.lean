/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Scheduling.Stretch
import FTQCLean.FT.Generic.Scheduling.Prefix
import FTQCLean.FT.Generic.CoherentNoise.CutPrefix

/-!
# The runs before an even step of a stretched circuit

Gottesman, Section 15.8.3, with Definition 10.1. The causal argument of Theorem 15.5 compares, at a
cut between two blocks of records, the vectors reached by the fault runs before the cut from an
arbitrary initial state, the first location on every system being faulty
(`Kit.ACircuit.prefV`). For the circuit `s.stretch τ w` with a step of wait locations before every
step (`Kit.KSpec.stretch`), at the even step `2 c` these vectors are reached by the runs of the
locations of `s` in the steps before `c`, in the order of `s`, from an arbitrary initial state:
the locations of one step and the inverted pairs of locations commute, the wait locations without
faults do nothing, a faulty first wait location on a system acts on a system no earlier location
touches, and the operators on the systems whose next location is faulty act on systems that are not
yet in use.

## Main statements

* `Kit.LocData.isSupportedOn_of_mem_ops`: the runs act on the systems of their locations.
* `Kit.LocData.act_ops_before_le`: wait locations without faults, and faulty wait locations first on
  their systems, can be left out.
* `Kit.LocData.act_prefOps_le`: the operators on the systems whose next location is faulty can be
  left out when these systems are not yet in use.
* `Kit.KSpec.prefV_timed`: the runs before a step of the circuit of a family of locations with
  times.
* `Kit.KSpec.prefV_stretch_le`: **the runs before the step `2 c` of the stretched circuit.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.8.3, Theorem 15.5.
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip Compile

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

namespace LocData

variable {V Mm I : Type} [Fintype V] [DecidableEq V] (D : LocData A V Mm I)

/-- **The runs through a list act on the systems of its locations.** -/
theorem isSupportedOn_of_mem_ops (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) {S : Finset V} :
    ∀ (l : List I), (∀ i ∈ l, univ.map (D.pos i) ⊆ S) → ∀ m, ∀ N ∈ D.ops F v l m,
      Matrix.IsSupportedOn (X := fun _ : V => Lb) N S
  | [], _, _, N, hN => by
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hN
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.isSupportedOn_one S).smul c
  | i :: l, h, m, N, hN => by
    rw [ops_cons] at hN
    refine Submodule.mul_induction_on hN (fun N₂ hN₂ N₁ hN₁ => ?_)
      fun _ _ h₁ h₂ => h₁.add h₂
    obtain ⟨N₀, -, rfl⟩ := hN₁
    exact (isSupportedOn_of_mem_ops F v l (fun j hj => h j (List.mem_cons_of_mem _ hj)) _ N₂
      hN₂).mul ((isSupportedOn_lift (D.pos i) N₀).mono (h i List.mem_cons_self))

/-- An operator on systems that no location of a list touches commutes with its runs. -/
theorem commute_of_mem_ops (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) {T : Finset V}
    {l : List I} (hl : ∀ i ∈ l, Disjoint (univ.map (D.pos i)) T) {m : Mm}
    {M : Matrix (V → Lb) (V → Lb) ℂ} (hM : M ∈ D.ops F v l m)
    {N : Matrix (V → Lb) (V → Lb) ℂ} (hN : Matrix.IsSupportedOn (X := fun _ : V => Lb) N T) :
    N * M = M * N :=
  hN.commute_of_disjoint (D.isSupportedOn_of_mem_ops F v l
    (fun i hi => subset_compl_iff_disjoint_right.2 (hl i hi)) m M hM) disjoint_compl_right

/-- **Operators on systems that no location of a list touches** can be applied before the runs,
and so be absorbed into an arbitrary initial state. -/
theorem act_le_of_isSupportedOn (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) {T : Finset V}
    {l : List I} (hl : ∀ i ∈ l, Disjoint (univ.map (D.pos i)) T) (m : Mm)
    {S : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ)}
    (hS : ∀ N ∈ S, Matrix.IsSupportedOn (X := fun _ : V => Lb) N T) :
    act S (act (D.ops F v l m) ⊤) ≤ act (D.ops F v l m) ⊤ := by
  refine act_le.2 fun N hN y hy => ?_
  have h : act (D.ops F v l m) ⊤ ≤ (act (D.ops F v l m) ⊤).comap N.mulVecLin :=
    act_le.2 fun M hM x _ => by
      change N *ᵥ (M *ᵥ x) ∈ act (D.ops F v l m) ⊤
      rw [mulVec_mulVec, D.commute_of_mem_ops F v hl hM (hS N hN), ← mulVec_mulVec]
      exact mem_act hM Submodule.mem_top
  exact h hy

/-! ### Wait locations -/

section Before

variable {J : Type} (q : J → Σ σ : A.Sh, (Fin (A.ar σ) ↪ V) × A.P σ)

/-- **Wait locations without faults, and faulty wait locations first on their systems, can be left
out** of the runs from an arbitrary initial state, if the wait locations without faults are
multiples of the identity. -/
theorem act_ops_before_le (F : J ⊕ I → Prop) (v : ∀ x, A.Ov ((D.before q).sh x))
    (h1 : ∀ j w, ¬ F (.inl j) →
      (locSp (q j).1 False (q j).2.2 w).map (liftA (q j).2.1).toLinearMap ≤ 1)
    (m : Mm) : ∀ l : List (J ⊕ I),
      (∀ l₁ j l₂, l = l₁ ++ .inl j :: l₂ → F (.inl j) → ∀ y ∈ l₁,
        Disjoint (univ.map ((D.before q).pos y)) (univ.map (q j).2.1)) →
      act ((D.before q).ops F v l m) ⊤ ≤
        act (D.ops (fun i => F (.inr i)) (fun i => v (.inr i)) (l.filterMap Sum.getRight?) m)
          ⊤ := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun _ => le_rfl
  | append_singleton l x ih =>
    intro hl
    have ih' := ih fun l₁ j l₂ h => hl l₁ j (l₂ ++ [x]) (by rw [h, List.append_assoc]; rfl)
    rw [LocData.ops_append, ← act_act]
    rcases x with j | i
    · rw [List.filterMap_append]
      simp only [List.filterMap_cons, Sum.getRight?_inl, List.filterMap_nil, List.append_nil]
      rw [LocData.ops_cons, LocData.ops_nil, one_mul]
      refine le_trans ?_ ih'
      by_cases hF : F (.inl j)
      · refine (D.before q).act_le_of_isSupportedOn F v (T := univ.map (q j).2.1)
          (fun y hy => hl l j [] rfl hF y hy) m fun N hN => ?_
        exact (mem_locSp_map_iff_of_fault (q j).2.1 hF _ _ N).1 hN
      · exact (act_mono ((Submodule.map_mono (locSp_mono hF _ _)).trans (h1 j _ hF))
          le_rfl).trans (act_one _).le
    · rw [List.filterMap_append]
      simp only [List.filterMap_cons, Sum.getRight?_inr, List.filterMap_nil]
      rw [LocData.ops_append D (fun i => F (.inr i)) (fun i => v (.inr i)), ← act_act,
        D.memL_before q v]
      exact act_mono le_rfl ih'

end Before

/-! ### The operators on the systems whose next location is faulty -/

/-- **The operators on the systems whose next location is faulty can be left out** of the runs from
an arbitrary initial state, if these systems are not touched before. -/
theorem act_prefOps_le (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) {l₁ l₂ : List I} (m : Mm)
    (h : ∀ b, D.Hits F l₂ b → ∀ i ∈ l₁, b ∉ univ.map (D.pos i)) :
    act (D.prefOps F v l₁ l₂ m) ⊤ ≤ act (D.ops F v l₁ m) ⊤ := by
  classical
  let T : Finset V := univ.filter fun b => D.Hits F l₂ b
  rw [prefOps, ← act_act]
  refine D.act_le_of_isSupportedOn F v (T := T) (fun i hi => disjoint_left.2 fun b hb hbT =>
    h b (mem_filter.1 hbT).2 i hi hb) m fun N hN => ?_
  unfold LocData.jn at hN
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨f, hf, rfl⟩ := hN
    have e : piKron f = piKron fun b => if b ∈ T then f b else 1 := by
      congr 1
      funext b
      split_ifs with hb
      · rfl
      · by_contra hne
        exact hb (mem_filter.2 ⟨mem_univ _, hf b hne⟩)
    rw [e]
    exact Matrix.isSupportedOn_piKron_ite T f
  | zero => exact Matrix.IsSupportedOn.zero T
  | add N N' _ _ h h' => exact h.add h'
  | smul c N _ h => exact h.smul c

end LocData

/-! ### The locations of a stretched circuit in the order of `s` -/

namespace KSpec

section Timed

variable [Inhabited Lb] {Out B M I : Type} [Fintype B] [DecidableEq B] [Nonempty B] [Fintype M]
  [DecidableEq M] [Fintype I] {D : LocData A B M I} {T : I → ℕ} {h2 : 2 ≤ Fintype.card I} {m0 : M}
  {read : M → (B → A.Rd) → Out}

/-- **The runs before the time `c` of the circuit of a family of locations with times**, from an
arbitrary initial state, are the runs through the locations before `c`, in the order of the
times, with a fault before the first location after `c` on a system. -/
theorem prefV_timed {Φ : Finset (Fin ((timed D T h2 m0 read).n + 2))} {F : I → Prop}
    (hF : ∀ i, i ∈ Φ ∪ (timed D T h2 m0 read).circ.startSet ↔ F (timeEnum T h2 i))
    (v : ∀ i, A.Ov (D.sh i)) (c : ℕ) :
    (timed D T h2 m0 read).circ.prefV (timeCut T h2 c) Φ (fun i => v (timeEnum T h2 i)) =
      act (D.prefOps F v (timeList T h2 fun x => T x < c) (timeList T h2 fun x => ¬ T x < c)
        m0) ⊤ := by
  unfold ACircuit.prefV
  rw [← map_take_timeEnum, ← map_drop_timeEnum]
  exact congrArg (act · ⊤) (D.prefOps_comap (timeEnum T h2) hF v _ _ m0)

end Timed


variable {Out : Type} {s : KSpec A Out} {τ : Fin (s.n + 2) → ℕ}
  {w : s.B → Σ σ : A.Sh, (Fin (A.ar σ) ↪ s.B) × A.P σ}

variable (s) in
/-- The position of a location of the stretched circuit in the order of `s`: a location of `s` after
its wait locations. -/
def bkey : s.SWait ⊕ Fin (s.n + 2) → ℕ :=
  Sum.elim (fun x => 2 * x.1.val) fun j => 2 * j.val + 1

variable (s) in
/-- The wait locations of a location of `s`, and then the location. -/
noncomputable def sgroup (j : Fin (s.n + 2)) : List (s.SWait ⊕ Fin (s.n + 2)) :=
  (univ : Finset (s.circ.blk j)).toList.map (fun b => .inl ⟨j, b⟩) ++ [.inr j]

variable (s τ) in
/-- **The locations of the steps before `c`, in the order of `s`**, each after its wait
locations. -/
noncomputable def beforeList (c : ℕ) : List (s.SWait ⊕ Fin (s.n + 2)) :=
  ((List.finRange (s.n + 2)).filter fun j => τ j < c).flatMap s.sgroup

theorem mem_sgroup {j : Fin (s.n + 2)} {x : s.SWait ⊕ Fin (s.n + 2)} :
    x ∈ s.sgroup j ↔ sloc x = j := by
  rcases x with ⟨j', b⟩ | j'
  · simp only [sgroup, List.mem_append, List.mem_map, mem_toList, mem_univ, true_and,
      List.mem_singleton, reduceCtorEq, or_false]
    constructor
    · rintro ⟨b', h⟩
      exact (Sigma.mk.inj_iff.1 (Sum.inl_injective h)).1.symm
    · rintro rfl
      exact ⟨b, rfl⟩
  · simp [sgroup, sloc, eq_comm]

theorem nodup_sgroup (j : Fin (s.n + 2)) : (s.sgroup j).Nodup := by
  refine List.nodup_append.2 ⟨(nodup_toList _).map fun b b' h => ?_, List.nodup_singleton _,
    fun x hx y hy => ?_⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl_injective h)).2
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_singleton.1 hy]
    exact Sum.inl_ne_inr

theorem stretchTime_lt_iff {x : s.SWait ⊕ Fin (s.n + 2)} {c : ℕ} :
    s.stretchTime τ x < 2 * c ↔ τ (sloc x) < c := by
  rcases x with x | j
  · change 2 * τ x.1 < 2 * c ↔ τ x.1 < c
    omega
  · change 2 * τ j + 1 < 2 * c ↔ τ j < c
    omega

theorem mem_beforeList {c : ℕ} {x : s.SWait ⊕ Fin (s.n + 2)} :
    x ∈ s.beforeList τ c ↔ τ (sloc x) < c := by
  simp only [beforeList, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, mem_sgroup]
  exact ⟨fun ⟨j, hj, hx⟩ => hx ▸ hj, fun h => ⟨_, h, rfl⟩⟩

theorem nodup_beforeList (c : ℕ) : (s.beforeList τ c).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun j _ => nodup_sgroup j, ?_⟩
  refine ((List.nodup_finRange _).filter _).imp fun {j j'} hne => ?_
  exact List.disjoint_left.2 fun _ hx hx' => hne ((mem_sgroup.1 hx).symm.trans (mem_sgroup.1 hx'))

theorem bkey_bounds (x : s.SWait ⊕ Fin (s.n + 2)) :
    2 * (sloc x).val ≤ s.bkey x ∧ s.bkey x ≤ 2 * (sloc x).val + 1 := by
  rcases x with x | x
  · exact ⟨le_rfl, Nat.le_succ _⟩
  · exact ⟨Nat.le_succ _, le_rfl⟩

theorem pairwise_beforeList (c : ℕ) :
    (s.beforeList τ c).Pairwise fun x y => x ≠ y ∧ s.bkey x ≤ s.bkey y := by
  refine List.Pairwise.and (nodup_beforeList c) ?_
  refine List.pairwise_flatMap.2 ⟨fun j _ => ?_, ?_⟩
  · refine List.pairwise_append.2 ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · refine List.pairwise_map.2 (List.Pairwise.imp (R := fun _ _ => True) (fun _ => le_rfl) ?_)
      exact List.pairwise_of_forall fun _ _ => trivial
    · intro x hx y hy
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_singleton.1 hy]
      exact Nat.le_succ _
  · refine ((List.pairwise_lt_finRange _).sublist List.filter_sublist).imp fun {j j'} h => ?_
    intro x hx y hy
    have h1 := (bkey_bounds x).2
    have h2 := (bkey_bounds y).1
    rw [mem_sgroup.1 hx] at h1
    rw [mem_sgroup.1 hy] at h2
    have h5 : j.val < j'.val := h
    omega

theorem filterMap_beforeList (c : ℕ) : (s.beforeList τ c).filterMap Sum.getRight? =
    (List.finRange (s.n + 2)).filter fun j => τ j < c := by
  unfold beforeList
  generalize (List.finRange (s.n + 2)).filter (fun j => τ j < c) = L
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih, sgroup, List.filterMap_append,
      List.filterMap_map]
    simp

/-- **The inverted pairs of locations are independent**: a location after another one in time but
before it in the order of `s`. -/
theorem indep_of_inverted (hτ : s.circ.prog.IsSched id τ) (hw : ∀ b, univ.map (w b).2.1 = {b})
    {a b : s.SWait ⊕ Fin (s.n + 2)} (hab : a ≠ b)
    (hT : s.stretchTime τ a ≤ s.stretchTime τ b)
    (hk : s.bkey b ≤ s.bkey a) : (s.stretchData w).Indep a b := by
  rcases a with ⟨j, b₁, hb₁⟩ | j <;> rcases b with ⟨j', b₂, hb₂⟩ | j'
  · change 2 * j'.val ≤ 2 * j.val at hk
    change 2 * τ j ≤ 2 * τ j' at hT
    refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    rw [map_pos_inl, map_pos_inl, hw, hw, disjoint_singleton]
    rintro rfl
    rcases (Nat.le_of_mul_le_mul_left hk two_pos).lt_or_eq with h | h
    · have h1 := (hτ j' j h (by omega)).1
      rw [image_id, image_id] at h1
      exact disjoint_left.1 h1 hb₂ hb₁
    · obtain rfl : j' = j := Fin.ext h
      exact hab rfl
  · change 2 * j'.val + 1 ≤ 2 * j.val at hk
    change 2 * τ j ≤ 2 * τ j' + 1 at hT
    have h1 := (hτ j' j (show j'.val < j.val by omega) (by omega)).1
    rw [image_id, image_id] at h1
    refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    rw [map_pos_inl, map_pos_inr, hw, disjoint_singleton_left]
    exact fun h => disjoint_left.1 h1 h hb₁
  · change 2 * j'.val ≤ 2 * j.val + 1 at hk
    change 2 * τ j + 1 ≤ 2 * τ j' at hT
    have hjj : j' ≠ j := by
      rintro rfl
      omega
    have h1 := (hτ j' j (lt_of_le_of_ne (show j'.val ≤ j.val by omega) hjj) (by omega)).1
    rw [image_id, image_id] at h1
    refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    rw [map_pos_inl, map_pos_inr, hw, disjoint_singleton_right]
    exact fun h => disjoint_left.1 h1 hb₂ h
  · change 2 * j'.val + 1 ≤ 2 * j.val + 1 at hk
    change 2 * τ j + 1 ≤ 2 * τ j' + 1 at hT
    have hjj : j' ≠ j := fun h => hab (by rw [h])
    obtain ⟨h1, h2, h3, h4⟩ := hτ j' j (lt_of_le_of_ne (show j'.val ≤ j.val by omega) hjj)
      (by omega)
    rw [image_id, image_id] at h1
    exact LocData.Indep.symm (D := s.stretchData w) (x := .inr j') (y := .inr j)
      ⟨h1, h2, h3, h4⟩

/-- **The runs before the step `2 c` in the order of `s`.** -/
theorem ops_timeList_eq (hτ : s.circ.prog.IsSched id τ) (hw : ∀ b, univ.map (w b).2.1 = {b})
    (F : s.SWait ⊕ Fin (s.n + 2) → Prop) (v : ∀ x, A.Ov ((s.stretchData w).sh x)) (m : s.M)
    (c : ℕ) :
    (s.stretchData w).ops F v (timeList (s.stretchTime τ) s.two_le_card_stretch
      fun x => s.stretchTime τ x < 2 * c) m = (s.stretchData w).ops F v (s.beforeList τ c) m :=
  (LocData.memL_ops_eq_of_perm
    ((List.perm_ext_iff_of_nodup (nodup_timeList _ _ _) (nodup_beforeList c)).2 fun x => by
      rw [mem_timeList, mem_beforeList, stretchTime_lt_iff])
    (nodup_timeList _ _ _)
    ((pairwise_timeList _ _ _).and (nodup_timeList _ _ _)) (pairwise_beforeList c)
    (fun _ _ hab hba => indep_of_inverted hτ hw hab.2 hab.1 hba.2) F v m).2

/-- **The next location on a system after an even step is a wait location.** -/
theorem eq_inl_of_nxt (hw : ∀ b, univ.map (w b).2.1 = {b}) (c : ℕ) {b : s.B}
    {x : s.SWait ⊕ Fin (s.n + 2)}
    (h : (s.stretchData w).nxt (timeList (s.stretchTime τ) s.two_le_card_stretch
      fun x => ¬ s.stretchTime τ x < 2 * c) b = some x) :
    ∃ y : s.SWait, x = .inl y ∧ y.2.val = b := by
  have hb := List.find?_some h
  simp only [decide_eq_true_eq] at hb
  rcases x with y | j
  · exact ⟨y, rfl, ((mem_pos_inl hw).1 hb).symm⟩
  · exfalso
    have hm := (mem_timeList _ _).1 (List.mem_of_find?_eq_some h)
    change ¬ 2 * τ j + 1 < 2 * c at hm
    rw [map_pos_inr] at hb
    have hle := LocData.le_of_nxt_timeList (s.stretchTime τ) s.two_le_card_stretch h
      (y := .inl ⟨j, b, hb⟩) (by change ¬ 2 * τ j < 2 * c; omega) ((mem_pos_inl hw).2 rfl)
    change 2 * τ j + 1 ≤ 2 * τ j at hle
    omega

variable [Inhabited Lb]

/-- **The first locations on the systems**, in the order of the times. -/
theorem nxt_of_mem_startSet {i : Fin ((s.stretch τ w).n + 2)}
    (h : i ∈ (s.stretch τ w).circ.startSet) :
    ∃ b, (s.stretchData w).nxt (timeList (s.stretchTime τ) s.two_le_card_stretch
      fun x => ¬ s.stretchTime τ x < 2 * 0) b =
        some (timeEnum (s.stretchTime τ) s.two_le_card_stretch i) := by
  obtain ⟨b, hb⟩ := (mem_filter.1 h).2
  have h1 : ((s.stretch τ w).circ.nxt (timeCut (s.stretchTime τ) s.two_le_card_stretch (2 * 0))
      b).map (timeEnum (s.stretchTime τ) s.two_le_card_stretch) = _ :=
    nxt_timed (D := s.stretchData w) (T := s.stretchTime τ) s.two_le_card_stretch s.circ.m0
      s.circ.read (2 * 0) b
  rw [show timeCut (s.stretchTime τ) s.two_le_card_stretch (2 * 0) = 0 from timeCut_zero _ _,
    hb] at h1
  exact ⟨b, h1.symm⟩

/-- **The fault runs before the step `2 c` of the stretched circuit**, from an arbitrary initial
state, are among the fault runs of the locations of `s` in the steps before `c`, in the order of
`s`, from an arbitrary initial state: if the wait locations without faults are multiples of the
identity and the faulty locations are locations of `s`. -/
theorem prefV_stretch_le (hτ : s.circ.prog.IsSched id τ) (hw : ∀ b, univ.map (w b).2.1 = {b})
    (hw1 : ∀ b o, (locSp (w b).1 False (w b).2.2 o).map (liftA (w b).2.1).toLinearMap ≤ 1)
    {Φ : Finset (Fin ((s.stretch τ w).n + 2))}
    (hΦ : ∀ i ∈ Φ, ∃ j, timeEnum (s.stretchTime τ) s.two_le_card_stretch i = .inr j)
    (c : ℕ)
    (v : ∀ x, A.Ov ((s.stretchData w).sh x)) :
    (s.stretch τ w).circ.prefV (s.stretchCut τ (2 * c)) Φ
        (fun i => v (timeEnum (s.stretchTime τ) s.two_le_card_stretch i)) ≤
      act (s.circ.prog.data.ops
        (fun j => (timeEnum (s.stretchTime τ) s.two_le_card_stretch).symm (.inr j) ∈ Φ)
        (fun j => v (.inr j)) ((List.finRange (s.n + 2)).filter fun j => τ j < c)
        s.circ.m0) ⊤ := by
  have hpt := prefV_timed (D := s.stretchData w) (T := s.stretchTime τ)
    (h2 := s.two_le_card_stretch) (m0 := s.circ.m0) (read := s.circ.read) (Φ := Φ)
    (F := fun x => (timeEnum (s.stretchTime τ) s.two_le_card_stretch).symm x ∈
      Φ ∪ (s.stretch τ w).circ.startSet)
    (fun i => by erw [Equiv.symm_apply_apply]; exact Iff.rfl) v (2 * c)
  set te := timeEnum (s.stretchTime τ) s.two_le_card_stretch
  set T := s.stretchTime τ
  let F : s.SWait ⊕ Fin (s.n + 2) → Prop := fun x =>
    te.symm x ∈ Φ ∪ (s.stretch τ w).circ.startSet
  -- the faulty wait locations are first on their systems
  have hF : ∀ y : s.SWait, F (.inl y) → (s.stretchData w).nxt
      (timeList T s.two_le_card_stretch fun x => ¬ T x < 2 * 0) y.2.val = some (.inl y) := by
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · obtain ⟨j, hj⟩ := hΦ _ hy
      rw [Equiv.apply_symm_apply] at hj
      exact absurd hj Sum.inl_ne_inr
    · obtain ⟨b, hb⟩ := nxt_of_mem_startSet hy
      rw [Equiv.apply_symm_apply] at hb
      obtain ⟨y', hy', rfl⟩ := eq_inl_of_nxt hw 0 hb
      rw [Sum.inl_injective hy'] at hb ⊢
      exact hb
  -- no location of `s` is first on a system
  have hF' : ∀ j, F (.inr j) ↔ te.symm (.inr j) ∈ Φ := by
    intro j
    refine ⟨fun h => (mem_union.1 h).resolve_right fun h' => ?_, fun h => mem_union_left _ h⟩
    obtain ⟨b, hb⟩ := nxt_of_mem_startSet h'
    rw [Equiv.apply_symm_apply] at hb
    obtain ⟨y, hy, -⟩ := eq_inl_of_nxt hw 0 hb
    exact Sum.inr_ne_inl hy
  -- the first location on a system is no later than any location on it
  have hfirst : ∀ y : s.SWait, F (.inl y) → ∀ x,
      y.2.val ∈ univ.map ((s.stretchData w).pos x) →
      T (.inl y) ≤ T x := fun y hy x hx =>
    LocData.le_of_nxt_timeList T s.two_le_card_stretch (hF y hy) (by omega) hx
  refine hpt.le.trans ?_
  refine ((s.stretchData w).act_prefOps_le F v s.circ.m0 fun b hb x hx hbx => ?_).trans ?_
  · obtain ⟨x', hx', hFx⟩ := hb
    obtain ⟨y, rfl, rfl⟩ := eq_inl_of_nxt hw c hx'
    have h1 := (mem_timeList _ _).1 (List.mem_of_find?_eq_some hx')
    have h2 := (mem_timeList _ _).1 hx
    have h3 := hfirst y hFx x hbx
    omega
  rw [ops_timeList_eq hτ hw F v s.circ.m0 c, ← filterMap_beforeList c,
    ← s.circ.prog.data.ops_congr_fault (fun j => v (.inr j)) _ _ fun j _ => hF' j]
  refine s.circ.prog.data.act_ops_before_le (fun x : s.SWait => w x.2.val) F v
    (fun x o _ => hw1 _ o)
    s.circ.m0 _ fun l₁ y l₂ hl hy x hx => ?_
  have hpw := pairwise_beforeList (s := s) (τ := τ) c
  rw [hl] at hpw
  obtain ⟨hne, hk⟩ := (List.pairwise_append.1 hpw).2.2 x hx _ List.mem_cons_self
  refine disjoint_left.2 fun b hb hb' => ?_
  rw [hw, mem_singleton] at hb'
  subst hb'
  have h3 := hfirst y hy x hb
  obtain ⟨j, b, hb₀⟩ := y
  rcases x with ⟨j', b', hb'⟩ | j'
  · have hb2 : b ∈ univ.map (w b').2.1 := hb
    rw [hw, mem_singleton] at hb2
    subst hb2
    change 2 * j'.val ≤ 2 * j.val at hk
    change 2 * τ j ≤ 2 * τ j' at h3
    rcases (Nat.le_of_mul_le_mul_left hk two_pos).lt_or_eq with h | h
    · have h1 := (hτ j' j h (by omega)).1
      rw [image_id, image_id] at h1
      exact disjoint_left.1 h1 hb' hb₀
    · obtain rfl : j' = j := Fin.ext h
      exact hne rfl
  · change b ∈ s.circ.blk j' at hb
    change 2 * j'.val + 1 ≤ 2 * j.val at hk
    change 2 * τ j ≤ 2 * τ j' + 1 at h3
    have h1 := (hτ j' j (show j'.val < j.val by omega) (by omega)).1
    rw [image_id, image_id] at h1
    exact disjoint_left.1 h1 hb hb₀

end KSpec

end Kit

end HilbertMB
