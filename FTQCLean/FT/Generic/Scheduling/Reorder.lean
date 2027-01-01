/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.Reorder
import FTQCLean.FT.Generic.Scheduling.Mix
import FTQCLean.FT.Generic.Scheduling.Schedule
import FTQCLean.FT.Generic.CoherentNoise.Slices
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Locations in the order of their time steps

Gottesman, Definition 10.1 with Section 15.8.3, eqs. (15.59), (15.60): the locations of one time
step act on different systems, so the fault runs of a circuit depend on the times of its locations
and not on the order in which the locations of one step are listed. Two lists of the same locations
have the same fault runs if any two locations whose order differs act on different systems and do
not depend on each other through the classical memory.

A finite family of locations with a time for each of them gives a circuit, the locations in the
order of their times (`Kit.KSpec.timed`). It runs in time steps if the locations of one step may be
run in any order.

## Main definitions

* `Kit.LocData.Indep`: two locations that may be run in either order.
* `Kit.timeEnum`: a finite family in the order of its times; `Kit.timeCut`: the position of a time.
* `Kit.KSpec.timed`: the circuit of a family of locations with times.

## Main statements

* `Kit.LocData.memL_ops_eq_of_perm`, `Kit.LocData.nxt_eq_of_perm`: **the runs and the first
  locations on the systems do not depend on the order of independent locations.**
* `Kit.KSpec.inStepsCut_timed`: the circuit of a family of locations runs in time steps.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.8.3, eqs. (15.59), (15.60).
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip Compile

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

/-! ### Lists of locations in another order -/

namespace LocData

section Indep

variable {V Mm I : Type} (D : LocData A V Mm I)

/-- **Two locations that may be run in either order**: they act on different systems, neither
changes the parameter of the other through the memory, and their updates of the memory commute. -/
def Indep (x y : I) : Prop :=
  Disjoint (univ.map (D.pos x)) (univ.map (D.pos y)) ∧
    (∀ m v, D.sel y (D.upd x m v) = D.sel y m) ∧ (∀ m w, D.sel x (D.upd y m w) = D.sel x m) ∧
      ∀ m v w, D.upd y (D.upd x m v) w = D.upd x (D.upd y m w) v

variable {D}

theorem Indep.symm {x y : I} (h : D.Indep x y) : D.Indep y x :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun m v w => (h.2.2.2 m w v).symm⟩

variable [Fintype V] [DecidableEq V] {R₁ R₂ : I → I → Prop} {l l' : List I} (hp : l.Perm l')
  (hn : l.Nodup) (h₁ : l.Pairwise R₁) (h₂ : l'.Pairwise R₂)
  (h : ∀ a b, R₁ a b → R₂ b a → D.Indep a b)

include hp hn h₁ h₂ h

/-- **The runs and the memory do not depend on the order of independent locations.** -/
theorem memL_ops_eq_of_perm (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (m : Mm) :
    D.memL v l m = D.memL v l' m ∧ D.ops F v l m = D.ops F v l' m := by
  let T : I → Mm × Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ) →
      Mm × Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ) := fun i p =>
    (D.upd i p.1 (v i), (locSp (D.sh i) (F i) (D.sel i p.1) (v i)).map
      (liftA (D.pos i)).toLinearMap * p.2)
  have key : ∀ (l : List I) m S, listComp T l (m, S) = (D.memL v l m, D.ops F v l m * S) := by
    intro l
    induction l with
    | nil => exact fun m S => Prod.ext rfl (one_mul S).symm
    | cons i l ih =>
      intro m S
      rw [listComp_cons, Function.comp_apply, ih, ops_cons, mul_assoc]
      rfl
  have h3 : ∀ a b, R₁ a b → R₂ b a → Function.Commute (T a) (T b) := by
    intro a b hab hba p
    obtain ⟨hd, h4, h5, h6⟩ := h a b hab hba
    refine Prod.ext (h6 p.1 (v a) (v b)).symm ?_
    change (locSp _ _ (D.sel a (D.upd b p.1 (v b))) _).map _ * (_ * p.2) =
      (locSp _ _ (D.sel b (D.upd a p.1 (v a))) _).map _ * (_ * p.2)
    rw [h4, h5, ← mul_assoc, ← mul_assoc]
    refine congrArg (· * p.2) (Submodule.mul_comm_of_commute fun N hN N' hN' => ?_)
    obtain ⟨N, -, rfl⟩ := hN
    obtain ⟨N', -, rfl⟩ := hN'
    exact (isSupportedOn_lift _ N).commute_of_disjoint (isSupportedOn_lift _ N') hd
  have h4 := congrFun (listComp_eq_of_perm hp hn h₁ h₂ fun a _ b _ => h3 a b) (m, 1)
  rw [key, key, mul_one, mul_one] at h4
  exact ⟨congrArg Prod.fst h4, congrArg Prod.snd h4⟩

omit [Fintype V] hn in
/-- **The first location on a system does not depend on the order of independent locations.** -/
theorem nxt_eq_of_perm (b : V) : D.nxt l b = D.nxt l' b := by
  have key : ∀ {l l' : List I} {R : I → I → Prop}, l.Perm l' → l.Pairwise R → ∀ {i j},
      D.nxt l b = some i → D.nxt l' b = some j → i = j ∨ R i j := by
    intro l l' R hp hR i j hi hj
    obtain ⟨-, as, bs, rfl, has⟩ := List.find?_eq_some_iff_append.1 hi
    have hj' : j ∈ as ++ i :: bs := hp.mem_iff.2 (List.mem_of_find?_eq_some hj)
    have hjb := List.find?_some hj
    rcases List.mem_append.1 hj' with h | h
    · have := has j h
      rw [hjb] at this
      cases this
    · rcases List.mem_cons.1 h with h | h
      · exact .inl h.symm
      · exact .inr ((List.pairwise_cons.1 (List.pairwise_append.1 hR).2.1).1 j h)
  have hs : ∀ {l l' : List I}, l.Perm l' → D.nxt l b = none → D.nxt l' b = none := by
    intro l l' hp h
    rw [nxt, List.find?_eq_none] at h ⊢
    exact fun i hi => h i (hp.mem_iff.2 hi)
  cases hi : D.nxt l b with
  | none => exact (hs hp hi).symm
  | some i =>
    cases hj : D.nxt l' b with
    | none => exact absurd (hi.symm.trans (hs hp.symm hj)) (Option.some_ne_none i)
    | some j =>
      rcases key hp h₁ hi hj with h3 | h3
      · rw [h3]
      rcases key hp.symm h₂ hj hi with h4 | h4
      · rw [h4]
      · have hib : b ∈ univ.map (D.pos i) := of_decide_eq_true
          (List.find?_some (p := fun i => decide (b ∈ univ.map (D.pos i))) hi)
        have hjb : b ∈ univ.map (D.pos j) := of_decide_eq_true
          (List.find?_some (p := fun i => decide (b ∈ univ.map (D.pos i))) hj)
        exact absurd hjb (disjoint_left.1 (h i j h3 h4).1 hib)

end Indep

end LocData

/-! ### Locations in the order of their times -/

section Time

/-- The number of the times below `c` is the position of `c`. -/
theorem val_lt_card_filter_iff {n : ℕ} {f : Fin n → ℕ} (hf : Monotone f) (c : ℕ) (i : Fin n) :
    i.val < #(univ.filter fun j => f j < c) ↔ f i < c := by
  constructor
  · intro h
    by_contra hc
    refine absurd h (not_lt.2 ((card_le_card (t := Finset.Iio i) fun j hj => ?_).trans_eq
      (Fin.card_Iio i)))
    rw [mem_Iio]
    by_contra hij
    exact hc ((hf (not_lt.1 hij)).trans_lt (mem_filter.1 hj).2)
  · intro h
    refine Nat.lt_of_succ_le ((Fin.card_Iic i).symm.trans_le (card_le_card fun j hj => ?_))
    exact mem_filter.2 ⟨mem_univ j, (hf (mem_Iic.1 hj)).trans_lt h⟩

variable {I : Type} [Fintype I] (T : I → ℕ) (h2 : 2 ≤ Fintype.card I)

/-- **The members of a finite family in the order of their times.** -/
noncomputable def timeEnum : Fin (Fintype.card I - 2 + 2) ≃ I :=
  let e : Fin (Fintype.card I - 2 + 2) ≃ I :=
    (finCongr (Nat.sub_add_cancel h2)).trans (Fintype.equivFin I).symm
  (Tuple.sort (T ∘ e)).trans e

theorem monotone_timeEnum : Monotone (T ∘ timeEnum T h2) :=
  Tuple.monotone_sort (T ∘ (finCongr (Nat.sub_add_cancel h2)).trans (Fintype.equivFin I).symm)

/-- The position of the first member at the time `c` or later. -/
noncomputable def timeCut (c : ℕ) : ℕ :=
  #(univ.filter fun i => T (timeEnum T h2 i) < c)

theorem lt_timeCut_iff {c : ℕ} {i : Fin (Fintype.card I - 2 + 2)} :
    i.val < timeCut T h2 c ↔ T (timeEnum T h2 i) < c :=
  val_lt_card_filter_iff (monotone_timeEnum T h2) c i

theorem timeCut_le (c : ℕ) : timeCut T h2 c ≤ Fintype.card I - 2 + 2 :=
  (card_filter_le _ _).trans_eq (card_fin _)

theorem timeCut_zero : timeCut T h2 0 = 0 := by
  simp [timeCut]

/-- The members of the family with a property, in the order of their times. -/
noncomputable def timeList (p : I → Prop) [DecidablePred p] : List I :=
  ((List.finRange (Fintype.card I - 2 + 2)).map (timeEnum T h2)).filter p

theorem mem_timeList {p : I → Prop} [DecidablePred p] {x : I} : x ∈ timeList T h2 p ↔ p x := by
  simp only [timeList, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun _ => (timeEnum T h2).surjective x

theorem nodup_timeList (p : I → Prop) [DecidablePred p] : (timeList T h2 p).Nodup :=
  ((List.nodup_finRange _).map (timeEnum T h2).injective).filter _

theorem pairwise_timeList (p : I → Prop) [DecidablePred p] :
    (timeList T h2 p).Pairwise fun x y => T x ≤ T y := by
  refine List.Pairwise.filter _ (List.pairwise_map.2 ?_)
  exact (List.pairwise_lt_finRange _).imp fun h => monotone_timeEnum T h2 h.le

/-- The locations before a position. -/
theorem map_take_timeEnum (c : ℕ) : ((List.finRange (Fintype.card I - 2 + 2)).take
    (timeCut T h2 c)).map (timeEnum T h2) = timeList T h2 fun x => T x < c := by
  rw [timeList, List.filter_map]
  refine congrArg (List.map (timeEnum T h2)) (List.Pairwise.eq_of_mem_iff (r := (· < ·))
    ((List.pairwise_lt_finRange _).sublist (List.take_sublist _ _))
    ((List.pairwise_lt_finRange _).filter _) fun i => ?_)
  rw [mem_take_finRange, lt_timeCut_iff]
  simp

/-- The locations from a position on. -/
theorem map_drop_timeEnum (c : ℕ) : ((List.finRange (Fintype.card I - 2 + 2)).drop
    (timeCut T h2 c)).map (timeEnum T h2) = timeList T h2 fun x => ¬ T x < c := by
  rw [timeList, List.filter_map]
  refine congrArg (List.map (timeEnum T h2)) (List.Pairwise.eq_of_mem_iff (r := (· < ·))
    ((List.pairwise_lt_finRange _).sublist (List.drop_sublist _ _))
    ((List.pairwise_lt_finRange _).filter _) fun i => ?_)
  rw [mem_drop_finRange, ← not_lt, lt_timeCut_iff]
  simp

theorem map_timeEnum : (List.finRange (Fintype.card I - 2 + 2)).map (timeEnum T h2) =
    timeList T h2 fun _ => True := by
  rw [timeList, List.filter_eq_self.2 fun _ _ => decide_eq_true trivial]

/-- **The first location on a system is one of the earliest ones on it.** -/
theorem LocData.le_of_nxt_timeList {V Mm : Type} [DecidableEq V] {D : LocData A V Mm I}
    {p : I → Prop} [DecidablePred p] {b : V} {x y : I} (h : D.nxt (timeList T h2 p) b = some x)
    (hy : p y) (hb : b ∈ univ.map (D.pos y)) : T x ≤ T y := by
  obtain ⟨-, as, bs, h1, has⟩ := List.find?_eq_some_iff_append.1 h
  have h3 : y ∈ as ++ x :: bs := h1 ▸ (mem_timeList T h2).2 hy
  rcases List.mem_append.1 h3 with h3 | h3
  · have := has y h3
    simp [hb] at this
  · rcases List.mem_cons.1 h3 with rfl | h3
    · exact le_rfl
    · exact (List.pairwise_cons.1 (List.pairwise_append.1
        (h1 ▸ pairwise_timeList T h2 p)).2.1).1 y h3

end Time

/-! ### The circuit of a family of locations -/

namespace KSpec

variable {Out : Type}

section Timed

variable [Inhabited Lb] {B M I : Type} [Fintype B] [DecidableEq B] [Nonempty B] [Fintype M]
  [DecidableEq M] [Fintype I] (D : LocData A B M I) (T : I → ℕ) (h2 : 2 ≤ Fintype.card I) (m0 : M)
  (read : M → (B → A.Rd) → Out)

/-- **The circuit of a family of locations with times**, in the order of the times, from a basis
state. -/
noncomputable def timed : KSpec A Out where
  n := Fintype.card I - 2
  B := B
  M := M
  circ :=
    { prog := ⟨fun i => D.sh (timeEnum T h2 i), fun i => D.pos (timeEnum T h2 i),
        fun i => D.sel (timeEnum T h2 i), fun i => D.upd (timeEnum T h2 i)⟩
      input := Pi.single (fun _ => default) 1
      input_norm := by simp [dotProduct, Pi.single_apply]
      m0 := m0
      read := read }

variable {D T}

/-- **The circuit of a family of locations runs in time steps**, wait locations included, if the
locations of one time are independent and every system in use has a location at every time. -/
theorem inStepsCut_timed (h : ∀ x y, x ≠ y → T x = T y → D.Indep x y)
    (hf : ∀ x y b, b ∈ univ.map (D.pos x) → b ∈ univ.map (D.pos y) → T x < T y →
      ∃ z, b ∈ univ.map (D.pos z) ∧ T z + 1 = T y) (c : ℕ) {l : ℕ} (hl : ∀ x, T x < l) :
    (timed D T h2 m0 read).InStepsCut (timeCut T h2 c) l := by
  refine ⟨T ∘ timeEnum T h2, c, fun i j hij hle => ?_, fun i j b hi hj hij => ?_,
    fun i => lt_timeCut_iff T h2, fun _ => hl _⟩
  · rw [image_id, image_id]
    exact h _ _ (fun h => absurd ((timeEnum T h2).injective h) hij.ne)
      (le_antisymm (monotone_timeEnum T h2 hij.le) hle)
  · obtain ⟨z, h1, h3⟩ := hf _ _ b hi hj hij
    obtain ⟨k, rfl⟩ := (timeEnum T h2).surjective z
    exact ⟨k, h1, h3⟩

/-- The runs of the circuit are those of the family, in the order of the times. -/
theorem cutOps_timed (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (U : Matrix (B → Lb) (B → Lb) ℂ)
    (c : ℕ) (m : M) : (timed D T h2 m0 read).circ.prog.data.cutOps (fun i => F (timeEnum T h2 i))
      (fun i => v (timeEnum T h2 i)) U
      ((List.finRange (Fintype.card I - 2 + 2)).take (timeCut T h2 c))
      ((List.finRange (Fintype.card I - 2 + 2)).drop (timeCut T h2 c)) m =
        D.cutOps F v U (timeList T h2 fun x => T x < c) (timeList T h2 fun x => ¬ T x < c) m := by
  rw [← map_take_timeEnum, ← map_drop_timeEnum]
  exact D.cutOps_comap (timeEnum T h2) (fun _ => Iff.rfl) v U _ _ m

theorem memL_timed (v : ∀ i, A.Ov (D.sh i)) (m : M) :
    (timed D T h2 m0 read).circ.prog.data.memL (fun i => v (timeEnum T h2 i))
      (List.finRange (Fintype.card I - 2 + 2)) m = D.memL v (timeList T h2 fun _ => True) m := by
  rw [← map_timeEnum]
  exact D.memL_comap (timeEnum T h2) v _ m

/-- The first location on a system. -/
theorem nxt_timed (c : ℕ) (b : B) :
    ((timed D T h2 m0 read).circ.nxt (timeCut T h2 c) b).map (timeEnum T h2) =
      D.nxt (timeList T h2 fun x => ¬ T x < c) b := by
  rw [← map_drop_timeEnum]
  exact (D.nxt_comap (timeEnum T h2) _ b).symm

end Timed

end KSpec

end Kit

end HilbertMB
