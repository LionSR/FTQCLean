/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.VoteRecord

/-!
# One matching link per data error

Assign each vote discrepancy to one of its causes from `Vote.cause`. When
the cause is a data error, delay just the corresponding endpoint of that
error's spatial link. Two discrepancies assigned to the same data error
delay both endpoints, without creating any extra faults. A discrepancy
assigned to a failed readout vote gives a vertical link. Cancel repeated
links in pairs. The result has exactly the observed detectors and exactly
the original final data error.
-/

open Finset MatchingDecoder LabelledCycles IsLocalStochastic

namespace Toric.Spacetime.Vote

variable {L T B M : ℕ}

/-- Integrated detector record. -/
def integrate : (Detector L M → F2) →ₗ[F2] (Detector L M → F2) where
  toFun d x := ∑ t with t.val ≤ x.1.val, d (t,x.2)
  map_add' a b := by funext x; simp [sum_add_distrib]
  map_smul' a b := by funext x; simp [mul_sum]

/-- Consecutive differences, starting at the known initial zero. -/
def detectors (z : Detector L M → F2) (x : Detector L M) : F2 :=
  z x + Fin.cons (α := fun _ => F2) 0 (fun j : Fin M => z (j.castSucc,x.2)) x.1

@[simp] theorem detectors_integrate (d : Detector L M → F2) : detectors (integrate d) = d := by
  funext ⟨k,v⟩
  cases k using Fin.cases with
  | zero =>
    have eq : (univ.filter fun t : Fin (M + 1) => t.val ≤ 0) = {0} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff,
        Fin.val_zero, Nat.le_zero]
    simp only [detectors, Fin.cons_zero, add_zero, integrate, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.val_zero]
    change (∑ t : Fin (M + 1) with t.val ≤ 0, d (t,v)) = d (0,v)
    rw [eq, sum_singleton]
  | succ k =>
    let A := univ.filter fun t : Fin (M + 1) => t.val ≤ k.val
    have eq : (univ.filter fun t : Fin (M + 1) => t.val ≤ k.succ.val) = insert k.succ A := by
      ext i
      simp only [mem_filter, mem_univ, true_and, A, mem_insert, Fin.ext_iff, Fin.val_succ]
      omega
    have hn : k.succ ∉ A := by simp [A]
    simp only [detectors, Fin.cons_succ, integrate, LinearMap.coe_mk, AddHom.coe_mk,
      eq, sum_insert hn, Fin.val_castSucc]
    rw [add_assoc, F2.add_self, add_zero]

def spike (y : Fin M × Site L) : Detector L M → F2 := Pi.single (liftSite y) 1

private theorem integrate_single (i : Fin (M + 1)) (u : Site L) (x : Detector L M) :
    integrate (Pi.single (i,u) 1) x =
      if i.val ≤ x.1.val then (Pi.single u 1 : Site L → F2) x.2 else 0 := by
  simp only [integrate, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Prod.mk.injEq, ite_and]
  rw [sum_ite_eq']
  simp

private theorem integrate_delay (j : Fin M) (u : Site L) (late : Bool) (x : Detector L M) :
    integrate (Pi.single (Fin.succIf j late,u) 1) x =
      (if j.val ≤ x.1.val then (Pi.single u 1 : Site L → F2) x.2 else 0) +
        (if late then spike (j,u) x else 0) := by
  rw [integrate_single]
  cases late
  · simp [Fin.succIf]
  simp only [Fin.succIf, ite_true, Fin.val_succ, spike, liftSite, Pi.single_apply, Prod.ext_iff]
  by_cases h : x.1 = j.castSucc
  · simp [h, F2.add_self]
  have hn : x.1.val ≠ j.val := fun e => h (Fin.ext e)
  simp [h, show j.val + 1 ≤ x.1.val ↔ j.val ≤ x.1.val by omega]

theorem integrate_spatial (j : Fin M) (e : Edge L) (a b : Bool) :
    integrate (edgeMark ends (.inl (j,e,a,b))) =
      pulse j e + (if a then spike (j,(toricEnds e).1) else 0) +
        (if b then spike (j,(toricEnds e).2) else 0) := by
  funext x
  simp only [edgeMark, ends, EndpointPairing.mark, map_add, Pi.add_apply, integrate_delay,
    pulse, boundary_single, ite_apply, Pi.zero_apply]
  split_ifs <;> abel

theorem integrate_vertical (y : Fin M × Site L) :
    integrate (edgeMark ends (.inr y)) = spike y := by
  funext x
  change integrate (Pi.single (Fin.succIf y.1 false,y.2) 1 + Pi.single (Fin.succIf y.1 true,y.2) 1)
      x = _
  rw [map_add, Pi.add_apply, integrate_delay, integrate_delay]
  simp only [Bool.false_eq_true, ite_false, ite_true, add_zero, ← add_assoc, F2.add_self, zero_add]

/-! ## Parity of routed links -/

section Parity

variable {A E V : Type*} [Fintype E] [DecidableEq E]

/-- Cancel identical labels in pairs. -/
def parity (S : Finset A) (f : A → E) :=
  F2.support (∑ i ∈ S, (Pi.single (f i) 1 : E → F2))

theorem parity_subset (S : Finset A) (f : A → E) : parity S f ⊆ S.image f := by
  intro e he
  obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ i ∈ S, (Pi.single (f i) 1 : E → F2) e ≠ 0 by
      rw [← Finset.sum_apply]
      exact F2.mem_support.mp he)
  exact mem_image.mpr ⟨i, hi, by by_contra hn; exact h (Pi.single_eq_of_ne (Ne.symm hn) _)⟩

theorem sum_parity (S : Finset A) (f : A → E) (g : E → V → F2) :
    ∑ e ∈ parity S f, g e = ∑ i ∈ S, g (f i) := by
  calc
    _ = ∑ e, F2.indicator (parity S f) e • g e := by simp [F2.indicator_apply, ite_smul]
    _ = _ := by
      rw [parity, F2.indicator_support]
      simp only [Finset.sum_apply, sum_smul]
      rw [sum_comm]
      simp [Pi.single_apply, ite_smul]

end Parity

/-! ## Assigning discrepancies -/

abbrev Input (L T B : ℕ) := (Fin T × Edge L) ⊕ (Fin (bins T B) × Site L)

private theorem lift_injective :
    Function.Injective (liftSite (L := L) (M := M)) := by
  rintro ⟨i,v⟩ ⟨j,u⟩ he
  change (i.castSucc,v) = (j.castSucc,u) at he
  simp only [Prod.mk.injEq, Fin.castSucc_inj] at he
  exact Prod.ext he.1 he.2

/-- Discrepancies that need to be explained by causes. -/
def discrepancies (hB : 1 ≤ B) (F : Finset (Location L T)) :=
  univ.filter fun y =>
    votes B (record (ofSet F)) (liftSite y) ≠ ideal hB F.toLeft (liftSite y)

private theorem value_add (a b : F2) : a = b + if a ≠ b then 1 else 0 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [F2.add_self]

theorem votes_eq (hB : 1 ≤ B) (F : Finset (Location L T)) :
    votes B (record (ofSet F)) = ideal hB F.toLeft + ∑ y ∈ discrepancies hB F, spike y := by
  funext x
  simp only [Pi.add_apply, Finset.sum_apply, spike, Pi.single_apply]
  by_cases h : ∃ y, x = liftSite y
  · obtain ⟨y,rfl⟩ := h
    simp only [lift_injective.eq_iff, sum_ite_eq, discrepancies, mem_filter, mem_univ,
      true_and]
    exact value_add _ _
  · have he : votes B (record (ofSet F)) x = ideal hB F.toLeft x := by
      by_contra bad
      obtain ⟨y, hy, -⟩ := cause hB F x bad
      exact h ⟨y, hy⟩
    rw [he, sum_eq_zero, add_zero]
    exact fun y _ => ite_eq_right (fun e => h ⟨y,e⟩)

/-- A data fault at a relevant endpoint or a bad vote at this very site. -/
def explains (hB : 1 ≤ B) (F : Finset (Location L T)) (y : Fin (bins T B) × Site L) :
    Input L T B → Prop
  | .inl i => i ∈ F.toLeft ∧ hits hB i y
  | .inr z => z = y ∧ B ≤ 2 * (bits T B y ∩ F).card

structure Allocation (hB : 1 ≤ B) (F : Finset (Location L T)) where
  owner : Fin (bins T B) × Site L → Input L T B
  valid : ∀ y ∈ discrepancies hB F, explains hB F y (owner y)

theorem allocation_exists (hB : 1 ≤ B) (F : Finset (Location L T)) :
    Nonempty (Allocation hB F) := by
  have ex : ∀ y, ∃ x, y ∈ discrepancies hB F → explains hB F y x := by
    intro y
    by_cases hy : y ∈ discrepancies hB F
    · obtain ⟨z, he, alt⟩ := cause hB F (liftSite y) (mem_filter.mp hy).2
      obtain rfl := lift_injective he
      rcases alt with ⟨i, hi, hi'⟩ | hb
      · exact ⟨.inl i, fun _ => ⟨hi, hi'⟩⟩
      · exact ⟨.inr y, fun _ => ⟨rfl, hb⟩⟩
    · exact ⟨.inr y, fun h => (hy h).elim⟩
  choose f hf using ex
  exact ⟨⟨f,hf⟩⟩

namespace Allocation

variable {hB : 1 ≤ B} {F : Finset (Location L T)} (A : Allocation hB F)

def owned (x : Input L T B) := (discrepancies hB F).filter fun y => A.owner y = x

def vertical := (discrepancies hB F).filter fun y => A.owner y = .inr y

def used := F.toLeft.disjSum A.vertical

theorem owner_mem (y) (hy : y ∈ discrepancies hB F) : A.owner y ∈ A.used := by
  have hv := A.valid y hy
  cases he : A.owner y with
  | inl i =>
    rw [he] at hv
    exact inl_mem_disjSum.mpr hv.1
  | inr z =>
    rw [he] at hv
    obtain rfl : z = y := hv.1
    exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨hy,he⟩)

theorem used_subset : A.used ⊆ voteSet B (bits T B) F := by
  rintro (i | z) hz
  · exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp hz)
  have ⟨h,he⟩ := mem_filter.mp (inr_mem_disjSum.mp hz)
  have hv := A.valid z h
  rw [he] at hv
  exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,hv.2⟩)

theorem owned_spatial (i : Fin T × Edge L) :
    A.owned (.inl i) ⊆ {(bin hB i.1,(toricEnds i.2).1),(bin hB i.1,(toricEnds i.2).2)} := by
  intro y hy
  have ⟨h,he⟩ := mem_filter.mp hy
  have hv := A.valid y h
  rw [he] at hv
  have ⟨ht,hu⟩ := hv.2
  rw [mem_insert, mem_singleton]
  exact hu.imp (fun e => Prod.ext ht.symm e.symm) (fun e => Prod.ext ht.symm e.symm)

theorem owned_vertical (y) (hy : y ∈ A.vertical) : A.owned (.inr y) = {y} := by
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    have ⟨h,he⟩ := mem_filter.mp hz
    have hv := A.valid z h
    rw [he] at hv
    exact hv.1.symm
  · rintro rfl
    exact mem_filter.mpr (mem_filter.mp hy)

/-- Delay exactly the endpoints owned by this data error. -/
def route : Input L T B → Link L (bins T B)
  | .inl i => .inl (bin hB i.1, i.2,
      decide ((bin hB i.1,(toricEnds i.2).1) ∈ A.owned (.inl i)),
      decide ((bin hB i.1,(toricEnds i.2).2) ∈ A.owned (.inl i)))
  | .inr y => .inr y

private theorem two_spikes {S : Finset (Fin M × Site L)} {x y : Fin M × Site L}
    (h : S ⊆ {x,y}) (hne : x ≠ y) :
    ∑ z ∈ S, spike z = (if x ∈ S then spike x else 0) + if y ∈ S then spike y else 0 := by
  have eq : S = ({x,y} : Finset _).filter fun z => z ∈ S := by
    ext z
    rw [mem_filter]
    exact ⟨fun hz => ⟨h hz,hz⟩, And.right⟩
  conv => lhs; rw [eq, sum_filter, sum_insert (by simpa), sum_singleton]

theorem contribution (hL : 2 ≤ L) (x) (hx : x ∈ A.used) :
    integrate (edgeMark ends (A.route x)) =
      Sum.elim (fun i : Fin T × Edge L => pulse (bin hB i.1) i.2) (fun _ => 0) x +
        ∑ y ∈ A.owned x, spike y := by
  cases x with
  | inl i =>
    rw [route, integrate_spatial,
      two_spikes (A.owned_spatial i) (fun e => toricEnds_ne hL _ (congrArg Prod.snd e))]
    simp [add_assoc]
  | inr y =>
    rw [route, integrate_vertical, A.owned_vertical y (inr_mem_disjSum.mp hx)]
    simp

open Classical in
noncomputable def routed := parity A.used A.route

theorem marks_routed (hL : 2 ≤ L) :
    marks ends A.routed = detectors (votes B (record (ofSet F))) := by
  classical
  have eq : integrate (marks ends A.routed) = votes B (record (ofSet F)) := by
    rw [routed, marks, sum_parity, map_sum, votes_eq hB]
    rw [sum_congr rfl (A.contribution hL), sum_add_distrib]
    congr 1
    · simp [used, sum_disjSum, ideal]
    · exact sum_fiberwise_of_maps_to A.owner_mem spike
  rw [← eq, detectors_integrate]

theorem data_routed : data A.routed = project (ofSet F) := by
  classical
  rw [routed, data, sum_parity, project_eq, used, sum_disjSum]
  simp [route, edge]

end Allocation

/-- Possible sources for a link, independent of how the causes were chosen. -/
def src (T B : ℕ) : Link L (bins T B) → Finset (Input L T B)
  | .inl (j,e,_,_) => (times T B j.val).image fun t => .inl (t,e)
  | .inr y => {.inr y}

open Classical in
/-- **Fault-preserving reduction to the voting graph.** Each used link has
a distinct source among actual data faults and majority-bad votes. The
graph has the right detector string and the right projected error. -/
theorem routing (hL : 2 ≤ L) (hB : 1 ≤ B) (F : Finset (Location L T)) :
    ∃ (C : Finset (Link L (bins T B))) (f : Input L T B → Link L (bins T B)),
      C ⊆ (voteSet B (bits T B) F).image f ∧ (∀ x, x ∈ src T B (f x)) ∧
      marks ends C = detectors (votes B (record (ofSet F))) ∧
      data C = project (ofSet F) := by
  classical
  obtain ⟨A⟩ := allocation_exists hB F
  exact ⟨A.routed, A.route, (parity_subset A.used A.route).trans (image_mono _ A.used_subset),
    by
      rintro (⟨t,e⟩ | y)
      · exact mem_image.mpr ⟨t, (mem_times_iff hB _ t).mpr rfl, rfl⟩
      · exact mem_singleton_self _,
    A.marks_routed hL, A.data_routed⟩

end Toric.Spacetime.Vote
