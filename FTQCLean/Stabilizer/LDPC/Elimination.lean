/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.Alphabet

/-!
# Eliminating every affordable unit direction in a classical residual problem

One can remove all eligible sites in the same round. Indeed, two different
sites with the same unit syndrome would give a low-cost kernel vector. Removing
one local direction per such site permits an exact dimension count.
-/

open Finset Submodule

namespace CheckWeight.Frame

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {T w l : ℕ}
  {F : Frame ι} {g : κ → Symp ι F2} {c : ι → ℕ}

/-- No nonzero vector of the specified total site cost has zero syndrome. -/
def Safe (F : Frame ι) (g : κ → Symp ι F2) (c : ι → ℕ) (l : ℕ) : Prop :=
  ∀ v ∈ F.space, ∑ i ∈ Symp.support v, c i ≤ l → syndrome g v = 0 → v = 0

theorem Clear.safe (h : F.Clear g l) : F.Safe g (fun _ => 1) l := by
  intro v hv hc
  exact h v hv (by simpa [Symp.weight] using hc)

theorem Safe.detect (h : F.Safe g c l) {i : ι} (hc : c i ≤ l)
    {a : Letter} (ha : a ∈ F.alphabet i) : column g i a ≠ 0 := by
  intro hz
  have hs := support_atSite (mem_axes.1 (F.alphabet_subset _ ha)) i
  have he := h _ (F.local_mem ha) (by simpa [hs] using hc) hz
  exact (mem_axes.1 (F.alphabet_subset _ ha)) (by rw [← letter_atSite i a, he, map_zero])

theorem Safe.distinct (h : F.Safe g c l) {i j : ι} {a b : Letter}
    (hi : c i ≤ T) (hj : c j ≤ T) (hT : 2 * T ≤ l)
    (ha : a ∈ F.alphabet i) (hb : b ∈ F.alphabet j)
    (he : column g i a = column g j b) : i = j := by
  by_contra hn
  have hs := support_atSite (mem_axes.1 (F.alphabet_subset _ ha)) i
  have ht := support_atSite (mem_axes.1 (F.alphabet_subset _ hb)) j
  have hcost : ∑ k ∈ Symp.support (atSite i a + atSite j b), c k ≤ l := by
    refine (sum_le_sum_of_subset (Symp.support_add_subset _ _)).trans ?_
    rw [hs, ht, singleton_union, sum_insert (by simp [hn]), sum_singleton]
    omega
  have hx := h _ (add_mem (F.local_mem ha) (F.local_mem hb)) hcost
    (by rw [map_add]; exact F2.vec_add_eq_zero_iff.2 he)
  rw [F2.vec_add_eq_zero_iff.1 hx, ht] at hs
  exact hn (singleton_inj.1 hs.symm)

variable [Fintype κ]

/-- Sites at which the permitted alphabet contains an affordable unit error. -/
def singles (F : Frame ι) (g : κ → Symp ι F2) (c : ι → ℕ) (T : ℕ) : Finset ι :=
  univ.filter fun i => c i ≤ T ∧ (F.alphabet i ∩ units g i).Nonempty

@[simp] theorem mem_singles {i : ι} :
    i ∈ F.singles g c T ↔ c i ≤ T ∧ (F.alphabet i ∩ units g i).Nonempty := by
  simp [singles]

theorem Safe.all_units (h : F.Safe g c l) (hT : 2 * T ≤ l) :
    ∃ U : Units g, U.D = F.singles g c T ∧ ∀ j, U.axis j ∈ F.alphabet (U.site j) := by
  have he : ∀ i ∈ F.singles g c T, ∃ a ∈ units g i, a ∈ F.alphabet i := by
    intro i hi
    obtain ⟨a, ha⟩ := (mem_singles.1 hi).2
    exact ⟨a, (mem_inter.1 ha).2, (mem_inter.1 ha).1⟩
  obtain ⟨U, hs, hm, hu⟩ := Units.select he
  refine ⟨U, Subset.antisymm hs ?_, hm⟩
  intro i hi
  obtain ⟨a, _, ha, j, hj⟩ := hu i hi
  have his := U.mem_D j
  have heq := h.distinct (mem_singles.1 hi).1 (mem_singles.1 (hs his)).1 hT ha (hm j) hj
  exact heq.symm ▸ his

omit [Fintype κ] in
private theorem Safe.pruned (h : F.Safe g c l) (U : Units g)
    (hm : ∀ j, U.axis j ∈ F.alphabet (U.site j)) {E : Frame ι}
    (he : E.space ≤ F.space) (ha : ∀ j, U.axis j ∉ E.alphabet (U.site j))
    {v : Symp ι F2} (hv : v ∈ E.space) (hc : ∑ i ∈ Symp.support v, U.retain c i ≤ l)
    (hz : ∀ k ∉ U.J, syndrome g v k = 0) : v = 0 := by
  have hr : U.repair v ∈ F.space := sum_mem fun j _ => F.local_mem (hm j)
  have hx := F2.vec_add_eq_zero_iff.1 (h _ (add_mem (he hv) hr)
    ((U.repaired_le c v).trans hc) (U.syndrome_repaired hz))
  have hempty : U.flipped v = ∅ := by
    by_contra! hne
    obtain ⟨j, hj⟩ := hne
    have heq : letter (U.site j) v = U.axis j := by
      conv_lhs => rw [hx]
      rw [Units.repair, map_sum, sum_eq_single_of_mem j hj (fun k _ hk => by
        exact letter_atSite_of_ne (U.inj.ne (Ne.symm hk)) _)]
      exact letter_atSite _ _
    have ha' := E.letter_mem hv (U.site j)
    rw [heq] at ha'
    exact ha j (ha'.resolve_left (U.nonzero j))
  exact hx.trans (by simp [Units.repair, hempty])

/-- One shortening round, deleting precisely one row and one basis direction
per affordable unit site. The alphabet of every surviving site can shrink. -/
theorem Safe.step (h : F.Safe g c l) (hT : 2 * T ≤ l)
    (hw : 0 < w) (hg : ∀ j, Symp.weight (g j) ≤ w) :
    ∃ (E : Frame ι) (J : Finset κ) (c' : ι → ℕ),
      E.points.card + (F.singles g c T).card = F.points.card ∧
      J.card + (F.singles g c T).card = Fintype.card κ ∧
      ∑ i, c' i ≤ w * ∑ i, c i ∧ E.Safe (rows g J) c' l := by
  classical
  obtain ⟨U, hs, hm⟩ := h.all_units hT
  obtain ⟨E, he, hcard, ha⟩ := F.prune U hm
  rw [← hs, U.card_D]
  refine ⟨E, U.Jᶜ, U.retain c, hcard, card_compl_add_card _, U.total_retain c hw hg, ?_⟩
  intro v hv hc hz
  exact h.pruned U hm he ha hv hc fun j hj => congrFun hz ⟨j, mem_compl.2 hj⟩

end CheckWeight.Frame
