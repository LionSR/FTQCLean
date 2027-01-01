/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.LatinSquare.Checks
import FTQCLean.FT.Readout.Clocks.Assigned
import FTQCLean.FT.Readout.Preparation

/-!
# A uniform, sign-free schedule for Latin square checks

Each bank has the same base tick for all its rows. The tick on a
given site is shifted by the sum of first symbols, projected to
the cyclic clock. The joint label and shift are uniform. The
crossing signs vanish by pair cancellation, even though different
sites can interact with the checks in different orders.
-/

open Finset Function Symp.Checks.Latin

namespace PauliReadout.Latin

variable {u d n r c : ℕ} [NeZero d] {X : Type*} [AddCommGroup X]

/-- Cyclic shift of all interactions at one site. -/
def shift (π : X →+ Fin d) : Site u X →+ Fin d where
  toFun w := ∑ i, π (w i).1
  map_zero' := by simp
  map_add' _ _ := by simp [sum_add_distrib]

theorem shift_single (π : X →+ Fin d) (i : Fin u) (x : X × X) :
    shift π (Pi.single i x) = π x.1 := by
  change ∑ j, π ((Pi.single i x : Site u X) j).1 = _
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    exact map_zero π
  simp

/-- Even conditioning on a row's address leaves the shift uniform. -/
theorem joint_onto (hu : 2 ≤ u) {π : X →+ Fin d} (hp : Surjective π) (i : Bank u) :
    Surjective ((label i).prod (shift π)) := by
  rintro ⟨x, t⟩
  have h : 1 < Fintype.card (Fin u) := by rw [Fintype.card_fin]; omega
  let : Nontrivial (Fin u) := Fintype.one_lt_card_iff_nontrivial.mp h
  obtain ⟨j, hj⟩ := exists_ne i.1
  obtain ⟨w, hw⟩ := label_onto i x
  obtain ⟨a, ha⟩ := hp (t - shift π w)
  have hz : label i (Pi.single j (a, 0)) = 0 := by
    change address i.2 ((Pi.single j (a, (0 : X)) : Site u X) i.1) = 0
    rw [Pi.single_eq_of_ne (Ne.symm hj)]
    exact map_zero (label (X := X) i)
  refine ⟨w + Pi.single j (a, 0), Prod.ext ?_ ?_⟩
  · exact (map_add (label i) _ _).trans (by rw [hw, hz, add_zero])
  exact (map_add (shift π) _ _).trans (by rw [shift_single, ha, add_sub_cancel])

variable [Fintype X] [DecidableEq X] {π : X →+ Fin d}
  {p : Site u X ≃ Fin n} {e : Fin r ≃ Row u X} {M : Fin r → Pauli (Fin n)}
  {f : Bank u ↪ Fin d}

/-- Lay the banks out in distinct ticks, then shift each site. -/
def tick (p : Site u X ≃ Fin n) (e : Fin r ≃ Row u X) (π : X →+ Fin d)
    (f : Bank u ↪ Fin d) (j : Fin r) (i : Fin n) :=
  f (e j).1 + shift π (p.symm i)

omit [Fintype X] in
theorem touches [Finite X] (hm : ∀ j, (M j).toSymp = Symp.reindex p (checks (e j)))
    (j : Fin r) (i : Fin n) :
    i ∈ (M j).support ↔ label (e j).1 (p.symm i) = (e j).2 := by
  let := Fintype.ofFinite X
  rw [← mem, GenPauli.support_def, hm, Symp.mem_support, Symp.mem_support,
    Symp.reindex_apply_inl, Symp.reindex_apply_inr]

/-- Each control in every row is busy at every data tick. -/
theorem slice_card (hu : 2 ≤ u) (hp : Surjective π)
    (hm : ∀ j, (M j).toSymp = Symp.reindex p (checks (e j)))
    (hc : c * (Fintype.card X * d) = Fintype.card X ^ (2 * u))
    (f : Bank u ↪ Fin d) (j : Fin r) (t : Fin d) :
    #((M j).support.filter fun i => tick p e π f j i = t) = c := by
  let b := ((e j).2, t - f (e j).1)
  let L := (label (e j).1).prod (shift π)
  have h : #((M j).support.filter fun i => tick p e π f j i = t) =
      #(univ.filter fun w => L w = b) := by
    apply card_equiv p.symm
    intro i
    rw [mem_filter, touches hm, mem_filter]
    simp only [mem_univ, true_and, L, b, AddMonoidHom.prod_apply,
      Prod.mk.injEq, tick]
    rw [eq_sub_iff_add_eq, add_comm]
  rw [h]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Fintype.card (X × Fin d) by positivity)
  rw [AddMonoidHom.fiber_mul_card_of_surjective (joint_onto hu hp _), site_card,
    Fintype.card_prod, Fintype.card_fin, hc]

theorem timetable (hu : 2 ≤ u) (hp : Surjective π)
    (hm : ∀ j, (M j).toSymp = Symp.reindex p (checks (e j)))
    (hc : c * (Fintype.card X * d) = Fintype.card X ^ (2 * u))
    (f : Bank u ↪ Fin d) :
    Timetable M (fun _ => c) (tick p e π f) := by
  refine ⟨fun j t => (slice_card hu hp hm hc f j t).le, ?_⟩
  intro i j hj k hk h
  have hj' := (touches hm j i).mp (mem_rows.mp hj)
  have hk' := (touches hm k i).mp (mem_rows.mp hk)
  have he := f.injective (add_right_cancel h)
  exact e.injective (Prod.ext he (hj'.symm.trans (by rwa [he])))

/-- Any assignment depending only on the bank and the additive
shift class preserves the sign cancellation, even if it compresses
classes into the same physical tick. -/
theorem sign_free_classes {T : ℕ} {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : Site u X →+ H) {σ : Bank u → H → Fin T}
    (hd : 2 * Fintype.card (X × X × H) ∣ Fintype.card (Site u X))
    (hm : ∀ j, (M j).toSymp = Symp.reindex p (checks (e j)))
    {τ : Schedule M (fun _ => c) T}
    (ht : ∀ j i, (τ.link j i).2 = σ (e j).1 (φ (p.symm i))) : τ.Even := by
  intro j k _
  let g (a b : X) (t : H) :=
    if σ (e j).1 t < σ (e k).1 t then
      (if a = (e j).2 then zz (e j).1.2 else 0) * (if b = (e k).2 then xx (e k).1.2 else 0) +
      (if b = (e k).2 then zz (e k).1.2 else 0) * (if a = (e j).2 then xx (e j).1.2 else 0)
    else 0
  refine (Fintype.sum_equiv p.symm _ _ ?_).trans (pair_sum_dvd hd φ (e j).1 (e k).1 g)
  intro i
  simp only [Schedule.tick, ht, ← GenPauli.x_toSymp, ← GenPauli.z_toSymp, hm]
  rfl

theorem sign_free (hu : 2 ≤ u) (hb : 2 ∣ Fintype.card X) (hd : d ∣ Fintype.card X)
    (hm : ∀ j, (M j).toSymp = Symp.reindex p (checks (e j)))
    {τ : Schedule M (fun _ => c) d} (ht : ∀ j i, (τ.link j i).2 = tick p e π f j i) :
    τ.Even := by
  refine sign_free_classes (shift π) (σ := fun i t => f i + t) (pair_dvd hu hb ?_) hm ht
  rwa [Fintype.card_fin]

end PauliReadout.Latin
