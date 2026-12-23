/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Majority
import FTQCLean.FT.AharonovBenOr.Network.Induction.Tagging

/-!
# Installing the terminal script and proving its vote

Hardware branches constrain the actual symbols at the output of
the script. Remaining faults can strike child reports. The two
counts are taken from the same address mask.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Reader

def Restores (c : Coding Q S) (k : ℕ) (u : Script G S S) : Prop :=
  ∀ n, n ≤ k → ∀ T, Branch u n T → ∀ E : Matrix (Wire S Q) Q ℂ, c.cut.write E →
    ∀ x a, (T * E) x a ≠ 0 → ∃ s : Finset S, s.card ≤ n ∧ ∀ i ∉ s, x i = a

theorem correct_of_restores (R : Reader G S m) (q : Q)
    (hr : Restores c k R.body.forget)
    (hv : R.vote = voteRow S q) (hs : 2 * k < Fintype.card S) : R.Correct c k := by
  intro h hh T ht E he x a hx y hy
  rw [Net.path_eq_span_histories _ _ R.once] at ht
  let f : Act Q S S →ₗ[ℂ] ℂ :=
    { toFun := fun M => (M * E) x a
      map_add' := fun _ _ => by rw [Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun _ _ => by rw [Matrix.smul_mul]; rfl }
  obtain ⟨_, ⟨d, i, rfl⟩, hi⟩ := contributing ht f hx
  have hn := (R.shared h).trans hh
  obtain ⟨s, hs', hq⟩ :=
    hr (R.body.fired h) (by omega) _ (R.body.run_branch h d i) E he x a hi
  rw [hv]
  apply voted_row q a y (s ∪ R.damaged h)
  · have hu := card_union_le s (R.damaged h)
    omega
  intro j hj
  have hj' := not_or.mp (mt mem_union.mpr hj)
  have ha : (h ∘ R.last) j = false := by
    simpa [damaged] using hj'.2
  exact (hy j ha).symm.trans (hq j hj'.1)

variable (u : Script G S S) (m : ℕ)

def slots := m + u.events.length + Fintype.card S

def bodySlot : Fin (m + u.events.length) ↪ Fin (slots u m) :=
  ⟨fun i => ⟨i.val, by unfold slots; omega⟩,
    fun _ _ h => Fin.ext (congrArg (@Fin.val (slots u m)) h)⟩

def terminalSlot : S ↪ Fin (slots u m) where
  toFun i := ⟨m + u.events.length + (Fintype.equivFin S i).val, by unfold slots; omega⟩
  inj' _ _ h := (Fintype.equivFin S).injective
    (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))

def install (ht : u.Timed) (q : Q) : Reader G S (slots u m) where
  body := (Script.place u (Nat.le_add_left _ m)).index (bodySlot u m)
  last := terminalSlot u m
  fresh := by
    intro i hi
    rw [Net.events_index] at hi
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hi
    have he : j.val = m + u.events.length + (Fintype.equivFin S i).val := congrArg Fin.val hj
    omega
  once := by rw [Net.events_index]; exact (Script.place_once _ _).map (bodySlot u m).injective
  timed := (Net.timed_index _ _).mpr ((Script.place_timed _ _).mpr ht)
  vote := voteRow S q

theorem install_correct (ht : u.Timed) (q : Q) (hr : Restores c k u)
    (hs : 2 * k < Fintype.card S) : (install u m ht q).Correct c k := by
  apply correct_of_restores _ q _ rfl hs
  change Restores c k ((Script.place u _).index (bodySlot u m)).forget
  rwa [Net.forget_index, Script.place_forget]

end Reader

end

end FTQCLean.AharonovBenOr.LevelReduction
