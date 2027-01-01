/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.CheckClock
import FTQCLean.FT.Readout.Clocks.BatchClock

/-!
# Parallel direct sum with separate control and gate costs

Use the same fanout window and interaction window for disjoint
blocks. A certificate includes the number of extra control copies,
so the cost bound can stay tight even at a large physical length.
-/

open Finset StabCode Symp

namespace PauliReadout

/-- A numbered basis with an actual sign-free clock. `C` counts
copying gates in addition to the roots. `G` includes those gates. -/
def Paced (n k h d C G : ℕ) : Prop :=
  ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n))
    (p : CheckClock (fun j => (M j).toSymp) h d),
      S.IsBasis M ∧ S.DistGE 3 ∧ k ≤ S.numLogical ∧
      p.copies ≤ C ∧ (∑ j, (M j).weight) + p.copies ≤ G

namespace Paced

variable {n m k l h d C B G H A c w : ℕ}

theorem of_span {ι κ : Type*} [Fintype ι] [Fintype κ] {S : StabCode ι}
    {g : κ → Symp ι F2} (p : CheckClock g h d) (hn : Fintype.card ι = n)
    (hs : S.hat = Submodule.span F2 (Set.range g)) (hd : S.DistGE 3)
    (hk : k ≤ S.numLogical) (hc : p.copies ≤ C)
    (hg : (∑ j, weight (g j)) + p.copies ≤ G) : Paced n k h d C G := by
  obtain ⟨T, M, hm, hd, hk, hw, s, b, he⟩ := Work.numbered_basis hn hs hd hk le_rfl
  have hx : ∃ t : CheckClock (fun j => (M j).toSymp) h d, t.copies ≤ p.copies := by
    rw [funext he]
    exact ⟨_, p.copies_relabel s b⟩
  obtain ⟨hh, hu⟩ := hx
  exact ⟨T, M, hh, hm, hd, hk, hu.trans hc, (Nat.add_le_add hw hu).trans hg⟩

theorem add (u : Paced n k h d C G) (v : Paced m l h d B H) (ht : 1 ≤ d) :
    Paced (n + m) (k + l) h d (C + B) (G + H) := by
  obtain ⟨S, M, p, hm, hd, hk, hc, hg⟩ := u
  obtain ⟨T, N, q, hw, he, hl, hb, hh⟩ := v
  obtain ⟨hs, hp⟩ := Work.block_span hm.isGeneratedBy hw.isGeneratedBy le_rfl le_rfl
  apply of_span (p.block q ht) (by simp) hs (by simpa using distGE_directSum hd he)
    (by rw [numLogical_directSum]; omega)
  · rw [CheckClock.copies_block]
    omega
  rw [CheckClock.copies_block]
  omega

theorem batches (u : Batched n k c w G) (hw : 0 < w) : Paced n k h (c * w) 0 G := by
  obtain ⟨S, M, hm, hd, hk, hg, hb⟩ := u
  obtain ⟨τ, ht⟩ := batch_clock_all hm.isGeneratedBy.commute hb hw
  let p : CheckClock (fun j => (M j).toSymp) h (c * w) := {
    a := fun _ => 1
    positive := fun _ => le_rfl
    capacity := fun _ => Nat.one_le_two_pow
    link := τ.link
    control := τ.control
    data := fun _ _ hj _ hk he => τ.data _ (mem_rows.mpr hj) (mem_rows.mpr hk) he
    even := by
      intro j k
      simpa [Schedule.crossing, Schedule.tick, Checks.Corners.cross, GenPauli.toSymp, mul_comm]
        using ht j k }
  have hp : p.copies = 0 := by simp [p, CheckClock.copies]
  exact ⟨S, M, p, hm, hd, hk, hp.le, by rwa [hp, add_zero]⟩

theorem extend (u : Paced n k h d C G) (ht : 1 ≤ d) (m : ℕ) :
    Paced (n + m) k h d C (G + m) := by
  induction m with
  | zero => exact u
  | succ m ih =>
    have hh : Paced 1 0 h d 0 1 := by
      simpa only [one_mul] using batches (h := h) (Batched.fixed (c := 1) (by decide) ht) ht
    exact ih.add hh ht

/-- The clock is realized by the certified measurement instrument. -/
theorem direct (u : Paced n k h d C G) (ha : n - k + C ≤ A) : Direct n k A G (h + d) := by
  obtain ⟨S, M, p, hm, hd, hk, hc, hg⟩ := u
  have hh := Direct.of_even hm.isGeneratedBy hd hk p.positive p.capacity p.schedule_even
  have he : ∑ j, p.a j = S.rank + p.copies := by
    have ht (j) : p.a j = 1 + (p.a j - 1) := by have := p.positive j; omega
    have hx := sum_congr (s₁ := univ) rfl (fun i _ => ht i)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hx
    exact hx
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  exact hh.mono le_rfl (by omega) (by omega) le_rfl

/-- Simultaneous budget on physical redundancy, copies and
total premium. The exact gate count includes one per extra site. -/
def Fits (k h d R C e : ℕ) : Prop :=
  ∃ n ≤ k + R, Paced n k h d C (n + 2 * k + e)

variable {R P e u : ℕ}

theorem Fits.mono (p : Fits k h d R C e) (hr : R ≤ P) (hc : C ≤ B) (he : e ≤ u) :
    Fits k h d P B u := by
  obtain ⟨s, hs, S, M, t, hm, hd, hk, hC, hG⟩ := p
  exact ⟨s, by omega, S, M, t, hm, hd, hk, hC.trans hc, by omega⟩

theorem Fits.add (p : Fits k h d R C e) (q : Fits l h d P B u) (ht : 1 ≤ d) :
    Fits (k + l) h d (R + P) (C + B) (e + u) := by
  obtain ⟨s, hs, hv⟩ := p
  obtain ⟨t, ht', hw⟩ := q
  refine ⟨s + t, by omega, ?_⟩
  rw [show s + t + 2 * (k + l) + (e + u) = (s + 2 * k + e) + (t + 2 * l + u) by omega]
  exact hv.add hw ht

theorem Fits.repeat_add (p : Fits k h d R C e) (q : Fits l h d P B u)
    (ht : 1 ≤ d) (m : ℕ) : Fits (m * k + l) h d (m * R + P) (m * C + B) (m * e + u) := by
  induction m with
  | zero => simpa using q
  | succ m ih =>
    simpa only [Nat.succ_mul, add_assoc, add_left_comm, add_comm] using p.add ih ht

theorem Fits.direct (p : Fits k h d R C e) (ht : 1 ≤ d)
    (hn : k + R ≤ n) (ha : n - k + C ≤ A) :
    Direct n k A (n + 2 * k + e) (h + d) := by
  obtain ⟨s, hs, hv⟩ := p
  have hh := hv.extend ht (n - s)
  rw [Nat.add_sub_of_le (hs.trans hn)] at hh
  exact (hh.direct ha).mono le_rfl le_rfl (by omega) le_rfl

end Paced

end PauliReadout
