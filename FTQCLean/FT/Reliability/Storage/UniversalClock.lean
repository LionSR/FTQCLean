/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.ClockSupply

/-!
# The clock is extremal among channels requiring a supply

Consider a register of dimension D storing a system of dimension a.
Suppose no individual noise channel admits a code that can be restored
to itself by a single isometry. The noisy output dimensions are at
most D. Every successful round must then increase the gauge dimension
by at least one before the control acts.

It follows that the measured clock with B = ⌊D/a⌋ positions can match
every feasible schedule of fresh qubits, including its initial gauge
and terminal support bound. In particular with initial gauge g and
total supply C the lifetime is at most B − g + C ⌊B/2⌋. This holds for
a sequence of different noise channels. The clock attains the bound
for every 1 ≤ g < B.
-/

open Matrix OperatorQEC

namespace Reliability.ExactMemory

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  {g b d m k : ℕ} {p : List (Round X)} {r : Round X}

/-- No positive gauge permits return to the same code by an isometry.
For equal dimensions the isometry is a unitary. -/
def NeedsSupply (A : Type) [Fintype A] [DecidableEq A] (r : Round X) : Prop :=
  Fintype.card r.Y ≤ Fintype.card X ∧
    ∀ m, ¬ Returns A m [{r with budget := 1}]

/-- Number of qubits sufficient for the allowed discarded system. -/
def bits (r : Round X) : ℕ := Nat.clog 2 r.budget

variable [Nonempty A]

theorem NeedsSupply.grows (h : NeedsSupply A r) (hp : 0 < profile A r.noise g) :
    g < profile A r.noise g := by
  by_contra! hle
  apply h.2 g
  rw [returns_singleton_iff, step_iff_profile]
  exact ⟨(imageSize_of_pos hp).fits, h.1.trans_eq (Nat.mul_one _).symm, hp,
    hle.trans_eq (Nat.mul_one _).symm⟩

theorem NeedsSupply.clock_step (h : NeedsSupply A r)
    (hd : Fintype.card X / Fintype.card A = d + 1) (s : Step A g r m) :
    Step Bool g (MeasuredClock.supplied d (bits r)) m := by
  obtain ⟨hm, _, hp, hl⟩ := step_iff_profile.mp s
  have he : profile A r.noise g ≤ d + 1 := by
    rw [← hd, Nat.le_div_iff_mul_le Fintype.card_pos, Nat.mul_comm]
    exact (imageSize_of_pos hp).output_fits.2.trans h.1
  have hg := h.grows hp
  exact MeasuredClock.supplied_step_iff.mpr ⟨s.1, by omega, hm.1,
    hm.le_capacity.trans_eq hd, (Nat.succ_le_of_lt hg).trans (hl.trans
      (Nat.mul_le_mul_left m (Nat.le_pow_clog (by decide : 1 < 2) r.budget)))⟩

/-- Domination for a prescribed schedule. The support bound b need
not equal the full capacity of the register. -/
theorem Stores.clock (s : Stores A g p b) (hd : Fintype.card X / Fintype.card A = d + 1)
    (h : ∀ r ∈ p, NeedsSupply A r) :
    Stores Bool g ((p.map bits).map (MeasuredClock.supplied d)) b := by
  induction p generalizing g with
  | nil =>
    obtain ⟨hf, hl⟩ := stores_nil.mp s
    exact stores_nil.mpr
      ⟨MeasuredClock.fits_iff.mpr ⟨hf.1, hf.le_capacity.trans_eq hd⟩, hl⟩
  | cons r rs ih =>
    obtain ⟨m, hs, ht⟩ := stores_cons.mp s
    exact stores_cons.mpr ⟨m, (h r List.mem_cons_self).clock_step hd hs,
      ih ht fun u hu ↦ h u (List.mem_cons_of_mem _ hu)⟩

/-- The measured clock itself belongs to the comparison class. -/
theorem MeasuredClock.needs_supply (d k : ℕ) : NeedsSupply Bool (supplied d k) :=
  ⟨le_rfl, fun m h ↦ no_return d m (returns_singleton_iff.mp h)⟩

/-- Sharp upper bound on the number of rounds for a sequence in
which no individual noise channel admits a freely reusable code. -/
theorem Protects.supply_bound (s : Protects A g p) (h : ∀ r ∈ p, NeedsSupply A r) :
    let B := Fintype.card X / Fintype.card A
    g + p.length ≤ B + (p.map bits).sum * (B / 2) := by
  have hs := protects_iff.mp s
  intro B
  have hb : 0 < B := s.1.trans_le hs.fits.le_capacity
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hc := hs.clock hd h
  change Stores Bool g _ B at hc
  rw [hd] at hc ⊢
  simpa only [List.length_map] using MeasuredClock.supply_bound hc

/-- For a fixed channel with no unitary return, every allocation of
k₁, …, kₙ fresh qubits satisfies this inequality. -/
theorem supply_bound {N : KrausFamily X X} (hn : N.IsTP)
    (h : ∀ m, ¬ Returns A m [fresh hn 0]) {ks : List ℕ}
    (s : Protects A g (ks.map (fresh hn))) :
    let B := Fintype.card X / Fintype.card A
    g + ks.length ≤ B + ks.sum * (B / 2) := by
  have ha : ∀ r ∈ ks.map (fresh hn), NeedsSupply A r := by
    intro r hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨le_rfl, h⟩
  have he : bits ∘ fresh hn = id := by
    funext k
    exact Nat.clog_pow 2 k (by decide)
  simpa only [List.length_map, List.map_map, he, List.map_id] using s.supply_bound ha

end Reliability.ExactMemory
