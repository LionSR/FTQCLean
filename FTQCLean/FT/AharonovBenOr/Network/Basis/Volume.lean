/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Basis.Cost
import FTQCLean.FT.AharonovBenOr.Network.Implementation.TranslationCost

/-!
# Expressing all overhead in the original source units

In a circuit whose gates touch at most three wires, both input
and output cardinalities are at most three times the volume.
The factor seven in the bound includes both endpoint trees.
The input count and the peak workspace count are distinct.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock

namespace Entrance

def Small (G : Alphabet Q) : Prop :=
  ∀ g, max (Fintype.card (G.input g)) (Fintype.card (G.output g)) ≤ 3

theorem small_space (h : Small G) (u : Net G J A B) : u.space ≤ 3 * u.events.length := by
  induction u with
  | gate _ g => rw [Net.space, Net.events, List.length_singleton, mul_one]; exact h g
  | thenDo u v hu hv =>
    rw [Net.events, List.length_append, Net.space]
    omega
  | both u v hu hv =>
    rw [Net.events, List.length_append, Net.space]
    omega
  | wires u _ _ hu => exact hu

theorem volume_bound (h : Small G) (u : Net G J A B) : volume u ≤ 7 * u.events.length := by
  unfold volume
  have h1 := (input_space u).trans (small_space h u)
  have h2 := u.output_space.trans (small_space h u)
  omega

theorem region_count (S A : Ports) (r : ℕ) :
    Fintype.card (region S r A) = Fintype.card A * Fintype.card S ^ r := by
  induction r generalizing A with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ r ih =>
    rw [region, ih, pow_succ', ← mul_assoc]
    exact congrArg (· * Fintype.card S ^ r) (Fintype.card_prod A S)

variable (P : Book G S m) (L R : Reader G S m) [Nonempty S] [Nonempty A] [Nonempty B]

structure Bounds (w p k : ℕ) (ε : ℝ) (r : ℕ) (u : Net G J A B) : Prop where
  once : (executed P L R r u).events.Nodup
  timed : (executed P L R r u).Timed
  input : (Fintype.card (region S r A) : ℝ) ≤
    allowance k (7 * u.events.length) ε (Fintype.card A) (Fintype.card S)
  output : (Fintype.card (region S r B) : ℝ) ≤
    allowance k (7 * u.events.length) ε (Fintype.card B) (Fintype.card S)
  size : ((executed P L R r u).events.length : ℝ) ≤
    allowance k (7 * u.events.length) ε (7 * u.events.length) m
  time : ((executed P L R r u).ticks : ℝ) ≤
    allowance k (7 * u.events.length) ε u.ticks (L.body.ticks + (w + R.body.ticks))
  space : ((executed P L R r u).space : ℝ) ≤
    allowance k (7 * u.events.length) ε u.space (max L.body.space (max p R.body.space))

theorem bounds {w p : ℕ} (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (h : Small G) {u : Net G J A B}
    (hc : Cost P L R w p k ε (depth k (volume u) ε) u) :
    Bounds P L R w p k ε (depth k (volume u) ε) u := by
  have hv := volume_bound h u
  have hw' := hw.trans ((Nat.le_add_right w R.body.ticks).trans (Nat.le_add_left _ L.body.ticks))
  have hp' := hp.trans ((le_max_left p R.body.space).trans (le_max_right L.body.space _))
  refine ⟨hc.once, hc.timed, ?_, ?_, hc.size.trans (allowance_mono hk hm hε hv hv),
    hc.time.trans (allowance_mono hk hw' hε hv le_rfl),
    hc.space.trans (allowance_mono hk hp' hε hv le_rfl)⟩
  · rw [region_count]
    exact (resource_at_depth _ hk _ _ _ Fintype.card_pos).trans
      (allowance_mono hk Fintype.card_pos hε hv le_rfl)
  rw [region_count]
  exact (resource_at_depth _ hk _ _ _ Fintype.card_pos).trans
    (allowance_mono hk Fintype.card_pos hε hv le_rfl)

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
