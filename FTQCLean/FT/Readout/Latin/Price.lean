/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.Speed

/-!
# Minimum hardware and gate count under a hard deadline

The two optima range over all codes and direct circuits meeting the
payload and time budget. We give a single feasible circuit near both
optima, and a test for its depth to be exactly minimal as well.
-/

open StabCode

noncomputable section

namespace PauliReadout

/-- Least number of controls under a deadline, with no gate limit.
Use `leastControls_spec` with any feasible plan. -/
def leastControls (n k T : ℕ) := sInf {A : ℕ | ∃ G, Direct n k A G T}

/-- Fewest gates under a deadline, even allowing unlimited controls. -/
def leastGatesAt (n k T : ℕ) := sInf {G : ℕ | ∃ A, Direct n k A G T}

variable {n k T A G r a v d u E w : ℕ}

theorem leastControls_spec (h : Direct n k A G T) :
    (∃ G', Direct n k (leastControls n k T) G' T) ∧ leastControls n k T ≤ A :=
  ⟨Nat.sInf_mem (s := {b | ∃ g, Direct n k b g T}) ⟨_, _, h⟩, Nat.sInf_le ⟨_, h⟩⟩

theorem leastGatesAt_spec (h : Direct n k A G T) :
    (∃ A', Direct n k A' (leastGatesAt n k T) T) ∧ leastGatesAt n k T ≤ G :=
  ⟨Nat.sInf_mem (s := {g | ∃ b, Direct n k b g T}) ⟨_, _, h⟩, Nat.sInf_le ⟨_, h⟩⟩

namespace Latin.Trade

/-- A test using the previous tick. The width can itself have
been rounded up. The lower bound even holds for relaxed schedules. -/
theorem no_faster (h : Trade n r (3 * u) v d T A E w)
    (he : allowance r u ≤ E) (hd : 2 ≤ d)
    (hs : (d - 2) * v * A + v * E < (v - 1) * (3 * u) * n)
    {B G t : ℕ} (hx : Relaxed n (n - r) B G t) (hb : B ≤ A) : T ≤ t := by
  by_contra! ht
  have hv : 0 < v := by
    by_contra! h₀
    simp [show v = 0 by omega] at hs
  have hh := (hx.sparse_cut u (T - d)).2
  have hw := Nat.mul_le_mul (show t - (T - d + 1) ≤ d - 2 by omega) ((min_le_left B n).trans hb)
  have hi := congrArg (· * (3 * u * n)) (Nat.sub_add_cancel hv)
  linarith [h.cut, Nat.mul_le_mul_left v hh, Nat.mul_le_mul_left v hw, Nat.mul_le_mul_left v he]

theorem at_width (h : Trade n r (3 * u) v d T A E w)
    (he : allowance r u ≤ E) (hd : 2 ≤ d)
    (hs : (d - 2) * v * A + v * E < (v - 1) * (3 * u) * n) :
    leastDepth n (n - r) A = T := by
  obtain ⟨⟨G, hG⟩, ht⟩ := leastDepth_spec h.plan
  exact le_antisymm ht (h.no_faster he hd hs hG.relaxed le_rfl)

/-- The relative error on the width from using the Latin family
is of order `E/(an) + drw/(an)`. -/
theorem controls (h : Trade n r a v d T A E w) :
    let B := leastControls n (n - r) T
    (v - 1) * a * n ≤ (d - 1) * v * B + v * E ∧
    (d - 1) * v * B ≤ (v - 1) * a * n + (d - 1) * v * r * w := by
  obtain ⟨⟨G, hG⟩, hb⟩ := leastControls_spec h.plan
  exact ⟨(h.lower _ _ _ hG le_rfl).1, (Nat.mul_le_mul_left _ hb).trans h.budget⟩

/-- Gate price, including the control tree. -/
theorem gates (h : Trade n r a v d T A E w) :
    let g := leastGatesAt n (n - r) T
    let c := (d - 1) * v
    ((v - 1) * a + c * a) * n ≤ c * g + (c * r + d * v * E) ∧
    c * g ≤ ((v - 1) * a + c * a) * n + c * r * w := by
  obtain ⟨⟨B, hB⟩, hg⟩ := leastGatesAt_spec h.plan
  have hl := (h.lower _ _ _ hB le_rfl).2
  dsimp
  constructor
  · linarith
  linarith [Nat.mul_le_mul_left ((d - 1) * v) (hg.trans (Nat.sub_le _ _)), h.budget]

/-- The same circuit is close to both minima in absolute terms. -/
theorem gap (h : Trade n r a v d T A E w) (hv : 0 < v) (hd : 2 ≤ d) :
    let B := leastControls n (n - r) T
    let g := leastGatesAt n (n - r) T
    A ≤ B + r * w + E / (d - 1) ∧ a * n + A ≤ g + r + r * w + E + E / (d - 1) := by
  let B := leastControls n (n - r) T
  let g := leastGatesAt n (n - r) T
  have hl : (d - 1) * A ≤ (d - 1) * (B + r * w) + E := by
    apply Nat.le_of_mul_le_mul_left _ hv
    have hi : (v - 1) * a * n ≤ (d - 1) * v * B + v * E := h.controls.1
    linarith [h.budget]
  have hu : (d - 1) * (a * n + A) ≤ (d - 1) * (g + r + r * w + E) + E := by
    apply Nat.le_of_mul_le_mul_left _ hv
    have hi : ((v - 1) * a + (d - 1) * v * a) * n ≤
        (d - 1) * v * g + ((d - 1) * v * r + d * v * E) := h.gates.1
    linarith [h.budget, congrArg (· * (v * E)) (Nat.sub_add_cancel (by omega : 1 ≤ d))]
  have div {x y : ℕ} (hh : (d - 1) * x ≤ (d - 1) * y + E) : x ≤ y + E / (d - 1) := by
    apply Nat.sub_le_iff_le_add'.mp
    rw [Nat.le_div_iff_mul_le (show 0 < d - 1 by omega), mul_comm, Nat.mul_sub]
    omega
  exact ⟨div hl, div hu⟩

end Latin.Trade
end PauliReadout
