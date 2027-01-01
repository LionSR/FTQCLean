/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Tower

/-!
# Thresholds for neighbour interactions on the grid and on two lines

Gottesman's book cites two threshold values for the concatenated `[[7, 1, 3]]` code with neighbour
interactions (Section 15.2.3): about `1.1 × 10⁻⁵` on the square grid, or `1.8 × 10⁻⁵` if a rest has
a tenth of the error rate of the other locations, and `2 × 10⁻⁶` on two lines for this rate of the
rests. The sources (arXiv:quant-ph/0604090, arXiv:quant-ph/0702201) print the values
`1.1 × 10⁻⁵`, `1.85 × 10⁻⁵` and `2.05 × 10⁻⁶`. This file proves these bounds for the concatenated
simulation with the placed gadgets of `FTQCLean.FT.Threshold.AGP.Grid.Gadgets`, against adversarial
local stochastic Pauli noise. All levels of the simulation are placed on the grid or on the two
lines (`AGP.Grid.Placed.lev`).

The gadgets are not those of the sources, which do not print their layouts in full. They give
larger values:

|                               | cited          | here           |
|-------------------------------|----------------|----------------|
| grid, equal rates             | `1.1 × 10⁻⁵`   | `1.22 × 10⁻⁵`  |
| grid, rests at a tenth        | `1.85 × 10⁻⁵`  | `1.87 × 10⁻⁵`  |
| two lines, equal rates        |                | `1.5 × 10⁻⁶`   |
| two lines, rests at a tenth   | `2.05 × 10⁻⁶`  | `5.7 × 10⁻⁶`   |

Every level is a noisy quantum circuit on the square grid, or on two of its rows, in time steps
(`AGP.Grid.lev_onGridInTime`, `AGP.Grid.lev_onLines`).

**Scope restriction (CSS circuits):** the family contains the placed circuits of preparations,
`CNOT`s, measurements, rests and moves, which are the locations of the error correction. The same
values for the circuits of `H`, `S`, `T` and `CNOT`, for which the sources state them, are proved in
`FTQCLean.FT.Threshold.AGP.Grid.UnivThreshold`. See `docs/paper-gaps/local_threshold_values.tex`.

## Main definitions

* `AGP.Grid.placedFamily`: the family of the simulations of placed CSS circuits.
* `AGP.Grid.restsAt`: the noises whose rate at a rest is at most `q`.
* `AGP.Grid.quietRests`: the noises whose rate at a rest is at most a tenth of the rate of some
  location.

## Main statements

* `AGP.Grid.grid_threshold_ge`, `AGP.Grid.lines_threshold_ge`: **the thresholds for equal rates.**
* `AGP.Grid.grid_tolerates`, `AGP.Grid.lines_tolerates`: **the tolerated rates with rests at a tenth
  of the rate.**
* `AGP.Grid.grid_quiet_threshold_ge`, `AGP.Grid.lines_quiet_threshold_ge`: the thresholds of these
  noises.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.3, Definition 14.10; K. M. Svore, D. P. DiVincenzo and B. M. Terhal,
arXiv:quant-ph/0604090; A. M. Stephens, A. G. Fowler and L. C. L. Hollenberg,
arXiv:quant-ph/0702201.
-/

open Finset

namespace ProtocolFamily

/-- **More levels for a higher rate**: if the family tolerates the rate `p₀`, and `m` further levels
bring the noises of the class `𝓒` with rates at most `p` to rates at most `p₀`, then the family
tolerates the rate `p` for these noises. -/
theorem Tolerates.toleratesOn_of_reduces {F : ProtocolFamily} {𝓒 : F.NoiseClass} {p p₀ : ℝ}
    (h : F.Tolerates p₀) {B : ℕ}
    (hB : ∀ C k, Fintype.card (F.Loc C (k + 1)) ≤ B * Fintype.card (F.Loc C k)) (m : ℕ)
    (hred : ∀ (C : F.Circ) (l : ℕ) (I : Type) [Fintype I] (ν : AdvNoise (F.tower C (l + m)) I),
      𝓒 C (l + m) I ν → (∀ L, ν.rate L ≤ p) →
        ∃ ν' : AdvNoise (F.tower C l) I, ν'.out = ν.out ∧ ∀ L, ν'.rate L ≤ p₀) :
    F.ToleratesOn 𝓒 p := by
  obtain ⟨K, d, h⟩ := h
  refine ⟨B ^ m * K, d, fun C ε hε => ?_⟩
  obtain ⟨l, hcard, hacc⟩ := h C ε hε
  have hm : ∀ m, Fintype.card (F.Loc C (l + m)) ≤ B ^ m * Fintype.card (F.Loc C l) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc Fintype.card (F.Loc C (l + (m + 1))) ≤ B * Fintype.card (F.Loc C (l + m)) := hB C _
        _ ≤ B * (B ^ m * Fintype.card (F.Loc C l)) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring
  refine ⟨l + m, ?_, fun I _ ν hν hp => ?_⟩
  · refine (Nat.cast_le (α := ℝ).mpr (hm m)).trans ?_
    push_cast
    calc (B : ℝ) ^ m * Fintype.card (F.Loc C l)
        ≤ B ^ m * (K * max 1 (Real.log (Fintype.card (F.Loc C 0) / ε)) ^ d *
          Fintype.card (F.Loc C 0)) := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = _ := by ring
  · obtain ⟨ν', h1, h2⟩ := hred C l I ν hν hp
    rw [← h1]
    exact hacc I ν' h2

end ProtocolFamily

namespace AGP

namespace Grid

open CSSTower (Sch)

variable (tw : Bool) (Out : Type) [Fintype Out] [DecidableEq Out]

/-- **The family of the concatenated simulations of placed CSS circuits** (Gottesman,
Definition 14.10 and Section 15.2.2): the circuits are the CSS circuits placed on the square grid
(`tw = false`) or on two lines (`tw = true`); level `0` of the tower is the circuit, and the next
level is the simulation with the placed gadgets of the `[[7, 1, 3]]` code. -/
noncomputable def placedFamily : ProtocolFamily.{0, 0, 0, 1} where
  Circ := {x : (C : CSSTower.Circuit Out) × (C.L → Sch) // Placed tw x.1 x.2}
  Out _ := Out
  Loc x k := (lev tw x.val k).1.L
  tower x k := CSSTower.noisy (lev tw x.val k).1
  nonempty_real _ _ := ⟨⟨0, fun _ _ => rfl⟩⟩

/-- **The noises with rates at most `q` at the rests.** -/
def restsAt (q : ℝ) : (placedFamily tw Out).NoiseClass := fun x k _ _ ν =>
  ∀ s, kindL tw x.val k s = 0 → ν.rate s ≤ q

/-- **The noises whose rate at a rest is at most a tenth of the rate of some location.** -/
def quietRests : (placedFamily tw Out).NoiseClass := fun x k _ _ ν =>
  ∀ s, kindL tw x.val k s = 0 → ∃ s', 10 * ν.rate s ≤ ν.rate s'

variable {tw Out}

theorem small_pos : 0 < small tw := by
  cases tw <;> norm_num [small]

/-- **Small rates are tolerated.** -/
theorem tolerates_small : (placedFamily tw Out).Tolerates (small tw) :=
  ProtocolFamily.tolerates_of_levelReduces (c := sqC tw) (by cases tw <;> norm_num [sqC])
    small_pos (sqC_mul_small tw)
    (fun I _ x k _ hq0 hq => levelReduces_small x.property k hq0 hq I) (B := 1737) (by norm_num)
    fun x k => card_lev_succ_le x.property k

/-- **The rates of a list checked by the kernel are tolerated**: `p` for all locations and `q` for
the rests. -/
theorem toleratesOn_of_chain {a : ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ)} (h : chain tw a l = true)
    {p q : ℝ} (hq : q ≤ prof a 0) (h1 : p ≤ prof a 1) (h2 : p ≤ prof a 2) :
    (placedFamily tw Out).ToleratesOn (restsAt tw Out q) p :=
  tolerates_small.toleratesOn_of_reduces (fun x k => card_lev_succ_le x.property k) l.length
    fun x k I _ ν hν hp => exists_reduce_chain x.property k l a h ν fun s => by
      have h3 : kindL tw x.val (k + l.length) s < 3 := kindOf_lt _ _ s
      rcases Nat.lt_or_ge (kindL tw x.val (k + l.length) s) 1 with h0 | h0
      · rw [show kindL tw x.val (k + l.length) s = 0 by omega]
        exact (hν s (by omega)).trans hq
      · rcases (show kindL tw x.val (k + l.length) s = 1 ∨ kindL tw x.val (k + l.length) s = 2 by
          omega) with h0 | h0
        · rw [h0]
          exact (hp s).trans h1
        · rw [h0]
          exact (hp s).trans h2

theorem tolerates_of_chain {n : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : chain tw (n, n, n) l = true) :
    (placedFamily tw Out).Tolerates (n / den) := by
  have h1 := toleratesOn_of_chain (Out := Out) h (p := n / den) (q := n / den) le_rfl le_rfl le_rfl
  obtain ⟨K, d, h1⟩ := h1
  refine ⟨K, d, fun C ε hε => ?_⟩
  obtain ⟨l, h2, h3⟩ := h1 C ε hε
  exact ⟨l, h2, fun I _ ν hν => h3 I ν (fun s _ => hν s) hν⟩

/-! ### The square grid -/

/-- **The threshold on the square grid is at least `1.22 × 10⁻⁵`** for adversarial local stochastic
noise with one rate for all locations (Gottesman, Section 15.2.3, cites `1.1 × 10⁻⁵` from
arXiv:quant-ph/0604090). -/
theorem grid_threshold_ge : 1.22e-5 ≤ (placedFamily false Out).threshold := by
  have h := (placedFamily false Out).le_threshold (p := (1220000000 : ℕ) / den)
    (by positivity) (by norm_num [den]) (tolerates_of_chain chain_grid)
  norm_num [den] at h ⊢
  exact h

/-- **On the square grid the rate `1.87 × 10⁻⁵` is tolerated if the rests have at most a tenth of
this rate** (Gottesman, Section 15.2.3, cites `1.8 × 10⁻⁵` from arXiv:quant-ph/0604090, which
prints `1.85 × 10⁻⁵`). -/
theorem grid_tolerates :
    (placedFamily false Out).ToleratesOn (restsAt false Out 1.87e-6) 1.87e-5 :=
  toleratesOn_of_chain chain_grid_storage (by norm_num [prof, den]) (by norm_num [prof, den])
    (by norm_num [prof, den])

theorem quietRests_restsAt {p : ℝ}
    (h : (placedFamily tw Out).ToleratesOn (restsAt tw Out (p / 10)) p) :
    (placedFamily tw Out).ToleratesOn (quietRests tw Out) p := by
  obtain ⟨K, d, h⟩ := h
  refine ⟨K, d, fun C ε hε => ?_⟩
  obtain ⟨l, h2, h3⟩ := h C ε hε
  refine ⟨l, h2, fun I _ ν hν hp => h3 I ν (fun s hs => ?_) hp⟩
  obtain ⟨s', h4⟩ := hν s hs
  linarith [hp s']

/-- **The threshold on the square grid is at least `1.87 × 10⁻⁵` if a rest has at most a tenth of
the rate of the other locations.** -/
theorem grid_quiet_threshold_ge :
    1.87e-5 ≤ (placedFamily false Out).thresholdOn (quietRests false Out) := by
  refine le_csSup ⟨1, fun _ hp => hp.1.2⟩ ⟨by norm_num, quietRests_restsAt ?_⟩
  have h := grid_tolerates (Out := Out)
  norm_num at h ⊢
  exact h

/-! ### Two lines -/

/-- **The threshold on two lines is at least `1.5 × 10⁻⁶`** for adversarial local stochastic noise
with one rate for all locations. Gottesman, Section 15.2.3, cites no value for this case. -/
theorem lines_threshold_ge : 1.5e-6 ≤ (placedFamily true Out).threshold := by
  have h := (placedFamily true Out).le_threshold (p := (150000000 : ℕ) / den)
    (by positivity) (by norm_num [den]) (tolerates_of_chain chain_lines)
  norm_num [den] at h ⊢
  exact h

/-- **On two lines the rate `5.7 × 10⁻⁶` is tolerated if the rests have at most a tenth of this
rate** (Gottesman, Section 15.2.3, cites `2 × 10⁻⁶` from arXiv:quant-ph/0702201, which prints
`2.05 × 10⁻⁶`). -/
theorem lines_tolerates :
    (placedFamily true Out).ToleratesOn (restsAt true Out 5.7e-7) 5.7e-6 :=
  toleratesOn_of_chain chain_lines_storage (by norm_num [prof, den]) (by norm_num [prof, den])
    (by norm_num [prof, den])

/-- **The threshold on two lines is at least `5.7 × 10⁻⁶` if a rest has at most a tenth of the rate
of the other locations.** -/
theorem lines_quiet_threshold_ge :
    5.7e-6 ≤ (placedFamily true Out).thresholdOn (quietRests true Out) := by
  refine le_csSup ⟨1, fun _ hp => hp.1.2⟩ ⟨by norm_num, quietRests_restsAt ?_⟩
  have h := lines_tolerates (Out := Out)
  norm_num at h ⊢
  exact h

end Grid

end AGP
