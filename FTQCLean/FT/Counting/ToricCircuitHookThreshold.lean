/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SurfaceGadgetPaths

/-!
# The Peierls bound for fault mechanisms that flip two links (hooks)

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §7: in the syndrome-measurement circuit a
single fault of a CNOT or of a storage step can flip two links of the spacetime decoding graph
at once (a *hook*). The errors are then not independent per link: the noise is a law on sets of
*fault mechanisms*, each of which flips at most two links.

The path argument survives with a fourth root. A relative polygon `C` of `n` links in the
residual of a minimum-weight decoder carries at least `n / 2` flipped links (DKLP §5.2); every
flipped link belongs to a faulty mechanism, and a mechanism flips at most two links, so at least
`n / 4` mechanisms are faulty. With at most `k` mechanisms per link, the half-flipped subsets of
`C` and their covering mechanisms have weight at most `(2 √(k √p)) ^ n` under local stochastic
noise of rate `p` on the mechanisms (`Witnessed.ofWalkSetsSources` with `m = 2`).

* `sum_le_of_mechanisms`: **the generic statement.** In a decoding graph of degree at most
  `D + 1` on `S`, if every bad set of mechanisms leaves a relative polygon of at least `ℓ` links
  at least half of which are flipped, the bad event has probability at most
  `walkBound |S| D ℓ (k √p) = 2 |S| / D · (2 D √(k √p)) ^ ℓ / (1 - 2 D √(k √p))`.
* `Toric.Spacetime.prob_logicalFailure_le_mechanisms`: **the threshold of the toric memory with
  hooks.** For the spacetime lattice of `T` noisy rounds of the distance-`L` toric code (degree
  six), any family of mechanisms each flipping at most two links with at most `k` mechanisms per
  link, and minimum-weight decoding of the flipped pattern,
  `P_fail ≤ (6/5) T L² (10 √(k √p)) ^ L / (1 - 10 √(k √p))`; the threshold condition is
  `10 √(k √p) < 1`, i.e. `p < 10⁻⁴ / k²`.

**Scope restriction (hook rates not separated):** DKLP §7 weigh single-link and hook mechanisms
separately (`p_single`, `p_hook`, `q_single`, `q_hook`) and use that a hook is parallel to one
cut only, which gives the region `p_hook < 5 p_single² (p_single^(-1/2) - 10)` and
`(p_s)_c > 1.7 × 10⁻⁴`. Here every mechanism has the same rate `p` and the hook geometry is not
used, so the threshold is the cruder `p < 10⁻⁴ / k²`. Documented in
`docs/paper-gaps/dklp02_hook_mechanisms.tex`.
-/

open Finset LabelledCycles
open scoped symmDiff

namespace SurfaceComputation

theorem pathLaw_id {M : Type*} [Fintype M] [DecidableEq M] (W : Finset M → ℝ) :
    pathLaw (fun F : Finset M => F) W = W := by
  funext S
  unfold pathLaw
  rw [sum_filter]
  simp

theorem rpow_inv_two_eq_sqrt (p : ℝ) : p ^ ((2 : ℕ) : ℝ)⁻¹ = Real.sqrt p := by
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- **Peierls bound for mechanisms flipping at most two links** (DKLP §5.2–5.3 and §7). Let the
mechanisms `Mech` carry a local stochastic law `W` of rate `p`, let each mechanism `μ` flip the
links `eff μ` (at most two), let each link lie in at most `k` of the sets `eff μ`, and let the
flipped pattern `pat F` of a set of faulty mechanisms consist of links flipped by some member of
`F`. If every bad `F` leaves a relative polygon of at least `ℓ` links at least half of which lie
in `pat F`, then the bad event has probability at most `walkBound |S| D ℓ (k √p)`. -/
theorem sum_le_of_mechanisms {S V Mech : Type*} [Fintype S] [DecidableEq S] [Finite V]
    [DecidableEq V] [Fintype Mech] [DecidableEq Mech] (ends : S → V × V)
    (good : ∀ i, (ends i).1 ≠ (ends i).2) {D : ℕ} (hD : 1 ≤ D)
    (deg : ∀ x, degreeIn ends univ x ≤ D + 1) (eff : Mech → Finset S)
    (heff : ∀ μ, (eff μ).card ≤ 2) {k : ℕ} (hk : ∀ s, #(univ.filter fun μ => s ∈ eff μ) ≤ k)
    (pat : Finset Mech → Finset S) (hpat : ∀ F, ∀ s ∈ pat F, ∃ μ ∈ F, s ∈ eff μ)
    {W : Finset Mech → ℝ} {p : ℝ} (noise : IsLocalStochastic W fun _ => p) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hr : D * (2 * Real.sqrt (k * Real.sqrt p)) < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (bad : Finset Mech → Prop) [DecidablePred bad]
    (hbad : ∀ F, bad F → ∃ C, IsWalkSet ends C ∧ ℓ ≤ C.card ∧ C.card ≤ 2 * (C ∩ pat F).card) :
    ∑ F with bad F, W F ≤ walkBound (Fintype.card S) D ℓ (k * Real.sqrt p) := by
  have w := Witnessed.ofWalkSetsSources (Loc := Mech) (Ω := Finset Mech) (path := fun F => F)
    ends good hD deg (fun s => univ.filter fun μ => s ∈ eff μ) (k := k) (m := 2) (by norm_num)
    hk (fun μ => by
      calc #(univ.filter fun s => μ ∈ univ.filter fun μ' => s ∈ eff μ')
          = (eff μ).card := by congr 1; ext s; simp
        _ ≤ 2 := heff μ) hp hp1 (by rw [rpow_inv_two_eq_sqrt]; exact hr) hℓ pat
    (fun F s hs => by
      obtain ⟨μ, hμ, hs⟩ := hpat F s hs
      exact ⟨μ, by simp [hs], hμ⟩) (E := bad) hbad
  rw [rpow_inv_two_eq_sqrt] at w
  exact Witnessed.prob_le noise.nonneg (by rw [pathLaw_id]; exact noise) w

end SurfaceComputation

namespace Toric.Spacetime

open SurfaceComputation

variable {L T : ℕ}

/-- The fault locations have decidable equality (found directly, the instance search does not
reach it). -/
local instance instDecEqLocationCircuitHook : DecidableEq (Location L T) := instDecidableEqSum

/-- **Threshold of the toric memory with hooks** (DKLP §7, with §5.2–5.3). `T` noisy rounds of
the distance-`L` toric code followed by a perfect one; fault mechanisms `Mech` with a local
stochastic law `W` of rate `p`, each flipping at most two links of the spacetime lattice
(single faults and hooks), at most `k` of them per link; the flipped pattern `pat F` consists of
links flipped by faulty mechanisms (for instance the symmetric difference of their effects).
Minimum-weight decoding of the pattern with a uniform cost `h ≥ 1` fails with probability at most
`(6/5) T L² (10 √(k √p)) ^ L / (1 - 10 √(k √p))`. -/
theorem prob_logicalFailure_le_mechanisms (hL : 2 ≤ L) (cut : Toric.Site L) {h : ℕ}
    (hh : 1 ≤ h) {Mech : Type*} [Fintype Mech] [DecidableEq Mech]
    (eff : Mech → Finset (Location L T)) (heff : ∀ μ, (eff μ).card ≤ 2) {k : ℕ}
    (hk : ∀ s, #(univ.filter fun μ => s ∈ eff μ) ≤ k) (pat : Finset Mech → Finset (Location L T))
    (hpat : ∀ F, ∀ s ∈ pat F, ∃ μ ∈ F, s ∈ eff μ) {W : Finset Mech → ℝ} {p : ℝ}
    (noise : IsLocalStochastic W fun _ => p) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : 5 * (2 * Real.sqrt (k * Real.sqrt p)) < 1) :
    ∑ F with logicalFailure cut h h (pat F) = true, W F ≤
      6 / 5 * T * L ^ 2 * (10 * Real.sqrt (k * Real.sqrt p)) ^ L /
        (1 - 10 * Real.sqrt (k * Real.sqrt p)) := by
  have b := sum_le_of_mechanisms linkEnds (linkEnds_ne hL) (D := 5) (by norm_num)
    (fun x => degreeIn_le_six hL x) eff heff hk pat hpat noise hp hp1 (by exact_mod_cast hr)
    (ℓ := L) (by omega) (fun F => logicalFailure cut h h (pat F) = true) fun F bad => by
      obtain ⟨C, cyc, _, _, long, heavy⟩ := exists_polygon_of_logicalFailure hL cut h h bad
      rw [setCost_same, setCost_same, mul_left_comm] at heavy
      exact ⟨C, isWalkSet_of_isSimpleCycle cyc, long.trans (setCost_one_zero_le_card C),
        Nat.le_of_mul_le_mul_left heavy (by omega)⟩
  refine b.trans (le_of_eq ?_)
  rw [card_location]
  unfold walkBound
  push_cast
  ring_nf

end Toric.Spacetime
