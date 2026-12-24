/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SafeSwap.Word

/-!
# The threshold theorem on two lines with safe SWAPs at every level, for Hamiltonian noise

Gottesman, Theorem 15.5 with Sections 15.2.2 and 15.2.3. The fault-tolerant circuits
`FProg.safeW hs gl r l` on two lines, which move their qubits by safe SWAPs at every level, also
work in the presence of the Hamiltonian noise of Definition 15.2: the bounds for them are bounds for
the total amplitude of the bad fault paths (`FProg.exists_sharpClose_safeW`), and the fault paths of
a Hamiltonian model are a locally bounded family of amplitudes (Lemma 15.7). The locations of a
circuit are listed in the order of their time steps (`SiteSpec.listed`).

## Main statements

* `HilbertMB.MemTower.FProg.threshold_hamiltonian_cliffordT_safeSwap`: the threshold theorem for a
  rule of exchange by `K ≤ 4` SWAPs.
* `HilbertMB.MemTower.FProg.threshold_hamiltonian_cliffordT_local_safeSwap`,
  `HilbertMB.MemTower.FProg.threshold_hamiltonian_gateSet_local_safeSwap`: **the threshold theorem
  for Hamiltonian noise on two offset lines**.
* `HilbertMB.MemTower.FProg.threshold_hamiltonian_cliffordT_grid_safeSwap`,
  `HilbertMB.MemTower.FProg.threshold_hamiltonian_gateSet_grid_safeSwap`: **the threshold theorem
  for Hamiltonian noise on two rows of the square lattice**.

**Scope restriction:** that of `FTQCLean.FT.RoutedCP.SharpThreshold`: the ideal circuit is a word
applied to `|0…0⟩` and followed by the measurement of every qubit; the terms of the model are
continuous during each time step. The size is quartic in the size of the ideal circuit up to
logarithms; `FProg.threshold_hamiltonian_layers_local_safeSwap` and
`FProg.threshold_hamiltonian_layers_grid_safeSwap` have the size `T polylog` for ideal circuits
local on a line.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1; Sections 13.4, 15.2.2, 15.2.3; Section 15.8.3, Definition 15.2, Lemma 15.7 and
Theorem 15.5.
-/

open Finset

namespace HilbertMB

open HilbertStrip SteaneCh Kit MemEC SteaneKit

universe w

namespace MemTower

namespace FProg

open MagicRealize

variable {Adj : ℕ × Bool → ℕ × Bool → Prop} {s : SwapRule} {K : ℕ}

/-- **The threshold theorem for Hamiltonian noise with safe SWAPs at every level, for Clifford + `T`
words** (Gottesman, Theorem 15.5 with Sections 13.4 and 15.2.2), for a rule `s` that exchanges
neighbouring columns of the bottom line of two lines by `K` safe SWAPs between neighbours for `Adj`.
There is a constant `C` such that, for `m η ≤ 1 / (2 safeC K)`, every word of `k` gates over `H`,
`T`, `T†`, `CNOT` on `q ≥ 1` qubits and `0 < ε ≤ 1`, there are `r` and `l` such that the circuit
`safeW hs gl r l`, listed in the order of its time steps, is a circuit in time steps without idle
qubits, every `CNOT` acts on neighbours, a site holds one qubit in use at a time, for every
Hamiltonian model of it with coupling terms of norm at most `η` and at most `m` of them at each
location, wait locations and SWAPs included, and every mixed state of the bath, the outcome
distribution is within `ε` of the measurement distribution of the word on `|0…0⟩`, and it has at
most `C T ^ 4 log (2 + T / ε) ^ 45` locations, `T = k + 2 q`.

**Scope restriction:** as the module docstring. -/
theorem threshold_hamiltonian_cliffordT_safeSwap (hs : IsSwapRule Adj s K)
    (ha : safeF K ≤ 2 ^ 29) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ safeThreshold K →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
      0 < ε → ε ≤ 1 → ∃ r l : ℕ,
        Monotone (safeW hs gl r l).listed.time ∧
        (safeW hs gl r l).listed.spec.IsSched (safeW hs gl r l).listed.time ∧
        (safeW hs gl r l).listed.spec.IsFull (safeW hs gl r l).listed.time ∧
        (safeW hs gl r l).listed.Placed Adj ∧
        SiteSpec.HamClose.{w} (u := True) (safeW hs gl r l).listed (fun _ => injOK_true _) η m
          (wordLaw gl) ε ∧
        (((safeW hs gl r l).listed.n + 2 : ℕ) : ℝ) ≤
          routedBound C 4 45 (gl.length + 2 * Fintype.card ι) ε := by
  obtain ⟨C₁, hC₁, h⟩ := exists_sharpClose_safeW.{w} hs ha
  obtain ⟨C, hC0, hC⟩ := exists_routedBound_div hC₁ (by norm_num : (1 : ℝ) ≤ 5) 4 45
  refine ⟨C, hC0, fun {η} hη {m} hlt {ι} _ _ _ gl {ε} hε hε1 => ?_⟩
  obtain ⟨r, l, h1, h2⟩ := h gl (show 0 < ε / 5 by positivity)
  have hL := isLines_safeW hs gl r l
  have hp : (0 : ℝ) ≤ m * η := mul_nonneg m.cast_nonneg hη
  refine ⟨r, l, SiteSpec.monotone_listed _, SiteSpec.isSched_listed hL.1,
    SiteSpec.isFull_listed hL.1 hL.isFull, SiteSpec.placed_listed hL.1 hL.2.2.1.2, ?_,
    h2.trans (hC _ hε)⟩
  have h3 := cohClose_relist hL.1 (Tuple.monotone_sort (safeW hs gl r l).time)
    (fun _ => injOK_true _) (fun _ => injOK_true _) hp (QSpec.SharpClose.cohClose
      (fun _ => injOK_true _) ((h1 (by linarith)).anti (fun _ => hp) fun _ => hlt)
        (isProbDist_wordLaw gl))
  refine fun H _ _ _ _ _ _ hM hη hm _ ρ => (h3.statDist_of_hamNoise hM hη hm ρ).trans ?_
  have h4 : ε * ε ≤ ε := mul_le_of_le_one_left hε.le hε1
  calc ε / 5 * (2 + 3 * (ε / 5)) = 2 / 5 * ε + 3 / 25 * (ε * ε) := by ring
    _ ≤ ε := by linarith

/-- **The threshold theorem for Hamiltonian noise on two lines with safe SWAPs at every level, for
Clifford + `T` words** (Gottesman, Theorem 15.5 with Sections 13.4 and 15.2.2):
`threshold_hamiltonian_cliffordT_safeSwap` for the safe SWAPs through the triangles of Figure 15.1a,
at `m η ≤ safeThreshold 3`.

**Scope restriction:** as the module docstring. -/
theorem threshold_hamiltonian_cliffordT_local_safeSwap : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ safeThreshold 3 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
      0 < ε → ε ≤ 1 → ∃ r l : ℕ,
        Monotone (safeW isSwapRule_triangle gl r l).listed.time ∧
        (safeW isSwapRule_triangle gl r l).listed.spec.IsSched
          (safeW isSwapRule_triangle gl r l).listed.time ∧
        (safeW isSwapRule_triangle gl r l).listed.spec.IsFull
          (safeW isSwapRule_triangle gl r l).listed.time ∧
        (safeW isSwapRule_triangle gl r l).listed.Placed StripNbr ∧
        SiteSpec.HamClose.{w} (u := True) (safeW isSwapRule_triangle gl r l).listed
          (fun _ => injOK_true _) η m (wordLaw gl) ε ∧
        (((safeW isSwapRule_triangle gl r l).listed.n + 2 : ℕ) : ℝ) ≤
          routedBound C 4 45 (gl.length + 2 * Fintype.card ι) ε :=
  threshold_hamiltonian_cliffordT_safeSwap isSwapRule_triangle
    (by norm_num [safeF, safeLen])

/-- **The threshold theorem for Hamiltonian noise on two lines with safe SWAPs at every level**, for
circuits over a finite gate set (Gottesman, Theorem 15.5 with Sections 13.4 and 15.2.2). As
`threshold_hamiltonian_cliffordT_local_safeSwap`, for every circuit `c` of `n` gates of a finite
family applied to `|0…0⟩` and followed by the measurement of every qubit, with at most
`C T ^ 4 log (2 + T / ε) ^ 61` locations, `T = n + 2 q`.

**Scope restriction:** as the module docstring. -/
theorem threshold_hamiltonian_gateSet_local_safeSwap {G : Type} [Finite G] {κ : G → Type}
    [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ safeThreshold 3 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (Σ g, κ g ↪ ι)) {ε : ℝ},
      0 < ε → ε ≤ 1 → ∃ (gl : List (RGate ι)) (r l : ℕ),
        Monotone (safeW isSwapRule_triangle gl r l).listed.time ∧
        (safeW isSwapRule_triangle gl r l).listed.spec.IsSched
          (safeW isSwapRule_triangle gl r l).listed.time ∧
        (safeW isSwapRule_triangle gl r l).listed.spec.IsFull
          (safeW isSwapRule_triangle gl r l).listed.time ∧
        (safeW isSwapRule_triangle gl r l).listed.Placed StripNbr ∧
        SiteSpec.HamClose.{w} (u := True) (safeW isSwapRule_triangle gl r l).listed
          (fun _ => injOK_true _) η m (gateSetLaw U c) ε ∧
        (((safeW isSwapRule_triangle gl r l).listed.n + 2 : ℕ) : ℝ) ≤
          routedBound C 4 61 (c.length + 2 * Fintype.card ι) ε := by
  obtain ⟨C₁, hC₁, h₁⟩ := threshold_hamiltonian_cliffordT_local_safeSwap.{w}
  obtain ⟨C₂, hC₂, h₂⟩ := exists_word_approx U
  obtain ⟨C, hC0, hC⟩ := routedBound_comp hC₁ hC₂ 4 45
  refine ⟨C, hC0, fun {η} hη {m} hlt {ι} _ _ _ c {ε} hε hε1 => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, hM, hS, hF, hP, herr, hsize⟩ := h₁ hη hlt gl (half_pos hε) (by linarith)
  refine ⟨gl, r, l, hM, hS, hF, hP, ?_,
    hsize.trans (hC c.length gl.length (Fintype.card ι) Fintype.card_pos hε hlen)⟩
  exact add_halves ε ▸ herr.trans hgl

/-- **The threshold theorem for Hamiltonian noise on two rows of the square lattice with safe SWAPs
at every level, for Clifford + `T` words** (Gottesman, Theorem 15.5 with Sections 13.4, 15.2.1 and
15.2.2): `threshold_hamiltonian_cliffordT_safeSwap` for the safe SWAPs through a unit square, at
`m η ≤ safeThreshold 4`.

**Scope restriction:** as the module docstring. -/
theorem threshold_hamiltonian_cliffordT_grid_safeSwap : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ safeThreshold 4 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
      0 < ε → ε ≤ 1 → ∃ r l : ℕ,
        Monotone (safeW isSwapRule_square gl r l).listed.time ∧
        (safeW isSwapRule_square gl r l).listed.spec.IsSched
          (safeW isSwapRule_square gl r l).listed.time ∧
        (safeW isSwapRule_square gl r l).listed.spec.IsFull
          (safeW isSwapRule_square gl r l).listed.time ∧
        (safeW isSwapRule_square gl r l).listed.Placed RowsNbr ∧
        SiteSpec.HamClose.{w} (u := True) (safeW isSwapRule_square gl r l).listed
          (fun _ => injOK_true _) η m (wordLaw gl) ε ∧
        (((safeW isSwapRule_square gl r l).listed.n + 2 : ℕ) : ℝ) ≤
          routedBound C 4 45 (gl.length + 2 * Fintype.card ι) ε :=
  threshold_hamiltonian_cliffordT_safeSwap isSwapRule_square
    (by norm_num [safeF, safeLen])

/-- **The threshold theorem for Hamiltonian noise on two rows of the square lattice with safe SWAPs
at every level**, for circuits over a finite gate set (Gottesman, Theorem 15.5 with Sections 13.4,
15.2.1 and 15.2.2). As
`threshold_hamiltonian_cliffordT_grid_safeSwap`, for every circuit `c` of `n` gates of a finite
family applied to `|0…0⟩` and followed by the measurement of every qubit, with at most
`C T ^ 4 log (2 + T / ε) ^ 61` locations, `T = n + 2 q`.

**Scope restriction:** as the module docstring. -/
theorem threshold_hamiltonian_gateSet_grid_safeSwap {G : Type} [Finite G] {κ : G → Type}
    [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ safeThreshold 4 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (Σ g, κ g ↪ ι)) {ε : ℝ},
      0 < ε → ε ≤ 1 → ∃ (gl : List (RGate ι)) (r l : ℕ),
        Monotone (safeW isSwapRule_square gl r l).listed.time ∧
        (safeW isSwapRule_square gl r l).listed.spec.IsSched
          (safeW isSwapRule_square gl r l).listed.time ∧
        (safeW isSwapRule_square gl r l).listed.spec.IsFull
          (safeW isSwapRule_square gl r l).listed.time ∧
        (safeW isSwapRule_square gl r l).listed.Placed RowsNbr ∧
        SiteSpec.HamClose.{w} (u := True) (safeW isSwapRule_square gl r l).listed
          (fun _ => injOK_true _) η m (gateSetLaw U c) ε ∧
        (((safeW isSwapRule_square gl r l).listed.n + 2 : ℕ) : ℝ) ≤
          routedBound C 4 61 (c.length + 2 * Fintype.card ι) ε := by
  obtain ⟨C₁, hC₁, h₁⟩ := threshold_hamiltonian_cliffordT_grid_safeSwap.{w}
  obtain ⟨C₂, hC₂, h₂⟩ := exists_word_approx U
  obtain ⟨C, hC0, hC⟩ := routedBound_comp hC₁ hC₂ 4 45
  refine ⟨C, hC0, fun {η} hη {m} hlt {ι} _ _ _ c {ε} hε hε1 => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, hM, hS, hF, hP, herr, hsize⟩ := h₁ hη hlt gl (half_pos hε) (by linarith)
  refine ⟨gl, r, l, hM, hS, hF, hP, ?_,
    hsize.trans (hC c.length gl.length (Fintype.card ι) Fintype.card_pos hε hlen)⟩
  exact add_halves ε ▸ herr.trans hgl

end FProg

end MemTower

end HilbertMB
