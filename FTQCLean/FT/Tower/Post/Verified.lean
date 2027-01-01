/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.Verification

/-!
# Verified preparation with rejection

The classical core of ancilla verification with postselection (Gottesman, Section 13.1;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7), for any code and any number of faults.
An ancilla block `A` of a CSS code is checked against verifier blocks by transversal `CNOT`s and
transversal measurements of the verifiers, and accepted when every readout is trivial (trivial
syndrome and trivial logical outcome). As in `FTQCLean.FT.Tower.Codes.D5.Verification`, one
component of the frames is described by bit strings modulo a code `C` (the `s`-filter is
`D5.InCosetBall C s`): the readout of a check of `A` against the verifier `B` is `a + b + v`, with
`a`, `b` the components of the two blocks and `v` the faults of the check, and acceptance means
`a + b + v ∈ C`.

* `inCosetBall_of_accept`: **`t` verifiers suffice** (pigeonhole). If a block without faults has
  a component in `C`, the ancilla is checked against `k` verifiers, all checks accept, and the
  total number of faults `s` (ancilla, verifiers, checks) is at most `k`, then the ancilla's
  component passes the `s`-filter. No condition on the encoders: a block whose component fails
  its own filter has a fault, and an accepted check makes the ancilla equivalent to a verifier
  plus the check faults.
* `inCosetBall_of_accept_coincidence`: **one verifier and a coincidence condition**. For blocks
  made by the same (or two) encoders with error maps `e F` on fault sets `F`, if no two fault sets
  with `|F₁| + |F₂| + |v| ≤ t` both give components failing their own filters whose sum with `v`
  lies in `C` (a finite condition on the encoders), an accepted check leaves the ancilla's
  component in the `s`-filter.
* `verifiedZero_inCosetBall`: **both components of a verified `|0̄⟩`**: an `X` check against `k`
  verifiers `|0̄⟩` (whose `Z` components leak onto the ancilla) followed by a `Z` check against `k'`
  verifiers `|+̄⟩` (whose `X` components leak onto the ancilla). If every block without faults is
  perfect, the `X` components of the `|+̄⟩` verifiers pass their own filters (for instance because
  they were verified in turn, the tree `A, X, X, Z(X, X), Z(X, X)` of the distance-`5` design), and
  the total number of faults `s` is at most `k` and `k'`, then an accepted ancilla has both
  components in the `s`-filter: the postselected PPP of Gottesman, Definition 10.13 with
  Section 13.1, for `s ≤ t` and `t` verifiers of each kind.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1 (ancilla
verification) and Definition 10.7 (the `t`-filter); Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7 (verified ancillas: "the ancilla block is rejected if the measurement of
the verifier block detects a nontrivial syndrome or if the eigenvalue of `Z̄` is `−1`").
-/

open Finset

namespace FTQCLean.Tower.Post

open D5

variable {ι : Type*} [Fintype ι] {C : Submodule F2 (ι → F2)}

/-- A component in `C` passes every filter. -/
theorem inCosetBall_of_mem {s : ℕ} {x : ι → F2} (h : x ∈ C) : InCosetBall C s x := by
  have hx : x + x = 0 := funext fun i => CharTwo.add_self_eq_zero (x i)
  exact ⟨x, h, by simp [hx]⟩

/-- An accepted check makes the ancilla component equivalent to the verifier's plus the check
faults (Gottesman, Section 13.1). -/
theorem inCosetBall_of_accept_one {s g : ℕ} {a b v : ι → F2} (hb : InCosetBall C s b)
    (hv : hammingNorm v ≤ g) (hacc : a + b + v ∈ C) : InCosetBall C (s + g) a := by
  simpa using inCosetBall_correct (r := 0) hb hv (by simpa using hacc)

/-- **`k` verifiers suffice for `k` faults** (Gottesman, Section 13.1, with rejection;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7). Let a block without faults have its
component in `C`. If the ancilla component `a` (with `f₀` faults in its encoder) is checked
against `k` verifier components `b i` (with `f i` faults) by checks with faults `v i` of weight at
most `g i`, every check accepts, and the total number of faults is at most `k`, then `a` passes
the filter of the total number of faults. -/
theorem inCosetBall_of_accept {k f₀ : ℕ} {a : ι → F2} {b v : Fin k → ι → F2} {f g : Fin k → ℕ}
    (ha : f₀ = 0 → a ∈ C) (hb : ∀ i, f i = 0 → b i ∈ C) (hv : ∀ i, hammingNorm (v i) ≤ g i)
    (hacc : ∀ i, a + b i + v i ∈ C) (hk : f₀ + ∑ i, f i + ∑ i, g i ≤ k) :
    InCosetBall C (f₀ + ∑ i, f i + ∑ i, g i) a := by
  classical
  by_cases hA : InCosetBall C f₀ a
  · exact hA.mono (by omega)
  have hf₀ : 1 ≤ f₀ := by
    by_contra h0
    exact hA (inCosetBall_of_mem (ha (by omega)))
  by_cases hB : ∃ i, InCosetBall C (f i) (b i)
  · obtain ⟨i, hi⟩ := hB
    refine (inCosetBall_of_accept_one hi (hv i) (hacc i)).mono ?_
    have h1 : f i ≤ ∑ j, f j := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h2 : g i ≤ ∑ j, g j := single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  · simp only [not_exists] at hB
    have h1 : ∀ i, 1 ≤ f i := fun i => by
      by_contra h0
      exact hB i (inCosetBall_of_mem (hb i (by omega)))
    have h2 : ∑ _i : Fin k, 1 ≤ ∑ i, f i := sum_le_sum fun i _ => h1 i
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    omega

/-- **One verifier and a coincidence condition on the encoders** (Gottesman, Section 13.1, with
rejection). Let `e₁ F`, `e₂ F` be the components left by two encoders with the fault sets `F`.
Suppose that no fault sets `F₁`, `F₂` and check faults `v` with `|F₁| + |F₂| + |v| ≤ t` give
components that both fail their own filters while `e₁ F₁ + e₂ F₂ + v ∈ C` (a finite condition).
Then an accepted check of the ancilla `e₁ F₁` against the verifier `e₂ F₂` leaves the ancilla in
the filter of the total number of faults. -/
theorem inCosetBall_of_accept_coincidence {Loc₁ Loc₂ : Type*} (e₁ : Finset Loc₁ → ι → F2)
    (e₂ : Finset Loc₂ → ι → F2) {t : ℕ}
    (hcoin : ∀ (F₁ : Finset Loc₁) (F₂ : Finset Loc₂) (v : ι → F2),
      #F₁ + #F₂ + hammingNorm v ≤ t → ¬ InCosetBall C #F₁ (e₁ F₁) →
        ¬ InCosetBall C #F₂ (e₂ F₂) → e₁ F₁ + e₂ F₂ + v ∉ C)
    (F₁ : Finset Loc₁) (F₂ : Finset Loc₂) (v : ι → F2) (hs : #F₁ + #F₂ + hammingNorm v ≤ t)
    (hacc : e₁ F₁ + e₂ F₂ + v ∈ C) :
    InCosetBall C (#F₁ + #F₂ + hammingNorm v) (e₁ F₁) := by
  classical
  by_cases h1 : InCosetBall C #F₁ (e₁ F₁)
  · exact h1.mono (by omega)
  by_cases h2 : InCosetBall C #F₂ (e₂ F₂)
  · exact (inCosetBall_of_accept_one h2 le_rfl hacc).mono (by omega)
  exact absurd hacc (hcoin F₁ F₂ v hs h1 h2)

/-- **Both components of a verified `|0̄⟩`** (Gottesman, Section 13.1; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7). The ancilla `(xA, zA)` with `fA` faults is checked for `X` errors against
`k` verifiers `|0̄⟩` with components `(xV i, zV i)` and `fV i` faults (readout
`xA + xV i + vX i`, and the `Z` faults `wZ i` of the same checks on the ancilla), then for `Z`
errors against `k'` verifiers `|+̄⟩` with components `(xP j, zP j)` and `fP j` faults (readout
`z + zP j + vZ j`, where `z = zA + ∑ zV i + ∑ wZ i` is the ancilla's `Z` component after the first
stage, and the `X` faults `wX j` of the same checks on the ancilla). The final components are
`xA + ∑ xP j + ∑ wX j` and `z`. Suppose that a block without faults is perfect, that the `X`
components of the `|+̄⟩` verifiers pass their own filters, and that the total number of faults
`s` is at most `k` and `k'`. If every check accepts, both final components pass the `s`-filter
(modulo `CX` and `CZ`). -/
theorem verifiedZero_inCosetBall {CX CZ : Submodule F2 (ι → F2)} {k k' fA : ℕ}
    {xA zA : ι → F2} {xV zV vX wZ : Fin k → ι → F2} {fV gX : Fin k → ℕ}
    {xP zP vZ wX : Fin k' → ι → F2} {fP gZ : Fin k' → ℕ}
    (hA : fA = 0 → xA ∈ CX ∧ zA ∈ CZ) (hV : ∀ i, fV i = 0 → xV i ∈ CX ∧ zV i ∈ CZ)
    (hP0 : ∀ j, fP j = 0 → zP j ∈ CZ) (hPX : ∀ j, InCosetBall CX (fP j) (xP j))
    (hvX : ∀ i, hammingNorm (vX i) ≤ gX i) (hwZ : ∀ i, hammingNorm (wZ i) ≤ gX i)
    (hvZ : ∀ j, hammingNorm (vZ j) ≤ gZ j) (hwX : ∀ j, hammingNorm (wX j) ≤ gZ j)
    (haccX : ∀ i, xA + xV i + vX i ∈ CX)
    (haccZ : ∀ j, (zA + ∑ i, zV i + ∑ i, wZ i) + zP j + vZ j ∈ CZ)
    (hk : fA + ∑ i, fV i + ∑ i, gX i + ∑ j, fP j + ∑ j, gZ j ≤ k)
    (hk' : fA + ∑ i, fV i + ∑ i, gX i + ∑ j, fP j + ∑ j, gZ j ≤ k') :
    InCosetBall CX (fA + ∑ i, fV i + ∑ i, gX i + ∑ j, fP j + ∑ j, gZ j)
        (xA + ∑ j, xP j + ∑ j, wX j) ∧
      InCosetBall CZ (fA + ∑ i, fV i + ∑ i, gX i + ∑ j, fP j + ∑ j, gZ j)
        (zA + ∑ i, zV i + ∑ i, wZ i) := by
  constructor
  · -- the `X` check, then the leakage of the `|+̄⟩` verifiers and of the `Z` checks
    have h1 : InCosetBall CX (fA + ∑ i, fV i + ∑ i, gX i) xA :=
      inCosetBall_of_accept (fun h => (hA h).1) (fun i h => (hV i h).1) hvX haccX (by omega)
    have hsum : ∀ (s : Finset (Fin k')) , InCosetBall CX (∑ j ∈ s, fP j) (∑ j ∈ s, xP j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact inCosetBall_of_mem (by simp [CX.zero_mem])
      | insert j s hj ih =>
        rw [sum_insert hj, sum_insert hj]
        exact (hPX j).add ih
    have hw : ∀ (s : Finset (Fin k')), InCosetBall CX (∑ j ∈ s, gZ j) (∑ j ∈ s, wX j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact inCosetBall_of_mem (by simp [CX.zero_mem])
      | insert j s hj ih =>
        rw [sum_insert hj, sum_insert hj]
        exact (inCosetBall_of_hammingNorm_le (hwX j)).add ih
    exact ((h1.add (hsum univ)).add (hw univ)).mono (by omega)
  · -- the `Z` check of the ancilla's `Z` component after the leakage of the `X` check
    refine inCosetBall_of_accept (f₀ := fA + ∑ i, fV i + ∑ i, gX i) ?_
      (fun j h => hP0 j h) hvZ haccZ (by omega) |>.mono (by omega)
    intro h0
    have hfA : fA = 0 := by omega
    have hfV : ∀ i, fV i = 0 := fun i => by
      have := single_le_sum (f := fV) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    have hgX : ∀ i, gX i = 0 := fun i => by
      have := single_le_sum (f := gX) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    have hwZ0 : ∀ i, wZ i = 0 := fun i => by
      have := hwZ i
      rw [hgX i] at this
      exact hammingNorm_eq_zero.1 (Nat.le_zero.1 this)
    refine CZ.add_mem (CZ.add_mem (hA hfA).2 (sum_mem fun i _ => (hV i (hfV i)).2)) ?_
    simp [hwZ0, CZ.zero_mem]

end FTQCLean.Tower.Post
