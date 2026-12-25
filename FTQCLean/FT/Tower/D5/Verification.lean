/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# Ancilla verification by check and correction

A CSS ancilla block `A` (prepared in `|0̄⟩`) is checked by a verifier block `B`: a transversal
CNOT from `A` to `B`, then a transversal `Z` measurement of `B`. The readout is the bit string
`m = a + b + v`, where `a` and `b` are the `X` components of the frames of `A` and `B` and `v`
collects the `X` faults of the check (on the CNOTs and the readout). The `Z` frame of `B` is
copied onto `A` (target to control), so the `Z` component of `A` becomes `z_A + z_B + w`, with `w`
the `Z` faults of the check on `A`. The dual check (`|+̄⟩` verifier, CNOT from `B` to `A`,
transversal `X` measurement of `B`) is the same with `X` and `Z` exchanged.

The tower's gadget model has no rejection, so the check is used with **decoding**: `A` is
corrected by a vector `r` in the coset of the readout modulo `C`, the `X`-stabilizer code of the
ancilla state, which is what the readout of a transversal `Z` measurement of `|0̄⟩` determines.
The results here are stated for any code `C` of bit strings and any budgets.

* `InCosetBall C s x`: some element of `x + C` has weight at most `s` (the classical form of the
  `s`-filter, Gottesman Definition 10.7).
* `InCosetBall.add`: budgets add.
* `inCosetBall_correct`: after the correction, the `X` component `a + r` of `A` lies in the ball
  of radius `s₂ + f` when `b` lies in the ball of radius `s₂` and `v` has weight at most `f`,
  whatever `a` was. A corrected check replaces the `X` class of `A` by that of the verifier.
* `inCosetBall_leak`: the `Z` component `z_A + z_B + w` lies in the ball of radius
  `s₁ + s₂ + f` (the summed budget).
* `inCosetBall_tree`: the composition along the tree `A, X, X, Z(X, X), Z(X, X)` used by the
  distance-`5` design: two corrected `X` checks of `A` and two corrected `Z` checks by blocks that
  were themselves `X`-checked. The output budgets are sums of the budgets of the blocks that the
  tree connects to each component.

**Scope restriction (no rejection):** Gottesman's ancilla verification (Section 13.1) rejects on a
nontrivial outcome; the statements here are the decoding form, since the tower's fragments always
continue. The composed bound needs each unverified block to satisfy the filter with budget equal
to its own fault count; for the `[[17, 1, 5]]` encoders this hypothesis fails at one fault (single
faults of the fan-out encoder reach coset weight `4`), so the design's rule compares the two
`X` readouts instead, and its correctness rests on coincidence conditions between the single
faults of distinct encoders. Recorded in `docs/coverage/agp.md` (unit 15).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1 (ancilla
verification) and Definition 10.7 (the `t`-filter); Aliferis, Gottesman, Preskill,
arXiv:quant-ph/0504218, Section 7 (verified ancilla preparation).
-/

namespace FTQCLean.Tower.D5

variable {ι : Type*} [Fintype ι] (C : Submodule F2 (ι → F2))

/-- `x` is within weight `s` of the code `C`: some element of the coset `x + C` has weight at most
`s` (the classical form of the `s`-filter, Gottesman Definition 10.7). -/
def InCosetBall (s : ℕ) (x : ι → F2) : Prop :=
  ∃ c ∈ C, hammingNorm (x + c) ≤ s

variable {C}

theorem inCosetBall_of_hammingNorm_le {s : ℕ} {x : ι → F2} (h : hammingNorm x ≤ s) :
    InCosetBall C s x :=
  ⟨0, C.zero_mem, by simpa using h⟩

theorem InCosetBall.mono {s s' : ℕ} {x : ι → F2} (h : InCosetBall C s x) (hs : s ≤ s') :
    InCosetBall C s' x := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, h.trans hs⟩

/-- Budgets add: the sum of an element of the `s`-ball and an element of the `t`-ball lies in the
`s + t`-ball. -/
theorem InCosetBall.add {s t : ℕ} {x y : ι → F2} (hx : InCosetBall C s x)
    (hy : InCosetBall C t y) : InCosetBall C (s + t) (x + y) := by
  obtain ⟨c, hc, hx⟩ := hx
  obtain ⟨d, hd, hy⟩ := hy
  refine ⟨c + d, C.add_mem hc hd, ?_⟩
  have : x + y + (c + d) = (x + c) + (y + d) := by abel
  rw [this]
  exact (hammingNorm_add_le _ _).trans (Nat.add_le_add hx hy)

/-- Membership in the ball depends only on the coset modulo `C`. -/
theorem InCosetBall.of_add_mem {s : ℕ} {x y : ι → F2} (h : InCosetBall C s x)
    (hxy : x + y ∈ C) : InCosetBall C s y := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨x + y + c, C.add_mem hxy hc, ?_⟩
  have : y + (x + y + c) = x + c := by
    have h2 : y + y = 0 := funext fun i ↦ CharTwo.add_self_eq_zero (y i)
    calc y + (x + y + c) = x + c + (y + y) := by abel
      _ = x + c := by rw [h2, add_zero]
  rw [this]
  exact h

/-- **Corrected check (Gottesman §13.1, decoding form).** The ancilla `X` component `a` is
checked against a verifier with `X` component `b` by a transversal CNOT and a transversal `Z`
readout `m = a + b + v`, and corrected by `r` in the coset of the readout modulo `C`. If `b` lies
in the `s₂`-ball and the check faults `v` have weight at most `f`, the corrected component `a + r`
lies in the `s₂ + f`-ball, whatever `a` was. -/
theorem inCosetBall_correct {s₂ f : ℕ} {a b v r : ι → F2} (hb : InCosetBall C s₂ b)
    (hv : hammingNorm v ≤ f) (hr : r + (a + b + v) ∈ C) :
    InCosetBall C (s₂ + f) (a + r) := by
  refine (hb.add (inCosetBall_of_hammingNorm_le hv)).of_add_mem ?_
  have : b + v + (a + r) = r + (a + b + v) := by abel
  rw [this]
  exact hr

/-- **Leakage of the check.** The component that the verifier copies onto the ancilla adds its
budget: `z_A + z_B + w` lies in the `s₁ + s₂ + f`-ball when `z_A`, `z_B` lie in the `s₁`- and
`s₂`-balls and the check faults `w` on the ancilla have weight at most `f`. -/
theorem inCosetBall_leak {s₁ s₂ f : ℕ} {zA zB w : ι → F2} (hA : InCosetBall C s₁ zA)
    (hB : InCosetBall C s₂ zB) (hw : hammingNorm w ≤ f) :
    InCosetBall C (s₁ + s₂ + f) (zA + zB + w) :=
  (hA.add hB).add (inCosetBall_of_hammingNorm_le hw)

/-- **Composition along the verification tree `A, X, X, Z(X, X), Z(X, X)`** (one component).
The ancilla component `a` is corrected twice (readouts against `b₁ + v₁` and `b₂ + v₂`); the
second correction alone fixes the class, `a + r₁ + r₂ ≡ b₂ + v₂` modulo `C`. Then two later checks
copy the components `y₁`, `y₂` of the second-stage verifiers (themselves corrected, so in the
`t₁`- and `t₂`-balls) and their faults `w₁`, `w₂` onto the ancilla. The output lies in the ball
whose radius is the sum of the budgets of the blocks and checks connected to it by the tree. -/
theorem inCosetBall_tree {s₂ f₂ t₁ t₂ g₁ g₂ : ℕ} {a r₁ b₂ v₂ r₂ y₁ y₂ w₁ w₂ : ι → F2}
    (hb₂ : InCosetBall C s₂ b₂) (hv₂ : hammingNorm v₂ ≤ f₂)
    (hr₂ : r₂ + (a + r₁ + b₂ + v₂) ∈ C)
    (hy₁ : InCosetBall C t₁ y₁) (hy₂ : InCosetBall C t₂ y₂)
    (hw₁ : hammingNorm w₁ ≤ g₁) (hw₂ : hammingNorm w₂ ≤ g₂) :
    InCosetBall C (s₂ + f₂ + t₁ + g₁ + t₂ + g₂) (a + r₁ + r₂ + y₁ + w₁ + y₂ + w₂) := by
  have h1 : InCosetBall C (s₂ + f₂) (a + r₁ + r₂) := inCosetBall_correct hb₂ hv₂ hr₂
  have h2 := inCosetBall_leak h1 hy₁ hw₁
  have h3 := inCosetBall_leak h2 hy₂ hw₂
  exact h3

end FTQCLean.Tower.D5
