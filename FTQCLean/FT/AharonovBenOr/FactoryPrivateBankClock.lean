/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryCopyAllocationClock
import FTQCLean.FT.AharonovBenOr.FactoryWorkspaceClock

/-!
# Recorded branches of the two private-bank allocation clocks

The two physical banks each have separate copy-target and compiler
workspace initializer lists. A location on either list admits its
own partial basis and one actual later gate replacement.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryPrivateBankClock

open PreparedFactory

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

/-- Individual initialization waits in the two distinct physical banks. -/
inductive Wait (I : Type) [Fintype I] [DecidableEq I] where
  | preliminaryCopy (slot : FactoryCopyAllocationClock.Preliminary I)
  | preliminaryWorkspace (slot : FactoryWorkspaceClock.Preliminary p I)
  | finalCopy (slot : FactoryCopyAllocationClock.Final I)
  | finalWorkspace (slot : FactoryWorkspaceClock.Final p I)

/-- The whole native circuit with one local idle replacement at the
physical initializer tick. Both reports and live reference are kept. -/
noncomputable def Wait.branch (j : Wait p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  match j with
  | .preliminaryCopy s => FactoryCopyAllocationClock.preliminaryBranch p α ha h₀ e s K f
  | .preliminaryWorkspace s => FactoryWorkspaceClock.preliminaryBranch p α ha h₀ e s K f
  | .finalCopy s => FactoryCopyAllocationClock.finalBranch p α ha h₀ e s K f
  | .finalWorkspace s => FactoryWorkspaceClock.finalBranch p α ha h₀ e s K f

/-- Every declared wait resolves to an original native gate, with one
witness valid for all unnormalized report branches. -/
theorem Wait.resolve [Nonempty I] (j : Wait p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e, ∀ f : W, j.branch (R := R) p α ha h₀ e K f = r.branch p f := by
  cases j with
  | preliminaryCopy s =>
    obtain ⟨r, hr⟩ := FactoryCopyAllocationClock.preliminaryBranch_resolve (R := R) p α ha h₀ e s K
    exact ⟨.preliminaryCopy r, hr⟩
  | preliminaryWorkspace s =>
    obtain ⟨r, hr⟩ := FactoryWorkspaceClock.preliminaryBranch_resolve (R := R) p α ha h₀ e s K
    exact ⟨.preliminaryPredicate s.site.1 r, hr⟩
  | finalCopy s =>
    obtain ⟨r, hr⟩ := FactoryCopyAllocationClock.finalBranch_resolve (R := R) p α ha h₀ e s K
    exact ⟨.finalCopy r, hr⟩
  | finalWorkspace s =>
    obtain ⟨r, hr⟩ := FactoryWorkspaceClock.finalBranch_resolve (R := R) p α ha h₀ e s K
    exact ⟨.finalTail (.predicate s.site.1 r), hr⟩

end FTQCLean.AharonovBenOr.FactoryPrivateBankClock
