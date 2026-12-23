/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Menu

/-!
# Build one candidate register per input symbol
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Stored

def emptyGrid (A : Ports) : start ≃ grid start A where
  toFun i := Empty.elim i
  invFun i := i.1
  left_inv i := Empty.elim i
  right_inv i := Empty.elim i.1

def readOrder (A : Ports) : A ≃ grid one A :=
  ⟨fun i => ((), i), Prod.snd, fun _ => rfl, fun _ => rfl⟩

variable (G : Alphabet Q) (x : Q) (A : Ports) [Nonempty A]

def prepare : Net (symbols G x) (A × Unit) start (grid Q A) :=
  (spread (initGate G x) A).net.wires (emptyGrid A) (.refl _)

def measure : Net (symbols G x) (A × Unit) (grid Q A) A :=
  (spread (readGate G x) A).net.wires (.refl _) (readOrder A)

theorem prepare_path {M : Act Q (grid Q A) start}
    (hm : M ∈ (prepare G x A).path (fun _ => false))
    {c : Wire (grid Q A) Q} {y : Wire start Q} (he : M c y ≠ 0) (i : A) (a : Q) :
    c (a, i) = a := by
  obtain ⟨N, hn, rfl⟩ := hm
  have hh : N c (move Q (emptyGrid A) y) ≠ 0 := he
  obtain ⟨L, hl, hL⟩ := bunch_entry
    ((spread (initGate G x) A).paths (fun _ => false) hn) hh i
  change L ∈ alphabetSpace (symbols G x) (.inr false) at hl
  obtain ⟨_, ⟨e, rfl⟩, h⟩ := entry_span hl hL
  exact congrFun ((compute (initial Q)).support e _ _ h) a

theorem measure_path {M : Act Q A (grid Q A)}
    (hm : M ∈ (measure G x A).path (fun _ => false))
    {c : Wire A Q} {y : Wire (grid Q A) Q} (he : M c y ≠ 0) (i : A) :
    c i = y (x, i) := by
  obtain ⟨N, hn, rfl⟩ := hm
  have hh : N (move Q (readOrder A) c) y ≠ 0 := he
  obtain ⟨L, hl, hL⟩ := bunch_entry
    ((spread (readGate G x) A).paths (fun _ => false) hn) hh i
  change L ∈ alphabetSpace (symbols G x) (.inr true) at hl
  obtain ⟨_, ⟨e, rfl⟩, h⟩ := entry_span hl hL
  exact congrFun ((compute (sample x)).support e _ _ h) ()

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
