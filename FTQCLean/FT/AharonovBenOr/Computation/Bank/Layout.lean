/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Translated

/-!
# Record the exact physical circuit built from the two compiled segments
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

open Seam Target

variable [Nonempty S] [Nonempty A] [Nonempty B] [Fintype J]
    {h : Definition20 (alphabet W) W S q ℓ} {Z : Installation W S H}
    (u : Net (alphabet W).clocked J start (grid Q A))
    (p : Net (alphabet W).clocked J (grid Q A) B)

open scoped Classical in
def LaidOut (Z : Installation W S H) (r : ℕ)
    (u : Net (alphabet W).clocked J start (grid Q A))
    (p : Net (alphabet W).clocked J (grid Q A) B) (z : Seam.Panel H A B) :=
  ∃ a, (Release.tail Z.code.book Z.code.reader r (u.thenDo p)).body = some a ∧
    ∃ b : Z.device.compiler.Schedule (beforeGates Z.code.book u p W.blank r a) true,
      z = Seam.layout Z.code.book Z.code.reader u p W.blank Z.device b

omit [Fintype J] in
theorem construct [Finite J] (Z : Installation W S H) (hr : 0 < r)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed) :
    ∃ z, LaidOut Z r u p z := by
  classical
  let _ := Fintype.ofFinite J
  obtain ⟨a, ha⟩ := terminal_body Z.code.book Z.code.reader
    (Terminal.root (alphabet W).clocked (Release.leaf J B)) hr
  obtain ⟨ho, hz, _⟩ := prepare_cost Z.code.book Z.code.reader r u p Z.code.schedule hn ht ha
  obtain ⟨h₁, h₂⟩ := before_timed Z.code.book u p W.blank ho hz
  let b := Z.device.clock _ h₂ h₁.once
  exact ⟨_, a, ha, b, rfl⟩

theorem LaidOut.guarantee (hz : Z.Ready h)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed) (he : 0 < ε)
    {z : Seam.Panel H A B}
    (ha : LaidOut Z (depth 1 (Fintype.card (J ⊕ B)) (precision ε)) u p z) :
    Z.Cost (depth 1 (Fintype.card (J ⊕ B)) (precision ε)) u p z ∧
      ∀ (b : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
        z.Gives b f ((chosenRun u W.blank b p).expected f) Z.device.threshold (ε / 2) := by
  classical
  let r := depth 1 (Fintype.card (J ⊕ B)) (precision ε)
  let P := Z.code.book
  let R := Z.code.reader
  obtain ⟨a, ha, b, rfl⟩ := ha
  obtain ⟨ho, ht', _⟩ := prepare_cost P R r u p Z.code.schedule hn ht ha
  refine ⟨layout_cost P R u p W.blank Z.code.schedule hn ht ha Z.device b, ?_⟩
  intro y O _ _ f
  have hc := hz.1 _ _ _ (chosenRun u W.blank y p) hn ht r
  have hh := layout_report P R u p W.blank h.range (clocked_arity h.universal) hz.2 ho ht'
    ha Z.device b y f hc
  refine hh.transfer (δ := 0) ?_ ?_
  · simp [statDist]
  rw [add_zero]
  exact amount_at_depth _ _ _ he

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
