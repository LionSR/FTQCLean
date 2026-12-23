/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Tests

/-!
# Obtaining the two tests from the self-recursive code
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open PhysicalClock Release Target

variable (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)

def StrongCompiler [Nonempty S] (Y : NativeCompiler W S 1) (h : Definition20 (alphabet W) W S q ℓ)
    (w : ℕ) :=
  ∀ (I : Type) [DecidableEq I] [Fintype I] (A B : Ports) [Nonempty B]
    (u : Net (alphabet W).clocked I A B), u.events.Nodup → u.Timed → ∀ r,
      StrongTests h.code h.recovery Y.book Y.reader (front u) (Release.leaf I B) w r

include hf hq in
theorem strong_compiler :
    let _ := h.sites
    ∃ (Y : NativeCompiler W S 1) (w : ℕ), StrongCompiler Y h w := by
  let _ := h.sites
  let _ := h.universal.alphabet_size
  by_cases he : ℓ = 1
  · subst ℓ
    have hy := h.native_compatible hf hq
    refine ⟨h.native hf hq, 1, ?_⟩
    intro I _ _ A B _ u hn ht r
    exact standard_strong h.corrects h.range (by omega) hy.localRule hy.readerRule
      hy.alignment r (source_completed _) _
  have hl : 1 < ℓ := by have := h.positive; omega
  let _ := clockedFinite hf
  let L := prepared h hf hl hq
  let m := Reader.slots h.decode L.count
  have hm : L.count ≤ m := by unfold m Reader.slots; omega
  obtain ⟨w, hw⟩ := finite_width (G := (alphabet W).clocked)
  refine ⟨aligned h hf hl hq, max w 2, ?_⟩
  intro I _ _ A B _ u hn ht r
  exact charged_strong h.corrects h.range hl hq (prepared_holds h hl hq hf hm)
    (h.cool_install L.count hq) (fun g => (hw g).trans (le_max_left _ _)) (le_max_right _ _)
    (L.schedule hm h.ports) (L.aligned hm) r (source_completed _) (Release.paid u hn ht)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
