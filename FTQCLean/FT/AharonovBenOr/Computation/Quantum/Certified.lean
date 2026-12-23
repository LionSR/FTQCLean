/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Signed
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Compiler
import FTQCLean.FT.AharonovBenOr.Computation.Run.NativeLibrary

/-!
# Certifying a native library for quantum inputs without a controlled operation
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

def aligned : NativeCompiler W S 1 := by
  let _ := h.sites
  let L := prepared h hf hl hq
  let m := Reader.slots h.decode L.count
  have hm : L.count ≤ m := by unfold m Reader.slots; omega
  have hs : 1 ≤ m := by
    have hp : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr h.sites
    unfold m Reader.slots
    omega
  exact ⟨m, L.time, L.width, L.matched hm,
    Reader.install h.decode L.count h.readSpread.choose W.blank, hs,
    L.time_pos, L.width_pos, L.schedule hm h.ports⟩

def Certified [Nonempty S] (Y : NativeCompiler W S 1) (h : Definition20 (alphabet W) W S q ℓ)
    (w : ℕ) :=
  ∀ (I : Type) [DecidableEq I] [Fintype I] (A B : Ports) [Nonempty B]
    (u : Net (alphabet W).clocked I A B), u.Numbered → u.Timed → ∀ r,
      AlignedTests h.code h.recovery Y.book Y.reader (front u) (Release.leaf I B) w r

include hf hq in
theorem certified :
    let _ := h.sites
    ∃ (Y : NativeCompiler W S 1) (w : ℕ), Certified Y h w := by
  let _ := h.sites
  let _ := h.universal.alphabet_size
  by_cases he : ℓ = 1
  · subst ℓ
    have hy := h.native_compatible hf hq
    refine ⟨h.native hf hq, 1, ?_⟩
    intro I _ _ A B _ u hn ht r
    exact standard_tests h.corrects h.range (by omega) hy.localRule hy.readerRule
      hy.alignment r (source_completed _) _
  have hl : 1 < ℓ := by have := h.positive; omega
  let _ := clockedFinite hf
  let L := prepared h hf hl hq
  let m := Reader.slots h.decode L.count
  have hm : L.count ≤ m := by unfold m Reader.slots; omega
  obtain ⟨w, hw⟩ := finite_width (G := (alphabet W).clocked)
  refine ⟨aligned h hf hl hq, max w 2, ?_⟩
  intro I _ _ A B _ u hn ht r
  exact charged_tests h.corrects h.range hl hq (prepared_holds h hl hq hf hm)
    (h.cool_install L.count hq) (fun g => (hw g).trans (le_max_left _ _)) (le_max_right _ _)
    (L.schedule hm h.ports) (L.aligned hm) r (source_completed _) (Release.paid u hn.once ht)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
