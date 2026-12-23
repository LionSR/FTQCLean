/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Variations
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.UniversalInstallation
import FTQCLean.FT.AharonovBenOr.Computation.Input.CodeSynthesis

/-!
# A single physical threshold for all bounded source families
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

theorem installed (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (H : Alphabet Q) (hw : Script.Complete H) :
    let _ := h.sites
    ∃ Z : Installation W S H, Z.Ready h := by
  let _ := h.sites
  obtain ⟨Y, w, hy⟩ := strong_compiler h hf hq
  obtain ⟨n, hn⟩ := small_limit
    (tolerance_pos Q (maxPorts W) (strength_pos Y.slots w))
  obtain ⟨B⟩ := JointBackend.exists_of_complete ⟨W.blank⟩ hw
    (menu_bound W.blank (clocked_arity h.universal)) n
  exact ⟨⟨Y, w, n, B⟩, hy, hn⟩

theorem family (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (H : Alphabet Q) (hw : Script.Complete H) :
    let _ := h.sites
    ∃ Z : Installation W S H, Z.Ready h ∧ 0 < Z.device.threshold ∧
      ∀ k : ℕ, ∃ w d : ℕ, ∃ C : Cost, ∀ G : Alphabet Q, G.Bounded k →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net G J A B),
        u.Timed → ∀ ε : ℝ, 0 < ε →
        (∃ z, Built Z k w d u ε z) ∧ ∀ z, Built Z k w d u ε z →
          C.Holds u z ε ∧ Physical z u Z.device.threshold ε := by
  let _ := h.sites
  obtain ⟨Z, hz⟩ := installed h hf hq H hw
  refine ⟨Z, hz, Z.device.positive, fun k => ?_⟩
  obtain ⟨w, d, _, hl⟩ := (clocked_complete h.universal).libraries (max k (Fintype.card Q))
  refine ⟨w, d, (bill Z k w d).increase, ?_⟩
  intro G hg J A B _ _ u ht ε he
  refine ⟨build Z k (hl _ (bounded W.blank hg)) ht he, ?_⟩
  intro z hr
  obtain ⟨hc, hh⟩ := hr.checked hz hg ht he
  exact ⟨hc.half he, hh.physical⟩

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
