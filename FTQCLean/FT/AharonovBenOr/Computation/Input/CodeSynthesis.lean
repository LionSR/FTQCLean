/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.EncodedRun
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.UniversalInstallation

/-!
# Synthesize a bounded-arity circuit and protect the translation with the supplied code
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

variable {u : Net K J A B} {y : Net (alphabet W).clocked I A B}

theorem clocked_complete (hw : W.Valid) : Script.Complete (alphabet W).clocked :=
  Alphabet.UniversalFamily.complete ⟨W, hw, fun g => (Alphabet.contains_self _ g).clocked⟩

theorem InputCompiler.after_translation
    [Nonempty S] [Nonempty A] [Nonempty B] [Fintype I] (Y : InputCompiler W S k)
    (h : Definition20 (alphabet W) W S q ℓ) (hc : Y.Verified h radius)
    (hk : 0 < k) (hq : radius + 1 ≤ q)
    (he : Translation u y w d (min (ε / 2) 1)) (hε : 0 < ε) :
    (Y.issue hk y he.numbered he.timed (ε / 2)).Simulates u (Y.budget w d).increase
      (InputCompiler.copies W S w d).increase Y.rate ε := by
  have hp : 0 < ε / 2 := by positivity
  exact ⟨(Y.issue_costed hk y he.numbered he.timed hp (price_translation he)).half hε,
    (Y.issued_output hk y he.numbered he.timed h hc hq hp).transfer he hε⟩

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1) (D : Control (alphabet W).clocked)
    (hf : W.letters.Finite) (hk : 0 < k) (hq : 2 * k ≤ q)

theorem synthesized_threshold (hd : D.Acts h.code W.blank) (b : ℕ) :
    let _ := h.sites
    let Y := h.library D hf hq
    0 < Y.rate ∧ Y.rate ≤ 1 ∧ ∃ w d : ℕ, 0 < w ∧
      ∀ (K : Alphabet Q), K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
        u.Timed → ∀ ε : ℝ, 0 < ε →
        ∃ (I : Ports) (y : Net (alphabet W).clocked I A B)
          (he : Translation u y w d (min (ε / 2) 1)),
          (Y.issue hk y he.numbered he.timed (ε / 2)).Simulates u (Y.budget w d).increase
            (InputCompiler.copies W S w d).increase Y.rate ε := by
  let _ := h.sites
  let Y := h.library D hf hq
  obtain ⟨w, d, hw, all⟩ := (clocked_complete h.universal).libraries b
  refine ⟨Y.rate_pos, Y.rate_le, w, d, hw, ?_⟩
  intro K hK J A B _ _ u ht ε hε
  obtain ⟨I, y, he⟩ := translate (all K hK) u ht (by positivity : 0 < min (ε / 2) 1)
  exact ⟨I, y, he, Y.after_translation h (h.library_verified D hf hq hd) hk (by omega) he hε⟩

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
