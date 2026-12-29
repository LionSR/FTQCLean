/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorCopies
import FTQCLean.Stabilizer.Hilbert.FlaggedErrors
import FTQCLean.Codes.Quantum.SurfaceCodes

/-!
# Exact separations of arbitrary size for every error radius

Start with independent copies of a distance-`d` one-qubit code.
The flags eliminate all protected pairs of the input at weight
`2*e+q`. The error space at radius `e` protects exactly one qubit
per original copy at weight `q`. This holds whenever `2*e+q < d`
and there are more copies than errors. The explicit family uses
the rotated surface codes already in the library. Its additional
checks are long.
-/

open Symp.Repetition

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e b g q d : ℕ}

-- The register is a sum and product of finite types including a function space.
set_option synthInstance.maxSize 1024

/-- The signed checks differ, but every coherent error space from
radius `e` on is identical. The protected counts on the two codes
are zero and `g`, and the common error space protects exactly `g` qubits. -/
structure ErrorSeparation (T R : StabCode ι) (e q g : ℕ) : Prop where
  /-- The smaller code adds constraints. -/
  le : R ≤ T
  /-- Erasing the added checks preserves all indicated error balls. -/
  same : ∀ r, e ≤ r → T.errorSpace r = R.errorSpace r
  /-- No pair survives in the smaller code at the shifted weight. -/
  zero : T.distanceQubits (2 * e + q) = 0
  /-- Exactly `g` pairs survive in the larger code. -/
  full : R.distanceQubits (2 * e + q) = g
  /-- Exact protected dimension of the shared ball. -/
  exact : ∀ K, (T.errorSpace e).Protects q K ↔ K ≤ 2 ^ g

/-- The separation holds for every choice of a one-qubit starting code. -/
theorem exists_errorSeparation_of_code {S : StabCode ι} (hk : S.numLogical = 1)
    (hd : S.DistGE d) (hm : 2 * e + q < d) (he : 0 < e) (hq : 0 < q)
    (hg : e < g) (hb : g ≤ e * b) :
    ∃ T R : StabCode (Site (ι × Fin g) (Index (Fin e) (Fin b))),
      T.rank = R.rank + e * b ∧ T.ErrorSeparation R e q g := by
  let C := S.copies (Fin g)
  have hc : C.numLogical = g := by rw [show C = _ from rfl, numLogical_copies, hk]; simp
  have hd' : C.DistGE (2 * e + q + 1) := fun P hp hw =>
    hd.copies (Fin g) P hp (hw.trans_le hm)
  have hf : C.distanceQubits (2 * e + q) = g := distanceQubits_eq_iff.2 hd' |>.trans hc
  have hs : C.errorSeed {P | P.weight ≤ e} = C :=
    errorSeed_copies S (by simpa using hg)
  obtain ⟨T, R, hle, hr, hR, hT, heq, hp⟩ :=
    C.exists_equal_errorSpaces (μ := Fin e) (κ := Fin b) (by simpa [hc] using hb)
  refine ⟨T, R, by simpa using hr, hle, fun r h => heq r (by simpa using h), hT _ (by omega)
    (by rw [Fintype.card_fin]; omega), (hR _ (by omega)).trans hf, fun K => ?_⟩
  rw [hp e q K (Fintype.card_fin _).le (by omega) hq, protects_errorSpace_iff_seed hq, hs, hf]

/-- The smallest odd integer strictly greater than `2*e+q`. -/
def flagDistance (e q : ℕ) := 2 * (e + (q + 1) / 2) + 1

/-- `g` surface-code blocks, with `e` slots of `b` bits. -/
abbrev FlagRegister (e q g b : ℕ) :=
  Site ((Fin (flagDistance e q) × Fin (flagDistance e q)) × Fin g) (Index (Fin e) (Fin b))

theorem card_flagRegister (e q g b : ℕ) :
    Fintype.card (FlagRegister e q g b) =
      g * flagDistance e q ^ 2 * (2 * e * 2 ^ b + 1) + e * 2 ^ b := by
  simp only [FlagRegister, Site, Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
    Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

/-- **Arbitrarily large exact gaps at any fixed radius and local weight.**
With `b = ⌈g/e⌉`, the length is of order `g * 2^(g/e)` for fixed `e,q`. -/
theorem exists_errorSeparation (he : 0 < e) (hq : 0 < q) (hg : e < g) (hb : g ≤ e * b) :
    ∃ T R : StabCode (FlagRegister e q g b),
      T.rank = R.rank + e * b ∧ T.ErrorSeparation R e q g := by
  let m := e + (q + 1) / 2
  have hd : (rotatedSurfaceCode m).toStabCode.DistGE (2 * m + 1) := by
    rw [← le_distance_iff, rotatedSurfaceCode_distance]
    simp
  exact exists_errorSeparation_of_code (rotatedSurfaceCode_numLogical m) hd
    (by unfold m; omega) he hq hg hb

end StabCode
