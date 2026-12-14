/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.RecordedGram
/-!
# Effects of report-dependent quantum continuations

Retain the actual earlier report when taking the Heisenberg pullback of
a subsequent measurement or channel.
-/

open Matrix
namespace FTQCLean.RecordedKraus

variable {A B C F : Type} [Fintype B] [Fintype C] [DecidableEq F]

/-- Pull a report-dependent effect back through the Kraus
alternatives of that same report. Neither instrument needs to be
complete. -/
theorem onOutcome_reportEffect (T : KrausFamily A B) (report : T.Index → F)
    (next : F → KrausFamily B C) (f : F) :
    reportEffect (onOutcome T report next) (fun ks => report ks.1) f =
      ∑ k with report k = f, (T.op k)ᴴ * (next f).effect * T.op k := by
  simp only [reportEffect, Finset.sum_filter]
  change (∑ ks : Σ k : T.Index, (next (report k)).Index,
    if report ks.1 = f then
      ((next (report ks.1)).op ks.2 * T.op ks.1)ᴴ *
        ((next (report ks.1)).op ks.2 * T.op ks.1)
    else 0) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : report k = f
  · subst f
    simp only [ite_true, Matrix.conjTranspose_mul]
    rw [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_assoc]
  · simp [hk]

/-- Report weights remain unchanged when the continuation for this
particular report is trace preserving. Other reports need not use the
same channel or even have a complete continuation. -/
theorem onOutcome_reportEffect_of_isTP [DecidableEq B] (T : KrausFamily A B)
    (report : T.Index → F) (next : F → KrausFamily B C) (f : F) (hn : (next f).IsTP) :
    reportEffect (onOutcome T report next) (fun ks => report ks.1) f =
      reportEffect T report f := by
  rw [onOutcome_reportEffect, KrausFamily.isTP_iff_effect_eq_one.mp hn]
  simp only [Matrix.mul_one, reportEffect]

end FTQCLean.RecordedKraus
