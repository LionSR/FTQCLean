/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Synthesis

/-!
# Preparing and tracing a workspace around a synthesis

The approximation is compared only once, between the fixed
preparation and trace maps. The two end operations incur their
actual time, space and location costs.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Program

variable {X Y Z : Type} {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    {w t a b d : ℕ} {ε δ : ℝ}
variable [Fintype X] [Fintype Y] [Fintype Z]


omit [Fintype Z] in
theorem channel_seq (P : Program G L M) (R : Program G M N) :
    (P.seq R).channel.map = R.channel.map.comp P.channel.map := by
  apply LinearMap.ext
  intro T
  rw [LinearMap.comp_apply, ← KrausFamily.map_comp]
  rw [KrausFamily.map_apply, KrausFamily.map_apply]
  change (∑ i : R.net.ideal.Index × P.net.ideal.Index,
    let A := (R.net.ideal.op i.1 * P.net.ideal.op i.2).submatrix N.unpack.symm L.unpack.symm
    A * T * Aᴴ) = _
  apply Finset.sum_congr rfl
  intro i _
  have h := Matrix.submatrix_mul_equiv (R.net.ideal.op i.1) (P.net.ideal.op i.2)
    N.unpack.symm M.unpack.symm L.unpack.symm
  exact congrArg (fun A => A * T * Aᴴ) h.symm

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem frame_error (P : Program G L M) (R : Program G M N)
    {A B : Process Y Y} (h : Diamond (A - B) ε) (hp : 0 ≤ ε) :
    Diamond (R.channel.map.comp (A.comp P.channel.map) -
      R.channel.map.comp (B.comp P.channel.map)) ε := by
  rw [← LinearMap.comp_sub, ← LinearMap.sub_comp]
  have he := h.comp (Diamond.tp P.channel_tp) hp
  simpa only [one_mul, mul_one] using (Diamond.tp R.channel_tp).comp he zero_le_one

def charge (P : Program G L M) : ℕ := P.space + P.time + P.size

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem own_charge (P : Program G L M) : P.Within P.charge P.charge := by
  unfold charge
  constructor <;> omega

def cost (P : Program G L M) (R : Program G M N) (w : ℕ) : ℕ := P.charge + w + R.charge

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem Within.frame (P : Program G L M) (R : Program G M N)
    {T : Program G M M} (h : T.Within w (budget w d ε)) :
    ((P.seq T).seq R).Within (cost P R w) (budget (cost P R w) d ε) := by
  have hh := ((P.own_charge.mono (show P.charge ≤ cost P R w by unfold cost; omega)
      (budget_base _ d ε)).seq (h.mono (by unfold cost; omega) le_rfl)).seq
    (R.own_charge.mono (by unfold cost; omega) (budget_base _ d ε))
  simpa only [cost, budget, Nat.add_mul] using hh

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
