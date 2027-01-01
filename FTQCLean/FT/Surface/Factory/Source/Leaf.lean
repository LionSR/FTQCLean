/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Source.GrowthStage

/-!
# The complete law of a grown T input

A distance-two injection is a constant-size primitive. Its supplied
state is arbitrary on a fault and ideal otherwise. From there each
increase of distance executes a normalized pair of growth merges with
minimum-weight correction. The code test keeps a flag for rejection,
and the caller uses a zero patch on that event.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Expansion

open SurfaceGrowth SurfaceDelivery GateTeleportation

variable {K : ℕ}

abbrev History (K : ℕ) := (i : Fin K) → Lines i.val

noncomputable def grow : (K : ℕ) → History K → Process (PatchWord 1) (PatchWord (K + 1)) Unit
  | 0, _ => Process.ret _ ()
  | k + 1, F => (grow k (fun i => F i.castSucc)).thenDo (F (Fin.last k)).process

theorem grow_lands (F : History K) (ok : ∀ i, ¬ (F i).Bad) :
    (grow K F).Lands (magicPatch 1) (magicPatch (K + 1)) := by
  induction K with
  | zero =>
    rw [grow]
    exact Process.lands_ret _ _
  | succ k ih =>
    rw [grow]
    exact (ih (fun i => F i.castSucc) (fun i => ok i.castSucc)).comp
      ((F (Fin.last k)).correct (ok _))

theorem magic_ne (m : ℕ) : magicPatch m ≠ 0 := by
  intro he
  have h := congrFun he 0
  rw [magicPatch, enc_apply_zero, magicStateT_apply, Pi.zero_apply] at h
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (by positivity))
    (rect m m).ket0_zero_ne h

noncomputable def finished (F : History K) : Batch (PatchWord 1) (K + 1) :=
  ⟨(grow K F).Tape, fun _ => true, (grow K F).op, (grow K F).tp⟩

theorem finished_magic (F : History K) (ok : ∀ i, ¬ (F i).Bad) (r : (finished F).Tape) :
    Magic ((finished F).run (normalized (magicPatch 1)) r) := by
  change (grow K F).Tape at r
  obtain ⟨c, hc⟩ := grow_lands F ok r
  obtain ⟨d, hd⟩ := delivered_ketT (K + 1)
  change Magic ((grow K F).run _ r)
  rw [normalized, ite_eq_right (magic_ne _), Process.run_smul, hc, hd, smul_smul, smul_smul]
  exact ⟨_, rfl⟩

noncomputable def leaf (F : History K) (v : PatchWord 1 → ℂ) : Draw (Patch (K + 1)) :=
  (terminal (finished F) (normalized v) (normalized_mass v)).map
    fun s => s.getD (resetZero (K + 1))

theorem leaf_correct (F : History K) (ok : ∀ i, ¬ (F i).Bad) :
    (leaf F (magicPatch 1)).Ensures Patch.Perfect := by
  have h (r : (finished F).Tape) (_ : (finished F).value r = true) := finished_magic F ok r
  have a := terminal_safe _ _ (normalized_mass _) h
  have b := terminal_accepts _ _ (normalized_mass _) h (fun _ he => by cases he)
  intro t ht
  have h1 := a t ht
  have h2 := b t ht
  have aux (s : Option (Patch (K + 1))) (hs : Safe s) (hn : s ≠ none) :
      (s.getD (resetZero (K + 1))).Perfect := by
    cases s with
    | none => exact (hn rfl).elim
    | some p => exact hs _ rfl
  exact aux _ h1 h2

end Expansion

end LatticeSurgery.Seam.Parallel.Register.Factory
