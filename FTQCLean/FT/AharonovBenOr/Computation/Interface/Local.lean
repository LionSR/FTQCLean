/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Replay
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Masks

/-!
# Compare every subdraw while retaining the same reference system
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {E : KrausFamily (Wire A Q) (Wire C T)} {D : KrausFamily (Wire F T) (Wire B Q)}
    {W Z : Alphabet T} {μ ε η δ : ℝ}
variable [DecidableEq J] [Fintype J] [DecidableEq I] [Fintype I] {Ω : Type} [Fintype Ω]
    {U : Finset I} {b : Net W J C F} {u : Net G L A B} {wire : I × Address m r → Option J}
    {t : Chain m w r U} {P : Implementation W Z s}

omit [Fintype J] in
theorem Respects.local_bound [Finite J] (h : Respects E D u b t wire) (hw : ReuseLE wire 1)
    (he : E.IsTP) (hd : D.IsTP) (ho : b.events.Nodup)
    {d : Hardware W J} (hq : d.Close (strength m w)) :
    Diamond (bridgeMap E D (b.run (fun _ => true) d).map - u.ideal.map)
      (2 * amount m w r (Fintype.card I)) := by
  let _ := Fintype.ofFinite J
  let T (x : J → Mode) := bridgeMap E D (b.run (enabled x) d).map
  have hc : Complete T (strength m w) :=
    (raw_complete ho hq (strength_pos _ _).le).transport he hd (strength_pos _ _).le
  have hp : ∀ s, t.coarse wire s = ∅ →
      ∀ a ⊆ s, T (mask (active J) a) = u.ideal.map := by
    intro s hs a ha
    refine h s hs _ ((b.run_supports (enabled (mask (active J) a)) d).widen ?_ ?_)
    · intro j hj
      have hh : j ∉ a := fun hj' => of_decide_eq_false hj (ha hj')
      simp [mask, enabled, hh]
    exact fun _ _ _ => rfl
  have hv := t.comparison _ hw T hc (Diamond.tp u.ideal_tp) hp
  have ha : enabled (active J) = fun _ => true := by
    funext j
    simp [enabled, active]
  unfold T at hv
  rwa [ha] at hv

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
