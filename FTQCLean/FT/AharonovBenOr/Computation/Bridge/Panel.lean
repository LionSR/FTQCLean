/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Schedule

/-!
# One chosen hardware schedule for every input and observable
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

open Seam SignedClock

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

variable (g : Adapter Q (words E T)) (a : Adapter T (words X Q)) {Y : Alphabet T}

open Release

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r (J ⊕ grid B X))]
    [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X]
    (P : Book G S m) (R : Reader G S m)
    (u : Net G J start (grid Q (grid A X))) (p : Net G J (grid Q (grid A X)) (grid B X))
    {d' : Net G (sites m r (J ⊕ grid B X)) (region S r (grid B X)) (region S r (grid B X))}
    (x : Q)

variable [Fintype O] [DecidableEq O]

theorem panel_report (hr : RecoveryRange c v)
    (hg : G.Bounded k) (hn : limit n ≤ tolerance Q k (strength m w))
    (hm : (original (bankOut P r u (grid B X)) (receiving P r p) d').events.Nodup)
    (ha : (tail P R r (u.thenDo p)).body = some d')
    (Z : JointBackend (InputMap.alphabet (g.gates (menu G x))) Y n)
    (q : Z.compiler.Schedule (schedule g a P u p x r d') true)
    (b : Wire A T) (f : Wire B T → O)
    (h : StrongTests c v P R (front (chosenRun u x (a.load b) p))
      (Release.leaf J (grid B X)) w r)
    (hp : StrongTests c v P R (front p) (Release.leaf J (grid B X)) w r) :
    (panel g a P R u p x Z q).Gives b f
      ((chosenRun u x (a.load b) p).expected (f ∘ a.read)) Z.threshold
      (2 * amount m w r (Fintype.card (J ⊕ grid B X))) := by
  let _ : Nonempty Q := ⟨x⟩
  let _ := occupied (A := grid A X) (S := S) r
  let _ := Fintype.ofEquiv ((J ⊕ grid B X) × Address m r) (address m r (J ⊕ grid B X)).symm
  let z := cold P r u (grid B X) x
  let i := bankOut P r u (grid B X)
  let j := fromPin S (grid A X) r z
  let δ := tolerance Q k (strength m w)
  have hδ : 0 ≤ δ := (limit_pos n).le.trans hn
  have hb : δ ≤ Stored.ceiling := tolerance_small _ _ _
  have h₁ : δ ≤ 1 := by linarith [Stored.ceiling_le]
  have hu := prefix_once i (receiving P r p) d' hm
  obtain ⟨l, U, s, ht⟩ := probe g h hp ha z hg hu (fun _ => x) (f ∘ a.read)
  have hc : Converts (Selector.project z i hg hu) δ (strength m w) :=
    fun _ _ _ _ _ h₁ h₂ => projected_bound z i hg hu
      (memory_charge x _ hδ hb) hδ (strength_pos _ _).le (strength_le _ _) le_rfl h₁ h₂
  exact ht.deploy l s _ (slots_once m r (J ⊕ grid B X)) hc hδ h₁
    (finished_once _ _ _ _ hm) (hr.repeatedRead_tp _ _) (Net.expected_dist _ _)
    (recode g a j) (b ∘ pins E j) (recode_load g a j b) hn Z q

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
