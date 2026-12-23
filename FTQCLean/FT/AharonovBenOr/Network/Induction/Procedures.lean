/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.RepairLayer
import FTQCLean.FT.AharonovBenOr.Network.Induction.Threshold

/-!
# Deriving the substitution rule from one-level recovery and spread

For a preparation, the input is empty. For a gate, test the ideal
implementation on the code and test the singly damaged rectangle
only on the exact encoder. Both recovery passes are physical and
paid. The arbitrary-input rule follows, including every boundary
next to a nonsparse child.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {G : Alphabet Q} {m : ℕ} {S : Ports}

/-- A one-level recipe criterion. The final test is for one
correction and the gate on an exactly encoded input. The additional
correction is used only in proving full input coverage. -/
inductive Procedure (c : Coding Q S) (U : Space Q B A) : Stage G m S A B → Prop where
  | fresh (v : Stage G m S A B) (empty : IsEmpty A)
      (spread : ∀ h : Fin m → Bool, tally h ≤ 1 →
        c.cut.onCode c.encode U (grouping (v.path h))) :
      Procedure c U v
  | repaired (x y : Stage G m S A A) (v : Stage G m S A B)
      (first : Repair c x) (second : Repair c y)
      (ideal : c.cut.onCode c.encode U (grouping (v.path (fun _ => false))))
      (spread : ∀ h : Fin m → Bool, tally h ≤ 1 →
        c.cut.onCode c.encode U (grouping ((y.thenDo v).path h))) :
      Procedure c U (x.thenDo (y.thenDo v))

variable {P : Book G S m} {c : Coding Q S} {U : Space Q B A}

theorem Procedure.local_inclusion {u : Stage G m S A B} (hu : Procedure c U u)
    (hd : u.events.Nodup) (h : Fin m → Bool) (ht : tally h ≤ 1) :
    grouping (u.path h) ≤ c.cut.full.through (Clean A) (Clean B) U := by
  cases hu with
  | fresh v empty spread => exact from_empty empty c.gram (spread h ht)
  | repaired x y v first second ideal spread =>
    rcases Net.one_window_clear x (y.thenDo v) hd h ht with hx | hv
    · change grouping (serial ((y.thenDo v).path h) (x.path h)) ≤ _
      rw [x.path_clear hx]
      exact (grouping_serial _).trans (from_clean_prefix c.gram (spread h ht) first.quiet)
    change grouping (serial ((y.thenDo v).path h) (x.path h)) ≤ _
    rw [Net.path_clear _ hv]
    exact (grouping_serial _).trans
      ((serial_mono (grouping_serial _) le_rfl).trans
        (from_clean_body c.gram ideal second.quiet (first.noisy h ht)))

/-- One local computation per symbol suffices. No fault history
of any larger circuit occurs among the hypotheses. -/
def Procedures (P : Book G S m) (c : Coding Q S) : Prop :=
  ∀ g, Procedure c (alphabetSpace G g) (P.recipe g)

theorem Procedures.local_rule {w p : ℕ} (h : Procedures P c) (hs : P.Schedule w p) :
    P.LocalRule c.full.cut 1 :=
  fun g flag => (h g).local_inclusion (hs.once g) flag

open PhysicalClock

/-- The positive stochastic result for the two-pass variant.
The rate is independent of the source, the requested precision
and the local stochastic law. -/
theorem Procedures.threshold {w p : ℕ} {J O : Type}
    [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (h : Procedures P c) (hs : P.Schedule w p) (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (u : Net G J start B) (hu : u.Simple) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) (μ : ℕ) :
    let r := depth 1 u.events.length ε
    0 < cap m 1 ^ μ ∧ P.Overhead w p 1 ε r u ∧
    ∀ (L Ω : Type) [Fintype L] [DecidableEq L] [Fintype Ω]
      (wire : J × Address m r → Option L), ReuseLE wire μ →
      ∀ (law : FaultRecordLaw L Ω), (∀ a, law.rates a ≤ cap m 1 ^ μ) →
      ∀ (d : Finset L × Ω → Hardware G (sites m r J)),
        IsProbDist (P.average c.full r u f wire law d) ∧
          statDist (P.average c.full r u f wire law d) (u.expected f) ≤ ε :=
  (h.local_rule hs).stochastic_threshold hs hw hp hm (by decide) u hu hn ht f hε μ

end

end FTQCLean.AharonovBenOr.LevelReduction
