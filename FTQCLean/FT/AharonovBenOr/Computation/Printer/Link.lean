/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Printer.Machine

/-!
# Relate a logical translation and its printed spelling to the same physical rows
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

open PhysicalClock Entrance CircuitCode

variable {P : Book G S m} {c : Coding Q S} {D : Companion G}
    {ε : ℝ} {a p : ℕ} {K' : Alphabet R} {u : Net K' J A B} {Z : Alphabet T}

open FinitePrecision.BitTime Turing

theorem link_open [Nonempty S] (h : P.LocalRule c.cut 1)
    (hp : P.Aligned D) (hs : P.Schedule a p) (hw : 1 ≤ a) (hb : 1 ≤ p) (hm : 1 ≤ m)
    (complete : ∀ (I : Type) (X Y : Ports) (z : Net G I X Y), Completed D z)
    (f : Adapter R (words Y Q)) (g : Adapter Q (words X T))
    (W : JointBackend (g.gates G) Z (accuracyIndex m 1))
    {q : ℕ} [Fintype L] {y : Net G L (grid A Y) (grid B Y)}
    (hu : Translation (f.expand u) y w d (min (reserve q k u.events.length) 1))
    (hd : r = PhysicalClock.depth 1 y.events.length (precision (reserve q k u.events.length)))
    (M : Printer K' Z) (l : List (Token (g.gates G).Symbol))
    (hz : M.Halts (query u k) (expandFile W.compiler l))
    (hv : Spells (g.expand (P.compile r y))
      (hardwareOrder Y S X r A) (hardwareOrder Y S X r B) l)
    (hx : Precision k ε) :
    let C := printedBill q w d p a m (Fintype.card X) W.width W.ticks W.slots Y
    let E := printedRegister q w d (Fintype.card S) (Fintype.card Y) (Fintype.card X)
    ∃ (I : Ports) (z : Rows Z I
        (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)),
      OpenOutput M C E c f g u k r z W.threshold ε := by
  classical
  intro C E
  let e := reserve q k u.events.length
  have he : 0 < e := reserve_pos _ _ _
  have ho : P.Overhead a p 1 (precision e) r y := by
    rw [hd]
    exact hs.overhead hw hb hm Nat.one_pos _ y hu.numbered hu.timed
  obtain ⟨I, z, ⟨j, hj⟩, hsp, htt, hl, hh⟩ :=
    deploy_open h hp (complete _ _ _ y) ho.timed ho.once g W
  have hb' := source_bill hu he hw hb hm ho
  have hc := original_bill (a := f) (u := u) (target_bill hb' he hsp htt hl) he
  refine ⟨I, z, ⟨_, hz, _, ?_, hj⟩, bill hc hx.positive hx.efficient,
    printed_width hu hx hd X, ?_⟩
  · exact (expand_file W.compiler hv).index j
  refine (hh.move hu.close ?_).adapt (injectDigits_tp f A) (readDigits_tp f B)
    (digit_source f u) hx.positive.le
  rw [← hu.numbered.count, reserve_one]
  exact printed_radius hx q _ hd

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
