/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Printer.Link

/-!
# A single time bound for printing and a charged physical open channel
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

theorem printed_open [Nonempty S] (h : P.LocalRule c.cut 1)
    (hp : P.Aligned D) (hs : P.Schedule a p) (hw : 1 ≤ a) (hb : 1 ≤ p) (hm : 1 ≤ m)
    (complete : ∀ (I : Type) (X Y : Ports) (z : Net G I X Y), Completed D z)
    (f : Adapter R (words Y Q)) (g : Adapter Q (words X T))
    (W : JointBackend (g.gates G) Z (accuracyIndex m 1))
    (N : Bank (f.gates K') G w d) (M : Printer K' Z)
    (hz : ∀ q', M.Halts q' (openFile f g N P W.compiler (installation (work w d) d) q'))
    (ht : u.Timed) (hx : Precision k ε) :
    let q := installation (work w d) d
    let r := rounds q k u.events.length
    let C := printedBill q (work w d) d p a m (Fintype.card X) W.width W.ticks W.slots Y
    let E := printedRegister q (work w d) d (Fintype.card S) (Fintype.card Y) (Fintype.card X)
    ∃ (I : Ports) (z : Rows Z I
        (grid (region S r (grid A Y)) X) (grid (region S r (grid B Y)) X)),
      OpenOutput M C E c f g u k r z W.threshold ε := by
  classical
  intro q r C E
  let e := reserve q k u.events.length
  have he : 0 < e := reserve_pos _ _ _
  let y := translated f N q u k
  have hu : Translation (f.expand u) y (work w d) d (min e 1) := by
    rw [show min e 1 = e from reserve_one _ _ _]
    exact front_estimate f N q u ht k
  have hd : r = PhysicalClock.depth 1 y.events.length (precision e) := by
    rw [precision, show min e 1 = e from reserve_one _ _ _]
    exact internal_depth f N u ht k
  exact link_open h hp hs hw hb hm complete f g W hu hd M _
    (hz (query u k)) (open_body f g N P q u k) hx

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
