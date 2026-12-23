/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.DataAccuracy

/-!
# Four separately prepared replacement blocks per native SUM

Each initial state is prepared by the five-block complementary factory
at the degree of the data in the current frame. The slots used for
the target's Fourier transformations are waits for the reserve. Faults
are selected from the very same draw as the syndrome copies and tails.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open PreparedFactory RecoveryFaultSets NativeSource

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool) (d : Parts I p)

def spareAt : Port I p → Source I p
  | .inl a => birth () f.points f.inj f.nz (f.seeds (!b))
      (allocation (f.seeds (!b)) a) (d.init a) (d.init_tp a)
  | .inr (.inl q) => NativeSource.swap () f.points f.inj f.nz (f.seeds (!b)) q
      (d.atSwap q) (d.atSwap_tp q)
  | .inr (.inr (.inl q)) => NativeSource.last () f.points f.inj f.nz (f.seeds (!b))
      (terminalTick q) (d.detector q) (d.detector_tp q)
  | .inr (.inr (.inr i)) =>
    proceed (f.start (!b)) ⟨(d.rotation i).Index, fun j => place i ((d.rotation i).op j)⟩
      (place_gram i _ (d.rotation_tp i))

def spare (S : Finset (Port I p)) : Source I p :=
  if h : S.Nonempty then
    if S.card = 1 then f.spareAt b d h.choose else d.damaged S
  else f.start (!b)

theorem spare_clean (a : (f.spare b d ∅).Label) :
    ∃ c : ℂ, (f.spare b d ∅).ket a =
      c • syndromeTarget (zeroLabelCode f.points f.nz
        (if b then 2 * f.degree else f.degree)).toAddSubgroup := by
  have he : f.spare b d ∅ = f.start (!b) := by simp [spare]
  have h (s : Source I p) (hs : s = f.start (!b)) (i : s.Label) :
      ∃ c : ℂ, s.ket i = c • f.precursor (!b) := by
    subst s
    exact fresh_ideal () f.points f.inj f.nz (f.seeds (!b)) (f.sourceDegree_lt (!b)) i
  have hb : f.sourceDegree (!b) = if b then 2 * f.degree else f.degree := by
    cases b <;> rfl
  rw [← hb]
  exact h _ he a

theorem spare_single (l : Port I p) : f.spare b d {l} = f.spareAt b d l := by
  have hn := singleton_nonempty l
  rw [spare, dite_eq_left hn, ite_eq_left (card_singleton l), mem_singleton.mp hn.choose_spec]

variable {w : Waits I p} {A : Type} [DecidableEq A] {t : ℕ}

abbrev StockClock (w : Waits I p) :=
  f.PhysicalClock w ⊕ (Bool × Bool × Port I p)

abbrev StockLedger (w : Waits I p) (t : ℕ) :=
  (Fin t × f.StockClock w) ⊕ Sensor I p ⊕ I

def stockClock (w : Waits I p) (t : ℕ) (u : Fin t) :
    f.StockClock w ↪ f.StockLedger w t :=
  ⟨fun v => .inl (u, v), fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩

def stockRead (w : Waits I p) (t : ℕ) :
    ReadClock I p (f.StockLedger w t) where
  quantum := ⟨fun u => .inr (.inl u), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  classical := ⟨fun u => .inr (.inr u), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

theorem stock_card (w : Waits I p) (t : ℕ) :
    Fintype.card (f.StockLedger w t) =
      Fintype.card (f.PhysicalLedger w t) + t * (4 * Fintype.card (Port I p)) := by
  have hh : Fintype.card (f.StockClock w) =
      Fintype.card (f.PhysicalClock w) + 4 * Fintype.card (Port I p) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
    ring
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hh, work_card,
    show Fintype.card (Sensor I p ⊕ I) = Fintype.card (Sensor I p) + Fintype.card I from
      Fintype.card_sum, sensor_count]
  ring

def core (c : f.StockClock w ↪ A) : f.PhysicalClock w ↪ A :=
  ⟨fun v => c (.inl v), fun _ _ h => Sum.inl.inj (c.injective h)⟩

def reservePart (c : f.StockClock w ↪ A) (j b : Bool) : Port I p ↪ A :=
  ⟨fun v => c (.inr (j, b, v)), fun _ _ h =>
    (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (c.injective h))).2).2⟩

/-- All device choices are local. Arbitrary complete multi-mark sources
are included for both the syndrome and the reserve blocks. -/
structure Station (w : Waits I p) where
  sources : Bool → Bool → I → Parts I p
  reserves : Bool → Bool → Parts I p
  remaining : f.Devices w

def activate (c : f.StockClock w ↪ A) (F : Finset A) (d : f.Station w) : f.Apparatus w where
  parts := d.sources
  reserves j b := f.spare b (d.reserves j b) (hits (f.reservePart c j b) F)
  rest := d.remaining

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
