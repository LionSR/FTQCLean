/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneFactoryHalfHistory
import FTQCLean.FT.Threshold.SteaneWaitReduction

/-! # Physical charges in the factory-history instrument

The charge set is formed before Clifford propagation. A normalized candidate
or verifier word can cover several columns even when just one gate was hit.
The original joint history law and successor-dependent witnesses use these
physical addresses.
-/

open Matrix Finset ExRecWiring Steane713.Syndrome Steane713.Syndrome.Wiring
open Steane713.Syndrome.PauliHistory Steane713.Syndrome.WaitHistory

namespace Steane713.Ancilla.FactoryHistory

def History.live (h : History) (t : Tick) (b : Bool) (j : Wire) : Prop :=
  (h.value t b).1 j ≠ 0 ∨ (h.value t b).2 j ≠ 0 ∨ h.phase t b j ≠ 0

instance (h : History) (t : Tick) (b : Bool) (j : Wire) : Decidable (h.live t b j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def History.charged (h : History) : Finset Location :=
  (univ.filter fun p : Tick × Bool × Wire => h.live p.1 p.2.1 p.2.2).image
    (fun p => site p.2.1 p.2.2 p.1)

theorem charge_iff (h : History) (l : Location) :
    l ∈ h.charged ↔ ∃ t b j, h.live t b j ∧ site b j t = l := by
  simp [History.charged]

theorem inactive_pin (h : History) (t : Tick) (b : Bool) (j : Wire)
    (outside : site b j t ∉ h.charged) :
    Extraction.localPauli (h.value t b) (h.phase t b) j = 1 := by
  have off : ¬ h.live t b j := fun hit => outside ((charge_iff h _).mpr ⟨t,b,j,hit,rfl⟩)
  simp only [History.live, not_or, not_not] at off
  ext x y
  simp [Extraction.localPauli, localMatrix, off.1, off.2.1, off.2.2, Matrix.one_apply]

/-- All possible input words of a history are already covered by the old
extraction labels or by one of the two addressed physical factory circuits. -/
theorem all_sites (s : Layout.Site) :
    s ∈ Extraction.covered ∨ ∃ attempt b j t, s = .factory attempt (site b j t) := by
  cases s with
  | factory b l =>
    obtain ⟨v,j,t,h⟩ := covers_factory l
    exact Or.inr ⟨b,v,j,t,congrArg (Layout.Site.factory b) h.symm⟩
  | factoryWait k j => exact Or.inl ((Extraction.coverage _).mpr ⟨.wait (.factory k) j,rfl⟩)
  | enabled j => exact Or.inl ((Extraction.coverage _).mpr ⟨.extraction .gateData false j,rfl⟩)
  | enabledSpareWait j =>
    exact Or.inl ((Extraction.coverage _).mpr ⟨.extraction .spare false j,rfl⟩)
  | convert t j =>
    apply Or.inl ((Extraction.coverage _).mpr ?_)
    cases t with
    | data => exact ⟨.wait .convert j,rfl⟩
    | candidate b => exact ⟨.extraction .convert b j,rfl⟩
  | read t j =>
    apply Or.inl ((Extraction.coverage _).mpr ?_)
    cases t with
    | data => exact ⟨.wait .read j,rfl⟩
    | candidate b => exact ⟨.extraction .readout b j,rfl⟩
  | disabledWait t j =>
    apply Or.inl ((Extraction.coverage _).mpr ?_)
    cases t with
    | data => exact ⟨.wait .disabled j,rfl⟩
    | candidate b => exact ⟨.extraction .disabled b j,rfl⟩

/-- Six half-rounds add exactly 2,808 internal slots to the earlier 1,344.
Each new address is a pin of one of the actual two scheduled factories. -/
theorem factory_extension :
    6 * Extraction.covered.card = 1344 ∧ 6 * (univ \ Extraction.covered).card = 2808 ∧
    ∀ s ∈ univ \ Extraction.covered,
      ∃ attempt b j t, s = Layout.Site.factory attempt (site b j t) := by
  refine ⟨by rw [Extraction.address_counts.2.1], by rw [Extraction.address_counts.2.2], ?_⟩
  intro s hs
  exact (all_sites s).resolve_left (mem_sdiff.mp hs).2

private def factoryHit (h : HalfHistory) : Layout.Site → Bool
  | .factory b l => decide (l ∈ (h.attempts b).charged)
  | _ => false

def HalfHistory.charged (h : HalfHistory) : Finset Layout.Site :=
  (univ.filter fun s => factoryHit h s = true) ∪
  ((univ.filter fun p : WaitHistory.Clock × Wire =>
    p.2 ∈ (pauli (h.waits p.1)).support).image fun p => p.1.site p.2) ∪
  ((univ.filter fun p : Extraction.Pin × Bool × Wire =>
    p.2.2 ∈ (pauli (h.extraction.value p.1 p.2.1)).support ∨
      h.extraction.phase p.1 p.2.1 p.2.2 ≠ 0).image fun p => p.1.site p.2.1 p.2.2)

theorem factory_only_charges (attempts : Bool → History) (s : Layout.Site) :
    s ∈ (HalfHistory.mk attempts 0 0).charged ↔
      ∃ b l, s = .factory b l ∧ l ∈ (attempts b).charged := by
  have val : (0 : Extraction.Labels).value = 0 := rfl
  have ph : (0 : Extraction.Labels).phase = 0 := rfl
  simp only [HalfHistory.charged, mem_union, mem_filter, mem_univ, true_and, mem_image, val, ph]
  cases s <;> simp [factoryHit, GenPauli.support, pauli, xz, Symp.support]

structure LayoutHistory (E : Type*) (n : Nat) where
  gates : Fin n → Bool → Label
  ec : E → Layout.ThreeRound.Position → Axis → HalfHistory

def LayoutHistory.hit {E : Type*} {n : Nat} (h : LayoutHistory E n) : Wiring.Site E n → Bool
  | .inl (e,p,a,l) => decide (l ∈ (h.ec e p a).charged)
  | .inr (i,j) => decide (∃ b, j ∈ (pauli (h.gates i b)).support)

def LayoutHistory.path {E : Type*} [Fintype E] [DecidableEq E] {n : Nat}
    (h : LayoutHistory E n) : Finset (Wiring.Site E n) := univ.filter fun s => h.hit s = true

variable {E : Type*} [Fintype E] [DecidableEq E] {n : Nat} (s : Schedule E n)

/-- A supplied fault set can also charge an identity insertion. It is used
verbatim for the disjoint witnesses, including all multi-record histories. -/
theorem original_witnesses (h : LayoutHistory E n) (extra : Finset (Wiring.Site E n)) :
    let Φ := h.path ∪ extra
    ∃ g : Fin n → Finset (Wiring.Site E n),
      (∀ i ∈ bad s.wire Φ, g i ⊆ Φ ∩ region s.wire (bad s.wire Φ) i ∧ (g i).card = 2) ∧
      ∀ i ∈ bad s.wire Φ, ∀ j ∈ bad s.wire Φ, i ≠ j → Disjoint (g i) (g j) :=
  owned_witness s.wire _

variable {I : Type*} [Fintype I]

/-- Sum the original probabilities at their physical paths, allowing identity
faults named by the noise process. No verifier or candidate record enters the
map from histories to paths. -/
def pathLaw (h : I → LayoutHistory E n) (extra : I → Finset (Wiring.Site E n))
    (w : I → ℝ) (Φ : Finset (Wiring.Site E n)) : ℝ :=
  ∑ i with (h i).path ∪ extra i = Φ, w i

theorem original_rate (h : I → LayoutHistory E n) (extra : I → Finset (Wiring.Site E n))
    (w : I → ℝ) {q : ℝ} (noise : IsLocalStochastic (pathLaw h extra w) (fun _ => q))
    (T : Finset (Fin n)) :
    ∑ i with T ⊆ bad s.wire ((h i).path ∪ extra i), w i ≤
      ∏ i ∈ T, ((4152 * ((s.ports i).arity + (s.kept T i).card) + 7).choose 2 : ℝ) * q ^ 2 := by
  have bound := s.selected_rate noise T
  unfold pathLaw at bound
  rw [sum_fiberwise_eq_sum_filter] at bound
  simpa only [mem_filter, mem_univ, true_and] using bound

end Steane713.Ancilla.FactoryHistory
