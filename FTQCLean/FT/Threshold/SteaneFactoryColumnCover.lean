/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneFactoryConsumed

/-! # From a consumed signed candidate to the original rectangle budget

The column assigned to a factory source is allowed to depend on its classical
history. Its physical address, EC edge, owner and flag never change. On a good
rectangle every retained half-round contains at most one charged address.
The spare's phase and measurement result remain in the branch operator.
-/

open Matrix Finset ExRecWiring Steane713.Syndrome Steane713.Syndrome.Wiring
open Steane713.Syndrome.PauliHistory Steane713.Syndrome.WaitHistory Steane713.Syndrome.Extraction

namespace Steane713.Ancilla.FactoryHistory

theorem active_label_source (h : HalfHistory) (a : Axis) (t : Pin) (j : Wire) :
    let b := h.half.backup
    j ∈ (pauli ((h.normalCheck a).labels t b)).support →
      j ∈ (pauli (h.extraction t b)).support ∨ j ∈ (h.reps b).support := by
  dsimp only
  by_cases external : j ∈ (pauli (h.extraction t h.half.backup)).support
  · exact fun _ => Or.inl external
  by_cases factory : j ∈ (h.reps h.half.backup).support
  · exact fun _ => Or.inr factory
  simp only [GenPauli.mem_support, not_or, not_not] at external factory
  intro hit
  by_cases eq : t = .convert
  · subst t
    cases a <;>
      simp [HalfHistory.normalCheck, Check.labels, compiled, atConversion, tilt, Labels.operator,
        signed, pauli, xz, Pauli.transversalHFun] at external hit <;> simp_all
  · simp [HalfHistory.normalCheck, Check.labels, compiled, eq, GenPauli.mem_support, external]
      at hit

variable {E : Type*} [DecidableEq E] {n : ℕ}

def LayoutHistory.normalized (h : LayoutHistory E n) : WaitHistory.History E n :=
  ⟨h.gates,fun e => normalizedEC (h.ec e)⟩

def LayoutHistory.column (h : LayoutHistory E n) : Wiring.Site E n → Wire
  | .inl (e,p,a,.factory _ _) => (h.ec e p a).selectedWire
  | x => siteColumn x

variable [Fintype E] (s : Schedule E n)

private theorem local_charge {h : LayoutHistory E n} (e : E) (p : Layout.ThreeRound.Position)
    (a : Axis) {t : Layout.Site} (ht : t ∈ (h.ec e p a).charged) :
    Sum.inl (e,p,a,t) ∈ h.path :=
  mem_filter.mpr ⟨mem_univ _,decide_eq_true ht⟩

private theorem gate_charge {h : LayoutHistory E n} {i : Fin n} {b : Bool} {j : Wire}
    (hit : j ∈ (pauli (h.gates i b)).support) : Sum.inr (i,j) ∈ h.path :=
  mem_filter.mpr ⟨mem_univ _,decide_eq_true ⟨b,hit⟩⟩

def localBudget (h : LayoutHistory E n) (Φ : Finset (Wiring.Site E n)) (i : Fin n) :=
  (Φ ∩ region s.wire (bad s.wire Φ) i).image h.column

private theorem physical_one {Φ : Finset (Wiring.Site E n)} {i : Fin n} (good : i ∉ bad s.wire Φ) :
    (Φ ∩ region s.wire (bad s.wire Φ) i).card ≤ 1 := by
  have := mt (flag_rule s.wire Φ i).mpr good
  omega

private theorem half_budget {h : LayoutHistory E n} {Φ : Finset (Wiring.Site E n)}
    (inside : h.path ⊆ Φ) {i : Fin n} (good : i ∉ bad s.wire Φ) {e : E}
    (keep : (s.wire e).retained (bad s.wire Φ) i) (p : Layout.ThreeRound.Position) (a : Axis) :
    (h.ec e p a).charged.card ≤ 1 := by
  have both (t) (hit : t ∈ (h.ec e p a).charged) :
      Sum.inl (e,p,a,t) ∈ Φ ∩ region s.wire (bad s.wire Φ) i :=
    mem_inter.mpr ⟨inside (local_charge e p a hit),(mem_region ..).mpr keep⟩
  apply card_le_one_iff.mpr
  intro x y hx hy
  have eq := card_le_one_iff.mp (physical_one s good) (both x hx) (both y hy)
  simpa using eq

private theorem wait_hit (v : HalfHistory) (k : WaitHistory.Clock) (j : Wire)
    (hit : j ∈ (pauli (v.waits k)).support) : k.site j ∈ v.charged := by
  apply mem_union_left
  apply mem_union_right
  exact mem_image.mpr ⟨(k,j),mem_filter.mpr ⟨mem_univ _,hit⟩,rfl⟩

private theorem external_hit (v : HalfHistory) (t : Pin) (b : Bool) (j : Wire)
    (hit : j ∈ (pauli (v.extraction t b)).support) : t.site b j ∈ v.charged := by
  apply mem_union_right
  exact mem_image.mpr ⟨(t,b,j),mem_filter.mpr ⟨mem_univ _,Or.inl hit⟩,rfl⟩

private theorem edge_budget {h : LayoutHistory E n} {Φ : Finset (Wiring.Site E n)}
    (inside : h.path ⊆ Φ) {i : Fin n} (good : i ∉ bad s.wire Φ) {e : E}
    (keep : (s.wire e).retained (bad s.wire Φ) i) :
    (h.normalized.ec e).activeColumns ⊆ localBudget s h Φ i := by
  intro j hj
  obtain ⟨p,a,hit⟩ := (mem_filter.mp hj).2
  let v := h.ec e p a
  have charge (t) (ht : t ∈ v.charged) (col : h.column (.inl (e,p,a,t)) = j) :
      j ∈ localBudget s h Φ i :=
    mem_image.mpr ⟨.inl (e,p,a,t),mem_inter.mpr ⟨inside (local_charge e p a ht),
      (mem_region ..).mpr keep⟩,col⟩
  rcases hit with ⟨k,hk⟩ | ⟨t,ht⟩
  · exact charge _ (wait_hit v k j hk) (by cases k <;> rfl)
  · rcases active_label_source v a t j ht with ext | anc
    · exact charge _ (external_hit v t v.half.backup j ext) (by cases t <;> rfl)
    · obtain ⟨same,l,_,hl⟩ := selected_charge (half_budget s inside good keep p a) anc
      exact charge (.factory _ l) hl same.symm

def original_cover (h : LayoutHistory E n) (Φ : Finset (Wiring.Site E n)) (inside : h.path ⊆ Φ) :
    ColumnCover s Φ h.normalized where
  edge e := (h.normalized.ec e).activeColumns
  localCols := localBudget s h Φ
  small _ good := card_image_le.trans (physical_one s good)
  retained _ good _ keep := edge_budget s inside good keep
  gate i _ b j hit := mem_image.mpr ⟨.inr (i,j),mem_inter.mpr ⟨inside (gate_charge hit),
    (mem_region ..).mpr (by simp [retained])⟩,rfl⟩
  canon e P := ((h.normalized.ec e).active_bounds P).1
  exit e P := ((h.normalized.ec e).active_bounds P).2

end Steane713.Ancilla.FactoryHistory
