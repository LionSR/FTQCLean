/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.EndpointPairing
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Rational odd-cut certificates for perfect pairings

An unrestricted vertex price is paid once at each defect. Every pairing
crosses each odd cut at least once. Summing the dual inequalities therefore
bounds every perfect pairing, including when some pairs are unreachable.
-/

namespace MatchingCertificate

open Finset

variable {V P : Type*} [DecidableEq V]

/-- Each vertex in the defect set occurs exactly once as an endpoint. -/
def Covers (D : Finset V) (ends : P → V × V) (ps : List P) : Prop :=
  (EndpointPairing.points ends ps).Nodup ∧ (EndpointPairing.points ends ps).toFinset = D

instance (D : Finset V) (ends : P → V × V) (ps : List P) : Decidable (Covers D ends ps) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Each matched pair joins two distinct defects. -/
theorem Covers.pair {D : Finset V} {ends : P → V × V} {ps : List P} (h : Covers D ends ps)
    {p : P} (hp : p ∈ ps) : (ends p).1 ∈ D ∧ (ends p).2 ∈ D ∧ (ends p).1 ≠ (ends p).2 := by
  classical
  have perm : (EndpointPairing.points ends ps).Perm
      ((ends p).1 :: (ends p).2 :: EndpointPairing.points ends (ps.erase p)) :=
    (List.perm_cons_erase hp).flatMap_right fun a => [(ends a).1,(ends a).2]
  have mem (v : V) : v ∈ D ↔
      v ∈ (ends p).1 :: (ends p).2 :: EndpointPairing.points ends (ps.erase p) := by
    rw [← h.2,List.mem_toFinset,perm.mem_iff]
  exact ⟨(mem _).mpr (by simp),(mem _).mpr (by simp),
    fun eq => (List.nodup_cons.mp (perm.nodup_iff.mp h.1)).1 (by simp [eq])⟩

structure Cut (V : Type*) where
  side : Finset V
  price : ℚ

structure Dual (V : Type*) where
  vertex : V → ℚ
  cuts : List (Cut V)

/-- Charge an edge crossing the cut in either direction. -/
def Cut.toll (c : Cut V) (a b : V) : ℚ :=
  if decide (a ∈ c.side) != decide (b ∈ c.side) then c.price else 0

def Dual.bound (d : Dual V) (a b : V) : ℚ :=
  d.vertex a + d.vertex b + (d.cuts.map (fun c => c.toll a b)).sum

/-- Sum of the vertex prices and one payment for each listed odd cut. -/
def Dual.objective (d : Dual V) (D : Finset V) : ℚ :=
  (∑ v ∈ D, d.vertex v) + (d.cuts.map Cut.price).sum

def Dual.validCuts (d : Dual V) (D : Finset V) : Prop :=
  ∀ c ∈ d.cuts, c.side ⊆ D ∧ c.side.card % 2 = 1 ∧ 0 ≤ c.price

instance (d : Dual V) (D : Finset V) : Decidable (d.validCuts D) :=
  inferInstanceAs (Decidable (∀ c ∈ d.cuts, _))

private theorem even_inside (S : Finset V) (ends : P → V × V) (ps : List P)
    (no : ∀ p ∈ ps, (ends p).1 ∈ S ↔ (ends p).2 ∈ S) :
    ((EndpointPairing.points ends ps).filter (· ∈ S)).length % 2 = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have e := no p (by simp)
    have h := ih (fun q hq => no q (List.mem_cons_of_mem _ hq))
    by_cases a : (ends p).1 ∈ S
    · have b := e.mp a
      simp only [EndpointPairing.points,List.flatMap_cons,List.cons_append,List.nil_append,
        List.filter_cons, a,b,decide_true,ite_true,List.length_cons] at h ⊢
      omega
    · have b := mt e.mpr a
      simpa [EndpointPairing.points,a,b] using h

/-- Each odd subset of the defects is crossed by a matched edge. -/
theorem crosses_odd {D S : Finset V} {ends : P → V × V} {ps : List P}
    (cover : Covers D ends ps) (sub : S ⊆ D) (odd : S.card % 2 = 1) :
    ∃ p ∈ ps, ¬ ((ends p).1 ∈ S ↔ (ends p).2 ∈ S) := by
  by_contra! no
  have h := even_inside S ends ps no
  let xs := (EndpointPairing.points ends ps).filter (· ∈ S)
  have eq : xs.toFinset = S := by
    ext v
    have mem : v ∈ EndpointPairing.points ends ps ↔ v ∈ D := by
      rw [← cover.2,List.mem_toFinset]
    simp [xs,mem, and_iff_right_of_imp (fun hv => sub hv)]
  have card := List.toFinset_card_of_nodup (cover.1.filter (fun v => decide (v ∈ S)))
  change xs.toFinset.card = xs.length at card
  change xs.length % 2 = 0 at h
  rw [eq] at card
  omega

private theorem cut_le {D : Finset V} {ends : P → V × V} {ps : List P}
    (cover : Covers D ends ps) (c : Cut V) (sub : c.side ⊆ D) (odd : c.side.card % 2 = 1)
    (pos : 0 ≤ c.price) : c.price ≤ (ps.map fun p => c.toll (ends p).1 (ends p).2).sum := by
  obtain ⟨p,hp,cross⟩ := crosses_odd cover sub odd
  have pay : c.toll (ends p).1 (ends p).2 = c.price := by
    by_cases ha : (ends p).1 ∈ c.side <;> by_cases hb : (ends p).2 ∈ c.side <;>
      simp_all [Cut.toll]
  obtain ⟨xs,ys,rfl⟩ := List.mem_iff_append.mp hp
  have nonneg (ls : List P) : 0 ≤ (ls.map fun q => c.toll (ends q).1 (ends q).2).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    unfold Cut.toll
    split <;> first | exact pos | exact le_rfl
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,pay]
  linarith [nonneg xs,nonneg ys]

omit [DecidableEq V] in
private theorem sum_points (price : V → ℚ) (ends : P → V × V) (ps : List P) :
    ((EndpointPairing.points ends ps).map price).sum =
      (ps.map fun p => price (ends p).1 + price (ends p).2).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change price (ends p).1 +
      (price (ends p).2 + ((EndpointPairing.points ends ps).map price).sum) =
      (price (ends p).1 + price (ends p).2) + _
    rw [ih,add_assoc]
    rfl

private theorem nodup_prices (price : V → ℚ) (xs : List V) (hn : xs.Nodup) :
    ∑ v ∈ xs.toFinset, price v = (xs.map price).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp hn
    simp [ne,ih nd]

/-- Weak duality uses only the perfect endpoint cover and the cut checks.
It places no sign restriction on a vertex price. -/
theorem objective_le {D : Finset V} {ends : P → V × V} {ps : List P} (cover : Covers D ends ps)
    (d : Dual V) (valid : d.validCuts D) :
    d.objective D ≤ (ps.map fun p => d.bound (ends p).1 (ends p).2).sum := by
  have cuts (cs : List (Cut V)) (ok : ∀ c ∈ cs, c.side ⊆ D ∧ c.side.card % 2 = 1 ∧ 0 ≤ c.price) :
      (cs.map Cut.price).sum ≤
        (ps.map fun p => (cs.map fun c => c.toll (ends p).1 (ends p).2).sum).sum := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      obtain ⟨sub,odd,pos⟩ := ok c (by simp)
      simpa only [List.map_cons,List.sum_cons,List.sum_map_add] using
        add_le_add (cut_le cover c sub odd pos) (ih fun k hk => ok k (List.mem_cons_of_mem _ hk))
  have vertices := (nodup_prices d.vertex _ cover.1).trans (sum_points d.vertex ends ps)
  rw [cover.2] at vertices
  simpa only [Dual.objective,Dual.bound,List.sum_map_add,vertices] using
    add_le_add (le_refl ((ps.map fun p => d.vertex (ends p).1 + d.vertex (ends p).2).sum))
      (cuts d.cuts valid)

end MatchingCertificate
