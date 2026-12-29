/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.PulseFlux
import FTQCLean.Machine.Transport.WireCut

/-!
# Charging only uninterrupted links

Positions need only be correct at the endpoints of a pulse. Between
pulses we are free to keep each site at a fixed position until its next
interaction. If the site is dephased in the meantime the relocation costs
nothing. The facts below hold for every family of compatible trajectories.
-/

open Finset Symp FlatCircuit AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport

variable {A I : Type} [Fintype A] [DecidableEq A]
  {params : Params} {c : Conf A} {o : Op A}

local notation "Family" => I → Symp A F2

/-- Physical links for the CZs in an operation. -/
def contacts (p : A → Point) : Op A → List Link
  | .rydberg ps => pulseLinks p ps
  | _ => []

/-- Only the matching of each legal Rydberg pulse is prescribed.
All other operations allow arbitrary single-site instruments. -/
def matchingPairs : Op A → List (A × A)
  | .rydberg ps => ps
  | _ => []

theorem matchingPairs_links {params : Params} {c : Conf A} {o : Op A}
    (hv : (Machine params A).valid c o = true) {p : A → Point}
    (hp : ∀ i ∈ coupled o, p i = c.pos i) :
    pulseLinks p (matchingPairs o) = contacts c.pos o := by
  cases o with
  | rydberg ps =>
    simp only [Machine, validRydbergB, Bool.and_eq_true] at hv
    rw [coupled, interactions_rydberg (nodupB_sound hv.1.1)] at hp
    rw [matchingPairs, contacts, pulseLinks, pulseLinks]
    refine List.map_congr_left fun x hx => ?_
    rw [hp x.1 (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨x, hx, by simp⟩)),
      hp x.2 (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨x, hx, by simp⟩))]
  | _ => rfl

theorem contact_flux (hv : (Machine params A).valid c o = true) (U : Finset Point)
    {p : A → Point} (hp : ∀ i ∈ coupled o, p i = c.pos i)
    {v w : Family} (e : ∀ j, LabelPath ((Machine params A).emit c o) (v j) (w j)) :
    FormFlux (crossings (contacts c.pos o) U) (cutTable p U v) (cutTable p U w) := by
  by_cases ho : ∃ ps, o = .rydberg ps
  · obtain ⟨ps, rfl⟩ := ho
    have he := (matchingPairs_links hv hp).symm
    rw [he, matchingPairs]
    exact pulse_flux _ _ _ e
  have he : contacts c.pos o = [] ∧ czCount o = 0 := by
    cases o <;> simp_all [contacts, czCount]
  have hi := card_coupled hv
  rw [he.2, mul_zero, card_eq_zero] at hi
  have hh : cutTable p U v = cutTable p U w := by
    refine sum_congr rfl fun i _ => funext fun j => funext fun k => ?_
    exact (e j).site_eq (e k) (by rw [interactions_emit, hi]; exact notMem_empty i)
  rw [he.1, hh]
  exact .refl _

omit [DecidableEq A] in
private theorem move_flux (p q : A → Point) (U : Finset Point) (v : Family) :
    FormFlux (crossings (moveLinks p q) U) (cutTable p U v) (cutTable q U v) := by
  rw [crossings, sum_moveLinks, cutTable, cutTable, sites, sites, sum_filter, sum_filter]
  apply FormFlux.sum
  intro i _
  by_cases hp : p i ∈ U <;> by_cases hq : q i ∈ U <;>
    simp only [crosses, hp, hq, iff_self, not_true_eq_false, iff_false, false_iff,
      ite_true, ite_false]
  · exact .refl _
  · exact .one (fun j => z (v j) i) (fun j => x (v j) i) fun j k => by
      simp only [Pi.zero_apply, siteForm]
      abel
  · exact .one (fun j => x (v j) i) (fun j => z (v j) i) fun j k => by
      simp only [Pi.zero_apply, zero_add, siteForm]
  · exact .refl _

open scoped Classical in
/-- Endpoint of each charged link. Broken links have zero length. -/
noncomputable def intactEnd (B : MaskedLayer A) (L : List (MaskedLayer A)) (p q : A → Point)
    (i : A) : Point :=
  if B.mask i = 0 ∧ intactFuture L i then q i else p i

theorem wire_flux (p q : A → Point) (U : Finset Point) {B : MaskedLayer A}
    {L : List (MaskedLayer A)} {v w : Family}
    (hm : ∀ j i, B.mask i ≠ 0 → x (v j) i = 0)
    (ht : ∀ j, Trail L (v j) (w j)) :
    FormFlux (crossings (moveLinks p (intactEnd B L p q)) U) (cutTable p U v)
      (cutTable q U v) := by
  classical
  have hh (j : I) : v j ∈ back L ⊤ := by
    rw [← SetLike.mem_coe, ← origins_eq_back]
    exact ⟨w j, Submodule.mem_top, ht j⟩
  have he : cutTable q U v = cutTable (intactEnd B L p q) U v := by
    rw [cutTable, cutTable, sites, sites, sum_filter, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : B.mask i = 0 ∧ intactFuture L i
    · simp [intactEnd, h]
    have hz : (fun j k => siteForm i (v j) (v k)) = 0 := by
      refine funext fun j => funext fun k => ?_
      by_cases hj : B.mask i = 0
      · exact future_zero L ⊤ i (fun h' => h ⟨hj, h'⟩) ⟨_, hh j⟩ ⟨_, hh k⟩
      simp [siteForm, hm j i hj, hm k i hj]
    simp only [hz, ite_self]
  rw [he]
  exact move_flux _ _ _ _

end AtomArray.Transport
