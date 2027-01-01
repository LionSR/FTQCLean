/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit

/-!
# The locations of a simulating program

The simulation `FT(C)` of a program replaces every location by its gadget followed by the error
correction gadgets of its outgoing links (Gottesman, Definition 10.6). The labels of the resulting
locations are pairwise distinct and exhaust the sites (`CSSTower.Blocks.nodup_ft`,
`CSSTower.Blocks.mem_ft`). This does not depend on the code or on the gadgets, only on the labels
of one gadget and of one error correction (`CSSTower.Blocks`).
-/

namespace CSSTower

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- The gadgets of a simulation of the program `P`, with their labels: `ec k` is the error
correction of the link `k` and `gad x` the gadget of the location `x`. -/
structure Blocks (P : List (L × Op Q)) (Le Lg O : Type) where
  /-- The error correction of a link. -/
  ec : BitTower.Link (skel P) →
    List (DagExRec.Site (Loc := L) (BitTower.Link (skel P)) Le (fun _ => Lg) × O)
  /-- The gadget of a location. -/
  gad : L × Op Q → List (DagExRec.Site (Loc := L) (BitTower.Link (skel P)) Le (fun _ => Lg) × O)
  /-- The labels of an error correction. -/
  ecLabels : List Le
  /-- The labels of a gadget. -/
  gadLabels : List Lg
  ec_fst : ∀ k, (ec k).map Prod.fst = ecLabels.map (DagExRec.Site.ec k)
  gad_fst : ∀ x, (gad x).map Prod.fst = gadLabels.map (DagExRec.Site.gad x.1)
  nodup_ecLabels : ecLabels.Nodup
  nodup_gadLabels : gadLabels.Nodup
  mem_ecLabels : ∀ e, e ∈ ecLabels
  mem_gadLabels : ∀ g, g ∈ gadLabels

namespace Blocks

variable {P : List (L × Op Q)} {Le Lg O : Type} (B : Blocks P Le Lg O)

/-- The error corrections of the outgoing links of the location `l`, on its qubits `qs`. -/
def ecs (l : L) (qs : List Q) :
    List (DagExRec.Site (Loc := L) (BitTower.Link (skel P)) Le (fun _ => Lg) × O) :=
  qs.flatMap fun q => if h : BitTower.IsLink (skel P) (l, q) then B.ec ⟨(l, q), h⟩ else []

/-- The part of the simulation replacing the location `x`. -/
def block (x : L × Op Q) :
    List (DagExRec.Site (Loc := L) (BitTower.Link (skel P)) Le (fun _ => Lg) × O) :=
  B.gad x ++ B.ecs x.1 x.2.supp

/-- The location of the program whose block a site belongs to. -/
def owner : DagExRec.Site (Loc := L) (BitTower.Link (skel P)) Le (fun _ => Lg) → L
  | Sum.inl (k, _) => k.val.1
  | Sum.inr ⟨j, _⟩ => j

theorem mem_ecs {l : L} {qs : List Q}
    {s : DagExRec.Site (Loc := L) (BitTower.Link (skel P)) Le fun _ => Lg} :
    s ∈ (B.ecs l qs).map Prod.fst ↔
      ∃ k e, k.val.1 = l ∧ k.val.2 ∈ qs ∧ s = DagExRec.Site.ec k e := by
  rw [ecs, List.map_flatMap, List.mem_flatMap]
  constructor
  · rintro ⟨q, hq, h⟩
    by_cases hl : BitTower.IsLink (skel P) (l, q)
    · rw [dite_eq_left hl, B.ec_fst] at h
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
      exact ⟨_, e, rfl, hq, rfl⟩
    · rw [dite_eq_right hl] at h
      simp at h
  · rintro ⟨⟨⟨l', q⟩, hk⟩, e, rfl, hq, rfl⟩
    refine ⟨q, hq, ?_⟩
    rw [dite_eq_left hk, B.ec_fst]
    exact List.mem_map_of_mem (B.mem_ecLabels e)

theorem nodup_ecs (l : L) {qs : List Q} (hqs : qs.Nodup) : ((B.ecs l qs).map Prod.fst).Nodup := by
  have hm : ∀ q s, s ∈ (B.ecs l [q]).map Prod.fst → ∃ k e, k.val = (l, q) ∧
      s = DagExRec.Site.ec k e := fun q s h => by
    obtain ⟨k, e, h1, h2, h3⟩ := B.mem_ecs.mp h
    exact ⟨k, e, Prod.ext h1 (List.mem_singleton.mp h2), h3⟩
  simp only [ecs, List.flatMap_singleton] at hm
  rw [ecs, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun q _ => ?_, List.Nodup.pairwise_of_forall_ne hqs fun q _ q' _ hne s hs hs' => ?_⟩
  · by_cases hl : BitTower.IsLink (skel P) (l, q)
    · rw [dite_eq_left hl, B.ec_fst]
      exact B.nodup_ecLabels.map fun _ _ h => (DagExRec.Site.ec_injective2 h).2
    · rw [dite_eq_right hl]
      simp
  · obtain ⟨k, c, hk, rfl⟩ := hm q s hs
    obtain ⟨k', c', hk', he⟩ := hm q' _ hs'
    obtain rfl := (DagExRec.Site.ec_injective2 he).1
    exact hne (congrArg Prod.snd (hk.symm.trans hk'))

theorem nodup_block (x : L × Op Q) : ((B.block x).map Prod.fst).Nodup := by
  rw [block, List.map_append, B.gad_fst, List.nodup_append]
  refine ⟨B.nodup_gadLabels.map (DagExRec.Site.gad_injective x.1), B.nodup_ecs x.1 x.2.supp_nodup,
    fun a ha b hb => ?_⟩
  obtain ⟨k, c, -, -, rfl⟩ := B.mem_ecs.mp hb
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
  exact (DagExRec.Site.ec_ne_gad (Lg := fun _ : L => Lg) k c x.1 g).symm

theorem owner_of_mem_block {x : L × Op Q}
    {s : DagExRec.Site (Loc := L) (BitTower.Link (skel P)) Le fun _ => Lg}
    (h : s ∈ (B.block x).map Prod.fst) : owner s = x.1 := by
  rw [block, List.map_append, B.gad_fst, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp h
    rfl
  · obtain ⟨k, a, hk, -, rfl⟩ := B.mem_ecs.mp h
    exact hk

/-- **The locations of the simulation are pairwise distinct.** -/
theorem nodup_ft (hP : (P.map Prod.fst).Nodup) : ((P.flatMap B.block).map Prod.fst).Nodup := by
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => B.nodup_block x, ?_⟩
  have hpw : P.Pairwise fun x y => x.1 ≠ y.1 := List.pairwise_map.mp hP
  refine hpw.imp fun {x y} hne s hs hs' => hne ?_
  rw [← B.owner_of_mem_block hs, ← B.owner_of_mem_block hs']

/-- **Every site is a location of the simulation.** -/
theorem mem_ft (hc : ∀ l : L, l ∈ P.map Prod.fst)
    (s : DagExRec.Site (Loc := L) (BitTower.Link (skel P)) Le fun _ => Lg) :
    s ∈ (P.flatMap B.block).map Prod.fst := by
  rw [List.map_flatMap, List.mem_flatMap]
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · obtain ⟨ins, hmem, hq⟩ := BitTower.exists_of_mem_outs k.property.1
    obtain ⟨⟨l', op⟩, hmem', he⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [Op.supp_toBit] at hq
    refine ⟨(k.val.1, op), hmem', ?_⟩
    rw [block, List.map_append, List.mem_append]
    exact .inr (B.mem_ecs.mpr ⟨k, e, rfl, hq, rfl⟩)
  · obtain ⟨⟨j', op⟩, hmem, rfl⟩ := List.mem_map.mp (hc j)
    refine ⟨(j', op), hmem, ?_⟩
    rw [block, List.map_append, B.gad_fst, List.mem_append]
    exact .inl (List.mem_map_of_mem (B.mem_gadLabels g))

end Blocks

end CSSTower
