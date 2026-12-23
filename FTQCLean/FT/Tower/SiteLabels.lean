/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.MultiBlock

/-!
# The locations of a fault-tolerant simulation

The simulation `FT(C)` of Definition 10.6 replaces every location of a circuit by its gadget,
followed by the EC gadgets of its outgoing links. Its locations are the sites of the wiring of the
circuit (`DagExRec.Site`): the pairs of a link and a location of the EC gadget, and the pairs of a
location and a location of its gadget. This file proves, for any code and any gadgets, that the
program of `FT(C)` contains every site exactly once.

The links are given as pairs `(l, q)` satisfying a predicate `r` (the qubit `q` of the location `l`
is used again), the EC gadget of the link `k` is a program `ec k` with the labels `Site.ec k e`,
`e` in the list `es`, and the gadget of the location `x` is a program with the labels
`Site.gad x.1 g`, `g` in the list `gs x`.

## Main definitions

* `DagExRec.trailingECs`: the EC gadgets of the outgoing links of a location.

## Main statements

* `DagExRec.mem_trailingECs`, `DagExRec.nodup_trailingECs`: the labels of these gadgets.
* `DagExRec.nodup_block`, `DagExRec.owner_of_mem_block`: the labels of the part of `FT(C)` that
  replaces one location.
* `DagExRec.nodup_compiled`, `DagExRec.mem_compiled`: every site is the label of exactly one
  location of `FT(C)`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Definition 10.6 and Section 14.2.
-/

namespace DagExRec

variable {L Q O E : Type} {Lg : L → Type} {r : L × Q → Prop} [DecidablePred r]

/-- The EC gadgets of the outgoing links of the location `l`, on its qubits `qs`. -/
def trailingECs (ec : {p // r p} → List (Site {p // r p} E Lg × O)) (l : L) (qs : List Q) :
    List (Site {p // r p} E Lg × O) :=
  qs.flatMap fun q => if h : r (l, q) then ec ⟨(l, q), h⟩ else []

variable {ec : {p // r p} → List (Site {p // r p} E Lg × O)} {es : List E}
  (hec : ∀ k, (ec k).map Prod.fst = es.map (Site.ec k))
include hec

/-- The labels of the trailing EC gadgets of `l` on the qubits `qs`: the EC locations of the links
from `l` on these qubits. -/
theorem mem_trailingECs {l : L} {qs : List Q} {s : Site {p // r p} E Lg} :
    s ∈ (trailingECs ec l qs).map Prod.fst ↔
      ∃ k, ∃ e ∈ es, k.val.1 = l ∧ k.val.2 ∈ qs ∧ s = Site.ec k e := by
  simp only [trailingECs, List.map_flatMap, List.mem_flatMap]
  constructor
  · rintro ⟨q, hq, hs⟩
    split_ifs at hs with h
    · rw [hec] at hs
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
      exact ⟨⟨(l, q), h⟩, e, he, rfl, hq, rfl⟩
    · simp at hs
  · rintro ⟨⟨⟨l', q⟩, h⟩, e, he, hl, hq, rfl⟩
    subst hl
    refine ⟨q, hq, ?_⟩
    rw [dite_eq_left h, hec]
    exact List.mem_map_of_mem he

/-- The labels of the trailing EC gadgets of a location are pairwise distinct. -/
theorem nodup_trailingECs (hes : es.Nodup) (l : L) {qs : List Q} (hqs : qs.Nodup) :
    ((trailingECs ec l qs).map Prod.fst).Nodup := by
  rw [trailingECs, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun q _ => ?_, hqs.pairwise_of_forall_ne fun q _ q' _ hne s hs hs' => hne ?_⟩
  · split_ifs with h
    · rw [hec]
      exact hes.map fun e e' he => (Site.ec_injective2 he).2
    · simp
  · dsimp only at hs hs'
    split_ifs at hs hs' with h h'
    · rw [hec] at hs hs'
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs
      obtain ⟨e', -, he⟩ := List.mem_map.mp hs'
      exact (congrArg (fun k => k.val.2) (Site.ec_injective2 he).1).symm
    all_goals simp at hs hs'

section Block

variable {l : L} {gad : List (Site {p // r p} E Lg × O)} {gs : List (Lg l)}
  (hg : gad.map Prod.fst = gs.map (Site.gad l))
include hg

/-- The labels of the part of `FT(C)` that replaces one location are pairwise distinct. -/
theorem nodup_block (hes : es.Nodup) (hgs : gs.Nodup) {qs : List Q} (hqs : qs.Nodup) :
    ((gad ++ trailingECs ec l qs).map Prod.fst).Nodup := by
  rw [List.map_append, hg, List.nodup_append]
  refine ⟨hgs.map (Site.gad_injective l), nodup_trailingECs hec hes l hqs, fun a ha b hb => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨k, e, -, -, -, rfl⟩ := (mem_trailingECs hec).mp hb
  exact (Site.ec_ne_gad k e l g).symm

/-- The sites of the part of `FT(C)` that replaces the location `l` belong to `l`: the EC
locations of the links from `l`, and the locations of the gadget of `l`. -/
theorem owner_of_mem_block {qs : List Q} {s : Site {p // r p} E Lg}
    (h : s ∈ (gad ++ trailingECs ec l qs).map Prod.fst) :
    Sum.elim (fun a => a.1.val.1) (fun a => a.1) s = l := by
  rw [List.map_append, hg, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp h
    rfl
  · obtain ⟨k, e, -, hk, -, rfl⟩ := (mem_trailingECs hec).mp h
    exact hk

end Block

section Program

variable {I : Type} {P : List (L × I)} {supp : I → List Q}
  {gad : L × I → List (Site {p // r p} E Lg × O)} {gs : ∀ x : L × I, List (Lg x.1)}
  (hg : ∀ x, (gad x).map Prod.fst = (gs x).map (Site.gad x.1))
include hg

/-- **The locations of `FT(C)` are pairwise distinct** (Gottesman, Definition 10.6). -/
theorem nodup_compiled (hes : es.Nodup) (hgs : ∀ x, (gs x).Nodup) (hsupp : ∀ i, (supp i).Nodup)
    (hP : (P.map Prod.fst).Nodup) :
    ((P.flatMap fun x => gad x ++ trailingECs ec x.1 (supp x.2)).map Prod.fst).Nodup := by
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => nodup_block hec (hg x) hes (hgs x) (hsupp x.2), ?_⟩
  refine (List.pairwise_map.mp hP).imp fun {x y} hne s hs hs' => hne ?_
  exact (owner_of_mem_block hec (hg x) hs).symm.trans (owner_of_mem_block hec (hg y) hs')

/-- **Every site is a location of `FT(C)`** (Gottesman, Definition 10.6). -/
theorem mem_compiled (hes : ∀ e, e ∈ es) (hgs : ∀ x g, g ∈ gs x)
    (hr : ∀ p, r p → ∃ x ∈ P, x.1 = p.1 ∧ p.2 ∈ supp x.2) (hc : ∀ l : L, l ∈ P.map Prod.fst)
    (s : Site {p // r p} E Lg) :
    s ∈ (P.flatMap fun x => gad x ++ trailingECs ec x.1 (supp x.2)).map Prod.fst := by
  rw [List.map_flatMap, List.mem_flatMap]
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · obtain ⟨x, hx, hl, hq⟩ := hr k.val k.property
    refine ⟨x, hx, ?_⟩
    rw [List.map_append, List.mem_append]
    exact Or.inr ((mem_trailingECs hec).mpr ⟨k, e, hes e, hl.symm, hq, rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hc j)
    refine ⟨x, hx, ?_⟩
    rw [List.map_append, hg, List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨g, hgs x g, rfl⟩)

end Program

end DagExRec
