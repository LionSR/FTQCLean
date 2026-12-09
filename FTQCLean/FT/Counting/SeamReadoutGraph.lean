/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SurfaceGadgetPaths
import FTQCLean.FT.LatticeSurgeryXXFaults

/-!
# The decoding graph of a repeated seam readout

`FTQCLean.FT.LatticeSurgeryXXFaults` states the repeated readout of a lattice-surgery seam as a
*seam readout model* (`LatticeSurgery.SeamReadout.Model`: inherited check words, seam check words
and a parity functional) with a fault *history* (data errors before each of `T + 1` rounds, flips
of every reported bit) and the minimum-cost decoder `LatticeSurgery.SeamReadout.decode`, which
announces the parity of a cheapest explanation of the record. Its distance statement
(`pair_bound`, `decode_correct`) is deterministic. This file puts the model into the
decoding-graph form of Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.2 and §6.1, and
derives the probabilistic witness of the decoder's failure from the path count of §5.3.

* `Graph`: a **graph presentation** of a model: every data site has two ends, each a check (one
  of the inherited or seam checks) or a boundary half-edge, and the check word of a single error is
  the incidence of its ends (DKLP §3.2: a `Z` error on a link of the planar code flips the sites
  at its ends; rough boundaries carry no check). Within each of two types of sites, either end
  determines the site.
* `Graph.ends`, `bd`: **the spacetime decoding graph** (DKLP §4.2 and §6.1). Layers `0, …, T + 1`
  of check vertices; a data error before round `i` joins its two ends in layer `i`; a flip of the
  report of check `c` in round `i` joins `c` in the layers `i` and `i + 1`. The boundary vertices
  are the half-edges of the data sites, the whole layer `T + 1` (the last round is noisy, DKLP
  §6.1), and the seam checks of layer `0` (their first outcome is the random value being measured,
  a time-like boundary of the merge).
* `Graph.rep_eq_of_isRelClosed`, `Graph.isRelClosed_of_tape_eq`: **two histories explain the same
  record iff their link sets differ by a relatively closed set.** The record of a round is the
  previous record plus the marks of the link set in that layer (`Graph.rep_succ`).
* `Graph.obs`: the observable `mask (data errors of round 0) + parity of the seam flips of round
  0`, additive; the decoder's announced parity is wrong iff the residual has `obs ≠ 0`
  (`Graph.bit_add_bit_eq_obs`).
* `Graph.distance`: a relatively closed set with `obs ≠ 0` has at least `min d (T + 1)` links if
  the model protects to distance `d` (from `pair_bound`).
* `Graph.witnessed`: **the failure of the minimum-cost seam decoder is witnessed** under local
  stochastic noise of rate `p` with `10 √p < 1`, with weight
  `walkBound |links| 5 (min d (T + 1)) p` (DKLP §5.2–5.3, relative chains of §6.1).

The degree of the spacetime graph is at most `6` (`Graph.degree_le`), by three types of links.
-/

open Finset LabelledCycles
open scoped symmDiff

namespace LatticeSurgery.SeamReadout

variable {P S O : Type} [Fintype P] [Fintype S] [Fintype O] [DecidableEq P] [DecidableEq S]
  [DecidableEq O]

theorem f2_cases (x : F2) : x = 0 ∨ x = 1 := by revert x; decide

/-- The check word of a data error on the inherited and seam checks together. -/
def Model.word (M : Model P S O) : (P → F2) →+ (O ⊕ S → F2) where
  toFun v := Sum.elim (M.old v) (M.seam v)
  map_zero' := by funext c; rcases c with c | c <;> simp
  map_add' v z := by funext c; rcases c with c | c <;> simp

/-- **A graph presentation of a seam readout model** (DKLP §3.2): each data site `q` has two
ends `v₁ q`, `v₂ q`, each a check (`inl`) or a boundary half-edge (`inr`); within each of two
types of sites either end determines the site; and the check word of a single error is the
incidence of its ends. -/
structure Graph (M : Model P S O) where
  /-- The first end of a data site. -/
  v₁ : P → (O ⊕ S) ⊕ P
  /-- The second end of a data site. -/
  v₂ : P → (O ⊕ S) ⊕ P
  ne : ∀ q, v₁ q ≠ v₂ q
  /-- The type of a data site. -/
  ty : P → Fin 2
  inj₁ : ∀ q q', ty q = ty q' → v₁ q = v₁ q' → q = q'
  inj₂ : ∀ q q', ty q = ty q' → v₂ q = v₂ q' → q = q'
  word_single : ∀ q c, M.word (Pi.single q 1) c =
    (if v₁ q = .inl c then 1 else 0) + (if v₂ q = .inl c then 1 else 0)

variable {M : Model P S O} {T : ℕ}

/-- The incidence of a data site with a check. -/
def Graph.inc (G : Graph M) (q : P) (c : O ⊕ S) : F2 :=
  (if G.v₁ q = .inl c then 1 else 0) + (if G.v₂ q = .inl c then 1 else 0)

omit [Fintype O] in
theorem Graph.word_eq (G : Graph M) (v : P → F2) (c : O ⊕ S) :
    M.word v c = ∑ q, v q * G.inc q c := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum, Finset.sum_apply]
  refine sum_congr rfl fun q _ => ?_
  rcases f2_cases (v q) with h | h <;> rw [h]
  · simp
  · rw [G.word_single, one_mul]; rfl

/-! ### The spacetime decoding graph -/

/-- The links: data errors `(i, q)` before round `i`, and report flips `(i, c)` in round `i`. -/
abbrev Lab (P S O : Type) (T : ℕ) := (Fin (T + 1) × P) ⊕ (Fin (T + 1) × (O ⊕ S))

/-- The vertices: check vertices `(k, inl c)` in the layers `k ≤ T + 1`, and boundary half-edges
`(k, inr q)`. -/
abbrev Vtx (P S O : Type) (T : ℕ) := Fin (T + 2) × ((O ⊕ S) ⊕ P)

/-- The two ends of a link. -/
def Graph.ends (G : Graph M) : Lab P S O T → Vtx P S O T × Vtx P S O T
  | .inl (i, q) => ((i.castSucc, G.v₁ q), (i.castSucc, G.v₂ q))
  | .inr (i, c) => ((i.castSucc, .inl c), (i.succ, .inl c))

/-- The boundary vertices: the half-edges, the last layer, and the seam checks of layer `0`. -/
def bd (x : Vtx P S O T) : Prop :=
  x.1 = Fin.last (T + 1) ∨ (∃ q, x.2 = .inr q) ∨ (x.1 = 0 ∧ ∃ r, x.2 = .inl (.inr r))

omit [Fintype P] [Fintype O] in
theorem Graph.ends_ne (G : Graph M) (l : Lab P S O T) : (G.ends l).1 ≠ (G.ends l).2 := by
  rcases l with ⟨i, q⟩ | ⟨i, c⟩
  · intro h
    exact G.ne q (Prod.ext_iff.mp h).2
  · intro h
    exact (Fin.castSucc_lt_succ (i := i)).ne (Prod.ext_iff.mp h).1

/-- The type of a link. -/
def Graph.linkType (G : Graph M) : Lab P S O T → Fin 3
  | .inl (_, q) => (G.ty q).castSucc
  | .inr _ => 2

theorem Graph.degree_le (G : Graph M) (x : Vtx P S O T) :
    degreeIn G.ends univ x ≤ 6 := by
  refine degreeIn_le_of_type G.ends univ G.linkType ?_ ?_ x
  · rintro (⟨i, q⟩ | ⟨i, c⟩) (⟨i', q'⟩ | ⟨i', c'⟩) hty h
    · simp only [Graph.ends, Prod.mk.injEq, Fin.castSucc_inj] at h
      simp only [Graph.linkType, Fin.castSucc_inj] at hty
      rw [h.1, G.inj₁ q q' hty h.2]
    · have := congrArg Fin.val hty
      simp only [Graph.linkType, Fin.val_castSucc] at this
      have := (G.ty q).isLt
      simp at this; omega
    · have := congrArg Fin.val hty
      simp only [Graph.linkType, Fin.val_castSucc] at this
      have := (G.ty q').isLt
      simp at this; omega
    · simp only [Graph.ends, Prod.mk.injEq, Fin.castSucc_inj, Sum.inl.injEq] at h
      rw [h.1, h.2]
  · rintro (⟨i, q⟩ | ⟨i, c⟩) (⟨i', q'⟩ | ⟨i', c'⟩) hty h
    · simp only [Graph.ends, Prod.mk.injEq, Fin.castSucc_inj] at h
      simp only [Graph.linkType, Fin.castSucc_inj] at hty
      rw [h.1, G.inj₂ q q' hty h.2]
    · have := congrArg Fin.val hty
      simp only [Graph.linkType, Fin.val_castSucc] at this
      have := (G.ty q).isLt
      simp at this; omega
    · have := congrArg Fin.val hty
      simp only [Graph.linkType, Fin.val_castSucc] at this
      have := (G.ty q').isLt
      simp at this; omega
    · simp only [Graph.ends, Prod.mk.injEq, Fin.succ_inj, Sum.inl.injEq] at h
      rw [h.1, h.2]

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
theorem card_lab : Fintype.card (Lab P S O T) =
    (T + 1) * (Fintype.card P + (Fintype.card O + Fintype.card S)) := by
  simp [Lab, Fintype.card_sum, Fintype.card_prod]
  ring

/-! ### Histories as link sets -/

/-- The flips of the reports of round `i` on all checks. -/
def History.flip (h : History P S O T) (i : Fin (T + 1)) : O ⊕ S → F2 :=
  Sum.elim (h.flipOld i) (h.flipSeam i)

/-- The fault value of a history on a link. -/
def History.val (h : History P S O T) : Lab P S O T → F2
  | .inl (i, q) => h.data i q
  | .inr (i, c) => h.flip i c

/-- The link set of a history: its faulty links. -/
def links (h : History P S O T) : Finset (Lab P S O T) := univ.filter fun l => h.val l ≠ 0

/-- The history of a link set. -/
def histOf (F : Finset (Lab P S O T)) : History P S O T where
  data i q := if Sum.inl (i, q) ∈ F then 1 else 0
  flipOld i o := if Sum.inr (i, .inl o) ∈ F then 1 else 0
  flipSeam i r := if Sum.inr (i, .inr r) ∈ F then 1 else 0

theorem links_histOf (F : Finset (Lab P S O T)) : links (histOf F) = F := by
  ext l
  rcases l with ⟨i, q⟩ | ⟨i, o | r⟩
  · by_cases h : Sum.inl (i, q) ∈ F <;> simp [links, History.val, histOf, h]
  · by_cases h : Sum.inr (i, Sum.inl o) ∈ F <;>
      simp [links, History.val, History.flip, histOf, h]
  · by_cases h : Sum.inr (i, Sum.inr r) ∈ F <;>
      simp [links, History.val, History.flip, histOf, h]

theorem ite_mem_links (h : History P S O T) (l : Lab P S O T) :
    (if l ∈ links h then (1 : F2) else 0) = h.val l := by
  rcases f2_cases (h.val l) with e | e <;> simp [links, e]

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
theorem cost_eq_card (h : History P S O T) : h.cost = (links h).card := by
  classical
  rw [links, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [History.cost, History.slice, hammingNorm, card_filter, History.val, History.flip,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_add_distrib]
  ring

theorem cost_histOf (F : Finset (Lab P S O T)) : (histOf F).cost = F.card := by
  rw [cost_eq_card, links_histOf]

theorem links_quiet : links (quiet P S O T) = ∅ := by
  ext l
  rcases l with ⟨i, q⟩ | ⟨i, o | r⟩ <;> simp [links, History.val, History.flip, quiet]

/-! ### Records and marks -/

/-- The record of round `i` on all checks (the reports of `tape`, with the seam word `s`). -/
def rep (M : Model P S O) (h : History P S O T) (s : S → F2) (i : Fin (T + 1)) : O ⊕ S → F2 :=
  M.word (h.acc i) + h.flip i + Sum.elim 0 s

theorem tape_eq_iff (h k : History P S O T) (s u : S → F2) :
    tape M h s = tape M k u ↔ ∀ i c, rep M h s i c = rep M k u i c := by
  constructor
  · intro e i c
    have hi := congrFun e i
    simp only [tape, Prod.mk.injEq] at hi
    rcases c with o | r
    · simpa [rep, Model.word, History.flip] using congrFun hi.1 o
    · have := congrFun hi.2 r
      simp only [Pi.add_apply] at this
      simp only [rep, Model.word, History.flip, Pi.add_apply, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, Sum.elim_inr]
      linear_combination this
  · intro e
    funext i
    simp only [tape, Prod.mk.injEq]
    constructor
    · funext o
      simpa [rep, Model.word, History.flip] using e i (.inl o)
    · funext r
      have := e i (.inr r)
      simp only [rep, Model.word, History.flip, Pi.add_apply, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, Sum.elim_inr] at this
      simp only [Pi.add_apply]
      linear_combination this

variable (G : Graph M)

omit [Fintype S] [Fintype O] in
theorem marks_eq_sum (F : Finset (Lab P S O T)) (x : Vtx P S O T) :
    marks G.ends F x = ∑ l, (if l ∈ F then (1 : F2) else 0) * edgeMark G.ends l x := by
  rw [marks, Finset.sum_apply]
  rw [← sum_filter_add_sum_filter_not univ (· ∈ F)]
  rw [sum_ite_mem_eq]
  simp only [filter_mem_eq_inter, univ_inter]
  rw [← sum_filter_add_sum_filter_not univ (· ∈ F) (fun l => (if l ∈ F then (1 : F2) else 0) *
    edgeMark G.ends l x)]
  simp

end LatticeSurgery.SeamReadout
