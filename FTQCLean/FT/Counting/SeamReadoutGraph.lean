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

omit [Fintype P] [Fintype S] [Fintype O] [DecidableEq P] [DecidableEq S] [DecidableEq O] in
@[simp] theorem History.val_inl (h : History P S O T) (i : Fin (T + 1)) (q : P) :
    h.val (.inl (i, q)) = h.data i q := rfl

omit [Fintype P] [Fintype S] [Fintype O] [DecidableEq P] [DecidableEq S] [DecidableEq O] in
@[simp] theorem History.val_inr (h : History P S O T) (i : Fin (T + 1)) (c : O ⊕ S) :
    h.val (.inr (i, c)) = h.flip i c := rfl

/-- The link set of a history: its faulty links. -/
def links (h : History P S O T) : Finset (Lab P S O T) := univ.filter fun l => h.val l ≠ 0

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
theorem mem_links {h : History P S O T} {l : Lab P S O T} : l ∈ links h ↔ h.val l ≠ 0 := by
  unfold links
  rw [mem_filter]
  exact and_iff_right (mem_univ l)

/-- The history of a link set. -/
def histOf (F : Finset (Lab P S O T)) : History P S O T where
  data i q := if Sum.inl (i, q) ∈ F then 1 else 0
  flipOld i o := if Sum.inr (i, .inl o) ∈ F then 1 else 0
  flipSeam i r := if Sum.inr (i, .inr r) ∈ F then 1 else 0

theorem links_histOf (F : Finset (Lab P S O T)) : links (histOf F) = F := by
  ext l
  rcases l with ⟨i, q⟩ | ⟨i, o | r⟩
  · by_cases h : Sum.inl (i, q) ∈ F <;> simp [mem_links, histOf, h]
  · by_cases h : Sum.inr (i, Sum.inl o) ∈ F <;>
      simp [mem_links, History.flip, histOf, h]
  · by_cases h : Sum.inr (i, Sum.inr r) ∈ F <;>
      simp [mem_links, History.flip, histOf, h]

theorem ite_mem_links (h : History P S O T) (l : Lab P S O T) :
    (if l ∈ links h then (1 : F2) else 0) = h.val l := by
  rcases f2_cases (h.val l) with e | e <;> simp [mem_links, e]

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
theorem cost_eq_card (h : History P S O T) : h.cost = (links h).card := by
  rw [links, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [History.cost, History.slice, hammingNorm, card_filter, History.val, History.flip,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_add_distrib, ne_eq, add_assoc]
  congr

theorem cost_histOf (F : Finset (Lab P S O T)) : (histOf F).cost = F.card := by
  rw [cost_eq_card, links_histOf]

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
theorem links_quiet : links (quiet P S O T) = ∅ := by
  ext l
  rcases l with ⟨i, q⟩ | ⟨i, o | r⟩ <;> simp [mem_links, History.flip, quiet]

/-! ### Records and marks -/

/-- The record of round `i` on all checks (the reports of `tape`, with the seam word `s`). -/
def rep (M : Model P S O) (h : History P S O T) (s : S → F2) (i : Fin (T + 1)) : O ⊕ S → F2 :=
  M.word (h.acc i) + h.flip i + Sum.elim (0 : O → F2) s

omit [Fintype P] [Fintype O] [DecidableEq P] [DecidableEq S] [DecidableEq O] in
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

theorem marks_eq_sum (F : Finset (Lab P S O T)) (x : Vtx P S O T) :
    marks G.ends F x = ∑ l, (if l ∈ F then (1 : F2) else 0) * edgeMark G.ends l x := by
  rw [marks, Finset.sum_apply]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, univ_inter]

omit [Fintype O] in
theorem sum_data_edgeMark (h : History P S O T) (j : Fin (T + 1)) (k : Fin (T + 2))
    (c : O ⊕ S) :
    ∑ q, h.data j q * edgeMark G.ends (.inl (j, q)) (k, .inl c) =
      if j.castSucc = k then M.word (h.data j) c else 0 := by
  by_cases hk : j.castSucc = k
  · subst hk
    simp only [↓reduceIte]
    rw [G.word_eq]
    refine sum_congr rfl fun q _ => ?_
    congr 1
    simp only [edgeMark, EndpointPairing.mark, Graph.ends, Pi.add_apply, Pi.single_apply,
      Prod.mk.injEq, true_and, Graph.inc]
    simp only [eq_comm]
  · simp only [hk, ↓reduceIte]
    refine sum_eq_zero fun q _ => ?_
    simp [edgeMark, EndpointPairing.mark, Graph.ends, Prod.ext_iff, Ne.symm hk]

omit [Fintype P] in
theorem sum_flip_edgeMark (h : History P S O T) (j : Fin (T + 1)) (k : Fin (T + 2))
    (c : O ⊕ S) :
    ∑ c', h.flip j c' * edgeMark G.ends (.inr (j, c')) (k, .inl c) =
      (if j.castSucc = k then h.flip j c else 0) + if j.succ = k then h.flip j c else 0 := by
  simp only [edgeMark, EndpointPairing.mark, Graph.ends, Pi.add_apply, Pi.single_apply,
    Prod.mk.injEq, Sum.inl.injEq, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
  congr 1
  · by_cases hk : k = j.castSucc
    · simp [hk]
    · simp [hk, Ne.symm hk]
  · by_cases hk : k = j.succ
    · simp [hk]
    · simp [hk, Ne.symm hk]

/-- **The marks of a history** at a check vertex of layer `k`: the check word of the data errors
of round `k`, the flips of round `k` and the flips of round `k - 1`. -/
theorem marks_links (h : History P S O T) (k : Fin (T + 2)) (c : O ⊕ S) :
    marks G.ends (links h) (k, .inl c) =
      (∑ j : Fin (T + 1), if j.castSucc = k then M.word (h.data j) c + h.flip j c else 0) +
        ∑ j : Fin (T + 1), if j.succ = k then h.flip j c else 0 := by
  rw [marks_eq_sum]
  simp_rw [ite_mem_links]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [History.val_inl, History.val_inr, sum_data_edgeMark, sum_flip_edgeMark,
    sum_add_distrib]
  rw [← add_assoc]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

omit [Fintype P] [Fintype S] [Fintype O] [DecidableEq P] [DecidableEq S] [DecidableEq O] in
theorem acc_zero (h : History P S O T) : h.acc 0 = h.data 0 := by
  have : (univ.filter fun j : Fin (T + 1) => j ≤ 0) = {0} := by
    ext j
    simp
  rw [History.acc, this, sum_singleton]

omit [Fintype P] [Fintype S] [Fintype O] [DecidableEq P] [DecidableEq S] [DecidableEq O] in
theorem acc_succ (h : History P S O T) (i : Fin T) :
    h.acc i.succ = h.acc i.castSucc + h.data i.succ := by
  have : (univ.filter fun j : Fin (T + 1) => j ≤ i.succ) =
      insert i.succ (univ.filter fun j : Fin (T + 1) => j ≤ i.castSucc) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff,
      Fin.val_succ, Fin.val_castSucc]
    omega
  have hn : i.succ ∉ (univ.filter fun j : Fin (T + 1) => j ≤ i.castSucc) := by
    simp [Fin.le_def]
  simp only [History.acc, this, sum_insert hn]
  abel

/-- The first record is the marks of layer `0`, plus the ideal seam word. -/
theorem rep_zero (h : History P S O T) (s : S → F2) (c : O ⊕ S) :
    rep M h s 0 c = marks G.ends (links h) (0, .inl c) + Sum.elim (0 : O → F2) s c := by
  rw [marks_links]
  have h1 : (∑ j : Fin (T + 1), if j.castSucc = (0 : Fin (T + 2)) then
      M.word (h.data j) c + h.flip j c else 0) = M.word (h.data 0) c + h.flip 0 c := by
    rw [sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro e
      exact absurd (Fin.castSucc_eq_zero_iff.mp e) hj
    · simp
  have h2 : (∑ j : Fin (T + 1), if j.succ = (0 : Fin (T + 2)) then h.flip j c else 0) = 0 :=
    sum_eq_zero fun j _ => by simp [Fin.succ_ne_zero]
  rw [h1, h2, add_zero, rep, acc_zero]
  rfl

/-- **Each record is the previous one plus the marks of its layer.** -/
theorem rep_succ (h : History P S O T) (s : S → F2) (i : Fin T) (c : O ⊕ S) :
    rep M h s i.succ c = rep M h s i.castSucc c +
      marks G.ends (links h) (i.succ.castSucc, .inl c) := by
  rw [marks_links]
  have h1 : (∑ j : Fin (T + 1), if j.castSucc = i.succ.castSucc then
      M.word (h.data j) c + h.flip j c else 0) = M.word (h.data i.succ) c + h.flip i.succ c := by
    rw [sum_eq_single i.succ]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro e
      exact absurd (Fin.castSucc_inj.mp e) hj
    · simp
  have h2 : (∑ j : Fin (T + 1), if j.succ = i.succ.castSucc then h.flip j c else 0) =
      h.flip i.castSucc c := by
    rw [sum_eq_single i.castSucc]
    · simp only [Fin.succ_castSucc, ↓reduceIte]
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro e
      rw [← Fin.succ_castSucc] at e
      exact absurd (Fin.succ_inj.mp e) hj
    · simp
  rw [h1, h2]
  simp only [rep, acc_succ, map_add, Pi.add_apply]
  have := F2.add_self (h.flip i.castSucc c)
  linear_combination (-1 : F2) * this

omit [Fintype P] [Fintype S] [Fintype O] [DecidableEq P] [DecidableEq S] [DecidableEq O] in
theorem not_bd_zero (o : O) : ¬ bd ((0, .inl (.inl o)) : Vtx P S O T) := by
  rintro (h | ⟨q, h⟩ | ⟨-, r, h⟩)
  · exact absurd (congrArg Fin.val h) (by simp)
  · cases h
  · cases h

omit [Fintype P] [Fintype S] [Fintype O] [DecidableEq P] [DecidableEq S] [DecidableEq O] in
theorem not_bd_succ (i : Fin T) (c : O ⊕ S) :
    ¬ bd ((i.succ.castSucc, .inl c) : Vtx P S O T) := by
  rintro (h | ⟨q, h⟩ | ⟨h, -⟩)
  · have := congrArg Fin.val h
    simp at this
    omega
  · cases h
  · exact absurd (congrArg Fin.val h) (by simp)

/-- **Two histories with the same record differ by a relatively closed set.** -/
theorem isRelClosed_of_rep_eq {h k : History P S O T} {s u : S → F2}
    (e : ∀ i c, rep M h s i c = rep M k u i c) :
    IsRelClosed G.ends bd (links h ∆ links k) := by
  rintro ⟨kk, c | q⟩ hx
  · rw [marks_symmDiff, Pi.add_apply, CharTwo.add_eq_zero]
    induction kk using Fin.cases with
    | zero =>
      rcases c with o | r
      · have e0 := e 0 (.inl o)
        rw [rep_zero G, rep_zero G] at e0
        simpa using e0
      · exact absurd (Or.inr (Or.inr ⟨rfl, r, rfl⟩)) hx
    | succ j =>
      induction j using Fin.lastCases with
      | last => exact absurd (Or.inl (by simp)) hx
      | cast i =>
        have e1 := e i.succ c
        rw [rep_succ G, rep_succ G, e i.castSucc c] at e1
        rw [Fin.succ_castSucc]
        exact add_left_cancel e1
  · exact absurd (Or.inr (Or.inl ⟨q, rfl⟩)) hx

/-- **A history differing from another by a relatively closed set explains its record** for a
suitable seam word. -/
theorem exists_rep_eq_of_isRelClosed {h k : History P S O T} (s : S → F2)
    (closed : IsRelClosed G.ends bd (links h ∆ links k)) :
    ∃ u, ∀ i c, rep M k u i c = rep M h s i c := by
  have hm : ∀ x, ¬ bd x → marks G.ends (links h) x = marks G.ends (links k) x := fun x hx => by
    have := closed x hx
    rw [marks_symmDiff, Pi.add_apply] at this
    exact CharTwo.add_eq_zero.mp this
  refine ⟨fun r => rep M h s 0 (.inr r) + marks G.ends (links k) (0, .inl (.inr r)),
    fun i => ?_⟩
  induction i using Fin.induction with
  | zero =>
    intro c
    rcases c with o | r
    · rw [rep_zero G, rep_zero G, hm _ (not_bd_zero o)]
      rfl
    · rw [rep_zero G]
      simp only [Sum.elim_inr]
      rw [add_comm (rep M h s 0 (.inr r)), ← add_assoc, F2.add_self, zero_add]
  | succ i ih =>
    intro c
    rw [rep_succ G, rep_succ G, ih c, hm _ (not_bd_succ i c)]

/-! ### The observable -/

variable (M) in
/-- **The observable of a link set**: the flip of the measured parity by its data errors of round
`0`, plus the parity of its seam flips in round `0`. The announced parity of the minimum-cost
decoder is wrong iff the residual has odd observable (`bit_add_bit_eq_obs`). -/
def obs (F : Finset (Lab P S O T)) : F2 :=
  M.mask (fun q => if Sum.inl (0, q) ∈ F then 1 else 0) +
    ∑ r, if Sum.inr (0, Sum.inr r) ∈ F then (1 : F2) else 0

omit [Fintype P] [Fintype S] [Fintype O] [DecidableEq P] [DecidableEq S] [DecidableEq O] in
theorem ite_mem_symmDiff {ι : Type*} [DecidableEq ι] (A B : Finset ι) (l : ι) :
    (if l ∈ A ∆ B then (1 : F2) else 0) =
      (if l ∈ A then 1 else 0) + if l ∈ B then 1 else 0 := by
  by_cases ha : l ∈ A <;> by_cases hb : l ∈ B <;> simp [mem_symmDiff, ha, hb, F2.add_self]

omit [Fintype P] [Fintype O] in
theorem obs_symmDiff (A B : Finset (Lab P S O T)) : obs M (A ∆ B) = obs M A + obs M B := by
  simp only [obs, ite_mem_symmDiff, sum_add_distrib]
  rw [show (fun q => (if Sum.inl (0, q) ∈ A then (1 : F2) else 0) +
      if Sum.inl (0, q) ∈ B then 1 else 0) =
      (fun q => if Sum.inl (0, q) ∈ A then (1 : F2) else 0) +
      (fun q => if Sum.inl (0, q) ∈ B then (1 : F2) else 0) from rfl, map_add]
  abel

set_option linter.unusedFintypeInType false in
theorem obs_union (A B : Finset (Lab P S O T)) (h : Disjoint A B) :
    obs M (A ∪ B) = obs M A + obs M B := by
  rw [← obs_symmDiff, h.symmDiff_eq_sup, sup_eq_union]

theorem obs_links (h : History P S O T) :
    obs M (links h) = M.mask (h.data 0) + ∑ r, h.flipSeam 0 r := by
  simp only [obs, ite_mem_links, History.val_inl, History.val_inr]
  rfl

/-- The seam reports of round `0` add up to the observable plus the announced parity. -/
theorem sum_rep_zero (h : History P S O T) (s : S → F2) :
    ∑ r, rep M h s 0 (.inr r) = obs M (links h) + bit s := by
  simp only [rep, acc_zero, Pi.add_apply, Model.word, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Sum.elim_inr, History.flip, sum_add_distrib, obs_links, bit]
  rw [M.parity]

/-- **Two histories with the same record**: the observable of the difference of their link sets
is the sum of their announced parities. -/
theorem bit_add_bit_eq_obs {h k : History P S O T} {s u : S → F2}
    (e : ∀ i c, rep M h s i c = rep M k u i c) :
    obs M (links h ∆ links k) = bit s + bit u := by
  have e0 : ∑ r, rep M h s 0 (.inr r) = ∑ r, rep M k u 0 (.inr r) :=
    sum_congr rfl fun r _ => e 0 (.inr r)
  rw [sum_rep_zero, sum_rep_zero] at e0
  rw [obs_symmDiff]
  have h2 : (2 : F2) = 0 := by decide
  linear_combination e0 + (obs M (links k) - bit s) * h2

/-! ### Distance and the decoder -/

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
theorem cost_quiet : (quiet P S O T).cost = 0 := by
  simp [History.cost, History.slice, quiet]

set_option linter.unusedFintypeInType false in
/-- **Distance of the decoding graph.** If the model protects to distance `d`, a relatively
closed set of links with odd observable has at least `min d (T + 1)` links (from `pair_bound`). -/
theorem Graph.distance {d : ℕ} (hd : M.Protects d) (C : Finset (Lab P S O T))
    (closed : IsRelClosed G.ends bd C) (hC : obs M C ≠ 0) : min d (T + 1) ≤ C.card := by
  by_contra hlt
  push Not at hlt
  have closed' : IsRelClosed G.ends bd (links (quiet P S O T) ∆ links (histOf C)) := by
    rwa [links_quiet, links_histOf, ← bot_eq_empty, bot_symmDiff]
  obtain ⟨u, hu⟩ := exists_rep_eq_of_isRelClosed G 0 closed'
  have ht : tape M (histOf C) u = tape M (quiet P S O T) 0 := (tape_eq_iff _ _ _ _).mpr hu
  have hb := pair_bound M hd (histOf C) (quiet P S O T) u 0 ht
    (by rw [cost_histOf, cost_quiet, add_zero]; exact hlt)
  have ho := bit_add_bit_eq_obs hu
  rw [links_histOf, links_quiet, ← bot_eq_empty, symmDiff_bot, hb] at ho
  exact hC (ho.trans (F2.add_self _))

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
open Classical in
/-- What the minimum-cost decoder `decode` returns: the parity of an explanation of the record
of least cost. -/
theorem exists_decode (h : History P S O T) (s : S → F2) :
    ∃ (h' : History P S O T) (s' : S → F2), tape M h' s' = tape M h s ∧
      decode M (tape M h s) = bit s' ∧ ∀ k u, tape M k u = tape M h s → h'.cost ≤ k.cost := by
  have hx : ∃ n, ∃ (h' : History P S O T) (s' : S → F2),
      tape M h' s' = tape M h s ∧ h'.cost = n := ⟨_, h, s, rfl, rfl⟩
  obtain ⟨hs', hc'⟩ := Classical.choose_spec (Classical.choose_spec (Nat.find_spec hx))
  refine ⟨_, _, hs', ?_, fun k u hk => ?_⟩
  · simp only [decode, hx, ↓reduceDIte]
  · rw [hc']
    exact Nat.find_min' hx ⟨k, u, hk, rfl⟩

include G in
/-- **The failure of the minimum-cost seam decoder is witnessed** (DKLP §5.2–5.3, with the
relative chains of §6.1). Let a seam readout model protecting to distance `d` carry a graph
presentation, and let the links of its spacetime graph sit at distinct locations (`emb`), every
link of the run's history being a faulty location. Under local stochastic noise of rate `p` with
`10 √p < 1`, the event that `decode` announces the wrong parity is witnessed with weight
`walkBound |links| 5 (min d (T + 1)) p`. -/
theorem Graph.witnessed {Loc Ω : Type*} {path : Ω → Finset Loc} {d : ℕ}
    (hd : M.Protects d) (hdT : 1 ≤ min d (T + 1)) (emb : Lab P S O T ↪ Loc)
    (h : Ω → History P S O T) (s : Ω → S → F2) (hloc : ∀ ω, (links (h ω)).map emb ⊆ path ω)
    {p : ℝ} (hp : 0 ≤ p) (hr : 5 * (2 * Real.sqrt p) < 1) :
    SurfaceComputation.Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => decode M (tape M (h ω) (s ω)) ≠ bit (s ω))
      (SurfaceComputation.walkBound (Fintype.card (Lab P S O T)) 5 (min d (T + 1)) p) := by
  classical
  have hp1 : p ≤ 1 := by nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg p]
  refine SurfaceComputation.Witnessed.ofWalkSets G.ends G.ends_ne (D := 5) (by norm_num)
    (fun x => G.degree_le x) emb hp hp1 (by exact_mod_cast hr) hdT (fun ω => links (h ω)) hloc
    fun ω bad => ?_
  obtain ⟨h', s', ht, hdec, hmin⟩ := exists_decode (M := M) (h ω) (s ω)
  have e := (tape_eq_iff _ _ _ _).mp ht
  have closedR : IsRelClosed G.ends bd (links (h ω) ∆ links h') :=
    isRelClosed_of_rep_eq G fun i c => (e i c).symm
  have hobs := bit_add_bit_eq_obs fun i c => (e i c).symm
  have hne : obs M (links (h ω) ∆ links h') ≠ 0 := by
    rw [hobs]
    intro h0
    exact bad (hdec.trans (CharTwo.add_eq_zero.mp h0).symm)
  obtain ⟨C, sub, closed, walk, hC⟩ := exists_relPolygon_of_additive G.ends bd (obs M)
    (obs_union) _ (fun i _ => G.ends_ne i) closedR hne
  have half := half_weight_of_minCost G.ends bd (fun _ => 1) closedR (fun H hH => by
      rw [SurfaceComputation.labelCost_one, SurfaceComputation.labelCost_one]
      obtain ⟨u, hu⟩ := exists_rep_eq_of_isRelClosed G (h := h ω) (k := histOf H) (s ω)
        (by rwa [links_histOf])
      have := hmin (histOf H) u ((tape_eq_iff _ _ _ _).mpr hu)
      rwa [cost_histOf, cost_eq_card] at this) sub closed
  rw [SurfaceComputation.labelCost_one, SurfaceComputation.labelCost_one] at half
  exact ⟨C, walk, G.distance hd C closed hC, half⟩

end LatticeSurgery.SeamReadout
