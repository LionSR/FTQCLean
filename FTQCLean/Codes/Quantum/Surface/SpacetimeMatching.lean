/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.BoundedMatching
import FTQCLean.Codes.Quantum.Toric.Defects

/-!
# Robust syndrome decoding of a surface code by weighted matching

The syndrome of a large surface code is measured many times, and the syndrome bits themselves are
faulty (§17.2.3, pp. 343–346). The book decodes on the graph `H = G × [1, …, T]`, `G` being the
graph of the code: a horizontal edge is a data error at one time, a vertical edge a syndrome error
at one vertex, and the marked vertices are those `(v, t)` at which the measured value of `X_v`
changes between the times `t - 1` and `t`. Marked vertices are matched to each other or to a
boundary, a rough boundary of the surface or one of the two time boundaries. With data errors of
probability `p` and syndrome errors of probability `q`, a pair is weighted by `C` minus the least
value of `|a log p' + b log q'|` over the paths with `a` horizontal and `b` vertical edges, where
`p' = p / (1 - p)` and `q' = q / (1 - q)`, and a maximum-weight matching gives a most probable set
of errors. This file proves this for the surface code of every cellulation with rough and smooth
boundaries. `FTQCLean.Codes.Quantum.Toric.SpacetimeDecoding` and its companions treat the toric
code.

## The model

`BoundedSurface.Cellulation.spacetimeEnds K R T` is the graph `H` with both time boundaries: the
layers `1, …, T` are the rounds and the layers `0` and `T + 1` are the time boundaries. The
horizontal edge `(e, t)` is a data error on the qubit `e` just before the round `t`. The vertical
edge `(v, s)`, for `s = 0, …, T` and a measured vertex `v` (off the rough boundaries `R`), is an
error of the syndrome bit of `v` in the round `s`; the round `0` is the reference handed over by
the previous error-correction step.

## Main results

* `BoundedSurface.Cellulation.bd_spacetimeEnds`: the marked vertices of a set of faults are the
  vertices at which the measured record changes.
* `BoundedSurface.Cellulation.decode_spacetime_mostLikely`: **the decoding algorithm of §17.2.3
  gives a most probable set of faults** with the observed marks.
* `BoundedSurface.Cellulation.chainCost_faultWeight`: the cost of a set of faults is
  `|a log p' + b log q'|`, eq. (17.12).
* `BoundedSurface.Cellulation.bd_accumulated_of_defects_eq_empty`: **what the decoder leaves
  behind** (p. 345). If the true faults `E` and the candidate `F` have the same marks, the
  accumulated horizontal edges of `E F` have as syndrome exactly the vertical edges of `E F` at the
  two time boundaries.

For `X` errors and dual defects, replace the cellulation by its dual and the rough boundaries by
the smooth ones.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.3 (Fig. 17.18, eqs. (17.11) and (17.12)).
-/

open Finset Matrix Edmonds

namespace BoundedSurface

/-- A finite graph as a cellulation with one face, on both sides of every edge. Defects and
matchings only use the graph. -/
def Cellulation.ofGraph {V E : Type*} [Fintype E] [DecidableEq V] (ends : E → V × V) :
    Cellulation V E Unit where
  ends := ends
  sides := fun _ => ((), ())
  closed := by
    have h : incid (fun _ : E => ((), ())) = 0 := by
      ext v e
      simp [incid, EndpointPairing.mark, F2.add_self]
    rw [h, transpose_zero, Matrix.mul_zero]

namespace Cellulation

variable {V E F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq F]
  (K : Cellulation V E F) (R : Finset V) (T : ℕ)

/-- **The graph `H = G × [1, …, T]` of §17.2.3 with its two time boundaries.** The horizontal edge
`(e, t)` lies in the layer of the round `t + 1`; the vertical edge `(v, s)` joins the layers `s`
and `s + 1` at the measured vertex `v`. The layers `0` and `T + 1` are the time boundaries. -/
def spacetimeEnds : (E × Fin T) ⊕ ({v // v ∉ R} × Fin (T + 1)) →
    (V × Fin (T + 2)) × (V × Fin (T + 2))
  | .inl (e, t) => (((K.ends e).1, t.castSucc.succ), ((K.ends e).2, t.castSucc.succ))
  | .inr (v, s) => ((v.val, s.castSucc), (v.val, s.succ))

/-- The boundary vertices of `H`: the rough boundaries of the surface at every time, and the
initial and the final time boundary. -/
def spacetimeBoundary : Finset (V × Fin (T + 2)) :=
  univ.filter fun x => x.1 ∈ R ∨ x.2 = 0 ∨ x.2 = Fin.last (T + 1)

/-- The spacetime graph `H` as a cellulation. -/
def spacetime : Cellulation (V × Fin (T + 2)) ((E × Fin T) ⊕ ({v // v ∉ R} × Fin (T + 1))) Unit :=
  ofGraph (K.spacetimeEnds R T)

variable {R T}

/-- The data errors of a set of faults in the round `t + 1`. -/
def dataAt (z : (E × Fin T) ⊕ ({v // v ∉ R} × Fin (T + 1)) → F2) (t : Fin T) : E → F2 :=
  fun e => z (.inl (e, t))

/-- The errors of the syndrome bits of a set of faults in the round `s`; no syndrome bit is
measured at a rough boundary. -/
def flipAt (z : (E × Fin T) ⊕ ({v // v ∉ R} × Fin (T + 1)) → F2) (s : Fin (T + 1)) : V → F2 :=
  fun v => if h : v ∉ R then z (.inr (⟨v, h⟩, s)) else 0

/-- **The measured record.** In the round `s` the syndrome bit of the vertex `v` is the syndrome
of all data errors up to this round, plus the error of the bit. The round `0` is the reference. -/
def record (z : (E × Fin T) ⊕ ({v // v ∉ R} × Fin (T + 1)) → F2) (s : Fin (T + 1)) : V → F2 :=
  bd K.ends (∑ t with t.castSucc < s, dataAt z t) + flipAt z s

/-- **The marked vertices are the changes of the record** (§17.2.3, p. 344): the boundary in `H`
of a set of faults at the vertex `v` in the round `t + 1` is the change of the measured value of
`X_v` between the rounds `t` and `t + 1`. -/
theorem bd_spacetimeEnds (z : (E × Fin T) ⊕ ({v // v ∉ R} × Fin (T + 1)) → F2) (t : Fin T)
    {v : V} (hv : v ∉ R) :
    bd (K.spacetimeEnds R T) z (v, t.castSucc.succ) =
      K.record z t.succ v + K.record z t.castSucc v := by
  have hset : (univ.filter fun t' : Fin T => t'.castSucc < t.succ) =
      insert t (univ.filter fun t' : Fin T => t'.castSucc < t.castSucc) := by
    ext t'
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ, Fin.ext_iff]
    omega
  have hrec : K.record z t.succ v + K.record z t.castSucc v =
      bd K.ends (dataAt z t) v + (flipAt z t.succ v + flipAt z t.castSucc v) := by
    rw [record, record, hset, sum_insert (by simp), bd, mulVec_add, ← bd, ← bd]
    simp only [Pi.add_apply]
    linear_combination F2.add_self
      (bd K.ends (∑ t' with t'.castSucc < t.castSucc, dataAt z t') v)
  have hh : ∀ (e : E) (t' : Fin T), incid (K.spacetimeEnds R T) (v, t.castSucc.succ)
      (.inl (e, t')) = if t' = t then incid K.ends v e else 0 := by
    intro e t'
    by_cases h : t' = t
    · subst h
      simp [incid, spacetimeEnds, EndpointPairing.mark, Pi.single_apply]
    · have h' : ¬ t = t' := fun h'' => h h''.symm
      simp [incid, spacetimeEnds, EndpointPairing.mark, h, h']
  have hvt : ∀ (u : {v // v ∉ R}) (s : Fin (T + 1)), incid (K.spacetimeEnds R T)
      (v, t.castSucc.succ) (.inr (u, s)) =
        if u = ⟨v, hv⟩ then (if s = t.succ then 1 else 0) + (if s = t.castSucc then 1 else 0)
        else 0 := by
    intro u s
    have e1 : t.castSucc.succ = s.castSucc ↔ s = t.succ := by
      rw [Fin.succ_castSucc, Fin.castSucc_inj, eq_comm]
    have e2 : t.castSucc.succ = s.succ ↔ s = t.castSucc := by rw [Fin.succ_inj, eq_comm]
    by_cases h : u = ⟨v, hv⟩
    · subst h
      simp only [incid, spacetimeEnds, EndpointPairing.mark, Pi.add_apply, Pi.single_apply,
        Prod.mk.injEq, true_and, e1, e2, ite_true]
    · have h' : ¬ v = u.val := fun h'' => h (Subtype.ext h''.symm)
      simp [incid, spacetimeEnds, EndpointPairing.mark, h, h']
  rw [hrec, bd, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    simp only [hh, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rfl
  · simp only [hvt, ite_mul, zero_mul]
    rw [sum_eq_single (⟨v, hv⟩ : {v // v ∉ R}) (fun u _ hu => by simp [hu]) (by simp)]
    simp only [ite_true, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, flipAt, dite_eq_left hv]

/-- **What the decoder leaves behind** (§17.2.3, p. 345). Let `z` be the product `E F` of two sets
of faults with the same marked vertices, so that `z` has none. Accumulate its horizontal edges over
all rounds. At every measured vertex the syndrome of the accumulated data error is the sum of the
vertical edges of `z` at the initial and at the final time boundary: the accumulated error is a
cycle, up to the paths of `E F` that end on the time boundaries. -/
theorem bd_accumulated_of_defects_eq_empty
    {z : (E × Fin T) ⊕ ({v // v ∉ R} × Fin (T + 1)) → F2}
    (hz : (K.spacetime R T).defects (spacetimeBoundary R T) z = ∅) {v : V} (hv : v ∉ R) :
    bd K.ends (∑ t, dataAt z t) v = flipAt z 0 v + flipAt z (Fin.last T) v := by
  have hstep : ∀ t : Fin T, K.record z t.succ v = K.record z t.castSucc v := by
    intro t
    have h : (v, t.castSucc.succ) ∉ (K.spacetime R T).defects (spacetimeBoundary R T) z := by
      rw [hz]
      exact notMem_empty _
    rw [mem_defects, not_and, not_not] at h
    have h0 := h (by
      simp only [spacetimeBoundary, mem_filter, mem_univ, true_and, hv, false_or, not_or]
      refine ⟨Fin.succ_ne_zero _, fun h' => ?_⟩
      have := congrArg Fin.val h'
      simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at this
      omega)
    rw [show (K.spacetime R T).ends = K.spacetimeEnds R T from rfl, K.bd_spacetimeEnds z t hv] at h0
    linear_combination h0 - F2.add_self (K.record z t.castSucc v)
  have hconst : ∀ s : Fin (T + 1), K.record z s v = K.record z 0 v := by
    intro s
    induction s using Fin.induction with
    | zero => rfl
    | succ t ih => rw [hstep, ih]
  have h0 : K.record z 0 v = flipAt z 0 v := by
    have : (univ.filter fun t : Fin T => t.castSucc < 0) = ∅ := by simp
    rw [record, this, sum_empty, bd, mulVec_zero, zero_add]
  have hT : K.record z (Fin.last T) v =
      bd K.ends (∑ t, dataAt z t) v + flipAt z (Fin.last T) v := by
    have : (univ.filter fun t : Fin T => t.castSucc < Fin.last T) = univ :=
      filter_true_of_mem fun t _ => Fin.castSucc_lt_last t
    rw [record, this, Pi.add_apply]
  have h := hconst (Fin.last T)
  rw [hT, h0] at h
  linear_combination h - F2.add_self (flipAt z (Fin.last T) v)

section MostLikely

variable (R T) in
/-- The cost of a fault: `log ((1 - p) / p)` for a data error and `log ((1 - q) / q)` for a
syndrome error. -/
noncomputable def faultWeight (p q : ℝ) : (E × Fin T) ⊕ ({v // v ∉ R} × Fin (T + 1)) → ℝ :=
  Sum.elim (fun _ => Real.log ((1 - p) / p)) fun _ => Real.log ((1 - q) / q)

/-- The set of data errors of a set of faults. -/
def dataFaults (z : (E × Fin T) ⊕ ({v // v ∉ R} × Fin (T + 1)) → F2) : Finset (E × Fin T) :=
  univ.filter fun x => z (.inl x) ≠ 0

/-- The set of syndrome errors of a set of faults. -/
def syndromeFaults (z : (E × Fin T) ⊕ ({v // v ∉ R} × Fin (T + 1)) → F2) :
    Finset ({v // v ∉ R} × Fin (T + 1)) :=
  univ.filter fun x => z (.inr x) ≠ 0

/-- A set of `a` data errors and `b` syndrome errors costs
`a log ((1 - p) / p) + b log ((1 - q) / q)`. -/
theorem chainCost_faultWeight_eq (p q : ℝ)
    (z : (E × Fin T) ⊕ ({v // v ∉ R} × Fin (T + 1)) → F2) :
    chainCost (faultWeight R T p q) z = (dataFaults z).card * Real.log ((1 - p) / p) +
      (syndromeFaults z).card * Real.log ((1 - q) / q) := by
  rw [chainCost, Fintype.sum_sum_type, dataFaults, syndromeFaults]
  simp only [faultWeight, Sum.elim_inl, Sum.elim_inr, ← nsmul_eq_mul, ← sum_const, sum_filter,
    ite_not]

theorem log_odds_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) : 0 < Real.log ((1 - p) / p) :=
  Real.log_pos ((one_lt_div hp).mpr (by linarith))

/-- **Eq. (17.12)**: the cost of a set of `a` data errors and `b` syndrome errors is
`|a log p' + b log q'|` with `p' = p / (1 - p)` and `q' = q / (1 - q)`. -/
theorem chainCost_faultWeight {p q : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) (hq : 0 < q)
    (hq' : q < 1 / 2) (z : (E × Fin T) ⊕ ({v // v ∉ R} × Fin (T + 1)) → F2) :
    chainCost (faultWeight R T p q) z = |(dataFaults z).card * Real.log (p / (1 - p)) +
      (syndromeFaults z).card * Real.log (q / (1 - q))| := by
  have h1 : Real.log (p / (1 - p)) = -Real.log ((1 - p) / p) := by
    rw [← Real.log_inv, inv_div]
  have h2 : Real.log (q / (1 - q)) = -Real.log ((1 - q) / q) := by
    rw [← Real.log_inv, inv_div]
  have h3 := (log_odds_pos hp hp').le
  have h4 := (log_odds_pos hq hq').le
  rw [h1, h2, mul_neg, mul_neg, ← neg_add, abs_neg, abs_of_nonneg (by positivity),
    chainCost_faultWeight_eq]

/-- **The decoding algorithm of §17.2.3 gives a most probable set of errors** (p. 346). In each of
`T` rounds let every qubit suffer a data error with probability `p`, and every syndrome bit an
error with probability `q`, independently, with `0 < p, q < 1/2`. Let `D` be the marked vertices
observed for the faults `z`. Build the graph with the marked vertices and one virtual boundary
node for each. Two marked vertices are joined with weight `C` minus the least value of
`|a log p' + b log q'|` over the chains of `H` that join them, and a marked vertex is joined to
its virtual node with weight `C` minus the same least value over the chains to a boundary of the
surface or of time (`chainCost_faultWeight`); two virtual nodes are joined with weight `C`, which
the book leaves out (`Edmonds.book_boundary_graph_fails`); `C` exceeds all distances. Then the
faults `F` read off any maximum-weight matching have exactly the marked vertices `D`, and no set
of faults with these marked vertices is more probable than `F`. -/
theorem decode_spacetime_mostLikely [DecidableEq E] {p q : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hq : 0 < q) (hq' : q < 1 / 2) {z : (E × Fin T) ⊕ ({v // v ∉ R} × Fin (T + 1)) → F2}
    {D : Finset (V × Fin (T + 2))}
    (hz : (K.spacetime R T).defects (spacetimeBoundary R T) z = D) {C : ℝ}
    (hC : ∀ e, defectDist (K.spacetimeEnds R T) (faultWeight R T p q) D e < C)
    (hCb : ∀ a, defectRoughDist (K.spacetimeEnds R T) (faultWeight R T p q)
      (spacetimeBoundary R T) D a < C)
    {M : Finset (Sym2 ({x // x ∈ D} ⊕ {x // x ∈ D}))}
    (hM : IsMaxWeight boundaryGraph (fun e => C - boundaryCost
      (defectDist (K.spacetimeEnds R T) (faultWeight R T p q) D)
      (defectRoughDist (K.spacetimeEnds R T) (faultWeight R T p q) (spacetimeBoundary R T) D)
      e) M) :
    ∃ F : (E × Fin T) ⊕ ({v // v ∉ R} × Fin (T + 1)) → F2,
      F = routePairing (K.spacetimeEnds R T) (faultWeight R T p q) (spacetimeBoundary R T) D
        (pullPairing M) ∧
      (K.spacetime R T).defects (spacetimeBoundary R T) F = D ∧
      ∀ z', (K.spacetime R T).defects (spacetimeBoundary R T) z' = D →
        Toric.faultProb p q (dataFaults z') (syndromeFaults z') ≤
          Toric.faultProb p q (dataFaults F) (syndromeFaults F) := by
  have hw : ∀ e, 0 ≤ faultWeight (E := E) R T p q e := by
    rintro (e | e)
    · exact (log_odds_pos hp hp').le
    · exact (log_odds_pos hq hq').le
  obtain ⟨h1, h2⟩ := (K.spacetime R T).decode_weighted_via_boundary_maxWeight hw hz hC hCb hM
  refine ⟨_, rfl, h1, fun z' hz' => ?_⟩
  rw [Toric.faultProb_le_iff hp hp' hq hq', ← chainCost_faultWeight_eq,
    ← chainCost_faultWeight_eq]
  exact h2 z' hz'

end MostLikely

end Cellulation

end BoundedSurface
