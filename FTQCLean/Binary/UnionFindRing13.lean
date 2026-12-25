/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFindRingCounterexample

/-!
# Delfosse–Nickerson's weighted growth fails Theorem 1 on the cycle of length 13

Delfosse–Nickerson (arXiv:1709.06218v3), Section 5: "The Weighted Growth version of the
Union-Find decoder is achieved by always growing the cluster with the smallest boundary size."
The boundary is defined in Section 4: "By a boundary vertex, we mean a vertex of the lattice such
that at least one of the incident edges is not in the erasure, ε", and each cluster stores a
"Boundary List: The list of all the boundary vertices of C". So the key is the number of boundary
vertices of a cluster (`bverts`: its vertices with an incident edge not grown completely). The
source does not say how ties are broken; here every odd cluster of smallest key grows (`TieAll`).

Theorem 1 of the source (`t + 2s < d` is corrected) is proved for uniform growth
(`UnionFind.uf_corrects`); for weighted growth the source states thresholds only. This file shows
that weighted growth with this tie rule does not satisfy it.

The graph is the cycle of length `13` (edge `e` joins `e` and `e + 1`), with no open vertex and no
stabilizer, so `d = 13`. The error is on the edges `0, 1, 3, 6, 8, 9` (`t = 0`, `s = 6`,
`2s = 12 < 13`); its syndrome is `{0, 2, 3, 4, 6, 7, 8, 10}`. The rounds of weighted growth:

1. all eight odd clusters are single vertices with one boundary vertex, and all grow;
2. the odd clusters are `{0}` and `{10}` (key `1`) and `{2, 3, 4}`, `{6, 7, 8}` (key `2`): the first
   two grow;
3. the odd clusters `{0, 1, 12}`, `{2, 3, 4}`, `{6, 7, 8}`, `{9, 10, 11}` all have key `2` and grow.

Then every half-edge is grown and no cluster is odd. Peeling on the spanning tree of all edges but
`0` returns the complement of the error: the residual is the whole cycle (`ring13_counterexample`).
The same error is corrected by uniform growth and by growing one cluster per round
(`UnionFind.uf_corrects_sequential`); see `docs/research/uf_halfdistance.md`, §7–8.
-/

open Finset Peeling

namespace UnionFind.Ring13

/-- The cycle of length `13`: edge `e` joins `e` and `e + 1`. -/
def ends : Fin 13 → Fin 13 × Fin 13 := fun e => (e, e + 1)

/-- No open vertex. -/
def O : Fin 13 → Prop := fun _ => False

instance : DecidablePred O := fun _ => instDecidableFalse

/-- The error: edges `0, 1, 3, 6, 8, 9`. -/
def z : Fin 13 → F2 := ![1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0]

/-- The syndrome of the error: vertices `0, 2, 3, 4, 6, 7, 8, 10`. -/
def σ : Fin 13 → F2 := ![1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0]

/-- On the cycle, the relative boundary at `v` is the sum over the two edges at `v`. -/
theorem relBd_apply (w : Fin 13 → F2) (v : Fin 13) : relBd ends O w v = w v + w (v - 1) := by
  change (if O v then 0 else ∑ e, w e * EndpointPairing.mark (ends e).1 (ends e).2 v) = _
  simp only [O, ite_false, ends, EndpointPairing.mark, Pi.add_apply, Pi.single_apply, mul_add,
    mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  congr 1
  rw [Finset.sum_eq_single (v - 1)]
  · simp
  · intro e _ he
    rw [ite_eq_right_iff]
    intro h
    exact absurd (by rw [h]; simp) he
  · simp

theorem relBd_z : relBd ends O z = σ := by
  funext v; rw [relBd_apply]; revert v; decide

/-- A relative cycle of the cycle graph is constant. -/
theorem const_of_relBd {w : Fin 13 → F2} (h : relBd ends O w = 0) (v : Fin 13) : w v = w 0 := by
  have hstep : ∀ v, w v = w (v - 1) := fun v => by
    have := congrFun h v
    rw [relBd_apply, Pi.zero_apply] at this
    exact (eq_neg_of_add_eq_zero_left this).trans (by simp [CharTwo.neg_eq])
  induction v using Fin.induction with
  | zero => rfl
  | succ i ih => rw [hstep i.succ, ← Fin.coeSucc_eq_succ, add_sub_cancel_right, ih]

/-- A component labelling decides reachability. -/
theorem reachable_iff_label {N : Type*} {G : SimpleGraph N} (ℓ : N → ℕ) (par : N → N) (n : ℕ)
    (h1 : ∀ x y, G.Adj x y → ℓ x = ℓ y) (h2 : ∀ x, par x = x ∨ G.Adj x (par x))
    (h3 : ∀ x y, ℓ x = ℓ y → par^[n] x = par^[n] y) {x y : N} :
    G.Reachable x y ↔ ℓ x = ℓ y :=
  UnionFind.Ring.reachable_iff_label ℓ par n h1 h2 h3

/-- Nodes of the subdivided graph. -/
abbrev N := Fin 13 ⊕ Fin 13

/-- A labelling of the components of `halfGraph ends H`, checked by `decide`. -/
structure Lab (H : Finset (Fin 13 × Bool)) where
  ℓ : N → ℕ
  par : N → N
  n : ℕ
  h1 : ∀ x y : N, ∀ h ∈ H, ((x = .inl (endOf ends h) ∧ y = .inr h.1) ∨
    (y = .inl (endOf ends h) ∧ x = .inr h.1)) → ℓ x = ℓ y
  h2 : ∀ x, par x = x ∨ ∃ h ∈ H, ((x = .inl (endOf ends h) ∧ par x = .inr h.1) ∨
    (par x = .inl (endOf ends h) ∧ x = .inr h.1))
  h3 : ∀ x y, ℓ x = ℓ y → par^[n] x = par^[n] y

variable {H : Finset (Fin 13 × Bool)}

theorem Lab.reach (L : Lab H) {x y : N} : (halfGraph ends H).Reachable x y ↔ L.ℓ x = L.ℓ y :=
  reachable_iff_label (G := halfGraph ends H) L.ℓ L.par L.n
    (fun x y ⟨h, hh, hxy⟩ => L.h1 x y h hh hxy) L.h2 L.h3

/-- Oddness read off a labelling. -/
def Lab.odd (L : Lab H) (p : N) : Prop :=
  ∑ v ∈ univ.filter (fun v : Fin 13 => L.ℓ p = L.ℓ (.inl v)), σ v = 1

instance (L : Lab H) : DecidablePred L.odd := fun _ => by unfold Lab.odd; infer_instance

theorem Lab.isOdd_iff (L : Lab H) {p : N} : IsOdd ends O H σ p ↔ L.odd p := by
  unfold IsOdd Lab.odd
  simp only [L.reach, O, not_false_eq_true, implies_true, true_and]

theorem Lab.growSome_eq (L : Lab H) {C : N → Prop} {H' : Finset (Fin 13 × Bool)}
    (h : ∀ i, i ∈ H' ↔ i ∈ H ∨ (∃ p, C p ∧ L.odd p ∧ L.ℓ p = L.ℓ (.inl (endOf ends i))) ∨
      ∃ p, C p ∧ L.odd p ∧ L.ℓ p = L.ℓ (.inr i.1)) :
    growSome ends O σ C H = H' := by
  ext i
  rw [mem_growSome]
  unfold Grows
  simp only [L.isOdd_iff, L.reach]
  exact (h i).symm

/-! ### The key of DN Section 5: the number of boundary vertices -/

variable (H) in
open Classical in
/-- The **boundary size** of the cluster of `p` (DN Sections 4–5): the number of its vertices
with an incident edge not grown completely. -/
noncomputable def bverts (p : N) : ℕ :=
  #(univ.filter fun v : Fin 13 => (halfGraph ends H).Reachable p (.inl v) ∧
    ∃ e : Fin 13, (v = e ∨ v = e + 1) ∧ ¬ ((e, false) ∈ H ∧ (e, true) ∈ H))

variable (H) in
/-- A round of weighted growth with tie "all": the clusters grown are odd, of smallest boundary
size, and every odd cluster of smallest boundary size is grown. -/
def TieAll (C : N → Prop) : Prop :=
  (∃ p, C p ∧ IsOdd ends O H σ p) ∧
  (∀ p, C p → IsOdd ends O H σ p ∧ ∀ q, IsOdd ends O H σ q → bverts H p ≤ bverts H q) ∧
  ∀ q, IsOdd ends O H σ q → (∀ q', IsOdd ends O H σ q' → bverts H q ≤ bverts H q') →
    ∃ p, C p ∧ (halfGraph ends H).Reachable p q

def Lab.bverts (L : Lab H) (p : N) : ℕ :=
  #(univ.filter fun v : Fin 13 => L.ℓ p = L.ℓ (.inl v) ∧
    ∃ e : Fin 13, (v = e ∨ v = e + 1) ∧ ¬ ((e, false) ∈ H ∧ (e, true) ∈ H))

theorem Lab.tieAll_iff (L : Lab H) {C : N → Prop} :
    TieAll H C ↔ (∃ p, C p ∧ L.odd p) ∧
      (∀ p, C p → L.odd p ∧ ∀ q, L.odd q → L.bverts p ≤ L.bverts q) ∧
      ∀ q, L.odd q → (∀ q', L.odd q' → L.bverts q ≤ L.bverts q') →
        ∃ p, C p ∧ L.ℓ p = L.ℓ q := by
  unfold TieAll Ring13.bverts Lab.bverts
  simp only [L.isOdd_iff, L.reach]

/-! ### The run -/

/-- The components before the first round. -/
def L0 : Lab ∅ where
  ℓ := Sum.elim (fun v => v) (fun e => 13 + e)
  par := id
  n := 0
  h1 := by decide
  h2 := by decide
  h3 := by decide

/-- The half-edges grown after round 1. -/
def H1 : Finset (Fin 13 × Bool) :=
  {(0, false), (1, true), (2, false), (2, true), (3, false), (3, true),
    (4, false), (5, true), (6, false), (6, true), (7, false), (7, true),
    (8, false), (9, true), (10, false), (12, true)}

/-- The components after round 1. -/
def L1 : Lab H1 where
  ℓ := Sum.elim ![0, 1, 2, 2, 2, 5, 6, 6, 6, 9, 10, 11, 12] ![0, 2, 2, 2, 2, 6, 6, 6, 6, 10, 10,
      24, 0]
  par := Sum.elim ![.inl 0, .inl 1, .inl 2, .inr 2, .inr 3, .inl 5, .inl 6, .inr 6, .inr 7, .inl 9,
      .inl 10, .inl 11, .inl 12]
    ![.inl 0, .inl 2, .inl 2, .inl 3, .inl 4, .inl 6, .inl 6, .inl 7, .inl 8, .inl 10, .inl 10,
        .inr 11, .inl 0]
  n := 5
  h1 := by decide
  h2 := by decide
  h3 := by decide

/-- The half-edges grown after round 2. -/
def H2 : Finset (Fin 13 × Bool) :=
  {(0, false), (0, true), (1, true), (2, false), (2, true), (3, false),
    (3, true), (4, false), (5, true), (6, false), (6, true), (7, false),
    (7, true), (8, false), (9, false), (9, true), (10, false), (10, true),
    (12, false), (12, true)}

/-- The components after round 2. -/
def L2 : Lab H2 where
  ℓ := Sum.elim ![0, 0, 2, 2, 2, 5, 6, 6, 6, 9, 9, 9, 0] ![0, 2, 2, 2, 2, 6, 6, 6, 6, 9, 9, 24, 0]
  par := Sum.elim ![.inl 0, .inr 0, .inl 2, .inr 2, .inr 3, .inl 5, .inl 6, .inr 6, .inr 7, .inl 9,
      .inr 9, .inr 10, .inr 12]
    ![.inl 0, .inl 2, .inl 2, .inl 3, .inl 4, .inl 6, .inl 6, .inl 7, .inl 8, .inl 9, .inl 10,
        .inr 11, .inl 0]
  n := 5
  h1 := by decide
  h2 := by decide
  h3 := by decide

/-- The single component after round 3. -/
def L3 : Lab univ where
  ℓ := fun _ => 0
  par := Sum.elim
    ![.inl 0, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5, .inr 7, .inr 8, .inr 9, .inr 10,
        .inr 11, .inr 12]
    ![.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5, .inl 6, .inl 8, .inl 9, .inl 10, .inl 11,
        .inl 12, .inl 0]
  n := 13
  h1 := by decide
  h2 := by decide
  h3 := by decide

/-- The clusters grown in the three rounds, named by one vertex each. -/
def C1 : N → Prop := (· ∈ ({.inl 0, .inl 2, .inl 3, .inl 4, .inl 6, .inl 7, .inl 8, .inl 10} :
  Finset N))
/-- Round 2 grows the clusters of `0` and `10`. -/
def C2 : N → Prop := (· ∈ ({.inl 0, .inl 10} : Finset N))
/-- Round 3 grows the clusters of `0`, `2`, `6` and `9`. -/
def C3 : N → Prop := (· ∈ ({.inl 0, .inl 2, .inl 6, .inl 9} : Finset N))

instance : DecidablePred C1 := fun _ => by unfold C1; infer_instance
instance : DecidablePred C2 := fun _ => by unfold C2; infer_instance
instance : DecidablePred C3 := fun _ => by unfold C3; infer_instance

theorem round1 : growSome ends O σ C1 ∅ = H1 := L0.growSome_eq (by decide)
theorem round2 : growSome ends O σ C2 H1 = H2 := L1.growSome_eq (by decide)
theorem round3 : growSome ends O σ C3 H2 = univ := L2.growSome_eq (by decide)

theorem tieAll1 : TieAll ∅ C1 := L0.tieAll_iff.2 (by decide)
theorem tieAll2 : TieAll H1 C2 := L1.tieAll_iff.2 (by decide)
theorem tieAll3 : TieAll H2 C3 := L2.tieAll_iff.2 (by decide)

theorem not_isOdd_univ (p : N) : ¬ IsOdd ends O univ σ p := by
  rw [L3.isOdd_iff]; revert p; decide

/-! ### Peeling -/

/-- The spanning tree: all edges but `0`. -/
def F : Finset (Fin 13) := univ.erase 0

theorem grownEdges_univ : grownEdges (univ : Finset (Fin 13 × Bool)) = univ := by decide

theorem relBd_const (c : F2) : relBd ends O (fun _ => c) = 0 := by
  funext v; rw [relBd_apply]; exact CharTwo.add_self_eq_zero c

theorem isForest_F : IsForest ends O F := by
  intro w hw h0
  have h00 : w 0 = 0 := hw 0 (by simp [F])
  funext v; rw [const_of_relBd h0 v, h00]; rfl

theorem spans_F : Spans ends O (grownEdges univ) F := by
  refine ⟨subset_univ _, fun w _ => ⟨w + fun _ => w 0, fun e he => ?_, ?_⟩⟩
  · have : e = 0 := by simpa [F] using he
    subst this; exact CharTwo.add_self_eq_zero _
  · rw [map_add, relBd_const, add_zero]

/-! ### The counterexample -/

/-- **Delfosse–Nickerson's weighted growth (Section 5) with tie "all" does not satisfy their
Theorem 1.** On the cycle of length `13`, every relative cycle of weight below `d = 13` is zero, and
the error `z` on six edges has `t + 2s = 12 < 13`. Three rounds of weighted growth (`TieAll`: the
odd clusters with the fewest boundary vertices grow, all of them) grow every half-edge, and no
cluster is odd. The peeling decoder on the spanning tree `F` has a complete run, and every complete
run returns a correction `C` with `z + C ≠ 0`, a nontrivial logical operator. -/
theorem ring13_counterexample :
    (∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < 13 →
      w ∈ (⊥ : Submodule F2 (Fin 13 → F2))) ∧
    #(∅ : Finset (Fin 13)) + 2 * #(univ.filter (z · ≠ 0) \ ∅) < 13 ∧
    relBd ends O z = σ ∧
    growSome ends O σ C3 (growSome ends O σ C2 (growSome ends O σ C1 (initHalves ∅))) = univ ∧
    TieAll (initHalves ∅) C1 ∧ TieAll H1 C2 ∧ TieAll H2 C3 ∧
    (∀ p, ¬ IsOdd ends O univ σ p) ∧
    IsForest ends O F ∧ Spans ends O (grownEdges univ) F ∧
    (∃ σ' C, Run ends O (F, relBd ends O z, 0) (∅, σ', C)) ∧
    ∀ σ' C, Run ends O (F, relBd ends O z, 0) (∅, σ', C) →
      z + C ∉ (⊥ : Submodule F2 (Fin 13 → F2)) := by
  have hinit : initHalves (∅ : Finset (Fin 13)) = ∅ := by decide
  have hz : z ∈ supp (grownEdges (univ : Finset (Fin 13 × Bool))) := by
    rw [grownEdges_univ]; exact fun e he => absurd (mem_univ e) he
  have hpeel := peeling_decoder isForest_F spans_F hz
  refine ⟨fun w h0 hlt => ?_, by decide, relBd_z, ?_, hinit ▸ tieAll1, tieAll2, tieAll3,
    not_isOdd_univ, isForest_F, spans_F, hpeel.1, fun σ' C hrun => ?_⟩
  · rw [Submodule.mem_bot]
    rcases F2.eq_zero_or_eq_one (w 0) with h | h
    · funext v; rw [const_of_relBd h0 v, h]; rfl
    · exfalso
      have : univ.filter (w · ≠ 0) = univ := by
        ext v; simp [const_of_relBd h0 v, h]
      rw [this] at hlt
      exact absurd hlt (by decide)
  · rw [hinit, round1, round2, round3]
  · -- the correction is the complement of the error
    have hc : (fun e => 1 + z e) ∈ supp F := fun e he => by
      have : e = 0 := by simpa [F] using he
      subst this; decide
    have hcσ : relBd ends O (fun e => 1 + z e) = relBd ends O z := by
      rw [show (fun e => 1 + z e) = (fun _ => (1 : F2)) + z from rfl, map_add, relBd_const,
        zero_add]
    rw [Run.eq_of_isForest isForest_F hrun hc hcσ, Submodule.mem_bot]
    decide

end UnionFind.Ring13
