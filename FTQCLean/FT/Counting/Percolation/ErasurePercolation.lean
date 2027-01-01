/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.ErasureThreshold
import FTQCLean.FT.Noise.Models.FaultWeightMarginal

/-!
# The erasure threshold of the toric code reduced to the one-arm event of bond percolation

Stace, Barrett and Doherty (arXiv:0904.3556) identify the erasure threshold of the toric code with
the critical point `1/2` of bond percolation on `ℤ²`. This file proves the geometric half of that
statement. With independent erasures of rate `p`, the probability that the erasure of the `L × L`
torus carries a closed chain that is not a stabilizer is at most `L² θ(p, n)` for every `n` with
`2 n + 1 ≤ L` (`Toric.prob_erasedCycle_le_arm`). Here `θ(p, n)` is the probability, for bond
percolation of density `p` on the box `[-n, n]²` of `ℤ²`, that an open path joins the origin to the
boundary of the box (`Toric.armProb`).

The reason: a nontrivial simple cycle cannot stay within distance `n - 1` of its start, since a cut
outside that box would then see no crossing and the cycle would be a stabilizer
(`bounds_iff_winding_eq_zero`). Its first exit from the box is an open path from the start to the
boundary, inside a box that embeds into the torus, and independent erasures restrict to independent
bond percolation on the box (`sum_faultWeight_comp`).

So any proof of exponential decay of `θ(p, n)` for `p < 1/2` gives the erasure threshold `1/2`
(`Toric.prob_erasedCycle_le_of_decay`). That decay (Kesten, Menshikov, Aizenman–Barsky,
Duminil-Copin–Tassion) is not proved here; it is a hypothesis.
-/

open Finset

namespace Toric

variable {L : ℕ}

/-! ### Bond percolation on a box of `ℤ²` -/

/-- The sup norm on `ℤ²`. -/
def znorm (v : ℤ × ℤ) : ℕ := max v.1.natAbs v.2.natAbs

/-- The vertex reached after `k` steps of the word `u` from the origin. -/
def pos (u : List (Fin 4)) (k : ℕ) : ℤ × ℤ := SqWalk.disp (u.take k)

/-- The edges of `ℤ²`: the base vertex and the direction, `0` for `+x` and `1` for `+y`. -/
abbrev ZEdge := (ℤ × ℤ) × Fin 2

/-- The edge of the step `d` from `v`. -/
def zedge (v : ℤ × ℤ) : Fin 4 → ZEdge
  | 0 => (v, 0)
  | 1 => (v - (1, 0), 0)
  | 2 => (v, 1)
  | 3 => (v - (0, 1), 1)

/-- The other end of an edge. -/
def zend (e : ZEdge) : ℤ × ℤ := e.1 + if e.2 = 0 then (1, 0) else (0, 1)

/-- The edges of the box `[-n, n]²`. -/
def boxE (n : ℕ) : Finset ZEdge :=
  ((Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n) ×ˢ univ).filter fun e => znorm (zend e) ≤ n

/-- **The one-arm event in the box**: an open path from the origin that stays strictly inside the
box until its last vertex, on the boundary. -/
def ArmZ (n : ℕ) (ω : Finset ZEdge) : Prop :=
  ∃ u : List (Fin 4), (∀ k < u.length, znorm (pos u k) < n) ∧ n ≤ znorm (pos u u.length) ∧
    ∀ k (hk : k < u.length), zedge (pos u k) (u.get ⟨k, hk⟩) ∈ ω

open Classical in
/-- **The one-arm probability** `θ(p, n)` of bond percolation of density `p` on the box. -/
noncomputable def armProb (p : ℝ) (n : ℕ) : ℝ :=
  ∑ ω : Finset (boxE n), faultWeight (fun _ => p) ω *
    if ArmZ n (ω.map (Function.Embedding.subtype _)) then 1 else 0

/-! ### The box inside the torus -/

/-- The vertex of the torus at displacement `v` from `x`. -/
def phi (x : Site L) (v : ℤ × ℤ) : Site L := ((finRotate L ^ v.1) x.1, (finRotate L ^ v.2) x.2)

/-- The edge of the torus at displacement `e` from `x`. -/
def psi (x : Site L) (e : ZEdge) : Edge L :=
  if e.2 = 0 then edgeOf (phi x e.1) 0 else edgeOf (phi x e.1) 2

theorem rot_comp (c : ℤ) (y : Fin L) :
    finRotate L ((finRotate L ^ c) y) = (finRotate L ^ (c + 1)) y := by
  rw [show c + 1 = 1 + c by ring, zpow_one_add, Equiv.Perm.mul_apply]

theorem rotSymm_comp (c : ℤ) (y : Fin L) :
    (finRotate L).symm ((finRotate L ^ c) y) = (finRotate L ^ (c - 1)) y := by
  rw [show c - 1 = -1 + c by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def]

theorem edgeOf_phi (x : Site L) (v : ℤ × ℤ) (d : Fin 4) :
    edgeOf (phi x v) d = psi x (zedge v d) := by
  fin_cases d
  · rfl
  · simp only [psi, zedge, phi, edgeOf, Prod.fst_sub, Prod.snd_sub, sub_zero, ↓reduceIte,
      rot_comp, sub_add_cancel, Fin.isValue]
  · rfl
  · simp only [psi, zedge, phi, edgeOf, Prod.fst_sub, Prod.snd_sub, sub_zero, rotSymm_comp,
      Fin.isValue, one_ne_zero, ↓reduceIte]

theorem psi_zero (x : Site L) (v : ℤ × ℤ) :
    psi x (v, 0) = .inl ((finRotate L ^ (v.1 + 1)) x.1, (finRotate L ^ v.2) x.2) := by
  simp only [psi, ↓reduceIte, edgeOf, phi, rot_comp]

theorem psi_one (x : Site L) (v : ℤ × ℤ) :
    psi x (v, 1) = .inr ((finRotate L ^ v.1) x.1, (finRotate L ^ v.2) x.2) := by
  simp only [psi, Fin.isValue, one_ne_zero, ↓reduceIte, edgeOf, phi]

/-- Distinct powers of the rotation, closer than `L`, move a point to distinct points. -/
theorem rot_zpow_inj (hL : 2 ≤ L) {a b : ℤ} (y : Fin L)
    (h : (finRotate L ^ a) y = (finRotate L ^ b) y) (hab : |a - b| < L) : a = b := by
  have hcyc := (isCycle_finRotate_of_le hL).isCycleOn
  have hset : {z | finRotate L z ≠ z} = ((univ : Finset (Fin L)) : Set (Fin L)) := by
    ext z
    simp only [Set.mem_ofPred_eq, coe_univ, Set.mem_univ, iff_true]
    exact rotate_ne hL z
  rw [hset] at hcyc
  have hfix : (finRotate L ^ (a - b)) ((finRotate L ^ b) y) = (finRotate L ^ b) y := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, h]
  rw [hcyc.zpow_apply_eq (mem_univ _), card_univ, Fintype.card_fin] at hfix
  have := Int.eq_zero_of_abs_lt_dvd hfix hab
  omega

theorem mem_boxE {n : ℕ} {e : ZEdge} : e ∈ boxE n ↔
    -(n : ℤ) ≤ e.1.1 ∧ e.1.1 ≤ n ∧ -(n : ℤ) ≤ e.1.2 ∧ e.1.2 ≤ n ∧ znorm (zend e) ≤ n := by
  simp [boxE, and_assoc]

/-- **The box embeds into the torus** when `2 n + 1 ≤ L`. -/
theorem psi_injOn (hL : 2 ≤ L) {n : ℕ} (hn : 2 * n + 1 ≤ L) (x : Site L) {e e' : ZEdge}
    (he : e ∈ boxE n) (he' : e' ∈ boxE n) (h : psi x e = psi x e') : e = e' := by
  rw [mem_boxE] at he he'
  obtain ⟨⟨a, b⟩, i⟩ := e
  obtain ⟨⟨a', b'⟩, i'⟩ := e'
  simp only at he he'
  have hLz : (2 * n + 1 : ℤ) ≤ L := by exact_mod_cast hn
  fin_cases i <;> fin_cases i' <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, psi_zero, psi_one, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at h
  · have h1 := rot_zpow_inj hL _ h.1 (by rw [abs_lt]; constructor <;> linarith)
    have h2 := rot_zpow_inj hL _ h.2 (by rw [abs_lt]; constructor <;> linarith)
    simp only [Fin.zero_eta, Fin.isValue, Prod.mk.injEq, and_true]
    exact ⟨by linarith, h2⟩
  · have h1 := rot_zpow_inj hL _ h.1 (by rw [abs_lt]; constructor <;> linarith)
    have h2 := rot_zpow_inj hL _ h.2 (by rw [abs_lt]; constructor <;> linarith)
    simp only [Fin.mk_one, Fin.isValue, Prod.mk.injEq, and_true]
    exact ⟨h1, h2⟩

/-- The box as edges of the torus around `x`. -/
def boxEmb (hL : 2 ≤ L) {n : ℕ} (hn : 2 * n + 1 ≤ L) (x : Site L) : boxE n ↪ Edge L :=
  ⟨fun e => psi x e.val, fun e e' h => Subtype.ext (psi_injOn hL hn x e.property e'.property h)⟩

/-- The one-arm event around `x` in the torus. -/
def ArmT (hL : 2 ≤ L) {n : ℕ} (hn : 2 * n + 1 ≤ L) (x : Site L) (ε : Finset (Edge L)) : Prop :=
  ArmZ n ((univ.filter fun e : boxE n => boxEmb hL hn x e ∈ ε).map (Function.Embedding.subtype _))

open Classical in
/-- **The one-arm event around a vertex of the torus has probability `θ(p, n)`.** -/
theorem prob_armT (hL : 2 ≤ L) {n : ℕ} (hn : 2 * n + 1 ≤ L) (x : Site L) (p : ℝ) :
    ∑ ε : Finset (Edge L), faultWeight (fun _ => p) ε * (if ArmT hL hn x ε then 1 else 0) =
      armProb p n := by
  have := sum_faultWeight_comp (boxEmb hL hn x) (fun _ => p)
    (fun ω => if ArmZ n (ω.map (Function.Embedding.subtype _)) then 1 else 0)
  rw [show ((fun _ => p) ∘ ⇑(boxEmb hL hn x)) = fun _ => p from rfl] at this
  unfold ArmT armProb
  convert this using 1

/-! ### Positions along a word -/

theorem abs_of_znorm_lt {v : ℤ × ℤ} {n : ℕ} (h : znorm v < n) :
    -(n : ℤ) < v.1 ∧ v.1 < n ∧ -(n : ℤ) < v.2 ∧ v.2 < n := by
  simp only [znorm, max_lt_iff] at h
  omega

theorem pos_le_take {u : List (Fin 4)} {k m : ℕ} (hk : k ≤ m) : pos (u.take m) k = pos u k := by
  simp only [pos, List.take_take, Nat.min_eq_left hk]

theorem pos_succ {u : List (Fin 4)} {k : ℕ} (hk : k < u.length) :
    pos u (k + 1) = pos u k + SqWalk.step (u.get ⟨k, hk⟩) := by
  simp only [pos, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    SqWalk.disp_append, List.get_eq_getElem]
  simp [SqWalk.disp]

theorem endpt_take (x : Site L) (c : List (Fin 4)) (k : ℕ) :
    endpt x (c.take k) = phi x (pos c k) := by
  rw [endpt_eq]; rfl

theorem edge_mem_edges (x : Site L) (c : List (Fin 4)) {k : ℕ} (hk : k < c.length) :
    edgeOf (endpt x (c.take k)) (c.get ⟨k, hk⟩) ∈ edges x c :=
  mem_edges_iff.2 ⟨c.take k, c.get ⟨k, hk⟩, c.drop (k + 1), by
    rw [List.get_eq_getElem, ← List.drop_eq_getElem_cons hk, List.take_append_drop], rfl⟩

theorem exists_index_of_mem_edges {x : Site L} {c : List (Fin 4)} {e : Edge L}
    (he : e ∈ edges x c) : ∃ k, ∃ hk : k < c.length,
      e = psi x (zedge (pos c k) (c.get ⟨k, hk⟩)) := by
  obtain ⟨a, d, c', rfl, rfl⟩ := mem_edges_iff.1 he
  refine ⟨a.length, by simp, ?_⟩
  have h1 : (a ++ d :: c').take a.length = a := by simp
  have h2 : (a ++ d :: c').get ⟨a.length, by simp⟩ = d := by simp
  rw [h2, ← edgeOf_phi, ← endpt_take, h1]

theorem vec_apply_eq_zero {l : List (Edge L)} {e : Edge L} (he : e ∉ l) :
    GreedyMatching.vec l e = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mem_cons, not_or] at he
    rw [GreedyMatching.vec_cons, Pi.add_apply, ih he.2, Pi.single_eq_of_ne he.1, add_zero]

/-! ### A nontrivial cycle leaves every box of radius below `L / 2` -/

/-- **A closed walk that stays within distance `n - 1` of its start is a stabilizer**, when
`2 n + 1 ≤ L`: a cut outside the box sees no edge of it. -/
theorem vec_mem_of_confined (hL : 2 ≤ L) {n : ℕ} (hn : 2 * n + 1 ≤ L) {x : Site L}
    {c : List (Fin 4)} (hcl : endpt x c = x) (hconf : ∀ k ≤ c.length, znorm (pos c k) < n) :
    GreedyMatching.vec (edges x c) ∈ (toricCode L hL).C_Z := by
  set cut : Site L := ((finRotate L ^ ((n : ℤ) + 1)) x.1, (finRotate L ^ (n : ℤ)) x.2)
  have hLz : (2 * n + 1 : ℤ) ≤ L := by exact_mod_cast hn
  have hb := boundary_vec_edges hcl
  have hno1 : ∀ j, (Sum.inl (cut.1, j) : Edge L) ∉ edges x c := by
    intro j hj
    obtain ⟨k, hk, he⟩ := exists_index_of_mem_edges hj
    have hp := abs_of_znorm_lt (hconf k hk.le)
    generalize c.get ⟨k, hk⟩ = d at he
    fin_cases d <;>
      simp only [zedge, Fin.isValue, psi_zero, psi_one, Sum.inl.injEq, reduceCtorEq,
        Prod.mk.injEq, Prod.fst_sub, Prod.snd_sub,
        sub_add_cancel, cut] at he
    · have := rot_zpow_inj hL _ he.1.symm (by rw [abs_lt]; constructor <;> linarith)
      linarith
    · have := rot_zpow_inj hL _ he.1.symm (by rw [abs_lt]; constructor <;> linarith)
      linarith
  have hno2 : ∀ i, (Sum.inr (i, cut.2) : Edge L) ∉ edges x c := by
    intro i hi
    obtain ⟨k, hk, he⟩ := exists_index_of_mem_edges hi
    have hp := abs_of_znorm_lt (hconf k hk.le)
    generalize c.get ⟨k, hk⟩ = d at he
    fin_cases d <;>
      simp only [zedge, Fin.isValue, psi_zero, psi_one, Sum.inr.injEq, reduceCtorEq,
        Prod.mk.injEq, Prod.fst_sub, Prod.snd_sub,
        sub_zero, cut] at he
    · have := rot_zpow_inj hL _ he.2.symm (by rw [abs_lt]; constructor <;> linarith)
      linarith
    · have := rot_zpow_inj hL _ he.2.symm (by rw [abs_lt]; constructor <;> linarith)
      linarith
  have hw : winding cut (GreedyMatching.vec (edges x c)) = 0 := by
    simp only [winding, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero]
    exact ⟨sum_eq_zero fun j _ => vec_apply_eq_zero (hno1 j),
      sum_eq_zero fun i _ => vec_apply_eq_zero (hno2 i)⟩
  obtain ⟨a, ha⟩ := (bounds_iff_winding_eq_zero hL cut hb).2 hw
  exact (mem_zStabilizers_iff hL _).2 ⟨a, ha⟩

theorem zedge_mem_boxE {v : ℤ × ℤ} {n : ℕ} (hv : znorm v < n) (d : Fin 4) : zedge v d ∈ boxE n := by
  have := abs_of_znorm_lt hv
  rw [mem_boxE]
  fin_cases d <;> simp only [zedge, zend, znorm, Fin.isValue, ↓reduceIte, one_ne_zero,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, sub_zero, add_zero, max_le_iff] <;>
    omega

/-- **The first exit of a nontrivial simple cycle from the box is a one-arm event.** -/
theorem armT_of_cycle (hL : 2 ≤ L) {n : ℕ} (hn : 2 * n + 1 ≤ L)
    {ε : Finset (Edge L)} {x : Site L} {c : List (Fin 4)} (hC : IsCycleIn ε x c)
    (hnt : GreedyMatching.vec (edges x c) ∉ (toricCode L hL).C_Z) : ArmT hL hn x ε := by
  classical
  have hex : ∃ k, k ≤ c.length ∧ n ≤ znorm (pos c k) := by
    by_contra hno
    push Not at hno
    exact hnt (vec_mem_of_confined hL hn hC.2.1 hno)
  set k₀ := Nat.find hex
  have hk₀ := Nat.find_spec hex
  have hmin : ∀ k < k₀, znorm (pos c k) < n := fun k hk => by
    have := Nat.find_min hex hk
    push Not at this
    exact this (by omega)
  refine ⟨c.take k₀, ?_, ?_, ?_⟩
  · intro k hk
    rw [List.length_take, Nat.min_eq_left hk₀.1] at hk
    rw [pos_le_take hk.le]
    exact hmin k hk
  · rw [List.length_take, Nat.min_eq_left hk₀.1, pos_le_take le_rfl]
    exact hk₀.2
  · intro k hk
    rw [List.length_take, Nat.min_eq_left hk₀.1] at hk
    have hkc : k < c.length := by omega
    have hget : (c.take k₀).get ⟨k, by simp; omega⟩ = c.get ⟨k, hkc⟩ := by simp
    rw [pos_le_take hk.le, hget]
    have hbox := zedge_mem_boxE (hmin k hk) (c.get ⟨k, hkc⟩)
    refine mem_map.2 ⟨⟨_, hbox⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    change psi x (zedge (pos c k) (c.get ⟨k, hkc⟩)) ∈ ε
    rw [← edgeOf_phi, ← endpt_take]
    exact hC.2.2.2.2 _ (edge_mem_edges x c hkc)

open Classical in
/-- **The erasure threshold of the toric code is reduced to the one-arm probability of bond
percolation.** For independent erasures of rate `p` on the `L × L` torus and `n` with
`2 n + 1 ≤ L`, the erasure carries a closed chain that is not a `Z` stabilizer with probability at
most `L² θ(p, n)`, where `θ(p, n) = armProb p n` is the probability that an open path joins the
origin to the boundary of `[-n, n]²`. -/
theorem prob_erasedCycle_le_arm (hL : 2 ≤ L) {n : ℕ} (hn : 2 * n + 1 ≤ L) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ ε with ErasedCycle hL ε, faultWeight (fun _ => p) ε ≤ L ^ 2 * armProb p n := by
  have hw : ∀ ε : Finset (Edge L), 0 ≤ faultWeight (fun _ => p) ε :=
    faultWeight_nonneg (fun _ => hp0) fun _ => hp1
  calc _ ≤ ∑ ε with ∃ x ∈ (univ : Finset (Site L)), ArmT hL hn x ε,
        faultWeight (fun _ => p) ε := by
        refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun ε _ hε => ?_)
          fun ε _ _ => hw ε
        obtain ⟨z, hz, hb, hnt⟩ := hε
        obtain ⟨x, c, hC, hv⟩ := exists_nontrivial_cycle hL hb hnt
        refine ⟨x, mem_univ x, armT_of_cycle hL hn ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1,
          fun e he => hz e (F2.mem_support.1 (hC.2.2.2.2 e he))⟩ hv⟩
    _ ≤ ∑ x : Site L, ∑ ε with ArmT hL hn x ε, faultWeight (fun _ => p) ε :=
        sum_filter_exists_le (univ : Finset (Site L)) (fun x ε => ArmT hL hn x ε) _ hw
    _ = ∑ _x : Site L, armProb p n := by
        refine sum_congr rfl fun x _ => ?_
        rw [← prob_armT hL hn x p, sum_filter]
        refine sum_congr rfl fun ε _ => ?_
        split_ifs <;> simp
    _ = L ^ 2 * armProb p n := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        simp [Fintype.card_prod, sq]

open Classical in
/-- **Exponential decay of the one-arm probability gives the erasure threshold.** If
`θ(p, n) ≤ C e^{-c n}` for every `n ≥ 1` (Kesten, Menshikov and Aizenman–Barsky prove this for
`p < 1/2`; it is a hypothesis here), then for `L ≥ 3` the erasure carries a nontrivial closed chain
with probability at most `L² C e^{-c ⌊(L - 1)/2⌋}`, which tends to `0`. -/
theorem prob_erasedCycle_le_of_decay (hL : 3 ≤ L) {p C c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdecay : ∀ n : ℕ, 1 ≤ n → armProb p n ≤ C * Real.exp (-c * n)) :
    ∑ ε with ErasedCycle (L := L) (by omega) ε, faultWeight (fun _ => p) ε ≤
      L ^ 2 * (C * Real.exp (-c * ((L - 1) / 2 : ℕ))) := by
  have h1 : 1 ≤ (L - 1) / 2 := by omega
  have h2 : 2 * ((L - 1) / 2) + 1 ≤ L := by omega
  refine (prob_erasedCycle_le_arm (by omega) h2 hp0 hp1).trans ?_
  exact mul_le_mul_of_nonneg_left (hdecay _ h1) (by positivity)

end Toric
