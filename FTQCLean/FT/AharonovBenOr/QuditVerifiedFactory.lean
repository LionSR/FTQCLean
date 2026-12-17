/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Pi

/-!
# A verified ancilla factory for qudit CSS codes with spread `3` per fault

This file redesigns the verified-zero factory of the Aharonov–Ben-Or construction in the qudit
Pauli-frame model, so that its output has a **bounded spread**: a branch with `s` faults, with
`3 s` below the number of verification copies, leaves at most `3 s` errors in each of the
two frames (modulo the stabilizers of the prepared state). The library's earlier factory
(`FactorySimultaneousSpread.simultaneousPreparation_distance_three`) has accepted outputs at
distance 2–3 from two faults, and its native target fills spread a phase fault to two sites
(`RecoveryTargetPhaseWitness.native_phaseHalf_not_one_site`); a spread budget `c * f` with
`t ≥ c * F` absorbs such spreads, and this factory meets it with `c = 3` per frame.

## The model (the qudit Pauli frame)

A qudit block of sites `ι` over a field `F` (dimension `p` for `F = ZMod p`) carries a Pauli
frame, a pair of vectors (the `X` and `Z` parts). The gadgets are tracked relative to the ideal
circuit, so that only errors appear, and the corrections are kept in the classical frame, never
applied. A `SUM` gate (control `a`, target `b`) maps the frames by `x_b += x_a`, `z_a -= z_b`
(Heisenberg propagation of qudit `X` and `Z`); a fault at one of its sites adds arbitrary errors
on the two qudits of that site. A transversal measurement records the frame part it reads plus
an arbitrary flip at every faulty site. An encoder is a black box of `K` locations: without
faults it outputs the ideal state, with any fault an arbitrary error on the whole block (this
covers every encoding circuit, whatever its spread).

All statements are in generic coordinates `(u, w)` with a sign `σ` (`σ = 1`: `|0̄⟩`, `u = x`,
`w = z`; `σ = -1`: `|+̄⟩`, `u = z`, `w = x`), so that one proof serves both states.

## The factory (`Qudit.Fac`)

1. **First check** (`Qudit.XV`): the output block `A` comes from an encoder. For each of
   `R + 1` copies `B_j` (from encoders), a transversal `SUM` copies `σ u_A` into `B_j` (and kicks
   `-σ w_{B_j}` back into `w_A`), and `B_j` is measured, giving the report
   `u_{B_j} + σ u_A + (faults)`. The estimate of `u_A` is the report chosen by the robust
   estimator `Qudit.robustIdx` (scaled by `σ⁻¹`).
2. **Second check**: for each of `R + 1` copies `C_j`, each itself checked as in step 1, a
   transversal `SUM` adds `σ u_{C_j}` into `u_A` and kicks `-σ w_A` into `w_{C_j}`, and `C_j` is
   measured in the conjugate basis. The estimate of `w_A` is the robust choice among these
   reports; the estimate of `u_A` is that of step 1 plus the estimates of the `u_{C_j}`.

The **robust estimator** (`Qudit.robustIdx`) chooses the report `j` minimizing the least `s` such
that at least `R + 1 - s` reports lie within `s` errors of it (modulo the stabilizers). If at
most `s` reports are corrupted and the others lie within `s` errors of the truth, with
`3 s < R + 1`, the chosen report lies within `3 s` errors of the truth (`Qudit.near_robustIdx`).

## Main statements

* `Qudit.near_robustIdx`: the robust estimator.
* `Qudit.XV.near_out_est`: the first check, with `3 s` errors for `s` faults of the copies.
* `Qudit.Fac.res_near_u`, `Qudit.Fac.res_near_w`: **the spread of the factory**: with `s` faults
  and `3 s < R + 1`, the residual frame (physical error minus tracked estimate) is within `3 s`
  errors of a stabilizer of the prepared state in each part.

## Restrictions

The frame model only (Pauli faults, chosen independently of the measurement outcomes); waits are
not locations; the ideal (fault-free) action of the encoders and the uniform randomness of ideal
outcomes are not modelled, only invariance of the estimator under the stabilizers (`Near` is
defined modulo them).

Source: D. Aharonov and M. Ben-Or, SIAM J. Comput. 38 (2008), Sections 5–7 (ancilla
preparation and verification for polynomial codes, sparse faults with bounded spread);
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 16.2 (survey) and Sections 13.1.2, 14.5.2 (verification of ancillas, deterministic use of
verified ancillas).
-/

open Finset

namespace ABOSpread.Qudit

variable {F : Type} [Field F] [DecidableEq F] {ι : Type} [Fintype ι]

/-! ### Weights -/

theorem hn_add_le (u v : ι → F) : hammingNorm (u + v) ≤ hammingNorm u + hammingNorm v := by
  classical
  unfold hammingNorm
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at hi ⊢
  by_contra h
  simp only [not_or, ne_eq, not_not] at h
  exact hi (by rw [h.1, h.2, add_zero])

theorem hn_neg (u : ι → F) : hammingNorm (-u) = hammingNorm u := by
  unfold hammingNorm
  simp

theorem hn_sub_le (u v : ι → F) : hammingNorm (u - v) ≤ hammingNorm u + hammingNorm v := by
  rw [sub_eq_add_neg]
  exact (hn_add_le _ _).trans (by rw [hn_neg])

theorem hn_smul {c : F} (hc : c ≠ 0) (u : ι → F) : hammingNorm (c • u) = hammingNorm u := by
  unfold hammingNorm
  simp [hc]

theorem hn_sum_le {α : Type} (s : Finset α) (f : α → ι → F) :
    hammingNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, hammingNorm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (hn_add_le _ _).trans (by omega)

/-! ### Closeness modulo a subspace -/

/-- `u` is within `k` errors of `v` modulo the subspace `P`. -/
def Near (P : Submodule F (ι → F)) (u v : ι → F) (k : ℕ) : Prop :=
  ∃ p ∈ P, hammingNorm (u - v - p) ≤ k

variable {P : Submodule F (ι → F)}

theorem Near.mono {u v : ι → F} {k k' : ℕ} (h : Near P u v k) (hk : k ≤ k') : Near P u v k' :=
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.trans hk⟩

theorem near_of_hn {u v : ι → F} {k : ℕ} (h : hammingNorm (u - v) ≤ k) : Near P u v k :=
  ⟨0, P.zero_mem, by simpa using h⟩

theorem Near.symm {u v : ι → F} {k : ℕ} (h : Near P u v k) : Near P v u k := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨-p, P.neg_mem hp, ?_⟩
  rw [show v - u - -p = -(u - v - p) by abel, hn_neg]
  exact h

theorem Near.trans {u v w : ι → F} {k k' : ℕ} (h : Near P u v k) (h' : Near P v w k') :
    Near P u w (k + k') := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨p', hp', h'⟩ := h'
  refine ⟨p + p', P.add_mem hp hp', ?_⟩
  rw [show u - w - (p + p') = (u - v - p) + (v - w - p') by abel]
  exact (hn_add_le _ _).trans (by omega)

theorem Near.add {u v u' v' : ι → F} {k k' : ℕ} (h : Near P u v k) (h' : Near P u' v' k') :
    Near P (u + u') (v + v') (k + k') := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨p', hp', h'⟩ := h'
  refine ⟨p + p', P.add_mem hp hp', ?_⟩
  rw [show u + u' - (v + v') - (p + p') = (u - v - p) + (u' - v' - p') by abel]
  exact (hn_add_le _ _).trans (by omega)

theorem Near.smul {u v : ι → F} {k : ℕ} (c : F) (hc : c ≠ 0) (h : Near P u v k) :
    Near P (c • u) (c • v) k := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨c • p, P.smul_mem c hp, ?_⟩
  rw [show c • u - c • v - c • p = c • (u - v - p) by simp [smul_sub], hn_smul hc]
  exact h

theorem Near.sum {α : Type} (s : Finset α) {f g : α → ι → F} {k : α → ℕ}
    (h : ∀ a ∈ s, Near P (f a) (g a) (k a)) :
    Near P (∑ a ∈ s, f a) (∑ a ∈ s, g a) (∑ a ∈ s, k a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, P.zero_mem, by simp⟩
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

/-! ### The robust estimator -/

/-- Counting the good reports: if every bad index costs at least one fault, at most `s` faults
leave at least `card α - s` good indices. -/
theorem card_le_filter_add {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (f : α → ℕ)
    {s : ℕ} (hf : ∀ a, ¬ p a → 1 ≤ f a) (hs : ∑ a, f a ≤ s) :
    Fintype.card α ≤ #(univ.filter p) + s := by
  classical
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset α)) p
  rw [card_univ] at h2
  have h1 : #(univ.filter fun a => ¬ p a) ≤ s := by
    calc _ = ∑ a ∈ univ.filter (fun a => ¬ p a), 1 := card_eq_sum_ones _
      _ ≤ ∑ a ∈ univ.filter (fun a => ¬ p a), f a :=
        sum_le_sum fun a ha => hf a (mem_filter.mp ha).2
      _ ≤ ∑ a, f a := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ s := hs
  omega

section Robust

variable {R : ℕ}

open Classical in
/-- The score of the report `j`: the least `s` such that at least `R + 1 - s` reports lie within
`s` errors of it. -/
noncomputable def score (P : Submodule F (ι → F)) (u : Fin (R + 1) → ι → F) (j : Fin (R + 1)) :
    ℕ :=
  Nat.find (⟨R + 1, by omega⟩ : ∃ s, R + 1 ≤ #(univ.filter fun k => Near P (u k) (u j) s) + s)

open Classical in
/-- **The robust estimator**: a report of least score. -/
noncomputable def robustIdx (P : Submodule F (ι → F)) (u : Fin (R + 1) → ι → F) : Fin (R + 1) :=
  (univ.exists_min_image (score P u) univ_nonempty).choose

open Classical in
/-- **The robust estimator is within `3 s` errors of the truth** when the reports outside a set
`K` of at least `R + 1 - s` reports are arbitrary, those of `K` lie within `s` errors of the truth
`T`, and `3 s < R + 1`. -/
theorem near_robustIdx (u : Fin (R + 1) → ι → F) (T : ι → F) (K : Finset (Fin (R + 1))) {s : ℕ}
    (hK : R + 1 ≤ #K + s) (hT : ∀ k ∈ K, Near P (u k) T s) (hs : 3 * s < R + 1) :
    Near P (u (robustIdx P u)) T (3 * s) := by
  obtain ⟨j, hj⟩ : K.Nonempty := by
    rw [← card_pos]
    omega
  set j' := robustIdx P u with hj'
  have hmin := (univ.exists_min_image (score P u) univ_nonempty).choose_spec.2
  have hscore : score P u j ≤ 2 * s := by
    unfold score
    refine Nat.find_min' _ ?_
    refine le_trans hK (Nat.add_le_add (card_le_card fun k hk => ?_) (by omega))
    rw [mem_filter]
    exact ⟨mem_univ _, by simpa [two_mul] using (hT k hk).trans (hT j hj).symm⟩
  have hle : score P u j' ≤ 2 * s := (hmin j (mem_univ _)).trans hscore
  have hspec : R + 1 ≤ #(univ.filter fun k => Near P (u k) (u j') (score P u j')) +
      score P u j' := by
    unfold score
    exact Nat.find_spec (p := fun s => R + 1 ≤ #(univ.filter fun k => Near P (u k) (u j') s) + s)
      ⟨R + 1, by omega⟩
  set N := univ.filter fun k => Near P (u k) (u j') (score P u j')
  have hunion : #(N ∪ K) ≤ R + 1 := (card_le_univ _).trans (by simp)
  have hi := card_union_add_card_inter N K
  obtain ⟨k, hk⟩ : (N ∩ K).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨hkN, hkK⟩ := mem_inter.mp hk
  have h1 : Near P (u k) (u j') (score P u j') := (mem_filter.mp hkN).2
  exact (h1.symm.trans (hT k hkK)).mono (by omega)

end Robust

/-! ### Faults of the elementary pieces -/

/-- A pair of frames: the `u` and `w` parts. -/
abbrev Pair (ι F : Type) : Type := (ι → F) × (ι → F)

/-- A branch of an encoder of `K` locations: its faulty locations and the error on its output,
which is `0` without faults. -/
structure Enc (K : ℕ) (ι F : Type) [Zero F] where
  /-- The faulty locations. -/
  supp : Finset (Fin K)
  /-- The error on the output block. -/
  err : (ι → F) × (ι → F)
  clean : supp = ∅ → err = 0

/-- The faults of a transversal `SUM` (or any transversal two-block gate): the errors added on
its first and second blocks. -/
structure SumF (ι F : Type) where
  /-- The errors on the first block. -/
  c : (ι → F) × (ι → F)
  /-- The errors on the second block. -/
  t : (ι → F) × (ι → F)

/-- The faulty sites of a transversal two-block gate. -/
def SumF.supp (e : SumF ι F) : Finset ι :=
  univ.filter fun i => e.c.1 i ≠ 0 ∨ e.c.2 i ≠ 0 ∨ e.t.1 i ≠ 0 ∨ e.t.2 i ≠ 0

/-- The faulty sites of a transversal measurement with flips `μ`. -/
def flipSupp (μ : ι → F) : Finset ι :=
  univ.filter fun i => μ i ≠ 0

theorem hn_le_flipSupp (μ : ι → F) : hammingNorm μ ≤ #(flipSupp μ) := le_rfl

theorem flipSupp_eq_empty {μ : ι → F} (h : flipSupp μ = ∅) : μ = 0 := by
  funext i
  by_contra hi
  have : i ∈ flipSupp μ := mem_filter.mpr ⟨mem_univ _, hi⟩
  rw [h] at this
  simp at this

theorem SumF.hn_le (e : SumF ι F) :
    hammingNorm e.c.1 ≤ #e.supp ∧ hammingNorm e.c.2 ≤ #e.supp ∧ hammingNorm e.t.1 ≤ #e.supp ∧
      hammingNorm e.t.2 ≤ #e.supp := by
  refine ⟨card_le_card ?_, card_le_card ?_, card_le_card ?_, card_le_card ?_⟩ <;>
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp [SumF.supp, hi]

theorem SumF.eq_zero (e : SumF ι F) (h : e.supp = ∅) : e.c = 0 ∧ e.t = 0 := by
  have hz : ∀ i, e.c.1 i = 0 ∧ e.c.2 i = 0 ∧ e.t.1 i = 0 ∧ e.t.2 i = 0 := by
    intro i
    by_contra hi
    have : i ∈ e.supp := mem_filter.mpr ⟨mem_univ _, by tauto⟩
    rw [h] at this
    simp at this
  refine ⟨Prod.ext (funext fun i => (hz i).1) (funext fun i => (hz i).2.1),
    Prod.ext (funext fun i => (hz i).2.2.1) (funext fun i => (hz i).2.2.2)⟩

/-! ### The first check -/

variable (K R : ℕ)

/-- A branch of one copy of the first check: its encoder, the `SUM` with the checked block (first
block: the checked block, second block: the copy) and the flips of its measurement. -/
structure Chk (ι F : Type) [Zero F] where
  /-- The encoder of the copy. -/
  enc : Enc K ι F
  /-- The faults of the `SUM`. -/
  sum : SumF ι F
  /-- The flips of the measurement of the copy. -/
  flip : ι → F

/-- The locations of one copy of the first check. -/
abbrev ChkL (K : ℕ) (ι : Type) : Type := Fin K ⊕ ι ⊕ ι

variable {K} in
/-- The faulty locations of one copy of the first check. -/
def Chk.supp (h : Chk K ι F) : Finset (ChkL K ι) :=
  h.enc.supp.disjSum (h.sum.supp.disjSum (flipSupp h.flip))

/-- A branch of the first check (`XV`): the encoder of the checked block and `R + 1` copies. -/
structure XV (ι F : Type) [Zero F] where
  /-- The encoder of the checked block. -/
  enc : Enc K ι F
  /-- The copies. -/
  chk : Fin (R + 1) → Chk K ι F

/-- The locations of the first check. -/
abbrev XVL (K R : ℕ) (ι : Type) : Type := Fin K ⊕ (Σ _ : Fin (R + 1), ChkL K ι)

variable {K R}

/-- The faulty locations of the first check. -/
def XV.supp (φ : XV K R ι F) : Finset (XVL K R ι) :=
  φ.enc.supp.disjSum (univ.sigma fun j => (φ.chk j).supp)

theorem Chk.card_supp (h : Chk K ι F) :
    #h.supp = #h.enc.supp + #h.sum.supp + #(flipSupp h.flip) := by
  simp [Chk.supp, card_disjSum, add_assoc]

theorem XV.card_supp (φ : XV K R ι F) :
    #φ.supp = #φ.enc.supp + ∑ j, #(φ.chk j).supp := by
  simp [XV.supp, card_disjSum, card_sigma]

theorem Chk.eq_zero (h : Chk K ι F) (hs : h.supp = ∅) :
    h.enc.err = 0 ∧ h.sum.c = 0 ∧ h.sum.t = 0 ∧ h.flip = 0 := by
  simp only [Chk.supp, disjSum_eq_empty] at hs
  exact ⟨h.enc.clean hs.1, (h.sum.eq_zero hs.2.1).1, (h.sum.eq_zero hs.2.1).2,
    flipSupp_eq_empty hs.2.2⟩

variable (σ : F)

/-- The `u` frame of the checked block before the copy `j`: the encoder error plus the `u` errors
of the earlier `SUM` faults (the `SUM` copies `σ u` out of the block and does not change it). -/
def XV.aU (φ : XV K R ι F) (j : ℕ) : ι → F :=
  φ.enc.err.1 + ∑ k ∈ univ.filter (fun k : Fin (R + 1) => (k : ℕ) < j), (φ.chk k).sum.c.1

/-- The `w` frame of the checked block before the copy `j`: the encoder error, the kickbacks
`-σ w` of the earlier copies (their encoder errors) and the `w` errors of the earlier faults. -/
def XV.aW (φ : XV K R ι F) (j : ℕ) : ι → F :=
  φ.enc.err.2 + ∑ k ∈ univ.filter (fun k : Fin (R + 1) => (k : ℕ) < j),
    (-(σ • (φ.chk k).enc.err.2) + (φ.chk k).sum.c.2)

/-- The report of the copy `k`: its measured `u` frame after the `SUM`, with the flips. -/
def XV.report (φ : XV K R ι F) (k : Fin (R + 1)) : ι → F :=
  (φ.chk k).enc.err.1 + σ • φ.aU k + (φ.chk k).sum.t.1 + (φ.chk k).flip

/-- The frame of the checked block after the first check. -/
def XV.out (φ : XV K R ι F) : Pair ι F :=
  (φ.aU (R + 1), φ.aW σ (R + 1))

/-- The estimate of the `u` frame of the checked block: the robust report, scaled by `σ⁻¹`. -/
noncomputable def XV.est (P : Submodule F (ι → F)) (φ : XV K R ι F) : ι → F :=
  σ⁻¹ • φ.report σ (robustIdx P (φ.report σ))

omit [DecidableEq F] [Fintype ι] in
/-- The step of the first check: the copy `j` adds its `SUM` fault to the `u` frame. -/
theorem XV.aU_succ (φ : XV K R ι F) (j : Fin (R + 1)) :
    φ.aU (j + 1) = φ.aU j + (φ.chk j).sum.c.1 := by
  unfold XV.aU
  have : univ.filter (fun k : Fin (R + 1) => (k : ℕ) < j + 1) =
      insert j (univ.filter fun k : Fin (R + 1) => (k : ℕ) < j) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | h) <;> omega
  rw [this, sum_insert (by simp), add_comm ((φ.chk j).sum.c.1), add_assoc]

/-- The `u` frame changes along the check only by the `SUM` faults after the time `k`. -/
theorem XV.hn_aU_sub (φ : XV K R ι F) (k : ℕ) :
    hammingNorm (φ.aU (R + 1) - φ.aU k) ≤ ∑ j, #(φ.chk j).sum.supp := by
  unfold XV.aU
  have hall : univ.filter (fun j : Fin (R + 1) => (j : ℕ) < R + 1) = univ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, iff_true]
    exact j.isLt
  rw [hall, ← sum_filter_add_sum_filter_not univ (fun j : Fin (R + 1) => (j : ℕ) < k)]
  rw [show φ.enc.err.1 + (∑ j ∈ univ.filter (fun j : Fin (R + 1) => (j : ℕ) < k),
      (φ.chk j).sum.c.1 + ∑ j ∈ univ.filter (fun j : Fin (R + 1) => ¬ (j : ℕ) < k),
      (φ.chk j).sum.c.1) - (φ.enc.err.1 + ∑ j ∈ univ.filter (fun j : Fin (R + 1) => (j : ℕ) < k),
      (φ.chk j).sum.c.1) = ∑ j ∈ univ.filter (fun j : Fin (R + 1) => ¬ (j : ℕ) < k),
      (φ.chk j).sum.c.1 by abel]
  refine (hn_sum_le _ _).trans ((sum_le_sum_of_subset (filter_subset _ _)).trans
    (sum_le_sum fun j _ => (φ.chk j).sum.hn_le.1))

/-- **The first check**: with `s` faults in the copies and `3 s < R + 1`, the estimate is within
`3 s` errors of the `u` frame of the checked block, modulo `P` (whatever the encoder of the
checked block did). -/
theorem XV.near_out_est (hσ : σ ≠ 0) (P : Submodule F (ι → F)) (φ : XV K R ι F)
    (hs : 3 * (∑ j, #(φ.chk j).supp) < R + 1) :
    Near P (φ.out σ).1 (φ.est σ P) (3 * ∑ j, #(φ.chk j).supp) := by
  classical
  set s := ∑ j, #(φ.chk j).supp
  set K := univ.filter fun k => (φ.chk k).supp = ∅
  have hK : R + 1 ≤ #K + s := by
    have h := card_le_filter_add (fun k => (φ.chk k).supp = ∅) (fun k => #(φ.chk k).supp)
      (s := s) (fun k hk => Nat.one_le_iff_ne_zero.mpr (by simpa using hk)) le_rfl
    simpa using h
  have hT : ∀ k ∈ K, Near P (φ.report σ k) (σ • φ.aU (R + 1)) s := by
    intro k hk
    obtain ⟨he, hc, ht, hf⟩ := (φ.chk k).eq_zero (mem_filter.mp hk).2
    refine near_of_hn ?_
    simp only [XV.report, he, ht, hf, Prod.fst_zero, zero_add, add_zero]
    rw [← smul_sub, hn_smul hσ, show φ.aU k - φ.aU (R + 1) = -(φ.aU (R + 1) - φ.aU k) by abel,
      hn_neg]
    exact (φ.hn_aU_sub k).trans (sum_le_sum fun j _ => by rw [Chk.card_supp]; omega)
  have h := (near_robustIdx (φ.report σ) _ K hK hT hs).smul σ⁻¹ (inv_ne_zero hσ)
  rw [smul_smul, inv_mul_cancel₀ hσ, one_smul] at h
  exact h.symm

/-- Without faults the first check outputs the ideal state. -/
theorem XV.out_eq_zero (φ : XV K R ι F) (h : φ.supp = ∅) : φ.out σ = 0 := by
  simp only [XV.supp, disjSum_eq_empty, sigma_eq_empty, mem_univ, true_implies] at h
  have hz := fun j => (φ.chk j).eq_zero (h.2 j)
  simp [XV.out, XV.aU, XV.aW, φ.enc.clean h.1, hz]

/-! ### The factory -/

variable (K R) in
/-- A branch of the factory: the first check of the output block, and `R + 1` copies for the
second check, each a first check, with the faults of its `SUM` (first block: the copy, second
block: the output block) and of its measurement. -/
structure Fac (ι F : Type) [Zero F] where
  /-- The first check of the output block. -/
  a : XV K R ι F
  /-- The copies of the second check. -/
  chk : Fin (R + 1) → XV K R ι F × SumF ι F × (ι → F)

/-- The locations of the factory. -/
abbrev FacL (K R : ℕ) (ι : Type) : Type := XVL K R ι ⊕ (Σ _ : Fin (R + 1), XVL K R ι ⊕ ι ⊕ ι)

/-- The faulty locations of the factory. -/
def Fac.supp (φ : Fac K R ι F) : Finset (FacL K R ι) :=
  φ.a.supp.disjSum (univ.sigma fun j =>
    (φ.chk j).1.supp.disjSum ((φ.chk j).2.1.supp.disjSum (flipSupp (φ.chk j).2.2)))

theorem Fac.card_supp (φ : Fac K R ι F) :
    #φ.supp = #φ.a.supp + ∑ j, (#(φ.chk j).1.supp + #(φ.chk j).2.1.supp +
      #(flipSupp (φ.chk j).2.2)) := by
  simp [Fac.supp, card_disjSum, card_sigma, add_assoc]

/-- The `u` frame of the output block before the copy `j` of the second check: its `u` after the
first check, the `σ u` of the earlier copies and the earlier `SUM` faults. -/
def Fac.U (φ : Fac K R ι F) (j : ℕ) : ι → F :=
  (φ.a.out σ).1 + ∑ k ∈ univ.filter (fun k : Fin (R + 1) => (k : ℕ) < j),
    (σ • ((φ.chk k).1.out σ).1 + (φ.chk k).2.1.t.1)

/-- The `w` frame of the output block before the copy `j` of the second check. -/
def Fac.W (φ : Fac K R ι F) (j : ℕ) : ι → F :=
  (φ.a.out σ).2 + ∑ k ∈ univ.filter (fun k : Fin (R + 1) => (k : ℕ) < j), (φ.chk k).2.1.t.2

/-- The report of the copy `k` of the second check: its `w` frame after the kickback `-σ w` of
the output block, with the `SUM` fault and the flips. -/
def Fac.report (φ : Fac K R ι F) (k : Fin (R + 1)) : ι → F :=
  ((φ.chk k).1.out σ).2 - σ • φ.W σ k + (φ.chk k).2.1.c.2 + (φ.chk k).2.2

/-- The estimate of the `u` frame of the output block. -/
noncomputable def Fac.estU (P : Submodule F (ι → F)) (φ : Fac K R ι F) : ι → F :=
  φ.a.est σ P + ∑ k, σ • (φ.chk k).1.est σ P

/-- The estimate of the `w` frame of the output block. -/
noncomputable def Fac.estW (Q : Submodule F (ι → F)) (φ : Fac K R ι F) : ι → F :=
  -(σ⁻¹ • φ.report σ (robustIdx Q (φ.report σ)))

/-- **The residual frame of the factory output**: the physical error minus the tracked
estimate. -/
noncomputable def Fac.res (P Q : Submodule F (ι → F)) (φ : Fac K R ι F) : Pair ι F :=
  (φ.U σ (R + 1) - φ.estU σ P, φ.W σ (R + 1) - φ.estW σ Q)

theorem Fac.hn_W_sub (φ : Fac K R ι F) (k : ℕ) :
    hammingNorm (φ.W σ (R + 1) - φ.W σ k) ≤ ∑ j, #(φ.chk j).2.1.supp := by
  unfold Fac.W
  have hall : univ.filter (fun j : Fin (R + 1) => (j : ℕ) < R + 1) = univ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, iff_true]
    exact j.isLt
  rw [hall, ← sum_filter_add_sum_filter_not univ (fun j : Fin (R + 1) => (j : ℕ) < k)]
  rw [show (φ.a.out σ).2 + (∑ j ∈ univ.filter (fun j : Fin (R + 1) => (j : ℕ) < k),
      (φ.chk j).2.1.t.2 + ∑ j ∈ univ.filter (fun j : Fin (R + 1) => ¬ (j : ℕ) < k),
      (φ.chk j).2.1.t.2) - ((φ.a.out σ).2 + ∑ j ∈ univ.filter (fun j : Fin (R + 1) => (j : ℕ) < k),
      (φ.chk j).2.1.t.2) = ∑ j ∈ univ.filter (fun j : Fin (R + 1) => ¬ (j : ℕ) < k),
      (φ.chk j).2.1.t.2 by abel]
  refine (hn_sum_le _ _).trans ((sum_le_sum_of_subset (filter_subset _ _)).trans
    (sum_le_sum fun j _ => (φ.chk j).2.1.hn_le.2.2.2))

/-- **The spread of the factory, `u` part**: with `s` faults and `3 s < R + 1`, the residual `u`
frame is within `3 s` errors of an element of `P`. -/
theorem Fac.res_near_u (hσ : σ ≠ 0) (P Q : Submodule F (ι → F)) (φ : Fac K R ι F)
    (hs : 3 * #φ.supp < R + 1) : Near P (φ.res σ P Q).1 0 (3 * #φ.supp) := by
  rw [Fac.card_supp] at hs ⊢
  have ha : 3 * ∑ j, #(φ.a.chk j).supp < R + 1 := by
    have := φ.a.card_supp
    omega
  have h1 := φ.a.near_out_est σ hσ P ha
  have h2 : ∀ k ∈ (univ : Finset (Fin (R + 1))), Near P (σ • ((φ.chk k).1.out σ).1 +
      (φ.chk k).2.1.t.1) (σ • (φ.chk k).1.est σ P)
      (3 * #(φ.chk k).1.supp + #(φ.chk k).2.1.supp) := by
    intro k _
    have hk : 3 * ∑ j, #((φ.chk k).1.chk j).supp < R + 1 := by
      have h3 := (φ.chk k).1.card_supp
      have h4 : #(φ.chk k).1.supp ≤ ∑ j, (#(φ.chk j).1.supp + #(φ.chk j).2.1.supp +
          #(flipSupp (φ.chk j).2.2)) :=
        le_trans (by omega) (single_le_sum (f := fun j => #(φ.chk j).1.supp +
          #(φ.chk j).2.1.supp + #(flipSupp (φ.chk j).2.2)) (fun _ _ => Nat.zero_le _)
          (mem_univ k))
      omega
    have h5 := ((φ.chk k).1.near_out_est σ hσ P hk).smul σ hσ
    have h6 : Near P (φ.chk k).2.1.t.1 0 #(φ.chk k).2.1.supp :=
      near_of_hn (by simpa using (φ.chk k).2.1.hn_le.2.2.1)
    have h7 := h5.add h6
    rw [add_zero] at h7
    refine h7.mono ?_
    have := (φ.chk k).1.card_supp
    omega
  have hsum := h1.add (Near.sum univ h2)
  have heq : (φ.res σ P Q).1 = φ.U σ (R + 1) - φ.estU σ P := rfl
  have hU : φ.U σ (R + 1) = (φ.a.out σ).1 + ∑ k, (σ • ((φ.chk k).1.out σ).1 +
      (φ.chk k).2.1.t.1) := by
    unfold Fac.U
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, mem_univ, true_and, iff_true]
    exact j.isLt
  rw [heq, hU]
  obtain ⟨p, hp, hle⟩ := hsum
  refine ⟨p, hp, ?_⟩
  rw [Fac.estU, sub_zero]
  refine hle.trans ?_
  have h8 : ∑ j, (3 * #(φ.chk j).1.supp + #(φ.chk j).2.1.supp) ≤
      ∑ j, 3 * (#(φ.chk j).1.supp + #(φ.chk j).2.1.supp + #(flipSupp (φ.chk j).2.2)) :=
    sum_le_sum fun j _ => by omega
  have h9 : ∑ j, 3 * (#(φ.chk j).1.supp + #(φ.chk j).2.1.supp + #(flipSupp (φ.chk j).2.2)) =
      3 * ∑ j, (#(φ.chk j).1.supp + #(φ.chk j).2.1.supp + #(flipSupp (φ.chk j).2.2)) :=
    (mul_sum _ _ _).symm
  have := φ.a.card_supp
  omega

/-- **The spread of the factory, `w` part**: with `s` faults and `3 s < R + 1`, the residual `w`
frame is within `3 s` errors of an element of `Q`. -/
theorem Fac.res_near_w (hσ : σ ≠ 0) (P Q : Submodule F (ι → F)) (φ : Fac K R ι F)
    (hs : 3 * #φ.supp < R + 1) : Near Q (φ.res σ P Q).2 0 (3 * #φ.supp) := by
  classical
  set Kc := univ.filter fun k : Fin (R + 1) => (φ.chk k).1.supp = ∅ ∧
    (φ.chk k).2.1.supp = ∅ ∧ flipSupp (φ.chk k).2.2 = ∅
  have hcs := φ.card_supp
  have hK : R + 1 ≤ #Kc + #φ.supp := by
    have h := card_le_filter_add (fun k : Fin (R + 1) => (φ.chk k).1.supp = ∅ ∧
        (φ.chk k).2.1.supp = ∅ ∧ flipSupp (φ.chk k).2.2 = ∅)
      (fun k => #(φ.chk k).1.supp + #(φ.chk k).2.1.supp + #(flipSupp (φ.chk k).2.2))
      (s := #φ.supp) (fun k hk => by
        simp only [← card_eq_zero] at hk
        omega) (by rw [hcs]; omega)
    simpa using h
  have hT : ∀ k ∈ Kc, Near Q (φ.report σ k) (-(σ • φ.W σ (R + 1))) #φ.supp := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hk).2
    refine near_of_hn ?_
    simp only [Fac.report, (φ.chk k).1.out_eq_zero σ h1, ((φ.chk k).2.1.eq_zero h2).1,
      flipSupp_eq_empty h3, Prod.snd_zero, zero_sub, add_zero]
    rw [show -(σ • φ.W σ k) - -(σ • φ.W σ (R + 1)) = σ • (φ.W σ (R + 1) - φ.W σ k) by
        rw [smul_sub]; abel, hn_smul hσ]
    refine (φ.hn_W_sub σ k).trans ?_
    rw [hcs]
    refine le_add_left (sum_le_sum fun j _ => ?_)
    omega
  have h := (near_robustIdx (φ.report σ) _ Kc hK hT hs).smul (-σ⁻¹) (neg_ne_zero.mpr
    (inv_ne_zero hσ))
  rw [smul_neg, neg_smul, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hσ, one_smul] at h
  obtain ⟨p, hp, hle⟩ := h.symm
  refine ⟨p, hp, ?_⟩
  rw [sub_zero]
  have heq : (φ.res σ P Q).2 = φ.W σ (R + 1) - -(σ⁻¹ • φ.report σ (robustIdx Q (φ.report σ))) :=
    rfl
  rw [heq]
  exact hle

end ABOSpread.Qudit
