/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent

/-!
# Lemma 15.7 for truncated multi-block exRecs, with the exponent `t + 1`

Gottesman's proof of Lemma 15.7 (coherent and non-Markovian noise) bounds the sum of the
fault-path operators over the fault paths making a set `T` of exRecs bad, by rewriting the
condition "all of `T` is bad" as a condition on the faults inside the exRecs of `T`
(eq. (15.72)) and counting the malignant fault sets exRec by exRec (eqs. (15.85)-(15.90)), which
gives the level map `p ↦ C(A, t + 1) (2 e p) ^ (t + 1)`. With truncated exRecs (Procedure 14.1)
the rewriting is false, since whether an exRec is bad depends on whether later exRecs are bad
(`NonMarkovianLevel.badness_not_local`), and with untruncated exRecs the counting is false for
exRecs sharing an EC gadget (the erratum in `FTQCLean.FT.Tower.Coherent`, where the library proves
the weaker exponent `⌊(t + 1) / 2⌋`). `FTQCLean.FT.Hamiltonian.NonMarkovian.LevelReduction` repairs
the argument for one-block circuits, by a chain expansion along the line of exRecs.

This file proves the bound with the exponent `t + 1` **for multi-block circuits**
(`DagExRec.Wiring`, exRecs overlapping in shared EC gadgets, any number of input and output links
per location) **with the truncation of Procedure 14.1**, and with it Theorem 15.5 for the
repetition-code tower of bit circuits for every `t ≥ 1`, the 3-bit code included.

## The argument

* **Pivots instead of chains** (`AmplitudeRep.hasRep_of_pivot`). The indicator `G` of "all of
  `T` is bad" has the Möbius representation `G Φ = ∑_{Υ ⊆ Φ} a Υ`; the coefficient `a Υ` vanishes
  when some location `x ∈ Υ` is a *pivot* (adding `x` never changes `G` below `Υ`), and
  `|a Υ| ≤ 2 ^ |Υ|` always. The cost `∑ |a Υ| q ^ |Υ|` bounds `‖∑_Φ G Φ W_Φ‖` for every
  locally bounded weight (Claim 15.8, `AmplitudeRep.norm_sum_smul_le`).
* **Exploration** (`DagExRec.Wiring.tClo`). A link is *active* for `Υ` when its EC gadget carries a
  fault of `Υ` and its consumer is not in `T`. The exploration of `Υ` from `T` is the set of
  locations reachable from `T` along active links; its region is the union of their exRecs
  truncated at the links entering `T` (`trR`, `tReg`). Procedure 14.1 only looks along active
  links: the badness of every explored location, hence "all of `T` is bad", depends only on the
  faults in the region (`mem_bad_congr`, `subset_bad_congr`). So a location of `Υ` outside the
  region of `Υ` is a pivot, and `a Υ ≠ 0` forces `Υ` to lie in its own explored region and to
  have `t + 1` faults in each truncated exRec of `T` (`card_inter_trR_of_subset_bad`; these
  exRecs are pairwise disjoint, `disjoint_trR`): `Υ ∈ explFam t T T`.
* **Counting** (`explSum_le`, eqs. (15.85)-(15.90)). The weight of the explored fault sets from a
  set of roots `R` is at most `K ^ |R \ T| P ^ |R ∩ T|` whenever `(1 + K x) ^ A ≤ K`, with
  `P = C(A, t + 1) (K x) ^ (t + 1) (1 + K x) ^ A`: removing the root of least rank, each fault on
  an active output link creates one new root, paid by a factor `K` on that fault. The induction
  runs on `∑_{w ∈ R} M ^ (depth - rk w)`; no counting of trees in the circuit graph is needed.
* With `x = 2 q`, `K = 2`: `‖∑_{T ⊆ bad Φ} W_Φ‖ ≤ p' ^ |T|`, `p' = C(A, t + 1) (4 q) ^ (t + 1)
  (1 + 4 q) ^ A ≤ 2 C(A, t + 1) 4 ^ (t + 1) q ^ (t + 1)` under `(1 + 4 q) ^ A ≤ 2`
  (`norm_sum_superset_bad_le_truncRate`, `truncRate_le`): the book's exponent `t + 1`, with `4 q`
  in place of `2 e q` and a factor `2`. The level reduction is `isLocallyBounded_bad`.

## The model

As in `FTQCLean.FT.Tower.Coherent`: fault paths are sets of locations of `FT(C)`
(`DagExRec.Site`), the weight is any locally bounded weight with values in a real normed space
(Lemma 15.6, or the purified coherent model `CoherentTower.CoherentNoise`), badness is that of
Procedure 14.1 with the criterion of Definition 14.4 (`DagExRec.Wiring.bad`), the decoder is the
identity. For the tower: the repetition code of length `2 t + 1` on bit circuits
(`BitTower.tower`), exRecs of at most `A = 9 (2 t + 1)` locations, coherent non-Markovian noise in
Hilbert space with an arbitrary bath.

## Results

* `DagExRec.Wiring.norm_sum_superset_bad_le_truncRate`: **Lemma 15.7 for truncated multi-block
  exRecs** (rows 41, 42 of the coverage audit: eqs. (15.85)-(15.90) with truncation).
* `BitTower.outcome_eq_of_tcbad_eq_empty`, `BitTower.isLocallyBounded_tpushW`,
  `BitTower.norm_sum_tcbad_ne_le`: the tower with the bad sets of Procedure 14.1.
* `CoherentTower.wrongProb_tower_trunc_le`, `CoherentTower.exists_level_wrongProb_trunc_le`:
  **Theorem 15.5** for every `t ≥ 1`, threshold `thresholdRate (2 C(A, t + 1) 4 ^ (t + 1)) t`
  (with `(1 + 4 q₀) ^ A ≤ 2`).
* `CoherentTower.exists_level_wrongProb_three`: the 3-bit repetition code (`t = 1`) tolerates
  every coherent amplitude below `1 / 11232` (`thresholdRate_three`); with untruncated badness it
  has no threshold.
* `CoherentTower.exists_level_wrongProb_seven_trunc`: the 7-bit code tolerates every amplitude up
  to `1 / 700` (the untruncated analysis reaches `1 / 30000`).

## Remarks on the book

* Eq. (15.85) holds for truncated exRecs in the form proved here, but its derivation in the book
  (truncate "only if one of the subsequent exRecs is also in `C_Ω`") does not account for the
  dependence of badness on exRecs outside `C_Ω`; the explored region replaces `C_Ω`. The price is
  the factor `K = 2` per fault (`4 q` instead of `2 q` inside the count) and the smallness
  condition `(1 + 4 q) ^ A ≤ 2`; the final constant `2 · 4 ^ (t + 1)` is below the book's
  `(2 e) ^ (t + 1)` for `t ≥ 2`.

## Restrictions

* Badness by counting (Definition 14.4). Malignancy of truncated exRecs (Definition 14.7) depends
  on the truncation even without faults on the cut link, so the exploration would not stay
  local; it is not treated.
* The tower instance is that of bit circuits (`FTQCLean.FT.Tower.BitCircuit.Circuit`); the wiring
  results hold for every `DagExRec.Wiring`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7, Claim 15.8, eqs. (15.59)-(15.104), Theorem 15.5), with Procedure 14.1,
Definitions 14.2-14.4, Lemma 14.5 and Lemma 1.2.
-/

open Finset

/-! ## Part 1: amplitude representations from pivots -/

namespace AmplitudeRep

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The Möbius representation of a function with pivots** (Claim 15.8, eqs. (15.79)-(15.84),
without a fixed support). Let `G` take values in `[-1, 1]` and let `U` be a condition on sets of
locations such that every set `Υ` failing `U` either sees only zeros of `G` below it, or has a
*pivot*: a location `x ∈ Υ` whose addition never changes `G` below `Υ`. Then the Möbius
coefficients of `G` vanish outside `U`, and `G` has an amplitude representation of cost
`∑_{U Υ} (2 q) ^ |Υ|`. -/
theorem hasRep_of_pivot {q : ℝ} (hq : 0 ≤ q) (G : Finset α → ℝ) (hG : ∀ Φ, |G Φ| ≤ 1)
    (U : Finset α → Prop) [DecidablePred U]
    (hU : ∀ Υ, ¬U Υ → (∀ Ξ ⊆ Υ, G Ξ = 0) ∨ ∃ x ∈ Υ, ∀ Ξ ⊆ Υ.erase x, G (insert x Ξ) = G Ξ) :
    HasRep q univ G (∑ Υ with U Υ, (2 * q) ^ #Υ) := by
  set a : Finset α → ℝ := fun Υ => ∑ Ξ ∈ Υ.powerset, (-1 : ℝ) ^ (#Υ - #Ξ) * G Ξ with ha
  refine ⟨a, fun Υ _ => subset_univ _, fun Φ => (sum_powerset_moebius G Φ).symm, ?_⟩
  have hzero : ∀ Υ, ¬U Υ → a Υ = 0 := by
    intro Υ hΥ
    rcases hU Υ hΥ with h | ⟨x, hx, h⟩
    · exact sum_eq_zero fun Ξ hΞ => by rw [h Ξ (mem_powerset.mp hΞ), mul_zero]
    · obtain ⟨s, hxs, rfl⟩ : ∃ s, x ∉ s ∧ Υ = insert x s :=
        ⟨Υ.erase x, notMem_erase x Υ, (insert_erase hx).symm⟩
      rw [erase_insert hxs] at h
      simp only [ha]
      rw [sum_powerset_insert hxs, ← sum_add_distrib]
      refine sum_eq_zero fun Ξ hΞ => ?_
      have hΞ' := mem_powerset.mp hΞ
      have hxΞ : x ∉ Ξ := fun h' => hxs (hΞ' h')
      have hle : #Ξ ≤ #s := card_le_card hΞ'
      rw [h Ξ hΞ', card_insert_of_notMem hxΞ, card_insert_of_notMem hxs,
        show #s + 1 - #Ξ = (#s + 1 - (#Ξ + 1)) + 1 by omega, pow_succ]
      ring
  have habs : ∀ Υ, |a Υ| ≤ 2 ^ #Υ := by
    intro Υ
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ Ξ ∈ Υ.powerset, |(-1 : ℝ) ^ (#Υ - #Ξ) * G Ξ| ≤ ∑ _Ξ ∈ Υ.powerset, (1 : ℝ) :=
          sum_le_sum fun Ξ _ => by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact hG Ξ
      _ = 2 ^ #Υ := by rw [sum_const, card_powerset, nsmul_eq_mul, mul_one]; push_cast; ring
  calc ∑ Υ, |a Υ| * q ^ #Υ = ∑ Υ with U Υ, |a Υ| * q ^ #Υ := by
        rw [sum_filter]
        refine sum_congr rfl fun Υ _ => ?_
        split_ifs with h
        · rfl
        · rw [hzero Υ h, abs_zero, zero_mul]
    _ ≤ ∑ Υ with U Υ, (2 * q) ^ #Υ := sum_le_sum fun Υ _ => by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (habs Υ) (pow_nonneg hq _)

end AmplitudeRep

/-! ## Part 2: exploring the truncation dependencies of Procedure 14.1 -/

namespace DagExRec.Wiring

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} (W : Wiring Loc Lk)

/-- A link is *active* for the set of faults `Y` (relative to `T`): it does not enter `T`, and its
EC gadget contains a fault of `Y`. Only through active links can the badness of a location depend
on the badness of a later one. -/
def TActive (T : Finset Loc) (Y : Finset (Site Lk Le Lg)) (k : Lk) : Prop :=
  W.cons k ∉ T ∧ ∃ a, (Site.ec k a : Site Lk Le Lg) ∈ Y

/-- One step of the exploration: from the producer of an active link to its consumer. -/
def TStep (T : Finset Loc) (Y : Finset (Site Lk Le Lg)) (u v : Loc) : Prop :=
  ∃ k, W.prod k = u ∧ W.cons k = v ∧ W.TActive T Y k

/-- **The exploration from `R`**: the locations reachable from `R` along active links. -/
noncomputable def tClo [Fintype Loc] (T R : Finset Loc) (Y : Finset (Site Lk Le Lg)) :
    Finset Loc :=
  haveI := Classical.decPred fun w => ∃ r ∈ R, Relation.ReflTransGen (W.TStep T Y) r w
  univ.filter fun w => ∃ r ∈ R, Relation.ReflTransGen (W.TStep T Y) r w

section Region

variable [DecidableEq Loc] [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)]

/-- The exRec of `j` truncated at its output links entering `T` ("known to be truncated" when all
of `T` is bad, as in the proof of Theorem 14.6). -/
def trR (T : Finset Loc) (j : Loc) : Finset (Site Lk Le Lg) :=
  W.exRec j fun k => decide (W.prod k = j ∧ W.cons k ∈ T)

/-- The region of a set of locations: the union of their exRecs truncated at `T`. -/
def tReg [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)] (T D : Finset Loc) :
    Finset (Site Lk Le Lg) :=
  D.biUnion (W.trR T)

end Region

variable {W}

section Clo

variable [Fintype Loc]

theorem mem_tClo {T R : Finset Loc} {Y : Finset (Site Lk Le Lg)} {w : Loc} :
    w ∈ W.tClo T R Y ↔ ∃ r ∈ R, Relation.ReflTransGen (W.TStep T Y) r w := by
  unfold tClo
  simp

theorem subset_tClo (T R : Finset Loc) (Y : Finset (Site Lk Le Lg)) : R ⊆ W.tClo T R Y :=
  fun r hr => mem_tClo.mpr ⟨r, hr, Relation.ReflTransGen.refl⟩

theorem tClo_step {T R : Finset Loc} {Y : Finset (Site Lk Le Lg)} {w : Loc} {k : Lk}
    (hw : w ∈ W.tClo T R Y) (hp : W.prod k = w) (hk : W.TActive T Y k) :
    W.cons k ∈ W.tClo T R Y := by
  obtain ⟨r, hr, hpath⟩ := mem_tClo.mp hw
  exact mem_tClo.mpr ⟨r, hr, hpath.tail ⟨k, hp, rfl, hk⟩⟩

omit [Fintype Loc] in
theorem tActive_mono {T : Finset Loc} {Y Y' : Finset (Site Lk Le Lg)} (h : Y ⊆ Y') {k : Lk}
    (hk : W.TActive T Y k) : W.TActive T Y' k :=
  ⟨hk.1, hk.2.imp fun _ ha => h ha⟩

theorem tClo_mono {T R : Finset Loc} {Y Y' : Finset (Site Lk Le Lg)} (h : Y ⊆ Y') :
    W.tClo T R Y ⊆ W.tClo T R Y' := by
  intro w hw
  obtain ⟨r, hr, hpath⟩ := mem_tClo.mp hw
  refine mem_tClo.mpr ⟨r, hr, ?_⟩
  clear hw
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨k, h1, h2, hk⟩ := hst
    exact ih.tail ⟨k, h1, h2, tActive_mono h hk⟩

end Clo

variable [DecidableEq Loc] [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)]

@[simp]
theorem ec_mem_trR {T : Finset Loc} {j : Loc} {k : Lk} {a : Le} :
    (Site.ec k a : Site Lk Le Lg) ∈ W.trR T j ↔
      W.cons k = j ∨ (W.prod k = j ∧ W.cons k ∉ T) := by
  rw [trR, mem_exRec, inExRec_ec]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, fun h => by simp [h1, h] at h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by simp [h2]⟩

@[simp]
theorem gad_mem_trR {T : Finset Loc} {j j' : Loc} {a : Lg j'} :
    (Site.gad j' a : Site Lk Le Lg) ∈ W.trR (Le := Le) T j ↔ j' = j := by
  rw [trR, mem_exRec, inExRec_gad]

theorem trR_subset_full (T : Finset Loc) (j : Loc) :
    W.trR (Le := Le) (Lg := Lg) T j ⊆ W.exRec j fun _ => false :=
  W.exRec_anti fun _ h => absurd h (by simp)

variable [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)]

theorem tReg_mono {T D D' : Finset Loc} (h : D ⊆ D') :
    W.tReg (Le := Le) (Lg := Lg) T D ⊆ W.tReg T D' :=
  biUnion_subset_biUnion_of_subset_left _ h

theorem tReg_insert (T D : Finset Loc) (v : Loc) :
    W.tReg (Le := Le) (Lg := Lg) T (insert v D) = W.trR T v ∪ W.tReg T D :=
  biUnion_insert

/-- The ECs of the active links out of a location of `D` lie in the region of `D`. -/
theorem ec_mem_tReg {T D : Finset Loc} {k : Lk} {a : Le} (hk : W.prod k ∈ D) (hT : W.cons k ∉ T) :
    (Site.ec k a : Site Lk Le Lg) ∈ W.tReg T D :=
  mem_biUnion.mpr ⟨W.prod k, hk, ec_mem_trR.mpr (Or.inr ⟨rfl, hT⟩)⟩

/-- If `D` contains `T`, its region contains the untruncated exRecs of its locations. -/
theorem full_subset_tReg {T D : Finset Loc} (hTD : T ⊆ D) {w : Loc} (hw : w ∈ D) :
    W.exRec (Le := Le) (Lg := Lg) w (fun _ => false) ⊆ W.tReg T D := by
  intro x hx
  rw [mem_exRec] at hx
  rcases x with ⟨k, a⟩ | ⟨j', a⟩
  · rw [show (Sum.inl (k, a) : Site Lk Le Lg) = Site.ec k a from rfl, inExRec_ec] at hx
    rw [show (Sum.inl (k, a) : Site Lk Le Lg) = Site.ec k a from rfl]
    by_cases hc : W.cons k ∈ T
    · exact mem_biUnion.mpr ⟨W.cons k, hTD hc, ec_mem_trR.mpr (Or.inl rfl)⟩
    · rcases hx with h | ⟨h, -⟩
      · exact mem_biUnion.mpr ⟨w, hw, ec_mem_trR.mpr (Or.inl h)⟩
      · exact mem_biUnion.mpr ⟨w, hw, ec_mem_trR.mpr (Or.inr ⟨h, hc⟩)⟩
  · rw [show (Sum.inr ⟨j', a⟩ : Site Lk Le Lg) = Site.gad j' a from rfl, inExRec_gad] at hx
    rw [show (Sum.inr ⟨j', a⟩ : Site Lk Le Lg) = Site.gad j' a from rfl]
    exact mem_biUnion.mpr ⟨w, hw, gad_mem_trR.mpr hx⟩

/-- **The exploration only sees its own region**: two fault paths agreeing on the region of the
exploration of one of them have the same exploration. -/
theorem tClo_congr {T R : Finset Loc} {Ξ Ξ' : Finset (Site Lk Le Lg)}
    (h : Ξ' ∩ W.tReg T (W.tClo T R Ξ) = Ξ ∩ W.tReg T (W.tClo T R Ξ)) :
    W.tClo T R Ξ' = W.tClo T R Ξ := by
  have hiff : ∀ {k : Lk}, W.prod k ∈ W.tClo T R Ξ → (W.TActive T Ξ' k ↔ W.TActive T Ξ k) := by
    intro k hk
    refine and_congr_right fun hT => exists_congr fun a => ?_
    have hm := ec_mem_tReg (Le := Le) (Lg := Lg) (a := a) hk hT
    constructor
    · intro ha
      exact (mem_inter.mp (h ▸ mem_inter.mpr ⟨ha, hm⟩)).1
    · intro ha
      exact (mem_inter.mp (h.symm ▸ mem_inter.mpr ⟨ha, hm⟩)).1
  ext w
  rw [mem_tClo, mem_tClo]
  constructor
  · rintro ⟨r, hr, hpath⟩
    refine ⟨r, hr, ?_⟩
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      obtain ⟨k, h1, h2, hk⟩ := hst
      have hb : W.prod k ∈ W.tClo T R Ξ := h1 ▸ mem_tClo.mpr ⟨r, hr, ih⟩
      exact ih.tail ⟨k, h1, h2, (hiff hb).mp hk⟩
  · rintro ⟨r, hr, hpath⟩
    refine ⟨r, hr, ?_⟩
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail hp hst ih =>
      obtain ⟨k, h1, h2, hk⟩ := hst
      have hb : W.prod k ∈ W.tClo T R Ξ := h1 ▸ mem_tClo.mpr ⟨r, hr, hp⟩
      exact ih.tail ⟨k, h1, h2, (hiff hb).mpr hk⟩

/-! ### Procedure 14.1 only looks along active links -/

omit [Fintype Lk] [Fintype Le] [(j : Loc) → Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le]
    [(j : Loc) → DecidableEq (Lg j)] in
/-- The truncation of the exRec of `w` at an output link `k` is the same for two fault paths
for which the consumer of `k` is equally bad. -/
theorem cutOf_eq_of_iff {t : ℕ} {Ξ Ξ' : Finset (Site Lk Le Lg)} {w : Loc} {k : Lk}
    (hp : W.prod k = w) (h : W.cons k ∈ W.bad t Ξ' ↔ W.cons k ∈ W.bad t Ξ) :
    W.cutOf t Ξ' w k = W.cutOf t Ξ w k := by
  rw [cutOf, cutOf, W.cutBy_of_prod_eq hp, W.cutBy_of_prod_eq hp]
  rw [bad, bad, W.mem_badBy_iff_flagBy, W.mem_badBy_iff_flagBy] at h
  exact Bool.eq_iff_iff.mpr h

/-- **Badness only depends on the explored region** (the locality that eq. (15.72) needs, now
true with truncation). Let `Ξ'` agree with `Ξ` on the region of the exploration `D` of `Ξ` from
`T`. Then every location of `D` is bad for `Ξ'` exactly when it is bad for `Ξ`. The proof runs
backwards through the circuit: the badness of `w` depends on its own exRec and on the badness of
the consumers of its output links that carry a fault, which are in `T` or reached by an active
link, so in `D`. -/
theorem mem_bad_congr {t : ℕ} {T : Finset Loc} {Ξ Ξ' : Finset (Site Lk Le Lg)}
    (h : Ξ' ∩ W.tReg T (W.tClo T T Ξ) = Ξ ∩ W.tReg T (W.tClo T T Ξ)) {w : Loc}
    (hw : w ∈ W.tClo T T Ξ) : w ∈ W.bad t Ξ' ↔ w ∈ W.bad t Ξ := by
  set D := W.tClo T T Ξ with hD
  have hTD : T ⊆ D := subset_tClo T T Ξ
  have hmem : ∀ {u}, u ∈ D → ∀ x ∈ W.exRec (Le := Le) (Lg := Lg) u (fun _ => false),
      (x ∈ Ξ' ↔ x ∈ Ξ) := by
    intro u hu x hx
    have hx' := full_subset_tReg hTD hu hx
    constructor
    · intro h'
      exact (mem_inter.mp (h ▸ mem_inter.mpr ⟨h', hx'⟩)).1
    · intro h'
      exact (mem_inter.mp (h.symm ▸ mem_inter.mpr ⟨h', hx'⟩)).1
  suffices key : ∀ n, ∀ w ∈ D, W.depth - W.rk w = n → (w ∈ W.bad t Ξ' ↔ w ∈ W.bad t Ξ) from
    key _ w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn
  have hcut : ∀ (k : Lk) (a : Le), W.prod k = w → (Site.ec k a : Site Lk Le Lg) ∈ Ξ →
      W.cutOf t Ξ' w k = W.cutOf t Ξ w k := by
    intro k a hp ha
    refine cutOf_eq_of_iff hp ?_
    have hrk := W.rk_lt k
    rw [hp] at hrk
    have hd := W.rk_lt_depth (W.cons k)
    have hc : W.cons k ∈ D := by
      by_cases hcT : W.cons k ∈ T
      · exact hTD hcT
      · exact tClo_step hw hp ⟨hcT, a, ha⟩
    exact ih _ (by omega) _ hc rfl
  rw [W.mem_bad_iff, W.mem_bad_iff]
  suffices hfe : W.faultsIn Ξ' w (W.cutOf t Ξ' w) = W.faultsIn Ξ w (W.cutOf t Ξ w) by rw [hfe]
  ext x
  simp only [faultsIn, mem_filter]
  by_cases hfull : W.inExRec w (fun _ => false) x = true
  · have hx := hmem hw x (W.mem_exRec.mpr hfull)
    by_cases hxΞ : x ∈ Ξ
    · have hxΞ' := hx.mpr hxΞ
      simp only [hxΞ, hxΞ', true_and]
      rcases x with ⟨k, a⟩ | ⟨j', a⟩
      · rw [show (Sum.inl (k, a) : Site Lk Le Lg) = Site.ec k a from rfl, inExRec_ec, inExRec_ec]
        by_cases hp : W.prod k = w
        · rw [hcut k a hp hxΞ]
        · simp [hp]
      · rw [show (Sum.inr ⟨j', a⟩ : Site Lk Le Lg) = Site.gad j' a from rfl, inExRec_gad,
          inExRec_gad]
    · have : x ∉ Ξ' := fun h' => hxΞ (hx.mp h')
      simp [hxΞ, this]
  · have h1 : ∀ cut, W.inExRec w cut x ≠ true := fun cut h' => hfull (W.inExRec_mono h')
    simp [h1]

/-- **"All of `T` is bad" only depends on the explored region.** -/
theorem subset_bad_congr {t : ℕ} {T : Finset Loc} {Ξ Ξ' : Finset (Site Lk Le Lg)}
    (h : Ξ' ∩ W.tReg T (W.tClo T T Ξ) = Ξ ∩ W.tReg T (W.tClo T T Ξ)) :
    T ⊆ W.bad t Ξ' ↔ T ⊆ W.bad t Ξ := by
  refine forall₂_congr fun j hj => mem_bad_congr h (subset_tClo T T Ξ hj)

/-- **Witnesses**: if all of `T` is bad, every location of `T` has at least `t + 1` faults in its
exRec truncated at `T`. These exRecs are pairwise disjoint (`disjoint_trR`). -/
theorem card_inter_trR_of_subset_bad {t : ℕ} {T : Finset Loc} {Ξ : Finset (Site Lk Le Lg)}
    (hT : T ⊆ W.bad t Ξ) {j : Loc} (hj : j ∈ T) : t + 1 ≤ #(Ξ ∩ W.trR T j) := by
  refine (W.mem_bad_iff.mp (hT hj)).trans (card_le_card fun x hx => ?_)
  obtain ⟨hxΞ, hin⟩ := mem_filter.mp hx
  refine mem_inter.mpr ⟨hxΞ, W.mem_exRec.mpr (W.inExRec_anti (fun k hk => ?_) hin)⟩
  obtain ⟨hp, hc⟩ := of_decide_eq_true hk
  exact W.cutBy_eq_true_iff.mpr ⟨hp, hT hc⟩

omit [DecidableEq Lk] [DecidableEq Le] [(j : Loc) → DecidableEq (Lg j)] in
/-- The exRecs truncated at `T` of a location of `T` and of another location not later than it
are disjoint. -/
theorem disjoint_trR {T : Finset Loc} {v j : Loc} (hj : j ∈ T) (hne : v ≠ j)
    (hrk : W.rk v ≤ W.rk j) : Disjoint (W.trR (Le := Le) (Lg := Lg) T v) (W.trR T j) := by
  refine disjoint_left.mpr fun x hv hj' => ?_
  rcases x with ⟨k, a⟩ | ⟨j', a⟩
  · rw [show (Sum.inl (k, a) : Site Lk Le Lg) = Site.ec k a from rfl, ec_mem_trR] at hv hj'
    have hlt := W.rk_lt k
    rcases hv with h1 | ⟨h1, h1'⟩ <;> rcases hj' with h2 | ⟨h2, h2'⟩
    · exact hne (h1.symm.trans h2)
    · rw [h1, h2] at hlt
      omega
    · rw [h2] at h1'
      exact h1' hj
    · exact hne (h1.symm.trans h2)
  · rw [show (Sum.inr ⟨j', a⟩ : Site Lk Le Lg) = Site.gad j' a from rfl, gad_mem_trR] at hv hj'
    exact hne (hv.symm.trans hj')

/-! ### One step of the exploration -/

/-- The consumers of the active output links of `v`. -/
noncomputable def outAct (T : Finset Loc) (v : Loc) (Y : Finset (Site Lk Le Lg)) : Finset Loc :=
  haveI := Classical.decPred fun k => W.prod k = v ∧ W.TActive T Y k
  (univ.filter fun k => W.prod k = v ∧ W.TActive T Y k).image W.cons

omit [Fintype Loc] [Fintype Le] [(j : Loc) → Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le]
    [(j : Loc) → DecidableEq (Lg j)] in
theorem mem_outAct {T : Finset Loc} {v c : Loc} {Y : Finset (Site Lk Le Lg)} :
    c ∈ W.outAct T v Y ↔ ∃ k, W.prod k = v ∧ W.TActive T Y k ∧ W.cons k = c := by
  unfold outAct
  simp [and_assoc]

omit [Fintype Loc] [Fintype Le] [(j : Loc) → Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le]
    [(j : Loc) → DecidableEq (Lg j)] in
theorem notMem_of_mem_outAct {T : Finset Loc} {v c : Loc} {Y : Finset (Site Lk Le Lg)}
    (hc : c ∈ W.outAct T v Y) : c ∉ T := by
  obtain ⟨k, -, hk, rfl⟩ := mem_outAct.mp hc
  exact hk.1

omit [Fintype Loc] [Fintype Le] [(j : Loc) → Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le]
    [(j : Loc) → DecidableEq (Lg j)] in
theorem rk_lt_of_mem_outAct {T : Finset Loc} {v c : Loc} {Y : Finset (Site Lk Le Lg)}
    (hc : c ∈ W.outAct T v Y) : W.rk v < W.rk c := by
  obtain ⟨k, hp, -, rfl⟩ := mem_outAct.mp hc
  exact hp ▸ W.rk_lt k

theorem outAct_inter (T : Finset Loc) (v : Loc) (Y : Finset (Site Lk Le Lg)) :
    W.outAct T v (Y ∩ W.trR T v) = W.outAct T v Y := by
  ext c
  rw [mem_outAct, mem_outAct]
  refine exists_congr fun k => and_congr_right fun hp => and_congr_left fun _ => ?_
  refine and_congr_right fun hT => exists_congr fun a => ?_
  rw [mem_inter, and_iff_left_iff_imp]
  exact fun _ => ec_mem_trR.mpr (Or.inr ⟨hp, hT⟩)

theorem card_outAct_le (T : Finset Loc) (v : Loc) (Y : Finset (Site Lk Le Lg)) :
    #(W.outAct T v Y) ≤ #(Y ∩ W.trR T v) := by
  refine card_le_card_of_surjOn
    (fun x : Site Lk Le Lg => Sum.elim (fun p : Lk × Le => W.cons p.1) (fun _ => v) x) ?_
  intro c hc
  obtain ⟨k, hp, ⟨hT, a, ha⟩, rfl⟩ := mem_outAct.mp hc
  exact ⟨Site.ec k a, mem_inter.mpr ⟨ha, ec_mem_trR.mpr (Or.inr ⟨hp, hT⟩)⟩, rfl⟩

omit [Fintype Loc] [Fintype Le] [(j : Loc) → Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le]
    [(j : Loc) → DecidableEq (Lg j)] in
theorem card_outAct_le_card (T : Finset Loc) (v : Loc) (Y : Finset (Site Lk Le Lg)) :
    #(W.outAct T v Y) ≤ Fintype.card Lk := by
  unfold outAct
  exact card_image_le.trans (card_le_univ _)

omit [Fintype Le] [(j : Loc) → Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le]
    [(j : Loc) → DecidableEq (Lg j)] in
/-- **Removing the earliest root**: the exploration from `R` is `v` together with the exploration
from the other roots and the consumers of the active output links of `v`. -/
theorem tClo_subset_insert {T R : Finset Loc} {v : Loc} (hv : v ∈ R)
    (Y : Finset (Site Lk Le Lg)) :
    W.tClo T R Y ⊆ insert v (W.tClo T (R.erase v ∪ W.outAct T v Y) Y) := by
  intro w hw
  obtain ⟨r, hr, hpath⟩ := mem_tClo.mp hw
  by_cases hrv : r = v
  · subst hrv
    rcases Relation.ReflTransGen.cases_head_iff.mp hpath with rfl | ⟨c, ⟨k, hp, hc, hk⟩, hpath'⟩
    · exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_tClo.mpr ⟨c, mem_union_right _ ?_, hpath'⟩)
      exact mem_outAct.mpr ⟨k, hp, hk, hc⟩
  · exact mem_insert_of_mem (mem_tClo.mpr ⟨r, mem_union_left _ (mem_erase.mpr ⟨hrv, hr⟩), hpath⟩)

/-- **The exploration from roots after `v` ignores the exRec of `v`.** -/
theorem tClo_subset_sdiff {T R : Finset Loc} {v : Loc} (hR : ∀ w ∈ R, w ≠ v ∧ W.rk v ≤ W.rk w)
    (Y : Finset (Site Lk Le Lg)) :
    W.tClo T R Y ⊆ W.tClo T R (Y \ W.trR T v) := by
  intro w hw
  obtain ⟨r, hr, hpath⟩ := mem_tClo.mp hw
  refine mem_tClo.mpr ⟨r, hr, ?_⟩
  suffices (w ≠ v ∧ W.rk v ≤ W.rk w) ∧ Relation.ReflTransGen (W.TStep T (Y \ W.trR T v)) r w from
    this.2
  clear hw
  induction hpath with
  | refl => exact ⟨hR r hr, Relation.ReflTransGen.refl⟩
  | tail _ hst ih =>
    obtain ⟨⟨hb, hbr⟩, hpath'⟩ := ih
    obtain ⟨k, h1, h2, hT, a, ha⟩ := hst
    have hlt := W.rk_lt k
    rw [h1, h2] at hlt
    refine ⟨⟨fun h => by rw [h] at hlt; omega, by omega⟩, hpath'.tail ⟨k, h1, h2, hT, a, ?_⟩⟩
    refine mem_sdiff.mpr ⟨ha, fun hm => ?_⟩
    rcases ec_mem_trR.mp hm with h | ⟨h, -⟩
    · rw [h2] at h
      rw [h] at hlt
      omega
    · exact hb (h1 ▸ h)

/-! ### Counting the explored fault sets (eqs. (15.85)-(15.90)) -/

/-- **The explored fault sets** from the roots `R`: the sets `Y` contained in the region of their
own exploration from `R`, with at least `t + 1` faults in the truncated exRec of every root in
`T`. The Möbius coefficients of "all of `T` is bad" vanish outside `explFam t T T`. -/
noncomputable def explFam (t : ℕ) (T R : Finset Loc) : Finset (Finset (Site Lk Le Lg)) :=
  haveI := Classical.decPred fun Y : Finset (Site Lk Le Lg) =>
    Y ⊆ W.tReg T (W.tClo T R Y) ∧ ∀ j ∈ R, j ∈ T → t + 1 ≤ #(Y ∩ W.trR T j)
  univ.filter fun Y => Y ⊆ W.tReg T (W.tClo T R Y) ∧ ∀ j ∈ R, j ∈ T → t + 1 ≤ #(Y ∩ W.trR T j)

theorem mem_explFam {t : ℕ} {T R : Finset Loc} {Y : Finset (Site Lk Le Lg)} :
    Y ∈ W.explFam (Le := Le) (Lg := Lg) t T R ↔
      Y ⊆ W.tReg T (W.tClo T R Y) ∧ ∀ j ∈ R, j ∈ T → t + 1 ≤ #(Y ∩ W.trR T j) := by
  unfold explFam
  simp

/-- The weight `∑_{Y} x ^ |Y|` of the explored fault sets from `R`. -/
noncomputable def explSum (t : ℕ) (T R : Finset Loc) (x : ℝ) : ℝ :=
  ∑ Y ∈ W.explFam (Le := Le) (Lg := Lg) t T R, x ^ #Y

theorem explSum_empty_le (t : ℕ) (T : Finset Loc) (x : ℝ) :
    W.explSum (Le := Le) (Lg := Lg) t T ∅ x ≤ 1 := by
  have hsub : W.explFam (Le := Le) (Lg := Lg) t T ∅ ⊆ {∅} := by
    intro Y hY
    have h := (mem_explFam.mp hY).1
    have hcl : W.tClo T ∅ Y = ∅ := eq_empty_of_forall_notMem fun w hw => by
      obtain ⟨r, hr, -⟩ := mem_tClo.mp hw
      exact notMem_empty r hr
    rw [hcl, tReg, biUnion_empty, subset_empty] at h
    simp [h]
  unfold explSum
  refine (sum_le_sum_of_subset_of_nonneg hsub fun Y hY _ => ?_).trans (by simp)
  rw [mem_singleton.mp hY, card_empty, pow_zero]
  exact zero_le_one

/-- **One step of the counting**: split an explored fault set from `R` along the truncated exRec
of a root `v` of least rank. The part in that exRec has at least `t + 1` faults if `v ∈ T`; the
rest is an explored fault set from the other roots and the consumers of the active output links
of `v`. -/
theorem explSum_le_step {t : ℕ} {T R : Finset Loc} {v : Loc} (hv : v ∈ R)
    (hmin : ∀ w ∈ R, W.rk v ≤ W.rk w) {x : ℝ} (hx : 0 ≤ x) :
    W.explSum (Le := Le) (Lg := Lg) t T R x ≤
      ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset with (v ∈ T → t + 1 ≤ #Y₁),
        x ^ #Y₁ * W.explSum (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁) x := by
  classical
  set B := W.trR (Le := Le) (Lg := Lg) T v with hBdef
  have hclaim : ∀ Y₁ ⊆ B, ∀ Y₂ : Finset (Site Lk Le Lg), Disjoint Y₂ B →
      Y₁ ∪ Y₂ ∈ W.explFam (Le := Le) (Lg := Lg) t T R →
        (v ∈ T → t + 1 ≤ #Y₁) ∧
          Y₂ ∈ W.explFam (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁) := by
    intro Y₁ h1 Y₂ h2 hY
    set Y := Y₁ ∪ Y₂ with hYdef
    have hYB : Y ∩ B = Y₁ := by
      rw [hYdef, union_inter_distrib_right, inter_eq_left.mpr h1,
        disjoint_iff_inter_eq_empty.mp h2, union_empty]
    have hYB' : Y \ B = Y₂ := by
      rw [hYdef, union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr h1, empty_union,
        sdiff_eq_self_of_disjoint h2]
    obtain ⟨hY1, hY2⟩ := mem_explFam.mp hY
    have hact : W.outAct T v Y₁ = W.outAct T v Y := by rw [← hYB, outAct_inter]
    have hR' : ∀ w ∈ R.erase v ∪ W.outAct T v Y₁, w ≠ v ∧ W.rk v ≤ W.rk w := by
      intro w hw
      rcases mem_union.mp hw with hw | hw
      · exact ⟨ne_of_mem_erase hw, hmin w (mem_of_mem_erase hw)⟩
      · have := rk_lt_of_mem_outAct hw
        exact ⟨fun h => by rw [h] at this; omega, this.le⟩
    refine ⟨fun hvT => by rw [← hYB]; exact hY2 v hv hvT, mem_explFam.mpr ⟨?_, ?_⟩⟩
    · intro y hy
      have hyY : y ∈ Y := mem_union_right _ hy
      have hyB : y ∉ B := disjoint_left.mp h2 hy
      have h3 := tReg_mono (tClo_subset_insert hv Y) (hY1 hyY)
      rw [tReg_insert, ← hact] at h3
      have h4 := (mem_union.mp h3).resolve_left hyB
      have h5 := tReg_mono (tClo_subset_sdiff hR' Y) h4
      rwa [← hBdef, hYB'] at h5
    · intro j hj hjT
      have hjR : j ∈ R.erase v := (mem_union.mp hj).resolve_right fun h =>
        notMem_of_mem_outAct h hjT
      have hjv : v ≠ j := fun h => ne_of_mem_erase hjR h.symm
      have hdisj := disjoint_trR (Le := Le) (Lg := Lg) hjT hjv (hmin j (mem_of_mem_erase hjR))
      have hc := hY2 j (mem_of_mem_erase hjR) hjT
      have heq : Y ∩ W.trR T j = Y₂ ∩ W.trR T j := by
        rw [hYdef, union_inter_distrib_right,
          disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h1), empty_union]
      rwa [heq] at hc
  rw [show W.explSum (Le := Le) (Lg := Lg) t T R x = ∑ Y ∈ (univ : Finset
      (Site Lk Le Lg)).powerset, if Y ∈ W.explFam (Le := Le) (Lg := Lg) t T R then x ^ #Y else 0 by
    rw [explSum, powerset_univ, sum_ite_mem, univ_inter],
    AmplitudeRep.sum_powerset_eq_sum_inter_sdiff univ B, univ_inter, sum_filter]
  refine sum_le_sum fun Y₁ hY₁ => ?_
  have h1 : Y₁ ⊆ B := mem_powerset.mp hY₁
  have hd : ∀ Y₂ ∈ (univ \ B).powerset, Disjoint Y₂ B := fun Y₂ hY₂ =>
    disjoint_of_subset_left (mem_powerset.mp hY₂) sdiff_disjoint
  split_ifs with hc
  · calc ∑ Y₂ ∈ (univ \ B).powerset,
          (if Y₁ ∪ Y₂ ∈ W.explFam (Le := Le) (Lg := Lg) t T R then x ^ #(Y₁ ∪ Y₂) else 0)
        ≤ ∑ Y₂ ∈ (univ \ B).powerset,
            (if Y₂ ∈ W.explFam (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁) then
              x ^ #Y₁ * x ^ #Y₂
              else 0) := by
          refine sum_le_sum fun Y₂ hY₂ => ?_
          split_ifs with hY hY'
          · rw [card_union_of_disjoint (disjoint_of_subset_left h1 (hd Y₂ hY₂).symm), pow_add]
          · exact absurd (hclaim Y₁ h1 Y₂ (hd Y₂ hY₂) hY).2 hY'
          · positivity
          · exact le_rfl
      _ = x ^ #Y₁ * ∑ Y₂ ∈ (univ \ B).powerset ∩
            W.explFam (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁), x ^ #Y₂ := by
          rw [mul_sum, ← sum_ite_mem]
      _ ≤ x ^ #Y₁ * ∑ Y₂ ∈ W.explFam (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁),
            x ^ #Y₂ := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inter_subset_right
            fun _ _ _ => pow_nonneg hx _) (pow_nonneg hx _)
  · refine le_of_eq (sum_eq_zero fun Y₂ hY₂ => ?_)
    rw [ite_eq_right_iff]
    intro hY
    exact absurd (hclaim Y₁ h1 Y₂ (hd Y₂ hY₂) hY).1 hc

/-- **The counting of eqs. (15.85)-(15.90) with truncation and overlapping exRecs.** Let every
untruncated exRec have at most `A` locations, `x ≥ 0`, and `K ≥ 1` with `(1 + K x) ^ A ≤ K`.
Then the explored fault sets from `R` weigh at most `K ^ |R \ T| P ^ |R ∩ T|`, with
`P = C(A, t + 1) (K x) ^ (t + 1) (1 + K x) ^ A`.

The induction removes a root `v` of least rank (`explSum_le_step`). A fault of `v`'s truncated
exRec on an active output link adds the consumer of that link as a new root, of weight `K`, paid
for by the factor `K` given to that fault; a root not in `T` costs at most `(1 + K x) ^ A ≤ K`, a
root in `T` at most `P`. The induction is on `∑_{w ∈ R} M ^ (depth - rk w)`, `M` the number of
links plus one, which decreases since the new roots are later than `v`. -/
theorem explSum_le {t : ℕ} (T : Finset Loc) {A : ℕ}
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A) {x K : ℝ} (hx : 0 ≤ x)
    (hK : 1 ≤ K) (hKA : (1 + K * x) ^ A ≤ K) (R : Finset Loc) :
    W.explSum (Le := Le) (Lg := Lg) t T R x ≤ K ^ #(R.filter (· ∉ T)) *
      ((A.choose (t + 1) : ℝ) * (K * x) ^ (t + 1) * (1 + K * x) ^ A) ^ #(R.filter (· ∈ T)) := by
  classical
  set P : ℝ := (A.choose (t + 1) : ℝ) * (K * x) ^ (t + 1) * (1 + K * x) ^ A with hP
  have hK0 : 0 ≤ K := by linarith
  have hKx : 0 ≤ K * x := mul_nonneg hK0 hx
  have hP0 : 0 ≤ P := by positivity
  have hB : ∀ v, #(W.trR (Le := Le) (Lg := Lg) T v) ≤ A := fun v =>
    (card_le_card (trR_subset_full T v)).trans (hA v)
  set M := Fintype.card Lk + 1 with hM
  obtain ⟨μ, hμ⟩ : ∃ μ : Finset Loc → ℕ, ∀ R, μ R = ∑ w ∈ R, M ^ (W.depth - W.rk w) :=
    ⟨_, fun _ => rfl⟩
  suffices H : ∀ n R, μ R = n → W.explSum (Le := Le) (Lg := Lg) t T R x ≤
      K ^ #(R.filter (· ∉ T)) * P ^ #(R.filter (· ∈ T)) from H _ R rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hRn
  rcases R.eq_empty_or_nonempty with rfl | hne
  · simpa using W.explSum_empty_le (Le := Le) (Lg := Lg) t T x
  obtain ⟨v, hv, hmin⟩ := exists_min_image R W.rk hne
  have hdec : ∀ Y₁ : Finset (Site Lk Le Lg), μ (R.erase v ∪ W.outAct T v Y₁) < n := by
    intro Y₁
    have hvd := W.rk_lt_depth v
    set e := W.depth - W.rk v - 1 with he
    have h1 : μ (R.erase v ∪ W.outAct T v Y₁) ≤ μ (R.erase v) + μ (W.outAct T v Y₁) := by
      rw [hμ, hμ, hμ, ← sum_union_inter]
      exact Nat.le_add_right _ _
    have h2 : μ (W.outAct T v Y₁) ≤ Fintype.card Lk * M ^ e := by
      rw [hμ]
      calc ∑ w ∈ W.outAct T v Y₁, M ^ (W.depth - W.rk w) ≤ #(W.outAct T v Y₁) • M ^ e :=
            sum_le_card_nsmul _ _ _ fun c hc => by
              have := rk_lt_of_mem_outAct hc
              exact Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ Fintype.card Lk * M ^ e := by
            rw [smul_eq_mul]
            exact Nat.mul_le_mul_right _ (card_outAct_le_card T v Y₁)
    have h3 : μ R = μ (R.erase v) + M ^ (e + 1) := by
      rw [hμ, hμ, show e + 1 = W.depth - W.rk v by omega]
      exact (sum_erase_add R _ hv).symm
    have h4 : Fintype.card Lk * M ^ e < M ^ (e + 1) := by
      rw [pow_succ, mul_comm (M ^ e)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    omega
  have hbound : ∀ Y₁ : Finset (Site Lk Le Lg),
      W.explSum (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁) x ≤
        K ^ (#((R.erase v).filter (· ∉ T)) + #Y₁) * P ^ #((R.erase v).filter (· ∈ T)) := by
    intro Y₁
    refine (ih _ (hRn ▸ hdec Y₁) _ rfl).trans ?_
    have hfT : (R.erase v ∪ W.outAct T v Y₁).filter (· ∈ T) = (R.erase v).filter (· ∈ T) := by
      rw [filter_union]
      have : (W.outAct T v Y₁).filter (· ∈ T) = ∅ :=
        filter_false_of_mem fun c hc => notMem_of_mem_outAct hc
      rw [this, union_empty]
    have hfn : #((R.erase v ∪ W.outAct T v Y₁).filter (· ∉ T)) ≤
        #((R.erase v).filter (· ∉ T)) + #Y₁ := by
      rw [filter_union]
      exact (card_union_le _ _).trans (Nat.add_le_add_left ((card_le_card (filter_subset _ _)).trans
        ((card_outAct_le T v Y₁).trans (card_le_card inter_subset_left))) _)
    rw [hfT]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hfn) (pow_nonneg hP0 _)
  set a' := #((R.erase v).filter (· ∉ T)) with ha'
  set b' := #((R.erase v).filter (· ∈ T)) with hb'
  refine (W.explSum_le_step hv hmin hx).trans ?_
  have hterm : ∀ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter (v ∈ T → t + 1 ≤ #·),
      x ^ #Y₁ * W.explSum (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁) x ≤
        K ^ a' * P ^ b' * (K * x) ^ #Y₁ := by
    intro Y₁ _
    calc x ^ #Y₁ * W.explSum (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁) x
        ≤ x ^ #Y₁ * (K ^ (a' + #Y₁) * P ^ b') :=
          mul_le_mul_of_nonneg_left (hbound Y₁) (pow_nonneg hx _)
      _ = K ^ a' * P ^ b' * (K * x) ^ #Y₁ := by rw [pow_add, mul_pow]; ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have hpow : ∀ (S : Finset (Site Lk Le Lg)) (y : ℝ), ∑ Y ∈ S.powerset, y ^ #Y = (1 + y) ^ #S := by
    intro S y
    have h := sum_pow_mul_eq_add_pow y 1 S
    simpa [add_comm] using h
  by_cases hvT : v ∈ T
  · have ha : a' = #(R.filter (· ∉ T)) := by
      rw [ha', filter_erase, erase_eq_of_notMem (by simp [hvT])]
    have hb : b' + 1 = #(R.filter (· ∈ T)) := by
      rw [hb', filter_erase, card_erase_add_one (mem_filter.mpr ⟨hv, hvT⟩)]
    have hs : ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter (v ∈ T → t + 1 ≤ #·),
        (K * x) ^ #Y₁ ≤ P := by
      rw [filter_congr (q := fun Y₁ : Finset (Site Lk Le Lg) => t + 1 ≤ #Y₁)
        fun Y₁ _ => by simp [hvT]]
      refine (CoherentTower.sum_powerset_card_ge_le _ _ hKx).trans ?_
      have h1 : ((#(W.trR (Le := Le) (Lg := Lg) T v)).choose (t + 1) : ℝ) ≤ A.choose (t + 1) := by
        exact_mod_cast Nat.choose_le_choose _ (hB v)
      have h2 : (1 + K * x) ^ #(W.trR (Le := Le) (Lg := Lg) T v) ≤ (1 + K * x) ^ A :=
        pow_le_pow_right₀ (by linarith) (hB v)
      rw [hP]
      exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by positivity)
        (by positivity)
    rw [← ha, ← hb, pow_succ]
    calc K ^ a' * P ^ b' * ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter
          (v ∈ T → t + 1 ≤ #·), (K * x) ^ #Y₁ ≤ K ^ a' * P ^ b' * P :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = K ^ a' * (P ^ b' * P) := by ring
  · have ha : a' + 1 = #(R.filter (· ∉ T)) := by
      rw [ha', filter_erase, card_erase_add_one (mem_filter.mpr ⟨hv, hvT⟩)]
    have hb : b' = #(R.filter (· ∈ T)) := by
      rw [hb', filter_erase, erase_eq_of_notMem (by simp [hvT])]
    have hs : ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter (v ∈ T → t + 1 ≤ #·),
        (K * x) ^ #Y₁ ≤ K := by
      rw [filter_true_of_mem fun Y₁ _ h => absurd h hvT, hpow]
      exact (pow_le_pow_right₀ (by linarith) (hB v)).trans hKA
    rw [← ha, ← hb, pow_succ]
    calc K ^ a' * P ^ b' * ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter
          (v ∈ T → t + 1 ≤ #·), (K * x) ^ #Y₁ ≤ K ^ a' * P ^ b' * K :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = K ^ a' * K * P ^ b' := by ring

end DagExRec.Wiring

/-! ## Part 3: Lemma 15.7 for truncated multi-block exRecs -/

namespace CoherentTower

/-- **The coherent level map with truncated exRecs**: `p' = C(A, t + 1) (4 q) ^ (t + 1)
(1 + 4 q) ^ A`, for exRecs of at most `A` locations and amplitude `q` per location, under the
smallness condition `(1 + 4 q) ^ A ≤ 2`. It is at most `2 C(A, t + 1) 4 ^ (t + 1) q ^ (t + 1)`
(`truncRate_le`): the book's exponent `t + 1` (eq. (15.90)), with `4 q` in place of `2 e q`
and an extra factor `2` (compare `cohRate`, exponent `⌊(t + 1) / 2⌋`, untruncated exRecs). -/
noncomputable def truncRate (A t : ℕ) (q : ℝ) : ℝ :=
  A.choose (t + 1) * (4 * q) ^ (t + 1) * (1 + 4 * q) ^ A

/-- The constant of the level map `q ↦ c q ^ (t + 1)`: `c = 2 C(A, t + 1) 4 ^ (t + 1)`. -/
noncomputable def truncConst (A t : ℕ) : ℝ :=
  2 * A.choose (t + 1) * 4 ^ (t + 1)

theorem truncRate_nonneg (A t : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ truncRate A t q := by
  unfold truncRate
  positivity

theorem truncConst_pos {A t : ℕ} (hA : t + 1 ≤ A) : 0 < truncConst A t := by
  have : 0 < A.choose (t + 1) := Nat.choose_pos hA
  unfold truncConst
  positivity

theorem truncRate_le {A t : ℕ} {q : ℝ} (hq : 0 ≤ q) (hsmall : (1 + 4 * q) ^ A ≤ 2) :
    truncRate A t q ≤ truncConst A t * q ^ (t + 1) := by
  have h0 : 0 ≤ (A.choose (t + 1) : ℝ) * (4 * q) ^ (t + 1) := by positivity
  calc truncRate A t q ≤ A.choose (t + 1) * (4 * q) ^ (t + 1) * 2 :=
        mul_le_mul_of_nonneg_left hsmall h0
    _ = truncConst A t * q ^ (t + 1) := by unfold truncConst; rw [mul_pow]; ring

end CoherentTower

namespace DagExRec.Wiring

open CoherentTower

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} {W : Wiring Loc Lk} [DecidableEq Loc]
  [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le]
  [∀ j, DecidableEq (Lg j)]

/-- **The amplitude representation of "all of `T` is bad"** (Procedure 14.1, truncation
included). Its Möbius coefficient at `Υ` vanishes unless `Υ` lies in the region of its own
exploration from `T` (otherwise a location of `Υ` outside it is a pivot, `subset_bad_congr`) and
has `t + 1` faults in each truncated exRec of `T` (otherwise no subset of `Υ` makes `T` bad,
`card_inter_trR_of_subset_bad`): the cost is the weight of the explored fault sets. -/
theorem hasRep_subset_bad {q : ℝ} (hq : 0 ≤ q) (t : ℕ) (T : Finset Loc) :
    AmplitudeRep.HasRep q univ (fun Φ : Finset (Site Lk Le Lg) => if T ⊆ W.bad t Φ then 1 else 0)
      (W.explSum (Le := Le) (Lg := Lg) t T T (2 * q)) := by
  classical
  have h := AmplitudeRep.hasRep_of_pivot hq
    (fun Φ : Finset (Site Lk Le Lg) => if T ⊆ W.bad t Φ then (1 : ℝ) else 0)
    (fun Φ => by split_ifs <;> simp) (fun Υ => Υ ∈ W.explFam (Le := Le) (Lg := Lg) t T T)
    (fun Υ hΥ => ?_)
  · refine h.mono subset_rfl (le_of_eq ?_)
    rw [explSum, filter_mem_eq_inter, univ_inter]
  rw [mem_explFam] at hΥ
  by_cases hsub : Υ ⊆ W.tReg T (W.tClo T T Υ)
  · left
    have hw : ¬∀ j ∈ T, j ∈ T → t + 1 ≤ #(Υ ∩ W.trR T j) := fun h => hΥ ⟨hsub, h⟩
    push Not at hw
    obtain ⟨j, hj, -, hlt⟩ := hw
    intro Ξ hΞ
    refine ite_eq_right_iff.mpr fun hT => absurd ?_ (not_le.mpr hlt)
    exact (card_inter_trR_of_subset_bad hT hj).trans
      (card_le_card (inter_subset_inter_right hΞ : Ξ ∩ W.trR T j ⊆ Υ ∩ W.trR T j))
  · right
    obtain ⟨x, hxΥ, hx⟩ := not_subset.mp hsub
    refine ⟨x, hxΥ, fun Ξ hΞ => ?_⟩
    have hΞΥ : Ξ ⊆ Υ := hΞ.trans (erase_subset x Υ)
    have hxR : x ∉ W.tReg T (W.tClo T T Ξ) := fun h => hx (tReg_mono (tClo_mono hΞΥ) h)
    have heq : insert x Ξ ∩ W.tReg T (W.tClo T T Ξ) = Ξ ∩ W.tReg T (W.tClo T T Ξ) :=
      insert_inter_of_notMem hxR
    simp only [subset_bad_congr heq]

/-- **Lemma 15.7 for multi-block circuits with truncated exRecs** (Gottesman, eqs. (15.69)-(15.90)
with Procedure 14.1, Definition 14.4, and the counting (15.85)-(15.90)). Let the fault-path
operators `Wt` of `FT(C)` be locally bounded with the uniform rate `q` (eq. (15.61)), let every
untruncated exRec have at most `A` locations, and `(1 + 4 q) ^ A ≤ 2`. Then for every set `T` of
locations of `C`, the sum of `Wt` over the fault paths for which every location of `T` is bad
(Procedure 14.1, truncation included) has norm at most `p' ^ |T|` with
`p' = C(A, t + 1) (4 q) ^ (t + 1) (1 + 4 q) ^ A`: the exponent `t + 1` of eq. (15.90), for exRecs
that overlap in shared EC gadgets. -/
theorem norm_sum_superset_bad_le_truncRate {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Wt : Finset (Site Lk Le Lg) → E} {q : ℝ} (hq : 0 ≤ q)
    (hW : IsLocallyBounded Wt fun _ => q) {t A : ℕ}
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A)
    (hsmall : (1 + 4 * q) ^ A ≤ 2) (T : Finset Loc) :
    ‖∑ Φ with T ⊆ W.bad t Φ, Wt Φ‖ ≤ truncRate A t q ^ #T := by
  classical
  have h1 := AmplitudeRep.norm_sum_smul_le hW (hasRep_subset_bad (W := W) hq t T)
  have hsum : ∑ Φ, (if T ⊆ W.bad t Φ then (1 : ℝ) else 0) • Wt Φ =
      ∑ Φ with T ⊆ W.bad t Φ, Wt Φ := by
    rw [sum_filter]
    refine sum_congr rfl fun Φ _ => ?_
    split_ifs <;> simp
  rw [hsum] at h1
  refine h1.trans ?_
  have hb := W.explSum_le (t := t) T hA (x := 2 * q) (K := 2) (by positivity) (by norm_num)
    (by rw [show (2 : ℝ) * (2 * q) = 4 * q by ring]; exact hsmall) T
  rw [filter_false_of_mem fun j hj h => h hj, filter_true_of_mem fun j hj => hj, card_empty,
    pow_zero, one_mul] at hb
  refine hb.trans (le_of_eq ?_)
  unfold truncRate
  ring_nf

/-- **The coherent level reduction on a wiring, with truncated exRecs**: the level-`(k + 1)`
operators `W'_Ω = ∑_{bad Φ = Ω} Wt_Φ` (eq. (15.67), Procedure 14.1, identity decoder) are locally
bounded with the rate `p' = truncRate A t q` (eq. (15.65)). -/
theorem isLocallyBounded_bad {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Wt : Finset (Site Lk Le Lg) → E} {q : ℝ} (hq : 0 ≤ q) (hW : IsLocallyBounded Wt fun _ => q)
    {t A : ℕ} (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A)
    (hsmall : (1 + 4 * q) ^ A ≤ 2) :
    IsLocallyBounded (NonMarkovianLevel.levelWeight (W.bad t) (AddMonoidHom.id E) Wt)
      fun _ => truncRate A t q :=
  NonMarkovianLevel.isLocallyBounded_levelWeight _ (fun _ => le_rfl) fun S => by
    rw [prod_const]
    exact norm_sum_superset_bad_le_truncRate hq hW hA hsmall S

end DagExRec.Wiring

/-! ## The level reduction of a tower of level maps -/

namespace BitTower

open CoherentTower

/-- The tower rates are the iterates of the level map `q ↦ c q ^ (t + 1)`. -/
theorem towerRate_eq_iterate' (t : ℕ) {c : ℝ} (hc : 0 < c) (ht : 1 ≤ t) (q : ℝ) (m : ℕ) :
    NonMarkovianLevel.towerRate c t q m = (fun q => c * q ^ (t + 1))^[m] q := by
  have h := towerRate_eq_iterate (q₀ := q) hc (r := t + 1) (by omega) m
  simpa using h

/-- Summing over the fibres of a composite map. -/
theorem sum_filter_comp_eq {E A B C₀ : Type*} [AddCommMonoid E] [Fintype A] [Fintype B]
    [DecidableEq B] [DecidableEq C₀] (bad : Finset A → Finset B) (cb : Finset B → Finset C₀)
    (W : Finset A → E) (Ω : Finset C₀) :
    ∑ Φ with cb (bad Φ) = Ω, W Φ = ∑ Ψ with cb Ψ = Ω, ∑ Φ with bad Φ = Ψ, W Φ := by
  rw [sum_filter, sum_filter, ← sum_fiberwise univ bad
    (fun Φ : Finset A => if cb (bad Φ) = Ω then W Φ else 0)]
  refine sum_congr rfl fun Ψ _ => ?_
  split_ifs with h
  · refine sum_congr rfl fun Φ hΦ => ?_
    exact ite_eq_left ((congrArg cb (mem_filter.mp hΦ).2).trans h)
  · refine sum_eq_zero fun Φ hΦ => ?_
    exact ite_eq_right fun h' => h (((congrArg cb (mem_filter.mp hΦ).2).symm.trans h'))

/-- **Lemma 15.7 for every level of a tower, concatenated** (eqs. (15.91)-(15.96)). Let the levels
have the locations `L m` and the level maps `bad m`, with composites `cb m` to level `0`, and let
every level map send local bounds of rate `q` with `(1 + 4 q) ^ A ≤ 2` to local bounds of rate
`truncRate A t q`. If the fault-path operators of level `m` are locally bounded with the uniform
rate `q ≤ q₀`, `(1 + 4 q₀) ^ A ≤ 2` and `q₀ ≤ p_th = thresholdRate c t`, `c = truncConst A t`, then
the level-`0` operators are locally bounded with the rate `p_th (q / p_th) ^ ((t + 1) ^ m)`. -/
theorem isLocallyBounded_push {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ → Type*} [∀ m, Fintype (L m)] [∀ m, DecidableEq (L m)]
    (bad : ∀ m, Finset (L (m + 1)) → Finset (L m)) (cb : ∀ m, Finset (L m) → Finset (L 0))
    (h0 : ∀ Φ, cb 0 Φ = Φ) (hs : ∀ m Φ, cb (m + 1) Φ = cb m (bad m Φ)) {A t : ℕ} (ht : 1 ≤ t)
    (hA : t + 1 ≤ A)
    (hbad : ∀ (m : ℕ) (Wt : Finset (L (m + 1)) → E) (q : ℝ), 0 ≤ q → (1 + 4 * q) ^ A ≤ 2 →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (NonMarkovianLevel.levelWeight (bad m) (AddMonoidHom.id E) Wt)
          fun _ => truncRate A t q) {q₀ : ℝ}
    (hsmall : (1 + 4 * q₀) ^ A ≤ 2) (hth : q₀ ≤ thresholdRate (truncConst A t) t) :
    ∀ (m : ℕ) (Wt : Finset (L m) → E) (q : ℝ), 0 ≤ q → q ≤ q₀ →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (fun Ω => ∑ Φ with cb m Φ = Ω, Wt Φ)
          fun _ => NonMarkovianLevel.towerRate (truncConst A t) t q m := by
  set c := truncConst A t with hcdef
  have hc : 0 < c := truncConst_pos hA
  intro m
  induction m with
  | zero =>
    intro Wt q _ _ hW S
    simp only [h0, filter_eq', mem_univ, ↓reduceIte, sum_singleton]
    rw [NonMarkovianLevel.towerRate_zero hc]
    exact hW S
  | succ m ih =>
    intro Wt q hq hle hW
    have hsq : (1 + 4 * q) ^ A ≤ 2 :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hsmall
    have hstep := NonMarkovianLevel.IsLocallyBounded.mono_const (hbad m Wt q hq hsq hW)
      (truncRate_nonneg _ _ hq) (truncRate_le (t := t) hq hsq)
    have hle' : c * q ^ (t + 1) ≤ q₀ := by
      refine (mul_pow_le_self hc (r := t + 1) (by omega) hq ?_).trans hle
      rw [Nat.add_sub_cancel]
      exact hle.trans hth
    have h := ih _ (c * q ^ (t + 1)) (by positivity) hle' hstep
    have e : (fun Ω => ∑ Φ with cb (m + 1) Φ = Ω, Wt Φ) = fun Ω => ∑ Ψ with cb m Ψ = Ω,
        NonMarkovianLevel.levelWeight (bad m) (AddMonoidHom.id E) Wt Ψ := by
      funext Ω
      simp only [hs, NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
      exact sum_filter_comp_eq (bad m) (cb m) Wt Ω
    rw [e]
    refine fun S => (h S).trans (le_of_eq ?_)
    congr 1
    rw [towerRate_eq_iterate' t hc ht, towerRate_eq_iterate' t hc ht, Function.iterate_succ_apply]

end BitTower

/-! ## Part 4: the coherent tower with truncated exRecs -/

namespace BitTower

open CoherentTower

variable (t : ℕ) {Out : Type}

/-- **The level map of Procedure 14.1** on `FT(D)`: the bad locations of `D` (truncation
included, criterion of Definition 14.4). -/
abbrev tbadSet (D : BitCircuit Out) (Φ : Finset (ft t D).L) : Finset D.L :=
  D.wiring.bad (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) t Φ

/-- **The level-`0` fault path** of a fault path of the level-`m` simulation, with the bad
locations of Procedure 14.1 at every level (Definition 15.1: `Ω ↦ Ω_1 ↦ ⋯ ↦ Ω_m`). -/
def tcbad (C : BitCircuit Out) : (m : ℕ) → Finset (tower t C m).L → Finset C.L
  | 0, Φ => Φ
  | m + 1, Φ => tcbad C m (tbadSet t (tower t C m) Φ)

/-- **Correctness of the good part of the tower** (Theorem 14.2 and Lemma 14.5, iterated, with
truncated exRecs): if the level-`0` fault path of `Φ` is empty, every run of the level-`m`
simulation with faults confined to `Φ` has the ideal outcome of `C`. -/
theorem outcome_eq_of_tcbad_eq_empty (C : BitCircuit Out) :
    ∀ (m : ℕ) (Φ : Finset (tower t C m).L) (F : (tower t C m).L → Option Fault),
      (tower t C m).Confined Φ F → tcbad t C m Φ = ∅ →
        (tower t C m).outcome F = C.outcome fun _ => none
  | 0, Φ, F, hF, h => by
    have hF0 : F = fun _ => none := funext fun l => hF l (by
      change Φ = ∅ at h
      rw [h]
      exact notMem_empty l)
    subst hF0
    rfl
  | m + 1, Φ, F, hF, h => by
    obtain ⟨F₀, hF₀, hr⟩ := exists_sim (t := t) (tower t C m).nodup (Φ := Φ) (F' := F) hF
    rw [← outcome_eq_of_tcbad_eq_empty C m _ F₀ hF₀ h]
    change (tower t C m).readout (dec t (run (ftProg t (tower t C m).prog) F St.init).r) =
      (tower t C m).readout (run (tower t C m).prog F₀ St.init).r
    rw [hr]

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The level-`0` operators** of the level-`m` simulation with the level maps of
Procedure 14.1 (eq. (15.67) iterated, identity decoder). -/
def tpushW (C : BitCircuit Out) (m : ℕ) (Wt : Finset (tower t C m).L → E) (Ω : Finset C.L) : E :=
  ∑ Φ with tcbad t C m Φ = Ω, Wt Φ

/-- **Lemma 15.7 for every level of the tower with truncated exRecs, concatenated**
(eqs. (15.91)-(15.96)). Let the fault-path operators of the level-`m` simulation be locally
bounded with the uniform rate `q ≤ q₀`, with `(1 + 4 q₀) ^ A ≤ 2` and `q₀` at most the threshold
`p_th = thresholdRate c t` of the level map `q ↦ c q ^ (t + 1)`, `c = truncConst A t`,
`A = 9 (2 t + 1)`, `t ≥ 1`. Then the level-`0` operators are locally bounded with the rate
`p_th (q / p_th) ^ ((t + 1) ^ m)`. -/
theorem isLocallyBounded_tpushW (C : BitCircuit Out) (ht : 1 ≤ t) {q₀ : ℝ}
    (hsmall : (1 + 4 * q₀) ^ exRecBound t ≤ 2)
    (hth : q₀ ≤ thresholdRate (truncConst (exRecBound t) t) t) :
    ∀ (m : ℕ) (Wt : Finset (tower t C m).L → E) (q : ℝ), 0 ≤ q → q ≤ q₀ →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (tpushW t C m Wt)
          fun _ => NonMarkovianLevel.towerRate (truncConst (exRecBound t) t) t q m :=
  isLocallyBounded_push (L := fun m => (tower t C m).L) (fun m => tbadSet t (tower t C m))
    (tcbad t C) (fun _ => rfl) (fun _ _ => rfl) ht (by simp only [exRecBound]; omega)
    (fun m _ _ hq hsq hW => DagExRec.Wiring.isLocallyBounded_bad
      (W := (tower t C m).wiring) (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) (t := t) hq hW
      (card_exRec_full_le t (tower t C m)) hsq) hsmall hth

/-- **The bad part of the coherent tower with truncated exRecs** (eqs. (15.97)-(15.102)): the sum
of the physical fault-path operators over the fault paths with a nonempty level-`0` fault path
has norm at most `(1 + p_m) ^ T - 1`, `T` the number of locations of `C`. -/
theorem norm_sum_tcbad_ne_le (C : BitCircuit Out) (ht : 1 ≤ t) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hsmall : (1 + 4 * q₀) ^ exRecBound t ≤ 2)
    (hth : q₀ ≤ thresholdRate (truncConst (exRecBound t) t) t) (m : ℕ)
    (Wt : Finset (tower t C m).L → E) (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with tcbad t C m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate (truncConst (exRecBound t) t) t q₀ m) ^
        Fintype.card C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_fiber_ne_le
    (isLocallyBounded_tpushW t C ht hsmall hth m Wt q₀ hq₀ le_rfl hW)
  rwa [prod_const, card_univ] at h

end BitTower

/-! ## Part 5: Theorem 15.5 for the tower with truncated exRecs -/

namespace CoherentTower

open BitTower

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [Nontrivial H] (t : ℕ)

/-- **Theorem 15.5 for coherent non-Markovian noise with truncated exRecs, the bound**
(Gottesman, Theorem 15.5 with Lemmas 15.6, 15.7, Procedure 14.1 and eqs. (15.97)-(15.104)). Let
`C` be a bit circuit with `T` locations, `L` a level of the tower built with the repetition code
of length `2 t + 1`, `t ≥ 1`, and let the level-`L` simulation undergo coherent non-Markovian
noise with amplitude `q₀` per location, with `(1 + 4 q₀) ^ A ≤ 2`, `A = 9 (2 t + 1)`, and `q₀`
below the threshold `p_th = thresholdRate c t` of the level map `q ↦ c q ^ (t + 1)`,
`c = 2 C(A, t + 1) 4 ^ (t + 1)`. Then the final state gives a wrong outcome with probability at
most `(((1 + p_L) ^ T - 1) ‖ψ₀‖) ^ 2`, `p_L = p_th (q₀ / p_th) ^ ((t + 1) ^ L)`. Every level
reduction is proved; unlike `wrongProb_tower_le`, the exponent is `t + 1`, so `t = 1` (the 3-bit
repetition code) already has a threshold. -/
theorem wrongProb_tower_trunc_le (C : BitCircuit Out) (L : ℕ) [Fintype (tower t C L).K]
    (ht : 1 ≤ t) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ exRecBound t ≤ 2)
    (hth : q₀ ≤ thresholdRate (truncConst (exRecBound t) t) t)
    (N : CoherentNoise (tower t C L) H q₀) (ψ₀ : StateSp (St (tower t C L).Q (tower t C L).K) H)
    (hψ₀ : ∀ s, ψ₀ s ≠ 0 → s = St.init) :
    wrongProb (tower t C L) (C.outcome fun _ => none) (N.evolution ψ₀) ≤
      (((1 + NonMarkovianLevel.towerRate (truncConst (exRecBound t) t) t q₀ L) ^
        Fintype.card C.L - 1) * ‖ψ₀‖) ^ 2 := by
  obtain ⟨hsum, hW⟩ := N.sum_pathOp_and_isLocallyBounded
  set good := ∑ Φ with tcbad t C L Φ = ∅, N.pathOp Φ with hgooddef
  set bad := ∑ Φ with ¬ tcbad t C L Φ = ∅, N.pathOp Φ with hbaddef
  have hev : N.evolution = good + bad := by
    rw [← hsum]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ‖bad‖ ≤ (1 + NonMarkovianLevel.towerRate (truncConst (exRecBound t) t) t q₀ L) ^
      Fintype.card C.L - 1 :=
    norm_sum_tcbad_ne_le t C ht hq₀ hsmall hth L N.pathOp hW
  have hsupp : SuppBy (fun s s' => ∃ Φ, tcbad t C L Φ = ∅ ∧
      ∃ F : (tower t C L).L → Option Fault, (tower t C L).Confined Φ F ∧
        run (tower t C L).prog F s = s') good :=
    suppBy_sum _ fun Φ hΦ => (N.suppBy_pathOp Φ).mono fun _ _ h => ⟨Φ, (mem_filter.mp hΦ).2, h⟩
  have hgood : ∀ s, (tower t C L).readout s.r ≠ C.outcome (fun _ => none) → good ψ₀ s = 0 := by
    intro s' hs'
    by_contra h
    obtain ⟨s, hs, Φ, hΦ, F, hF, hrun⟩ := hsupp ψ₀ s' h
    obtain rfl := hψ₀ s hs
    refine hs' ?_
    rw [← outcome_eq_of_tcbad_eq_empty t C L Φ F hF hΦ, ← hrun]
    rfl
  rw [hev]
  refine (wrongProb_add_le _ _ good bad ψ₀ hgood).trans ?_
  gcongr

/-- **Theorem 15.5 with truncated exRecs, the threshold**: below the threshold, for every `ε > 0`
there is a level from which on every simulation of `C` under every coherent non-Markovian noise of
amplitude `q₀` outputs a wrong answer with probability at most `ε ^ 2 ‖ψ₀‖ ^ 2`. -/
theorem exists_level_wrongProb_trunc_le (C : BitCircuit Out) (ht : 1 ≤ t) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hsmall : (1 + 4 * q₀) ^ exRecBound t ≤ 2)
    (hlt : q₀ < thresholdRate (truncConst (exRecBound t) t) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ [Fintype (tower t C L).K] (N : CoherentNoise (tower t C L) H q₀)
      (ψ₀ : StateSp (St (tower t C L).Q (tower t C L).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
        wrongProb (tower t C L) (C.outcome fun _ => none) (N.evolution ψ₀) ≤
          ε ^ 2 * ‖ψ₀‖ ^ 2 := by
  have hc : 0 < truncConst (exRecBound t) t := truncConst_pos (by simp only [exRecBound]; omega)
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt hc (show t ≠ 0 by omega) hq₀
    hlt (Fintype.card C.L) hε
  refine ⟨L₀, fun L hL _ N ψ₀ hψ₀ => ?_⟩
  refine (wrongProb_tower_trunc_le t C L ht hq₀ hsmall hlt.le N ψ₀ hψ₀).trans ?_
  have h0 : 0 ≤ (1 + NonMarkovianLevel.towerRate (truncConst (exRecBound t) t) t q₀ L) ^
      Fintype.card C.L - 1 := by
    have := NonMarkovianLevel.towerRate_nonneg (t := t) hc hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate (truncConst (exRecBound t) t) t q₀
        L) ^ Fintype.card C.L := one_le_pow₀ (by linarith)
    linarith
  rw [← mul_pow]
  gcongr
  exact (hL₀ L hL).le

/-! ### The 3-bit and 7-bit repetition codes -/

/-- The constant of the 3-bit repetition code (`t = 1`, `A = 27`): `c = 2 C(27, 2) 4 ^ 2 = 11232`.
-/
theorem truncConst_three : truncConst (exRecBound 1) 1 = 11232 := by
  norm_num [truncConst, exRecBound, Nat.choose]

/-- **The coherent threshold of the 3-bit repetition code with truncated exRecs is `1 / 11232`**:
the threshold of the level map `q ↦ 11232 q ^ 2`. -/
theorem thresholdRate_three : thresholdRate (truncConst (exRecBound 1) 1) 1 = 1 / 11232 := by
  rw [truncConst_three, thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, one_div]

/-- Below `1 / 11232` the smallness condition `(1 + 4 q) ^ 27 ≤ 2` holds. -/
theorem small_three {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 11232) :
    (1 + 4 * q) ^ exRecBound 1 ≤ 2 := by
  calc (1 + 4 * q) ^ exRecBound 1 ≤ (1 + 4 * (1 / 11232 : ℝ)) ^ 27 :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ 2 := by norm_num

/-- **Theorem 15.5, unconditionally, for the 3-bit repetition code** (Gottesman, Theorem 15.5,
for coherent non-Markovian noise on bit circuits, with the truncated exRecs of Procedure 14.1):
every coherent amplitude `q₀ < 1 / 11232` per location is below threshold. For every `ε > 0`,
from some level on, every simulation of `C` outputs a wrong answer with probability at most
`ε ^ 2 ‖ψ₀‖ ^ 2`. With untruncated badness (`exists_level_wrongProb_le`) the 3-bit code has no
threshold at all, since the exponent `⌊(t + 1) / 2⌋` is `1`. -/
theorem exists_level_wrongProb_three (C : BitCircuit Out) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hlt : q₀ < 1 / 11232) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ [Fintype (tower 1 C L).K] (N : CoherentNoise (tower 1 C L) H q₀)
      (ψ₀ : StateSp (St (tower 1 C L).Q (tower 1 C L).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
        wrongProb (tower 1 C L) (C.outcome fun _ => none) (N.evolution ψ₀) ≤
          ε ^ 2 * ‖ψ₀‖ ^ 2 :=
  exists_level_wrongProb_trunc_le 1 C le_rfl hq₀ (small_three hq₀ hlt.le)
    (by rw [thresholdRate_three]; exact hlt) hε

/-- The constant of the 7-bit repetition code (`t = 3`, `A = 63`):
`c = 2 C(63, 4) 4 ^ 4 = 304980480`. -/
theorem truncConst_seven : truncConst (exRecBound 3) 3 = 304980480 := by
  norm_num [truncConst, exRecBound, Nat.choose]

/-- **The 7-bit repetition code tolerates coherent amplitudes up to `1 / 700`** with truncated
exRecs (compare `1 / 30000` with untruncated ones, `lt_threshold_seven`). -/
theorem lt_thresholdRate_seven {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 700) :
    q < thresholdRate (truncConst (exRecBound 3) 3) 3 := by
  have hc : (0 : ℝ) < truncConst (exRecBound 3) 3 := by rw [truncConst_seven]; norm_num
  rw [lt_thresholdRate_iff hc (by norm_num) hq, truncConst_seven]
  calc (304980480 : ℝ) * q ^ 3 ≤ 304980480 * (1 / 700) ^ 3 := by gcongr
    _ < 1 := by norm_num

theorem small_seven {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 700) :
    (1 + 4 * q) ^ exRecBound 3 ≤ 2 := by
  calc (1 + 4 * q) ^ exRecBound 3 ≤ (1 + 4 * (1 / 700 : ℝ)) ^ 63 :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ 2 := by norm_num

/-- **Theorem 15.5 for the 7-bit repetition code with truncated exRecs**: every coherent
amplitude `q₀ ≤ 1 / 700` per location is below threshold (the untruncated analysis,
`exists_level_wrongProb_seven`, reaches `1 / 30000`). -/
theorem exists_level_wrongProb_seven_trunc (C : BitCircuit Out) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hle : q₀ ≤ 1 / 700) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ [Fintype (tower 3 C L).K] (N : CoherentNoise (tower 3 C L) H q₀)
      (ψ₀ : StateSp (St (tower 3 C L).Q (tower 3 C L).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
        wrongProb (tower 3 C L) (C.outcome fun _ => none) (N.evolution ψ₀) ≤
          ε ^ 2 * ‖ψ₀‖ ^ 2 :=
  exists_level_wrongProb_trunc_le 3 C (by norm_num) hq₀ (small_seven hq₀ hle)
    (lt_thresholdRate_seven hq₀ hle) hε

end CoherentTower
