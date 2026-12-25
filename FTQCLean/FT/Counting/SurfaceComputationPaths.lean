/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceFactory
import FTQCLean.FT.Counting.PlanarSpacetimePathThreshold
import FTQCLean.FT.Counting.ToricSpacetimePolygon
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Path witnesses for the gadgets of a surface-code computation

`SurfaceComputation.surface_threshold` (Gottesman §17.3.5) is a composition theorem: it bounds
the failure of a whole computation once every gadget comes with a `Witnessed` bad family of
weight `uniformBound c Δ p d`. The library proves such witnesses from lattice animals
(`Witnessed.ofCluster`, degree `Δ = 52` for planar memory). This file proves them instead from
the path argument of Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.2–5.3: a failure
of minimum-weight decoding leaves a relative polygon of at least `d` links, at least half of
them faulty, and relative polygons of `ℓ` links are counted by non-backtracking walks.

* `Witnessed.ofWalkSets`: **the generic statement.** In a decoding graph of degree at most
  `D + 1` on `|S|` labels, if each failing run has a relative polygon of at least `ℓ` labels
  that is half faulty, the failure is witnessed under uniform local stochastic noise of rate
  `p` with weight `walkBound |S| D ℓ p = 2 |S| / D · (2 D √p) ^ ℓ / (1 - 2 D √p)`.
* `witnessed_toricSpacetime`, `witnessed_planarSpacetime`: the two instances, toric memory
  (`Toric.Spacetime`, `T` noisy rounds and a perfect one) and planar memory
  (`PlanarSpacetime`, DKLP Fig. 4), each with weight `walkBound (3 T d²) 5 d p`, for every
  minimum-weight decoder with uniform costs.
* `walkBound_le_uniformBound`: for `D ≤ e Δ` the path weight is dominated by the library's
  uniform gadget bound `uniformBound c Δ p d` (as soon as `2 |S| ≤ c d³`), so memory gadgets
  with at most `d` rounds fit `surface_threshold` with `Δ = 2` and `c = 6`, in place of
  `Δ = 52` and `c = 8` from the cluster witness.
* `surface_threshold_paths`: **the threshold theorem with the memory hypotheses discharged.**
  Every gadget is either a planar or toric memory instance (`IsPlanarMemory`, `IsToricMemory`:
  structural data, a minimum-weight decoder and the embedding of its locations, with no
  probabilistic hypothesis), or comes with a `Witnessed` hypothesis as before.

**Remaining hypotheses.** `surface_threshold_paths` still assumes the witnesses of the gadgets
that are not memory instances (lattice-surgery merges and splits, patch rotations, injection),
the factory slots (`IsFactorySlot`, whose rounds are made of such gadgets), and the soundness
field `Computation.sound`. Nothing in the library constructs a surface-code computation, so an
unconditional statement for an actual computation is not available; the memory gadgets, which
are the only ones DKLP analyse, are discharged. The rate condition `2 e Δ √p < 1` with `Δ = 2`
is `p < (4 e)⁻² ≈ 8.5 × 10⁻³`, below DKLP's crude `10 √p < 1`; the threshold rate of
`surface_threshold_of_lt` is dominated by its injection term `(80 e)⁻²` in any case.
-/

open Finset LabelledCycles
open scoped symmDiff

namespace SurfaceComputation

/-- The path weight `2 V / D · (2 D √p) ^ ℓ / (1 - 2 D √p)` of a decoding graph with `V` labels,
degree at most `D + 1` and distance `ℓ` (DKLP §5.3). -/
noncomputable def walkBound (V : ℝ) (D ℓ : ℕ) (p : ℝ) : ℝ :=
  2 * V / D * (D * (2 * Real.sqrt p)) ^ ℓ / (1 - D * (2 * Real.sqrt p))

/-- The half-faulty subsets of a fixed set `C` have weight at most `(2 √p) ^ |C|` (DKLP §5.2,
`Prob(H, V) ≤ 2^(H+V) p^((H+V)/2)` for local stochastic noise). -/
theorem sum_halfSubsets_le {S : Type*} [Fintype S] [DecidableEq S] (C : Finset S) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ F with F ⊆ C ∧ C.card ≤ 2 * F.card, p ^ F.card ≤ (2 * Real.sqrt p) ^ C.card := by
  have hs := Real.sqrt_nonneg p
  have hs1 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp1
  calc ∑ F with F ⊆ C ∧ C.card ≤ 2 * F.card, p ^ F.card
      ≤ ∑ F with F ⊆ C ∧ C.card ≤ 2 * F.card, Real.sqrt p ^ C.card := by
        refine sum_le_sum fun F hF => ?_
        have h2 : C.card ≤ 2 * F.card := by
          simp only [mem_filter] at hF
          exact hF.2.2
        calc p ^ F.card = Real.sqrt p ^ (2 * F.card) := by rw [pow_mul, Real.sq_sqrt hp]
          _ ≤ Real.sqrt p ^ C.card := pow_le_pow_of_le_one hs hs1 h2
    _ = (#(univ.filter fun F : Finset S => F ⊆ C ∧ C.card ≤ 2 * F.card) : ℝ) *
          Real.sqrt p ^ C.card := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ C.card * Real.sqrt p ^ C.card := by
        gcongr
        calc (#(univ.filter fun F : Finset S => F ⊆ C ∧ C.card ≤ 2 * F.card) : ℝ)
            ≤ #C.powerset := by
              have : (univ.filter fun F : Finset S => F ⊆ C ∧ C.card ≤ 2 * F.card) ⊆
                  C.powerset := fun F hF => by
                simp only [mem_filter] at hF
                exact mem_powerset.mpr hF.2.1
              exact_mod_cast card_le_card this
          _ = 2 ^ C.card := by rw [card_powerset]; push_cast; rfl
    _ = _ := (mul_pow _ _ _).symm

section Generic

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

/-- **Gadgets with a path witness** (DKLP §5.2–5.3). Let a gadget occupy the locations `emb S`,
carry a decoding graph `ends` on `S` with distinct ends and degree at most `D + 1`, and have local
fault sets `loc ω` inside the global fault path. If every failing run has a relative polygon
(`IsWalkSet`) of at least `ℓ` labels at least half of which are faulty, the failure event is
witnessed under uniform rate `p` with weight `walkBound |S| D ℓ p`. -/
theorem Witnessed.ofWalkSets {S V : Type*} [Fintype S] [DecidableEq S] [Finite V]
    [DecidableEq V] (ends : S → V × V) (good : ∀ i, (ends i).1 ≠ (ends i).2) {D : ℕ}
    (hD : 1 ≤ D) (deg : ∀ x, degreeIn ends univ x ≤ D + 1) (emb : S ↪ Loc) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hr : D * (2 * Real.sqrt p) < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (loc : Ω → Finset S) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) {E : Ω → Prop}
    (hE : ∀ ω, E ω → ∃ C, IsWalkSet ends C ∧ ℓ ≤ C.card ∧ C.card ≤ 2 * (C ∩ loc ω).card) :
    Witnessed path (fun _ => p) (univ.map emb) E (walkBound (Fintype.card S) D ℓ p) := by
  classical
  let H : BadFamily S := univ.filter fun F =>
    ∃ C, IsWalkSet ends C ∧ ℓ ≤ C.card ∧ F ⊆ C ∧ C.card ≤ 2 * F.card
  refine ⟨H.image fun f => f.map emb, fun f hf => ?_, fun ω hω => ?_, ?_⟩
  · obtain ⟨g, -, rfl⟩ := mem_image.mp hf
    exact map_subset_map.mpr (subset_univ g)
  · obtain ⟨C, walk, long, half⟩ := hE ω hω
    exact ⟨(C ∩ loc ω).map emb, mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, C, walk, long,
      inter_subset_left, half⟩), (map_subset_map.mpr inter_subset_right).trans (hloc ω)⟩
  · have bound := sum_le_of_walk_witness ends univ hD deg (fun i _ => good i)
      (fun F => p ^ F.card) (fun F => by positivity) (fun F => F ∈ H)
      (fun C F => F ⊆ C ∧ C.card ≤ 2 * F.card) (u := 2 * Real.sqrt p) (by positivity) hr hℓ
      (fun F hF => by
        obtain ⟨C, walk, long, sub, half⟩ := (mem_filter.mp hF).2
        exact ⟨C, subset_univ C, walk, long, sub, half⟩)
      (fun C _ => sum_halfSubsets_le C hp hp1)
    have hH : (univ.filter fun F : Finset S => F ∈ H) = H := by ext; simp
    rw [hH, card_univ] at bound
    calc BadFamily.enumerator (H.image fun f => f.map emb) (fun _ => p)
        ≤ ∑ f ∈ H, ∏ _l ∈ f.map emb, p :=
          sum_image_le_of_nonneg fun _ _ => prod_nonneg fun _ _ => hp
      _ = ∑ f ∈ H, p ^ f.card := sum_congr rfl fun f _ => by rw [prod_const, card_map]
      _ ≤ _ := bound

end Generic

/-! ### Comparison with the uniform gadget bound -/

/-- **The path weight is dominated by the uniform gadget bound.** If `D ≤ e Δ` and the graph has
`V` labels with `2 V ≤ c d³`, then `walkBound V D d p ≤ uniformBound c Δ p d`. -/
theorem walkBound_le_uniformBound {V c : ℝ} {D Δ d : ℕ} {p : ℝ} (hV0 : 0 ≤ V)
    (hV : 2 * V ≤ c * (d : ℝ) ^ 3) (hD : 1 ≤ D) (hDΔ : (D : ℝ) ≤ Real.exp 1 * Δ) (hΔ : 1 ≤ Δ)
    (hd : 1 ≤ d) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    walkBound V D d p ≤ uniformBound c Δ p d := by
  unfold uniformBound
  have hΔ' : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  rw [show c * (d : ℝ) ^ 3 / (Real.exp 1 * Δ) * (2 * Real.exp 1 * Δ * Real.sqrt p) ^ d /
      (1 - 2 * Real.exp 1 * Δ * Real.sqrt p) = c * (d : ℝ) ^ 3 * (2 * Real.sqrt p) *
      (2 * Real.exp 1 * Δ * Real.sqrt p) ^ (d - 1) / (1 - 2 * Real.exp 1 * Δ * Real.sqrt p) by
    rw [← Nat.sub_add_cancel hd, pow_succ, Nat.add_sub_cancel]
    field_simp
    ring]
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  have hs := Real.sqrt_nonneg p
  set x := (D : ℝ) * (2 * Real.sqrt p) with hx
  set y := 2 * Real.exp 1 * Δ * Real.sqrt p with hy
  have hx0 : 0 ≤ x := by positivity
  have hxy : x ≤ y := by
    rw [hx, hy]
    have := mul_le_mul_of_nonneg_right hDΔ (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt p)
    linarith
  have hx1 : x < 1 := lt_of_le_of_lt hxy hr
  have e : walkBound V D d p = 2 * V * (2 * Real.sqrt p) * x ^ (d - 1) / (1 - x) := by
    unfold walkBound
    rw [← hx]
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    rw [hx]
    field_simp
  rw [e]
  have hden : 0 < 1 - y := by linarith
  have hpow : x ^ (d - 1) ≤ y ^ (d - 1) := pow_le_pow_left₀ hx0 hxy _
  calc 2 * V * (2 * Real.sqrt p) * x ^ (d - 1) / (1 - x)
      ≤ c * (d : ℝ) ^ 3 * (2 * Real.sqrt p) * y ^ (d - 1) / (1 - x) := by
        have : 0 ≤ 1 - x := by linarith
        have hc : 0 ≤ c * (d : ℝ) ^ 3 := le_trans (by positivity) hV
        gcongr
    _ ≤ c * (d : ℝ) ^ 3 * (2 * Real.sqrt p) * y ^ (d - 1) / (1 - y) := by
        have hc : 0 ≤ c * (d : ℝ) ^ 3 := le_trans (by positivity) hV
        have : 0 ≤ c * (d : ℝ) ^ 3 * (2 * Real.sqrt p) * y ^ (d - 1) := by
          have : 0 ≤ y := le_trans hx0 hxy
          positivity
        exact div_le_div_of_nonneg_left this hden (by linarith)

/-- `4 e > 10`: the degree bound `Δ = 2` covers the counting factor `2 · 5` of the cubic lattice. -/
theorem five_le_exp_mul {Δ : ℕ} (hΔ : 2 ≤ Δ) : ((5 : ℕ) : ℝ) ≤ Real.exp 1 * Δ := by
  have he := Real.exp_one_gt_d9
  have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  push_cast
  nlinarith

/-! ### Toric memory -/

section Toric

open Toric.Spacetime

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

theorem setCost_same {L T : ℕ} (h : ℕ) (S : Finset (Location L T)) :
    setCost h h S = h * S.card := by
  unfold setCost
  calc ∑ i ∈ S, edgeCost h h i = ∑ _i ∈ S, h := sum_congr rfl fun i _ => by cases i <;> rfl
    _ = h * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Toric memory, path witness** (DKLP §5.2–5.3). `T` noisy rounds of the distance-`L` toric
code followed by a perfect one, decoded by minimum weight with a uniform cost `h ≥ 1` on data and
readout links: the logical failure on the local fault set is witnessed under uniform rate `p` with
weight `walkBound (3 T L²) 5 L p = (6/5) T L² (10 √p) ^ L / (1 - 10 √p)`. -/
theorem witnessed_toricSpacetime {L T : ℕ} (hL : 2 ≤ L) (cut : Toric.Site L) {h : ℕ} (hh : 1 ≤ h)
    (emb : Location L T ↪ Loc) {p : ℝ} (hp : 0 ≤ p) (hr : 5 * (2 * Real.sqrt p) < 1)
    (loc : Ω → Finset (Location L T)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb) (fun ω => logicalFailure cut h h (loc ω) = true)
      (walkBound (3 * T * L ^ 2 : ℕ) 5 L p) := by
  have hp1 : p ≤ 1 := by nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg p]
  have h := Witnessed.ofWalkSets (path := path) linkEnds (linkEnds_ne hL) (D := 5) (by norm_num)
    (fun x => degreeIn_le_six hL x) emb hp hp1 (by exact_mod_cast hr) (ℓ := L) (by omega) loc
    hloc (E := fun ω => logicalFailure cut h h (loc ω) = true) (fun ω bad => by
      obtain ⟨C, cyc, _, _, long, heavy⟩ := exists_polygon_of_logicalFailure hL cut h h bad
      rw [setCost_same, setCost_same, mul_left_comm] at heavy
      exact ⟨C, isWalkSet_of_isSimpleCycle cyc, long.trans (setCost_one_zero_le_card C),
        Nat.le_of_mul_le_mul_left heavy (by omega)⟩)
  rwa [card_location] at h

end Toric

/-! ### Planar memory -/

section Planar

open PlanarSpacetime

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

theorem labelCost_one {ι : Type*} (S : Finset ι) : labelCost (fun _ => 1) S = S.card := by
  simp [labelCost]

/-- The planar spacetime graph of distance `d` with `T ≤ d` rounds has at most `3 d³` links. -/
theorem card_loc_le {d T : ℕ} (hT : T ≤ d) :
    Fintype.card (PlanarSpacetime.Loc d T) ≤ 3 * d ^ 3 := by
  rw [card_loc]
  have h1 : (d - 1) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (Nat.sub_le d 1) 2
  have h2 : d * (d - 1) ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left d (Nat.sub_le d 1)
  calc T * (d ^ 2 + (d - 1) ^ 2 + d * (d - 1)) ≤ d * (3 * d ^ 2) :=
        Nat.mul_le_mul hT (by omega)
    _ = 3 * d ^ 3 := by ring

/-- **Planar memory, path witness** (DKLP §3.2 and §5.3). `T` noisy rounds of the distance-`L`
planar code followed by a perfect one, decoded by any decoder `dec` returning a correction with
the same syndrome (relatively closed residual) and the fewest links: the event that the residual
crosses the first column an odd number of times (a logical error) is witnessed under uniform rate
`p` with weight `walkBound |Loc L T| 5 L p`. -/
theorem witnessed_planarSpacetime {L T : ℕ} (hL : 1 ≤ L) (emb : PlanarSpacetime.Loc L T ↪ Loc)
    {p : ℝ} (hp : 0 ≤ p) (hr : 5 * (2 * Real.sqrt p) < 1)
    (dec : Finset (PlanarSpacetime.Loc L T) → Finset (PlanarSpacetime.Loc L T))
    (hsyn : ∀ F, IsRelClosed ends bd (F ∆ dec F))
    (hmin : ∀ F G, IsRelClosed ends bd (F ∆ G) → (dec F).card ≤ G.card)
    (loc : Ω → Finset (PlanarSpacetime.Loc L T)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => crossing ends col 0 (loc ω ∆ dec (loc ω)) ≠ 0)
      (walkBound (Fintype.card (PlanarSpacetime.Loc L T)) 5 L p) := by
  classical
  have hp1 : p ≤ 1 := by nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg p]
  refine Witnessed.ofWalkSets ends ends_ne (D := 5) (by norm_num) degreeIn_le_six emb hp hp1
    (by exact_mod_cast hr) (ℓ := L) hL loc hloc fun ω bad => ?_
  obtain ⟨C, sub, closed, walk, odd⟩ := exists_relPolygon_of_additive ends bd
    (crossing ends col 0) (fun _ _ hAB => crossing_union ends col 0 hAB) _
    (fun i _ => ends_ne i) (hsyn (loc ω)) bad
  have half := half_weight_of_minCost ends bd (fun _ => 1) (hsyn (loc ω))
    (fun G hG => by rw [labelCost_one, labelCost_one]; exact hmin _ G hG) sub closed
  rw [labelCost_one, labelCost_one] at half
  exact ⟨C, walk, card_le_of_crossing closed odd, half⟩

end Planar

/-! ### Memory gadgets and the threshold theorem -/

section Threshold

variable {Loc Ω : Type*}

/-- **A toric memory gadget of distance `d`.** The event `E` in the region `R` is the logical
failure of minimum-weight decoding (uniform cost `h ≥ 1`) of at most `d` noisy rounds of the
distance-`d` toric code followed by a perfect one, on a copy of its spacetime lattice embedded in
`R` whose local faults lie in the global fault path. This is structural data, with no
probabilistic content. -/
def IsToricMemory (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  2 ≤ d ∧ ∃ (T : ℕ) (_ : T ≤ d) (cut : Toric.Site d) (h : ℕ) (_ : 1 ≤ h)
    (emb : Toric.Spacetime.Location d T ↪ Loc) (loc : Ω → Finset (Toric.Spacetime.Location d T)),
    univ.map emb ⊆ R ∧ (∀ ω, (loc ω).map emb ⊆ path ω) ∧
      ∀ ω, E ω → Toric.Spacetime.logicalFailure cut h h (loc ω) = true

/-- **A planar memory gadget of distance `d`.** The event `E` in the region `R` implies a logical
error of a minimum-weight decoder of at most `d` noisy rounds of the distance-`d` planar code
followed by a perfect one (DKLP Fig. 4), on a copy of its spacetime graph embedded in `R` whose
local faults lie in the global fault path. -/
def IsPlanarMemory (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  ∃ (T : ℕ) (_ : T ≤ d) (emb : PlanarSpacetime.Loc d T ↪ Loc)
    (dec : Finset (PlanarSpacetime.Loc d T) → Finset (PlanarSpacetime.Loc d T))
    (loc : Ω → Finset (PlanarSpacetime.Loc d T)),
    univ.map emb ⊆ R ∧ (∀ ω, (loc ω).map emb ⊆ path ω) ∧
      (∀ F, IsRelClosed PlanarSpacetime.ends PlanarSpacetime.bd (F ∆ dec F)) ∧
      (∀ F G, IsRelClosed PlanarSpacetime.ends PlanarSpacetime.bd (F ∆ G) →
        (dec F).card ≤ G.card) ∧
      ∀ ω, E ω → crossing PlanarSpacetime.ends PlanarSpacetime.col 0 (loc ω ∆ dec (loc ω)) ≠ 0

variable {path : Ω → Finset Loc}

/-- A toric memory gadget of distance `d` is witnessed with the uniform bound, for `Δ ≥ 2` and
`c ≥ 6`. -/
theorem IsToricMemory.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsToricMemory path R E d) (hΔ : 2 ≤ Δ) (hc : 6 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  obtain ⟨hd, T, hT, cut, h, hh, emb, loc, hR, hloc, hE⟩ := hm
  have h5 := five_le_exp_mul hΔ
  have hr5 : 5 * (2 * Real.sqrt p) < 1 := by
    have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt p)
    push_cast at this
    linarith
  refine (witnessed_toricSpacetime hd cut hh emb hp hr5 loc hloc).mono hR hE ?_
  refine walkBound_le_uniformBound (by positivity) ?_ (by norm_num) h5 (by omega) (by omega) hr
  have : (T : ℝ) ≤ d := by exact_mod_cast hT
  push_cast
  calc 2 * (3 * (T : ℝ) * (d : ℝ) ^ 2) = 6 * ((T : ℝ) * (d : ℝ) ^ 2) := by ring
    _ ≤ 6 * ((d : ℝ) * (d : ℝ) ^ 2) := by gcongr
    _ = 6 * (d : ℝ) ^ 3 := by ring
    _ ≤ c * (d : ℝ) ^ 3 := by gcongr

/-- A planar memory gadget of distance `d ≥ 1` is witnessed with the uniform bound, for `Δ ≥ 2`
and `c ≥ 6`. -/
theorem IsPlanarMemory.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsPlanarMemory path R E d) (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) (hc : 6 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  obtain ⟨T, hT, emb, dec, loc, hR, hloc, hsyn, hmin, hE⟩ := hm
  have h5 := five_le_exp_mul hΔ
  have hr5 : 5 * (2 * Real.sqrt p) < 1 := by
    have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt p)
    push_cast at this
    linarith
  refine (witnessed_planarSpacetime hd emb hp hr5 dec hsyn hmin loc hloc).mono hR hE ?_
  refine walkBound_le_uniformBound (by positivity) ?_ (by norm_num) h5 (by omega) hd hr
  have h3 : (Fintype.card (PlanarSpacetime.Loc d T) : ℝ) ≤ 3 * (d : ℝ) ^ 3 := by
    exact_mod_cast card_loc_le hT
  calc 2 * (Fintype.card (PlanarSpacetime.Loc d T) : ℝ) ≤ 6 * (d : ℝ) ^ 3 := by linarith
    _ ≤ c * (d : ℝ) ^ 3 := by gcongr

open scoped Classical in
/-- **Threshold theorem for surface-code computations with the memory gadgets discharged**
(Gottesman §17.3.5 with DKLP §5.2–5.3). For `Δ ≥ 2`, `c ≥ 6`, `2 e Δ √p < 1` and injected
magic states of weight `ε₀` with `4 A ε₀² < 1` (`A = 14865`), there are constants `a, b` such
that for every `N ≥ 1` and `0 < ε ≤ 1` there are a distance `d ≤ a log (N / ε) + b` and a
number of distillation levels `r` with `3^r ≤ a log (N / ε) + b`, such that every computation
with at most `cG N` Clifford gadgets and at most `N` level-`r` magic slots fails with probability
at most `ε`, provided each gadget is a toric or planar memory instance of distance `d`
(`IsToricMemory`, `IsPlanarMemory`: structural data only) **or** is witnessed with weight
`uniformBound c Δ p d`. -/
theorem surface_threshold_paths {Δ : ℕ} (hΔ : 2 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 6 ≤ c)
    (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (path : Ω → Finset Loc)
          (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ P : Computation Loc Ω, (P.G : ℝ) ≤ cG * N → P.nT ≤ N →
          (∀ g, IsToricMemory path (P.region g) (P.fails g) d ∨
            IsPlanarMemory path (P.region g) (P.fails g) d ∨
            Witnessed path (fun _ => p) (P.region g) (P.fails g) (uniformBound c Δ p d)) →
          (∀ j, IsFactorySlot path (fun _ => p) QRM15 3 ε₀ (cR * uniformBound c Δ p d) r
            (P.slotRegion j) (P.slot j)) →
          ∑ ω with P.wrong ω, μ ω ≤ ε := by
  obtain ⟨a, b, H⟩ := surface_threshold (by omega : 1 ≤ Δ) (by linarith : (0 : ℝ) ≤ c) hcG hcR
    hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hdl, hrl, hfail⟩ := H N ε hN hε hε1
  refine ⟨d, r, hd, hdl, hrl, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise P hG hT hgad hslot
  refine hfail path μ hμ noise P hG hT (fun g => ?_) hslot
  rcases hgad g with hm | hm | hw
  · exact hm.witnessed hΔ hc hp.le hr
  · exact hm.witnessed hd hΔ hc hp.le hr
  · exact hw

end Threshold

end SurfaceComputation
