/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SurfaceComputationPaths

/-!
# Path witnesses for the non-memory gadgets of a surface-code computation

`FTQCLean.FT.Counting.SurfaceComputationPaths` discharges the `Witnessed` hypotheses of
`SurfaceComputation.surface_threshold` for memory gadgets, by the path argument of
Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.2–5.3. This file extends the
discharge to the other gadget kinds of DKLP §6.3 and of lattice surgery.

* `Witnessed.ofWalkSetsSources`: **the generic statement.** A label of the decoding graph may be
  flipped by any of up to `k` physical fault locations (its *sources*), and each location may be
  a source of up to `m` labels. If every failing run has a half-faulty relative polygon of at
  least `ℓ` labels, the failure is witnessed with weight `walkBound |S| D ℓ (k p ^ (1 / m))`.
  The case `k = m = 1` is `Witnessed.ofWalkSets`; `k = 2`, `m = 1` is a transversal CNOT
  (DKLP §6.3: a bit flip of block 2 after the gate comes from block 1 or from block 2); `m = 2`
  is a fault mechanism flipping two links, a hook of DKLP §7.
* `walkBound_le_uniformBound_of_sqrt`: comparison with the uniform gadget bound at any
  effective rate `q` with `D √q ≤ e Δ √p`.
* `witnessed_toricCNOT`, `IsToricCNOT.witnessed`: **the transversal CNOT** (DKLP §6.3). The
  combined pattern `(F₁ ∩ B) ∆ F₂` of block 2 is decoded by minimum weight; its logical failure
  is witnessed with weight `walkBound (3 T L²) 5 L (2 p)`, hence with `uniformBound c Δ p d` for
  `Δ ≥ 3`, `c ≥ 9`. Block 1 alone is a memory gadget (`IsToricMemory`).
* `DecodingGadget`, `DecodingGadget.witnessed`: **any gadget given as a decoding graph with
  boundaries** (lattice-surgery merges and splits, with their time-like boundaries; patch
  rotations; planar memory; planar transversal CNOT): a decoding graph of degree at most `6`
  on at most `3 d³` labels, each label with at most two sources, a minimum-weight decoder
  relative to the boundary vertices, and an additive logical observable that vanishes on every
  relatively closed set of fewer than `d` labels (the distance). These are structural data with
  no probabilistic content; the witness follows from `RelativeCyclePeierls`.
* `IsMergeZZ`: the `Z̄ Z̄` merge of the library (`witnessed_mergeZZ_uniform`, cluster witness).
* `IsBasicGadget`, `IsGadgetComposite`: a gadget of one of the kinds above, or a union of at
  most `n` of them (a lattice-surgery CNOT, a patch rotation of Gottesman Fig. 17.24).
* `surface_threshold_gadgets`: **the threshold theorem with every gadget discharged by its
  structure.** Each gadget is a composite of at most `n` basic gadgets, or carries a `Witnessed`
  hypothesis as before.

**What remains.** `surface_threshold_gadgets` assumes, besides the structural gadget data, the
factory slots (`IsFactorySlot`: the injection weight `ε₀` at the leaves and the soundness of a
distillation round) and the soundness field `Computation.sound`. No surface-code computation is
constructed in the library, and no decoding graph is constructed for the `X̄ X̄` (rough) merge,
the splits or the patch rotation, so for these the data of a `DecodingGadget` (graph, degree,
distance) must be supplied; the distance statements of the library
(`LatticeSurgery.RoughSeam.xx_decode`) are not in decoding-graph form.
-/

open Finset LabelledCycles
open scoped symmDiff

namespace SurfaceComputation

/-! ### Labels with several sources -/

section Sources

variable {Loc Ω : Type*} [DecidableEq Loc] {path : Ω → Finset Loc}

/-- The location sets obtained by choosing one source of each label of `U`. -/
def choiceSets {S : Type*} [DecidableEq S] (src : S → Finset Loc) (U : Finset S) :
    Finset (Finset Loc) :=
  (U.pi src).image fun σ => U.attach.image fun s => σ s.val s.property

theorem card_choiceSets_le {S : Type*} [DecidableEq S] (src : S → Finset Loc) {k : ℕ}
    (hk : ∀ s, (src s).card ≤ k) (U : Finset S) : (choiceSets src U).card ≤ k ^ U.card := by
  unfold choiceSets
  refine card_image_le.trans ?_
  rw [card_pi]
  exact prod_le_pow_card U _ k fun s _ => hk s

/-- A choice of sources for `U` has at least `|U| / m` locations when every location is a source
of at most `m` labels. -/
theorem card_le_mul_card_of_mem_choiceSets {S : Type*} [Fintype S] [DecidableEq S]
    (src : S → Finset Loc) {m : ℕ} (hmult : ∀ l, #(univ.filter fun s => l ∈ src s) ≤ m)
    {U : Finset S} {K : Finset Loc} (hK : K ∈ choiceSets src U) : U.card ≤ m * K.card := by
  obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hK
  rw [← card_attach (s := U)]
  refine card_le_mul_card_image _ m fun l _ => ?_
  calc #(U.attach.filter fun s => σ s.val s.property = l) ≤ #(univ.filter fun s => l ∈ src s) := by
        refine card_le_card_of_injOn Subtype.val (fun s hs => ?_) Subtype.val_injective.injOn
        have he := (mem_filter.mp hs).2
        have hm := mem_pi.mp hσ s.val s.property
        rw [he] at hm
        simpa using hm
    _ ≤ m := hmult l

/-- **Gadgets whose labels have several sources** (DKLP §5.2–5.3, §6.3, §7). Let a gadget carry
a decoding graph `ends` on `S` with distinct ends and degree at most `D + 1`, and let each label
`s` be flipped only if one of its sources `src s` (at most `k` locations, each a source of at most
`m` labels) is faulty. If every failing run has a relative polygon of at least `ℓ` labels at least
half of which are flipped, the failure is witnessed under uniform rate `p` with weight
`walkBound |S| D ℓ (k p ^ (1 / m))`. -/
theorem Witnessed.ofWalkSetsSources {S V : Type*} [Fintype S] [DecidableEq S] [Finite V]
    [DecidableEq V] (ends : S → V × V) (good : ∀ i, (ends i).1 ≠ (ends i).2) {D : ℕ}
    (hD : 1 ≤ D) (deg : ∀ x, degreeIn ends univ x ≤ D + 1) (src : S → Finset Loc) {k m : ℕ}
    (hm : 1 ≤ m) (hk : ∀ s, (src s).card ≤ k)
    (hmult : ∀ l, #(univ.filter fun s => l ∈ src s) ≤ m) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : D * (2 * Real.sqrt (k * p ^ (m : ℝ)⁻¹)) < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (loc : Ω → Finset S) (hloc : ∀ ω, ∀ s ∈ loc ω, ∃ l ∈ src s, l ∈ path ω) {E : Ω → Prop}
    (hE : ∀ ω, E ω → ∃ C, IsWalkSet ends C ∧ ℓ ≤ C.card ∧ C.card ≤ 2 * (C ∩ loc ω).card) :
    Witnessed path (fun _ => p) (univ.biUnion src) E
      (walkBound (Fintype.card S) D ℓ (k * p ^ (m : ℝ)⁻¹)) := by
  classical
  set r := p ^ (m : ℝ)⁻¹ with hrdef
  have hr0 : 0 ≤ r := Real.rpow_nonneg hp _
  have hr1 : r ≤ 1 := Real.rpow_le_one hp hp1 (by positivity)
  have hrm : r ^ m = p := Real.rpow_inv_natCast_pow hp (by omega)
  set q := (k : ℝ) * r with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hs := Real.sqrt_nonneg q
    have hs1 : Real.sqrt q < 1 := by nlinarith
    nlinarith [Real.sq_sqrt hq0]
  let H : BadFamily S := univ.filter fun U =>
    ∃ C, IsWalkSet ends C ∧ ℓ ≤ C.card ∧ U ⊆ C ∧ C.card ≤ 2 * U.card
  refine ⟨H.biUnion (choiceSets src), fun K hK => ?_, fun ω hω => ?_, ?_⟩
  · obtain ⟨U, -, hK⟩ := mem_biUnion.mp hK
    obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hK
    intro l hl
    obtain ⟨s, -, rfl⟩ := mem_image.mp hl
    exact mem_biUnion.mpr ⟨s.val, mem_univ _, mem_pi.mp hσ s.val s.property⟩
  · obtain ⟨C, walk, long, half⟩ := hE ω hω
    have hch : ∀ s ∈ C ∩ loc ω, ∃ l ∈ src s, l ∈ path ω :=
      fun s hs => hloc ω s (mem_inter.mp hs).2
    refine ⟨(C ∩ loc ω).attach.image fun s => (hch s.val s.property).choose,
      mem_biUnion.mpr ⟨C ∩ loc ω, mem_filter.mpr ⟨mem_univ _, C, walk, long, inter_subset_left,
        half⟩, mem_image.mpr ⟨fun s hs => (hch s hs).choose,
          mem_pi.mpr fun s hs => (hch s hs).choose_spec.1, rfl⟩⟩, ?_⟩
    intro l hl
    obtain ⟨s, -, rfl⟩ := mem_image.mp hl
    exact (hch s.val s.property).choose_spec.2
  · have step : ∀ U ∈ H, ∑ K ∈ choiceSets src U, ∏ _l ∈ K, p ≤ q ^ U.card := by
      intro U _
      calc ∑ K ∈ choiceSets src U, ∏ _l ∈ K, p ≤ ∑ _K ∈ choiceSets src U, r ^ U.card := by
            refine sum_le_sum fun K hK => ?_
            rw [prod_const, ← hrm, ← pow_mul]
            exact pow_le_pow_of_le_one hr0 hr1 (card_le_mul_card_of_mem_choiceSets src hmult hK)
        _ = (choiceSets src U).card * r ^ U.card := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) ^ U.card * r ^ U.card := by
            gcongr
            exact_mod_cast card_choiceSets_le src hk U
        _ = q ^ U.card := (mul_pow _ _ _).symm
    have bound := sum_le_of_walk_witness ends univ hD deg (fun i _ => good i)
      (fun U => q ^ U.card) (fun U => by positivity) (fun U => U ∈ H)
      (fun C U => U ⊆ C ∧ C.card ≤ 2 * U.card) (u := 2 * Real.sqrt q) (by positivity) hr hℓ
      (fun U hU => by
        obtain ⟨C, walk, long, sub, half⟩ := (mem_filter.mp hU).2
        exact ⟨C, subset_univ C, walk, long, sub, half⟩)
      (fun C _ => sum_halfSubsets_le C hq0 hq1)
    have hH : (univ.filter fun U : Finset S => U ∈ H) = H := by ext; simp
    rw [hH, card_univ] at bound
    calc BadFamily.enumerator (H.biUnion (choiceSets src)) (fun _ => p)
        ≤ ∑ U ∈ H, ∑ K ∈ choiceSets src U, ∏ _l ∈ K, p :=
          sum_biUnion_le_sum_of_nonneg _ _ _ fun K => prod_nonneg fun _ _ => hp
      _ ≤ ∑ U ∈ H, q ^ U.card := sum_le_sum step
      _ ≤ _ := bound

end Sources

/-! ### Comparison with the uniform gadget bound at an effective rate -/

/-- The uniform gadget bound with one factor `2 e Δ √p` written out. -/
private theorem uniformBound_eq_sqrt_mul {c : ℝ} {Δ d : ℕ} (hΔ : 1 ≤ Δ) (hd : 1 ≤ d) (p : ℝ) :
    uniformBound c Δ p d =
      c * (d : ℝ) ^ 3 * (2 * Real.sqrt p) * (2 * Real.exp 1 * Δ * Real.sqrt p) ^ (d - 1) /
        (1 - 2 * Real.exp 1 * Δ * Real.sqrt p) := by
  unfold uniformBound
  have hΔ' : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h : (2 * Real.exp 1 * Δ * Real.sqrt p) ^ d =
      (2 * Real.exp 1 * Δ * Real.sqrt p) ^ (d - 1) * (2 * Real.exp 1 * Δ * Real.sqrt p) := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [h]
  field_simp

/-- **The path weight at an effective rate `q` is dominated by the uniform gadget bound** at the
physical rate `p`, if `D √q ≤ e Δ √p` and `2 V √q ≤ c d³ √p`. -/
theorem walkBound_le_uniformBound_of_sqrt {V c q : ℝ} {D Δ d : ℕ} {p : ℝ} (hc : 0 ≤ c)
    (hD : 1 ≤ D) (hΔ : 1 ≤ Δ) (hd : 1 ≤ d)
    (hDq : (D : ℝ) * Real.sqrt q ≤ Real.exp 1 * Δ * Real.sqrt p)
    (hVq : 2 * V * Real.sqrt q ≤ c * (d : ℝ) ^ 3 * Real.sqrt p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    walkBound V D d q ≤ uniformBound c Δ p d := by
  rw [uniformBound_eq_sqrt_mul hΔ hd]
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  have hs := Real.sqrt_nonneg q
  have hsp := Real.sqrt_nonneg p
  set x := (D : ℝ) * (2 * Real.sqrt q) with hx
  set y := 2 * Real.exp 1 * Δ * Real.sqrt p with hy
  have hx0 : 0 ≤ x := by positivity
  have hxy : x ≤ y := by rw [hx, hy]; linarith
  have hx1 : x < 1 := lt_of_le_of_lt hxy hr
  have e : walkBound V D d q = 2 * V * (2 * Real.sqrt q) * x ^ (d - 1) / (1 - x) := by
    unfold walkBound
    rw [← hx]
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    rw [hx]
    field_simp
  rw [e]
  have hden : 0 < 1 - y := by linarith
  have hpow : x ^ (d - 1) ≤ y ^ (d - 1) := pow_le_pow_left₀ hx0 hxy _
  have h1 : 2 * V * (2 * Real.sqrt q) ≤ c * (d : ℝ) ^ 3 * (2 * Real.sqrt p) := by linarith
  have hc0 : 0 ≤ c * (d : ℝ) ^ 3 * (2 * Real.sqrt p) :=
    mul_nonneg (mul_nonneg hc (by positivity)) (by positivity)
  calc 2 * V * (2 * Real.sqrt q) * x ^ (d - 1) / (1 - x)
      ≤ c * (d : ℝ) ^ 3 * (2 * Real.sqrt p) * y ^ (d - 1) / (1 - x) := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        exact mul_le_mul h1 hpow (pow_nonneg hx0 _) hc0
    _ ≤ c * (d : ℝ) ^ 3 * (2 * Real.sqrt p) * y ^ (d - 1) / (1 - y) := by
        have : 0 ≤ c * (d : ℝ) ^ 3 * (2 * Real.sqrt p) * y ^ (d - 1) := by
          have : 0 ≤ y := le_trans hx0 hxy
          positivity
        exact div_le_div_of_nonneg_left this hden (by linarith)

/-! ### Arithmetic of the doubled rate `2 p` -/

theorem sqrt_two_mul_le (p : ℝ) : Real.sqrt (2 * p) ≤ 3 / 2 * Real.sqrt p := by
  rw [Real.sqrt_mul (by norm_num)]
  have h2 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg p)

/-- `5 √(2 p) ≤ e Δ √p` for `Δ ≥ 3`: the counting factor of the cubic lattice at the doubled rate
is covered by the degree bound `Δ = 3`. -/
theorem five_sqrt_two_mul_le {Δ : ℕ} (hΔ : 3 ≤ Δ) (p : ℝ) :
    ((5 : ℕ) : ℝ) * Real.sqrt (2 * p) ≤ Real.exp 1 * Δ * Real.sqrt p := by
  have he := Real.exp_one_gt_d9
  have h3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hs := sqrt_two_mul_le p
  have hp := Real.sqrt_nonneg p
  have : (15 / 2 : ℝ) ≤ Real.exp 1 * Δ := by nlinarith
  push_cast
  nlinarith

theorem rate_five_two_lt {Δ : ℕ} (hΔ : 3 ≤ Δ) {p : ℝ}
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) : ((5 : ℕ) : ℝ) * (2 * Real.sqrt (2 * p)) < 1 := by
  have := five_sqrt_two_mul_le hΔ p
  linarith

theorem two_mul_card_sqrt_le {V c : ℝ} {d : ℕ} (hV0 : 0 ≤ V) (hV : V ≤ 3 * (d : ℝ) ^ 3)
    (hc : 9 ≤ c) (p : ℝ) :
    2 * V * Real.sqrt (2 * p) ≤ c * (d : ℝ) ^ 3 * Real.sqrt p := by
  have hs := sqrt_two_mul_le p
  have hp := Real.sqrt_nonneg p
  have hd : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
  calc 2 * V * Real.sqrt (2 * p) ≤ 2 * V * (3 / 2 * Real.sqrt p) := by gcongr
    _ ≤ 2 * (3 * (d : ℝ) ^ 3) * (3 / 2 * Real.sqrt p) := by gcongr
    _ = 9 * (d : ℝ) ^ 3 * Real.sqrt p := by ring
    _ ≤ c * (d : ℝ) ^ 3 * Real.sqrt p := by gcongr

theorem le_one_of_rate_two {p : ℝ} (hp : 0 ≤ p) (hr : ((5 : ℕ) : ℝ) * (2 * Real.sqrt (2 * p)) < 1) :
    p ≤ 1 := by
  have h2 : (0 : ℝ) ≤ 2 * p := by positivity
  have hs := Real.sqrt_nonneg (2 * p)
  have h5 : Real.sqrt (2 * p) < 1 := by push_cast at hr; linarith
  nlinarith [Real.sq_sqrt h2]

theorem rate_two_eq (p : ℝ) : ((2 : ℕ) : ℝ) * p ^ ((1 : ℕ) : ℝ)⁻¹ = 2 * p := by simp

/-! ### The transversal CNOT -/

section CNOT

open Toric.Spacetime

variable {Loc Ω : Type*} [DecidableEq Loc] {path : Ω → Finset Loc}

/-- The labels of a block whose embedded locations are faulty in the run `ω`. -/
def pullback {S : Type*} [Fintype S] (emb : S ↪ Loc) (path : Ω → Finset Loc) (ω : Ω) :
    Finset S :=
  univ.filter fun s => emb s ∈ path ω

/-- The two sources of a link of block 2 after a transversal CNOT (DKLP §6.3): its own location
and the location of block 1 whose bit flip the gate propagates into it. -/
def cnotSources {S : Type*} (emb₁ emb₂ : S ↪ Loc) (s : S) : Finset Loc := {emb₁ s, emb₂ s}

theorem card_filter_cnotSources_le {S : Type*} [Fintype S] (emb₁ emb₂ : S ↪ Loc)
    (disj : ∀ s s', emb₁ s ≠ emb₂ s') (l : Loc) :
    #(univ.filter fun s => l ∈ cnotSources emb₁ emb₂ s) ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  simp only [mem_filter, mem_univ, true_and, cnotSources, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with h | h
  · exact emb₁.injective h
  · exact absurd h (disj a b)
  · exact absurd h.symm (disj b a)
  · exact emb₂.injective h

theorem mem_cnotSources_of_mem_combine {S : Type*} [Fintype S] [DecidableEq S] (emb₁ emb₂ : S ↪ Loc)
    (B : Finset S) (ω : Ω) {s : S}
    (hs : s ∈ (pullback emb₁ path ω ∩ B) ∆ pullback emb₂ path ω) :
    ∃ l ∈ cnotSources emb₁ emb₂ s, l ∈ path ω := by
  rcases mem_symmDiff.mp hs with ⟨h1, -⟩ | ⟨h2, -⟩
  · exact ⟨emb₁ s, mem_insert_self _ _, (mem_filter.mp (mem_inter.mp h1).1).2⟩
  · exact ⟨emb₂ s, mem_insert_of_mem (mem_singleton_self _), (mem_filter.mp h2).2⟩

/-- **Toric transversal CNOT, path witness** (DKLP §6.3 with §5.2–5.3). Two copies of the
spacetime lattice of `T` noisy rounds of the distance-`L` toric code, embedded at disjoint
locations; a transversal CNOT acts at the links of `B` (the links before the gate). Block 2 is
decoded by minimum weight (uniform cost `h ≥ 1`) from the combined pattern
`E_{1,before} + E_{2,before} + E_{2,after} = (F₁ ∩ B) ∆ F₂`. Its logical failure is witnessed
under uniform rate `p` with weight `walkBound (3 T L²) 5 L (2 p)`: the memory bound at the doubled
rate `2 p` (DKLP's `2p(1 - p)`). -/
theorem witnessed_toricCNOT {L T : ℕ} (hL : 2 ≤ L) (cut : Toric.Site L) {h : ℕ} (hh : 1 ≤ h)
    (emb₁ emb₂ : Location L T ↪ Loc) (disj : ∀ s s', emb₁ s ≠ emb₂ s')
    (B : Finset (Location L T)) {p : ℝ} (hp : 0 ≤ p)
    (hr : ((5 : ℕ) : ℝ) * (2 * Real.sqrt (2 * p)) < 1) :
    Witnessed path (fun _ => p) (univ.biUnion (cnotSources emb₁ emb₂))
      (fun ω => logicalFailure cut h h
        ((pullback emb₁ path ω ∩ B) ∆ pullback emb₂ path ω) = true)
      (walkBound (3 * T * L ^ 2 : ℕ) 5 L (2 * p)) := by
  have hp1 := le_one_of_rate_two hp hr
  have hE : ∀ ω, logicalFailure cut h h
      ((pullback emb₁ path ω ∩ B) ∆ pullback emb₂ path ω) = true →
      ∃ C, IsWalkSet linkEnds C ∧ L ≤ C.card ∧
        C.card ≤ 2 * (C ∩ ((pullback emb₁ path ω ∩ B) ∆ pullback emb₂ path ω)).card := by
    intro ω bad
    obtain ⟨C, cyc, _, _, long, heavy⟩ := exists_polygon_of_logicalFailure hL cut h h bad
    rw [setCost_same, setCost_same, mul_left_comm] at heavy
    exact ⟨C, isWalkSet_of_isSimpleCycle cyc, long.trans (setCost_one_zero_le_card C),
      Nat.le_of_mul_le_mul_left heavy (by omega)⟩
  have w := Witnessed.ofWalkSetsSources (path := path) linkEnds (linkEnds_ne hL) (D := 5)
    (by norm_num) (fun x => degreeIn_le_six hL x) (cnotSources emb₁ emb₂) (k := 2) (m := 1)
    le_rfl (fun s => (card_insert_le _ _).trans (by rw [card_singleton]))
    (card_filter_cnotSources_le emb₁ emb₂ disj) hp hp1 (by rw [rate_two_eq]; exact hr)
    (ℓ := L) (by omega) (fun ω => (pullback emb₁ path ω ∩ B) ∆ pullback emb₂ path ω)
    (fun ω _ hs => mem_cnotSources_of_mem_combine emb₁ emb₂ B ω hs) hE
  rwa [card_location, rate_two_eq] at w

/-- **A toric transversal-CNOT gadget of distance `d`** (DKLP §6.3). The event `E` in the region
`R` implies the logical failure of minimum-weight decoding (uniform cost `h ≥ 1`) of block 2 from
the combined pattern `(F₁ ∩ B) ∆ F₂`, for two copies of the spacetime lattice of at most `d`
noisy rounds of the distance-`d` toric code embedded at disjoint locations of `R`. The decoding of
block 1 alone is a memory gadget (`IsToricMemory`). Structural data only. -/
def IsToricCNOT (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  2 ≤ d ∧ ∃ (T : ℕ) (_ : T ≤ d) (cut : Toric.Site d) (h : ℕ) (_ : 1 ≤ h)
    (emb₁ emb₂ : Location d T ↪ Loc) (B : Finset (Location d T)),
    univ.map emb₁ ⊆ R ∧ univ.map emb₂ ⊆ R ∧ (∀ s s', emb₁ s ≠ emb₂ s') ∧
      ∀ ω, E ω → logicalFailure cut h h ((pullback emb₁ path ω ∩ B) ∆ pullback emb₂ path ω)
        = true

/-- A toric transversal-CNOT gadget of distance `d` is witnessed with the uniform bound, for
`Δ ≥ 3` and `c ≥ 9`. -/
theorem IsToricCNOT.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsToricCNOT path R E d) (hΔ : 3 ≤ Δ) (hc : 9 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  obtain ⟨hd, T, hT, cut, h, hh, emb₁, emb₂, B, hR₁, hR₂, disj, hE⟩ := hm
  refine (witnessed_toricCNOT hd cut hh emb₁ emb₂ disj B hp (rate_five_two_lt hΔ hr)).mono
    (fun l hl => ?_) hE ?_
  · obtain ⟨s, -, hs⟩ := mem_biUnion.mp hl
    rcases mem_insert.mp hs with rfl | hs
    · exact hR₁ (mem_map_of_mem _ (mem_univ s))
    · rw [mem_singleton.mp hs]
      exact hR₂ (mem_map_of_mem _ (mem_univ s))
  · refine walkBound_le_uniformBound_of_sqrt (by linarith) (by norm_num) (by omega) (by omega)
      (five_sqrt_two_mul_le hΔ p) (two_mul_card_sqrt_le (by positivity) ?_ hc p) hr
    have : (T : ℝ) ≤ d := by exact_mod_cast hT
    push_cast
    calc 3 * (T : ℝ) * (d : ℝ) ^ 2 ≤ 3 * (d : ℝ) * (d : ℝ) ^ 2 := by gcongr
      _ = 3 * (d : ℝ) ^ 3 := by ring

end CNOT

/-! ### Gadgets given by a decoding graph with boundaries -/

section Decoding

variable {Loc Ω : Type*} [DecidableEq Loc]

/-- **A gadget given by a decoding graph with boundaries** (DKLP §3.2, §5.2–5.3, §6.1–6.3; a
lattice-surgery merge or split, whose initialized or measured seam is a time-like boundary; a
patch rotation; a planar memory or transversal CNOT). The data: a decoding graph `ends` on the
labels `Lab` (at most `3 d³` of them) with boundary vertices `bd` and degree at most `6`; an
additive logical observable `obs` vanishing on every relatively closed set of fewer than `d`
labels (the distance); a decoder `dec` returning a correction with the same syndrome and the
fewest labels; for each label at most two source locations in `R`, each a source of at most one
label; the flipped labels `loc ω`, each with a faulty source; and the failure event `E`, which
forces a logical error of the decoder. Structural data only, with no probabilistic content. -/
structure DecodingGadget (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) where
  /-- The labels (fault locations) of the decoding graph. -/
  Lab : Type
  /-- The vertices (detectors and boundary vertices) of the decoding graph. -/
  Vtx : Type
  [instFintypeLab : Fintype Lab]
  [instDecEqLab : DecidableEq Lab]
  [instFintypeVtx : Fintype Vtx]
  [instDecEqVtx : DecidableEq Vtx]
  /-- The two ends of each label. -/
  ends : Lab → Vtx × Vtx
  ends_ne : ∀ i, (ends i).1 ≠ (ends i).2
  degree_le : ∀ x, degreeIn ends univ x ≤ 6
  card_le : Fintype.card Lab ≤ 3 * d ^ 3
  one_le : 1 ≤ d
  /-- The boundary vertices (no check). -/
  bd : Vtx → Prop
  /-- The logical observable of a residual. -/
  obs : Finset Lab → F2
  obs_union : ∀ A B, Disjoint A B → obs (A ∪ B) = obs A + obs B
  distance : ∀ C, IsRelClosed ends bd C → obs C ≠ 0 → d ≤ C.card
  /-- The decoder. -/
  dec : Finset Lab → Finset Lab
  dec_syndrome : ∀ F, IsRelClosed ends bd (F ∆ dec F)
  dec_min : ∀ F G, IsRelClosed ends bd (F ∆ G) → (dec F).card ≤ G.card
  /-- The physical locations whose faults flip each label. -/
  src : Lab → Finset Loc
  src_card : ∀ s, (src s).card ≤ 2
  src_mult : ∀ l, #(univ.filter fun s => l ∈ src s) ≤ 1
  src_sub : ∀ s, src s ⊆ R
  /-- The flipped labels of a run. -/
  loc : Ω → Finset Lab
  loc_faulty : ∀ ω, ∀ s ∈ loc ω, ∃ l ∈ src s, l ∈ path ω
  fails : ∀ ω, E ω → obs (loc ω ∆ dec (loc ω)) ≠ 0

attribute [instance] DecodingGadget.instFintypeLab DecodingGadget.instDecEqLab
  DecodingGadget.instFintypeVtx DecodingGadget.instDecEqVtx

variable {path : Ω → Finset Loc}

/-- **A decoding-graph gadget of distance `d` is witnessed with the uniform bound** (DKLP
§5.2–5.3 with the relative chains of §3.2 and §6.1), for `Δ ≥ 3` and `c ≥ 9`. -/
theorem DecodingGadget.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (G : DecodingGadget path R E d) (hΔ : 3 ≤ Δ) (hc : 9 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  classical
  have hr5 := rate_five_two_lt hΔ hr
  have hE : ∀ ω, E ω → ∃ C, IsWalkSet G.ends C ∧ d ≤ C.card ∧
      C.card ≤ 2 * (C ∩ G.loc ω).card := by
    intro ω bad
    obtain ⟨C, sub, closed, walk, hC⟩ := exists_relPolygon_of_additive G.ends G.bd G.obs
      G.obs_union _ (fun i _ => G.ends_ne i) (G.dec_syndrome (G.loc ω)) (G.fails ω bad)
    have half := half_weight_of_minCost G.ends G.bd (fun _ => 1) (G.dec_syndrome (G.loc ω))
      (fun H hH => by rw [labelCost_one, labelCost_one]; exact G.dec_min _ H hH) sub closed
    rw [labelCost_one, labelCost_one] at half
    exact ⟨C, walk, G.distance C closed hC, half⟩
  have w := Witnessed.ofWalkSetsSources (path := path) G.ends G.ends_ne (D := 5)
    (by norm_num) G.degree_le G.src (k := 2) (m := 1) le_rfl G.src_card G.src_mult hp
    (le_one_of_rate_two hp hr5) (by rw [rate_two_eq]; exact hr5) G.one_le G.loc G.loc_faulty hE
  rw [rate_two_eq] at w
  refine w.mono (fun l hl => ?_) (fun _ h => h) ?_
  · obtain ⟨s, -, hs⟩ := mem_biUnion.mp hl
    exact G.src_sub s hs
  · refine walkBound_le_uniformBound_of_sqrt (by linarith) (by norm_num) (by omega) G.one_le
      (five_sqrt_two_mul_le hΔ p) (two_mul_card_sqrt_le (by positivity) ?_ hc p) hr
    exact_mod_cast G.card_le

end Decoding

/-! ### Basic and composite gadgets -/

section Composite

variable {Loc Ω : Type*} [DecidableEq Loc] {path : Ω → Finset Loc}

open LatticeSurgery.Seam.Time.Detector in
/-- **The `Z̄ Z̄` merge gadget of distance `d`** of the library (`mergeZZFails`, Gottesman
§17.3.3): two distance-`d` patches merged over `d` noisy rounds, embedded in `R`. -/
def IsMergeZZ (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  1 ≤ d ∧ ∃ (alg : Selection) (emb : Slot (d - 1) (d - 1) ↪ Loc)
    (loc : Ω → Finset (Slot (d - 1) (d - 1))),
    univ.map emb ⊆ R ∧ (∀ ω, (loc ω).map emb ⊆ path ω) ∧ ∀ ω, E ω → mergeZZFails alg loc ω

omit [DecidableEq Loc] in
theorem IsMergeZZ.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsMergeZZ path R E d) (hΔ : 10 ≤ Δ) (hc : 12 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  obtain ⟨hd, alg, emb, loc, hR, hloc, hE⟩ := hm
  exact (witnessed_mergeZZ_uniform alg hd emb hΔ hc hp hr loc hloc).mono hR hE le_rfl

/-- **A basic gadget of distance `d`**: a toric or planar memory, a toric transversal CNOT, a
gadget given by a decoding graph with boundaries, or the library's `Z̄ Z̄` merge. -/
def IsBasicGadget (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  IsToricMemory path R E d ∨ IsPlanarMemory path R E d ∨ IsToricCNOT path R E d ∨
    Nonempty (DecodingGadget path R E d) ∨ IsMergeZZ path R E d

theorem IsBasicGadget.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsBasicGadget path R E d) (hd : 1 ≤ d) (hΔ : 10 ≤ Δ) (hc : 12 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  rcases hm with h | h | h | h | h
  · exact h.witnessed (by omega) (by linarith) hp hr
  · exact h.witnessed hd (by omega) (by linarith) hp hr
  · exact h.witnessed (by omega) (by linarith) hp hr
  · exact h.some.witnessed (by omega) (by linarith) hp hr
  · exact h.witnessed hΔ hc hp hr

/-- **A composite gadget**: the union of at most `n` basic gadgets of distance `d` in `R` (a
lattice-surgery CNOT: merges, splits and idle rounds; a patch rotation, Gottesman Fig. 17.24). -/
def IsGadgetComposite (n : ℕ) (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop)
    (d : ℕ) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ n) (Rs : Fin k → Finset Loc) (Es : Fin k → Ω → Prop),
    (∀ i, IsBasicGadget path (Rs i) (Es i) d) ∧ univ.biUnion Rs ⊆ R ∧
      ∀ ω, E ω → ∃ i, Es i ω

theorem uniformBound_mul (a c : ℝ) (Δ : ℕ) (p : ℝ) (d : ℕ) :
    uniformBound (a * c) Δ p d = a * uniformBound c Δ p d := by
  unfold uniformBound
  ring

theorem uniformBound_nonneg {c : ℝ} (hc : 0 ≤ c) {Δ : ℕ} {p : ℝ} (d : ℕ)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) : 0 ≤ uniformBound c Δ p d := by
  unfold uniformBound
  refine div_nonneg (mul_nonneg (div_nonneg (mul_nonneg hc (by positivity)) (by positivity))
    (pow_nonneg (by positivity) _)) (by linarith)

theorem IsGadgetComposite.witnessed {n : ℕ} {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ}
    {c p : ℝ} (hm : IsGadgetComposite n path R E d) (hd : 1 ≤ d) (hΔ : 10 ≤ Δ) (hc : 12 ≤ c)
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound (n * c) Δ p d) := by
  obtain ⟨k, hk, Rs, Es, hb, hR, hE⟩ := hm
  have w := Witnessed.composite (fun _ => hp) fun i => (hb i).witnessed hd hΔ hc hp hr
  refine w.mono hR hE ?_
  rw [uniformBound_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
    (uniformBound_nonneg (by linarith) d hr)

end Composite

/-! ### The threshold theorem -/

open scoped Classical in
/-- **Threshold theorem for surface-code computations with every gadget discharged by its
structure** (Gottesman §17.3.5 with DKLP §5.2–5.3 and §6.3). For `Δ ≥ 10`, `c ≥ 12`, `n ≥ 0`,
`2 e Δ √p < 1` and injected magic states of weight `ε₀` with `4 A ε₀² < 1` (`A = 14865`), there
are constants `a, b` such that for every `N ≥ 1` and `0 < ε ≤ 1` there are a distance
`d ≤ a log (N / ε) + b` and a number of distillation levels `r` with
`3^r ≤ a log (N / ε) + b`, such that every computation with at most `cG N` Clifford gadgets and at
most `N` level-`r` magic slots fails with probability at most `ε`, provided each gadget is a
union of at most `n` basic gadgets of distance `d` (`IsGadgetComposite`: memories, transversal
CNOTs, decoding-graph gadgets such as merges, splits and rotations; structural data only) **or**
is witnessed with weight `uniformBound (n c) Δ p d`. The remaining hypotheses are the factory
slots (`IsFactorySlot`) and the soundness field of the computation. -/
theorem surface_threshold_gadgets {Δ n : ℕ} (hΔ : 10 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 12 ≤ c)
    (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (path : Ω → Finset Loc)
          (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ P : Computation Loc Ω, (P.G : ℝ) ≤ cG * N → P.nT ≤ N →
          (∀ g, IsGadgetComposite n path (P.region g) (P.fails g) d ∨
            Witnessed path (fun _ => p) (P.region g) (P.fails g) (uniformBound (n * c) Δ p d)) →
          (∀ j, IsFactorySlot path (fun _ => p) QRM15 3 ε₀ (cR * uniformBound (n * c) Δ p d) r
            (P.slotRegion j) (P.slot j)) →
          ∑ ω with P.wrong ω, μ ω ≤ ε := by
  obtain ⟨a, b, H⟩ := surface_threshold (by omega : 1 ≤ Δ)
    (by positivity : (0 : ℝ) ≤ n * c) hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hdl, hrl, hfail⟩ := H N ε hN hε hε1
  refine ⟨d, r, hd, hdl, hrl, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise P hG hT hgad hslot
  refine hfail path μ hμ noise P hG hT (fun g => ?_) hslot
  rcases hgad g with hm | hw
  · exact hm.witnessed hd hΔ hc hp.le hr
  · exact hw

end SurfaceComputation
