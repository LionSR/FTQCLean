/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FaultClusters.ClusterGrowth
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.ChannelMemory

/-!
# General noise channels with the exponent of stochastic noise

`ChannelMemory.lean` has a translation-invariant memory for the toric code with arbitrary, for
example coherent, noise channels at all locations of the syndrome extraction. Its proof uses boxes
of a fixed grid and has the exponent `1/140`. Here clusters replace the boxes. The exponent is
`1/7`, as for local stochastic noise with the same machine (`circuit_invariant_memory`), and
`L ≥ 5000` is enough.

* `clusterGap`: clusters are far from each other if their distance is larger than `4096 s ^ 7`,
  where `s` is the smaller of their numbers of faults.
* `exists_cluster_of_rest`: **a point that remains after `j` levels has `2 ^ j` faults of a single
  cluster near it.** It has another remaining point at a distance between `64 · 128 ^ j` and
  `4032 · 128 ^ j`. The faults of the two points are different, and they are too close to belong to
  two clusters.
* `restores_of_small_clusters`: so the machine restores the state if every cluster has fewer than
  `2 ^ (m + 1)` faults.
* `cluster_channel_memory`: **the memory.** Signed weights are summed over the clusters with
  `ClusterBound.expands_cluster`.

## Comparison

Local decoders for the toric code with noise in the circuit: S. Balasubramanian, M. Davydova and
E. Lake, arXiv:2412.19803, and arXiv:2609.11457, for local stochastic noise. Both say, without a
proof, that coherent noise can be treated in a similar way (after Definition A.11 and before
Definition 2.2). General channels at all locations of the circuit are treated in Theorem 1 of
Y. Zhao, Z. Han and Z.-W. Liu, arXiv:2612.22323, for codes with linear confinement, which the toric
code does not have.

## Limits

They are those of `ChannelMemory.lean`: independent channels without a common environment, an input
without errors, a perfect last syndrome measurement, a decoder without faults, and the size of a
channel is measured in amplitudes. `ReferenceMemory.lean` has inputs with a reference system.
-/

open Finset Peeling UnionFind Matrix QAuth IndependentNoise SignedNoise LocationChannels
  ClusterBound ClusterCount
open scoped ComplexOrder

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Slot memoryOperator)

variable {L T : ℕ}

/-! ### The distance of points -/

/-- The distance of two points on the ring. -/
def ringDist (a b : ZMod L) : ℕ := (b - a).valMinAbs.natAbs

theorem ringDist_comm (a b : ZMod L) : ringDist a b = ringDist b a := by
  rw [ringDist, ringDist, ← ZMod.natAbs_valMinAbs_neg, neg_sub]

theorem ringDist_le [NeZero L] {ρ : ℕ} {a b : ZMod L}
    (h : ∃ k : ℤ, |k| ≤ ρ ∧ b = a + (k : ZMod L)) :
    ringDist a b ≤ ρ := by
  obtain ⟨k, hk, rfl⟩ := h
  have h1 : ringDist a (a + (k : ZMod L)) ≤ k.natAbs := by
    rw [ringDist, add_sub_cancel_left]
    refine ZMod.natAbs_min_of_le_div_two L _ _ ?_ (ZMod.natAbs_valMinAbs_le _)
    rw [ZMod.coe_valMinAbs]
  rw [Int.abs_eq_natAbs] at hk
  omega

/-- The distance of two points in space-time. -/
def ptDist (u v : Pt₂ L) : ℕ :=
  max (max (u.1 - v.1) (v.1 - u.1)) (max (ringDist u.2.1 v.2.1) (ringDist u.2.2 v.2.2))

theorem ptDist_comm (u v : Pt₂ L) : ptDist u v = ptDist v u := by
  unfold ptDist
  rw [ringDist_comm u.2.1, ringDist_comm u.2.2, max_comm (u.1 - v.1)]

theorem ptDist_le [NeZero L] {ρ : ℕ} {u v : Pt₂ L} (h : Nr₂ ρ u v) : ptDist u v ≤ ρ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := ringDist_le h3
  have := ringDist_le h4
  unfold ptDist
  omega

/-! ### Clusters of faults -/

/-- The distance of clusters with `s` faults. -/
def clusterGap (s : ℕ) : ℕ := 4096 * s ^ 7

theorem clusterGap_mono : Monotone clusterGap := fun _ _ h =>
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 7)

theorem clusterGap_add_one_le (s : ℕ) : (clusterGap s : ℝ) + 1 ≤ Real.exp ((14 : ℕ) * √s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [clusterGap]
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : √(s : ℝ) ≤ Real.exp (√(s : ℝ) - 1) := by
    linarith [Real.add_one_le_exp (√(s : ℝ) - 1)]
  have h2 : (s : ℝ) ^ 7 = √(s : ℝ) ^ 14 := by
    rw [show 14 = 2 * 7 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  have h3 : (4097 : ℝ) ≤ Real.exp 14 := by
    have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4097 : ℝ) ≤ 2 ^ 14 := by norm_num
      _ ≤ Real.exp 1 ^ 14 := by gcongr
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  calc (clusterGap s : ℝ) + 1 ≤ 4097 * (s : ℝ) ^ 7 := by
        have := one_le_pow₀ hs1 (n := 7)
        unfold clusterGap; push_cast; linarith
    _ ≤ Real.exp 14 * Real.exp (√(s : ℝ) - 1) ^ 14 := by rw [h2]; gcongr
    _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring

/-- **A point that remains after `j` levels has `2 ^ j` faults of one cluster near it.** -/
theorem exists_cluster_of_rest [NeZero L] {Loc : Type*} {E : Finset (Pt₂ L)} {Φ : Finset Loc}
    {pos : Loc → Pt₂ L} (hE : ∀ p ∈ E, ∃ l ∈ Φ, Nr₂ 32 p (pos l)) {D : Finset (Finset Loc)}
    (hD : IsDecomp (farRel (fun l l' => ptDist (pos l) (pos l')) clusterGap) Φ D) (j : ℕ) :
    ∀ u ∈ rest E j, ∃ S ∈ D, ∃ A ⊆ S, 2 ^ j ≤ #A ∧ ∀ l ∈ A, Nr₂ (32 * 128 ^ j) u (pos l) := by
  classical
  induction j with
  | zero =>
    intro u hu
    obtain ⟨l, hl, h⟩ := hE u hu
    obtain ⟨S, hS, hlS⟩ := (hD.mem_iff l).1 hl
    refine ⟨S, hS, {l}, singleton_subset_iff.2 hlS, by simp, fun l' hl' => ?_⟩
    rw [mem_singleton.1 hl']
    simpa using h
  | succ j ih =>
    intro u hu
    obtain ⟨hu, v, hv, h1, h2⟩ := mem_rest_succ.1 hu
    obtain ⟨S, hS, A, hAS, hA, hAu⟩ := ih u hu
    obtain ⟨S', hS', A', hAS', hA', hAv⟩ := ih v hv
    have hone : 1 ≤ 128 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have hpos : 0 < 2 ^ j := by positivity
    -- the two clusters are the same
    have hSS : S = S' := by
      by_contra hne
      obtain ⟨l, hl⟩ := card_pos.1 (hpos.trans_le hA)
      obtain ⟨l', hl'⟩ := card_pos.1 (hpos.trans_le hA')
      have h3 : clusterGap (min #S #S') < ptDist (pos l) (pos l') :=
        hD.far S hS S' hS' hne l (hAS hl) l' (hAS' hl')
      have h4 := ptDist_le (((hAu l hl).symm.trans h1).trans (hAv l' hl'))
      have h5 : clusterGap (2 ^ j) ≤ clusterGap (min #S #S') := clusterGap_mono
        (le_min (hA.trans (card_le_card hAS)) (hA'.trans (card_le_card hAS')))
      have h6 : clusterGap (2 ^ j) = 4096 * 128 ^ j := by
        rw [clusterGap, ← pow_mul, mul_comm j, pow_mul]; norm_num
      omega
    subst hSS
    -- the faults are different
    have hdisj : Disjoint A A' := Finset.disjoint_left.2 fun l hl hl' =>
      h2 (((hAu l hl).trans (hAv l hl').symm).mono (by omega))
    have hp : 128 ^ (j + 1) = 128 * 128 ^ j := by rw [pow_succ, mul_comm]
    refine ⟨S, hS, A ∪ A', union_subset hAS hAS', ?_, fun l hl => ?_⟩
    · rw [card_union_of_disjoint hdisj, pow_succ]; omega
    · rcases mem_union.1 hl with hl | hl
      · exact (hAu l hl).mono (by omega)
      · exact (h1.trans (hAv l hl)).mono (by omega)

variable [NeZero L]

/-- **The frame circuit does not fail** if all clusters are small. -/
theorem not_circuitFails_of_small_clusters {Loc' : Type*} {Φ : Finset Loc'} {pos : Loc' → Pt₂ L}
    {m : ℕ} (hL : 5000 * 128 ^ m ≤ L) {D : Finset (Finset Loc')}
    (hD : IsDecomp (farRel (fun l l' => ptDist (pos l) (pos l')) clusterGap) Φ D)
    (hsmall : ∀ S ∈ D, #S < 2 ^ (m + 1)) {hs : List (List (Toric.Extraction.Fault L))}
    {Φ' : Finset (Fin T × Slot L)} (hat : At Φ' hs)
    (hnear : ∀ l ∈ Φ', ∃ l' ∈ Φ, Nr₂ 1 (placeOf l) (pos l')) :
    ¬ CircuitFails (planeSweeper m) (2000 * 128 ^ m + 30) T (errorsOf hs) := by
  classical
  rw [circuitFails_iff]
  set Ψ : Finset (Fault 2 L T) := univ.filter fun f => phen (errorsOf hs) T f = 1 with hΨ
  have e : F2.indicator Ψ = phen (errorsOf hs) T := by
    funext f
    unfold F2.indicator
    rcases F2.eq_zero_or_eq_one (phen (errorsOf hs) T f) with h0 | h0
    · rw [ite_eq_right (by simp [hΨ, h0]), h0]
    · rw [ite_eq_left (by simp [hΨ, h0]), h0]
  have hE : ∀ p ∈ Ψ.image point₂, ∃ l ∈ Φ, Nr₂ 32 p (pos l) := by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hp
    obtain ⟨l, hl, hfl⟩ := cause (compat_errorsOf hat) (mem_filter.1 hf).2
    obtain ⟨l₀, hl₀, rfl⟩ := mem_image.1 hl
    obtain ⟨l', hl', h2⟩ := hnear l₀ hl₀
    have h1 := near_of_touch hfl
    rw [site_locOf, round_locOf] at h1
    exact ⟨l', hl', (h1.trans h2).mono (by norm_num)⟩
  have hrest : rest (Ψ.image point₂) (m + 1) = ∅ := eq_empty_of_forall_notMem fun u hu => by
    obtain ⟨S, hS, A, hAS, hA, -⟩ := exists_cluster_of_rest hE hD (m + 1) u hu
    exact absurd (hsmall S hS) (not_lt.2 (hA.trans (card_le_card hAS)))
  rw [← e]
  refine planeSweeper_corrects hL (hierarchy_rest hrest) (fun q hq => on_faults₂ hq) fun q hq => ?_
  obtain ⟨f, -, rfl⟩ := mem_image.1 (show q ∈ Ψ.image point₂ from hq)
  exact point_le₂ f

/-- The distance of two locations. -/
def locDist (l l' : Fin T × Slot L) : ℕ := ptDist (placeOf l) (placeOf l')

/-- **The physical memory restores every encoded state** if all clusters are small. -/
theorem restores_of_small_clusters (h2 : 2 ≤ L) {m : ℕ} (hL : 5000 * 128 ^ m ≤ L)
    {Φ : Finset (Fin T × Slot L)} {D : Finset (Finset (Fin T × Slot L))}
    (hD : IsDecomp (farRel locDist clusterGap) Φ D) (hsmall : ∀ S ∈ D, #S < 2 ^ (m + 1)) :
    ¬ PhysicalFails h2 (planeSweeper m) (2000 * 128 ^ m + 30) Φ := by
  classical
  rintro ⟨hs, hat, hf⟩
  refine hf (restores_of_not_fails h2 hat.length_eq
    (not_circuitFails_of_small_clusters hL hD hsmall hat fun l hl => ⟨l, hl, nr₂_refl _ _⟩)
    (not_circuitFails_of_small_clusters hL hD hsmall hat.dual fun l hl => ?_))
  obtain ⟨l', hl', rfl⟩ := mem_image.1 hl
  exact ⟨l', hl', near_dual l'⟩

/-! ### Counting -/

omit [NeZero L] in
theorem card_ringDist_le (a : ZMod L) (r : ℕ) (B : Finset (ZMod L))
    (hB : ∀ b ∈ B, ringDist a b ≤ r) :
    ∀ b ∈ B, (b - a).valMinAbs ∈ Icc (-(r : ℤ)) r := by
  intro b hb
  have := hB b hb
  unfold ringDist at this
  rw [mem_Icc]
  omega

/-- The number of locations near a location. -/
theorem card_locDist_le (l : Fin T × Slot L) (r : ℕ) :
    #{l' | locDist l l' ≤ r} ≤ 256 * (r + 1) ^ 3 := by
  classical
  set Q : Finset (ℤ × ℤ × ℤ × Op × Bool) :=
    Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r ×ˢ univ with hQ
  have h1 : #{l' | locDist l l' ≤ r} ≤ #Q := by
    refine card_le_card_of_injOn (fun l' => (((placeOf l').1 : ℤ) - (placeOf l).1,
      ((placeOf l').2.1 - (placeOf l).2.1).valMinAbs,
      ((placeOf l').2.2 - (placeOf l).2.2).valMinAbs, (locOf l').2.2, isFinal l'.2)) ?_ ?_
    · intro l' hl'
      have h2 : locDist l l' ≤ r := (mem_filter.1 hl').2
      unfold locDist ptDist ringDist at h2
      rw [mem_coe, hQ, mem_product, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc]
      dsimp only
      exact ⟨by omega, by omega, by omega, mem_univ _⟩
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h3, h4, h5, h6, h7⟩ := h
      have e3 : (placeOf a).1 = (placeOf b).1 := by omega
      have e4 := sub_left_injective (ZMod.injective_valMinAbs h4)
      have e5 := sub_left_injective (ZMod.injective_valMinAbs h5)
      refine locOf_injective (Prod.ext (Prod.ext ?_ (Prod.ext ?_ h6)) h7)
      · change (locOf a).1 = (locOf b).1
        rw [round_locOf, round_locOf]
        exact Fin.ext e3
      · change (locOf a).2.1 = (locOf b).2.1
        rw [site_locOf, site_locOf]
        funext i
        fin_cases i
        · exact e4
        · exact e5
  refine h1.trans ?_
  have h8 : #Q = (2 * r + 1) * ((2 * r + 1) * ((2 * r + 1) * 32)) := by
    rw [hQ, card_product, card_product, card_product, Int.card_Icc, card_univ, Fintype.card_prod,
      card_op, Fintype.card_bool]
    congr <;> omega
  rw [h8]
  calc _ = 32 * (2 * r + 1) ^ 3 := by ring
    _ ≤ 32 * (2 * (r + 1)) ^ 3 := by gcongr; omega
    _ = _ := by ring

/-- The number of all locations. -/
theorem card_loc_le : Fintype.card (Fin T × Slot L) ≤ 32 * (T * L ^ 2) := by
  have h1 := Fintype.card_le_of_injective _ (locOf_injective (L := L) (T := T))
  refine h1.trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_op, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

/-! ### The memory -/

/-- The threshold for the size of the channels. -/
noncomputable def clusterThreshold : ℝ := Real.exp (-281) / 2048

theorem clusterThreshold_pos : 0 < clusterThreshold := by unfold clusterThreshold; positivity

theorem exp_neg_le_clusterThreshold : Real.exp (-289) ≤ clusterThreshold := by
  have h : (2048 : ℝ) ≤ Real.exp 8 := by
    calc (2048 : ℝ) ≤ (17 / 16) ^ 128 := by norm_num
      _ ≤ Real.exp (1 / 16) ^ 128 := by
          gcongr
          linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  unfold clusterThreshold
  rw [le_div_iff₀ (by norm_num)]
  calc Real.exp (-289) * 2048 ≤ Real.exp (-289) * Real.exp 8 := by gcongr
    _ = _ := by rw [← Real.exp_add]; norm_num

/-- **The failure of the memory with signed weights**: outside an event with an expansion of small
weight the memory restores every encoded state for all Pauli errors at the faulty locations. -/
theorem exists_expands_fails (h2 : 2 ≤ L) {m : ℕ} (hL : 5000 * 128 ^ m ≤ L) (T : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hpp : p ≤ clusterThreshold) : ∃ (Bad : Finset (Fin T × Slot L) → Prop) (ε : ℝ),
      Expands p Set.univ (fun Φ => ind (Bad Φ)) ε ∧
      ε ≤ Real.exp (32 * (T * (L : ℝ) ^ 2) * (p / clusterThreshold) ^ 2 ^ (m + 1)) - 1 ∧
      ∀ Φ, ¬ Bad Φ → ¬ PhysicalFails h2 (planeSweeper m) (2000 * 128 ^ m + 30) Φ := by
  classical
  have ht := clusterThreshold_pos
  have hsymm : ∀ l l' : Fin T × Slot L, locDist l l' = locDist l' l := fun l l' =>
    ptDist_comm (placeOf l) (placeOf l')
  have hfar := isFar_farRel (g := clusterGap) hsymm clusterGap_mono
  have hg := ClusterGrowth.growth_of_ball_of_le hsymm (card_locDist_le (L := L) (T := T))
    clusterGap_mono clusterGap_add_one_le
  have hthr : ∀ e : ℝ, e ≤ 281 →
      4 * (2 * ((256 : ℕ) : ℝ)) * (clusterThreshold * Real.exp e) ≤ 1 := by
    intro e he
    calc _ ≤ 4 * (2 * ((256 : ℕ) : ℝ)) * (clusterThreshold * Real.exp 281) := by gcongr
      _ = Real.exp (-281) * Real.exp 281 := by unfold clusterThreshold; push_cast; ring
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hsm : SmallNear (farRel (locDist (L := L) (T := T)) clusterGap) p 1 := by
    refine smallNear hg hp0 (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpp
      (Real.exp_nonneg _)) (by positivity)) (hthr _ ?_))
    push_cast; norm_num
  have hsum := sum_large_le hg (by norm_num) hp0 ht hpp
    (hthr _ (by push_cast; norm_num)) (2 ^ (m + 1))
  have hexp := expands_cluster hfar hp0 hsm univ
    (univ.filter fun S : Finset (Fin T × Slot L) => 2 ^ (m + 1) ≤ #S)
  simp only [coe_univ, inter_univ] at hexp
  refine ⟨_, _, hexp, ?_, fun Φ hΦ => ?_⟩
  · have hcard : (Fintype.card (Fin T × Slot L) : ℝ) ≤ 32 * (T * (L : ℝ) ^ 2) := by
      exact_mod_cast card_loc_le (L := L) (T := T)
    have hq : 0 ≤ (p / clusterThreshold) ^ 2 ^ (m + 1) := by positivity
    gcongr
    exact hsum.trans (mul_le_mul_of_nonneg_right hcard hq)
  · obtain ⟨D, hD, hi⟩ := exists_decomp hfar Φ
    refine restores_of_small_clusters h2 hL hD fun S hS => ?_
    by_contra hbig
    exact hΦ ⟨S, mem_filter.2 ⟨mem_univ _, not_lt.1 hbig⟩, D, hD, hi, hS⟩

/-- **The memory with general channels**, at a fixed scale. -/
theorem traceDistance_channelState_le_cluster (h2 : 2 ≤ L) {m : ℕ} (hL : 5000 * 128 ^ m ≤ L)
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {a : Fin T × Slot L → J → Coef}
    (ha : ∀ l, IsChannelAt l.2 (a l)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ l, ∑ q, ‖gram (a l) (a l) q - idGram q‖ ≤ p) (hpp : p ≤ clusterThreshold)
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L h2).toStabCode.codeSpace)
    (h1 : star ψ ⬝ᵥ ψ = 1) :
    traceDistance (vecMulVec ψ (star ψ))
      (channelState (planeSweeper m) (2000 * 128 ^ m + 30) a ψ) ≤
        2 * (Real.exp (32 * (T * (L : ℝ) ^ 2) * (p / clusterThreshold) ^ 2 ^ (m + 1)) - 1) := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  set M := planeSweeper m
  set ℓ := 2000 * 128 ^ m + 30
  have hnorm : ∀ (S : Finset (Fin T × Slot L)) (y : Fin T × Slot L → Label),
      Normalized (pauliVector M ℓ ψ) fun l => if l ∈ S then pauliFamily j₀ (y l) else a l := by
    intro S y
    have : Nonempty J := ⟨j₀⟩
    refine normalized_pauliVector M ℓ h1 fun l => ?_
    by_cases hl : l ∈ S
    · rw [ite_eq_left hl]; exact isChannelAt_single j₀ _ _
    · rw [ite_eq_right hl]; exact ha l
  obtain ⟨Bad, ε, hexp, hε, hgood⟩ := exists_expands_fails h2 hL T hp0 hpp
  rw [channelState_eq]
  refine (traceDistance_le_of_expands j₀ h1 hnorm hp hexp fun Φ hΦ ω hω rs => ?_).trans (by gcongr)
  have h4 : Restores h2 M ℓ T (List.ofFn fun t => roundFaults fun s => ω (t, s)) := by
    by_contra hno
    exact hgood Φ hΦ ⟨_, at_roundFaults hω, hno⟩
  obtain ⟨c, hc, -⟩ := h4 ψ hψ (List.ofFn rs)
  exact ⟨c, hc⟩

/-- The trace distance of the decoded state is at most `1`. -/
theorem traceDistance_channelState_le_one {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {J : Type}
    [Fintype J] [DecidableEq J] [Nonempty J] {a : Fin T × Slot L → J → Coef}
    (ha : ∀ l, IsChannelAt l.2 (a l)) {ψ : (Toric.Edge L → F2) → ℂ} (h1 : star ψ ⬝ᵥ ψ = 1) :
    traceDistance (vecMulVec ψ (star ψ)) (channelState M ℓ a ψ) ≤ 1 := by
  rw [channelState_eq]
  have htr : (vecMulVec ψ (star ψ)).trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, h1]
  have htr' : (outState (pauliVector M ℓ ψ) a).trace = 1 := by
    have h5 := normalized_pauliVector M ℓ h1 ha
    unfold outState
    simp only [trace_sum, trace_vecMulVec]
    refine Eq.trans (sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_) h5
    rw [dotProduct_comm]
  have hpos : (outState (pauliVector M ℓ ψ) a).PosSemidef :=
    posSemidef_sum _ fun j _ => posSemidef_sum _ fun r _ => posSemidef_vecMulVec_self_star _
  refine (traceDistance_le_re_trace (posSemidef_vecMulVec_self_star ψ) hpos
    (htr.trans htr'.symm)).trans ?_
  rw [htr, Complex.one_re]

theorem exp_neg_le_threshold {A : ℝ} (hA : 578 ≤ A) : Real.exp (-A) ≤ clusterThreshold :=
  (Real.exp_le_exp.2 (by linarith)).trans exp_neg_le_clusterThreshold

omit [NeZero L] in
/-- The bound in terms of the size of the torus. -/
theorem channel_bound_le {m : ℕ} (h3 : L < 5000 * 128 ^ (m + 1)) {A : ℝ} (hA : 578 ≤ A) {x : ℝ}
    (hx1 : x ≤ 1) (hx : x ≤ 2 * (Real.exp (32 * (T * (L : ℝ) ^ 2) *
      (Real.exp (-A) / clusterThreshold) ^ 2 ^ (m + 1)) - 1)) :
    x ≤ 128 * (T * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 8))) := by
  have ht := clusterThreshold_pos
  -- the exponent
  have h6 : (L : ℝ) ^ ((1 : ℝ) / 7) ≤ 4 * 2 ^ (m + 1) := by
    have h8 : (L : ℝ) ≤ (4 * 2 ^ (m + 1)) ^ (7 : ℕ) := by
      have h9 : L ≤ (4 * 2 ^ (m + 1)) ^ 7 := by
        have e2 : (4 * 2 ^ (m + 1)) ^ 7 = 16384 * 128 ^ (m + 1) := by
          rw [mul_pow, ← pow_mul, mul_comm (m + 1), pow_mul]; norm_num
        rw [e2]
        exact h3.le.trans (Nat.mul_le_mul_right _ (by norm_num))
      exact_mod_cast h9
    calc (L : ℝ) ^ ((1 : ℝ) / 7) ≤ ((4 * 2 ^ (m + 1)) ^ (7 : ℕ)) ^ ((1 : ℝ) / 7) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h8 (by norm_num)
      _ = 4 * 2 ^ (m + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  have h7 : (Real.exp (-A) / clusterThreshold) ^ 2 ^ (m + 1) ≤
      Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 8)) := by
    have h8 : Real.exp (-A) / clusterThreshold ≤ Real.exp (-(A / 2)) := by
      rw [div_le_iff₀ ht]
      calc Real.exp (-A) ≤ Real.exp (-(A / 2)) * Real.exp (-289) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        _ ≤ _ := by gcongr; exact exp_neg_le_clusterThreshold
    calc _ ≤ Real.exp (-(A / 2)) ^ 2 ^ (m + 1) := by gcongr
      _ = Real.exp (-(2 ^ (m + 1) * (A / 2))) := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  set q := (Real.exp (-A) / clusterThreshold) ^ 2 ^ (m + 1) with hq
  have hq0 : 0 ≤ q := by positivity
  have hle : x ≤ 128 * (T * (L : ℝ) ^ 2 * q) := by
    set y := 32 * (T * (L : ℝ) ^ 2) * q with hy
    have hy0 : 0 ≤ y := by positivity
    have e : 128 * (T * (L : ℝ) ^ 2 * q) = 4 * y := by rw [hy]; ring
    rw [e]
    by_cases hbig : y ≤ 1 / 2
    · refine hx.trans ?_
      -- `exp y ≤ 1 / (1 - y) ≤ 1 + 2 y`
      have h9 := Real.add_one_le_exp (-y)
      have h10 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
      have h11 := Real.exp_pos y
      nlinarith
    · linarith
  refine hle.trans ?_
  gcongr

/-- **A translation-invariant memory for the toric code with general noise channels and the exponent
of stochastic noise.** For every `L ≥ 5000` there is one machine without positions and without a
clock, with at most `2 (log₂ L)²` bits for every site and latency at most `L`, such that for every
number `T` of rounds the following holds. After every location of the physical syndrome extraction
an arbitrary channel acts on the qubits of the location, which may be coherent. If in the basis of
the Pauli operators the matrix of every channel differs from that of the identity by at most
`exp(-A)`, `A ≥ 578`, in the sum of the absolute values of the entries, the state decoded by two
copies of the machine has trace distance at most `128 T L² exp(-A L^(1/7) / 8)` to the encoded pure
state `ψ`. This improves `general_channel_memory`, which has the exponent `1/140` and
`L ≥ 5000 · 128^20`. -/
theorem cluster_channel_memory (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 578 ≤ A → ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
        (a : Fin T × Slot L → J → Coef), (∀ l, IsChannelAt l.2 (a l)) →
        (∀ l, ∑ q, ‖gram (a l) (a l) q - idGram q‖ ≤ Real.exp (-A)) →
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
          traceDistance (vecMulVec ψ (star ψ)) (channelState M ℓ a ψ) ≤
            128 * (T * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 8))) := by
  set m := Nat.log 128 (L / 5000) with hm
  have hpos : L / 5000 ≠ 0 := by omega
  have h1 : 128 ^ m ≤ L / 5000 := Nat.pow_log_le_self _ hpos
  have h2 : 5000 * 128 ^ m ≤ L := by omega
  have h3 : L < 5000 * 128 ^ (m + 1) := by
    have : L / 5000 < 128 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    omega
  have hone : 1 ≤ 128 ^ m := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨PlaneState m, inferInstance, planeSweeper m, 2000 * 128 ^ m + 30, card_planeState_le h2,
    by omega, fun T A hA J _ _ _ a ha hp ψ hψ hψ1 => ?_⟩
  exact channel_bound_le h3 hA (traceDistance_channelState_le_one _ _ ha hψ1)
    (traceDistance_channelState_le_cluster _ h2 ha (Real.exp_nonneg _) hp (exp_neg_le_threshold hA)
      hψ hψ1)

end LocalDecoder.Sweep.Circuit
