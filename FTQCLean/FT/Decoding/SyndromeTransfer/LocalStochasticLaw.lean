/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.ClusterExpansion
import FTQCLean.Stabilizer.Expander.SmallSetFlip.LocalStochasticSet

/-!
# A local stochastic law for the correction under complex fault weights

Given a syndrome, fix a minimum-weight representative. For every prescribed set `R` of
qubits, keep *all* connected components of the faults and the representative that meet `R`.
This union is determined uniquely. Fixing its fault pattern and forbidding faults on its
external boundary leaves only a test on the representative. One can therefore sum all distant
faults **before** taking norms. The resulting bound has no block-length or distance dependence.

`Paths` allows a location to touch several qubits and a qubit to see several locations.
For probabilities expanded on the ket and bra sides, take one copy of each location for each
side. On a union of components, each side must be at least as heavy as the representative.
Thus the local cost of a prescribed correction of weight `k` is at least `2k`.
For logical failure, a component must have total cost at least the distance.

Compare Han et al., arXiv:2609.20537, Appendix C, and the runtime question in Zhao, Yuan
and Liu, arXiv:2612.37329, Section V. The two uses of the same calculation are a rooted estimate
for the observed correction and an inclusion-exclusion estimate for logical failure.
-/

open Finset SimpleGraph

namespace SyndromeTransfer

/-- A path has a set of faulty locations and a reported correction support. -/
structure Paths (Ω L V : Type*) where
  touch : V → Finset L
  faults : Ω → Finset L
  report : Ω → Finset V

/-- The auxiliary probability `p` counts cluster covers. The factor `z` pays for required
faults, and `t` pays for the cluster volume. `m` is the number of copies of the error,
`D` bounds locations per qubit, `r` bounds qubits per location and `Δ` bounds graph degree. -/
structure SiteRates (Δ D r m : ℕ) (a p z : ℝ) : Prop where
  ha : 0 ≤ a
  hp : 0 ≤ p
  hp' : p ≤ 1
  hz : 0 ≤ z
  hz' : z ≤ 1
  tilt : ∃ b t : ℝ, 0 ≤ b ∧ 0 ≤ t ∧ t ≤ 1 ∧
    a ≤ b * (z * t ^ (m + 1)) ^ r ∧ (1 + b) ^ D * t ^ m ≤ p * (1 - p) ^ Δ

/-- The paired-path amplitude budget at `z = 1`. Choose `0 < p < 1` and `b > 0`.
The denominator uses the number `D` of physical locations per qubit, before pairing. -/
noncomputable def budget (Δ D r : ℕ) (p b : ℝ) : ℝ :=
  b * (Real.sqrt (p * (1 - p) ^ Δ) / (1 + b) ^ D) ^ (3 * r)

theorem budget_pos (Δ D r : ℕ) {p b : ℝ} (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) :
    0 < budget Δ D r p b := by
  have h := sub_pos.2 hp'
  unfold budget
  positivity

/-- An explicit sufficient rate for both the support rate `p z²` and the logical
exponent `z^d`. In particular, for fixed sparsity, depth and arity, the allowed amplitude
is a positive constant times `z^r`. -/
theorem SiteRates.paired {Δ D r : ℕ} {η b p z : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ budget Δ D r p b * z ^ r) :
    SiteRates Δ (2 * D) r 2 η p z := by
  let x := p * (1 - p) ^ Δ
  have hx : 0 ≤ x := mul_nonneg hp (pow_nonneg (sub_nonneg.2 hp') _)
  have hx' : x ≤ 1 := (mul_le_of_le_one_right hp
    (pow_le_one₀ (sub_nonneg.2 hp') (sub_le_self _ hp))).trans hp'
  have hden : 1 ≤ (1 + b) ^ D := one_le_pow₀ (le_add_of_nonneg_right hb)
  let t := Real.sqrt x / (1 + b) ^ D
  refine ⟨hη, hp, hp', hz, hz', b, t, hb, by unfold t; positivity, ?_, ?_, ?_⟩
  · exact (div_le_self (Real.sqrt_nonneg _) hden).trans (Real.sqrt_le_one.mpr hx')
  · refine ha.trans_eq ?_
    change b * t ^ (3 * r) * z ^ r = b * (z * t ^ 3) ^ r
    rw [pow_mul, mul_pow, mul_assoc, mul_comm ((t ^ 3) ^ r)]
  · change (1 + b) ^ (2 * D) * (Real.sqrt x / (1 + b) ^ D) ^ 2 ≤ x
    rw [Nat.mul_comm, pow_mul, div_pow, Real.sq_sqrt hx, mul_div_cancel₀ _ (by positivity)]

namespace Paths

variable {Ω L V : Type*} [DecidableEq L] [DecidableEq V] (P : Paths Ω L V)

/-- The locations that can affect `K`. -/
def seen (K : Finset V) : Finset L := K.biUnion P.touch

/-- Fault incidences on a set of qubits. This counts a fault once per qubit it touches. -/
def cost (ω : Ω) (K : Finset V) : ℕ := ∑ v ∈ K, #(P.touch v ∩ P.faults ω)

variable [Fintype V]

/-- The union of the correction with all qubits exposed to faults. -/
def active (ω : Ω) : Finset V :=
  P.report ω ∪ univ.filter fun v => (P.touch v ∩ P.faults ω).Nonempty

theorem mem_active {ω : Ω} {v : V} : v ∈ P.active ω ↔
    v ∈ P.report ω ∨ (P.touch v ∩ P.faults ω).Nonempty := by simp [active]

variable [Fintype Ω] {G : SimpleGraph V} [DecidableRel G.Adj]
  {w : Ω → ℂ} {Δ D r m : ℕ} {a p z : ℝ}

/-- The noise assumption only refers to *sums*. On any observed set of locations,
fix the exact pattern `J` and select any collection `B` of reported supports.
After summing over all remaining paths the absolute value is at most `value J`. -/
def PatternBound (w : Ω → ℂ) (value : Finset L → ℝ) : Prop :=
  ∀ U : Finset V, ∀ J ⊆ P.seen U, ∀ B : Finset (Finset V),
    ‖∑ ω with P.faults ω ∩ P.seen U = J ∧ P.report ω ∈ B, w ω‖ ≤ value J

/-- Uniform price per prescribed faulty location. -/
abbrev CylinderBound (w : Ω → ℂ) (a : ℝ) : Prop := P.PatternBound w fun J => a ^ #J

/-- Checkable hypotheses for the transfer. The last inequality is local minimality of the
reported correction, counted once per copy. It is needed only on paths of nonzero weight. -/
structure Bounds (G : SimpleGraph V) [DecidableRel G.Adj] (w : Ω → ℂ)
    (Δ D r m : ℕ) (a : ℝ) : Prop where
  degree : ∀ v, #(G.neighborFinset v) ≤ Δ
  size : ∀ v, #(P.touch v) ≤ D
  spread : ∀ l, #{v | l ∈ P.touch v} ≤ r
  noise : P.CylinderBound w a
  local_min : ∀ ω, w ω ≠ 0 → ∀ K, G.IsComponentUnion (P.active ω) K →
    m * #(K ∩ P.report ω) ≤ P.cost ω K

variable {P}

theorem Bounds.card_seen_le (h : P.Bounds G w Δ D r m a) (K : Finset V) :
    #(P.seen K) ≤ D * #K := by
  calc
    _ ≤ ∑ v ∈ K, #(P.touch v) := card_biUnion_le
    _ ≤ ∑ _v ∈ K, D := sum_le_sum fun v _ => h.size v
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

omit [Fintype Ω] [DecidableEq V] in
/-- The actual widths of the faulty locations bound their total number of incidences. -/
theorem cost_le_sum {width : L → ℕ} (h : ∀ l, #{v | l ∈ P.touch v} ≤ width l)
    (ω : Ω) (K : Finset V) :
    P.cost ω K ≤ ∑ l ∈ P.faults ω ∩ P.seen K, width l := by
  let J := P.faults ω ∩ P.seen K
  have hJ (v) (hv : v ∈ K) : P.touch v ∩ P.faults ω = J.filter (· ∈ P.touch v) := by
    ext l
    simp only [J, mem_filter, mem_inter]
    exact ⟨fun ⟨hl, hf⟩ => ⟨⟨hf, mem_biUnion.2 ⟨v, hv, hl⟩⟩, hl⟩,
      fun ⟨⟨hf, _⟩, hl⟩ => ⟨hl, hf⟩⟩
  calc
    _ = ∑ v ∈ K, #(J.filter (· ∈ P.touch v)) := sum_congr rfl fun v hv => by rw [hJ v hv]
    _ = ∑ l ∈ J, #(K.filter fun v => l ∈ P.touch v) := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ l ∈ J, width l := sum_le_sum fun l _ =>
      (card_le_card (filter_subset_filter _ (subset_univ K))).trans (h l)

theorem Bounds.cost_le (h : P.Bounds G w Δ D r m a) (ω : Ω) (K : Finset V) :
    P.cost ω K ≤ r * #(P.faults ω ∩ P.seen K) := by
  simpa only [sum_const, smul_eq_mul, Nat.mul_comm _ r] using
    (cost_le_sum (P := P) (width := fun _ => r) h.spread ω K)

theorem Bounds.volume_le (h : P.Bounds G w Δ D r m a) {ω : Ω} (hw : w ω ≠ 0)
    {K : Finset V} (hK : G.IsComponentUnion (P.active ω) K) :
    m * #K ≤ (m + 1) * P.cost ω K := by
  have hvol : #K ≤ P.cost ω K + #(K ∩ P.report ω) := by
    rw [cost, ← filter_mem_eq_inter, card_filter, ← sum_add_distrib]
    calc
      _ = ∑ _v ∈ K, 1 := by simp
      _ ≤ _ := by
        refine sum_le_sum fun v hv => ?_
        rcases (P.mem_active.1 (hK.1 hv)) with hr | hf
        · rw [ite_eq_left hr]; omega
        · exact hf.card_pos.trans_le (Nat.le_add_right _ _)
  rw [add_mul, one_mul]
  exact (Nat.mul_le_mul_left m hvol).trans (by
    rw [mul_add]
    exact Nat.add_le_add le_rfl (h.local_min ω hw K hK))

/-- A pair of paths agrees on the report and the entire local fault pattern. -/
def Agree (P : Paths Ω L V) (U : Finset V) (ω ω' : Ω) : Prop :=
  P.report ω = P.report ω' ∧ P.faults ω ∩ P.seen U = P.faults ω' ∩ P.seen U

variable {U K : Finset V} {ω ω' : Ω}

omit [Fintype Ω] in
section
omit [DecidableEq V] [Fintype V] in
theorem Agree.touch_eq (h : P.Agree U ω ω') {v : V} (hv : v ∈ U) :
    P.touch v ∩ P.faults ω = P.touch v ∩ P.faults ω' := by
  ext l
  simp only [mem_inter]
  refine and_congr_right fun hl => ?_
  have hu : l ∈ P.seen U := mem_biUnion.2 ⟨_, hv, hl⟩
  exact ⟨fun hf => (mem_inter.1 (h.2 ▸ (show l ∈ P.faults ω ∩ P.seen U from
    mem_inter.2 ⟨hf, hu⟩))).1, fun hf => (mem_inter.1 (h.2.symm ▸
      (show l ∈ P.faults ω' ∩ P.seen U from mem_inter.2 ⟨hf, hu⟩))).1⟩

omit [DecidableEq V] [Fintype V] in
theorem Agree.cost_eq (h : P.Agree U ω ω') (hK : K ⊆ U) :
    P.cost ω K = P.cost ω' K :=
  sum_congr rfl fun _ hv => congrArg card (h.touch_eq (hK hv))

theorem Agree.mem_active_iff (h : P.Agree U ω ω') {v : V} (hv : v ∈ U) :
    v ∈ P.active ω ↔ v ∈ P.active ω' := by
  rw [mem_active, mem_active, h.1, h.touch_eq hv]

theorem Agree.componentUnion (h : P.Agree (U ∪ G.outerBoundary U) ω ω') (hK : K ⊆ U)
    (hc : G.IsComponentUnion (P.active ω) K) : G.IsComponentUnion (P.active ω') K := by
  refine ⟨fun x hx => (h.mem_active_iff (mem_union_left _ (hK hx))).1 (hc.1 hx),
    fun x y hx hy hxy => hc.2 hx ?_ hxy⟩
  have hyU : y ∈ U ∪ G.outerBoundary U := by
    by_cases hy' : y ∈ U
    · exact mem_union_left _ hy'
    · exact mem_union_right _ (mem_outerBoundary.2 ⟨⟨_, hK hx, hxy⟩, hy'⟩)
  exact (h.mem_active_iff hyU).2 hy

/-- The boundary is exposed to no faults, so all observed faults are already seen in `K`. -/
theorem seen_subset_of_componentUnion (hK : G.IsComponentUnion (P.active ω) K) :
    P.faults ω ∩ P.seen (K ∪ G.outerBoundary K) ⊆ P.seen K := by
  intro l hl
  obtain ⟨hf, hs⟩ := mem_inter.1 hl
  obtain ⟨v, hv, hlv⟩ := mem_biUnion.1 hs
  rcases mem_union.1 hv with hv | hv
  · exact mem_biUnion.2 ⟨v, hv, hlv⟩
  · have hva := P.mem_active.2 (Or.inr ⟨l, mem_inter.2 ⟨hlv, hf⟩⟩)
    exact absurd hva (Finset.disjoint_left.1 (isComponentUnion_iff.1 hK).2 hv)

end

omit [Fintype V] in
/-- A fiber of an event determined by the report and local faults is a cylinder with an
outcome test. This is where interference between distant paths is retained. -/
theorem PatternBound.norm_sum_fiber_le {value : Finset L → ℝ} (hn : P.PatternBound w value)
    {E : Finset Ω}
    (he : ∀ ω ∈ E, ∀ ω', P.Agree U ω ω' → ω' ∈ E)
    {J : Finset L} (hJ : J ⊆ P.seen U) :
    ‖∑ ω ∈ E with P.faults ω ∩ P.seen U = J, w ω‖ ≤ value J := by
  classical
  let A := E.filter fun ω => P.faults ω ∩ P.seen U = J
  have heq : A = univ.filter fun ω =>
      P.faults ω ∩ P.seen U = J ∧ P.report ω ∈ A.image P.report := by
    ext ω
    simp only [A, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · exact fun h => ⟨h.2, ω, h, rfl⟩
    · rintro ⟨hω, ω', ⟨hw', hj'⟩, hc⟩
      exact ⟨he ω' hw' ω ⟨hc, hj'.trans hω.symm⟩, hω⟩
  change ‖∑ ω ∈ A, w ω‖ ≤ _
  rw [heq]
  exact hn U J hJ _

/-- Bound a prescribed isolated union of components. The event can impose further
conditions, provided they only use the report and the faults seen in the closed neighborhood.
`d` is any lower bound on the incidences needed by the event. -/
theorem Bounds.norm_sum_componentUnion_le (h : P.Bounds G w Δ D r m a)
    (hr : SiteRates Δ D r m a p z) {E : Finset Ω} {d : ℕ}
    (hc : ∀ ω ∈ E, G.IsComponentUnion (P.active ω) K)
    (he : ∀ ω ∈ E, ∀ ω', P.Agree (K ∪ G.outerBoundary K) ω ω' → ω' ∈ E)
    (hd : ∀ ω ∈ E, w ω ≠ 0 → d ≤ P.cost ω K) :
    ‖∑ ω ∈ E, w ω‖ ≤ z ^ d * (p * (1 - p) ^ Δ) ^ #K := by
  obtain ⟨b, t, hb, ht, ht', ha, hx⟩ := hr.tilt
  have hz := hr.hz
  let U := K ∪ G.outerBoundary K
  let J := fun ω => P.faults ω ∩ P.seen U
  have hJ : ∀ ω ∈ E, J ω ∈ (P.seen K).powerset :=
    fun ω hω => mem_powerset.2 (seen_subset_of_componentUnion (hc ω hω))
  rw [← sum_fiberwise_of_maps_to hJ w]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ S ∈ (P.seen K).powerset, b ^ #S * (z ^ d * t ^ (m * #K)) := by
      refine sum_le_sum fun S _ => ?_
      by_cases hs : ∃ ω ∈ E.filter (fun ω => J ω = S), w ω ≠ 0
      · obtain ⟨ω, hω, hw⟩ := hs
        obtain ⟨hω, hS⟩ := mem_filter.1 hω
        have hsub : S ⊆ P.seen U := hS ▸ inter_subset_right
        have hcost : P.cost ω K ≤ r * #S := by
          rw [← hS]
          refine (h.cost_le ω K).trans (Nat.mul_le_mul_left r (card_le_card ?_))
          exact inter_subset_inter Subset.rfl <| biUnion_subset_biUnion_of_subset_left P.touch
            subset_union_left
        refine (h.noise.norm_sum_fiber_le he hsub).trans ?_
        calc
          _ ≤ (b * (z * t ^ (m + 1)) ^ r) ^ #S := pow_le_pow_left₀ hr.ha ha _
          _ = b ^ #S * (z ^ (r * #S) * t ^ ((m + 1) * (r * #S))) := by
            rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul]
          _ ≤ _ := by
            gcongr _ * (?_ * ?_)
            · exact pow_le_pow_of_le_one hz hr.hz' ((hd ω hω hw).trans hcost)
            · exact pow_le_pow_of_le_one ht ht' <|
                (h.volume_le hw (hc ω hω)).trans (Nat.mul_le_mul_left _ hcost)
      · rw [sum_eq_zero (fun ω hω => by_contra fun hw => hs ⟨ω, hω, hw⟩), norm_zero]
        positivity
    _ = (1 + b) ^ #(P.seen K) * (z ^ d * t ^ (m * #K)) := by
      rw [← sum_mul]
      congr 1
      simpa only [prod_const] using (prod_one_add (f := fun _ : L => b) (P.seen K)).symm
    _ ≤ (1 + b) ^ (D * #K) * (z ^ d * t ^ (m * #K)) := by
      gcongr
      · exact le_add_of_nonneg_right hb
      · exact h.card_seen_le _
    _ = z ^ d * ((1 + b) ^ D * t ^ m) ^ #K := by rw [mul_pow, pow_mul, pow_mul]; ring
    _ ≤ _ := by gcongr

/-- **Rooted transfer.** The total weight reporting every qubit of `R` has norm at most
`(p z^m)^|R|`. Only a single component union is needed on each path. -/
theorem Bounds.site_report_le (h : P.Bounds G w Δ D r m a)
    (hr : SiteRates Δ D r m a p z) (R : Finset V) :
    ‖∑ ω with R ⊆ P.report ω, w ω‖ ≤ (p * z ^ m) ^ #R := by
  classical
  let x := p * (1 - p) ^ Δ
  have hx := mul_nonneg hr.hp (pow_nonneg (sub_nonneg.2 hr.hp') Δ)
  let F := univ.filter fun ω => R ⊆ P.report ω
  let A := univ.filter (G.IsClusterCover R)
  let reach := fun ω => G.reachSet (P.active ω) R
  have hmap : ∀ ω ∈ F, reach ω ∈ A := by
    intro ω hω
    exact mem_filter.2 ⟨mem_univ _, G.isClusterCover_reachSet fun v hv =>
      P.mem_active.2 (Or.inl ((mem_filter.1 hω).2 hv))⟩
  rw [← sum_fiberwise_of_maps_to hmap w]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ K ∈ A, z ^ (m * #R) * x ^ #K := by
      refine sum_le_sum fun K hK => ?_
      have hc : ∀ ω ∈ F.filter (fun ω => reach ω = K), G.IsComponentUnion (P.active ω) K :=
        fun ω hω => (mem_filter.1 hω).2 ▸ G.isComponentUnion_reachSet _ _
      refine h.norm_sum_componentUnion_le hr hc ?_ ?_
      · intro ω hω ω' he
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, he.1 ▸
          (mem_filter.1 (mem_filter.1 hω).1).2⟩,
          (he.componentUnion Subset.rfl (hc ω hω)).reachSet_eq (mem_filter.1 hK).2⟩
      · intro ω hω hw
        refine le_trans (Nat.mul_le_mul_left m (card_le_card ?_)) (h.local_min ω hw K (hc ω hω))
        exact subset_inter (mem_filter.1 hK).2.subset (mem_filter.1 (mem_filter.1 hω).1).2
    _ = z ^ (m * #R) * ∑ K ∈ A, x ^ #K := (mul_sum ..).symm
    _ ≤ z ^ (m * #R) * p ^ #R := mul_le_mul_of_nonneg_left
      (sum_pow_card_clusterCover_le h.degree hr.hp hr.hp' hx le_rfl R) (pow_nonneg hr.hz _)
    _ = _ := by rw [mul_pow, pow_mul, mul_comm]

variable (P G)

/-- Paths with `K` as a connected component carrying at least `d` fault incidences. -/
noncomputable def badAt (d : ℕ) (K : Finset V) : Finset Ω :=
  univ.filter fun ω => K ∈ G.componentsIn (P.active ω) ∧ d ≤ P.cost ω K

open scoped Classical in
/-- Paths with at least one component carrying at least `d` fault incidences. -/
noncomputable def bad (d : ℕ) : Finset Ω :=
  (univ.filter G.IsConnectedFinset).biUnion (P.badAt G d)

variable {P G} {d : ℕ}

omit [DecidableRel G.Adj] in
theorem mem_badAt : ω ∈ P.badAt G d K ↔
    K ∈ G.componentsIn (P.active ω) ∧ d ≤ P.cost ω K := by simp [badAt]

omit [DecidableRel G.Adj] in
theorem mem_bad : ω ∈ P.bad G d ↔
    ∃ K ∈ G.componentsIn (P.active ω), d ≤ P.cost ω K := by
  classical
  simp only [bad, mem_biUnion, mem_badAt, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨K, _, hK⟩ => ⟨K, hK⟩,
    fun ⟨K, hK, hd⟩ => ⟨K, (mem_componentsIn.1 hK).1, hK, hd⟩⟩

open scoped Classical in
/-- For the intersection of any nonempty family of bad-component events, the component
volumes and the required costs add. Overlapping distinct components give an empty event. -/
theorem Bounds.norm_sum_inf'_badAt_le (h : P.Bounds G w Δ D r m a)
    (hr : SiteRates Δ D r m a p z) (d : ℕ) {T : Finset (Finset V)} (ht : T.Nonempty) :
    ‖∑ ω ∈ T.inf' ht (P.badAt G d), w ω‖ ≤
      ∏ K ∈ T, z ^ d * (p * (1 - p) ^ Δ) ^ #K := by
  classical
  have hz := hr.hz
  have hp := hr.hp
  have hp' := sub_nonneg.2 hr.hp'
  let E := T.inf' ht (P.badAt G d)
  let U := T.biUnion id
  have he (ω) : ω ∈ E ↔ ∀ K ∈ T, K ∈ G.componentsIn (P.active ω) ∧ d ≤ P.cost ω K := by
    simp only [E, mem_inf', mem_badAt]
  by_cases hE : E.Nonempty
  swap
  · rw [show T.inf' ht (P.badAt G d) = ∅ from not_nonempty_iff_eq_empty.1 hE, sum_empty,
      norm_zero]
    exact prod_nonneg fun _ _ => by positivity
  obtain ⟨ω₀, hω₀⟩ := hE
  have hdisj : (T : Set (Finset V)).PairwiseDisjoint id :=
    (G.pairwiseDisjoint_componentsIn (P.active ω₀)).subset fun _ hk => ((he _).1 hω₀ _ hk).1
  have hc : #U = ∑ K ∈ T, #K := card_biUnion hdisj
  rw [prod_mul_distrib, prod_const, ← pow_mul, prod_pow_eq_pow_sum, ← hc]
  refine h.norm_sum_componentUnion_le hr (K := U) ?_ ?_ ?_
  · intro ω hω
    have hc : ∀ K ∈ T, G.IsComponentUnion (P.active ω) K := fun K hk =>
      (mem_componentsIn.1 ((he _).1 hω K hk).1).2
    constructor
    · intro v hv
      obtain ⟨K, hk, hv⟩ := mem_biUnion.1 hv
      exact (hc K hk).1 hv
    · intro v v' hv hv' hvv'
      obtain ⟨K, hk, hv⟩ := mem_biUnion.1 hv
      exact mem_biUnion.2 ⟨K, hk, (hc K hk).2 hv hv' hvv'⟩
  · intro ω hω ω' hag
    refine (he ω').2 fun K hk => ?_
    obtain ⟨hc, hd⟩ := (he ω).1 hω K hk
    obtain ⟨hcon, hu⟩ := mem_componentsIn.1 hc
    have hsub : K ⊆ U := subset_biUnion_of_mem id hk
    exact ⟨mem_componentsIn.2 ⟨hcon, hag.componentUnion hsub hu⟩,
      hag.cost_eq (hsub.trans subset_union_left) ▸ hd⟩
  · intro ω hω _
    unfold U cost
    rw [sum_biUnion hdisj]
    calc
      d * #T = ∑ _K ∈ T, d := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun K hk => ((he ω).1 hω K hk).2

/-- **Unrooted transfer.** Despite possibly complex weights, the total weight of paths with
a large component is bounded by inclusion-exclusion over connected components. -/
theorem Bounds.norm_sum_bad_le (h : P.Bounds G w Δ D r m a)
    (hr : SiteRates Δ D r m a p z) (d : ℕ) :
    ‖∑ ω ∈ P.bad G d, w ω‖ ≤ Real.exp (z ^ d * (Fintype.card V * p)) - 1 := by
  classical
  have hz := hr.hz
  have hx := mul_nonneg hr.hp (pow_nonneg (sub_nonneg.2 hr.hp') Δ)
  refine (norm_sum_biUnion_le_exp _ _ w (fun K => z ^ d * (p * (1 - p) ^ Δ) ^ #K)
    (fun K _ => mul_nonneg (pow_nonneg hz _) (pow_nonneg hx _))
    (fun _ _ ht => h.norm_sum_inf'_badAt_le hr d ht)).trans ?_
  rw [← mul_sum]
  exact sub_le_sub (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (sum_pow_card_connected_le h.degree hr.hp hr.hp' hx le_rfl) (pow_nonneg hz _))) le_rfl

end Paths

end SyndromeTransfer
