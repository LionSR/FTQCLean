/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.ProductQueries

/-!
# How many syndrome entries are needed for a growing logical operator?

For a logical sign of weight `M`, budget `O(M b^n)` raw syndrome bits
and allow `2n ≤ M ≤ g^n`. At most `b+1` sites in any check can suffer a
fault. The operator is minimum weight, and the opposite distance must
be at least `M` plus an arbitrary function of `M`.

We compare fixed probes with a budget charged only along the all-zero
branch. The upper bounds are uniform in the entire block size. The
lower bounds use hypergraph products with bounded row and column
weights in both sectors. No assumptions on computation or qubit layout
are part of this query model.
-/

open Matrix Finset Filter

namespace SyndromePacking.Frame

open Observable BranchCode BranchCode.Blocks

/-- The input on which probes are charged. -/
inductive Mode
  | fixed
  | quiet

/-- In either model `Q` can be chosen before any entries are read.
In the second model any alert permits arbitrary further reads. -/
def Mode.valid {X : Type*} (Q : Finset X) (δ : (X → F2) → F2) : Mode → Prop
  | .fixed => Reads Q δ
  | .quiet => Quiet.OnZero Q δ

/-- One-step error base governing the probe budget. -/
noncomputable def Mode.rate (b : ℕ) (p : ℝ) : Mode → ℝ
  | .fixed => base b p
  | .quiet => b * p

/-- A uniform statement with arbitrarily small target risk. The
constants in the query count may depend on the target, and the actual
queries and predictor can depend on the entire fault distribution. -/
def Uniform (mode : Mode) (b : ℕ) (p g : ℝ) (extra : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A n₀ : ℕ, ∀ n ≥ n₀, ∀ M : ℕ, 2 * n ≤ M → M ≤ g ^ n →
    ∀ {V W X : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      [Fintype X] (C : CSSCode V) (H : Matrix X V F2) (x : V → F2) (j : W ↪ V),
      C.XDistGE M → C.ZDistGE (M + extra M) → LinearCode.ofGenerator H = C.C_X →
      x ∈ C.C_Z.dual → x ∉ C.C_X → hammingNorm x = M →
      (H.submatrix id j).RowWeightLe (b + 1) →
      ∀ ρ, IsLocalStochastic ρ (fun _ => p) →
        ∃ Q δ, #Q ≤ A * M * b ^ n ∧ mode.valid Q δ ∧
          signRisk H x (ProductSlice.push j ρ) δ ≤ ε

variable {mode : Mode} {b M d n s : ℕ} {p g u : ℝ} {extra : ℕ → ℕ}

theorem rate_bounds (mode : Mode) (b : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    0 ≤ mode.rate b p ∧ mode.rate b p ≤ base b p := by
  cases mode with
  | fixed => exact ⟨by unfold Mode.rate base; positivity, le_rfl⟩
  | quiet =>
    have hle := Real.le_sqrt_of_sq_le (show p ^ 2 ≤ p * (1 - p) by nlinarith)
    exact ⟨by rw [Mode.rate]; positivity,
      mul_le_mul_of_nonneg_left (hle.trans (by linarith)) (Nat.cast_nonneg b)⟩

section Prediction

variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [dW : DecidableEq W]
  [Finite X] {C : CSSCode V} {H : Matrix X V F2} {x : V → F2}

/-- Accept a quiet transcript immediately and invoke a full
minimum-weight decoder on an alert. The two error terms involve
different bases. -/
theorem quiet_upper (hC : C.ZDistGE d) (hh : LinearCode.ofGenerator H = C.C_X)
    (hx : x ∈ C.C_Z.dual) (j : W ↪ V) (hrow : (H.submatrix id j).RowWeightLe (b + 1))
    (hb : 0 < b) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hr : base b p ≤ 1) (t : ℕ) :
    ∃ Q δ, #Q ≤ hammingNorm (x ∘ j) * Quiet.full b t ∧ Quiet.OnZero Q δ ∧
      ∀ ρ, IsLocalStochastic ρ (fun _ => p) →
        signRisk H x (ProductSlice.push j ρ) δ ≤
          hammingNorm (x ∘ j) * (((b * p) ^ min d (t + 1) + base b p ^ d) / b) := by
  let _ := Fintype.ofFinite X
  let ord := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  have hdW : dW = ord.toDecidableEq := Subsingleton.elim _ _
  subst dW
  let _ := LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective
  let A := onSites (sign H x) j
  let I := F2.support (x ∘ j)
  let Q := probes A I fun _ => t
  let dec := BinarySearch.decoder A
  let δ := fun σ => (A.L *ᵥ dec.decode σ) ()
  have hi : #I = hammingNorm (x ∘ j) := F2.card_support _
  have hs : Supported A I := fun _ _ h => F2.mem_support.mpr h
  have hd : A.DistGE d := sites_distance (css_distance (P := sign H x) hC hh fun _ => hx) j
  have hw : A.H.RowWeightLe (b + 1) := hrow
  refine ⟨Q, Quiet.accept Q δ, (probes_uniform hw I t).trans_eq (by rw [hi]),
    Quiet.accept_onZero Q δ, fun ρ hρ => ?_⟩
  let f := fun σ (_ : Unit) => Quiet.accept Q δ σ
  rw [signRisk_eq H x _ f, sites_error]
  have hq : b * p ≤ 1 := (rate_bounds .quiet b hp hp').2.trans hr
  have he := quiet hs hd hρ hw hb hp hq (τ := fun _ => t) (Q := Q) Subset.rfl
  rw [sum_const, nsmul_eq_mul] at he
  have hm := minimum (BinarySearch.decoder_minWeight A) hs hd hρ hw hb hp hp' hr
  rw [← hi, add_div, mul_add]
  let Y := fun D => Quiet.Silent Q (A.H *ᵥ F2.indicator D) ∧ A.L *ᵥ F2.indicator D ≠ 0
  let Z := fun D => A.L *ᵥ dec.decode (A.H *ᵥ F2.indicator D) ≠ A.L *ᵥ F2.indicator D
  refine le_trans ?_ ((sum_filter_or_le hρ.nonneg Y Z).trans (add_le_add he hm))
  refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ ?_) fun D _ _ => hρ.nonneg D
  intro D _ hf
  change f (A.H *ᵥ F2.indicator D) ≠ A.L *ᵥ F2.indicator D at hf
  by_cases ha : Quiet.Silent Q (A.H *ᵥ F2.indicator D)
  · refine Or.inl ⟨ha, fun hz => hf (funext fun z => ?_)⟩
    simp only [f, Quiet.accept, ite_eq_left ha, hz, Pi.zero_apply]
  · refine Or.inr fun hz => hf (funext fun z => ?_)
    simp only [f, Quiet.accept, ite_eq_right ha, δ, hz]

/-- A unified estimate. The extra full-distance term is only needed
in the all-zero model. -/
theorem upper (mode : Mode) (hC : C.ZDistGE d) (hh : LinearCode.ofGenerator H = C.C_X)
    (hx : x ∈ C.C_Z.dual) (j : W ↪ V) (hrow : (H.submatrix id j).RowWeightLe (b + 1))
    (hb : 0 < b) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hr : base b p ≤ 1) (t : ℕ) :
    ∃ Q δ, #Q ≤ hammingNorm (x ∘ j) * Quiet.full b t ∧ mode.valid Q δ ∧
      ∀ ρ, IsLocalStochastic ρ (fun _ => p) →
        signRisk H x (ProductSlice.push j ρ) δ ≤
          hammingNorm (x ∘ j) * ((mode.rate b p ^ min d (t + 1) + base b p ^ d) / b) := by
  cases mode with
  | quiet => exact quiet_upper hC hh hx j hrow hb hp hp' hr t
  | fixed =>
    obtain ⟨Q, δ, hQ, hc, he⟩ := sign_upper hC hh hx j hrow hb hp hp' hr t
    refine ⟨Q, δ, hQ, hc, fun ρ hρ => (he ρ hρ).trans ?_⟩
    have h₀ : 0 ≤ base b p := by unfold base; positivity
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (pow_nonneg h₀ _)) (by positivity)) (by positivity)

end Prediction

theorem uniform_of_le (extra : ℕ → ℕ) (hb : 2 ≤ b) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hg : 1 < g) (hr : base b p < 1) (hu : g * mode.rate b p ≤ 1) :
    Uniform mode b p g extra := by
  intro ε he
  have hbe : 0 < b := by omega
  have hge : 0 < g := zero_lt_one.trans hg
  have h₀ : 0 ≤ base b p := by unfold base; positivity
  obtain ⟨hu₀, hle⟩ := rate_bounds mode b hp hp'
  have hdec := tendsto_pow_atTop_nhds_zero_of_lt_one hu₀ (hle.trans_lt hr)
  have hlim := tendsto_self_mul_const_pow_of_lt_one h₀ hr
  obtain ⟨s, hs⟩ := (hdec.eventually_lt_const (half_pos he)).exists
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const (half_pos he))
  refine ⟨b ^ s, max n₀ (s + 1), ?_⟩
  intro n hn M hM hM' V W X _ _ _ _ _ C H x j _ hd hh hx _ hw hrow ρ hρ
  obtain ⟨Q, δ, hQ, hc, hrisk⟩ := upper mode hd hh hx j hrow hbe hp hp' hr.le (n + s)
  have hweight := (hammingNorm_comp_embedding_le j x).trans_eq hw
  refine ⟨Q, δ, hQ.trans ?_, hc, (hrisk ρ hρ).trans ?_⟩
  · have hcount : Quiet.full b (n + s) ≤ b ^ (n + s) :=
      (Nat.geomSum_lt hb fun _ h => mem_range.mp h).le
    exact (Nat.mul_le_mul hweight hcount).trans_eq (by rw [pow_add]; ring)
  have hfirst : (M : ℝ) * mode.rate b p ^ (n + s + 1) ≤ ε / 2 := by
    calc
      _ ≤ g ^ n * (mode.rate b p ^ (n + s)) :=
        mul_le_mul hM' (pow_le_pow_of_le_one hu₀ (hle.trans hr.le) (Nat.le_succ _))
          (by positivity) (by positivity)
      _ = (g * mode.rate b p) ^ n * mode.rate b p ^ s := by rw [pow_add, mul_pow, mul_assoc]
      _ ≤ _ := (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (by positivity) hu)).trans hs.le
  have hsecond : (M : ℝ) * base b p ^ (M + extra M) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one h₀ hr.le (Nat.le_add_right M (extra M)))
      (by positivity)).trans (hn₀ M (by omega)).le
  rw [min_eq_right (by omega)]
  refine (mul_le_mul (Nat.cast_le.mpr hweight) (div_le_self (by positivity)
    (by exact_mod_cast (show 1 ≤ b by omega))) (by positivity) (by positivity)).trans ?_
  rw [mul_add]
  linarith

open ProductSlice.Queries

/-- Even if the requested operator is minimum weight and both sectors
are protected to a prescribed distance, the product tests are available
at every sufficiently large scale. -/
theorem Uniform.product (hu : Uniform mode b p g extra) (hg : 1 < g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A n₀ : ℕ, ∀ n ≥ n₀, ∃ ℓ : ℕ, g ^ n ≤ 2 * (ℓ + 1 : ℝ) ∧
      ∀ {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
        {G : Matrix X V F2} {i : V},
        Test G i b (ℓ + 1 + extra (ℓ + 1)) ℓ →
        ∀ ρ, IsLocalStochastic ρ (fun _ => p) →
          ∃ Q δ, #Q ≤ A * (ℓ + 1) * b ^ n ∧ mode.valid Q δ ∧
            signRisk (hgpHX G (openRepCheck ℓ)) (logical X i ℓ)
              (ProductSlice.push Function.Embedding.inl ρ) δ ≤ ε := by
  obtain ⟨A, n₀, h⟩ := hu ε hε
  have hge : 0 < g := zero_lt_one.trans hg
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 hg
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
    (hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨A, n₀ + n₁ + 1, fun n hn => ?_⟩
  have hm := hn₁ n (by omega)
  rw [pow_one, div_lt_iff₀ (by positivity)] at hm
  have hfloor : 2 * n ≤ ⌊g ^ n⌋₊ := Nat.le_floor (by push_cast; linarith)
  obtain ⟨ℓ, hℓ⟩ := Nat.exists_eq_succ_of_ne_zero (show ⌊g ^ n⌋₊ ≠ 0 by omega)
  have hhi := Nat.floor_le (show 0 ≤ g ^ n by positivity)
  have hlow := Nat.lt_floor_add_one (g ^ n)
  rw [hℓ, Nat.cast_succ] at hlow
  rw [hℓ] at hfloor hhi
  refine ⟨ℓ, by linarith [Nat.cast_nonneg (α := ℝ) ℓ], ?_⟩
  intro V X _ _ _ _ G i ht ρ hρ
  refine h n (by omega) (ℓ + 1) hfloor hhi (CSSCode.hgp G (openRepCheck ℓ))
    (hgpHX G (openRepCheck ℓ)) (logical X i ℓ) Function.Embedding.inl
    (CSSCode.le_xDistance_iff.mp ht.distanceX.ge) ht.distanceZ rfl ht.commutes
    (fun hx => ?_) ht.weight ht.active ρ hρ
  obtain ⟨z, hz, he⟩ := ht.conjugate
  exact zero_ne_one ((LinearCode.mem_dual.mp hz _ hx).symm.trans he)

theorem half_queries {Q ℓ A : ℕ} (hb : 0 < b)
    (hQ : Q ≤ A * (ℓ + 1) * b ^ n) (hs : 2 * (A * b ^ n) ≤ b ^ s) :
    (Q : ℝ) / ((ℓ + 1 : ℝ) * b ^ s) ≤ 1 / 2 := by
  have he : 2 * Q ≤ (ℓ + 1) * b ^ s := calc
    _ ≤ 2 * (A * (ℓ + 1) * b ^ n) := Nat.mul_le_mul_left _ hQ
    _ = (ℓ + 1) * (2 * (A * b ^ n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs
  have he' : (2 : ℝ) * Q ≤ (ℓ + 1 : ℝ) * b ^ s := by exact_mod_cast he
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- A fixed set of queries must pay for errors due to hidden, balanced
prefixes, even if these are the only errors possible. -/
theorem Uniform.fixed_le (hu : Uniform .fixed b p g extra) (hb : 2 ≤ b)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hg : 1 < g) :
    g * base b p ≤ 1 := by
  by_contra! hbad
  have hp0 := hp.lt_of_ne fun he => by rw [← he] at hbad; norm_num [base] at hbad
  have hg0 := zero_lt_one.trans hg
  have hlt : g⁻¹ < min 1 (base b p) :=
    lt_min (inv_lt_one_of_one_lt₀ hg) ((inv_lt_iff_one_lt_mul₀' hg0).mpr hbad)
  obtain ⟨A, n₀, hu⟩ := hu.product hg (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨n, m, k, hn, hl, hq, hθ⟩ :=
    share_offset hb hp0 (by linarith) (by positivity) hlt A 1 n₀
  obtain ⟨ℓ, hℓ, he⟩ := hu n hn
  let N := k * (2 * m) + (ℓ + 1 + extra (ℓ + 1))
  have h : k * (2 * m) ≤ N := Nat.le_add_right _ _
  have : NeZero b := ⟨by omega⟩
  have : NeZero (k * (2 * m)) := ⟨hl.ne'⟩
  have : NeZero N := ⟨(hl.trans_le h).ne'⟩
  obtain ⟨r, G, ρ, ht, hρ, hard⟩ := ProductSlice.Queries.fixed (b := b) h hp (by linarith) ℓ
  rw [show N - k * (2 * m) = ℓ + 1 + extra (ℓ + 1) by unfold N; omega] at ht
  obtain ⟨Q, δ, hQ, hc, herr⟩ := he ht ρ hρ
  have hmiss := (hard Q δ hc).trans herr
  have hhalf := half_queries (by omega) hQ hq
  have hs : 1 ≤ (ℓ + 1 : ℝ) * share b m k k p := by
    rw [one_mul, inv_pow, inv_lt_iff_one_lt_mul₀ (by positivity)] at hθ
    have he' := mul_le_mul_of_nonneg_right hℓ (share_bounds b m k k hp (by linarith)).1
    linarith
  rw [min_eq_left hs] at hmiss
  linarith

/-- **Sharp logical-sign query threshold, fixed probes.** The equality
case is achievable with a target-dependent constant in the budget. -/
theorem fixed_iff (extra : ℕ → ℕ) (hb : 2 ≤ b) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / 2) (hg : 1 < g) :
    Uniform .fixed b p g extra ↔ g * base b p ≤ 1 := by
  refine ⟨fun hu => hu.fixed_le hb hp hp' hg, fun h =>
    uniform_of_le extra hb hp hp' hg ?_ h⟩
  exact lt_of_not_ge fun h₁ => hg.not_ge ((le_mul_of_one_le_right
    (zero_lt_one.trans hg).le h₁).trans h)

theorem budget_bounds (t : ℕ) (hp : 0 ≤ p) (hq : b * p ≤ 1) :
    p * (b * p) ^ t ≤ budget b t p ∧ slope b t p * (b : ℝ) ^ t ≤ budget b t p := by
  have h : p * (b * p) ^ t ≤ budget b t p := calc
    _ = p ^ (t + 1) * (b : ℝ) ^ t := by rw [pow_succ, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sub_nonneg.mpr hq))) (by positivity)
  refine ⟨h, le_trans ?_ h⟩
  unfold ProductSlice.Queries.slope
  rw [pow_succ, mul_pow]
  nlinarith [show 0 ≤ p ^ t * p * (b * p) * (b : ℝ) ^ t by positivity]

/-- The all-zero branch has a different threshold, determined by
fully occupied prefixes. -/
theorem Uniform.quiet_le (hu : Uniform .quiet b p g extra) (hb : 2 ≤ b)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hg : 1 < g) (hq : b * p < 1) :
    g * (b * p) ≤ 1 := by
  by_contra! hbad
  have hp0 := hp.lt_of_ne fun he => by rw [← he] at hbad; norm_num at hbad
  have hb0 : 0 < b := by omega
  have : NeZero b := ⟨hb0.ne'⟩
  obtain ⟨A, n₀, hu⟩ := hu.product hg (show (0 : ℝ) < 1 / 8 by norm_num)
  let s := 2 * A
  have hv := tendsto_pow_atTop_atTop_of_one_lt hbad
  obtain ⟨n, hn, hlarge⟩ := ((eventually_ge_atTop n₀).and
    (hv.eventually_gt_atTop (1 / (p * (b * p) ^ s)))).exists
  obtain ⟨ℓ, hℓ, he⟩ := hu n hn
  let t := n + s
  obtain ⟨T, hf⟩ := Quiet.Tree.Fits.exists t hp (by linarith) hq
  let N := T + 2 + (ℓ + 1 + extra (ℓ + 1))
  have h : T + 2 ≤ N := Nat.le_add_right _ _
  have : NeZero N := ⟨by omega⟩
  obtain ⟨r, G, ρ, α, ht, hρ, ha, hα, hard⟩ :=
    ProductSlice.Queries.quiet h hf hp (by linarith) hq.le ℓ
  rw [show N - (T + 2) = ℓ + 1 + extra (ℓ + 1) by unfold N; omega] at ht
  obtain ⟨Q, δ, hQ, hc, herr⟩ := he ht ρ hρ
  have hmiss := (hard Q δ hc).trans herr
  have hs : 2 * (A * b ^ n) ≤ b ^ t := by
    rw [← Nat.mul_assoc, show t = s + n by unfold t; omega, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (n := s) hb).le
  have hhalf := (div_le_iff₀ (by positivity)).mp (half_queries hb0 hQ hs)
  obtain ⟨hm, hd⟩ := budget_bounds t hp hq.le
  have hsat : 1 / 2 ≤ (ℓ + 1 : ℝ) * budget b t p := by
    have hx : 1 ≤ 2 * (ℓ + 1 : ℝ) * budget b t p := calc
      _ ≤ (g * (b * p)) ^ n * (p * (b * p) ^ s) :=
        ((div_lt_iff₀ (by positivity)).mp hlarge).le
      _ = g ^ n * (p * (b * p) ^ t) := by rw [mul_pow, show t = n + s from rfl, pow_add]; ring
      _ ≤ _ := mul_le_mul hℓ hm (by positivity) (by positivity)
    linarith
  rw [min_eq_left hsat] at hα
  have hcost : slope b t p * #Q ≤ 1 / 2 * ((ℓ + 1 : ℝ) * budget b t p) := calc
    _ ≤ slope b t p * (1 / 2 * ((ℓ + 1 : ℝ) * b ^ t)) :=
      mul_le_mul_of_nonneg_left hhalf (mul_nonneg (by positivity) (sub_nonneg.mpr hq.le))
    _ = 1 / 2 * ((ℓ + 1 : ℝ) * (slope b t p * b ^ t)) := by ring
    _ ≤ _ := by gcongr
  linarith [mul_le_mul_of_nonneg_left hcost ha]

/-- **Sharp logical-sign query threshold, all-zero probes.** This is
a guarantee on one transcript. Its use after an alert can require
global decoding. -/
theorem quiet_iff (extra : ℕ → ℕ) (hb : 2 ≤ b) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / 2) (hg : 1 < g) (hr : base b p < 1) :
    Uniform .quiet b p g extra ↔ g * (b * p) ≤ 1 := by
  have hq : b * p < 1 := (rate_bounds .quiet b hp hp').2.trans_lt hr
  exact ⟨fun hu => hu.quiet_le hb hp hp' hg hq,
    uniform_of_le (mode := .quiet) extra hb hp hp' hg hr⟩

/-- Above the full-syndrome transition there is an error floor even
for an unrestricted decoder. Choose a uniformly random column and
apply the same ambiguous-mask law there. -/
theorem Uniform.base_le (hu : Uniform mode b p g extra) (hb : 2 ≤ b)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hg : 1 < g) :
    base b p ≤ 1 := by
  by_contra! hbad
  have hp0 := hp.lt_of_ne fun he => by rw [← he] at hbad; norm_num [base] at hbad
  have hp1 : p < 1 := by linarith
  obtain ⟨m, s, hm, _, hs⟩ := exists_shape hp0 hp1 hbad
  have hmass := mass_pos m hp0 hp1
  obtain ⟨_, n₀, hu⟩ := hu.product hg (show 0 < mass m p / 4 by positivity)
  obtain ⟨ℓ, _, he⟩ := hu n₀ le_rfl
  let D := ℓ + 1 + extra (ℓ + 1)
  let k := s * D + D
  let N := k * (2 * m)
  let t := s * D * (2 * m)
  have hd : 0 < D := by unfold D; omega
  have : NeZero b := ⟨by omega⟩
  have : NeZero N := ⟨by unfold N k; positivity⟩
  obtain ⟨r, G, e, hrow, ht⟩ := build_tree b N t ℓ
  have ht' : D ≤ N - t := by
    unfold N k t
    rw [add_mul, Nat.add_sub_cancel_left]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have ht'' : Test G (root b N t) b D ℓ :=
    { ht with distanceZ := fun z h₁ h₂ => ht.distanceZ z h₁ (h₂.trans_le ht') }
  let μ := noise b m k (s * D) p
  have hμ : IsLocalStochastic μ (fun _ => p) :=
    noise_ls m (Nat.le_add_right _ _) hp hp1.le
  have hpart : Part μ 1 p := ⟨hμ.nonneg, hμ.sum_eq_one, μ, hμ, le_rfl⟩
  obtain ⟨α, ha, ha', hα⟩ := scale (ℓ + 1) 1
  rw [mul_one, mul_one, min_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])] at hα
  have htot : Fintype.card (Fin (ℓ + 1)) * (α * (1 : ℝ)) = 1 := by
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, mul_one, hα]
  obtain ⟨Q, δ, _, _, herr⟩ := he ht'' _ (hpart.localStochastic hp ha ha' htot.le)
  rw [risk_eq hrow, htot, sub_self, ite_self, add_zero] at herr
  have hgt := sum_le_sum (s := univ) fun (j : Fin (ℓ + 1)) _ =>
    (error_floor (D := D) hp0 hp1 hs (δ ∘ simulate e j))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hgt
  have hle := (mul_le_mul_of_nonneg_left hgt ha).trans herr
  rw [mul_left_comm, ← mul_assoc, hα, one_mul] at hle
  linarith

end SyndromePacking.Frame
