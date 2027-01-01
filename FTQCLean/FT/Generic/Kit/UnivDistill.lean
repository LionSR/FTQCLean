/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.IdealTail
import FTQCLean.FT.Generic.Kit.UnivTower
/-!
# Theorem 14.7 for a kit with a universal gate set by injection

A kit whose alphabet completes its fault-tolerant gates by a fragile shape (the injection of a
magic state, Section 13.5) simulates a circuit over the alphabet with a rate of the fragile
locations that does not fall along the tower. The circuit must therefore tolerate faults of
its fragile locations by itself: this is what magic state distillation provides. Here the
distillation programs are a hypothesis: a family of circuits over the alphabet, indexed by the
number of rounds of distillation, which tolerate fragile faults of a given rate up to an error
tending to `0`. For every such family the tower of the kit tolerates every physical rate below
the threshold of eq. (14.61) at which the rate of the fragile locations stays below the rate
tolerated by distillation.

## Main definitions

* `NoisyCircuit.KindTol`: a noisy circuit tolerates faults of rate `x` at the locations of a kind
  up to the error `η`, for a target distribution.
* `Kit.KSpec.FragTol`, `Kit.KSpec.SharedTol`: a circuit over the alphabet tolerates fragile faults,
  for block-local noise and for noise with one environment shared by all locations.
* `Kit.Distills`: distillation programs for a target distribution at the fragile rate `x`.
* `Kit.univThreshold`: the threshold of a kit with fragile shapes, for distillation tolerating
  the fragile rates below `xD`.

## Main statements

* `NoisyCircuit.KindTol.of_forall_confined`, `NoisyCircuit.KindTol.of_forall_rate`: it suffices to
  tolerate faults confined to the locations of the kind, or faults of rate `0` at the others.
* `Kit.exists_level_of_kindTol`: noise with the rates of Theorem 14.7 for a high level reaches the
  error of the circuit.
* `Kit.statDist_towerF_le`: the error of the level `l` of the tower of a circuit tolerating
  fragile faults.
* `Kit.threshold_of_distills`, `Kit.threshold_of_distills_lt`: **Theorem 14.7 for a kit with a
  universal gate set by injection, given distillation programs**.
* `Kit.toleratesRate_towerF`: Theorem 14.7 for a fault-tolerant kit, as the case without
  fragile shapes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Definitions 10.5, 10.6, Section 13.5, Theorem 14.7, eq. (14.61),
Section 14.7.6.
-/

open Finset Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile MalignantEnumerator

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out : Type}
  [Fintype Out] [DecidableEq Out]

/-! ### Circuits tolerating fragile faults -/

/-- **The noisy circuit `N` tolerates faults of rate `x` at the locations of the given kind up to
the error `η`** for the target distribution `τ` (Gottesman, Section 13.5): under noise of rate at
most `x` at these locations and at most `q` at the other locations, its outcome distribution is
within `n q + η` of `τ`, `n` the number of locations. -/
def _root_.NoisyCircuit.KindTol {n : ℕ} (N : NoisyCircuit.{0, 0, 1} (Fin n) Out)
    (kind : Fin n → Bool) (x η : ℝ) (τ : Out → ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (q : ℝ), 0 ≤ q → ∀ ν : AdvNoise N I,
    (∀ L, ν.rate L ≤ if kind L = true then x else q) → statDist ν.out τ ≤ (n : ℝ) * q + η

section KindTol

variable {n : ℕ} {N N' : NoisyCircuit.{0, 0, 1} (Fin n) Out} {kind : Fin n → Bool}
  {x x' η η' : ℝ} {τ : Out → ℝ}

omit [DecidableEq Out] in
/-- Faults of a rate are tolerated if those of a larger rate are. -/
theorem _root_.NoisyCircuit.KindTol.mono (h : N.KindTol kind x η τ) (hx : x' ≤ x) (hη : η ≤ η') :
    N.KindTol kind x' η' τ := fun I _ q hq ν hν =>
  (h I q hq ν fun L => (hν L).trans (by split_ifs <;> simp [hx])).trans (by gcongr)

omit [DecidableEq Out] in
/-- **A noisy circuit whose realizations are realizations of `N` tolerates what `N` tolerates.** -/
theorem _root_.NoisyCircuit.KindTol.of_realizedIn (h : N.KindTol kind x η τ)
    (hN : N'.RealizedIn N) : N'.KindTol kind x η τ := fun I _ q hq ν hν => by
  obtain ⟨ν', ho, hr⟩ := hN.exists_advNoise ν
  rw [← ho]
  exact h I q hq ν' fun L => (congrFun hr L).trans_le (hν L)

omit [DecidableEq Out] in
/-- **Without locations of the kind there is no error**, for the ideal outcome distribution. -/
theorem _root_.NoisyCircuit.kindTol_ideal (N : NoisyCircuit.{0, 0, 1} (Fin n) Out)
    (h : ∀ L, kind L = false) (x : ℝ) : N.KindTol kind x 0 N.ideal :=
  fun I _ q _ ν hν => by
    have := ν.statDist_out_ideal_le_card_mul (q := q) fun L => by simpa [h L] using hν L
    simpa using this

omit [DecidableEq Out] in
/-- **It suffices to bound the noise confined to the locations of the kind** (Gottesman,
eq. (14.59)): faults at the other locations are removed by a union bound. -/
theorem _root_.NoisyCircuit.KindTol.of_forall_confined (r₀ : N.Real ∅)
    (h : ∀ (I : Type) [Fintype I] (ν : AdvNoise N I), (∀ i, ∀ L ∈ ν.path i, kind L = true) →
      (∀ L, kind L = true → ν.rate L ≤ x) → statDist ν.out τ ≤ η) : N.KindTol kind x η τ := by
  intro I _ q hq ν hν
  obtain ⟨ν', hpath, hrate, hd⟩ := ν.exists_confined (univ.filter fun L => kind L = true) r₀
  have h1 := h I ν' (fun i L hL => by simpa using hpath i hL) fun L hL => by
    simpa [hrate, hL] using hν L
  have h2 : ∑ L ∈ (univ.filter fun L => kind L = true)ᶜ, ν.rate L ≤ (n : ℝ) * q := by
    calc ∑ L ∈ (univ.filter fun L => kind L = true)ᶜ, ν.rate L
        ≤ ∑ _L ∈ (univ.filter fun L => kind L = true)ᶜ, q := sum_le_sum fun L hL => by
          have hL' : kind L ≠ true := by simpa using hL
          simpa [hL'] using hν L
      _ ≤ ∑ _L : Fin n, q := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hq
      _ = _ := by simp
  exact (statDist_triangle _ ν'.out _).trans (add_le_add (hd.trans h2) h1)

omit [DecidableEq Out] in
/-- **A location that is never faulty has rate `0`**: noise whose fault paths consist of locations
of a kind is noise with the rate `0` at the other locations. -/
theorem _root_.AdvNoise.sum_superset_le_of_confined {I : Type*} [Fintype I] (ν : AdvNoise N I)
    (hp : ∀ i, ∀ L ∈ ν.path i, kind L = true) (T : Finset (Fin n)) :
    ∑ i with T ⊆ ν.path i, ν.w i ≤ ∏ L ∈ T, if kind L = true then ν.rate L else 0 := by
  by_cases hT : ∀ L ∈ T, kind L = true
  · rw [prod_congr rfl fun L hL => ite_eq_left (hT L hL)]
    exact ν.sum_superset_le T
  · push Not at hT
    obtain ⟨L, hL, hk⟩ := hT
    rw [filter_false_of_mem fun i _ hi => hk (hp i L (hi hL)), sum_empty]
    exact (prod_eq_zero hL (ite_eq_right hk)).ge

omit [DecidableEq Out] in
/-- **It suffices to bound the noise with the rate `0` at the locations not of the kind**
(Gottesman, eq. (14.59)). -/
theorem _root_.NoisyCircuit.KindTol.of_forall_rate (r₀ : N.Real ∅)
    (h : ∀ (I : Type) [Fintype I] (ν : AdvNoise N I),
      (∀ L, ν.rate L ≤ if kind L = true then x else 0) → statDist ν.out τ ≤ η) :
    N.KindTol kind x η τ :=
  .of_forall_confined r₀ fun I _ ν hp hν => h I
    { ν with
      rate := fun L => if kind L = true then ν.rate L else 0
      sum_superset_le := ν.sum_superset_le_of_confined hp } fun L => by
    change (if _ then _ else _) ≤ _
    split_ifs with hL
    · exact hν L hL
    · exact le_rfl

end KindTol

/-- **The circuit `s` tolerates fragile faults of rate `x` up to the error `η`** for the
target distribution `τ` (Gottesman, Section 13.5): under block-local CP noise of rate at most
`x` at the locations of fragile shape and at most `q` at the other locations, its outcome
distribution is within `N q + η` of `τ`, `N` the number of locations. -/
def KSpec.FragTol (s : KSpec A Out) (fr : A.Sh → Bool) (x η : ℝ) (τ : Out → ℝ) : Prop :=
  s.noisy.KindTol (fun L => fr (s.circ.prog.sh L)) x η τ

/-- **The circuit `s` tolerates fragile faults of rate `x` up to the error `η` with one environment
shared by all its locations** (Gottesman, Definition 14.1 with Section 13.5). -/
def KSpec.SharedTol (s : KSpec A Out) (fr : A.Sh → Bool) (x η : ℝ) (τ : Out → ℝ) : Prop :=
  s.noisyShared.KindTol (fun L => fr (s.circ.prog.sh L)) x η τ

/-- A circuit tolerating fragile faults of a rate tolerates those of a smaller rate. -/
theorem KSpec.FragTol.mono {s : KSpec A Out} {fr : A.Sh → Bool} {x x' η η' : ℝ}
    {τ : Out → ℝ} (h : s.FragTol fr x η τ) (hx : x' ≤ x) (hη : η ≤ η') :
    s.FragTol fr x' η' τ :=
  NoisyCircuit.KindTol.mono h hx hη

/-- Tolerance with one shared environment is tolerance of block-local noise. -/
theorem KSpec.SharedTol.fragTol {s : KSpec A Out} {fr : A.Sh → Bool} {x η : ℝ} {τ : Out → ℝ}
    (h : s.SharedTol fr x η τ) : s.FragTol fr x η τ :=
  NoisyCircuit.KindTol.of_realizedIn h s.noisy_realizedIn_noisyShared

/-- **A circuit without fragile location tolerates fragile faults without error with one shared
environment**, for its ideal outcome distribution. -/
theorem KSpec.sharedTol_ideal (s : KSpec A Out) {fr : A.Sh → Bool}
    (h : ∀ L, fr (s.circ.prog.sh L) = false) (x : ℝ) : s.SharedTol fr x 0 s.noisy.ideal :=
  s.noisyShared.kindTol_ideal h x

/-- **A circuit without fragile location tolerates fragile faults without error**, for its
ideal outcome distribution. -/
theorem KSpec.fragTol_ideal (s : KSpec A Out) {fr : A.Sh → Bool}
    (h : ∀ L, fr (s.circ.prog.sh L) = false) (x : ℝ) : s.FragTol fr x 0 s.noisy.ideal :=
  (s.sharedTol_ideal h x).fragTol

/-- **Distillation programs for the target distribution `τ` at the fragile rate `x`**
(Gottesman, Section 13.5): for every number `r` of rounds a circuit over the alphabet
tolerating fragile faults of rate `x` up to an error `err r` for `τ`, the errors tending
to `0`. -/
structure Distills (A : Alphabet Lb) (fr : A.Sh → Bool) (τ : Out → ℝ) (x : ℝ) where
  /-- The circuit with `r` rounds of distillation. -/
  spec : ℕ → KSpec A Out
  /-- The error left by `r` rounds of distillation. -/
  err : ℕ → ℝ
  tol : ∀ r, (spec r).FragTol fr x (err r) τ
  err_lim : Tendsto err atTop (𝓝 0)

/-- Distillation programs at a fragile rate are distillation programs at a smaller rate. -/
def Distills.mono {fr : A.Sh → Bool} {τ : Out → ℝ} {x x' : ℝ} (D : Distills A fr τ x)
    (hx : x' ≤ x) : Distills A fr τ x' :=
  ⟨D.spec, D.err, fun r => (D.tol r).mono hx le_rfl, D.err_lim⟩

/-- **A circuit without fragile location is its own distillation program**, for its ideal
outcome distribution. -/
noncomputable def Distills.ofNoFrag (s : KSpec A Out) {fr : A.Sh → Bool}
    (h : ∀ L, fr (s.circ.prog.sh L) = false) (x : ℝ) : Distills A fr s.noisy.ideal x :=
  ⟨fun _ => s, fun _ => 0, fun _ => s.fragTol_ideal h x, tendsto_const_nhds⟩

/-! ### The tower -/

variable {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]
  [Inhabited Lb] [Nonempty W] [Fintype Sc] [DecidableEq Sc] (K : Kit A A W Sc Rb)

/-- **The error of the level `l` of the tower of a circuit tolerating fragile faults**
(Gottesman, Theorem 14.7 with Section 13.5): if `s` tolerates fragile faults of the rate
`p (1 + (glen + 1) / (1 - θ))` up to the error `η` for `τ`, block-local CP noise of rate at
most `p` below the threshold of the kit on the level `l` of its tower gives an outcome
distribution within `N p θ ^ (∑_{j < l} (t + 1) ^ j) + η` of `τ`, `θ = C p ^ t` and `N` the
number of locations of `s`. -/
theorem statDist_towerF_le {t : ℕ} {fr : A.Sh → Bool} (hK : K.IsFTF t fr)
    (hF : K.FragLocal fr fr) (ht : 1 ≤ t) {s : KSpec A Out} {p η : ℝ} {τ : Out → ℝ}
    (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t) (hs : s.FragTol fr (K.injRate t p) η τ)
    (l : ℕ) {I : Type} [Fintype I] (ν : AdvNoise (K.towerF s l).noisy I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out τ ≤
      ((s.n + 2 : ℕ) : ℝ) * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) + η := by
  obtain ⟨ν₀, ho, hr⟩ := K.exists_advNoise_zero_towerF hK hF ht s hp0 hp l ν hν
  rw [← ho]
  exact hs I _ (mul_nonneg hp0 (pow_nonneg (K.fragRatio_nonneg t hp0) _)) ν₀ hr

omit [DecidableEq Out] [Inhabited Lb] [Nonempty W] [Fintype Sc] [DecidableEq Sc] in
/-- **High levels reach the error of the circuit they simulate** (Gottesman, Theorem 14.7 with
Section 13.5): let `p` be below the threshold of the kit. For every number `n` and every `ε > 0`
there is a level `l₀` such that, for every `l ≥ l₀` and every noisy circuit `N` with `n` locations
that tolerates faults of the rate `p (1 + (glen + 1) / (1 - θ))` at the locations of a kind up to
the error `η` for `τ`, noise with this rate at the locations of the kind and
`p θ ^ (∑_{j < l} (t + 1) ^ j)` at the other locations gives an outcome distribution within `η + ε`
of `τ`. -/
theorem exists_level_of_kindTol {t : ℕ} (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < K.fragThreshold t) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (N : NoisyCircuit.{0, 0, 1} (Fin n) Out) (kind : Fin n → Bool)
      {η : ℝ} {τ : Out → ℝ}, N.KindTol kind (K.injRate t p) η τ → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise N I), (∀ L, ν.rate L ≤ if kind L = true then K.injRate t p
        else p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) → statDist ν.out τ ≤ η + ε := by
  have hθ0 := K.fragRatio_nonneg t hp0
  have hθ1 := K.fragRatio_lt_one ht hp0 hp
  have hlim : Tendsto (fun l : ℕ => (n : ℝ) * p * K.fragRatio t p ^ l) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul ((n : ℝ) * p)
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  refine ⟨l₀, fun l hl N kind η τ hs I _ ν hν => ?_⟩
  have hG : l ≤ ∑ j ∈ range l, (t + 1) ^ j :=
    calc l = ∑ _j ∈ range l, 1 := by simp
      _ ≤ _ := sum_le_sum fun j _ => Nat.one_le_pow _ _ (Nat.succ_pos t)
  have hpow := pow_le_pow_of_le_one hθ0 hθ1.le hG
  calc statDist ν.out τ ≤ (n : ℝ) * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) + η :=
        hs I _ (mul_nonneg hp0 (pow_nonneg hθ0 _)) ν hν
    _ ≤ n * p * K.fragRatio t p ^ l + η := by
        rw [mul_assoc]
        gcongr
    _ ≤ η + ε := by linarith [(hl₀ l hl).le]

/-- **High levels of the tower reach the error of the circuit**: below the threshold of the
kit, for every `ε > 0` all sufficiently high levels of the tower of a circuit tolerating
fragile faults up to the error `η` have an outcome distribution within `η + ε` of the target. -/
theorem exists_level_statDist_le {t : ℕ} {fr : A.Sh → Bool} (hK : K.IsFTF t fr)
    (hF : K.FragLocal fr fr) (ht : 1 ≤ t) {s : KSpec A Out} {p η : ℝ} {τ : Out → ℝ}
    (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t) (hs : s.FragTol fr (K.injRate t p) η τ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I] (ν : AdvNoise (K.towerF s l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out τ ≤ η + ε := by
  obtain ⟨l₀, h⟩ := K.exists_level_of_kindTol (Out := Out) ht hp0 hp (s.n + 2) hε
  refine ⟨l₀, fun l hl I _ ν hν => ?_⟩
  obtain ⟨ν₀, ho, hr⟩ := K.exists_advNoise_zero_towerF hK hF ht s hp0 hp l ν hν
  rw [← ho]
  exact h l hl _ _ hs I ν₀ hr

/-- **Theorem 14.7 for a kit with a universal gate set by injection, given distillation
programs** (Gottesman, Theorems 10.4 and 14.7 with Section 13.5): let the kit be fault
tolerant with fragile shapes used only in the gadgets of fragile shapes, at most once, for a
code correcting `t ≥ 1` errors, and let `p` be below the threshold of eq. (14.61) of the kit.
Given distillation programs for `τ` at the fragile rate `p (1 + (glen + 1) / (1 - θ))`, for
every `ε > 0` there are a number `r` of rounds and a level `l₀` such that every level `l ≥ l₀`
of the tower of the program with `r` rounds, under block-local CP noise of rate at most `p`,
has an outcome distribution within `ε` of `τ`. -/
theorem threshold_of_distills {t : ℕ} {fr : A.Sh → Bool} (hK : K.IsFTF t fr)
    (hF : K.FragLocal fr fr) (ht : 1 ≤ t) {p : ℝ} {τ : Out → ℝ} (hp0 : 0 ≤ p)
    (hp : p < K.fragThreshold t) (D : Distills A fr τ (K.injRate t p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise (K.towerF (D.spec r) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out τ ≤ ε := by
  obtain ⟨r, hr⟩ := ((tendsto_order.mp D.err_lim).2 (ε / 2) (half_pos hε)).exists
  obtain ⟨l₀, h⟩ := K.exists_level_statDist_le hK hF ht hp0 hp (D.tol r) (half_pos hε)
  exact ⟨r, l₀, fun l hl I _ ν hν => (h l hl I ν hν).trans (by linarith)⟩

/-! ### The threshold -/

/-- **The threshold of a kit with fragile shapes**, for distillation tolerating the fragile
rates below `xD` (Gottesman, Theorem 14.7 with Section 13.5): the supremum of the rates below
the threshold of eq. (14.61) of the kit at which the bound on the rate of the fragile
locations is less than `xD`. -/
noncomputable def univThreshold (t : ℕ) (xD : ℝ) : ℝ :=
  sSup {p | 0 < p ∧ p < K.fragThreshold t ∧ K.injRate t p < xD}

omit [Fintype Out] [DecidableEq Out] [Inhabited Lb] [Nonempty W] [Fintype Sc]
  [DecidableEq Sc] in
/-- **The rates below the threshold of a kit with fragile shapes** are below the threshold of
eq. (14.61) of the kit, and their bound on the rate of the fragile locations is less than
`xD`. -/
theorem lt_univThreshold {t : ℕ} (ht : 1 ≤ t) {xD p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < K.univThreshold t xD) : p < K.fragThreshold t ∧ K.injRate t p < xD := by
  rw [univThreshold] at hp
  rcases Set.eq_empty_or_nonempty {p | 0 < p ∧ p < K.fragThreshold t ∧ K.injRate t p < xD}
    with h | hne
  · rw [h, Real.sSup_empty] at hp
    exact absurd hp hp0.not_gt
  obtain ⟨q, ⟨hq0, hqT, hqx⟩, hpq⟩ := exists_lt_of_lt_csSup hne hp
  refine ⟨hpq.trans hqT, ?_⟩
  rcases hp0.eq_or_lt with rfl | hp0'
  · have hθ := K.fragRatio_lt_one ht hq0.le hqT
    have hq : 0 ≤ K.injRate t q := by
      change 0 ≤ q * (1 + ((K.glen : ℝ) + 1) / (1 - K.fragRatio t q))
      exact mul_nonneg hq0.le (add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith)))
    have h0 : K.injRate t 0 = 0 := by simp [injRate, injLimit]
    linarith
  · exact (injLimit_le_injLimit (fun _ => K.exC_nonneg t) ht (Nat.cast_nonneg _) hp0' hpq.le
      hqT).trans_lt hqx

omit [Fintype Out] [DecidableEq Out] [Inhabited Lb] [Nonempty W] [Fintype Sc]
  [DecidableEq Sc] in
/-- **The threshold of a kit with fragile shapes is positive** for a code correcting at least
one error and distillation tolerating a positive rate. -/
theorem univThreshold_pos {t : ℕ} (ht : 1 ≤ t) {xD : ℝ} (hxD : 0 < xD) :
    0 < K.univThreshold t xD := by
  have hcont : ContinuousAt (fun p : ℝ => p * (1 + ((K.glen : ℝ) + 1) / (1 - K.exC t * p ^ t)))
      0 :=
    continuousAt_id.mul (continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow t)))
      (show (1 : ℝ) - K.exC t * 0 ^ t ≠ 0 by
        rw [zero_pow (by omega), mul_zero, sub_zero]
        exact one_ne_zero)))
  have h1 : ∀ᶠ p in 𝓝 (0 : ℝ), p < K.fragThreshold t :=
    eventually_lt_nhds (K.fragThreshold_pos ht)
  have h2 : ∀ᶠ p in 𝓝 (0 : ℝ), K.injRate t p < xD :=
    (hcont.eventually_lt continuousAt_const (by simpa using hxD)).mono fun p hp => by
      rwa [K.injRate_eq ht]
  obtain ⟨p, ⟨hpT, hpx⟩, hp0⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact hp0.trans_le (le_csSup ⟨K.fragThreshold t, fun q hq => hq.2.1.le⟩ ⟨hp0, hpT, hpx⟩)

/-- **Theorem 14.7 for a kit with a universal gate set by injection, the threshold**
(Gottesman, Theorems 10.4 and 14.7 with Section 13.5): given distillation programs for `τ` at
every fragile rate below `xD`, for every physical rate `p` below the threshold
`univThreshold t xD` of the kit and every `ε > 0` there are a number `r` of rounds and a level
`l₀` such that every level `l ≥ l₀` of the tower of the program with `r` rounds, under
block-local CP noise of rate at most `p`, has an outcome distribution within `ε` of `τ`. -/
theorem threshold_of_distills_lt {t : ℕ} {fr : A.Sh → Bool} (hK : K.IsFTF t fr)
    (hF : K.FragLocal fr fr) (ht : 1 ≤ t) {τ : Out → ℝ} {xD : ℝ}
    (D : ∀ x, x < xD → Distills A fr τ x) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < K.univThreshold t xD) {ε : ℝ} (hε : 0 < ε) :
    ∃ r l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise (K.towerF ((D _ (K.lt_univThreshold ht hp0 hp).2).spec r) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out τ ≤ ε :=
  K.threshold_of_distills hK hF ht hp0 (K.lt_univThreshold ht hp0 hp).1 _ hε

/-- **Theorem 14.7 for a fault-tolerant kit, with the threshold for sets of `t + 1`
locations** (Gottesman, Theorem 14.7): every tower of compiled circuits of a kit fault
tolerant for a code correcting `t ≥ 1` errors tolerates block-local CP noise of every rate
below the supremum of the `p < 1` with `C p ^ (t + 1) < p`, `C` the number of sets of `t + 1`
locations among `2 * amax * (ne + 2) + glen`. -/
theorem toleratesRate_towerF {t : ℕ} (hK : K.IsFT t) (ht : 1 ≤ t) (s : KSpec A Out) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t) (I : Type) [Fintype I] :
    ToleratesRate I (fun k => (K.towerF s k).noisy) p := fun ε hε => by
  obtain ⟨l₀, h⟩ := K.exists_level_statDist_le (IsFT.isFTF K hK fun _ => false) K.fragLocal_false ht
    hp0 hp (s.fragTol_ideal (fun _ => rfl) _) hε
  exact ⟨l₀, fun l hl ν hν => by simpa using h l hl I ν hν⟩

end Kit

end HilbertMB
