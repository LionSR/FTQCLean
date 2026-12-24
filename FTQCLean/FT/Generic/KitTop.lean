/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitTerminalThreshold
import FTQCLean.FT.Generic.KitUnivDistill

/-!
# Concatenation with a code of several logical qubits at the top

The level reduction of Gottesman, Sections 14.1 and 15.8.3, replaces an extended rectangle by one
location of the simulated circuit. For a code with `K` logical qubits in each block a location acts
on blocks, and a faulty location damages all the logical qubits of its blocks. The simulated circuit
is then a circuit over an alphabet of registers of `K` qubits, and the simulating circuit is a
circuit over the alphabet of the physical qubits: the kit of gadgets `K₁ : Kit A' A` has two
alphabets. This file concatenates one level of such a kit with the levels of a kit `K : Kit A A`:
the circuit `s` over the alphabet `A'` is compiled by `K₁`, and the result is simulated by the level
`k` of `K`. The rate of the faults of `s` tends to zero with `k` below the threshold of `K`, for
every fault-tolerant `K₁`: the kit at the top changes the number of levels, and not the threshold.

**Scope restriction (levels):** the code of the kit `K₁` is used at the top level only. The codes of
the levels below it encode one letter of the alphabet `A` in each block.

## Main definitions

* `Kit.badTop`: the bad locations of the circuit for a fault path of the simulation.
* `Kit.topRate`: the rate of one level of `K₁` above the level `k` of `K`.

## Main statements

* `Kit.exists_topDec_withInput`, `Kit.isSpanFamily_top`: **Lemma 15.7** for one level of `K₁` above
  the levels of `K`.
* `Kit.exists_level_statDist_top`: **Theorem 15.5** for unitary circuits over the alphabet of
  registers with a terminal measurement by gadgets, below the threshold of `K`.
* `Kit.statDist_top_le_of_kindTol`, `Kit.exists_level_top_of_kindTol`: one level of a kit above high
  levels of another one, for any noisy circuits.
* `Kit.exists_level_statDist_top_le`, `Kit.exists_level_statDist_top_of_isFT`: **Theorem 14.7** for
  block-local CP noise, with and without fragile shapes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 13.5, 14.1, 15.8.3, Theorems 14.7 and 15.5, Lemma 15.7.
-/

open Finset Matrix Filter Topology

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel NonMarkovianModel
  MalignantEnumerator

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W₁ Sc₁ Rb₁ W Sc Rb : Type}
  [Fintype W₁] [DecidableEq W₁] [Fintype Rb₁] [DecidableEq Rb₁] [Nonempty W₁] [Fintype Sc₁]
  [DecidableEq Sc₁] [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] [Nonempty W]
  [Fintype Sc] [DecidableEq Sc] {Out : Type} [DecidableEq Out]

/-! ### Lemma 15.7 -/

/-- **The bad locations of the circuit for a fault path of the simulation** by the level `k` of `K`
below one level of `K₁`: Procedure 14.1 at every level. -/
noncomputable def badTop (K₁ : Kit A' A W₁ Sc₁ Rb₁) (K : Kit A A W Sc Rb) (t₁ t : ℕ)
    (s : KSpec A' Out) (k : ℕ) (Φ : Finset (Fin ((K.lev (K₁.ftSpec s) k).n + 2))) :
    Finset (Fin (s.n + 2)) :=
  (K₁.level s.circ).bad t₁ (K.badTow t (K₁.ftSpec s) k Φ)

/-- **The rate of one level of `K₁` above the level `k` of `K`**:
`C(A₁, t₁ + 1) (4 p_k) ^ (t₁ + 1) (1 + 4 p_k) ^ A₁`, `p_k = p_th (p / p_th) ^ ((t + 1) ^ k)`,
`A₁ = Kit.recSize` for `K₁`. -/
noncomputable def topRate (K₁ : Kit A' A W₁ Sc₁ Rb₁) (K : Kit A A W Sc Rb) (t₁ t : ℕ) (p : ℝ)
    (k : ℕ) : ℝ :=
  truncRate (K₁.recSize t₁) t₁ (towerRate (truncConst (K.recSize t) t) t p k)

/-- **The rates of the simulation** (Gottesman, eqs. (15.91)-(15.96)): for a family of operators
locally bounded with the rate `p ≤ p_T`, the sums over the fault paths with the same bad locations
of the circuit are locally bounded with the rate `Kit.topRate`. -/
theorem isLocallyBounded_badTop (K₁ : Kit A' A W₁ Sc₁ Rb₁) (K : Kit A A W Sc Rb) {t₁ t : ℕ}
    (ht : 1 ≤ t) (s : KSpec A' Out) (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Wt : Finset (Fin ((K.lev (K₁.ftSpec s) k).n + 2)) → E) {p : ℝ} (hp : 0 ≤ p)
    (hle : p ≤ K.cohThreshold t)
    (hsmall : (1 + 4 * towerRate (truncConst (K.recSize t) t) t p k) ^ K₁.recSize t₁ ≤ 2)
    (hW : IsLocallyBounded Wt fun _ => p) :
    IsLocallyBounded (fun Ω => ∑ Φ with K₁.badTop K t₁ t s k Φ = Ω, Wt Φ)
      fun _ => K₁.topRate K t₁ t p k := by
  have h1 := isLocallyBounded_badTow K ht (K₁.ftSpec s) k Wt p hp hle hW
  have h2 := isLocallyBounded_bad K₁ s.circ t₁
    (towerRate_nonneg (K.truncConst_recSize_pos t) hp k) hsmall h1
  exact (congrArg (IsLocallyBounded · _) (funext fun Ω =>
    sum_filter_comp_eq (K.badTow t (K₁.ftSpec s) k) ((K₁.level s.circ).bad t₁) Wt Ω)).mpr h2

variable [Inhabited Lb]

/-- **One decoder of the simulation, for all fault paths and all inputs** (Lemma 15.7 and
eq. (15.94)). -/
theorem exists_topDec_withInput {K₁ : Kit A' A W₁ Sc₁ Rb₁} {K : Kit A A W Sc Rb} {t₁ t : ℕ}
    (hK₁ : K₁.IsFT t₁) (hK : K.IsFT t) (s : KSpec A' Out) (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : ((K.lev (K₁.ftSpec s) k).circ.Rec × ((K.lev (K₁.ftSpec s) k).B → Lb) → ℂ) →ₗ[ℂ]
        ((s.circ.Rec × (s.B → Lb')) × J → ℂ)),
      ∀ (ψ : (s.B → Lb') → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1),
        IsSpanDecoder ((K.lev (K₁.ftSpec s) k).circ.withInput
            (K.encTow (K₁.ftSpec s) k (K₁.encInL s.B ψ))
            (K.encTow_norm (K₁.ftSpec s) (K₁.encIn_norm hψ) k)).runSpan
          (s.circ.withInput ψ hψ).runSpan (K₁.badTop K t₁ t s k)
          (K.lev (K₁.ftSpec s) k).circ.readR s.circ.readR J Dec := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_towDec_withInput hK (K₁.ftSpec s) k
  refine ⟨((K₁.compile s.circ).Rec × (s.B → Rb₁)) × J, inferInstance,
    compDec Dec (K₁.runDec s.circ), fun ψ hψ => ?_⟩
  exact (hDec (K₁.encInL s.B ψ) (K₁.encIn_norm hψ)).comp
    (isSpanDecoder_runDec_withInput s.circ ψ hψ hK₁)

/-- **Lemma 15.7 for one level of `K₁` above the level `k` of `K`** (Gottesman, Section 15.8.3).
Let the gadgets of both kits be fault tolerant (Definition 10.5). There is one decoder such that,
for every bath, the decoded family of a family of fault-path operators of the simulation with the
rate `p ≤ p_T` is a family of fault-path operators of the circuit over the alphabet of registers,
with the rate `Kit.topRate`. -/
theorem isSpanFamily_top {K₁ : Kit A' A W₁ Sc₁ Rb₁} {K : Kit A A W Sc Rb} {t₁ t : ℕ}
    (hK₁ : K₁.IsFT t₁) (hK : K.IsFT t) (ht : 1 ≤ t) (s : KSpec A' Out) (k : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (hle : p ≤ K.cohThreshold t)
    (hsmall : (1 + 4 * towerRate (truncConst (K.recSize t) t) t p k) ^ K₁.recSize t₁ ≤ 2) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : ((K.lev (K₁.ftSpec s) k).circ.Rec × ((K.lev (K₁.ftSpec s) k).B → Lb) → ℂ) →ₗ[ℂ]
        ((s.circ.Rec × (s.B → Lb')) × J → ℂ))
      (hDec : IsSpanDecoder (K.lev (K₁.ftSpec s) k).circ.runSpan s.circ.runSpan
        (K₁.badTop K t₁ t s k) (K.lev (K₁.ftSpec s) k).circ.readR s.circ.readR J Dec),
      ∀ {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] {H : Type*}
        [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (Wt : Finset (Fin ((K.lev (K₁.ftSpec s) k).n + 2)) → H₀ →L[ℂ]
          StateSp ((K.lev (K₁.ftSpec s) k).circ.Rec × ((K.lev (K₁.ftSpec s) k).B → Lb)) H),
        IsSpanFamily (K.lev (K₁.ftSpec s) k).circ.runSpan Wt p →
          IsSpanFamily s.circ.runSpan (spanFam hDec Wt) (K₁.topRate K t₁ t p k) := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_towDec hK (K₁.ftSpec s) k
  have h : IsSpanDecoder (K.lev (K₁.ftSpec s) k).circ.runSpan s.circ.runSpan
      (K₁.badTop K t₁ t s k) (K.lev (K₁.ftSpec s) k).circ.readR s.circ.readR _
        (compDec Dec (K₁.runDec s.circ)) :=
    hDec.comp (isSpanDecoder_runDec (C := s.circ) hK₁)
  exact ⟨((K₁.compile s.circ).Rec × (s.B → Rb₁)) × J, inferInstance, _, h, fun Wt hW =>
    h.isSpanFamily hW.mem (isLocallyBounded_badTop K₁ K ht s k Wt hp hle hsmall hW.bound)⟩

/-! ### Theorem 15.5 -/

/-- **The distance from the ideal outcome distribution for Hamiltonian noise** (Gottesman,
Theorem 15.5, eqs. (15.97)-(15.104)): for a Hamiltonian model of the simulation with coupling terms
of norm at most `η`, at most `m` of them at each location, and `m η ≤ p_T`, the statistical distance
is at most `e (2 + 3 e)`, `e = (1 + q) ^ T - 1`, `q = Kit.topRate`, `T` the number of locations of
the circuit over the alphabet of registers. -/
theorem statDist_top_le_of_hamModel [Fintype Out] {K₁ : Kit A' A W₁ Sc₁ Rb₁}
    {K : Kit A A W Sc Rb} {t₁ t : ℕ} (hK₁ : K₁.IsFT t₁) (hK : K.IsFT t) (ht : 1 ≤ t)
    {s : KSpec A' Out} (hs : s.circ.IsTerminal) {k : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    (Mh : (K.lev (K₁.ftSpec s) k).circ.HamModel H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) (hle : m * η ≤ K.cohThreshold t)
    (hsmall : (1 + 4 * towerRate (truncConst (K.recSize t) t) t (m * η) k) ^ K₁.recSize t₁ ≤ 2)
    {h₀ : H} (h1 : ‖h₀‖ = 1) :
    statDist (outDistQ (K.lev (K₁.ftSpec s) k).circ.readR (Mh.evolution (Mh.initI h₀)))
        s.circ.cm.ideal ≤
      ((1 + K₁.topRate K t₁ t (m * η) k) ^ (s.n + 2) - 1) *
        (2 + 3 * ((1 + K₁.topRate K t₁ t (m * η) k) ^ (s.n + 2) - 1)) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_topDec_withInput hK₁ hK s k
  exact statDist_le_of_hamModel_of_dec (enc := K.encTow (K₁.ftSpec s) k ∘ₗ K₁.encInL s.B)
    (fun ψ hψ => K.encTow_norm (K₁.ftSpec s) (K₁.encIn_norm hψ) k)
    (K.encTow_input (K₁.ftSpec s) k) hDec hs Mh hη hm
    (fun Wt hW => isLocallyBounded_badTop K₁ K ht s k Wt (by positivity) hle hsmall hW) h1

omit [Nonempty W₁] [Fintype Sc₁] [DecidableEq Sc₁] [Nonempty W] [Fintype Sc] [DecidableEq Sc]
  [Inhabited Lb] in
/-- The rate of the simulation tends to zero with the level below the threshold of `K`. -/
theorem tendsto_topRate (K₁ : Kit A' A W₁ Sc₁ Rb₁) (K : Kit A A W Sc Rb) {t₁ t : ℕ} (ht : 1 ≤ t)
    {p : ℝ} (hp : 0 ≤ p) (hlt : p < K.cohThreshold t) :
    Tendsto (K₁.topRate K t₁ t p) atTop (𝓝 0) := by
  have h := tendsto_towerRate (K.truncConst_recSize_pos t) (by omega : t ≠ 0) hp
    (hlt.trans_le (min_le_right _ _))
  have hc : Continuous (truncRate (K₁.recSize t₁) t₁) := by
    unfold truncRate
    fun_prop
  have h2 := (hc.tendsto 0).comp h
  rwa [show truncRate (K₁.recSize t₁) t₁ 0 = 0 by simp [truncRate]] at h2

/-- **The threshold theorem for non-Markovian noise with registers at the top level** (Gottesman,
Theorem 15.5). Let the gadgets of the kit `K₁`, from the alphabet of registers to the alphabet `A`,
be fault tolerant, let the gadgets of the kit `K` over `A` be fault tolerant for a code correcting
`t ≥ 1` errors, and let the circuit over the alphabet of registers consist of unitary gates and a
terminal measurement whose outcomes are kept in the classical memory. Let `m η < p_T`, the threshold
of `K`. For every `ε > 0`, from some level of `K` on, for every Hamiltonian model of the simulation
(Definition 15.2) with a bath on any Hilbert space, coupling terms of norm at most `η` and at most
`m` of them at each location, and for every mixed state of the bath, the outcome distribution is
within statistical distance `ε` of the ideal one. -/
theorem exists_level_statDist_top [Fintype Out] {K₁ : Kit A' A W₁ Sc₁ Rb₁}
    {K : Kit A A W Sc Rb} {t₁ t : ℕ} (hK₁ : K₁.IsFT t₁) (hK : K.IsFT t) (ht : 1 ≤ t)
    (s : KSpec A' Out) (hs : s.circ.IsTerminal) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hlt : m * η < K.cohThreshold t) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {r : ℕ} (Mh : (K.lev (K₁.ftSpec s) L).circ.HamModel H r),
      (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {ι : Type} (ρ : BathMixture H ι),
        statDist (ρ.law fun h => outDistQ (K.lev (K₁.ftSpec s) L).circ.readR
          (Mh.evolution (Mh.initI h))) s.circ.cm.ideal ≤ ε := by
  have hp : 0 ≤ m * η := by positivity
  have hc := K.truncConst_recSize_pos t
  have h1 : Tendsto (fun L => (1 + 4 * towerRate (truncConst (K.recSize t) t) t (m * η) L) ^
      K₁.recSize t₁) atTop (𝓝 1) := by
    simpa using (((tendsto_towerRate hc (by omega : t ≠ 0) hp
      (hlt.trans_le (min_le_right _ _))).const_mul 4).const_add 1).pow (K₁.recSize t₁)
  have h2 : Tendsto (fun L => (1 + K₁.topRate K t₁ t (m * η) L) ^ (s.n + 2) - 1) atTop
      (𝓝 0) := by
    simpa using (((tendsto_topRate K₁ K (t₁ := t₁) ht hp hlt).const_add 1).pow
      (s.n + 2)).sub_const 1
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((h1.eventually_le_const one_lt_two).and
    (h2.eventually_lt_const (lt_min one_pos (by positivity : 0 < ε / 5))))
  refine ⟨L₀, fun L hL H _ _ _ r Mh hη hm ι ρ => ρ.statDist_law_le fun h₀ h1 => ?_⟩
  obtain ⟨hsmall, he⟩ := hL₀ L hL
  have he0 := one_add_pow_sub_one_nonneg
    (truncRate_nonneg (K₁.recSize t₁) t₁ (towerRate_nonneg (t := t) hc hp L)) (s.n + 2)
  refine (statDist_top_le_of_hamModel hK₁ hK ht hs Mh hη hm hlt.le hsmall h1).trans
    ((mul_two_add_three_mul_le he0 (he.le.trans (min_le_left _ _))).trans ?_)
  have h3 : (1 + K₁.topRate K t₁ t (m * η) L) ^ (s.n + 2) - 1 ≤ ε / 5 :=
    he.le.trans (min_le_right _ _)
  exact (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans (by linarith)

/-! ### Theorem 14.7 -/

variable [Fintype Out]

omit [Nonempty W] [Fintype Sc] [DecidableEq Sc] [Inhabited Lb] in
/-- The rate of the level `l` of a kit tends to `0` below its threshold. -/
theorem tendsto_mul_fragRatio_pow_sum (K : Kit A A W Sc Rb) {t : ℕ} (ht : 1 ≤ t) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t) :
    Tendsto (fun l : ℕ => p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) atTop (𝓝 0) := by
  have hθ0 := K.fragRatio_nonneg t hp0
  have hθ1 := K.fragRatio_lt_one ht hp0 hp
  refine squeeze_zero (g := fun l => p * K.fragRatio t p ^ l)
    (fun l => mul_nonneg hp0 (pow_nonneg hθ0 _)) (fun l => ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul p)
  have hG : l ≤ ∑ j ∈ range l, (t + 1) ^ j :=
    calc l = ∑ _j ∈ range l, 1 := by simp
      _ ≤ _ := sum_le_sum fun j _ => Nat.one_le_pow _ _ (Nat.succ_pos t)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0 hθ1.le hG) hp0

omit [Nonempty W] [Fintype Sc] [DecidableEq Sc] [Inhabited Lb] in
/-- The bound of a kit on the rate of the fragile locations is nonnegative below its threshold. -/
theorem injRate_nonneg (K : Kit A A W Sc Rb) {t : ℕ} (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < K.fragThreshold t) : 0 ≤ K.injRate t p := by
  rw [injRate, injLimit]
  exact mul_nonneg hp0 (add_nonneg zero_le_one
    (div_nonneg (by positivity) (sub_nonneg.2 (K.fragRatio_lt_one ht hp0 hp).le)))

omit [Nonempty W₁] [Fintype Sc₁] [DecidableEq Sc₁] [Nonempty W] [Fintype Sc] [DecidableEq Sc]
  [Inhabited Lb] in
/-- **The rate of the fragile locations of one level of a kit above high levels of another one**
(Gottesman, Theorem 14.7 with Section 13.5): with `p_l = p θ ^ ∑ (t + 1) ^ j`, the sum over
`j < l`, the rate of the locations at the level `l` of `K`, the rate of the fragile locations of one
level of `K₁` above it is at most `x` from some level on, if `x` is above the bound of `K`. -/
theorem exists_level_top_fragRate_le (K₁ : Kit A' A W₁ Sc₁ Rb₁) (K : Kit A A W Sc Rb)
    (t₁ : ℕ) {t : ℕ} (ht : 1 ≤ t) {p x : ℝ} (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t)
    (hx : K.injRate t p < x) : ∃ l₁ : ℕ, ∀ l, l₁ ≤ l →
      K.injRate t p + K₁.glen * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) +
        K₁.exC t₁ * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) ^ (t₁ + 1) ≤ x := by
  have hq := tendsto_mul_fragRatio_pow_sum K ht hp0 hp
  have hx1 : Tendsto (fun l : ℕ => K.injRate t p +
      K₁.glen * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) +
      K₁.exC t₁ * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) ^ (t₁ + 1)) atTop
        (𝓝 (K.injRate t p)) := by
    simpa using ((hq.const_mul (K₁.glen : ℝ)).const_add (K.injRate t p)).add
      ((hq.pow (t₁ + 1)).const_mul (K₁.exC t₁))
  exact eventually_atTop.1 (hx1.eventually_le_const hx)

omit [Nonempty W₁] [Fintype Sc₁] [DecidableEq Sc₁] [Nonempty W] [Fintype Sc] [DecidableEq Sc]
  [DecidableEq Out] [Inhabited Lb] in
/-- **The error of one level of a kit above the level `l` of another one** (Gottesman, Theorem 14.7
with Section 13.5): let `p` be below the threshold of `K`, and let the bound of
`Kit.exists_level_top_fragRate_le` on the rate of the fragile locations be at most `x`. Let the
noisy circuit `N` with `n` locations tolerate faults of the rate `x` at the locations of a kind up
to the error `η` for `τ`, and let noise on `N₁` be noise on `N` with the rates of one level of `K₁`.
Then noise on `N₁` with the rates of the level `l` of `K` gives an outcome distribution within
`η + n C(A₁, t₁ + 1) p_l ^ (t₁ + 1)` of `τ`. -/
theorem statDist_top_le_of_kindTol (K₁ : Kit A' A W₁ Sc₁ Rb₁) (K : Kit A A W Sc Rb)
    (t₁ : ℕ) {t : ℕ} (ht : 1 ≤ t) {p x : ℝ} (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t) {l : ℕ}
    (hx : K.injRate t p + K₁.glen * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) +
      K₁.exC t₁ * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) ^ (t₁ + 1) ≤ x) {n : ℕ}
    (N : NoisyCircuit.{0, 0, 1} (Fin n) Out) (kind : Fin n → Bool) {η : ℝ} {τ : Out → ℝ}
    (hs : N.KindTol kind x η τ) {m : ℕ} (N₁ : NoisyCircuit.{0, 0, 1} (Fin m) Out)
    (kind₁ : Fin m → Bool) (I : Type) [Fintype I] (h₁ : ∀ r : Bool → ℝ, 0 ≤ r →
      ProfileReduces I N₁ N kind₁ kind r (fragStep (K₁.exC t₁) K₁.glen t₁ r)) (ν : AdvNoise N₁ I)
    (hν : ∀ L, ν.rate L ≤ if kind₁ L = true then K.injRate t p
      else p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) :
    statDist ν.out τ ≤
      η + n * (K₁.exC t₁ * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) ^ (t₁ + 1)) := by
  have hq0 : 0 ≤ p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j :=
    mul_nonneg hp0 (pow_nonneg (K.fragRatio_nonneg t hp0) _)
  have hi0 := K.injRate_nonneg ht hp0 hp
  let r : Bool → ℝ := fun b => if b = true then K.injRate t p
    else p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j
  have hr0 : 0 ≤ r := fun b => by cases b <;> simpa [r]
  obtain ⟨ν₁, ho₁, hr₁⟩ := h₁ r hr0 ν hν
  rw [← ho₁, add_comm η]
  refine hs I _ (mul_nonneg (K₁.exC_nonneg t₁) (pow_nonneg hq0 _)) ν₁ fun L => (hr₁ L).trans ?_
  cases h : kind L
  · exact le_rfl
  · exact hx

omit [Nonempty W₁] [Fintype Sc₁] [DecidableEq Sc₁] [Nonempty W] [Fintype Sc] [DecidableEq Sc]
  [DecidableEq Out] [Inhabited Lb] in
/-- **One level of a kit above high levels of another one reaches the error of the circuit**
(Gottesman, Theorem 14.7 with Section 13.5): in the setting of `Kit.statDist_top_le_of_kindTol`, for
every number `n` and every `ε > 0` there is a level `l₀` such that for every `l ≥ l₀` the outcome
distribution for a noisy circuit with `n` locations is within `η + ε` of `τ`. -/
theorem exists_level_top_of_kindTol (K₁ : Kit A' A W₁ Sc₁ Rb₁) (K : Kit A A W Sc Rb)
    (t₁ : ℕ) {t : ℕ} (ht : 1 ≤ t) {p x : ℝ} (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t)
    (hx : K.injRate t p < x) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (N : NoisyCircuit.{0, 0, 1} (Fin n) Out) (kind : Fin n → Bool)
      {η : ℝ} {τ : Out → ℝ}, N.KindTol kind x η τ → ∀ {m : ℕ}
      (N₁ : NoisyCircuit.{0, 0, 1} (Fin m) Out) (kind₁ : Fin m → Bool) (I : Type) [Fintype I],
      (∀ r : Bool → ℝ, 0 ≤ r →
        ProfileReduces I N₁ N kind₁ kind r (fragStep (K₁.exC t₁) K₁.glen t₁ r)) →
      ∀ ν : AdvNoise N₁ I, (∀ L, ν.rate L ≤ if kind₁ L = true then K.injRate t p
        else p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) → statDist ν.out τ ≤ η + ε := by
  obtain ⟨l₁, h₁⟩ := exists_level_top_fragRate_le K₁ K t₁ ht hp0 hp hx
  have hN : Tendsto (fun l : ℕ => (n : ℝ) *
      (K₁.exC t₁ * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) ^ (t₁ + 1))) atTop
        (𝓝 0) := by
    simpa using (((tendsto_mul_fragRatio_pow_sum K ht hp0 hp).pow (t₁ + 1)).const_mul
      (K₁.exC t₁)).const_mul (n : ℝ)
  obtain ⟨l₂, h₂⟩ := eventually_atTop.1 (hN.eventually_le_const hε)
  exact ⟨max l₁ l₂, fun l hl N kind η τ hs m N₁ kind₁ I _ hr ν hν =>
    (statDist_top_le_of_kindTol K₁ K t₁ ht hp0 hp (h₁ l ((le_max_left _ _).trans hl)) N kind hs N₁
      kind₁ I hr ν hν).trans
      (add_le_add_right (h₂ l ((le_max_right _ _).trans hl)) η)⟩

/-- **The error with registers at the top level** (Gottesman, Theorem 14.7 with Section 13.5): in
the setting of `Kit.exists_level_statDist_top_le`, at a level `l` for which the bound of
`Kit.exists_level_top_fragRate_le` on the rate of the fragile locations is at most `x`, noise of
rate at most `p` on the simulation of a circuit `s` gives an outcome distribution within
`η + N C(A₁, t₁ + 1) p_l ^ (t₁ + 1)` of `τ`, `N` the number of locations of `s` and `p_l` the rate
of the level `l` of `K`. -/
theorem statDist_top_le_mul (K₁ : Kit A' A W₁ Sc₁ Rb₁) (K : Kit A A W Sc Rb)
    {t₁ t : ℕ} {fr' : A'.Sh → Bool} {fr : A.Sh → Bool} (hK₁ : K₁.IsFTF t₁ fr')
    (hF₁ : K₁.FragLocal fr' fr) (hK : K.IsFTF t fr) (hF : K.FragLocal fr fr) (ht : 1 ≤ t)
    {p x : ℝ} (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t) {l : ℕ}
    (hx : K.injRate t p + K₁.glen * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) +
      K₁.exC t₁ * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) ^ (t₁ + 1) ≤ x)
    {s : KSpec A' Out} {η : ℝ} {τ : Out → ℝ} (hs : s.FragTol fr' x η τ) (I : Type) [Fintype I]
    (ν : AdvNoise (K.towerF (K₁.ftSpec s) l).noisy I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out τ ≤ η + ((s.n + 2 : ℕ) : ℝ) *
      (K₁.exC t₁ * (p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) ^ (t₁ + 1)) := by
  obtain ⟨ν₀, ho, hr⟩ := K.exists_advNoise_zero_towerF hK hF ht (K₁.ftSpec s) hp0 hp l ν hν
  rw [← ho]
  exact statDist_top_le_of_kindTol K₁ K t₁ ht hp0 hp hx _ _ hs _ _ I (fun r hr =>
    K₁.profileReducesF s.circ hK₁ hF₁.ec hF₁.gad hF₁.one I hr) ν₀ hr

/-- **Theorem 14.7 with registers at the top level** (Gottesman, Theorem 14.7 with Section 13.5).
Let the kit `K` over `A` be fault tolerant with the fragile shapes `fr` for a code correcting
`t ≥ 1` errors, and the kit `K₁` from the alphabet of registers to `A` be fault tolerant with the
fragile shapes `fr'`, the gadgets of both using fragile shapes only in the gadgets of fragile
shapes, at most once. Let `p` be below the threshold of `K`, and let the circuit `s` over the
alphabet of registers tolerate fragile faults of a rate `x` above the bound
`p (1 + (glen + 1) / (1 - θ))` of `K` up to the error `η` for `τ`. For every `ε > 0`, from some
level on, block-local CP noise of rate at most `p` on the simulation gives an outcome distribution
within `η + ε` of `τ`. -/
theorem exists_level_statDist_top_le (K₁ : Kit A' A W₁ Sc₁ Rb₁) (K : Kit A A W Sc Rb) {t₁ t : ℕ}
    {fr' : A'.Sh → Bool} {fr : A.Sh → Bool} (hK₁ : K₁.IsFTF t₁ fr') (hF₁ : K₁.FragLocal fr' fr)
    (hK : K.IsFTF t fr) (hF : K.FragLocal fr fr) (ht : 1 ≤ t) {s : KSpec A' Out} {p x η : ℝ}
    {τ : Out → ℝ} (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t) (hs : s.FragTol fr' x η τ)
    (hx : K.injRate t p < x) {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise (K.towerF (K₁.ftSpec s) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out τ ≤ η + ε := by
  obtain ⟨l₀, h⟩ := exists_level_top_of_kindTol (Out := Out) K₁ K t₁ ht hp0 hp hx (s.n + 2) hε
  refine ⟨l₀, fun l hl I _ ν hν => ?_⟩
  obtain ⟨ν₀, ho, hr⟩ := K.exists_advNoise_zero_towerF hK hF ht (K₁.ftSpec s) hp0 hp l ν hν
  rw [← ho]
  exact h l hl _ _ hs _ _ I (fun r hr =>
    K₁.profileReducesF s.circ hK₁ hF₁.ec hF₁.gad hF₁.one I hr) ν₀ hr

/-- **Theorem 14.7 with registers at the top level, given distillation programs** (Gottesman,
Theorems 10.4 and 14.7 with Section 13.5): given distillation programs for `τ` over the alphabet of
registers at a fragile rate `x` above the bound of `K`, for every `ε > 0` there are a number `r` of
rounds and a level `l₀` such that every level `l ≥ l₀` of the simulation of the program with `r`
rounds, under block-local CP noise of rate at most `p`, has an outcome distribution within `ε` of
`τ`. -/
theorem threshold_top_of_distills (K₁ : Kit A' A W₁ Sc₁ Rb₁) (K : Kit A A W Sc Rb) {t₁ t : ℕ}
    {fr' : A'.Sh → Bool} {fr : A.Sh → Bool} (hK₁ : K₁.IsFTF t₁ fr') (hF₁ : K₁.FragLocal fr' fr)
    (hK : K.IsFTF t fr) (hF : K.FragLocal fr fr) (ht : 1 ≤ t) {p x : ℝ} {τ : Out → ℝ}
    (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t) (hx : K.injRate t p < x) (D : Distills A' fr' τ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise (K.towerF (K₁.ftSpec (D.spec r)) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out τ ≤ ε := by
  obtain ⟨r, hr⟩ := (D.err_lim.eventually_lt_const (half_pos hε)).exists
  obtain ⟨l₀, h⟩ := exists_level_statDist_top_le K₁ K hK₁ hF₁ hK hF ht hp0 hp (D.tol r) hx
    (half_pos hε)
  exact ⟨r, l₀, fun l hl I _ ν hν => (h l hl I ν hν).trans (by linarith)⟩

/-- **Theorem 14.7 with registers at the top level, for fault-tolerant kits** (Gottesman,
Theorem 14.7): for every rate below the threshold of the kit `K` and every `ε > 0`, from some level
of `K` on, block-local CP noise of this rate on the simulation gives an outcome distribution within
`ε` of the ideal one. -/
theorem exists_level_statDist_top_of_isFT {K₁ : Kit A' A W₁ Sc₁ Rb₁} {K : Kit A A W Sc Rb}
    {t₁ t : ℕ} (hK₁ : K₁.IsFT t₁) (hK : K.IsFT t) (ht : 1 ≤ t) (s : KSpec A' Out) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t) {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise (K.towerF (K₁.ftSpec s) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out s.noisy.ideal ≤ ε := by
  obtain ⟨l₀, h⟩ := exists_level_statDist_top_le K₁ K (IsFT.isFTF K₁ hK₁ fun _ => false)
    K₁.fragLocal_false (IsFT.isFTF K hK fun _ => false) K.fragLocal_false ht hp0 hp
    (s.fragTol_ideal (fun _ => rfl) (K.injRate t p + 1)) (lt_add_one _) hε
  exact ⟨l₀, fun l hl I _ ν hν => by simpa using h l hl I ν hν⟩

end Kit

end HilbertMB
