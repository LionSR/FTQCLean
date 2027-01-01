/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.Seq
import FTQCLean.FT.Generic.Kit.UnivDistill

/-!
# A threshold for concatenations whose gadgets grow with the level (Theorems 14.7, 15.5)

In a concatenation of codes with several logical qubits the gadgets of a level act on registers,
and the registers grow with the level (`Kit.levSeq`). The number of locations of an extended
rectangle of the level `m` is at most `a g ^ m`, exponential in `m`. The error rate decreases
faster: below the rate
`Kit.seqThreshold a g t = 1 / (4 (4 a g) ^ (t + 1))` the rate of the level `m` is at most
`p / (2 g ^ (t + 1)) ^ m`, since a level maps the rate `q` to at most
`2 (4 a g ^ m q) ^ (t + 1)` with `t ≥ 1`. So there is a threshold although the gadgets grow.

## Main statements

* `Kit.seqRate_le`, `Kit.fragSeq_false_le`, `Kit.fragSeq_true_le`: the bounds on the rates.
* `Kit.statDist_levSeq_le`, `Kit.statDist_levSeq_le_of_isFT`: **Theorem 14.7** for a sequence of
  gadget tables, with and without fragile shapes.
* `Kit.exists_level_statDist_levSeq`: **Theorem 15.5** for a sequence of gadget tables.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.5, 14.3, 14.7.6, 15.8.3, Theorems 14.7 and 15.5, Lemma 15.7.
-/

open Finset Matrix Filter Topology

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel NonMarkovianModel
  MalignantEnumerator

namespace Kit

/-! ### The recursion of the rates -/

/-- **A rate below the threshold** of a concatenation whose extended rectangles have at most
`a g ^ m` locations at the level `m`, for codes correcting `t` errors. -/
noncomputable def seqThreshold (a g : ℝ) (t : ℕ) : ℝ :=
  1 / (4 * (4 * a * g) ^ (t + 1))

theorem seqThreshold_pos {a g : ℝ} (ha : 1 ≤ a) (hg : 1 ≤ g) (t : ℕ) : 0 < seqThreshold a g t := by
  unfold seqThreshold
  positivity

section Growth

variable {a g p : ℝ} {t : ℕ}

/-- `4 a p ≤ 1 / 16` below the threshold. -/
theorem mul_le_of_le_seqThreshold (ht : 1 ≤ t) (ha : 1 ≤ a) (hg : 1 ≤ g)
    (hp : p ≤ seqThreshold a g t) : 16 * a * p ≤ 1 := by
  have h1 : 1 ≤ 4 * a * g := by nlinarith
  have h2 : (4 * a * g) ^ 2 ≤ (4 * a * g) ^ (t + 1) := pow_le_pow_right₀ h1 (by omega)
  have h3 : 4 * a ≤ (4 * a * g) ^ (t + 1) := by nlinarith
  rw [seqThreshold, le_div_iff₀ (by positivity)] at hp
  rcases le_total p 0 with h | h
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h3 h]

/-- **One level of the recursion**: the rate `p / (2 g ^ (t + 1)) ^ m` is mapped to a rate below
`p / (2 g ^ (t + 1)) ^ (m + 1)`. -/
theorem seq_step_le (ht : 1 ≤ t) (ha : 1 ≤ a) (hg : 1 ≤ g) (hp0 : 0 ≤ p)
    (hp : p ≤ seqThreshold a g t) {m : ℕ} {q C : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ p / (2 * g ^ (t + 1)) ^ m) (hC : C ≤ 2 * (4 * (a * g ^ m)) ^ (t + 1)) :
    C * q ^ (t + 1) ≤ p / (2 * g ^ (t + 1)) ^ (m + 1) := by
  have hg0 : 0 < g := one_pos.trans_le hg
  have hG : 1 ≤ g ^ (t + 1) := one_le_pow₀ hg
  have hB : 1 ≤ (2 * g ^ (t + 1)) ^ m := one_le_pow₀ (by linarith)
  have hp1 : p ≤ 1 := by
    have := mul_le_of_le_seqThreshold ht ha hg hp
    nlinarith
  have hq1 : q ≤ 1 := hq.trans ((div_le_self hp0 hB).trans hp1)
  have h1 : q ^ (t + 1) ≤ q * q := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hq0 hq1 (by omega)) hq0
  have h2 : 2 * (4 * a) ^ (t + 1) * p * (2 * g ^ (t + 1)) ≤ 1 := by
    rw [seqThreshold, le_div_iff₀ (by positivity), mul_pow] at hp
    linarith
  have h3 : (g ^ m) ^ (t + 1) * q ≤ p := by
    have e : (g ^ m) ^ (t + 1) = (g ^ (t + 1)) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h5 : (g ^ (t + 1)) ^ m ≤ (2 * g ^ (t + 1)) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    rw [le_div_iff₀ (by positivity)] at hq
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right h5 hq0]
  calc C * q ^ (t + 1) ≤ 2 * (4 * (a * g ^ m)) ^ (t + 1) * (q * q) := by gcongr
    _ = 2 * (4 * a) ^ (t + 1) * ((g ^ m) ^ (t + 1) * q) * q := by
        rw [← mul_assoc 4 a, mul_pow]
        ring
    _ ≤ 2 * (4 * a) ^ (t + 1) * p * (p / (2 * g ^ (t + 1)) ^ m) := by gcongr
    _ ≤ 1 / (2 * g ^ (t + 1)) * (p / (2 * g ^ (t + 1)) ^ m) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rwa [le_div_iff₀ (by positivity)]
    _ = _ := by
        rw [div_mul_div_comm, one_mul, pow_succ' (2 * g ^ (t + 1))]

/-- The rate of the level `m` is at most `p / 2 ^ m`. -/
theorem seq_le_div_two_pow (hg : 1 ≤ g) (hp0 : 0 ≤ p) (m : ℕ) :
    p / (2 * g ^ (t + 1)) ^ m ≤ p / 2 ^ m := by
  have h1 : 1 ≤ g ^ (t + 1) := one_le_pow₀ hg
  exact div_le_div_of_nonneg_left hp0 (by positivity)
    (pow_le_pow_left₀ zero_le_two (by linarith) m)

/-- The size of the level `m` times its rate is at most `a p / 2 ^ m`. -/
theorem size_mul_le (ha : 1 ≤ a) (hg : 1 ≤ g) {m : ℕ} {q N : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ p / (2 * g ^ (t + 1)) ^ m) (hN : N ≤ a * g ^ m) : N * q ≤ a * p / 2 ^ m := by
  have hg0 : 0 < g := one_pos.trans_le hg
  have h1 : g ≤ g ^ (t + 1) := le_self_pow₀ hg (Nat.succ_ne_zero t)
  have h2 : g ^ m * 2 ^ m ≤ (2 * g ^ (t + 1)) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) m
  rw [le_div_iff₀ (by positivity)] at hq ⊢
  have h3 := mul_le_mul_of_nonneg_right h2 hq0
  calc N * q * 2 ^ m ≤ a * g ^ m * q * 2 ^ m := by gcongr
    _ = a * (g ^ m * 2 ^ m * q) := by ring
    _ ≤ a * p := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

end Growth

variable {Lb : ℕ → Type} [∀ m, Fintype (Lb m)] [∀ m, DecidableEq (Lb m)]
  {A : ∀ m, Alphabet (Lb m)} {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)]
  [∀ m, Fintype (Rb m)] [∀ m, DecidableEq (Rb m)] {Out : Type}
  {K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m)} {t : ℕ} {a g p : ℝ}

/-! ### The rates -/

section Rates

variable (ht : 1 ≤ t) (ha : 1 ≤ a) (hg : 1 ≤ g) (hsz : ∀ m, ((K m).recSize t : ℝ) ≤ a * g ^ m)
  (hp0 : 0 ≤ p) (hp : p ≤ seqThreshold a g t)

include ht ha hg hsz hp0 hp in
/-- **The rate for fault-path operators at the level `m`** is at most `p / (2 g ^ (t + 1)) ^ m`, and
every level satisfies the smallness condition of Lemma 15.7. -/
theorem seqRate_le_and : ∀ m, seqRate K t p m ≤ p / (2 * g ^ (t + 1)) ^ m ∧
    (1 + 4 * seqRate K t p m) ^ (K m).recSize t ≤ 2 := by
  have hsm : ∀ m, seqRate K t p m ≤ p / (2 * g ^ (t + 1)) ^ m →
      (1 + 4 * seqRate K t p m) ^ (K m).recSize t ≤ 2 := fun m h => by
    have h0 := seqRate_nonneg K t hp0 m
    have h1 := size_mul_le ha hg h0 h (hsz m)
    have h2 : a * p / 2 ^ m ≤ a * p := div_le_self (by positivity) (one_le_pow₀ one_le_two)
    have h3 := mul_le_of_le_seqThreshold ht ha hg hp
    have h4 : (1 : ℝ) ≤ (K m).recSize t := Nat.one_le_cast.2 ((K m).recSize_pos t)
    exact one_add_pow_le_two _ (by positivity) (by nlinarith) (by nlinarith)
  intro m
  induction m with
  | zero =>
    have h : seqRate K t p 0 ≤ p / (2 * g ^ (t + 1)) ^ 0 := by
      rw [pow_zero, div_one]
      exact le_rfl
    exact ⟨h, hsm 0 h⟩
  | succ m ih =>
    have h0 := seqRate_nonneg K t hp0 m
    have h1 : seqRate K t p (m + 1) ≤ p / (2 * g ^ (t + 1)) ^ (m + 1) := by
      refine (truncRate_le h0 ih.2).trans (seq_step_le ht ha hg hp0 hp h0 ih.1 ?_)
      have h2 : (((K m).recSize t).choose (t + 1) : ℝ) ≤ (a * g ^ m) ^ (t + 1) := by
        refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) (hsz m) (t + 1))
        exact_mod_cast Nat.choose_le_pow _ _
      rw [truncConst, mul_pow 4, mul_assoc, mul_comm (4 ^ (t + 1) : ℝ)]
      gcongr
    exact ⟨h1, hsm _ h1⟩

include ht ha hg hsz hp0 hp in
/-- **The rate for fault-path operators** at the level `m` is at most `p / 2 ^ m`. -/
theorem seqRate_le (m : ℕ) : seqRate K t p m ≤ p / 2 ^ m :=
  (seqRate_le_and ht ha hg hsz hp0 hp m).1.trans (seq_le_div_two_pow hg hp0 m)

include hsz in
/-- The number of sets of `t + 1` locations of an extended rectangle of the level `m`. -/
theorem exC_le_seq (m : ℕ) : (K m).exC t ≤ (a * g ^ m) ^ (t + 1) := by
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) (hsz m) (t + 1))
  rw [exC]
  exact_mod_cast (Nat.choose_le_choose _ (le_max_left _ (t + 1))).trans (Nat.choose_le_pow _ _)

include ht ha hg hsz hp0 hp in
/-- **The rate of the ordinary locations** at the level `m` is at most `p / (2 g ^ (t + 1)) ^ m`. -/
theorem fragSeq_false_le : ∀ m, fragSeq K t p m false ≤ p / (2 * g ^ (t + 1)) ^ m
  | 0 => by
    rw [pow_zero, div_one]
    exact le_rfl
  | m + 1 => by
    have hg0 : 0 < g := one_pos.trans_le hg
    refine seq_step_le ht ha hg hp0 hp (fragSeq_nonneg K t hp0 m false) (fragSeq_false_le m)
      ((exC_le_seq hsz m).trans ?_)
    have h1 : 0 ≤ a * g ^ m := by positivity
    have h2 : (a * g ^ m) ^ (t + 1) ≤ (4 * (a * g ^ m)) ^ (t + 1) :=
      pow_le_pow_left₀ h1 (by linarith) _
    linarith [pow_nonneg h1 (t + 1)]

include ht ha hg hsz hp0 hp in
/-- **The rate of the fragile locations** at every level is at most `4 a p`. -/
theorem fragSeq_true_le (m : ℕ) : fragSeq K t p m true ≤ 4 * a * p := by
  have h : ∀ m, fragSeq K t p m true ≤ p + (2 * a + 1) * p * (1 - 1 / 2 ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, div_one, sub_self, mul_zero, add_zero]
      exact le_rfl
    | succ m ih =>
      have h0 := fragSeq_nonneg K t hp0 m false
      have h1 := fragSeq_false_le ht ha hg hsz hp0 hp m
      have h2 : ((K m).glen : ℝ) ≤ a * g ^ m := le_trans
        (Nat.cast_le.2 ((Nat.le_add_left _ _).trans (le_max_left _ (t + 1)))) (hsz m)
      have h3 := size_mul_le ha hg h0 h1 h2
      have h4 : (K m).exC t * fragSeq K t p m false ^ (t + 1) ≤ p / 2 ^ (m + 1) :=
        (fragSeq_false_le ht ha hg hsz hp0 hp (m + 1)).trans (seq_le_div_two_pow hg hp0 _)
      change fragSeq K t p m true + (K m).glen * fragSeq K t p m false +
        (K m).exC t * fragSeq K t p m false ^ (t + 1) ≤ _
      refine (add_le_add (add_le_add ih h3) h4).trans (le_of_eq ?_)
      rw [pow_succ]
      field_simp
      ring
  refine (h m).trans ?_
  have h1 : (0 : ℝ) ≤ 1 / 2 ^ m := by positivity
  have h2 : 0 ≤ (2 * a + 1) * p := by positivity
  nlinarith [mul_nonneg h2 h1]

end Rates

/-! ### Theorem 14.7 -/

variable [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)] [∀ m, DecidableEq (Sc m)] [Fintype Out]
  [DecidableEq Out] [∀ m, Inhabited (Lb m)] {fr : ∀ m, (A m).Sh → Bool}

omit [∀ m, Nonempty (W m)] [∀ m, Fintype (Sc m)] [∀ m, DecidableEq (Sc m)] [DecidableEq Out]
  [∀ m, Inhabited (Lb m)] in
/-- **Noise with the rates after `L` levels** on a noisy circuit that tolerates faults of a rate
`x ≥ 4 a p` at the locations of a kind up to the error `η` for `τ` gives an outcome distribution
within `N p / 2 ^ L + η` of `τ`, `N` the number of locations. -/
theorem statDist_le_of_fragSeq (ht : 1 ≤ t) (ha : 1 ≤ a) (hg : 1 ≤ g)
    (hsz : ∀ m, ((K m).recSize t : ℝ) ≤ a * g ^ m) (hp0 : 0 ≤ p) (hp : p ≤ seqThreshold a g t)
    {n L : ℕ} {N : NoisyCircuit.{0, 0, 1} (Fin n) Out} {kind : Fin n → Bool} {x η : ℝ}
    {τ : Out → ℝ} (hs : N.KindTol kind x η τ) (hx : 4 * a * p ≤ x) {I : Type} [Fintype I]
    (ν : AdvNoise N I) (hν : ∀ l, ν.rate l ≤ fragSeq K t p L (kind l)) :
    statDist ν.out τ ≤ (n : ℝ) * (p / 2 ^ L) + η := by
  refine hs I _ (by positivity) ν fun l => (hν l).trans ?_
  cases h : kind l
  · exact (fragSeq_false_le ht ha hg hsz hp0 hp L).trans (seq_le_div_two_pow hg hp0 L)
  · exact (fragSeq_true_le ht ha hg hsz hp0 hp L).trans hx

/-- **Theorem 14.7 for a sequence of gadget tables** (Gottesman, Theorem 14.7 with Section 13.5):
let the tables be fault tolerant with fragile shapes for codes correcting `t ≥ 1` errors, the
gadgets using fragile shapes only in the gadgets of fragile shapes, at most once, and let the
extended rectangles of the level `m` have at most `a g ^ m` locations. Let `p` be at most
`Kit.seqThreshold a g t`, and let the circuit `s` over the alphabet `A L` tolerate fragile faults of
a rate `x ≥ 4 a p` up to the error `η` for `τ`. Then block-local CP noise of rate at most `p` on the
simulation gives an outcome distribution within `N p / 2 ^ L + η` of `τ`, `N` the number of
locations of `s`. -/
theorem statDist_levSeq_le (hK : ∀ m, (K m).IsFTF t (fr (m + 1)))
    (hF : ∀ m, (K m).FragLocal (fr (m + 1)) (fr m)) (ht : 1 ≤ t) (ha : 1 ≤ a) (hg : 1 ≤ g)
    (hsz : ∀ m, ((K m).recSize t : ℝ) ≤ a * g ^ m) (hp0 : 0 ≤ p) (hp : p ≤ seqThreshold a g t)
    {L : ℕ} {s : KSpec (A L) Out} {x η : ℝ} {τ : Out → ℝ} (hs : s.FragTol (fr L) x η τ)
    (hx : 4 * a * p ≤ x) {I : Type} [Fintype I] (ν : AdvNoise (levSeq K L s).noisy I)
    (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out τ ≤ ((s.n + 2 : ℕ) : ℝ) * (p / 2 ^ L) + η := by
  obtain ⟨ν₀, ho, hr⟩ := exists_advNoise_levSeq hK hF hp0 L s ν hν
  rw [← ho]
  exact statDist_le_of_fragSeq ht ha hg hsz hp0 hp hs hx ν₀ hr

/-- **Theorem 14.7 for a sequence of fault-tolerant gadget tables** (Gottesman, Theorem 14.7): the
outcome distribution of the simulation of a circuit with `N` locations by `L` levels is within
`N p / 2 ^ L` of the ideal one. -/
theorem statDist_levSeq_le_of_isFT (hK : ∀ m, (K m).IsFT t) (ht : 1 ≤ t) (ha : 1 ≤ a) (hg : 1 ≤ g)
    (hsz : ∀ m, ((K m).recSize t : ℝ) ≤ a * g ^ m) (hp0 : 0 ≤ p) (hp : p ≤ seqThreshold a g t)
    {L : ℕ} (s : KSpec (A L) Out) {I : Type} [Fintype I] (ν : AdvNoise (levSeq K L s).noisy I)
    (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out s.noisy.ideal ≤ ((s.n + 2 : ℕ) : ℝ) * (p / 2 ^ L) := by
  simpa using statDist_levSeq_le (fr := fun _ _ => false)
    (fun m => IsFT.isFTF (K m) (hK m) fun _ => false) (fun m => (K m).fragLocal_false) ht ha hg hsz
    hp0 hp (s.fragTol_ideal (fun _ => rfl) (4 * a * p)) le_rfl ν hν

/-! ### Theorem 15.5 -/

/-- **The threshold theorem for non-Markovian noise and a sequence of gadget tables** (Gottesman,
Theorem 15.5). Let the tables be fault tolerant for codes correcting `t ≥ 1` errors, let the
extended rectangles of the level `m` have at most `a g ^ m` locations, and let `m η` be at most
`Kit.seqThreshold a g t`. For every `ε > 0` and every bound `T` there is a level from which on, for
every circuit over the alphabet `A L` of at most `T` locations that consists of unitary gates and a
terminal measurement, every Hamiltonian model of its simulation (Definition 15.2) with a bath on any
Hilbert space, coupling terms of norm at most `η` and at most `m` of them at each location, and
every mixed state of the bath, the outcome distribution is within statistical distance `ε` of the
ideal one. -/
theorem exists_level_statDist_levSeq (hK : ∀ m, (K m).IsFT t) (ht : 1 ≤ t) (ha : 1 ≤ a)
    (hg : 1 ≤ g) (hsz : ∀ m, ((K m).recSize t : ℝ) ≤ a * g ^ m) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hle : m * η ≤ seqThreshold a g t) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ s : KSpec (A L) Out, s.circ.IsTerminal → s.n + 2 ≤ T →
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
        (Mh : (levSeq K L s).circ.HamModel H r),
        (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
        (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {ι : Type} (ρ : BathMixture H ι),
          statDist (ρ.law fun h => outDistQ (levSeq K L s).circ.readR
            (Mh.evolution (Mh.initI h))) s.circ.cm.ideal ≤ ε := by
  have hp : 0 ≤ m * η := by positivity
  have h1 : Tendsto (fun L : ℕ => m * η / 2 ^ L) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
        (by norm_num)).const_mul (m * η)
  have h2 : Tendsto (fun L : ℕ => (1 + m * η / 2 ^ L) ^ T - 1) atTop (𝓝 0) := by
    simpa using ((h1.const_add 1).pow T).sub_const 1
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    (h2.eventually_lt_const (lt_min one_pos (by positivity : 0 < ε / 5)))
  refine ⟨L₀, fun L hL s hs hT H _ _ _ r Mh hη hm ι ρ => ρ.statDist_law_le fun h₀ h₀1 => ?_⟩
  have hq0 := seqRate_nonneg K t hp L
  have hq := seqRate_le ht ha hg hsz hp hle L
  have he0 := one_add_pow_sub_one_nonneg hq0 (s.n + 2)
  have he : (1 + seqRate K t (m * η) L) ^ (s.n + 2) - 1 < min 1 (ε / 5) := by
    refine lt_of_le_of_lt (sub_le_sub_right ?_ 1) (hL₀ L hL)
    exact (pow_le_pow_right₀ (by linarith) hT).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) T)
  refine (statDist_levSeq_le_of_hamModel hK hs Mh hη hm
    (fun j _ => (seqRate_le_and ht ha hg hsz hp hle j).2) h₀1).trans
    ((mul_two_add_three_mul_le he0 (he.le.trans (min_le_left _ _))).trans ?_)
  linarith [he.le.trans (min_le_right _ _)]

end Kit

end HilbertMB
