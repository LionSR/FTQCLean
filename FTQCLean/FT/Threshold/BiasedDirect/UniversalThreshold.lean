/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryTower
import FTQCLean.FT.Threshold.AccuracyFamily
import FTQCLean.FT.Threshold.AGP.Grid.UnivThreshold
import FTQCLean.FT.Threshold.BiasedDirect.InjectRates

/-!
# The threshold of universal computation under biased noise

`BiasedDirect.univFamily` is the family of the simulations of the circuits of `H`, `S`, `T` and
`CNOT` against biased noise. A circuit is compiled to preparations, `CNOT`s, measurements and magic
states `|Y⟩`, `|A⟩` (`BS5Fac.wordF`), and the magic states are distilled by rounds that correct one
bad input, behind five rounds with repeated attempts (`BS5Fac.FCirc.purified`). The result runs on
levels of the `[[25, 1, 5]]` code with injection of the magic states (`BS5Inj.jlevel`), and every
location of the top level is encoded with direct parity measurements and Bell pairs on blocks of
seven qubits; a magic state enters this last encoding as one bare qubit
(`BiasedDirect.injSchemeNoisy`).

If the dephasing faults have rate at most `3.51 × 10⁻³` and the other faults at most the `10⁴`-th
part of it, then the noise on the top level has the rate `3 / 10 ^ 6` at all locations but the
waits of the magic register, which is below the threshold of the code, and the rate `577 / 10 ^ 4`
at these waits. The levels below add at most `297 / 10 ^ 6` to the latter rate, and the
distillation works from `29/500`. So the value `3.51 × 10⁻³` of arXiv:0710.1301, which the book
quotes as `3.5 × 10⁻³`, is tolerated by universal computation
(`BiasedDirect.univFamily_toleratesOn`).

**Scope restriction (Pauli noise):** a fault path is an adversarial local stochastic choice of
locations with arbitrary Pauli faults, dephasing faults and other faults separately; classical
processing takes no time and has no faults. See `docs/paper-gaps/biased_noise_scheme.tex`.

## Main definitions

* `BiasedDirect.univFamily`, `BiasedDirect.univClass`: the family, and noise of bias `η`.

## Main statements

* `BiasedDirect.ideal_univFamily`: **the ideal outcome distribution of every level is that of the
  circuit.**
* `BiasedDirect.univFamily_toleratesOn`: **the rate `3.51 × 10⁻³` is tolerated for the bias `10⁴`.**
* `BiasedDirect.thresholdOn_univFamily_ge`: the threshold for this noise.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 15.5, which quotes the rates `3.5 × 10⁻³` and `3.5 × 10⁻⁷`.
-/

open Finset CSSTower
open BS5Compile (CTGate word)
open BS5Fac (FCirc wordF wf_wordF tol_wordF)
open BS5Inj (MagicU JLevel jlevel jgood_level kC)
open BS5Causal (jcn credTo credTo_out rate_credTo jcn_zero_ideal)

/-- **The noise without faults.** -/
theorem AdvNoise.exists_rate_eq_zero {Loc Out : Type} [DecidableEq Loc] [Fintype Out]
    {N : NoisyCircuit Loc Out} (r : N.Real ∅) :
    ∃ ν : AdvNoise N Unit, ν.out = N.ideal ∧ ∀ l, ν.rate l = 0 := by
  refine ⟨{ w := fun _ => 1, w_nonneg := fun _ => zero_le_one, w_sum := by simp
            path := fun _ => ∅, real := fun _ => r, rate := fun _ => 0
            sum_superset_le := fun S => ?_ }, ?_, fun _ => rfl⟩
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    · rw [sum_filter, sum_congr rfl fun _ _ => ite_eq_right fun h => hS.ne_empty
        (subset_empty.mp h), sum_const_zero]
      exact prod_nonneg fun _ _ => le_rfl
  · funext x
    change ∑ _i : Unit, 1 * N.out r x = _
    rw [univ_unique, sum_singleton, one_mul, N.out_empty r]

/-- **A noise with one fault path and rates below one has no faults.** -/
theorem AdvNoise.out_eq_ideal_of_rate_lt_one {Loc Out : Type} [DecidableEq Loc] [Fintype Out]
    {N : NoisyCircuit Loc Out} (ν : AdvNoise N Unit) (h : ∀ l, ν.rate l < 1) :
    ν.out = N.ideal := by
  have hw : ν.w () = 1 := by simpa using ν.w_sum
  have hp : ν.path () = ∅ := by
    refine eq_empty_of_forall_notMem fun l hl => absurd (h l) (not_lt.mpr ?_)
    have h1 := ν.sum_superset_le {l}
    rwa [prod_singleton, sum_filter, univ_unique, sum_singleton, ite_eq_left
      (singleton_subset_iff.mpr hl), hw] at h1
  funext x
  change ∑ i, ν.w i * N.out (ν.real i) x = _
  rw [univ_unique, sum_singleton]
  change ν.w () * N.out (ν.real ()) x = _
  rw [hw, one_mul, N.out_eq_ideal _ hp]

namespace BiasedDirect

open FibonacciScheme

/-! ### The circuits -/

section Word

variable {n k : ℕ} (g : Fin k → CTGate (Fin n))

/-- **The circuit with `10 + l` rounds of distillation** for a list of gates. -/
noncomputable abbrev distF (l : ℕ) : FCirc (Fin n → F2) :=
  (FCirc.rounds (5 + l) (wordF g)).purified

/-- **The circuit works from raw states of the rate `29/500`.** -/
theorem reaches_distF (l : ℕ) : (distF g l).Reaches (fun y => ‖word g (Pi.single 0 1) y‖ ^ 2)
    (fun _ => 29 / 500) (Fintype.card (wordF g).S * (1 / 450 * (1 / 2) ^ 2 ^ l)) :=
  FCirc.reaches_purified (wf_wordF g) (tol_wordF g) l

theorem wf_distF (l : ℕ) : (distF g l).WF := (reaches_distF g l).1

theorem bornLaw_distF (l : ℕ) :
    ((distF g l).toU (wf_distF g l)).bornLaw = fun y => ‖word g (Pi.single 0 1) y‖ ^ 2 :=
  FCirc.Reaches.bornLaw_toU _ (FCirc.reaches_purified_zero (wf_wordF g) (tol_wordF g) (5 + l))

/-- **The tower with injection** of this circuit. -/
noncomputable abbrev distM (l : ℕ) : MagicU ((distF g l).toU (wf_distF g l)).withWaits :=
  MagicU.waits _

/-- **The circuit of the level `l + 1`**: `10 + l` rounds of distillation at the bottom of `1 + l`
levels of the `[[25, 1, 5]]` code. -/
noncomputable abbrev distX (l : ℕ) :
    JLevel ((distF g l).toU (wf_distF g l)).withWaits :=
  jlevel (distM g l) (1 + l)

/-- The bare circuit, with bare magic states at the first waits of the magic register. -/
noncomputable abbrev bareN : NoisyCircuit ((wordF g).L ⊕ (wordF g).Q) (Fin n → F2) :=
  jcn (MagicU.waits ((wordF g).toU (wf_wordF g))) 0

theorem ideal_bareN : (bareN g).ideal = fun y => ‖word g (Pi.single 0 1) y‖ ^ 2 := by
  refine (jcn_zero_ideal _).trans ((BS5Inj.bornLaw_withWaits _).trans ?_)
  funext y
  refine (FCirc.bornLaw_toU _ (wf_wordF g) y).trans ?_
  refine (tol_wordF g ∅ rfl (fun _ => false) (wordF g).w0 (fun _ _ => rfl) y).trans ?_
  rw [FCirc.sum_norm_inVec_w0_sq, mul_one]

theorem nonempty_bareN : Nonempty ((bareN g).Real ∅) :=
  ⟨⟨fun _ => 0, fun _ _ _ => rfl, fun _ _ _ _ => rfl, (bareN g).isProbDist_ideal⟩⟩

theorem nonempty_injScheme (l i : ℕ) :
    Nonempty ((injSchemeNoisy (jgood_level (distM g l) i)).Real ∅) :=
  ⟨⟨0, fun _ => ⟨fun _ => Op.dephasing_zero _ _, fun _ _ => rfl⟩⟩⟩

theorem isProbDist_word : IsProbDist fun y => ‖word g (Pi.single 0 1) y‖ ^ 2 :=
  ideal_bareN g ▸ (bareN g).isProbDist_ideal

end Word

/-! ### The family -/

/-- **The family of the simulations of the circuits of `H`, `S`, `T` and `CNOT` against biased
noise** (Gottesman, Definition 14.10 and Section 15.5). A circuit is a list of `k` gates on `n`
qubits, which start in `|0⟩` and are measured at the end. The level `0` of its tower is the
circuit of preparations, `CNOT`s, measurements and bare magic states; the level `l + 1` is the
encoded circuit with injection of `1 + l` levels of the `[[25, 1, 5]]` code and `10 + l` rounds of
distillation, with two kinds of faults at every location. -/
noncomputable abbrev univFamily : ProtocolFamily.{0, 0, 0, 0} :=
  ProtocolFamily.ofAccurate (fun C : Σ n k : ℕ, Fin k → CTGate (Fin n) => bareN C.2.2)
    (fun C l => injSchemeNoisy (jgood_level (distM C.2.2 l) (1 + l)))
    (fun C => nonempty_bareN C.2.2) fun C l => nonempty_injScheme C.2.2 l (1 + l)

/-- **Noise of bias `η`**: the faults that are not dephasing have at most the `η`-th part of every
bound of the rates. -/
def univClass (η : ℝ) : univFamily.NoiseClass
  | _, 0, _, _, _ => True
  | _, _ + 1, _, _, ν => ∀ ε, (∀ L, ν.rate L ≤ ε) → ∀ y, ν.rate (.inr y) ≤ ε / η

/-- The rates of the level, which the tower and the distillation tolerate. -/
theorem inj_rates : 0 ≤ (3 / 10 ^ 6 : ℝ) ∧ 0 ≤ (577 / 10 ^ 4 : ℝ) ∧
    kC * (3 / 10 ^ 6) ^ 2 ≤ 1 / 2 ∧ (577 / 10 ^ 4 : ℝ) + 99 * (3 / 10 ^ 6) ≤ 29 / 500 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  rw [kC, BS5Tower.choose_5785]
  norm_num

/-- The ratio of the rate of the level to the threshold of the `[[25, 1, 5]]` code. -/
theorem inj_ratio : 0 < BS5Tower.towerThreshold ∧ BS5Tower.towerThreshold < 1 ∧
    0 ≤ 3 / 10 ^ 6 / BS5Tower.towerThreshold ∧ 3 / 10 ^ 6 / BS5Tower.towerThreshold ≤ 1 ∧
      (3 / 10 ^ 6 / BS5Tower.towerThreshold) ^ 3 ≤ 1 / 2 := by
  have h1 := BS5Inj.kC_mul_sq_towerThreshold
  have h0 : 0 < BS5Tower.towerThreshold := thresholdRate_pos BS5Inj.kC_pos
  have hk : 1 < kC := by
    rw [kC, BS5Tower.choose_5785]
    norm_num
  have h2 : (3 / 10 ^ 6 / BS5Tower.towerThreshold) ^ 2 = kC * (3 / 10 ^ 6) ^ 2 := by
    rw [div_pow, div_eq_iff (by positivity)]
    linear_combination (-(3 / 10 ^ 6 : ℝ) ^ 2) * h1
  have h3 := h2.trans_le inj_rates.2.2.1
  have h4 : 0 ≤ 3 / 10 ^ 6 / BS5Tower.towerThreshold := by positivity
  have h6 : BS5Tower.towerThreshold < 1 := by
    by_contra hn
    have h7 : 1 ≤ BS5Tower.towerThreshold ^ 2 := one_le_pow₀ (not_lt.mp hn)
    nlinarith
  generalize 3 / 10 ^ 6 / BS5Tower.towerThreshold = x at h3 h4
  have h5 : x ≤ 1 := by nlinarith
  refine ⟨h0, h6, h4, h5, ?_⟩
  calc x ^ 3 = x ^ 2 * x := by ring
    _ ≤ 1 / 2 * 1 := mul_le_mul h3 h5 h4 (by norm_num)
    _ = 1 / 2 := mul_one _

section Accuracy

variable {n k : ℕ} (g : Fin k → CTGate (Fin n)) (l : ℕ)

/-- **Accuracy**: under biased noise with rates at most `3.51 × 10⁻³` and `3.51 × 10⁻⁷` the level
`l + 1` gives the outcome distribution of the circuit up to an error that is doubly exponentially
small in `l`. -/
theorem statDist_injScheme_le {I : Type} [Fintype I]
    (ν : AdvNoise (injSchemeNoisy (jgood_level (distM g l) (1 + l))) I)
    (hν : ∀ x, ν.rate (.inl x) ≤ 351 / 10 ^ 5) (hν' : ∀ x, ν.rate (.inr x) ≤ 351 / 10 ^ 9) :
    statDist ν.out (fun y => ‖word g (Pi.single 0 1) y‖ ^ 2) ≤ Fintype.card (distF g l).L *
      (BS5Tower.towerThreshold * (3 / 10 ^ 6 / BS5Tower.towerThreshold) ^ 3 ^ (1 + l)) +
        Fintype.card (wordF g).S * (1 / 450 * (1 / 2) ^ 2 ^ l) := by
  obtain ⟨ν', h1, h2⟩ := exists_reduce_injScheme _ ν hν hν'
  obtain ⟨h3, h4, h5, h6⟩ := inj_rates
  rw [← h1]
  refine FCirc.statDist_jcn_le _ (reaches_distF g l) (isProbDist_word g) h3 h4 h5 h6 (1 + l) ν'
    (fun x hx => ?_) fun r hr => ?_
  · rw [h2, ite_eq_right]
    intro hm
    obtain ⟨r, hr, he⟩ := mem_image.mp hm
    exact hx r hr he.symm
  · exact ((h2 _).trans (ite_eq_left (mem_image_of_mem _ hr))).le

/-- The ideal outcome distribution of the scheme is that of the circuit. -/
theorem ideal_injScheme (i : ℕ) : (injSchemeNoisy (jgood_level (distM g l) i)).ideal =
    fun y => ‖word g (Pi.single 0 1) y‖ ^ 2 := by
  obtain ⟨r⟩ := nonempty_injScheme g l i
  obtain ⟨ν, h1, h2⟩ := AdvNoise.exists_rate_eq_zero r
  obtain ⟨ν', h3, h4⟩ := exists_reduce_injScheme _ ν (fun x => by rw [h2]; positivity)
    fun x => by rw [h2]; positivity
  obtain ⟨h5, h6, h7, h8⟩ := inj_rates
  obtain ⟨h9, h10⟩ := rate_credTo (distM g l) i ν' h5 h6 (fun x hx => by
    rw [h4, ite_eq_right]
    intro hm
    obtain ⟨r, hr, he⟩ := mem_image.mp hm
    exact hx r hr he.symm) fun r hr => ((h4 _).trans (ite_eq_left (mem_image_of_mem _ hr))).le
  rw [← h1, ← h3, ← credTo_out (distM g l) i ν',
    AdvNoise.out_eq_ideal_of_rate_lt_one (credTo (distM g l) i ν') fun x => ?_,
    jcn_zero_ideal, BS5Inj.bornLaw_withWaits]
  · exact bornLaw_distF g l
  · by_cases hx : x ∈ (distM g l).R.image (distM g l).wl
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
      refine (h10 r hr).trans_lt ((BS5Inj.ωR_le i _ h5 h7).trans_lt (h8.trans_lt (by norm_num)))
    · refine (h9 x fun r hr he => hx (mem_image.mpr ⟨r, hr, he.symm⟩)).trans_lt ?_
      obtain ⟨h11, h12, h13, h14, -⟩ := inj_ratio
      rw [BS5Inj.cR_eq]
      exact (mul_le_of_le_one_right h11.le (pow_le_one₀ h13 h14)).trans_lt h12

end Accuracy

/-- **The ideal outcome distribution of every level is that of the circuit**: the probability of the
outcome `y` is `|⟨y| g_k ⋯ g_1 |0⟩|²`. -/
theorem ideal_univFamily (C : univFamily.Circ) : ∀ l, (univFamily.tower C l).ideal =
    fun y => ‖word C.2.2 (Pi.single 0 1) y‖ ^ 2
  | 0 => ideal_bareN C.2.2
  | l + 1 => ideal_injScheme C.2.2 l (1 + l)

/-! ### The size -/

/-- **The overhead of the encoding**: a constant number of locations for every location of the
level. -/
theorem exists_card_injSchemeL : ∃ m : ℕ, ∀ {Out : Type} {A : BS5Tower.UCirc Out} (X : JLevel A),
    Fintype.card (InjSchemeL X ⊕ InjSchemeL X) ≤ m * (Fintype.card X.lv.B.L + #X.R) := by
  have key : ∀ B : SelectCircuit (Bool × Frame 20), ∃ m : ℕ, ∀ {Out : Type}
      {A : BS5Tower.UCirc Out} (X : JLevel A),
      Fintype.card (DirInjL (injSet X) 20 3 3 2 B ⊕ DirInjL (injSet X) 20 3 3 2 B) ≤
        m * (Fintype.card X.lv.B.L + #X.R) := fun B => by
    refine ⟨2 * (8 * Fintype.card B.L + 4 * Fintype.card (rawPart (2 * 3 + 1)).L +
      Fintype.card (Addr 20) * Fintype.card (CellL 3 2)), fun X => ?_⟩
    have h1 : #(injSet X) ≤ #X.R := card_image_le
    have h2 : Fintype.card (DirInjL (injSet X) 20 3 3 2 B) =
        Fintype.card X.lv.B.L * 2 * (4 * Fintype.card B.L) +
          #(injSet X) * (4 * Fintype.card (rawPart (2 * 3 + 1)).L) +
            Fintype.card (Addr 20) * Fintype.card X.lv.B.L * Fintype.card (CellL 3 2) := by
      rw [Fintype.card_sum, Fintype.card_sigma, Fintype.sum_sum_type]
      refine congrArg₂ _ (congrArg₂ _ ((sum_const_nat (m := 4 * Fintype.card B.L) fun _ _ =>
        (Fintype.card_prod _ _).trans (congrArg (· * _) (Fintype.card_fin _))).trans ?_)
          ((sum_const_nat (m := 4 * Fintype.card (rawPart (2 * 3 + 1)).L) fun _ _ =>
            (Fintype.card_prod _ _).trans (congrArg (· * _) (Fintype.card_fin _))).trans ?_)) ?_
      · rw [card_univ, Fintype.card_prod, Fintype.card_bool]
      · rw [card_univ, Fintype.card_coe]
      · rw [Fintype.card_prod, Fintype.card_prod]
    rw [Fintype.card_sum, h2]
    generalize Fintype.card X.lv.B.L = a, Fintype.card B.L = b,
      Fintype.card (rawPart (2 * 3 + 1)).L = w, Fintype.card (Addr 20) = x,
      Fintype.card (CellL 3 2) = y
    have h3 := Nat.mul_le_mul_right (4 * w) h1
    calc _ ≤ 2 * (a * 2 * (4 * b) + #X.R * (4 * w) + x * a * y) := by omega
      _ ≤ 2 * (a * 2 * (4 * b) + #X.R * (4 * w) + x * a * y) +
          2 * ((8 * b + x * y) * #X.R + 4 * w * a) := Nat.le_add_right _ _
      _ = _ := by ring
  exact key (dirPair 19).1

/-! ### The threshold -/

/-- **The size of the circuit at the bottom.** -/
theorem exists_card_distF : ∃ c : ℕ, ∀ {n k : ℕ} (g : Fin k → CTGate (Fin n)) (l : ℕ),
    (distF g l).size ≤ c * 241 ^ l *
      (Fintype.card (wordF g).L + Fintype.card (wordF g).Q) := by
  obtain ⟨c, hc⟩ := FCirc.exists_size_purified_le
  refine ⟨c * (241 ^ 5 * 2), fun g l => ?_⟩
  refine ((hc _).trans (Nat.mul_le_mul_left c ((FCirc.size_rounds_le (5 + l) (wordF g)).trans
    (Nat.mul_le_mul_left _ (wordF g).size_le)))).trans_eq ?_
  ring

/-- **The size of the level `l + 1`.** -/
theorem exists_card_univFamily : ∃ c : ℕ, ∀ {n k : ℕ} (g : Fin k → CTGate (Fin n)) (l : ℕ),
    Fintype.card (InjSchemeL (distX g l) ⊕ InjSchemeL (distX g l)) ≤ c * (2955 * 241) ^ l *
      (Fintype.card (wordF g).L + Fintype.card (wordF g).Q) := by
  obtain ⟨m, hm⟩ := exists_card_injSchemeL
  obtain ⟨c, hc⟩ := exists_card_distF
  refine ⟨m * (2955 * (2 * c)), fun g l => ?_⟩
  have h1 := BS5Inj.card_jlevel_le (distM g l) (1 + l)
  have h2 := BS5Inj.card_R_jlevel_le (distM g l) (1 + l)
  have h3 : Fintype.card ((distF g l).toU (wf_distF g l)).withWaits.C.L =
      Fintype.card (distF g l).L + Fintype.card (distF g l).Q := Fintype.card_sum
  have h4 : #(distM g l).R = Fintype.card (distF g l).Q := card_univ
  have h5 : Fintype.card (distF g l).L + Fintype.card (distF g l).Q ≤ (distF g l).size :=
    Nat.le_add_right _ _
  rw [h3, h4] at h1
  rw [h4] at h2
  have h6 := Nat.mul_le_mul_left (2955 ^ (1 + l)) (show Fintype.card (distF g l).L +
    Fintype.card (distF g l).Q + Fintype.card (distF g l).Q ≤ 2 * (distF g l).size by omega)
  refine ((hm (distX g l)).trans (Nat.mul_le_mul_left m (((Nat.add_le_add_left h2 _).trans
    (h1.trans h6)).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (hc g l)))))).trans_eq ?_
  rw [pow_add, mul_pow]
  ring

/-- **Universal computation is simulated under noise of bias `10⁴` and rate `3.51 × 10⁻³`** with
polylogarithmic overhead (P. Aliferis and J. Preskill, arXiv:0710.1301; Gottesman, Section 15.5,
which quotes `3.5 × 10⁻³` and `3.5 × 10⁻⁷`): the dephasing faults have rate at most
`3.51 × 10⁻³` and the other faults at most `3.51 × 10⁻⁷`. -/
theorem univFamily_toleratesOn :
    univFamily.ToleratesOn (univClass (10 ^ 4)) (351 / 10 ^ 5) := by
  obtain ⟨a, ha⟩ := exists_card_distF
  obtain ⟨b, hb⟩ := exists_card_univFamily
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 2955 * 241 := ⟨_, rfl⟩
  rw [← hD] at hb
  have hD1 : 241 ≤ D := by omega
  have hD2 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ 241 by norm_num).trans hD1
  obtain ⟨K, d, -, -, hK⟩ := AGP.Grid.exists_level (A := a + 1) (D := D)
    (by linarith [Nat.cast_nonneg (α := ℝ) a]) hD2 0
  refine ⟨b * K, d, fun C ε hε => ?_⟩
  set N : ℝ := (Fintype.card (univFamily.Loc C 0) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hN' : N = ((Fintype.card (wordF C.2.2).L + Fintype.card (wordF C.2.2).Q : ℕ) : ℝ) :=
    congrArg (Nat.cast (R := ℝ)) Fintype.card_sum
  obtain ⟨t, ht1, ht2⟩ := hK N ε hN hε
  rw [Nat.zero_add] at ht1 ht2
  refine ⟨t + 1, ?_, fun I _ ν hη hν => ?_⟩
  · have h1 := Nat.cast_le (α := ℝ).mpr (hb C.2.2 t)
    rw [Nat.cast_mul, ← hN', Nat.cast_mul, Nat.cast_pow] at h1
    calc _ ≤ b * (D : ℝ) ^ t * N := h1
      _ ≤ b * (K * max 1 (Real.log (N / ε)) ^ d) * N := by gcongr
      _ = _ := by ring
  · change statDist ν.out (bareN C.2.2).ideal ≤ ε
    rw [ideal_bareN]
    have h1 := statDist_injScheme_le C.2.2 t ν (fun x => hν (.inl x)) fun x =>
      (hη _ hν x).trans (by norm_num)
    obtain ⟨h2, h3, h4, h5, h6⟩ := inj_ratio
    refine h1.trans (le_trans ?_ ht2)
    have h7 : (Fintype.card (distF C.2.2 t).L : ℝ) ≤ a * (D : ℝ) ^ t * N := by
      have h8 : Fintype.card (distF C.2.2 t).L ≤ (distF C.2.2 t).size :=
        (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
      have h9 := Nat.cast_le (α := ℝ).mpr ((h8.trans (ha C.2.2 t)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hD1 t))))
      rwa [Nat.cast_mul, ← hN', Nat.cast_mul, Nat.cast_pow] at h9
    have h8 : (Fintype.card (wordF C.2.2).S : ℝ) ≤ N := by
      rw [hN']
      exact Nat.cast_le.mpr ((Fintype.card_le_of_injective _ (wordF C.2.2).sq_inj).trans
        (Nat.le_add_left _ _))
    have h9 : (1 : ℝ) ≤ (D : ℝ) ^ t := one_le_pow₀ hD2
    have h10 : (3 / 10 ^ 6 / BS5Tower.towerThreshold) ^ 3 ^ (1 + t) ≤ (1 / 2) ^ 2 ^ t := by
      rw [pow_add, pow_one, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) h6 _).trans (pow_le_pow_of_le_one (by norm_num)
        (by norm_num) (Nat.pow_le_pow_left (by norm_num) t))
    have h11 := mul_le_mul h3.le h10 (by positivity) zero_le_one
    rw [one_mul] at h11
    set H : ℝ := (1 / 2) ^ 2 ^ t
    have hH : 0 ≤ H := by positivity
    calc _ ≤ a * (D : ℝ) ^ t * N * H + N * (1 / 450 * H) := by gcongr
      _ ≤ a * (D : ℝ) ^ t * N * H + (D : ℝ) ^ t * (N * H) := by
          refine add_le_add_right ?_ _
          linarith [le_mul_of_one_le_left (mul_nonneg hN hH) h9, mul_nonneg hN hH]
      _ = _ := by ring

/-- **The threshold of universal computation under noise of bias `10⁴` is at least
`3.51 × 10⁻³`.** -/
theorem thresholdOn_univFamily_ge :
    351 / 10 ^ 5 ≤ univFamily.thresholdOn (univClass (10 ^ 4)) :=
  le_csSup ⟨1, fun _ h => h.1.2⟩ ⟨⟨by norm_num, by norm_num⟩, univFamily_toleratesOn⟩

end BiasedDirect
