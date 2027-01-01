/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.TowerTime
import FTQCLean.FT.Tower.Magic.WordSize

/-!
# Factories for Clifford + `T` circuits, with all their waits

`CDist.wordConsumer` is a factory for the output of a Clifford + `T` circuit. Here it gets a
location for every time step in which a qubit waits.

## Main statements

* `CDist.wordTower`: the tower over a word, with its waits and its schedule. `tight_wordTower`: it
  has no unlisted waits. `lag_wordTower`: with `n` levels a gate that depends on outcomes acts more
  than `270 ^ n` steps after them.
* `CDist.wordTower_out` (**the output of the tower**): the statement of `CDist.word_out`.
* `CDist.failWeight_wordEnd_le`, `CDist.card_wordTower_le`: the failure weight and the size.
* `CDist.inTime_wordTower`, `CDist.time_wordTower_le`: the time of the factory.
* `CDist.exists_level_waits`: for a failure weight `ε` a factory has at most
  `12096 M² (4 log₂ (M² / ε)) ^ 27` locations, and takes at most so many time steps.

## Restrictions

* Pauli faults that are fixed before the circuit runs.
* The classical computation has no faults. The number of its steps is not analysed.
* The gates act one after another. So the number of waits grows like `M²`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 6 (factories of polylogarithmic overhead). The source does not state
the power of the logarithm. The number `27` is not from the source.
-/

open Finset Matrix

namespace CDist

open CSSTower HTower STower ATower MTower MInj DistillTower MagicRealize

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι)

/-- The word ends with one wait on every output. -/
noncomputable def wordEnd : (wordConsumer g).EndWaits where
  P := (univ : Finset (TIdx g)).toList.map (fun r => (Sum.inl r, .wait (tQ g r))) ++
    ((univ : Finset (ι ⊕ CIdx g)).toList.map (fun x => (Sum.inr (Sum.inl x), .prep (pQ g x))) ++
      (progG g).map (fun x => (Sum.inr (Sum.inr x.1), x.2)))
  prog := by
    refine Eq.trans ?_ (prog_wordConsumer g).symm
    exact (List.append_assoc _ _ _).trans (congrArg _ (List.append_assoc _ _ _))
  rk_le i l := by
    rcases l with r | x | p | q
    · exact Nat.zero_le _
    · exact Nat.add_le_add_right (Nat.zero_le _) 1
    · exact Nat.add_le_add_right (Nat.add_le_add_right (rkL_lt (ι := ι) p.1 p.2).le 1) 1
    · exact le_rfl

/-- **The factory of a word with all its waits**, with `r` rounds of distillation and `n` levels. -/
noncomputable abbrev wordTower (r n : ℕ) : TInj (TIdx g × (Fac.depth r).Lv) ι
    (compW (wordConsumer g).A (wordConsumer g).M (Fac.depth r)).rk :=
  ((wordEnd g).timed (Fac.depth r)).tower n

/-- There are no unlisted waits. -/
theorem tight_wordTower (r n : ℕ) : (wordTower g r n).Tight :=
  TInj.Tight.tower (InjCircuit.Layers.tight_timed _) n

/-- **There is time to decode**: a gate that depends on outcomes acts more than `270 ^ n` steps
after them. -/
theorem lag_wordTower (r n : ℕ) : (wordTower g r n).Lag (blockTime ^ n + 3) :=
  TInj.Lag.tower (InjCircuit.Layers.lag_timed _) n

/-- **A factory with all its waits for the output of a Clifford + `T` circuit.** The statement is
that of `word_out`, and the faults `E` can also be at the waits: the corrected output is a mixture
of the vectors `P_e U |0…0⟩`, `U` the matrix of the word. The error `e` is zero at the output `q`
unless there is a fault next to it. -/
theorem wordTower_out (r n : ℕ) {Φ : Finset (wordTower g r n).X.C.L}
    {E : (wordTower g r n).X.C.L → Fault} (hF : ∀ s, s ∉ Φ → E s = 0)
    (hm : ∀ S ∈ (wordEnd g).malSet (Fac.depth r),
      ¬ S ⊆ (((wordEnd g).timed (Fac.depth r)).sim n).fail Φ) :
    ∃ (c : (TIdx g × (Fac.depth r).L → Bool) × ((wordConsumer g).A.C.L → Bool) → ℝ)
      (e : (TIdx g × (Fac.depth r).L → Bool) × ((wordConsumer g).A.C.L → Bool) →
        (ι → Bool) × (ι → Bool)),
      (∀ x, 0 ≤ c x) ∧ ∑ x, c x = 1 ∧
      (∀ x q, ¬ (((wordEnd g).timed (Fac.depth r)).sim n).hit q Φ →
        (e x).1 q = false ∧ (e x).2 q = false) ∧
      ∀ a a' : ι → Bool,
        ∑ s, (wordTower g r n).X.physVal sigmaT E a a' s =
          (∑ x, (c x : ℂ) * F2.sign ℂ (F2.ofBool (sgnI (e x) a a'))) *
            (star (wordState g) ⬝ᵥ (pmat (toF a) (toF a') *ᵥ wordState g)) := by
  obtain ⟨c, e, h1, h2, h3, h4⟩ := (wordEnd g).timed_out (Fac.depth r) n hF hm
  refine ⟨fun x => c x.1 * recWeight g x.2, fun x => e x.1 x.2,
    fun x => mul_nonneg (h1 _) (recWeight_nonneg g _), ?_, fun x => h3 x.1 x.2, fun a a' => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum, sum_recWeight, mul_one, h2]
  · rw [h4, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun mf _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    have h5 : e mf s + (wordConsumer g).cor s = e mf s := add_zero _
    rw [h5, ideal_word, Complex.ofReal_mul]
    ring

/-! ### The size and the failure weight -/

/-- The size before the levels, with the raw magic states. -/
theorem card_timed_word_le (r : ℕ) :
    Fintype.card ((wordEnd g).timed (Fac.depth r)).X.C.L +
      Fintype.card (TIdx g × (Fac.depth r).Lv) ≤
        12096 * 225 ^ r * (k + Fintype.card ι) ^ 2 := by
  have h1 := (wordEnd g).card_timed_le (Fac.depth r)
  have h2 : Fintype.card (compW (wordConsumer g).A (wordConsumer g).M (Fac.depth r)).C.L +
      Fintype.card (TIdx g × (Fac.depth r).Lv) ≤ 24 * 15 ^ r * (k + Fintype.card ι) :=
    (card_compW_ccirc_le g r).trans (locB_le _ _ _)
  set a := Fintype.card (compW (wordConsumer g).A (wordConsumer g).M (Fac.depth r)).C.L
  set b := Fintype.card (TIdx g × (Fac.depth r).Lv)
  have h3 : b ≤ b ^ 2 := Nat.le_self_pow two_ne_zero _
  have h4 : (15 ^ r) ^ 2 = 225 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc _ ≤ 21 * (a + b) ^ 2 := by nlinarith
    _ ≤ 21 * (24 * 15 ^ r * (k + Fintype.card ι)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, h4]; ring

/-- **The size of the factory of a word**, with `r` rounds of distillation, `n` levels and all
waits. -/
theorem card_wordTower_le (r n : ℕ) : Fintype.card (wordTower g r n).X.C.L ≤
    499422 ^ n * (12096 * 225 ^ r * (k + Fintype.card ι) ^ 2) :=
  (Nat.le_add_right _ _).trans ((TInj.card_tower_le _ n).trans
    (Nat.mul_le_mul_left _ (card_timed_word_le g r)))

theorem two_two_five_pow_le (j : ℕ) : (225 : ℝ) ^ (j + 1) ≤ 2 ^ 24 * 2 ^ 2 ^ j := by
  rcases Nat.lt_or_ge j 4 with hj | hj
  · interval_cases j <;> norm_num
  · induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have h1 : 8 ≤ 2 ^ j := (by norm_num : 8 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) hj)
      calc (225 : ℝ) ^ (j + 1 + 1) = 225 ^ (j + 1) * 225 := pow_succ _ _
        _ ≤ 2 ^ 24 * 2 ^ 2 ^ j * 2 ^ 8 := by
          refine mul_le_mul ih (by norm_num) (by norm_num) (by positivity)
        _ ≤ 2 ^ 24 * 2 ^ 2 ^ j * 2 ^ 2 ^ j := by
          gcongr
          norm_num
        _ = 2 ^ 24 * 2 ^ 2 ^ (j + 1) := by rw [mul_assoc, ← pow_add, pow_succ 2 j, mul_two]

/-- **The failure weight** with as many rounds of distillation as levels is doubly exponentially
small in the number of levels, also with faults at the waits. -/
theorem failWeight_wordEnd_le (j : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ TInj.waitThreshold / 2) :
    (wordEnd g).failWeight (Fac.depth (j + 1)) (j + 1) p ≤
      ((k + Fintype.card ι : ℕ) : ℝ) ^ 2 / 2 ^ 2 ^ j := by
  have hT : TInj.waitThreshold = 1 / 382873168845 := by unfold TInj.waitThreshold; norm_num
  have hT0 := TInj.waitThreshold_pos
  set M : ℝ := ((k + Fintype.card ι : ℕ) : ℝ) with hM
  have h1 : (Fintype.card ((wordEnd g).timed (Fac.depth (j + 1))).X.C.L : ℝ) ≤
      12096 * 225 ^ (j + 1) * M ^ 2 := by
    rw [hM]
    exact_mod_cast (Nat.le_add_right _ _).trans (card_timed_word_le g (j + 1))
  have h2 : (Fintype.card (TIdx g) : ℝ) ≤ M ^ 2 := by
    rw [hM]
    exact_mod_cast ((card_TIdx_le g).trans (Nat.le_add_right _ _)).trans
      (Nat.le_self_pow (by norm_num) _)
  have h3 : (p / TInj.waitThreshold) ^ 2 ^ (j + 1) ≤ (1 / 2 : ℝ) ^ 2 ^ (j + 1) := by
    refine pow_le_pow_left₀ (div_nonneg hp0 hT0.le) ?_ _
    rw [div_le_iff₀ hT0]
    linarith
  have h4 : (105 : ℝ) ^ (2 ^ (j + 1) - 1) * (38916 * p) ^ 2 ^ (j + 1) ≤
      (1 / 2 : ℝ) ^ 2 ^ (j + 1) / 105 := by
    have h5 : (105 : ℝ) ^ (2 ^ (j + 1) - 1) = 105 ^ 2 ^ (j + 1) / 105 := by
      rw [eq_div_iff (by norm_num), ← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow)]
    rw [h5, div_mul_eq_mul_div, ← mul_pow]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by norm_num)
    rw [hT] at hp
    linarith
  have h6 : (1 / 2 : ℝ) ^ 2 ^ (j + 1) = 1 / (2 ^ 2 ^ j * 2 ^ 2 ^ j) := by
    rw [_root_.one_div_pow, ← pow_add, pow_succ 2 j, mul_two]
  have h7 := two_two_five_pow_le j
  have hd : (Fac.depth (j + 1)).dep = j + 1 := Fac.dep_depth _
  unfold DistillTower.Consumer.EndWaits.failWeight
  rw [hd]
  set X : ℝ := 2 ^ 2 ^ j with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hX0 : 0 < X := one_pos.trans_le hX1
  calc _ ≤ 12096 * 225 ^ (j + 1) * M ^ 2 * (TInj.waitThreshold * (1 / (X * X))) +
        M ^ 2 * (1 / (X * X) / 105) := by
        rw [← h6]
        refine add_le_add ?_ ?_
        · exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h3 hT0.le)
            (mul_nonneg hT0.le (pow_nonneg (div_nonneg hp0 hT0.le) _)) (by positivity)
        · exact mul_le_mul h2 h4 (by positivity) (by positivity)
    _ ≤ 12096 * (2 ^ 24 * X) * M ^ 2 * (TInj.waitThreshold * (1 / (X * X))) +
        M ^ 2 * (1 / (X * X) / 105) := by
        gcongr
    _ = M ^ 2 / X * (12096 * 2 ^ 24 * TInj.waitThreshold + 1 / X / 105) := by
        field_simp
    _ ≤ M ^ 2 / X * 1 := by
        have : 1 / X ≤ 1 := by rw [div_le_one hX0]; exact hX1
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hT]
        linarith
    _ = M ^ 2 / X := mul_one _

/-- No location of the factory of a word acts after the last locations on the outputs. -/
theorem inTime_wordTower (r n : ℕ) (s : (wordTower g r n).X.C.L) :
    (wordTower g r n).tm s ≤ (wordTower g r n).tE :=
  TInj.InTime.tower (InjCircuit.Layers.inTime_timed _) n s

/-- **The time of the factory of a word**, with `r` rounds of distillation and `n` levels. -/
theorem time_wordTower_le (r n : ℕ) {M : ℕ} (hM1 : 1 ≤ M) (hM : k + Fintype.card ι ≤ M) :
    (wordTower g r n).tE + 1 ≤ 300 ^ n * (12096 * 225 ^ r * M ^ 2) := by
  refine (TInj.tE_tower_le _ n).trans (Nat.mul_le_mul_left _ ?_)
  have h2 : Fintype.card (compW (wordConsumer g).A (wordConsumer g).M (Fac.depth r)).C.L ≤
      24 * 15 ^ r * M := ((Nat.le_add_right _ _).trans (card_compW_ccirc_le g r)).trans
    ((locB_le _ _ _).trans (Nat.mul_le_mul_left _ hM))
  have h3 : ((wordEnd g).layers (Fac.depth r)).Ls.length ≤
      Fintype.card (compW (wordConsumer g).A (wordConsumer g).M (Fac.depth r)).C.L + 1 :=
    InjCircuit.Layers.length_ofWaits _ _ _ _
  change 5 * (((wordEnd g).layers (Fac.depth r)).Ls.length - 1) + 4 + 1 ≤ _
  have h4 : (15 ^ r) ^ 2 = 225 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h5 : 1 ≤ 15 ^ r * M := Nat.mul_pos (Nat.pow_pos (by norm_num)) hM1
  have h6 : 15 ^ r * M ≤ 225 ^ r * M ^ 2 := by
    rw [← h4, ← mul_pow]
    exact Nat.le_self_pow two_ne_zero _
  rw [mul_assoc] at h2 ⊢
  omega

/-- **The number of levels, for factories with all their waits.** For a number `M ≥ 1` and a target
`ε ≤ 1/2` there is a number `n` with the following property. For every Clifford + `T` circuit of `k`
gates on `m` qubits with `k + m ≤ M`, a factory with `n` levels and `n` rounds of distillation has a
failure weight of at most `ε` at every rate `p ≤ waitThreshold / 2`, and at most
`12096 M² (4 log₂ (M² / ε)) ^ 27` locations, waits included. It takes at most this number of time
steps. The power is `27` because
`499422 · 225 < 2 ^ 27`. -/
theorem exists_level_waits {M : ℕ} (hM1 : 1 ≤ M) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    ∃ n : ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι),
      k + Fintype.card ι ≤ M →
      (∀ p : ℝ, 0 ≤ p → p ≤ TInj.waitThreshold / 2 →
        (wordEnd g).failWeight (Fac.depth n) n p ≤ ε) ∧
      (Fintype.card (wordTower g n n).X.C.L : ℝ) ≤
        12096 * (M : ℝ) ^ 2 * (4 * Real.logb 2 ((M : ℝ) ^ 2 / ε)) ^ 27 ∧
      ((wordTower g n n).tE + 1 : ℝ) ≤
        12096 * (M : ℝ) ^ 2 * (4 * Real.logb 2 ((M : ℝ) ^ 2 / ε)) ^ 27 := by
  have hMr : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM1)
  set x : ℝ := Real.logb 2 ((M : ℝ) ^ 2 / ε) with hx
  have hq : 2 ≤ (M : ℝ) ^ 2 / ε := by
    rw [le_div_iff₀ h0]
    linarith
  have hx1 : 1 ≤ x := by
    rw [hx, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact hq
  obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near hx1 (one_lt_two (α := ℝ))
  have h3 : 499422 ^ (i + 1 + 1) * (12096 * 225 ^ (i + 1 + 1) * M ^ 2) ≤
      12096 * M ^ 2 * (4 * 2 ^ i) ^ 27 := by
    calc _ = 12096 * M ^ 2 * (499422 * 225) ^ (i + 1 + 1) := by rw [mul_pow]; ring
      _ ≤ 12096 * M ^ 2 * (2 ^ 27) ^ (i + 1 + 1) := by gcongr; norm_num
      _ = _ := by rw [← pow_mul, mul_comm 27, pow_mul, pow_succ, pow_succ]; ring
  have key : ∀ a : ℕ, a ≤ 499422 ^ (i + 1 + 1) * (12096 * 225 ^ (i + 1 + 1) * M ^ 2) →
      (a : ℝ) ≤ 12096 * (M : ℝ) ^ 2 * (4 * x) ^ 27 := fun a ha => by
    calc _ ≤ ((12096 * M ^ 2 * (4 * 2 ^ i) ^ 27 : ℕ) : ℝ) := by exact_mod_cast ha.trans h3
      _ = 12096 * (M : ℝ) ^ 2 * (4 * 2 ^ i) ^ 27 := by push_cast; ring
      _ ≤ 12096 * (M : ℝ) ^ 2 * (4 * x) ^ 27 := by gcongr
  refine ⟨i + 1 + 1, fun {ι _ _ k} g hM => ⟨fun p hp0 hp =>
    (failWeight_wordEnd_le g (i + 1) hp0 hp).trans ?_, key _ ?_, ?_⟩⟩
  · have h2 : (M : ℝ) ^ 2 / ε ≤ 2 ^ 2 ^ (i + 1) := by
      rw [← Real.rpow_natCast 2 (2 ^ (i + 1)),
        ← Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
      push_cast
      exact hi2.le
    have h3 : ((k + Fintype.card ι : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hM) 2
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ h0] at h2
    linarith
  · exact (card_wordTower_le g _ _).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM 2)))
  · have h2 := key _ ((time_wordTower_le g (i + 1 + 1) (i + 1 + 1) hM1 hM).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)))
    push_cast at h2
    exact h2

end CDist
