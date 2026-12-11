/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordTower
import FTQCSkel.FT.Hamiltonian.WaitFill

/-!
# The tower of Clifford simulations with their waiting steps

The tower of Theorem 15.5 for the Hamiltonian model of Definition 15.2: at every level the
fault-tolerant simulation `STower.sft` of the level below is scheduled in windows of `450` time
steps, one for every time step of the level below (`QHam.sftTime`), and its waiting steps are
made locations (`QHam.wfill`). A wait of one level is therefore simulated, at the next level, by
a wait gadget followed by error correction, and no qubit waits for more than `900` steps without
a location: at most `QHam.fillBound = 1800` locations of the filled circuit are attributed to
one location of the simulation.

The level reduction composes the attribution with the bad extended rectangles of the library:
`QHam.cbadW`. A weight on fault paths that is locally bounded with rate `q` at the level `m`
gives a weight on the fault paths of `C` that is locally bounded with rate
`p_th (q / p_th) ^ (2 ^ m)`, `p_th = 1 / c`, `c = QHam.cohW = 4 · 1800² · 10484640`.

## Main definitions

* `QHam.sftTime`: the schedule of `FT(E)` from a schedule of `E`.
* `QHam.towerW`, `QHam.timeW`: the tower and its schedules.
* `QHam.cbadW`, `QHam.pushW`: the level-`0` fault path of a fault path, and the weight pushed
  to the level `0`.

## Main statements

* `QHam.isLocallyBounded_image`: a locally bounded weight pushed along a map with fibres of at
  most `n` elements is locally bounded with rate `(1 + q) ^ n - 1`.
* `QHam.card_wattr_fibre_le`: the bound `1800` on the attribution.
* `QHam.isLocallyBounded_pushW`, `QHam.norm_sum_cbadW_ne_le`: Lemma 15.7 for the amplitudes,
  concatenated, and the bound on the bad part.
* `QHam.card_towerW_le`: the level `k` has at most `810000 ^ k` times the locations of `C`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7 (p. 312).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower

/-- The subsets of `X` that are not nonempty: the empty set. -/
theorem filter_not_nonempty_powerset {α : Type*} (X : Finset α) :
    X.powerset.filter (fun T : Finset α => ¬ T.Nonempty) = {∅} := by
  ext T
  simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨empty_subset _, rfl⟩

/-- **Inclusion-exclusion for one nonempty intersection**: the alternating sum over the nonempty
subsets of `X` is `1` if `X` is nonempty and `0` otherwise. -/
theorem sum_powerset_nonempty_neg_one_pow {α : Type*} (X : Finset α) :
    ∑ T ∈ X.powerset with T.Nonempty, (-1 : ℝ) ^ (#T + 1) = if X.Nonempty then 1 else 0 := by
  by_cases hX : X.Nonempty
  · have h := sum_filter_add_sum_filter_not X.powerset (fun T : Finset α => T.Nonempty)
      fun T => (-1 : ℝ) ^ (#T + 1)
    rw [filter_not_nonempty_powerset, sum_singleton] at h
    have h2 : ∑ T ∈ X.powerset, (-1 : ℝ) ^ (#T + 1) = 0 := by
      have h0 := sum_powerset_neg_one_pow_card_of_nonempty hX
      have h0' : ∑ T ∈ X.powerset, (-1 : ℝ) ^ #T = 0 := by exact_mod_cast h0
      simp_rw [pow_succ, ← sum_mul, h0', zero_mul]
    rw [h2, card_empty, zero_add, pow_one] at h
    rw [ite_eq_left_iff.mpr fun h' => absurd hX h']
    linarith
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' hX, not_nonempty_iff_eq_empty.mp hX]
    simp [filter_singleton]

/-- The sum of `q ^ #T` over the nonempty subsets `T` of `X` is `(1 + q) ^ #X - 1`. -/
theorem sum_powerset_nonempty_pow {α : Type*} (X : Finset α) (q : ℝ) :
    ∑ T ∈ X.powerset with T.Nonempty, q ^ #T = (1 + q) ^ #X - 1 := by
  have h := sum_filter_add_sum_filter_not X.powerset (fun T : Finset α => T.Nonempty)
    fun T => q ^ #T
  rw [filter_not_nonempty_powerset, sum_singleton] at h
  have h2 := sum_pow_mul_eq_add_pow q 1 X
  simp only [one_pow, mul_one] at h2
  rw [h2, card_empty, pow_zero] at h
  rw [add_comm 1 q]
  linarith

section Image

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype B] in
/-- The induction behind `QHam.isLocallyBounded_image`: the fault paths containing `S₀` whose
image contains `S`, for `S₀` outside the fibres of `S`. -/
theorem norm_sum_subset_image_le (f : A → B) {W : Finset A → E} {q : ℝ} (hq : 0 ≤ q)
    (hW : IsLocallyBounded W fun _ => q) {n : ℕ} (hn : ∀ b, #{a | f a = b} ≤ n) :
    ∀ (S : Finset B) (S₀ : Finset A), (∀ a ∈ S₀, f a ∉ S) →
      ‖∑ Φ with S₀ ⊆ Φ ∧ S ⊆ Φ.image f, W Φ‖ ≤ q ^ #S₀ * ((1 + q) ^ n - 1) ^ #S := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro S₀ _
    have := hW S₀
    rw [prod_const] at this
    simpa using this
  | @insert b S hb ih =>
    intro S₀ hS₀
    set F : Finset A := {a | f a = b} with hF
    have hid : ∑ Φ with S₀ ⊆ Φ ∧ insert b S ⊆ Φ.image f, W Φ =
        ∑ T ∈ F.powerset with T.Nonempty,
          (-1 : ℝ) ^ (#T + 1) • ∑ Φ with S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f, W Φ := by
      have hR : ∑ T ∈ F.powerset with T.Nonempty,
          (-1 : ℝ) ^ (#T + 1) • ∑ Φ with S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f, W Φ =
          ∑ Φ, ∑ T ∈ F.powerset with T.Nonempty, ((-1 : ℝ) ^ (#T + 1) •
            if S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f then W Φ else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [sum_filter, smul_sum]
      rw [hR, sum_filter]
      refine sum_congr rfl fun Φ _ => ?_
      have hb' : b ∈ Φ.image f ↔ (F ∩ Φ).Nonempty := by
        simp only [mem_image, hF]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a, by simp [ha]⟩
        · rintro ⟨a, ha⟩
          simp only [mem_inter, mem_filter, mem_univ, true_and] at ha
          exact ⟨a, ha.2, ha.1⟩
      by_cases h12 : S₀ ⊆ Φ ∧ S ⊆ Φ.image f
      · have hc : ∀ T : Finset A, ((-1 : ℝ) ^ (#T + 1) •
            if S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f then W Φ else 0) =
            (if T ⊆ Φ then (-1 : ℝ) ^ (#T + 1) else 0) • W Φ := by
          intro T
          by_cases h3 : T ⊆ Φ <;> simp [union_subset_iff, h12, h3]
        simp_rw [hc]
        rw [← sum_smul, ← sum_filter, filter_filter]
        have hfil : (F.powerset.filter fun T => T.Nonempty ∧ T ⊆ Φ) =
            (F ∩ Φ).powerset.filter fun T => T.Nonempty := by
          ext T
          simp only [mem_filter, mem_powerset, subset_inter_iff]
          tauto
        rw [hfil, sum_powerset_nonempty_neg_one_pow]
        by_cases hn : (F ∩ Φ).Nonempty
        · simp [hn, h12, insert_subset_iff, hb'.mpr hn]
        · simp [hn, insert_subset_iff, hb', h12]
      · have hc : ∀ T : Finset A, ((-1 : ℝ) ^ (#T + 1) •
            if S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f then W Φ else 0) = 0 := by
          intro T
          simp only [smul_eq_zero]
          right
          exact ite_eq_right_iff.mpr fun h => absurd ⟨(union_subset_iff.mp h.1).1, h.2⟩ h12
        simp_rw [hc, sum_const_zero]
        exact ite_eq_right_iff.mpr fun h => absurd ⟨h.1, (insert_subset_iff.mp h.2).2⟩ h12
    rw [hid]
    have hT : ∀ T ∈ F.powerset.filter (fun T : Finset A => T.Nonempty),
        ‖(-1 : ℝ) ^ (#T + 1) • ∑ Φ with S₀ ∪ T ⊆ Φ ∧ S ⊆ Φ.image f, W Φ‖ ≤
          q ^ #S₀ * ((1 + q) ^ n - 1) ^ #S * q ^ #T := by
      intro T hT
      have hTF : T ⊆ F := mem_powerset.mp (mem_filter.mp hT).1
      have hfT : ∀ a ∈ T, f a = b := fun a ha => by simpa [hF] using hTF ha
      have hdisj : Disjoint S₀ T := by
        rw [disjoint_left]
        intro a ha haT
        exact hS₀ a ha (by rw [hfT a haT]; exact mem_insert_self b S)
      have h := ih (S₀ ∪ T) fun a ha => by
        rcases mem_union.mp ha with ha | ha
        · exact fun h => hS₀ a ha (mem_insert_of_mem h)
        · rw [hfT a ha]; exact hb
      rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine h.trans (le_of_eq ?_)
      rw [card_union_of_disjoint hdisj, pow_add]
      ring
    have hr : 0 ≤ (1 + q) ^ n - 1 := by
      have : 1 ≤ (1 + q) ^ n := one_le_pow₀ (by linarith)
      linarith
    refine (norm_sum_le _ _).trans ((sum_le_sum hT).trans ?_)
    rw [← mul_sum, sum_powerset_nonempty_pow, card_insert_of_notMem hb, pow_succ, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (1 + q) ^ #F ≤ (1 + q) ^ n := pow_le_pow_right₀ (by linarith) (hn b)
    linarith

/-- **Local boundedness along a map of the locations**: if `W` is locally bounded with rate `q`
and every fibre of `f` has at most `n` elements, the weight of the images of the fault paths is
locally bounded with rate `(1 + q) ^ n - 1`. -/
theorem isLocallyBounded_image (f : A → B) {W : Finset A → E} {q : ℝ} (hq : 0 ≤ q)
    (hW : IsLocallyBounded W fun _ => q) {n : ℕ} (hn : ∀ b, #{a | f a = b} ≤ n) :
    IsLocallyBounded
      (NonMarkovianLevel.levelWeight (fun Φ : Finset A => Φ.image f) (AddMonoidHom.id E) W)
      fun _ => (1 + q) ^ n - 1 :=
  NonMarkovianLevel.isLocallyBounded_levelWeight _ (fun _ => le_rfl) fun S => by
    have h := norm_sum_subset_image_le f hq hW hn S ∅ (by simp)
    simpa [prod_const] using h

end Image

section Sched

variable {L Q : Type} [DecidableEq Q] [DecidableEq L]

/-- The position of a location of `FT(C)` among the locations replacing the same location of
`C`. -/
def blockIdx (P : List (L × CSSTower.Op Q)) (s : Site P) : ℕ :=
  (((ftProg P).map Prod.fst).takeWhile fun s' => s' ≠ s).countP
    fun s' => owner P s' = owner P s

end Sched

section Supp

variable {L Q : Type} [DecidableEq Q]

/-- Turning waits into preparations keeps the label and the qubits of every location. -/
theorem map_fixP_opSupp (T : Finset Q) (P : List (L × CSSTower.Op Q)) :
    (fixP T P).map (fun x => (x.1, opSupp x.2)) = P.map fun x => (x.1, opSupp x.2) := by
  induction P generalizing T with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => simp [fixP, ih]
    | cnot a b h => simp [fixP, ih]
    | meas q => simp [fixP, ih]
    | wait q =>
      simp only [fixP]
      split_ifs
      · simp only [List.map_cons, ih]
      · simp only [List.map_cons, ih]
        rfl

/-- A schedule only depends on the labels and the qubits of the locations. -/
theorem isSched_iff_map (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) :
    IsSched P τ ↔ (P.map fun x => (x.1, opSupp x.2)).Pairwise
      fun x y => ¬ Disjoint x.2 y.2 → τ x.1 < τ y.1 := by
  rw [List.pairwise_map]
  rfl

/-- A property of the label and the qubits of some location, read on the mapped program. -/
theorem exists_mem_iff_map (P : List (L × CSSTower.Op Q)) (p : L × Finset Q → Prop) :
    (∃ x ∈ P, p (x.1, opSupp x.2)) ↔ ∃ y ∈ P.map (fun x => (x.1, opSupp x.2)), p y := by
  simp

end Supp

variable {Out : Type}

/-- **The schedule of `FT(E)`** from a schedule `τ` of `E`: the locations replacing a location
of the step `j` are performed one after the other in the window of the steps `450 j`, …,
`450 j + 449`. -/
def sftTime (E : STower.Circuit Out) (τ : E.L → ℕ) : (sft E).L → ℕ :=
  fun s => τ (owner E.prog s) * 450 + blockIdx E.prog s

/-- Turning waits into preparations keeps a schedule. -/
theorem isSched_fixC {E : STower.Circuit Out} {τ : E.L → ℕ} (h : IsSched E.prog τ) :
    IsSched E.fixC.prog τ := by
  change IsSched (fixP ∅ E.prog) τ
  rw [isSched_iff_map] at h ⊢
  rw [map_fixP_opSupp]
  exact h

/-- Turning waits into preparations keeps the property that no alive qubit waits. -/
theorem isFull_fixC {E : STower.Circuit Out} {τ : E.L → ℕ} (h : IsFull E.prog τ) :
    IsFull E.fixC.prog τ := by
  intro j q ha
  change Alive (fixP ∅ E.prog) τ j q at ha
  change Busy (fixP ∅ E.prog) τ j q
  have key : ∀ p : E.L × Finset E.Q → Prop,
      (∃ x ∈ fixP ∅ E.prog, p (x.1, opSupp x.2)) ↔ ∃ x ∈ E.prog, p (x.1, opSupp x.2) := by
    intro p
    rw [exists_mem_iff_map, exists_mem_iff_map, map_fixP_opSupp]
  obtain ⟨⟨x, hx, h1, h2⟩, ⟨y, hy, h3, h4⟩⟩ := ha
  obtain ⟨x', hx', h1', h2'⟩ := (key fun z => q ∈ z.2 ∧ τ z.1 ≤ j).mp ⟨x, hx, h1, h2⟩
  obtain ⟨y', hy', h3', h4'⟩ := (key fun z => q ∈ z.2 ∧ j ≤ τ z.1).mp ⟨y, hy, h3, h4⟩
  obtain ⟨z, hz, h5, h6⟩ := h j q ⟨⟨x', hx', h1', h2'⟩, ⟨y', hy', h3', h4'⟩⟩
  exact (key fun z => τ z.1 = j ∧ q ∈ z.2).mpr ⟨z, hz, h5, h6⟩

-- SKEL unit=g15.wait_tower size=M route=same owner: blockIdx increases; else a common data block
/-- **The windows are a schedule of `FT(E)`.** -/
theorem isSched_sftTime (E : STower.Circuit Out) (τ : E.L → ℕ) (hτ : IsSched E.prog τ) :
    IsSched (sft E).prog (sftTime E τ) := by
  sorry

/-- The number of locations of the filled simulation attributed to one location. -/
def fillBound : ℕ := 1800

-- SKEL unit=g15.wait_tower size=L route=every gadget acts on all qubits of its blocks; gaps < 900
/-- **No qubit of the simulation waits long**: for a scheduled circuit `E` in which no alive
qubit waits, at most `1800` locations of the filled simulation are attributed to one location
of `FT(E)` (the location and fewer than `900` waits on each of its at most two qubits). -/
theorem card_wattr_fibre_le (E : STower.Circuit Out) (τ : E.L → ℕ) (hτ : IsSched E.prog τ)
    (hfull : IsFull E.prog τ) (s : (sft E).L) :
    #{x : (sft E).L ⊕ WCell (sft E).prog (sftTime E τ) |
      wattr (sft E).prog (sftTime E τ) x = s} ≤ fillBound := by
  sorry

/-- A circuit with a time step for every location. -/
structure Timed (Out : Type) where
  /-- The circuit. -/
  circ : STower.Circuit Out
  /-- The time step of every location. -/
  time : circ.L → ℕ

/-- The tower with its schedules. -/
noncomputable def towerWT (C : STower.Circuit Out) (τ : C.L → ℕ) : ℕ → Timed Out
  | 0 => ⟨C, τ⟩
  | k + 1 =>
    ⟨wfill (sft (towerWT C τ k).circ.fixC)
        (sftTime (towerWT C τ k).circ.fixC (towerWT C τ k).time),
      wtime (sft (towerWT C τ k).circ.fixC).prog
        (sftTime (towerWT C τ k).circ.fixC (towerWT C τ k).time)⟩

/-- **The tower of simulations with their waiting steps**: `C` at the level `0`; at the level
`k + 1`, the fault-tolerant simulation of the level `k`, scheduled in windows, with its waiting
steps as locations. -/
noncomputable def towerW (C : STower.Circuit Out) (τ : C.L → ℕ) (k : ℕ) : STower.Circuit Out :=
  (towerWT C τ k).circ

/-- The schedule of the level `k`. -/
noncomputable def timeW (C : STower.Circuit Out) (τ : C.L → ℕ) (k : ℕ) :
    (towerW C τ k).L → ℕ :=
  (towerWT C τ k).time

@[simp]
theorem towerW_zero (C : STower.Circuit Out) (τ : C.L → ℕ) : towerW C τ 0 = C := rfl

theorem towerW_succ (C : STower.Circuit Out) (τ : C.L → ℕ) (k : ℕ) :
    towerW C τ (k + 1) =
      wfill (sft (towerW C τ k).fixC) (sftTime (towerW C τ k).fixC (timeW C τ k)) := rfl

theorem timeW_succ (C : STower.Circuit Out) (τ : C.L → ℕ) (k : ℕ) :
    timeW C τ (k + 1) =
      wtime (sft (towerW C τ k).fixC).prog (sftTime (towerW C τ k).fixC (timeW C τ k)) := rfl

/-- **The level-`0` fault path of a fault path of the level `m`**: at every level, the bad
extended rectangles of the locations to which the fault path is attributed. -/
noncomputable def cbadW (C : STower.Circuit Out) (τ : C.L → ℕ) :
    (m : ℕ) → Finset (towerW C τ m).L → Finset C.L
  | 0, Φ => Φ
  | m + 1, Φ => cbadW C τ m (badX (towerW C τ m).fixC.nodup
      (Φ.image (wattr (sft (towerW C τ m).fixC).prog
        (sftTime (towerW C τ m).fixC (timeW C τ m)))))

/-- `(1 + q) ^ n - 1 ≤ 2 n q` when `n q ≤ 1 / 2`. -/
theorem one_add_pow_sub_one_le {q : ℝ} (n : ℕ) (hq : 0 ≤ q) (h : n * q ≤ 1 / 2) :
    (1 + q) ^ n - 1 ≤ 2 * n * q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hq1 : q ≤ 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h1 : (1 + q) ^ n * (1 - q) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 : 1 - n * q ≤ (1 - q) ^ n := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -q by linarith) n
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this
  have h3 : (1 + q) ^ n * (1 - n * q) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
  have h4 : 0 ≤ (1 + q) ^ n - 1 := by
    have : 1 ≤ (1 + q) ^ n := one_le_pow₀ (by linarith)
    linarith
  nlinarith

section Weights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weight on the fault paths of `C` pushed from the level `m`. -/
noncomputable def pushW (C : STower.Circuit Out) (τ : C.L → ℕ) (m : ℕ)
    (Wt : Finset (towerW C τ m).L → E) (Ω : Finset C.L) : E :=
  ∑ Φ with cbadW C τ m Φ = Ω, Wt Φ

/-- The constant of the level map of the tower with its waiting steps:
`c = 4 · 1800² · 10484640`. -/
noncomputable def cohW : ℝ := 4 * (fillBound : ℝ) ^ 2 * cohS

theorem cohW_eq : cohW = 135880934400000 := by
  rw [cohW, cohS_eq]
  norm_num [fillBound]

theorem cohW_pos : 0 < cohW := by
  rw [cohW_eq]
  norm_num

theorem thresholdRate_cohW : thresholdRate cohW 1 = 1 / cohW := by
  rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, one_div]

/-- Every level of the tower is scheduled. -/
theorem isSched_towerW (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ) (k : ℕ) :
    IsSched (towerW C τ k).prog (timeW C τ k) := by
  induction k with
  | zero => exact hτ
  | succ k ih =>
    rw [timeW_succ]
    exact isSched_wprog (isSched_sftTime _ _ (isSched_fixC ih))

/-- At every level of the tower no alive qubit waits. -/
theorem isFull_towerW (C : STower.Circuit Out) (τ : C.L → ℕ) (hfull : IsFull C.prog τ) (k : ℕ) :
    IsFull (towerW C τ k).prog (timeW C τ k) := by
  cases k with
  | zero => exact hfull
  | succ k =>
    rw [timeW_succ]
    exact isFull_wprog _ _

/-- The locations of every level of the tower act on prepared qubits. -/
theorem prepFirstH_towerW (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ)
    (hC : PrepFirstH C.gates ∅ C.prog) (k : ℕ) :
    PrepFirstH (towerW C τ k).gates ∅ (towerW C τ k).prog := by
  induction k with
  | zero => exact hC
  | succ k ih =>
    rw [towerW_succ]
    exact prepFirstH_wfill _ _ (isSched_sftTime _ _ (isSched_fixC (isSched_towerW C τ hτ k)))
      (prepFirstH_sft_fixC _ ih)

omit [NormedSpace ℝ E] in
/-- The weight pushed from the level `m + 1` is the weight pushed from the level `m` of the
bad locations of the attributed locations. -/
theorem pushW_succ (C : STower.Circuit Out) (τ : C.L → ℕ) (m : ℕ)
    (Wt : Finset (towerW C τ (m + 1)).L → E) :
    pushW C τ (m + 1) Wt = pushW C τ m
      (NonMarkovianLevel.levelWeight (badX (towerW C τ m).fixC.nodup) (AddMonoidHom.id E)
        (NonMarkovianLevel.levelWeight
          (fun Φ : Finset (towerW C τ (m + 1)).L => Φ.image (wattr (sft (towerW C τ m).fixC).prog
            (sftTime (towerW C τ m).fixC (timeW C τ m)))) (AddMonoidHom.id E) Wt)) := by
  funext Ω
  simp only [pushW, NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
  refine (sum_filter_comp_eq (fun Φ : Finset (towerW C τ (m + 1)).L =>
    badX (towerW C τ m).fixC.nodup (Φ.image (wattr (sft (towerW C τ m).fixC).prog
      (sftTime (towerW C τ m).fixC (timeW C τ m))))) (cbadW C τ m) Wt Ω).trans ?_
  refine sum_congr rfl fun Ψ _ => ?_
  exact sum_filter_comp_eq _ (badX (towerW C τ m).fixC.nodup) Wt Ψ

/-- **Lemma 15.7 for the amplitudes at every level of the tower with its waiting steps,
concatenated**: if the fault-path operators of the level `m` are locally bounded with the uniform
rate `q ≤ q₀ ≤ p_th = 1 / c`, `c = QHam.cohW`, the operators pushed to the level `0` are locally
bounded with the rate `p_th (q / p_th) ^ (2 ^ m)`. -/
theorem isLocallyBounded_pushW (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ)
    (hfull : IsFull C.prog τ) {q₀ : ℝ} (hth : q₀ ≤ 1 / cohW) :
    ∀ (m : ℕ) (Wt : Finset (towerW C τ m).L → E) (q : ℝ), 0 ≤ q → q ≤ q₀ →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (pushW C τ m Wt) fun _ => NonMarkovianLevel.towerRate cohW 1 q m := by
  have hc := cohW_pos
  have hcS := cohS_pos
  have hcW : cohW = 3600 ^ 2 * cohS := by rw [cohW, fillBound]; norm_num
  intro m
  induction m with
  | zero =>
    intro Wt q _ _ hW S
    have h : pushW C τ 0 Wt = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset C.L => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, NonMarkovianLevel.towerRate_zero hc]
    exact hW S
  | succ m ih =>
    intro Wt q hq hle hW
    have hqc : q ≤ 1 / cohW := hle.trans hth
    have hcq : cohW * q ≤ 1 := by
      rw [le_div_iff₀ hc] at hqc
      linarith
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 + q) ^ fillBound - 1 := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by
      have : 1 ≤ (1 + q) ^ fillBound := one_le_pow₀ (by linarith)
      linarith
    have hcq' := hcq
    rw [cohW_eq] at hcq'
    have hfb : (fillBound : ℝ) = 1800 := by norm_num [fillBound]
    have hr1 : r ≤ 3600 * q := by
      have h := one_add_pow_sub_one_le fillBound hq (by rw [hfb]; linarith)
      rw [hfb] at h
      linarith
    have hsmall : (1 + 4 * r) ^ 810 ≤ 2 := by
      refine small_cohS hr0 ?_
      linarith
    have hF := isSched_fixC (isSched_towerW C τ hτ m)
    have hFf := isFull_fixC (isFull_towerW C τ hfull m)
    have himg := isLocallyBounded_image (E := E)
      (wattr (sft (towerW C τ m).fixC).prog (sftTime (towerW C τ m).fixC (timeW C τ m)))
      hq hW (n := fillBound) (card_wattr_fibre_le _ _ hF hFf)
    rw [← hr] at himg
    have hstep := DagExRec.Wiring.isLocallyBounded_bad
      (W := wir (towerW C τ m).fixC.nodup) (Le := Bool × HLoc) (Lg := fun _ => HLoc) (t := 1) hr0
      himg (fun j => card_exRec_le (towerW C τ m).fixC.toHCircuit.toCircuit j _) hsmall
    have hle2 : CoherentTower.truncRate 810 1 r ≤ cohW * q ^ (1 + 1) := by
      refine (CoherentTower.truncRate_le (t := 1) hr0 hsmall).trans ?_
      change cohS * r ^ (1 + 1) ≤ _
      have : r ^ (1 + 1) ≤ (3600 * q) ^ (1 + 1) := pow_le_pow_left₀ hr0 hr1 _
      calc cohS * r ^ (1 + 1) ≤ cohS * (3600 * q) ^ (1 + 1) :=
            mul_le_mul_of_nonneg_left this hcS.le
        _ = cohW * q ^ (1 + 1) := by rw [hcW]; ring
    have hstep' := NonMarkovianLevel.IsLocallyBounded.mono_const hstep
      (CoherentTower.truncRate_nonneg _ _ hr0) hle2
    have hq' : 0 ≤ cohW * q ^ (1 + 1) := by positivity
    have hle' : cohW * q ^ (1 + 1) ≤ q₀ := by
      refine (CoherentTower.mul_pow_le_self hc (r := 1 + 1) (by omega) hq ?_).trans hle
      rw [Nat.add_sub_cancel, thresholdRate_cohW]
      exact hqc
    have h := ih _ (cohW * q ^ (1 + 1)) hq' hle' hstep'
    rw [pushW_succ]
    refine fun S => (h S).trans (le_of_eq ?_)
    congr 1
    rw [BitTower.towerRate_eq_iterate' 1 hc le_rfl,
      BitTower.towerRate_eq_iterate' 1 hc le_rfl, Function.iterate_succ_apply]

/-- **The bad part of the tower with its waiting steps**: the sum of the fault-path operators
over the fault paths with a nonempty level-`0` fault path has norm at most `(1 + p_m) ^ T - 1`,
`T` the number of locations of `C`. -/
theorem norm_sum_cbadW_ne_le (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ)
    (hfull : IsFull C.prog τ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hth : q₀ ≤ 1 / cohW) (m : ℕ)
    (Wt : Finset (towerW C τ m).L → E) (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with cbadW C τ m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate cohW 1 q₀ m) ^ Fintype.card C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_nonempty_le
    (isLocallyBounded_pushW C τ hτ hfull hth m Wt q₀ hq₀ le_rfl hW)
  rw [prod_const, card_univ] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  unfold pushW
  rw [sum_filter, sum_filter, ← sum_fiberwise univ (cbadW C τ m)
    (fun Φ => if cbadW C τ m Φ ≠ ∅ then Wt Φ else 0)]
  refine sum_congr rfl fun Ω _ => ?_
  by_cases h : Ω.Nonempty
  · rw [ite_eq_left h]
    refine sum_congr rfl fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_left (ne_empty_iff_nonempty.mpr h)]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_right fun h' => h (ne_empty_iff_nonempty.mp h')]

end Weights

/-- **The overhead of the tower with its waiting steps**: the level `k` has at most
`810000 ^ k` times the locations of `C`. -/
theorem card_towerW_le (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ)
    (hfull : IsFull C.prog τ) (k : ℕ) :
    Fintype.card (towerW C τ k).L ≤ 810000 ^ k * Fintype.card C.L := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_rfl
  | succ k ih =>
    set F := (towerW C τ k).fixC
    set τ' := sftTime F (timeW C τ k)
    have hF := isSched_fixC (isSched_towerW C τ hτ k)
    have hFf := isFull_fixC (isFull_towerW C τ hfull k)
    have h1 : Fintype.card ((sft F).L ⊕ WCell (sft F).prog τ') ≤
        fillBound * Fintype.card (sft F).L := by
      have h := card_eq_sum_card_fiberwise (s := univ) (t := univ)
        (f := wattr (sft F).prog τ') fun _ _ => mem_univ _
      rw [card_univ] at h
      rw [h]
      calc ∑ b, #{a | wattr (sft F).prog τ' a = b} ≤ ∑ _b : (sft F).L, fillBound :=
            sum_le_sum fun s _ => card_wattr_fibre_le F (timeW C τ k) hF hFf s
        _ = fillBound * Fintype.card (sft F).L := by
          rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    have h2 : Fintype.card (sft F).L ≤ 450 * Fintype.card (towerW C τ k).L := card_sft_le F
    change Fintype.card ((sft F).L ⊕ WCell (sft F).prog τ') ≤ _
    calc _ ≤ fillBound * (450 * (810000 ^ k * Fintype.card C.L)) :=
          h1.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ ih)))
      _ = 810000 ^ (k + 1) * Fintype.card C.L := by rw [fillBound, pow_succ]; ring

end QHam
