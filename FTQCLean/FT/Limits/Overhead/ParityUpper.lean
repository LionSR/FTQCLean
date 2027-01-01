/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.Overhead.ParityCircuit

/-!
# The lower bound for the parity has the right order

`NoisyReads.parity_spacetime_le` shows that a noisy circuit for the parity of `W * D` bits on `O(W)`
sites has depth at least of order `D * log (W * D)`. Here is a circuit of this depth
(`exists_noisy_parity_circuit_of_error`): it reads every bit `O(log (W * D / δ))` times with a noisy
gate, measures, takes the majority of the outcomes, and adds the bits. It works for every noise
strength `p < 1`. The measurements and the classical computation do not read the input, so the model
of `Protocol.IsCircuit` lets them be noiseless and free.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace NoisyReads

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}

/-- The state in which every site is `0`. -/
def zeroState : Matrix (V → ZMod 2) (V → ZMod 2) ℂ := single 0 0 1

/-- Measure the site `i`, find `c`, and reset the register. -/
noncomputable def measure (i : V) (c : Fin 2) :
    Matrix (V → ZMod 2) (V → ZMod 2) ℂ →ₗ[ℂ] Matrix (V → ZMod 2) (V → ZMod 2) ℂ where
  toFun ρ := (∑ s, if s i = (c.val : ZMod 2) then ρ s s else 0) • zeroState
  map_add' ρ σ := by
    rw [← add_smul, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun s _ => by split_ifs <;> simp
  map_smul' r ρ := by
    rw [RingHom.id_apply, smul_smul, mul_sum]
    congr 1
    exact sum_congr rfl fun s _ => by split_ifs <;> simp

theorem measure_apply (i : V) (c : Fin 2) (ρ : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) :
    measure i c ρ = (∑ s, if s i = (c.val : ZMod 2) then ρ s s else 0) • zeroState := rfl

omit [DecidableEq V] in
theorem zeroState_posSemidef : (zeroState (V := V)).PosSemidef := by
  have : zeroState (V := V) = diagonal fun s => if s = 0 then 1 else 0 := by
    ext s t
    by_cases h : s = t
    · subst h; simp [zeroState, single_apply, eq_comm]
    · rw [diagonal_apply_ne _ h, zeroState, single_apply]
      exact ite_eq_right (fun h' => h (h'.1.symm.trans h'.2))
  rw [this]
  refine PosSemidef.diagonal fun s => ?_
  dsimp only
  split_ifs <;> simp

theorem trace_zeroState : (zeroState (V := V)).trace = 1 := by simp [zeroState]

theorem measure_isPositiveMap (i : V) (c : Fin 2) : IsPositiveMap (measure i c) := by
  intro ρ hρ
  rw [measure_apply]
  refine zeroState_posSemidef.smul (sum_nonneg fun s _ => ?_)
  split_ifs
  · exact hρ.diag_nonneg
  · exact le_rfl

theorem sum_trace_measure (i : V) (ρ : Matrix (V → ZMod 2) (V → ZMod 2) ℂ) :
    ∑ c, (measure i c ρ).trace = ρ.trace := by
  simp only [measure_apply, trace_smul, trace_zeroState, smul_eq_mul, mul_one]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [Fin.sum_univ_two]
  generalize s i = z
  have : z = 0 ∨ z = 1 := by revert z; decide
  rcases this with rfl | rfl <;> simp

/-- The noisy gate that adds the bit `(i, j)` of the input to the site `i`. -/
noncomputable def noisyGate (p : ℝ) (i : V) (j : Fin D) (x : V × Fin D → Bool) :
    Matrix (V → ZMod 2) (V → ZMod 2) ℂ →ₗ[ℂ] Matrix (V → ZMod 2) (V → ZMod 2) ℂ :=
  ((1 - p : ℝ) : ℂ) • shearMap i ∅ (bit (x (i, j))) + (p : ℂ) • scramble {i}

omit [Fintype V] in
theorem isScrambledGate_noisyGate (p : ℝ) (i : V) (j : Fin D) :
    IsScrambledGate p {i} {(i, j)} (noisyGate p i j) where
  congr x y h := by unfold noisyGate; rw [h _ (mem_singleton_self _)]
  gate x := ⟨_, by simpa using actsOn_shearMap (notMem_empty i) (bit (x (i, j))), rfl⟩

omit [Fintype V] in
theorem scramble_shear [Finite V] (i : V) (ρ : Matrix (V → ZMod 2) (V → ZMod 2) ℂ)
    (s : V → ZMod 2) : scramble {i} ρ (shear i ∅ 1 s) (shear i ∅ 1 s) = scramble {i} ρ s s := by
  have := Fintype.ofFinite V
  have h : (cut {i} (shear i ∅ 1 s)).2 = (cut {i} s).2 := by
    funext v
    exact shear_of_ne (fun h => v.property (by simp [h])) _ _ _
  simp [scramble, kroneckerMap_apply, h]

theorem measure_scramble (i : V) (c : Fin 2) :
    measure i c (scramble {i} zeroState) = (1 / 2 : ℂ) • zeroState := by
  have h1 := sum_trace_measure i (scramble {i} (zeroState (V := V)))
  rw [← trace_reduced {i} (scramble {i} _), reduced_scramble, trace_reduced, trace_zeroState,
    Fin.sum_univ_two] at h1
  simp only [measure_apply, trace_smul, trace_zeroState, smul_eq_mul, mul_one] at h1 ⊢
  have h2 : (∑ s : V → ZMod 2, if s i = (((0 : Fin 2)).val : ZMod 2) then
      scramble {i} zeroState s s else 0) =
      ∑ s : V → ZMod 2, if s i = (((1 : Fin 2)).val : ZMod 2) then
        scramble {i} zeroState s s else 0 := by
    have hinv : Function.Involutive (shear i ∅ 1) := shear_shear (notMem_empty i) 1
    rw [← Equiv.sum_comp hinv.toPerm]
    refine sum_congr rfl fun s _ => ?_
    simp only [Function.Involutive.coe_toPerm, scramble_shear, shear_self, sum_empty, add_zero]
    generalize s i = z
    have : (z + 1 = (((0 : Fin 2)).val : ZMod 2)) ↔ z = (((1 : Fin 2)).val : ZMod 2) := by
      revert z; decide
    simp only [this]
  congr 1
  obtain rfl | rfl : c = 0 ∨ c = 1 := by revert c; decide
  · linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
  · linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2

theorem measure_single (i : V) (c : Fin 2) (s : V → ZMod 2) :
    measure i c (single s s 1) = if s i = (c.val : ZMod 2) then zeroState else 0 := by
  rw [measure_apply, sum_eq_single_of_mem s (mem_univ s)]
  · split_ifs <;> simp
  · intro t _ hts
    simp [Ne.symm hts]

/-- Read the bit `(i, j)` through the noisy gate and measure it. -/
noncomputable def query (p : ℝ) (i : V) (j : Fin D)
    (next : Fin 2 → Protocol (V × Fin D) Bool (V → ZMod 2)) :
    Protocol (V × Fin D) Bool (V → ZMod 2) :=
  .read {(i, j)} (noisyGate p i j) (.free (measure i) next)

/-- The outcome is wrong with probability `p / 2`. -/
theorem accept_query (p : ℝ) (i : V) (j : Fin D)
    (next : Fin 2 → Protocol (V × Fin D) Bool (V → ZMod 2)) (x : V × Fin D → Bool) :
    (query p i j next).accept x zeroState =
      (1 - p / 2) * (next (if x (i, j) then 1 else 0)).accept x zeroState +
        p / 2 * (next (if x (i, j) then 0 else 1)).accept x zeroState := by
  have h : ∀ c, measure i c (noisyGate p i j x zeroState) =
      (((if x (i, j) = decide (c = 1) then 1 - p else 0) + p / 2 : ℝ) : ℂ) • zeroState := by
    intro c
    have h0 : shearMap i ∅ (bit (x (i, j))) zeroState = single _ _ 1 :=
      shearMap_single (notMem_empty i) _ _
    rw [noisyGate, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add,
      map_smul, map_smul, measure_scramble, h0, measure_single, shear_self]
    have : ((0 : V → ZMod 2) i + (bit (x (i, j)) + ∑ j ∈ ∅, (0 : V → ZMod 2) j) =
        (c.val : ZMod 2)) ↔ x (i, j) = decide (c = 1) := by
      rw [sum_empty, add_zero, Pi.zero_apply, zero_add]
      generalize x (i, j) = v
      revert v c
      decide
    simp only [this]
    split_ifs <;> push_cast <;> module
  simp only [Protocol.accept, query, Protocol.val, disjoint_empty_right, ite_true, h,
    Protocol.val_smul, Fin.sum_univ_two]
  have e0 : decide ((0 : Fin 2) = 1) = false := rfl
  cases x (i, j) <;>
    simp only [e0, decide_true, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false] <;>
    ring

/-- The majority of `r` noisy readings of the bit `(i, j)`; `s` counts the readings before, `1`
for each `1` and `-1` for each `0`. -/
noncomputable def majority (p : ℝ) (i : V) (j : Fin D) : ℕ → ℤ →
    (Bool → Protocol (V × Fin D) Bool (V → ZMod 2)) → Protocol (V × Fin D) Bool (V → ZMod 2)
  | 0, s, next => next (decide (0 < s))
  | r + 1, s, next => query p i j fun c => majority p i j r (if c = 1 then s + 1 else s - 1) next

theorem le_accept_majority {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i : V) (j : Fin D)
    {next : Bool → Protocol (V × Fin D) Bool (V → ZMod 2)} {x : V × Fin D → Bool}
    (hn : ∀ v, 0 ≤ (next v).accept x zeroState) (r : ℕ) (s : ℤ) :
    (1 - (√(p * (2 - p))) ^ r * (√((2 - p) / p)) ^ (if x (i, j) then -s else s)) *
        (next (x (i, j))).accept x zeroState ≤
      (majority p i j r s next).accept x zeroState := by
  have h2p : 0 < 2 - p := by linarith
  have hθ1 : 1 ≤ √((2 - p) / p) := by
    rw [Real.one_le_sqrt, le_div_iff₀ hp0]; linarith
  have hμ : √(p * (2 - p)) = (1 - p / 2) * (√((2 - p) / p))⁻¹ + p / 2 * √((2 - p) / p) := by
    have e1 : √((2 - p) / p) = √(p * (2 - p)) / p := by
      rw [show (2 - p) / p = p * (2 - p) / p ^ 2 by field_simp, Real.sqrt_div (by positivity),
        Real.sqrt_sq hp0.le]
    have e2 : 0 < √(p * (2 - p)) := Real.sqrt_pos.2 (by positivity)
    rw [e1]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  set θ := √((2 - p) / p) with hθ
  set μ := √(p * (2 - p)) with hμ'
  have hθ0 : θ ≠ 0 := by positivity
  induction r generalizing s with
  | zero =>
    have key : ∀ (z : ℤ) (v : Bool), (v = x (i, j) ∨ z ≤ 0) →
        (1 - θ ^ (-z)) * (next (x (i, j))).accept x zeroState ≤ (next v).accept x zeroState := by
      rintro z v (rfl | hz)
      · refine mul_le_of_le_one_left (hn _) ?_
        have : 0 ≤ θ ^ (-z) := by positivity
        linarith
      · refine (mul_nonpos_of_nonpos_of_nonneg ?_ (hn _)).trans (hn _)
        have : 1 ≤ θ ^ (-z) := one_le_zpow₀ hθ1 (by omega)
        linarith
    rw [pow_zero, one_mul, majority]
    cases hx : x (i, j)
    · have := key (-s) (decide (0 < s)) (by
        by_cases h : 0 < s
        · right; omega
        · left; simp [hx, h])
      simpa [hx] using this
    · have := key s (decide (0 < s)) (by
        by_cases h : 0 < s
        · left; simp [hx, h]
        · right; omega)
      simpa [hx] using this
  | succ r ih =>
    rw [majority, accept_query]
    set F := (next (x (i, j))).accept x zeroState
    have hc1 : 0 ≤ 1 - p / 2 := by linarith
    have hc2 : 0 ≤ p / 2 := by linarith
    cases hx : x (i, j)
    · have a1 := mul_le_mul_of_nonneg_left (ih (s - 1)) hc1
      have a2 := mul_le_mul_of_nonneg_left (ih (s + 1)) hc2
      simp only [hx, Bool.false_eq_true, ite_false, ite_true, zero_ne_one] at a1 a2 ⊢
      refine le_trans (le_of_eq ?_) (add_le_add a1 a2)
      rw [zpow_sub_one₀ hθ0, zpow_add_one₀ hθ0, pow_succ]
      nth_rewrite 2 [hμ]
      ring
    · have a1 := mul_le_mul_of_nonneg_left (ih (s + 1)) hc1
      have a2 := mul_le_mul_of_nonneg_left (ih (s - 1)) hc2
      simp only [hx, ite_false, ite_true, zero_ne_one] at a1 a2 ⊢
      refine le_trans (le_of_eq ?_) (add_le_add a1 a2)
      rw [show -(s + 1) = -s - 1 by ring, show -(s - 1) = -s + 1 by ring, zpow_sub_one₀ hθ0,
        zpow_add_one₀ hθ0, pow_succ]
      nth_rewrite 2 [hμ]
      ring

/-- Read all bits in the list, each `r` times, and accept if their sum is `t - acc`. -/
noncomputable def readAll (p : ℝ) (r : ℕ) (t : ZMod 2) : List (V × Fin D) → ZMod 2 →
    Protocol (V × Fin D) Bool (V → ZMod 2)
  | [], acc => .done (if acc = t then 1 else 0)
  | q :: l, acc => majority p q.1 q.2 r 0 fun v => readAll p r t l (acc + bit v)

theorem accept_done_ite (P : Prop) [Decidable P] (x : V × Fin D → Bool) :
    (Protocol.done (if P then 1 else 0) : Protocol (V × Fin D) Bool (V → ZMod 2)).accept x
      zeroState = if P then 1 else 0 := by
  simp only [Protocol.accept, Protocol.val]
  split_ifs <;> simp [trace_zeroState]

theorem accept_majority_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : V) (j : Fin D)
    {next : Bool → Protocol (V × Fin D) Bool (V → ZMod 2)} {x : V × Fin D → Bool}
    (hn : ∀ v, 0 ≤ (next v).accept x zeroState) (r : ℕ) (s : ℤ) :
    0 ≤ (majority p i j r s next).accept x zeroState := by
  induction r generalizing s with
  | zero => exact hn _
  | succ r ih =>
    rw [majority, accept_query]
    exact add_nonneg (mul_nonneg (by linarith) (ih _)) (mul_nonneg (by linarith) (ih _))

theorem accept_readAll_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) (t : ZMod 2)
    (x : V × Fin D → Bool) (l : List (V × Fin D)) (acc : ZMod 2) :
    0 ≤ (readAll p r t l acc).accept x zeroState := by
  induction l generalizing acc with
  | nil => rw [readAll, accept_done_ite]; split_ifs <;> norm_num
  | cons q l ih => exact accept_majority_nonneg hp0 hp1 _ _ (fun _ => ih _) _ _

/-- The two answers are complementary. -/
theorem accept_majority_add (p : ℝ) (i : V) (j : Fin D)
    {next next' : Bool → Protocol (V × Fin D) Bool (V → ZMod 2)} {x : V × Fin D → Bool}
    (hn : ∀ v, (next v).accept x zeroState + (next' v).accept x zeroState = 1) (r : ℕ) (s : ℤ) :
    (majority p i j r s next).accept x zeroState +
      (majority p i j r s next').accept x zeroState = 1 := by
  induction r generalizing s with
  | zero => exact hn _
  | succ r ih =>
    rw [majority, majority, accept_query, accept_query]
    linear_combination (1 - p / 2) * ih (if (if x (i, j) then (1 : Fin 2) else 0) = 1 then s + 1
      else s - 1) + p / 2 * ih (if (if x (i, j) then (0 : Fin 2) else 1) = 1 then s + 1 else s - 1)

theorem accept_readAll_add (p : ℝ) (r : ℕ) (x : V × Fin D → Bool) (l : List (V × Fin D))
    (acc : ZMod 2) : (readAll p r 1 l acc).accept x zeroState +
      (readAll p r 0 l acc).accept x zeroState = 1 := by
  induction l generalizing acc with
  | nil =>
    rw [readAll, readAll, accept_done_ite, accept_done_ite]
    have : acc = 0 ∨ acc = 1 := by revert acc; decide
    rcases this with rfl | rfl <;> simp
  | cons q l ih => exact accept_majority_add p _ _ (fun _ => ih _) _ _

theorem le_accept_readAll {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) {t : ZMod 2}
    {x : V × Fin D → Bool} (l : List (V × Fin D)) {acc : ZMod 2}
    (ht : acc + (l.map fun q => bit (x q)).sum = t) :
    1 - l.length * √(p * (2 - p)) ^ r ≤ (readAll p r t l acc).accept x zeroState := by
  have hμ0 : 0 ≤ √(p * (2 - p)) ^ r := by positivity
  have hμ1 : √(p * (2 - p)) ^ r ≤ 1 := by
    refine pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 ?_)
    nlinarith [sq_nonneg (1 - p)]
  induction l generalizing acc with
  | nil =>
    rw [readAll, accept_done_ite, ite_eq_left (by simpa using ht)]
    simp
  | cons q l ih =>
    have h1 := ih (acc := acc + bit (x q)) (by rw [← ht, List.map_cons, List.sum_cons, add_assoc])
    have h2 := le_accept_majority hp0 hp1 q.1 q.2
      (next := fun v => readAll p r t l (acc + bit v)) (x := x)
      (fun _ => accept_readAll_nonneg hp0.le hp1.le _ _ _ _ _) r 0
    rw [readAll]
    refine le_trans ?_ h2
    simp only [neg_zero, ite_self, zpow_zero, mul_one, Prod.mk.eta]
    rw [List.length_cons, Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hμ1))
    nlinarith [mul_nonneg hμ0 (mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) hμ0)]

theorem isCircuit_majority {p : ℝ} (i : V) (j : Fin D)
    {next : Bool → Protocol (V × Fin D) Bool (V → ZMod 2)} {t : ℕ} (r : ℕ) (s : ℤ) {b : V → ℕ}
    (hb : t + r ≤ b i)
    (hn : ∀ v, (next v).IsCircuit p 1 1 fun w => if w = i then t else b w) :
    (majority p i j r s next).IsCircuit p 1 1 b := by
  induction r generalizing s b with
  | zero =>
    refine (hn _).mono fun w => ?_
    split_ifs with h
    · rw [h]; simpa using hb
    · exact le_rfl
  | succ r ih =>
    refine ⟨by simp, {i}, singleton_nonempty i, by simp, isScrambledGate_noisyGate p i j, t + r,
      by simpa using by omega, measure_isPositiveMap i, sum_trace_measure i, fun c => ?_⟩
    refine ih _ (by simp) fun v => ?_
    convert hn v using 2 with w
    simp only [mem_singleton]
    split_ifs <;> rfl

theorem isCircuit_readAll {p : ℝ} (r : ℕ) (t : ZMod 2) (l : List (V × Fin D)) (acc : ZMod 2)
    {b : V → ℕ} (hb : ∀ v, (l.map Prod.fst).count v * r ≤ b v) :
    (readAll p r t l acc).IsCircuit p 1 1 b := by
  induction l generalizing acc b with
  | nil =>
    simp only [readAll, Protocol.IsCircuit]
    split_ifs
    · exact ⟨PosSemidef.one, by simpa using PosSemidef.zero⟩
    · exact ⟨PosSemidef.zero, by simpa using PosSemidef.one⟩
  | cons q l ih =>
    refine isCircuit_majority (t := (l.map Prod.fst).count q.1 * r) _ _ _ _ ?_ fun v => ih _ ?_
    · have := hb q.1
      rw [List.map_cons, List.count_cons_self, add_mul, one_mul] at this
      exact this
    · intro w
      split_ifs with h
      · rw [h]
      · have := hb w
        rwa [List.map_cons, List.count_cons_of_ne (Ne.symm h)] at this

/-- **A noisy circuit for the parity.** With noise of any strength `p < 1` the parity of `W * D`
bits is computed on `W` qubits in depth `D * r` with error at most `W * D * (p (2 - p)) ^ (r / 2)`:
every bit is read `r` times. -/
theorem exists_noisy_parity_circuit (W D r : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ P : Protocol (Fin W × Fin D) Bool (Fin W → ZMod 2),
      P.IsCircuit p 1 1 (fun _ => D * r) ∧
        Computes P zeroState parity (W * D * √(p * (2 - p)) ^ r) := by
  have hsum : ∀ x : Fin W × Fin D → Bool,
      ((univ : Finset (Fin W × Fin D)).toList.map fun q => bit (x q)).sum = ∑ q, bit (x q) :=
    fun x => Finset.sum_map_toList _ _
  have hlen : ((univ : Finset (Fin W × Fin D)).toList.length : ℝ) = W * D := by simp
  refine ⟨readAll p r 1 univ.toList 0, isCircuit_readAll r 1 _ 0 fun v => ?_, fun x => ?_⟩
  · refine Nat.mul_le_mul_right r (le_of_eq ?_)
    have h1 := Multiset.coe_countP (p := fun q : Fin W × Fin D => q.1 = v) univ.toList
    rw [Finset.coe_toList, Multiset.countP_eq_card_filter] at h1
    have h2 : (univ.filter fun q : Fin W × Fin D => q.1 = v) = {v} ×ˢ univ := by
      ext q; rw [mem_filter, mem_product, mem_singleton]; simp
    have h3 : #(univ.filter fun q : Fin W × Fin D => q.1 = v) = D := by
      rw [h2, card_product]; simp
    rw [List.count, List.countP_map]
    exact h1.symm.trans h3
  · by_cases h : ∑ q, bit (x q) = 1
    · have h1 := le_accept_readAll hp0 hp1 r (t := 1) (x := x) univ.toList (acc := 0)
        (by rw [hsum, zero_add, h])
      rw [hlen] at h1
      simpa [parity, h] using h1
    · have h0 : ∑ q, bit (x q) = 0 := by
        revert h
        generalize ∑ q, bit (x q) = z
        revert z; decide
      have h1 := le_accept_readAll hp0 hp1 r (t := 0) (x := x) univ.toList (acc := 0)
        (by rw [hsum, zero_add, h0])
      have h2 := accept_readAll_add p r x univ.toList 0
      rw [hlen] at h1
      have h3 : parity x = false := by simp [parity, h]
      simp only [h3, Bool.false_eq_true, ite_false]
      linarith

/-- **The logarithmic overhead is attained.** For every noise strength `p < 1` and error `δ > 0`
the parity of `W * D` bits is computed on `W` qubits in depth
`D * (2 log (W D / δ) / log (1 / (p (2 - p))) + 1)`. So the lower bound `parity_spacetime_le` has
the right order. -/
theorem exists_noisy_parity_circuit_of_error {W D : ℕ} (hW : 0 < W) (hD : 0 < D) {p δ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (T : ℕ) (P : Protocol (Fin W × Fin D) Bool (Fin W → ZMod 2)),
      P.IsCircuit p 1 1 (fun _ => T) ∧ Computes P zeroState parity δ ∧
        (T : ℝ) ≤ D * (2 * Real.log (W * D / δ) / Real.log (1 / (p * (2 - p))) + 1) := by
  have hW' : (1 : ℝ) ≤ W := Nat.one_le_cast.2 hW
  have hD' : (1 : ℝ) ≤ D := Nat.one_le_cast.2 hD
  have hn : (1 : ℝ) ≤ W * D := by nlinarith
  have hm0 : 0 < p * (2 - p) := by nlinarith
  have hm1 : p * (2 - p) < 1 := by nlinarith [sq_pos_of_pos (sub_pos.2 hp1)]
  have hL : 0 < Real.log (1 / (p * (2 - p))) := Real.log_pos ((one_lt_div hm0).2 hm1)
  have hlog : 0 ≤ Real.log (W * D / δ) := Real.log_nonneg ((one_le_div hδ0).2 (hδ1.trans hn))
  set r := ⌈2 * Real.log (W * D / δ) / Real.log (1 / (p * (2 - p)))⌉₊ with hr
  obtain ⟨P, h1, h2⟩ := exists_noisy_parity_circuit W D r hp0 hp1
  have hr1 := Nat.le_ceil (2 * Real.log (W * D / δ) / Real.log (1 / (p * (2 - p))))
  have hr2 := Nat.ceil_lt_add_one (a := 2 * Real.log (W * D / δ) / Real.log (1 / (p * (2 - p))))
    (by positivity)
  rw [← hr] at hr1 hr2
  have herr : W * D * √(p * (2 - p)) ^ r ≤ δ := by
    have hs : 0 < √(p * (2 - p)) := Real.sqrt_pos.2 hm0
    rw [← Real.log_le_log_iff (by positivity) hδ0, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_sqrt hm0.le]
    rw [div_le_iff₀ hL, Real.log_div (by positivity) hδ0.ne', one_div, Real.log_inv] at hr1
    linarith
  refine ⟨D * r, P, h1, fun x => ?_, ?_⟩
  · have := h2 x
    split_ifs at this ⊢ <;> linarith
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hr2.le (by positivity)

end NoisyReads
