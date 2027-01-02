/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Reduction
import FTQCLean.FT.Tower.CSS.Circuits.BornBridge

/-!
# The threshold of the gadgets of Aliferis, Gottesman and Preskill

The Steane code with the error correction of Aliferis, Gottesman and Preskill (ancillas verified
against a second ancilla, Section 7 of the paper) tolerates adversarial local stochastic Pauli
noise of rate `1 / 38923 ≈ 2.569 · 10⁻⁵` (`AGP.statDist_le`, `AGP.toleratesRate`).

**Differences from the paper.** Theorem 3 of the paper claims `2.73 · 10⁻⁵`.

* The count `35235` of malignant pairs behind that number uses a different order of the two halves
  of the error correction on the control and on the target of the `CNOT` (Figure 13). In a
  concatenated circuit a block is the control of one gate and the target of the next, so one order
  cannot serve all rectangles. Here all error corrections use the same order, and the number of
  malignant pairs is `37689`.
* The number of attempts for an ancilla is three. The event that all three are rejected, and the
  conditioning on acceptance, are counted in the enumerator (`AGP.sum_mal_le`).
* The circuits consist of preparations of `|0⟩` and `|+⟩`, `CNOT`s, measurements of `Z` and `X`,
  rests and classical control. Theorem 3 is about universal computation, with the logical phase
  and `T` gates by injection (Section 9 of the paper), which is not covered.
* The faults are Pauli faults.
* **Rests.** A circuit is a sequence of locations without time steps, so a qubit has a storage
  fault only at a rest that the circuit lists; `T` counts the listed locations. A qubit that is idle
  while other qubits act is a location only if its rest is in the circuit. In the gadgets the rests
  are those of the count of Section 8.2 of the paper: two in each encoder and the rest of the
  ancilla `A` while its verifier is measured, so the error correction has `142` locations and the
  `CNOT` extended rectangle `575`. As in the paper, a verified ancilla is taken to be ready when it
  is needed. Hence there is no rest of the data block while the ancillas are prepared and verified,
  none of a verified ancilla before its coupling, and none of the data block while the ancilla is
  measured. At the level `k + 1`, a block has no rest while the gadget of another block runs.

See `docs/paper-gaps/agp_cnot_exrec_order.tex`.

Source: P. Aliferis, D. Gottesman, J. Preskill, *Quantum accuracy threshold for concatenated
distance-3 codes*, arXiv:quant-ph/0504218v3, Theorem 3 and Section 8.
-/

open Finset

namespace AGP

open CSSTower

/-! ### The enumerator -/

/-- The enumerator of the malignant sets at rates up to `1 / 38923`. -/
theorem enumerator_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 38923) :
    (1 + 50 * q + (50 * q) ^ 2) ^ 8 * (37689 * q ^ 2 + (Nat.choose 575 3 : ℕ) * q ^ 3) +
      8 * (50 * q) ^ 3 ≤ 38923 * q ^ 2 := by
  have hc : ((Nat.choose 575 3 : ℕ) : ℝ) = 31519775 := by
    rw [show Nat.choose 575 3 = 31519775 by decide +kernel]
    norm_num
  rw [hc]
  have h2 : (1 + 50 * q + (50 * q) ^ 2) ^ 8 * (37689 + 31519775 * q) + 1000000 * q ≤ 38923 := by
    calc (1 + 50 * q + (50 * q) ^ 2) ^ 8 * (37689 + 31519775 * q) + 1000000 * q
        ≤ (1 + 50 * (1 / 38923) + (50 * (1 / 38923)) ^ 2) ^ 8 *
            (37689 + 31519775 * (1 / 38923)) + 1000000 * (1 / 38923) := by gcongr
      _ ≤ 38923 := by norm_num
  calc _ = ((1 + 50 * q + (50 * q) ^ 2) ^ 8 * (37689 + 31519775 * q) + 1000000 * q) * q ^ 2 := by
        ring
    _ ≤ 38923 * q ^ 2 := by gcongr

/-! ### The tower -/

variable {Out : Type}

/-- **The tower of simulations** of a circuit. -/
def tower (C : ClassicalControlCircuit Out) : ℕ → ClassicalControlCircuit Out
  | 0 => C
  | k + 1 => (tower C k).ft

theorem length_attL : attL.length = 57 := by decide +kernel

/-- The simulation of a location has at most `747` locations. -/
theorem length_stepL_le {Q L : Type} (l : L) (op : Op Q) : (stepL (.loc l op)).length ≤ 747 := by
  cases op <;> simp [stepL, ancL, ecL, length_attL]

theorem length_labels_ft_le {Q L : Type} (P : List (AStep Q L)) :
    (labels (ft P)).length ≤ 747 * (labels P).length := by
  induction P with
  | nil => exact le_rfl
  | cons a P ih =>
    rw [ft, List.flatMap_cons, labels_append, labels_ftStep, List.length_append]
    cases a with
    | loc l op =>
      have := length_stepL_le l op
      rw [labels_loc, List.length_cons]
      change (stepL (.loc l op)).length + (labels (ft P)).length ≤ _
      omega
    | sel q c => exact (Nat.zero_add _).trans_le ih
    | fix q f g => exact (Nat.zero_add _).trans_le ih

/-- **The size of the tower**: the level `k` has at most `747 ^ k` times the locations of the
circuit. -/
theorem length_labels_tower_le (C : ClassicalControlCircuit Out) (k : ℕ) :
    (labels (tower C k).prog).length ≤ 747 ^ k * (labels C.prog).length := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    refine (length_labels_ft_le (tower C k).prog).trans ?_
    rw [pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ ih

variable [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **Every level of the tower reduces the rate `q ≤ 1 / 38923` to `38923 q ^ 2`.** -/
theorem tower_levelReduces (C : ClassicalControlCircuit Out) (k : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤
    1 / 38923) :
    LevelReduces I (noisyCtx (tower C (k + 1))) (noisyCtx (tower C k)) q (38923 * q ^ 2) :=
  levelReduces (tower C k) fun l c => (sum_mal_le _ _ l c h0).trans (enumerator_le h0 h1)

/-- **The accuracy of the tower** over a circuit in which the wiring does not depend on the
faults. -/
theorem statDist_le_of_static (C : ClassicalControlCircuit Out) (hC : ∀ F, C.ctx F = C.ctx 0) {p :
    ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 38923) (k : ℕ) (ν : AdvNoise (noisyA (tower C k)) I)
    (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out (noisyA C).ideal ≤ Fintype.card C.L * ((38923 * p) ^ (2 ^ k) / 38923) := by
  obtain ⟨ν₁, h1, hr1⟩ := exists_ctx_noise (tower C k) ν hp0 hν
  obtain ⟨ν₂, h2, hr2⟩ := exists_advNoise_zero_of_levelReduces
    (Loc := fun k => (tower C k).L × Cx (tower C k).L) (fun k => noisyCtx (tower C k))
    (c := 38923) (t := 1) (by norm_num) k hp0
    (by rw [pow_one]; linarith) (fun j q h0 hq => tower_levelReduces C j h0 (hq.trans hp)) ν₁ hr1
  obtain ⟨ν₃, h3, hr3⟩ := exists_noise_of_ctx C hC ν₂ hr2
  have h := ν₃.statDist_out_ideal_le_card_mul hr3
  rw [← iterate_mul_pow 38923 1 p k, iterate_sq_eq (by norm_num) p k] at h
  rwa [h3.trans (h2.trans h1)] at h

/-- **The threshold with classical control**: the tower over any CSS circuit with classical control
tolerates every rate below `1 / 38923`. -/
theorem toleratesRate (C : ClassicalControlCircuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 38923) :
    ToleratesRate (Loc := fun k => (tower C k).L) I (fun k => noisyA (tower C k)) p := by
  have h := toleratesRate_of_levelReduces (I := I)
    (Loc := fun k => (tower C k).L × Cx (tower C k).L) (fun k => noisyCtx (tower C k))
    (c := 38923) (t := 1) (by norm_num) hp0 (by rw [pow_one]; linarith)
    fun k q h0 hq => tower_levelReduces C k h0 (hq.trans hp.le)
  intro ε hε
  obtain ⟨k₀, hk⟩ := h ε hε
  refine ⟨k₀, fun k hk' ν hν => ?_⟩
  obtain ⟨ν₁, h1, hr1⟩ := exists_ctx_noise (tower C k) ν hp0 hν
  rw [← h1]
  exact hk k hk' ν₁ hr1

/-! ### Circuits without classical control -/

/-- **Measurements are destructive**: `Reset D P` says that no location of `P` except a
preparation acts on a qubit of `D`, or on a qubit after its measurement and before its next
preparation. -/
def Reset {Q L : Type} (D : Set Q) : List (L × Op Q) → Prop
  | [] => True
  | (_, .prep q) :: P => Reset (D \ {q}) P
  | (_, .cnot a c _) :: P => a ∉ D ∧ c ∉ D ∧ Reset D P
  | (_, .meas q) :: P => q ∉ D ∧ Reset (insert q D) P
  | (_, .wait q) :: P => q ∉ D ∧ Reset D P

/-- The run of the two pictures in one state, and the runs of `CSSTower`. -/
theorem arun_locs_eq {Q L : Type} [DecidableEq Q] [DecidableEq L] {β : L → Bool} {F : L → Fault}
    {ω : L → Bool} (P : List (L × Op Q)) : ∀ (D : Set Q) (s : St Q L (L × Bool)) (x z : PSt Q L),
    Reset D P → (∀ q, q ∉ D → s.x q = x.v q ∧ s.z q = z.v q) →
    (∀ l, s.r l = if β l then z.r l else x.r l) → ∀ l,
    (arun Prod.mk β F ω (locs P) s).r l = if β l then
      (run (fun l => !β l) P (fun l => (F l).2) ω z).r l else
      (run β P (fun l => (F l).1) ω x).r l := by
  induction P with
  | nil => exact fun _ _ _ _ _ _ hr l => hr l
  | cons a P ih =>
    intro D s x z hD hv hr l
    obtain ⟨m, op⟩ := a
    rw [locs, List.map_cons, arun_cons, run_cons, run_cons]
    cases op with
    | prep q =>
      refine ih (D \ {q}) (exec Prod.mk β F ω s (.loc m (.prep q)))
        (step (β m) m (.prep q) (F m).1 (ω m) x) (step (!β m) m (.prep q) (F m).2 (ω m) z) hD
        (fun u hu => ?_) hr l
      by_cases h : u = q
      · subst h; simp [exec, step, kill]
      · have := hv u fun h' => hu ⟨h', h⟩
        simp [exec, step, kill, h, this]
    | cnot a c h =>
      obtain ⟨ha, hc, hD⟩ := hD
      refine ih D _ _ _ hD (fun u hu => ?_) (fun l' => ?_) l
      · have h1 := hv u hu
        have h2 := hv a ha
        have h3 := hv c hc
        cases hb : β m <;> by_cases e1 : u = c <;> by_cases e2 : u = a <;>
          simp [exec, step, kill, hb, e1, e2, h1, h2, h3, Function.update_apply]
      · have := hr l'
        cases hb : β m <;> simpa [exec, step, hb] using this
    | meas q =>
      obtain ⟨hq, hD⟩ := hD
      refine ih (insert q D) _ _ _ hD (fun u hu => ?_) (fun l' => ?_) l
      · have h1 : u ≠ q := fun h => hu (h ▸ Set.mem_insert _ _)
        have h2 := hv u fun h => hu (Set.mem_insert_of_mem _ h)
        cases hb : β m <;> simp [exec, step, kill, hb, h1, h2]
      · have h1 := hr l'
        have h2 := hv q hq
        by_cases hl : l' = m
        · subst hl
          cases hb : β l' <;> simp [exec, step, hb, h2]
        · cases hb : β m <;> simpa [exec, step, hb, hl] using h1
    | wait q =>
      obtain ⟨hq, hD⟩ := hD
      refine ih D (exec Prod.mk β F ω s (.loc m (.wait q)))
        (step (β m) m (.wait q) (F m).1 (ω m) x) (step (!β m) m (.wait q) (F m).2 (ω m) z) hD
        (fun u hu => ?_) hr l
      have h1 := hv u hu
      by_cases h : u = q
      · subst h; simp [exec, step, kill, h1]
      · simp [exec, step, kill, h, h1]

/-- A CSS circuit as a circuit without classical control. -/
def ofCircuit (C : Circuit Out) : ClassicalControlCircuit Out where
  Q := C.Q
  L := C.L
  prog := locs C.prog
  nodup := by rw [labels_locs]; exact C.nodup
  basis := C.basis
  readout := C.readout
  rigid _ _ _ := agree_map_loc _ _ _ _ _

omit [Fintype Out] [DecidableEq Out] in
theorem ofCircuit_outcome (C : Circuit Out) (hC : Reset ∅ C.prog) (F : C.L → Fault)
    (ω : C.L → Bool) : (ofCircuit C).outcome F ω = C.outcome F ω := by
  refine congrArg C.readout (funext fun l => ?_)
  exact arun_locs_eq C.prog ∅ St.init 0 0 hC (fun _ _ => ⟨rfl, rfl⟩) (fun l => by simp [St.init]) l

omit [Fintype Out] [DecidableEq Out] in
theorem ofCircuit_ctx (C : Circuit Out) (F : C.L → Fault) :
    (ofCircuit C).ctx F = (ofCircuit C).ctx 0 := by
  obtain ⟨-, h⟩ := arun_locs_last (mk := (Prod.mk : C.L → Bool → _)) (β := C.basis)
    (β' := C.basis) C.prog F 0 0 0 (St.init : St C.Q C.L (C.L × Bool)) St.init rfl rfl
  exact h

/-- **The accuracy threshold of the gadgets of Aliferis, Gottesman and Preskill for CSS circuits**
(Theorem 3 of the paper with the constant `1 / 38923 ≈ 2.569 · 10⁻⁵` in place of `2.73 · 10⁻⁵`,
for circuits of preparations, `CNOT`s, measurements and rests, and Pauli faults; see the module
docstring). Let `C` be a CSS circuit with `T` locations whose measurements are destructive, and
`0 ≤ p ≤ 1 / 38923`. Under every adversarial local stochastic noise of rate at most `p` on the
level `k` of the tower of `C`, the outcome distribution is within
`T (38923 p) ^ (2 ^ k) / 38923` of that of the ideal circuit `C`. -/
theorem statDist_le (C : Circuit Out) (hC : Reset ∅ C.prog) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 38923) (k : ℕ) (ν : AdvNoise (noisyA (tower (ofCircuit C) k)) I)
    (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out (noisy C).ideal ≤ Fintype.card C.L * ((38923 * p) ^ (2 ^ k) / 38923) := by
  have : (noisyA (ofCircuit C)).ideal = (noisy C).ideal :=
    congrArg lawOf (funext (ofCircuit_outcome C hC 0))
  rw [← this]
  exact statDist_le_of_static (ofCircuit C) (ofCircuit_ctx C) hp0 hp k ν hν

/-- `AGP.statDist_le` with the Born rule of the ideal circuit. -/
theorem born_statDist_le (C : Circuit Out) (hC : Reset ∅ C.prog) (hP : PrepFirst ∅ C.prog) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 38923) (k : ℕ) (ν : AdvNoise (noisyA (tower (ofCircuit C) k)) I)
    (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out (C.bornLaw 0) ≤ Fintype.card C.L * ((38923 * p) ^ (2 ^ k) / 38923) := by
  rw [C.bornLaw_zero hP]
  exact statDist_le C hC hp0 hp k ν hν

/-- **The threshold with its overhead**: for `0 < p < 1 / 38923` and `ε > 0` some level of the
tower is `ε`-accurate under every adversarial local stochastic Pauli noise of rate `p` and has at
most `747 x ^ 10 T` locations, where
`x = max 1 (log (T / (38923 ε)) / log (1 / (38923 p)))`. -/
theorem exists_level_length_le (C : Circuit Out) (hC : Reset ∅ C.prog) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 38923) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (∀ ν : AdvNoise (noisyA (tower (ofCircuit C) k)) I, (∀ l, ν.rate l ≤ p) →
        statDist ν.out (noisy C).ideal ≤ ε) ∧
      ((labels (tower (ofCircuit C) k).prog).length : ℝ) ≤ 747 *
        max 1 (Real.log (Fintype.card C.L / (38923 * ε)) / Real.log (1 / (38923 * p))) ^ 10 *
          Fintype.card C.L := by
  set T : ℝ := ((Fintype.card C.L : ℕ) : ℝ)
  set x : ℝ := max 1 (Real.log (T / (38923 * ε)) / Real.log (1 / (38923 * p)))
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := one_pos.trans_le hx1
  refine ⟨⌈Real.logb 2 x⌉₊, fun ν hν => ?_, ?_⟩
  · refine (statDist_le C hC hp0.le hp.le _ ν hν).trans ?_
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card C.L)).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact hε.le
    have hδ : 0 < 38923 * ε / T := div_pos (by positivity) h0
    have hlog : Real.log (38923 * ε / T) / Real.log (38923 * p) =
        Real.log (T / (38923 * ε)) / Real.log (1 / (38923 * p)) := by
      rw [← neg_div_neg_eq, ← Real.log_inv, ← Real.log_inv, inv_div, one_div]
    have hl : Real.log (T / (38923 * ε)) / Real.log (1 / (38923 * p)) ≤
        ((2 ^ ⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) := by
      calc _ ≤ x := le_max_right _ _
        _ = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hx0).symm
        _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
        _ = _ := by rw [Real.rpow_natCast]; norm_num
    have hpow := pow_le_of_log_div_log_le (by positivity : 0 < 38923 * p) (by linarith) hδ
      (by rw [hlog]; exact hl)
    calc T * ((38923 * p) ^ (2 ^ ⌈Real.logb 2 x⌉₊) / 38923) ≤ T * (38923 * ε / T / 38923) := by
          gcongr
      _ = ε := by
          have : T ≠ 0 := h0.ne'
          field_simp
  · have h1 := length_labels_tower_le (ofCircuit C) ⌈Real.logb 2 x⌉₊
    have h2 : (labels (ofCircuit C).prog).length = Fintype.card C.L := by
      change (labels (locs C.prog)).length = _
      rw [labels_locs, List.length_map, C.length_prog]
    rw [h2] at h1
    have h3 : ((labels (tower (ofCircuit C) ⌈Real.logb 2 x⌉₊).prog).length : ℝ) ≤
        (747 : ℝ) ^ ⌈Real.logb 2 x⌉₊ * T := by
      have := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast at this
      exact this
    have h4 : (747 : ℝ) ^ ⌈Real.logb 2 x⌉₊ ≤ 747 * x ^ Real.logb 2 747 :=
      pow_natCeil_logb_le one_lt_two (by norm_num) hx1
    have h5 : x ^ Real.logb 2 747 ≤ x ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num), Real.rpow_natCast]
      norm_num
    refine h3.trans ?_
    gcongr
    exact h4.trans (by gcongr)

end AGP
