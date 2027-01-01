/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.Repetition.Instance
import FTQCLean.FT.Postselection.SlicedBound
import FTQCLean.Binary.F2

/-!
# An instance of the erasure bound: the repetition memory with a logical check

This is a toy instance of `SlicedRounds.sliced_bound_code` with an erased slice.

**The rounds.** Each round of the repetition-code memory of `RepetitionRound` (bit-flip
noise with misreports, at most `q`) is preceded by an **ideal decoded logical check**
`checkZ`. The check keeps the amplitudes whose decoded logical bit, `y 0 + rep (syn y) 0`,
is `0`.

**The sectors.**
* The ideal accepted round acts on the logical slice `b = 0` as the good round
  `RepetitionInstance.goodPart`, and kills the slice `b = 1` (`goodS`).
* The bad part is `badPart ∘ proj₀` (`badC`). The noise comes after the check, so a round
  can leave amplitude on the wrong slice. Its accepted part is not projected away at the end,
  so the statement is not trivially true. That the amplitude is nonzero for some parameters
  is not proved.

**The statement** (`repetition_check_bound`). Start in `|0…0⟩` and keep the accepted branch,
the unnormalized `v`. After any number `M` of rounds,
`|v(1…1)| ≤ (256/25) (N + 3) (16 η)^(N+1) (|v(0…0)|² + |v(1…1)|²)^{1/2}`,
with `η = 8 (2N + 1) q`.
* The exponent is the code distance `d = N + 1`, and there is no factor `M`.
* For `N = 2` and `q ≤ 10⁻⁵` the constant is below `2·10⁻⁵`
  (`repetition_check_bound_d3`).

**What is not proved.**
* The check is ideal: a decoded logical measurement. It is not a circuit.
* As in `RepetitionRound`, `Z`-type faults are excluded.
* This is a toy instance showing that the hypotheses can be met with an erased slice. It is
  not a cultivation stage.
-/

open Finset GradedCone GradedContraction GradedLeakage MemorylessPostselection

namespace RepetitionCheck

open RepetitionMemory RepetitionRound RepetitionSectors RepetitionBlocks RepetitionInstance
  SlicedRounds

variable {N : ℕ}

/-- The decoded logical bit of a string. -/
def lbit (y : Fin (N + 1) → ZMod 2) : ZMod 2 := y 0 + rep (syn y) 0

/-- **The ideal decoded logical check**: keep the amplitudes with decoded logical bit `0`. -/
def checkZ (f : (Fin (N + 1) → ZMod 2) → ℂ) : (Fin (N + 1) → ZMod 2) → ℂ :=
  fun y => if lbit y = 0 then f y else 0

/-- The projector onto the logical slice `0`. -/
noncomputable def proj0 (w : Fin (N + 2)) : F N w →L[ℂ] F N w :=
  sliceOp fun b : ZMod 2 => if b = 0 then ContinuousLinearMap.id ℂ (V N w) else 0

theorem norm_proj0_le (w : Fin (N + 2)) : ‖proj0 w‖ ≤ 1 :=
  norm_sliceOp_le _ zero_le_one fun b => by
    split_ifs
    · exact ContinuousLinearMap.norm_id_le
    · simp

theorem sect_checkZ (f : (Fin (N + 1) → ZMod 2) → ℂ) :
    sect (checkZ f) = fun w => proj0 w (sect f w) := by
  funext w; ext b s
  have hl : lbit (gam s.val b) = b := by
    rw [lbit, syn_gam]
    simp only [gam, Pi.add_apply, Pi.smul_apply, ones, smul_eq_mul, mul_one]
    rw [add_comm (rep s.val 0) b, add_assoc, zz, add_zero]
  simp only [sect, checkZ, proj0, PiLp.toLp_apply, sliceOp_apply, hl]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp
  · simp

/-- The good part with the slice `1` killed. -/
noncomputable def goodS (P : Params N) : ZMod 2 → ∀ w' w : Fin (N + 2), V N w →L[ℂ] V N w' :=
  fun b => if b = 0 then goodPart P else 0

/-- The bad part after the check. -/
noncomputable def badC (P : Params N) : ∀ w' w : Fin (N + 2), F N w →L[ℂ] F N w' :=
  fun w' w => (badPart P w' w).comp (proj0 w)

theorem blocks_check (P : Params N) (h0 : alpha P ≠ 0) (w' w : Fin (N + 2)) :
    (liftT (tblock P w' w) + bblock P w' w).comp (proj0 w) =
      alpha P • (sliceR (goodS P) w' w + badC P w' w) := by
  rw [blocks_eq P h0, ContinuousLinearMap.smul_comp]
  congr 1
  simp only [noisy, liftR]
  rw [ContinuousLinearMap.add_comp]
  congr 1
  ext X b s
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, liftT_apply,
    proj0, sliceR, goodS, sliceOp_apply]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp

/-- `n` checked rounds with parameters `Ps 0, …, Ps (n - 1)`. -/
noncomputable def physC (Ps : ℕ → Params N) :
    ℕ → ((Fin (N + 1) → ZMod 2) → ℂ) → (Fin (N + 1) → ZMod 2) → ℂ
  | 0, f => f
  | n + 1, f => round (Ps n) (checkZ (physC Ps n f))

theorem sect_physC (Ps : ℕ → Params N) (h0 : ∀ r, alpha (Ps r) ≠ 0)
    (f : (Fin (N + 1) → ZMod 2) → ℂ) (n : ℕ) :
    sect (physC Ps n f) = (∏ r ∈ range n, alpha (Ps r)) •
      run (fun r w' w => sliceR (goodS (Ps r)) w' w + badC (Ps r) w' w) 0 n (sect f) := by
  induction n with
  | zero => simp [physC, run]
  | succ n ih =>
    have hb : act (fun w' w => liftT (tblock (Ps n) w' w) + bblock (Ps n) w' w)
        (fun w => proj0 w (sect (physC Ps n f) w)) =
        act (fun w' w => alpha (Ps n) •
          (sliceR (goodS (Ps n)) w' w + badC (Ps n) w' w)) (sect (physC Ps n f)) := by
      funext w'
      refine sum_congr rfl fun w _ => ?_
      change ((liftT (tblock (Ps n) w' w) + bblock (Ps n) w' w : F N w →L[ℂ] F N w')
          (proj0 w (sect (physC Ps n f) w))) =
        (alpha (Ps n) • (sliceR (goodS (Ps n)) w' w + badC (Ps n) w' w))
          (sect (physC Ps n f) w)
      rw [← blocks_check _ (h0 n)]; rfl
    rw [physC, sect_round_eq, sect_checkZ, hb, ih, act_smul, act_smul_ops, run_succ_right,
      zero_add, prod_range_succ, smul_smul]

/-- **The repetition memory with a logical check before each round.** With an ideal decoded
logical check before each noisy round (`X`-type data faults and misreports, all at most `q`;
no `Z` or `CNOT` faults), and `2 (2N + 1) q ≤ 1/128`,
`|v(1…1)| ≤ (256/25)(N + 3)(16η)^{N+1} ‖(v(0…0), v(1…1))‖` for every number `M` of rounds,
where `v` is the accepted vector, `η = 8 (2N + 1) q`, and the norms are those of the
no-syndrome sector. This is a ratio of amplitudes, not a probability.

The instance is degenerate: the check resets the wrong slice to `0` before every round (the
killed slices of `sliced_bound_code` are exactly `0`), so this is in effect a one-round bound,
and the contraction of killed slices is not exercised. -/
theorem repetition_check_bound (Ps : ℕ → Params N) {q : ℝ} (hP : ∀ r, (Ps r).Bounded q)
    (hx : 2 * (2 * N + 1) * q ≤ 1 / 128) (M : ℕ) :
    ‖qv 0 (sect (physC Ps M zstate)) 0‖ ≤
      256 / 25 * 1 * (((N + 1 : ℕ) : ℝ) + 2) * (16 * eta N q) ^ (N + 1) *
        ‖sect (physC Ps M zstate) 0‖ := by
  have hq0 := q_nonneg (Ps 0) (hP 0)
  have hη0 : 0 ≤ eta N q := by unfold eta; positivity
  have h0 : ∀ r, alpha (Ps r) ≠ 0 := fun r => (norm_inv_alpha_le (Ps r) (hP r) hx).2
  have hS : ∀ r, IsGood Fin.val 0 (eta N q) (eta N q) (goodS (Ps r) 0) := fun r => by
    simpa [goodS] using isGood (Ps r) (hP r) hx
  have hK : ∀ r (i : ZMod 2), i ≠ 0 → Killed Fin.val (eta N q) (eta N q) (goodS (Ps r) i) :=
    fun r i hi => ⟨fun _ _ _ => by simp [goodS, hi, pow_nonneg hη0],
      fun _ => by simp [goodS, hi, hη0]⟩
  have hB : ∀ r, BadBound Fin.val (eta N q) 1 (N + 1) (Ex N) (badC (Ps r)) := fun r =>
    let h := badBound (Ps r) (hP r) hx
    { ν0 := h.ν0, ν1 := h.ν1, dist_le := h.dist_le, one_le := h.one_le, d_le := h.d_le
      norm_le := fun w' w => (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_proj0_le w)).trans (h.norm_le w' w)) }
  have key := sliced_bound_code (setting hq0 hx) hη0 (0 : ZMod 2) hS hK hB
    (ψ := psi0) (fun i hi => by simp [psi0, hi]) M
  rw [sect_physC Ps h0, sect_zstate, qv_smul, Pi.smul_apply, Pi.smul_apply, norm_smul,
    norm_smul]
  calc _ ≤ ‖∏ r ∈ range M, alpha (Ps r)‖ * (256 / 25 * 1 * (((N + 1 : ℕ) : ℝ) + 2) *
        (16 * eta N q) ^ (N + 1) * ‖run (fun r w' w => sliceR (goodS (Ps r)) w' w +
          badC (Ps r) w' w) 0 M (single psi0) 0‖) :=
        mul_le_mul_of_nonneg_left key (norm_nonneg _)
    _ = _ := by ring

/-- **A concrete value**: for the 3-qubit code (`N = 2`) and `q ≤ 10⁻⁵`, the accepted
amplitude of the wrong codeword is at most `2·10⁻⁵` of the accepted norm, after any number of
rounds. -/
theorem repetition_check_bound_d3 (Ps : ℕ → Params 2) {q : ℝ} (hP : ∀ r, (Ps r).Bounded q)
    (hq : q ≤ 1 / 100000) (M : ℕ) :
    ‖qv 0 (sect (physC Ps M zstate)) 0‖ ≤ 1 / 50000 * ‖sect (physC Ps M zstate) 0‖ := by
  have hq0 := q_nonneg (Ps 0) (hP 0)
  have hx : 2 * (2 * ((2 : ℕ) : ℝ) + 1) * q ≤ 1 / 128 := by push_cast; linarith
  refine (repetition_check_bound Ps hP hx M).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have he : 16 * eta 2 q ≤ 16 * (4 * (2 * (2 * 2 + 1) * (1 / 100000))) := by
    unfold eta; push_cast; nlinarith
  have hp := pow_le_pow_left₀ (by unfold eta; positivity) he 3
  norm_num at hp ⊢
  nlinarith

end RepetitionCheck
