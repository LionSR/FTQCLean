/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.Repetition.Blocks
import Mathlib.Analysis.Complex.ExponentialBounds
import FTQCLean.Binary.F2

/-!
# The repetition-code memory satisfies the hypotheses of `memoryless_bound`

This file applies `MemorylessPostselection.memoryless_bound` to the `d`-qubit repetition code,
`d = N + 1`, under the noise model of `RepetitionRound`:

* memoryless coherent bit-flip-type noise, with fault amplitudes at most `q`;
* `d - 1` checks `Z_j Z_{j+1}` per round, measured by fresh ancillas, postselected on `+1`;
* misreported outcomes, with amplitude `m_j`.

Round `r` may have its own parameters `Ps r`.

## Constants

* `x = 2 (2N + 1) q`, with `2N + 1` the number of locations per round. We assume `x ≤ 1/128`.
* `η = ρ = 4 x = 8 (2N + 1) q`, `ν = 1`, `d = N + 1`.
* `E w w' = max (d - w - w') (max |w - w'| 1)`.

The round is `α (S ⊗ 1 + B)`. Here `α` is the no-syndrome amplitude of the good part, with
`|α - 1| ≤ e x`. Both `S = goodPart` and `B = badPart` are normalized by `α`. The scalar
`∏_r α_r` drops out of the final bound, because both of its sides are homogeneous.

## The statement

`repetition_memory_bound`. Start in `|0…0⟩` and run `M` rounds, keeping only the accepted
branch. The result is the unnormalized amplitude vector `v = phys Ps M zstate`. Then
`Σ_w (Σ_{s : jw s = w} |v (rep s + 1…1)|²)^{1/2} ≤ 4 D (|v 0…0|² + |v 1…1|²)^{1/2}`,
where `D` is the expression `bnd N q M` from `memoryless_bound`, and `D ≤ 1/4` is assumed.

The left side is the left side of `memoryless_bound`, `l1 (qv 0 (sect v))`. The right side
is `‖sect v 0‖`. The left side measures logical errors: in each syndrome sector it is the
amplitude of the representative of that syndrome, flipped by a logical `X`.

## What is not proved

* `Z`-type coherent faults are excluded (see `RepetitionRound`).
* Only the logical basis input `|0…0⟩` is treated; `memoryless_bound` needs `ψ` supported on one
  logical index. By symmetry, `|1…1⟩` is the same.
* The round is taken here as its configuration expansion `RepetitionRound.round`. Its equality
  with the gate-level circuit is `RepetitionCircuit.roundCircuit_eq`, and the bound for the
  circuit is `RepetitionCircuit.repetition_circuit_bound`.
-/

open Finset GradedCone GradedContraction GradedLeakage MemorylessPostselection

namespace RepetitionInstance

open RepetitionMemory RepetitionRound RepetitionSectors RepetitionBlocks

variable {N : ℕ}

/-- `η = 4 x = 8 (2N + 1) q`. -/
noncomputable def eta (N : ℕ) (q : ℝ) : ℝ := 4 * (2 * (2 * N + 1) * q)

theorem q_nonneg (P : Params N) {q : ℝ} (hP : P.Bounded q) : 0 ≤ q :=
  (norm_nonneg _).trans (hP.1 0)

/-- **The no-syndrome amplitude is close to `1`**: `|α| ≥ 3/4`. -/
theorem norm_inv_alpha_le (P : Params N) {q : ℝ} (hP : P.Bounded q)
    (hx : 2 * (2 * N + 1) * q ≤ 1 / 128) : ‖(alpha P)⁻¹‖ ≤ 4 / 3 ∧ alpha P ≠ 0 := by
  have hq0 := q_nonneg P hP
  have he := Real.exp_one_lt_three
  have h1 := (norm_alpha_sub_le P hP).trans (tail_le (N := N) hq0 (by linarith) 1)
  rw [pow_one] at h1
  have hx0 : 0 ≤ 2 * (2 * (N : ℝ) + 1) * q := by positivity
  have h2 : Real.exp 1 * (2 * (2 * N + 1) * q) ≤ 3 * (1 / 128) :=
    mul_le_mul he.le hx hx0 (by norm_num)
  have h3 := norm_sub_norm_le (1 : ℂ) (alpha P)
  rw [norm_sub_rev, norm_one] at h3
  have h4 : 3 / 4 ≤ ‖alpha P‖ := by linarith
  refine ⟨?_, fun h => by rw [h, norm_zero] at h4; norm_num at h4⟩
  rw [norm_inv]
  exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)

/-- **The scaling estimate**: `|α|⁻¹ · tail m ≤ (4 x) ^ m` for `m ≥ 1`. -/
theorem scale_le (P : Params N) {q : ℝ} (hP : P.Bounded q) (hx : 2 * (2 * N + 1) * q ≤ 1 / 128)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≤ tail N q m) : ‖(alpha P)⁻¹‖ * t ≤ eta N q ^ m := by
  have hq0 := q_nonneg P hP
  have hx0 : 0 ≤ 2 * (2 * (N : ℝ) + 1) * q := by positivity
  have he := Real.exp_one_lt_three
  have htl : t ≤ Real.exp 1 * (2 * (2 * N + 1) * q) ^ m :=
    ht.trans (tail_le (N := N) hq0 (by linarith) m)
  have h4 : (4 : ℝ) ≤ 4 ^ m := le_self_pow₀ (by norm_num) (by omega)
  have hxm : 0 ≤ (2 * (2 * (N : ℝ) + 1) * q) ^ m := pow_nonneg hx0 m
  rw [eta, mul_pow]
  calc ‖(alpha P)⁻¹‖ * t ≤ 4 / 3 * (Real.exp 1 * (2 * (2 * N + 1) * q) ^ m) :=
        (mul_le_mul_of_nonneg_left htl (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (norm_inv_alpha_le P hP hx).1 (by positivity))
    _ ≤ 4 * (2 * (2 * N + 1) * q) ^ m := by nlinarith
    _ ≤ 4 ^ m * (2 * (2 * N + 1) * q) ^ m := mul_le_mul_of_nonneg_right h4 hxm

/-- The good round `S = α⁻¹ tblock`. -/
noncomputable def goodPart (P : Params N) : ∀ w' w : Fin (N + 2), V N w →L[ℂ] V N w' :=
  fun w' w => (alpha P)⁻¹ • tblock P w' w

/-- The bad part `B = α⁻¹ bblock`. -/
noncomputable def badPart (P : Params N) : ∀ w' w : Fin (N + 2), F N w →L[ℂ] F N w' :=
  fun w' w => (alpha P)⁻¹ • bblock P w' w

/-- **The good part is a good round** with `η = ρ = 4 x`. -/
theorem isGood (P : Params N) {q : ℝ} (hP : P.Bounded q) (hx : 2 * (2 * N + 1) * q ≤ 1 / 128) :
    IsGood Fin.val 0 (eta N q) (eta N q) (goodPart P) where
  diag0 := by
    simp only [goodPart, tblock_zero, smul_smul, inv_mul_cancel₀ (norm_inv_alpha_le P hP hx).2,
      one_smul]
  off w' w hne := by
    have hv : w'.val ≠ w.val := fun h => hne (Fin.ext h)
    have hd : 1 ≤ Nat.dist w.val w'.val := by unfold Nat.dist; omega
    rw [goodPart, norm_smul]
    refine scale_le P hP hx hd (norm_tblock_le P hP w' w fun σ hσ => qmap_eq_zero _ _ ?_)
    have := wt_flip_le σ
    rw [Nat.dist_comm] at hσ; omega
  diag w hw := by
    have h := norm_tblock_le P hP w w (m := 1) fun σ hσ => by
      obtain rfl := eq_ideal_of_nf (Nat.lt_one_iff.1 hσ)
      exact qmap_ideal_eq_zero P fun h => hw (Fin.ext h.1)
    rw [goodPart, norm_smul]
    simpa using scale_le P hP hx le_rfl h

/-- The exponent of the bad part. -/
def Ex (N : ℕ) (w w' : Fin (N + 2)) : ℕ :=
  max (N + 1 - w.val - w'.val) (max (Nat.dist w.val w'.val) 1)

/-- **The bad part satisfies (B)** with `ν = 1`, `d = N + 1` and exponent `Ex`. -/
theorem badBound (P : Params N) {q : ℝ} (hP : P.Bounded q) (hx : 2 * (2 * N + 1) * q ≤ 1 / 128) :
    BadBound Fin.val (eta N q) 1 (N + 1) (Ex N) (badPart P) where
  ν0 := zero_le_one
  ν1 := le_rfl
  dist_le _ _ := le_max_of_le_right (le_max_left _ _)
  one_le _ _ := le_max_of_le_right (le_max_right _ _)
  d_le w w' := by
    have := le_max_left (N + 1 - w.val - w'.val) (max (Nat.dist w.val w'.val) 1)
    unfold Ex; omega
  norm_le w' w := by
    have h1 : 1 ≤ Ex N w w' := le_max_of_le_right (le_max_right _ _)
    rw [badPart, norm_smul, one_mul]
    refine scale_le P hP hx h1 (norm_bblock_le P hP w' w fun σ hg hσ => ?_)
    rcases lt_max_iff.1 hσ with h | h
    · exact absurd (by unfold Good; omega) hg
    rcases lt_max_iff.1 h with h | h
    · refine pmap_eq_zero _ _ ?_
      have := wt_flip_le σ
      rw [Nat.dist_comm] at h; omega
    · have h0 : nf σ = 0 := by omega
      by_cases hw : w'.val = 0 ∧ w.val = 0
      · exact absurd (by unfold Good; omega) hg
      · obtain rfl := eq_ideal_of_nf h0
        exact pmap_ideal_eq_zero P hw

/-- The unit vector of the sector of weight `0`. -/
noncomputable def e₀ : V N 0 := PiLp.single 2 z0 (1 : ℂ)

/-- The coordinate of the sector of weight `0`. -/
noncomputable def coord0 : V N 0 →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Sec N 0 => ℂ) z0

theorem setting {q : ℝ} (hq0 : 0 ≤ q) (hx : 2 * (2 * N + 1) * q ≤ 1 / 128) :
    Setting Fin.val 0 (eta N q) (eta N q) (e₀ (N := N)) coord0 where
  inj := Fin.val_injective
  wt₀ := rfl
  η0 := by unfold eta; positivity
  η1 := by unfold eta; linarith
  ρ1 := by unfold eta; linarith
  coord_smul v := by
    ext s; obtain rfl := sec_zero_eq s
    simp [e₀, coord0]
  norm_e₀ := by simp [e₀]

/-! ### The physical iterate -/

/-- `n` accepted rounds with parameters `Ps 0, …, Ps (n - 1)`. -/
noncomputable def phys (Ps : ℕ → Params N) :
    ℕ → ((Fin (N + 1) → ZMod 2) → ℂ) → (Fin (N + 1) → ZMod 2) → ℂ
  | 0, f => f
  | n + 1, f => round (Ps n) (phys Ps n f)

theorem act_smul_ops (c : ℂ) (A : ∀ w' w : Fin (N + 2), F N w →L[ℂ] F N w')
    (X : ∀ w, F N w) : act (fun w' w => c • A w' w) X = c • act A X := by
  funext w'; simp [act, smul_sum]

theorem blocks_eq (P : Params N) (h0 : alpha P ≠ 0) (w' w : Fin (N + 2)) :
    liftT (tblock P w' w) + bblock P w' w = alpha P • noisy (goodPart P) (badPart P) w' w := by
  simp only [noisy, liftR, goodPart, badPart, liftT_smul, smul_add, smul_smul,
    mul_inv_cancel₀ h0, one_smul]

/-- **The physical rounds are the normalized rounds**, up to the scalar `∏_r α_r`. -/
theorem sect_phys (Ps : ℕ → Params N) (h0 : ∀ r, alpha (Ps r) ≠ 0)
    (f : (Fin (N + 1) → ZMod 2) → ℂ) (n : ℕ) :
    sect (phys Ps n f) = (∏ r ∈ range n, alpha (Ps r)) •
      run (fun r => noisy (goodPart (Ps r)) (badPart (Ps r))) 0 n (sect f) := by
  induction n with
  | zero => simp [phys, run]
  | succ n ih =>
    have hb : (fun w' w => liftT (tblock (Ps n) w' w) + bblock (Ps n) w' w) =
        fun w' w => alpha (Ps n) • noisy (goodPart (Ps n)) (badPart (Ps n)) w' w := by
      funext w' w; exact blocks_eq _ (h0 n) w' w
    rw [phys, sect_round_eq, ih, hb, act_smul, act_smul_ops, run_succ_right, zero_add,
      prod_range_succ, smul_smul]

/-! ### The initial state -/

/-- The amplitudes of `|0…0⟩`. -/
def zstate : (Fin (N + 1) → ZMod 2) → ℂ := fun y => if y = 0 then 1 else 0

/-- `|0…0⟩` in sector form: logical `0` in the sector of weight `0`. -/
noncomputable def psi0 : F N 0 := PiLp.single 2 (0 : ZMod 2) e₀

theorem ones_ne_zero : ones (N := N) ≠ 0 := fun h => by
  have := congrFun h 0; simp [ones] at this

theorem sect_zstate : sect (zstate (N := N)) = single psi0 := by
  funext w; ext b s
  by_cases hw : w = 0
  · subst hw; obtain rfl := sec_zero_eq s
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · simp only [sect, zstate, gam, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_smul, add_zero, z0,
        rep_zero, ↓reduceIte, single, psi0, e₀, Pi.single_eq_same, PiLp.single_eq_same]
      exact (PiLp.single_eq_same (p := 2) (β := fun _ : Sec N 0 => ℂ) z0 1).symm
    · simp only [sect, zstate, gam, Fin.coe_ofNat_eq_mod, Nat.zero_mod, one_smul, z0, rep_zero,
        zero_add, ones_ne_zero, ↓reduceIte, single, psi0, Pi.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, PiLp.single_eq_of_ne, WithLp.ofLp_zero]
      rfl
  · have hg : gam s.val b ≠ 0 := fun h => by
      have hs : s.val = 0 := by rw [← syn_gam s.val b, h]; funext j; simp [syn]
      have := s.property; rw [hs, jw_zero] at this; exact hw (Fin.ext this.symm)
    simp [sect, zstate, single, hg, hw]

/-! ### The theorem -/

theorem qv_smul (c : ℂ) (X : ∀ w, F N w) : qv (0 : ZMod 2) (c • X) = c • qv 0 X := by
  funext w; ext i; simp only [qv, Pi.smul_apply, PiLp.toLp_apply, PiLp.smul_apply]
  split_ifs <;> simp

theorem l1_smul (c : ℂ) (X : ∀ w, F N w) : l1 (c • X) = ‖c‖ * l1 X := by
  simp [l1, norm_smul, mul_sum]

/-- The constant `D` of `memoryless_bound`, with `ν = 1`, `d = N + 1` and `η = 8 (2N + 1) q`. -/
noncomputable def bnd (N : ℕ) (q : ℝ) (M : ℕ) : ℝ :=
  127 / 126 * (63 / 61) * (M * (2 * 1 * ((N + 1 : ℕ) + 4) * (16 * eta N q) ^ (N + 1)) +
    3 / 2 * (2 * 1 * (((N + 1 + 1) / 2 : ℕ) + 2) * (16 * eta N q) ^ ((N + 1 + 1) / 2)))

/-- **The repetition-code memory under coherent bit-flip noise with misreports.**

Model (`RepetitionRound`):
* `d = N + 1` data qubits, `M` rounds;
* in round `r` each data qubit undergoes `I + β_i I + α_i X_i`, and each of the `N` checks
  `Z_j Z_{j+1}` is measured by a fresh ancilla and postselected on `+1`;
* the check's accepted part is `Π_even + c_j Π_even + m_j Π_odd`, where `m_j` is a misreport;
* all of `α, β, c, m` are at most `q` in modulus (`Params.Bounded`), and they may vary
  from round to round.

Let `v` be the unnormalized accepted state after `M` rounds from `|0…0⟩`, and let
`x = 2 (2N + 1) q ≤ 1/128`. If `D = bnd N q M ≤ 1/4`, then
`Σ_w (Σ_{s : jw s = w} |v(rep s + 1…1)|²)^{1/2} ≤ 4 D (|v(0…0)|² + |v(1…1)|²)^{1/2}`. In the
notation of the library this is `l1 (qv 0 (sect v)) ≤ 4 D ‖sect v 0‖`.

This is `memoryless_bound` applied with `η = ρ = 8 (2N + 1) q`, `ν = 1`, `d = N + 1` and
`E w w' = max (d - w - w') (max |w - w'| 1)`. It is an instance of the theorem of §1 of
`docs/research/postselection/memoryless_postselection.md` (instantiated as in §5), not a new bound.
`Z`-type coherent faults are excluded: the repetition code does not detect them. -/
theorem repetition_memory_bound (Ps : ℕ → Params N) {q : ℝ} (hP : ∀ r, (Ps r).Bounded q)
    (hx : 2 * (2 * N + 1) * q ≤ 1 / 128) (M : ℕ) (hD : bnd N q M ≤ 1 / 4) :
    l1 (qv 0 (sect (phys Ps M zstate))) ≤ 4 * bnd N q M * ‖sect (phys Ps M zstate) 0‖ := by
  have hq0 := q_nonneg (Ps 0) (hP 0)
  have h0 : ∀ r, alpha (Ps r) ≠ 0 := fun r => (norm_inv_alpha_le (Ps r) (hP r) hx).2
  have hψ1 : ‖(psi0 : F N 0)‖ = 1 := by simp [psi0, e₀]
  have key := memoryless_bound (setting hq0 hx) (S := fun r => goodPart (Ps r))
    (fun r => isGood (Ps r) (hP r) hx) (B := fun r => badPart (Ps r))
    (fun r => badBound (Ps r) (hP r) hx) (0 : ZMod 2) hψ1
    (fun i hi => by simp [psi0, hi]) M hD
  rw [sect_phys Ps h0, sect_zstate, qv_smul, l1_smul, Pi.smul_apply, norm_smul]
  calc _ ≤ ‖∏ r ∈ range M, alpha (Ps r)‖ * (4 * bnd N q M *
        ‖run (fun r => noisy (goodPart (Ps r)) (badPart (Ps r))) 0 M (single psi0) 0‖) :=
        mul_le_mul_of_nonneg_left key (norm_nonneg _)
    _ = _ := by ring

end RepetitionInstance
