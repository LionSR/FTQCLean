/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagicQudit.MultiQudit

/-!
# Discrete Wigner theory for qudit bound magic: Hudson's theorem and qutrit barrier

This file develops the discrete Wigner theory of the qudit bound-magic hierarchy
`STAB_n^{(d)} ⊆ B_n^{(d)}` across all odd dimensions `d ≥ 3` and all finite registers `ι`:

1. **Sharp `1 / d^n` PPT Weyl weight bound** (`IsPPTWeyl.le_inv_pow`): every PPT Weyl channel on
   `ι` qudits of any dimension `d ≥ 1` satisfies `p v ≤ (d ^ Fintype.card ι)⁻¹`, sharpening the
   `1/2` bound noted in `FTQCLean.Quantum.BoundMagicQudit.Gap`.
2. **Clifford covariance and Gross's discrete Hudson theorem for all odd `d`**
   (`phasePoint_conj_clifford`, `wigner_conj_clifford`, `wigner_nonneg_of_mem_stabSet`): for
   every odd dimension `d` (prime or composite) and every finite register `ι`, every Clifford
   unitary permutes the Gross phase-point operators `A_u` (Gross, J. Math. Phys. 47, 122107
   (2006), Theorem 1 / Section III; Veitch–Ferrie–Gross–Emerson, New J. Phys. 14, 113011 (2012),
   arXiv:1201.1256, Theorem 1), and every stabilizer state `ρ ∈ stabSet d ι` has nonnegative
   discrete Wigner function everywhere (`0 ≤ wigner ρ u`).
3. **Universal qutrit Wigner-positivity barrier (`B_n^{(3)} ⊆ W_+^{(3, n)}`)**
   (`wigner_nonneg_of_mem_boundSet_three`, `wigner_nonneg_of_reach_three`): because `-2 = 1` in
   `ZMod 3`, the anti-diagonal Wigner functional of a qutrit Weyl channel contracts its input
   against a principal block of `Choi(T ∘ E_p)`. Consequently, **every** `ρ ∈ boundSet 3 ι`
   (and every operator reachable from it by stabilizer operations) has nonnegative discrete Wigner
   function on **every** finite register `ι` (`n ≥ 0`), explaining structurally why Luo's
   PPT-Weyl-channel framework (arXiv:2611.41046, Section 4) cannot yield a Wigner-negative
   bound-magic state on any number of qutrits.
4. **Sharp odd-dimension Wigner-negativity dichotomy**
   (`exists_wigner_neg_mem_boundSet_all`, `exists_wigner_neg_mem_boundSet_iff`,
   `exists_not_wigner_nonneg_mem_boundSet_iff`): for every odd `d ≥ 3` and every nonempty finite
   register `ι`, `boundSet d ι` contains a state with a negative discrete Wigner value if and
   only if `5 ≤ d`.
5. **Partial-trace stability of `STAB` onto one qudit** (`partialTrace_mem_stabSet_unit`): for
   every odd prime `d` and every finite register `κ`, tracing out `κ` maps `stabSet d (Unit ⊕ κ)`
   into `stabSet d Unit`.
6. **Single-qutrit and all-`n` Wigner-positive qutrit bound magic (`STAB_n^{(3)} ⊊ B_n^{(3)}`)**
   (`stabSet_ssubset_boundSet_qutrit`, `stabSet_ssubset_boundSet_qutrit_all`,
   `qutrit_bound_magic_every_n`, `qutrit_bound_magic_exact_every_n`): in sharp contrast to qubits
   (`BoundMagic.boundSet_unit_eq_stabSet`), `B_n^{(3)}` already strictly contains `STAB_n^{(3)}`
   starting at a single qutrit (`n = 1`), witnessed by the 5-operator PPT Weyl channel
   `xzChannel3` (uniform on `{I, Z, Z², X, X²}`) applied to `(|0⟩ + i|1⟩)/√2` and separated from
   `STAB_1^{(3)}` by an explicit MUB facet witness (`(3 - 2√3)/15 < 0`).
7. **Unified strict inclusion for every odd `d ≥ 3` and every `n ≥ 1`**
   (`stabSet_ssubset_boundSet_odd_all`): combining (2), (4), and (6) proves
   `stabSet d ι ⊂ boundSet d ι` for every odd `d ≥ 3` (prime or composite) and every nonempty
   finite register `ι`.
8. **Forward VFGE no-distillation theorem with explicit fidelity gap (all odd `d`, all `n`)**
   (`Reach.wigner_nonneg`, `Reach.re_fidelity_le_of_wigner_neg`,
   `Reach.exists_fidelity_gap_of_wigner_neg`): formalizing Veitch–Ferrie–Gross–Emerson (New J.
   Phys. 14, 113011 (2012), arXiv:1201.1256, Theorem 2), stabilizer protocols on any number of
   copies of any Wigner-positive state preserve Wigner positivity everywhere (for every odd `d`,
   prime or composite), and therefore cannot distill any multi-qudit pure state `ψ` with a
   negative discrete Wigner value `w < 0`, with the explicit quantitative fidelity ceiling
   `Re ⟨ψ|X|ψ⟩ ≤ (1 - λ² / (λ² + 2λ + 4)) Tr X` where `λ = -d^|κ| w > 0`.
9. **Gross's full discrete Hudson theorem & complete forward VFGE Theorem 2 for all odd primes**
   (`pureProj_mem_pureStab_iff_wigner_nonneg`, `pureProj_mem_pureStab_iff_wigner_re_nonneg`,
   `exists_wigner_neg_of_not_pureStab`,
   `Reach.exists_fidelity_gap_of_not_pureStab_of_wigner_nonneg`,
   `Reach.exact_not_distillable_of_wigner_nonneg`): proving the converse of Gross's discrete Hudson
   theorem (Gross, J. Math. Phys. 47, 122107 (2006), Theorem 3) for every odd prime `d` and every
   finite register `κ` (`|ψ⟩⟨ψ| ∈ pureStab d κ ↔ ∀ u, 0 ≤ wigner (|ψ⟩⟨ψ|) u`), via Fourier
   inversion of the discrete Wigner function, midpoint log-concavity, cocycle algebra without
   branch cuts, and multi-qudit Clifford peeling; combining with (8) yields the full literal VFGE
   Theorem 2 (every Wigner-positive state has a positive fidelity gap against every multi-qudit
   pure non-stabilizer target).
-/

open Matrix
open scoped ComplexOrder
open BoundMagic

namespace BoundMagicQudit

/-! ### Sharp `1 / d^n` bound on the weights of a PPT Weyl channel -/

section PPTWeightBound

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entry `(s, t)` of `E_p(|s - a₀⟩⟨t - a₀|)` isolates the `X`-shift `a₀`. -/
private theorem weylChannel_single_shift_apply (p : Lab d ι → ℝ) (a₀ s t : ι → ZMod d) :
    weylChannel p (Matrix.single (s - a₀) (t - a₀) (1 : ℂ)) s t =
      ∑ b : ι → ZMod d, (p (a₀, b) : ℂ) * chi (b ⬝ᵥ (s - t)) := by
  simp only [weylChannel, Matrix.sum_apply, Matrix.smul_apply, weyl_conj_apply, smul_eq_mul,
    Matrix.single_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a₀]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : s - a₀ ≠ s - a := fun h => ha (sub_right_injective h).symm
    simp [hne]
  · simp

/-- Fourier inversion on a single weight `p (a₀, b₀)` from matrix-unit outputs of `E_p`. -/
private theorem sum_chi_mul_weylChannel_single (p : Lab d ι → ℝ) (v : Lab d ι) :
    ∑ s : ι → ZMod d, ∑ t : ι → ZMod d,
        chi (-(v.2 ⬝ᵥ (s - t))) *
          weylChannel p (Matrix.single (s - v.1) (t - v.1) (1 : ℂ)) s t =
      ((d : ℂ) ^ Fintype.card ι) ^ 2 * (p v : ℂ) := by
  simp_rw [weylChannel_single_shift_apply, Finset.mul_sum]
  have hswap : ∀ s : ι → ZMod d,
      ∑ t : ι → ZMod d, ∑ b : ι → ZMod d,
        chi (-(v.2 ⬝ᵥ (s - t))) * ((p (v.1, b) : ℂ) * chi (b ⬝ᵥ (s - t))) =
      ∑ b : ι → ZMod d, (p (v.1, b) : ℂ) *
        ∑ t : ι → ZMod d, chi ((b - v.2) ⬝ᵥ (s - t)) := by
    intro s
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_left_comm, ← chi_add]
    congr 2
    simp only [sub_dotProduct]
    ring
  simp_rw [hswap]
  rw [Finset.sum_comm]
  have hinner : ∀ b : ι → ZMod d,
      ∑ s : ι → ZMod d, ∑ t : ι → ZMod d, chi ((b - v.2) ⬝ᵥ (s - t)) =
        if b = v.2 then ((d : ℂ) ^ Fintype.card ι) ^ 2 else 0 := by
    intro b
    have hs : ∀ s : ι → ZMod d,
        ∑ t : ι → ZMod d, chi ((b - v.2) ⬝ᵥ (s - t)) =
          if b = v.2 then (d : ℂ) ^ Fintype.card ι else 0 := by
      intro s
      have heq := Fintype.sum_equiv (Equiv.subLeft s)
        (fun t => chi ((b - v.2) ⬝ᵥ (s - t)))
        (fun u => chi (u ⬝ᵥ (b - v.2)))
        (fun t => by simp [dotProduct_comm])
      rw [heq, sum_chi_dotProduct]
      simp only [sub_eq_zero]
    simp_rw [hs]
    split_ifs with hb
    · simp [sq, ZMod.card]
    · simp
  have hsum : ∑ b : ι → ZMod d, ∑ s : ι → ZMod d, (p (v.1, b) : ℂ) *
        ∑ t : ι → ZMod d, chi ((b - v.2) ⬝ᵥ (s - t)) =
      ∑ b : ι → ZMod d, (p (v.1, b) : ℂ) *
        ∑ s : ι → ZMod d, ∑ t : ι → ZMod d, chi ((b - v.2) ⬝ᵥ (s - t)) :=
    Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  rw [hsum]
  simp_rw [hinner]
  rw [Finset.sum_eq_single v.2]
  · simp only [↓reduceIte, mul_comm, Prod.mk.eta]
  · intro b _ hb; simp [hb]
  · simp

/-- **Sharp `1 / d^n` bound on the weights of a PPT Weyl channel** (resolving the `1/2` vs `1/d^n`
note in `FTQCLean.Quantum.BoundMagicQudit.Gap`): every PPT Weyl channel on `ι` qudits of
dimension `d` puts weight at most `1 / d^|ι|` on each Weyl label. -/
theorem IsPPTWeyl.le_inv_pow {p : Lab d ι → ℝ} (hp : IsPPTWeyl p) (v : Lab d ι) :
    p v ≤ ((d : ℝ) ^ Fintype.card ι)⁻¹ := by
  obtain ⟨r, K, hK⟩ := hp.ppt
  have hentry : ∀ s t : ι → ZMod d,
      weylChannel p (Matrix.single (s - v.1) (t - v.1) (1 : ℂ)) s t =
        ∑ i : Fin r, K i t (s - v.1) * star (K i s (t - v.1)) := by
    intro s t
    have h := congrFun (congrFun (hK (Matrix.single (s - v.1) (t - v.1) (1 : ℂ))) t) s
    dsimp only at h
    rw [transpose_apply] at h
    rw [h, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single (t - v.1)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (s - v.1)]
      · simp [conjTranspose_apply]
      · intro a _ ha; simp [Ne.symm ha]
      · simp
    · intro b _ hb
      have h0 : (K i * Matrix.single (s - v.1) (t - v.1) (1 : ℂ)) t b = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hb]
      rw [h0, zero_mul]
    · simp
  have htr : ∑ i : Fin r, ∑ x : ι → ZMod d, ∑ y : ι → ZMod d, ‖K i x y‖ ^ 2 =
      (d : ℝ) ^ Fintype.card ι := by
    have h1 := congrArg Matrix.trace (hK 1)
    dsimp only at h1
    rw [Matrix.trace_transpose, trace_weylChannel, hp.sum_eq_one, Complex.ofReal_one, one_mul,
      Matrix.trace_one, Fintype.card_fun, ZMod.card, Matrix.trace_sum] at h1
    have hre := congrArg Complex.re h1
    rw [Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_one, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hmain := congrArg Complex.re (sum_chi_mul_weylChannel_single p v)
  simp only [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re] at hmain
  have hbound : ((d : ℝ) ^ Fintype.card ι) ^ 2 * p v ≤ (d : ℝ) ^ Fintype.card ι := by
    rw [← hmain]
    simp_rw [hentry, Finset.mul_sum, Complex.re_sum]
    have hre_le : ∀ (i : Fin r) (s t : ι → ZMod d),
        (chi (-(v.2 ⬝ᵥ (s - t))) * (K i t (s - v.1) * star (K i s (t - v.1)))).re ≤
          (‖K i t (s - v.1)‖ ^ 2 + ‖K i s (t - v.1)‖ ^ 2) / 2 := by
      intro i s t
      have h1 : (chi (-(v.2 ⬝ᵥ (s - t))) * (K i t (s - v.1) * star (K i s (t - v.1)))).re ≤
          ‖chi (-(v.2 ⬝ᵥ (s - t))) * (K i t (s - v.1) * star (K i s (t - v.1)))‖ :=
        Complex.re_le_norm _
      rw [norm_mul, norm_mul, norm_chi, one_mul, norm_star] at h1
      nlinarith [sq_nonneg (‖K i t (s - v.1)‖ - ‖K i s (t - v.1)‖)]
    calc ∑ s : ι → ZMod d, ∑ t : ι → ZMod d, ∑ i : Fin r,
            (chi (-(v.2 ⬝ᵥ (s - t))) * (K i t (s - v.1) * star (K i s (t - v.1)))).re
        = ∑ s : ι → ZMod d, ∑ i : Fin r, ∑ t : ι → ZMod d,
            (chi (-(v.2 ⬝ᵥ (s - t))) * (K i t (s - v.1) * star (K i s (t - v.1)))).re :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ i : Fin r, ∑ s : ι → ZMod d, ∑ t : ι → ZMod d,
            (chi (-(v.2 ⬝ᵥ (s - t))) * (K i t (s - v.1) * star (K i s (t - v.1)))).re :=
          Finset.sum_comm
      _ ≤ ∑ i : Fin r, ∑ s : ι → ZMod d, ∑ t : ι → ZMod d,
            (‖K i t (s - v.1)‖ ^ 2 + ‖K i s (t - v.1)‖ ^ 2) / 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ =>
            Finset.sum_le_sum fun t _ => hre_le i s t
      _ = ∑ i : Fin r, ∑ x : ι → ZMod d, ∑ y : ι → ZMod d, ‖K i x y‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hA : ∑ s : ι → ZMod d, ∑ t : ι → ZMod d, ‖K i t (s - v.1)‖ ^ 2 =
              ∑ x : ι → ZMod d, ∑ y : ι → ZMod d, ‖K i x y‖ ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ =>
              Fintype.sum_equiv (Equiv.subRight v.1) _ _ fun s => rfl
          have hB : ∑ s : ι → ZMod d, ∑ t : ι → ZMod d, ‖K i s (t - v.1)‖ ^ 2 =
              ∑ x : ι → ZMod d, ∑ y : ι → ZMod d, ‖K i x y‖ ^ 2 :=
            Finset.sum_congr rfl fun x _ =>
              Fintype.sum_equiv (Equiv.subRight v.1) _ _ fun t => rfl
          simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hA, hB]
          ring
      _ = (d : ℝ) ^ Fintype.card ι := htr
  have hd : (0 : ℝ) < (d : ℝ) ^ Fintype.card ι :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))) _
  rw [← mul_le_mul_iff_right₀ hd, mul_inv_cancel₀ hd.ne']
  nlinarith

end PPTWeightBound

/-! ### Gross's discrete Wigner Clifford covariance and discrete Hudson theorem (all odd `d`) -/

section DiscreteHudson

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every complex `d`-th root of unity is a value of `chi` on `ZMod d`. -/
private theorem exists_chi_of_pow_eq_one {z : ℂ} (hz : z ^ d = 1) :
    ∃ k : ZMod d, z = chi k := by
  obtain ⟨i, hi, hpow⟩ := (Complex.isPrimitiveRoot_exp d (NeZero.ne d)).eq_pow_of_pow_eq_one hz
  refine ⟨(i : ZMod d), ?_⟩
  rw [← hpow, ← Complex.exp_natCast_mul, chi, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
    ZMod.val_natCast_of_lt hi]
  congr 1
  ring

/-- In any odd modulus `d`, `2` is a unit in `ZMod d`. -/
theorem isUnit_two_of_odd (hodd : Odd d) : IsUnit (2 : ZMod d) := by
  obtain ⟨m, rfl⟩ := hodd
  refine isUnit_iff_exists_inv.2 ⟨((m + 1 : ℕ) : ZMod (2 * m + 1)), ?_⟩
  have hself : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self (2 * m + 1)
  push_cast at hself ⊢
  linear_combination hself

/-- Multiplication law of Weyl operators: `W_v W_w = χ(v₂ · w₁) W_{v + w}`. -/
theorem weyl_mul (v w : Lab d ι) :
    weyl v * weyl w = chi (v.2 ⬝ᵥ w.1) • weyl (v + w) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.smul_apply, weyl_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (y + w.1)]
  · simp only [Prod.fst_add, Prod.snd_add, ↓reduceIte]
    have hadd : y + w.1 + v.1 = y + (v.1 + w.1) := by abel
    rw [hadd]
    by_cases h : x = y + (v.1 + w.1)
    · rw [ite_eq_left h, ite_eq_left h, ← chi_add, ← chi_add]
      congr 1
      simp only [dotProduct_add, add_dotProduct]
      ring
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, mul_zero]
  · intro z _ hz; simp [hz]
  · simp

/-- The Gross symmetric Weyl operator `T_v = χ(2⁻¹ (v₁ · v₂)) W_v`, parameterized by `t = 2⁻¹`. -/
noncomputable def symWeyl (t : ZMod d) (v : Lab d ι) : Op d ι :=
  chi (t * (v.1 ⬝ᵥ v.2)) • weyl v

omit [DecidableEq ι] in
private theorem symWeyl_zero (t : ZMod d) : symWeyl t (0 : Lab d ι) = 1 := by
  simp [symWeyl, weyl_zero]

/-- Multiplication law of symmetric Weyl operators:
`T_v T_w = χ(2⁻¹ (v₂ · w₁ - v₁ · w₂)) T_{v + w}`. -/
theorem symWeyl_mul {t : ZMod d} (ht : 2 * t = 1) (v w : Lab d ι) :
    symWeyl t v * symWeyl t w =
      chi (t * (v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2)) • symWeyl t (v + w) := by
  simp only [symWeyl, Matrix.smul_mul, Matrix.mul_smul, smul_smul, weyl_mul, ← chi_add]
  congr 2
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm w.1 v.2]
  linear_combination (v.2 ⬝ᵥ w.1) * ht.symm

/-- Powers of a symmetric Weyl operator: `T_v^n = T_{n • v}`. -/
theorem symWeyl_pow {t : ZMod d} (ht : 2 * t = 1) (v : Lab d ι) (n : ℕ) :
    symWeyl t v ^ n = symWeyl t (n • v) := by
  induction n with
  | zero => simp [symWeyl_zero]
  | succ n ih =>
    rw [pow_succ, ih, symWeyl_mul ht, add_smul, one_smul]
    have hzero : (n • v).2 ⬝ᵥ v.1 - (n • v).1 ⬝ᵥ v.2 = 0 := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_comm v.1 v.2, sub_self]
    rw [hzero, mul_zero, chi_zero, one_smul]

/-- In odd dimension `d`, every symmetric Weyl operator has order dividing `d`: `T_v^d = 1`. -/
theorem symWeyl_pow_card {t : ZMod d} (ht : 2 * t = 1) (v : Lab d ι) :
    symWeyl t v ^ d = 1 := by
  rw [symWeyl_pow ht]
  have hd0 : d • v = 0 := by
    ext i <;> simp
  rw [hd0, symWeyl_zero]

/-- **Parity operator as the uniform sum of symmetric Weyl operators** (Gross 2006, eq. (16)):
`A_0 = d^{-n} ∑_v T_v`. -/
theorem parity_eq_sum_symWeyl {t : ZMod d} (ht : 2 * t = 1) :
    (parity : Op d ι) = (((d : ℂ) ^ Fintype.card ι)⁻¹) • ∑ v : Lab d ι, symWeyl t v := by
  have hd : (d : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  ext x y
  simp only [parity, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, symWeyl, weyl_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (x - y)]
  · have hxy : x = y + (x - y) := by abel
    have hterm : ∀ b : ι → ZMod d,
        chi (t * ((x - y) ⬝ᵥ b)) * (if x = y + (x - y) then chi (b ⬝ᵥ y) else 0) =
          chi (b ⬝ᵥ (t • (x + y))) := by
      intro b
      rw [ite_eq_left hxy, ← chi_add]
      congr 1
      simp only [dotProduct, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (b i * y i) * ht.symm
    simp_rw [hterm, sum_chi_dotProduct]
    have hiff : t • (x + y) = 0 ↔ x = -y := by
      constructor
      · intro h
        have h2 : (2 : ZMod d) • (t • (x + y)) = 0 := by rw [h, smul_zero]
        rw [smul_smul, ht, one_smul] at h2
        exact eq_neg_of_add_eq_zero_left h2
      · intro h; rw [h, neg_add_cancel, smul_zero]
    by_cases h : x = -y
    · rw [ite_eq_left h, ite_eq_left (hiff.2 h), inv_mul_cancel₀ hd]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.1 h), mul_zero]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    have : x ≠ y + a := fun h => ha (by rw [h]; abel)
    rw [ite_eq_right this, mul_zero]
  · simp

/-- Phase-point operator in the symmetric Weyl basis:
`A_u = d^{-n} ∑_v χ(u₂ · v₁ - v₂ · u₁) T_v`. -/
theorem phasePoint_eq_sum_symWeyl {t : ZMod d} (ht : 2 * t = 1) (u : Lab d ι) :
    phasePoint u =
      (((d : ℂ) ^ Fintype.card ι)⁻¹) •
        ∑ v : Lab d ι, chi (u.2 ⬝ᵥ v.1 - v.2 ⬝ᵥ u.1) • symWeyl t v := by
  rw [phasePoint, parity_eq_sum_symWeyl ht, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [symWeyl, Matrix.mul_smul, Matrix.smul_mul, weyl_conj_weyl, smul_smul, mul_comm]

omit [DecidableEq ι] in
/-- Equality of nonzero scalar multiples of symmetric Weyl operators forces equal labels and
equal scalars. -/
private theorem eq_of_symWeyl_eq_smul {t : ZMod d} {v w : Lab d ι} {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0)
    (h : c₁ • symWeyl t v = c₂ • symWeyl t w) : v = w ∧ c₁ = c₂ := by
  have h1 : weyl v = (c₁⁻¹ * c₂ * chi (t * (w.1 ⬝ᵥ w.2) - t * (v.1 ⬝ᵥ v.2))) • weyl w := by
    have hmul := congrArg (fun M => (c₁⁻¹ * chi (-(t * (v.1 ⬝ᵥ v.2)))) • M) h
    simp only [symWeyl, smul_smul] at hmul
    have hlhs : c₁⁻¹ * chi (-(t * (v.1 ⬝ᵥ v.2))) * (c₁ * chi (t * (v.1 ⬝ᵥ v.2))) = 1 := by
      calc _ = (c₁⁻¹ * c₁) * (chi (-(t * (v.1 ⬝ᵥ v.2))) * chi (t * (v.1 ⬝ᵥ v.2))) := by ring
        _ = 1 * 1 := by rw [inv_mul_cancel₀ hc₁, ← chi_add, neg_add_cancel, chi_zero]
        _ = 1 := one_mul 1
    rw [hlhs, one_smul] at hmul
    rw [hmul]
    refine congrArg (· • weyl w) ?_
    calc c₁⁻¹ * chi (-(t * (v.1 ⬝ᵥ v.2))) * (c₂ * chi (t * (w.1 ⬝ᵥ w.2)))
        = c₁⁻¹ * c₂ * (chi (-(t * (v.1 ⬝ᵥ v.2))) * chi (t * (w.1 ⬝ᵥ w.2))) := by ring
      _ = c₁⁻¹ * c₂ * chi (t * (w.1 ⬝ᵥ w.2) - t * (v.1 ⬝ᵥ v.2)) := by
            rw [← chi_add]; congr 2; ring
  have hvw : v = w := eq_of_weyl_eq_smul h1
  refine ⟨hvw, ?_⟩
  subst hvw
  have hent := congrFun (congrFun h v.1) 0
  simp only [Matrix.smul_apply, symWeyl, weyl_apply, zero_add, dotProduct_zero, chi_zero,
    ↓reduceIte, smul_eq_mul, mul_one] at hent
  exact mul_right_cancel₀ (chi_ne_zero _) hent

/-- **Clifford covariance of the parity operator** (Gross 2006): for odd `d` and every Clifford
unitary `U`, `U A_0 U† = A_{u₀}` for some phase-space point `u₀`. -/
private theorem parity_conj_clifford {t : ZMod d} (ht : 2 * t = 1) {U : Op d ι}
    (hU : IsClifford U) : ∃ u₀ : Lab d ι, U * parity * Uᴴ = phasePoint u₀ := by
  let f : Lab d ι → Lab d ι := hU.labelMap
  have hfBij : Function.Bijective f :=
    ⟨hU.labelMap_injective, Finite.surjective_of_injective hU.labelMap_injective⟩
  let fEquiv : Lab d ι ≃ Lab d ι := Equiv.ofBijective f hfBij
  let cMap : Lab d ι → ℂ := fun v => (hU.conj_weyl v).choose_spec.choose
  have hcNorm : ∀ v, star (cMap v) * cMap v = 1 := fun v =>
    (hU.conj_weyl v).choose_spec.choose_spec.1
  have hcEq : ∀ v, U * weyl v * Uᴴ = cMap v • weyl (f v) := fun v =>
    (hU.conj_weyl v).choose_spec.choose_spec.2
  let μ : Lab d ι → ℂ := fun v =>
    cMap v * chi (t * (v.1 ⬝ᵥ v.2) - t * ((f v).1 ⬝ᵥ (f v).2))
  have hμ_ne : ∀ v, μ v ≠ 0 := fun v => by
    have hc0 : cMap v ≠ 0 := fun h0 => by
      have := hcNorm v; rw [h0, mul_zero] at this; exact zero_ne_one this
    exact mul_ne_zero hc0 (chi_ne_zero _)
  have hU_sym : ∀ v, U * symWeyl t v * Uᴴ = μ v • symWeyl t (f v) := fun v => by
    simp only [symWeyl, μ, Matrix.mul_smul, Matrix.smul_mul, hcEq v, smul_smul]
    congr 1
    rw [mul_assoc (cMap v), ← chi_add, mul_comm (cMap v)]
    congr 2
    ring
  have hprod : ∀ v w : Lab d ι,
      f (v + w) = f v + f w ∧
        chi (t * (v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2)) * μ (v + w) =
          μ v * μ w * chi (t * ((f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2)) := by
    intro v w
    have h1 : U * (symWeyl t v * symWeyl t w) * Uᴴ =
        (chi (t * (v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2)) * μ (v + w)) • symWeyl t (f (v + w)) := by
      rw [symWeyl_mul ht, Matrix.mul_smul, Matrix.smul_mul, hU_sym, smul_smul]
    have h2 : U * (symWeyl t v * symWeyl t w) * Uᴴ =
        (μ v * μ w * chi (t * ((f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2))) •
          symWeyl t (f v + f w) := by
      have hsplit : U * (symWeyl t v * symWeyl t w) * Uᴴ =
          (U * symWeyl t v * Uᴴ) * (U * symWeyl t w * Uᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul]
      rw [hsplit, hU_sym v, hU_sym w, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        symWeyl_mul ht, smul_smul]
    exact eq_of_symWeyl_eq_smul (mul_ne_zero (chi_ne_zero _) (hμ_ne _)) (h1.symm.trans h2)
  have hf_add : ∀ v w, f (v + w) = f v + f w := fun v w => (hprod v w).1
  have hsymp : ∀ v w : Lab d ι,
      (f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2 = v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2 := by
    intro v w
    have hvw := (hprod v w).2
    have hwv := (hprod w v).2
    rw [add_comm w v] at hwv
    have hneg1 : w.2 ⬝ᵥ v.1 - w.1 ⬝ᵥ v.2 = -(v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2) := by
      rw [dotProduct_comm w.2 v.1, dotProduct_comm w.1 v.2]; ring
    have hneg2 : (f w).2 ⬝ᵥ (f v).1 - (f w).1 ⬝ᵥ (f v).2 =
        -((f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2) := by
      rw [dotProduct_comm (f w).2 (f v).1, dotProduct_comm (f w).1 (f v).2]; ring
    rw [hneg1, hneg2] at hwv
    have hmul : chi (t * (v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2)) * μ (v + w) *
          (μ w * μ v * chi (t * -((f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2))) =
        μ v * μ w * chi (t * ((f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2)) *
          (chi (t * -(v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2)) * μ (v + w)) := by
      rw [hvw, ← hwv]
    have hcancel : μ (v + w) * (μ v * μ w) ≠ 0 :=
      mul_ne_zero (hμ_ne _) (mul_ne_zero (hμ_ne _) (hμ_ne _))
    have hchi_eq : chi (t * (v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2)) *
          chi (t * -((f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2)) =
        chi (t * ((f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2)) *
          chi (t * -(v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2)) := by
      apply mul_right_cancel₀ hcancel
      linear_combination hmul
    have hchi_eq2 : chi (2 * t * (v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2)) =
        chi (2 * t * ((f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2)) := by
      have hmul2 := congrArg (fun z =>
          z * chi (t * (v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2)) *
            chi (t * ((f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2))) hchi_eq
      have hL : chi (t * (v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2)) *
            chi (t * -((f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2)) *
            chi (t * (v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2)) *
            chi (t * ((f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2)) =
          chi (2 * t * (v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2)) := by
        rw [← chi_add, ← chi_add, ← chi_add]; congr 1; ring
      have hR : chi (t * ((f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2)) *
            chi (t * -(v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2)) *
            chi (t * (v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2)) *
            chi (t * ((f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2)) =
          chi (2 * t * ((f v).2 ⬝ᵥ (f w).1 - (f v).1 ⬝ᵥ (f w).2)) := by
        rw [← chi_add, ← chi_add, ← chi_add]; congr 1; ring
      rw [hL, hR] at hmul2
      exact hmul2
    rw [ht, one_mul, one_mul] at hchi_eq2
    exact (ZMod.injective_stdAddChar hchi_eq2).symm
  have hμ_add : ∀ v w : Lab d ι, μ (v + w) = μ v * μ w := fun v w => by
    have h := (hprod v w).2
    rw [hsymp v w, mul_comm (μ v * μ w)] at h
    exact mul_left_cancel₀ (chi_ne_zero _) h
  have hμ_pow : ∀ v : Lab d ι, μ v ^ d = 1 := fun v => by
    have hpow : ∀ n : ℕ, U * symWeyl t v ^ n * Uᴴ = μ v ^ n • symWeyl t (f v) ^ n := by
      intro n
      induction n with
      | zero => simp [hU.mul_conjTranspose_self]
      | succ n ih =>
        rw [pow_succ, pow_succ, pow_succ]
        have hsplit : U * (symWeyl t v ^ n * symWeyl t v) * Uᴴ =
            (U * symWeyl t v ^ n * Uᴴ) * (U * symWeyl t v * Uᴴ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul]
        rw [hsplit, ih, hU_sym v, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hd1 := hpow d
    rw [symWeyl_pow_card ht, symWeyl_pow_card ht, Matrix.mul_one, hU.mul_conjTranspose_self] at hd1
    have h00 := congrFun (congrFun hd1 0) 0
    simpa using h00.symm
  let ν : Lab d ι → ℂ := fun w => μ (fEquiv.symm w)
  have hfSymm_add : ∀ w₁ w₂ : Lab d ι, fEquiv.symm (w₁ + w₂) = fEquiv.symm w₁ + fEquiv.symm w₂ := by
    intro w₁ w₂
    apply fEquiv.injective
    change f (fEquiv.symm (w₁ + w₂)) = f (fEquiv.symm w₁ + fEquiv.symm w₂)
    rw [hf_add]
    exact (fEquiv.apply_symm_apply (w₁ + w₂)).trans
      (congrArg₂ (· + ·) (fEquiv.apply_symm_apply w₁).symm (fEquiv.apply_symm_apply w₂).symm)
  have hν_add : ∀ w₁ w₂ : Lab d ι, ν (w₁ + w₂) = ν w₁ * ν w₂ := fun w₁ w₂ => by
    simp only [ν, hfSymm_add, hμ_add]
  have hν_zero : ν 0 = 1 := by
    have h := hν_add 0 0
    rw [add_zero] at h
    exact mul_left_cancel₀ (hμ_ne _) (by simpa using h.symm)
  have hν_sum : ∀ (s : Finset ι) (g : ι → Lab d ι),
      ν (∑ a ∈ s, g a) = ∏ a ∈ s, ν (g a) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [hν_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hν_add, ih]
  have hν_nsmul : ∀ (n : ℕ) (w : Lab d ι), ν (n • w) = ν w ^ n := by
    intro n w
    induction n with
    | zero => simp [hν_zero]
    | succ n ih => rw [add_smul, one_smul, hν_add, ih, pow_succ]
  have hX : ∀ i : ι, ∃ b : ZMod d, ν (Pi.single i 1, 0) = chi b := fun i =>
    exists_chi_of_pow_eq_one (hμ_pow _)
  have hZ : ∀ i : ι, ∃ a : ZMod d, ν (0, Pi.single i 1) = chi (-a) := fun i => by
    obtain ⟨a, ha⟩ := exists_chi_of_pow_eq_one (hμ_pow (fEquiv.symm (0, Pi.single i 1)))
    exact ⟨-a, by simpa using ha⟩
  let b₀ : ι → ZMod d := fun i => (hX i).choose
  let a₀ : ι → ZMod d := fun i => (hZ i).choose
  have hb₀ : ∀ i, ν (Pi.single i 1, 0) = chi (b₀ i) := fun i => (hX i).choose_spec
  have ha₀ : ∀ i, ν (0, Pi.single i 1) = chi (-a₀ i) := fun i => (hZ i).choose_spec
  have hν_eq : ∀ w : Lab d ι, ν w = chi (b₀ ⬝ᵥ w.1 - w.2 ⬝ᵥ a₀) := by
    intro w
    have hw_decomp : w = (∑ i : ι, (w.1 i).val • (Pi.single i (1 : ZMod d), (0 : ι → ZMod d))) +
        (∑ i : ι, (w.2 i).val • ((0 : ι → ZMod d), Pi.single i (1 : ZMod d))) := by
      ext i
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_zero, Finset.sum_const_zero]
        rw [Finset.sum_eq_single i]
        · simp [nsmul_eq_mul]
        · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
        · simp
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_zero, Finset.sum_const_zero]
        rw [Finset.sum_eq_single i]
        · simp [nsmul_eq_mul]
        · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
        · simp
    conv_lhs => rw [hw_decomp]
    rw [hν_add, hν_sum Finset.univ, hν_sum Finset.univ]
    simp_rw [hν_nsmul, hb₀, ha₀]
    have hpow_chi : ∀ (n : ℕ) (z : ZMod d), chi z ^ n = chi ((n : ZMod d) * z) := by
      intro n z
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, ← chi_add]; congr 1; push_cast; ring
    simp_rw [hpow_chi, ZMod.natCast_zmod_val]
    rw [← chi_sum, ← chi_sum, ← chi_add]
    congr 1
    simp only [dotProduct, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    · refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨(a₀, b₀), ?_⟩
  rw [parity_eq_sum_symWeyl ht, phasePoint_eq_sum_symWeyl ht, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  simp_rw [hU_sym]
  refine Fintype.sum_equiv fEquiv _ _ fun v => ?_
  change μ v • symWeyl t (f v) = chi (b₀ ⬝ᵥ (f v).1 - (f v).2 ⬝ᵥ a₀) • symWeyl t (f v)
  have hμ_eq : μ v = ν (f v) := by
    change μ v = μ (fEquiv.symm (fEquiv v))
    rw [Equiv.symm_apply_apply]
  rw [hμ_eq, hν_eq]

/-- **Clifford covariance of Gross's phase-point operators** (Gross, J. Math. Phys. 47, 122107
(2006), Section III): for every odd dimension `d` (prime or composite), every finite register `ι`,
every Clifford unitary `U`, and every phase-space point `u`, `U A_u U† = A_w` for some `w`. -/
theorem phasePoint_conj_clifford (hodd : Odd d) {U : Op d ι} (hU : IsClifford U)
    (u : Lab d ι) : ∃ w : Lab d ι, U * phasePoint u * Uᴴ = phasePoint w := by
  obtain ⟨t, ht⟩ := (isUnit_two_of_odd hodd).exists_right_inv
  obtain ⟨w, hw⟩ := parity_conj_clifford ht (hU.mul (isClifford_weyl u))
  refine ⟨w, ?_⟩
  simpa only [phasePoint, conjTranspose_mul, Matrix.mul_assoc] using hw

/-- **Clifford covariance of the discrete Wigner function** (Gross 2006): for every odd `d`,
every Clifford unitary `U`, every operator `ρ`, and every phase-space point `u`, there exists `w`
such that `W_{U ρ U†}(u) = W_ρ(w)`. -/
theorem wigner_conj_clifford (hodd : Odd d) {U : Op d ι} (hU : IsClifford U) (ρ : Op d ι)
    (u : Lab d ι) : ∃ w : Lab d ι, wigner (U * ρ * Uᴴ) u = wigner ρ w := by
  obtain ⟨w, hw⟩ := phasePoint_conj_clifford hodd hU.conjTranspose u
  rw [conjTranspose_conjTranspose] at hw
  refine ⟨w, ?_⟩
  have htr : (phasePoint u * (U * ρ * Uᴴ)).trace = ((Uᴴ * phasePoint u * U) * ρ).trace := by
    rw [← Matrix.mul_assoc (phasePoint u), Matrix.trace_mul_comm _ Uᴴ, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [wigner, wigner, htr, hw]

/-- The discrete Wigner function of `|0…0⟩⟨0…0|` is nonnegative at every phase-space point in
odd dimension `d`. -/
theorem wigner_zeroState_nonneg (hodd : Odd d) (u : Lab d ι) :
    0 ≤ wigner (zeroState d ι) u := by
  obtain ⟨t, ht⟩ := (isUnit_two_of_odd hodd).exists_right_inv
  rw [wigner]
  have htr : (phasePoint u * zeroState d ι).trace = if u.1 = 0 then (1 : ℂ) else 0 := by
    rw [Matrix.trace, Finset.sum_eq_single (0 : ι → ZMod d)]
    · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single (0 : ι → ZMod d)]
      · rw [zeroState, Matrix.single_apply, ite_eq_left ⟨rfl, rfl⟩, mul_one, phasePoint,
          weyl_conj_apply, sub_self, dotProduct_zero, chi_zero, one_mul, parity, Matrix.of_apply]
        have hiff : (0 : ι → ZMod d) - u.1 = -(0 - u.1) ↔ u.1 = 0 := by
          constructor
          · intro h
            have h2 : (2 : ZMod d) • u.1 = 0 := by
              funext i
              have hi := congrFun h i
              change (0 : ZMod d) - u.1 i = -(0 - u.1 i) at hi
              change 2 * u.1 i = 0
              linear_combination -hi
            have ht2 := congrArg (t • ·) h2
            rw [smul_smul, mul_comm t 2, ht, one_smul, smul_zero] at ht2
            exact ht2
          · intro h; simp [h]
        simp only [hiff]
      · intro s _ hs; simp [zeroState, hs.symm]
      · simp
    · intro x _ hx
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun s _ => by simp [zeroState, hx.symm]
    · simp
  rw [htr, div_eq_mul_inv]
  have hd : (0 : ℂ) ≤ ((d : ℂ) ^ Fintype.card ι)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      Complex.zero_le_real]
    positivity
  split_ifs
  · simp [hd]
  · simp

/-- **Gross's discrete Hudson theorem for stabilizer states** (Gross, J. Math. Phys. 47, 122107
(2006); Veitch–Ferrie–Gross–Emerson, New J. Phys. 14, 113011 (2012), arXiv:1201.1256,
Theorem 1): for **every odd `d`** (prime or composite), **every** finite register `ι`, **every**
stabilizer state `ρ ∈ stabSet d ι`, and **every** phase-space point `u : Lab d ι`, the discrete
Wigner function is real and nonnegative (`0 ≤ wigner ρ u`). -/
theorem wigner_nonneg_of_mem_stabSet (hodd : Odd d) {ρ : Op d ι} (hρ : ρ ∈ stabSet d ι)
    (u : Lab d ι) : 0 ≤ wigner ρ u := by
  have hconv : Convex ℝ {X : Op d ι | 0 ≤ (wigner X u).re ∧ (wigner X u).im = 0} := by
    intro X hX Y hY a b ha hb _
    change 0 ≤ (wigner (a • X + b • Y) u).re ∧ (wigner (a • X + b • Y) u).im = 0
    have hlin : wigner (a • X + b • Y) u = (a : ℂ) * wigner X u + (b : ℂ) * wigner Y u := by
      have h0 : ∀ M : Op d ι, wigner M u = (∑ s, ∑ t, phasePoint u s t * M t s) /
          (d : ℂ) ^ Fintype.card ι := fun _ => rfl
      have hsc : ∀ (c : ℝ) (M : Op d ι),
          (∑ s, ∑ t, phasePoint u s t * ((c : ℂ) * M t s)) / (d : ℂ) ^ Fintype.card ι =
            (c : ℂ) * ((∑ s, ∑ t, phasePoint u s t * M t s) / (d : ℂ) ^ Fintype.card ι) := by
        intro c M
        have hsum : ∑ s, ∑ t, phasePoint u s t * ((c : ℂ) * M t s) =
            (c : ℂ) * ∑ s, ∑ t, phasePoint u s t * M t s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [hsum, mul_div_assoc]
      rw [h0, h0, h0]
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, mul_add,
        Finset.sum_add_distrib, add_div]
      rw [hsc a X, hsc b Y]
    rw [hlin, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul, hX.2, hY.2]
    exact ⟨add_nonneg (mul_nonneg ha hX.1) (mul_nonneg hb hY.1), by ring⟩
  have h : 0 ≤ (wigner ρ u).re ∧ (wigner ρ u).im = 0 := by
    refine convexHull_min ?_ hconv hρ
    rintro _ ⟨U, hU, rfl⟩
    obtain ⟨w, hw⟩ := wigner_conj_clifford hodd hU (zeroState d ι) u
    change 0 ≤ (wigner (U * zeroState d ι * Uᴴ) u).re ∧
      (wigner (U * zeroState d ι * Uᴴ) u).im = 0
    rw [hw]
    have hle := Complex.le_def.1 (wigner_zeroState_nonneg hodd w)
    exact ⟨hle.1, hle.2.symm⟩
  exact Complex.le_def.2 ⟨h.1, h.2.symm⟩

end DiscreteHudson

/-! ### Universal qutrit Wigner-positivity barrier (`B_n^{(3)} ⊆ W_+^{(3, n)}`) -/

section QutritWignerBarrier

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Wigner function under Weyl conjugation**: evaluating `W_ρ` at `u` is the same as
evaluating `W_{W_u† ρ W_u}` at the origin `0`. -/
theorem wigner_conj_weyl (ρ : Op d ι) (u : Lab d ι) :
    wigner ρ u = wigner ((weyl u)ᴴ * ρ * weyl u) 0 := by
  rw [wigner, wigner, phasePoint, phasePoint, weyl_zero, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one]
  congr 1
  rw [Matrix.mul_assoc (weyl u * parity), Matrix.trace_mul_comm (weyl u * parity),
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ parity]
  simp only [Matrix.mul_assoc]

/-- The qutrit coordinate bijection `(x, a) ↦ (-x - a, x - a)` on `(ι → ZMod 3)²`, whose inverse is
`(s, t) ↦ (s - t, s + t)` because `-2 = 1` in `ZMod 3`. -/
private def qutritWignerEquiv (ι : Type*) :
    ((ι → ZMod 3) × (ι → ZMod 3)) ≃ ((ι → ZMod 3) × (ι → ZMod 3)) where
  toFun p := (-p.1 - p.2, p.1 - p.2)
  invFun q := (q.1 - q.2, q.1 + q.2)
  left_inv p := by
    ext i
    · change (-p.1 i - p.2 i) - (p.1 i - p.2 i) = p.1 i
      have h : (-2 : ZMod 3) = 1 := by decide
      linear_combination (p.1 i) * h
    · change (-p.1 i - p.2 i) + (p.1 i - p.2 i) = p.2 i
      have h : (-2 : ZMod 3) = 1 := by decide
      linear_combination (p.2 i) * h
  right_inv q := by
    ext i
    · change -(q.1 i - q.2 i) - (q.1 i + q.2 i) = q.1 i
      have h : (-2 : ZMod 3) = 1 := by decide
      linear_combination (q.1 i) * h
    · change (q.1 i - q.2 i) - (q.1 i + q.2 i) = q.2 i
      have h : (-2 : ZMod 3) = 1 := by decide
      linear_combination (q.2 i) * h

/-- **Exact `d = 3` anti-diagonal Choi identity**: on any finite register of qutrits, the
unnormalized Wigner value at `0` of a Weyl-channel output `E_p(ω)` contracts `ω` against the
anti-diagonal block of `Choi(T ∘ E_p)`. -/
theorem wigner_zero_eq_sum_choi_three (p : Lab 3 ι → ℝ) (ω : Op 3 ι) :
    ∑ x : ι → ZMod 3, weylChannel p ω (-x) x =
      ∑ s : ι → ZMod 3, ∑ t : ι → ZMod 3,
        ω s t * ∑ b : ι → ZMod 3, (p (s + t, b) : ℂ) * chi (b ⬝ᵥ (s - t)) := by
  have hent : ∀ x : ι → ZMod 3,
      weylChannel p ω (-x) x =
        ∑ a : ι → ZMod 3, ∑ b : ι → ZMod 3,
          (p (a, b) : ℂ) * chi (b ⬝ᵥ (-x - x)) * ω (-x - a) (x - a) := by
    intro x
    simp only [weylChannel, Matrix.sum_apply, Matrix.smul_apply, weyl_conj_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hent]
  rw [← Fintype.sum_prod_type (f := fun xa : (ι → ZMod 3) × (ι → ZMod 3) =>
        ∑ b : ι → ZMod 3, (p (xa.2, b) : ℂ) * chi (b ⬝ᵥ (-xa.1 - xa.1)) *
          ω (-xa.1 - xa.2) (xa.1 - xa.2)),
      ← Fintype.sum_prod_type (f := fun st : (ι → ZMod 3) × (ι → ZMod 3) =>
        ω st.1 st.2 * ∑ b : ι → ZMod 3, (p (st.1 + st.2, b) : ℂ) * chi (b ⬝ᵥ (st.1 - st.2)))]
  refine Fintype.sum_equiv (qutritWignerEquiv ι) _ _ fun xa => ?_
  rcases xa with ⟨x, a⟩
  simp only [qutritWignerEquiv, Equiv.coe_fn_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : (-x - a) + (x - a) = a := by
    funext i
    have h : (-2 : ZMod 3) = 1 := by decide
    change (-x i - a i) + (x i - a i) = a i
    linear_combination (a i) * h
  have h2 : (-x - a) - (x - a) = -x - x := by
    funext i; change (-x i - a i) - (x i - a i) = -x i - x i; ring
  rw [h1, h2]
  ring

/-- In `d = 3`, evaluating `E_p(|-t⟩⟨-s|)` at `(s, t)` reproduces the exact Fourier coefficient
appearing in `wigner_zero_eq_sum_choi_three`. -/
private theorem weylChannel_single_neg_three (p : Lab 3 ι → ℝ) (s t : ι → ZMod 3) :
    weylChannel p (Matrix.single (-t) (-s) (1 : ℂ)) s t =
      ∑ b : ι → ZMod 3, (p (s + t, b) : ℂ) * chi (b ⬝ᵥ (s - t)) := by
  simp only [weylChannel, Matrix.sum_apply, Matrix.smul_apply, weyl_conj_apply, smul_eq_mul,
    Matrix.single_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (s + t)]
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hs : -t = s - (s + t) := by abel
    have ht : -s = t - (s + t) := by abel
    rw [ite_eq_left ⟨hs, ht⟩, mul_one]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : -t ≠ s - a := fun h => ha (by
      funext i
      have hi := congrFun h i
      change -t i = s i - a i at hi
      change a i = s i + t i
      linear_combination hi)
    simp [hne]
  · simp

/-- **Every PPT Weyl channel output on qutrits has nonnegative Wigner function at the origin**,
for any finite register `ι` and any positive semidefinite input `ω`. -/
theorem wigner_zero_nonneg_of_pptWeyl_three {p : Lab 3 ι → ℝ} (hp : IsPPTWeyl p)
    {ω : Op 3 ι} (hω : ω.PosSemidef) : 0 ≤ wigner (weylChannel p ω) 0 := by
  obtain ⟨r, K, hK⟩ := hp.ppt
  obtain ⟨m, u, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hω
  have hchoi : ∀ s t : ι → ZMod 3,
      ∑ b : ι → ZMod 3, (p (s + t, b) : ℂ) * chi (b ⬝ᵥ (s - t)) =
        ∑ k : Fin r, K k t (-t) * star (K k s (-s)) := by
    intro s t
    rw [← weylChannel_single_neg_three]
    have h := congrFun (congrFun (hK (Matrix.single (-t) (-s) (1 : ℂ))) t) s
    dsimp only at h
    rw [transpose_apply] at h
    rw [h, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single (-s)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (-t)]
      · simp [conjTranspose_apply]
      · intro a _ ha; simp [Ne.symm ha]
      · simp
    · intro b _ hb
      have h0 : (K k * Matrix.single (-t) (-s) (1 : ℂ)) t b = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hb]
      rw [h0, zero_mul]
    · simp
  have hnum : ∑ x : ι → ZMod 3,
        weylChannel p (∑ j : Fin m, vecMulVec (u j) (star (u j))) (-x) x =
      ∑ j : Fin m, ∑ k : Fin r,
        (∑ s : ι → ZMod 3, u j s * star (K k s (-s))) *
          star (∑ t : ι → ZMod 3, u j t * star (K k t (-t))) := by
    rw [wigner_zero_eq_sum_choi_three]
    have hlhs : ∑ s : ι → ZMod 3, ∑ t : ι → ZMod 3,
          (∑ j : Fin m, vecMulVec (u j) (star (u j))) s t *
            ∑ b : ι → ZMod 3, (p (s + t, b) : ℂ) * chi (b ⬝ᵥ (s - t)) =
        ∑ s : ι → ZMod 3, ∑ t : ι → ZMod 3, ∑ j : Fin m, ∑ k : Fin r,
          u j s * star (u j t) * (K k t (-t) * star (K k s (-s))) := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [hchoi s t, Matrix.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
    rw [hlhs]
    calc ∑ s, ∑ t, ∑ j : Fin m, ∑ k : Fin r,
            u j s * star (u j t) * (K k t (-t) * star (K k s (-s)))
        = ∑ s, ∑ j : Fin m, ∑ t, ∑ k : Fin r,
            u j s * star (u j t) * (K k t (-t) * star (K k s (-s))) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ s, ∑ j : Fin m, ∑ k : Fin r, ∑ t,
            u j s * star (u j t) * (K k t (-t) * star (K k s (-s))) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : Fin m, ∑ s, ∑ k : Fin r, ∑ t,
            u j s * star (u j t) * (K k t (-t) * star (K k s (-s))) :=
          Finset.sum_comm
      _ = ∑ j : Fin m, ∑ k : Fin r, ∑ s, ∑ t,
            u j s * star (u j t) * (K k t (-t) * star (K k s (-s))) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : Fin m, ∑ k : Fin r,
            (∑ s : ι → ZMod 3, u j s * star (K k s (-s))) *
              star (∑ t : ι → ZMod 3, u j t * star (K k t (-t))) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [star_mul', star_star]
          ring
  have hnum_nonneg : 0 ≤ ∑ x : ι → ZMod 3,
      weylChannel p (∑ j : Fin m, vecMulVec (u j) (star (u j))) (-x) x := by
    rw [hnum]
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.zero_le_real]
    positivity
  rw [wigner_zero, div_eq_mul_inv]
  have hd : (0 : ℂ) ≤ (((3 : ℕ) : ℂ) ^ Fintype.card ι)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      Complex.zero_le_real]
    positivity
  exact mul_nonneg hnum_nonneg hd

/-- **Universal qutrit Wigner-positivity barrier (`B_n^{(3)} ⊆ W_+^{(3, n)}`)**: for **every**
finite register `ι`, every `ρ ∈ boundSet 3 ι`, and every phase-space point `u : Lab 3 ι`, the
discrete Wigner function `wigner ρ u` is real and nonnegative (`0 ≤ wigner ρ u`).

In particular, Luo's PPT-Weyl-channel framework (`boundSet 3 ι`) can never produce a
Wigner-negative state on any number of qutrits. -/
theorem wigner_nonneg_of_mem_boundSet_three {ρ : Op 3 ι} (hρ : ρ ∈ boundSet 3 ι)
    (u : Lab 3 ι) : 0 ≤ wigner ρ u := by
  have hconv : Convex ℝ {X : Op 3 ι | 0 ≤ (wigner X 0).re ∧ (wigner X 0).im = 0} := by
    intro X hX Y hY a b ha hb _
    change 0 ≤ (wigner (a • X + b • Y) 0).re ∧ (wigner (a • X + b • Y) 0).im = 0
    have hlin : wigner (a • X + b • Y) 0 = (a : ℂ) * wigner X 0 + (b : ℂ) * wigner Y 0 := by
      rw [wigner_zero, wigner_zero, wigner_zero]
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Finset.sum_add_distrib,
        ← Finset.mul_sum, add_div, mul_div_assoc]
    rw [hlin, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul, hX.2, hY.2]
    exact ⟨add_nonneg (mul_nonneg ha hX.1) (mul_nonneg hb hY.1), by ring⟩
  have h0 : ∀ X ∈ boundSet 3 ι, 0 ≤ (wigner X 0).re ∧ (wigner X 0).im = 0 := by
    refine convexHull_min ?_ hconv
    rintro _ ⟨p, ω, hp, hω, rfl⟩
    have hle := Complex.le_def.1 (wigner_zero_nonneg_of_pptWeyl_three hp hω.1)
    exact ⟨hle.1, hle.2.symm⟩
  rw [wigner_conj_weyl]
  have hρu : (weyl u)ᴴ * ρ * weyl u ∈ boundSet 3 ι := by
    have h1 := conj_mem_boundSet (isClifford_weyl u).conjTranspose hρ
    rwa [conjTranspose_conjTranspose] at h1
  have h := h0 _ hρu
  exact Complex.le_def.2 ⟨h.1, h.2.symm⟩

theorem wigner_re_nonneg_of_mem_boundSet_three {ρ : Op 3 ι} (hρ : ρ ∈ boundSet 3 ι)
    (u : Lab 3 ι) : 0 ≤ (wigner ρ u).re :=
  (Complex.le_def.1 (wigner_nonneg_of_mem_boundSet_three hρ u)).1

theorem wigner_im_eq_zero_of_mem_boundSet_three {ρ : Op 3 ι} (hρ : ρ ∈ boundSet 3 ι)
    (u : Lab 3 ι) : (wigner ρ u).im = 0 :=
  (Complex.le_def.1 (wigner_nonneg_of_mem_boundSet_three hρ u)).2.symm

/-- **Wigner positivity across arbitrary qutrit stabilizer protocols from `B`**: every operator
reachable by stabilizer operations from copies of any `ρ₀ ∈ boundSet 3 ι₀` has nonnegative
discrete Wigner function at every phase-space point. -/
theorem wigner_nonneg_of_reach_three {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]
    {ρ₀ : Op 3 ι₀} (h₀ : ρ₀ ∈ boundSet 3 ι₀) {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : Op 3 κ} (hX : Reach ρ₀ κ X) (u : Lab 3 κ) : 0 ≤ wigner X u := by
  obtain ⟨c, hc, ρ, hρ, rfl⟩ := hX.isInCone h₀
  have hlin : wigner ((c : ℂ) • ρ) u = (c : ℂ) * wigner ρ u := by
    rw [wigner, wigner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
  rw [hlin]
  exact mul_nonneg (Complex.zero_le_real.2 hc) (wigner_nonneg_of_mem_boundSet_three hρ u)

end QutritWignerBarrier

/-! ### Sharp odd-dimension dichotomy for Wigner negativity in `B_n` -/

section OddDimensionDichotomy

variable {d : ℕ} [NeZero d] {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- Multiplicativity of the discrete Wigner function at the origin under tensor products. -/
theorem wigner_tensorOp_zero (A : Op d ι) (B : Op d κ) :
    wigner (tensorOp A B) 0 = wigner A 0 * wigner B 0 := by
  rw [wigner_zero, wigner_zero, wigner_zero, Fintype.card_sum, pow_add, sum_config,
    div_mul_div_comm]
  congr 1
  have heq : ∀ (a : ι → ZMod d) (b : κ → ZMod d),
      tensorOp A B (-Sum.elim a b) (Sum.elim a b) = A (-a) a * B (-b) b := fun _ _ => rfl
  simp_rw [heq]
  rw [Fintype.sum_mul_sum]

/-- The discrete Wigner function of `|0…0⟩⟨0…0|` at the origin is `1 / d^|ι|`. -/
theorem wigner_zeroState_zero :
    wigner (zeroState d ι) 0 = 1 / (d : ℂ) ^ Fintype.card ι := by
  rw [wigner_zero]
  congr 1
  rw [Finset.sum_eq_single (0 : ι → ZMod d)]
  · simp [zeroState]
  · intro s _ hs; simp [zeroState, hs.symm]
  · simp

/-- Relabelling qudits preserves the discrete Wigner function at the origin. -/
theorem wigner_relabel_zero (e : κ ≃ κ') (ρ : Op d κ) :
    wigner (relabelMat d e * ρ * (relabelMat d e)ᴴ) 0 = wigner ρ 0 := by
  rw [wigner_zero, wigner_zero, Fintype.card_congr e]
  congr 1
  have hcomp : ∀ s : κ' → ZMod d,
      (relabelMat d e * ρ * (relabelMat d e)ᴴ) (-s) s = ρ (-(s ∘ e)) (s ∘ e) := fun s =>
    relabelMat_mul_mul_conjTranspose_apply e ρ (-s) s
  simp_rw [hcomp]
  exact Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (ZMod d))).symm
    (fun s => ρ (-(s ∘ e)) (s ∘ e)) (fun t => ρ (-t) t) fun _ => rfl

/-- **Multi-qudit Wigner-negative bound-magic states for every odd `d ≥ 5` and every nonempty
register `ι`**: tensoring Luo's single-qudit state `σ ∈ B_1` with `|0…0⟩` produces a state in
`boundSet d ι` with `W(0) = -1 / (4 d^|ι|)`. -/
theorem exists_wigner_neg_mem_boundSet_all (hodd : Odd d) (h5 : 5 ≤ d) [Nonempty ι] :
    ∃ σ ∈ boundSet d ι, IsState σ ∧ wigner σ 0 = -1 / (4 * (d : ℂ) ^ Fintype.card ι) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨σ₁, hσ₁B, hσ₁S, hW₁⟩ := exists_wigner_neg_mem_boundSet hodd h5
  let e := (splitEquiv i).symm
  let τ : Op d ({j : ι // j ≠ i} ⊕ Unit) := tensorOp (zeroState d {j : ι // j ≠ i}) σ₁
  let σ : Op d ι := relabelMat d e * τ * (relabelMat d e)ᴴ
  have hτB : τ ∈ boundSet d ({j : ι // j ≠ i} ⊕ Unit) :=
    tensorOp_mem_boundSet (subset_boundSet zeroState_mem_pptOutputs) hσ₁B
  have hτS : IsState τ := isState_zeroState.tensorOp hσ₁S
  refine ⟨σ, relabel_mem_boundSet e hτB, hτS.conj (conjTranspose_relabelMat_mul e), ?_⟩
  rw [wigner_relabel_zero, wigner_tensorOp_zero, wigner_zeroState_zero, hW₁]
  have hcard : Fintype.card {j : ι // j ≠ i} + 1 = Fintype.card ι := by
    simpa using Fintype.card_congr e
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [← hcard, pow_succ]
  field_simp

/-- **Sharp odd-dimension dichotomy for Wigner negativity in `B_n`**: for every odd `d ≥ 3` and
every nonempty finite register `ι`, the set `boundSet d ι` contains a state with a negative
discrete Wigner value (real part `< 0`) if and only if `5 ≤ d`. -/
theorem exists_wigner_neg_mem_boundSet_iff (hodd : Odd d) (h3 : 3 ≤ d) [Nonempty ι] :
    (∃ ρ ∈ boundSet d ι, ∃ u : Lab d ι, (wigner ρ u).re < 0) ↔ 5 ≤ d := by
  constructor
  · rintro ⟨ρ, hρ, u, hneg⟩
    by_contra hlt
    have hd3 : d = 3 := by
      obtain ⟨k, rfl⟩ := hodd
      omega
    subst hd3
    exact absurd hneg (not_lt.2 (wigner_re_nonneg_of_mem_boundSet_three hρ u))
  · intro h5
    obtain ⟨σ, hσB, -, hW⟩ := exists_wigner_neg_mem_boundSet_all (ι := ι) hodd h5
    refine ⟨σ, hσB, 0, ?_⟩
    rw [hW]
    have hd : (0 : ℝ) < 4 * (d : ℝ) ^ Fintype.card ι := by
      have : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
      positivity
    have hre : (-1 / (4 * (d : ℂ) ^ Fintype.card ι)).re =
        -(1 / (4 * (d : ℝ) ^ Fintype.card ι)) := by
      rw [neg_div, Complex.neg_re]
      congr 1
      have hcast : (1 : ℂ) / (4 * (d : ℂ) ^ Fintype.card ι) =
          ((1 / (4 * (d : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hre]
    exact neg_lt_zero.2 (one_div_pos.2 hd)

/-- Order-theoretic formulation of the sharp odd-dimension dichotomy: for odd `d ≥ 3` and nonempty
`ι`, `boundSet d ι` fails to lie in the Wigner-positive set `W_+` if and only if `5 ≤ d`. -/
theorem exists_not_wigner_nonneg_mem_boundSet_iff (hodd : Odd d) (h3 : 3 ≤ d) [Nonempty ι] :
    (∃ ρ ∈ boundSet d ι, ∃ u : Lab d ι, ¬ 0 ≤ wigner ρ u) ↔ 5 ≤ d := by
  constructor
  · rintro ⟨ρ, hρ, u, hnot⟩
    by_contra hlt
    have hd3 : d = 3 := by
      obtain ⟨k, rfl⟩ := hodd
      omega
    subst hd3
    exact hnot (wigner_nonneg_of_mem_boundSet_three hρ u)
  · intro h5
    obtain ⟨ρ, hρ, u, hneg⟩ := (exists_wigner_neg_mem_boundSet_iff (ι := ι) hodd h3).2 h5
    exact ⟨ρ, hρ, u, fun hle => not_lt.2 (Complex.le_def.1 hle).1 hneg⟩

end OddDimensionDichotomy

/-! ### Weyl expansion and partial-trace stability of `STAB` onto one qudit -/

section PartialTraceStab

variable {d : ℕ} [NeZero d] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
/-- Adjoint of a Weyl operator: `W_{(a, b)}† = χ(a · b) W_{(-a, -b)}`. -/
theorem conjTranspose_weyl (v : Lab d ι) :
    (weyl v)ᴴ = chi (v.1 ⬝ᵥ v.2) • weyl (-v.1, -v.2) := by
  ext s t
  simp only [conjTranspose_apply, Matrix.smul_apply, weyl_apply, smul_eq_mul]
  by_cases h : t = s + v.1
  · have h' : s = t + -v.1 := by rw [h]; abel
    rw [ite_eq_left h, ite_eq_left h', star_chi, ← chi_add, h]
    congr 1
    simp only [neg_dotProduct, dotProduct_add, dotProduct_comm v.1 v.2]
    ring
  · have h' : s ≠ t + -v.1 := fun h' => h (by rw [h']; abel)
    rw [ite_eq_right h, ite_eq_right h', star_zero, mul_zero]

/-- **Weyl operator expansion**: every operator on `ι` qudits is reconstructed from its Weyl
expectation values `Tr(W_v† M)`. -/
theorem weyl_expansion (M : Op d ι) :
    M = (((d : ℂ) ^ Fintype.card ι)⁻¹) • ∑ v : Lab d ι, ((weyl v)ᴴ * M).trace • weyl v := by
  have hd : (d : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  ext t s
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have htr : ∀ v : Lab d ι,
      ((weyl v)ᴴ * M).trace = ∑ x : ι → ZMod d, chi (-(v.2 ⬝ᵥ x)) * M (x + v.1) x := by
    intro v
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single (x + v.1)]
    · simp [conjTranspose_apply, weyl_apply, star_chi]
    · intro y _ hy; simp [conjTranspose_apply, weyl_apply, hy]
    · simp
  simp_rw [htr, weyl_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (t - s)]
  · have hts : t = s + (t - s) := by abel
    have hite : ∀ b : ι → ZMod d,
        (∑ x : ι → ZMod d, chi (-(b ⬝ᵥ x)) * M (x + (t - s)) x) *
          (if t = s + (t - s) then chi (b ⬝ᵥ s) else 0) =
        ∑ x : ι → ZMod d, M (x + (t - s)) x * chi (b ⬝ᵥ (s - x)) := by
      intro b
      rw [ite_eq_left hts, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm _ (M _ _), mul_assoc, ← chi_add]
      congr 2
      simp only [dotProduct_sub]
      ring
    simp_rw [hite]
    rw [Finset.sum_comm]
    have hinner : ∀ x : ι → ZMod d,
        ∑ b : ι → ZMod d, M (x + (t - s)) x * chi (b ⬝ᵥ (s - x)) =
          M (x + (t - s)) x * if s - x = 0 then (d : ℂ) ^ Fintype.card ι else 0 := fun x => by
      rw [← Finset.mul_sum, sum_chi_dotProduct]
    simp_rw [hinner]
    rw [Finset.sum_eq_single s]
    · rw [sub_self, ite_eq_left rfl, ← hts, ← mul_assoc, mul_comm _ (M t s), mul_assoc,
        inv_mul_cancel₀ hd, mul_one]
    · intro x _ hx
      rw [ite_eq_right (sub_ne_zero.2 hx.symm), mul_zero]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    have : t ≠ s + a := fun h => ha (by rw [h]; abel)
    rw [ite_eq_right this, mul_zero]
  · simp

/-- Trace identity relating the reduced state `partialTrace P` to `W_v ⊗ 1`. -/
private theorem trace_weyl_mul_partialTrace (v : Lab d ι) (P : Op d (ι ⊕ κ)) :
    (weyl v * partialTrace P).trace = (weyl (joinLab v 0) * P).trace := by
  rw [weyl_joinLab, weyl_zero]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, partialTrace, Matrix.of_apply,
    tensorOp_apply, Matrix.one_apply, Finset.mul_sum]
  rw [sum_config]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_config]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [hb'.symm]
  · simp

/-- The maximally mixed state `(1/d) • 1` on one qudit lies in `stabSet d Unit`. -/
private theorem inv_smul_one_mem_stabSet_unit :
    ((d : ℂ)⁻¹) • (1 : Op d Unit) ∈ stabSet d Unit := by
  have h1 : ((d : ℂ)⁻¹) • (1 : Op d Unit) =
      Finset.univ.centerMass (fun _ : ZMod d => ((d : ℝ)⁻¹ : ℝ))
        (fun x : ZMod d => weyl (lab1 x 0) * zeroState d Unit * (weyl (lab1 x 0))ᴴ) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    have hsum1 : ∑ _ : ZMod d, ((d : ℝ)⁻¹ : ℝ) = 1 := by
      simp [ZMod.card, mul_inv_cancel₀ hdR]
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
    ext t s
    rw [eq_k t, eq_k s]
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply, ← Complex.coe_smul,
      weyl_conj_apply, zeroState, Matrix.single_apply, smul_eq_mul, lab1, k_inj, k_sub]
    have hchi0 : ∀ z : Unit → ZMod d, chi ((k (0 : ZMod d)) ⬝ᵥ z) = 1 := fun z => by
      have : (k (0 : ZMod d)) ⬝ᵥ z = 0 := by simp [dotProduct, k]
      rw [this, chi_zero]
    simp_rw [hchi0, one_mul]
    have h0 : ∀ x : ZMod d, (0 : Unit → ZMod d) = k (t () - x) ↔ x = t () := fun x => by
      constructor
      · intro h; exact (sub_eq_zero.1 (congrFun h ()).symm).symm
      · intro h; funext u; cases u; simp [k, h]
    have h0' : ∀ x : ZMod d, (0 : Unit → ZMod d) = k (s () - x) ↔ x = s () := fun x => by
      constructor
      · intro h; exact (sub_eq_zero.1 (congrFun h ()).symm).symm
      · intro h; funext u; cases u; simp [k, h]
    simp only [h0, h0']
    rw [Finset.sum_eq_single (t ())]
    · by_cases hts : t () = s () <;> simp [hts]
    · intro x _ hx; simp [hx]
    · simp
  rw [h1]
  refine (convex_convexHull ℝ (pureStab d Unit)).centerMass_mem
    (fun _ _ => by positivity) ?_ ?_
  · have hdR : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
    simp [ZMod.card, mul_inv_cancel₀ hdR.ne']
  · intro x _
    exact subset_convexHull ℝ _ ⟨weyl (lab1 x 0), isClifford_weyl _, rfl⟩

/-- **Partial-trace closure of `STAB` onto a single qudit of odd prime dimension**: for every odd
prime `d` and every finite register `κ`, tracing out `κ` maps `stabSet d (Unit ⊕ κ)` into
`stabSet d Unit`. -/
theorem partialTrace_mem_stabSet_unit (hp : d.Prime) (h2 : (2 : ZMod d) ≠ 0)
    {P : Op d (Unit ⊕ κ)} (hP : P ∈ stabSet d (Unit ⊕ κ)) :
    partialTrace P ∈ stabSet d Unit := by
  let ptLin : Op d (Unit ⊕ κ) →ₗ[ℝ] Op d Unit :=
    { toFun := partialTrace
      map_add' := fun A B => by ext a a'; simp [partialTrace, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        ext a a'
        simp [partialTrace, ← Complex.coe_smul, Finset.mul_sum] }
  have hmem : ptLin P ∈ ptLin '' stabSet d (Unit ⊕ κ) := ⟨P, hP, rfl⟩
  rw [stabSet, LinearMap.image_convexHull] at hmem
  refine convexHull_min ?_ (convex_convexHull ℝ _) hmem
  rintro _ ⟨_, ⟨U, hU, rfl⟩, rfl⟩
  change partialTrace (U * zeroState d (Unit ⊕ κ) * Uᴴ) ∈ stabSet d Unit
  set Q := U * zeroState d (Unit ⊕ κ) * Uᴴ
  set ρ := partialTrace Q
  have hQstate : IsState Q := isState_zeroState.conj hU.conjTranspose_mul_self
  have hρPSD : ρ.PosSemidef := by
    rw [show ρ = ∑ y : κ → ZMod d, (embed Unit y)ᴴ * Q * embed Unit y from partialTrace_eq_sum Q]
    exact posSemidef_sum _ fun y _ => hQstate.1.conjTranspose_mul_mul_same _
  have hρtr : ρ.trace = 1 := by
    rw [show ρ = partialTrace Q from rfl]
    have hpt : (partialTrace Q).trace = Q.trace := by
      simp only [Matrix.trace, diag_apply, partialTrace, Matrix.of_apply]
      rw [sum_config]
    rw [hpt, hQstate.2]
  have hweyl_val : ∀ v : Lab d Unit,
      (weyl v * ρ).trace = 0 ∨ ∃ c : ℂ, star c * c = 1 ∧ (weyl v * ρ).trace = c := by
    intro v
    rw [trace_weyl_mul_partialTrace]
    have hcyc : (weyl (joinLab v 0) * Q).trace =
        ((Uᴴ * weyl (joinLab v 0) * U) * zeroState d (Unit ⊕ κ)).trace := by
      simp only [Q]
      rw [← Matrix.mul_assoc (weyl (joinLab v 0)), Matrix.trace_mul_comm _ Uᴴ]
      simp only [Matrix.mul_assoc]
    obtain ⟨w, c, hc, hUw⟩ := hU.conjTranspose.conj_weyl (joinLab v 0)
    rw [conjTranspose_conjTranspose] at hUw
    rw [hcyc, hUw, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hz : (weyl w * zeroState d (Unit ⊕ κ)).trace = if w.1 = 0 then 1 else 0 := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, zeroState, Matrix.single_apply]
      rw [Finset.sum_eq_single (0 : Unit ⊕ κ → ZMod d)]
      · rw [Finset.sum_eq_single (0 : Unit ⊕ κ → ZMod d)]
        · simp [weyl_apply, eq_comm]
        · intro b _ hb; simp [hb.symm]
        · simp
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [ha.symm]
      · simp
    rw [hz]
    by_cases hw : w.1 = 0
    · exact Or.inr ⟨c, hc, by simp [hw]⟩
    · exact Or.inl (by simp [hw])
  by_cases hall : ∀ v : Lab d Unit, v ≠ 0 → (weyl v * ρ).trace = 0
  · have hρeq : ρ = ((d : ℂ)⁻¹) • (1 : Op d Unit) := by
      conv_lhs => rw [weyl_expansion ρ]
      simp only [Fintype.card_unit, pow_one]
      rw [Finset.sum_eq_single (0 : Lab d Unit)]
      · rw [weyl_zero, conjTranspose_one, Matrix.one_mul, hρtr, one_smul]
      · intro v _ hv
        rw [conjTranspose_weyl, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        have hneg : (-v.1, -v.2) ≠ (0 : Lab d Unit) := fun h => hv (by
          ext x <;> [exact neg_eq_zero.1 (congrFun (Prod.mk.inj h).1 x);
                     exact neg_eq_zero.1 (congrFun (Prod.mk.inj h).2 x)])
        rw [hall (-v.1, -v.2) hneg, mul_zero, zero_smul]
      · simp
    rw [hρeq]
    exact inv_smul_one_mem_stabSet_unit
  · push Not at hall
    obtain ⟨v₀, hv₀, hne0⟩ := hall
    obtain ⟨c, hc, htrv⟩ := (hweyl_val v₀).resolve_left hne0
    let A : Op d Unit := weyl v₀ - c • (1 : Op d Unit)
    have hAtr : (A * ρ * Aᴴ).trace = 0 := by
      have hAconj : Aᴴ = (weyl v₀)ᴴ - star c • (1 : Op d Unit) := by
        dsimp only [A]
        rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
      have hmul : A * ρ * Aᴴ = weyl v₀ * ρ * (weyl v₀)ᴴ - star c • (weyl v₀ * ρ) -
          c • (ρ * (weyl v₀)ᴴ) + (c * star c) • ρ := by
        rw [hAconj]
        dsimp only [A]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
        rw [mul_comm (star c) c]
        abel
      have htr1 : (weyl v₀ * ρ * (weyl v₀)ᴴ).trace = 1 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_mul_weyl, Matrix.one_mul, hρtr]
      have htr2 : (ρ * (weyl v₀)ᴴ).trace = star c := by
        have hconj : (ρ * (weyl v₀)ᴴ) = (weyl v₀ * ρ)ᴴ := by
          rw [conjTranspose_mul, hρPSD.1.eq]
        rw [hconj, Matrix.trace_conjTranspose, htrv]
      rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_smul, htr1, htrv, htr2, hρtr, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, mul_one, mul_comm c (star c), hc]
      ring
    have hA0 : A * ρ * Aᴴ = 0 :=
      (hρPSD.mul_mul_conjTranspose_same A).trace_eq_zero_iff.1 hAtr
    obtain ⟨m, u, hu⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρPSD
    have heig : ∀ j : Fin m, weyl v₀ *ᵥ u j = c • u j := by
      intro j
      have h0 : (A * ρ * Aᴴ).trace = 0 := by rw [hA0, Matrix.trace_zero]
      rw [hu, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum] at h0
      have hterm : ∀ i : Fin m,
          (A * vecMulVec (u i) (star (u i)) * Aᴴ).trace =
            ∑ s : Unit → ZMod d, ((‖(A *ᵥ u i) s‖ ^ 2 : ℝ) : ℂ) := by
        intro i
        rw [← pureProj, ← pureProj_mulVec_rect, Matrix.trace]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [diag_apply, pureProj, vecMulVec_apply, Pi.star_apply, Complex.star_def,
          Complex.mul_conj', Complex.ofReal_pow]
      have hre0 := congrArg Complex.re h0
      simp only [hterm, Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre0
      have hjsum : ∑ s : Unit → ZMod d, ‖(A *ᵥ u j) s‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          Finset.sum_nonneg fun s _ => sq_nonneg _).1 hre0 j (Finset.mem_univ j)
      have hAj : A *ᵥ u j = 0 := by
        funext s
        have hs := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).1 hjsum s
          (Finset.mem_univ s)
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 hs)
      simpa only [A, Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, sub_eq_zero] using hAj
    let wt : Fin m → ℝ := fun j => ∑ s : Unit → ZMod d, ‖u j s‖ ^ 2
    let sc : Fin m → ℂ := fun j => (((Real.sqrt (wt j))⁻¹ : ℝ) : ℂ)
    let st : Fin m → Op d Unit := fun j =>
      if wt j = 0 then zeroState d Unit else pureProj (sc j • u j)
    have hwt_nonneg : ∀ j, 0 ≤ wt j := fun j => Finset.sum_nonneg fun s _ => sq_nonneg _
    have hwt_sum : ∑ j : Fin m, wt j = 1 := by
      have htr' := hρtr
      rw [hu, Matrix.trace_sum] at htr'
      have hre := congrArg Complex.re htr'
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [diag_apply, vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    have hρ_cm : ρ = Finset.univ.centerMass wt st := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwt_sum, hu]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : wt j = 0
      · have huj : u j = 0 := by
          funext s
          have hs := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).1 hj s
            (Finset.mem_univ s)
          exact norm_eq_zero.1 (sq_eq_zero_iff.1 hs)
        ext a b
        simp [hj, huj, vecMulVec]
      · simp only [st, hj, ↓reduceIte, ← Complex.coe_smul]
        ext a b
        simp only [Matrix.smul_apply, pureProj, vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
          star_mul', smul_eq_mul, sc, Complex.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt (wt j))⁻¹ : ℝ) * ((Real.sqrt (wt j))⁻¹ : ℝ) * wt j = 1 := by
          rw [← mul_inv, Real.mul_self_sqrt (hwt_nonneg j), inv_mul_cancel₀ hj]
        have hsqC : ((((Real.sqrt (wt j))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (wt j))⁻¹ : ℝ) : ℂ)) *
            (wt j : ℂ) = 1 := by exact_mod_cast hsq
        linear_combination (u j a * (starRingEnd ℂ) (u j b)) * hsqC.symm
    rw [hρ_cm]
    refine (convex_convexHull ℝ (pureStab d Unit)).centerMass_mem (fun j _ => hwt_nonneg j)
      (by linarith) fun j _ => ?_
    by_cases hj : wt j = 0
    · simp only [st, hj, ↓reduceIte]
      exact subset_convexHull ℝ _ ⟨1, IsClifford.one, by simp⟩
    · simp only [st, hj, ↓reduceIte]
      have hunit : star (sc j • u j) ⬝ᵥ (sc j • u j) = 1 := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, sc, Complex.star_def,
          map_mul, Complex.conj_ofReal]
        have hsum : ∑ s : Unit → ZMod d,
            (((Real.sqrt (wt j))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (u j s) *
              ((((Real.sqrt (wt j))⁻¹ : ℝ) : ℂ) * u j s) =
            ((((Real.sqrt (wt j))⁻¹ : ℝ) * ((Real.sqrt (wt j))⁻¹ : ℝ) * wt j : ℝ) : ℂ) := by
          simp only [wt, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hconj : (starRingEnd ℂ) (u j s) * u j s = ((‖u j s‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', Complex.ofReal_pow]
          rw [← hconj]
          ring
        rw [hsum, ← mul_inv, Real.mul_self_sqrt (hwt_nonneg j), inv_mul_cancel₀ hj,
          Complex.ofReal_one]
      have heig' : weyl v₀ *ᵥ (sc j • u j) = c • (sc j • u j) := by
        rw [Matrix.mulVec_smul, heig j, smul_comm]
      exact subset_convexHull ℝ _ (pureProj_mem_pureStab_of_weyl_eigen hp h2 hunit hv₀ heig')

end PartialTraceStab

/-! ### Single-qutrit and multi-qutrit Wigner-positive bound magic (`STAB_n^{(3)} ⊊ B_n^{(3)}`) -/

section QutritBoundMagic

private theorem sum_zmod_three {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three (fun i : Fin 3 => f i)

private theorem zmod_three_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

private theorem fin_four_cases (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
  revert m; decide

/-- The 5-operator symmetric PPT Weyl channel on one qutrit: uniform weight `1/5` on
`{I, Z, Z², X, X²}` (labels `(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)`). -/
noncomputable def xzChannel3 (v : Lab 3 Unit) : ℝ :=
  if v.1 () = 0 ∨ v.2 () = 0 then (1 / 5 : ℝ) else 0

/-- Entrywise action of `xzChannel3`: `5 E(M)_{x, y} = 3 δ_{x, y} M_{x, x} + M_{x-1, y-1} +
M_{x+1, y+1}`. -/
theorem weylChannel_xzChannel3 (M : Op 3 Unit) (x y : ZMod 3) :
    weylChannel xzChannel3 M (k x) (k y) =
      (1 / 5 : ℂ) * ((if x = y then 3 * M (k x) (k x) else 0) +
        M (k (x - 1)) (k (y - 1)) + M (k (x + 1)) (k (y + 1))) := by
  have hent : ∀ a b : ZMod 3,
      ((xzChannel3 (k a, k b) : ℂ) • (weyl (k a, k b) * M * (weyl (k a, k b))ᴴ)) (k x) (k y) =
        (xzChannel3 (k a, k b) : ℂ) * chi (b * (x - y)) * M (k (x - a)) (k (y - a)) := by
    intro a b
    rw [Matrix.smul_apply, weyl_conj_apply, k_sub, k_sub, smul_eq_mul, mul_assoc]
    congr 2
    simp [dotProduct, k]
  simp only [weylChannel, Matrix.sum_apply]
  rw [sum_lab]
  simp_rw [hent, ← Finset.sum_mul]
  rw [sum_zmod_three]
  have ha0 : ∑ b : ZMod 3, (xzChannel3 (k 0, k b) : ℂ) * chi (b * (x - y)) =
      (1 / 5 : ℂ) * if x = y then 3 else 0 := by
    simp only [xzChannel3, k_apply, true_or, ↓reduceIte, ← Finset.mul_sum, sum_chi_mul,
      sub_eq_zero]
    push_cast; rfl
  have ha1 : ∑ b : ZMod 3, (xzChannel3 (k 1, k b) : ℂ) * chi (b * (x - y)) = (1 / 5 : ℂ) := by
    rw [Finset.sum_eq_single (0 : ZMod 3)]
    · simp [xzChannel3]
    · intro b _ hb
      have h10 : (1 : ZMod 3) ≠ 0 := by decide
      simp [xzChannel3, h10, hb]
    · simp
  have ha2 : ∑ b : ZMod 3, (xzChannel3 (k 2, k b) : ℂ) * chi (b * (x - y)) = (1 / 5 : ℂ) := by
    rw [Finset.sum_eq_single (0 : ZMod 3)]
    · simp [xzChannel3]
    · intro b _ hb
      have h20 : (2 : ZMod 3) ≠ 0 := by decide
      simp [xzChannel3, h20, hb]
    · simp
  rw [ha0, ha1, ha2]
  have hx2 : x - (2 : ZMod 3) = x + 1 := by
    have h : (-2 : ZMod 3) = 1 := by decide
    linear_combination h
  have hy2 : y - (2 : ZMod 3) = y + 1 := by
    have h : (-2 : ZMod 3) = 1 := by decide
    linear_combination h
  rw [sub_zero, sub_zero, hx2, hy2]
  by_cases hxy : x = y
  · subst hxy; simp; ring
  · simp [hxy]; ring

/-- The 9 explicit Kraus operators of `T ∘ E_{xzChannel3}`, with entries in `{0, 1/√5}`:
`K_{0,x} = |x⟩⟨x|/√5`, `K_{1,x} = (|x⟩⟨x| + |x+1⟩⟨x-1|)/√5`,
`K_{2,x} = (|x⟩⟨x| + |x-1⟩⟨x+1|)/√5`. -/
noncomputable def xzKraus3 (r : Fin 3 × ZMod 3) : Op 3 Unit :=
  (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) •
    if r.1 = 0 then Matrix.single (k r.2) (k r.2) 1
    else if r.1 = 1 then
      Matrix.single (k r.2) (k r.2) 1 + Matrix.single (k (r.2 + 1)) (k (r.2 - 1)) 1
    else
      Matrix.single (k r.2) (k r.2) 1 + Matrix.single (k (r.2 - 1)) (k (r.2 + 1)) 1

theorem transpose_weylChannel_xzChannel3 (M : Op 3 Unit) :
    (weylChannel xzChannel3 M)ᵀ = ∑ r : Fin 3 × ZMod 3, xzKraus3 r * M * (xzKraus3 r)ᴴ := by
  have hsqrt5 : (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) = (1 / 5 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; norm_num
  apply ext_k
  intro x y
  rw [transpose_apply, weylChannel_xzChannel3, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [xzKraus3, Fin.reduceEq, ite_false, ite_true, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqrt5, ← Finset.smul_sum,
    ← smul_add, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [conjTranspose_add, conjTranspose_single, star_one, add_mul, mul_add,
    single_mul_mul_single, one_mul, mul_one, Matrix.add_apply,
    Matrix.single_apply, k_inj, sum_zmod_three]
  have h0m1 : (0 - 1 : ZMod 3) = 2 := by decide
  have h2m1 : (2 - 1 : ZMod 3) = 1 := by decide
  have h0p1 : (0 + 1 : ZMod 3) = 1 := by decide
  have h1p1 : (1 + 1 : ZMod 3) = 2 := by decide
  have h2p1 : (2 + 1 : ZMod 3) = 0 := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  rcases zmod_three_cases x with rfl | rfl | rfl <;>
    rcases zmod_three_cases y with rfl | rfl | rfl <;>
    simp [h0m1, h2m1, h0p1, h1p1, h2p1, h10, h20, h21, Ne.symm h20, Ne.symm h21] <;> ring

/-- **`xzChannel3` is a PPT Weyl channel on one qutrit**. -/
theorem isPPTWeyl_xzChannel3 : IsPPTWeyl xzChannel3 where
  nonneg v := by unfold xzChannel3; split_ifs <;> norm_num
  sum_eq_one := by
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    rw [sum_lab, sum_zmod_three]
    simp only [sum_zmod_three, xzChannel3, k_apply, h10, h20, or_self, true_or, or_true, ↓reduceIte]
    norm_num
  ppt := BoundMagic.IsKraus.of_fintype xzKraus3 transpose_weylChannel_xzChannel3

/-- The input qutrit state `(|0⟩ + i |1⟩) / √2`. -/
noncomputable def psiQutrit : (Unit → ZMod 3) → ℂ :=
  fun s =>
    if s () = 0 then ((Real.sqrt 2)⁻¹ : ℝ)
    else if s () = 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I
    else 0

theorem unit_psiQutrit : star psiQutrit ⬝ᵥ psiQutrit = 1 := by
  rw [dotProduct, sum_k, sum_zmod_three]
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp only [Pi.star_apply, psiQutrit, k_apply, h10, h20, h21, ↓reduceIte, Complex.star_def,
    map_mul, Complex.conj_ofReal, Complex.conj_I, map_zero, mul_zero, add_zero]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; norm_num
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination 2 * hsq - ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) * hI

theorem isState_pureProj_psiQutrit : IsState (pureProj psiQutrit) := by
  refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
  rw [← unit_psiQutrit]
  simp [pureProj, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]

/-- The explicit single-qutrit Wigner-positive bound-magic state
`ρ₃ = xzChannel3(|ψ⟩⟨ψ|) = (1/10) [[4, 0, i], [0, 4, -i], [-i, i, 2]]`. -/
noncomputable def rhoQutritBound : Op 3 Unit := weylChannel xzChannel3 (pureProj psiQutrit)

theorem rhoQutritBound_mem_boundSet : rhoQutritBound ∈ boundSet 3 Unit :=
  subset_boundSet ⟨xzChannel3, pureProj psiQutrit, isPPTWeyl_xzChannel3,
    isState_pureProj_psiQutrit, rfl⟩

theorem isState_rhoQutritBound : IsState rhoQutritBound :=
  isState_pureProj_psiQutrit.weylChannel isPPTWeyl_xzChannel3

theorem rhoQutritBound_apply (x y : ZMod 3) :
    rhoQutritBound (k x) (k y) =
      if x = 0 ∧ y = 0 then (4 / 10 : ℂ)
      else if x = 1 ∧ y = 1 then (4 / 10 : ℂ)
      else if x = 2 ∧ y = 2 then (2 / 10 : ℂ)
      else if x = 0 ∧ y = 2 then (Complex.I / 10 : ℂ)
      else if x = 2 ∧ y = 0 then (-Complex.I / 10 : ℂ)
      else if x = 1 ∧ y = 2 then (-Complex.I / 10 : ℂ)
      else if x = 2 ∧ y = 1 then (Complex.I / 10 : ℂ)
      else 0 := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; norm_num
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have h0m1 : (0 - 1 : ZMod 3) = 2 := by decide
  have h1m1 : (1 - 1 : ZMod 3) = 0 := by decide
  have h2m1 : (2 - 1 : ZMod 3) = 1 := by decide
  have h0p1 : (0 + 1 : ZMod 3) = 1 := by decide
  have h1p1 : (1 + 1 : ZMod 3) = 2 := by decide
  have h2p1 : (2 + 1 : ZMod 3) = 0 := by decide
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [rhoQutritBound, weylChannel_xzChannel3]
  simp only [pureProj, vecMulVec_apply, Pi.star_apply, psiQutrit, k_apply]
  rcases zmod_three_cases x with rfl | rfl | rfl <;>
    rcases zmod_three_cases y with rfl | rfl | rfl <;>
    simp only [h0m1, h1m1, h2m1, h0p1, h1p1, h2p1, h10, h20, h21,
      Ne.symm h10, Ne.symm h20, Ne.symm h21, and_self, and_false, false_and, ↓reduceIte,
      Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, map_zero,
      mul_zero, zero_mul, add_zero, zero_add] <;>
    first
    | (linear_combination (4 / 5 : ℂ) * hsq - ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 / 5) * hI)
    | (linear_combination (4 / 5 : ℂ) * hsq - (3 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 / 5) * hI)
    | (linear_combination (2 / 5 : ℂ) * hsq - ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 / 5) * hI)
    | (linear_combination (Complex.I / 5 : ℂ) * hsq)
    | (linear_combination (-Complex.I / 5 : ℂ) * hsq)

/-! #### The 4 mutually unbiased stabilizer bases of a single qutrit -/

/-- Quadratic-phase qutrit MUB vector `d^{-1/2} ∑_s χ(c s² + j s) |s⟩`. -/
noncomputable def quadVec (c j : ZMod 3) : (Unit → ZMod 3) → ℂ :=
  fnorm 3 Unit • fun s => chi (c * s () * s () + j * s ())

/-- The 12 explicit pure stabilizer vectors of one qutrit, grouped into 4 mutually unbiased bases
(`m = 0`: `Z` eigenbasis; `m = 1, 2, 3`: quadratic-phase eigenbases of `X`, `X Z²`, `X Z`). -/
noncomputable def mubVec (m : Fin 4) (j : ZMod 3) : (Unit → ZMod 3) → ℂ :=
  match m with
  | ⟨0, _⟩ => Pi.single (k j) 1
  | ⟨1, _⟩ => quadVec 0 j
  | ⟨2, _⟩ => quadVec 1 j
  | ⟨3, _⟩ => quadVec 2 j

/-- The Weyl operator diagonalized by MUB `m`. -/
def mubOp : Fin 4 → Lab 3 Unit
  | ⟨0, _⟩ => lab1 0 1
  | ⟨1, _⟩ => lab1 1 0
  | ⟨2, _⟩ => lab1 1 2
  | ⟨3, _⟩ => lab1 1 1

/-- The eigenvalue of `mubOp m` on `mubVec m j`. -/
noncomputable def mubEig (m : Fin 4) (j : ZMod 3) : ℂ :=
  match m with
  | ⟨0, _⟩ => chi j
  | ⟨1, _⟩ => chi (-j)
  | ⟨2, _⟩ => chi (-(1 + j))
  | ⟨3, _⟩ => chi (-(2 + j))

theorem mubEig_injective (m : Fin 4) : Function.Injective (mubEig m) := by
  rcases fin_four_cases m with rfl | rfl | rfl | rfl <;> intro a b h <;>
    have h' := ZMod.injective_stdAddChar h
  · exact h'
  · linear_combination -h'
  · linear_combination -h'
  · linear_combination -h'

private theorem quadVec_unit (c j : ZMod 3) : star (quadVec c j) ⬝ᵥ quadVec c j = 1 := by
  have hfn : fnorm 3 Unit * fnorm 3 Unit = (3 : ℂ)⁻¹ := by
    simpa [Fintype.card_unit] using fnorm_sq (d := 3) (ι := Unit)
  rw [dotProduct, sum_k]
  simp only [quadVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', star_fnorm,
    star_chi, k_apply]
  have e : ∀ x : ZMod 3,
      fnorm 3 Unit * chi (-(c * x * x + j * x)) * (fnorm 3 Unit * chi (c * x * x + j * x)) =
        (3 : ℂ)⁻¹ := fun x => by
    calc _ = (fnorm 3 Unit * fnorm 3 Unit) *
              (chi (-(c * x * x + j * x)) * chi (c * x * x + j * x)) := by ring
      _ = (3 : ℂ)⁻¹ * 1 := by rw [hfn, ← chi_add, neg_add_cancel, chi_zero]
      _ = (3 : ℂ)⁻¹ := mul_one _
  simp_rw [e]
  norm_num [ZMod.card]

theorem mub_unit (m : Fin 4) (j : ZMod 3) : star (mubVec m j) ⬝ᵥ mubVec m j = 1 := by
  rcases fin_four_cases m with rfl | rfl | rfl | rfl
  · simp [mubVec, dotProduct, Pi.single_apply]
  · exact quadVec_unit 0 j
  · exact quadVec_unit 1 j
  · exact quadVec_unit 2 j

private theorem quadVec_complete (c : ZMod 3) : ∑ j : ZMod 3, pureProj (quadVec c j) = 1 := by
  have hfn : fnorm 3 Unit * fnorm 3 Unit = (3 : ℂ)⁻¹ := by
    simpa [Fintype.card_unit] using fnorm_sq (d := 3) (ι := Unit)
  apply ext_k
  intro x y
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [k_inj, quadVec, pureProj, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    star_mul', star_fnorm, star_chi, k_apply]
  have e : ∀ j : ZMod 3,
      fnorm 3 Unit * chi (c * x * x + j * x) * (fnorm 3 Unit * chi (-(c * y * y + j * y))) =
        (3 : ℂ)⁻¹ * chi (c * x * x - c * y * y) * chi (j * (x - y)) := fun j => by
    calc _ = (fnorm 3 Unit * fnorm 3 Unit) *
              (chi (c * x * x + j * x) * chi (-(c * y * y + j * y))) := by ring
      _ = (3 : ℂ)⁻¹ * (chi (c * x * x - c * y * y) * chi (j * (x - y))) := by
            rw [hfn, ← chi_add, ← chi_add]; congr 2; ring
      _ = _ := by ring
  simp_rw [e, ← Finset.mul_sum, sum_chi_mul, sub_eq_zero]
  split_ifs with hxy
  · subst hxy; simp
  · simp

theorem mub_complete (m : Fin 4) : ∑ j : ZMod 3, pureProj (mubVec m j) = 1 := by
  rcases fin_four_cases m with rfl | rfl | rfl | rfl
  · apply ext_k
    intro x y
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [mubVec, pureProj, vecMulVec_apply, Pi.star_apply, Pi.single_apply, k_inj]
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y <;> simp [hxy, Ne.symm]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · exact quadVec_complete 0
  · exact quadVec_complete 1
  · exact quadVec_complete 2

theorem mub_eigen (m : Fin 4) (j : ZMod 3) :
    weyl (mubOp m) *ᵥ mubVec m j = mubEig m j • mubVec m j := by
  funext s
  rw [eq_k s]
  rcases fin_four_cases m with rfl | rfl | rfl | rfl
  · change (weyl (lab1 0 1) *ᵥ mubVec 0 j) (k (s ())) = (mubEig 0 j • mubVec 0 j) (k (s ()))
    rw [weyl_lab1_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    simp only [mubVec, mubEig, sub_zero, one_mul, Pi.single_apply, k_inj]
    by_cases h : s () = j
    · subst h; simp
    · simp [h]
  · change (weyl (lab1 1 0) *ᵥ mubVec 1 j) (k (s ())) = (mubEig 1 j • mubVec 1 j) (k (s ()))
    rw [weyl_lab1_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    simp only [mubVec, quadVec, mubEig, zero_mul, zero_add, chi_zero, one_mul, Pi.smul_apply,
      smul_eq_mul, k_apply]
    rw [mul_left_comm, ← chi_add]
    congr 2; ring
  · change (weyl (lab1 1 2) *ᵥ mubVec 2 j) (k (s ())) = (mubEig 2 j • mubVec 2 j) (k (s ()))
    rw [weyl_lab1_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    simp only [mubVec, quadVec, mubEig, one_mul, Pi.smul_apply, smul_eq_mul, k_apply]
    rw [mul_left_comm (chi _) (fnorm 3 Unit), mul_left_comm (chi _) (fnorm 3 Unit), ← chi_add,
      ← chi_add]
    congr 2
    ring
  · change (weyl (lab1 1 1) *ᵥ mubVec 3 j) (k (s ())) = (mubEig 3 j • mubVec 3 j) (k (s ()))
    rw [weyl_lab1_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    simp only [mubVec, quadVec, mubEig, one_mul, Pi.smul_apply, smul_eq_mul, k_apply]
    rw [mul_left_comm (chi _) (fnorm 3 Unit), mul_left_comm (chi _) (fnorm 3 Unit), ← chi_add,
      ← chi_add]
    congr 2
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination (1 - s ()) * h3

/-- Any unit eigenvector of `mubOp m` has projector equal to one of the three MUB projectors in
basis `m`. -/
private theorem pureProj_eq_of_eigen_mub {m : Fin 4} {ψ : (Unit → ZMod 3) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {μ : ℂ} (h : weyl (mubOp m) *ᵥ ψ = μ • ψ) :
    ∃ j : ZMod 3, pureProj ψ = pureProj (mubVec m j) := by
  have heig : ∀ j : ZMod 3,
      mubEig m j * (star (mubVec m j) ⬝ᵥ ψ) = μ * (star (mubVec m j) ⬝ᵥ ψ) := by
    intro j
    have h1 : star (mubVec m j) ⬝ᵥ (weyl (mubOp m) *ᵥ ψ) = μ * (star (mubVec m j) ⬝ᵥ ψ) := by
      rw [h, dotProduct_smul, smul_eq_mul]
    have h2 : (weyl (mubOp m))ᴴ *ᵥ mubVec m j = star (mubEig m j) • mubVec m j := by
      have hmul := congrArg (fun v => (weyl (mubOp m))ᴴ *ᵥ v) (mub_eigen m j)
      rw [mulVec_mulVec, conjTranspose_mul_weyl, one_mulVec, Matrix.mulVec_smul] at hmul
      have hunit : star (mubEig m j) * mubEig m j = 1 := by
        rcases fin_four_cases m with rfl | rfl | rfl | rfl <;> exact star_chi_mul_chi _
      have := congrArg (star (mubEig m j) • ·) hmul
      rw [smul_smul, hunit, one_smul] at this
      exact this.symm
    have h3 : star (mubVec m j) ⬝ᵥ (weyl (mubOp m) *ᵥ ψ) =
        mubEig m j * (star (mubVec m j) ⬝ᵥ ψ) := by
      have hstar : star ((weyl (mubOp m))ᴴ *ᵥ mubVec m j) =
          mubEig m j • star (mubVec m j) := by
        rw [h2, star_smul, star_star]
      rw [dotProduct_mulVec]
      have hvec : star (mubVec m j) ᵥ* weyl (mubOp m) =
          star ((weyl (mubOp m))ᴴ *ᵥ mubVec m j) := by
        rw [star_mulVec, conjTranspose_conjTranspose]
      rw [hvec, hstar, smul_dotProduct, smul_eq_mul]
    exact h3.symm.trans h1
  have hdecomp : ψ = ∑ j : ZMod 3, (star (mubVec m j) ⬝ᵥ ψ) • mubVec m j := by
    calc ψ = (1 : Op 3 Unit) *ᵥ ψ := (one_mulVec ψ).symm
      _ = (∑ j : ZMod 3, pureProj (mubVec m j)) *ᵥ ψ := by rw [mub_complete m]
      _ = ∑ j : ZMod 3, pureProj (mubVec m j) *ᵥ ψ := Matrix.sum_mulVec _ _ _
      _ = ∑ j : ZMod 3, (star (mubVec m j) ⬝ᵥ ψ) • mubVec m j :=
          Finset.sum_congr rfl fun j _ => pureProj_mulVec _ _
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ZMod 3, star (mubVec m j₀) ⬝ᵥ ψ ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : ψ = 0 := by
      rw [hdecomp]
      exact Finset.sum_eq_zero fun j _ => by rw [hc j, zero_smul]
    rw [h0, dotProduct_zero] at hψ
    exact zero_ne_one hψ
  have hμ : μ = mubEig m j₀ := (mul_right_cancel₀ hj₀ (heig j₀)).symm
  have hψ_eq : ψ = (star (mubVec m j₀) ⬝ᵥ ψ) • mubVec m j₀ := by
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_eq_single j₀]
    · intro j _ hj
      have hzero : star (mubVec m j) ⬝ᵥ ψ = 0 := by
        by_contra hne
        exact hj (mubEig_injective m ((mul_right_cancel₀ hne (heig j)).trans hμ))
      rw [hzero, zero_smul]
    · simp
  have hnorm : star (star (mubVec m j₀) ⬝ᵥ ψ) * (star (mubVec m j₀) ⬝ᵥ ψ) = 1 := by
    have h1 := hψ
    conv_lhs at h1 => rw [hψ_eq]
    rw [star_smul, smul_dotProduct, dotProduct_smul, mub_unit m j₀, smul_eq_mul, smul_eq_mul,
      mul_one] at h1
    exact h1
  refine ⟨j₀, ?_⟩
  conv_lhs => rw [hψ_eq]
  exact pureProj_smul_of_star_mul_self hnorm _

/-- **Classification of single-qutrit pure stabilizer states**: every `ρ ∈ pureStab 3 Unit` is
one of the 12 MUB projectors `pureProj (mubVec m j)`. -/
theorem exists_mub_of_mem_pureStab_qutrit {ρ : Op 3 Unit} (hρ : ρ ∈ pureStab 3 Unit) :
    ∃ (m : Fin 4) (j : ZMod 3), ρ = pureProj (mubVec m j) := by
  obtain ⟨U, hU, rfl⟩ := hρ
  set ψ := U *ᵥ Pi.single (0 : Unit → ZMod 3) (1 : ℂ)
  have hproj : U * zeroState 3 Unit * Uᴴ = pureProj ψ := by
    rw [zeroState_eq_pureProj, ← pureProj_mulVec_rect]
  have hψ1 : star ψ ⬝ᵥ ψ = 1 := by
    simp only [ψ]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU.conjTranspose_mul_self, one_mulVec]
    simp [dotProduct, Pi.single_apply]
  have heigZ : weyl (lab1 0 1) *ᵥ Pi.single (0 : Unit → ZMod 3) (1 : ℂ) =
      Pi.single (0 : Unit → ZMod 3) (1 : ℂ) := by
    funext t
    rw [eq_k t, weyl_lab1_mulVec_apply]
    have h0 : k (t ()) = (0 : Unit → ZMod 3) ↔ t () = 0 := by
      constructor
      · intro h; exact congrFun h ()
      · intro h; funext u; cases u; exact h
    by_cases ht : t () = 0
    · simp [ht, Pi.single_apply]
    · simp [ht, h0]
  obtain ⟨w, c, hc, hUw⟩ := hU.conj_weyl (lab1 0 1)
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, weyl_zero] at hUw
    have h1 : weyl (lab1 (d := 3) 0 1) = c • weyl (0 : Lab 3 Unit) := by
      rw [weyl_zero]
      have := congrArg (fun M => Uᴴ * M * U) hUw
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hU.conjTranspose_mul_self] at this
      have hsimp : Uᴴ * (U * weyl (lab1 (d := 3) 0 1) * Uᴴ) * U = weyl (lab1 (d := 3) 0 1) := by
        simp only [← Matrix.mul_assoc, hU.conjTranspose_mul_self, Matrix.one_mul]
        rw [Matrix.mul_assoc (weyl _), hU.conjTranspose_mul_self, Matrix.mul_one]
      rwa [hsimp] at this
    have := eq_of_weyl_eq_smul h1
    have h10 : (1 : ZMod 3) = 0 := congrFun (Prod.mk.inj this).2 ()
    exact (by decide : (1 : ZMod 3) ≠ 0) h10
  have hweyl_ψ : weyl w *ᵥ ψ = star c • ψ := by
    have h1 : c • (weyl w *ᵥ ψ) = ψ := by
      rw [← smul_mulVec, ← hUw]
      simp only [ψ, mulVec_mulVec]
      rw [Matrix.mul_assoc (U * weyl _) Uᴴ U, hU.conjTranspose_mul_self, Matrix.mul_one,
        ← mulVec_mulVec, heigZ]
    have := congrArg (star c • ·) h1
    rwa [smul_smul, hc, one_smul] at this
  have hneg_ψ : weyl (-w.1, -w.2) *ᵥ ψ = (chi (-(w.1 ⬝ᵥ w.2)) * c) • ψ := by
    have hdag : (weyl w)ᴴ *ᵥ ψ = c • ψ := by
      have h1 := congrArg (fun v => (weyl w)ᴴ *ᵥ v) hweyl_ψ
      rw [mulVec_mulVec, conjTranspose_mul_weyl, one_mulVec, Matrix.mulVec_smul] at h1
      have h2 := congrArg (c • ·) h1
      rw [smul_smul, mul_comm c (star c), hc, one_smul] at h2
      exact h2.symm
    rw [conjTranspose_weyl, smul_mulVec] at hdag
    have h2 := congrArg (chi (-(w.1 ⬝ᵥ w.2)) • ·) hdag
    rwa [smul_smul, ← chi_add, neg_add_cancel, chi_zero, one_smul, smul_smul] at h2
  rw [hproj]
  have hw_eq : w = lab1 (w.1 ()) (w.2 ()) := by ext u <;> cases u <;> rfl
  have hneg_eq : (-w.1, -w.2) = lab1 (-(w.1 ())) (-(w.2 ())) := by ext u <;> cases u <;> rfl
  rw [hw_eq] at hweyl_ψ hw0
  rw [hneg_eq] at hneg_ψ
  rcases zmod_three_cases (w.1 ()) with ha | ha | ha <;>
    rcases zmod_three_cases (w.2 ()) with hb | hb | hb <;>
    rw [ha, hb] at hweyl_ψ hneg_ψ hw0
  · exfalso; exact hw0 (by ext u <;> cases u <;> rfl)
  · obtain ⟨j, hj⟩ := pureProj_eq_of_eigen_mub (m := 0) hψ1 hweyl_ψ; exact ⟨0, j, hj⟩
  · have hneg' : lab1 (-(0 : ZMod 3)) (-(2 : ZMod 3)) = mubOp 0 := by
      ext u <;> cases u <;> decide
    rw [hneg'] at hneg_ψ
    obtain ⟨j, hj⟩ := pureProj_eq_of_eigen_mub (m := 0) hψ1 hneg_ψ; exact ⟨0, j, hj⟩
  · obtain ⟨j, hj⟩ := pureProj_eq_of_eigen_mub (m := 1) hψ1 hweyl_ψ; exact ⟨1, j, hj⟩
  · obtain ⟨j, hj⟩ := pureProj_eq_of_eigen_mub (m := 3) hψ1 hweyl_ψ; exact ⟨3, j, hj⟩
  · obtain ⟨j, hj⟩ := pureProj_eq_of_eigen_mub (m := 2) hψ1 hweyl_ψ; exact ⟨2, j, hj⟩
  · have hneg' : lab1 (-(2 : ZMod 3)) (-(0 : ZMod 3)) = mubOp 1 := by
      ext u <;> cases u <;> decide
    rw [hneg'] at hneg_ψ
    obtain ⟨j, hj⟩ := pureProj_eq_of_eigen_mub (m := 1) hψ1 hneg_ψ; exact ⟨1, j, hj⟩
  · have hneg' : lab1 (-(2 : ZMod 3)) (-(1 : ZMod 3)) = mubOp 2 := by
      ext u <;> cases u <;> decide
    rw [hneg'] at hneg_ψ
    obtain ⟨j, hj⟩ := pureProj_eq_of_eigen_mub (m := 2) hψ1 hneg_ψ; exact ⟨2, j, hj⟩
  · have hneg' : lab1 (-(2 : ZMod 3)) (-(2 : ZMod 3)) = mubOp 3 := by
      ext u <;> cases u <;> decide
    rw [hneg'] at hneg_ψ
    obtain ⟨j, hj⟩ := pureProj_eq_of_eigen_mub (m := 3) hψ1 hneg_ψ; exact ⟨3, j, hj⟩

/-! #### Explicit MUB overlaps and the facet witness separating `rhoQutritBound` from `STAB_1` -/

/-- Quadratic Gauss sum modulus squared on `ZMod 3`: for `α ≠ 0`, `|∑_x χ(α x² + β x)|² = 3`. -/
private theorem gauss_sum_sq_three {α : ZMod 3} (hα : α ≠ 0) (β : ZMod 3) :
    star (∑ x : ZMod 3, chi (α * x * x + β * x)) *
      (∑ x : ZMod 3, chi (α * x * x + β * x)) = 3 := by
  rw [star_sum, Finset.sum_mul]
  have e : ∀ y : ZMod 3,
      star (chi (α * y * y + β * y)) * ∑ x : ZMod 3, chi (α * x * x + β * x) =
        ∑ u : ZMod 3, chi (α * u * u + β * u) * chi (y * (2 * α * u)) := by
    intro y
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight y).symm _ _ fun x => ?_
    simp only [Equiv.addRight_symm_apply, star_chi, ← chi_add]
    congr 1
    ring
  simp_rw [e]
  rw [Finset.sum_comm]
  have hinner : ∀ u : ZMod 3,
      ∑ y : ZMod 3, chi (α * u * u + β * u) * chi (y * (2 * α * u)) =
        if u = 0 then (3 : ℂ) else 0 := by
    intro u
    rw [← Finset.mul_sum, sum_chi_mul]
    have h2 : (2 : ZMod 3) ≠ 0 := by decide
    have hiff : 2 * α * u = 0 ↔ u = 0 := by
      constructor
      · intro h
        by_contra hu
        exact mul_ne_zero (mul_ne_zero h2 hα) hu h
      · intro h; simp [h]
    simp only [hiff]
    split_ifs with hu
    · subst hu; simp
    · simp
  simp_rw [hinner]
  simp

private theorem trace_pureProj_single_quad (j₁ c j₂ : ZMod 3) :
    star (star (Pi.single (k j₁) (1 : ℂ)) ⬝ᵥ quadVec c j₂) *
      (star (Pi.single (k j₁) (1 : ℂ)) ⬝ᵥ quadVec c j₂) = 1 / 3 := by
  have hfn : fnorm 3 Unit * fnorm 3 Unit = (3 : ℂ)⁻¹ := by
    simpa [Fintype.card_unit] using fnorm_sq (d := 3) (ι := Unit)
  have hdot : star (Pi.single (k j₁) (1 : ℂ)) ⬝ᵥ quadVec c j₂ =
      fnorm 3 Unit * chi (c * j₁ * j₁ + j₂ * j₁) := by
    rw [dotProduct, Finset.sum_eq_single (k j₁)]
    · simp [quadVec]
    · intro s _ hs; simp [hs]
    · simp
  rw [hdot, star_mul', star_fnorm]
  calc fnorm 3 Unit * star (chi (c * j₁ * j₁ + j₂ * j₁)) *
          (fnorm 3 Unit * chi (c * j₁ * j₁ + j₂ * j₁))
      = (fnorm 3 Unit * fnorm 3 Unit) *
          (star (chi (c * j₁ * j₁ + j₂ * j₁)) * chi (c * j₁ * j₁ + j₂ * j₁)) := by ring
    _ = (3 : ℂ)⁻¹ * 1 := by rw [hfn, star_chi_mul_chi]
    _ = 1 / 3 := by norm_num

private theorem trace_pureProj_quad_single (c j₁ j₂ : ZMod 3) :
    star (star (quadVec c j₁) ⬝ᵥ Pi.single (k j₂) (1 : ℂ)) *
      (star (quadVec c j₁) ⬝ᵥ Pi.single (k j₂) (1 : ℂ)) = 1 / 3 := by
  have hfn : fnorm 3 Unit * fnorm 3 Unit = (3 : ℂ)⁻¹ := by
    simpa [Fintype.card_unit] using fnorm_sq (d := 3) (ι := Unit)
  have hdot : star (quadVec c j₁) ⬝ᵥ Pi.single (k j₂) (1 : ℂ) =
      fnorm 3 Unit * star (chi (c * j₂ * j₂ + j₁ * j₂)) := by
    rw [dotProduct, Finset.sum_eq_single (k j₂)]
    · simp [quadVec, star_fnorm]
    · intro s _ hs; simp [hs]
    · simp
  rw [hdot, star_mul', star_fnorm, star_star]
  calc fnorm 3 Unit * chi (c * j₂ * j₂ + j₁ * j₂) *
          (fnorm 3 Unit * star (chi (c * j₂ * j₂ + j₁ * j₂)))
      = (fnorm 3 Unit * fnorm 3 Unit) *
          (star (chi (c * j₂ * j₂ + j₁ * j₂)) * chi (c * j₂ * j₂ + j₁ * j₂)) := by ring
    _ = (3 : ℂ)⁻¹ * 1 := by rw [hfn, star_chi_mul_chi]
    _ = 1 / 3 := by norm_num

private theorem trace_pureProj_quad_quad (c₁ c₂ j₁ j₂ : ZMod 3) :
    star (star (quadVec c₁ j₁) ⬝ᵥ quadVec c₂ j₂) *
      (star (quadVec c₁ j₁) ⬝ᵥ quadVec c₂ j₂) =
      if c₁ = c₂ then (if j₁ = j₂ then 1 else 0) else 1 / 3 := by
  have hfn : fnorm 3 Unit * fnorm 3 Unit = (3 : ℂ)⁻¹ := by
    simpa [Fintype.card_unit] using fnorm_sq (d := 3) (ι := Unit)
  have hquad : star (quadVec c₁ j₁) ⬝ᵥ quadVec c₂ j₂ =
      (3 : ℂ)⁻¹ * ∑ x : ZMod 3, chi ((c₂ - c₁) * x * x + (j₂ - j₁) * x) := by
    rw [dotProduct, sum_k]
    simp only [quadVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', star_fnorm,
      star_chi, k_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc fnorm 3 Unit * chi (-(c₁ * x * x + j₁ * x)) *
            (fnorm 3 Unit * chi (c₂ * x * x + j₂ * x))
        = (fnorm 3 Unit * fnorm 3 Unit) *
            (chi (-(c₁ * x * x + j₁ * x)) * chi (c₂ * x * x + j₂ * x)) := by ring
      _ = (3 : ℂ)⁻¹ * chi ((c₂ - c₁) * x * x + (j₂ - j₁) * x) := by
            rw [hfn, ← chi_add]; congr 2; ring
  rw [hquad]
  by_cases hc : c₁ = c₂
  · subst hc
    rw [ite_eq_left rfl]
    have hsum : ∑ x : ZMod 3, chi ((c₁ - c₁) * x * x + (j₂ - j₁) * x) =
        if j₁ = j₂ then (3 : ℂ) else 0 := by
      have e : ∀ x : ZMod 3, chi ((c₁ - c₁) * x * x + (j₂ - j₁) * x) = chi (x * (j₂ - j₁)) :=
        fun x => by congr 1; ring
      simp_rw [e, sum_chi_mul, sub_eq_zero, eq_comm]
      push_cast; rfl
    rw [hsum]
    split_ifs <;> norm_num
  · rw [ite_eq_right hc]
    have hne : c₂ - c₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
    rw [star_mul', star_inv₀, show star (3 : ℂ) = 3 by simp]
    calc (3 : ℂ)⁻¹ * star (∑ x : ZMod 3, chi ((c₂ - c₁) * x * x + (j₂ - j₁) * x)) *
            ((3 : ℂ)⁻¹ * ∑ x : ZMod 3, chi ((c₂ - c₁) * x * x + (j₂ - j₁) * x))
        = (3 : ℂ)⁻¹ * (3 : ℂ)⁻¹ *
            (star (∑ x : ZMod 3, chi ((c₂ - c₁) * x * x + (j₂ - j₁) * x)) *
              ∑ x : ZMod 3, chi ((c₂ - c₁) * x * x + (j₂ - j₁) * x)) := by ring
      _ = (3 : ℂ)⁻¹ * (3 : ℂ)⁻¹ * 3 := by rw [gauss_sum_sq_three hne (j₂ - j₁)]
      _ = 1 / 3 := by norm_num

/-- Mutual unbiasedness of the 4 single-qutrit stabilizer bases. -/
theorem trace_pureProj_mubVec (m₁ m₂ : Fin 4) (j₁ j₂ : ZMod 3) :
    (pureProj (mubVec m₁ j₁) * pureProj (mubVec m₂ j₂)).trace =
      if m₁ = m₂ then (if j₁ = j₂ then 1 else 0) else 1 / 3 := by
  have htr : (pureProj (mubVec m₁ j₁) * pureProj (mubVec m₂ j₂)).trace =
      star (star (mubVec m₁ j₁) ⬝ᵥ mubVec m₂ j₂) * (star (mubVec m₁ j₁) ⬝ᵥ mubVec m₂ j₂) := by
    rw [trace_mul_pureProj, pureProj_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
    congr 1
    rw [star_dotProduct, dotProduct_comm]
  rw [htr]
  rcases fin_four_cases m₁ with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases m₂ with rfl | rfl | rfl | rfl <;>
    simp only [mubVec, Fin.reduceEq, ↓reduceIte]
  · have hdot : star (Pi.single (k j₁) (1 : ℂ)) ⬝ᵥ Pi.single (k j₂) (1 : ℂ) =
        if j₁ = j₂ then 1 else 0 := by
      rw [dotProduct, Finset.sum_eq_single (k j₁)]
      · by_cases h : j₁ = j₂ <;> simp [h]
      · intro s _ hs; simp [hs]
      · simp
    rw [hdot]; split_ifs <;> simp
  · exact trace_pureProj_single_quad j₁ 0 j₂
  · exact trace_pureProj_single_quad j₁ 1 j₂
  · exact trace_pureProj_single_quad j₁ 2 j₂
  · exact trace_pureProj_quad_single 0 j₁ j₂
  · simpa using trace_pureProj_quad_quad 0 0 j₁ j₂
  · simpa [show (0 : ZMod 3) ≠ 1 by decide] using trace_pureProj_quad_quad 0 1 j₁ j₂
  · simpa [show (0 : ZMod 3) ≠ 2 by decide] using trace_pureProj_quad_quad 0 2 j₁ j₂
  · exact trace_pureProj_quad_single 1 j₁ j₂
  · simpa [show (1 : ZMod 3) ≠ 0 by decide] using trace_pureProj_quad_quad 1 0 j₁ j₂
  · simpa using trace_pureProj_quad_quad 1 1 j₁ j₂
  · simpa [show (1 : ZMod 3) ≠ 2 by decide] using trace_pureProj_quad_quad 1 2 j₁ j₂
  · exact trace_pureProj_quad_single 2 j₁ j₂
  · simpa [show (2 : ZMod 3) ≠ 0 by decide] using trace_pureProj_quad_quad 2 0 j₁ j₂
  · simpa [show (2 : ZMod 3) ≠ 1 by decide] using trace_pureProj_quad_quad 2 1 j₁ j₂
  · simpa using trace_pureProj_quad_quad 2 2 j₁ j₂

/-- The explicit non-Wigner facet witness of `STAB_1^{(3)}`:
`H = Π_{0, 2} + Π_{1, 2} + Π_{2, 0} + Π_{3, 2} - I`. -/
noncomputable def qutritWitness : Op 3 Unit :=
  pureProj (mubVec 0 2) + pureProj (mubVec 1 2) + pureProj (mubVec 2 0) + pureProj (mubVec 3 2) - 1

/-- `qutritWitness` has nonnegative expectation on every single-qutrit stabilizer state. -/
theorem qutritWitness_trace_nonneg_of_mem_stabSet {ρ : Op 3 Unit} (hρ : ρ ∈ stabSet 3 Unit) :
    0 ≤ ((qutritWitness * ρ).trace).re := by
  have hconv : Convex ℝ {X : Op 3 Unit | 0 ≤ ((qutritWitness * X).trace).re} := by
    intro X hX Y hY a b ha hb _
    change 0 ≤ ((qutritWitness * (a • X + b • Y)).trace).re
    simp only [Matrix.mul_add, Matrix.trace_add, ← Complex.coe_smul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    exact add_nonneg (mul_nonneg ha hX) (mul_nonneg hb hY)
  refine convexHull_min ?_ hconv hρ
  intro P hP
  obtain ⟨m, j, rfl⟩ := exists_mub_of_mem_pureStab_qutrit hP
  change 0 ≤ ((qutritWitness * pureProj (mubVec m j)).trace).re
  have htr1 : (pureProj (mubVec m j)).trace = 1 := by
    rw [← mub_unit m j]
    simp [pureProj, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
  simp only [qutritWitness, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_add, trace_pureProj_mubVec, htr1]
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  rcases fin_four_cases m with rfl | rfl | rfl | rfl <;>
    rcases zmod_three_cases j with rfl | rfl | rfl <;>
    (simp [h20, h21, Ne.symm h10, Ne.symm h20]; norm_num)

/-- Explicit real and imaginary parts of `χ(1) = e^{2πi/3}` in `ZMod 3`. -/
private theorem chi_one_three :
    chi (1 : ZMod 3) = ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [chi, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have hval : ((1 : ZMod 3).val : ℕ) = 1 := by decide
  rw [hval]
  have harg : (2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) / ↑(3 : ℕ) : ℂ) =
      ↑(Real.pi - Real.pi / 3) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  rw [show Complex.cos ↑(Real.pi - Real.pi / 3) = ↑(Real.cos (Real.pi - Real.pi / 3)) from
      (Complex.ofReal_cos _).symm,
    show Complex.sin ↑(Real.pi - Real.pi / 3) = ↑(Real.sin (Real.pi - Real.pi / 3)) from
      (Complex.ofReal_sin _).symm,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

private theorem chi_two_three :
    chi (2 : ZMod 3) = ((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have h2 : (2 : ZMod 3) = -(1 : ZMod 3) := by decide
  rw [h2, ← star_chi, chi_one_three, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  ring

/-- **Exact witness violation**: `Re Tr(H · ρ₃) = (3 - 2√3) / 15 < 0`. -/
theorem qutritWitness_trace_rhoQutritBound :
    ((qutritWitness * rhoQutritBound).trace).re = (3 - 2 * Real.sqrt 3) / 15 := by
  have hfn : fnorm 3 Unit * fnorm 3 Unit = (3 : ℂ)⁻¹ := by
    simpa [Fintype.card_unit] using fnorm_sq (d := 3) (ι := Unit)
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have hquad_exp : ∀ (a b c : ℂ),
      star (fnorm 3 Unit • (fun s : Unit → ZMod 3 =>
          if s () = 0 then a else if s () = 1 then b else c)) ⬝ᵥ
        rhoQutritBound *ᵥ (fnorm 3 Unit • (fun s : Unit → ZMod 3 =>
          if s () = 0 then a else if s () = 1 then b else c)) =
      (1 / 30 : ℂ) * (4 * (star a * a) + 4 * (star b * b) + 2 * (star c * c) +
        Complex.I * (star a * c - star c * a - star b * c + star c * b)) := by
    intro a b c
    rw [dotProduct, sum_k, sum_zmod_three]
    simp only [mulVec, dotProduct, sum_k, sum_zmod_three, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul, star_mul', star_fnorm, k_apply, rhoQutritBound_apply,
      h10, h20, h21, Ne.symm h10, Ne.symm h20, Ne.symm h21,
      and_self, and_false, false_and, ↓reduceIte, zero_mul, add_zero, zero_add]
    linear_combination (1 / 10 : ℂ) *
      (4 * (star a * a) + 4 * (star b * b) + 2 * (star c * c) +
        Complex.I * (star a * c - star c * a - star b * c + star c * b)) * hfn
  have h0 : (pureProj (mubVec 0 2) * rhoQutritBound).trace = 2 / 10 := by
    rw [Matrix.trace_mul_comm, trace_mul_pureProj]
    rw [dotProduct, sum_k, sum_zmod_three]
    simp [mubVec, mulVec, dotProduct, Pi.single_apply, k_inj,
      rhoQutritBound_apply, h10, h20, h21, Ne.symm h10, Ne.symm h20, Ne.symm h21]
  have h1_vec : mubVec 1 2 = fnorm 3 Unit • (fun s : Unit → ZMod 3 =>
      if s () = 0 then (1 : ℂ) else if s () = 1 then chi (2 : ZMod 3) else chi (1 : ZMod 3)) := by
    funext s; rw [eq_k s]
    rcases zmod_three_cases (s ()) with h | h | h
    · simp [mubVec, quadVec, h]
    · simp [mubVec, quadVec, h, h10]
    · simp only [mubVec, quadVec, Pi.smul_apply, k_apply, h, h20, h21, ↓reduceIte]
      have h22 : (0 : ZMod 3) * 2 * 2 + 2 * 2 = 1 := by decide
      rw [h22]
  have h2_vec : mubVec 2 0 = fnorm 3 Unit • (fun s : Unit → ZMod 3 =>
      if s () = 0 then (1 : ℂ) else if s () = 1 then chi (1 : ZMod 3) else chi (1 : ZMod 3)) := by
    funext s; rw [eq_k s]
    rcases zmod_three_cases (s ()) with h | h | h
    · simp [mubVec, quadVec, h]
    · simp [mubVec, quadVec, h, h10]
    · simp only [mubVec, quadVec, Pi.smul_apply, k_apply, h, h20, h21, ↓reduceIte]
      have h22 : (1 : ZMod 3) * 2 * 2 + 0 * 2 = 1 := by decide
      rw [h22]
  have h3_vec : mubVec 3 2 = fnorm 3 Unit • (fun s : Unit → ZMod 3 =>
      if s () = 0 then (1 : ℂ) else if s () = 1 then chi (1 : ZMod 3) else (1 : ℂ)) := by
    funext s; rw [eq_k s]
    rcases zmod_three_cases (s ()) with h | h | h
    · simp [mubVec, quadVec, h]
    · simp only [mubVec, quadVec, Pi.smul_apply, k_apply, h, h10, ↓reduceIte]
      have h11 : (2 : ZMod 3) * 1 * 1 + 2 * 1 = 1 := by decide
      rw [h11]
    · simp only [mubVec, quadVec, Pi.smul_apply, k_apply, h, h20, h21, ↓reduceIte]
      have h22 : (2 : ZMod 3) * 2 * 2 + 2 * 2 = 0 := by decide
      rw [h22, chi_zero]
  have hs1 : star (chi (1 : ZMod 3)) = chi (2 : ZMod 3) := by
    rw [star_chi]; congr 1
  have hs2 : star (chi (2 : ZMod 3)) = chi (1 : ZMod 3) := by
    rw [star_chi]; congr 1
  have hmul : chi (2 : ZMod 3) * chi (1 : ZMod 3) = 1 := by
    rw [← chi_add]; simp [show (2 : ZMod 3) + 1 = 0 by decide]
  have hmul' : chi (1 : ZMod 3) * chi (2 : ZMod 3) = 1 := by rw [mul_comm, hmul]
  have hsq1 : chi (1 : ZMod 3) * chi (1 : ZMod 3) = chi (2 : ZMod 3) := by
    rw [← chi_add]; rfl
  have hsq2 : chi (2 : ZMod 3) * chi (2 : ZMod 3) = chi (1 : ZMod 3) := by
    rw [← chi_add]; congr 1
  have h1 : (pureProj (mubVec 1 2) * rhoQutritBound).trace =
      (1 / 30 : ℂ) * (10 + 2 * (Complex.I * (chi (1 : ZMod 3) - chi (2 : ZMod 3)))) := by
    rw [Matrix.trace_mul_comm, trace_mul_pureProj, h1_vec, hquad_exp]
    rw [star_one, hs1, hs2, mul_one, one_mul, hmul, hmul', hsq1, hsq2]
    ring
  have h2 : (pureProj (mubVec 2 0) * rhoQutritBound).trace =
      (1 / 30 : ℂ) * (10 + Complex.I * (chi (1 : ZMod 3) - chi (2 : ZMod 3))) := by
    rw [Matrix.trace_mul_comm, trace_mul_pureProj, h2_vec, hquad_exp]
    rw [star_one, hs1, mul_one, one_mul, hmul]
    ring
  have h3 : (pureProj (mubVec 3 2) * rhoQutritBound).trace =
      (1 / 30 : ℂ) * (10 + Complex.I * (chi (1 : ZMod 3) - chi (2 : ZMod 3))) := by
    rw [Matrix.trace_mul_comm, trace_mul_pureProj, h3_vec, hquad_exp]
    rw [star_one, hs1, mul_one, one_mul, hmul]
    ring
  have hdiff : Complex.I * (chi (1 : ZMod 3) - chi (2 : ZMod 3)) = -((Real.sqrt 3 : ℝ) : ℂ) := by
    rw [chi_one_three, chi_two_three]
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((Real.sqrt 3 : ℝ) : ℂ) * hI2
  have htot : (qutritWitness * rhoQutritBound).trace =
      (((3 - 2 * Real.sqrt 3) / 15 : ℝ) : ℂ) := by
    simp only [qutritWitness, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_add, h0, h1, h2, h3, isState_rhoQutritBound.2, hdiff]
    push_cast
    ring
  rw [htot, Complex.ofReal_re]

/-- **`rhoQutritBound` is not a stabilizer state**: `ρ₃ ∉ STAB_1^{(3)}`. -/
theorem rhoQutritBound_not_mem_stabSet : rhoQutritBound ∉ stabSet 3 Unit := by
  intro hS
  have hge := qutritWitness_trace_nonneg_of_mem_stabSet hS
  rw [qutritWitness_trace_rhoQutritBound] at hge
  have hsq : (2 * Real.sqrt 3) ^ 2 = 12 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

/-- **Strict inclusion on a single qutrit (`STAB_1^{(3)} ⊊ B_1^{(3)}`)**: in sharp contrast to
qubits (`BoundMagic.boundSet_unit_eq_stabSet`), the single-qutrit set `B_1^{(3)}` already
strictly contains the stabilizer polytope `STAB_1^{(3)}`. -/
theorem stabSet_ssubset_boundSet_qutrit : stabSet 3 Unit ⊂ boundSet 3 Unit :=
  Set.ssubset_iff_subset_ne.2
    ⟨stabSet_subset_boundSet,
     fun h => rhoQutritBound_not_mem_stabSet (h ▸ rhoQutritBound_mem_boundSet)⟩

/-- Explicit `n`-qutrit Wigner-positive bound-magic state on any nonempty finite register `ι`:
`rhoQutritBound` on one chosen wire tensored with `|0⟩` on the remaining wires. -/
noncomputable def rhoQutritBoundAll (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Op 3 ι :=
  let i : ι := Classical.arbitrary ι
  let e : Unit ⊕ {j : ι // j ≠ i} ≃ ι :=
    (Equiv.sumComm Unit {j : ι // j ≠ i}).trans (splitEquiv i).symm
  relabelMat 3 e * tensorOp rhoQutritBound (zeroState 3 {j : ι // j ≠ i}) * (relabelMat 3 e)ᴴ

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem rhoQutritBoundAll_mem_boundSet : rhoQutritBoundAll ι ∈ boundSet 3 ι := by
  dsimp only [rhoQutritBoundAll]
  exact relabel_mem_boundSet _ (tensorOp_zeroState_mem_boundSet rhoQutritBound_mem_boundSet)

theorem isState_rhoQutritBoundAll : IsState (rhoQutritBoundAll ι) := by
  dsimp only [rhoQutritBoundAll]
  exact (isState_rhoQutritBound.tensorOp isState_zeroState).conj (conjTranspose_relabelMat_mul _)

theorem rhoQutritBoundAll_not_mem_stabSet : rhoQutritBoundAll ι ∉ stabSet 3 ι := by
  intro hS
  let i : ι := Classical.arbitrary ι
  let e : Unit ⊕ {j : ι // j ≠ i} ≃ ι :=
    (Equiv.sumComm Unit {j : ι // j ≠ i}).trans (splitEquiv i).symm
  have hrel : relabelMat 3 e.symm * rhoQutritBoundAll ι * (relabelMat 3 e.symm)ᴴ ∈
      stabSet 3 (Unit ⊕ {j : ι // j ≠ i}) := by
    let relLin : Op 3 ι →ₗ[ℝ] Op 3 (Unit ⊕ {j : ι // j ≠ i}) := conjLin (relabelMat 3 e.symm)
    have hmem : relLin (rhoQutritBoundAll ι) ∈ relLin '' stabSet 3 ι := ⟨_, hS, rfl⟩
    rw [stabSet, LinearMap.image_convexHull] at hmem
    refine convexHull_mono ?_ hmem
    rintro _ ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    refine ⟨relabelMat 3 e.symm * U * (relabelMat 3 e.symm)ᴴ, hU.relabel e.symm, ?_⟩
    change relabelMat 3 e.symm * (U * zeroState 3 ι * Uᴴ) * (relabelMat 3 e.symm)ᴴ = _
    rw [← zeroState_eq_relabel e.symm]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (relabelMat 3 e.symm)ᴴ (relabelMat 3 e.symm),
      conjTranspose_relabelMat_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (relabelMat 3 e.symm)ᴴ (relabelMat 3 e.symm),
      conjTranspose_relabelMat_mul, Matrix.one_mul]
  have hcancel : relabelMat 3 e.symm * rhoQutritBoundAll ι * (relabelMat 3 e.symm)ᴴ =
      tensorOp rhoQutritBound (zeroState 3 {j : ι // j ≠ i}) := by
    dsimp only [rhoQutritBoundAll]
    rw [← conjTranspose_relabelMat e]
    simp only [conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (relabelMat 3 e)ᴴ (relabelMat 3 e), conjTranspose_relabelMat_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [hcancel] at hrel
  have hpt : partialTrace (tensorOp rhoQutritBound (zeroState 3 {j : ι // j ≠ i})) ∈
      stabSet 3 Unit :=
    partialTrace_mem_stabSet_unit (by decide) (by decide) hrel
  have hpt_eq : partialTrace (tensorOp rhoQutritBound (zeroState 3 {j : ι // j ≠ i})) =
      rhoQutritBound := by
    ext a a'
    simp only [partialTrace, Matrix.of_apply, tensorOp_apply, elim_comp_inl, elim_comp_inr,
      ← Finset.mul_sum]
    have htr : ∑ b : {j : ι // j ≠ i} → ZMod 3, zeroState 3 {j : ι // j ≠ i} b b = 1 :=
      isState_zeroState.2
    rw [htr, mul_one]
  rw [hpt_eq] at hpt
  exact rhoQutritBound_not_mem_stabSet hpt

/-- **Strict inclusion `STAB_n^{(3)} ⊊ B_n^{(3)}` on every nonempty register of qutrits
(`n ≥ 1`)**. -/
theorem stabSet_ssubset_boundSet_qutrit_all : stabSet 3 ι ⊂ boundSet 3 ι :=
  Set.ssubset_iff_subset_ne.2
    ⟨stabSet_subset_boundSet,
     fun h => rhoQutritBoundAll_not_mem_stabSet (h ▸ rhoQutritBoundAll_mem_boundSet)⟩

/-- **Unified strict inclusion `STAB_n^{(d)} ⊊ B_n^{(d)}` for every odd dimension `d ≥ 3` (prime
or composite) and every nonempty register `ι` (`n ≥ 1`)**: in contrast to qubits (where
`B_1 = STAB_1`), `B_n^{(d)}` strictly contains `STAB_n^{(d)}` already at `n = 1` for every odd
`d ≥ 3` — witnessed by Wigner-positive bound magic for `d = 3`, and by Wigner-negative states in
`B_n^{(d)}` separated from `STAB_n^{(d)}` via Gross's discrete Hudson theorem for odd `d ≥ 5`. -/
theorem stabSet_ssubset_boundSet_odd_all {d : ℕ} [NeZero d] (hodd : Odd d) (h3 : 3 ≤ d) :
    stabSet d ι ⊂ boundSet d ι := by
  by_cases h5 : 5 ≤ d
  · refine Set.ssubset_iff_subset_ne.2 ⟨stabSet_subset_boundSet, fun hEq => ?_⟩
    obtain ⟨ρ, hρB, u, hneg⟩ := (exists_wigner_neg_mem_boundSet_iff (ι := ι) hodd h3).2 h5
    have hnonneg := wigner_nonneg_of_mem_stabSet hodd (hEq ▸ hρB) u
    exact not_lt.2 (Complex.le_def.1 hnonneg).1 hneg
  · have hd3 : d = 3 := by
      obtain ⟨k, rfl⟩ := hodd
      omega
    subst hd3
    exact stabSet_ssubset_boundSet_qutrit_all

/-- **Explicit Wigner-positive qutrit bound magic for every `n ≥ 1`** (asymptotic): on every
nonempty finite register `ι` of qutrits, `rhoQutritBoundAll ι` is a non-stabilizer density matrix
whose discrete Wigner function is nonnegative everywhere, yet no stabilizer protocol on any number
of copies can distill it to any multi-qutrit pure non-stabilizer state `ψ` on any finite register
`κ` (there is a uniform fidelity gap `ε > 0`). -/
theorem qutrit_bound_magic_every_n {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsState (rhoQutritBoundAll ι) ∧
      rhoQutritBoundAll ι ∉ stabSet 3 ι ∧
      (∀ u : Lab 3 ι, 0 ≤ wigner (rhoQutritBoundAll ι) u) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ψ : (κ → ZMod 3) → ℂ),
        star ψ ⬝ᵥ ψ = 1 → pureProj ψ ∉ pureStab 3 κ →
        ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op 3 κ, Reach (rhoQutritBoundAll ι) κ X →
          (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re :=
  ⟨isState_rhoQutritBoundAll,
   rhoQutritBoundAll_not_mem_stabSet,
   fun u => wigner_nonneg_of_mem_boundSet_three rhoQutritBoundAll_mem_boundSet u,
   fun _ _ _ _ hψ hns =>
     Reach.exists_fidelity_gap_of_not_pureStab (by decide) (by decide)
       rhoQutritBoundAll_mem_boundSet hψ hns⟩

/-- **Explicit Wigner-positive qutrit bound magic for every `n ≥ 1`** (exact): no stabilizer
protocol on copies of `rhoQutritBoundAll ι` outputs a positive multiple of any multi-qutrit pure
non-stabilizer state `|ψ⟩⟨ψ|`. -/
theorem qutrit_bound_magic_exact_every_n {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsState (rhoQutritBoundAll ι) ∧
      rhoQutritBoundAll ι ∉ stabSet 3 ι ∧
      (∀ u : Lab 3 ι, 0 ≤ wigner (rhoQutritBoundAll ι) u) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (X : Op 3 κ),
        Reach (rhoQutritBoundAll ι) κ X →
        ∀ ψ : (κ → ZMod 3) → ℂ, star ψ ⬝ᵥ ψ = 1 → pureProj ψ ∉ pureStab 3 κ →
          ∀ c : ℝ, 0 < c → X ≠ (c : ℂ) • pureProj ψ := by
  refine ⟨isState_rhoQutritBoundAll, rhoQutritBoundAll_not_mem_stabSet,
    fun u => wigner_nonneg_of_mem_boundSet_three rhoQutritBoundAll_mem_boundSet u,
    fun κ _ _ X hX ψ hψ hns c hc hEq => ?_⟩
  obtain ⟨ε, hε, hgap⟩ :=
    Reach.exists_fidelity_gap_of_not_pureStab (by decide) (by decide)
      (rhoQutritBoundAll_mem_boundSet (ι := ι)) hψ hns
  have hle := hgap X hX
  rw [hEq, smul_mulVec, dotProduct_smul, pureProj_mulVec, hψ, one_smul, smul_eq_mul,
    hψ, mul_one, Complex.ofReal_re, trace_smul] at hle
  have htr : (pureProj ψ).trace = 1 := by
    rw [← hψ]; simp [pureProj, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
  rw [htr, smul_eq_mul, mul_one, Complex.ofReal_re] at hle
  nlinarith

end QutritBoundMagic

/-! ### Forward VFGE no-distillation theorem with explicit fidelity gap (all odd `d`, all `n`) -/

section VFGEForward

variable {d : ℕ} [NeZero d] {ι κ κ' μ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] [Fintype μ] [DecidableEq μ]

/-- Multiplicativity of the discrete Wigner function under tensor products at arbitrary
phase-space points. -/
theorem wigner_tensorOp (A : Op d ι) (B : Op d κ) (u : Lab d (ι ⊕ κ)) :
    wigner (tensorOp A B) u = wigner A (leftLab u) * wigner B (rightLab u) := by
  rw [wigner_conj_weyl (tensorOp A B), wigner_conj_weyl A, wigner_conj_weyl B]
  conv_lhs => rw [← joinLab_left_right u]
  rw [weyl_joinLab, conjTranspose_tensorOp, tensorOp_mul, tensorOp_mul, wigner_tensorOp_zero]

/-- Relabelling qudits transports the discrete Wigner function by `relabelLab e.symm`. -/
theorem wigner_relabel (e : κ ≃ κ') (ρ : Op d κ) (u : Lab d κ') :
    wigner (relabelMat d e * ρ * (relabelMat d e)ᴴ) u = wigner ρ (relabelLab e.symm u) := by
  rw [wigner_conj_weyl, wigner_conj_weyl ρ]
  have hw : weyl u = relabelMat d e * weyl (relabelLab e.symm u) * (relabelMat d e)ᴴ := by
    rw [relabelMat_mul_weyl, relabelLab_symm']
  have hconj : (weyl u)ᴴ * (relabelMat d e * ρ * (relabelMat d e)ᴴ) * weyl u =
      relabelMat d e * ((weyl (relabelLab e.symm u))ᴴ * ρ * weyl (relabelLab e.symm u)) *
        (relabelMat d e)ᴴ := by
    conv_lhs => rw [hw]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (relabelMat d e)ᴴ (relabelMat d e), conjTranspose_relabelMat_mul,
      Matrix.one_mul, ← Matrix.mul_assoc (relabelMat d e)ᴴ (relabelMat d e),
      conjTranspose_relabelMat_mul, Matrix.one_mul]
  rw [hconj, wigner_relabel_zero]

omit [NeZero d] [DecidableEq ι] [DecidableEq κ] in
private theorem parity_tensorOp :
    (parity : Op d (ι ⊕ κ)) = tensorOp (parity : Op d ι) (parity : Op d κ) := by
  ext c c'
  simp only [parity, tensorOp_apply, Matrix.of_apply]
  have hiff : c = -c' ↔ (c ∘ Sum.inl = -(c' ∘ Sum.inl) ∧ c ∘ Sum.inr = -(c' ∘ Sum.inr)) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext x
      cases x with
      | inl i => exact congrFun h1 i
      | inr j => exact congrFun h2 j
  by_cases h1 : c ∘ Sum.inl = -(c' ∘ Sum.inl) <;>
    by_cases h2 : c ∘ Sum.inr = -(c' ∘ Sum.inr) <;>
    simp [hiff, h1, h2]

/-- Tensor factorization of Gross's phase-point operators: `A_{(u, v)} = A_u ⊗ A_v`. -/
theorem phasePoint_joinLab (u : Lab d ι) (v : Lab d κ) :
    phasePoint (joinLab u v) = tensorOp (phasePoint u) (phasePoint v) := by
  rw [phasePoint, phasePoint, phasePoint, weyl_joinLab, parity_tensorOp, conjTranspose_tensorOp,
    tensorOp_mul, tensorOp_mul]

/-- Summing phase-point operators over `Z`-shifts recovers the computational-basis projector
`|s⟩⟨s|` scaled by `d^|μ|` (odd `d`). -/
theorem sum_phasePoint_snd (hodd : Odd d) (s : μ → ZMod d) :
    ∑ b : μ → ZMod d, phasePoint (s, b) =
      ((d : ℂ) ^ Fintype.card μ) • Matrix.single s s (1 : ℂ) := by
  obtain ⟨t, ht⟩ := (isUnit_two_of_odd hodd).exists_right_inv
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, phasePoint, weyl_conj_apply,
    parity, Matrix.of_apply, smul_eq_mul]
  rw [← Finset.sum_mul, sum_chi_dotProduct]
  have hiff : (x - y = 0 ∧ x - s = -(y - s)) ↔ (s = x ∧ s = y) := by
    constructor
    · rintro ⟨hxy, hxs⟩
      have heq : x = y := sub_eq_zero.1 hxy
      subst heq
      have h2 : (2 : ZMod d) • (x - s) = 0 := by
        funext i
        have hi := congrFun hxs i
        change x i - s i = -(x i - s i) at hi
        change 2 * (x i - s i) = 0
        linear_combination hi
      have ht2 := congrArg (t • ·) h2
      rw [smul_smul, mul_comm t 2, ht, one_smul, smul_zero] at ht2
      have hx : x = s := sub_eq_zero.1 ht2
      exact ⟨hx.symm, hx.symm⟩
    · rintro ⟨rfl, rfl⟩
      simp
  by_cases h : s = x ∧ s = y
  · have h' := hiff.2 h
    rw [ite_eq_left h'.1, ite_eq_left h'.2, ite_eq_left h, mul_one]
  · have h' : ¬ (x - y = 0 ∧ x - s = -(y - s)) := mt hiff.1 h
    rw [ite_eq_right h, mul_zero]
    by_cases hxy : x - y = 0
    · have hxs : x - s ≠ -(y - s) := fun hxs => h' ⟨hxy, hxs⟩
      rw [ite_eq_right hxs, mul_zero]
    · rw [ite_eq_right hxy, zero_mul]

/-- **Discrete Wigner marginal under computational-basis measurement with postselection** (odd
`d`): measuring register `μ` in outcome `s` sums the discrete Wigner function over all `Z`-shifts
`b` on `μ`. -/
theorem wigner_measure (hodd : Odd d) (X : Op d (κ ⊕ μ)) (s : μ → ZMod d) (u : Lab d κ) :
    wigner ((embed κ s)ᴴ * X * embed κ s) u =
      ∑ b : μ → ZMod d, wigner X (joinLab u (s, b)) := by
  have hdμ : (d : ℂ) ^ Fintype.card μ ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  have htr : (tensorOp (phasePoint u) (Matrix.single s s (1 : ℂ)) * X).trace =
      (phasePoint u * ((embed κ s)ᴴ * X * embed κ s)).trace := by
    have hent : ∀ a a' : κ → ZMod d,
        ((embed κ s)ᴴ * X * embed κ s) a' a = X (Sum.elim a' s) (Sum.elim a s) := fun a a' => by
      simp only [Matrix.mul_apply, conjTranspose_apply, embed_apply]
      rw [Finset.sum_eq_single (Sum.elim a s)]
      · rw [Finset.sum_eq_single (Sum.elim a' s)]
        · simp
        · intro c _ hc; simp [hc]
        · simp
      · intro c _ hc; simp [hc]
      · simp
    rw [Matrix.trace, Matrix.trace]
    rw [sum_config]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single s]
    · rw [diag_apply, diag_apply, Matrix.mul_apply, Matrix.mul_apply, sum_config]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single s]
      · rw [tensorOp_apply, elim_comp_inl, elim_comp_inl, elim_comp_inr, Matrix.single_apply,
          ite_eq_left ⟨rfl, rfl⟩, mul_one, hent]
      · intro b _ hb
        rw [tensorOp_apply, elim_comp_inr, Matrix.single_apply, ite_eq_right (fun h => hb h.2.symm),
          mul_zero, zero_mul]
      · simp
    · intro b _ hb
      rw [diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [tensorOp_apply, elim_comp_inr, Matrix.single_apply, ite_eq_right (fun h => hb h.1.symm),
        mul_zero, zero_mul]
    · simp
  simp only [wigner, ← Finset.sum_div, ← Matrix.trace_sum, ← Matrix.sum_mul, phasePoint_joinLab,
    ← tensorOp_sum_right, sum_phasePoint_snd hodd, tensorOp_smul_right, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Fintype.card_sum, pow_add, htr]
  field_simp

/-- **Stabilizer operations preserve Wigner positivity** (Veitch–Ferrie–Gross–Emerson, New J.
Phys. 14, 113011 (2012), arXiv:1201.1256, Theorem 2, for every odd `d` — prime or composite — and
every multi-qudit stabilizer protocol with postselection): if `0 ≤ wigner ρ₀ u` for every `u`,
then `0 ≤ wigner X u` for every `X` reachable from copies of `ρ₀` by stabilizer operations. -/
theorem Reach.wigner_nonneg (hodd : Odd d) {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]
    {ρ₀ : Op d ι₀} (h₀ : ∀ u : Lab d ι₀, 0 ≤ wigner ρ₀ u)
    {κ : Type} [Fintype κ] [DecidableEq κ] {X : Op d κ} (hX : Reach ρ₀ κ X) :
    ∀ u : Lab d κ, 0 ≤ wigner X u := by
  induction hX with
  | input => exact h₀
  | prepare κ => exact wigner_zeroState_nonneg hodd
  | tensor _ _ ihX ihY =>
    intro u
    rw [wigner_tensorOp]
    exact mul_nonneg (ihX _) (ihY _)
  | clifford hU _ ih =>
    intro u
    obtain ⟨w, hw⟩ := wigner_conj_clifford hodd hU _ u
    rw [hw]
    exact ih w
  | measure s _ ih =>
    intro u
    rw [wigner_measure hodd]
    exact Finset.sum_nonneg fun b _ => ih _
  | relabel e _ ih =>
    intro u
    rw [wigner_relabel]
    exact ih _
  | @add κ _ _ X Y _ _ ihX ihY =>
    intro u
    have hlin : wigner (X + Y) u = wigner X u + wigner Y u := by
      rw [wigner, wigner, wigner, Matrix.mul_add, Matrix.trace_add, add_div]
    rw [hlin]
    exact add_nonneg (ihX u) (ihY u)
  | @smul κ _ _ X c hc _ ih =>
    intro u
    have hlin : wigner ((c : ℂ) • X) u = (c : ℂ) * wigner X u := by
      rw [wigner, wigner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
    rw [hlin]
    exact mul_nonneg (Complex.zero_le_real.2 hc) (ih u)

/-- Stabilizer operations preserve positive semidefiniteness. -/
theorem Reach.posSemidef {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : Op d ι₀}
    (h₀ : ρ₀.PosSemidef) {κ : Type} [Fintype κ] [DecidableEq κ] {X : Op d κ}
    (hX : Reach ρ₀ κ X) : X.PosSemidef := by
  induction hX with
  | input => exact h₀
  | prepare κ => exact isState_zeroState.1
  | tensor _ _ ihX ihY => exact posSemidef_tensorOp ihX ihY
  | clifford _ _ ih => exact ih.mul_mul_conjTranspose_same _
  | measure _ _ ih => exact ih.conjTranspose_mul_mul_same _
  | relabel _ _ ih => exact ih.mul_mul_conjTranspose_same _
  | add _ _ ihX ihY => exact ihX.add ihY
  | smul hc _ ih => exact ih.smul (Complex.zero_le_real.2 hc)

omit [NeZero d] [DecidableEq ι] in
private theorem parity_conjTranspose : (parity : Op d ι)ᴴ = parity := by
  ext s t
  simp only [conjTranspose_apply, parity, Matrix.of_apply]
  have hiff : t = -s ↔ s = -t := ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
  by_cases h : s = -t <;> simp [h, hiff]

private theorem parity_mul_self : (parity : Op d ι) * parity = 1 := by
  ext s t
  simp only [Matrix.mul_apply, parity, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (-s)]
  · by_cases h : s = t
    · subst h; simp
    · have h' : -s ≠ -t := fun e => h (neg_injective e)
      simp [h, h']
  · intro x _ hx
    have : s ≠ -x := fun e => hx (by rw [e, neg_neg])
    simp [this]
  · simp

/-- Phase-point operators are Hermitian: `A_u† = A_u`. -/
theorem phasePoint_conjTranspose (u : Lab d ι) : (phasePoint u)ᴴ = phasePoint u := by
  rw [phasePoint, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    parity_conjTranspose, Matrix.mul_assoc]

/-- Phase-point operators are involutory: `A_u² = 1`. -/
theorem phasePoint_mul_self (u : Lab d ι) : phasePoint u * phasePoint u = 1 := by
  rw [phasePoint]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (weyl u)ᴴ (weyl u), conjTranspose_mul_weyl, Matrix.one_mul,
    ← Matrix.mul_assoc parity parity, parity_mul_self, Matrix.one_mul, weyl_mul_conjTranspose]

/-- **Quantitative fidelity ceiling against any Wigner-negative pure target**: if `X` is positive
semidefinite with `0 ≤ (wigner X u).re`, and `ψ` is a unit vector with
`(wigner (pureProj ψ) u).re < 0`, then setting `λ = -d^|κ| (wigner (pureProj ψ) u).re > 0` gives
`Re ⟨ψ|X|ψ⟩ ≤ (1 - λ² / (λ² + 2λ + 4)) Tr X`. -/
theorem re_fidelity_le_of_wigner_nonneg_of_wigner_neg {X : Op d κ} (hX : X.PosSemidef)
    {u : Lab d κ} (hW : 0 ≤ (wigner X u).re) {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hneg : (wigner (pureProj ψ) u).re < 0) :
    let lam : ℝ := -((d : ℝ) ^ Fintype.card κ * (wigner (pureProj ψ) u).re)
    (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - lam ^ 2 / (lam ^ 2 + 2 * lam + 4)) * X.trace.re := by
  intro lam
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ Fintype.card κ :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))) _
  have hlam : 0 < lam := by
    have hmul : (d : ℝ) ^ Fintype.card κ * (wigner (pureProj ψ) u).re < 0 :=
      mul_neg_of_pos_of_neg hd_pos hneg
    linarith
  have hdC : (d : ℂ) ^ Fintype.card κ = (((d : ℝ) ^ Fintype.card κ : ℝ) : ℂ) := by
    push_cast; rfl
  have hA_tr : ∀ M : Op d κ, (phasePoint u * M).trace.re =
      (d : ℝ) ^ Fintype.card κ * (wigner M u).re := fun M => by
    rw [wigner, hdC, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal]
    field_simp
  have hAX_nonneg : 0 ≤ (phasePoint u * X).trace.re := by
    rw [hA_tr]; exact mul_nonneg hd_pos.le hW
  have hAψ_re : (star ψ ⬝ᵥ phasePoint u *ᵥ ψ).re = -lam := by
    have h1 := hA_tr (pureProj ψ)
    rw [trace_mul_pureProj] at h1
    rw [h1]
    simp only [lam, neg_neg]
  have hA_herm : ∀ x y : (κ → ZMod d) → ℂ,
      star (phasePoint u *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ phasePoint u *ᵥ y := fun x y => by
    rw [star_mulVec, phasePoint_conjTranspose, ← dotProduct_mulVec]
  have hA_norm : ∀ x : (κ → ZMod d) → ℂ,
      star (phasePoint u *ᵥ x) ⬝ᵥ (phasePoint u *ᵥ x) = star x ⬝ᵥ x := fun x => by
    rw [hA_herm, mulVec_mulVec, phasePoint_mul_self, one_mulVec]
  have hsq_nonneg : ∀ z : (κ → ZMod d) → ℂ, 0 ≤ (star z ⬝ᵥ z).re := fun z => by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_nonneg fun s _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  have hre_star : ∀ z : ℂ, (star z).re = z.re := fun z => Complex.conj_re z
  have hstar_dot : ∀ x y : (κ → ZMod d) → ℂ, star x ⬝ᵥ y = star (star y ⬝ᵥ x) := fun x y => by
    rw [star_dotProduct]
  have hvec_bound : ∀ v : (κ → ZMod d) → ℂ,
      (star v ⬝ᵥ phasePoint u *ᵥ v).re ≤
        -(lam / 2 + 1 + 2 / lam) * ‖star ψ ⬝ᵥ v‖ ^ 2 + (1 + 2 / lam) * (star v ⬝ᵥ v).re := by
    intro v
    set α : ℂ := star ψ ⬝ᵥ v
    set w : (κ → ZMod d) → ℂ := v - α • ψ
    have hv_eq : v = α • ψ + w := by simp [w]
    have hψw : star ψ ⬝ᵥ w = 0 := by
      simp only [w, dotProduct_sub, dotProduct_smul, hψ, smul_eq_mul, mul_one, α, sub_self]
    have hwψ : star w ⬝ᵥ ψ = 0 := by
      rw [hstar_dot, hψw, star_zero]
    have hv_norm : (star v ⬝ᵥ v).re = ‖α‖ ^ 2 + (star w ⬝ᵥ w).re := by
      have h1 : star v ⬝ᵥ v = star α * α + star w ⬝ᵥ w := by
        conv_lhs => rw [hv_eq]
        rw [star_add, star_smul, add_dotProduct, dotProduct_add (star α • star ψ),
          dotProduct_add (star w), smul_dotProduct, dotProduct_smul, dotProduct_smul,
          smul_dotProduct, hψ, hψw, hwψ]
        simp
      rw [h1, Complex.add_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hAw_le : (star w ⬝ᵥ phasePoint u *ᵥ w).re ≤ (star w ⬝ᵥ w).re := by
      have hz := hsq_nonneg (w - phasePoint u *ᵥ w)
      have h1 : star (w - phasePoint u *ᵥ w) ⬝ᵥ (w - phasePoint u *ᵥ w) =
          2 * (star w ⬝ᵥ w) - star w ⬝ᵥ phasePoint u *ᵥ w -
            star (star w ⬝ᵥ phasePoint u *ᵥ w) := by
        have hst : star (phasePoint u *ᵥ w) ⬝ᵥ w = star (star w ⬝ᵥ phasePoint u *ᵥ w) :=
          hstar_dot (phasePoint u *ᵥ w) w
        rw [star_sub, sub_dotProduct, dotProduct_sub (star w),
          dotProduct_sub (star (phasePoint u *ᵥ w)), hA_norm, hst]
        ring
      rw [h1, Complex.sub_re, Complex.sub_re, hre_star,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul] at hz
      linarith
    have hcross_le : 2 * (star α * (star ψ ⬝ᵥ phasePoint u *ᵥ w)).re ≤
        (lam / 2) * ‖α‖ ^ 2 + (2 / lam) * (star w ⬝ᵥ w).re := by
      set c : ℂ := ((lam / 2 : ℝ) : ℂ) * α
      have hz := hsq_nonneg (c • (phasePoint u *ᵥ ψ) - w)
      have h1 : star (c • (phasePoint u *ᵥ ψ) - w) ⬝ᵥ (c • (phasePoint u *ᵥ ψ) - w) =
          star c * c - star c * (star ψ ⬝ᵥ phasePoint u *ᵥ w) -
            c * star (star ψ ⬝ᵥ phasePoint u *ᵥ w) + star w ⬝ᵥ w := by
        have hwA : star w ⬝ᵥ phasePoint u *ᵥ ψ = star (star ψ ⬝ᵥ phasePoint u *ᵥ w) := by
          rw [← hA_herm, hstar_dot]
        rw [star_sub, star_smul, sub_dotProduct,
          dotProduct_sub (star c • star (phasePoint u *ᵥ ψ)), dotProduct_sub (star w),
          smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hA_norm, hψ,
          hA_herm, hwA]
        simp only [smul_eq_mul, mul_one]
        ring
      have hre1 : (star (c • (phasePoint u *ᵥ ψ) - w) ⬝ᵥ (c • (phasePoint u *ᵥ ψ) - w)).re =
          (lam / 2) ^ 2 * ‖α‖ ^ 2 - lam * (star α * (star ψ ⬝ᵥ phasePoint u *ᵥ w)).re +
            (star w ⬝ᵥ w).re := by
        rw [h1, Complex.add_re, Complex.sub_re, Complex.sub_re]
        have hcc : (star c * c).re = (lam / 2) ^ 2 * ‖α‖ ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          simp only [c, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith : 0 ≤ lam / 2), mul_pow]
        have hcr1 : (star c * (star ψ ⬝ᵥ phasePoint u *ᵥ w)).re =
            (lam / 2) * (star α * (star ψ ⬝ᵥ phasePoint u *ᵥ w)).re := by
          simp only [c, star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc,
            Complex.re_ofReal_mul]
        have hcr2 : (c * star (star ψ ⬝ᵥ phasePoint u *ᵥ w)).re =
            (lam / 2) * (star α * (star ψ ⬝ᵥ phasePoint u *ᵥ w)).re := by
          have hst : c * star (star ψ ⬝ᵥ phasePoint u *ᵥ w) =
              star (star c * (star ψ ⬝ᵥ phasePoint u *ᵥ w)) := by
            rw [star_mul', star_star, mul_comm]
          rw [hst, hre_star, hcr1]
        rw [hcc, hcr1, hcr2]
        ring
      rw [hre1] at hz
      have hmul := mul_nonneg (by positivity : 0 ≤ 2 / lam) hz
      have hsimp : 2 / lam * ((lam / 2) ^ 2 * ‖α‖ ^ 2 -
            lam * (star α * (star ψ ⬝ᵥ phasePoint u *ᵥ w)).re + (star w ⬝ᵥ w).re) =
          (lam / 2) * ‖α‖ ^ 2 - 2 * (star α * (star ψ ⬝ᵥ phasePoint u *ᵥ w)).re +
            (2 / lam) * (star w ⬝ᵥ w).re := by
        field_simp
      linarith
    have hAv_re : (star v ⬝ᵥ phasePoint u *ᵥ v).re =
        -lam * ‖α‖ ^ 2 + 2 * (star α * (star ψ ⬝ᵥ phasePoint u *ᵥ w)).re +
          (star w ⬝ᵥ phasePoint u *ᵥ w).re := by
      have h1 : star v ⬝ᵥ phasePoint u *ᵥ v =
          (star α * α) * (star ψ ⬝ᵥ phasePoint u *ᵥ ψ) +
            star α * (star ψ ⬝ᵥ phasePoint u *ᵥ w) +
            star (star α * (star ψ ⬝ᵥ phasePoint u *ᵥ w)) +
            star w ⬝ᵥ phasePoint u *ᵥ w := by
        have hwA : star w ⬝ᵥ phasePoint u *ᵥ ψ = star (star ψ ⬝ᵥ phasePoint u *ᵥ w) := by
          rw [← hA_herm, hstar_dot]
        conv_lhs => rw [hv_eq]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul, add_dotProduct,
          dotProduct_add (star α • star ψ), dotProduct_add (star w), smul_dotProduct,
          dotProduct_smul, dotProduct_smul, smul_dotProduct, hwA]
        simp only [smul_eq_mul, star_mul', star_star]
        ring
      have hα2 : ((star α * α) * (star ψ ⬝ᵥ phasePoint u *ᵥ ψ)).re = -lam * ‖α‖ ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul,
          hAψ_re]
        ring
      rw [h1, Complex.add_re, Complex.add_re, Complex.add_re, hre_star, hα2]
      ring
    have hvn := congrArg ((1 + 2 / lam) * ·) hv_norm
    linarith
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  have hsum_AX : (phasePoint u * ∑ j : Fin m, vecMulVec (v j) (star (v j))).trace.re =
      ∑ j : Fin m, (star (v j) ⬝ᵥ phasePoint u *ᵥ v j).re := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pureProj, trace_mul_pureProj]
  have hsum_fid : (star ψ ⬝ᵥ (∑ j : Fin m, vecMulVec (v j) (star (v j))) *ᵥ ψ).re =
      ∑ j : Fin m, ‖star ψ ⬝ᵥ v j‖ ^ 2 := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pureProj, pureProj_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hstar_dot (v j) ψ, mul_comm, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsum_tr : (∑ j : Fin m, vecMulVec (v j) (star (v j))).trace.re =
      ∑ j : Fin m, (star (v j) ⬝ᵥ v j).re := by
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.trace, diag_apply, vecMulVec_apply, dotProduct, Pi.star_apply,
      Complex.re_sum, mul_comm]
  have htot : 0 ≤ -(lam / 2 + 1 + 2 / lam) * (star ψ ⬝ᵥ
        (∑ j : Fin m, vecMulVec (v j) (star (v j))) *ᵥ ψ).re +
      (1 + 2 / lam) * (∑ j : Fin m, vecMulVec (v j) (star (v j))).trace.re := by
    calc (0 : ℝ) ≤ (phasePoint u * ∑ j : Fin m, vecMulVec (v j) (star (v j))).trace.re :=
          hAX_nonneg
      _ = ∑ j : Fin m, (star (v j) ⬝ᵥ phasePoint u *ᵥ v j).re := hsum_AX
      _ ≤ ∑ j : Fin m, (-(lam / 2 + 1 + 2 / lam) * ‖star ψ ⬝ᵥ v j‖ ^ 2 +
            (1 + 2 / lam) * (star (v j) ⬝ᵥ v j).re) :=
          Finset.sum_le_sum fun j _ => hvec_bound (v j)
      _ = -(lam / 2 + 1 + 2 / lam) * (star ψ ⬝ᵥ
            (∑ j : Fin m, vecMulVec (v j) (star (v j))) *ᵥ ψ).re +
          (1 + 2 / lam) * (∑ j : Fin m, vecMulVec (v j) (star (v j))).trace.re := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_fid, hsum_tr]
  have hden_pos : 0 < lam ^ 2 + 2 * lam + 4 := by nlinarith
  have hcoef : (1 + 2 / lam) =
      (lam / 2 + 1 + 2 / lam) * (1 - lam ^ 2 / (lam ^ 2 + 2 * lam + 4)) := by
    field_simp
    ring
  have hpos_c : 0 < lam / 2 + 1 + 2 / lam := by positivity
  rw [hcoef] at htot
  nlinarith

/-- **Quantitative VFGE Theorem 2 fidelity ceiling** (Veitch–Ferrie–Gross–Emerson, New J. Phys.
14, 113011 (2012), arXiv:1201.1256, Theorem 2): for every odd `d` (prime or composite), every
positive semidefinite Wigner-positive input `ρ₀`, every finite register `κ`, every pure target
`ψ` with `(wigner (pureProj ψ) u).re < 0`, and every operator `X` produced by stabilizer operations
from copies of `ρ₀`,
`Re ⟨ψ|X|ψ⟩ ≤ (1 - λ² / (λ² + 2λ + 4)) Tr X` where `λ = -d^|κ| (wigner (pureProj ψ) u).re > 0`. -/
theorem Reach.re_fidelity_le_of_wigner_neg (hodd : Odd d) {ι₀ : Type} [Fintype ι₀]
    [DecidableEq ι₀] {ρ₀ : Op d ι₀} (hρ₀ : ρ₀.PosSemidef)
    (h₀ : ∀ u : Lab d ι₀, 0 ≤ wigner ρ₀ u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : Op d κ} (hX : Reach ρ₀ κ X) {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {u : Lab d κ} (hneg : (wigner (pureProj ψ) u).re < 0) :
    let lam : ℝ := -((d : ℝ) ^ Fintype.card κ * (wigner (pureProj ψ) u).re)
    (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - lam ^ 2 / (lam ^ 2 + 2 * lam + 4)) * X.trace.re :=
  re_fidelity_le_of_wigner_nonneg_of_wigner_neg (hX.posSemidef hρ₀)
    (Complex.le_def.1 (hX.wigner_nonneg hodd h₀ u)).1 hψ hneg

/-- **Forward VFGE no-distillation theorem (asymptotic fidelity gap)**: no Wigner-positive state
in any odd dimension `d` (prime or composite) can be distilled by stabilizer operations to any
multi-qudit pure state `ψ` possessing a negative discrete Wigner value. -/
theorem Reach.exists_fidelity_gap_of_wigner_neg (hodd : Odd d) {ι₀ : Type} [Fintype ι₀]
    [DecidableEq ι₀] {ρ₀ : Op d ι₀} (hρ₀ : ρ₀.PosSemidef)
    (h₀ : ∀ u : Lab d ι₀, 0 ≤ wigner ρ₀ u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {u : Lab d κ} (hneg : (wigner (pureProj ψ) u).re < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d κ, Reach ρ₀ κ X →
      (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re := by
  let lam : ℝ := -((d : ℝ) ^ Fintype.card κ * (wigner (pureProj ψ) u).re)
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ Fintype.card κ :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))) _
  have hlam : 0 < lam := by
    have hmul : (d : ℝ) ^ Fintype.card κ * (wigner (pureProj ψ) u).re < 0 :=
      mul_neg_of_pos_of_neg hd_pos hneg
    linarith
  refine ⟨lam ^ 2 / (lam ^ 2 + 2 * lam + 4), by positivity, fun X hX =>
    hX.re_fidelity_le_of_wigner_neg hodd hρ₀ h₀ hψ hneg⟩

end VFGEForward

/-! ### Gross's discrete Hudson theorem (converse) and full forward VFGE Theorem 2 -/

section DiscreteHudson

universe u

variable {d : ℕ} [NeZero d] {κ : Type u} [Fintype κ] [DecidableEq κ]

/-- The discrete Wigner function of any Hermitian operator is real-valued. -/
theorem wigner_im_eq_zero_of_isHermitian {ρ : Op d κ} (hρ : ρ.IsHermitian) (u : Lab d κ) :
    (wigner ρ u).im = 0 := by
  have htr : star ((phasePoint u * ρ).trace) = (phasePoint u * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hρ.eq, phasePoint_conjTranspose,
      Matrix.trace_mul_comm]
  have him : (phasePoint u * ρ).trace.im = 0 := by
    have h := congrArg Complex.im htr
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hdC : ((d : ℂ) ^ Fintype.card κ) = (((d : ℝ) ^ Fintype.card κ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [wigner, hdC, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.im_mul_ofReal, him, zero_mul]

/-- For a pure state `|ψ⟩⟨ψ|`, `0 ≤ wigner (pureProj ψ) u` (in `ComplexOrder`) is equivalent to
`0 ≤ (wigner (pureProj ψ) u).re`. -/
theorem wigner_pureProj_nonneg_iff (ψ : (κ → ZMod d) → ℂ) (u : Lab d κ) :
    0 ≤ wigner (pureProj ψ) u ↔ 0 ≤ (wigner (pureProj ψ) u).re := by
  rw [Complex.le_def]
  simp [wigner_im_eq_zero_of_isHermitian (isHermitian_pureProj ψ) u]

/-- Explicit matrix entries of Gross's phase-point operator `A_{(q, p)}`. -/
private theorem phasePoint_apply (q p t s : κ → ZMod d) :
    phasePoint (q, p) t s =
      if s = (2 : ZMod d) • q - t then chi (p ⬝ᵥ ((2 : ZMod d) • (t - q))) else 0 := by
  rw [phasePoint, Matrix.mul_apply]
  have h1 : ∀ b, (weyl (q, p) * parity : Op d κ) t b =
      if t - q = -b then chi (p ⬝ᵥ (t - q)) else 0 := fun b => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (t - q)]
    · simp [weyl_apply, parity]
    · intro a _ ha
      have hne : t ≠ a + q := fun h => ha (by rw [h]; abel)
      simp [weyl_apply, hne]
    · simp
  simp_rw [h1]
  rw [Finset.sum_eq_single (q - t)]
  · have heq : t - q = -(q - t) := by abel
    have hcond : (s = (q - t) + q) ↔ (s = (2 : ZMod d) • q - t) := by
      constructor <;> intro h <;> rw [h] <;> ext i <;> simp [two_mul] <;> ring
    simp only [heq, ↓reduceIte, conjTranspose_apply, weyl_apply, hcond]
    split_ifs with hs
    · rw [star_chi, ← chi_add]
      congr 1
      rw [← dotProduct_neg, ← dotProduct_add]
      congr 1
      ext i; simp [two_mul]
    · simp
  · intro b _ hb
    have hne : t - q ≠ -b := fun h => hb (by
      have := congrArg Neg.neg h
      simp only [neg_neg] at this
      rw [← this]; abel)
    simp [hne]
  · simp

/-- Explicit Fourier representation of `d^|κ| W_ψ(q, p)` for a pure state `|ψ⟩`. -/
private theorem wigner_pureProj_eq (ψ : (κ → ZMod d) → ℂ) (q p : κ → ZMod d) :
    ((d : ℂ) ^ Fintype.card κ) * wigner (pureProj ψ) (q, p) =
      ∑ x : κ → ZMod d, chi (p ⬝ᵥ ((2 : ZMod d) • x)) * star (ψ (q + x)) * ψ (q - x) := by
  have hd : ((d : ℂ) ^ Fintype.card κ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  rw [wigner, mul_div_cancel₀ _ hd, trace_mul_pureProj, dotProduct]
  have hterm : ∀ t : κ → ZMod d,
      star (ψ t) * (phasePoint (q, p) *ᵥ ψ) t =
        chi (p ⬝ᵥ ((2 : ZMod d) • (t - q))) * star (ψ t) * ψ ((2 : ZMod d) • q - t) := fun t => by
    rw [mulVec, dotProduct, Finset.sum_eq_single ((2 : ZMod d) • q - t)]
    · simp only [phasePoint_apply, ↓reduceIte]
      ring
    · intro s _ hs
      rw [phasePoint_apply, ite_eq_right (fun h => (hs h).elim), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [Pi.star_apply, hterm]
  refine Fintype.sum_equiv (Equiv.subRight q) _ _ fun t => ?_
  have h1 : q + (t - q) = t := by abel
  have h2 : q - (t - q) = (2 : ZMod d) • q - t := by
    funext i
    change q i - (t i - q i) = (2 : ZMod d) * q i - t i
    ring
  simp only [Equiv.subRight_apply, h1, h2]

/-- Fourier inversion of the pure-state discrete Wigner function over momentum `p` (odd `d`). -/
private theorem fourier_wigner_pureProj (hodd : Odd d) (ψ : (κ → ZMod d) → ℂ) (q x : κ → ZMod d) :
    star (ψ (q + x)) * ψ (q - x) =
      ∑ p : κ → ZMod d, wigner (pureProj ψ) (q, p) * chi (-(p ⬝ᵥ ((2 : ZMod d) • x))) := by
  obtain ⟨u2, hu2⟩ := isUnit_two_of_odd hodd
  let inv2 : ZMod d := (u2⁻¹ : (ZMod d)ˣ)
  have hinv2 : inv2 * (2 : ZMod d) = 1 := by
    dsimp only [inv2]
    rw [← hu2]
    exact Units.inv_mul u2
  have hd : ((d : ℂ) ^ Fintype.card κ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  have hmul : ((d : ℂ) ^ Fintype.card κ) *
        ∑ p : κ → ZMod d, wigner (pureProj ψ) (q, p) * chi (-(p ⬝ᵥ ((2 : ZMod d) • x))) =
      ((d : ℂ) ^ Fintype.card κ) * (star (ψ (q + x)) * ψ (q - x)) := by
    rw [Finset.mul_sum]
    have hstep : ∀ p : κ → ZMod d,
        ((d : ℂ) ^ Fintype.card κ) *
            (wigner (pureProj ψ) (q, p) * chi (-(p ⬝ᵥ ((2 : ZMod d) • x)))) =
          ∑ y : κ → ZMod d,
            chi (p ⬝ᵥ ((2 : ZMod d) • (y - x))) * (star (ψ (q + y)) * ψ (q - y)) := fun p => by
      rw [← mul_assoc, wigner_pureProj_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hre : chi (p ⬝ᵥ ((2 : ZMod d) • y)) * star (ψ (q + y)) * ψ (q - y) *
            chi (-(p ⬝ᵥ ((2 : ZMod d) • x))) =
          (chi (p ⬝ᵥ ((2 : ZMod d) • y)) * chi (-(p ⬝ᵥ ((2 : ZMod d) • x)))) *
            (star (ψ (q + y)) * ψ (q - y)) := by ring
      rw [hre, ← chi_add]
      congr 2
      rw [← dotProduct_neg, ← dotProduct_add, ← sub_eq_add_neg, ← smul_sub]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single x]
    · simp only [sub_self, smul_zero, dotProduct_zero, chi_zero, one_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
    · intro y _ hy
      rw [← Finset.sum_mul]
      have hne : (2 : ZMod d) • (y - x) ≠ 0 := by
        intro h0
        apply hy
        have hinv := congrArg (inv2 • ·) h0
        rw [smul_smul, hinv2, one_smul, smul_zero] at hinv
        exact sub_eq_zero.1 hinv
      have hsum : ∑ p : κ → ZMod d, chi (p ⬝ᵥ ((2 : ZMod d) • (y - x))) = 0 := by
        have := sum_chi_dotProduct ((2 : ZMod d) • (y - x))
        simp only [hne, ↓reduceIte] at this
        simpa [dotProduct_comm] using this
      rw [hsum, zero_mul]
    · simp
  exact (mul_left_cancel₀ hd hmul).symm

/-- Midpoint log-concavity and subgroup + constant-modulus structure of the support of a pure
state with nonnegative discrete Wigner function (odd `d`). -/
private theorem wigner_nonneg_support_const (hodd : Odd d) {ψ : (κ → ZMod d) → ℂ}
    (hW : ∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u) {s₀ : κ → ZMod d} (hs₀ : ψ s₀ ≠ 0)
    {u2 : (ZMod d)ˣ} (hu2 : (u2 : ZMod d) = 2) :
    let inv2 : ZMod d := (u2⁻¹ : (ZMod d)ˣ)
    let H : Set (κ → ZMod d) := {a | ψ (s₀ + a) ≠ 0}
    (0 : κ → ZMod d) ∈ H ∧ (∀ a ∈ H, inv2 • a ∈ H) ∧ (∀ a ∈ H, ∀ b ∈ H, a + b ∈ H) ∧
      (∀ a ∈ H, -a ∈ H) ∧ (∀ a ∈ H, ∀ b ∈ H, a - b ∈ H) ∧
      (∀ a ∈ H, ‖ψ (s₀ + a)‖ = ‖ψ s₀‖) := by
  classical
  let inv2 : ZMod d := (u2⁻¹ : (ZMod d)ˣ)
  have hinv2 : inv2 * (2 : ZMod d) = 1 := by
    dsimp only [inv2]; rw [← hu2]; exact Units.inv_mul u2
  let W : (κ → ZMod d) → (κ → ZMod d) → ℝ := fun q p => (wigner (pureProj ψ) (q, p)).re
  have hW_nonneg : ∀ q p, 0 ≤ W q p := fun q p => (Complex.le_def.1 (hW (q, p))).1
  have hW_eq : ∀ q p, wigner (pureProj ψ) (q, p) = (W q p : ℂ) := fun q p => by
    apply Complex.ext
    · rfl
    · simp [(Complex.le_def.1 (hW (q, p))).2.symm]
  have hF : ∀ q x, star (ψ (q + x)) * ψ (q - x) =
      ∑ p : κ → ZMod d, (W q p : ℂ) * chi (-(p ⬝ᵥ ((2 : ZMod d) • x))) := fun q x => by
    rw [fourier_wigner_pureProj hodd ψ q x]
    exact Finset.sum_congr rfl fun p _ => by rw [hW_eq]
  have hnorm_chi : ∀ z : ZMod d, ‖chi z‖ = 1 := fun z => by
    have h2 : ‖chi z‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re (star_chi_mul_chi z)
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg (chi z)]
  have hF0 : ∀ q, ‖ψ q‖ ^ 2 = ∑ p : κ → ZMod d, W q p := fun q => by
    have h := congrArg Complex.re (hF q 0)
    simp only [add_zero, sub_zero, smul_zero, dotProduct_zero, neg_zero, chi_zero, mul_one,
      Complex.re_sum, Complex.ofReal_re, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow] at h
    exact h
  have hmid : ∀ s t : κ → ZMod d, ‖ψ s‖ * ‖ψ t‖ ≤ ‖ψ (inv2 • (s + t))‖ ^ 2 := fun s t => by
    let q := inv2 • (s + t)
    let x := inv2 • (s - t)
    have hqx1 : q + x = s := by
      simp only [q, x, ← smul_add]
      have hadd : (s + t) + (s - t) = (2 : ZMod d) • s := by ext i; simp [two_mul]
      rw [hadd, smul_smul, hinv2, one_smul]
    have hqx2 : q - x = t := by
      simp only [q, x, ← smul_sub]
      have hsub : (s + t) - (s - t) = (2 : ZMod d) • t := by ext i; simp [two_mul]
      rw [hsub, smul_smul, hinv2, one_smul]
    calc ‖ψ s‖ * ‖ψ t‖ = ‖star (ψ (q + x)) * ψ (q - x)‖ := by
          rw [hqx1, hqx2, norm_mul, norm_star]
      _ = ‖∑ p : κ → ZMod d, (W q p : ℂ) * chi (-(p ⬝ᵥ ((2 : ZMod d) • x)))‖ := by rw [hF]
      _ ≤ ∑ p : κ → ZMod d, ‖(W q p : ℂ) * chi (-(p ⬝ᵥ ((2 : ZMod d) • x)))‖ :=
          norm_sum_le _ _
      _ = ∑ p : κ → ZMod d, W q p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nonneg q p), hnorm_chi, mul_one]
      _ = ‖ψ q‖ ^ 2 := (hF0 q).symm
  let H : Set (κ → ZMod d) := {a | ψ (s₀ + a) ≠ 0}
  have hH0 : (0 : κ → ZMod d) ∈ H := by simpa [H] using hs₀
  have hH_mid : ∀ a ∈ H, ∀ b ∈ H, inv2 • (a + b) ∈ H := by
    intro a ha b hb
    have hpos : 0 < ‖ψ (s₀ + a)‖ * ‖ψ (s₀ + b)‖ :=
      mul_pos (norm_pos_iff.2 ha) (norm_pos_iff.2 hb)
    have hle := hmid (s₀ + a) (s₀ + b)
    have hsimp : inv2 • ((s₀ + a) + (s₀ + b)) = s₀ + inv2 • (a + b) := by
      have : (s₀ + a) + (s₀ + b) = (2 : ZMod d) • s₀ + (a + b) := by
        ext i; simp [two_mul]; ring
      rw [this, smul_add, smul_smul, hinv2, one_smul]
    rw [hsimp] at hle
    intro hzero
    rw [hzero, norm_zero] at hle
    nlinarith
  have hH_inv2 : ∀ a ∈ H, inv2 • a ∈ H := fun a ha => by
    have := hH_mid a ha 0 hH0; rwa [add_zero] at this
  have hH_inv2_pow : ∀ (k : ℕ), ∀ a ∈ H, (inv2 ^ k) • a ∈ H := by
    intro k
    induction k with
    | zero => intro a ha; simpa using ha
    | succ k ih =>
      intro a ha
      have h1 := hH_inv2 _ (ih a ha)
      rwa [smul_smul, ← pow_succ'] at h1
  have hH_two : ∀ a ∈ H, (2 : ZMod d) • a ∈ H := by
    have hpos : 0 < orderOf u2⁻¹ := orderOf_pos_iff.2 (isOfFinOrder_of_finite u2⁻¹)
    have hpow : (u2⁻¹) ^ (orderOf u2⁻¹ - 1) = u2 := by
      have h1 : u2⁻¹ * (u2⁻¹) ^ (orderOf u2⁻¹ - 1) = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
      have h2 := congrArg (u2 * ·) h1
      simpa [mul_assoc] using h2
    have hval : inv2 ^ (orderOf u2⁻¹ - 1) = (2 : ZMod d) := by
      have := congrArg Units.val hpow; simpa [inv2, hu2] using this
    intro a ha
    rw [← hval]
    exact hH_inv2_pow (orderOf u2⁻¹ - 1) a ha
  have hH_add : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H := fun a ha b hb => by
    have h1 := hH_mid _ (hH_two a ha) _ (hH_two b hb)
    rwa [← smul_add, smul_smul, hinv2, one_smul] at h1
  have hH_nsmul : ∀ (k : ℕ), ∀ a ∈ H, k • a ∈ H := by
    intro k
    induction k with
    | zero => intro a _; simpa using hH0
    | succ k ih => intro a ha; rw [succ_nsmul]; exact hH_add _ (ih a ha) _ ha
  have hH_neg : ∀ a ∈ H, -a ∈ H := fun a ha => by
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hneg : (d - 1) • a = -a := by
      ext i
      simp only [Pi.smul_apply, nsmul_eq_mul, Pi.neg_apply]
      have : ((d - 1 : ℕ) : ZMod d) = -1 := by
        rw [Nat.cast_sub hd_pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
      rw [this, neg_one_mul]
    rw [← hneg]
    exact hH_nsmul (d - 1) a ha
  have hH_sub : ∀ a ∈ H, ∀ b ∈ H, a - b ∈ H := fun a ha b hb => by
    rw [sub_eq_add_neg]; exact hH_add a ha (-b) (hH_neg b hb)
  let Sfin : Finset (κ → ZMod d) := Finset.univ.filter (fun s => ψ s ≠ 0)
  have hs₀_mem : s₀ ∈ Sfin := Finset.mem_filter.2 ⟨Finset.mem_univ _, hs₀⟩
  obtain ⟨smin, hsmin_mem, hsmin_le⟩ := Finset.exists_min_image Sfin (fun s => ‖ψ s‖) ⟨s₀, hs₀_mem⟩
  obtain ⟨smax, hsmax_mem, hsmax_ge⟩ := Finset.exists_max_image Sfin (fun s => ‖ψ s‖) ⟨s₀, hs₀_mem⟩
  have hsmin_ne : ψ smin ≠ 0 := (Finset.mem_filter.1 hsmin_mem).2
  have hmin_in_H : smin - s₀ ∈ H := by
    change ψ (s₀ + (smin - s₀)) ≠ 0; rwa [add_sub_cancel]
  have hmax_in_H : smax - s₀ ∈ H := by
    change ψ (s₀ + (smax - s₀)) ≠ 0; rw [add_sub_cancel]; exact (Finset.mem_filter.1 hsmax_mem).2
  let t_ref : κ → ZMod d := (2 : ZMod d) • smin - smax
  have ht_ref_mem : t_ref ∈ Sfin := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hdiff : t_ref - s₀ = (2 : ZMod d) • (smin - s₀) - (smax - s₀) := by
      ext i; simp [t_ref, two_mul]; ring
    have hmem : t_ref - s₀ ∈ H := by
      rw [hdiff]; exact hH_sub _ (hH_two _ hmin_in_H) _ hmax_in_H
    change ψ (s₀ + (t_ref - s₀)) ≠ 0 at hmem
    rwa [add_sub_cancel] at hmem
  have hmid_ref : inv2 • (smax + t_ref) = smin := by
    have : smax + t_ref = (2 : ZMod d) • smin := by ext i; simp [t_ref, two_mul]
    rw [this, smul_smul, hinv2, one_smul]
  have hle_ref := hmid smax t_ref
  rw [hmid_ref] at hle_ref
  have hmax_le_min : ‖ψ smax‖ ≤ ‖ψ smin‖ := by
    have hprod : ‖ψ smax‖ * ‖ψ smin‖ ≤ ‖ψ smin‖ * ‖ψ smin‖ :=
      calc ‖ψ smax‖ * ‖ψ smin‖ ≤ ‖ψ smax‖ * ‖ψ t_ref‖ :=
            mul_le_mul_of_nonneg_left (hsmin_le t_ref ht_ref_mem) (norm_nonneg _)
        _ ≤ ‖ψ smin‖ ^ 2 := hle_ref
        _ = ‖ψ smin‖ * ‖ψ smin‖ := sq _
    exact le_of_mul_le_mul_right hprod (norm_pos_iff.2 hsmin_ne)
  have hconst : ∀ a ∈ H, ‖ψ (s₀ + a)‖ = ‖ψ s₀‖ := fun a ha => by
    have ha_mem : s₀ + a ∈ Sfin := Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
    linarith [hsmin_le _ ha_mem, hsmax_ge _ ha_mem, hsmin_le _ hs₀_mem, hsmax_ge _ hs₀_mem]
  exact ⟨hH0, hH_inv2, hH_add, hH_neg, hH_sub, hconst⟩

/-- Equality in the Fourier triangle inequality forces `φ(a + b) / φ(a - b)` to be a character
`chi (l ⬝ᵥ b)` on the support subgroup `H` for every `a ∈ H`. -/
private theorem wigner_nonneg_diff_char (hodd : Odd d) {ψ : (κ → ZMod d) → ℂ}
    (hW : ∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u) {s₀ : κ → ZMod d} (hs₀ : ψ s₀ ≠ 0)
    (hH_add : ∀ a, ψ (s₀ + a) ≠ 0 → ∀ b, ψ (s₀ + b) ≠ 0 → ψ (s₀ + (a + b)) ≠ 0)
    (hH_sub : ∀ a, ψ (s₀ + a) ≠ 0 → ∀ b, ψ (s₀ + b) ≠ 0 → ψ (s₀ + (a - b)) ≠ 0)
    (hconst : ∀ a, ψ (s₀ + a) ≠ 0 → ‖ψ (s₀ + a)‖ = ‖ψ s₀‖) :
    ∀ a, ψ (s₀ + a) ≠ 0 → ∃ l : κ → ZMod d,
      ∀ b, ψ (s₀ + b) ≠ 0 →
        (ψ (s₀ + (a + b)) / ψ s₀) * (ψ (s₀ + (a - b)) / ψ s₀)⁻¹ = chi (l ⬝ᵥ b) := by
  let W : (κ → ZMod d) → (κ → ZMod d) → ℝ := fun q p => (wigner (pureProj ψ) (q, p)).re
  have hW_nonneg : ∀ q p, 0 ≤ W q p := fun q p => (Complex.le_def.1 (hW (q, p))).1
  have hW_eq : ∀ q p, wigner (pureProj ψ) (q, p) = (W q p : ℂ) := fun q p => by
    apply Complex.ext
    · rfl
    · simp [(Complex.le_def.1 (hW (q, p))).2.symm]
  have hF : ∀ q x, star (ψ (q + x)) * ψ (q - x) =
      ∑ p : κ → ZMod d, (W q p : ℂ) * chi (-(p ⬝ᵥ ((2 : ZMod d) • x))) := fun q x => by
    rw [fourier_wigner_pureProj hodd ψ q x]
    exact Finset.sum_congr rfl fun p _ => by rw [hW_eq]
  have hnorm_chi : ∀ z : ZMod d, ‖chi z‖ = 1 := fun z => by
    have h2 : ‖chi z‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re (star_chi_mul_chi z)
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg (chi z)]
  have hF0 : ∀ q, ‖ψ q‖ ^ 2 = ∑ p : κ → ZMod d, W q p := fun q => by
    have h := congrArg Complex.re (hF q 0)
    simp only [add_zero, sub_zero, smul_zero, dotProduct_zero, neg_zero, chi_zero, mul_one,
      Complex.re_sum, Complex.ofReal_re, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow] at h
    exact h
  let φ : (κ → ZMod d) → ℂ := fun a => ψ (s₀ + a) / ψ s₀
  have hφ_norm : ∀ a, ψ (s₀ + a) ≠ 0 → ‖φ a‖ = 1 := fun a ha => by
    simp only [φ, norm_div, hconst a ha]
    exact div_self (norm_ne_zero_iff.2 hs₀)
  have hφ_star : ∀ a, ψ (s₀ + a) ≠ 0 → star (φ a) = (φ a)⁻¹ := fun a ha => by
    have h1 : star (φ a) * φ a = 1 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hφ_norm a ha]; simp
    exact eq_inv_of_mul_eq_one_left h1
  intro a ha
  have hsum_pos : 0 < ∑ p : κ → ZMod d, W (s₀ + a) p := by
    rw [← hF0, hconst a ha]; exact sq_pos_of_pos (norm_pos_iff.2 hs₀)
  have hex_p : ∃ p : κ → ZMod d, 0 < W (s₀ + a) p := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_nonpos fun p (_ : p ∈ Finset.univ) => hall p]
  obtain ⟨p_a, hp_a⟩ := hex_p
  refine ⟨(2 : ZMod d) • p_a, fun b hb => ?_⟩
  have hab1 := hH_add a ha b hb
  have hab2 := hH_sub a ha b hb
  let ζ : ℂ := star (φ (a + b)) * φ (a - b)
  have hζ_norm : ‖ζ‖ = 1 := by simp [ζ, hφ_norm _ hab1, hφ_norm _ hab2]
  have hζ_star : star ζ * ζ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hζ_norm]; simp
  have hFζ : (‖ψ s₀‖ ^ 2 : ℂ) * ζ =
      ∑ p : κ → ZMod d, (W (s₀ + a) p : ℂ) * chi (-(p ⬝ᵥ ((2 : ZMod d) • b))) := by
    have h1 := hF (s₀ + a) b
    have hadd : s₀ + a + b = s₀ + (a + b) := by abel
    have hsub : s₀ + a - b = s₀ + (a - b) := by abel
    rw [hadd, hsub] at h1
    rw [← h1]
    have hsq : (‖ψ s₀‖ ^ 2 : ℂ) = star (ψ s₀) * ψ s₀ := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hsq]
    simp only [ζ, φ, star_div₀]
    field_simp [hs₀, star_ne_zero.2 hs₀]
  have hmul_ζ := congrArg (fun z => (star ζ * z).re) hFζ
  have hlhs : (star ζ * ((‖ψ s₀‖ ^ 2 : ℂ) * ζ)).re = ∑ p : κ → ZMod d, W (s₀ + a) p := by
    rw [mul_left_comm, hζ_star, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re,
      ← hconst a ha, hF0]
  have hrhs : (star ζ * ∑ p : κ → ZMod d,
        (W (s₀ + a) p : ℂ) * chi (-(p ⬝ᵥ ((2 : ZMod d) • b)))).re =
      ∑ p : κ → ZMod d,
        W (s₀ + a) p * (star ζ * chi (-(p ⬝ᵥ ((2 : ZMod d) • b)))).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_left_comm, Complex.re_ofReal_mul]
  rw [hlhs, hrhs] at hmul_ζ
  have hzero_sum : ∑ p : κ → ZMod d,
      W (s₀ + a) p * (1 - (star ζ * chi (-(p ⬝ᵥ ((2 : ZMod d) • b)))).re) = 0 := by
    have : ∀ p, W (s₀ + a) p * (1 - (star ζ * chi (-(p ⬝ᵥ ((2 : ZMod d) • b)))).re) =
        W (s₀ + a) p - W (s₀ + a) p * (star ζ * chi (-(p ⬝ᵥ ((2 : ZMod d) • b)))).re :=
      fun p => by ring
    simp_rw [this, Finset.sum_sub_distrib]
    linarith
  have hterm_nonneg : ∀ p ∈ (Finset.univ : Finset (κ → ZMod d)),
      0 ≤ W (s₀ + a) p * (1 - (star ζ * chi (-(p ⬝ᵥ ((2 : ZMod d) • b)))).re) := fun p _ => by
    refine mul_nonneg (hW_nonneg _ _) ?_
    have hle1 : (star ζ * chi (-(p ⬝ᵥ ((2 : ZMod d) • b)))).re ≤ 1 :=
      calc (star ζ * chi (-(p ⬝ᵥ ((2 : ZMod d) • b)))).re
          ≤ ‖star ζ * chi (-(p ⬝ᵥ ((2 : ZMod d) • b)))‖ := Complex.re_le_norm _
        _ = 1 := by rw [norm_mul, norm_star, hζ_norm, hnorm_chi, mul_one]
    linarith
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).1 hzero_sum p_a
    (Finset.mem_univ p_a)
  have hre1 : (star ζ * chi (-(p_a ⬝ᵥ ((2 : ZMod d) • b)))).re = 1 := by
    rcases mul_eq_zero.1 hterm0 with hW0 | h1 <;> linarith
  have hunit1 : star ζ * chi (-(p_a ⬝ᵥ ((2 : ZMod d) • b))) = 1 := by
    set z := star ζ * chi (-(p_a ⬝ᵥ ((2 : ZMod d) • b)))
    have hz_norm : ‖z‖ = 1 := by simp [z, hζ_norm, hnorm_chi]
    have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.normSq_apply z
      rw [Complex.normSq_eq_norm_sq, hz_norm, one_pow] at this
      nlinarith
    have hz_im : z.im = 0 := by nlinarith
    exact Complex.ext hre1 hz_im
  have hζ_eq : ζ = chi (-(p_a ⬝ᵥ ((2 : ZMod d) • b))) := by
    have := congrArg (ζ * ·) hunit1
    rw [← mul_assoc, mul_comm ζ (star ζ), hζ_star, one_mul, mul_one] at this
    exact this.symm
  have hstar_ζ : star ζ = chi (((2 : ZMod d) • p_a) ⬝ᵥ b) := by
    rw [hζ_eq, star_chi, neg_neg, smul_dotProduct, dotProduct_smul]
  rw [← hstar_ζ]
  simp only [ζ, φ, star_mul', star_star, hφ_star _ hab2, mul_comm]

omit [DecidableEq κ] in
/-- Algebraic cocycle reduction (no logarithms or branch cuts): in any odd dimension `d`, if
`φ(a + b) / φ(a - b) = chi (ℓ a ⬝ᵥ b)` on a subgroup `H` with `φ 0 = 1`, then
`φ(x + z) = φ x * φ z * chi (((inv2 * inv2) • (ℓ x - ℓ (-x))) ⬝ᵥ z)`. -/
private theorem cocycle_of_diff_char (hodd : Odd d) {u2 : (ZMod d)ˣ} (hu2 : (u2 : ZMod d) = 2)
    {H : Set (κ → ZMod d)} (hH0 : 0 ∈ H)
    (hH_inv2 : ∀ a ∈ H, ((u2⁻¹ : (ZMod d)ˣ) : ZMod d) • a ∈ H)
    (hH_add : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H) (hH_neg : ∀ a ∈ H, -a ∈ H)
    {φ : (κ → ZMod d) → ℂ} (hφ0 : φ 0 = 1) (hφ_ne : ∀ a ∈ H, φ a ≠ 0)
    {ℓ : (κ → ZMod d) → (κ → ZMod d)}
    (hL : ∀ a ∈ H, ∀ b ∈ H, φ (a + b) * (φ (a - b))⁻¹ = chi (ℓ a ⬝ᵥ b)) :
    ∀ x ∈ H, ∀ z ∈ H,
      φ (x + z) = φ x * φ z *
        chi (((((u2⁻¹ : (ZMod d)ˣ) : ZMod d) * ((u2⁻¹ : (ZMod d)ˣ) : ZMod d)) •
          (ℓ x - ℓ (-x))) ⬝ᵥ z) := by
  let inv2 : ZMod d := (u2⁻¹ : (ZMod d)ˣ)
  have h2inv : (2 : ZMod d) * inv2 = 1 := by
    dsimp only [inv2]; rw [← hu2]; exact Units.mul_inv u2
  have hinv2 : inv2 * (2 : ZMod d) = 1 := by
    dsimp only [inv2]; rw [← hu2]; exact Units.inv_mul u2
  have hnorm_chi : ∀ z : ZMod d, ‖chi z‖ = 1 := fun z => by
    have h2 : ‖chi z‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re (star_chi_mul_chi z)
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg (chi z)]
  have hchi_pow : ∀ (k : ℕ) (z : ZMod d), (chi z) ^ k = chi ((k : ZMod d) * z) := by
    intro k z
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, ← chi_add, Nat.cast_succ, add_mul, one_mul]
  have hchi_pow_d : ∀ z : ZMod d, (chi z) ^ d = 1 := fun z => by
    rw [hchi_pow, ZMod.natCast_self, zero_mul, chi_zero]
  have hφ_pow_d : ∀ a ∈ H, (φ a) ^ d = 1 := fun a ha => by
    have ha2 : inv2 • a ∈ H := hH_inv2 a ha
    have h1 := hL (inv2 • a) ha2 (inv2 • a) ha2
    rw [sub_self, hφ0, inv_one, mul_one] at h1
    have hadd : inv2 • a + inv2 • a = a := by
      have : inv2 • a + inv2 • a = (2 : ZMod d) • (inv2 • a) := by ext i; simp [two_mul]
      rw [this, smul_smul, h2inv, one_smul]
    rw [hadd] at h1
    rw [h1, hchi_pow_d]
  let G : (κ → ZMod d) → ℂ := fun a => φ a * (φ (-a))⁻¹
  have hG_eq : ∀ b ∈ H, G b = chi (ℓ 0 ⬝ᵥ b) := fun b hb => by
    simpa [G] using hL 0 hH0 b hb
  let E : (κ → ZMod d) → ℂ := fun a => φ a * φ (-a)
  have hE_even : ∀ a, E (-a) = E a := fun a => by simp [E, mul_comm]
  have hE0 : E 0 = 1 := by simp [E, hφ0]
  have hE_ne : ∀ a ∈ H, E a ≠ 0 := fun a ha => mul_ne_zero (hφ_ne a ha) (hφ_ne (-a) (hH_neg a ha))
  let δ : (κ → ZMod d) → (κ → ZMod d) := fun a => ℓ a - ℓ (-a)
  have hE1 : ∀ a ∈ H, ∀ b ∈ H, E (a + b) * (E (a - b))⁻¹ = chi (δ a ⬝ᵥ b) := fun a ha b hb => by
    have h1 := hL a ha b hb
    have h2 := hL (-a) (hH_neg a ha) (-b) (hH_neg b hb)
    have hm : E (a + b) * (E (a - b))⁻¹ =
        (φ (a + b) * (φ (a - b))⁻¹) * (φ (-a + -b) * (φ (-a - -b))⁻¹) := by
      have he1 : -(a + b) = -a + -b := by abel
      have he2 : -(a - b) = -a - -b := by abel
      simp only [E, he1, he2, mul_inv]; ring
    rw [hm, h1, h2, ← chi_add]
    congr 1; simp only [δ, sub_dotProduct, dotProduct_neg]; ring
  have hE_add : ∀ x ∈ H, ∀ z ∈ H,
      E (x + z) * (E x * E z)⁻¹ = chi ((inv2 • δ x) ⬝ᵥ z) := fun x hx z hz => by
    have hy : inv2 • z ∈ H := hH_inv2 z hz
    let y := inv2 • z
    have h2y : (2 : ZMod d) • y = z := by simp only [y, smul_smul, h2inv, one_smul]
    have hchi_mul : chi (δ y ⬝ᵥ (x + y)) = chi (δ y ⬝ᵥ x) * chi (δ y ⬝ᵥ y) := by
      rw [dotProduct_add, chi_add]
    rw [← hE1 y hy (x + y) (hH_add x hx y hy), ← hE1 y hy x hx, ← hE1 y hy y hy] at hchi_mul
    have h1 : y + (x + y) = x + z := by rw [← h2y]; ext i; simp [two_mul]; ring
    have h2 : y - (x + y) = -x := by abel
    have h3 : y + x = x + y := add_comm y x
    have h4 : y - x = -(x - y) := by abel
    have h5 : y + y = z := by rw [← h2y]; ext i; simp [two_mul]
    have h6 : y - y = 0 := sub_self y
    rw [h1, h2, h3, h4, h5, h6, hE_even x, hE_even (x - y), hE0, inv_one, mul_one,
      hE1 x hx y hy] at hchi_mul
    calc E (x + z) * (E x * E z)⁻¹ = (E (x + z) * (E x)⁻¹) * (E z)⁻¹ := by rw [mul_inv]; ring
      _ = (chi (δ x ⬝ᵥ y) * E z) * (E z)⁻¹ := by rw [hchi_mul]
      _ = chi (δ x ⬝ᵥ y) := mul_inv_cancel_right₀ (hE_ne z hz) _
      _ = chi ((inv2 • δ x) ⬝ᵥ z) := by congr 1; simp only [y, dotProduct_smul, smul_dotProduct]
  obtain ⟨r, hr⟩ := hodd
  have hr1 : ((r + 1 : ℕ) : ZMod d) = inv2 := by
    have h2r : (2 : ZMod d) * ((r + 1 : ℕ) : ZMod d) = 1 := by
      have : (2 : ZMod d) * ((r + 1 : ℕ) : ZMod d) = ((d : ℕ) : ZMod d) + 1 := by
        rw [hr]; push_cast; ring
      rw [this, ZMod.natCast_self, zero_add]
    calc ((r + 1 : ℕ) : ZMod d) = inv2 * ((2 : ZMod d) * ((r + 1 : ℕ) : ZMod d)) := by
          rw [← mul_assoc, hinv2, one_mul]
      _ = inv2 := by rw [h2r, mul_one]
  intro x hx z hz
  let w : ℂ := φ (x + z) * (φ x * φ z)⁻¹
  have hw_d : w ^ d = 1 := by
    simp only [w, mul_pow, inv_pow, hφ_pow_d _ (hH_add x hx z hz), hφ_pow_d x hx,
      hφ_pow_d z hz, one_mul, inv_one]
  have hw_sq : w ^ 2 = chi ((inv2 • δ x) ⬝ᵥ z) := by
    have hsq : ∀ t ∈ H, (φ t) ^ 2 = E t * G t := fun t ht => by
      simp only [E, G]; have hne := hφ_ne (-t) (hH_neg t ht); field_simp [hne]
    have hG_mul : G (x + z) * (G x * G z)⁻¹ = 1 := by
      rw [hG_eq _ (hH_add x hx z hz), hG_eq x hx, hG_eq z hz, dotProduct_add, chi_add]
      exact mul_inv_cancel₀ (fun h0 => by
        have := congrArg norm h0; rw [norm_mul, hnorm_chi, hnorm_chi, norm_zero] at this
        norm_num at this)
    have hEG : w ^ 2 = (E (x + z) * (E x * E z)⁻¹) * (G (x + z) * (G x * G z)⁻¹) := by
      simp only [w, mul_pow, inv_pow, hsq _ (hH_add x hx z hz), hsq x hx, hsq z hz, mul_inv]; ring
    rw [hEG, hE_add x hx z hz, hG_mul, mul_one]
  have hw_eq : w = chi (((inv2 * inv2) • δ x) ⬝ᵥ z) := by
    have hpow : w = (w ^ 2) ^ (r + 1) :=
      calc w = w * 1 := (mul_one w).symm
        _ = w * w ^ d := by rw [hw_d]
        _ = w ^ (d + 1) := by rw [pow_succ']
        _ = w ^ (2 * (r + 1)) := by rw [hr]; ring_nf
        _ = (w ^ 2) ^ (r + 1) := pow_mul w 2 (r + 1)
    rw [hpow, hw_sq, hchi_pow, hr1]
    congr 1
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_assoc]
  have := congrArg (· * (φ x * φ z)) hw_eq
  dsimp only [w] at this
  rw [inv_mul_cancel_right₀ (mul_ne_zero (hφ_ne x hx) (hφ_ne z hz))] at this
  rw [this, mul_comm]

/-- Every odd-dimensional unit vector `ψ` with nonnegative discrete Wigner function is either
already a computational-basis stabilizer state or an eigenvector of a nontrivial Weyl operator
`W_u` (`u ≠ 0`). Holds for **every odd `d`** (prime or composite) and **every finite register**. -/
private theorem exists_weyl_eigen_or_basis_of_wigner_nonneg (hodd : Odd d)
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hW : ∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u) :
    pureProj ψ ∈ pureStab d κ ∨ ∃ (u : Lab d κ) (lam : ℂ), u ≠ 0 ∧ weyl u *ᵥ ψ = lam • ψ := by
  classical
  obtain ⟨u2, hu2⟩ := isUnit_two_of_odd hodd
  let inv2 : ZMod d := (u2⁻¹ : (ZMod d)ˣ)
  have hex_s₀ : ∃ s₀ : κ → ZMod d, ψ s₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : star ψ ⬝ᵥ ψ = 0 := by simp [dotProduct, hall]
    rw [hψ] at h0
    exact one_ne_zero h0
  obtain ⟨s₀, hs₀⟩ := hex_s₀
  obtain ⟨hH0, hH_inv2, hH_add, hH_neg, hH_sub, hconst⟩ :=
    wigner_nonneg_support_const hodd hW hs₀ hu2
  let H : Set (κ → ZMod d) := {a | ψ (s₀ + a) ≠ 0}
  by_cases hH_triv : ∀ a ∈ H, a = 0
  · left
    have hψ_zero : ∀ s : κ → ZMod d, s ≠ s₀ → ψ s = 0 := fun s hs => by
      by_contra hne
      have hmem : s - s₀ ∈ H := by change ψ (s₀ + (s - s₀)) ≠ 0; rwa [add_sub_cancel]
      exact hs (sub_eq_zero.1 (hH_triv _ hmem))
    have hnorm1 : star (ψ s₀) * ψ s₀ = 1 := by
      rw [← hψ, dotProduct, Finset.sum_eq_single s₀]
      · rfl
      · intro s _ hs; simp [hψ_zero s hs]
      · simp
    have hproj_single : pureProj ψ = Matrix.single s₀ s₀ (1 : ℂ) := by
      ext t s
      simp only [pureProj, vecMulVec_apply, Matrix.single_apply]
      by_cases ht : t = s₀
      · by_cases hs : s = s₀
        · subst ht; subst hs; simp only [and_self, ↓reduceIte]; rw [mul_comm, Pi.star_apply, hnorm1]
        · simp [hψ_zero s hs, Ne.symm hs]
      · simp [hψ_zero t ht, Ne.symm ht]
    have hweyl_z : weyl (s₀, 0) * zeroState d κ * (weyl (s₀, 0))ᴴ = Matrix.single s₀ s₀ 1 := by
      ext t s
      rw [weyl_conj_apply, zeroState, Matrix.single_apply, Matrix.single_apply]
      simp only [zero_dotProduct, chi_zero, one_mul]
      have hiff : (0 = t - s₀ ∧ 0 = s - s₀) ↔ (s₀ = t ∧ s₀ = s) := by
        simp [sub_eq_zero, eq_comm]
      simp only [hiff]
    rw [hproj_single, ← hweyl_z]
    exact ⟨weyl (s₀, 0), isClifford_weyl (s₀, 0), rfl⟩
  · right
    push Not at hH_triv
    obtain ⟨b₀, hb₀H, hb₀_ne⟩ := hH_triv
    let φ : (κ → ZMod d) → ℂ := fun a => ψ (s₀ + a) / ψ s₀
    have hφ0 : φ 0 = 1 := by simp [φ, hs₀]
    have hφ_ne : ∀ a ∈ H, φ a ≠ 0 := fun a ha => div_ne_zero ha hs₀
    have hchar := wigner_nonneg_diff_char hodd hW hs₀ hH_add hH_sub hconst
    let ℓ : (κ → ZMod d) → (κ → ZMod d) := fun a =>
      if h : a ∈ H then (hchar a h).choose else 0
    have hL : ∀ a ∈ H, ∀ b ∈ H, φ (a + b) * (φ (a - b))⁻¹ = chi (ℓ a ⬝ᵥ b) := fun a ha b hb => by
      simp only [ℓ, ha, ↓reduceDIte]
      exact (hchar a ha).choose_spec b hb
    have hφ_cocycle := cocycle_of_diff_char hodd hu2 hH0 hH_inv2 hH_add hH_neg hφ0 hφ_ne hL
    let δ : (κ → ZMod d) → (κ → ZMod d) := fun a => ℓ a - ℓ (-a)
    let c : κ → ZMod d := -((inv2 * inv2) • δ (-b₀))
    let lam : ℂ := φ (-b₀) * chi (c ⬝ᵥ (s₀ - b₀))
    refine ⟨(b₀, c), lam, fun h0 => hb₀_ne (congrArg Prod.fst h0), ?_⟩
    ext t
    simp only [Pi.smul_apply, smul_eq_mul]
    have hweyl_t : (weyl (b₀, c) *ᵥ ψ) t = chi (c ⬝ᵥ (t - b₀)) * ψ (t - b₀) := by
      rw [mulVec, dotProduct, Finset.sum_eq_single (t - b₀)]
      · simp [weyl_apply]
      · intro s _ hs
        have hne : t ≠ s + b₀ := fun h => hs (by rw [h]; abel)
        simp [weyl_apply, hne]
      · simp
    rw [hweyl_t]
    by_cases ht : t - s₀ ∈ H
    · set a := t - s₀
      have ht_eq : t = s₀ + a := by simp [a]
      have htb : t - b₀ = s₀ + (-b₀ + a) := by rw [ht_eq]; abel
      have hcoc := hφ_cocycle (-b₀) (hH_neg b₀ hb₀H) a ht
      have hψ_tb : ψ (t - b₀) = φ (-b₀) * chi (((inv2 * inv2) • δ (-b₀)) ⬝ᵥ a) * ψ t := by
        have h1 := congrArg (· * ψ s₀) hcoc
        have h2 : φ (-b₀ + a) * ψ s₀ = ψ (t - b₀) := by rw [htb]; exact div_mul_cancel₀ _ hs₀
        have h3 : φ a * ψ s₀ = ψ t := by rw [ht_eq]; exact div_mul_cancel₀ _ hs₀
        rw [h2] at h1
        rw [h1, ← h3]; ring
      rw [hψ_tb]
      have hchi_cancel : chi (c ⬝ᵥ (t - b₀)) * chi (((inv2 * inv2) • δ (-b₀)) ⬝ᵥ a) =
          chi (c ⬝ᵥ (s₀ - b₀)) := by
        rw [← chi_add]
        congr 1
        have htb' : t - b₀ = (s₀ - b₀) + a := by rw [ht_eq]; abel
        rw [htb', dotProduct_add]
        simp only [c, neg_dotProduct]; ring
      calc chi (c ⬝ᵥ (t - b₀)) * (φ (-b₀) * chi (((inv2 * inv2) • δ (-b₀)) ⬝ᵥ a) * ψ t)
          = φ (-b₀) * (chi (c ⬝ᵥ (t - b₀)) * chi (((inv2 * inv2) • δ (-b₀)) ⬝ᵥ a)) * ψ t := by
            ring
        _ = lam * ψ t := by rw [hchi_cancel]
    · have hψ_t0 : ψ t = 0 := by
        by_contra hne
        exact ht (by change ψ (s₀ + (t - s₀)) ≠ 0; rwa [add_sub_cancel])
      have hψ_tb0 : ψ (t - b₀) = 0 := by
        by_contra hne
        have hmem : (t - b₀) - s₀ ∈ H := by
          change ψ (s₀ + ((t - b₀) - s₀)) ≠ 0; rwa [add_sub_cancel]
        have hmem' : t - s₀ ∈ H := by
          have : t - s₀ = ((t - b₀) - s₀) + b₀ := by abel
          rw [this]; exact hH_add _ hmem _ hb₀H
        exact ht hmem'
      rw [hψ_t0, hψ_tb0, mul_zero, mul_zero]

/-- Strong-induction worker for Gross's discrete Hudson theorem. -/
private theorem pureProj_mem_pureStab_of_wigner_nonneg_aux (hp : d.Prime) (hodd : Odd d) :
    ∀ (n : ℕ) {κ : Type u} [Fintype κ] [DecidableEq κ], Fintype.card κ = n →
      ∀ {ψ : (κ → ZMod d) → ℂ}, star ψ ⬝ᵥ ψ = 1 →
        (∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u) → pureProj ψ ∈ pureStab d κ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro κ _ _ hcard ψ hψ hW
    by_contra hns
    have h2 : (2 : ZMod d) ≠ 0 := by
      have hu := isUnit_two_of_odd hodd
      have h10 : (1 : ZMod d) ≠ 0 := by
        have := Fact.mk hp
        exact one_ne_zero
      intro h0
      rw [h0] at hu
      exact h10 (isUnit_zero_iff.1 hu).symm
    rcases exists_weyl_eigen_or_basis_of_wigner_nonneg hodd hψ hW with hst | ⟨u, lam, hu, hlam⟩
    · exact hns hst
    · obtain ⟨i, U, x₀, ψ', hU, hψ'1, hψ'ns, hfactor⟩ :=
        exists_clifford_peel_unit hp h2 hψ hns hu hlam
      have hlt : Fintype.card {j : κ // j ≠ i} < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
          (by rintro ⟨⟨x, hx⟩, h⟩; exact hx h)
      let κ' := {j : κ // j ≠ i}
      let e := splitEquiv i
      let X : Op d (κ' ⊕ Unit) :=
        relabelMat d e * (U * pureProj ψ * Uᴴ) * (relabelMat d e)ᴴ
      have hX_eq : X = embed κ' (k x₀) * pureProj ψ' * (embed κ' (k x₀))ᴴ := by
        change relabelMat d e * (U * pureProj ψ * Uᴴ) * (relabelMat d e)ᴴ = _
        rw [← pureProj_mulVec_rect U ψ, ← pureProj_mulVec_rect (relabelMat d e) (U *ᵥ ψ), hfactor,
          pureProj_mulVec_rect]
      have hproj'_eq : (embed κ' (k x₀))ᴴ * X * embed κ' (k x₀) = pureProj ψ' := by
        rw [hX_eq]
        simp only [← Matrix.mul_assoc, conjTranspose_embed_mul_embed, ↓reduceIte, Matrix.one_mul]
        simp only [Matrix.mul_assoc, conjTranspose_embed_mul_embed, ↓reduceIte, Matrix.mul_one]
      have hW_X : ∀ v : Lab d (κ' ⊕ Unit), 0 ≤ wigner X v := fun v => by
        rw [wigner_relabel]
        obtain ⟨w, hw⟩ := wigner_conj_clifford hodd hU (pureProj ψ) (relabelLab e.symm v)
        rw [hw]
        exact hW w
      have hW_ψ' : ∀ u' : Lab d κ', 0 ≤ wigner (pureProj ψ') u' := fun u' => by
        rw [← hproj'_eq, wigner_measure hodd X (k x₀) u']
        exact Finset.sum_nonneg fun b _ => hW_X (joinLab u' (k x₀, b))
      exact hψ'ns (ih _ hlt rfl hψ'1 hW_ψ')

/-- **Gross's discrete Hudson theorem** (Gross, J. Math. Phys. 47, 122107 (2006), Theorem 3;
Veitch–Ferrie–Gross–Emerson, New J. Phys. 14, 113011 (2012), arXiv:1201.1256, Theorem 1): for
every odd prime dimension `d`, every finite register `κ`, and every pure state `ψ`
(`star ψ ⬝ᵥ ψ = 1`), `|ψ⟩⟨ψ|` is a pure stabilizer state if and only if its discrete Wigner
function is nonnegative everywhere on phase space. -/
theorem pureProj_mem_pureStab_iff_wigner_nonneg (hp : d.Prime) (hodd : Odd d)
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureProj ψ ∈ pureStab d κ ↔ ∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u :=
  ⟨fun h u => wigner_nonneg_of_mem_stabSet hodd (subset_convexHull ℝ (pureStab d κ) h) u,
    pureProj_mem_pureStab_of_wigner_nonneg_aux hp hodd (Fintype.card κ) rfl hψ⟩

/-- Real-part formulation of Gross's discrete Hudson theorem for every odd prime `d` and every
finite register `κ`. -/
theorem pureProj_mem_pureStab_iff_wigner_re_nonneg (hp : d.Prime) (hodd : Odd d)
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureProj ψ ∈ pureStab d κ ↔ ∀ u : Lab d κ, 0 ≤ (wigner (pureProj ψ) u).re := by
  rw [pureProj_mem_pureStab_iff_wigner_nonneg hp hodd hψ]
  exact ⟨fun h u => (wigner_pureProj_nonneg_iff ψ u).1 (h u),
    fun h u => (wigner_pureProj_nonneg_iff ψ u).2 (h u)⟩

/-- Every pure non-stabilizer state on any finite register in odd prime dimension `d` has a
strictly negative discrete Wigner value at some phase-space point. -/
theorem exists_wigner_neg_of_not_pureStab (hp : d.Prime) (hodd : Odd d)
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hns : pureProj ψ ∉ pureStab d κ) :
    ∃ u : Lab d κ, (wigner (pureProj ψ) u).re < 0 := by
  by_contra h
  push Not at h
  exact hns ((pureProj_mem_pureStab_iff_wigner_re_nonneg hp hodd hψ).2 h)

/-- **Complete forward VFGE Theorem 2** (Veitch–Ferrie–Gross–Emerson, New J. Phys. 14, 113011
(2012), arXiv:1201.1256, Theorem 2): for every odd prime `d`, every Wigner-positive state `ρ₀`
(`ρ₀.PosSemidef`, `∀ u, 0 ≤ wigner ρ₀ u`), every finite register `κ`, and every pure
non-stabilizer target `ψ`, there is an explicit fidelity gap `ε > 0` such that every operator `X`
produced from any number of copies of `ρ₀` by stabilizer operations satisfies
`Re ⟨ψ|X|ψ⟩ ≤ (1 - ε) Tr X`. -/
theorem Reach.exists_fidelity_gap_of_not_pureStab_of_wigner_nonneg (hp : d.Prime) (hodd : Odd d)
    {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : Op d ι₀} (hρ₀ : ρ₀.PosSemidef)
    (h₀ : ∀ u : Lab d ι₀, 0 ≤ wigner ρ₀ u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hns : pureProj ψ ∉ pureStab d κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d κ, Reach ρ₀ κ X →
      (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re := by
  obtain ⟨u, hu⟩ := exists_wigner_neg_of_not_pureStab hp hodd hψ hns
  exact Reach.exists_fidelity_gap_of_wigner_neg hodd hρ₀ h₀ hψ hu

/-- Exact undistillability corollary of VFGE Theorem 2: no Wigner-positive state in odd prime
dimension `d` can be converted by stabilizer operations into any positive scalar multiple of a
pure non-stabilizer state `|ψ⟩⟨ψ|` on any finite register `κ`. -/
theorem Reach.exact_not_distillable_of_wigner_nonneg (hp : d.Prime) (hodd : Odd d)
    {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : Op d ι₀} (hρ₀ : ρ₀.PosSemidef)
    (h₀ : ∀ u : Lab d ι₀, 0 ≤ wigner ρ₀ u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : Op d κ} (hX : Reach ρ₀ κ X) {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hns : pureProj ψ ∉ pureStab d κ) {c : ℝ} (hc : 0 < c) :
    X ≠ (c : ℂ) • pureProj ψ := by
  intro hEq
  obtain ⟨ε, hε, hgap⟩ :=
    Reach.exists_fidelity_gap_of_not_pureStab_of_wigner_nonneg hp hodd hρ₀ h₀ hψ hns
  have hle := hgap X hX
  rw [hEq, smul_mulVec, dotProduct_smul, pureProj_mulVec, hψ, one_smul, smul_eq_mul,
    hψ, mul_one, Complex.ofReal_re, trace_smul] at hle
  have htr : (pureProj ψ).trace = 1 := by
    rw [← hψ]; simp [pureProj, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
  rw [htr, smul_eq_mul, mul_one, Complex.ofReal_re] at hle
  nlinarith

/-- Support-subgroup and cocycle factorization of any odd-dimensional pure state with nonnegative
discrete Wigner function (holds for **every odd `d`**, prime or composite, and **every finite
register `κ`**): there exist a basepoint `s₀` with `ψ s₀ ≠ 0` and a map
`q : (κ → ZMod d) → (κ → ZMod d)` such that `H = {a | ψ (s₀ + a) ≠ 0}` is an additive subgroup
on which `‖ψ (s₀ + a)‖ = ‖ψ s₀‖` and `(ψ (s₀ + (x + z)) / ψ s₀)` obeys the quadratic-character
cocycle identity. -/
theorem exists_support_cocycle_of_wigner_nonneg (hodd : Odd d) {ψ : (κ → ZMod d) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hW : ∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u) :
    ∃ (s₀ : κ → ZMod d) (q : (κ → ZMod d) → (κ → ZMod d)),
      ψ s₀ ≠ 0 ∧
      (∀ a, ψ (s₀ + a) ≠ 0 → ∀ b, ψ (s₀ + b) ≠ 0 → ψ (s₀ + (a + b)) ≠ 0) ∧
      (∀ a, ψ (s₀ + a) ≠ 0 → ψ (s₀ + (-a)) ≠ 0) ∧
      (∀ a, ψ (s₀ + a) ≠ 0 → ‖ψ (s₀ + a)‖ = ‖ψ s₀‖) ∧
      ∀ x, ψ (s₀ + x) ≠ 0 → ∀ z, ψ (s₀ + z) ≠ 0 →
        (ψ (s₀ + (x + z)) / ψ s₀) =
          (ψ (s₀ + x) / ψ s₀) * (ψ (s₀ + z) / ψ s₀) * chi (q x ⬝ᵥ z) := by
  classical
  obtain ⟨u2, hu2⟩ := isUnit_two_of_odd hodd
  let inv2 : ZMod d := (u2⁻¹ : (ZMod d)ˣ)
  have hex_s₀ : ∃ s₀ : κ → ZMod d, ψ s₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : star ψ ⬝ᵥ ψ = 0 := by simp [dotProduct, hall]
    rw [hψ] at h0
    exact one_ne_zero h0
  obtain ⟨s₀, hs₀⟩ := hex_s₀
  obtain ⟨hH0, hH_inv2, hH_add, hH_neg, hH_sub, hconst⟩ :=
    wigner_nonneg_support_const hodd hW hs₀ hu2
  let H : Set (κ → ZMod d) := {a | ψ (s₀ + a) ≠ 0}
  let φ : (κ → ZMod d) → ℂ := fun a => ψ (s₀ + a) / ψ s₀
  have hφ0 : φ 0 = 1 := by simp [φ, hs₀]
  have hφ_ne : ∀ a ∈ H, φ a ≠ 0 := fun a ha => div_ne_zero ha hs₀
  have hchar := wigner_nonneg_diff_char hodd hW hs₀ hH_add hH_sub hconst
  let ℓ : (κ → ZMod d) → (κ → ZMod d) := fun a =>
    if h : a ∈ H then (hchar a h).choose else 0
  have hL : ∀ a ∈ H, ∀ b ∈ H, φ (a + b) * (φ (a - b))⁻¹ = chi (ℓ a ⬝ᵥ b) := fun a ha b hb => by
    simp only [ℓ, ha, ↓reduceDIte]
    exact (hchar a ha).choose_spec b hb
  have hcoc := cocycle_of_diff_char hodd hu2 hH0 hH_inv2 hH_add hH_neg hφ0 hφ_ne hL
  exact ⟨s₀, fun x => (inv2 * inv2) • (ℓ x - ℓ (-x)), hs₀, hH_add, hH_neg, hconst, hcoc⟩

end DiscreteHudson

end BoundMagicQudit
