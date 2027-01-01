/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.GateRobustness.TwoQubitCartan

/-!
# Qudit `SWAP_d`, fractional `SWAP`, Weyl–Heisenberg gates, and parallel multiplicativity

This file extends `FTQCLean.Quantum.GateRobustness.Thm5` and
`FTQCLean.Quantum.GateRobustness.TwoQubitCartan` to arbitrary finite local dimensions `d ≥ 1` and
parallel multi-gate products:

1. **Weyl–Heisenberg diagonal unitaries in every dimension `d ≥ 1`**
   (`HarrowNielsen.weylOp`, `HarrowNielsen.weylDiag_robustness_eq`):
   for every `d ≥ 1` (`[NeZero d]`) and every unitary of the form
   `U = ∑ p : ZMod d × ZMod d, c p • (weylOp d p.1 p.2 ⊗ₖ (weylOp d p.1 p.2)ᴴ)`,
   all three Harrow–Nielsen robustness measures coincide and satisfy
   `R(ρ(U)) = R_g(U) = R_s(U) = (∑ p, ‖c p‖)² - 1 ≤ d² - 1`.

2. **Exact robustness of the `d`-dimensional `SWAP` gate** (`HarrowNielsen.quditSwap`,
   `HarrowNielsen.quditSwap_robustness_eq`):
   for every `d ≥ 1`, `R(ρ(SWAP_d)) = R_g(SWAP_d) = R_s(SWAP_d) = d² - 1`, generalizing
   `HarrowNielsen.swap2_robustness_eq` (`d = 2`, value `3`) to arbitrary finite dimension and
   showing that the `d² - 1` upper bound is tight in every dimension.

3. **Exact robustness of the `d`-dimensional fractional `SWAP` / exchange gate**
   (`HarrowNielsen.quditFracSwap`, `HarrowNielsen.quditFracSwap_robustness_eq`):
   for every `d ≥ 1` and `θ : ℝ`, the unitary `U_θ = cos θ · I + i sin θ · SWAP_d = e^{i θ SWAP_d}`
   satisfies
   `R(ρ(U_θ)) = R_g(U_θ) = R_s(U_θ) = (√(cos² θ + sin² θ / d²) + ((d² - 1) / d) |sin θ|)² - 1`.

4. **Exact multiplicativity under parallel tensor products**
   (`HarrowNielsen.parallelProd`, `HarrowNielsen.parallelProd_unitary_schmidt_robustness_eq`,
   `HarrowNielsen.exists_unitary_schmidt_of_twoQubit`,
   `HarrowNielsen.twoQubit_parallelProd_robustness_eq`):
   for any two bipartite unitaries admitting orthogonal unitary operator-Schmidt decompositions —
   and in particular unconditionally for **every pair of arbitrary two-qubit unitaries**
   `U₁, U₂ ∈ U(4)` via `HarrowNielsen.exists_cartan_decomp` — their parallel product
   `U₁ ⊗_par U₂` across `(A₁ × A₂) : (B₁ × B₂)` satisfies
   `R(ρ(U₁ ⊗_par U₂)) = R_g(U₁ ⊗_par U₂) = R_s(U₁ ⊗_par U₂)` and exact multiplicativity
   `1 + R_s(U₁ ⊗_par U₂) = (1 + R_s(U₁)) * (1 + R_s(U₂))`.
-/

open Matrix Finset VidalTarrach
open scoped Kronecker ComplexOrder

namespace HarrowNielsen

/-! ### Roots of unity and Weyl–Heisenberg operators on `ZMod d` -/

section WeylHeisenberg

private noncomputable def ωInt' (d : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (d : ℂ))

private theorem ωInt'_add (d : ℕ) (m n : ℤ) : ωInt' d (m + n) = ωInt' d m * ωInt' d n := by
  simp only [ωInt', ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem ωInt'_zero (d : ℕ) : ωInt' d 0 = 1 := by simp [ωInt']

private theorem ωInt'_add_nat_mul (d : ℕ) [NeZero d] (m : ℤ) (q : ℕ) :
    ωInt' d (m + (q : ℤ) * (d : ℤ)) = ωInt' d m := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [ωInt'_add]
  suffices h1 : ωInt' d ((q : ℤ) * (d : ℤ)) = 1 by rw [h1, mul_one]
  simp only [ωInt']
  have harg : 2 * ↑Real.pi * Complex.I * ↑((q : ℤ) * (d : ℤ)) / (d : ℂ) =
      (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; field_simp
  rw [harg]
  exact Complex.exp_nat_mul_two_pi_mul_I q

private theorem star_ωInt' (d : ℕ) (m : ℤ) : star (ωInt' d m) = ωInt' d (-m) := by
  simp only [ωInt', Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

private noncomputable def ωZ' (d : ℕ) (x : ZMod d) : ℂ := ωInt' d (x.val : ℤ)

private theorem ωZ'_zero (d : ℕ) [NeZero d] : ωZ' d 0 = 1 := by simp [ωZ', ωInt'_zero]

private theorem ωZ'_add (d : ℕ) [NeZero d] (x y : ZMod d) :
    ωZ' d (x + y) = ωZ' d x * ωZ' d y := by
  simp only [ωZ', ZMod.val_add]
  have hdiv : (((x.val + y.val) % d : ℕ) : ℤ) + (((x.val + y.val) / d : ℕ) : ℤ) * (d : ℤ) =
      (x.val : ℤ) + (y.val : ℤ) := by
    have hnat : (x.val + y.val) % d + (x.val + y.val) / d * d = x.val + y.val := by
      rw [mul_comm]; exact Nat.mod_add_div (x.val + y.val) d
    exact_mod_cast hnat
  rw [← ωInt'_add_nat_mul d (((x.val + y.val) % d : ℕ) : ℤ) ((x.val + y.val) / d), hdiv,
    ωInt'_add]

private theorem star_ωZ' (d : ℕ) [NeZero d] (x : ZMod d) : star (ωZ' d x) = ωZ' d (-x) := by
  have h1 : ωZ' d x * ωZ' d (-x) = 1 := by rw [← ωZ'_add, add_neg_cancel, ωZ'_zero]
  have h2 : star (ωZ' d x) * ωZ' d x = 1 := by
    simp only [ωZ', star_ωInt', ← ωInt'_add, neg_add_cancel, ωInt'_zero]
  calc star (ωZ' d x) = star (ωZ' d x) * (ωZ' d x * ωZ' d (-x)) := by rw [h1, mul_one]
    _ = (star (ωZ' d x) * ωZ' d x) * ωZ' d (-x) := by ring
    _ = ωZ' d (-x) := by rw [h2, one_mul]

private theorem sum_ωZ'_mul (d : ℕ) [NeZero d] (x : ZMod d) :
    ∑ k : ZMod d, ωZ' d (x * k) = if x = 0 then (d : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx; simp [ωZ'_zero, ZMod.card]
  · simp only [hx, ↓reduceIte]
    have hshift : ∑ k : ZMod d, ωZ' d (x * k) = ωZ' d x * ∑ k : ZMod d, ωZ' d (x * k) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod d)) _ _ fun k => ?_
      change ωZ' d (x * k) = ωZ' d x * ωZ' d (x * (k - 1))
      rw [← ωZ'_add]; congr 1; ring
    have hne1 : ωZ' d x ≠ 1 := by
      intro h1
      rw [ωZ', ωInt', Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
      have hrat : (x.val : ℂ) = (n : ℂ) * (d : ℂ) := by
        have h' : (2 * ↑Real.pi * Complex.I) * ((x.val : ℂ) / (d : ℂ)) =
            (2 * ↑Real.pi * Complex.I) * (n : ℂ) := by
          calc (2 * ↑Real.pi * Complex.I) * ((x.val : ℂ) / (d : ℂ))
              = 2 * ↑Real.pi * Complex.I * ↑x.val / ↑d := by ring
            _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := hn
            _ = (2 * ↑Real.pi * Complex.I) * (n : ℂ) := by ring
        exact (div_eq_iff hd_ne).1 (mul_left_cancel₀ h2pi h')
      have hint : (x.val : ℤ) = n * (d : ℤ) := by exact_mod_cast hrat
      have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).1 h0))
      have hx_lt : x.val < d := x.val_lt
      rcases le_or_gt n 0 with hle | hge
      · have : n * (d : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
        omega
      · have : (d : ℤ) ≤ n * (d : ℤ) := by nlinarith
        omega
    have hmul : (ωZ' d x - 1) * ∑ k : ZMod d, ωZ' d (x * k) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hne1)

/-- The `d`-dimensional Weyl–Heisenberg (clock-and-shift) unitary `W_{a,b} = X^a Z^b` on `ZMod d`:
`(weylOp d a b) i j = ω^{b j}` when `i = j + a` and `0` otherwise. -/
noncomputable def weylOp (d : ℕ) [NeZero d] (a b : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun i j => if i = j + a then ωZ' d (b * j) else 0

theorem weylOp_zero_zero (d : ℕ) [NeZero d] : weylOp d 0 0 = 1 := by
  ext i j
  simp only [weylOp, Matrix.of_apply, add_zero, zero_mul, ωZ'_zero, Matrix.one_apply]

theorem weylOp_mem_unitary (d : ℕ) [NeZero d] (a b : ZMod d) :
    weylOp d a b ∈ Matrix.unitaryGroup (ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  simp only [weylOp, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (i + a)]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, star_ωZ', ← ωZ'_add, neg_add_cancel, ωZ'_zero]
    · have hne : i + a ≠ j + a := fun h => hij (add_right_cancel h)
      simp [hij, hne]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem weylOp_trace_orth (d : ℕ) [NeZero d] (p q : ZMod d × ZMod d) :
    ((weylOp d p.1 p.2)ᴴ * weylOp d q.1 q.2).trace =
      if p = q then (Fintype.card (ZMod d) : ℂ) else 0 := by
  rcases p with ⟨a₁, b₁⟩
  rcases q with ⟨a₂, b₂⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, weylOp,
    Matrix.of_apply, ZMod.card]
  have hrow : ∀ i : ZMod d,
      ∑ k : ZMod d,
        star (if k = i + a₁ then ωZ' d (b₁ * i) else 0) *
          (if k = i + a₂ then ωZ' d (b₂ * i) else 0) =
      if a₁ = a₂ then ωZ' d ((b₂ - b₁) * i) else 0 := by
    intro i
    rw [Finset.sum_eq_single (i + a₁)]
    · by_cases ha : a₁ = a₂
      · subst ha
        simp only [↓reduceIte, star_ωZ', ← ωZ'_add]
        congr 1; ring
      · have hne : i + a₁ ≠ i + a₂ := fun h => ha (add_left_cancel h)
        simp [ha, hne]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hrow]
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [↓reduceIte, Prod.mk.injEq, true_and, sum_ωZ'_mul, sub_eq_zero, eq_comm]
  · simp [ha]

theorem weylOp_conjTranspose_trace_orth (d : ℕ) [NeZero d] (p q : ZMod d × ZMod d) :
    (((weylOp d p.1 p.2)ᴴ)ᴴ * (weylOp d q.1 q.2)ᴴ).trace =
      if p = q then (Fintype.card (ZMod d) : ℂ) else 0 := by
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm, weylOp_trace_orth]
  by_cases hpq : p = q <;> simp [hpq, eq_comm]

/-- Helper phase factor `z / ‖z‖` (or `1` when `z = 0`), unitary and satisfying
`‖z‖ * phaseOf z = z`. -/
private noncomputable def phaseOf (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

private theorem phaseOf_norm (z : ℂ) : ‖phaseOf z‖ = 1 := by
  by_cases hz : z = 0
  · simp [phaseOf, hz]
  · simp only [phaseOf, hz, ↓reduceIte, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.2 hz)]

private theorem norm_mul_phaseOf (z : ℂ) : (‖z‖ : ℂ) * phaseOf z = z := by
  by_cases hz : z = 0
  · simp [phaseOf, hz]
  · simp only [phaseOf, hz, ↓reduceIte]
    have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    exact mul_div_cancel₀ z hne

private theorem star_phaseOf_mul_self (z : ℂ) : star (phaseOf z) * phaseOf z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', phaseOf_norm, Complex.ofReal_one, one_pow]

private theorem phaseOf_mul_star_self (z : ℂ) : phaseOf z * star (phaseOf z) = 1 := by
  rw [mul_comm, star_phaseOf_mul_self]

/-- **Exact robustness of every Weyl–Heisenberg diagonal unitary in dimension `d ≥ 1`**:
if `U = ∑ p, c p • (W_p ⊗ W_pᴴ)` is unitary on `ZMod d × ZMod d`, then
`R(ρ(U)) = R_g(U) = R_s(U) = (∑ p, ‖c p‖)² - 1 ≤ d² - 1`. -/
theorem weylDiag_robustness_eq {d : ℕ} [NeZero d] {c : ZMod d × ZMod d → ℂ}
    (hU : (∑ p : ZMod d × ZMod d, c p • (weylOp d p.1 p.2 ⊗ₖ (weylOp d p.1 p.2)ᴴ)) ∈
      Matrix.unitaryGroup (ZMod d × ZMod d) ℂ) :
    let U := ∑ p : ZMod d × ZMod d, c p • (weylOp d p.1 p.2 ⊗ₖ (weylOp d p.1 p.2)ᴴ)
    stateRob (choiState (krausOp U)) = (∑ p, ‖c p‖) ^ 2 - 1 ∧
      opGlobalRob (krausOp U) = (∑ p, ‖c p‖) ^ 2 - 1 ∧
      opSepRob (krausOp U) = (∑ p, ‖c p‖) ^ 2 - 1 := by
  intro U
  let UA : ZMod d × ZMod d → Matrix (ZMod d) (ZMod d) ℂ :=
    fun p => phaseOf (c p) • weylOp d p.1 p.2
  let UB : ZMod d × ZMod d → Matrix (ZMod d) (ZMod d) ℂ := fun p => (weylOp d p.1 p.2)ᴴ
  have hUA_u : ∀ p, UA p ∈ Matrix.unitaryGroup (ZMod d) ℂ := by
    intro p
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hw : (weylOp d p.1 p.2)ᴴ * weylOp d p.1 p.2 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (weylOp_mem_unitary d p.1 p.2)
    simp only [UA, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hw,
      phaseOf_mul_star_self, one_smul]
  have hUA_orth : ∀ p q, ((UA p)ᴴ * UA q).trace =
      if p = q then (Fintype.card (ZMod d) : ℂ) else 0 := by
    intro p q
    simp only [UA, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
      weylOp_trace_orth]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, smul_eq_mul]
      calc phaseOf (c p) * (star (phaseOf (c p)) * (Fintype.card (ZMod d) : ℂ))
          = (phaseOf (c p) * star (phaseOf (c p))) * (Fintype.card (ZMod d) : ℂ) := by ring
        _ = (Fintype.card (ZMod d) : ℂ) := by rw [phaseOf_mul_star_self, one_mul]
    · simp [hpq]
  have hUB_u : ∀ p, UB p ∈ Matrix.unitaryGroup (ZMod d) ℂ :=
    fun p => conjTranspose_mem_unitaryGroup (weylOp_mem_unitary d p.1 p.2)
  have hUB_orth : ∀ p q, ((UB p)ᴴ * UB q).trace =
      if p = q then (Fintype.card (ZMod d) : ℂ) else 0 :=
    fun p q => weylOp_conjTranspose_trace_orth d p q
  have hdecomp : U = ∑ p : ZMod d × ZMod d, ((‖c p‖ : ℝ) : ℂ) • (UA p ⊗ₖ UB p) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [UA, UB, Matrix.smul_kronecker, smul_smul, norm_mul_phaseOf]
  exact robustness_eq_of_unitary_schmidt hU (fun _ => norm_nonneg _) hUA_u hUA_orth hUB_u
    hUB_orth hdecomp

/-- The `d`-dimensional `SWAP` gate `|i, j⟩ ↦ |j, i⟩` on `ZMod d × ZMod d`. -/
def quditSwap (d : ℕ) [NeZero d] : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

theorem quditSwap_conjTranspose (d : ℕ) [NeZero d] : (quditSwap d)ᴴ = quditSwap d := by
  ext ⟨i, l⟩ ⟨j, m⟩
  simp only [quditSwap, conjTranspose_apply, Matrix.of_apply]
  by_cases h : j = l ∧ m = i
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (i = m ∧ l = j) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
    simp [h, h']

theorem quditSwap_mul_self (d : ℕ) [NeZero d] : quditSwap d * quditSwap d = 1 := by
  ext ⟨i, l⟩ ⟨j, m⟩
  simp only [quditSwap, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (l, i)]
  · by_cases h : (i, l) = (j, m)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (l = m ∧ i = j) := fun ⟨h1, h2⟩ => h (Prod.ext h2 h1)
      simp [h, h']
  · intro r _ hr
    have hnot : ¬ (i = r.2 ∧ l = r.1) := fun ⟨h1, h2⟩ => hr (Prod.ext h2.symm h1.symm)
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem quditSwap_mem_unitary (d : ℕ) [NeZero d] :
    quditSwap d ∈ Matrix.unitaryGroup (ZMod d × ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, quditSwap_conjTranspose,
    quditSwap_mul_self]

/-- Weyl–Heisenberg operator-Schmidt expansion of `SWAP_d`:
`SWAP_d = (1 / d) ∑_{a, b} W_{a,b} ⊗ W_{a,b}ᴴ`. -/
theorem quditSwap_eq_sum_weylOp (d : ℕ) [NeZero d] :
    quditSwap d =
      ∑ p : ZMod d × ZMod d, ((d : ℂ)⁻¹) • (weylOp d p.1 p.2 ⊗ₖ (weylOp d p.1 p.2)ᴴ) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  ext ⟨i, l⟩ ⟨j, m⟩
  simp only [quditSwap, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
    conjTranspose_apply, weylOp, smul_eq_mul, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  have hinner : ∀ a : ZMod d,
      ∑ b : ZMod d,
        (if i = j + a then ωZ' d (b * j) else 0) *
          star (if m = l + a then ωZ' d (b * l) else 0) =
      if i = j + a ∧ m = l + a then (if j - l = 0 then (d : ℂ) else 0) else 0 := by
    intro a
    by_cases h1 : i = j + a
    · by_cases h2 : m = l + a
      · simp only [h1, h2, ↓reduceIte, and_self, star_ωZ', ← ωZ'_add]
        have harg : ∀ b : ZMod d, b * j + -(b * l) = (j - l) * b := fun b => by ring
        simp_rw [harg, sum_ωZ'_mul]
      · simp [h1, h2]
    · simp [h1]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (i - j)]
  · have h1 : i = j + (i - j) := by ring
    by_cases hjl : j = l
    · subst hjl
      have hsub0 : j - j = 0 := sub_self j
      by_cases him : i = m
      · subst him
        simp only [eq_true h1, hsub0, ↓reduceIte, and_self, inv_mul_cancel₀ hd_ne]
      · have hne : m ≠ j + (i - j) := by
          intro h; apply him; linear_combination -h
        simp only [eq_true h1, hne, him, ↓reduceIte, and_false, false_and, mul_zero]
    · have hsub : j - l ≠ 0 := sub_ne_zero.2 hjl
      simp only [eq_true h1, hsub, Ne.symm hjl, ↓reduceIte, and_false, ite_self, mul_zero]
  · intro a _ ha
    have hne : i ≠ j + a := fun h => ha (by linear_combination -h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact robustness of the `d`-dimensional `SWAP` gate for every `d ≥ 1`**:
`R(ρ(SWAP_d)) = R_g(SWAP_d) = R_s(SWAP_d) = d² - 1`. -/
theorem quditSwap_robustness_eq (d : ℕ) [NeZero d] :
    stateRob (choiState (krausOp (quditSwap d))) = (d : ℝ) ^ 2 - 1 ∧
      opGlobalRob (krausOp (quditSwap d)) = (d : ℝ) ^ 2 - 1 ∧
      opSepRob (krausOp (quditSwap d)) = (d : ℝ) ^ 2 - 1 := by
  have hU := quditSwap_mem_unitary d
  rw [quditSwap_eq_sum_weylOp d] at hU
  have hmain := weylDiag_robustness_eq hU
  dsimp only at hmain
  rw [← quditSwap_eq_sum_weylOp d] at hmain
  have hsum : (∑ _p : ZMod d × ZMod d, ‖((d : ℂ)⁻¹)‖) ^ 2 - 1 = (d : ℝ) ^ 2 - 1 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      norm_inv, Complex.norm_natCast]
    have h1 : ((d * d : ℕ) : ℝ) * (d : ℝ)⁻¹ = (d : ℝ) := by
      rw [Nat.cast_mul, mul_assoc, mul_inv_cancel₀ hd_pos.ne', mul_one]
    rw [h1]
  simpa only [hsum] using hmain

/-- The `d`-dimensional fractional `SWAP` (Heisenberg exchange) gate
`U_θ = cos θ · I + i sin θ · SWAP_d = exp(i θ SWAP_d)` on `ZMod d × ZMod d`. -/
noncomputable def quditFracSwap (d : ℕ) [NeZero d] (θ : ℝ) :
    Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  (Real.cos θ : ℂ) • (1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) +
    ((Real.sin θ : ℂ) * Complex.I) • quditSwap d

theorem quditFracSwap_mem_unitary (d : ℕ) [NeZero d] (θ : ℝ) :
    quditFracSwap d θ ∈ Matrix.unitaryGroup (ZMod d × ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simp only [quditFracSwap, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, quditSwap_conjTranspose, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, quditSwap_mul_self]
  have hst_c : star (Real.cos θ : ℂ) = (Real.cos θ : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hst_s : star ((Real.sin θ : ℂ) * Complex.I) = -((Real.sin θ : ℂ) * Complex.I) := by
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have htrig : ((Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
      -((Real.sin θ : ℂ) * Complex.I) * ((Real.sin θ : ℂ) * Complex.I)) = 1 := by
    have h1 : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    linear_combination h1 - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  rw [hst_c, hst_s]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) p q * htrig

/-- **Exact robustness of the `d`-dimensional fractional `SWAP` gate `e^{i θ SWAP_d}`** for every
`d ≥ 1` and every `θ : ℝ`:
`R(ρ(U_θ)) = R_g(U_θ) = R_s(U_θ) = (√(cos² θ + sin² θ / d²) + ((d² - 1) / d) |sin θ|)² - 1`. -/
theorem quditFracSwap_robustness_eq (d : ℕ) [NeZero d] (θ : ℝ) :
    let val := (Real.sqrt (Real.cos θ ^ 2 + Real.sin θ ^ 2 / (d : ℝ) ^ 2) +
        ((d : ℝ) ^ 2 - 1) / (d : ℝ) * |Real.sin θ|) ^ 2 - 1
    stateRob (choiState (krausOp (quditFracSwap d θ))) = val ∧
      opGlobalRob (krausOp (quditFracSwap d θ)) = val ∧
      opSepRob (krausOp (quditFracSwap d θ)) = val := by
  intro val
  let c : ZMod d × ZMod d → ℂ := fun p =>
    (if p = (0, 0) then (Real.cos θ : ℂ) else 0) + ((Real.sin θ : ℂ) * Complex.I) * (d : ℂ)⁻¹
  have hdecomp : quditFracSwap d θ =
      ∑ p : ZMod d × ZMod d, c p • (weylOp d p.1 p.2 ⊗ₖ (weylOp d p.1 p.2)ᴴ) := by
    have h1 : (1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) =
        weylOp d 0 0 ⊗ₖ (weylOp d 0 0)ᴴ := by
      rw [weylOp_zero_zero, Matrix.conjTranspose_one, Matrix.one_kronecker_one]
    simp only [c, add_smul, Finset.sum_add_distrib]
    have hfirst : ∑ p : ZMod d × ZMod d,
        (if p = (0, 0) then (Real.cos θ : ℂ) else 0) • (weylOp d p.1 p.2 ⊗ₖ (weylOp d p.1 p.2)ᴴ) =
        (Real.cos θ : ℂ) • (1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) := by
      rw [Finset.sum_eq_single (0, 0)]
      · simp [h1]
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsecond : ∑ p : ZMod d × ZMod d,
        (((Real.sin θ : ℂ) * Complex.I) * (d : ℂ)⁻¹) • (weylOp d p.1 p.2 ⊗ₖ (weylOp d p.1 p.2)ᴴ) =
        ((Real.sin θ : ℂ) * Complex.I) • quditSwap d := by
      rw [quditSwap_eq_sum_weylOp d, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => by rw [smul_smul]
    rw [hfirst, hsecond]; rfl
  have hU := quditFracSwap_mem_unitary d θ
  rw [hdecomp] at hU
  have hmain := weylDiag_robustness_eq hU
  dsimp only at hmain
  rw [← hdecomp] at hmain
  have hsum_eq : ∑ p : ZMod d × ZMod d, ‖c p‖ =
      Real.sqrt (Real.cos θ ^ 2 + Real.sin θ ^ 2 / (d : ℝ) ^ 2) +
        ((d : ℝ) ^ 2 - 1) / (d : ℝ) * |Real.sin θ| := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : ZMod d × ZMod d))]
    have h0 : ‖c (0, 0)‖ = Real.sqrt (Real.cos θ ^ 2 + Real.sin θ ^ 2 / (d : ℝ) ^ 2) := by
      have hc0 : c (0, 0) = (Real.cos θ : ℂ) + ((Real.sin θ / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
        simp only [c, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_natCast]
        rw [div_eq_mul_inv]; ring
      have hre : (c (0, 0)).re = Real.cos θ := by
        rw [hc0]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im]
        ring
      have him : (c (0, 0)).im = Real.sin θ / (d : ℝ) := by
        rw [hc0]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      have hsq : ‖c (0, 0)‖ ^ 2 = Real.cos θ ^ 2 + Real.sin θ ^ 2 / (d : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hrest : ∑ p ∈ Finset.univ.erase ((0, 0) : ZMod d × ZMod d), ‖c p‖ =
        ((d : ℝ) ^ 2 - 1) / (d : ℝ) * |Real.sin θ| := by
      have hterm : ∀ p ∈ Finset.univ.erase ((0, 0) : ZMod d × ZMod d),
          ‖c p‖ = |Real.sin θ| / (d : ℝ) := by
        intro p hp
        have hne : p ≠ (0, 0) := (Finset.mem_erase.1 hp).1
        simp only [c, hne, ↓reduceIte, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one, norm_inv, Complex.norm_natCast, div_eq_mul_inv]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        ZMod.card, nsmul_eq_mul]
      have hd2_ge : 1 ≤ d * d := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne d))
        (Nat.pos_of_ne_zero (NeZero.ne d))
      rw [Nat.cast_sub hd2_ge, Nat.cast_mul, Nat.cast_one]
      ring
    rw [h0, hrest]
  simpa only [hsum_eq, val] using hmain

end WeylHeisenberg

/-! ### Parallel tensor products and exact multiplicativity for all two-qubit unitaries -/

section ParallelMultiplicativity

/-- Parallel tensor product `U₁ ⊗_par U₂` of two bipartite operators `U₁` on `A₁ × B₁` and `U₂` on
`A₂ × B₂`, grouped across the bipartition `(A₁ × A₂) : (B₁ × B₂)`. -/
def parallelProd {A₁ B₁ A₂ B₂ : Type*}
    (U₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (U₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ :=
  Matrix.of fun p q => U₁ (p.1.1, p.2.1) (q.1.1, q.2.1) * U₂ (p.1.2, p.2.2) (q.1.2, q.2.2)

theorem parallelProd_mem_unitary {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂]
    {U₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {U₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (A₁ × B₁) ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup (A₂ × B₂) ℂ) :
    parallelProd U₁ U₂ ∈ Matrix.unitaryGroup ((A₁ × A₂) × (B₁ × B₂)) ℂ := by
  have h1 : U₁ᴴ * U₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU₁
  have h2 : U₂ᴴ * U₂ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU₂
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
  simp only [parallelProd, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  have hfactor :
      ∑ r : (A₁ × A₂) × (B₁ × B₂),
        star (U₁ (r.1.1, r.2.1) (a₁, b₁) * U₂ (r.1.2, r.2.2) (a₂, b₂)) *
          (U₁ (r.1.1, r.2.1) (a₁', b₁') * U₂ (r.1.2, r.2.2) (a₂', b₂')) =
      (∑ r₁ : A₁ × B₁, star (U₁ r₁ (a₁, b₁)) * U₁ r₁ (a₁', b₁')) *
        (∑ r₂ : A₂ × B₂, star (U₂ r₂ (a₂, b₂)) * U₂ r₂ (a₂', b₂')) := by
    let e : (A₁ × A₂) × (B₁ × B₂) ≃ (A₁ × B₁) × (A₂ × B₂) :=
      { toFun := fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))
        invFun := fun s => ((s.1.1, s.2.1), (s.1.2, s.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.sum_equiv e _ (fun s =>
      (star (U₁ s.1 (a₁, b₁)) * U₁ s.1 (a₁', b₁')) *
        (star (U₂ s.2 (a₂, b₂)) * U₂ s.2 (a₂', b₂')))
      (fun r => by simp only [e, Equiv.coe_fn_mk, star_mul']; ring)]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.mul_sum]
  rw [hfactor]
  have h1e := congrFun (congrFun h1 (a₁, b₁)) (a₁', b₁')
  have h2e := congrFun (congrFun h2 (a₂, b₂)) (a₂', b₂')
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h1e h2e
  rw [h1e, h2e]
  by_cases hp1 : (a₁, b₁) = (a₁', b₁')
  · by_cases hp2 : (a₂, b₂) = (a₂', b₂')
    · rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      simp
    · have hne : ((a₁, a₂), (b₁, b₂)) ≠ ((a₁', a₂'), (b₁', b₂')) := fun h => hp2 (by
        rcases Prod.mk.inj h with ⟨ha, hb⟩
        exact Prod.ext (Prod.mk.inj ha).2 (Prod.mk.inj hb).2)
      simp [hp1, hp2, hne]
  · have hne : ((a₁, a₂), (b₁, b₂)) ≠ ((a₁', a₂'), (b₁', b₂')) := fun h => hp1 (by
      rcases Prod.mk.inj h with ⟨ha, hb⟩
      exact Prod.ext (Prod.mk.inj ha).1 (Prod.mk.inj hb).1)
    simp [hp1, hne]

private theorem trace_kronecker_orth {X₁ X₂ κ₁ κ₂ : Type*}
    [Fintype X₁] [Fintype X₂] [DecidableEq κ₁] [DecidableEq κ₂]
    {W₁ : κ₁ → Matrix X₁ X₁ ℂ} {W₂ : κ₂ → Matrix X₂ X₂ ℂ}
    (h1 : ∀ j j', ((W₁ j)ᴴ * W₁ j').trace = if j = j' then (Fintype.card X₁ : ℂ) else 0)
    (h2 : ∀ k k', ((W₂ k)ᴴ * W₂ k').trace = if k = k' then (Fintype.card X₂ : ℂ) else 0) :
    ∀ p q : κ₁ × κ₂, (((W₁ p.1 ⊗ₖ W₂ p.2)ᴴ) * (W₁ q.1 ⊗ₖ W₂ q.2)).trace =
      if p = q then (Fintype.card (X₁ × X₂) : ℂ) else 0 := by
  rintro ⟨j, k⟩ ⟨j', k'⟩
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    h1 j j', h2 k k', Fintype.card_prod, Nat.cast_mul]
  by_cases hj : j = j' <;> by_cases hk : k = k' <;> simp [hj, hk]

private theorem parallelProd_sum_kronecker {A₁ B₁ A₂ B₂ κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂]
    {s₁ : κ₁ → ℝ} {s₂ : κ₂ → ℝ}
    {UA₁ : κ₁ → Matrix A₁ A₁ ℂ} {UB₁ : κ₁ → Matrix B₁ B₁ ℂ}
    {UA₂ : κ₂ → Matrix A₂ A₂ ℂ} {UB₂ : κ₂ → Matrix B₂ B₂ ℂ} :
    parallelProd (∑ j : κ₁, (s₁ j : ℂ) • (UA₁ j ⊗ₖ UB₁ j))
      (∑ k : κ₂, (s₂ k : ℂ) • (UA₂ k ⊗ₖ UB₂ k)) =
      ∑ p : κ₁ × κ₂, ((s₁ p.1 * s₂ p.2 : ℝ) : ℂ) •
        ((UA₁ p.1 ⊗ₖ UA₂ p.2) ⊗ₖ (UB₁ p.1 ⊗ₖ UB₂ p.2)) := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
  simp only [parallelProd, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    kroneckerMap_apply, smul_eq_mul, Fintype.sum_prod_type, Complex.ofReal_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **Exact multiplicativity of `1 + R`, `1 + R_g`, `1 + R_s` for parallel products of
unitary-Schmidt unitaries**: if `U₁` and `U₂` each admit an orthogonal unitary operator-Schmidt
decomposition, then `U₁ ⊗_par U₂` satisfies `R(ρ) = R_g = R_s` and
`1 + R_s(U₁ ⊗_par U₂) = (1 + R_s(U₁)) * (1 + R_s(U₂))`. -/
theorem parallelProd_unitary_schmidt_robustness_eq {A₁ B₁ A₂ B₂ κ₁ κ₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂] [Fintype κ₁] [Fintype κ₂]
    [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂]
    [DecidableEq κ₁] [DecidableEq κ₂] [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    {U₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} (hU₁ : U₁ ∈ Matrix.unitaryGroup (A₁ × B₁) ℂ)
    {s₁ : κ₁ → ℝ} (hs₁ : ∀ j, 0 ≤ s₁ j)
    {UA₁ : κ₁ → Matrix A₁ A₁ ℂ} (hUA₁_u : ∀ j, UA₁ j ∈ Matrix.unitaryGroup A₁ ℂ)
    (hUA₁_o : ∀ j j', ((UA₁ j)ᴴ * UA₁ j').trace = if j = j' then (Fintype.card A₁ : ℂ) else 0)
    {UB₁ : κ₁ → Matrix B₁ B₁ ℂ} (hUB₁_u : ∀ j, UB₁ j ∈ Matrix.unitaryGroup B₁ ℂ)
    (hUB₁_o : ∀ j j', ((UB₁ j)ᴴ * UB₁ j').trace = if j = j' then (Fintype.card B₁ : ℂ) else 0)
    (hd₁ : U₁ = ∑ j : κ₁, (s₁ j : ℂ) • (UA₁ j ⊗ₖ UB₁ j))
    {U₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ} (hU₂ : U₂ ∈ Matrix.unitaryGroup (A₂ × B₂) ℂ)
    {s₂ : κ₂ → ℝ} (hs₂ : ∀ k, 0 ≤ s₂ k)
    {UA₂ : κ₂ → Matrix A₂ A₂ ℂ} (hUA₂_u : ∀ k, UA₂ k ∈ Matrix.unitaryGroup A₂ ℂ)
    (hUA₂_o : ∀ k k', ((UA₂ k)ᴴ * UA₂ k').trace = if k = k' then (Fintype.card A₂ : ℂ) else 0)
    {UB₂ : κ₂ → Matrix B₂ B₂ ℂ} (hUB₂_u : ∀ k, UB₂ k ∈ Matrix.unitaryGroup B₂ ℂ)
    (hUB₂_o : ∀ k k', ((UB₂ k)ᴴ * UB₂ k').trace = if k = k' then (Fintype.card B₂ : ℂ) else 0)
    (hd₂ : U₂ = ∑ k : κ₂, (s₂ k : ℂ) • (UA₂ k ⊗ₖ UB₂ k)) :
    stateRob (choiState (krausOp (parallelProd U₁ U₂))) =
        opGlobalRob (krausOp (parallelProd U₁ U₂)) ∧
      opGlobalRob (krausOp (parallelProd U₁ U₂)) = opSepRob (krausOp (parallelProd U₁ U₂)) ∧
      1 + opSepRob (krausOp (parallelProd U₁ U₂)) =
        (1 + opSepRob (krausOp U₁)) * (1 + opSepRob (krausOp U₂)) := by
  have h1 := robustness_eq_of_unitary_schmidt hU₁ hs₁ hUA₁_u hUA₁_o hUB₁_u hUB₁_o hd₁
  have h2 := robustness_eq_of_unitary_schmidt hU₂ hs₂ hUA₂_u hUA₂_o hUB₂_u hUB₂_o hd₂
  have hd : parallelProd U₁ U₂ =
      ∑ p : κ₁ × κ₂, ((s₁ p.1 * s₂ p.2 : ℝ) : ℂ) •
        ((UA₁ p.1 ⊗ₖ UA₂ p.2) ⊗ₖ (UB₁ p.1 ⊗ₖ UB₂ p.2)) := by
    rw [hd₁, hd₂]; exact parallelProd_sum_kronecker
  have hprod := robustness_eq_of_unitary_schmidt (parallelProd_mem_unitary hU₁ hU₂)
    (fun p : κ₁ × κ₂ => mul_nonneg (hs₁ p.1) (hs₂ p.2))
    (fun p : κ₁ × κ₂ => kronecker_mem_unitaryGroup (hUA₁_u p.1) (hUA₂_u p.2))
    (trace_kronecker_orth hUA₁_o hUA₂_o)
    (fun p : κ₁ × κ₂ => kronecker_mem_unitaryGroup (hUB₁_u p.1) (hUB₂_u p.2))
    (trace_kronecker_orth hUB₁_o hUB₂_o) hd
  have hsum_prod : ∑ p : κ₁ × κ₂, s₁ p.1 * s₂ p.2 = (∑ j : κ₁, s₁ j) * (∑ k : κ₂, s₂ k) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by dsimp only; rw [Finset.mul_sum]
  refine ⟨hprod.1.trans hprod.2.1.symm, hprod.2.1.trans hprod.2.2.symm, ?_⟩
  rw [hprod.2.2, h1.2.2, h2.2.2, hsum_prod]
  ring

/-- Every two-qubit unitary `U ∈ U(4)` admits an explicit four-term orthogonal unitary
operator-Schmidt decomposition (via `HarrowNielsen.exists_cartan_decomp`). -/
theorem exists_unitary_schmidt_of_twoQubit {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    ∃ (s : Fin 4 → ℝ) (UA UB : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k, 0 ≤ s k) ∧
      (∀ k, UA k ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ j k, ((UA j)ᴴ * UA k).trace = if j = k then (Fintype.card (Fin 2) : ℂ) else 0) ∧
      (∀ k, UB k ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ j k, ((UB j)ᴴ * UB k).trace = if j = k then (Fintype.card (Fin 2) : ℂ) else 0) ∧
      U = ∑ k : Fin 4, (s k : ℂ) • (UA k ⊗ₖ UB k) := by
  obtain ⟨LA, LB, RA, RB, c, hLA, _, hLB, _, hRA, _, hRB, _, _, hdecomp⟩ :=
    exists_cartan_decomp hU
  let UA : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun k => phaseOf (c k) • (LA * pauli2 k * RA)
  let UB : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun k => LB * pauli2 k * RB
  have hLA_u : LAᴴ * LA = 1 := Matrix.mem_unitaryGroup_iff'.mp hLA
  have hLB_u : LBᴴ * LB = 1 := Matrix.mem_unitaryGroup_iff'.mp hLB
  have hRA_u' : RA * RAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hRA
  have hRB_u' : RB * RBᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hRB
  refine ⟨fun k => ‖c k‖, UA, UB, fun _ => norm_nonneg _, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hcore : LA * pauli2 k * RA ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ hLA (pauli2_mem_unitary k)) hRA
    have hcc : (LA * pauli2 k * RA)ᴴ * (LA * pauli2 k * RA) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hcore
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [UA, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc,
      phaseOf_mul_star_self, one_smul]
  · intro j k
    have hcore : ((LA * pauli2 j * RA)ᴴ * (LA * pauli2 k * RA)).trace =
        if j = k then (Fintype.card (Fin 2) : ℂ) else 0 := by
      have hmul : (LA * pauli2 j * RA)ᴴ * (LA * pauli2 k * RA) =
          RAᴴ * ((pauli2 j)ᴴ * pauli2 k) * RA := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc LAᴴ LA, hLA_u, Matrix.one_mul]
      rw [hmul, Matrix.trace_mul_cycle, hRA_u', Matrix.one_mul, pauli2_trace_orth j k]
    simp only [UA, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, hcore]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, smul_eq_mul]
      calc phaseOf (c j) * (star (phaseOf (c j)) * (Fintype.card (Fin 2) : ℂ))
          = (phaseOf (c j) * star (phaseOf (c j))) * (Fintype.card (Fin 2) : ℂ) := by ring
        _ = (Fintype.card (Fin 2) : ℂ) := by rw [phaseOf_mul_star_self, one_mul]
    · simp [hjk]
  · intro k
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hLB (pauli2_mem_unitary k)) hRB
  · intro j k
    have hmul : (LB * pauli2 j * RB)ᴴ * (LB * pauli2 k * RB) =
        RBᴴ * ((pauli2 j)ᴴ * pauli2 k) * RB := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc LBᴴ LB, hLB_u, Matrix.one_mul]
    simp only [UB, hmul, Matrix.trace_mul_cycle, hRB_u', Matrix.one_mul, pauli2_trace_orth j k]
  · rw [hdecomp, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [UA, UB, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
      Matrix.smul_kronecker, smul_smul, norm_mul_phaseOf]

/-- **Unconditional exact robustness equality and multiplicativity for parallel products of
arbitrary two-qubit unitaries**: for **every** `U₁, U₂ ∈ U(4)`, their parallel 4-qubit gate
`U₁ ⊗_par U₂` across `(Fin 2 × Fin 2) : (Fin 2 × Fin 2)` satisfies
`R(ρ(U₁ ⊗_par U₂)) = R_g(U₁ ⊗_par U₂) = R_s(U₁ ⊗_par U₂)` and
`1 + R_s(U₁ ⊗_par U₂) = (1 + R_s(U₁)) * (1 + R_s(U₂))`. -/
theorem twoQubit_parallelProd_robustness_eq
    {U₁ U₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hU₂ : U₂ ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    stateRob (choiState (krausOp (parallelProd U₁ U₂))) =
        opGlobalRob (krausOp (parallelProd U₁ U₂)) ∧
      opGlobalRob (krausOp (parallelProd U₁ U₂)) = opSepRob (krausOp (parallelProd U₁ U₂)) ∧
      1 + opSepRob (krausOp (parallelProd U₁ U₂)) =
        (1 + opSepRob (krausOp U₁)) * (1 + opSepRob (krausOp U₂)) := by
  obtain ⟨s₁, UA₁, UB₁, hs₁, hUA₁_u, hUA₁_o, hUB₁_u, hUB₁_o, hd₁⟩ :=
    exists_unitary_schmidt_of_twoQubit hU₁
  obtain ⟨s₂, UA₂, UB₂, hs₂, hUA₂_u, hUA₂_o, hUB₂_u, hUB₂_o, hd₂⟩ :=
    exists_unitary_schmidt_of_twoQubit hU₂
  exact parallelProd_unitary_schmidt_robustness_eq hU₁ hs₁ hUA₁_u hUA₁_o hUB₁_u hUB₁_o hd₁
    hU₂ hs₂ hUA₂_u hUA₂_o hUB₂_u hUB₂_o hd₂

end ParallelMultiplicativity

end HarrowNielsen
