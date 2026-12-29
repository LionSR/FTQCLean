/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.WindowChannel

/-!
# Inverse-square noise obstructions with positive rate

For every outer check bound `u` and slack `c > 1`, choose a constant
register length `M`. At every sufficiently large target width `w`,
transform **every** such CSS code into one of width at most `w`,
with both distances multiplied and the same number of logical qubits.
There is one local stochastic phase law of rate `c / w²` for which the
best quantum recovery has entanglement fidelity exactly `2⁻ᴷ`.

For fixed `u, c` the size multiplier is polynomial in `w`. At fixed
`w` it is independent of the outer blocklength. In particular the
construction preserves positive rate and linear distance whenever
the outer family has those properties.
-/

open Matrix Filter SyndromePacking.BranchCode.Blocks

namespace WindowCode.Linked

open Layout

variable {V X Z : Type} [Fintype V] [DecidableEq V] {C : CSSCode V}
  {b M n u w k h r q m : ℕ} {p c : ℝ}

/-- Both row and column weights are bounded separately in each basis. -/
def Sparse (C : CSSCode V) (w : ℕ) : Prop :=
  ∃ (X Z : Type) (_ : Fintype X) (_ : Fintype Z) (A : Matrix X V F2) (D : Matrix Z V F2),
    LinearCode.ofGenerator A = C.C_X ∧ LinearCode.ofGenerator D = C.C_Z ∧
    A.RowWeightLe w ∧ A.ColWeightLe w ∧ D.RowWeightLe w ∧ D.ColWeightLe w

/-- Pointwise symmetry for every nontrivial logical phase, together with
the exact optimum over all quantum recoveries of the full register. -/
def Hidden (C : CSSCode V) (ρ : Finset V → ℝ) : Prop :=
  (∀ z, z ∈ C.C_X.dual → z ∉ C.C_Z → C.HidesPhase ρ z) ∧
  ∀ {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] (U : Encoder C.toStabCode.codeSpace K),
    CSSCode.PhaseOptimum U ρ (1 / 2 ^ C.toStabCode.numLogical)

/-- The optimum is attained for an encoder with exactly the prescribed
logical dimension. -/
theorem Hidden.attained {ρ : Finset V → ℝ} (hh : Hidden C ρ) :
    ∃ U : Encoder C.toStabCode.codeSpace (Fin (2 ^ C.toStabCode.numLogical)),
      CSSCode.PhaseOptimum U ρ (1 / 2 ^ C.toStabCode.numLogical) := by
  have hU := C.toStabCode.codeSpace.nonempty_encoder
  rw [StabCode.finrank_codeSpace] at hU
  obtain ⟨U⟩ := hU
  exact ⟨U, hh.2 U⟩

/-- The same alphabet and layer count work at every outer length. -/
def Transfer (u w b M n : ℕ) [NeZero b] (p : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (C : CSSCode V), Sparse C u →
    ∃ (B : CSSCode (Wire V b M n)) (ρ : Finset (Wire V b M n) → ℝ),
      Sparse B w ∧ B.toStabCode.numLogical = C.toStabCode.numLogical ∧
      B.xDistance = C.xDistance * ↑(b ^ M : ℕ) ∧ B.zDistance = C.zDistance * n ∧
      IsLocalStochastic ρ (fun _ => p) ∧ Hidden B ρ

theorem wire_card (V : Type) [Fintype V] (b M n : ℕ) [NeZero b] :
    Fintype.card (Wire V b M n) = Fintype.card V * (n * b ^ M) := by
  rw [Fintype.card_prod, WindowCode.card]

theorem hidden [Finite X] {A : Matrix X V F2} (P : Layout A r q) [NeZero q]
    [NeZero k] [NeZero h] [NeZero m] (hA : LinearCode.ofGenerator A = C.C_X)
    (hb : MaskBudget (Fintype.card (Label k h (2 * m))) (balanced m) p) :
    Hidden (linked (alphabet k h) (width r (2 * m)) C A (P.time k (2 * m)))
      (P.law k h (balanced m)) := by
  constructor
  · intro z hz hn
    have hu := read_dual hA hz
    have hh := P.hides (k := k) (h := h) (balanced_compl (m := m)) hA hu
      (fun he => hn (phase_mem.mpr ⟨dual.mp hz, he⟩))
    refine ⟨hz, hn, fun f hf => (hh.invariant f hf).trans (Finset.sum_congr rfl fun E _ => ?_)⟩
    congr 1
    apply hf
    rw [add_add_add_comm, F2.vec_add_self, zero_add, add_comm _ z]
    exact reduce hA hz _
  · intro K _ _ _ U
    rw [numLogical hA]
    exact P.optimum hA balanced_compl hb U

abbrev colors (u : ℕ) := u * (u - 1) + 1

/-- Finite criterion separating the four width requirements from the
single-block noise budget. -/
theorem transfer [NeZero u] [NeZero k] [NeZero h] [NeZero m]
    (hw : 2 * alphabet k h ≤ w) (hu : 2 + u ≤ w)
    (hwZ : 8 * width u (2 * m) ≤ w)
    (hd : u * layers u (colors u) k (2 * m) ≤ w)
    (hc : (1 + 2 * u + 4 * width u (2 * m)) * (2 * width u (2 * m)) + u ≤ w)
    (hb : MaskBudget (Fintype.card (Label k h (2 * m))) (balanced m) p) :
    Transfer u w (alphabet k h) (width u (2 * m)) (layers u (colors u) k (2 * m)) p := by
  rintro V _ _ C ⟨X, Z, fX, fZ, A, D, hA, hD, ha, ha', hd', hc'⟩
  obtain ⟨P⟩ := exists_layout ha ha'
  let t := P.time k (2 * m)
  refine ⟨linked (alphabet k h) (width u (2 * m)) C A t, P.law k h (balanced m), ?_,
    numLogical hA, xDistance hA, zDistance hA, P.localStochastic hb, hidden P hA hb⟩
  refine ⟨_, _, inferInstance, inferInstance, checks (alphabet k h) (width u (2 * m)) A t,
    generators (alphabet k h) (width u (2 * m)) A t D, rfl, generated P.separated hA hD,
    fun i => (checks_rows ha i).trans (max_le hw (by omega)),
    fun i => (checks_cols ha' i).trans hu,
    fun i => (generators_rows hd' i).trans (max_le hwZ hd),
    fun i => (generators_cols P.separated ha hc' i).trans hc⟩

/-! ## Tuning the alphabet -/

section Tuning

variable {D K : ℕ} {a : ℝ}

/-- Round down to an alphabet `2^k h` with `D ≤ h < 2D`.
The relative rounding error is at most `1 / (D+1)`. -/
theorem round (hD : 0 < D) (hw : 2 ^ K * (2 * D) ≤ w) :
    ∃ k h, K ≤ k ∧ k ≤ Nat.log 2 w ∧ D ≤ h ∧ h < 2 * D ∧
      2 * alphabet k h ≤ w ∧ w * D ≤ 2 * alphabet k h * (D + 1) := by
  let k := Nat.log 2 (w / (2 * D))
  let h := w / (2 * 2 ^ k)
  have hx := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * D)).mpr hw
  have hh : 2 ^ k * (2 * D) ≤ w := (Nat.le_div_iff_mul_le (by positivity)).mp
    (Nat.pow_log_le_self 2 (Nat.ne_of_gt ((by positivity : 0 < 2 ^ K).trans_le hx)))
  have hb : D ≤ h := (Nat.le_div_iff_mul_le (by positivity)).mpr
    ((show D * (2 * 2 ^ k) = 2 ^ k * (2 * D) by ring).trans_le hh)
  have ht : w < 2 ^ (k + 1) * (2 * D) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_pow_succ_log_self (by decide) _)
  have he : h < 2 * D := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (ht.trans_eq (by ring))
  refine ⟨k, h, Nat.le_log_of_pow_le (by decide) hx, Nat.log_mono_right (Nat.div_le_self _ _),
    hb, he, ?_, ?_⟩
  · exact (show 2 * alphabet k h = h * (2 * 2 ^ k) by unfold alphabet; ring).trans_le
      (Nat.div_mul_le_self _ _)
  · calc
      _ ≤ (2 * 2 ^ k) * (h + 1) * D := Nat.mul_le_mul_right _
        (Nat.lt_mul_div_succ w (by positivity : 0 < 2 * 2 ^ k)).le
      _ = (2 * 2 ^ k) * (h * D + D) := by ring
      _ ≤ (2 * 2 ^ k) * (h * D + h) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by unfold alphabet; ring

theorem tune (hc : 1 < c) :
    ∃ (D : ℕ) (a : ℝ), 0 < D ∧ 1 < a ∧ a * (D + 1 : ℝ) ^ 2 ≤ c * (D : ℝ) ^ 2 := by
  obtain ⟨a, ha, hac⟩ := exists_between hc
  obtain ⟨D, hD⟩ := exists_nat_gt (3 * a / (c - a))
  have hc' := sub_pos.mpr hac
  have ha' := zero_lt_one.trans ha
  have hd := (div_lt_iff₀ hc').mp hD
  have hp : 0 < D := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hD)
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hp
  refine ⟨D, a, hp, ha, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h1 ha'.le,
    mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg (α := ℝ) D)]

theorem slack
    (hc : a * (D + 1 : ℝ) ^ 2 ≤ c * (D : ℝ) ^ 2)
    (hb : w * D ≤ 2 * b * (D + 1)) (hp : 0 ≤ p) (hw : c ≤ (w : ℝ) ^ 2 * p) :
    a ≤ (2 * (b : ℝ)) ^ 2 * p := by
  have he : (w : ℝ) * D ≤ 2 * b * (D + 1 : ℝ) := by exact_mod_cast hb
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (D + 1 : ℝ) ^ 2)
  calc
    _ ≤ c * (D : ℝ) ^ 2 := hc
    _ ≤ (w : ℝ) ^ 2 * p * (D : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = ((w : ℝ) * D) ^ 2 * p := by ring
    _ ≤ (2 * b * (D + 1 : ℝ)) ^ 2 * p :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) hp
    _ = _ := by ring

/-- A fixed even block can absorb the bounded loss of label volume. -/
theorem choose_blocks (hD : 0 < D) (ha : 1 < a) :
    ∃ m : ℕ, 4 ≤ m ∧ ∀ (h b : ℕ) (p : ℝ), h < 2 * D →
      a ≤ (2 * (b : ℝ)) ^ 2 * p → 2 * (h : ℝ) ≤ m.centralBinom * ((b : ℝ) ^ 2 * p) ^ m := by
  obtain ⟨m, hm, h⟩ := ((eventually_ge_atTop 4).and
    ((tendsto_pow_const_div_const_pow_of_one_lt 1 ha).eventually_lt_const
      (show (0 : ℝ) < 1 / (4 * D) by positivity))).exists
  have ha' := zero_lt_one.trans ha
  rw [pow_one, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h
  have hcb : (4 : ℝ) ^ m ≤ (m : ℝ) * m.centralBinom := by
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom m hm).le
  refine ⟨m, hm, fun h' b p hh hb => ?_⟩
  have hd : 2 * (h' : ℝ) ≤ 4 * D := by exact_mod_cast (show 2 * h' ≤ 4 * D by omega)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (4 : ℝ) ^ m)
  calc
    _ ≤ 4 * D * ((m : ℝ) * m.centralBinom) := mul_le_mul hd hcb (by positivity) (by positivity)
    _ = ((m : ℝ) * (4 * D)) * m.centralBinom := by ring
    _ ≤ ((2 * (b : ℝ)) ^ 2 * p) ^ m * m.centralBinom :=
      mul_le_mul_of_nonneg_right (h.le.trans (pow_le_pow_left₀ ha'.le hb _)) (by positivity)
    _ = _ := by
      rw [show (2 * (b : ℝ)) ^ 2 * p = 4 * ((b : ℝ) ^ 2 * p) by ring, mul_pow]
      ring

end Tuning

theorem layers_le {L : ℕ} (hk : 1 ≤ k) :
    layers r q k L ≤ layers r q 1 L * k := by
  unfold layers batch
  calc
    _ ≤ q * (2 * r * (k * L) + 2 * k) * L := by gcongr; omega
    _ = _ := by ring

theorem square_le_two_pow (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

theorem Transfer.mono [NeZero b] {p' : ℝ} (h : Transfer u w b M n p) (hp : p ≤ p') :
    Transfer u w b M n p' := by
  intro V _ _ C hC
  obtain ⟨B, ρ, hB, hk, hx, hz, hs, hh⟩ := h V C hC
  exact ⟨B, ρ, hB, hk, hx, hz, hs.mono (fun _ => hp), hh⟩

/-- **Uniform transformation with polynomial overhead in the target
width.** The same two distance multipliers work at every blocklength.
The register length `M` depends only on the original width `u` and the
chosen constant `c > 1`. The number of layers `n` is at most logarithmic
in the target width. All four new row and column weights are at most `w`. -/
theorem eventually_transfer (hu : 0 < u) (hc : 1 < c) :
    ∃ M K : ℕ, 0 < M ∧ ∀ᶠ w : ℕ in atTop, ∃ b n : ℕ, ∃ _ : NeZero b,
      2 * b ≤ w ∧ 0 < n ∧ n ≤ K * Nat.log 2 w ∧
      n * b ^ M ≤ K * Nat.log 2 w * w ^ M ∧
      ∀ p : ℝ, c ≤ (w : ℝ) ^ 2 * p → Transfer u w b M n p := by
  obtain ⟨D, a, hD, ha, hac⟩ := tune hc
  obtain ⟨m, hm, hm'⟩ := choose_blocks hD ha
  let L := 2 * m
  let M := width u L
  let K := layers u (colors u) 1 L
  let k₀ := max 4 (u * K)
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero u := ⟨hu.ne'⟩
  have hc' := zero_lt_one.trans hc
  refine ⟨M, K, NeZero.pos _, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ k₀ * (2 * D)), eventually_ge_atTop (2 + u),
    eventually_ge_atTop (8 * M), eventually_ge_atTop ((1 + 2 * u + 4 * M) * (2 * M) + u),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (m : ℝ) * c)]
    with w hw hu' hM hcol hscale
  obtain ⟨k, h, hk, hk', hh, hh', hb, hb'⟩ := round hD hw
  have hk4 : 4 ≤ k := (le_max_left _ _).trans hk
  let _ : NeZero k := ⟨by omega⟩
  let _ : NeZero h := ⟨by omega⟩
  let b := alphabet k h
  let n := layers u (colors u) k L
  have h1 : n ≤ K * k := layers_le (by omega)
  have h2 : n ≤ K * Nat.log 2 w := h1.trans (Nat.mul_le_mul_left _ hk')
  have hbw : b ≤ w := by unfold b; omega
  have hd : u * n ≤ w := calc
    _ ≤ u * (K * k) := Nat.mul_le_mul_left _ h1
    _ = (u * K) * k := (mul_assoc _ _ _).symm
    _ ≤ k * k := Nat.mul_le_mul_right _ ((le_max_right _ _).trans hk)
    _ = k ^ 2 := (sq _).symm
    _ ≤ 2 ^ k := square_le_two_pow hk4
    _ ≤ b := Nat.le_mul_of_pos_right _ (by omega : 0 < h)
    _ ≤ w := hbw
  refine ⟨b, n, inferInstance, hb, NeZero.pos _, h2, Nat.mul_le_mul h2
    (Nat.pow_le_pow_left hbw _), fun p hp => ?_⟩
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have hw2 : 0 < (w : ℝ) ^ 2 := by positivity
  let p₀ := c / (w : ℝ) ^ 2
  have hp0 : 0 < p₀ := div_pos hc' hw2
  have hp1 : 2 * (m : ℝ) * p₀ ≤ 1 := by
    rw [show p₀ = _ from rfl, ← mul_div_assoc, div_le_iff₀ hw2, one_mul]
    exact hscale.trans (by nlinarith)
  have hp2 : c ≤ (w : ℝ) ^ 2 * p₀ := le_of_eq (by
    rw [show p₀ = _ from rfl, mul_div_cancel₀ _ hw2.ne'])
  have hbudget := (budget (k := k) (h := h) hp0 hp1).mpr
    (hm' h b p₀ hh' (slack hac hb' hp0.le hp2))
  exact Transfer.mono (transfer hb hu' hM hd hcol hbudget) ((div_le_iff₀' hw2).mpr hp)

end WindowCode.Linked
