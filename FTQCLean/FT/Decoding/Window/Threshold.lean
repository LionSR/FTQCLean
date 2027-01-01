/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Window.Noise
import FTQCLean.Stabilizer.ProductCodes.Homological.Thickening

/-!
# Bounded-degree CSS codes with a hidden logical sign at square-root distance

A sliding window of length `2L` uses `W = b^(2L)` states per layer.
Choose `n = t L W` layers and balance with a repetition code of length
`t L`. The code has both distances exactly `n`, at most `2 n²` sites,
one logical qubit and degree bounds independent of `t`.

One column suffices for the concealed logical phase of `WindowNoise`.
For any `0 < p < 1` with `2b√(p(1-p)) > 1` one can fix `L` independently
of `t`. For fixed relative slack at large `b`, the sufficient rate can
be taken arbitrarily close to `1/(4b²)` from above.
-/

open Finset Matrix ProductSlice SyndromePacking.BranchCode.Blocks

namespace WindowCode.Balanced

variable {b L m t : ℕ} [NeZero b] [NeZero L] {p : ℝ}

def layers (b L t : ℕ) := (t * b ^ (2 * L)) * L

def edges (L t : ℕ) := t * L - 1

instance (b L t : ℕ) [NeZero b] [NeZero L] [NeZero t] : NeZero (layers b L t) :=
  ⟨by unfold layers; have := NeZero.pos b; have := NeZero.pos L; have := NeZero.pos t; positivity⟩

abbrev V (b L t : ℕ) := Site b (2 * L) (layers b L t)

abbrev Physical (b L t : ℕ) := Q (V b L t) (V b L t) (Fin (edges L t + 1)) (Fin (edges L t))

def checksX (b L t : ℕ) [NeZero b] [NeZero L] :=
  hgpHX (bit b (2 * L) (layers b L t)) (openRepCheck (edges L t))

def checksZ (b L t : ℕ) [NeZero b] [NeZero L] :=
  CSSCode.Thickening.phase (bit b (2 * L) (layers b L t)) (openRepCheck (edges L t))
    (phase b (2 * L) (layers b L t)) (fun _ => {0})

def family (b L t : ℕ) [NeZero b] [NeZero L] : CSSCode (Physical b L t) :=
  CSSCode.Thickening.code (code b (2 * L) (layers b L t)) (bit b (2 * L) (layers b L t))
    (openRepCheck (edges L t))

def logical (b L t : ℕ) : Physical b L t → F2 :=
  place (V b L t) (Fin (edges L t)) (0 : Fin (edges L t + 1))
    (logicalZ b (2 * L) (layers b L t))

noncomputable def noise (b m t : ℕ) [NeZero b] : Finset (Physical b (2 * m) t) → ℝ :=
  push (coord (V b (2 * m) t) (Fin (edges (2 * m) t)) (0 : Fin (edges (2 * m) t + 1)))
    (law b (t * b ^ (2 * (2 * m))) (balanced m))

omit [NeZero L] in
theorem size : Fintype.card (Physical b L t) ≤ 2 * (layers b L t) ^ 2 := by
  by_cases h : t * L = 0
  · have he : layers b L t = 0 := by
      unfold layers
      rw [Nat.mul_right_comm, h, zero_mul]
    simp [Physical, Q, V, he, Site]
  have he : edges L t + 1 = t * L := Nat.sub_add_cancel (by omega)
  simp only [Physical, Q, V, Site, State, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, ZMod.card, he]
  have hn : layers b L t * b ^ (2 * L) * (t * L) = layers b L t ^ 2 := by
    unfold layers; ring
  conv_rhs => rw [two_mul]
  exact Nat.add_le_add hn.le ((Nat.mul_le_mul_left _ (Nat.sub_le (t * L) 1)).trans_eq hn)

theorem x_generated : LinearCode.ofGenerator (checksX b L t) = (family b L t).C_X := rfl

omit [NeZero b] [NeZero L] in
theorem rep (r : ℕ) : (fun _ => (1 : F2)) ∈ LinearCode.ofCheck (openRepCheck r) := by
  rw [ofCheck_openRepCheck_eq_span]
  exact Submodule.subset_span (Set.mem_singleton _)

omit [NeZero b] [NeZero L] in
theorem rep_info (r : ℕ) : (LinearCode.ofCheck (openRepCheck r)).IsInfoSet {0} := by
  constructor
  · intro u hu h
    rw [ofCheck_openRepCheck_eq_span, Submodule.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    have ha : a = 0 := by simpa using h 0 (mem_singleton_self _)
    rw [ha, zero_smul]
  · intro v
    let i : ↥({0} : Finset (Fin (r + 1))) := ⟨0, mem_singleton_self _⟩
    refine ⟨_, Submodule.smul_mem _ (v i) (rep r), fun j => ?_⟩
    have he : j = i := Subtype.ext (mem_singleton.mp j.property)
    simp [he]

theorem z_generated : LinearCode.ofGenerator (checksZ b L t) = (family b L t).C_Z :=
  CSSCode.Thickening.generated (C := code b (2 * L) (layers b L t))
    (A := bit b (2 * L) (layers b L t)) (D := phase b (2 * L) (layers b L t)) rfl rfl
    (.inr (finrank_ofCheck_openRepCheck_transpose _)) (fun _ => rep_info _)

theorem degree :
    (checksX b L t).RowWeightLe (2 * b + 2) ∧ (checksX b L t).ColWeightLe 2 ∧
    (checksZ b L t).RowWeightLe (max 4 (2 * (2 * L))) ∧
    (checksZ b L t).ColWeightLe (max (2 + 2 * (2 * L)) (2 * b)) :=
  CSSCode.Thickening.sparsity bit_rows bit_cols phase_rows phase_cols
    (rowWeightLe_openRepCheck _) (colWeightLe_openRepCheck _)

variable [NeZero t]

theorem parameters : (family b L t).toStabCode.numLogical = 1 ∧
    (family b L t).xDistance = layers b L t ∧ (family b L t).zDistance = layers b L t := by
  let A := bit b (2 * L) (layers b L t)
  let B := openRepCheck (edges L t)
  let C := code b (2 * L) (layers b L t)
  have hA : LinearCode.ofGenerator A = C.C_X := rfl
  have hf : CSSCode.Thickening.Full A B := .inr (finrank_ofCheck_openRepCheck_transpose _)
  have hb : LinearCode.ofCheck B ≠ ⊥ := by
    intro h
    have hh := finrank_ofCheck_openRepCheck (edges L t)
    rw [show LinearCode.ofCheck (openRepCheck (edges L t)) = ⊥ from h, finrank_bot] at hh
    exact zero_ne_one hh
  unfold family
  rw [CSSCode.Thickening.numLogical hA hf, CSSCode.Thickening.xDistance hA hf,
    CSSCode.Thickening.zDistance hA hb]
  have he : edges L t + 1 = t * L := Nat.sub_add_cancel
    (Nat.mul_pos (NeZero.pos t) (NeZero.pos L))
  simp only [C, B, numLogical, xDistance, zDistance, finrank_ofCheck_openRepCheck,
    minDist_ofCheck_openRepCheck, he, mul_one, true_and, and_true]
  rw [← Nat.cast_mul]
  congr 1
  unfold layers
  ring

variable [NeZero m]

theorem attack (h : Budget b (balanced m) p) :
    IsLocalStochastic (noise b m t) (fun _ => p) ∧
    (family b (2 * m) t).HidesPhase (noise b m t) (logical b (2 * m) t) := by
  obtain ⟨hn, hs⟩ := balanced_attack h (t * b ^ (2 * (2 * m)))
  refine ⟨ProductSlice.push_ls _ h.rate hn, ?_⟩
  exact CSSCode.Thickening.hides
    (A := bit b (2 * (2 * m)) (layers b (2 * m) t)) rfl (rep _) rfl hs

/-- One law confuses all ideal phase-syndrome decoders. -/
theorem failure (h : Budget b (balanced m) p)
    (dec : Decoder ((family b (2 * m) t).zDistProblem (checksX b (2 * m) t))) :
    1 / 2 ≤ ∑ D with ((family b (2 * m) t).zDistProblem (checksX b (2 * m) t)).L *ᵥ
      dec.residualOfSet D ≠ 0, noise b m t D := by
  obtain ⟨hn, hh⟩ := attack (t := t) h
  exact hh.failure hn.nonneg hn.sum_eq_one x_generated.le dec

omit [NeZero b] in
/-- A finite width of the strip suffices when the branching factor
times the binary Bhattacharyya coefficient is greater than one. -/
theorem exists_budget (hp : 0 < p) (hp' : p < 1) (h : 1 < base b p) :
    ∃ m : ℕ, 0 < m ∧ Budget b (balanced m) p := by
  obtain ⟨m, hm, hg⟩ := exists_block hp hp' zero_le_one h
  rw [one_pow] at hg
  exact ⟨m, by omega, budget_of_gain hp.le hp'.le hg.le⟩

end WindowCode.Balanced

namespace WindowCode

open Filter SyndromePacking

/-- A uniform recovery criterion for sparse CSS codes at square-root
distance. Beyond a size-independent distance, every phase fault law
of rate `p` must admit some decoder with failure below one half.
All check rows and columns in each basis are bounded by `w`.
The decoder can depend on the law and need not be efficient. -/
def Uniform (w : ℕ) (p : ℝ) : Prop :=
  ∃ N : ℕ, ∀ {V X Z : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype Z]
    (C : CSSCode V) (A : Matrix X V F2) (D : Matrix Z V F2),
    LinearCode.ofGenerator A = C.C_X → LinearCode.ofGenerator D = C.C_Z →
    A.RowWeightLe w → A.ColWeightLe w → D.RowWeightLe w → D.ColWeightLe w →
    ∀ d : ℕ, N ≤ d → Fintype.card V ≤ 2 * d ^ 2 → C.XDistGE d → C.ZDistGE d →
    ∀ ρ : Finset V → ℝ, IsLocalStochastic ρ (fun _ => p) →
    ∃ dec : Decoder (C.zDistProblem A),
      (∑ F with (C.zDistProblem A).L *ᵥ dec.residualOfSet F ≠ 0, ρ F) < 1 / 2

variable {a b w m : ℕ} {p c : ℝ}

/-- The sufficient side of the uniform threshold. Only the bit-check
row weight is needed. -/
theorem uniform_of_lt (ha : 0 < a) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (h : base a p < 1) :
    Uniform (a + 1) p := by
  have hz : 0 ≤ base a p := by unfold base; positivity
  have hl := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hz h).eventually_lt_const
    (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and hl)
  refine ⟨N, ?_⟩
  intro V X Z _ _ _ _ C A D hA _ hw _ _ _ d hd hv _ hc ρ hρ
  have hpos := (hN d hd).1
  let P := C.zDistProblem A
  refine ⟨P.minWeightDecoder, (minWeight_logical P.isMinWeight_minWeightDecoder hρ hw ha hp
    hp' h.le ((C.distGE_zDistProblem_iff hA d).mpr hc) hpos).trans_lt ?_⟩
  have hf : (Fintype.card V : ℝ) / (a * (d : ℝ)) ≤ 2 * d := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ (a : ℝ) := by exact_mod_cast ha
    calc
      _ ≤ 2 * (d : ℝ) ^ 2 := by exact_mod_cast hv
      _ ≤ 2 * (d : ℝ) ^ 2 * a := le_mul_of_one_le_right (by positivity) h1
      _ = _ := by ring
  have ht : (d : ℝ) ^ 1 * base a p ^ d < 1 / 4 := (hN d hd).2
  rw [pow_one] at ht
  exact (mul_le_mul_of_nonneg_right hf (pow_nonneg hz d)).trans_lt (by linarith)

/-- A rate `p ≤ 1/(4w²)` suffices for every width `w ≥ 2`. -/
theorem uniform (hw : 2 ≤ w) (hp : 0 ≤ p) (hs : 4 * (w : ℝ) ^ 2 * p ≤ 1) :
    Uniform w p := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show w ≠ 0 by omega)
  have ha : 0 < a := by omega
  have h1 : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hp' : p ≤ 1 / 2 := by
    have he : 2 ≤ 4 * ((a + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr
      ((mul_le_mul_of_nonneg_right he hp).trans hs)
  refine uniform_of_lt ha hp hp' ?_
  have h2 : 0 ≤ p * (1 - p) := mul_nonneg hp (by linarith)
  have hl : base a p ^ 2 < 1 := by
    rw [base, mul_pow, mul_pow, Real.sq_sqrt h2]
    by_cases h : p = 0
    · simp [h]
    have h3 : 4 * (a : ℝ) ^ 2 < 4 * ((a + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    have h4 := (mul_lt_mul_of_pos_right h3 (hp.lt_of_ne (Ne.symm h))).trans_le hs
    nlinarith [sq_nonneg ((a : ℝ) * p)]
  nlinarith [sq_nonneg (base a p - 1)]

/-- Application of the explicit family at any admissible block size. -/
theorem not_uniform_of_budget [NeZero b] [NeZero m] {q : ℝ}
    (h : Budget b (balanced m) p) (hp : p ≤ q)
    (hb : 2 * b + 2 ≤ w) (hm : 8 * m + 2 ≤ w) : ¬Uniform w q := by
  rintro ⟨N, hN⟩
  let t := N + 1
  have ht : NeZero t := ⟨by unfold t; omega⟩
  have hd : N ≤ Balanced.layers b (2 * m) t := by
    unfold Balanced.layers
    have := NeZero.pos m
    have := NeZero.pos b
    exact (Nat.le_succ N).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  have hm0 := NeZero.pos m
  obtain ⟨ha, hc, hd', he⟩ := Balanced.degree (b := b) (L := 2 * m) (t := t)
  obtain ⟨_, hX, hZ⟩ := Balanced.parameters (b := b) (L := 2 * m) (t := t)
  have hh := (Balanced.attack (t := t) h).1.mono (fun _ => hp)
  obtain ⟨dec, hdec⟩ := hN (Balanced.family b (2 * m) t) _ _ Balanced.x_generated
    Balanced.z_generated (ha.mono hb) (hc.mono (by omega)) (hd'.mono (by omega))
    (he.mono (by omega)) _ hd Balanced.size (CSSCode.le_xDistance_iff.mp hX.ge)
    (CSSCode.le_zDistance_iff.mp hZ.ge) _ hh
  exact (Balanced.failure h dec).not_gt hdec

/-- A small explicit choice. For every `b ≥ 4`, width `2b+2` already
admits the obstruction at `p = 1/(2b²)` with four-letter windows. -/
theorem not_uniform_small (hb : 4 ≤ b) (hp : 1 ≤ 2 * (b : ℝ) ^ 2 * p) :
    ¬Uniform (2 * b + 2) p := by
  have : NeZero b := ⟨by omega⟩
  have hb' : 4 ≤ (b : ℝ) := by exact_mod_cast hb
  let q := 1 / (2 * (b : ℝ) ^ 2)
  have he : 0 < 2 * (b : ℝ) ^ 2 := by positivity
  have hq : 0 < q := div_pos zero_lt_one he
  have hq' : 2 * ((1 : ℕ) : ℝ) * q ≤ 1 := by
    rw [show q = _ from rfl, ← mul_div_assoc, div_le_iff₀ he]
    push_cast
    nlinarith
  refine not_uniform_of_budget (b := b) (m := 1)
    ((budget_sparse_iff (by decide) hq hq').mpr ?_)
    ((div_le_iff₀' he).mpr hp) le_rfl (by omega)
  rw [show Nat.centralBinom 1 = 2 by decide, Nat.cast_ofNat, pow_one]
  have hs : (b : ℝ) ^ (2 * 1) * 2 = 2 * (b : ℝ) ^ 2 := by ring
  rw [hs, show q = _ from rfl, ← mul_div_assoc, mul_one, div_self he.ne']

/-- Choose a finite block independently of the alphabet for any
fixed slack above the inverse-square scaling. -/
theorem exists_sparse_budget (hc : 1 < c) :
    ∃ m : ℕ, 4 ≤ m ∧ ∀ (b : ℕ) (p : ℝ), 0 < p → 2 * (m : ℝ) * p ≤ 1 →
      c ≤ (2 * (b : ℝ)) ^ 2 * p → Budget b (balanced m) p := by
  obtain ⟨m, hm, h⟩ := ((eventually_ge_atTop 4).and
    ((tendsto_pow_const_div_const_pow_of_one_lt 1 hc).eventually_lt_const
      (show (0 : ℝ) < 1 from zero_lt_one))).exists
  have hc0 := zero_lt_one.trans hc
  rw [pow_one, div_lt_one (by positivity)] at h
  refine ⟨m, hm, fun b p hp hp' hb => (budget_sparse_iff (by omega) hp hp').mpr ?_⟩
  have he : (4 : ℝ) ^ m ≤ (m : ℝ) * m.centralBinom := by
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom m hm).le
  apply le_of_mul_le_mul_left _ (show 0 < (4 : ℝ) ^ m by positivity)
  rw [mul_one]
  calc
    _ ≤ (m : ℝ) * m.centralBinom := he
    _ ≤ ((2 * (b : ℝ)) ^ 2 * p) ^ m * m.centralBinom :=
      mul_le_mul_of_nonneg_right (h.le.trans (pow_le_pow_left₀ hc0.le hb _)) (by positivity)
    _ = _ := by
      rw [mul_pow, ← pow_mul, mul_pow, pow_mul (2 : ℝ) 2 m, show (2 : ℝ) ^ 2 = 4 by norm_num]
      ring

/-- **Inverse-square width dependence is necessary.** For every
`c > 1`, at all sufficiently large widths `w`, no guarantee of even
a slight advantage is possible at rates `p ≥ c / w²`. Both distances
in the counterexamples are at least the square root of half the
blocklength. Compare `uniform` for `c ≤ 1/4`. -/
theorem eventually_not_uniform (hc : 1 < c) :
    ∀ᶠ w : ℕ in atTop, ∀ p : ℝ, c ≤ (w : ℝ) ^ 2 * p → ¬Uniform w p := by
  obtain ⟨r, hr, hr'⟩ := exists_between hc
  obtain ⟨m, hm, h⟩ := exists_sparse_budget hr
  have hc0 := zero_lt_one.trans hc
  have hgap := sub_pos.mpr hr'
  filter_upwards [eventually_ge_atTop (8 * m + 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (m : ℝ) * c),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (6 * c / (c - r))]
    with w hw h1 h2
  intro p hp
  let b := (w - 2) / 2
  have hb : 2 * b + 2 ≤ w := by unfold b; omega
  have hb' : w ≤ 2 * b + 3 := by unfold b; omega
  have hb0 : NeZero b := ⟨by omega⟩
  have hm0 : NeZero m := ⟨by omega⟩
  have hw0 : 1 ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  have hw2 : 0 < (w : ℝ) ^ 2 := by positivity
  refine not_uniform_of_budget (h b (c / w ^ 2) (div_pos hc0 hw2) ?_ ?_)
    ((div_le_iff₀' hw2).mpr hp) hb hw
  · rw [← mul_div_assoc, div_le_iff₀ hw2, one_mul]
    exact h1.trans (by nlinarith)
  · rw [← mul_div_assoc, le_div_iff₀ hw2]
    have hs := (div_le_iff₀ hgap).mp h2
    have h3 := mul_le_mul_of_nonneg_left hs (show 0 ≤ (w : ℝ) by positivity)
    have h4 : (w : ℝ) ≤ 2 * b + 3 := by exact_mod_cast hb'
    have h5 : (w : ℝ) ^ 2 - 6 * w ≤ (2 * (b : ℝ)) ^ 2 := by
      have hw3 : 3 ≤ (w : ℝ) := by exact_mod_cast (show 3 ≤ w by omega)
      nlinarith [sq_le_sq₀ (sub_nonneg.mpr hw3) (show 0 ≤ 2 * (b : ℝ) by positivity) |>.mpr
        (show (w : ℝ) - 3 ≤ 2 * b by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right h5 hc0.le]

end WindowCode
