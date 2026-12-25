/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricHamiltonian

/-!
# The toric code on the Nishimori line: failure probability, domain walls, Nishimori's inequality

Independent phase flips of probability `0 < p < 1` on the `L × L` torus. The probability of the
class `e + C_Z` is a constant times the random-bond Ising partition function `Z(e)` at the
Nishimori temperature `K_p` (`Toric.cosetProb_eq_rbimPartition`). This file draws the exact
finite-volume consequences of Dennis–Kitaev–Landahl–Preskill, *Topological quantum memory*,
J. Math. Phys. 43, 4452 (2002), §IV, and of Nishimori's gauge theory.

## Main results

* `Toric.one_sub_succProb_eq`: **failure probability as domain-wall ratios.** For every decoder
  `Q` that returns a correction of the right syndrome,
  `P_fail(Q) = E_e [∑_{w ≠ 0} Z(Q_{∂e} + ℓ_w) / ∑_w Z(Q_{∂e} + ℓ_w)]`, `ℓ_w` the four homology
  classes of closed loops (`Toric.loops`).
* `Toric.sum_errorProb_mul_rbimPartition_div`: **the domain-wall identity**
  `E_e [Z(e + λ) / Z(e)] = 1` for every `λ`, and `Toric.sum_errorProb_mul_log_le`: the mean
  domain-wall free energy `E_e[-log (Z(e + λ) / Z(e))]` is nonnegative.
* `Toric.succProb_le_of_isRBIMMax`: **optimal decoding temperature.** A decoder choosing in each
  syndrome fibre a class of largest partition function at the Nishimori temperature is a
  maximum-likelihood decoder, so it succeeds at least as often as every other decoder, in
  particular as the decoders that maximize `Z` at any other temperature `K'`, and as the
  minimum-weight decoder (`K' = ∞`). This is Bayes optimality; the content is the identification
  of maximum likelihood with `argmax Z_{K_p}`.
* `Toric.nishimori_corr_eq`, `Toric.abs_nishimori_corr_le`: **Nishimori's inequality** on the
  finite torus, for any inverse temperature `K` and any two faces `f, g`:
  `[⟨σ_f σ_g⟩_K] = [⟨σ_f σ_g⟩_{K_p} ⟨σ_f σ_g⟩_K]`, hence
  `|[⟨σ_f σ_g⟩_K]| ≤ [|⟨σ_f σ_g⟩_{K_p}|]`, `[·]` the average over the errors.

Sources: E. Dennis, A. Kitaev, A. Landahl and J. Preskill, J. Math. Phys. 43, 4452 (2002), §IV
(eqs. (32)–(36)); H. Nishimori, Prog. Theor. Phys. 66, 1169 (1981) (the correlation inequality,
obtained there by the same gauge transformation); H. Nishimori, J. Phys. Soc. Jpn. 62, 2973
(1993) (decoding is best at the Nishimori temperature).

Not proved here: any statement about the infinite-volume phase diagram, such as the verticality
or reentrance of the ferromagnetic phase boundary below the Nishimori point.
-/

open Finset

namespace CosetDecoding

variable {V : Type*} [AddCommGroup V] [Fintype V] {S : AddSubgroup V} {p : V → ℝ}

theorem cosetProb_pos (hp : ∀ e, 0 < p e) (v : V) : 0 < cosetProb S p v := by
  classical
  unfold cosetProb
  refine lt_of_lt_of_le (hp v) ?_
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun e => if e - v ∈ S then p e else 0)
    (fun e _ => by split_ifs <;> [exact (hp e).le; exact le_rfl]) (mem_univ v))
  simp [S.zero_mem]

/-- **The domain-wall identity.** Averaged over the errors, the probability of the shifted class
`e + λ` relative to the class of `e` is `1`, whatever the shift `λ`. -/
theorem sum_mul_cosetProb_div (hp : ∀ e, 0 < p e) (l : V) :
    ∑ e, p e * (cosetProb S p (e + l) / cosetProb S p e) = ∑ e, p e := by
  classical
  have hmem : ∀ e e' : V, e' - (e + l) ∈ S ↔ e - (e' - l) ∈ S := fun e e' => by
    rw [← S.neg_mem_iff, neg_sub]
    constructor <;> intro h <;> convert h using 1 <;> abel
  calc ∑ e, p e * (cosetProb S p (e + l) / cosetProb S p e)
      = ∑ e, ∑ e', if e' - (e + l) ∈ S then p e' * (p e / cosetProb S p e) else 0 := by
        refine sum_congr rfl fun e _ => ?_
        rw [cosetProb, div_eq_mul_inv, sum_mul, mul_sum]
        refine sum_congr rfl fun e' _ => ?_
        split_ifs <;> ring
    _ = ∑ e', p e' * ∑ e, if e - (e' - l) ∈ S then p e / cosetProb S p (e' - l) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun e' _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [hmem]
        split_ifs with h
        · rw [cosetProb_congr h]
        · simp
    _ = ∑ e', p e' := by
        refine sum_congr rfl fun e' _ => ?_
        have hsum : (∑ e, if e - (e' - l) ∈ S then p e / cosetProb S p (e' - l) else 0) =
            cosetProb S p (e' - l) / cosetProb S p (e' - l) := by
          rw [cosetProb, sum_div]
          refine sum_congr rfl fun e _ => ?_
          split_ifs <;> simp
        rw [hsum, div_self (cosetProb_pos hp _).ne', mul_one]

omit [AddCommGroup V] in
/-- Grouping the errors by syndrome. -/
theorem sum_mul_comp_eq_sum_synProb {Syn : Type*} [Fintype Syn] (σ : V → Syn) (G : Syn → ℝ) :
    ∑ e, p e * G (σ e) = ∑ s, synProb σ p s * G s := by
  classical
  unfold synProb
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp [ite_mul]

end CosetDecoding

namespace Toric

variable {L : ℕ}

open CosetDecoding

theorem sum_errorProb {p : ℝ} : ∑ e : Edge L → F2, errorProb p e = 1 := by
  unfold errorProb
  rw [← Fintype.prod_sum (fun _ (x : F2) => if x = 1 then p else 1 - p)]
  refine prod_eq_one fun _ _ => ?_
  rw [show (univ : Finset F2) = {0, 1} from by decide, sum_pair (by decide)]
  simp [show (0 : F2) ≠ 1 from by decide]

theorem errorProb_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (e : Edge L → F2) :
    0 < errorProb p e :=
  prod_pos fun q _ => by split_ifs <;> linarith

theorem rbimPartition_pos (β : ℝ) (e : Edge L → F2) : 0 < rbimPartition β e :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- The constant relating class probabilities and partition functions. -/
private theorem const_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < Real.sqrt (p * (1 - p)) ^ (2 * L ^ 2) / 2 := by
  have : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  positivity

/-! ### The domain-wall identity -/

/-- **The domain-wall identity on the Nishimori line.** For every shift `λ` of the couplings,
`E_e [Z(e + λ) / Z(e)] = 1`: the free-energy cost of inserting `λ` satisfies
`E[e^{-ΔF}] = 1`. -/
theorem sum_errorProb_mul_rbimPartition_div (hL : 2 ≤ L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (l : Edge L → F2) :
    ∑ e, errorProb p e *
        (rbimPartition (nishimoriBeta p) (e + l) / rbimPartition (nishimoriBeta p) e) = 1 := by
  rw [← sum_errorProb (L := L) (p := p), ← sum_mul_cosetProb_div
    (S := (toricCode L hL).C_Z.toAddSubgroup) (errorProb_pos hp0 hp1) l]
  refine sum_congr rfl fun e _ => ?_
  rw [cosetProb_eq_rbimPartition hL hp0 hp1, cosetProb_eq_rbimPartition hL hp0 hp1,
    mul_div_mul_left _ _ (const_pos hp0 hp1).ne']

/-- **The mean domain-wall free energy is nonnegative**: `E_e [log (Z(e + λ) / Z(e))] ≤ 0`. -/
theorem sum_errorProb_mul_log_le (hL : 2 ≤ L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (l : Edge L → F2) :
    ∑ e, errorProb p e *
        Real.log (rbimPartition (nishimoriBeta p) (e + l) / rbimPartition (nishimoriBeta p) e)
      ≤ 0 := by
  have h := sum_errorProb_mul_rbimPartition_div hL hp0 hp1 l
  calc _ ≤ ∑ e, errorProb p e *
        (rbimPartition (nishimoriBeta p) (e + l) / rbimPartition (nishimoriBeta p) e - 1) := by
        refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (errorProb_pos hp0 hp1 e).le
        exact Real.log_le_sub_one_of_pos
          (div_pos (rbimPartition_pos _ _) (rbimPartition_pos _ _))
    _ = 0 := by
        simp_rw [mul_sub, mul_one]
        rw [sum_sub_distrib, h, sum_errorProb, sub_self]

/-! ### The failure probability -/

/-- The syndrome map of phase flips and the space of closed chains. -/
theorem boundary_eq_iff (hL : 2 ≤ L) (u v : Edge L → F2) :
    boundary u = boundary v ↔ u - v ∈ (toricCode L hL).C_X.dual.toAddSubgroup := by
  rw [Submodule.mem_toAddSubgroup, mem_dual_xStabilizers_iff hL, map_sub, sub_eq_zero]

/-- The four homology classes split each syndrome fibre. -/
theorem synProb_eq_sum_cosetProb (hL : 2 ≤ L) (base : Site L) (p : ℝ) (v : Edge L → F2) :
    synProb boundary (errorProb p) (boundary v) =
      ∑ w, cosetProb (toricCode L hL).C_Z.toAddSubgroup (errorProb p) (v + loops base w) := by
  classical
  unfold synProb cosetProb
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have hiff : ∀ w : F2 × F2, e - (v + loops base w) ∈ (toricCode L hL).C_Z.toAddSubgroup ↔
      boundary e = boundary v ∧ w = winding base e + winding base v := by
    intro w
    have hx : ∀ x : F2 × F2, x + x = 0 := fun x => Prod.ext (F2.add_self _) (F2.add_self _)
    rw [Submodule.mem_toAddSubgroup, sub_eq_add_neg,
      show -(v + loops base w) = v + loops base w from funext fun _ => F2.neg_eq _,
      correction_iff hL base, map_add, map_add, boundary_loops, add_zero, winding_loops]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h; rw [h, add_comm (winding base v) w, add_assoc, hx, add_zero]
    · intro h; rw [h, add_comm (winding base e), ← add_assoc, hx, zero_add]
  simp_rw [hiff]
  by_cases h : boundary e = boundary v
  · simp [h]
  · simp [h]

theorem loops_zero (base : Site L) : loops base 0 = 0 := by
  funext q
  rcases q with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [loops]

/-- A decoder that always returns a correction of the measured syndrome. -/
def IsValidDecoder (Q : (Site L → F2) → Edge L → F2) : Prop :=
  ∀ v, boundary (Q (boundary v)) = boundary v

/-- **The failure probability as domain-wall ratios** (DKLP §IV). For a decoder `Q` that
returns corrections of the right syndrome, decoding fails exactly when the error lies in one of
the three wrong homology classes `Q_{∂e} + ℓ_w + C_Z`, `w ≠ 0`; the probability of this is the
mean over the errors of the ratio of the partition functions of the three wrong classes to the
sum over all four, on the Nishimori line. -/
theorem one_sub_succProb_eq (hL : 2 ≤ L) (base : Site L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {Q : (Site L → F2) → Edge L → F2} (hQ : IsValidDecoder Q) :
    1 - succProb (toricCode L hL).C_Z.toAddSubgroup boundary (errorProb p) Q =
      ∑ e, errorProb p e *
        ((∑ w ∈ univ.erase 0, rbimPartition (nishimoriBeta p) (Q (boundary e) + loops base w)) /
          ∑ w, rbimPartition (nishimoriBeta p) (Q (boundary e) + loops base w)) := by
  classical
  set S := (toricCode L hL).C_Z.toAddSubgroup
  set c := Real.sqrt (p * (1 - p)) ^ (2 * L ^ 2) / 2
  have hc := const_pos (L := L) hp0 hp1
  have hσ := boundary_eq_iff hL
  have hSN : S ≤ (toricCode L hL).C_X.dual.toAddSubgroup := (toricCode L hL).C_Z_le_C_X_dual
  -- Each ratio of partition functions is a ratio of class probabilities.
  have hratio : ∀ s, (∃ v, boundary v = s) →
      (∑ w ∈ univ.erase 0, rbimPartition (nishimoriBeta p) (Q s + loops base w)) /
          ∑ w, rbimPartition (nishimoriBeta p) (Q s + loops base w) =
        1 - cosetProb S (errorProb p) (Q s) / synProb boundary (errorProb p) s := by
    rintro s ⟨v, rfl⟩
    have hsyn := synProb_eq_sum_cosetProb hL base p (Q (boundary v))
    rw [hQ v] at hsyn
    simp_rw [cosetProb_eq_rbimPartition hL hp0 hp1] at hsyn
    rw [← mul_sum] at hsyn
    have hZ := hsyn.symm.trans (by rfl : _ = synProb boundary (errorProb p) (boundary v))
    have hpos : 0 < ∑ w, rbimPartition (nishimoriBeta p) (Q (boundary v) + loops base w) :=
      sum_pos (fun _ _ => rbimPartition_pos _ _) univ_nonempty
    rw [← hZ, cosetProb_eq_rbimPartition hL hp0 hp1, mul_div_mul_left _ _ hc.ne',
      ← sum_erase_add _ _ (mem_univ (0 : F2 × F2))]
    rw [← sum_erase_add _ _ (mem_univ (0 : F2 × F2))] at hpos
    rw [loops_zero, add_zero] at hpos ⊢
    field_simp
    ring
  have hsucc : ∀ s, synProb boundary (errorProb p) s *
      (cosetProb S (errorProb p) (Q s) / synProb boundary (errorProb p) s) =
        synSuccProb S boundary (errorProb p) Q s := by
    intro s
    by_cases h0 : synProb boundary (errorProb p) s = 0
    · have hp : ∀ e : Edge L → F2, 0 ≤ errorProb p e := fun e => (errorProb_pos hp0 hp1 e).le
      have h1 := synSuccProb_le_synProb (S := S) (σ := boundary) hp Q s
      have h2 := synSuccProb_nonneg (S := S) (σ := boundary) hp Q s
      rw [h0] at h1 ⊢
      linarith
    · have hs : ∃ v, boundary v = s := by
        by_contra hn
        push Not at hn
        exact h0 (synProb_eq_zero_of_forall_ne hn)
      obtain ⟨v, rfl⟩ := hs
      rw [mul_div_cancel₀ _ h0, synSuccProb_eq_cosetProb hσ hSN (hQ v)]
  calc 1 - succProb S boundary (errorProb p) Q
      = ∑ e : Edge L → F2, errorProb p e - ∑ s, synProb boundary (errorProb p) s *
          (cosetProb S (errorProb p) (Q s) / synProb boundary (errorProb p) s) := by
        rw [sum_errorProb, succProb_eq_sum_synSuccProb]
        simp_rw [hsucc]
    _ = ∑ e, errorProb p e *
          (1 - cosetProb S (errorProb p) (Q (boundary e)) /
            synProb boundary (errorProb p) (boundary e)) := by
        rw [← sum_mul_comp_eq_sum_synProb boundary
          (fun s => cosetProb S (errorProb p) (Q s) / synProb boundary (errorProb p) s)]
        simp_rw [mul_sub, mul_one]
        rw [sum_sub_distrib]
    _ = _ := by
        refine sum_congr rfl fun e _ => ?_
        rw [hratio _ ⟨e, rfl⟩]

/-! ### Decoding at the Nishimori temperature -/

/-- The decoder `Q` chooses, in each syndrome fibre, a class of largest random-bond Ising
partition function at inverse temperature `β`: the decoder "at temperature `1/β`". -/
def IsRBIMMax (β : ℝ) (Q : (Site L → F2) → Edge L → F2) : Prop :=
  ∀ v, boundary (Q (boundary v)) = boundary v ∧
    ∀ w, boundary w = boundary v → rbimPartition β w ≤ rbimPartition β (Q (boundary v))

/-- At the Nishimori temperature, maximizing the partition function is maximum-likelihood
decoding. -/
theorem isRBIMMax_iff_isMaxLikelihood (hL : 2 ≤ L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (Q : (Site L → F2) → Edge L → F2) :
    IsRBIMMax (nishimoriBeta p) Q ↔
      IsMaxLikelihood (toricCode L hL).C_Z.toAddSubgroup boundary (errorProb p) Q := by
  unfold IsRBIMMax IsMaxLikelihood
  simp_rw [cosetProb_le_cosetProb_iff hL hp0 hp1]

/-- **Optimal decoding temperature** (Nishimori 1993, in decoding form). A decoder maximizing
the partition function at the Nishimori temperature succeeds at least as often as any decoder
`Q'`; in particular as every decoder maximizing it at another inverse temperature `K'`, and as
the minimum-weight decoder. This is Bayes optimality of maximum likelihood. -/
theorem succProb_le_of_isRBIMMax (hL : 2 ≤ L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {Q : (Site L → F2) → Edge L → F2} (hQ : IsRBIMMax (nishimoriBeta p) Q)
    (Q' : (Site L → F2) → Edge L → F2) :
    succProb (toricCode L hL).C_Z.toAddSubgroup boundary (errorProb p) Q' ≤
      succProb (toricCode L hL).C_Z.toAddSubgroup boundary (errorProb p) Q :=
  succProb_le_of_isMaxLikelihood (boundary_eq_iff hL) (toricCode L hL).C_Z_le_C_X_dual
    (fun e => (errorProb_pos hp0 hp1 e).le) ((isRBIMMax_iff_isMaxLikelihood hL hp0 hp1 Q).1 hQ)
    Q'

/-! ### Nishimori's inequality -/

/-- The sign `(-1)^x`. -/
noncomputable def sgn (x : F2) : ℝ := (-1 : ℝ) ^ x.val

theorem sgn_add (x y : F2) : sgn (x + y) = sgn x * sgn y := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp [sgn, ZMod.val_one, show (1 : F2) + 1 = 0 from by decide]

theorem sgn_mul_self (x : F2) : sgn x * sgn x = 1 := by
  rw [← sgn_add, CharTwo.add_self_eq_zero]
  simp [sgn]

theorem abs_sgn (x : F2) : |sgn x| = 1 := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> simp [sgn, ZMod.val_one]

/-- The random-bond Ising energy of the face spins `σ` with couplings `(-1)^{e_q}`. -/
noncomputable def rbimEnergy (e : Edge L → F2) (σ : Site L → F2) : ℝ :=
  ∑ q, sgn (e q + σ (edgeFaces q).1 + σ (edgeFaces q).2)

theorem rbimPartition_eq (β : ℝ) (e : Edge L → F2) :
    rbimPartition β e = ∑ σ, Real.exp (β * rbimEnergy e σ) := rfl

/-- The unnormalized two-point function `∑_σ σ_f σ_g e^{β H}`. -/
noncomputable def corrNum (β : ℝ) (e : Edge L → F2) (f g : Site L) : ℝ :=
  ∑ σ, sgn (σ f + σ g) * Real.exp (β * rbimEnergy e σ)

/-- The thermal two-point function `⟨σ_f σ_g⟩_{β, e}` of the random-bond Ising model. -/
noncomputable def corr (β : ℝ) (e : Edge L → F2) (f g : Site L) : ℝ :=
  corrNum β e f g / rbimPartition β e

/-- The gauge symmetry: flipping the spins `τ` and the couplings along `∂τ` leaves the energy. -/
theorem rbimEnergy_gauge (e : Edge L → F2) (σ τ : Site L → F2) :
    rbimEnergy (e + faceBoundary τ) (σ + τ) = rbimEnergy e σ := by
  unfold rbimEnergy
  refine sum_congr rfl fun q _ => ?_
  rw [Pi.add_apply, faceBoundary_apply, Pi.add_apply, Pi.add_apply]
  congr 1
  generalize e q = a
  generalize σ (edgeFaces q).1 = b
  generalize σ (edgeFaces q).2 = c
  generalize τ (edgeFaces q).1 = d
  generalize τ (edgeFaces q).2 = f
  revert a b c d f
  decide

theorem rbimPartition_gauge (β : ℝ) (e : Edge L → F2) (τ : Site L → F2) :
    rbimPartition β (e + faceBoundary τ) = rbimPartition β e := by
  rw [rbimPartition_eq, rbimPartition_eq, ← Equiv.sum_comp (Equiv.addRight τ)]
  simp [rbimEnergy_gauge]

theorem corrNum_gauge (β : ℝ) (e : Edge L → F2) (τ : Site L → F2) (f g : Site L) :
    corrNum β (e + faceBoundary τ) f g = sgn (τ f + τ g) * corrNum β e f g := by
  rw [corrNum, corrNum, ← Equiv.sum_comp (Equiv.addRight τ), mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_addRight, rbimEnergy_gauge, Pi.add_apply]
  rw [show σ f + τ f + (σ g + τ g) = (σ f + σ g) + (τ f + τ g) by ring, sgn_add]
  ring

theorem corr_gauge (β : ℝ) (e : Edge L → F2) (τ : Site L → F2) (f g : Site L) :
    corr β (e + faceBoundary τ) f g = sgn (τ f + τ g) * corr β e f g := by
  rw [corr, corr, corrNum_gauge, rbimPartition_gauge, mul_div_assoc]

theorem abs_corr_le (β : ℝ) (e : Edge L → F2) (f g : Site L) : |corr β e f g| ≤ 1 := by
  rw [corr, abs_div, abs_of_pos (rbimPartition_pos β e), div_le_one (rbimPartition_pos β e),
    corrNum, rbimPartition_eq]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun σ _ => ?_))
  rw [abs_mul, abs_sgn, one_mul, abs_of_pos (Real.exp_pos _)]

/-- On the Nishimori line, the weight of the gauge-transformed error `e + ∂τ` is the Boltzmann
weight of the spins `τ` with couplings `e`. -/
private theorem errorProb_gauge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (e : Edge L → F2)
    (τ : Site L → F2) :
    errorProb p (e + faceBoundary τ) = Real.sqrt (p * (1 - p)) ^ (2 * L ^ 2) *
      Real.exp (nishimoriBeta p * rbimEnergy e τ) := by
  rw [errorProb_eq hp0 hp1]
  congr 3
  refine sum_congr rfl fun q _ => ?_
  rw [Pi.add_apply, faceBoundary_apply, ← add_assoc]
  rfl

/-- The gauge average: summing a disorder average over all gauge transformations. -/
private theorem card_mul_sum_eq (p : ℝ) (F : (Edge L → F2) → ℝ) :
    (Fintype.card (Site L → F2) : ℝ) * ∑ e, errorProb p e * F e =
      ∑ e, ∑ τ : Site L → F2,
        errorProb p (e + faceBoundary τ) * F (e + faceBoundary τ) := by
  have h : ∀ τ : Site L → F2, ∑ e, errorProb p (e + faceBoundary τ) * F (e + faceBoundary τ) =
      ∑ e, errorProb p e * F e := fun τ =>
    Equiv.sum_comp (Equiv.addRight (faceBoundary τ)) (fun e => errorProb p e * F e)
  rw [sum_comm]
  simp_rw [h]
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Nishimori's identity for the two-point function** on the torus: for every inverse
temperature `K` and faces `f, g`, `[⟨σ_f σ_g⟩_K] = [⟨σ_f σ_g⟩_{K_p} ⟨σ_f σ_g⟩_K]`, the
brackets `[·]` the average over the phase-flip errors with probability `p`
(Nishimori 1981). -/
theorem nishimori_corr_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (K : ℝ) (f g : Site L) :
    ∑ e, errorProb p e * corr K e f g =
      ∑ e, errorProb p e * (corr (nishimoriBeta p) e f g * corr K e f g) := by
  set c := Real.sqrt (p * (1 - p)) ^ (2 * L ^ 2)
  have hN : (0 : ℝ) < Fintype.card (Site L → F2) := by
    exact_mod_cast Fintype.card_pos
  refine (mul_right_inj' hN.ne').1 ?_
  rw [card_mul_sum_eq, card_mul_sum_eq]
  refine sum_congr rfl fun e _ => ?_
  have hZ := rbimPartition_pos (nishimoriBeta p) e
  calc ∑ τ, errorProb p (e + faceBoundary τ) * corr K (e + faceBoundary τ) f g
      = c * corr K e f g * corrNum (nishimoriBeta p) e f g := by
        rw [corrNum, mul_sum]
        refine sum_congr rfl fun τ _ => ?_
        rw [errorProb_gauge hp0 hp1, corr_gauge]
        ring
    _ = c * corr K e f g * (corr (nishimoriBeta p) e f g * rbimPartition (nishimoriBeta p) e) := by
        rw [show corr (nishimoriBeta p) e f g * rbimPartition (nishimoriBeta p) e =
          corrNum (nishimoriBeta p) e f g from div_mul_cancel₀ _ hZ.ne']
    _ = ∑ τ, errorProb p (e + faceBoundary τ) *
          (corr (nishimoriBeta p) (e + faceBoundary τ) f g * corr K (e + faceBoundary τ) f g) := by
        rw [rbimPartition_eq, mul_sum, mul_sum]
        refine sum_congr rfl fun τ _ => ?_
        rw [errorProb_gauge hp0 hp1, corr_gauge, corr_gauge]
        have := sgn_mul_self (τ f + τ g)
        linear_combination (-c * Real.exp (nishimoriBeta p * rbimEnergy e τ) *
          corr (nishimoriBeta p) e f g * corr K e f g) * this

/-- **Nishimori's inequality** on the torus: `|[⟨σ_f σ_g⟩_K]| ≤ [|⟨σ_f σ_g⟩_{K_p}|]` for every
inverse temperature `K`. The disorder-averaged correlation at any temperature is bounded by the
averaged modulus of the correlation on the Nishimori line (Nishimori 1981). -/
theorem abs_nishimori_corr_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (K : ℝ) (f g : Site L) :
    |∑ e, errorProb p e * corr K e f g| ≤
      ∑ e, errorProb p e * |corr (nishimoriBeta p) e f g| := by
  rw [nishimori_corr_eq hp0 hp1]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [abs_mul, abs_of_pos (errorProb_pos hp0 hp1 e), abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (errorProb_pos hp0 hp1 e).le
  calc |corr (nishimoriBeta p) e f g| * |corr K e f g|
      ≤ |corr (nishimoriBeta p) e f g| * 1 :=
        mul_le_mul_of_nonneg_left (abs_corr_le K e f g) (abs_nonneg _)
    _ = _ := mul_one _

end Toric
