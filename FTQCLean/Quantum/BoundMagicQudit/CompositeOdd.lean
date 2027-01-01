/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagicQudit.DiscreteWigner
import FTQCLean.Pauli.CoprimeQudit
import QICLean.Channel.Choi.Rectangular

/-!
# Composite odd dimensions: exact squarefree dichotomy for discrete Hudson and `B_n`

This file settles the composite odd-dimensional scope of Gross's discrete Hudson theorem
(Gross, J. Math. Phys. 47, 122107 (2006), Theorem 3), forward VFGE Theorem 2
(Veitch–Ferrie–Gross–Emerson, New J. Phys. 14, 113011 (2012), arXiv:1201.1256, Theorem 2),
and Luo's multi-qudit converse via the bound-magic set `B_n^{(d)}` (arXiv:2611.41046, Lemma 2
and Section 4):

1. **Every pure state in `boundSet d ι` is Wigner-positive**
   (`wigner_nonneg_of_pureProj_mem_boundSet`): for **every odd `d ≥ 1`** (prime or composite) and
   **every finite register `ι`**, combining the sharp `1 / d^n` PPT Weyl weight bound
   (`IsPPTWeyl.le_inv_pow`) with Weyl Parseval expansion
   shows that any pure state `|ψ⟩⟨ψ| ∈ boundSet d ι` is stabilized by a full Lagrangian subgroup
   of `d^n` commuting symmetric Weyl operators, hence has `0 ≤ wigner (pureProj ψ) u` everywhere.
2. **Sharp counterexample for every non-squarefree odd `d`**
   (`exists_wigner_nonneg_mem_boundSet_not_pureStab_of_not_squarefree`): whenever `p² ∣ d` for an
   odd prime `p` (e.g. `d = 9, 25, 27, 45, 49, ...`) and `ι` is nonempty, the subgroup state
   supported uniformly on `p · ZMod d` (tensored with `|0…0⟩` on remaining qudits) lies in
   `boundSet d ι` (via an entanglement-breaking subgroup PPT Weyl channel) and is Wigner-positive
   everywhere, yet does **not** lie in `pureStab d ι` (separated from every Clifford image of
   `|0…0⟩` by counting `(d / p)`-torsion elements of its Weyl stabilizer group: `p · (d/p)^n >
   (d/p)^n`).
3. **Coprime CRT factorization & discrete Hudson theorem for every squarefree odd `d`**
   (`pureProj_mem_pureStab_iff_wigner_nonneg_of_squarefree`,
   `pureProj_mem_boundSet_iff_pureStab_of_squarefree`): using `ZMod.chineseRemainder` and
   `QuditPauli.phaseChar_mul_eq_crt`, every Wigner-positive pure state in coprime odd dimensions
   `d₁ * d₂` tensor-factorizes across the CRT decomposition, extending Gross's discrete Hudson
   theorem, `pureProj ψ ∈ boundSet d κ ↔ pureProj ψ ∈ pureStab d κ`, and complete forward VFGE
   Theorem 2 (`Reach.exists_fidelity_gap_of_not_pureStab_of_wigner_nonneg_of_squarefree`,
   `Reach.exact_not_distillable_of_wigner_nonneg_of_squarefree`) from odd primes to **every
   squarefree odd `d`** (`d = 1, 3, 5, 7, 15, 21, 33, 35, 105, ...`).
4. **Exact sharp squarefree dichotomies across all odd `d ≥ 1`**
   (`discrete_hudson_pureStab_iff_squarefree`, `pureProj_mem_boundSet_iff_pureStab_iff_squarefree`):
   for every odd `d ≥ 1` and every nonempty finite register `ι`, the Clifford-orbit discrete Hudson
   theorem and the pure-state characterization
   `pureProj ψ ∈ boundSet d ι ↔ pureProj ψ ∈ pureStab d ι` each hold
   **if and only if `Squarefree d`**.
5. **Compactness of `pptOutputs d κ` & full multi-qudit VFGE converse for every squarefree odd
   `d ≥ 5`** (`isCompact_pptOutputs`, `exists_fidelity_gap_of_pureProj_not_mem_boundSet`,
   `exists_fidelity_gap_mem_boundSet_of_squarefree`,
   `Reach.exists_fidelity_gap_of_not_pureStab_of_squarefree`,
   `wigner_negative_not_distillable_squarefree_all`,
   `wigner_negative_exact_not_distillable_squarefree_all`): using Choi's theorem
   (`ChoiRectangular.isKrausCP_iff_choiMatrix_posSemidef`), `{p | IsPPTWeyl p}` and `pptOutputs d κ`
   are compact for every `d ≥ 1`, giving a uniform fidelity gap `Re ⟨ψ|ρ|ψ⟩ ≤ 1 - ε` whenever
   `pureProj ψ ∉ boundSet d κ` and upgrading Luo's multi-qudit VFGE converse from odd primes to
   **every squarefree odd dimension `d ≥ 5`** (e.g. `d = 5, 7, 11, 13, 15, 21, 33, 35, 105, ...`),
6. **Exact all-odd-`d` characterization of pure states in `B_n^{(d)}` & all-odd-`d` Wigner-negative
   VFGE converse** (`wigner_nonneg_iff_exists_lagrangian_stabilizers`,
   `pureProj_mem_boundSet_iff_wigner_nonneg`, `exists_fidelity_gap_of_wigner_neg_mem_boundSet`,
   `wigner_negative_not_distillable_of_wigner_neg_all`,
   `wigner_negative_exact_not_distillable_of_wigner_neg_all`): for **every odd `d ≥ 1`** (prime,
   squarefree, or non-squarefree, e.g. `d = 9, 25, 27, 45, ...`) and **every finite register `κ`**,
   a pure state `|ψ⟩⟨ψ|` lies in `boundSet d κ` **if and only if** `∀ u, 0 ≤ wigner (pureProj ψ) u`,
   **if and only if** `ψ` is stabilized by `d^{|κ|}` Weyl operators (Gross's Lagrangian stabilizer
   characterization for arbitrary odd `d`). Combining this with Choi compactness proves that for
   **every odd `d ≥ 5`** (with no primeness or squarefreeness hypothesis), Luo's Wigner-negative
   state `σ` (`W_σ(0) = -1 / (4 d)`) cannot be distilled to **any** Wigner-negative pure target
   `ψ` on any finite register `κ`, with a uniform quantitative fidelity gap `ε > 0`.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagicQudit

/-! ### Part 1: Every pure state in `B_n^{(d)}` is Wigner-positive (all odd `d`) -/

section PureBoundWigner

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `chi z = 1 ↔ z = 0` on `ZMod d`. -/
private theorem chi_eq_one_iff (z : ZMod d) : chi z = 1 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hz
    have hsum : ∑ k : ZMod d, chi (k * z) = 0 := by
      have h1 := sum_chi_dotProduct (d := d) (ι := Unit) (fun _ => z)
      have hne : (fun _ : Unit => z) ≠ 0 := fun h0 => hz (congrFun h0 ())
      rw [ite_eq_right hne] at h1
      rw [← h1]
      refine (Fintype.sum_equiv (Equiv.funUnique Unit (ZMod d)) _ _ fun x => ?_).symm
      simp [dotProduct, mul_comm]
    have hconst : ∀ k : ZMod d, chi (k * z) = 1 := fun k => by
      have hpow : ∀ n : ℕ, chi ((n : ZMod d) * z) = 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, chi_add, ih, h, mul_one]
      simpa [ZMod.natCast_zmod_val] using hpow k.val
    simp_rw [hconst] at hsum
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    exact (Nat.cast_ne_zero.2 (NeZero.ne d)) hsum
  · rintro rfl; exact chi_zero

/-- Weyl Parseval identity for a unit vector `ψ`:
`∑ v, ‖⟨ψ | T_v | ψ⟩‖² = d^|ι|`. -/
private theorem sum_norm_symWeyl_expect_sq (t : ZMod d) {ψ : (ι → ZMod d) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∑ v : Lab d ι, ‖star ψ ⬝ᵥ symWeyl t v *ᵥ ψ‖ ^ 2 = (d : ℝ) ^ Fintype.card ι := by
  have hd : ((d : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  have hexp := weyl_expansion (pureProj ψ)
  have htr1 : (pureProj ψ * pureProj ψ).trace = 1 := by
    rw [pureProj_mul_self hψ, ← hψ]
    simp [pureProj, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
  have htr2 : (pureProj ψ * pureProj ψ).trace =
      (((d : ℂ) ^ Fintype.card ι)⁻¹) *
        ∑ v : Lab d ι, ((‖star ψ ⬝ᵥ weyl v *ᵥ ψ‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => arg 1; arg 2; rw [hexp]
    rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (pureProj ψ),
      trace_mul_pureProj, trace_mul_pureProj]
    have hconj : star ψ ⬝ᵥ (weyl v)ᴴ *ᵥ ψ = star (star ψ ⬝ᵥ weyl v *ᵥ ψ) := by
      rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
    rw [hconj, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [htr1] at htr2
  have hsumC : ∑ v : Lab d ι, ((‖star ψ ⬝ᵥ weyl v *ᵥ ψ‖ ^ 2 : ℝ) : ℂ) =
      (d : ℂ) ^ Fintype.card ι := by
    have := congrArg (((d : ℂ) ^ Fintype.card ι) * ·) htr2.symm
    rwa [← mul_assoc, mul_inv_cancel₀ hd, one_mul, mul_one] at this
  have hre := congrArg Complex.re hsumC
  rw [Complex.re_sum] at hre
  have hd_re : ((d : ℂ) ^ Fintype.card ι).re = (d : ℝ) ^ Fintype.card ι := by
    have : ((d : ℂ) ^ Fintype.card ι) = (((d : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hd_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.ofReal_re, symWeyl, smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul,
    norm_chi, one_mul]

omit [NeZero d] [Fintype ι] [DecidableEq ι] in
/-- Character-sum nonnegativity on a finite additive subgroup of `Lab d ι`. -/
private theorem sum_hom_finset_nonneg {G : Finset (Lab d ι)}
    (hG_add : ∀ v ∈ G, ∀ w ∈ G, v + w ∈ G) {f : Lab d ι → ℂ}
    (hf : ∀ v ∈ G, ∀ w ∈ G, f (v + w) = f v * f w) :
    0 ≤ ∑ v ∈ G, f v := by
  classical
  by_cases hall : ∀ v ∈ G, f v = 1
  · rw [Finset.sum_congr rfl fun v hv => hall v hv, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.le_def]
    exact ⟨Nat.cast_nonneg _, by simp⟩
  · push Not at hall
    obtain ⟨v₀, hv₀, hne⟩ := hall
    have hshift : ∑ v ∈ G, f (v₀ + v) = ∑ v ∈ G, f v := by
      refine Finset.sum_bij (fun v _ => v₀ + v) (fun v hv => hG_add v₀ hv₀ v hv)
        (fun a _ b _ h => add_left_cancel h) ?_ (fun _ _ => rfl)
      intro w hw
      have hsub : G.image (fun v => v₀ + v) ⊆ G := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨v, hv, rfl⟩
        exact hG_add v₀ hv₀ v hv
      have hcard : (G.image (fun v => v₀ + v)).card = G.card :=
        Finset.card_image_of_injective G (fun a b h => add_left_cancel h)
      have heq : G.image (fun v => v₀ + v) = G := Finset.eq_of_subset_of_card_le hsub hcard.ge
      rw [← heq] at hw
      rcases Finset.mem_image.1 hw with ⟨v, hv, hvv⟩
      exact ⟨v, hv, hvv⟩
    have hmul : f v₀ * ∑ v ∈ G, f v = ∑ v ∈ G, f v := by
      rw [Finset.mul_sum, ← hshift]
      exact Finset.sum_congr rfl fun v hv => (hf v₀ hv₀ v hv).symm
    have h0 : (f v₀ - 1) * ∑ v ∈ G, f v = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    have hsum0 : ∑ v ∈ G, f v = 0 := (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)
    rw [hsum0]

/-- Extract a PPT Weyl channel `E_p` whose support yields at least `d^|ι|` symmetric Weyl
stabilizers of `ψ`. -/
private theorem exists_lagrangian_stabilizers_of_pureProj_mem_boundSet (hodd : Odd d)
    {ψ : (ι → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hB : pureProj ψ ∈ boundSet d ι) :
    let u2 := (isUnit_two_of_odd hodd).unit
    let t : ZMod d := (u2⁻¹ : (ZMod d)ˣ)
    ∃ G : Finset (Lab d ι), d ^ Fintype.card ι ≤ G.card ∧
      ∀ v ∈ G, ∃ c : ℂ, symWeyl t v *ᵥ ψ = c • ψ := by
  classical
  rw [boundSet, convexHull_eq] at hB
  obtain ⟨κ, s_fin, w, z, hw0, hw1, hz, hcm⟩ := hB
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
  set F : Op d ι → ℂ := fun ρ => star ψ ⬝ᵥ ρ *ᵥ ψ
  have hF1 : F (pureProj ψ) = 1 := by simp only [F, pureProj_mulVec, hψ, one_smul]
  have hlin : F (∑ i ∈ s_fin, w i • z i) = ∑ i ∈ s_fin, (w i : ℂ) * F (z i) := by
    simp only [F, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.coe_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hle : ∀ i ∈ s_fin, F (z i) ≤ 1 := fun i hi => by
    obtain ⟨p, ω, hp, hω, he⟩ := hz i hi
    have hs := IsState.weylChannel hp hω
    rw [← he] at hs
    exact fidelity_le_one hs.1 hs.2 hψ
  have hsumF : ∑ i ∈ s_fin, (w i : ℂ) * (1 - F (z i)) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [← hlin, hcm, hF1, ← Complex.ofReal_sum, hw1]
    simp
  have htermF := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
    mul_nonneg (Complex.zero_le_real.2 (hw0 i hi)) (sub_nonneg.2 (hle i hi))).1 hsumF
  obtain ⟨i₀, hi₀, hwi₀⟩ : ∃ i ∈ s_fin, w i ≠ 0 := by
    by_contra hc; push Not at hc; rw [Finset.sum_eq_zero hc] at hw1; norm_num at hw1
  obtain ⟨p, ω, hp, hω, he⟩ := hz i₀ hi₀
  have hFi₀ : star ψ ⬝ᵥ weylChannel p ω *ᵥ ψ = 1 := by
    change F (weylChannel p ω) = 1
    rw [← he]
    rcases mul_eq_zero.1 (htermF i₀ hi₀) with h | h
    · exact absurd (Complex.ofReal_eq_zero.1 h) hwi₀
    · exact (sub_eq_zero.1 h).symm
  set φ : Lab d ι → (ι → ZMod d) → ℂ := fun v => (weyl v)ᴴ *ᵥ ψ
  have hφ : ∀ v, star (φ v) ⬝ᵥ φ v = 1 := fun v => unit_conjTranspose_weyl_mulVec v hψ
  have hsumP : ∑ v, (p v : ℂ) * (1 - star (φ v) ⬝ᵥ ω *ᵥ φ v) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [← fidelity_weylChannel, hFi₀, ← Complex.ofReal_sum, hp.sum_eq_one]
    simp
  have htermP := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (Complex.zero_le_real.2 (hp.nonneg v))
      (sub_nonneg.2 (fidelity_le_one hω.1 hω.2 (hφ v)))).1 hsumP
  have hone : ∀ v, 0 < p v → ω = pureProj (φ v) := fun v hv => by
    rcases mul_eq_zero.1 (htermP v (Finset.mem_univ v)) with h | h
    · exact absurd (Complex.ofReal_eq_zero.1 h) hv.ne'
    · exact eq_pureProj_of_fidelity hω.1 hω.2 (hφ v) (sub_eq_zero.1 h).symm
  let S : Finset (Lab d ι) := Finset.univ.filter (fun v => 0 < p v)
  have hS_pos : 0 < S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_not_pos h0)
    have hp0 : ∀ v, p v = 0 := fun v => le_antisymm (not_lt.1 fun hlt => by
      have : v ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
      rw [hSe] at this; exact Finset.notMem_empty _ this) (hp.nonneg v)
    have : ∑ v, p v = 0 := Finset.sum_eq_zero fun v _ => hp0 v
    rw [hp.sum_eq_one] at this; norm_num at this
  obtain ⟨v₀, hv₀S⟩ := Finset.card_pos.1 hS_pos
  have hv₀ : 0 < p v₀ := (Finset.mem_filter.1 hv₀S).2
  have hS_card : d ^ Fintype.card ι ≤ S.card := by
    have hd_pos : (0 : ℝ) < (d : ℝ) ^ Fintype.card ι :=
      pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))) _
    have hsum_S : ∑ v ∈ S, p v = 1 := by
      rw [← hp.sum_eq_one]
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvS => ?_
      have hle0 : p v ≤ 0 := not_lt.1 fun hlt => hvS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
      exact le_antisymm hle0 (hp.nonneg v)
    have hle_S : (1 : ℝ) ≤ (S.card : ℝ) * ((d : ℝ) ^ Fintype.card ι)⁻¹ := by
      calc (1 : ℝ) = ∑ v ∈ S, p v := hsum_S.symm
        _ ≤ ∑ _v ∈ S, ((d : ℝ) ^ Fintype.card ι)⁻¹ :=
            Finset.sum_le_sum fun v _ => hp.le_inv_pow v
        _ = (S.card : ℝ) * ((d : ℝ) ^ Fintype.card ι)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul : (d : ℝ) ^ Fintype.card ι ≤ (S.card : ℝ) := by
      have := mul_le_mul_of_nonneg_right hle_S hd_pos.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one] at this
    exact_mod_cast hmul
  dsimp only
  set t : ZMod d := (((isUnit_two_of_odd hodd).unit⁻¹ : (ZMod d)ˣ) : ZMod d)
  set G : Finset (Lab d ι) := Finset.univ.filter (fun v => ∃ c : ℂ, symWeyl t v *ᵥ ψ = c • ψ)
  have hinj : ∀ w ∈ S, w - v₀ ∈ G := fun w hw => by
    have hwp : 0 < p w := (Finset.mem_filter.1 hw).2
    have hvw := eq_smul_of_pureProj_eq (hφ v₀) ((hone v₀ hv₀).symm.trans (hone w hwp))
    have e : weyl w *ᵥ φ v₀ = (star (φ w) ⬝ᵥ φ v₀) • ψ := by
      conv_lhs => rw [hvw]
      rw [mulVec_smul]
      simp only [φ, mulVec_mulVec, weyl_mul_conjTranspose, one_mulVec]
    have e2 : weyl w *ᵥ φ v₀ = chi (-((w.2 - v₀.2) ⬝ᵥ v₀.1)) • (weyl (w - v₀) *ᵥ ψ) := by
      simp only [φ, mulVec_mulVec, weyl_mul_conjTranspose_weyl, smul_mulVec]
    rw [e2] at e
    have hweyl_eig : weyl (w - v₀) *ᵥ ψ =
        ((star (φ w) ⬝ᵥ φ v₀) * star (chi (-((w.2 - v₀.2) ⬝ᵥ v₀.1)))) • ψ := by
      have hc := star_chi_mul_chi (-((w.2 - v₀.2) ⬝ᵥ v₀.1))
      calc weyl (w - v₀) *ᵥ ψ
          = (star (chi (-((w.2 - v₀.2) ⬝ᵥ v₀.1))) * chi (-((w.2 - v₀.2) ⬝ᵥ v₀.1))) •
              (weyl (w - v₀) *ᵥ ψ) := by rw [hc, one_smul]
        _ = _ := by rw [mul_smul, e, smul_smul, mul_comm]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
      chi (t * ((w - v₀).1 ⬝ᵥ (w - v₀).2)) *
        ((star (φ w) ⬝ᵥ φ v₀) * star (chi (-((w.2 - v₀.2) ⬝ᵥ v₀.1)))), ?_⟩
    rw [symWeyl, smul_mulVec, hweyl_eig, smul_smul]
  refine ⟨G, ?_, fun v hv => (Finset.mem_filter.1 hv).2⟩
  calc d ^ Fintype.card ι ≤ S.card := hS_card
    _ = (S.image (fun w => w - v₀)).card :=
        (Finset.card_image_of_injective S (fun a b h => sub_left_injective h)).symm
    _ ≤ G.card := Finset.card_le_card fun x hx => by
        rcases Finset.mem_image.1 hx with ⟨w, hw, rfl⟩
        exact hinj w hw

/-- **Every pure state in `boundSet d ι` has nonnegative discrete Wigner function** (all odd `d`,
prime or composite, and every finite register `ι`). -/
theorem wigner_nonneg_of_pureProj_mem_boundSet (hodd : Odd d) {ψ : (ι → ZMod d) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hB : pureProj ψ ∈ boundSet d ι) (u : Lab d ι) :
    0 ≤ wigner (pureProj ψ) u := by
  classical
  obtain ⟨G₀, hG₀_card, hG₀_mem⟩ :=
    exists_lagrangian_stabilizers_of_pureProj_mem_boundSet hodd hψ hB
  let u2 := (isUnit_two_of_odd hodd).unit
  let t : ZMod d := (u2⁻¹ : (ZMod d)ˣ)
  have ht : 2 * t = 1 := by
    have hu2 : (u2 : ZMod d) = 2 := IsUnit.unit_spec (isUnit_two_of_odd hodd)
    dsimp only [t]; rw [← hu2]; exact Units.mul_inv u2
  let G : Finset (Lab d ι) := Finset.univ.filter (fun v => ∃ c : ℂ, symWeyl t v *ᵥ ψ = c • ψ)
  have hG_ge : d ^ Fintype.card ι ≤ G.card :=
    hG₀_card.trans (Finset.card_le_card fun v hv =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hG₀_mem v hv⟩)
  let α : Lab d ι → ℂ := fun v => star ψ ⬝ᵥ symWeyl t v *ᵥ ψ
  have hα_eig : ∀ v ∈ G, symWeyl t v *ᵥ ψ = α v • ψ := fun v hv => by
    obtain ⟨c, hc⟩ := (Finset.mem_filter.1 hv).2
    have hαc : α v = c := by simp only [α, hc, dotProduct_smul, hψ, smul_eq_mul, mul_one]
    rwa [hαc]
  have hα_norm : ∀ v ∈ G, ‖α v‖ = 1 := fun v hv => by
    have h1 : star (symWeyl t v *ᵥ ψ) ⬝ᵥ (symWeyl t v *ᵥ ψ) = 1 := by
      rw [symWeyl, smul_mulVec, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, star_chi_mul_chi, one_mul, star_mulVec, ← dotProduct_mulVec,
        mulVec_mulVec, conjTranspose_mul_weyl, one_mulVec, hψ]
    rw [hα_eig v hv, star_smul, smul_dotProduct, dotProduct_smul, hψ, smul_eq_mul, smul_eq_mul,
      mul_one] at h1
    have hre := congrArg Complex.re h1
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at hre
    nlinarith [norm_nonneg (α v)]
  have hα_zero : ∀ v ∉ G, α v = 0 := by
    have hpar := sum_norm_symWeyl_expect_sq t hψ
    have hsplit : ∑ v ∈ G, ‖α v‖ ^ 2 + ∑ v ∈ Gᶜ, ‖α v‖ ^ 2 = (d : ℝ) ^ Fintype.card ι := by
      rw [Finset.sum_add_sum_compl]; exact hpar
    have hG_sum : ∑ v ∈ G, ‖α v‖ ^ 2 = (G.card : ℝ) := by
      rw [Finset.sum_congr rfl fun v hv => by rw [hα_norm v hv, one_pow], Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [hG_sum] at hsplit
    have hcompl0 : ∑ v ∈ Gᶜ, ‖α v‖ ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ v ∈ Gᶜ, ‖α v‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hge : ((d : ℝ) ^ Fintype.card ι) ≤ (G.card : ℝ) := by exact_mod_cast hG_ge
      linarith
    intro v hv
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hcompl0 v
      (Finset.mem_compl.2 hv)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
  have hG_hom : ∀ v ∈ G, ∀ w ∈ G, v + w ∈ G ∧ α (v + w) = α v * α w := fun v hv w hw => by
    have hvw1 : (symWeyl t v * symWeyl t w) *ᵥ ψ = (α v * α w) • ψ := by
      rw [← mulVec_mulVec, hα_eig w hw, mulVec_smul, hα_eig v hv, smul_smul, mul_comm]
    have hvw2 : (symWeyl t w * symWeyl t v) *ᵥ ψ = (α v * α w) • ψ := by
      rw [← mulVec_mulVec, hα_eig v hv, mulVec_smul, hα_eig w hw, smul_smul]
    set σ : ZMod d := v.2 ⬝ᵥ w.1 - v.1 ⬝ᵥ w.2
    have h1 : chi (t * σ) • (symWeyl t (v + w) *ᵥ ψ) = (α v * α w) • ψ := by
      rw [← smul_mulVec, ← symWeyl_mul ht v w]; exact hvw1
    have h2 : chi (-(t * σ)) • (symWeyl t (v + w) *ᵥ ψ) = (α v * α w) • ψ := by
      have hneg : t * (w.2 ⬝ᵥ v.1 - w.1 ⬝ᵥ v.2) = -(t * σ) := by
        simp only [σ, dotProduct_comm v.1 w.2, dotProduct_comm v.2 w.1]; ring
      rw [← hneg, add_comm v w, ← smul_mulVec, ← symWeyl_mul ht w v]; exact hvw2
    have hψ_ne : ψ ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at hψ; exact zero_ne_one hψ
    have hα_ne : α v * α w ≠ 0 := mul_ne_zero
      (norm_ne_zero_iff.1 (by rw [hα_norm v hv]; exact one_ne_zero))
      (norm_ne_zero_iff.1 (by rw [hα_norm w hw]; exact one_ne_zero))
    have hvec_ne : symWeyl t (v + w) *ᵥ ψ ≠ 0 := fun h0 => by
      rw [h0, smul_zero] at h1
      exact hα_ne ((smul_eq_zero.1 h1.symm).resolve_right hψ_ne)
    have hchi_eq : chi (t * σ) = chi (-(t * σ)) := by
      have hsub : (chi (t * σ) - chi (-(t * σ))) • (symWeyl t (v + w) *ᵥ ψ) = 0 := by
        rw [sub_smul, h1, h2, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hvec_ne)
    have hchi_σ : chi σ = 1 := by
      have hmul := congrArg (chi (t * σ) * ·) hchi_eq
      rw [← chi_add, ← chi_add, add_neg_cancel, chi_zero] at hmul
      have h2t : t * σ + t * σ = σ := by
        calc t * σ + t * σ = (2 * t) * σ := by ring
          _ = σ := by rw [ht, one_mul]
      rwa [h2t] at hmul
    have hσ0 : σ = 0 := (chi_eq_one_iff σ).1 hchi_σ
    rw [hσ0, mul_zero, chi_zero, one_smul] at h1
    have hmem : v + w ∈ G := Finset.mem_filter.2 ⟨Finset.mem_univ _, α v * α w, h1⟩
    exact ⟨hmem, by simp only [α, h1, dotProduct_smul, hψ, smul_eq_mul, mul_one]⟩
  rw [wigner, phasePoint_eq_sum_symWeyl ht u, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul]
  have hsumG : ∑ v : Lab d ι, (chi (u.2 ⬝ᵥ v.1 - v.2 ⬝ᵥ u.1) • symWeyl t v * pureProj ψ).trace =
      ∑ v ∈ G, chi (u.2 ⬝ᵥ v.1 - v.2 ⬝ᵥ u.1) * α v := by
    rw [← Finset.sum_subset (Finset.subset_univ G)]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_mul_pureProj]
    · intro v _ hv
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_mul_pureProj]
      change chi (u.2 ⬝ᵥ v.1 - v.2 ⬝ᵥ u.1) * α v = 0
      rw [hα_zero v hv, mul_zero]
  rw [hsumG]
  have hnonneg : 0 ≤ ∑ v ∈ G, chi (u.2 ⬝ᵥ v.1 - v.2 ⬝ᵥ u.1) * α v := by
    refine sum_hom_finset_nonneg (fun v hv w hw => (hG_hom v hv w hw).1) fun v hv w hw => ?_
    rw [(hG_hom v hv w hw).2]
    have hch : chi (u.2 ⬝ᵥ (v + w).1 - (v + w).2 ⬝ᵥ u.1) =
        chi (u.2 ⬝ᵥ v.1 - v.2 ⬝ᵥ u.1) * chi (u.2 ⬝ᵥ w.1 - w.2 ⬝ᵥ u.1) := by
      rw [← chi_add]; congr 1
      simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_dotProduct]; ring
    rw [hch]; ring
  have hd_nn : (0 : ℂ) ≤ ((d : ℂ) ^ Fintype.card ι)⁻¹ := by
    have : ((d : ℂ) ^ Fintype.card ι)⁻¹ = ((((d : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.zero_le_real]; positivity
  rw [div_eq_mul_inv, mul_right_comm]
  exact mul_nonneg (mul_nonneg hd_nn hd_nn) hnonneg

end PureBoundWigner

/-! ### Part 2: Explicit counterexample for every non-squarefree odd `d` -/

section NonSquarefreeCounterexample

variable {d : ℕ} [NeZero d]

/-- Subgroup state on `ZMod d` supported uniformly on `{x | m * x = 0}` where `d = p * m`. -/
noncomputable def psiSubgroup (d p : ℕ) : (Unit → ZMod d) → ℂ :=
  fun x => if ((d / p : ℕ) : ZMod d) * x () = 0 then
    (((Real.sqrt ((d / p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- Orthonormal subgroup-Fourier basis states `|ψ_{r, c}⟩` (`r : Fin p`, `c : Fin m`) on `ZMod d`
where `d = p * m`. -/
private noncomputable def subBasis (d p : ℕ) [NeZero d] (r : Fin p) (c : Fin (d / p)) :
    (Unit → ZMod d) → ℂ :=
  fun x =>
    if ((d / p : ℕ) : ZMod d) * (x () - (r.val : ZMod d)) = 0 then
      (((Real.sqrt ((d / p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        chi (((c.val : ℕ) : ZMod d) * (x () - (r.val : ZMod d)))
    else 0

/-- Uniform Weyl probability distribution on the `d`-element Lagrangian subgroup
`S = {(a, b) | m * a = 0 ∧ p * b = 0}` (for `d = p * m`). -/
private noncomputable def subChannel (d p : ℕ) (v : Lab d Unit) : ℝ :=
  if ((d / p : ℕ) : ZMod d) * v.1 () = 0 ∧ (p : ZMod d) * v.2 () = 0 then (d : ℝ)⁻¹ else 0

/-- In `ZMod d` with `a * b = d` (`a, b > 0`), the solutions of `b * x = 0` are precisely the `b`
multiples `0, a, 2a, ..., (b - 1)a`. -/
private theorem mul_eq_zero_iff_exists_fin_gen {a b : ℕ} (hab : a * b = d) (hb0 : 0 < b)
    (x : ZMod d) :
    (b : ZMod d) * x = 0 ↔ ∃ j : Fin b, x = ((a * j.val : ℕ) : ZMod d) := by
  constructor
  · intro h
    set k : ℕ := x.val
    have hk_lt : k < d := x.val_lt
    have hdvd : d ∣ b * k := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]; exact h
    have hab_dvd : a * b ∣ b * k := by rwa [hab]
    have ha_dvd : a ∣ k := by
      rw [mul_comm a b] at hab_dvd
      exact (Nat.mul_dvd_mul_iff_left hb0).1 hab_dvd
    obtain ⟨j, hj⟩ := ha_dvd
    have hjlt : j < b := by
      have : a * j < a * b := by rw [← hj, hab]; exact hk_lt
      exact Nat.lt_of_mul_lt_mul_left this
    refine ⟨⟨j, hjlt⟩, ?_⟩
    rw [← hj, ZMod.natCast_zmod_val]
  · rintro ⟨j, rfl⟩
    rw [← Nat.cast_mul, ← mul_assoc, mul_comm b a, hab, Nat.cast_mul, ZMod.natCast_self, zero_mul]

omit [NeZero d] in
/-- The `b` multiples `j ↦ (a * j : ZMod d)` are pairwise distinct when `a * b = d` (`a > 0`). -/
private theorem natCast_mul_fin_injective_gen {a b : ℕ} (hab : a * b = d) (ha0 : 0 < a) :
    Function.Injective (fun j : Fin b => ((a * j.val : ℕ) : ZMod d)) := by
  intro j₁ j₂ h
  have h1 : a * j₁.val < d := by
    calc a * j₁.val < a * b := Nat.mul_lt_mul_of_pos_left j₁.isLt ha0
      _ = d := hab
  have h2 : a * j₂.val < d := by
    calc a * j₂.val < a * b := Nat.mul_lt_mul_of_pos_left j₂.isLt ha0
      _ = d := hab
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left ha0 hval)

/-- Cardinality of `{x : ZMod d | b * x = 0}` is `b` when `a * b = d` (`a, b > 0`). -/
private theorem card_filter_mul_eq_zero {a b : ℕ} (hab : a * b = d) (ha0 : 0 < a) (hb0 : 0 < b) :
    (Finset.univ.filter fun x : ZMod d => (b : ZMod d) * x = 0).card = b := by
  have himg : (Finset.univ.filter fun x : ZMod d => (b : ZMod d) * x = 0) =
      Finset.univ.image (fun j : Fin b => ((a * j.val : ℕ) : ZMod d)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      mul_eq_zero_iff_exists_fin_gen hab hb0, eq_comm]
  rw [himg, Finset.card_image_of_injective _ (natCast_mul_fin_injective_gen hab ha0),
    Finset.card_fin]

/-- Character sum over `{b : ZMod d | p * b = 0}` for `p * (d / p) = d`. -/
private theorem sum_chi_annihilator {p : ℕ} (hpm : p * (d / p) = d) (hp0 : 0 < p) (z : ZMod d) :
    ∑ b : ZMod d, (if (p : ZMod d) * b = 0 then chi (b * z) else 0) =
      if ((d / p : ℕ) : ZMod d) * z = 0 then (p : ℂ) else 0 := by
  have hm0 : 0 < d / p := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hpm; exact NeZero.ne d hpm.symm
  have hmp : (d / p) * p = d := by rw [mul_comm]; exact hpm
  rw [← Finset.sum_filter]
  have himg : (Finset.univ.filter fun b : ZMod d => (p : ZMod d) * b = 0) =
      Finset.univ.image (fun r : Fin p => (((d / p) * r.val : ℕ) : ZMod d)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      mul_eq_zero_iff_exists_fin_gen hmp hp0, eq_comm]
  rw [himg, Finset.sum_image (fun a _ b _ h => natCast_mul_fin_injective_gen hmp hm0 h)]
  have hpow_chi : ∀ (w : ZMod d) (n : ℕ), (chi w) ^ n = chi ((n : ZMod d) * w) := by
    intro w n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, ← chi_add, Nat.cast_succ, add_mul, one_mul]
  have hterm : ∀ r : Fin p,
      chi ((((d / p) * r.val : ℕ) : ZMod d) * z) =
        (chi (((d / p : ℕ) : ZMod d) * z)) ^ r.val := fun r => by
    rw [hpow_chi, Nat.cast_mul]; congr 1; ring
  simp_rw [hterm]
  by_cases hz : ((d / p : ℕ) : ZMod d) * z = 0
  · rw [ite_eq_left hz]; simp [hz]
  · rw [ite_eq_right hz]
    set ω : ℂ := chi (((d / p : ℕ) : ZMod d) * z)
    have hω_ne : ω ≠ 1 := fun h1 => hz ((chi_eq_one_iff _).1 h1)
    have hω_p : ω ^ p = 1 := by
      rw [hpow_chi, ← mul_assoc, ← Nat.cast_mul, hpm, ZMod.natCast_self, zero_mul, chi_zero]
    have hgeom : (ω - 1) * ∑ r : Fin p, ω ^ r.val = ω ^ p - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ω ^ k), mul_comm]
      exact geom_sum_mul ω p
    rw [hω_p, sub_self] at hgeom
    exact (mul_eq_zero.1 hgeom).resolve_left (sub_ne_zero.2 hω_ne)

/-- Character sum over `c : Fin (d / p)` when `(d / p) * z = 0`. -/
private theorem sum_chi_fin_subgroup {p : ℕ} (z : ZMod d) (hz : ((d / p : ℕ) : ZMod d) * z = 0) :
    ∑ c : Fin (d / p), chi (((c.val : ℕ) : ZMod d) * z) =
      if z = 0 then ((d / p : ℕ) : ℂ) else 0 := by
  have hpow_chi : ∀ n : ℕ, (chi z) ^ n = chi ((n : ZMod d) * z) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, ← chi_add, Nat.cast_succ, add_mul, one_mul]
  have hterm : ∀ c : Fin (d / p), chi (((c.val : ℕ) : ZMod d) * z) = (chi z) ^ c.val :=
    fun c => (hpow_chi c.val).symm
  simp_rw [hterm]
  by_cases hz0 : z = 0
  · rw [ite_eq_left hz0]; simp [hz0]
  · rw [ite_eq_right hz0]
    have hne : chi z ≠ 1 := fun h1 => hz0 ((chi_eq_one_iff z).1 h1)
    have hpow_m : (chi z) ^ (d / p) = 1 := by rw [hpow_chi, hz, chi_zero]
    have hgeom : (chi z - 1) * ∑ c : Fin (d / p), (chi z) ^ c.val = (chi z) ^ (d / p) - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (chi z) ^ k), mul_comm]
      exact geom_sum_mul (chi z) (d / p)
    rw [hpow_m, sub_self] at hgeom
    exact (mul_eq_zero.1 hgeom).resolve_left (sub_ne_zero.2 hne)

/-- Unique coset representative `r₀ : Fin p` of `x : ZMod d` modulo `p` when `p * (d / p) = d`. -/
private theorem coset_rep_unique {p : ℕ} (hpm : p * (d / p) = d) (hp0 : 0 < p) (x : ZMod d) :
    let r₀ : Fin p := ⟨x.val % p, Nat.mod_lt _ hp0⟩
    ∀ r : Fin p, ((d / p : ℕ) : ZMod d) * (x - (r.val : ZMod d)) = 0 ↔ r = r₀ := by
  have hm0 : 0 < d / p := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hpm; exact NeZero.ne d hpm.symm
  intro r₀ r
  have hr₀ : ((d / p : ℕ) : ZMod d) * (x - (r₀.val : ZMod d)) = 0 := by
    have hle : x.val % p ≤ x.val := Nat.mod_le _ _
    have hdiv := Nat.div_add_mod x.val p
    have hsub : x - (r₀.val : ZMod d) = ((p * (x.val / p) : ℕ) : ZMod d) := by
      have hnat : x.val - x.val % p = p * (x.val / p) := Nat.sub_eq_of_eq_add hdiv.symm
      rw [← hnat, Nat.cast_sub hle, ZMod.natCast_zmod_val]
    rw [hsub, ← Nat.cast_mul, ← mul_assoc, mul_comm (d / p) p, hpm, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  constructor
  · intro hr
    have hdiff : ((d / p : ℕ) : ZMod d) * ((r₀.val : ZMod d) - (r.val : ZMod d)) = 0 := by
      linear_combination hr - hr₀
    have hp_le_d : p ≤ d := by rw [← hpm]; exact Nat.le_mul_of_pos_right p hm0
    have hmod : r₀.val % p = r.val % p := by
      by_cases hle : r.val ≤ r₀.val
      · obtain ⟨j, hj⟩ := (mul_eq_zero_iff_exists_fin_gen hpm hm0 _).1 hdiff
        have hsub : ((r₀.val - r.val : ℕ) : ZMod d) = ((p * j.val : ℕ) : ZMod d) := by
          rw [Nat.cast_sub hle]; exact hj
        have hlt1 : r₀.val - r.val < d := by have := r₀.isLt; omega
        have hlt2 : p * j.val < d := by
          calc p * j.val < p * (d / p) := Nat.mul_lt_mul_of_pos_left j.isLt hp0
            _ = d := hpm
        have hval := congrArg ZMod.val hsub
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
        exact ((Nat.modEq_iff_dvd' hle).2 ⟨j.val, hval⟩).symm
      · push Not at hle
        have hdiff2 : ((d / p : ℕ) : ZMod d) * ((r.val : ZMod d) - (r₀.val : ZMod d)) = 0 := by
          rw [show (r.val : ZMod d) - (r₀.val : ZMod d) =
            -((r₀.val : ZMod d) - (r.val : ZMod d)) by ring, mul_neg, hdiff, neg_zero]
        obtain ⟨j, hj⟩ := (mul_eq_zero_iff_exists_fin_gen hpm hm0 _).1 hdiff2
        have hsub : ((r.val - r₀.val : ℕ) : ZMod d) = ((p * j.val : ℕ) : ZMod d) := by
          rw [Nat.cast_sub hle.le]; exact hj
        have hlt1 : r.val - r₀.val < d := by have := r.isLt; omega
        have hlt2 : p * j.val < d := by
          calc p * j.val < p * (d / p) := Nat.mul_lt_mul_of_pos_left j.isLt hp0
            _ = d := hpm
        have hval := congrArg ZMod.val hsub
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
        exact (Nat.modEq_iff_dvd' hle.le).2 ⟨j.val, hval⟩
    rw [Nat.mod_eq_of_lt r₀.isLt, Nat.mod_eq_of_lt r.isLt] at hmod
    exact Fin.ext hmod.symm
  · rintro rfl; exact hr₀

/-- Unit norm of `psiSubgroup d p`. -/
private theorem unit_psiSubgroup {p : ℕ} (hpm : p * (d / p) = d) (hp0 : 0 < p) :
    star (psiSubgroup d p) ⬝ᵥ psiSubgroup d p = 1 := by
  have hm0 : 0 < d / p := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hpm; exact NeZero.ne d hpm.symm
  have hsq : (((Real.sqrt ((d / p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((d / p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = (((d / p : ℕ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [dotProduct]
  have hsum_eq : ∑ x : Unit → ZMod d, star (psiSubgroup d p) x * psiSubgroup d p x =
      ∑ x : ZMod d, if ((d / p : ℕ) : ZMod d) * x = 0 then (((d / p : ℕ) : ℂ))⁻¹ else 0 := by
    refine Fintype.sum_equiv (Equiv.funUnique Unit (ZMod d)) _ _ fun x => ?_
    simp only [Equiv.funUnique_apply, Pi.star_apply, psiSubgroup]
    split_ifs with h
    · rw [Complex.star_def, Complex.conj_ofReal, hsq]
    · simp
  rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, card_filter_mul_eq_zero hpm hp0 hm0,
    nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm0.ne')]

/-- Matrix-entry formula for `weylChannel (subChannel d p) M`. -/
private theorem weylChannel_subChannel_apply {p : ℕ} (hpm : p * (d / p) = d) (hp0 : 0 < p)
    (M : Op d Unit) (x y : Unit → ZMod d) :
    weylChannel (subChannel d p) M x y =
      if ((d / p : ℕ) : ZMod d) * (x () - y ()) = 0 then
        (((d / p : ℕ) : ℂ))⁻¹ *
          ∑ a : ZMod d, (if ((d / p : ℕ) : ZMod d) * a = 0 then M (k (x () - a)) (k (y () - a))
            else 0)
      else 0 := by
  have hm0 : 0 < d / p := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hpm; exact NeZero.ne d hpm.symm
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp0.ne'
  have hm_ne : ((d / p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  simp only [weylChannel, Matrix.sum_apply, Matrix.smul_apply, weyl_conj_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  have h1 : ∀ a : Unit → ZMod d,
      ∑ b : Unit → ZMod d, (subChannel d p (a, b) : ℂ) *
          (chi (b ⬝ᵥ (x - y)) * M (x - a) (y - a)) =
        (if ((d / p : ℕ) : ZMod d) * a () = 0 then
          (d : ℂ)⁻¹ * M (x - a) (y - a) *
            ∑ b : ZMod d, (if (p : ZMod d) * b = 0 then chi (b * (x () - y ())) else 0)
        else 0) := fun a => by
    by_cases ha : ((d / p : ℕ) : ZMod d) * a () = 0
    · rw [ite_eq_left ha, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.funUnique Unit (ZMod d)) _ _ fun b => ?_
      simp only [Equiv.funUnique_apply, subChannel, ha, true_and, dotProduct, Finset.univ_unique,
        Finset.sum_singleton, Pi.sub_apply]
      split_ifs with hb
      · simp only [Complex.ofReal_inv, Complex.ofReal_natCast]; ring
      · simp
    · rw [ite_eq_right ha]
      exact Finset.sum_eq_zero fun b _ => by simp [subChannel, ha]
  simp_rw [h1, sum_chi_annihilator hpm hp0 (x () - y ())]
  by_cases hxy : ((d / p : ℕ) : ZMod d) * (x () - y ()) = 0
  · rw [ite_eq_left hxy, ite_eq_left hxy, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.funUnique Unit (ZMod d)) _ _ fun a => ?_
    simp only [Equiv.funUnique_apply]
    split_ifs with ha
    · have hx : x - a = k (x () - a ()) := by ext ⟨⟩; rfl
      have hy : y - a = k (y () - a ()) := by ext ⟨⟩; rfl
      rw [hx, hy]
      have hdp_eq : (d : ℂ)⁻¹ * (p : ℂ) = (((d / p : ℕ) : ℂ))⁻¹ := by
        have : (d : ℂ) = (p : ℂ) * ((d / p : ℕ) : ℂ) := by exact_mod_cast hpm.symm
        rw [this]; field_simp [hp_ne, hm_ne]
      linear_combination M (k (x () - a ())) (k (y () - a ())) * hdp_eq
    · simp
  · rw [ite_eq_right hxy, ite_eq_right hxy]
    refine Finset.sum_eq_zero fun a _ => by split_ifs <;> simp

/-- The subgroup Weyl channel `subChannel d p` equals the entanglement-breaking projective
dephasing channel onto `{subBasis d p r c}`. -/
private theorem weylChannel_subChannel_eq_dephase {p : ℕ} (hpm : p * (d / p) = d) (hp0 : 0 < p)
    (M : Op d Unit) :
    weylChannel (subChannel d p) M =
      ∑ r : Fin p, ∑ c : Fin (d / p),
        pureProj (subBasis d p r c) * M * pureProj (subBasis d p r c) := by
  have hm0 : 0 < d / p := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hpm; exact NeZero.ne d hpm.symm
  have hm_ne : ((d / p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have hsq : (((Real.sqrt ((d / p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((d / p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = (((d / p : ℕ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  ext x y
  rw [weylChannel_subChannel_apply hpm hp0]
  simp only [Matrix.sum_apply]
  have hrhs_term : ∀ (r : Fin p) (c : Fin (d / p)),
      (pureProj (subBasis d p r c) * M * pureProj (subBasis d p r c)) x y =
        subBasis d p r c x * star (subBasis d p r c y) *
          ∑ s : ZMod d, ∑ t : ZMod d,
            star (subBasis d p r c (k s)) * M (k s) (k t) * subBasis d p r c (k t) := fun r c => by
    rw [pureProj_mul_mul_pureProj, Matrix.smul_apply, pureProj, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, mul_comm, dotProduct]
    congr 1
    refine Fintype.sum_equiv (Equiv.funUnique Unit (ZMod d)) _ _ fun s => ?_
    simp only [Equiv.funUnique_apply, Pi.star_apply, mulVec, dotProduct, Finset.mul_sum]
    have hs : s = k (s ()) := by ext ⟨⟩; rfl
    conv_lhs => rw [hs]
    refine Fintype.sum_equiv (Equiv.funUnique Unit (ZMod d)) _ _ fun t => ?_
    have ht : t = k (t ()) := by ext ⟨⟩; rfl
    conv_lhs => rw [ht]
    simp only [Equiv.funUnique_apply]; ring
  simp_rw [hrhs_term]
  let r₀ : Fin p := ⟨(x ()).val % p, Nat.mod_lt _ hp0⟩
  have hr_unique := coset_rep_unique hpm hp0 (x ())
  have hr₀_eq : ((d / p : ℕ) : ZMod d) * (x () - (r₀.val : ZMod d)) = 0 := (hr_unique r₀).2 rfl
  rw [Finset.sum_eq_single r₀]
  · by_cases hxy : ((d / p : ℕ) : ZMod d) * (x () - y ()) = 0
    · rw [ite_eq_left hxy]
      have hyr₀ : ((d / p : ℕ) : ZMod d) * (y () - (r₀.val : ZMod d)) = 0 := by
        have : y () - (r₀.val : ZMod d) = (x () - (r₀.val : ZMod d)) - (x () - y ()) := by ring
        rw [this, mul_sub, hr₀_eq, hxy, sub_zero]
      have hterm_c : ∀ c : Fin (d / p),
          subBasis d p r₀ c x * star (subBasis d p r₀ c y) *
            ∑ s : ZMod d, ∑ t : ZMod d,
              star (subBasis d p r₀ c (k s)) * M (k s) (k t) * subBasis d p r₀ c (k t) =
          ∑ s : ZMod d, ∑ t : ZMod d,
            if ((d / p : ℕ) : ZMod d) * (s - (r₀.val : ZMod d)) = 0 ∧
               ((d / p : ℕ) : ZMod d) * (t - (r₀.val : ZMod d)) = 0 then
              (((d / p : ℕ) : ℂ))⁻¹ * (((d / p : ℕ) : ℂ))⁻¹ *
                chi (((c.val : ℕ) : ZMod d) * ((x () - y ()) - (s - t))) * M (k s) (k t)
            else 0 := fun c => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
        simp only [subBasis, k_apply, hr₀_eq, hyr₀, ↓reduceIte]
        by_cases hs : ((d / p : ℕ) : ZMod d) * (s - (r₀.val : ZMod d)) = 0
        · by_cases ht : ((d / p : ℕ) : ZMod d) * (t - (r₀.val : ZMod d)) = 0
          · simp only [hs, ht, and_self, ↓reduceIte, star_mul', Complex.star_def,
              Complex.conj_ofReal, star_chi]
            have hchi4 : chi (((c.val : ℕ) : ZMod d) * (x () - (r₀.val : ZMod d))) *
                  chi (-(((c.val : ℕ) : ZMod d) * (y () - (r₀.val : ZMod d)))) *
                  (chi (-(((c.val : ℕ) : ZMod d) * (s - (r₀.val : ZMod d)))) *
                  chi (((c.val : ℕ) : ZMod d) * (t - (r₀.val : ZMod d)))) =
                chi (((c.val : ℕ) : ZMod d) * ((x () - y ()) - (s - t))) := by
              rw [← chi_add, ← chi_add, ← chi_add]; congr 1; ring
            calc (((Real.sqrt ((d / p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
                    chi (((c.val : ℕ) : ZMod d) * (x () - (r₀.val : ZMod d))) *
                    ((((Real.sqrt ((d / p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
                      chi (-(((c.val : ℕ) : ZMod d) * (y () - (r₀.val : ZMod d))))) *
                    ((((Real.sqrt ((d / p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
                      chi (-(((c.val : ℕ) : ZMod d) * (s - (r₀.val : ZMod d)))) * M (k s) (k t) *
                      ((((Real.sqrt ((d / p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
                        chi (((c.val : ℕ) : ZMod d) * (t - (r₀.val : ZMod d)))))
                = ((((Real.sqrt ((d / p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
                    (((Real.sqrt ((d / p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) *
                    ((((Real.sqrt ((d / p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
                    (((Real.sqrt ((d / p : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) *
                    (chi (((c.val : ℕ) : ZMod d) * (x () - (r₀.val : ZMod d))) *
                      chi (-(((c.val : ℕ) : ZMod d) * (y () - (r₀.val : ZMod d)))) *
                      (chi (-(((c.val : ℕ) : ZMod d) * (s - (r₀.val : ZMod d)))) *
                        chi (((c.val : ℕ) : ZMod d) * (t - (r₀.val : ZMod d))))) *
                    M (k s) (k t) := by ring
              _ = _ := by rw [hsq, hchi4]
          · simp [hs, ht]
        · simp [hs]
      simp_rw [hterm_c]
      rw [Finset.sum_comm]
      have hswap2 : ∀ s : ZMod d,
          ∑ c : Fin (d / p), ∑ t : ZMod d,
            (if ((d / p : ℕ) : ZMod d) * (s - (r₀.val : ZMod d)) = 0 ∧
                ((d / p : ℕ) : ZMod d) * (t - (r₀.val : ZMod d)) = 0 then
              (((d / p : ℕ) : ℂ))⁻¹ * (((d / p : ℕ) : ℂ))⁻¹ *
                chi (((c.val : ℕ) : ZMod d) * ((x () - y ()) - (s - t))) * M (k s) (k t)
            else 0) =
          if ((d / p : ℕ) : ZMod d) * (s - (r₀.val : ZMod d)) = 0 then
            (((d / p : ℕ) : ℂ))⁻¹ * M (k s) (k (y () - (x () - s)))
          else 0 := fun s => by
        rw [Finset.sum_comm]
        by_cases hs : ((d / p : ℕ) : ZMod d) * (s - (r₀.val : ZMod d)) = 0
        · rw [ite_eq_left hs]
          rw [Finset.sum_eq_single (y () - (x () - s))]
          · have ht0 : ((d / p : ℕ) : ZMod d) * ((y () - (x () - s)) - (r₀.val : ZMod d)) = 0 := by
              have : (y () - (x () - s)) - (r₀.val : ZMod d) =
                  (s - (r₀.val : ZMod d)) - (x () - y ()) := by ring
              rw [this, mul_sub, hs, hxy, sub_zero]
            have hdif : (x () - y ()) - (s - (y () - (x () - s))) = 0 := by ring
            simp only [hs, ht0, and_self, ↓reduceIte, hdif, mul_zero, chi_zero, mul_one,
              Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            field_simp [hm_ne]
          · intro t _ hne
            by_cases ht : ((d / p : ℕ) : ZMod d) * (t - (r₀.val : ZMod d)) = 0
            · simp only [hs, ht, and_self, ↓reduceIte]
              have hz_mul : ((d / p : ℕ) : ZMod d) * ((x () - y ()) - (s - t)) = 0 := by
                have : (x () - y ()) - (s - t) =
                    (x () - y ()) - (s - (r₀.val : ZMod d)) + (t - (r₀.val : ZMod d)) := by ring
                rw [this, mul_add, mul_sub, hxy, hs, ht]; ring
              have hz_ne : (x () - y ()) - (s - t) ≠ 0 := fun h0 => hne (by linear_combination h0)
              have hfact : ∑ c : Fin (d / p),
                    (((d / p : ℕ) : ℂ))⁻¹ * (((d / p : ℕ) : ℂ))⁻¹ *
                      chi (((c.val : ℕ) : ZMod d) * ((x () - y ()) - (s - t))) * M (k s) (k t) =
                  ((((d / p : ℕ) : ℂ))⁻¹ * (((d / p : ℕ) : ℂ))⁻¹ * M (k s) (k t)) *
                    ∑ c : Fin (d / p),
                      chi (((c.val : ℕ) : ZMod d) * ((x () - y ()) - (s - t))) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
              rw [hfact, sum_chi_fin_subgroup _ hz_mul, ite_eq_right hz_ne, mul_zero]
            · simp [ht]
          · simp
        · rw [ite_eq_right hs]
          exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun c _ => by simp [hs]
      simp_rw [hswap2]
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.subLeft (x ())) _ _ fun a => ?_
      simp only [Equiv.subLeft_apply]
      have hcond : (((d / p : ℕ) : ZMod d) * a = 0) ↔
          (((d / p : ℕ) : ZMod d) * ((x () - a) - (r₀.val : ZMod d)) = 0) := by
        have : (x () - a) - (r₀.val : ZMod d) = (x () - (r₀.val : ZMod d)) - a := by ring
        rw [this, mul_sub, hr₀_eq, zero_sub, neg_eq_zero]
      have hya : y () - (x () - (x () - a)) = y () - a := by ring
      by_cases ha : ((d / p : ℕ) : ZMod d) * a = 0
      · rw [ite_eq_left ha, ite_eq_left (hcond.1 ha), hya]
      · rw [ite_eq_right ha, ite_eq_right (mt hcond.2 ha), mul_zero]
    · rw [ite_eq_right hxy]
      have hyr₀ : ((d / p : ℕ) : ZMod d) * (y () - (r₀.val : ZMod d)) ≠ 0 := fun h0 => hxy (by
        have : x () - y () = (x () - (r₀.val : ZMod d)) - (y () - (r₀.val : ZMod d)) := by ring
        rw [this, mul_sub, hr₀_eq, h0, sub_self])
      exact (Finset.sum_eq_zero fun c _ => by simp [subBasis, hyr₀]).symm
  · intro r _ hr
    exact Finset.sum_eq_zero fun c _ => by
      have hne : ((d / p : ℕ) : ZMod d) * (x () - (r.val : ZMod d)) ≠ 0 := mt (hr_unique r).1 hr
      simp [subBasis, hne]
  · simp

/-- `subChannel d p` is a PPT Weyl channel (its transpose is completely positive with `d`
explicit rank-1 Kraus operators `|v*⟩⟨v|`). -/
private theorem isPPTWeyl_subChannel {p : ℕ} (hpm : p * (d / p) = d) (hp0 : 0 < p) :
    IsPPTWeyl (subChannel d p) where
  nonneg v := by simp only [subChannel]; split_ifs <;> positivity
  sum_eq_one := by
    have hm0 : 0 < d / p := Nat.pos_of_ne_zero fun h => by
      rw [h, mul_zero] at hpm; exact NeZero.ne d hpm.symm
    have hmp : (d / p) * p = d := by rw [mul_comm]; exact hpm
    rw [Fintype.sum_prod_type]
    have hrow : ∀ a : Unit → ZMod d,
        ∑ b : Unit → ZMod d, subChannel d p (a, b) =
          if ((d / p : ℕ) : ZMod d) * a () = 0 then (p : ℝ) * (d : ℝ)⁻¹ else 0 := fun a => by
      by_cases ha : ((d / p : ℕ) : ZMod d) * a () = 0
      · rw [ite_eq_left ha]
        have h1 : ∑ b : Unit → ZMod d, subChannel d p (a, b) =
            ∑ b : ZMod d, if (p : ZMod d) * b = 0 then (d : ℝ)⁻¹ else 0 :=
          Fintype.sum_equiv (Equiv.funUnique Unit (ZMod d)) _ _ fun b => by simp [subChannel, ha]
        rw [h1, ← Finset.sum_filter, Finset.sum_const, card_filter_mul_eq_zero hmp hm0 hp0,
          nsmul_eq_mul]
      · rw [ite_eq_right ha]
        exact Finset.sum_eq_zero fun b _ => by simp [subChannel, ha]
    simp_rw [hrow]
    have h2 : ∑ a : Unit → ZMod d,
          (if ((d / p : ℕ) : ZMod d) * a () = 0 then (p : ℝ) * (d : ℝ)⁻¹ else 0) =
        ∑ a : ZMod d, if ((d / p : ℕ) : ZMod d) * a = 0 then (p : ℝ) * (d : ℝ)⁻¹ else 0 :=
      Fintype.sum_equiv (Equiv.funUnique Unit (ZMod d)) _ _ fun _ => rfl
    rw [h2, ← Finset.sum_filter, Finset.sum_const, card_filter_mul_eq_zero hpm hp0 hm0,
      nsmul_eq_mul, ← mul_assoc]
    have hd_eq : ((d / p : ℕ) : ℝ) * (p : ℝ) = (d : ℝ) := by
      rw [mul_comm]; exact_mod_cast hpm
    rw [hd_eq, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne d))]
  ppt := by
    refine BoundMagic.IsKraus.of_fintype
      (fun rc : Fin p × Fin (d / p) =>
        vecMulVec (star (subBasis d p rc.1 rc.2)) (star (subBasis d p rc.1 rc.2))) fun M => ?_
    rw [weylChannel_subChannel_eq_dephase hpm hp0, Fintype.sum_prod_type]
    ext x y
    simp only [transpose_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    let v := subBasis d p r c
    have hK : (vecMulVec (star v) (star v) * M * (vecMulVec (star v) (star v))ᴴ) x y =
        (pureProj v * M * pureProj v) y x := by
      rw [pureProj_mul_mul_pureProj, Matrix.smul_apply, pureProj, vecMulVec_apply, Pi.star_apply,
        smul_eq_mul]
      simp only [Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply, Pi.star_apply, star_mul',
        star_star, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    exact hK.symm

/-- `psiSubgroup d p` is fixed by `weylChannel (subChannel d p)`, hence
`pureProj (psiSubgroup d p) ∈ boundSet d Unit`. -/
private theorem pureProj_psiSubgroup_mem_boundSet {p : ℕ} (hpm : p * (d / p) = d) (hp0 : 0 < p) :
    pureProj (psiSubgroup d p) ∈ boundSet d Unit := by
  have hm0 : 0 < d / p := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hpm; exact NeZero.ne d hpm.symm
  have hppt := isPPTWeyl_subChannel hpm hp0
  have hunit := unit_psiSubgroup hpm hp0
  have hst : IsState (pureProj (psiSubgroup d p)) := by
    refine ⟨?_, ?_⟩
    · rw [pureProj]; exact Matrix.posSemidef_vecMulVec_self_star _
    · rw [← hunit]; simp [pureProj, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
  have hfix : weylChannel (subChannel d p) (pureProj (psiSubgroup d p)) =
      pureProj (psiSubgroup d p) := by
    have hinv : ∀ v : Lab d Unit,
        ((d / p : ℕ) : ZMod d) * v.1 () = 0 → (p : ZMod d) * v.2 () = 0 →
        weyl v * pureProj (psiSubgroup d p) * (weyl v)ᴴ =
          pureProj (psiSubgroup d p) := fun v ha hb => by
      have heig : weyl v *ᵥ psiSubgroup d p = psiSubgroup d p := by
        ext x
        rw [mulVec, dotProduct, Finset.sum_eq_single (x - v.1)]
        · simp only [weyl_apply, sub_add_cancel, ↓reduceIte, psiSubgroup, Pi.sub_apply]
          have hiff : (((d / p : ℕ) : ZMod d) * (x () - v.1 ()) = 0) ↔
              (((d / p : ℕ) : ZMod d) * x () = 0) := by rw [mul_sub, ha, sub_zero]
          by_cases hx : ((d / p : ℕ) : ZMod d) * x () = 0
          · rw [ite_eq_left (hiff.2 hx), ite_eq_left hx]
            obtain ⟨j, hj⟩ := (mul_eq_zero_iff_exists_fin_gen hpm hm0 (x () - v.1 ())).1 (hiff.2 hx)
            have hdot : v.2 ⬝ᵥ (x - v.1) = 0 := by
              simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, hj,
                Nat.cast_mul]
              rw [show v.2 default * ((p : ZMod d) * (j.val : ZMod d)) =
                ((p : ZMod d) * v.2 ()) * (j.val : ZMod d) by ring, hb, zero_mul]
            rw [hdot, chi_zero, one_mul]
          · rw [ite_eq_right (mt hiff.1 hx), ite_eq_right hx, mul_zero]
        · intro s _ hs
          have hne : x ≠ s + v.1 := fun h => hs (by rw [h]; abel)
          simp [weyl_apply, hne]
        · simp
      rw [← pureProj_mulVec_rect, heig]
    have hsum : weylChannel (subChannel d p) (pureProj (psiSubgroup d p)) =
        (∑ v : Lab d Unit, (subChannel d p v : ℂ)) • pureProj (psiSubgroup d p) := by
      rw [weylChannel, Finset.sum_smul]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : ((d / p : ℕ) : ZMod d) * v.1 () = 0 ∧ (p : ZMod d) * v.2 () = 0
      · rw [hinv v h.1 h.2]
      · simp [subChannel, h]
    rw [hsum, ← Complex.ofReal_sum, hppt.sum_eq_one, Complex.ofReal_one, one_smul]
  exact subset_boundSet ⟨subChannel d p, pureProj (psiSubgroup d p), hppt, hst, hfix.symm⟩

/-- `IsClifford.labelMap` is additive on `Lab d ι`. -/
private theorem IsClifford.labelMap_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Op d ι} (hU : IsClifford U) (v w : Lab d ι) :
    hU.labelMap (v + w) = hU.labelMap v + hU.labelMap w := by
  obtain ⟨cv, hcv, hv⟩ := (hU.conj_weyl v).choose_spec
  obtain ⟨cw, hcw, hw⟩ := (hU.conj_weyl w).choose_spec
  obtain ⟨cvw, hcvw, hvw⟩ := (hU.conj_weyl (v + w)).choose_spec
  have hmul : (U * weyl v * Uᴴ) * (U * weyl w * Uᴴ) =
      chi (v.2 ⬝ᵥ w.1) • (U * weyl (v + w) * Uᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc (weyl v), weyl_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [hv, hw, hvw, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, weyl_mul, smul_smul]
    at hmul
  have hne : chi (v.2 ⬝ᵥ w.1) * cvw ≠ 0 := mul_ne_zero
    (norm_ne_zero_iff.1 (by rw [norm_chi]; exact one_ne_zero))
    (fun h0 => by rw [h0, mul_zero] at hcvw; exact zero_ne_one hcvw)
  have hEq : weyl (hU.labelMap (v + w)) =
      ((chi (v.2 ⬝ᵥ w.1) * cvw)⁻¹ * (cv * cw * chi ((hU.labelMap v).2 ⬝ᵥ (hU.labelMap w).1))) •
        weyl (hU.labelMap v + hU.labelMap w) := by
    have := congrArg ((chi (v.2 ⬝ᵥ w.1) * cvw)⁻¹ • ·) hmul.symm
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_smul] at this
  exact eq_of_weyl_eq_smul hEq

/-- Counting `m`-torsion Weyl stabilizers separates `ψ₀` (subgroup state on site `i₀`, `|0⟩`
elsewhere) from every `U |0…0⟩` (`U` Clifford) whenever `p * m = d`, `p ∣ m`, `1 < p`. -/
private theorem psiSubgroupAll_not_mem_pureStab {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) {p : ℕ} (hp1 : 1 < p) (hpm : p * (d / p) = d) (hp_dvd_m : p ∣ d / p) :
    let ψ₀ : (ι → ZMod d) → ℂ := fun s =>
      if ∀ j : ι, j ≠ i₀ → s j = 0 then psiSubgroup d p (k (s i₀)) else 0
    pureProj ψ₀ ∉ pureStab d ι := by
  classical
  have hp0 : 0 < p := by omega
  let m : ℕ := d / p
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by
    change d / p = 0 at h; rw [h, mul_zero] at hpm; exact NeZero.ne d hpm.symm
  have hmp : m * p = d := by dsimp only [m]; rw [mul_comm]; exact hpm
  intro ψ₀ ⟨U, hU, hUeq⟩
  let f : Lab d ι → Lab d ι := hU.labelMap
  have hf_add : ∀ v w, f (v + w) = f v + f w := fun v w => hU.labelMap_add v w
  have hf_zero : f 0 = 0 := by
    have h := hf_add 0 0; rw [add_zero] at h
    simpa using congrArg (· - f 0) h.symm
  have hf_nsmul : ∀ (n : ℕ) (v : Lab d ι), f (n • v) = n • f v := fun n v => by
    induction n with
    | zero => simp [hf_zero]
    | succ n ih => rw [succ_nsmul, succ_nsmul, hf_add, ih]
  let T0 : Finset (Lab d ι) := Finset.univ.filter fun v => v.1 = 0 ∧ m • v = 0
  let Tψ : Finset (Lab d ι) := Finset.univ.filter fun w =>
    weyl w * pureProj ψ₀ * (weyl w)ᴴ = pureProj ψ₀ ∧ m • w = 0
  have hcard_le : Tψ.card ≤ T0.card := by
    have hbij : Function.Bijective f :=
      ⟨hU.labelMap_injective, Finite.surjective_of_injective hU.labelMap_injective⟩
    let eF : Lab d ι ≃ Lab d ι := Equiv.ofBijective f hbij
    have hmem : ∀ w ∈ Tψ, eF.symm w ∈ T0 := fun w hw => by
      rcases Finset.mem_filter.1 hw with ⟨_, hstab, hm0w⟩
      let v := eF.symm w
      have hfv : f v = w := eF.apply_symm_apply w
      have hmv : m • v = 0 := hU.labelMap_injective (by
        change f (m • v) = f 0; rw [hf_nsmul, hfv, hm0w, hf_zero])
      obtain ⟨c, hc, hUw⟩ := (hU.conj_weyl v).choose_spec
      change U * weyl v * Uᴴ = c • weyl (f v) at hUw
      rw [hfv] at hUw
      have hstab0 : weyl v * zeroState d ι * (weyl v)ᴴ = zeroState d ι := by
        have hconj : (U * weyl v * Uᴴ) * (U * zeroState d ι * Uᴴ) * (U * weyl v * Uᴴ)ᴴ =
            U * (weyl v * zeroState d ι * (weyl v)ᴴ) * Uᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul,
            ← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul]
        have h1 : U * (weyl v * zeroState d ι * (weyl v)ᴴ) * Uᴴ = U * zeroState d ι * Uᴴ := by
          rw [← hconj, hUw, ← hUeq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, smul_smul, hc, one_smul, hstab]
        have h2 := congrArg (fun M => Uᴴ * M * U) h1
        have hcancel : ∀ M : Op d ι, Uᴴ * (U * M * Uᴴ) * U = M := fun M => by
          calc Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by simp [Matrix.mul_assoc]
            _ = M := by rw [hU.conjTranspose_mul_self, Matrix.one_mul, Matrix.mul_one]
        rwa [hcancel, hcancel] at h2
      have hv1 : v.1 = 0 := by
        have h00 := congrFun (congrFun hstab0 v.1) v.1
        rw [weyl_conj_apply, zeroState, Matrix.single_apply, Matrix.single_apply] at h00
        simp only [sub_self, dotProduct_zero, chi_zero, mul_one, and_self, ↓reduceIte] at h00
        by_contra hne
        rw [ite_eq_right (fun h : 0 = v.1 => hne h.symm)] at h00
        exact one_ne_zero h00
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv1, hmv⟩
    calc Tψ.card = (Tψ.image eF.symm).card :=
          (Finset.card_image_of_injective Tψ eF.symm.injective).symm
      _ ≤ T0.card := Finset.card_le_card fun x hx => by
          rcases Finset.mem_image.1 hx with ⟨w, hw, rfl⟩; exact hmem w hw
  have hT0_card : T0.card = m ^ Fintype.card ι := by
    let g0 : (ι → Fin m) → Lab d ι := fun g => (0, fun i => ((p * (g i).val : ℕ) : ZMod d))
    have hg0_inj : Function.Injective g0 := fun g₁ g₂ h => by
      funext i
      exact natCast_mul_fin_injective_gen hpm hp0 (congrFun (congrArg Prod.snd h) i)
    have hT0_eq : T0 = Finset.univ.image g0 := by
      ext ⟨a, b⟩
      simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g0,
        Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hmab⟩
        have hb : ∀ i, ∃ j : Fin m, b i = ((p * j.val : ℕ) : ZMod d) := fun i =>
          (mul_eq_zero_iff_exists_fin_gen hpm hm0 (b i)).1 (by
            have := congrFun (congrArg Prod.snd hmab) i; simpa [nsmul_eq_mul] using this)
        exact ⟨fun i => (hb i).choose, rfl, funext fun i => (hb i).choose_spec.symm⟩
      · rintro ⟨g, rfl, rfl⟩
        refine ⟨rfl, Prod.ext (by simp) (by funext i; simpa [nsmul_eq_mul] using
          (mul_eq_zero_iff_exists_fin_gen hpm hm0 _).2 ⟨g i, rfl⟩)⟩
    rw [hT0_eq, Finset.card_image_of_injective _ hg0_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hTψ_ge : p * m ^ Fintype.card ι ≤ Tψ.card := by
    let f_emb : Fin p × (ι → Fin m) → Lab d ι := fun ⟨r, g⟩ =>
      (Pi.single i₀ (((p * (g i₀).val : ℕ) : ZMod d)),
        fun j => if j = i₀ then (((m * r.val : ℕ) : ZMod d)) else ((p * (g j).val : ℕ) : ZMod d))
    have hf_inj : Function.Injective f_emb := fun ⟨r₁, g₁⟩ ⟨r₂, g₂⟩ h => by
      have h1 := congrFun (congrArg Prod.fst h) i₀
      have h2 : ∀ j, (f_emb (r₁, g₁)).2 j = (f_emb (r₂, g₂)).2 j :=
        fun j => congrFun (congrArg Prod.snd h) j
      have hg_i0 : g₁ i₀ = g₂ i₀ :=
        natCast_mul_fin_injective_gen hpm hp0 (by simpa [f_emb] using h1)
      have hr_eq : r₁ = r₂ := by
        have hi0 := h2 i₀; simp only [f_emb, ↓reduceIte] at hi0
        exact natCast_mul_fin_injective_gen hmp hm0 hi0
      have hg_eq : g₁ = g₂ := by
        funext j; by_cases hj : j = i₀
        · subst hj; exact hg_i0
        · have hj2 := h2 j; simp only [f_emb, hj, ↓reduceIte] at hj2
          exact natCast_mul_fin_injective_gen hpm hp0 hj2
      exact Prod.ext hr_eq hg_eq
    have hf_mem : ∀ x : Fin p × (ι → Fin m), f_emb x ∈ Tψ := fun ⟨r, g⟩ => by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · have heig : weyl (f_emb (r, g)) *ᵥ ψ₀ = ψ₀ := by
          ext s
          rw [mulVec, dotProduct, Finset.sum_eq_single (s - (f_emb (r, g)).1)]
          · simp only [weyl_apply, sub_add_cancel, ↓reduceIte, ψ₀]
            have hrest : (∀ j, j ≠ i₀ → (s - (f_emb (r, g)).1) j = 0) ↔
                (∀ j, j ≠ i₀ → s j = 0) :=
              forall₂_congr fun j hj => by simp [f_emb, hj]
            by_cases hs : ∀ j, j ≠ i₀ → s j = 0
            · rw [ite_eq_left (hrest.2 hs), ite_eq_left hs]
              simp only [psiSubgroup, k_apply, Pi.sub_apply, f_emb, Pi.single_eq_same]
              have hma : ((d / p : ℕ) : ZMod d) * ((p * (g i₀).val : ℕ) : ZMod d) = 0 :=
                (mul_eq_zero_iff_exists_fin_gen hpm hm0 _).2 ⟨g i₀, rfl⟩
              have hiff : (((d / p : ℕ) : ZMod d) * (s i₀ - ((p * (g i₀).val : ℕ) : ZMod d)) = 0) ↔
                  (((d / p : ℕ) : ZMod d) * s i₀ = 0) := by rw [mul_sub, hma, sub_zero]
              by_cases hsi0 : ((d / p : ℕ) : ZMod d) * s i₀ = 0
              · simp only [hiff.2 hsi0, hsi0, ↓reduceIte]
                obtain ⟨j₀, hj₀⟩ := (mul_eq_zero_iff_exists_fin_gen hpm hm0 _).1 (hiff.2 hsi0)
                have hdot : (f_emb (r, g)).2 ⬝ᵥ (s - (f_emb (r, g)).1) = 0 := by
                  rw [dotProduct, Finset.sum_eq_single i₀]
                  · simp only [f_emb, ↓reduceIte, Pi.sub_apply, Pi.single_eq_same, hj₀]
                    rw [← Nat.cast_mul, show m * r.val * (p * j₀.val) = (p * m) * (r.val * j₀.val)
                      by ring, hpm, Nat.cast_mul, ZMod.natCast_self, zero_mul]
                  · intro j _ hj; rw [(hrest.2 hs) j hj, mul_zero]
                  · simp
                rw [hdot, chi_zero, one_mul]
              · simp only [mt hiff.1 hsi0, hsi0, ↓reduceIte, mul_zero]
            · rw [ite_eq_right (mt hrest.1 hs), ite_eq_right hs, mul_zero]
          · intro t _ ht
            have hne : s ≠ t + (f_emb (r, g)).1 := fun h => ht (by rw [h]; abel)
            simp [weyl_apply, hne]
          · simp
        rw [← pureProj_mulVec_rect, heig]
      · refine Prod.ext ?_ ?_
        · funext j
          have h1 : (m • f_emb (r, g)).1 j = ((m : ℕ) : ZMod d) * (f_emb (r, g)).1 j := by
            rw [← nsmul_eq_mul]; rfl
          rw [h1, Prod.fst_zero, Pi.zero_apply]
          by_cases hj : j = i₀
          · subst hj
            simp only [f_emb, Pi.single_eq_same]
            exact (mul_eq_zero_iff_exists_fin_gen hpm hm0 _).2 ⟨g j, rfl⟩
          · simp [f_emb, hj]
        · funext j
          have h2 : (m • f_emb (r, g)).2 j = ((m : ℕ) : ZMod d) * (f_emb (r, g)).2 j := by
            rw [← nsmul_eq_mul]; rfl
          rw [h2, Prod.snd_zero, Pi.zero_apply]
          by_cases hj : j = i₀
          · subst hj
            simp only [f_emb, ↓reduceIte]
            obtain ⟨k, hk⟩ := hp_dvd_m
            rw [← Nat.cast_mul, show m * (m * r.val) = (p * (d / p)) * (k * r.val) by
              calc m * (m * r.val) = (p * k) * (m * r.val) := by rw [← hk]
                _ = (p * (d / p)) * (k * r.val) := by dsimp only [m]; ring, hpm, Nat.cast_mul,
              ZMod.natCast_self, zero_mul]
          · simp only [f_emb, hj, ↓reduceIte]
            exact (mul_eq_zero_iff_exists_fin_gen hpm hm0 _).2 ⟨g j, rfl⟩
    calc p * m ^ Fintype.card ι = Fintype.card (Fin p × (ι → Fin m)) := by
          simp [Fintype.card_prod]
      _ = (Finset.univ.image f_emb).card :=
          (Finset.card_image_of_injective Finset.univ hf_inj).symm
      _ ≤ Tψ.card := Finset.card_le_card fun w hw => by
          rcases Finset.mem_image.1 hw with ⟨x, _, rfl⟩; exact hf_mem x
  have hcontra : p * m ^ Fintype.card ι ≤ m ^ Fintype.card ι :=
    hTψ_ge.trans (hcard_le.trans hT0_card.le)
  have hpow_pos : 0 < m ^ Fintype.card ι := pow_pos hm0 _
  nlinarith

/-- **Sharp counterexample for every non-squarefree odd `d` and every nonempty register `ι`**:
there exists a unit vector `ψ` with `pureProj ψ ∈ boundSet d ι` and `0 ≤ wigner (pureProj ψ) u`
everywhere, yet `pureProj ψ ∉ pureStab d ι`. -/
theorem exists_wigner_nonneg_mem_boundSet_not_pureStab_of_not_squarefree
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hodd : Odd d) (hnsq : ¬ Squarefree d) :
    ∃ ψ : (ι → ZMod d) → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ pureProj ψ ∈ boundSet d ι ∧
      (∀ u : Lab d ι, 0 ≤ wigner (pureProj ψ) u) ∧ pureProj ψ ∉ pureStab d ι := by
  classical
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  push Not at hnsq
  obtain ⟨p, hp, hpp⟩ := hnsq
  have hp0 : 0 < p := hp.pos
  have hp_dvd : p ∣ d := dvd_trans (dvd_mul_left p p) hpp
  have hpm : p * (d / p) = d := Nat.mul_div_cancel' hp_dvd
  have hp_dvd_m : p ∣ d / p := by
    obtain ⟨q, hq⟩ := hpp
    refine ⟨q, ?_⟩
    have : p * (p * q) = p * (d / p) := by rw [← mul_assoc, ← hq, hpm]
    exact (Nat.eq_of_mul_eq_mul_left hp0 this).symm
  let i₀ : ι := Classical.arbitrary ι
  let κ := {j : ι // j ≠ i₀}
  let e : ι ≃ κ ⊕ Unit := splitEquiv i₀
  let ψ₀ : (ι → ZMod d) → ℂ := fun s =>
    if ∀ j : ι, j ≠ i₀ → s j = 0 then psiSubgroup d p (k (s i₀)) else 0
  have hψ₀_unit : star ψ₀ ⬝ᵥ ψ₀ = 1 := by
    rw [dotProduct]
    have h1 := unit_psiSubgroup hpm hp0
    rw [dotProduct] at h1
    rw [← h1]
    have hsupp : ∀ s : ι → ZMod d,
        star ψ₀ s * ψ₀ s =
          if s = Pi.single i₀ (s i₀) then
            star (psiSubgroup d p (k (s i₀))) * psiSubgroup d p (k (s i₀))
          else 0 := fun s => by
      have hiff : (∀ j : ι, j ≠ i₀ → s j = 0) ↔ s = Pi.single i₀ (s i₀) := by
        constructor
        · intro h; funext j; by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj, h j hj]
        · intro h j hj; rw [h]; simp [hj]
      simp only [Pi.star_apply, ψ₀]
      by_cases h : ∀ j : ι, j ≠ i₀ → s j = 0
      · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h), star_zero, zero_mul]
    simp_rw [hsupp]
    rw [← Finset.sum_filter]
    have himg : (Finset.univ.filter fun s : ι → ZMod d => s = Pi.single i₀ (s i₀)) =
        Finset.univ.image (fun a : Unit → ZMod d => Pi.single i₀ (a ())) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hs => ⟨k (s i₀), by simpa using hs.symm⟩, fun ⟨a, ha⟩ => by rw [← ha]; simp⟩
    have hinj : Function.Injective (fun a : Unit → ZMod d =>
        Pi.single (M := fun _ => ZMod d) i₀ (a ())) :=
      fun a b h => by ext ⟨⟩; have := congrFun h i₀; simpa using this
    rw [himg, Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hk : k ((Pi.single (M := fun _ => ZMod d) i₀ (a ())) i₀) = a := by ext ⟨⟩; simp
    simp only [Pi.star_apply, hk]
  have hψ₀_bound : pureProj ψ₀ ∈ boundSet d ι := by
    have hproj_eq : pureProj ψ₀ =
        relabelMat d e.symm * tensorOp (zeroState d κ) (pureProj (psiSubgroup d p)) *
          (relabelMat d e.symm)ᴴ := by
      ext s t
      rw [relabelMat_mul_mul_conjTranspose_apply, tensorOp_apply, zeroState, Matrix.single_apply]
      simp only [pureProj, vecMulVec_apply, Pi.star_apply, ψ₀]
      have hiff : ∀ x : ι → ZMod d,
          (0 = (x ∘ e.symm) ∘ Sum.inl) ↔ (∀ j : ι, j ≠ i₀ → x j = 0) := fun x => by
        constructor
        · intro h j hj; have := congrFun h ⟨j, hj⟩; simpa [e, splitEquiv] using this.symm
        · intro h; funext ⟨j, hj⟩; simpa [e, splitEquiv] using (h j hj).symm
      have hi : ∀ x : ι → ZMod d, (x ∘ e.symm) ∘ Sum.inr = k (x i₀) := fun x => by
        ext ⟨⟩; simp [e, splitEquiv]
      rw [hi s, hi t]
      by_cases hs : ∀ j : ι, j ≠ i₀ → s j = 0
      · by_cases ht : ∀ j : ι, j ≠ i₀ → t j = 0
        · rw [ite_eq_left hs, ite_eq_left ht, ite_eq_left ⟨(hiff s).2 hs, (hiff t).2 ht⟩, one_mul]
        · rw [ite_eq_left hs, ite_eq_right ht,
            ite_eq_right (fun h : _ ∧ _ => ht ((hiff t).1 h.2)), star_zero, mul_zero, zero_mul]
      · rw [ite_eq_right hs, zero_mul,
          ite_eq_right (fun h : _ ∧ _ => hs ((hiff s).1 h.1)), zero_mul]
    have hzeroB : zeroState d κ ∈ boundSet d κ :=
      stabSet_subset_boundSet (subset_convexHull ℝ (pureStab d κ) ⟨1, IsClifford.one, by simp⟩)
    rw [hproj_eq]
    exact relabel_mem_boundSet e.symm
      (tensorOp_mem_boundSet hzeroB (pureProj_psiSubgroup_mem_boundSet hpm hp0))
  exact ⟨ψ₀, hψ₀_unit, hψ₀_bound, wigner_nonneg_of_pureProj_mem_boundSet hodd hψ₀_unit hψ₀_bound,
    psiSubgroupAll_not_mem_pureStab i₀ hp.one_lt hpm hp_dvd_m⟩

end NonSquarefreeCounterexample

/-! ### Part 3: Coprime CRT tensor decomposition & squarefree discrete Hudson theorem -/

section SquarefreeHudsonCRT

universe u

variable {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] {κ : Type u} [Fintype κ] [DecidableEq κ]

/-- CRT character factorization for `BoundMagicQudit.chi` directly from
`QuditPauli.phaseChar_mul_eq_crt`. -/
private theorem chi_mul_eq_crt (h : Nat.Coprime d₁ d₂) (a : ZMod (d₁ * d₂)) :
    chi a =
      chi ((((ZMod.unitOfCoprime d₂ h.symm)⁻¹ : (ZMod d₁)ˣ) : ZMod d₁) *
          (ZMod.chineseRemainder h a).1) *
      chi ((((ZMod.unitOfCoprime d₁ h)⁻¹ : (ZMod d₂)ˣ) : ZMod d₂) *
          (ZMod.chineseRemainder h a).2) :=
  QuditPauli.phaseChar_mul_eq_crt h a

/-- CRT bijection on configuration spaces:
`(κ → ZMod (d₁ * d₂)) ≃ (κ → ZMod d₁) × (κ → ZMod d₂)`. -/
private def crtConfigEquiv (h : Nat.Coprime d₁ d₂) :
    (κ → ZMod (d₁ * d₂)) ≃ (κ → ZMod d₁) × (κ → ZMod d₂) where
  toFun s := (fun i => (ZMod.chineseRemainder h (s i)).1,
    fun i => (ZMod.chineseRemainder h (s i)).2)
  invFun p i := (ZMod.chineseRemainder h).symm (p.1 i, p.2 i)
  left_inv s := by funext i; exact (ZMod.chineseRemainder h).symm_apply_apply (s i)
  right_inv p := Prod.ext
    (by funext i
        exact congrArg Prod.fst ((ZMod.chineseRemainder h).apply_symm_apply (p.1 i, p.2 i)))
    (by funext i
        exact congrArg Prod.snd ((ZMod.chineseRemainder h).apply_symm_apply (p.1 i, p.2 i)))

/-- Twisted CRT bijection on Weyl labels matching the Kronecker factorization of `weyl`. -/
private def crtLabEquiv (h : Nat.Coprime d₁ d₂) :
    Lab (d₁ * d₂) κ ≃ Lab d₁ κ × Lab d₂ κ where
  toFun v :=
    ((fun i => (ZMod.chineseRemainder h (v.1 i)).1,
      fun i => (((ZMod.unitOfCoprime d₂ h.symm)⁻¹ : (ZMod d₁)ˣ) : ZMod d₁) *
        (ZMod.chineseRemainder h (v.2 i)).1),
     (fun i => (ZMod.chineseRemainder h (v.1 i)).2,
      fun i => (((ZMod.unitOfCoprime d₁ h)⁻¹ : (ZMod d₂)ˣ) : ZMod d₂) *
        (ZMod.chineseRemainder h (v.2 i)).2))
  invFun p :=
    (fun i => (ZMod.chineseRemainder h).symm (p.1.1 i, p.2.1 i),
     fun i => (ZMod.chineseRemainder h).symm
       (((ZMod.unitOfCoprime d₂ h.symm : (ZMod d₁)ˣ) : ZMod d₁) * p.1.2 i,
        ((ZMod.unitOfCoprime d₁ h : (ZMod d₂)ˣ) : ZMod d₂) * p.2.2 i))
  left_inv v := by
    refine Prod.ext (by funext i; exact (ZMod.chineseRemainder h).symm_apply_apply (v.1 i)) ?_
    funext i
    simp only [← mul_assoc, Units.mul_inv, one_mul]
    exact (ZMod.chineseRemainder h).symm_apply_apply (v.2 i)
  right_inv p := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · funext i
      exact congrArg Prod.fst ((ZMod.chineseRemainder h).apply_symm_apply (p.1.1 i, p.2.1 i))
    · funext i
      dsimp only
      rw [congrArg Prod.fst ((ZMod.chineseRemainder h).apply_symm_apply _),
        ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · funext i
      exact congrArg Prod.snd ((ZMod.chineseRemainder h).apply_symm_apply (p.1.1 i, p.2.1 i))
    · funext i
      dsimp only
      rw [congrArg Prod.snd ((ZMod.chineseRemainder h).apply_symm_apply _),
        ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- Tensor product of `Op d₁ κ` and `Op d₂ κ` transported to `Op (d₁ * d₂) κ` via CRT. -/
private def crtTensorOp (h : Nat.Coprime d₁ d₂) (A : Op d₁ κ) (B : Op d₂ κ) :
    Op (d₁ * d₂) κ :=
  Matrix.of fun t s => A (crtConfigEquiv h t).1 (crtConfigEquiv h s).1 *
    B (crtConfigEquiv h t).2 (crtConfigEquiv h s).2

private theorem crtTensorOp_mul (h : Nat.Coprime d₁ d₂) (A₁ A₂ : Op d₁ κ) (B₁ B₂ : Op d₂ κ) :
    crtTensorOp h A₁ B₁ * crtTensorOp h A₂ B₂ = crtTensorOp h (A₁ * A₂) (B₁ * B₂) := by
  ext t s
  simp only [Matrix.mul_apply, crtTensorOp, Matrix.of_apply]
  rw [Fintype.sum_equiv (crtConfigEquiv h) _
    (fun pq : (κ → ZMod d₁) × (κ → ZMod d₂) =>
      (A₁ (crtConfigEquiv h t).1 pq.1 * B₁ (crtConfigEquiv h t).2 pq.2) *
      (A₂ pq.1 (crtConfigEquiv h s).1 * B₂ pq.2 (crtConfigEquiv h s).2)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [NeZero d₁] [NeZero d₂] [Fintype κ] [DecidableEq κ] in
private theorem crtTensorOp_conjTranspose (h : Nat.Coprime d₁ d₂) (A : Op d₁ κ) (B : Op d₂ κ) :
    (crtTensorOp h A B)ᴴ = crtTensorOp h Aᴴ Bᴴ := by
  ext t s
  simp [crtTensorOp, conjTranspose_apply, star_mul']

omit [NeZero d₁] [NeZero d₂] [DecidableEq κ] in
private theorem crtTensorOp_one (h : Nat.Coprime d₁ d₂) :
    crtTensorOp h (1 : Op d₁ κ) (1 : Op d₂ κ) = 1 := by
  classical
  ext t s
  simp only [crtTensorOp, Matrix.of_apply, Matrix.one_apply]
  have hiff : t = s ↔ (crtConfigEquiv h t).1 = (crtConfigEquiv h s).1 ∧
      (crtConfigEquiv h t).2 = (crtConfigEquiv h s).2 := by
    rw [← Prod.ext_iff, (crtConfigEquiv h).injective.eq_iff]
  by_cases h1 : (crtConfigEquiv h t).1 = (crtConfigEquiv h s).1 <;>
    by_cases h2 : (crtConfigEquiv h t).2 = (crtConfigEquiv h s).2 <;>
    simp [hiff, h1, h2]

omit [NeZero d₁] [NeZero d₂] [DecidableEq κ] in
private theorem crtTensorOp_zeroState (h : Nat.Coprime d₁ d₂) :
    crtTensorOp h (zeroState d₁ κ) (zeroState d₂ κ) = zeroState (d₁ * d₂) κ := by
  classical
  ext t s
  simp only [crtTensorOp, Matrix.of_apply, zeroState, Matrix.single_apply]
  have h0 : ∀ x : κ → ZMod (d₁ * d₂),
      (0 = x) ↔ (0 = (crtConfigEquiv h x).1 ∧ 0 = (crtConfigEquiv h x).2) := fun x => by
    have hz : crtConfigEquiv h (0 : κ → ZMod (d₁ * d₂)) = (0, 0) :=
      Prod.ext (by ext i; simp [crtConfigEquiv]) (by ext i; simp [crtConfigEquiv])
    rw [← (crtConfigEquiv h).injective.eq_iff, hz, Prod.ext_iff]
  simp only [h0 t, h0 s]
  split_ifs <;> first | (exfalso; tauto) | norm_num

omit [DecidableEq κ] in
private theorem crtTensorOp_weyl (h : Nat.Coprime d₁ d₂) (v : Lab (d₁ * d₂) κ) :
    weyl v = crtTensorOp h (weyl (crtLabEquiv h v).1) (weyl (crtLabEquiv h v).2) := by
  ext t s
  simp only [weyl_apply, crtTensorOp, Matrix.of_apply]
  have hiff : (t = s + v.1) ↔
      ((crtConfigEquiv h t).1 = (crtConfigEquiv h s).1 + (crtLabEquiv h v).1.1 ∧
       (crtConfigEquiv h t).2 = (crtConfigEquiv h s).2 + (crtLabEquiv h v).2.1) := by
    rw [← (crtConfigEquiv h).injective.eq_iff, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by funext i; simpa [crtConfigEquiv, crtLabEquiv] using congrFun h1 i,
        by funext i; simpa [crtConfigEquiv, crtLabEquiv] using congrFun h2 i⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by funext i; simpa [crtConfigEquiv, crtLabEquiv] using congrFun h1 i,
        by funext i; simpa [crtConfigEquiv, crtLabEquiv] using congrFun h2 i⟩
  have hchi : chi (v.2 ⬝ᵥ s) =
      chi ((crtLabEquiv h v).1.2 ⬝ᵥ (crtConfigEquiv h s).1) *
      chi ((crtLabEquiv h v).2.2 ⬝ᵥ (crtConfigEquiv h s).2) := by
    rw [chi_mul_eq_crt h (v.2 ⬝ᵥ s)]
    congr 2
    · simp only [dotProduct, map_sum, map_mul, Prod.fst_sum, Finset.mul_sum, crtLabEquiv,
        crtConfigEquiv, Equiv.coe_fn_mk]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
    · simp only [dotProduct, map_sum, map_mul, Prod.snd_sum, Finset.mul_sum, crtLabEquiv,
        crtConfigEquiv, Equiv.coe_fn_mk]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
  by_cases h1 : (crtConfigEquiv h t).1 = (crtConfigEquiv h s).1 + (crtLabEquiv h v).1.1 <;>
    by_cases h2 : (crtConfigEquiv h t).2 = (crtConfigEquiv h s).2 + (crtLabEquiv h v).2.1 <;>
    simp [hiff, h1, h2, hchi]

omit [NeZero d₁] [NeZero d₂] [DecidableEq κ] in
private theorem crtTensorOp_parity (h : Nat.Coprime d₁ d₂) :
    (parity : Op (d₁ * d₂) κ) = crtTensorOp h (parity : Op d₁ κ) (parity : Op d₂ κ) := by
  ext t s
  simp only [parity, crtTensorOp, Matrix.of_apply]
  have hiff : (t = -s) ↔
      ((crtConfigEquiv h t).1 = -(crtConfigEquiv h s).1 ∧
       (crtConfigEquiv h t).2 = -(crtConfigEquiv h s).2) := by
    rw [← (crtConfigEquiv h).injective.eq_iff, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by funext i; simpa [crtConfigEquiv] using congrFun h1 i,
        by funext i; simpa [crtConfigEquiv] using congrFun h2 i⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by funext i; simpa [crtConfigEquiv] using congrFun h1 i,
        by funext i; simpa [crtConfigEquiv] using congrFun h2 i⟩
  by_cases h1 : (crtConfigEquiv h t).1 = -(crtConfigEquiv h s).1 <;>
    by_cases h2 : (crtConfigEquiv h t).2 = -(crtConfigEquiv h s).2 <;>
    simp [hiff, h1, h2]

private theorem isClifford_crtTensorOp (h : Nat.Coprime d₁ d₂) {U₁ : Op d₁ κ} {U₂ : Op d₂ κ}
    (hU₁ : IsClifford U₁) (hU₂ : IsClifford U₂) :
    IsClifford (crtTensorOp h U₁ U₂) where
  conjTranspose_mul_self := by
    rw [crtTensorOp_conjTranspose, crtTensorOp_mul, hU₁.conjTranspose_mul_self,
      hU₂.conjTranspose_mul_self, crtTensorOp_one]
  mul_conjTranspose_self := by
    rw [crtTensorOp_conjTranspose, crtTensorOp_mul, hU₁.mul_conjTranspose_self,
      hU₂.mul_conjTranspose_self, crtTensorOp_one]
  conj_weyl v := by
    obtain ⟨w₁, c₁, hc₁, h₁⟩ := hU₁.conj_weyl (crtLabEquiv h v).1
    obtain ⟨w₂, c₂, hc₂, h₂⟩ := hU₂.conj_weyl (crtLabEquiv h v).2
    refine ⟨(crtLabEquiv h).symm (w₁, w₂), c₁ * c₂, ?_, ?_⟩
    · calc star (c₁ * c₂) * (c₁ * c₂) = (star c₁ * c₁) * (star c₂ * c₂) := by
            rw [star_mul']; ring
        _ = 1 := by rw [hc₁, hc₂, mul_one]
    · rw [crtTensorOp_weyl h v, crtTensorOp_conjTranspose, crtTensorOp_mul, crtTensorOp_mul,
        h₁, h₂, crtTensorOp_weyl h ((crtLabEquiv h).symm (w₁, w₂)), Equiv.apply_symm_apply]
      ext t s
      simp only [crtTensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      ring

private theorem crtTensorOp_mem_pureStab (h : Nat.Coprime d₁ d₂) {ρ₁ : Op d₁ κ} {ρ₂ : Op d₂ κ}
    (h₁ : ρ₁ ∈ pureStab d₁ κ) (h₂ : ρ₂ ∈ pureStab d₂ κ) :
    crtTensorOp h ρ₁ ρ₂ ∈ pureStab (d₁ * d₂) κ := by
  obtain ⟨U₁, hU₁, rfl⟩ := h₁
  obtain ⟨U₂, hU₂, rfl⟩ := h₂
  refine ⟨crtTensorOp h U₁ U₂, isClifford_crtTensorOp h hU₁ hU₂, ?_⟩
  rw [crtTensorOp_conjTranspose, ← crtTensorOp_zeroState h, crtTensorOp_mul, crtTensorOp_mul]

private theorem wigner_crtTensorOp (h : Nat.Coprime d₁ d₂) (A : Op d₁ κ) (B : Op d₂ κ)
    (u : Lab (d₁ * d₂) κ) :
    wigner (crtTensorOp h A B) u = wigner A (crtLabEquiv h u).1 * wigner B (crtLabEquiv h u).2 := by
  have hph : phasePoint u =
      crtTensorOp h (phasePoint (crtLabEquiv h u).1) (phasePoint (crtLabEquiv h u).2) := by
    rw [phasePoint, phasePoint, phasePoint, crtTensorOp_weyl h u, crtTensorOp_parity h,
      crtTensorOp_conjTranspose, crtTensorOp_mul, crtTensorOp_mul]
  have htr : ∀ (X : Op d₁ κ) (Y : Op d₂ κ), (crtTensorOp h X Y).trace = X.trace * Y.trace :=
    fun X Y => by
      simp only [Matrix.trace, diag_apply, crtTensorOp, Matrix.of_apply]
      rw [Fintype.sum_equiv (crtConfigEquiv h) _
        (fun pq : (κ → ZMod d₁) × (κ → ZMod d₂) => X pq.1 pq.1 * Y pq.2 pq.2) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [wigner, wigner, wigner, hph, crtTensorOp_mul, htr, Nat.cast_mul, mul_pow, div_mul_div_comm]

/-- The sum of the discrete Wigner function over all phase-space points equals `Tr ρ` (odd `d`). -/
private theorem sum_wigner_eq_trace {d : ℕ} [NeZero d] (hodd : Odd d) (ρ : Op d κ) :
    ∑ u : Lab d κ, wigner ρ u = ρ.trace := by
  have hd : ((d : ℂ) ^ Fintype.card κ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  rw [Fintype.sum_prod_type]
  have hinner : ∀ q : κ → ZMod d,
      ∑ p : κ → ZMod d, wigner ρ (q, p) = ρ q q := fun q => by
    simp only [wigner, ← Finset.sum_div, ← Matrix.trace_sum, ← Matrix.sum_mul]
    rw [sum_phasePoint_snd hodd q, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      mul_div_cancel_left₀ _ hd]
    rw [Matrix.trace, Finset.sum_eq_single q]
    · simp only [diag_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single q]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
      · simp
    · intro s _ hs
      simp only [diag_apply, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun t _ => by simp [Ne.symm hs]
    · simp
  simp_rw [hinner]
  rfl

/-- Unnormalized CRT product factorization of a Wigner-positive pure state in coprime odd
dimensions `d₁ * d₂`. -/
private theorem exists_unnorm_crt_factor_of_wigner_nonneg (h : Nat.Coprime d₁ d₂)
    (hodd₁ : Odd d₁) (hodd₂ : Odd d₂) {ψ : (κ → ZMod (d₁ * d₂)) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hW : ∀ u : Lab (d₁ * d₂) κ, 0 ≤ wigner (pureProj ψ) u) :
    ∃ (c : ℂ) (f₁ : (κ → ZMod d₁) → ℂ) (f₂ : (κ → ZMod d₂) → ℂ),
      0 < (star f₁ ⬝ᵥ f₁).re ∧ 0 < (star f₂ ⬝ᵥ f₂).re ∧
      ∀ t : κ → ZMod (d₁ * d₂),
        ψ t = c * f₁ (crtConfigEquiv h t).1 * f₂ (crtConfigEquiv h t).2 := by
  classical
  have hodd : Odd (d₁ * d₂) := hodd₁.mul hodd₂
  obtain ⟨s₀, q, hs₀, hH_add, _, _, hcoc⟩ :=
    exists_support_cocycle_of_wigner_nonneg hodd hψ hW
  let E := crtConfigEquiv (κ := κ) h
  let s₁ := (E s₀).1
  let s₂ := (E s₀).2
  let H : Set (κ → ZMod (d₁ * d₂)) := {a | ψ (s₀ + a) ≠ 0}
  have hH0 : (0 : κ → ZMod (d₁ * d₂)) ∈ H := by simpa [H] using hs₀
  have hH_nsmul : ∀ (n : ℕ) (a : κ → ZMod (d₁ * d₂)), a ∈ H → n • a ∈ H := by
    intro n a ha; induction n with
    | zero => simpa using hH0
    | succ n ih => rw [succ_nsmul]; exact hH_add _ ih _ ha
  let k₁ : ℕ := (((ZMod.unitOfCoprime d₂ h.symm)⁻¹ : (ZMod d₁)ˣ) : ZMod d₁).val
  let k₂ : ℕ := (((ZMod.unitOfCoprime d₁ h)⁻¹ : (ZMod d₂)ˣ) : ZMod d₂).val
  have hk₁_mod : ((k₁ * d₂ : ℕ) : ZMod d₁) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact Units.inv_mul (ZMod.unitOfCoprime d₂ h.symm)
  have hk₂_mod : ((k₂ * d₁ : ℕ) : ZMod d₂) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact Units.inv_mul (ZMod.unitOfCoprime d₁ h)
  have hE_add : ∀ a b, E (a + b) = ((E a).1 + (E b).1, (E a).2 + (E b).2) := fun a b =>
    Prod.ext (by funext i; simp [E, crtConfigEquiv]) (by funext i; simp [E, crtConfigEquiv])
  have hE_nsmul : ∀ (n : ℕ) (a : κ → ZMod (d₁ * d₂)),
      E (n • a) = (n • (E a).1, n • (E a).2) := fun n a =>
    Prod.ext (by funext i; simp [E, crtConfigEquiv]) (by funext i; simp [E, crtConfigEquiv])
  have hproj1 : ∀ a ∈ H, E.symm ((E a).1, 0) ∈ H := fun a ha => by
    have heq : E.symm ((E a).1, 0) = (k₁ * d₂) • a := by
      apply E.injective
      rw [E.apply_symm_apply, hE_nsmul]
      exact Prod.ext (by funext i; simp [nsmul_eq_mul, hk₁_mod])
        (by funext i; simp [nsmul_eq_mul, Nat.cast_mul])
    rw [heq]; exact hH_nsmul (k₁ * d₂) a ha
  have hproj2 : ∀ a ∈ H, E.symm (0, (E a).2) ∈ H := fun a ha => by
    have heq : E.symm (0, (E a).2) = (k₂ * d₁) • a := by
      apply E.injective
      rw [E.apply_symm_apply, hE_nsmul]
      exact Prod.ext (by funext i; simp [nsmul_eq_mul, Nat.cast_mul])
        (by funext i; simp [nsmul_eq_mul, hk₂_mod])
    rw [heq]; exact hH_nsmul (k₂ * d₁) a ha
  have hH_split : ∀ a : κ → ZMod (d₁ * d₂),
      a ∈ H ↔ E.symm ((E a).1, 0) ∈ H ∧ E.symm (0, (E a).2) ∈ H := fun a => by
    constructor
    · intro ha; exact ⟨hproj1 a ha, hproj2 a ha⟩
    · rintro ⟨h1, h2⟩
      have hsum : E.symm ((E a).1, 0) + E.symm (0, (E a).2) = a := by
        apply E.injective; rw [hE_add, E.apply_symm_apply, E.apply_symm_apply]; simp
      rw [← hsum]; exact hH_add _ h1 _ h2
  let φ : (κ → ZMod (d₁ * d₂)) → ℂ := fun a => ψ (s₀ + a) / ψ s₀
  have hchi_pow : ∀ (n : ℕ) (z : ZMod (d₁ * d₂)), (chi z) ^ n = chi ((n : ZMod (d₁ * d₂)) * z) := by
    intro n z; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, ← chi_add, Nat.cast_succ, add_mul, one_mul]
  have hφ_split : ∀ a₁ a₂, E.symm (a₁, 0) ∈ H → E.symm (0, a₂) ∈ H →
      φ (E.symm (a₁, a₂)) = φ (E.symm (a₁, 0)) * φ (E.symm (0, a₂)) := fun a₁ a₂ h1 h2 => by
    set x := E.symm (a₁, 0)
    set z := E.symm (0, a₂)
    have hxz : E.symm (a₁, a₂) = x + z := by
      apply E.injective; rw [hE_add, E.apply_symm_apply, E.apply_symm_apply, E.apply_symm_apply]
      simp
    have h12 : φ (x + z) = φ x * φ z * chi (q x ⬝ᵥ z) := hcoc x h1 z h2
    have h21 : φ (x + z) = φ x * φ z * chi (q z ⬝ᵥ x) := by
      have := hcoc z h2 x h1; rwa [add_comm z x, mul_comm (φ z) (φ x)] at this
    have hφne : φ x * φ z ≠ 0 := mul_ne_zero (div_ne_zero h1 hs₀) (div_ne_zero h2 hs₀)
    have hchi_eq : chi (q x ⬝ᵥ z) = chi (q z ⬝ᵥ x) := mul_left_cancel₀ hφne (h12.symm.trans h21)
    set w : ℂ := chi (q x ⬝ᵥ z)
    have hw_d₂ : w ^ d₂ = 1 := by
      rw [hchi_pow]
      have hz0 : (d₂ : ZMod (d₁ * d₂)) • z = 0 := by
        apply E.injective
        have : (d₂ : ZMod (d₁ * d₂)) • z = d₂ • z := by ext i; simp [nsmul_eq_mul]
        rw [this, hE_nsmul, E.apply_symm_apply]
        exact Prod.ext (by ext i; simp [E, crtConfigEquiv])
          (by ext i; simp [E, crtConfigEquiv, nsmul_eq_mul])
      have hdot : (d₂ : ZMod (d₁ * d₂)) * (q x ⬝ᵥ z) = 0 := by
        calc (d₂ : ZMod (d₁ * d₂)) * (q x ⬝ᵥ z)
            = (d₂ : ZMod (d₁ * d₂)) • (q x ⬝ᵥ z) := rfl
          _ = q x ⬝ᵥ ((d₂ : ZMod (d₁ * d₂)) • z) := (dotProduct_smul _ _ _).symm
          _ = 0 := by rw [hz0, dotProduct_zero]
      rw [hdot, chi_zero]
    have hw_d₁ : w ^ d₁ = 1 := by
      rw [hchi_eq, hchi_pow]
      have hx0 : (d₁ : ZMod (d₁ * d₂)) • x = 0 := by
        apply E.injective
        have : (d₁ : ZMod (d₁ * d₂)) • x = d₁ • x := by ext i; simp [nsmul_eq_mul]
        rw [this, hE_nsmul, E.apply_symm_apply]
        exact Prod.ext (by ext i; simp [E, crtConfigEquiv, nsmul_eq_mul])
          (by ext i; simp [E, crtConfigEquiv])
      have hdot : (d₁ : ZMod (d₁ * d₂)) * (q z ⬝ᵥ x) = 0 := by
        calc (d₁ : ZMod (d₁ * d₂)) * (q z ⬝ᵥ x)
            = (d₁ : ZMod (d₁ * d₂)) • (q z ⬝ᵥ x) := rfl
          _ = q z ⬝ᵥ ((d₁ : ZMod (d₁ * d₂)) • x) := (dotProduct_smul _ _ _).symm
          _ = 0 := by rw [hx0, dotProduct_zero]
      rw [hdot, chi_zero]
    have hw1 : w = 1 := by
      by_cases hd₁1 : d₁ = 1
      · rw [hd₁1, pow_one] at hw_d₁; exact hw_d₁
      · have : Fact (1 < d₁) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨NeZero.ne d₁, hd₁1⟩⟩
        have hmod : (k₁ * d₂) % d₁ = 1 := by
          have := congrArg ZMod.val hk₁_mod
          rw [ZMod.val_natCast, ZMod.val_one] at this; exact this
        have hdiv : d₁ * ((k₁ * d₂) / d₁) + 1 = k₁ * d₂ := by
          rw [← hmod]; exact Nat.div_add_mod (k₁ * d₂) d₁
        calc w = 1 * w := (one_mul w).symm
          _ = (w ^ d₁) ^ ((k₁ * d₂) / d₁) * w := by rw [hw_d₁, one_pow]
          _ = w ^ (d₁ * ((k₁ * d₂) / d₁) + 1) := by rw [← pow_mul, pow_succ]
          _ = w ^ (k₁ * d₂) := by rw [hdiv]
          _ = (w ^ d₂) ^ k₁ := by rw [mul_comm, pow_mul]
          _ = 1 := by rw [hw_d₂, one_pow]
    rw [hxz, h12]
    change φ x * φ z * w = φ x * φ z
    rw [hw1, mul_one]
  let f₁ : (κ → ZMod d₁) → ℂ := fun t₁ =>
    if E.symm (t₁ - s₁, 0) ∈ H then φ (E.symm (t₁ - s₁, 0)) else 0
  let f₂ : (κ → ZMod d₂) → ℂ := fun t₂ =>
    if E.symm (0, t₂ - s₂) ∈ H then φ (E.symm (0, t₂ - s₂)) else 0
  have hf₁_pos : 0 < (star f₁ ⬝ᵥ f₁).re := by
    have hnn : ∀ t₁, 0 ≤ (star f₁ t₁ * f₁ t₁).re := fun t₁ => by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]; positivity
    have hs₁_val : (star f₁ s₁ * f₁ s₁).re = 1 := by
      have h0 : E.symm (s₁ - s₁, 0) = 0 := by
        apply E.injective; rw [E.apply_symm_apply, sub_self]
        exact Prod.ext (by ext i; simp [E, crtConfigEquiv]) (by ext i; simp [E, crtConfigEquiv])
      simp only [Pi.star_apply, f₁, h0, hH0, ↓reduceIte, φ, add_zero, div_self hs₀, star_one,
        mul_one, Complex.one_re]
    rw [dotProduct, Complex.re_sum]
    linarith [Finset.single_le_sum (fun t₁ _ => hnn t₁) (Finset.mem_univ s₁)]
  have hf₂_pos : 0 < (star f₂ ⬝ᵥ f₂).re := by
    have hnn : ∀ t₂, 0 ≤ (star f₂ t₂ * f₂ t₂).re := fun t₂ => by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]; positivity
    have hs₂_val : (star f₂ s₂ * f₂ s₂).re = 1 := by
      have h0 : E.symm (0, s₂ - s₂) = 0 := by
        apply E.injective; rw [E.apply_symm_apply, sub_self]
        exact Prod.ext (by ext i; simp [E, crtConfigEquiv]) (by ext i; simp [E, crtConfigEquiv])
      simp only [Pi.star_apply, f₂, h0, hH0, ↓reduceIte, φ, add_zero, div_self hs₀, star_one,
        mul_one, Complex.one_re]
    rw [dotProduct, Complex.re_sum]
    linarith [Finset.single_le_sum (fun t₂ _ => hnn t₂) (Finset.mem_univ s₂)]
  refine ⟨ψ s₀, f₁, f₂, hf₁_pos, hf₂_pos, fun t => ?_⟩
  change ψ t = ψ s₀ * f₁ (E t).1 * f₂ (E t).2
  let a := t - s₀
  have ht : t = s₀ + a := by simp [a]
  have ha1 : (E a).1 = (E t).1 - s₁ := by funext i; simp [a, E, s₁, crtConfigEquiv]
  have ha2 : (E a).2 = (E t).2 - s₂ := by funext i; simp [a, E, s₂, crtConfigEquiv]
  simp only [f₁, f₂, ← ha1, ← ha2]
  by_cases ha : a ∈ H
  · obtain ⟨h1, h2⟩ := (hH_split a).1 ha
    rw [ite_eq_left h1, ite_eq_left h2, mul_assoc, ← hφ_split _ _ h1 h2, E.symm_apply_apply]
    dsimp only [φ]
    rw [← ht, mul_div_cancel₀ _ hs₀]
  · have hψ0 : ψ t = 0 := by by_contra hne; exact ha (by change ψ (s₀ + a) ≠ 0; rwa [← ht])
    rw [hψ0]
    have hnot : ¬ (E.symm ((E a).1, 0) ∈ H ∧ E.symm (0, (E a).2) ∈ H) := mt (hH_split a).2 ha
    by_cases h1 : E.symm ((E a).1, 0) ∈ H
    · have h2 : E.symm (0, (E a).2) ∉ H := fun h2 => hnot ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

/-- **Coprime CRT tensor factorization of Wigner-positive pure states**: for coprime odd `d₁, d₂`,
every Wigner-positive pure state `|ψ⟩⟨ψ|` on `d₁ * d₂` splits as
`crtTensorOp h (pureProj ψ₁) (pureProj ψ₂)` with both factors Wigner-positive pure states. -/
private theorem exists_crt_factor_of_wigner_nonneg (h : Nat.Coprime d₁ d₂)
    (hodd₁ : Odd d₁) (hodd₂ : Odd d₂) {ψ : (κ → ZMod (d₁ * d₂)) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hW : ∀ u : Lab (d₁ * d₂) κ, 0 ≤ wigner (pureProj ψ) u) :
    ∃ (ψ₁ : (κ → ZMod d₁) → ℂ) (ψ₂ : (κ → ZMod d₂) → ℂ),
      star ψ₁ ⬝ᵥ ψ₁ = 1 ∧ star ψ₂ ⬝ᵥ ψ₂ = 1 ∧
      pureProj ψ = crtTensorOp h (pureProj ψ₁) (pureProj ψ₂) ∧
      (∀ u₁ : Lab d₁ κ, 0 ≤ wigner (pureProj ψ₁) u₁) ∧
      (∀ u₂ : Lab d₂ κ, 0 ≤ wigner (pureProj ψ₂) u₂) := by
  obtain ⟨c, f₁, f₂, hf₁_pos, hf₂_pos, hψ_prod⟩ :=
    exists_unnorm_crt_factor_of_wigner_nonneg h hodd₁ hodd₂ hψ hW
  let E := crtConfigEquiv (κ := κ) h
  have hf_real : ∀ {α : Type u} [Fintype α] (g : α → ℂ),
      star g ⬝ᵥ g = (((star g ⬝ᵥ g).re : ℝ) : ℂ) := fun g => by
    apply Complex.ext
    · rfl
    · simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.ofReal_im]
      exact Finset.sum_eq_zero fun x _ => by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  let n₁ : ℝ := Real.sqrt (star f₁ ⬝ᵥ f₁).re
  let n₂ : ℝ := Real.sqrt (star f₂ ⬝ᵥ f₂).re
  have hn₁ : 0 < n₁ := Real.sqrt_pos.2 hf₁_pos
  have hn₂ : 0 < n₂ := Real.sqrt_pos.2 hf₂_pos
  let ψ₁ : (κ → ZMod d₁) → ℂ := ((n₁⁻¹ : ℝ) : ℂ) • f₁
  let ψ₂ : (κ → ZMod d₂) → ℂ := ((n₂⁻¹ : ℝ) : ℂ) • f₂
  have hψ₁_unit : star ψ₁ ⬝ᵥ ψ₁ = 1 := by
    simp only [ψ₁, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal]
    rw [hf_real f₁, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hf₁_pos.le, inv_mul_cancel₀ hf₁_pos.ne', Complex.ofReal_one]
  have hψ₂_unit : star ψ₂ ⬝ᵥ ψ₂ = 1 := by
    simp only [ψ₂, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal]
    rw [hf_real f₂, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hf₂_pos.le, inv_mul_cancel₀ hf₂_pos.ne', Complex.ofReal_one]
  have hscale : (star c * c) * (((n₁ * n₂ : ℝ) : ℂ) * ((n₁ * n₂ : ℝ) : ℂ)) = 1 := by
    have hnorm_tot : star ψ ⬝ᵥ ψ =
        (star c * c) * (star f₁ ⬝ᵥ f₁) * (star f₂ ⬝ᵥ f₂) := by
      rw [dotProduct, Fintype.sum_equiv E (fun t => star ψ t * ψ t)
        (fun pq : (κ → ZMod d₁) × (κ → ZMod d₂) =>
          star (c * f₁ pq.1 * f₂ pq.2) * (c * f₁ pq.1 * f₂ pq.2))
        (fun t => by rw [Pi.star_apply, hψ_prod t])]
      rw [Fintype.sum_prod_type, dotProduct, dotProduct, mul_assoc, Finset.sum_mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Pi.star_apply, star_mul']; ring
    rw [hψ, hf_real f₁, hf_real f₂] at hnorm_tot
    have hsq1 : (n₁ : ℂ) * (n₁ : ℂ) = (((star f₁ ⬝ᵥ f₁).re : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hf₁_pos.le]
    have hsq2 : (n₂ : ℂ) * (n₂ : ℂ) = (((star f₂ ⬝ᵥ f₂).re : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hf₂_pos.le]
    calc (star c * c) * (((n₁ * n₂ : ℝ) : ℂ) * ((n₁ * n₂ : ℝ) : ℂ))
        = (star c * c) * ((n₁ : ℂ) * (n₁ : ℂ)) * ((n₂ : ℂ) * (n₂ : ℂ)) := by push_cast; ring
      _ = 1 := by rw [hsq1, hsq2]; exact hnorm_tot.symm
  have hproj_eq : pureProj ψ = crtTensorOp h (pureProj ψ₁) (pureProj ψ₂) := by
    have hinv_prod : ((((n₁⁻¹ : ℝ) : ℂ) * ((n₁⁻¹ : ℝ) : ℂ)) *
          (((n₂⁻¹ : ℝ) : ℂ) * ((n₂⁻¹ : ℝ) : ℂ))) = star c * c := by
      have hne : ((n₁ * n₂ : ℝ) : ℂ) * ((n₁ * n₂ : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos hn₁ hn₂).ne')
          (Complex.ofReal_ne_zero.2 (mul_pos hn₁ hn₂).ne')
      have := congrArg (· * (((n₁ * n₂ : ℝ) : ℂ) * ((n₁ * n₂ : ℝ) : ℂ))⁻¹) hscale
      rw [mul_assoc, mul_inv_cancel₀ hne, mul_one, one_mul] at this
      rw [this]
      push_cast; field_simp [Complex.ofReal_ne_zero.2 hn₁.ne', Complex.ofReal_ne_zero.2 hn₂.ne']
    ext t s
    simp only [pureProj, crtTensorOp, Matrix.of_apply, vecMulVec_apply, Pi.star_apply, ψ₁, ψ₂,
      Pi.smul_apply, smul_eq_mul, hψ_prod t, hψ_prod s, star_mul']
    have hcc : star ((n₁⁻¹ : ℝ) : ℂ) = ((n₁⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
    have hcc2 : star ((n₂⁻¹ : ℝ) : ℂ) = ((n₂⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [hcc, hcc2]
    calc c * f₁ (crtConfigEquiv h t).1 * f₂ (crtConfigEquiv h t).2 *
          (star c * star (f₁ (crtConfigEquiv h s).1) * star (f₂ (crtConfigEquiv h s).2))
        = (star c * c) * (f₁ (crtConfigEquiv h t).1 * star (f₁ (crtConfigEquiv h s).1) *
          (f₂ (crtConfigEquiv h t).2 * star (f₂ (crtConfigEquiv h s).2))) := by ring
      _ = ((((n₁⁻¹ : ℝ) : ℂ) * ((n₁⁻¹ : ℝ) : ℂ)) * (((n₂⁻¹ : ℝ) : ℂ) * ((n₂⁻¹ : ℝ) : ℂ))) *
          (f₁ (crtConfigEquiv h t).1 * star (f₁ (crtConfigEquiv h s).1) *
          (f₂ (crtConfigEquiv h t).2 * star (f₂ (crtConfigEquiv h s).2))) := by rw [← hinv_prod]
      _ = _ := by ring
  have htr1 : (pureProj ψ₁).trace = 1 := by
    rw [← hψ₁_unit]; simp [pureProj, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
  have htr2 : (pureProj ψ₂).trace = 1 := by
    rw [← hψ₂_unit]; simp [pureProj, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
  have hex_pos : ∀ {d : ℕ} [NeZero d] (ho : Odd d) (φ : (κ → ZMod d) → ℂ),
      (pureProj φ).trace = 1 → ∃ u : Lab d κ, 0 < (wigner (pureProj φ) u).re := fun ho φ htr => by
    have hsum := congrArg Complex.re (sum_wigner_eq_trace ho (pureProj φ))
    rw [Complex.re_sum, htr, Complex.one_re] at hsum
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos fun u (_ : u ∈ Finset.univ) => hall u]
  obtain ⟨u₂₀, hu₂₀⟩ := hex_pos hodd₂ ψ₂ htr2
  obtain ⟨u₁₀, hu₁₀⟩ := hex_pos hodd₁ ψ₁ htr1
  have hW₁ : ∀ u₁ : Lab d₁ κ, 0 ≤ wigner (pureProj ψ₁) u₁ := fun u₁ => by
    rw [wigner_pureProj_nonneg_iff]
    have hprod := (Complex.le_def.1 (hW ((crtLabEquiv h).symm (u₁, u₂₀)))).1
    rw [hproj_eq, wigner_crtTensorOp, Equiv.apply_symm_apply] at hprod
    rw [Complex.mul_re, wigner_im_eq_zero_of_isHermitian (isHermitian_pureProj ψ₁) u₁,
      wigner_im_eq_zero_of_isHermitian (isHermitian_pureProj ψ₂) u₂₀, mul_zero, sub_zero] at hprod
    exact nonneg_of_mul_nonneg_left hprod hu₂₀
  have hW₂ : ∀ u₂ : Lab d₂ κ, 0 ≤ wigner (pureProj ψ₂) u₂ := fun u₂ => by
    rw [wigner_pureProj_nonneg_iff]
    have hprod := (Complex.le_def.1 (hW ((crtLabEquiv h).symm (u₁₀, u₂)))).1
    rw [hproj_eq, wigner_crtTensorOp, Equiv.apply_symm_apply] at hprod
    rw [Complex.mul_re, wigner_im_eq_zero_of_isHermitian (isHermitian_pureProj ψ₁) u₁₀,
      wigner_im_eq_zero_of_isHermitian (isHermitian_pureProj ψ₂) u₂, mul_zero, sub_zero] at hprod
    exact nonneg_of_mul_nonneg_right hprod hu₁₀
  exact ⟨ψ₁, ψ₂, hψ₁_unit, hψ₂_unit, hproj_eq, hW₁, hW₂⟩

/-- Strong-induction worker for Gross's discrete Hudson theorem in all squarefree odd dimensions. -/
private theorem pureProj_mem_pureStab_of_wigner_nonneg_of_squarefree_aux :
    ∀ (d : ℕ) [NeZero d], Odd d → Squarefree d →
      ∀ {ψ : (κ → ZMod d) → ℂ}, star ψ ⬝ᵥ ψ = 1 →
        (∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u) → pureProj ψ ∈ pureStab d κ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro _ hodd hsq ψ hψ hW
    by_cases hd1 : d = 1
    · subst hd1
      have hproj : pureProj ψ = zeroState 1 κ := by
        ext t s
        have ht : t = 0 := Subsingleton.elim t 0
        have hs : s = 0 := Subsingleton.elim s 0
        subst ht; subst hs
        have h1 : star (ψ 0) * ψ 0 = 1 := by
          rw [← hψ, dotProduct, Finset.sum_eq_single (0 : κ → ZMod 1)]
          · rfl
          · intro x _ hx; exact absurd (Subsingleton.elim x 0) hx
          · intro h; exact absurd (Finset.mem_univ _) h
        simp only [pureProj, vecMulVec_apply, Pi.star_apply, zeroState, Matrix.single_apply,
          and_self, ↓reduceIte]
        rw [mul_comm, h1]
      rw [hproj]
      exact ⟨1, IsClifford.one, by simp⟩
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hd1
      let d' : ℕ := d / p
      have hpd : p * d' = d := Nat.mul_div_cancel' hpdvd
      have hd'_pos : 0 < d' := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hpd; exact NeZero.ne d hpd.symm
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero d' := ⟨hd'_pos.ne'⟩
      have hodd_p : Odd p := by
        obtain ⟨k, hk⟩ := hodd
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev
        have h2d : 2 ∣ d := dvd_trans (even_iff_two_dvd.1 hev) hpdvd
        omega
      have hodd_d' : Odd d' := by
        obtain ⟨k, hk⟩ := hodd
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev
        have h2d : 2 ∣ d :=
          dvd_trans (even_iff_two_dvd.1 hev) ⟨p, by rw [mul_comm]; exact hpd.symm⟩
        omega
      have hnot_dvd : ¬ p ∣ d' := fun h => by
        have hpp : p * p ∣ d := by rw [← hpd]; exact mul_dvd_mul_left p h
        exact (Nat.squarefree_iff_prime_squarefree.1 hsq p hp) hpp
      have hcop : Nat.Coprime p d' := (hp.coprime_iff_not_dvd).2 hnot_dvd
      have hsq_d' : Squarefree d' := hsq.squarefree_of_dvd ⟨p, by rw [mul_comm]; exact hpd.symm⟩
      have hd'_lt : d' < d := by
        rw [← hpd]; exact lt_mul_of_one_lt_left hd'_pos hp.one_lt
      have hcast : ∀ (m : ℕ) [NeZero m], m = d →
          (∀ {φ : (κ → ZMod m) → ℂ}, star φ ⬝ᵥ φ = 1 →
            (∀ u : Lab m κ, 0 ≤ wigner (pureProj φ) u) → pureProj φ ∈ pureStab m κ) →
          pureProj ψ ∈ pureStab d κ := by
        rintro m _ rfl hm; exact hm hψ hW
      refine hcast (p * d') hpd fun {φ} hφ hWφ => ?_
      obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hproj_eq, hW₁, hW₂⟩ :=
        exists_crt_factor_of_wigner_nonneg hcop hodd_p hodd_d' hφ hWφ
      have hst₁ : pureProj ψ₁ ∈ pureStab p κ :=
        (pureProj_mem_pureStab_iff_wigner_nonneg hp hodd_p hψ₁).2 hW₁
      have hst₂ : pureProj ψ₂ ∈ pureStab d' κ := ih d' hd'_lt hodd_d' hsq_d' hψ₂ hW₂
      rw [hproj_eq]
      exact crtTensorOp_mem_pureStab hcop hst₁ hst₂

/-- **Gross's discrete Hudson theorem for every squarefree odd dimension `d`** (prime or composite,
e.g. `d = 3, 5, 7, 15, 21, 33, 35, 105, ...`) and every finite register `κ`. -/
theorem pureProj_mem_pureStab_iff_wigner_nonneg_of_squarefree {d : ℕ} [NeZero d]
    (hodd : Odd d) (hsq : Squarefree d) {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureProj ψ ∈ pureStab d κ ↔ ∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u :=
  ⟨fun h u => wigner_nonneg_of_mem_stabSet hodd (subset_convexHull ℝ (pureStab d κ) h) u,
    pureProj_mem_pureStab_of_wigner_nonneg_of_squarefree_aux d hodd hsq hψ⟩

/-- **Pure-state characterization of `B_n^{(d)}` for every squarefree odd dimension `d`** and
every finite register `κ`: `|ψ⟩⟨ψ| ∈ boundSet d κ ↔ |ψ⟩⟨ψ| ∈ pureStab d κ`. -/
theorem pureProj_mem_boundSet_iff_pureStab_of_squarefree {d : ℕ} [NeZero d]
    (hodd : Odd d) (hsq : Squarefree d) {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureProj ψ ∈ boundSet d κ ↔ pureProj ψ ∈ pureStab d κ :=
  ⟨fun hB => (pureProj_mem_pureStab_iff_wigner_nonneg_of_squarefree hodd hsq hψ).2
      (wigner_nonneg_of_pureProj_mem_boundSet hodd hψ hB),
    fun hS => stabSet_subset_boundSet (subset_convexHull ℝ (pureStab d κ) hS)⟩

end SquarefreeHudsonCRT

/-! ### Part 4: Exact sharp squarefree dichotomies & squarefree forward VFGE Theorem 2 -/

section SquarefreeDichotomy

variable {d : ℕ} [NeZero d]

/-- **Sharp squarefree dichotomy for Gross's Clifford-orbit discrete Hudson theorem** across all
odd dimensions `d ≥ 1` and every nonempty finite register `ι`:
`(∀ ψ, star ψ ⬝ᵥ ψ = 1 →
  (pureProj ψ ∈ pureStab d ι ↔ ∀ u, 0 ≤ wigner (pureProj ψ) u)) ↔ Squarefree d`. -/
theorem discrete_hudson_pureStab_iff_squarefree {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (hodd : Odd d) :
    (∀ ψ : (ι → ZMod d) → ℂ, star ψ ⬝ᵥ ψ = 1 →
        (pureProj ψ ∈ pureStab d ι ↔ ∀ u : Lab d ι, 0 ≤ wigner (pureProj ψ) u)) ↔
      Squarefree d := by
  constructor
  · intro hall
    by_contra hnsq
    obtain ⟨ψ, hψ, _, hW, hns⟩ :=
      exists_wigner_nonneg_mem_boundSet_not_pureStab_of_not_squarefree (ι := ι) hodd hnsq
    exact hns ((hall ψ hψ).2 hW)
  · intro hsq ψ hψ
    exact pureProj_mem_pureStab_iff_wigner_nonneg_of_squarefree hodd hsq hψ

/-- **Sharp squarefree dichotomy for the pure-state boundary of `B_n^{(d)}`** across all odd
dimensions `d ≥ 1` and every nonempty finite register `ι`:
`(∀ ψ, star ψ ⬝ᵥ ψ = 1 →
  (pureProj ψ ∈ boundSet d ι ↔ pureProj ψ ∈ pureStab d ι)) ↔ Squarefree d`. -/
theorem pureProj_mem_boundSet_iff_pureStab_iff_squarefree {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (hodd : Odd d) :
    (∀ ψ : (ι → ZMod d) → ℂ, star ψ ⬝ᵥ ψ = 1 →
        (pureProj ψ ∈ boundSet d ι ↔ pureProj ψ ∈ pureStab d ι)) ↔
      Squarefree d := by
  constructor
  · intro hall
    by_contra hnsq
    obtain ⟨ψ, hψ, hB, _, hns⟩ :=
      exists_wigner_nonneg_mem_boundSet_not_pureStab_of_not_squarefree (ι := ι) hodd hnsq
    exact hns ((hall ψ hψ).1 hB)
  · intro hsq ψ hψ
    exact pureProj_mem_boundSet_iff_pureStab_of_squarefree hodd hsq hψ

/-- **Complete forward VFGE Theorem 2 for every squarefree odd dimension `d`** (not only primes):
no Wigner-positive state `ρ₀` can be distilled by stabilizer operations to any pure non-stabilizer
target `ψ` on any finite register `κ`, with an explicit fidelity gap `ε > 0`. -/
theorem Reach.exists_fidelity_gap_of_not_pureStab_of_wigner_nonneg_of_squarefree
    (hodd : Odd d) (hsq : Squarefree d) {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]
    {ρ₀ : Op d ι₀} (hρ₀ : ρ₀.PosSemidef) (h₀ : ∀ u : Lab d ι₀, 0 ≤ wigner ρ₀ u)
    {κ : Type} [Fintype κ] [DecidableEq κ] {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hns : pureProj ψ ∉ pureStab d κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d κ, Reach ρ₀ κ X →
      (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re := by
  have hneg : ∃ u : Lab d κ, (wigner (pureProj ψ) u).re < 0 := by
    by_contra h
    push Not at h
    exact hns ((pureProj_mem_pureStab_iff_wigner_nonneg_of_squarefree hodd hsq hψ).2
      fun u => (wigner_pureProj_nonneg_iff ψ u).2 (h u))
  obtain ⟨u, hu⟩ := hneg
  exact Reach.exists_fidelity_gap_of_wigner_neg hodd hρ₀ h₀ hψ hu

/-- Exact undistillability corollary of VFGE Theorem 2 for every squarefree odd dimension `d`. -/
theorem Reach.exact_not_distillable_of_wigner_nonneg_of_squarefree
    (hodd : Odd d) (hsq : Squarefree d) {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]
    {ρ₀ : Op d ι₀} (hρ₀ : ρ₀.PosSemidef) (h₀ : ∀ u : Lab d ι₀, 0 ≤ wigner ρ₀ u)
    {κ : Type} [Fintype κ] [DecidableEq κ] {X : Op d κ} (hX : Reach ρ₀ κ X)
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hns : pureProj ψ ∉ pureStab d κ)
    {c : ℝ} (hc : 0 < c) :
    X ≠ (c : ℂ) • pureProj ψ := by
  intro hEq
  obtain ⟨ε, hε, hgap⟩ :=
    Reach.exists_fidelity_gap_of_not_pureStab_of_wigner_nonneg_of_squarefree hodd hsq hρ₀ h₀ hψ hns
  have hle := hgap X hX
  rw [hEq, smul_mulVec, dotProduct_smul, pureProj_mulVec, hψ, one_smul, smul_eq_mul,
    hψ, mul_one, Complex.ofReal_re, trace_smul] at hle
  have htr : (pureProj ψ).trace = 1 := by
    rw [← hψ]; simp [pureProj, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
  rw [htr, smul_eq_mul, mul_one, Complex.ofReal_re] at hle
  nlinarith

end SquarefreeDichotomy

/-! ### Part 5: Compactness of `pptOutputs` and squarefree multi-qudit VFGE converse -/

section CompactnessAndSquarefreeVFGE

private theorem continuous_finset_sum_aux {X Y ι' : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [AddCommMonoid Y] [ContinuousAdd Y]
    (s : Finset ι') {f : ι' → X → Y} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_entry {α : Type*} (a b : α) :
    Continuous (fun M : Matrix α α ℂ => M a b) := by
  change Continuous (fun M : α → α → ℂ => M a b)
  exact (continuous_apply b).comp (continuous_apply a)

private theorem isClosed_posSemidef {α : Type*} [Finite α] :
    IsClosed {M : Matrix α α ℂ | M.PosSemidef} := by
  let _ := Fintype.ofFinite α
  have hcont_dot : ∀ u : α → ℂ, Continuous (fun M : Matrix α α ℂ => star u ⬝ᵥ M *ᵥ u) := fun u => by
    have heq : (fun M : Matrix α α ℂ => star u ⬝ᵥ M *ᵥ u) =
        fun M => ∑ a, ∑ b, star (u a) * (M a b * u b) := by
      funext M; simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    rw [heq]
    refine continuous_finset_sum_aux _ fun a _ => continuous_finset_sum_aux _ fun b _ => ?_
    exact continuous_const.mul ((continuous_entry a b).mul continuous_const)
  have heq : {M : Matrix α α ℂ | M.PosSemidef} =
      (⋂ a : α, ⋂ b : α, {M : Matrix α α ℂ | star (M b a) = M a b}) ∩
      (⋂ u : α → ℂ, {M : Matrix α α ℂ | 0 ≤ (star u ⬝ᵥ M *ᵥ u).re} ∩
        {M : Matrix α α ℂ | (star u ⬝ᵥ M *ᵥ u).im = 0}) := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h
      refine ⟨fun a b => by
        simpa [conjTranspose_apply] using congrFun (congrFun h.1.eq a) b, fun u => ?_⟩
      have hu := Complex.nonneg_iff.1 (h.dotProduct_mulVec_nonneg u)
      exact ⟨hu.1, hu.2.symm⟩
    · rintro ⟨hH, hpos⟩
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.ext fun a b => by simpa [conjTranspose_apply] using hH a b) fun u => ?_
      exact Complex.nonneg_iff.2 ⟨(hpos u).1, (hpos u).2.symm⟩
  rw [heq]
  refine (isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_eq (continuous_star.comp (continuous_entry b a)) (continuous_entry a b)).inter
    (isClosed_iInter fun u =>
      (isClosed_le continuous_const (Complex.continuous_re.comp (hcont_dot u))).inter
      (isClosed_eq (Complex.continuous_im.comp (hcont_dot u)) continuous_const))

variable {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem norm_entry_le_one_of_isState {ω : Op d κ} (hω : IsState ω)
    (a b : κ → ZMod d) : ‖ω a b‖ ≤ 1 := by
  have hdiag : ∀ x : κ → ZMod d, 0 ≤ (ω x x).re ∧ (ω x x).im = 0 := fun x => by
    have hx := Complex.nonneg_iff.1 (hω.1.dotProduct_mulVec_nonneg (Pi.single x 1))
    have heq : star (Pi.single x (1 : ℂ)) ⬝ᵥ ω *ᵥ Pi.single x 1 = ω x x := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [heq] at hx
    exact ⟨hx.1, hx.2.symm⟩
  have hsum_diag : ∑ x : κ → ZMod d, (ω x x).re = 1 := by
    have h := congrArg Complex.re hω.2
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using h
  have hdiag_le : ∀ x : κ → ZMod d, (ω x x).re ≤ 1 := fun x => by
    rw [← hsum_diag]
    exact Finset.single_le_sum (fun y _ => (hdiag y).1) (Finset.mem_univ x)
  by_cases hab : a = b
  · subst hab
    have hre : ω a a = ((ω a a).re : ℂ) := Complex.ext rfl (hdiag a).2
    rw [hre, Complex.norm_real, Real.norm_of_nonneg (hdiag a).1]
    exact hdiag_le a
  · by_cases hz : ω a b = 0
    · simp [hz]
    · have hnorm_pos : 0 < ‖ω a b‖ := norm_pos_iff.2 hz
      let c : ℂ := -(star (ω a b)) / (‖ω a b‖ : ℂ)
      let u : (κ → ZMod d) → ℂ := Pi.single a 1 + c • Pi.single b 1
      have hu_nn : 0 ≤ (star u ⬝ᵥ ω *ᵥ u).re :=
        (Complex.nonneg_iff.1 (hω.1.dotProduct_mulVec_nonneg u)).1
      have hba : ω b a = star (ω a b) := by
        have := congrFun (congrFun hω.1.1.eq b) a
        simpa [conjTranspose_apply] using this.symm
      have hc_norm : c * star c = 1 := by
        simp only [c, star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj,
          div_mul_div_comm, neg_mul_neg]
        have hnz : (‖ω a b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnorm_pos.ne'
        have hmul : (starRingEnd ℂ) (ω a b) * ω a b = (‖ω a b‖ : ℂ) * (‖ω a b‖ : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]; push_cast; rfl
        rw [hmul, div_self (mul_ne_zero hnz hnz)]
      have hcw : c * ω a b = -(‖ω a b‖ : ℂ) := by
        simp only [c]
        have hnz : (‖ω a b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnorm_pos.ne'
        have hmul : star (ω a b) * ω a b = (‖ω a b‖ : ℂ) * (‖ω a b‖ : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
          push_cast; rfl
        field_simp [hnz]
        linear_combination -hmul
      have hstar_cw : star c * ω b a = -(‖ω a b‖ : ℂ) := by
        rw [hba, ← star_mul', hcw, star_neg, Complex.star_def, Complex.conj_ofReal]
      have hquad : star u ⬝ᵥ ω *ᵥ u = ω a a + ω b b - 2 * (‖ω a b‖ : ℂ) := by
        have hst : star u = Pi.single a 1 + star c • Pi.single b 1 := by
          funext x
          simp only [u, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add,
            star_mul', Pi.single_apply]
          by_cases hx : x = a <;> by_cases hxb : x = b <;> simp [hx, hxb]
        have hsingle : ∀ x y : κ → ZMod d,
            Pi.single x (1 : ℂ) ⬝ᵥ ω *ᵥ Pi.single y 1 = ω x y := fun x y => by
          simp [dotProduct, mulVec, Pi.single_apply]
        rw [hst, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          hsingle, hsingle, hsingle, hsingle, ← mul_assoc, hc_norm, one_mul, hcw, hstar_cw]
        ring
      rw [hquad, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im] at hu_nn
      have hpair : (ω a a).re + (ω b b).re ≤ 1 := by
        have hsp : (ω a a).re + (ω b b).re = ∑ x ∈ ({a, b} : Finset (κ → ZMod d)), (ω x x).re :=
          (Finset.sum_pair (f := fun x => (ω x x).re) hab).symm
        rw [hsp, ← hsum_diag]
        exact Finset.sum_le_univ_sum_of_nonneg fun x => (hdiag x).1
      linarith

private theorem isCompact_isState : IsCompact {ω : Op d κ | IsState ω} := by
  have hbox : IsCompact
      (Set.pi Set.univ fun _ : κ → ZMod d => Set.pi Set.univ fun _ : κ → ZMod d =>
        Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hsub : {ω : Op d κ | IsState ω} ⊆
      Set.pi Set.univ fun _ : κ → ZMod d => Set.pi Set.univ fun _ : κ → ZMod d =>
        Metric.closedBall (0 : ℂ) 1 := by
    intro ω hω a _ b _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_entry_le_one_of_isState hω a b
  have hclosed_tr : IsClosed {ω : Op d κ | ω.trace = 1} :=
    isClosed_eq (continuous_finset_sum_aux _ fun a _ => continuous_entry a a) continuous_const
  exact hbox.of_isClosed_subset (isClosed_posSemidef.inter hclosed_tr) hsub

private theorem isCompact_isPPTWeyl : IsCompact {p : Lab d κ → ℝ | IsPPTWeyl p} := by
  let N : ℕ := Fintype.card (κ → ZMod d)
  have : Nonempty (κ → ZMod d) := ⟨0⟩
  have : NeZero N := ⟨Fintype.card_ne_zero⟩
  let e : (κ → ZMod d) ≃ Fin N := Fintype.equivFin (κ → ZMod d)
  let Tv : Lab d κ → (Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) := fun v =>
    { toFun := fun Y => ((weyl v * Y.reindex e.symm e.symm * (weyl v)ᴴ)ᵀ).reindex e e
      map_add' := fun X Y => by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
          Matrix.add_apply]
        have hadd : (X + Y).submatrix e.symm.symm e.symm.symm =
            X.submatrix e.symm.symm e.symm.symm + Y.submatrix e.symm.symm e.symm.symm := rfl
        rw [hadd, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun c X => by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
          Matrix.smul_apply, RingHom.id_apply]
        have hsmul : (c • X).submatrix e.symm.symm e.symm.symm =
            c • X.submatrix e.symm.symm e.symm.symm := rfl
        rw [hsmul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply] }
  let Tp : (Lab d κ → ℝ) → (Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :=
    fun p => ∑ v : Lab d κ, (p v : ℂ) • Tv v
  have hTp_apply : ∀ (p : Lab d κ → ℝ) (Y : Matrix (Fin N) (Fin N) ℂ),
      Tp p Y = ((weylChannel p (Y.reindex e.symm e.symm))ᵀ).reindex e e := fun p Y => by
    ext i j
    simp only [Tp, Tv, weylChannel, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.transpose_apply]
  have hrmul : ∀ (A B : Op d κ), (A * B).reindex e e = A.reindex e e * B.reindex e e :=
    fun A B => by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact Fintype.sum_equiv e (fun x => A (e.symm i) x * B x (e.symm j))
        (fun k => A (e.symm i) (e.symm k) * B (e.symm k) (e.symm j)) (fun x => by simp)
  have hrmul' : ∀ (A B : Matrix (Fin N) (Fin N) ℂ),
      (A * B).reindex e.symm e.symm = A.reindex e.symm e.symm * B.reindex e.symm e.symm :=
    fun A B => by
      ext x y
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact Fintype.sum_equiv e.symm (fun k => A (e x) k * B k (e y))
        (fun z => A (e x) (e z) * B (e z) (e y)) (fun k => by simp)
  have hrct : ∀ A : Op d κ, (Aᴴ).reindex e e = (A.reindex e e)ᴴ := fun A => by ext i j; rfl
  have hrct' : ∀ A : Matrix (Fin N) (Fin N) ℂ,
      (Aᴴ).reindex e.symm e.symm = (A.reindex e.symm e.symm)ᴴ := fun A => by ext x y; rfl
  have hcancel : ∀ X : Op d κ, (X.reindex e e).reindex e.symm e.symm = X := fun X => by
    ext x y; simp [Matrix.reindex_apply]
  have hcancel' : ∀ Y : Matrix (Fin N) (Fin N) ℂ, (Y.reindex e.symm e.symm).reindex e e = Y :=
    fun Y => by ext i j; simp [Matrix.reindex_apply]
  have hKraus_iff : ∀ p : Lab d κ → ℝ,
      BoundMagic.IsKraus (fun X : Op d κ => (weylChannel p X)ᵀ) ↔ IsKrausCP (Tp p) := fun p => by
    constructor
    · rintro ⟨r, K, hK⟩
      refine ⟨r, fun i => (K i).reindex e e, fun Y => ?_⟩
      have hKY := hK (Y.reindex e.symm e.symm)
      dsimp only at hKY
      rw [hTp_apply, hKY]
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hterm : ((K k).reindex e e * Y * ((K k).reindex e e)ᴴ) i j =
          ((K k * Y.reindex e.symm e.symm * (K k)ᴴ).reindex e e) i j := by
        rw [hrmul, hrmul, hrct, hcancel']
      simpa [Matrix.reindex_apply] using hterm.symm
    · rintro ⟨r, A, hA⟩
      refine ⟨r, fun i => (A i).reindex e.symm e.symm, fun X => ?_⟩
      have h1 := congrArg (fun M => M.reindex e.symm e.symm) (hA (X.reindex e e))
      rw [hTp_apply, hcancel, hcancel] at h1
      dsimp only
      rw [h1]
      ext x y
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hterm : ((A k).reindex e.symm e.symm * X * ((A k).reindex e.symm e.symm)ᴴ) x y =
          ((A k * X.reindex e e * (A k)ᴴ).reindex e.symm e.symm) x y := by
        rw [hrmul', hrmul', hrct', hcancel]
      simpa [Matrix.reindex_apply] using hterm.symm
  let Φ : (Lab d κ → ℝ) → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
    fun p => ∑ v : Lab d κ, (p v : ℂ) • ChoiRectangular.choiMatrix (Tv v)
  have hΦ_eq : ∀ p : Lab d κ → ℝ, ChoiRectangular.choiMatrix (Tp p) = Φ p := fun p => by
    simp only [Tp, Φ, ChoiRectangular.choiMatrix_sum, ChoiRectangular.choiMatrix_smul]
  have hΦ_cont : Continuous Φ := by
    change Continuous (fun (p : Lab d κ → ℝ) (a b : Fin N × Fin N) => Φ p a b)
    rw [continuous_pi_iff]; intro a
    rw [continuous_pi_iff]; intro b
    have heq : (fun p : Lab d κ → ℝ => Φ p a b) =
        fun p => ∑ v : Lab d κ, (p v : ℂ) * ChoiRectangular.choiMatrix (Tv v) a b := by
      funext p; simp [Φ]
    rw [heq]
    refine continuous_finset_sum_aux _ fun v _ => ?_
    exact (Complex.continuous_ofReal.comp (continuous_apply v)).mul continuous_const
  have hbox : IsCompact (Set.pi Set.univ fun _ : Lab d κ => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : {p : Lab d κ → ℝ | IsPPTWeyl p} ⊆
      Set.pi Set.univ fun _ : Lab d κ => Set.Icc (0 : ℝ) 1 := by
    intro p hp v _
    refine ⟨hp.nonneg v, ?_⟩
    rw [← hp.sum_eq_one]
    exact Finset.single_le_sum (fun w _ => hp.nonneg w) (Finset.mem_univ v)
  have heq : {p : Lab d κ → ℝ | IsPPTWeyl p} =
      (⋂ v : Lab d κ, {p : Lab d κ → ℝ | 0 ≤ p v}) ∩
      {p : Lab d κ → ℝ | ∑ v, p v = 1} ∩
      (Φ ⁻¹' {M : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ | M.PosSemidef}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hp
      refine ⟨⟨hp.nonneg, hp.sum_eq_one⟩, ?_⟩
      rw [← hΦ_eq p]
      exact (ChoiRectangular.isKrausCP_iff_choiMatrix_posSemidef (Tp p)).1
        ((hKraus_iff p).1 hp.ppt)
    · rintro ⟨⟨hnn, hsum⟩, hpsd⟩
      rw [← hΦ_eq p] at hpsd
      exact ⟨hnn, hsum, (hKraus_iff p).2
        ((ChoiRectangular.isKrausCP_iff_choiMatrix_posSemidef (Tp p)).2 hpsd)⟩
  have hclosed : IsClosed {p : Lab d κ → ℝ | IsPPTWeyl p} := by
    rw [heq]
    exact ((isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
      (isClosed_eq (continuous_finset_sum_aux _ fun v _ => continuous_apply v)
        continuous_const)).inter
      (isClosed_posSemidef.preimage hΦ_cont)
  exact hbox.of_isClosed_subset hclosed hsub

/-- **Compactness of `pptOutputs d κ`** for every local dimension `d ≥ 1` and every finite
register `κ`. -/
theorem isCompact_pptOutputs : IsCompact (pptOutputs d κ) := by
  have hcont : Continuous (fun q : (Lab d κ → ℝ) × Op d κ => weylChannel q.1 q.2) := by
    change Continuous (fun (q : (Lab d κ → ℝ) × Op d κ) (a b : κ → ZMod d) =>
      weylChannel q.1 q.2 a b)
    rw [continuous_pi_iff]; intro a
    rw [continuous_pi_iff]; intro b
    have heq : (fun q : (Lab d κ → ℝ) × Op d κ => weylChannel q.1 q.2 a b) =
        fun q => ∑ v : Lab d κ, (q.1 v : ℂ) *
          (∑ c : κ → ZMod d, ∑ e : κ → ZMod d,
            weyl v a c * q.2 c e * (weyl v)ᴴ e b) := by
      funext q
      simp only [weylChannel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_comm]
    rw [heq]
    refine continuous_finset_sum_aux _ fun v _ => ?_
    refine (Complex.continuous_ofReal.comp ((continuous_apply v).comp continuous_fst)).mul ?_
    refine continuous_finset_sum_aux _ fun c _ => continuous_finset_sum_aux _ fun e _ => ?_
    exact (continuous_const.mul ((continuous_entry c e).comp continuous_snd)).mul continuous_const
  have himg : pptOutputs d κ =
      (fun q : (Lab d κ → ℝ) × Op d κ => weylChannel q.1 q.2) ''
        ({p : Lab d κ → ℝ | IsPPTWeyl p} ×ˢ {ω : Op d κ | IsState ω}) := by
    ext ρ
    simp only [pptOutputs, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨p, ω, hp, hω, h⟩ => ⟨p, ω, ⟨hp, hω⟩, h.symm⟩,
      fun ⟨p, ω, ⟨hp, hω⟩, h⟩ => ⟨p, ω, hp, hω, h.symm⟩⟩
  rw [himg]
  exact (isCompact_isPPTWeyl.prod isCompact_isState).image hcont

/-- **Uniform fidelity gap outside `B_n^{(d)}`** (for every `d ≥ 1` and every finite register `κ`):
whenever a pure state `|ψ⟩⟨ψ| ∉ boundSet d κ`, there is `ε > 0` such that
`Re ⟨ψ|ρ|ψ⟩ ≤ 1 - ε` for every `ρ ∈ boundSet d κ`. -/
theorem exists_fidelity_gap_of_pureProj_not_mem_boundSet {ψ : (κ → ZMod d) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hnot : pureProj ψ ∉ boundSet d κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ boundSet d κ, (star ψ ⬝ᵥ ρ *ᵥ ψ).re ≤ 1 - ε := by
  let f : Op d κ → ℝ := fun ρ => (star ψ ⬝ᵥ ρ *ᵥ ψ).re
  have hf_cont : Continuous f := by
    have heq : f = fun ρ => (∑ a, ∑ b, star (ψ a) * (ρ a b * ψ b)).re := by
      funext ρ; simp only [f, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    rw [heq]
    refine Complex.continuous_re.comp ?_
    refine continuous_finset_sum_aux _ fun a _ => continuous_finset_sum_aux _ fun b _ => ?_
    exact continuous_const.mul ((continuous_entry a b).mul continuous_const)
  have hne : (pptOutputs d κ).Nonempty := ⟨_, zeroState_mem_pptOutputs⟩
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_max⟩ := isCompact_pptOutputs.exists_isMaxOn hne hf_cont.continuousOn
  have hρ₀_psd : ρ₀.PosSemidef := posSemidef_of_mem_boundSet (subset_boundSet hρ₀_mem)
  have hρ₀_tr : ρ₀.trace = 1 := trace_of_mem_boundSet (subset_boundSet hρ₀_mem)
  have hle1 : star ψ ⬝ᵥ ρ₀ *ᵥ ψ ≤ 1 := fidelity_le_one hρ₀_psd hρ₀_tr hψ
  have hρ₀_le : f ρ₀ ≤ 1 := (Complex.le_def.1 hle1).1
  have hρ₀_im : (star ψ ⬝ᵥ ρ₀ *ᵥ ψ).im = 0 := by
    simpa using (Complex.le_def.1 hle1).2
  have hρ₀_lt : f ρ₀ < 1 := by
    rcases lt_or_eq_of_le hρ₀_le with hlt | heq
    · exact hlt
    · exfalso
      have h1 : star ψ ⬝ᵥ ρ₀ *ᵥ ψ = 1 := Complex.ext heq hρ₀_im
      have hproj : ρ₀ = pureProj ψ := eq_pureProj_of_fidelity hρ₀_psd hρ₀_tr hψ h1
      exact hnot (hproj ▸ subset_boundSet hρ₀_mem)
  refine ⟨1 - f ρ₀, by linarith, ?_⟩
  have hconv : Convex ℝ {ρ : Op d κ | f ρ ≤ f ρ₀} := by
    intro X hX Y hY a b ha hb hab
    change (star ψ ⬝ᵥ (a • X + b • Y) *ᵥ ψ).re ≤ f ρ₀
    have e : (star ψ ⬝ᵥ (a • X + b • Y) *ᵥ ψ).re = a * f X + b * f Y := by
      simp only [f, Matrix.add_mulVec, dotProduct_add, Complex.add_re, ← Complex.coe_smul,
        smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [e]
    change f X ≤ f ρ₀ at hX
    change f Y ≤ f ρ₀ at hY
    nlinarith
  have hle : ∀ ρ ∈ boundSet d κ, f ρ ≤ f ρ₀ :=
    convexHull_min (fun ρ hρ => hρ₀_max hρ) hconv
  intro ρ hρ
  have := hle ρ hρ
  change f ρ ≤ 1 - (1 - f ρ₀)
  linarith

/-- **Uniform fidelity gap on `B_n^{(d)}` for every squarefree odd dimension `d`** (prime or
composite, e.g. `d = 3, 5, 7, 15, 21, 33, 35, 105, ...`), every finite register `κ`, and every
pure non-stabilizer target `ψ` (including multi-qudit Weyl eigenvectors). -/
theorem exists_fidelity_gap_mem_boundSet_of_squarefree (hodd : Odd d) (hsq : Squarefree d)
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hns : pureProj ψ ∉ pureStab d κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ boundSet d κ, (star ψ ⬝ᵥ ρ *ᵥ ψ).re ≤ 1 - ε :=
  exists_fidelity_gap_of_pureProj_not_mem_boundSet hψ
    (mt (pureProj_mem_boundSet_iff_pureStab_of_squarefree hodd hsq hψ).1 hns)

/-- **Multi-qudit fidelity gap for stabilizer protocols from any input in `B`** for every
squarefree odd dimension `d` and every pure non-stabilizer target `ψ`. -/
theorem Reach.exists_fidelity_gap_of_not_pureStab_of_squarefree (hodd : Odd d) (hsq : Squarefree d)
    {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : Op d ι₀} (h₀ : ρ₀ ∈ boundSet d ι₀)
    {κ : Type} [Fintype κ] [DecidableEq κ] {ψ : (κ → ZMod d) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hns : pureProj ψ ∉ pureStab d κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d κ, Reach ρ₀ κ X →
      (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re := by
  obtain ⟨ε, hε, hgap⟩ := exists_fidelity_gap_mem_boundSet_of_squarefree hodd hsq hψ hns
  refine ⟨ε, hε, fun X hX => ?_⟩
  obtain ⟨c, hc, ρ, hρ, rfl⟩ := hX.isInCone h₀
  rw [trace_smul, trace_of_mem_boundSet hρ, smul_mulVec, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, mul_one, Complex.re_ofReal_mul, Complex.ofReal_re, mul_comm _ c]
  exact mul_le_mul_of_nonneg_left (hgap ρ hρ) hc

/-- **The Veitch–Ferrie–Gross–Emerson conjecture fails for all multi-qudit targets in every
squarefree odd dimension `d ≥ 5`** (prime or composite, e.g. `d = 5, 7, 11, 13, 15, 21, 33, 35,
105, ...`), extending Luo's multi-qudit counterexample (arXiv:2611.41046, Section 4) against
Veitch–Ferrie–Gross–Emerson (New J. Phys. 14, 113011 (2012), arXiv:1201.1256v4, Section V)
to the exact sharp boundary `Squarefree d` of `B_n^{(d)}`. -/
theorem wigner_negative_not_distillable_squarefree_all (hodd : Odd d) (hsq : Squarefree d)
    (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ψ : (κ → ZMod d) → ℂ),
        star ψ ⬝ᵥ ψ = 1 → pureProj ψ ∉ pureStab d κ →
        ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d κ, Reach σ κ X →
          (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re := by
  obtain ⟨σ, hσB, hσ, hW⟩ := exists_wigner_neg_mem_boundSet hodd h5
  exact ⟨σ, hσ, hW, fun κ _ _ ψ hψ hns =>
    Reach.exists_fidelity_gap_of_not_pureStab_of_squarefree hodd hsq hσB hψ hns⟩

/-- **Exact multi-qudit non-distillability** for every squarefree odd dimension `d ≥ 5`: from
copies of the Wigner-negative state `σ`, no stabilizer protocol outputs a positive multiple of
any multi-qudit pure non-stabilizer state `|ψ⟩⟨ψ|`. -/
theorem wigner_negative_exact_not_distillable_squarefree_all (hodd : Odd d) (hsq : Squarefree d)
    (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (X : Op d κ), Reach σ κ X →
        ∀ ψ : (κ → ZMod d) → ℂ, star ψ ⬝ᵥ ψ = 1 → pureProj ψ ∉ pureStab d κ →
          ∀ c : ℝ, 0 < c → X ≠ (c : ℂ) • pureProj ψ := by
  obtain ⟨σ, hσ, hW, hall⟩ := wigner_negative_not_distillable_squarefree_all hodd hsq h5
  refine ⟨σ, hσ, hW, fun κ _ _ X hX ψ hψ hns c hc hEq => ?_⟩
  obtain ⟨ε, hε, hgap⟩ := hall κ ψ hψ hns
  have hle := hgap X hX
  rw [hEq, smul_mulVec, dotProduct_smul, pureProj_mulVec, hψ, one_smul, smul_eq_mul,
    hψ, mul_one, Complex.ofReal_re, trace_smul] at hle
  have htr : (pureProj ψ).trace = 1 := by
    rw [← hψ]; simp [pureProj, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
  rw [htr, smul_eq_mul, mul_one, Complex.ofReal_re] at hle
  nlinarith

end CompactnessAndSquarefreeVFGE

/-! ### Part 6: All-odd-`d` pure-state characterization of `B_n` & Wigner-negative VFGE converse -/

section AllOddPureBoundCharacterization

variable {d : ℕ} [NeZero d] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- `symWeyl t (-v) = (symWeyl t v)ᴴ` whenever `2 * t = 1` in `ZMod d`. -/
private theorem symWeyl_neg_eq_conjTranspose {t : ZMod d} (ht : 2 * t = 1) (v : Lab d κ) :
    symWeyl t (-v) = (symWeyl t v)ᴴ := by
  classical
  have h0 := weyl_mul_conjTranspose_weyl (d := d) (ι := κ) v 0
  rw [weyl_zero, Matrix.one_mul, Prod.snd_zero, zero_sub, zero_sub, neg_dotProduct, neg_neg] at h0
  rw [symWeyl, symWeyl, conjTranspose_smul, h0, smul_smul, star_chi, ← chi_add]
  congr 2
  have hv12 : (-v).1 ⬝ᵥ (-v).2 = v.1 ⬝ᵥ v.2 := by
    simp only [Prod.fst_neg, Prod.snd_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hcomm : v.2 ⬝ᵥ v.1 = v.1 ⬝ᵥ v.2 := dotProduct_comm _ _
  have h1t : (1 : ZMod d) - t = t := by
    calc (1 : ZMod d) - t = 2 * t - t := by rw [ht]
      _ = t := by ring
  calc t * ((-v).1 ⬝ᵥ (-v).2) = (1 - t) * (v.1 ⬝ᵥ v.2) := by rw [hv12, h1t]
    _ = -(t * (v.1 ⬝ᵥ v.2)) + v.2 ⬝ᵥ v.1 := by rw [hcomm]; ring

/-- Conjugating `symWeyl t v` by `weyl w` multiplies it by the symplectic character. -/
private theorem weyl_conj_symWeyl (t : ZMod d) (w v : Lab d κ) :
    weyl w * symWeyl t v * (weyl w)ᴴ =
      chi (w.2 ⬝ᵥ v.1 - v.2 ⬝ᵥ w.1) • symWeyl t v := by
  rw [symWeyl, Matrix.mul_smul, Matrix.smul_mul, weyl_mul, Matrix.smul_mul,
    weyl_mul_conjTranspose_weyl, smul_smul, smul_smul, add_sub_cancel_left]
  simp only [Prod.snd_add, add_sub_cancel_left]
  rw [smul_smul, ← chi_add, ← chi_add, ← chi_add]
  congr 2; ring

/-- Weyl completeness expansion for arbitrary matrices `M : Op d κ`. -/
private theorem matrix_eq_sum_symWeyl (t : ZMod d) (M : Op d κ) :
    M = ((d : ℂ) ^ Fintype.card κ)⁻¹ •
      ∑ v : Lab d κ, (M * (symWeyl t v)ᴴ).trace • symWeyl t v := by
  have hterm : ∀ v : Lab d κ,
      (M * (symWeyl t v)ᴴ).trace • symWeyl t v = (M * (weyl v)ᴴ).trace • weyl v := fun v => by
    rw [symWeyl, conjTranspose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      smul_smul, mul_assoc, mul_comm (M * (weyl v)ᴴ).trace, ← mul_assoc, star_chi_mul_chi, one_mul]
  simp_rw [hterm]
  have hd_ne : ((d : ℂ) ^ Fintype.card κ) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (x - y)]
  · have hinner : ∀ b : κ → ZMod d,
        (M * (weyl (x - y, b))ᴴ).trace * weyl (x - y, b) x y =
          ∑ s : κ → ZMod d, ∑ r : κ → ZMod d,
            if s = r + (x - y) then M s r * chi (b ⬝ᵥ (y - r)) else 0 := fun b => by
      simp only [weyl_apply, add_sub_cancel, ↓reduceIte, Matrix.trace, diag_apply,
        Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
      by_cases hs : s = r + (x - y)
      · simp only [hs, ↓reduceIte, star_chi]
        rw [mul_assoc, ← chi_add, dotProduct_sub]; congr 2; ring
      · simp [hs]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hswap : ∀ s : κ → ZMod d,
        ∑ b : κ → ZMod d, ∑ r : κ → ZMod d,
          (if s = r + (x - y) then M s r * chi (b ⬝ᵥ (y - r)) else 0) =
        if s = x then M x y * (d : ℂ) ^ Fintype.card κ else 0 := fun s => by
      rw [Finset.sum_comm]
      have hr : ∀ r : κ → ZMod d,
          ∑ b : κ → ZMod d, (if s = r + (x - y) then M s r * chi (b ⬝ᵥ (y - r)) else 0) =
          if s = r + (x - y) ∧ y - r = 0 then M s r * (d : ℂ) ^ Fintype.card κ else 0 := fun r => by
        by_cases hsr : s = r + (x - y)
        · simp only [hsr, true_and, ↓reduceIte, ← Finset.mul_sum]
          rw [sum_chi_dotProduct]
          split_ifs <;> simp
        · simp [hsr]
      simp_rw [hr]
      rw [Finset.sum_eq_single y]
      · simp only [sub_self, and_true, add_sub_cancel]
        by_cases hsx : s = x <;> simp [hsx]
      · intro r _ hne
        have hne0 : y - r ≠ 0 := sub_ne_zero.2 hne.symm
        simp [hne0]
      · simp
    simp_rw [hswap]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      field_simp [hd_ne]
    · intro s _ hs; simp [hs]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : x ≠ y + a := fun h => ha (by rw [h]; abel)
    simp [weyl_apply, hne]
  · simp

/-- **Pontryagin duality cardinality for additive subgroups of `κ → ZMod d`**:
`|H| · |H^⊥| = d^{|κ|}`. -/
private theorem card_subgroup_mul_annihilator (H : Finset (κ → ZMod d))
    (hH0 : (0 : κ → ZMod d) ∈ H)
    (hH_add : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H)
    (hH_neg : ∀ a ∈ H, -a ∈ H) :
    H.card * (Finset.univ.filter fun b : κ → ZMod d => ∀ a ∈ H, b ⬝ᵥ a = 0).card =
      d ^ Fintype.card κ := by
  let Hperp := Finset.univ.filter fun b : κ → ZMod d => ∀ a ∈ H, b ⬝ᵥ a = 0
  have hway1 : ∑ b : κ → ZMod d, ∑ a ∈ H, chi (b ⬝ᵥ a) = (d : ℂ) ^ Fintype.card κ := by
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ H, ∑ b : κ → ZMod d, chi (b ⬝ᵥ a) =
        if a = 0 then (d : ℂ) ^ Fintype.card κ else 0 := fun a _ => sum_chi_dotProduct a
    rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single 0]
    · simp
    · intro a _ ha; simp [ha]
    · intro h0; exact absurd hH0 h0
  have hway2 : ∑ b : κ → ZMod d, ∑ a ∈ H, chi (b ⬝ᵥ a) = (H.card : ℂ) * (Hperp.card : ℂ) := by
    have hinner : ∀ b : κ → ZMod d,
        ∑ a ∈ H, chi (b ⬝ᵥ a) = if b ∈ Hperp then (H.card : ℂ) else 0 := fun b => by
      by_cases hb : b ∈ Hperp
      · rw [ite_eq_left hb]
        have hall := (Finset.mem_filter.1 hb).2
        rw [Finset.sum_congr rfl fun a ha => by rw [hall a ha, chi_zero], Finset.sum_const,
          nsmul_eq_mul, mul_one]
      · rw [ite_eq_right hb]
        have hex : ∃ a₀ ∈ H, b ⬝ᵥ a₀ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, hall⟩)
        obtain ⟨a₀, ha₀, hne⟩ := hex
        have hchi_ne : chi (b ⬝ᵥ a₀) ≠ 1 := fun h1 => hne ((chi_eq_one_iff _).1 h1)
        have hshift : chi (b ⬝ᵥ a₀) * ∑ a ∈ H, chi (b ⬝ᵥ a) = ∑ a ∈ H, chi (b ⬝ᵥ a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij' (fun a => a + a₀) (fun a => a - a₀)
            (fun a ha => hH_add a ha a₀ ha₀)
            (fun a ha => by rw [sub_eq_add_neg]; exact hH_add a ha (-a₀) (hH_neg a₀ ha₀))
            (fun a _ => by abel) (fun a _ => by abel) fun a _ => ?_
          rw [← chi_add, dotProduct_add]; congr 1; ring
        have hzero : (chi (b ⬝ᵥ a₀) - 1) * ∑ a ∈ H, chi (b ⬝ᵥ a) = 0 := by
          rw [sub_mul, one_mul, hshift, sub_self]
        exact (mul_eq_zero.1 hzero).resolve_left (sub_ne_zero.2 hchi_ne)
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hcast : ((H.card * Hperp.card : ℕ) : ℂ) = ((d ^ Fintype.card κ : ℕ) : ℂ) := by
    push_cast; exact hway2.symm.trans hway1
  exact Nat.cast_injective hcast

/-- **Every Wigner-positive pure state in arbitrary odd dimension `d ≥ 1` has `d^{|κ|}` Weyl
stabilizers** (Gross 2006, Theorem 3 in general odd dimension). -/
private theorem exists_lagrangian_stabilizers_of_wigner_nonneg (hodd : Odd d)
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hW : ∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u) :
    ∃ G : Finset (Lab d κ), G.card = d ^ Fintype.card κ ∧
      ∀ v ∈ G, ∃ c : ℂ, weyl v *ᵥ ψ = c • ψ := by
  classical
  obtain ⟨s₀, q, hs₀, hH_add, hH_neg, _, hcoc⟩ :=
    exists_support_cocycle_of_wigner_nonneg hodd hψ hW
  let H : Finset (κ → ZMod d) := Finset.univ.filter fun a => ψ (s₀ + a) ≠ 0
  let Hperp : Finset (κ → ZMod d) := Finset.univ.filter fun b => ∀ a ∈ H, b ⬝ᵥ a = 0
  have hH0 : (0 : κ → ZMod d) ∈ H := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hs₀⟩
  have hH_add' : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H := fun a ha b hb =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hH_add a (Finset.mem_filter.1 ha).2 b
      (Finset.mem_filter.1 hb).2⟩
  have hH_neg' : ∀ a ∈ H, -a ∈ H := fun a ha =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hH_neg a (Finset.mem_filter.1 ha).2⟩
  have hcard : H.card * Hperp.card = d ^ Fintype.card κ :=
    card_subgroup_mul_annihilator H hH0 hH_add' hH_neg'
  let f : (κ → ZMod d) × (κ → ZMod d) → Lab d κ := fun ab => (ab.1, ab.2 + q ab.1)
  have hf_inj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
    have h1 : a₁ = a₂ := congrArg Prod.fst h
    subst h1
    have h2 : b₁ + q a₁ = b₂ + q a₁ := congrArg Prod.snd h
    exact Prod.ext rfl (add_right_cancel h2)
  refine ⟨(H ×ˢ Hperp).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_product, hcard]
  · intro v hv
    rcases Finset.mem_image.1 hv with ⟨⟨a, b₀⟩, hab, rfl⟩
    rcases Finset.mem_product.1 hab with ⟨ha, hb₀⟩
    have ha' : ψ (s₀ + a) ≠ 0 := (Finset.mem_filter.1 ha).2
    have hb₀' : ∀ x ∈ H, b₀ ⬝ᵥ x = 0 := (Finset.mem_filter.1 hb₀).2
    refine ⟨chi ((b₀ + q a) ⬝ᵥ s₀) * (ψ (s₀ + a) / ψ s₀)⁻¹, ?_⟩
    ext t
    rw [weyl_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    set x := t - s₀
    have ht : t = s₀ + x := by simp [x]
    rw [ht]
    by_cases hx : x ∈ H
    · have hz : x - a ∈ H := by
        rw [sub_eq_add_neg]; exact hH_add' x hx (-a) (hH_neg' a ha)
      have hz' : ψ (s₀ + (x - a)) ≠ 0 := (Finset.mem_filter.1 hz).2
      have hax : a + (x - a) = x := by abel
      have hc := hcoc a ha' (x - a) hz'
      rw [hax] at hc
      have hψx : ψ (s₀ + x) = (ψ (s₀ + a) / ψ s₀) * ψ (s₀ + (x - a)) * chi (q a ⬝ᵥ (x - a)) := by
        have := congrArg (· * ψ s₀) hc
        rw [div_mul_cancel₀ _ hs₀] at this
        calc ψ (s₀ + x) = (ψ (s₀ + a) / ψ s₀) * (ψ (s₀ + (x - a)) / ψ s₀) *
              chi (q a ⬝ᵥ (x - a)) * ψ s₀ := this
          _ = (ψ (s₀ + a) / ψ s₀) * ((ψ (s₀ + (x - a)) / ψ s₀) * ψ s₀) *
              chi (q a ⬝ᵥ (x - a)) := by ring
          _ = (ψ (s₀ + a) / ψ s₀) * ψ (s₀ + (x - a)) * chi (q a ⬝ᵥ (x - a)) := by
              rw [div_mul_cancel₀ _ hs₀]
      have hne_ratio : ψ (s₀ + a) / ψ s₀ ≠ 0 := div_ne_zero ha' hs₀
      have hsub_eq : s₀ + x - a = s₀ + (x - a) := by abel
      have hdot : (b₀ + q a) ⬝ᵥ (s₀ + (x - a)) = (b₀ + q a) ⬝ᵥ s₀ + q a ⬝ᵥ (x - a) := by
        rw [dotProduct_add, add_dotProduct b₀ (q a) (x - a), hb₀' (x - a) hz, zero_add]
      rw [hsub_eq, hdot, chi_add, hψx]
      have hcancel : (ψ (s₀ + a) / ψ s₀)⁻¹ * (ψ (s₀ + a) / ψ s₀) = 1 := inv_mul_cancel₀ hne_ratio
      calc chi ((b₀ + q a) ⬝ᵥ s₀) * chi (q a ⬝ᵥ (x - a)) * ψ (s₀ + (x - a))
          = chi ((b₀ + q a) ⬝ᵥ s₀) * ((ψ (s₀ + a) / ψ s₀)⁻¹ * (ψ (s₀ + a) / ψ s₀)) *
              ψ (s₀ + (x - a)) * chi (q a ⬝ᵥ (x - a)) := by rw [hcancel]; ring
        _ = _ := by ring
    · have hψx0 : ψ (s₀ + x) = 0 := by
        by_contra hne; exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      have hψxa0 : ψ (s₀ + x - a) = 0 := by
        by_contra hne
        have hxa : x - a ∈ H := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          have : s₀ + (x - a) = s₀ + x - a := by abel
          rwa [this]⟩
        have hadd := hH_add' (x - a) hxa a ha
        rw [sub_add_cancel] at hadd
        exact hx hadd
      rw [hψx0, hψxa0, mul_zero, mul_zero]

/-- Transpose of rank-1 conjugation `pureProj φ * M * pureProj φ` is conjugation by
`vecMulVec (star φ) (star φ)`. -/
private theorem transpose_pureProj_mul_mul_pureProj (φ : (κ → ZMod d) → ℂ) (M : Op d κ)
    (x y : κ → ZMod d) :
    (vecMulVec (star φ) (star φ) * M * (vecMulVec (star φ) (star φ))ᴴ) x y =
      (pureProj φ * M * pureProj φ) y x := by
  rw [pureProj_mul_mul_pureProj, Matrix.smul_apply, pureProj, vecMulVec_apply, Pi.star_apply,
    smul_eq_mul]
  simp only [Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply, Pi.star_apply,
    star_mul', star_star, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Sum of rank-1 projections `pureProj (W_w ψ) M pureProj (W_w ψ)` over all `w : Lab d κ` equals
the Weyl average over the stabilizing Lagrangian subgroup `G`. -/
private theorem sum_pureProj_weyl_mul_pureProj_eq_sum_weyl_conj {t : ZMod d} (ht : 2 * t = 1)
    {ψ : (κ → ZMod d) → ℂ} {G : Finset (Lab d κ)} {α : Lab d κ → ℂ}
    (hα_unit : ∀ v ∈ G, star (α v) * α v = 1)
    (hG_neg : ∀ v ∈ G, -v ∈ G ∧ α (-v) = star (α v))
    (hproj_exp : pureProj ψ = ((d : ℂ) ^ Fintype.card κ)⁻¹ • ∑ v ∈ G, star (α v) • symWeyl t v)
    (M : Op d κ) :
    ∑ w : Lab d κ, pureProj (weyl w *ᵥ ψ) * M * pureProj (weyl w *ᵥ ψ) =
      ∑ v ∈ G, weyl v * M * (weyl v)ᴴ := by
  have hconj_pureProj : ∀ w : Lab d κ,
      pureProj (weyl w *ᵥ ψ) =
        ((d : ℂ) ^ Fintype.card κ)⁻¹ •
          ∑ v ∈ G, (star (α v) * chi (w.2 ⬝ᵥ v.1 - v.2 ⬝ᵥ w.1)) • symWeyl t v := fun w => by
    rw [pureProj_mulVec_rect, hproj_exp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
      Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, weyl_conj_symWeyl, smul_smul]
  have hexpand : ∀ w : Lab d κ,
      pureProj (weyl w *ᵥ ψ) * M * pureProj (weyl w *ᵥ ψ) =
        (((d : ℂ) ^ Fintype.card κ)⁻¹ * ((d : ℂ) ^ Fintype.card κ)⁻¹) •
          ∑ v₁ ∈ G, ∑ v₂ ∈ G,
            (star (α v₁) * star (α v₂) *
              chi (w.2 ⬝ᵥ (v₁ + v₂).1 - (v₁ + v₂).2 ⬝ᵥ w.1)) •
              (symWeyl t v₁ * M * symWeyl t v₂) := fun w => by
    rw [hconj_pureProj w, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.sum_mul, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun v₂ _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have hch : (w.2 ⬝ᵥ v₁.1 - v₁.2 ⬝ᵥ w.1) + (w.2 ⬝ᵥ v₂.1 - v₂.2 ⬝ᵥ w.1) =
        w.2 ⬝ᵥ (v₁ + v₂).1 - (v₁ + v₂).2 ⬝ᵥ w.1 := by
      simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_dotProduct]; ring
    rw [← hch, chi_add]; ring
  simp_rw [hexpand]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hswap1 : ∀ v₁ ∈ G,
      ∑ w : Lab d κ, ∑ v₂ ∈ G,
        (star (α v₁) * star (α v₂) * chi (w.2 ⬝ᵥ (v₁ + v₂).1 - (v₁ + v₂).2 ⬝ᵥ w.1)) •
          (symWeyl t v₁ * M * symWeyl t v₂) =
      ((d : ℂ) ^ Fintype.card κ * (d : ℂ) ^ Fintype.card κ) •
        (weyl v₁ * M * (weyl v₁)ᴴ) := fun v₁ hv₁ => by
    rw [Finset.sum_comm]
    have hinner : ∀ v₂ ∈ G,
        ∑ w : Lab d κ,
          (star (α v₁) * star (α v₂) * chi (w.2 ⬝ᵥ (v₁ + v₂).1 - (v₁ + v₂).2 ⬝ᵥ w.1)) •
            (symWeyl t v₁ * M * symWeyl t v₂) =
        if v₂ = -v₁ then
          ((d : ℂ) ^ Fintype.card κ * (d : ℂ) ^ Fintype.card κ) •
            (weyl v₁ * M * (weyl v₁)ᴴ)
        else 0 := fun v₂ _ => by
      rw [← Finset.sum_smul, ← Finset.mul_sum]
      have hsumw : ∑ w : Lab d κ, chi (w.2 ⬝ᵥ (v₁ + v₂).1 - (v₁ + v₂).2 ⬝ᵥ w.1) =
          if v₁ + v₂ = 0 then (d : ℂ) ^ Fintype.card κ * (d : ℂ) ^ Fintype.card κ else 0 := by
        rw [Fintype.sum_prod_type]
        have hsep : ∀ (w₁ w₂ : κ → ZMod d),
            chi (w₂ ⬝ᵥ (v₁ + v₂).1 - (v₁ + v₂).2 ⬝ᵥ w₁) =
              chi (w₁ ⬝ᵥ -(v₁ + v₂).2) * chi (w₂ ⬝ᵥ (v₁ + v₂).1) := fun w₁ w₂ => by
          rw [← chi_add, dotProduct_neg, dotProduct_comm w₁]; congr 1; ring
        simp_rw [hsep, ← Finset.mul_sum]
        rw [← Finset.sum_mul, sum_chi_dotProduct, sum_chi_dotProduct]
        have h0 : (v₁ + v₂ = 0) ↔ (-(v₁ + v₂).2 = 0 ∧ (v₁ + v₂).1 = 0) := by
          rw [Prod.ext_iff, neg_eq_zero, and_comm]; rfl
        simp only [h0]
        split_ifs <;> first | (exfalso; tauto) | ring
      rw [hsumw]
      by_cases hneg : v₂ = -v₁
      · subst hneg
        simp only [add_neg_cancel, ↓reduceIte]
        rw [(hG_neg v₁ hv₁).2, star_star, hα_unit v₁ hv₁, one_mul,
          symWeyl_neg_eq_conjTranspose ht v₁, symWeyl, conjTranspose_smul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_assoc, mul_comm (chi _),
          star_chi_mul_chi, mul_one]
      · have hne0 : v₁ + v₂ ≠ 0 := fun h0 => hneg (eq_neg_of_add_eq_zero_right h0)
        simp [hneg, hne0]
    rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single (-v₁)]
    · simp
    · intro v₂ _ hne; simp [hne]
    · intro hnot; exact absurd (hG_neg v₁ hv₁).1 hnot
  rw [Finset.sum_congr rfl hswap1, ← Finset.smul_sum, smul_smul]
  have hd_ne : ((d : ℂ) ^ Fintype.card κ) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
  have h1 : ((d : ℂ) ^ Fintype.card κ)⁻¹ * ((d : ℂ) ^ Fintype.card κ)⁻¹ *
      ((d : ℂ) ^ Fintype.card κ * (d : ℂ) ^ Fintype.card κ) = 1 := by field_simp [hd_ne]
  rw [h1, one_smul]

/-- **Every Lagrangian Weyl stabilizer pure state in odd dimension `d ≥ 1` lies in `B_n^{(d)}`**
(realized as the fixed point of the entanglement-breaking uniform Lagrangian PPT Weyl channel). -/
private theorem pureProj_mem_boundSet_of_lagrangian_stabilizers (hodd : Odd d)
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {G₀ : Finset (Lab d κ)} (hG₀_card : d ^ Fintype.card κ ≤ G₀.card)
    (hG₀_mem : ∀ v ∈ G₀, ∃ c : ℂ, weyl v *ᵥ ψ = c • ψ) :
    pureProj ψ ∈ boundSet d κ := by
  classical
  let u2 := (isUnit_two_of_odd hodd).unit
  let t : ZMod d := (u2⁻¹ : (ZMod d)ˣ)
  have ht : 2 * t = 1 := by
    have hu2 : (u2 : ZMod d) = 2 := IsUnit.unit_spec (isUnit_two_of_odd hodd)
    dsimp only [t]; rw [← hu2]; exact Units.mul_inv u2
  let G : Finset (Lab d κ) := Finset.univ.filter fun v => ∃ c : ℂ, symWeyl t v *ᵥ ψ = c • ψ
  have hG_ge : d ^ Fintype.card κ ≤ G.card :=
    hG₀_card.trans (Finset.card_le_card fun v hv => by
      obtain ⟨c, hc⟩ := hG₀_mem v hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, chi (t * (v.1 ⬝ᵥ v.2)) * c, by
        rw [symWeyl, smul_mulVec, hc, smul_smul]⟩)
  let α : Lab d κ → ℂ := fun v => star ψ ⬝ᵥ symWeyl t v *ᵥ ψ
  have hα_eig : ∀ v ∈ G, symWeyl t v *ᵥ ψ = α v • ψ := fun v hv => by
    obtain ⟨c, hc⟩ := (Finset.mem_filter.1 hv).2
    have hαc : α v = c := by simp only [α, hc, dotProduct_smul, hψ, smul_eq_mul, mul_one]
    rwa [hαc]
  have hα_unit : ∀ v ∈ G, star (α v) * α v = 1 := fun v hv => by
    have h1 : star (symWeyl t v *ᵥ ψ) ⬝ᵥ (symWeyl t v *ᵥ ψ) = 1 := by
      rw [symWeyl, smul_mulVec, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, star_chi_mul_chi, one_mul, star_mulVec, ← dotProduct_mulVec,
        mulVec_mulVec, conjTranspose_mul_weyl, one_mulVec, hψ]
    rw [hα_eig v hv, star_smul, smul_dotProduct, dotProduct_smul, hψ, smul_eq_mul, smul_eq_mul,
      mul_one] at h1
    exact h1
  have hα_norm : ∀ v ∈ G, ‖α v‖ = 1 := fun v hv => by
    have hre := congrArg Complex.re (hα_unit v hv)
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at hre
    nlinarith [norm_nonneg (α v)]
  have hpar := sum_norm_symWeyl_expect_sq t hψ
  have hsplit : ∑ v ∈ G, ‖α v‖ ^ 2 + ∑ v ∈ Gᶜ, ‖α v‖ ^ 2 = (d : ℝ) ^ Fintype.card κ := by
    rw [Finset.sum_add_sum_compl]; exact hpar
  have hG_sum : ∑ v ∈ G, ‖α v‖ ^ 2 = (G.card : ℝ) := by
    rw [Finset.sum_congr rfl fun v hv => by rw [hα_norm v hv, one_pow], Finset.sum_const,
      nsmul_eq_mul, mul_one]
  rw [hG_sum] at hsplit
  have hG_card : G.card = d ^ Fintype.card κ := by
    have hnn : 0 ≤ ∑ v ∈ Gᶜ, ‖α v‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : (G.card : ℝ) ≤ ((d : ℝ) ^ Fintype.card κ) := by linarith
    have hle_nat : G.card ≤ d ^ Fintype.card κ := by exact_mod_cast hle
    exact le_antisymm hle_nat hG_ge
  have hα_zero : ∀ v ∉ G, α v = 0 := fun v hv => by
    have hcompl0 : ∑ w ∈ Gᶜ, ‖α w‖ ^ 2 = 0 := by
      have hcardR : (G.card : ℝ) = (d : ℝ) ^ Fintype.card κ := by exact_mod_cast hG_card
      linarith
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hcompl0 v
      (Finset.mem_compl.2 hv)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
  have hG_neg : ∀ v ∈ G, -v ∈ G ∧ α (-v) = star (α v) := fun v hv => by
    have hunit : (symWeyl t v)ᴴ * symWeyl t v = 1 := by
      rw [symWeyl, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        star_chi_mul_chi, one_smul, conjTranspose_mul_weyl]
    have heig_neg : symWeyl t (-v) *ᵥ ψ = star (α v) • ψ := by
      rw [symWeyl_neg_eq_conjTranspose ht v]
      calc (symWeyl t v)ᴴ *ᵥ ψ = (symWeyl t v)ᴴ *ᵥ ((star (α v) * α v) • ψ) := by
            rw [hα_unit v hv, one_smul]
        _ = star (α v) • ((symWeyl t v)ᴴ *ᵥ (α v • ψ)) := by rw [mul_smul, mulVec_smul]
        _ = star (α v) • (((symWeyl t v)ᴴ * symWeyl t v) *ᵥ ψ) := by
            rw [← hα_eig v hv, mulVec_mulVec]
        _ = star (α v) • ψ := by rw [hunit, one_mulVec]
    have hmem : -v ∈ G := Finset.mem_filter.2 ⟨Finset.mem_univ _, star (α v), heig_neg⟩
    exact ⟨hmem, by simp only [α, heig_neg, dotProduct_smul, hψ, smul_eq_mul, mul_one]⟩
  have hproj_exp : pureProj ψ =
      ((d : ℂ) ^ Fintype.card κ)⁻¹ • ∑ v ∈ G, star (α v) • symWeyl t v := by
    have hexp := matrix_eq_sum_symWeyl t (pureProj ψ)
    rw [hexp]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ G)]
    · refine Finset.sum_congr rfl fun v _ => ?_
      have htr : (pureProj ψ * (symWeyl t v)ᴴ).trace = star (α v) := by
        rw [Matrix.trace_mul_comm, trace_mul_pureProj]
        calc star ψ ⬝ᵥ (symWeyl t v)ᴴ *ᵥ ψ = star ((symWeyl t v) *ᵥ ψ) ⬝ᵥ ψ := by
              rw [star_mulVec, dotProduct_mulVec]
          _ = star (star ψ ⬝ᵥ symWeyl t v *ᵥ ψ) := by
              simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, mul_comm]
      rw [htr]
    · intro v _ hv
      have htr : (pureProj ψ * (symWeyl t v)ᴴ).trace = star (α v) := by
        rw [Matrix.trace_mul_comm, trace_mul_pureProj]
        calc star ψ ⬝ᵥ (symWeyl t v)ᴴ *ᵥ ψ = star ((symWeyl t v) *ᵥ ψ) ⬝ᵥ ψ := by
              rw [star_mulVec, dotProduct_mulVec]
          _ = star (star ψ ⬝ᵥ symWeyl t v *ᵥ ψ) := by
              simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, mul_comm]
      rw [htr, hα_zero v hv, star_zero, zero_smul]
  have hdephase : ∀ M : Op d κ,
      ∑ w : Lab d κ, pureProj (weyl w *ᵥ ψ) * M * pureProj (weyl w *ᵥ ψ) =
        ∑ v ∈ G, weyl v * M * (weyl v)ᴴ :=
    sum_pureProj_weyl_mul_pureProj_eq_sum_weyl_conj ht hα_unit hG_neg hproj_exp
  let pG : Lab d κ → ℝ := fun v => if v ∈ G then ((d : ℝ) ^ Fintype.card κ)⁻¹ else 0
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ Fintype.card κ :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))) _
  have hpG_ppt : IsPPTWeyl pG :=
    { nonneg := fun v => by simp only [pG]; split_ifs <;> positivity
      sum_eq_one := by
        simp only [pG, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, hG_card, nsmul_eq_mul]
        push_cast
        exact mul_inv_cancel₀ hd_pos.ne'
      ppt := by
        let cR : ℝ := (Real.sqrt ((d : ℝ) ^ Fintype.card κ))⁻¹
        have hcR_sq : (cR : ℂ) * (cR : ℂ) = ((d : ℂ) ^ Fintype.card κ)⁻¹ := by
          rw [← Complex.ofReal_mul]
          have h1 : cR * cR = ((d : ℝ) ^ Fintype.card κ)⁻¹ := by
            simp only [cR, ← mul_inv, Real.mul_self_sqrt hd_pos.le]
          rw [h1]; push_cast; rfl
        refine BoundMagic.IsKraus.of_fintype
          (fun w : Lab d κ =>
            (cR : ℂ) • vecMulVec (star (weyl w *ᵥ ψ)) (star (weyl w *ᵥ ψ))) fun M => ?_
        have hch : weylChannel pG M =
            ((d : ℂ) ^ Fintype.card κ)⁻¹ • ∑ v ∈ G, weyl v * M * (weyl v)ᴴ := by
          rw [weylChannel, Finset.smul_sum, ← Finset.sum_subset (Finset.subset_univ G)]
          · refine Finset.sum_congr rfl fun v hv => ?_
            simp only [pG, hv, ↓reduceIte]; push_cast; rfl
          · intro v _ hv; simp [pG, hv]
        rw [hch, ← hdephase M, Matrix.transpose_smul, Matrix.transpose_sum]
        ext x y
        simp only [Matrix.smul_apply, Matrix.sum_apply, transpose_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hK : ((cR : ℂ) • vecMulVec (star (weyl w *ᵥ ψ)) (star (weyl w *ᵥ ψ)) * M *
              ((cR : ℂ) • vecMulVec (star (weyl w *ᵥ ψ)) (star (weyl w *ᵥ ψ)))ᴴ) x y =
            ((d : ℂ) ^ Fintype.card κ)⁻¹ *
              (pureProj (weyl w *ᵥ ψ) * M * pureProj (weyl w *ᵥ ψ)) y x := by
          rw [Matrix.smul_mul, Matrix.smul_mul, conjTranspose_smul, Matrix.mul_smul, smul_smul,
            Complex.star_def, Complex.conj_ofReal, hcR_sq, Matrix.smul_apply, smul_eq_mul,
            transpose_pureProj_mul_mul_pureProj]
        exact hK.symm }
  have hst : IsState (pureProj ψ) :=
    ⟨by rw [pureProj]; exact Matrix.posSemidef_vecMulVec_self_star _,
     by rw [← hψ]; simp [pureProj, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]⟩
  have hfix : weylChannel pG (pureProj ψ) = pureProj ψ := by
    have hinv : ∀ v ∈ G, weyl v * pureProj ψ * (weyl v)ᴴ = pureProj ψ := fun v hv => by
      have hsym : symWeyl t v * pureProj ψ * (symWeyl t v)ᴴ = pureProj ψ := by
        rw [← pureProj_mulVec_rect, hα_eig v hv, pureProj, star_smul, smul_vecMulVec,
          vecMulVec_smul, smul_smul, mul_comm (α v), hα_unit v hv, one_smul]; rfl
      rwa [symWeyl, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, mul_comm (chi _), star_chi_mul_chi, one_smul] at hsym
    have hsum : weylChannel pG (pureProj ψ) = (∑ v : Lab d κ, (pG v : ℂ)) • pureProj ψ := by
      rw [weylChannel, Finset.sum_smul]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ G
      · rw [hinv v hv]
      · simp [pG, hv]
    rw [hsum, ← Complex.ofReal_sum, hpG_ppt.sum_eq_one, Complex.ofReal_one, one_smul]
  exact subset_boundSet ⟨pG, pureProj ψ, hpG_ppt, hst, hfix.symm⟩

/-- **Gross's general odd-dimensional Lagrangian stabilizer characterization** (Gross, J. Math.
Phys. 47, 122107 (2006), Theorem 3, valid for **every odd `d ≥ 1`** — prime, squarefree, or
non-squarefree — and **every finite register `κ`**): a pure state `|ψ⟩⟨ψ|` has nonnegative
discrete Wigner function if and only if `ψ` is stabilized by `d^{|κ|}` Weyl operators. -/
theorem wigner_nonneg_iff_exists_lagrangian_stabilizers (hodd : Odd d)
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    (∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u) ↔
      ∃ G : Finset (Lab d κ), G.card = d ^ Fintype.card κ ∧
        ∀ v ∈ G, ∃ c : ℂ, weyl v *ᵥ ψ = c • ψ :=
  ⟨exists_lagrangian_stabilizers_of_wigner_nonneg hodd hψ,
   fun ⟨_, hG_card, hG_mem⟩ =>
     wigner_nonneg_of_pureProj_mem_boundSet hodd hψ
       (pureProj_mem_boundSet_of_lagrangian_stabilizers hodd hψ hG_card.ge hG_mem)⟩

/-- **Complete pure-state characterization of `B_n^{(d)}` across ALL odd dimensions `d ≥ 1`**
(prime, squarefree, and non-squarefree alike) and **every finite register `κ`**:
a pure state `|ψ⟩⟨ψ|` lies in `boundSet d κ` if and only if its discrete Wigner function is
nonnegative everywhere. -/
theorem pureProj_mem_boundSet_iff_wigner_nonneg (hodd : Odd d)
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureProj ψ ∈ boundSet d κ ↔ ∀ u : Lab d κ, 0 ≤ wigner (pureProj ψ) u :=
  ⟨wigner_nonneg_of_pureProj_mem_boundSet hodd hψ, fun hW => by
    obtain ⟨G, hG_card, hG_mem⟩ := exists_lagrangian_stabilizers_of_wigner_nonneg hodd hψ hW
    exact pureProj_mem_boundSet_of_lagrangian_stabilizers hodd hψ hG_card.ge hG_mem⟩

/-- **Uniform fidelity gap on `B_n^{(d)}` against every Wigner-negative pure target `ψ`** for
**every odd dimension `d ≥ 1`** (prime, squarefree, or non-squarefree) and every finite register
`κ`. -/
theorem exists_fidelity_gap_of_wigner_neg_mem_boundSet (hodd : Odd d)
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {u : Lab d κ} (hu : (wigner (pureProj ψ) u).re < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ boundSet d κ, (star ψ ⬝ᵥ ρ *ᵥ ψ).re ≤ 1 - ε :=
  exists_fidelity_gap_of_pureProj_not_mem_boundSet hψ fun hB => by
    have hnn := (Complex.le_def.1 (wigner_nonneg_of_pureProj_mem_boundSet hodd hψ hB u)).1
    rw [Complex.zero_re] at hnn
    linarith

/-- **Complete all-odd-`d` multi-qudit VFGE converse against all Wigner-negative pure targets**
(for **every odd `d ≥ 5`** — prime, squarefree, and non-squarefree alike — and every finite
register `κ`): Luo's single-qudit Wigner-negative state `σ` (`W_σ(0) = -1 / (4 d)`) cannot be
distilled by stabilizer operations to **any** Wigner-negative pure target `ψ` on any finite
register `κ`, with a uniform fidelity gap `ε > 0`. -/
theorem wigner_negative_not_distillable_of_wigner_neg_all (hodd : Odd d) (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ψ : (κ → ZMod d) → ℂ),
        star ψ ⬝ᵥ ψ = 1 → (∃ u : Lab d κ, (wigner (pureProj ψ) u).re < 0) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d κ, Reach σ κ X →
          (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re := by
  obtain ⟨σ, hσB, hσ, hW⟩ := exists_wigner_neg_mem_boundSet hodd h5
  refine ⟨σ, hσ, hW, fun κ _ _ ψ hψ ⟨u, hu⟩ => ?_⟩
  obtain ⟨ε, hε, hgap⟩ := exists_fidelity_gap_of_wigner_neg_mem_boundSet hodd hψ hu
  refine ⟨ε, hε, fun X hX => ?_⟩
  obtain ⟨c, hc, ρ, hρ, rfl⟩ := hX.isInCone hσB
  rw [trace_smul, trace_of_mem_boundSet hρ, smul_mulVec, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, mul_one, Complex.re_ofReal_mul, Complex.ofReal_re, mul_comm _ c]
  exact mul_le_mul_of_nonneg_left (hgap ρ hρ) hc

/-- **Exact all-odd-`d` multi-qudit non-distillability against all Wigner-negative pure targets**
for **every odd `d ≥ 5`** (prime, squarefree, or non-squarefree). -/
theorem wigner_negative_exact_not_distillable_of_wigner_neg_all (hodd : Odd d) (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (X : Op d κ), Reach σ κ X →
        ∀ ψ : (κ → ZMod d) → ℂ, star ψ ⬝ᵥ ψ = 1 →
          (∃ u : Lab d κ, (wigner (pureProj ψ) u).re < 0) →
          ∀ c : ℝ, 0 < c → X ≠ (c : ℂ) • pureProj ψ := by
  obtain ⟨σ, hσ, hW, hall⟩ := wigner_negative_not_distillable_of_wigner_neg_all hodd h5
  refine ⟨σ, hσ, hW, fun κ _ _ X hX ψ hψ hneg c hc hEq => ?_⟩
  obtain ⟨ε, hε, hgap⟩ := hall κ ψ hψ hneg
  have hle := hgap X hX
  rw [hEq, smul_mulVec, dotProduct_smul, pureProj_mulVec, hψ, one_smul, smul_eq_mul,
    hψ, mul_one, Complex.ofReal_re, trace_smul] at hle
  have htr : (pureProj ψ).trace = 1 := by
    rw [← hψ]; simp [pureProj, Matrix.trace, vecMulVec_apply, dotProduct, mul_comm]
  rw [htr, smul_eq_mul, mul_one, Complex.ofReal_re] at hle
  nlinarith

end AllOddPureBoundCharacterization

end BoundMagicQudit
