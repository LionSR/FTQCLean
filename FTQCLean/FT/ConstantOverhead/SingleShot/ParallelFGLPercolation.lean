/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.SingleShot.ParallelFGL
import FTQCLean.FT.ConstantOverhead.SingleShot.ParallelPercolation

/-!
# Percolation threshold for FGL Algorithm 3 at exact `δ < 1/16`, `0 < β < 1 - 16 δ`

This module combines the exact-parameter parallel single-shot decoder of
`FTQCLean/FT/ConstantOverhead/SingleShot/ParallelFGL.lean` (`δ < 1/16`, `0 < β < 1 - 16 δ`,
unconditional mass bound from `HGPSSF.FGL.proposition14_of_expansion`, explicit colouring
`χ = (cA * cB)² + 1`) with the cluster-graph percolation framework of
`FTQCLean/FT/ConstantOverhead/SingleShot/ParallelPercolation.lean`, lifting whole-residual parallel
percolation (toward Fawzi–Grospellier–Leverrier, arXiv:1808.03821, §4, Theorem 30) from `β = 1/2`,
`39/40` expansion to the paper's **exact** parameters `δ < 1/16` and `0 < β < 1 - 16 δ`.

## Main statements

* `HGPSSF.FGL.FGLMaxRound.restrict_parClusterGraph`,
  `HGPSSF.FGL.FGLMaxRun.restrict_parClusterGraph`:
  locality of maximal parallel rounds and runs of FGL Algorithm 3 on `parClusterGraph`.
* `HGPSSF.FGL.decodes_parallel_of_noFracCluster`: if `parClusterGraph` has no connected set of size
  `≥ t` with a `1 / (1 + mFlip cA β * cB)` fraction of faults, then every maximal
  parallel run of `n > log_{1/η} |σ₀|` sweeps leaves `|σ_final| ≤ c_th |D|` and residual within
  `2 (c_th + 1) / (cA (1 - 8 δ)) |D|` of `stab H`, with no upper bound on total fault weight.
* `HGPSSF.FGL.prob_fails_parallel_le` and `HGPSSF.FGL.exists_parallel_percolation_of_expansion`:
  exponential failure probability bound in `t` under local stochastic noise at exact `δ < 1/16`,
  `0 < β < 1 - 16 δ`.

## Not formalized

Local-stochastic residual witnesses for arbitrary subsets `T` of a non-terminal `O(log |σ₀|)`-sweep
parallel run (FGL Lemma `np small witness` for subsets) remain open.
-/

open Finset Matrix SimpleGraph SingleShot SingleShotPerc SingleShotPerc.Parallel

namespace HGPSSF

namespace FGL

variable {κ ι γ : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {H : Matrix κ ι F2} {cA cB : ℕ} {δ β : ℝ}

/-! ### Locality of `FGLMaxRound` and `FGLMaxRun` on `parClusterGraph` -/

/-- Restricting an `FGLParAdm` parallel round to flips touching `Y` preserves `FGLParAdm`. -/
theorem FGLParAdm.restrict {N : Finset (κ × ι)} (P : (Qb κ ι → F2) → Prop) [DecidablePred P]
    {s : κ × ι → F2} {L : List (Qb κ ι → F2)} (h : FGLParAdm H cA β s L)
    (hP : ∀ F ∈ L, P F → ∀ k, (hgpHX H H *ᵥ F) k ≠ 0 → k ∈ N) :
    FGLParAdm H cA β (F2.restrict N s) (L.filter P) := by
  refine ⟨fun F hF => ?_, h.2.filter _⟩
  obtain ⟨hFL, hPF⟩ := List.mem_filter.1 hF
  exact (valid_res_iff (hP F hFL (of_decide_eq_true hPF))).2 (h.1 F hFL)

/-- **Locality of one maximal parallel round of FGL Algorithm 3** on a `Sep`-closed cluster `Y`
in `parClusterGraph`. -/
theorem FGLMaxRound.restrict_parClusterGraph {colour : ι × κ → γ} {N : ι × κ → Finset (κ × ι)}
    (hc : IsParColoring (hgpHX H H) (gen H) colour N) (hcA : 0 < cA) (hβ0 : 0 < β)
    {X Y : Finset (Qb κ ι ⊕ (κ × ι))}
    (hY : Sep (parClusterGraph (hgpHX H H) (gen H) N) X Y)
    {a : γ} {s : κ × ι → F2} {L : List (Qb κ ι → F2)}
    (hL : FGLMaxRound H cA β colour a s L)
    (hLX : ∀ F ∈ L, ∀ q, F q ≠ 0 → (.inl q : Qb κ ι ⊕ (κ × ι)) ∈ X)
    (hP : ∀ F ∈ L, PY Y F → ∀ k, (hgpHX H H *ᵥ F) k ≠ 0 → k ∈ nbhd (hgpHX H H) Y) :
    FGLMaxRound H cA β colour a (F2.restrict (nbhd (hgpHX H H) Y) s) (L.filter (PY Y)) := by
  classical
  refine ⟨hL.1.restrict (PY Y) hP, fun F hF => hL.2.1 F (List.mem_filter.1 hF).1,
    fun g hcg F hFsupp hFval => ?_⟩
  obtain ⟨F', hF'L, hF'supp⟩ := hL.2.2 g hcg F hFsupp (valid_of_valid_res hFval)
  -- Find a check `k ∈ nbhd (hgpHX H H) Y ∩ N g` where `F2.restrict (nbhd Y) s` and `σ(F)` overlap.
  have hov_pos : 0 < ov (F2.restrict (nbhd (hgpHX H H) Y) s) (hgpHX H H *ᵥ F) := by
    have ⟨k₀, hk₀⟩ := hFval.exists_mulVec_ne_zero hcA
    have hσ_pos : 0 < hammingNorm (hgpHX H H *ᵥ F) :=
      Finset.card_pos.2 ⟨k₀, by simpa using hk₀⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, hdrop⟩ := valid_iff_ov.1 hFval
    have hσ_pos' : (0 : ℝ) < hammingNorm (hgpHX H H *ᵥ F) := by exact_mod_cast hσ_pos
    have hov' : (0 : ℝ) < ov (F2.restrict (nbhd (hgpHX H H) Y) s) (hgpHX H H *ᵥ F) := by nlinarith
    exact_mod_cast hov'
  obtain ⟨k, hk⟩ := Finset.card_pos.1 hov_pos
  simp only [mem_filter, mem_univ, true_and] at hk
  have hk_nbhd : k ∈ nbhd (hgpHX H H) Y := by
    by_contra hkn
    exact hk.1 (by simp [F2.restrict, hkn])
  have hk_Ng : k ∈ N g := hc.1 g F hFsupp k hk.2
  have hF'ne : F' ≠ 0 := (hL.1.1 F' hF'L).small.1
  obtain ⟨q, hq⟩ : ∃ q, F' q ≠ 0 := by
    by_contra h; push Not at h; exact hF'ne (funext h)
  have hqGg : q ∈ gen H g := hF'supp q hq
  have hqX : (.inl q : Qb κ ι ⊕ (κ × ι)) ∈ X := hLX F' hF'L q hq
  have hqY : q ∈ Y.toLeft := by
    rw [mem_toLeft]
    rcases mem_nbhd.1 hk_nbhd with hkY | ⟨q₀, hq₀Y, hkq₀⟩
    · exact hY.mem hkY hqX (Or.inr ⟨g, hqGg, hk_Ng⟩)
    · by_cases hqq₀ : q₀ = q
      · exact hqq₀ ▸ hq₀Y
      · exact hY.mem hq₀Y hqX ⟨hqq₀, Or.inr (Or.inr ⟨g, k, hk_Ng, Or.inl ⟨hkq₀, hqGg⟩⟩)⟩
  exact ⟨F', List.mem_filter.2 ⟨hF'L, decide_eq_true ⟨q, hqY, hq⟩⟩, hF'supp⟩

/-- **Locality of a maximal parallel run of FGL Algorithm 3** on `parClusterGraph`. -/
theorem FGLMaxRun.restrict_parClusterGraph {colour : ι × κ → γ} {N : ι × κ → Finset (κ × ι)}
    (hc : IsParColoring (hgpHX H H) (gen H) colour N) (hcA : 0 < cA) (hβ0 : 0 < β)
    {X Y : Finset (Qb κ ι ⊕ (κ × ι))}
    (hY : Sep (parClusterGraph (hgpHX H H) (gen H) N) X Y)
    {s : κ × ι → F2} {as : List γ} {Ls : List (List (Qb κ ι → F2))}
    (h : FGLMaxRun H cA β colour s as Ls)
    (hLX : ∀ F ∈ Ls.flatten, ∀ q, F q ≠ 0 → (.inl q : Qb κ ι ⊕ (κ × ι)) ∈ X)
    (hP : ∀ F ∈ Ls.flatten, PY Y F → ∀ k, (hgpHX H H *ᵥ F) k ≠ 0 → k ∈ nbhd (hgpHX H H) Y)
    (hnP : ∀ F ∈ Ls.flatten, ¬ PY Y F → ∀ k ∈ nbhd (hgpHX H H) Y, (hgpHX H H *ᵥ F) k = 0) :
    FGLMaxRun H cA β colour (F2.restrict (nbhd (hgpHX H H) Y) s) as
      (Ls.map fun L => L.filter (PY Y)) := by
  induction h with
  | nil s => exact .nil _
  | cons s a as L Ls hL _ ih =>
    simp only [List.flatten_cons, List.mem_append] at hLX hP hnP
    have hLX_L : ∀ F ∈ L, ∀ q, F q ≠ 0 → (.inl q : Qb κ ι ⊕ (κ × ι)) ∈ X :=
      fun F hF => hLX F (.inl hF)
    have hP_L : ∀ F ∈ L, PY Y F → ∀ k, (hgpHX H H *ᵥ F) k ≠ 0 → k ∈ nbhd (hgpHX H H) Y :=
      fun F hF => hP F (.inl hF)
    have hnP_L : ∀ F ∈ L, ¬ PY Y F → ∀ k ∈ nbhd (hgpHX H H) Y, (hgpHX H H *ᵥ F) k = 0 :=
      fun F hF => hnP F (.inl hF)
    have ih' := ih (fun F hF => hLX F (.inr hF)) (fun F hF => hP F (.inr hF))
      (fun F hF => hnP F (.inr hF))
    rw [res_add_mulVec_sum (PY Y) s L hP_L hnP_L] at ih'
    exact .cons _ a as _ _ (hL.restrict_parClusterGraph hc hcA hβ0 hY hLX_L hP_L) ih'

/-! ### Component-peeling percolation decoding at exact `δ < 1/16`, `0 < β < 1 - 16 δ` -/

/-- Component-size arithmetic feeding `FGLMaxRun.round_of_expansion` on a cluster of size `< t`. -/
theorem component_small_of_lt {W t : ℕ}
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB)
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W)
    {Φ C : Finset (Qb κ ι ⊕ (κ × ι))} (hClt : #C < t) :
    cB * (hammingNorm (F2.restrict C.toLeft (errQ Φ)) +
      mFlip cA β * hammingNorm (hgpHX H H *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight
        (errC Φ))) <
      cA * W := by
  have hcB : 0 < cB := lt_of_lt_of_le hcA hcAB
  have hcol : ∀ q, #(FlipDecoder.nbr (hgpHX H H) q) ≤ cB :=
    card_nbr_hgpHX_le (fun a => (hdegA a).le.trans hcAB) (fun b => (hdegB b).le)
  have ha := hammingNorm_res_errQ (Φ := Φ) C
  have hbC := hammingNorm_res_errC (Φ := Φ) C
  have hab : #(C ∩ Φ).toLeft + #(C ∩ Φ).toRight ≤ #C :=
    card_toLeft_add_card_toRight.trans_le (card_le_card inter_subset_left)
  have hsC : hammingNorm (hgpHX H H *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight (errC
    Φ)) ≤
      cB * #(C ∩ Φ).toLeft + #(C ∩ Φ).toRight := by
    refine (hammingNorm_add_le _ _).trans (Nat.add_le_add ?_ hbC.le)
    exact (FlipDecoder.hammingNorm_mulVec_le hcol _).trans (Nat.mul_le_mul_left cB ha.le)
  have h1 : cB * (1 + mFlip cA β * cB) * #C < cA * W := by
    have hpos : 0 < cB * (1 + mFlip cA β * cB) := Nat.mul_pos hcB (by omega)
    exact (Nat.mul_lt_mul_of_pos_left hClt hpos).trans_le ht
  have h2 := Nat.mul_le_mul_left (mFlip cA β) hsC
  have h3 := Nat.mul_le_mul_left (1 + mFlip cA β * cB) hab
  have h4 : #(C ∩ Φ).toLeft + mFlip cA β * (cB * #(C ∩ Φ).toLeft + #(C ∩ Φ).toRight) ≤
      (1 + mFlip cA β * cB) * (#(C ∩ Φ).toLeft + #(C ∩ Φ).toRight) := by
    have hcb1 : 1 ≤ cB := hcB
    have hm1 : mFlip cA β * #(C ∩ Φ).toRight ≤ mFlip cA β * cB * #(C ∩ Φ).toRight := by
      have := Nat.mul_le_mul_left (mFlip cA β) hcb1
      rw [mul_one] at this
      exact Nat.mul_le_mul_right _ this
    have hlin : (1 + mFlip cA β * cB) * (#(C ∩ Φ).toLeft + #(C ∩ Φ).toRight) =
        #(C ∩ Φ).toLeft + mFlip cA β * (cB * #(C ∩ Φ).toLeft) +
          (#(C ∩ Φ).toRight + mFlip cA β * cB * #(C ∩ Φ).toRight) := by ring
    have hlin2 : #(C ∩ Φ).toLeft + mFlip cA β * (cB * #(C ∩ Φ).toLeft + #(C ∩ Φ).toRight) =
        #(C ∩ Φ).toLeft + mFlip cA β * (cB * #(C ∩ Φ).toLeft) +
          mFlip cA β * #(C ∩ Φ).toRight := by ring
    omega
  have h5 : hammingNorm (F2.restrict C.toLeft (errQ Φ)) +
      mFlip cA β * hammingNorm (hgpHX H H *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight
        (errC Φ)) ≤
      (1 + mFlip cA β * cB) * #C := by omega
  have h6 := Nat.mul_le_mul_left cB h5
  rw [← mul_assoc] at h6
  exact lt_of_le_of_lt h6 h1

/-- **Percolation decoding for FGL Algorithm 3 at exact `δ < 1/16`, `0 < β < 1 - 16 δ`**
(toward Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Section 4, Theorem 30):
if `parClusterGraph (hgpHX H H) (gen H) N` has no connected set of size `≥ t` containing a
`1 / (1 + mFlip cA β * cB)` fraction of faults and `cB (1 + mFlip cA β * cB) t ≤ cA W`,
then every maximal parallel run of `n > log_{1/η} |σ₀|` sweeps leaves `|σ_final| ≤ c_th |D|` and
residual within `2 (c_th + 1) / (cA (1 - 8 δ)) |D|` of `stab H`, with no upper bound on total
fault weight. -/
theorem decodes_parallel_of_noFracCluster [Fintype γ] {W b t : ℕ}
    {colour : ι × κ → γ} {N : ι × κ → Finset (κ × ι)}
    (hc : IsParColoring (hgpHX H H) (gen H) colour N)
    (hb : ∀ g, #(N g) ≤ b) (hb0 : 0 < b) (hχ : 0 < Fintype.card γ)
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W)
    {c_th η : ℝ} (hc_th : 0 < c_th)
    (hη : 1 - β * ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) /
      ((1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card γ : ℝ) *
        (b : ℝ) * c_th) ≤ η)
    (hη0 : 0 < η) (hη1 : η < 1)
    {cyc : List γ} (hcyc : ∀ a, a ∈ cyc)
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W)
    {Φ : Finset (Qb κ ι ⊕ (κ × ι))}
    (hno : NoFracPar (hgpHX H H) (gen H) N (1 + mFlip cA β * cB) t Φ)
    {n : ℕ} (hn : Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)) < n)
    {Ls : List (List (Qb κ ι → F2))}
    (hrun : FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ)
      (List.replicate n cyc).flatten Ls) :
    (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ + hgpHX H H *ᵥ Ls.flatten.sum) : ℝ) ≤
        c_th * hammingNorm (errC Φ) ∧
      ∃ y ∈ stab H,
        (1 - 8 * δ) * cA / 2 * (hammingNorm (errQ Φ + Ls.flatten.sum + y) : ℝ) ≤
          (c_th + 1) * hammingNorm (errC Φ) := by
  classical
  set Γ := parClusterGraph (hgpHX H H) (gen H) N
  set L := Ls.flatten
  set X := supp Φ L
  have hseq : FGLRun H cA β (hgpHX H H *ᵥ errQ Φ + errC Φ) L := hrun.fglRun
  have hLX : ∀ F ∈ L, ∀ q, F q ≠ 0 → (.inl q : Qb κ ι ⊕ (κ × ι)) ∈ X := fun F hF q hq =>
    inl_mem_supp.2 (Or.inr ⟨F, hF, hq⟩)
  suffices hsub : ∀ Y : Finset (Qb κ ι ⊕ (κ × ι)), Sep Γ X Y →
      (hammingNorm (hgpHX H H *ᵥ F2.restrict Y.toLeft (errQ Φ) + F2.restrict Y.toRight (errC Φ) +
          hgpHX H H *ᵥ (L.filter (PY Y)).sum) : ℝ) ≤ c_th * #(Y ∩ Φ).toRight ∧
      ∃ y ∈ stab H, (1 - 8 * δ) * cA / 2 *
          (hammingNorm (F2.restrict Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + y) : ℝ) ≤
        (c_th + 1) * #(Y ∩ Φ).toRight by
    have hX := hsub X (sep_self X)
    have hΦ : Φ ⊆ X := subset_supp Φ L
    have heqQ : F2.restrict X.toLeft (errQ Φ) = errQ Φ := by
      refine res_eq_self fun q hq => ?_
      have hqΦ : q ∈ Φ.toLeft := by by_contra h; simp [errQ, h] at hq
      exact mem_toLeft.2 (hΦ (mem_toLeft.1 hqΦ))
    have heqC : F2.restrict X.toRight (errC Φ) = errC Φ := by
      refine res_eq_self fun k hk => ?_
      have hkΦ : k ∈ Φ.toRight := by by_contra h; simp [errC, h] at hk
      exact mem_toRight.2 (hΦ (mem_toRight.1 hkΦ))
    have hfilt : L.filter (PY X) = L := by
      refine List.filter_eq_self.2 fun F hF => ?_
      have hF0 := (hseq.small F hF).1
      obtain ⟨q, hq⟩ : ∃ q, F q ≠ 0 := by
        by_contra h; push Not at h; exact hF0 (funext h)
      exact decide_eq_true ⟨q, mem_toLeft.2 (hLX F hF q hq), hq⟩
    have hcardC : #(X ∩ Φ).toRight = hammingNorm (errC Φ) := by
      have h := hammingNorm_res_errC (Φ := Φ) X
      rw [heqC] at h
      exact h.symm
    rw [heqQ, heqC, hfilt, hcardC] at hX
    exact hX
  intro Y
  induction hcard : #Y using Nat.strong_induction_on generalizing Y with
  | _ mY ih =>
    intro hY
    rcases Y.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · have hfilt0 : L.filter (PY (∅ : Finset (Qb κ ι ⊕ (κ × ι)))) = [] :=
        List.filter_eq_nil_iff.2 fun F _ => by simp [PY]
      have hresQ0 : F2.restrict (∅ : Finset (Qb κ ι ⊕ (κ × ι))).toLeft (errQ Φ) = 0 := by
        funext q; simp [F2.restrict]
      have hresC0 : F2.restrict (∅ : Finset (Qb κ ι ⊕ (κ × ι))).toRight (errC Φ) = 0 := by
        funext k; simp [F2.restrict]
      refine ⟨by simp only [hfilt0, hresQ0, hresC0, List.sum_nil, mulVec_zero, add_zero,
        hammingNorm_zero, Nat.cast_zero, empty_inter]; positivity,
        0, (stab H).zero_mem, by simp only [hfilt0, hresQ0, List.sum_nil, add_zero,
        hammingNorm_zero, Nat.cast_zero, mul_zero, empty_inter]; positivity⟩
    set C := componentOf Γ X u
    have hCsep : Sep Γ X C := sep_componentOf X u
    have hCY : C ⊆ Y := hY.componentOf_subset hu
    have hCcl : Sep (clusterGraph (hgpHX H H) (gen H)) X C := hCsep.of_parClusterGraph
    have hCconn : Γ.IsConnectedFinset C := isConnectedFinset_componentOf (hY.1 hu)
    have hCfrac : #C ≤ (1 + mFlip cA β * cB) * #(C ∩ Φ) :=
      FGL.card_le_of_sep (fun a => (hdegA a).le.trans hcAB) (fun b => (hdegB b).le)
        hcA (lt_of_lt_of_le hcA hcAB) hβ0 hCcl hseq
    have hClt : #C < t := by
      by_contra hge
      exact absurd (hno C (by omega) hCconn) (not_lt.2 hCfrac)
    have hCL : FGLMaxRun H cA β colour (F2.restrict (nbhd (hgpHX H H) C) (hgpHX H H *ᵥ errQ Φ +
      errC Φ))
        (List.replicate n cyc).flatten (Ls.map fun R => R.filter (PY C)) :=
      hrun.restrict_parClusterGraph hc hcA hβ0 hCsep hLX (hP hCcl hseq.small) (hnP hCcl)
    have h0C : F2.restrict (nbhd (hgpHX H H) C) (hgpHX H H *ᵥ errQ Φ + errC Φ) =
        hgpHX H H *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight (errC Φ) := by
      conv_lhs => rw [← res_add_res_compl C.toLeft (errQ Φ)]
      rw [mulVec_add, res_add, res_add, res_eq_self heR, res_eq_zero (heRc hCcl), add_zero,
        res_nbhd_errC hCcl]
    rw [h0C] at hCL
    have hsmallC := component_small_of_lt hdegA hdegB hcA hcAB ht (Φ := Φ) hClt
    have hle_sig : hammingNorm (hgpHX H H *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight
      (errC Φ)) ≤
        hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ) := by
      rw [← h0C]; exact hammingNorm_res_le _ _
    have hnC := logb_inv_le_of_le hη0 hη1 hle_sig hn
    have hresC := hCL.round_of_expansion hc hb hb0 hχ hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB
      hc_th hη hη0 hη1 hcyc hsmallC hnC
    rw [flatten_map_filter, hammingNorm_res_errC] at hresC
    set Y' := Y \ C
    have hY'sep : Sep Γ X Y' := hY.sdiff hCsep
    have hdisj : Disjoint C Y' := disjoint_sdiff_self_right
    have hunion : C ∪ Y' = Y := union_sdiff_of_subset hCY
    have huC : u ∈ C := self_mem_componentOf (hY.1 hu)
    have hcardY' : #Y' < mY := by
      rw [← hcard, ← hunion, card_union_of_disjoint hdisj]
      have : 0 < #C := card_pos.2 ⟨u, huC⟩
      omega
    obtain ⟨hih_sig, y', hy'S, hih_res⟩ := ih #Y' hcardY' Y' rfl hY'sep
    obtain ⟨hC_sig, yC, hyCS, hC_res⟩ := hresC
    have htoLeft : C.toLeft ∪ Y'.toLeft = Y.toLeft := by rw [← toLeft_union, hunion]
    have htoRight : C.toRight ∪ Y'.toRight = Y.toRight := by rw [← toRight_union, hunion]
    have hdisjL : Disjoint C.toLeft Y'.toLeft :=
      disjoint_left.2 fun q hq1 hq2 => disjoint_left.1 hdisj (mem_toLeft.1 hq1) (mem_toLeft.1 hq2)
    have hdisjR : Disjoint C.toRight Y'.toRight :=
      disjoint_left.2 fun k hk1 hk2 => disjoint_left.1 hdisj (mem_toRight.1 hk1) (mem_toRight.1 hk2)
    have hresQ_eq : F2.restrict Y.toLeft (errQ Φ) = F2.restrict C.toLeft (errQ Φ) + F2.restrict
      Y'.toLeft (errQ Φ) := by
      rw [← htoLeft, res_union hdisjL]
    have hresC_eq : F2.restrict Y.toRight (errC Φ) = F2.restrict C.toRight (errC Φ) + F2.restrict
      Y'.toRight (errC Φ) := by
      rw [← htoRight, res_union hdisjR]
    have hfilt_eq : (L.filter (PY Y)).sum = (L.filter (PY C)).sum + (L.filter (PY Y')).sum :=
      sum_filter_PY_union hdisj htoLeft hCcl hseq.small hLX
    have hcardR : #(Y ∩ Φ).toRight = #(C ∩ Φ).toRight + #(Y' ∩ Φ).toRight := by
      have h1 : (Y ∩ Φ).toRight = (C ∩ Φ).toRight ∪ (Y' ∩ Φ).toRight := by
        rw [← hunion, union_inter_distrib_right, toRight_union]
      rw [h1, card_union_of_disjoint]
      refine disjoint_left.2 fun k hk1 hk2 => ?_
      exact disjoint_left.1 hdisj (mem_inter.1 (mem_toRight.1 hk1)).1
        (mem_inter.1 (mem_toRight.1 hk2)).1
    refine ⟨?_, yC + y', (stab H).add_mem hyCS hy'S, ?_⟩
    · have hadd_sig : hgpHX H H *ᵥ F2.restrict Y.toLeft (errQ Φ) + F2.restrict Y.toRight (errC Φ) +
          hgpHX H H *ᵥ (L.filter (PY Y)).sum =
          (hgpHX H H *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight (errC Φ) +
            hgpHX H H *ᵥ (L.filter (PY C)).sum) +
          (hgpHX H H *ᵥ F2.restrict Y'.toLeft (errQ Φ) + F2.restrict Y'.toRight (errC Φ) +
            hgpHX H H *ᵥ (L.filter (PY Y')).sum) := by
        rw [hresQ_eq, hresC_eq, hfilt_eq, mulVec_add, mulVec_add]
        abel
      have htri : (hammingNorm (hgpHX H H *ᵥ F2.restrict Y.toLeft (errQ Φ) + F2.restrict Y.toRight
        (errC Φ) +
            hgpHX H H *ᵥ (L.filter (PY Y)).sum) : ℝ) ≤
          (hammingNorm (hgpHX H H *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight (errC Φ)
            +
            hgpHX H H *ᵥ (L.filter (PY C)).sum) : ℝ) +
          (hammingNorm (hgpHX H H *ᵥ F2.restrict Y'.toLeft (errQ Φ) + F2.restrict Y'.toRight (errC
            Φ) +
            hgpHX H H *ᵥ (L.filter (PY Y')).sum) : ℝ) := by
        rw [hadd_sig]; exact_mod_cast hammingNorm_add_le _ _
      rw [hcardR, Nat.cast_add]; linarith
    · have hadd_res : F2.restrict Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + (yC + y') =
          (F2.restrict C.toLeft (errQ Φ) + (L.filter (PY C)).sum + yC) +
          (F2.restrict Y'.toLeft (errQ Φ) + (L.filter (PY Y')).sum + y') := by
        rw [hresQ_eq, hfilt_eq]; abel
      have htri : (hammingNorm (F2.restrict Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + (yC + y'))
        : ℝ) ≤
          (hammingNorm (F2.restrict C.toLeft (errQ Φ) + (L.filter (PY C)).sum + yC) : ℝ) +
          (hammingNorm (F2.restrict Y'.toLeft (errQ Φ) + (L.filter (PY Y')).sum + y') : ℝ) := by
        rw [hadd_res]; exact_mod_cast hammingNorm_add_le _ _
      have hcoef : (0 : ℝ) ≤ (1 - 8 * δ) * cA / 2 := by
        have : (0 : ℝ) ≤ 1 - 8 * δ := by linarith
        positivity
      have hmul := mul_le_mul_of_nonneg_left htri hcoef
      rw [hcardR, Nat.cast_add]; linarith

/-! ### Exponential failure probability bound at exact `δ < 1/16`, `0 < β < 1 - 16 δ` -/

/-- Failure event of the `O(log |σ₀|)`-sweep FGL Algorithm 3 parallel decoder on fault set `Φ`. -/
def FailsParallel (H : Matrix κ ι F2) (cA : ℕ) (δ β : ℝ) (colour : ι × κ → γ)
    (c_th η : ℝ) (cyc : List γ) (Φ : Finset (Qb κ ι ⊕ (κ × ι))) : Prop :=
  ∃ (n : ℕ) (Ls : List (List (Qb κ ι → F2))),
    Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)) < n ∧
    FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ) (List.replicate n cyc).flatten Ls ∧
    ¬ ((hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ + hgpHX H H *ᵥ Ls.flatten.sum) : ℝ) ≤
        c_th * hammingNorm (errC Φ) ∧
      ∃ y ∈ stab H,
        (1 - 8 * δ) * cA / 2 * (hammingNorm (errQ Φ + Ls.flatten.sum + y) : ℝ) ≤
          (c_th + 1) * hammingNorm (errC Φ))

noncomputable instance (H : Matrix κ ι F2) (cA : ℕ) (δ β : ℝ) (colour : ι × κ → γ)
    (c_th η : ℝ) (cyc : List γ) :
    DecidablePred (FailsParallel H cA δ β colour c_th η cyc) := Classical.decPred _

/-- **Percolation threshold for FGL Algorithm 3 at exact `δ < 1/16`, `0 < β < 1 - 16 δ`**
(toward Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Section 4, Theorem 30).
Under local stochastic noise `IsLocalStochastic w (fun _ => p)` with
`p ≤ q ^ (1 + mFlip cA β * cB)`, `2 e Δ_par(cA, cB) q < 1`, and
`cB (1 + mFlip cA β * cB) t ≤ cA W`, the probability that `n > log_{1/η} |σ₀|` sweeps of FGL
Algorithm 3 fail to leave `|σ_final| ≤ c_th |D|` and residual within
`2 (c_th + 1) / (cA (1 - 8 δ)) |D|` of `stab H` is exponentially small in `t`. -/
theorem prob_fails_parallel_le [Fintype γ] {W t : ℕ}
    {colour : ι × κ → γ}
    (hc : IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H))
    (hχ : 0 < Fintype.card γ)
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W)
    {c_th η p q : ℝ} (hc_th : 0 < c_th)
    (hη : 1 - β * ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) /
      ((1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card γ : ℝ) *
        ((cA * cB : ℕ) : ℝ) * c_th) ≤ η)
    (hη0 : 0 < η) (hη1 : η < 1)
    {cyc : List γ} (hcyc : ∀ a, a ∈ cyc)
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W) (ht0 : 1 ≤ t)
    {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ}
    (hls : IsLocalStochastic w (fun _ => p))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ (1 + mFlip cA β * cB))
    (hr : 2 * Real.exp 1 * parClusterDeg cA cB * q < 1) :
    ∑ Φ with FailsParallel H cA δ β colour c_th η cyc Φ, w Φ ≤
      (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) / (Real.exp 1 * parClusterDeg cA cB) *
        (2 * Real.exp 1 * parClusterDeg cA cB * q) ^ t /
          (1 - 2 * Real.exp 1 * parClusterDeg cA cB * q) := by
  classical
  have hcB : 0 < cB := lt_of_lt_of_le hcA hcAB
  have hb0 : 0 < cA * cB := Nat.mul_pos hcA hcB
  have hM : 1 ≤ 1 + mFlip cA β * cB := by omega
  have hΔG : 1 ≤ parClusterDeg cA cB := by
    unfold parClusterDeg
    have : 1 ≤ (cA + cB) * (cA + cB) := by nlinarith
    omega
  have hdeg := card_neighborFinset_parClusterGraph_hgp_le (H := H)
    (fun a => (hdegA a).le) (fun b => (hdegB b).le)
  have h1 : ∑ Φ with FailsParallel H cA δ β colour c_th η cyc Φ, w Φ ≤
      ∑ Φ with ¬ NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
        (1 + mFlip cA β * cB) t Φ, w Φ := by
    refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => hls.nonneg _
    simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
    intro hno
    obtain ⟨n, Ls, hn, hrun, hbad⟩ := hΦ
    exact hbad (decodes_parallel_of_noFracCluster hc
      (fun g => by
        rw [hgpSyndromeNbhd, card_product]
        exact Nat.mul_le_mul (hdegA g.1).le (hdegB g.2).le)
      hb0 hχ hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB hc_th hη hη0 hη1 hcyc ht hno hn hrun)
  have h2 := SimpleGraph.prob_exists_fracFaulty_connected_le
    (parClusterGraph (hgpHX H H) (gen H) (hgpSyndromeNbhd H)) hM hdeg hΔG ht0
    (hls.mono fun _ => hpq) (pow_nonneg hq0 _) hq0 hq1 le_rfl hr
  refine h1.trans (le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_)
    fun _ _ _ => hls.nonneg _) h2)
  simp only [mem_filter, mem_univ, true_and, NoFracPar, not_forall, not_lt] at hΦ ⊢
  obtain ⟨C, h1C, h2C, h3C⟩ := hΦ
  exact ⟨C, h1C, h2C, h3C⟩

/-- **Unconditional parallel single-shot percolation for expanding HGP codes at exact `δ < 1/16`,
`0 < β < 1 - 16 δ`** (toward Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Section 4,
Theorem 30): packages the explicit `χ = (cA * cB)² + 1` colouring, contraction factor `0 < η < 1`,
threshold `c_th > 0`, and exponential percolation bound under local stochastic noise. -/
theorem exists_parallel_percolation_of_expansion {W : ℕ}
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W) :
    ∃ (colour : ι × κ → Fin ((cA * cB) ^ 2 + 1)) (c_th η : ℝ),
      0 < c_th ∧ 0 < η ∧ η < 1 ∧
      IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H) ∧
      ∀ {t : ℕ} {p q : ℝ} {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ},
        cB * (1 + mFlip cA β * cB) * t ≤ cA * W → 1 ≤ t →
        IsLocalStochastic w (fun _ => p) → 0 ≤ q → q ≤ 1 →
        p ≤ q ^ (1 + mFlip cA β * cB) →
        2 * Real.exp 1 * parClusterDeg cA cB * q < 1 →
        ∑ Φ with FailsParallel H cA δ β colour c_th η
            (List.finRange ((cA * cB) ^ 2 + 1)) Φ, w Φ ≤
          (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) / (Real.exp 1 * parClusterDeg cA cB) *
            (2 * Real.exp 1 * parClusterDeg cA cB * q) ^ t /
              (1 - 2 * Real.exp 1 * parClusterDeg cA cB * q) := by
  have hcB : 0 < cB := lt_of_lt_of_le hcA hcAB
  obtain ⟨colour, hcol, -, -⟩ :=
    exists_isParColoring_hgp (fun a => (hdegA a).le) (fun b => (hdegB b).le)
  set c_th : ℝ := 2 + 2 * (1 - 8 * δ) / (1 - 16 * δ - β)
  have h16 : 0 < 1 - 16 * δ - β := by linarith
  have h8 : 0 < 1 - 8 * δ := by linarith
  have hc_th_pos : 0 < c_th := by positivity
  let χ : ℕ := (cA * cB) ^ 2 + 1
  let b : ℕ := cA * cB
  have hb0 : 0 < b := Nat.mul_pos hcA hcB
  have hχ0 : 0 < Fintype.card (Fin χ) := by simp [χ]
  set num : ℝ := β * ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ))
  set den : ℝ := (1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) *
    (Fintype.card (Fin χ) : ℝ) * (b : ℝ) * c_th
  have hnum_eq : num = β * (1 - 16 * δ - β) := by
    simp only [num, c_th]; field_simp [h16.ne']; ring
  have hnum_pos : 0 < num := by rw [hnum_eq]; exact mul_pos hβ0 h16
  have hden_pos : 0 < den := by
    have h1β : 0 < 1 - β := by linarith
    have hcAB_pos : (0 : ℝ) < (cA + cB : ℕ) := by exact_mod_cast Nat.add_pos_left hcA cB
    have hχ' : (0 : ℝ) < Fintype.card (Fin χ) := by exact_mod_cast hχ0
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
    positivity
  have hnum_lt_den : num < den := by
    rw [hnum_eq]
    have h3 : (2 : ℝ) ≤ ((cA + cB : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ cA + cB by omega)
    have h4 : (2 : ℝ) ≤ (Fintype.card (Fin χ) : ℝ) := by
      simp only [Fintype.card_fin, χ]
      have : 1 ≤ (cA * cB) ^ 2 := Nat.one_le_pow 2 (cA * cB) hb0
      exact_mod_cast (show 2 ≤ (cA * cB) ^ 2 + 1 by omega)
    have h5 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb0
    have h7 : β * (1 - 16 * δ - β) < (1 - 8 * δ) * 1 := by nlinarith
    have h8' : (1 - β) * c_th > 1 := by
      have hcth_ge : 2 + 2 / (1 - β) ≤ c_th := by
        simp only [c_th]
        have hfrac : 1 / (1 - β) ≤ (1 - 8 * δ) / (1 - 16 * δ - β) := by
          rw [div_le_div_iff₀ (by linarith) h16]; nlinarith
        have h2a : 2 * (1 / (1 - β)) = 2 / (1 - β) := by ring
        have h2b : 2 * ((1 - 8 * δ) / (1 - 16 * δ - β)) =
            2 * (1 - 8 * δ) / (1 - 16 * δ - β) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hcth_ge (show (0 : ℝ) ≤ 1 - β by linarith)
      have hsimp : (1 - β) * (2 + 2 / (1 - β)) = 2 * (1 - β) + 2 := by
        field_simp [(show (1 : ℝ) - β ≠ 0 by linarith)]
      linarith
    have hprod : (4 : ℝ) ≤ ((cA + cB : ℕ) : ℝ) * (Fintype.card (Fin χ) : ℝ) * (b : ℝ) := by
      calc (4 : ℝ) = 2 * 2 * 1 := by norm_num
        _ ≤ ((cA + cB : ℕ) : ℝ) * (Fintype.card (Fin χ) : ℝ) * (b : ℝ) := by gcongr
    have hbig : (1 : ℝ) < (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card (Fin χ) : ℝ) *
        (b : ℝ) * c_th := by
      have heq : (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card (Fin χ) : ℝ) * (b : ℝ) * c_th =
          ((1 - β) * c_th) * (((cA + cB : ℕ) : ℝ) * (Fintype.card (Fin χ) : ℝ) * (b : ℝ)) := by
        ring
      rw [heq]; nlinarith
    calc β * (1 - 16 * δ - β)
        < (1 - 8 * δ) * 1 := h7
      _ < (1 - 8 * δ) * ((1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card (Fin χ) : ℝ) *
            (b : ℝ) * c_th) := mul_lt_mul_of_pos_left hbig h8
      _ = den := by ring
  set η : ℝ := 1 - num / den
  have hη0 : 0 < η := by
    simp only [η]; have : num / den < 1 := (div_lt_one hden_pos).2 hnum_lt_den; linarith
  have hη1 : η < 1 := by
    simp only [η]; have : 0 < num / den := div_pos hnum_pos hden_pos; linarith
  refine ⟨colour, c_th, η, hc_th_pos, hη0, hη1, hcol,
    fun ht ht0 hls hq0 hq1 hpq hr => ?_⟩
  exact prob_fails_parallel_le hcol hχ0 hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB hc_th_pos le_rfl
    hη0 hη1 (fun a => List.mem_finRange a) ht ht0 hls hq0 hq1 hpq hr

end FGL

end HGPSSF
