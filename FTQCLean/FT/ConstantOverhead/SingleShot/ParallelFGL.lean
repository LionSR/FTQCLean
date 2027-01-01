/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.SingleShot.FGLTheorem13
import FTQCLean.FT.ConstantOverhead.SingleShot.ParallelHGP

/-!
# Parallel single-shot decoding (FGL Section 4) at exact `δ < 1/16`, `0 < β < 1 - 16 δ`

This module formalizes Fawzi–Grospellier–Leverrier (arXiv:1808.03821, Section 4: Algorithm 3,
Lemma 28, Lemma 32, and Lemma 33) at the paper's **exact** expansion and threshold parameters
`δ < 1/16` and `0 < β < 1 - 16 δ` (removing both the `β = 1/2` restriction of
`FTQCLean/Classical/LDPC/SingleShotRounds.lean` and the `39/40`-unique-neighbour expansion
restriction of `FTQCLean/FT/ConstantOverhead/SingleShot/ParallelHGP.lean`), and discharging the mass
hypothesis unconditionally from `HGPSSF.FGL.proposition14_of_expansion` while repairing the
multi-flip-per-generator slip of FGL Lemma 32 (`docs/paper-gaps/fgl18_parallel_rounds.tex`).

## Main definitions

* `HGPSSF.FGL.FGLParAdm`: a parallel round of FGL Algorithm 3 at arbitrary `β`, consisting of
  `Valid H cA β s` flips with pairwise disjoint syndromes.
* `HGPSSF.FGL.FGLMaxRound`, `HGPSSF.FGL.FGLMaxRun`: maximal parallel rounds and multi-sweep runs
  of FGL Algorithm 3 along a list of colours.

## Main statements

* `HGPSSF.FGL.FGLParAdm.fglRun`: a parallel round is a sequential `FGLRun` (Remark `rq:eq algo`).
* `HGPSSF.FGL.exists_fglMaxRound`, `HGPSSF.FGL.exists_fglMaxRun`: maximal parallel rounds and runs
  exist for every parallel colouring.
* `HGPSSF.FGL.FGLMaxRun.card_le`: the counting step of FGL Lemma 32 at arbitrary `β > 0`:
  `β |A| + |σ_end| ≤ |σ₀|`.
* `HGPSSF.FGL.exists_fglMass_of_expansion`: discharges the per-generator, single-colour mass lower
  bound unconditionally from `HGPSSF.FGL.proposition14_of_expansion` at exact `δ < 1/16`,
  `0 < β < 1 - 16 δ` (losing only the `1 / ((cA + cB) χ)` factor that repairs Lemma 32's
  multi-flip-per-generator slip).
* `HGPSSF.FGL.FGLMaxRun.contract_of_expansion`: FGL Lemma 32 (`|σ_{i+χ}| ≤ η |σ_i|`).
* `HGPSSF.FGL.FGLMaxRun.round_of_expansion` and `HGPSSF.FGL.exists_parallel_fgl_of_expansion`:
  unconditional `O(log |σ₀|)`-sweep parallel single-shot decoding at exact `δ < 1/16`,
  `0 < β < 1 - 16 δ`, leaving `|σ_final| ≤ c_th |D|` and residual within
  `2 (c_th + 1) / (cA (1 - 8 δ)) |D|` of `stab H`.

## Not formalized

Local-stochastic residual witnesses for arbitrary subsets of a non-terminal `O(log |σ₀|)`-sweep
parallel run (FGL Theorem 30 / Lemma `np small witness` for subsets) remain open; whole-residual
percolation for `β = 1/2` is in `FTQCLean/FT/ConstantOverhead/SingleShot/ParallelPercolation.lean`.
-/

open Finset Matrix SingleShot

namespace HGPSSF

namespace FGL

variable {κ ι γ : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {H : Matrix κ ι F2} {cA cB : ℕ} {δ β : ℝ}

/-! ### Basic bounds along `FGLRun` -/

/-- Every valid flip for `cA > 0` has a nonzero syndrome. -/
theorem Valid.exists_mulVec_ne_zero (hcA : 0 < cA) {s : κ × ι → F2} {F : Qb κ ι → F2}
    (hF : Valid H cA β s F) : ∃ k, (hgpHX H H *ᵥ F) k ≠ 0 := by
  obtain ⟨a, b, P, Q, -, -, hne, rfl, h1, -⟩ := hF
  have hpos : 0 < hammingNorm (hgpHX H H *ᵥ flipVec a b P Q) := by
    have : 0 < cA * (#P + #Q) := Nat.mul_pos hcA hne
    omega
  by_contra h0
  push Not at h0
  have hz : hgpHX H H *ᵥ flipVec a b P Q = 0 := funext h0
  rw [hz, hammingNorm_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Along any `FGLRun`, `β |σ(L.sum)| + |s + σ(L.sum)| ≤ |s|`. -/
theorem FGLRun.mul_hammingNorm_sum_le (hβ0 : 0 < β) {s : κ × ι → F2} {L : List (Qb κ ι → F2)}
    (h : FGLRun H cA β s L) :
    β * (hammingNorm (hgpHX H H *ᵥ L.sum) : ℝ) +
        (hammingNorm (s + hgpHX H H *ᵥ L.sum) : ℝ) ≤ (hammingNorm s : ℝ) := by
  induction h with
  | nil s => simp
  | @cons s F L hF _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hdrop⟩ := hF
    have htri : (hammingNorm (hgpHX H H *ᵥ (F :: L).sum) : ℝ) ≤
        (hammingNorm (hgpHX H H *ᵥ F) : ℝ) + (hammingNorm (hgpHX H H *ᵥ L.sum) : ℝ) := by
      rw [List.sum_cons, mulVec_add]
      exact_mod_cast hammingNorm_add_le _ _
    have hsum : s + hgpHX H H *ᵥ (F :: L).sum = s + hgpHX H H *ᵥ F + hgpHX H H *ᵥ L.sum := by
      rw [List.sum_cons, mulVec_add, add_assoc]
    rw [hsum]
    have hmul := mul_le_mul_of_nonneg_left htri hβ0.le
    linarith

/-- Along any `FGLRun`, the syndrome weight never increases. -/
theorem FGLRun.hammingNorm_le (hβ0 : 0 < β) {s : κ × ι → F2} {L : List (Qb κ ι → F2)}
    (h : FGLRun H cA β s L) :
    hammingNorm (s + hgpHX H H *ᵥ L.sum) ≤ hammingNorm s := by
  have h1 := h.mul_hammingNorm_sum_le hβ0
  have h2 : (0 : ℝ) ≤ β * (hammingNorm (hgpHX H H *ᵥ L.sum) : ℝ) := by positivity
  have h3 : (hammingNorm (s + hgpHX H H *ᵥ L.sum) : ℝ) ≤ (hammingNorm s : ℝ) := by linarith
  exact_mod_cast h3

/-- Strong weight-drop invariant along an `FGLRun`:
`(L.map hammingNorm).sum + mFlip cA β * |s_end| ≤ mFlip cA β * |s|`. -/
theorem FGLRun.sum_add_le_mFlip (hcA : 0 < cA) (hβ0 : 0 < β) {s : κ × ι → F2}
    {L : List (Qb κ ι → F2)} (h : FGLRun H cA β s L) :
    (L.map hammingNorm).sum + mFlip cA β * hammingNorm (s + hgpHX H H *ᵥ L.sum) ≤
      mFlip cA β * hammingNorm s := by
  have hstep : ((cA : ℝ) * β) * ((L.map hammingNorm).sum : ℕ) +
      2 * (hammingNorm (s + hgpHX H H *ᵥ L.sum) : ℝ) ≤ 2 * (hammingNorm s : ℝ) := by
    induction h with
    | nil s => simp
    | @cons s F L hF _ ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.sum_cons, mulVec_add,
        ← add_assoc] at ih ⊢
      have h1 : (cA : ℝ) * hammingNorm F ≤ 2 * hammingNorm (hgpHX H H *ᵥ F) := by
        exact_mod_cast hF.mul_hammingNorm_le
      obtain ⟨_, _, _, _, _, _, _, _, _, hdrop⟩ := hF
      have h2 : ((cA : ℝ) * β) * hammingNorm F ≤
          2 * ((hammingNorm s : ℝ) - hammingNorm (s + hgpHX H H *ᵥ F)) := by
        calc ((cA : ℝ) * β) * hammingNorm F
            = β * ((cA : ℝ) * hammingNorm F) := by ring
          _ ≤ β * (2 * hammingNorm (hgpHX H H *ᵥ F)) := mul_le_mul_of_nonneg_left h1 hβ0.le
          _ = 2 * (β * hammingNorm (hgpHX H H *ᵥ F)) := by ring
          _ ≤ 2 * ((hammingNorm s : ℝ) - hammingNorm (s + hgpHX H H *ᵥ F)) :=
              mul_le_mul_of_nonneg_left hdrop (by norm_num)
      linarith
  have hcA' : (0 : ℝ) < cA := by exact_mod_cast hcA
  have hden : 0 < (cA : ℝ) * β := mul_pos hcA' hβ0
  have hdiff : (0 : ℝ) ≤ (hammingNorm s : ℝ) - hammingNorm (s + hgpHX H H *ᵥ L.sum) := by
    have := h.hammingNorm_le hβ0
    have : (hammingNorm (s + hgpHX H H *ᵥ L.sum) : ℝ) ≤ (hammingNorm s : ℝ) := by
      exact_mod_cast this
    linarith
  have h2 : (((L.map hammingNorm).sum : ℕ) : ℝ) ≤
      (2 / ((cA : ℝ) * β)) * ((hammingNorm s : ℝ) - hammingNorm (s + hgpHX H H *ᵥ L.sum)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    linarith
  have h3 : 2 / ((cA : ℝ) * β) ≤ (mFlip cA β : ℝ) := Nat.le_ceil _
  have h4 : (((L.map hammingNorm).sum : ℕ) : ℝ) ≤
      (mFlip cA β : ℝ) * ((hammingNorm s : ℝ) - hammingNorm (s + hgpHX H H *ᵥ L.sum)) :=
    h2.trans (mul_le_mul_of_nonneg_right h3 hdiff)
  have h5 : (((L.map hammingNorm).sum +
      mFlip cA β * hammingNorm (s + hgpHX H H *ᵥ L.sum) : ℕ) : ℝ) ≤
      ((mFlip cA β * hammingNorm s : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    linarith
  exact_mod_cast h5

/-! ### Parallel rounds and maximal runs of FGL Algorithm 3 -/

variable (H cA β) in
/-- **A parallel round of FGL Algorithm 3** at arbitrary `β`: flips valid for the same syndrome
`s` with pairwise disjoint syndromes. -/
def FGLParAdm (s : κ × ι → F2) (L : List (Qb κ ι → F2)) : Prop :=
  (∀ F ∈ L, Valid H cA β s F) ∧
    L.Pairwise fun F F' => ∀ k, (hgpHX H H *ᵥ F) k ≠ 0 → (hgpHX H H *ᵥ F') k = 0

/-- **FGL Remark `rq:eq algo`**: a parallel round with pairwise disjoint syndromes is a sequential
`FGLRun`. -/
theorem FGLParAdm.fglRun {s : κ × ι → F2} {L : List (Qb κ ι → F2)}
    (h : FGLParAdm H cA β s L) : FGLRun H cA β s L := by
  induction L generalizing s with
  | nil => exact .nil s
  | cons F L ih =>
    rcases h with ⟨hmem, hpw⟩
    rw [List.pairwise_cons] at hpw
    have hF : Valid H cA β s F := hmem F List.mem_cons_self
    refine .cons hF (ih ⟨fun F' hF' => ?_, hpw.2⟩)
    have hV := hmem F' (List.mem_cons_of_mem _ hF')
    rw [valid_iff_ov] at hV ⊢
    rwa [ov_add_of_disjoint (hpw.1 F' hF')]

variable (H cA β) in
/-- **A maximal parallel round of colour `a`** (FGL Algorithm 3, lines 1021–1031): a parallel round
whose flips lie in generators of colour `a`, containing a flip inside `gen H g` for every generator
`g` of colour `a` that has a valid flip. -/
def FGLMaxRound (colour : ι × κ → γ) (a : γ) (s : κ × ι → F2) (L : List (Qb κ ι → F2)) : Prop :=
  FGLParAdm H cA β s L ∧
    (∀ F ∈ L, ∃ g, colour g = a ∧ ∀ q, F q ≠ 0 → q ∈ gen H g) ∧
    ∀ g, colour g = a → ∀ F, (∀ q, F q ≠ 0 → q ∈ gen H g) → Valid H cA β s F →
      ∃ F' ∈ L, ∀ q, F' q ≠ 0 → q ∈ gen H g

/-- **Maximal parallel rounds exist** for every parallel colouring of HGP generators. -/
theorem exists_fglMaxRound {colour : ι × κ → γ} {N : ι × κ → Finset (κ × ι)}
    (hc : IsParColoring (hgpHX H H) (gen H) colour N) (s : κ × ι → F2) (a : γ) :
    ∃ L, FGLMaxRound H cA β colour a s L := by
  classical
  let P : ι × κ → Prop := fun g => colour g = a ∧
    ∃ F : Qb κ ι → F2, (∀ q, F q ≠ 0 → q ∈ gen H g) ∧ Valid H cA β s F
  have hP : ∀ g, P g → ∃ F : Qb κ ι → F2, (∀ q, F q ≠ 0 → q ∈ gen H g) ∧ Valid H cA β s F :=
    fun _ hg => hg.2
  choose! pick hsupp hval using hP
  refine ⟨(univ.filter P).toList.map pick, ⟨fun F hF => ?_, ?_⟩, fun F hF => ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hF
    rw [mem_toList, mem_filter] at hg
    exact hval g hg.2
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {g₁ g₂} h₁ h₂ hne k hk => ?_) (nodup_toList _)
    rw [mem_toList, mem_filter] at h₁ h₂
    by_contra hk'
    exact disjoint_left.1 (hc.2 g₁ g₂ hne (h₁.2.1.trans h₂.2.1.symm))
      (hc.1 g₁ _ (hsupp g₁ h₁.2) k hk) (hc.1 g₂ _ (hsupp g₂ h₂.2) k hk')
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hF
    rw [mem_toList, mem_filter] at hg
    exact ⟨g, hg.2.1, hsupp g hg.2⟩
  · intro g hg F hF hFv
    have hPg : P g := ⟨hg, F, hF, hFv⟩
    exact ⟨pick g, List.mem_map.2 ⟨g, by simpa using hPg, rfl⟩, hsupp g hPg⟩

variable (H cA β) in
/-- **A run of FGL Algorithm 3 with the maximal rule** along a list of colours. -/
inductive FGLMaxRun (colour : ι × κ → γ) : (κ × ι → F2) → List γ → List (List (Qb κ ι → F2)) → Prop
  | nil (s : κ × ι → F2) : FGLMaxRun colour s [] []
  | cons (s : κ × ι → F2) (a : γ) (as : List γ) (L : List (Qb κ ι → F2))
      (Ls : List (List (Qb κ ι → F2)))
      (h : FGLMaxRound H cA β colour a s L)
      (hLs : FGLMaxRun colour (s + hgpHX H H *ᵥ L.sum) as Ls) :
      FGLMaxRun colour s (a :: as) (L :: Ls)

/-- A maximal run of FGL Algorithm 3 exists along every list of colours. -/
theorem exists_fglMaxRun {colour : ι × κ → γ} {N : ι × κ → Finset (κ × ι)}
    (hc : IsParColoring (hgpHX H H) (gen H) colour N) (s : κ × ι → F2) (as : List γ) :
    ∃ Ls, FGLMaxRun H cA β colour s as Ls := by
  induction as generalizing s with
  | nil => exact ⟨[], .nil s⟩
  | cons a as ih =>
    obtain ⟨L, hL⟩ := exists_fglMaxRound (cA := cA) (β := β) hc s a
    obtain ⟨Ls, hLs⟩ := ih (s + hgpHX H H *ᵥ L.sum)
    exact ⟨L :: Ls, .cons s a as L Ls hL hLs⟩

/-- Concatenation of two `FGLRun`s. -/
theorem FGLRun.append {s : κ × ι → F2} {L₁ L₂ : List (Qb κ ι → F2)}
    (h₁ : FGLRun H cA β s L₁) (h₂ : FGLRun H cA β (s + hgpHX H H *ᵥ L₁.sum) L₂) :
    FGLRun H cA β s (L₁ ++ L₂) := by
  induction h₁ with
  | nil s => simpa using h₂
  | cons hF _ ih =>
    refine .cons hF (ih ?_)
    simpa [List.sum_cons, mulVec_add, add_assoc] using h₂

/-- A maximal parallel run flattens to a sequential `FGLRun`. -/
theorem FGLMaxRun.fglRun {colour : ι × κ → γ} {s : κ × ι → F2} {as : List γ}
    {Ls : List (List (Qb κ ι → F2))} (h : FGLMaxRun H cA β colour s as Ls) :
    FGLRun H cA β s Ls.flatten := by
  induction h with
  | nil s => exact .nil s
  | cons s a as L Ls hL _ ih =>
    exact hL.1.fglRun.append ih

/-- Splitting a maximal parallel run across `as₁ ++ as₂`. -/
theorem FGLMaxRun.split {colour : ι × κ → γ} {s : κ × ι → F2} {as₁ as₂ : List γ}
    {Ls : List (List (Qb κ ι → F2))} (h : FGLMaxRun H cA β colour s (as₁ ++ as₂) Ls) :
    ∃ Ls₁ Ls₂, Ls = Ls₁ ++ Ls₂ ∧ FGLMaxRun H cA β colour s as₁ Ls₁ ∧
      FGLMaxRun H cA β colour (s + hgpHX H H *ᵥ Ls₁.flatten.sum) as₂ Ls₂ := by
  induction as₁ generalizing s Ls with
  | nil => exact ⟨[], Ls, rfl, .nil s, by simpa using h⟩
  | cons a as₁ ih =>
    cases h with
    | cons _ _ _ L Ls' hL hLs =>
      obtain ⟨Ls₁, Ls₂, rfl, h₁, h₂⟩ := ih hLs
      refine ⟨L :: Ls₁, Ls₂, rfl, .cons s a as₁ L Ls₁ hL h₁, ?_⟩
      simpa [List.flatten_cons, List.sum_append, mulVec_add, add_assoc] using h₂

/-! ### The counting step of FGL Lemma 32 at arbitrary `β > 0` -/

/-- **Counting step of FGL Lemma 32 at arbitrary `β > 0`** (arXiv:1808.03821, eqs. (eq3)–(eq5)):
if `A` is a set of generators of colour `a ∈ as`, each carrying a valid flip `pick g` for `s`,
then any maximal parallel run along `as` lowers the syndrome weight by at least `β |A|`. -/
theorem FGLMaxRun.card_le {colour : ι × κ → γ} {N : ι × κ → Finset (κ × ι)}
    (hc : IsParColoring (hgpHX H H) (gen H) colour N) (hcA : 0 < cA) (hβ0 : 0 < β)
    {s : κ × ι → F2} {as : List γ} {Ls : List (List (Qb κ ι → F2))}
    (h : FGLMaxRun H cA β colour s as Ls) {a : γ} (ha : a ∈ as)
    {A : Finset (ι × κ)} {pick : ι × κ → Qb κ ι → F2}
    (hA : ∀ g ∈ A, colour g = a ∧ (∀ q, pick g q ≠ 0 → q ∈ gen H g) ∧
      Valid H cA β s (pick g)) :
    β * (#A : ℝ) + (hammingNorm (s + hgpHX H H *ᵥ Ls.flatten.sum) : ℝ) ≤
      (hammingNorm s : ℝ) := by
  classical
  induction h generalizing A with
  | nil s => simp at ha
  | cons s a' as L Ls hL hLs ih =>
    have hdisj : ∀ g₁ ∈ A, ∀ g₂ ∈ A, g₁ ≠ g₂ → Disjoint (N g₁) (N g₂) := fun g₁ h₁ g₂ h₂ hne =>
      hc.2 g₁ g₂ hne ((hA g₁ h₁).1.trans (hA g₂ h₂).1.symm)
    have h0 := hL.1.fglRun.mul_hammingNorm_sum_le hβ0
    have h1 := hLs.fglRun.hammingNorm_le hβ0
    have h1' : (hammingNorm (s + hgpHX H H *ᵥ L.sum + hgpHX H H *ᵥ Ls.flatten.sum) : ℝ) ≤
        (hammingNorm (s + hgpHX H H *ᵥ L.sum) : ℝ) := by exact_mod_cast h1
    simp only [List.flatten_cons, List.sum_append, mulVec_add, ← add_assoc]
    by_cases haa : a' = a
    · subst haa
      have hcard : #A ≤ hammingNorm (hgpHX H H *ᵥ L.sum) := by
        refine card_le_hammingNorm_of_disjoint hdisj fun g hg => ?_
        obtain ⟨hcg, hsupp, hval⟩ := hA g hg
        obtain ⟨F', hF'L, hF'⟩ := hL.2.2 g hcg _ hsupp hval
        obtain ⟨k, hk⟩ := (hL.1.1 F' hF'L).exists_mulVec_ne_zero hcA
        exact ⟨k, hc.1 g F' hF' k hk, mulVec_sum_apply_ne_zero hL.1.2 hF'L hk⟩
      have hcard' : (#A : ℝ) ≤ (hammingNorm (hgpHX H H *ᵥ L.sum) : ℝ) := by exact_mod_cast hcard
      have hmul := mul_le_mul_of_nonneg_left hcard' hβ0.le
      linarith
    · have ha' : a ∈ as := by
        rcases List.mem_cons.1 ha with h | h
        · exact absurd h.symm haa
        · exact h
      set d := hgpHX H H *ᵥ L.sum
      let P : ι × κ → Prop := fun g => ∀ k, d k ≠ 0 → (hgpHX H H *ᵥ pick g) k = 0
      have hA₁ := ih ha' (A := A.filter P) fun g hg => by
        obtain ⟨hgA, hPg⟩ := mem_filter.1 hg
        obtain ⟨hcg, hsupp, hval⟩ := hA g hgA
        refine ⟨hcg, hsupp, ?_⟩
        rw [valid_iff_ov] at hval ⊢
        rwa [ov_add_of_disjoint hPg]
      have hA₂ : #(A.filter fun g => ¬ P g) ≤ hammingNorm d := by
        refine card_le_hammingNorm_of_disjoint
          (fun g₁ h₁ g₂ h₂ => hdisj g₁ (mem_filter.1 h₁).1 g₂ (mem_filter.1 h₂).1) fun g hg => ?_
        obtain ⟨hgA, hPg⟩ := mem_filter.1 hg
        simp only [P, not_forall] at hPg
        obtain ⟨k, hdk, hk⟩ := hPg
        exact ⟨k, hc.1 g _ (hA g hgA).2.1 k hk, hdk⟩
      have hA₂' : (#(A.filter fun g => ¬ P g) : ℝ) ≤ (hammingNorm d : ℝ) := by exact_mod_cast hA₂
      have hsplit : (#A : ℝ) = (#(A.filter P) : ℝ) + (#(A.filter fun g => ¬ P g) : ℝ) := by
        exact_mod_cast (card_filter_add_card_filter_not (s := A) P).symm
      have hmul := mul_le_mul_of_nonneg_left hA₂' hβ0.le
      rw [hsplit]
      linarith

/-! ### Unconditional FGL mass lemma from `proposition14_of_expansion` -/

/-- Pairwise disjoint nonempty flips each touching a set `S` number at most `#S`. -/
private theorem length_le_card_of_disjoint_support {Q : Type*}
    (M : List (Q → F2)) (S : Finset Q)
    (hpwM : M.Pairwise (fun F F' => ∀ q, F q ≠ 0 → F' q = 0))
    (hneM : ∀ F ∈ M, ∃ q ∈ S, F q ≠ 0) : M.length ≤ #S := by
  classical
  induction M generalizing S with
  | nil => simp
  | cons F M ih =>
    rw [List.pairwise_cons] at hpwM
    obtain ⟨q, hqS, hFq⟩ := hneM F List.mem_cons_self
    have hih := ih (S.erase q) hpwM.2 fun F' hF' => by
      obtain ⟨q', hq'S, hF'q'⟩ := hneM F' (List.mem_cons_of_mem _ hF')
      refine ⟨q', mem_erase.2 ⟨?_, hq'S⟩, hF'q'⟩
      rintro rfl
      exact hF'q' (hpwM.1 F' hF' q' hFq)
    have hcard : #(S.erase q) + 1 = #S := by rw [card_erase_add_one hqS]
    simp only [List.length_cons]
    omega

/-- **Unconditional single-colour, one-flip-per-generator mass lower bound at exact `δ < 1/16`,
`0 < β < 1 - 16 δ`** (discharging `FGL` Proposition 14 + pigeonhole over colours + per-generator
repair of Lemma 32's multi-flip-per-generator slip). -/
theorem exists_fglMass_of_expansion [Fintype γ] {W : ℕ}
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W)
    {colour : ι × κ → γ} (hχ : 0 < Fintype.card γ)
    {x : Qb κ ι → F2} (hsize : cB * hammingNorm x < cA * W) (D : κ × ι → F2) :
    ∃ (a : γ) (A : Finset (ι × κ)) (pick : ι × κ → Qb κ ι → F2),
      (∀ g ∈ A, colour g = a ∧ (∀ q, pick g q ≠ 0 → q ∈ gen H g) ∧
        Valid H cA β (hgpHX H H *ᵥ x + D) (pick g)) ∧
      (1 - 16 * δ - β) * (hammingNorm (hgpHX H H *ᵥ x) : ℝ) -
          2 * (1 - 8 * δ) * (ov D (hgpHX H H *ᵥ x) : ℝ) ≤
        ((1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card γ : ℝ)) *
          ∑ g ∈ A, (hammingNorm (hgpHX H H *ᵥ pick g) : ℝ) := by
  classical
  -- Pass to a `‖·‖`-reduced representative `R = x + y` with the same syndrome `σ_X(R) = σ_X(x)`.
  obtain ⟨y, hy, hred, hnw⟩ := exists_nred (H := H) cA cB x
  have hσR : hgpHX H H *ᵥ (x + y) = hgpHX H H *ᵥ x := by
    rw [mulVec_add, hgpHX_mulVec_of_mem_stab hy, add_zero]
  have hWR : hammingNorm (x + y) < W := by
    have h1 := mul_hammingNorm_le_nw hcAB (x + y)
    have h2 := nw_le_mul_hammingNorm hcAB x
    by_contra hge; push Not at hge
    have := Nat.mul_le_mul_left cA hge
    omega
  obtain ⟨L, hLval, hLpw, hLmass⟩ :=
    proposition14_of_expansion hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB hred hWR D
  rw [hσR] at hLval hLmass
  set s := hgpHX H H *ᵥ x + D
  -- Assign each flip `F ∈ L` to a generator `g` containing its support.
  have hex_gen : ∀ F ∈ L, ∃ g : ι × κ, ∀ q, F q ≠ 0 → q ∈ gen H g := fun F hF =>
    (hLval F hF).small.2
  cases hLcase : L with
  | nil =>
    rw [hLcase] at hLmass
    have hnonempty : Nonempty γ := Fintype.card_pos_iff.1 hχ
    refine ⟨Classical.arbitrary γ, ∅, fun _ => 0, fun _ h => by simp at h, ?_⟩
    simpa using hLmass
  | cons F₀ L' =>
    have hF₀ : F₀ ∈ L := hLcase ▸ List.mem_cons_self
    obtain ⟨g₀, _⟩ := hex_gen F₀ hF₀
    let owner' : (Qb κ ι → F2) → ι × κ := fun F =>
      if h : F ∈ L then (hex_gen F h).choose else g₀
    have howner_supp : ∀ F ∈ L, ∀ q, F q ≠ 0 → q ∈ gen H (owner' F) := fun F hF => by
      simp only [owner', hF, ↓reduceDIte]
      exact (hex_gen F hF).choose_spec
    let bucket : ι × κ → List (Qb κ ι → F2) := fun g => L.filter (fun F => decide (owner' F = g))
    let active : Finset (ι × κ) := univ.filter fun g => (bucket g).length ≠ 0
    have hbucket_sub : ∀ g, ∀ F ∈ bucket g, F ∈ L ∧ owner' F = g := by
      intro g F hF
      obtain ⟨hFL, hFg⟩ := List.mem_filter.1 hF
      exact ⟨hFL, of_decide_eq_true hFg⟩
    have hbucket_len : ∀ g, (bucket g).length ≤ cA + cB := by
      intro g
      have hpw_g : (bucket g).Pairwise (fun F F' => ∀ q, F q ≠ 0 → F' q = 0) :=
        hLpw.filter _
      have hne_g : ∀ F ∈ bucket g, ∃ q ∈ gen H g, F q ≠ 0 := by
        intro F hF
        obtain ⟨hFL, rfl⟩ := hbucket_sub g F hF
        have hF0 := (hLval F hFL).small.1
        obtain ⟨q, hq⟩ : ∃ q, F q ≠ 0 := by
          by_contra hall; push Not at hall; exact hF0 (funext hall)
        exact ⟨q, howner_supp F hFL q hq, hq⟩
      exact (length_le_card_of_disjoint_support (bucket g) (gen H g) hpw_g hne_g).trans
        (card_gen_le_add H g |>.trans (Nat.add_le_add (hdegA g.1).le (hdegB g.2).le))
    -- Pick the flip of maximum syndrome weight in each active generator bucket.
    have hex_max : ∀ g ∈ active, ∃ F ∈ bucket g,
        ∀ F' ∈ bucket g, hammingNorm (hgpHX H H *ᵥ F') ≤ hammingNorm (hgpHX H H *ᵥ F) := by
      intro g hg
      have hne : (bucket g).toFinset.Nonempty := by
        have hlen : (bucket g).length ≠ 0 := (mem_filter.1 hg).2
        rcases hbg : bucket g with _ | ⟨F, tl⟩
        · simp [hbg] at hlen
        · exact ⟨F, List.mem_toFinset.2 List.mem_cons_self⟩
      obtain ⟨F, hF, hmax⟩ := (bucket g).toFinset.exists_max_image
        (fun F => hammingNorm (hgpHX H H *ᵥ F)) hne
      exact ⟨F, List.mem_toFinset.1 hF, fun F' hF' => hmax F' (List.mem_toFinset.2 hF')⟩
    let pick : ι × κ → Qb κ ι → F2 := fun g =>
      if h : g ∈ active then (hex_max g h).choose else 0
    have hpick_mem : ∀ g ∈ active, pick g ∈ bucket g := fun g hg => by
      simp only [pick, hg, ↓reduceDIte]; exact (hex_max g hg).choose_spec.1
    have hpick_max : ∀ g ∈ active, ∀ F' ∈ bucket g,
        hammingNorm (hgpHX H H *ᵥ F') ≤ hammingNorm (hgpHX H H *ᵥ pick g) := fun g hg => by
      simp only [pick, hg, ↓reduceDIte]; exact (hex_max g hg).choose_spec.2
    -- Partition `∑_{F ∈ L} |σ(F)|` across `active` generators.
    have hsum_part : (L.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum =
        ∑ g ∈ active, ((bucket g).map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum := by
      have aux : ∀ M : List (Qb κ ι → F2),
          (M.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum =
          ∑ g : ι × κ, ((M.filter fun F => decide (owner' F = g)).map
            fun F => hammingNorm (hgpHX H H *ᵥ F)).sum := by
        intro M
        induction M with
        | nil => simp
        | cons F M ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          have hterm : ∀ g : ι × κ,
              (((F :: M).filter fun F' => decide (owner' F' = g)).map
                fun F' => hammingNorm (hgpHX H H *ᵥ F')).sum =
              (if owner' F = g then hammingNorm (hgpHX H H *ᵥ F) else 0) +
              ((M.filter fun F' => decide (owner' F' = g)).map
                fun F' => hammingNorm (hgpHX H H *ᵥ F')).sum := by
            intro g
            by_cases hfg : owner' F = g <;> simp [hfg]
          simp_rw [hterm, sum_add_distrib, sum_ite_eq]
          simp
      rw [aux L]
      symm
      refine sum_subset (subset_univ _) fun g _ hg => ?_
      have hlen0 : (bucket g).length = 0 := by simpa [active] using hg
      rw [List.length_eq_zero_iff.1 hlen0]
      simp
    have hbucket_bound : ∀ g ∈ active,
        ((bucket g).map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum ≤
          (cA + cB) * hammingNorm (hgpHX H H *ᵥ pick g) := by
      intro g hg
      have h1 : ((bucket g).map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum ≤
          (bucket g).length * hammingNorm (hgpHX H H *ᵥ pick g) := by
        have aux : ∀ M : List (Qb κ ι → F2),
            (∀ F ∈ M, hammingNorm (hgpHX H H *ᵥ F) ≤ hammingNorm (hgpHX H H *ᵥ pick g)) →
            (M.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum ≤
              M.length * hammingNorm (hgpHX H H *ᵥ pick g) := by
          intro M hM
          induction M with
          | nil => simp
          | cons F M ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
            have h1' := hM F List.mem_cons_self
            have h2' := ih fun F' hF' => hM F' (List.mem_cons_of_mem _ hF')
            omega
        exact aux (bucket g) (hpick_max g hg)
      exact h1.trans (Nat.mul_le_mul_right _ (hbucket_len g))
    have hsum_active : (L.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum ≤
        (cA + cB) * ∑ g ∈ active, hammingNorm (hgpHX H H *ᵥ pick g) := by
      rw [hsum_part, mul_sum]
      exact sum_le_sum hbucket_bound
    -- Pigeonhole over the `χ = Fintype.card γ` colours.
    have hcol_sum : ∑ g ∈ active, hammingNorm (hgpHX H H *ᵥ pick g) =
        ∑ a : γ, ∑ g ∈ active.filter (fun g => colour g = a),
          hammingNorm (hgpHX H H *ᵥ pick g) := by
      rw [← sum_fiberwise_of_maps_to (g := colour) (fun _ _ => mem_univ _)]
    have : Nonempty γ := Fintype.card_pos_iff.1 hχ
    have hnonempty : (univ : Finset γ).Nonempty := univ_nonempty
    obtain ⟨a, _, ha_max⟩ := (univ : Finset γ).exists_max_image
      (fun a => ∑ g ∈ active.filter (fun g => colour g = a), hammingNorm (hgpHX H H *ᵥ pick g))
      hnonempty
    have hpig : ∑ g ∈ active, hammingNorm (hgpHX H H *ᵥ pick g) ≤
        Fintype.card γ * ∑ g ∈ active.filter (fun g => colour g = a),
          hammingNorm (hgpHX H H *ᵥ pick g) := by
      rw [hcol_sum]
      calc ∑ c : γ, ∑ g ∈ active.filter (fun g => colour g = c),
              hammingNorm (hgpHX H H *ᵥ pick g)
          ≤ ∑ _c : γ, ∑ g ∈ active.filter (fun g => colour g = a),
              hammingNorm (hgpHX H H *ᵥ pick g) :=
            sum_le_sum fun c hc => ha_max c hc
        _ = Fintype.card γ * ∑ g ∈ active.filter (fun g => colour g = a),
              hammingNorm (hgpHX H H *ᵥ pick g) := by
            rw [sum_const, card_univ, smul_eq_mul]
    have hL_le : ((L.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ) ≤
        (((cA + cB : ℕ) : ℝ) * (Fintype.card γ : ℝ)) *
          ∑ g ∈ active.filter (fun g => colour g = a),
            (hammingNorm (hgpHX H H *ᵥ pick g) : ℝ) := by
      have hnat : (L.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum ≤
          (cA + cB) * (Fintype.card γ * ∑ g ∈ active.filter (fun g => colour g = a),
            hammingNorm (hgpHX H H *ᵥ pick g)) :=
        hsum_active.trans (Nat.mul_le_mul_left _ hpig)
      have hreal : ((L.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ) ≤
          (((cA + cB) * (Fintype.card γ * ∑ g ∈ active.filter (fun g => colour g = a),
            hammingNorm (hgpHX H H *ᵥ pick g)) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum] at hreal
      linarith
    refine ⟨a, active.filter (fun g => colour g = a), pick, fun g hg => ?_, ?_⟩
    · obtain ⟨hg_act, hcg⟩ := mem_filter.1 hg
      obtain ⟨hFL, hown⟩ := hbucket_sub g (pick g) (hpick_mem g hg_act)
      exact ⟨hcg, fun q hq => hown ▸ howner_supp (pick g) hFL q hq, hLval (pick g) hFL⟩
    · have hcoef_nn : (0 : ℝ) ≤ (1 - 8 * δ) * (1 - β) := by
        exact mul_nonneg (by linarith) (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hL_le hcoef_nn
      calc (1 - 16 * δ - β) * (hammingNorm (hgpHX H H *ᵥ x) : ℝ) -
              2 * (1 - 8 * δ) * (ov D (hgpHX H H *ᵥ x) : ℝ)
          ≤ (1 - 8 * δ) * (1 - β) *
              ((L.map fun F => hammingNorm (hgpHX H H *ᵥ F)).sum : ℝ) := hLmass
        _ ≤ (1 - 8 * δ) * (1 - β) *
              ((((cA + cB : ℕ) : ℝ) * (Fintype.card γ : ℝ)) *
                ∑ g ∈ active.filter (fun g => colour g = a),
                  (hammingNorm (hgpHX H H *ᵥ pick g) : ℝ)) := hmul
        _ = ((1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card γ : ℝ)) *
              ∑ g ∈ active.filter (fun g => colour g = a),
                (hammingNorm (hgpHX H H *ᵥ pick g) : ℝ) := by ring

/-! ### FGL Lemma 32 & Lemma 33 at exact `δ < 1/16`, `0 < β < 1 - 16 δ` -/

/-- **FGL Lemma 32 (`pn synd decrease`) at exact `δ < 1/16`, `0 < β < 1 - 16 δ`**
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Lemma 32):
one full colour sweep of FGL Algorithm 3 contracts the syndrome weight by the explicit factor
`η = 1 - β * (1 - 16 δ - β) * (c_th - 1 - c₂) / ((1 - 8 δ)(1 - β)(cA + cB) χ b c_th)`
whenever `|σ| ≥ c_th |D|` and `cB |x| < cA W`. -/
theorem FGLMaxRun.contract_of_expansion [Fintype γ] {W b : ℕ}
    {colour : ι × κ → γ} {N : ι × κ → Finset (κ × ι)}
    (hc : IsParColoring (hgpHX H H) (gen H) colour N)
    (hb : ∀ g, #(N g) ≤ b) (hb0 : 0 < b) (hχ : 0 < Fintype.card γ)
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W)
    {c_th : ℝ} (hc_th : 0 < c_th)
    {x : Qb κ ι → F2} (hsize : cB * hammingNorm x < cA * W) {D : κ × ι → F2}
    {as : List γ} (has : ∀ a, a ∈ as) {Ls : List (List (Qb κ ι → F2))}
    (h : FGLMaxRun H cA β colour (hgpHX H H *ᵥ x + D) as Ls)
    (hbig : c_th * hammingNorm D ≤ hammingNorm (hgpHX H H *ᵥ x + D)) :
    (hammingNorm (hgpHX H H *ᵥ x + D + hgpHX H H *ᵥ Ls.flatten.sum) : ℝ) ≤
      (1 - β * ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) /
        ((1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card γ : ℝ) *
          (b : ℝ) * c_th)) *
        hammingNorm (hgpHX H H *ᵥ x + D) := by
  obtain ⟨a, A, pick, hAg, hM⟩ :=
    exists_fglMass_of_expansion hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB hχ hsize D
  have hcard := h.card_le hc hcA hβ0 (has a) hAg
  have hsum : ∑ g ∈ A, hammingNorm (hgpHX H H *ᵥ pick g) ≤ b * #A := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun g hg => (hc.hammingNorm_le (hAg g hg).2.1).trans (hb g)
  have hsum' : (∑ g ∈ A, (hammingNorm (hgpHX H H *ᵥ pick g) : ℝ)) ≤ b * #A := by
    exact_mod_cast hsum
  have hS : (hammingNorm (hgpHX H H *ᵥ x + D) : ℝ) ≤
      hammingNorm (hgpHX H H *ᵥ x) + hammingNorm D := by
    exact_mod_cast hammingNorm_add_le _ _
  have hov : (ov D (hgpHX H H *ᵥ x) : ℝ) ≤ hammingNorm D := by
    exact_mod_cast ov_le_hammingNorm_left D (hgpHX H H *ᵥ x)
  set K : ℝ := (1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card γ : ℝ)
  have hKpos : 0 < K := by
    have h1 : 0 < 1 - 8 * δ := by linarith
    have h2 : 0 < 1 - β := by linarith
    have h3 : (0 : ℝ) < (cA + cB : ℕ) := by exact_mod_cast Nat.add_pos_left hcA cB
    have h4 : (0 : ℝ) < Fintype.card γ := by exact_mod_cast hχ
    positivity
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
  have hden : 0 < K * (b : ℝ) * c_th := by positivity
  set S := (hammingNorm (hgpHX H H *ᵥ x + D) : ℝ)
  set E := (hammingNorm (hgpHX H H *ᵥ x + D + hgpHX H H *ᵥ Ls.flatten.sum) : ℝ)
  set Sx := (hammingNorm (hgpHX H H *ᵥ x) : ℝ)
  set Dn := (hammingNorm D : ℝ)
  set o := (ov D (hgpHX H H *ᵥ x) : ℝ)
  have h1 : (1 - 16 * δ - β) * Sx - 2 * (1 - 8 * δ) * o ≤ K * ((b : ℝ) * (#A : ℝ)) :=
    hM.trans (mul_le_mul_of_nonneg_left hsum' hKpos.le)
  have h2 : (1 - 16 * δ - β) * (S - Dn) - 2 * (1 - 8 * δ) * Dn ≤
      (1 - 16 * δ - β) * Sx - 2 * (1 - 8 * δ) * o := by
    have ha1 : 0 ≤ (1 - 16 * δ - β) * (Sx - (S - Dn)) :=
      mul_nonneg (by linarith) (by linarith)
    have ha2 : 0 ≤ 2 * (1 - 8 * δ) * (Dn - o) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have h3 : ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) * S ≤
      c_th * ((1 - 16 * δ - β) * (S - Dn) - 2 * (1 - 8 * δ) * Dn) := by
    have hcoef : 0 ≤ (1 - 16 * δ - β) + 2 * (1 - 8 * δ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left (show 0 ≤ S - c_th * Dn by linarith) hcoef
    nlinarith
  have h4 : ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) * S ≤
      c_th * (K * ((b : ℝ) * (#A : ℝ))) :=
    h3.trans (mul_le_mul_of_nonneg_left (h2.trans h1) hc_th.le)
  have h5 : β * (((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) * S) ≤
      (K * (b : ℝ) * c_th) * (S - E) := by
    have hβA : β * (#A : ℝ) ≤ S - E := by linarith
    calc β * (((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) * S)
        ≤ β * (c_th * (K * ((b : ℝ) * (#A : ℝ)))) := mul_le_mul_of_nonneg_left h4 hβ0.le
      _ = (K * (b : ℝ) * c_th) * (β * (#A : ℝ)) := by ring
      _ ≤ (K * (b : ℝ) * c_th) * (S - E) := mul_le_mul_of_nonneg_left hβA hden.le
  rw [show 1 - β * ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) / (K * (b : ℝ) * c_th) =
      (K * (b : ℝ) * c_th - β * ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ))) /
        (K * (b : ℝ) * c_th) by field_simp [hden.ne'],
    div_mul_eq_mul_div, le_div_iff₀ hden]
  linarith

/-- Geometric syndrome contraction over `n` sweeps of FGL Algorithm 3 at exact `δ < 1/16`,
`0 < β < 1 - 16 δ`. -/
theorem FGLMaxRun.le_max_pow_of_expansion [Fintype γ] {W b : ℕ}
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
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {cyc : List γ} (hcyc : ∀ a, a ∈ cyc) (n : ℕ)
    {e : Qb κ ι → F2} {D : κ × ι → F2}
    (hsmall : cB * (hammingNorm e + mFlip cA β * hammingNorm (hgpHX H H *ᵥ e + D)) < cA * W)
    {Ls : List (List (Qb κ ι → F2))}
    (h : FGLMaxRun H cA β colour (hgpHX H H *ᵥ e + D) (List.replicate n cyc).flatten Ls) :
    (hammingNorm (hgpHX H H *ᵥ e + D + hgpHX H H *ᵥ Ls.flatten.sum) : ℝ) ≤
      max (η ^ n * hammingNorm (hgpHX H H *ᵥ e + D)) (c_th * hammingNorm D) := by
  induction n generalizing e Ls with
  | zero =>
    cases h
    simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons] at h
    obtain ⟨Ls₁, Ls₂, rfl, h₁, h₂⟩ := h.split
    have hs₁ : hgpHX H H *ᵥ e + D + hgpHX H H *ᵥ Ls₁.flatten.sum =
        hgpHX H H *ᵥ (e + Ls₁.flatten.sum) + D := by
      rw [mulVec_add, add_right_comm]
    rw [hs₁] at h₂
    have hsum := h₁.fglRun.sum_add_le_mFlip hcA hβ0
    have hnorm := hammingNorm_list_sum_le Ls₁.flatten
    have he := hammingNorm_add_le e Ls₁.flatten.sum
    rw [hs₁] at hsum
    have hinv : hammingNorm (e + Ls₁.flatten.sum) +
        mFlip cA β * hammingNorm (hgpHX H H *ᵥ (e + Ls₁.flatten.sum) + D) ≤
        hammingNorm e + mFlip cA β * hammingNorm (hgpHX H H *ᵥ e + D) := by omega
    have hsmall' : cB * (hammingNorm (e + Ls₁.flatten.sum) +
        mFlip cA β * hammingNorm (hgpHX H H *ᵥ (e + Ls₁.flatten.sum) + D)) < cA * W :=
      lt_of_le_of_lt (Nat.mul_le_mul_left cB hinv) hsmall
    have ih' := ih hsmall' h₂
    rw [List.flatten_append, List.sum_append, mulVec_add, ← add_assoc, hs₁]
    have hS₁ : (hammingNorm (hgpHX H H *ᵥ (e + Ls₁.flatten.sum) + D) : ℝ) ≤
        hammingNorm (hgpHX H H *ᵥ e + D) := by
      have := h₁.fglRun.hammingNorm_le hβ0
      rw [hs₁] at this
      exact_mod_cast this
    set S := (hammingNorm (hgpHX H H *ᵥ e + D) : ℝ)
    set S₁ := (hammingNorm (hgpHX H H *ᵥ (e + Ls₁.flatten.sum) + D) : ℝ)
    have hηn : 0 ≤ η ^ n := pow_nonneg hη0 n
    refine ih'.trans (max_le ?_ (le_max_right _ _))
    by_cases hbig : c_th * hammingNorm D ≤ S
    · have hsize_e : cB * hammingNorm e < cA * W :=
        lt_of_le_of_lt (Nat.mul_le_mul_left cB (Nat.le_add_right _ _)) hsmall
      have hcon := h₁.contract_of_expansion hc hb hb0 hχ hdegA hdegB hcA hcAB hδ0 hβ0 hβ
        hA hB hc_th hsize_e hcyc hbig
      rw [hs₁] at hcon
      have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
      refine le_max_of_le_left ?_
      calc η ^ n * S₁ ≤ η ^ n * (η * S) :=
            mul_le_mul_of_nonneg_left (hcon.trans (mul_le_mul_of_nonneg_right hη hS0)) hηn
        _ = η ^ (n + 1) * S := by ring
    · refine le_max_of_le_right ?_
      calc η ^ n * S₁ ≤ 1 * S₁ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hη0 hη1) (Nat.cast_nonneg _)
        _ ≤ c_th * hammingNorm D := by linarith

/-- **Single-shot decoding in `O(log |σ₀|)` parallel sweeps at exact `δ < 1/16`,
`0 < β < 1 - 16 δ`** (Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Section 4, Lemmas 32–33):
after `n > log_{1/η} |σ₀|` colour sweeps of FGL Algorithm 3, the final syndrome weight is at most
`c_th |D|` and the residual error is within `2 (c_th + 1) / (cA (1 - 8 δ)) |D|` of `stab H`. -/
theorem FGLMaxRun.round_of_expansion [Fintype γ] {W b : ℕ}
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
    {e : Qb κ ι → F2} {D : κ × ι → F2}
    (hsmall : cB * (hammingNorm e + mFlip cA β * hammingNorm (hgpHX H H *ᵥ e + D)) < cA * W)
    {n : ℕ} (hn : Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ e + D)) < n)
    {Ls : List (List (Qb κ ι → F2))}
    (h : FGLMaxRun H cA β colour (hgpHX H H *ᵥ e + D) (List.replicate n cyc).flatten Ls) :
    (hammingNorm (hgpHX H H *ᵥ e + D + hgpHX H H *ᵥ Ls.flatten.sum) : ℝ) ≤
        c_th * hammingNorm D ∧
      ∃ y ∈ stab H,
        (1 - 8 * δ) * cA / 2 * (hammingNorm (e + Ls.flatten.sum + y) : ℝ) ≤
          (c_th + 1) * hammingNorm D := by
  have hmax := h.le_max_pow_of_expansion hc hb hb0 hχ hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB
    hc_th hη hη0.le hη1.le hcyc n hsmall
  have hlt := pow_mul_lt_one_of_logb_lt hη0 hη1 hn
  have hDn : (0 : ℝ) ≤ c_th * hammingNorm D := mul_nonneg hc_th.le (Nat.cast_nonneg _)
  set E := hammingNorm (hgpHX H H *ᵥ e + D + hgpHX H H *ᵥ Ls.flatten.sum)
  have hE : (E : ℝ) ≤ c_th * hammingNorm D := by
    rcases le_max_iff.1 hmax with h1 | h1
    · have : E = 0 := by
        have : (E : ℝ) < 1 := h1.trans_lt hlt
        exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
      rw [this, Nat.cast_zero]
      exact hDn
    · exact h1
  refine ⟨hE, ?_⟩
  obtain ⟨y, hy, hred, hle⟩ := exists_red (stab H) (e + Ls.flatten.sum)
  have hsum := h.fglRun.sum_le_mFlip hcA hβ0
  have hnorm := hammingNorm_list_sum_le Ls.flatten
  have hex := hammingNorm_add_le e Ls.flatten.sum
  have hsizeR : cB * hammingNorm (e + Ls.flatten.sum + y) < cA * W := by
    have h1 : hammingNorm (e + Ls.flatten.sum + y) ≤
        hammingNorm e + mFlip cA β * hammingNorm (hgpHX H H *ᵥ e + D) := by omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left cB h1) hsmall
  have hδ8 : δ < 1 / 8 := by linarith
  have hrob := lemma15 hdegA hdegB hcA hcAB hδ0 hδ8 hA hB hred hsizeR
  have hσ : hgpHX H H *ᵥ (e + Ls.flatten.sum + y) =
      (hgpHX H H *ᵥ e + D + hgpHX H H *ᵥ Ls.flatten.sum) + D := by
    rw [mulVec_add (hgpHX H H) (e + Ls.flatten.sum) y, hgpHX_mulVec_of_mem_stab hy, add_zero,
      mulVec_add, add_right_comm _ D, add_assoc _ D D, F2.vec_add_self, add_zero]
  have hxE : (hammingNorm (hgpHX H H *ᵥ (e + Ls.flatten.sum + y)) : ℝ) ≤
      (E : ℝ) + hammingNorm D := by
    rw [hσ]
    exact_mod_cast hammingNorm_add_le _ _
  exact ⟨y, hy, hrob.trans (hxE.trans (by linarith))⟩

/-- **Unconditional `O(log |σ₀|)`-sweep parallel single-shot decoding for expanding HGP codes at
exact `δ < 1/16`, `0 < β < 1 - 16 δ`** (Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Section 4,
Lemma 28, Proposition 14, Lemma 32, Lemma 33). Packages the explicit `χ = (cA * cB)² + 1`
colouring, the contraction factor `0 < η < 1`, the existence of maximal parallel runs, and the
single-shot residual bound with zero `SingleShot.Mass` or distance hypothesis. -/
theorem exists_parallel_fgl_of_expansion {W : ℕ}
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W) :
    ∃ (colour : ι × κ → Fin ((cA * cB) ^ 2 + 1)) (c_th η : ℝ),
      0 < c_th ∧ 0 < η ∧ η < 1 ∧
      IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H) ∧
      ∀ (e : Qb κ ι → F2) (D : κ × ι → F2) (n : ℕ),
        cB * (hammingNorm e + mFlip cA β * hammingNorm (hgpHX H H *ᵥ e + D)) < cA * W →
        Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ e + D)) < n →
        (∃ Ls, FGLMaxRun H cA β colour (hgpHX H H *ᵥ e + D)
          (List.replicate n (List.finRange ((cA * cB) ^ 2 + 1))).flatten Ls) ∧
        ∀ Ls, FGLMaxRun H cA β colour (hgpHX H H *ᵥ e + D)
          (List.replicate n (List.finRange ((cA * cB) ^ 2 + 1))).flatten Ls →
          (hammingNorm (hgpHX H H *ᵥ e + D + hgpHX H H *ᵥ Ls.flatten.sum) : ℝ) ≤
              c_th * hammingNorm D ∧
            ∃ y ∈ stab H,
              (1 - 8 * δ) * cA / 2 * (hammingNorm (e + Ls.flatten.sum + y) : ℝ) ≤
                (c_th + 1) * hammingNorm D := by
  have hcB : 0 < cB := lt_of_lt_of_le hcA hcAB
  obtain ⟨colour, hcol, hnbhd, -⟩ :=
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
    simp only [num, c_th]
    field_simp [h16.ne']
    ring
  have hnum_pos : 0 < num := by rw [hnum_eq]; exact mul_pos hβ0 h16
  have hden_pos : 0 < den := by
    have h1β : 0 < 1 - β := by linarith
    have hcAB_pos : (0 : ℝ) < (cA + cB : ℕ) := by exact_mod_cast Nat.add_pos_left hcA cB
    have hχ' : (0 : ℝ) < Fintype.card (Fin χ) := by exact_mod_cast hχ0
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
    positivity
  have hnum_lt_den : num < den := by
    rw [hnum_eq]
    have h1 : 1 - 16 * δ - β ≤ 1 - 8 * δ := by linarith
    have h3 : (2 : ℝ) ≤ ((cA + cB : ℕ) : ℝ) := by
      have : 2 ≤ cA + cB := by omega
      exact_mod_cast this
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
          rw [div_le_div_iff₀ (by linarith) h16]
          nlinarith
        have h2f : 2 * (1 / (1 - β)) ≤ 2 * ((1 - 8 * δ) / (1 - 16 * δ - β)) := by linarith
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
      rw [heq]
      nlinarith
    calc β * (1 - 16 * δ - β)
        < (1 - 8 * δ) * 1 := h7
      _ < (1 - 8 * δ) * ((1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card (Fin χ) : ℝ) *
            (b : ℝ) * c_th) := mul_lt_mul_of_pos_left hbig h8
      _ = den := by ring
  set η : ℝ := 1 - num / den
  have hη0 : 0 < η := by
    simp only [η]
    have : num / den < 1 := (div_lt_one hden_pos).2 hnum_lt_den
    linarith
  have hη1 : η < 1 := by
    simp only [η]
    have : 0 < num / den := div_pos hnum_pos hden_pos
    linarith
  refine ⟨colour, c_th, η, hc_th_pos, hη0, hη1, hcol, fun e D n hsmall hn => ?_⟩
  refine ⟨exists_fglMaxRun (cA := cA) (β := β) hcol _ _, fun Ls hLs => ?_⟩
  exact hLs.round_of_expansion hcol hnbhd hb0 hχ0 hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB
    hc_th_pos le_rfl hη0 hη1 (fun a => List.mem_finRange a) hsmall hn

end FGL

end HGPSSF
