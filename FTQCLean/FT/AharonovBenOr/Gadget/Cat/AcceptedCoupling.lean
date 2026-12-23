/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityFaultBranch

/-!
# Data effect of accepted candidate errors

Ideal verification of a dirty input gives an unnormalized clean cat.
For one fault during a final comparison on a clean cat, the native
coupling has at most one site of data phase back-action. The reported
syndrome can nevertheless be wrong and requires independent protection.
-/

open Matrix QuantumCircuit

namespace FTQCLean.AharonovBenOr.Cat.Coupling

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

/-- A site phase on the data subsystem. The reference index is untouched. -/
noncomputable def localPhase (R : Type) [DecidableEq R] (i : Site I) (e : ZMod p) :
    Matrix (R × Word I p) (R × Word I p) ℂ :=
  Matrix.diagonal fun a => QuditPauli.phaseChar p (-(a.2 i * e))

theorem localPhase_neg_mul (R : Type) [Fintype R] [DecidableEq R] (i : Site I) (e : ZMod p) :
    localPhase p R i (-e) * localPhase p R i e = 1 := by
  rw [localPhase, localPhase, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  rw [← AddChar.map_add_eq_mul, mul_neg, neg_neg, add_neg_cancel, AddChar.map_zero_eq_one]

omit [DecidableEq I] in
theorem dataPhase_local (R : Type) [DecidableEq R] (u : Word I p) (i : Site I)
    (h : ∀ j ≠ i, u j = 0) :
    dataPhase p (Prod.snd : R × Word I p → Word I p) u = localPhase p R i (u i) := by
  unfold dataPhase localPhase
  congr 1
  funext a
  have he : pairing p a.2 u = a.2 i * u i := by
    unfold pairing
    exact Finset.sum_eq_single i (fun j _ hj => by rw [h j hj, mul_zero])
      (fun hi => False.elim (hi (Finset.mem_univ i)))
  rw [he]

private theorem nativeBranch_smul (R : Type) [Fintype R] [DecidableEq R]
    (c : ℂ) (φ : Word I p → ℂ) (r : Word I p) :
    nativeBranch p R (c • φ) r = c • nativeBranch p R φ r := by
  rw [nativeBranch_eq, nativeBranch_eq]
  ext a b
  rw [branch_apply, Matrix.mulVec_smul, Matrix.smul_apply, branch_apply]
  by_cases hab : a = b <;> simp [hab]

private theorem nativeBranch_zero (R : Type) [Fintype R] [DecidableEq R] (r : Word I p) :
    nativeBranch p R (0 : Word I p → ℂ) r = 0 := by
  rw [nativeBranch_eq]
  ext a b
  rw [branch_apply, Matrix.mulVec_zero]
  simp

section SingleComparison

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The candidate address of the particular faulty interaction. -/
def candidateAddress (edges : Equality.Addresses (Site I) K) (b : K × Bool) : Site I :=
  if b.2 then (edges b.1).2 else (edges b.1).1

/-- What a single late comparison fault can do through actual data
coupling. Every impossible verifier report has zero joint branch. The
other report selects the shifted syndrome and a single-site data phase. -/
theorem faultyComparison_native_map (R : Type) [Fintype R] [DecidableEq R]
    (edges : Equality.Addresses (Site I) K) (pre post : List K) (b : K × Bool)
    (P : Equality.Error (Site I) K p)
    (hP : ∀ s ∉ Equality.pair edges b, P.x s = 0 ∧ P.z s = 0)
    (hn : (pre ++ b.1 :: post).Nodup) (hall : ∀ k, k ∈ pre ++ b.1 :: post) :
    ∃ Q : Equality.Error (Site I) K p, Equality.Confined p edges b.1 Q ∧
      ∀ (s : Equality.Record K p) (r : Word I p)
        (ρ : Matrix (R × Word I p) (R × Word I p) ℂ),
      (KrausFamily.single (nativeBranch p R
        (Equality.faultyCandidateBranch p edges pre post b P s *ᵥ catKet p) r)).map ρ =
        if s = Equality.verifierX p Q then
          let i := candidateAddress edges b
          let D := localPhase p R i (Equality.candidateX p Q i)
          let B := D * syndromeBranch Prod.snd (parityCode p)
            (adjusted p r (Equality.candidateZ p Q))
          B * ρ * Bᴴ
        else 0 := by
  obtain ⟨Q, hQ, hx, h⟩ := Equality.faultyCandidate_clean p edges pre post b P hP hn hall
  refine ⟨Q, hQ, fun s r ρ => ?_⟩
  rw [h s]
  by_cases hs : s = Equality.verifierX p Q
  · rw [ite_eq_left hs, ite_eq_left hs, nativeBranch_smul, KrausFamily.map_single]
    let c := QuditPauli.phaseChar p Q.phase
    have hc : star c * c = 1 := by
      simp only [c, GenPauli.star_addChar, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one]
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      smul_smul, hc, one_smul, ← KrausFamily.map_single, native_residual_map]
    dsimp only
    have hx' (j : Site I) (hj : j ≠ candidateAddress edges b) :
        Equality.candidateX p Q j = 0 :=
      hx j (fun he => hj (Sum.inl.inj he))
    rw [dataPhase_local p R _ (candidateAddress edges b) hx']
  · rw [ite_eq_right hs, ite_eq_right hs, nativeBranch_zero, KrausFamily.map_single, zero_mul,
      zero_mul]

end SingleComparison

/-- On a block with a definite true syndrome, the data error is a diagonal
conjugation, with exact unnormalized weight at each compatible raw word.
A subsequent ideal read of the same syndrome therefore sees the same
sector even after a data phase. -/
theorem residual_on_coset (R : Type) [Fintype R] [DecidableEq R]
    (u e r : Word I p) (z : ZMod p) (ρ : Matrix (R × Word I p) (R × Word I p) ℂ)
    (hρ : ∀ a b, ρ a b ≠ 0 → parity p a.2 = parity p e ∧ parity p b.2 = parity p e) :
    (KrausFamily.single (nativeBranch p R (residualCat p u z) r)).map ρ =
      if parity p r = parity p e - z then
        let D := dataPhase p Prod.snd u
        (Nat.card (parityCode (I := I) p) : ℂ)⁻¹ • (D * ρ * Dᴴ)
      else 0 := by
  rw [native_residual_map]
  let D := dataPhase p (Prod.snd : R × Word I p → Word I p) u
  let B := syndromeBranch (Prod.snd : R × Word I p → Word I p) (parityCode p) (adjusted p r z)
  change (D * B) * ρ * (D * B)ᴴ = _
  have hfactor : (D * B) * ρ * (D * B)ᴴ = D * (B * ρ * Bᴴ) * Dᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hB : B * ρ * Bᴴ =
      if parity p r = parity p e - z then (Nat.card (parityCode (I := I) p) : ℂ)⁻¹ • ρ
      else 0 := by
    rw [show B = syndromeBranch Prod.snd (parityCode p) (adjusted p r z) from rfl,
      syndromeBranch_on_coset _ _ e _ ρ (fun a b h => ?_)]
    · simp only [mem_parityCode, map_sub, parity_adjusted, sub_eq_zero, ← eq_sub_iff_add_eq]
    · simpa only [mem_parityCode, map_sub, sub_eq_zero] using hρ a b h
  rw [hfactor, hB]
  split_ifs
  · rw [Matrix.mul_smul, Matrix.smul_mul]
  · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- A pure candidate phase changes only the reported syndrome. A true
syndrome sector and every data/reference coherence in it are retained. -/
theorem purePhase_on_coset (R : Type) [Fintype R] [DecidableEq R]
    (e r : Word I p) (z : ZMod p) (ρ : Matrix (R × Word I p) (R × Word I p) ℂ)
    (hρ : ∀ a b, ρ a b ≠ 0 → parity p a.2 = parity p e ∧ parity p b.2 = parity p e) :
    (KrausFamily.single (nativeBranch p R (residualCat p 0 z) r)).map ρ =
      if parity p r = parity p e - z then (Nat.card (parityCode (I := I) p) : ℂ)⁻¹ • ρ
      else 0 := by
  rw [residual_on_coset p R 0 e r z ρ hρ]
  simp only [dataPhase_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

section IndependentReports

variable {S : Type} [DecidableEq S]

/-- Decode three readings of a stable syndrome when one reading may differ. -/
def reportVote (a b c : S) : S := if a = b then a else c

theorem reportVote_eq (a b c t : S)
    (h : (a = t ∧ b = t) ∨ (a = t ∧ c = t) ∨ (b = t ∧ c = t)) :
    reportVote a b c = t := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · simp [reportVote, ha, hb]
  · simp [reportVote, ha, hc]
  · by_cases ha : a = t <;> simp_all [reportVote]

omit [DecidableEq S] in
/-- With two possible syndromes, two reports cannot correct one arbitrary
report corruption. Either component of a disagreeing pair can be true. -/
theorem two_reports_insufficient {a b : S} (hne : a ≠ b) :
    ¬ ∃ D : S → S → S, ∀ x y t, x = t ∨ y = t → D x y = t := by
  rintro ⟨D, hD⟩
  exact hne ((hD a b a (Or.inl rfl)).symm.trans (hD a b b (Or.inr rfl)))

end IndependentReports

section IdealVerification

variable {n : ℕ}

/-- With ideal checks, even a dirty supplied candidate yields only a
scalar multiple of the clean cat on acceptance. The order here is
phase probe first and adjacent comparison second. -/
theorem idealAccepted_clean (φ : Word (Fin n) p → ℂ) :
    ∃ c : ℂ, ∀ (is : List (Site (Fin n))) (ks : List (Fin n)),
      is.Nodup → (∀ i, i ∈ is) → ks.Nodup → (∀ k, k ∈ ks) →
      (Equality.physicalBranch p (Equality.adjacent n) ks
          (Equality.selected p (Equality.adjacent n) ks 0) *
        Probe.physicalBranch p is (Probe.selected p is 0)) *ᵥ φ = c • catKet p := by
  let m := (p : ℂ)⁻¹ * ∑ a : ZMod p, φ (fun _ => a)
  have ha : amplitude p ≠ 0 := by
    apply inv_ne_zero
    have h : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by
      exact_mod_cast (Fact.out : p.Prime).pos))
    exact_mod_cast h
  refine ⟨m / amplitude p, fun is ks hin hia hkn hka => ?_⟩
  rw [Probe.selectedBranch_eq p is hin hia, Equality.selectedBranch_eq p _ ks hkn hka,
    ← Matrix.mulVec_mulVec]
  funext y
  rw [Equality.branch_mulVec]
  by_cases hy : onSupport p Finset.univ y
  · rw [ite_eq_left ((Equality.adjacent_zero_iff p y).mpr hy), Probe.branch_mulVec]
    have hy' (i : Site (Fin n)) : y i = y none := by
      cases i with
      | none => rfl
      | some j => simpa only [onSupport, Finset.mem_univ, ite_true] using hy j
    have hsum : (∑ a : ZMod p, φ (Probe.backShift p a y)) =
        ∑ a : ZMod p, φ (fun _ => a) := by
      let e : Equiv.Perm (ZMod p) :=
        ⟨fun a => y none - a, fun a => y none - a, fun a => sub_sub_cancel _ _,
          fun a => sub_sub_cancel _ _⟩
      calc
        _ = ∑ a : ZMod p, φ (fun _ => e a) :=
          Finset.sum_congr rfl fun a _ => congrArg φ (funext fun i => by
            change y i - a = y none - a
            rw [hy' i])
        _ = _ := Equiv.sum_comp e (fun a : ZMod p => φ (fun _ => a))
    simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul, hsum,
      Pi.smul_apply, smul_eq_mul, catKet, partialCat, ite_eq_left hy, m]
    rw [div_mul_cancel₀ _ ha]
  · rw [ite_eq_right (mt (Equality.adjacent_zero_iff p y).mp hy)]
    simp [hy, catKet, partialCat]

end IdealVerification
end FTQCLean.AharonovBenOr.Cat.Coupling
