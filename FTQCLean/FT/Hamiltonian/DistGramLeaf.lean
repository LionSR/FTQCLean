/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.DistCoarse

/-!
# Fault runs from a clear register in closed form

The amplitudes of a fault run from a clear register are those of the product of its location
operators (`QHam.runF_cfgOf_apply`), and those of the ideal run are the ideal Kraus operators of
the branches (`QHam.runF_idealM_apply`), so its decoded Gram norm is the ideal outcome
distribution (`QHam.gramQ_idealM`).

On the level `0` of the scheduled tower with injected magic states, the decoded Gram form of two
ideal runs is therefore the sesquilinear form of the ideal effect `gR` on the raw register
(`QHam.SMagic.gram_ideal_zero`): the level-`0` side of Lemma 15.7 (p. 312) in Gram form, whose
general statement is `QHam.SMagic.gram_coarse_rw`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5 and Theorem 14.6 (level reduction), Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

/-! ### Fault runs from a clear register in closed form -/

section Closed

variable {L Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The product of the location operators along a program** on the register `s`: the
operator `N l (s l)` of every location `l` of the program, the last one first. -/
noncomputable def nprod (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (P : List (L × CSSTower.Op Q)) (s : L → Bool) : Matrix (Q → F2) (Q → F2) ℂ :=
  P.foldl (fun K y => N y.1 (s y.1) * K) 1

/-- The product of the location operators along a program extended by one location. -/
theorem nprod_snoc (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) (P : List (L × CSSTower.Op Q))
    (x : L × CSSTower.Op Q) (s : L → Bool) :
    nprod N (P ++ [x]) s = N x.1 (s x.1) * nprod N P s := by
  simp [nprod, List.foldl_append]

/-- The product of the location operators along a program ignores the cells outside it. -/
theorem nprod_update [DecidableEq L] (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    {P : List (L × CSSTower.Op Q)} {l : L} (hl : l ∉ P.map Prod.fst) (s : L → Bool) (c : Bool) :
    nprod N P (Function.update s l c) = nprod N P s :=
  foldl_congr_mem (fun x hx _ => by rw [Function.update_of_ne (ne_of_not_mem_fst hl hx)]) 1

/-- **A fault run from a clear register in closed form**: the amplitude of the configuration
`p` is that of the product of the location operators on the register `p.1` applied to the
input, provided the register is clear outside the program. -/
theorem runF_cfgOf_apply [Fintype L] [DecidableEq L] (N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (x : (Q → F2) → ℂ) :
    ∀ P : List (L × CSSTower.Op Q), (P.map Prod.fst).Nodup → ∀ p : Cfg L Q,
      QRead.runF (QRead.cfgOf x) P N p =
        if ∀ l, l ∉ P.map Prod.fst → p.1 l = false then (nprod N P p.1 *ᵥ x) p.2 else 0 := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ p
    simp only [QRead.runF, List.foldl_nil, QRead.cfgOf, List.map_nil, List.not_mem_nil,
      not_false_eq_true, forall_const, nprod, one_mulVec]
    by_cases hs : ∀ l, p.1 l = false
    · have h0 : p.1 = 0 := funext hs
      simp [h0, hs]
    · have h0 : p.1 ≠ 0 := fun h => hs fun l => by rw [h]; rfl
      simp [h0, hs]
  | append_singleton P x ih =>
    intro hnd p
    have hnd' : (P.map Prod.fst).Nodup := by
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).1
    have hx : x.1 ∉ P.map Prod.fst := by
      rw [List.map_append] at hnd
      intro h
      exact (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
    rw [QRead.runF_snoc, slotC]
    simp only [ih hnd']
    have hcond : (∀ l, l ∉ P.map Prod.fst → Function.update p.1 x.1 false l = false) ↔
        ∀ l, l ∉ (P ++ [x]).map Prod.fst → p.1 l = false := by
      constructor
      · intro h l hl
        have hne : l ≠ x.1 := fun e => hl (by simp [e])
        have := h l (fun h' => hl (by simp [h']))
        rwa [Function.update_of_ne hne] at this
      · intro h l hl
        by_cases e : l = x.1
        · rw [e, Function.update_self]
        · rw [Function.update_of_ne e]
          exact h l (by simp [hl, e])
    by_cases hc : ∀ l, l ∉ (P ++ [x]).map Prod.fst → p.1 l = false
    · simp only [ite_eq_left hc, ite_eq_left (hcond.mpr hc), nprod_update N hx, nprod_snoc,
        ← mulVec_mulVec]
      rfl
    · simp only [ite_eq_right hc, ite_eq_right (mt hcond.mp hc), mul_zero, sum_const_zero]

/-- An operator commuting with every location operator commutes with their product. -/
theorem commute_nprod {N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ} {M : Matrix (Q → F2) (Q → F2) ℂ}
    {P : List (L × CSSTower.Op Q)} (h : ∀ x ∈ P, ∀ t, Commute M (N x.1 t)) (s : L → Bool) :
    Commute M (nprod N P s) := by
  induction P using List.reverseRecOn with
  | nil => exact Commute.one_right M
  | append_singleton P x ih =>
    rw [nprod_snoc]
    exact (h x (by simp) _).mul_right (ih fun y hy => h y (by simp [hy]))

/-- The product of the location operators vanishes with a vanishing factor. -/
theorem nprod_eq_zero {N : L → Bool → Matrix (Q → F2) (Q → F2) ℂ} {P : List (L × CSSTower.Op Q)}
    {s : L → Bool} {x : L × CSSTower.Op Q} (hx : x ∈ P) (h : N x.1 (s x.1) = 0) :
    nprod N P s = 0 := by
  induction P using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton P y ih =>
    rw [nprod_snoc]
    rcases List.mem_append.mp hx with hx | hx
    · rw [ih hx, mul_zero]
    · rw [List.mem_singleton.mp hx] at h
      rw [h, zero_mul]

omit [Fintype Q] [DecidableEq Q] in
/-- The record read from the register ignores the cells of the locations other than
measurements. -/
theorem regRec_congr [DecidableEq L] {P : List (L × CSSTower.Op Q)} {s s' : L → Bool}
    (h : ∀ x ∈ P, (∀ q, x.2 ≠ .meas q) ∨ s x.1 = s' x.1) : regRec P s = regRec P s' :=
  foldl_congr_mem (fun x hx r => by
    rcases h x hx with h | h
    · cases hop : x.2 with
      | meas q => exact absurd hop (h q)
      | _ => simp [qupd]
    · rw [h]) 0

variable {Out : Type}

/-- The ideal location operators along the program are the ideal Kraus operator. -/
theorem nprod_idealM (D : STower.Circuit Out) (s : D.L → Bool) :
    nprod (idealM D) D.prog s = D.krausOf 0 s :=
  foldl_congr_mem (fun x hx _ => by rw [idealM_eq D hx]; rfl) 1

/-- **The ideal run from a clear register**: its amplitude at `p` is that of the ideal Kraus
operator of the branch `p.1` applied to the input. -/
theorem runF_idealM_apply (D : STower.Circuit Out) (x : (D.Q → F2) → ℂ) (p : Cfg D.L D.Q) :
    QRead.runF (QRead.cfgOf x) D.prog (idealM D) p = (D.krausOf 0 p.1 *ᵥ x) p.2 := by
  rw [runF_cfgOf_apply _ x D.prog D.nodup, ite_eq_left fun l hl => absurd (D.complete l) hl,
    nprod_idealM]

/-- **The Born rule for the ideal run from any input**: the decoded Gram norm of the ideal run
from `x` is the ideal outcome distribution on `x`. -/
theorem gramQ_idealM [DecidableEq Out] (D : STower.Circuit Out) (x : (D.Q → F2) → ℂ) (o : Out) :
    gramQ (readQ D) (QRead.runF (QRead.cfgOf x) D.prog (idealM D))
        (QRead.runF (QRead.cfgOf x) D.prog (idealM D)) o =
      ((bornLawI D (vecMulVec x (star x)) 0 o : ℝ) : ℂ) := by
  have hR m : D.qrecord 0 m = regRec D.prog m := (regRec_eq_qrec_zero D D.prog m).symm
  have hB : bornLawI D (vecMulVec x (star x)) 0 o = ∑ m, if D.readout (regRec D.prog m) = o
      then ∑ s, ‖(D.krausOf 0 m *ᵥ x) s‖ ^ 2 else 0 := by
    simp only [bornLawI, recDistI_pure, hR, ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_eq_single (regRec D.prog m) (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
    simp
  rw [hB, gramQ_eq_sum_ite, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun s _ => ?_
  by_cases h : D.readout (regRec D.prog s) = o <;>
    simp [h, readQ, runF_idealM_apply, Complex.conj_mul']

/-- **Polarization for matrices**: the sesquilinear form of a complex matrix is a combination of
its quadratic form at four vectors. -/
theorem polar_star_dotProduct_mulVec {n : Type} [Fintype n] (G : Matrix n n ℂ) (ψ φ : n → ℂ) :
    4 * (star ψ ⬝ᵥ (G *ᵥ φ)) = star (ψ + φ) ⬝ᵥ (G *ᵥ (ψ + φ)) - star (ψ - φ) ⬝ᵥ (G *ᵥ (ψ - φ)) -
      Complex.I * (star (ψ + Complex.I • φ) ⬝ᵥ (G *ᵥ (ψ + Complex.I • φ))) +
      Complex.I * (star (ψ - Complex.I • φ) ⬝ᵥ (G *ᵥ (ψ - Complex.I • φ))) := by
  simp only [star_add, star_sub, star_smul, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct,
    sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- A complex square matrix is determined by its quadratic form. -/
theorem ext_of_star_dotProduct_mulVec_self {n : Type} [Fintype n] {G G' : Matrix n n ℂ}
    (h : ∀ v, star v ⬝ᵥ (G *ᵥ v) = star v ⬝ᵥ (G' *ᵥ v)) : G = G' :=
  ext_of_star_dotProduct_mulVec fun ψ φ => by
    have h4 := polar_star_dotProduct_mulVec G ψ φ
    rw [h, h, h, h, ← polar_star_dotProduct_mulVec] at h4
    exact mul_left_cancel₀ four_ne_zero h4

end Closed

namespace SMagic

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] {𝓜 : Type}
  [SMagic 𝓜 A R] {M : 𝓜}

/-- **The ideal Gram form of the level `0`**: the decoded Gram form of two ideal runs of the
slice `κ'` of the level `0` (with its waits) is the sesquilinear form of `gR_κ`. -/
theorem gram_ideal_zero (κ' κ : A.C.L → Bool) (ψ φ : (R → F2) → ℂ) :
    gramQ (readQ ((lvn M 0).slice κ'))
        (runW M 0 (idealM ((lvn M 0).slice κ')) ψ)
        (runW M 0 (idealM ((lvn M 0).slice κ')) φ) κ =
      star ψ ⬝ᵥ (gR M κ' κ *ᵥ φ) := by
  refine (gram_eq_gBW M κ' 0 _ _ ψ φ κ).trans
    (congrArg (fun G => star ψ ⬝ᵥ (G *ᵥ φ)) (ext_of_star_dotProduct_mulVec_self fun v => ?_))
  set x := isoM (jlevelW M 0).ι *ᵥ v
  have hR : star v ⬝ᵥ (gR M κ' κ *ᵥ v) = star x ⬝ᵥ (gE ((lv0 M).slice κ') κ *ᵥ x) := by
    rw [gR, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    rfl
  obtain ⟨G₀, hG₀, hb⟩ := bornLawI_wfill ((lv0 M).slice κ')
    (jtime0 M) (isSched_jtime0 M) (vecMulVec x (star x)) 0
  have h0 : G₀ = 0 := funext fun l => hG₀ l fun _ _ => rfl
  subst h0
  have e1 := gram_eq_gBW M κ' 0 (idealM ((lvn M 0).slice κ'))
    (idealM ((lvn M 0).slice κ')) v v κ
  have e2 := gramQ_idealM ((lvn M 0).slice κ') x κ
  have e4 : bornLawI ((lv0 M).slice κ') (vecMulVec x (star x)) 0 κ =
      recDistI ((lv0 M).slice κ') (vecMulVec x (star x)) 0 κ := by
    rw [bornLawI]
    exact (Fintype.sum_eq_single κ fun r hr => ite_eq_right hr).trans (ite_eq_left rfl)
  have e5 := (congrArg (fun t : ℝ => (t : ℂ))
    ((congrFun hb κ).symm.trans e4)).trans
      (hR.trans (dot_gE ((lv0 M).slice κ') x κ)).symm
  exact (e1.symm.trans e2).trans e5

end SMagic

end QHam
