/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistGramRed

/-!
# The leaf Pauli of a pair of Pauli-instrument runs

Iterating the coherent level reduction (`QHam.exists_gram_redW`) down to the level `0`, where
the reduced faults sit on the input waits of the raw magic states and the waits attributed to
them, gives Lemma 15.7 in operator form for Pauli-instrument runs with leaf bad sets: the
decoded Gram form of the two runs is one constant times the ideal level-`0` effect `gR`
between `P ψ` and `P' φ`, where `P` and `P'` are the explicit leaf Paulis of the two runs
(`QHam.leafP`). The twisted support and the twisted covariance of `QHam.gram_eq_of_twist`
follow with these leaf Paulis, the covariance for every raw frame (not only off the common bad
leaves).

## Main statements

* `QHam.exists_gram_leaf`: the Gram form of a pair of leaf-faulty Pauli-instrument runs is a
  constant times `⟨P ψ, gR_κ P' φ⟩`.
* `QHam.exists_twistSupp_pinst`: a leaf Pauli with twisted support.
* `QHam.exists_twist_pinst`: leaf Paulis of a pair of runs with twisted support and twisted
  covariance off the common bad leaves.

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

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] {A : FCircuit Out} {M : MagicIn A Rm}
  {F : Fac}

-- SKEL unit=g15.dtw_leaf size=M route=redFill on the leaf waits: input Paulis (FirstOn), cells
/-- **The level `0`**: Pauli instruments on fault paths of the level `0` with its waits, all
attributed to input waits of raw magic states, act as the leaf Paulis on the raw input. The
decoded Gram form of the two runs is one constant times `⟨P ψ, gR_κ P' φ⟩`. -/
theorem exists_gram_zero (κ' : (compW A M F).C.L → Bool)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) 0).B.L}
    (hΦ : jbadToW (compMagic A M F) 0 Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) 0 Φ' ⊆ leafW A M F)
    (g g' : (jlevelW (compMagic A M F) 0).B.L → Fault × Bool × Bool) :
    ∃ c : ℂ, ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
      gramQ (readQ ((lvn A M F 0).slice κ'))
          (runW A M F 0 (pinstM ((lvn A M F 0).slice κ') Φ g) ψ)
          (runW A M F 0 (pinstM ((lvn A M F 0).slice κ') Φ' g') φ) κ =
        c * (star (pmat (leafP A M F κ' 0 Φ g).1 (leafP A M F κ' 0 Φ g).2 *ᵥ ψ) ⬝ᵥ
          (gR A M F κ' κ *ᵥ
            (pmat (leafP A M F κ' 0 Φ' g').1 (leafP A M F κ' 0 Φ' g').2 *ᵥ φ))) := by
  sorry

/-- **Lemma 15.7 in operator form for leaf-faulty Pauli-instrument runs.** For Pauli
instruments `g` on `Φ` and `g'` on `Φ'` at the level `n`, whose level-`0` bad sets lie in the
input waits of the raw magic states, the decoded Gram form of their runs is one constant times
`⟨P ψ, gR_κ P' φ⟩`, with the leaf Paulis `P`, `P'` of the two runs. -/
theorem exists_gram_leaf (κ' : (compW A M F).C.L → Bool) :
    ∀ (n : ℕ) {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L},
      jbadToW (compMagic A M F) n Φ ⊆ leafW A M F →
      jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F →
      ∀ g g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool,
      ∃ c : ℂ, ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
        gramQ (readQ ((lvn A M F n).slice κ'))
            (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ g) ψ)
            (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ' g') φ) κ =
          c * (star (pmat (leafP A M F κ' n Φ g).1 (leafP A M F κ' n Φ g).2 *ᵥ ψ) ⬝ᵥ
            (gR A M F κ' κ *ᵥ
              (pmat (leafP A M F κ' n Φ' g').1 (leafP A M F κ' n Φ' g').2 *ᵥ φ)))
  | 0, _, _, hΦ, hΦ', g, g' => exists_gram_zero κ' hΦ hΦ' g g'
  | n + 1, Φ, Φ', hΦ, hΦ', g, g' => by
    obtain ⟨j, hj⟩ := exists_gram_redW κ' n hΦ hΦ' g g'
    obtain ⟨c, hc⟩ := exists_gram_leaf κ' n hΦ hΦ' (redP A M F κ' n Φ g) (redP A M F κ' n Φ' g')
    exact ⟨j * c, fun ψ φ κ =>
      (hj ψ φ κ).trans ((congrArg (j * ·) (hc ψ φ κ)).trans (mul_assoc j c _).symm)⟩

/-- **The reduction to the level `0` keeps the bad set in the circuit**: the level-`0` bad set
of the reduced fault path is the bad set of the fault path of the level `n`. -/
theorem jbadToW_redPTo (κ' : (compW A M F).C.L → Bool) :
    ∀ (n : ℕ) (Φ : Finset (jlevelW (compMagic A M F) n).B.L)
      (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool),
      jbadToW (compMagic A M F) 0 (redPTo A M F κ' n Φ g).1 = jbadToW (compMagic A M F) n Φ
  | 0, _, _ => rfl
  | n + 1, _, _ => jbadToW_redPTo κ' n _ _

/-- The leaf Pauli of a fault path lives on its bad leaves. -/
theorem isLocalMat_leafP (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (Φ : Finset (jlevelW (compMagic A M F) n).B.L)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    IsLocalMat (leafBad A M F n Φ) (pmat (leafP A M F κ' n Φ g).1 (leafP A M F κ' n Φ g).2) := by
  have h0 : ∀ r ∉ leafBad A M F n Φ, redFill (jlevel0 (compMagic A M F)).B
      (seqTime (jlevel0 (compMagic A M F)).B)
      (pinstF (redPTo A M F κ' n Φ g).1 (redPTo A M F κ' n Φ g).2) (Sum.inl r) = 0 := by
    intro r hr
    refine redFill_eq_zero _ _ _ fun x hx => pinstF_of_notMem _ fun hxΦ => hr ?_
    simp only [leafBad, mem_filter, mem_univ, true_and, ← jbadToW_redPTo κ' n Φ g]
    exact mem_image.mpr ⟨x, hxΦ, hx⟩
  refine isLocalMat_pmat (mem_supF.mpr fun r hr => ?_) (mem_supF.mpr fun r hr => ?_)
  · simp only [leafP, leafP0, h0 r hr, faultX_zero]
    rfl
  · simp only [leafP, leafP0, h0 r hr, faultZ_zero]
    rfl

/-- **A vanishing Gram norm kills the vector**: if `∑_{p ↦ o} |ξ_p|² = 0`, then `ξ` vanishes on
every configuration with the outcome `o`. -/
theorem eq_zero_of_gramQ_self {X R : Type} [Fintype X] [DecidableEq R] {f : X → R}
    {ξ : X → ℂ} {o : R} (h : gramQ f ξ ξ o = 0) {p : X} (hp : f p = o) : ξ p = 0 := by
  unfold gramQ at h
  exact star_mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun p _ =>
    star_mul_self_nonneg (ξ p)).mp h p (mem_filter.mpr ⟨mem_univ _, hp⟩))

/-- The ideal effect of a record annihilates a vector killed by every ideal Kraus operator of
that record. -/
theorem gE_mulVec_eq_zero (C : STower.Circuit Out) {r : C.L → Bool} {y : (C.Q → F2) → ℂ}
    (h : ∀ m, C.qrecord 0 m = r → C.krausOf 0 m *ᵥ y = 0) : gE C r *ᵥ y = 0 := by
  unfold gE
  rw [Matrix.sum_mulVec]
  refine sum_eq_zero fun m _ => ?_
  split_ifs with hm
  · rw [← mulVec_mulVec, h m hm, mulVec_zero]
  · exact zero_mulVec _

/-- **The ideal Gram form of the level `0`**: the decoded Gram form of two ideal runs of the
slice `κ'` of the level `0` (with its waits) is the sesquilinear form of `gR_κ`. -/
theorem gram_ideal_zero (κ' κ : (compW A M F).C.L → Bool) (ψ φ : (Rm × F.Lv → F2) → ℂ) :
    gramQ (readQ ((lvn A M F 0).slice κ'))
        (runW A M F 0 (idealM ((lvn A M F 0).slice κ')) ψ)
        (runW A M F 0 (idealM ((lvn A M F 0).slice κ')) φ) κ =
      star ψ ⬝ᵥ (gR A M F κ' κ *ᵥ φ) := by
  refine (gram_eq_gBW A M F κ' 0 _ _ ψ φ κ).trans
    (congrArg (fun G => star ψ ⬝ᵥ (G *ᵥ φ)) (ext_of_star_dotProduct_mulVec_self fun v => ?_))
  set x := isoM (jlevelW (compMagic A M F) 0).ι *ᵥ v
  have hR : star v ⬝ᵥ (gR A M F κ' κ *ᵥ v) = star x ⬝ᵥ (gE ((lv0 A M F).slice κ') κ *ᵥ x) := by
    rw [gR, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    rfl
  obtain ⟨G₀, hG₀, hb⟩ := bornLawI_wfill ((lv0 A M F).slice κ')
    (seqTime (jlevel0 (compMagic A M F)).B) (isSched_seqTime _) (vecMulVec x (star x)) 0
  have h0 : G₀ = 0 := funext fun l => hG₀ l fun _ _ => rfl
  subst h0
  have e1 := gram_eq_gBW A M F κ' 0 (idealM ((lvn A M F 0).slice κ'))
    (idealM ((lvn A M F 0).slice κ')) v v κ
  have e2 := gramQ_idealM ((lvn A M F 0).slice κ') x κ
  have e3 : bornLawI ((lvn A M F 0).slice κ') (vecMulVec x (star x)) 0 κ =
      bornLawI (wfill ((lv0 A M F).slice κ') (seqTime (jlevel0 (compMagic A M F)).B))
        (vecMulVec x (star x)) 0 κ := rfl
  have e4 : bornLawI ((lv0 A M F).slice κ') (vecMulVec x (star x)) 0 κ =
      recDistI ((lv0 A M F).slice κ') (vecMulVec x (star x)) 0 κ := by
    rw [bornLawI]
    exact (Fintype.sum_eq_single κ fun r hr => ite_eq_right hr).trans (ite_eq_left rfl)
  have e5 := (congrArg (fun t : ℝ => (t : ℂ))
    (e3.trans ((congrFun hb κ).symm.trans e4))).trans
      (hR.trans (dot_gE ((lv0 A M F).slice κ') x κ)).symm
  exact (e1.symm.trans e2).trans e5

/-- **Covariance of the ideal level-`0` effect**: for a path of the slice `κ'` of the level `0`
from the raw frame `u`, with record flip `t`, conjugating `gR_κ` by `X^{u.1} Z^{u.2}` gives
`gR_{κ + t}`. -/
theorem gR_pmat (κ' : (compW A M F).C.L → Bool) {u : Fr (Rm × F.Lv)}
    {wf : Fr (compW A M F).C.Q} {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph ∅ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (a b : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool) :
    star (pmat u.1 u.2 *ᵥ a) ⬝ᵥ (gR A M F κ' κ *ᵥ (pmat u.1 u.2 *ᵥ b)) =
      star a ⬝ᵥ
        (gR A M F κ' (κ + (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) *ᵥ b) := by
  have h := gramW_pmat A M F κ' hpath 0 (Φ := ∅) (Φ' := ∅) (fun x hx => by
    simp only [jbadToW, union_self] at hx
    obtain ⟨⟩ := hx)
    (idealM_mem_frames _ _) (idealM_mem_frames _ _) a b κ
  rwa [gram_ideal_zero, gram_ideal_zero] at h

/-- **The leaf Pauli has twisted support**: the run with the Pauli instruments `g` on `Φ`
vanishes on the logical records that the ideal level-`0` circuit cannot produce from
`P ψ`, `P` the leaf Pauli. -/
theorem twistSupp_leafP (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ g) (leafP A M F κ' n Φ g) := by
  obtain ⟨c, hc⟩ := exists_gram_leaf κ' n hΦ hΦ g g
  intro v κ hk p hp
  have hg : gR A M F κ' κ *ᵥ (pmat (leafP A M F κ' n Φ g).1 (leafP A M F κ' n Φ g).2 *ᵥ v) =
      0 := by
    unfold gR
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (congrArg _ (gE_mulVec_eq_zero _ hk)).trans (mulVec_zero _)
  have h0 := hc v v κ
  rw [hg, dotProduct_zero, mul_zero] at h0
  exact eq_zero_of_gramQ_self h0 hp

/-- **The leaf Paulis have twisted covariance**, off any set of raw qubits: the Gram form of
the runs from `X^{u.1} Z^{u.2} ψ` and `X^{u.1} Z^{u.2} φ` at `κ` is the Gram form at `κ + t`
times the commutation signs of `u` with the two leaf Paulis. -/
theorem twistCov_leafP (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    (g g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool)
    (T : Finset (Rm × F.Lv)) :
    TwistCov A M F κ' n T (pinstM ((lvn A M F n).slice κ') Φ g)
      (pinstM ((lvn A M F n).slice κ') Φ' g') (leafP A M F κ' n Φ g)
      (leafP A M F κ' n Φ' g') := by
  obtain ⟨c, hc⟩ := exists_gram_leaf κ' n hΦ hΦ' g g'
  intro u _ wf Fl hs ψ φ κ
  have hm : ∀ (v : Fr (Rm × F.Lv)) (x : (Rm × F.Lv → F2) → ℂ), pmat v.1 v.2 *ᵥ
      (pmat u.1 u.2 *ᵥ x) = sgnFr u v • (pmat u.1 u.2 *ᵥ (pmat v.1 v.2 *ᵥ x)) := fun v x => by
    rw [mulVec_mulVec, pmat_mul_pmat_comm, smul_mulVec, mulVec_mulVec]
  rw [hc, hc, hm, hm, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, gR_pmat κ' hs,
    sgnFr, star_sg, smul_eq_mul, smul_eq_mul]
  ring

/-- **A leaf Pauli with twisted support.** A Pauli-instrument run on a fault path whose
level-`0` bad set consists of leaves has twisted support with a Pauli frame on its bad leaves:
its decoded records from `ψ` are records of the ideal level-`0` circuit from `P ψ`. -/
theorem exists_twistSupp_pinst (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ P : Fr (Rm × F.Lv), IsLocalMat (leafBad A M F n Φ) (pmat P.1 P.2) ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ g) P :=
  ⟨leafP A M F κ' n Φ g, isLocalMat_leafP κ' n Φ g, twistSupp_leafP κ' n hΦ g⟩

/-- **Leaf Paulis of a pair of Pauli-instrument runs.** For Pauli instruments on two fault paths
whose level-`0` bad sets consist of leaves, there are Pauli frames `P` on the bad leaves of the
first and `P'` on those of the second such that both runs have twisted support with their
frame, and the pair has twisted covariance off the common bad leaves with these frames. -/
theorem exists_twist_pinst (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    (g g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ P P' : Fr (Rm × F.Lv), IsLocalMat (leafBad A M F n Φ) (pmat P.1 P.2) ∧
      IsLocalMat (leafBad A M F n Φ') (pmat P'.1 P'.2) ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ g) P ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ' g') P' ∧
      TwistCov A M F κ' n (leafBad A M F n Φ ∩ leafBad A M F n Φ')
        (pinstM ((lvn A M F n).slice κ') Φ g) (pinstM ((lvn A M F n).slice κ') Φ' g') P P' :=
  ⟨leafP A M F κ' n Φ g, leafP A M F κ' n Φ' g', isLocalMat_leafP κ' n Φ g,
    isLocalMat_leafP κ' n Φ' g', twistSupp_leafP κ' n hΦ g, twistSupp_leafP κ' n hΦ' g',
    twistCov_leafP κ' n hΦ hΦ' g g' _⟩

end QHam
