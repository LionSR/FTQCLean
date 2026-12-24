/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicModel

/-!
# The Hamiltonian evolution with feed-forward is causal

The cells of the record written in earlier time steps are constants of the motion of the later
steps, and on the states in which they have given values the controlled system Hamiltonian of a
step is that of the circuit of the record decoded from them. Hence the component of the final
state at a configuration `p` is the one produced by the Hamiltonian model of the single circuit
of the record decoded from the register of `p`; the same holds for every fault-path operator.
This reduces the Hamiltonian model with feed-forward to the Hamiltonian model `QHam.HamModel` of
the circuits of the logical records, the Hamiltonian counterpart of `QFF.FFNoise.pathOp_apply`.

## Main definitions

* `QHam.FFHamModel.pastProj`: the projection onto the configurations whose cells of the earlier
  time steps have given values.

## Main statements

* `NonMarkovianModel.timeOrderedExp_mul_eq_of_agree`: two generators that agree on the range of
  an element commuting with one of them have evolutions that agree there.
* `QHam.FFHamModel.stepEvol_mul_pastProj`: one time step.
* `QHam.FFHamModel.W_apply`, `QHam.FFHamModel.evolution_apply`: causality of the fault-path
  operators and of the evolution.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308): the classical computer is noiseless, so measurement
outcomes, once recorded, are not changed by the later evolution.
-/

open Matrix Finset

namespace NonMarkovianModel

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

omit [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] in
/-- Powers of two elements that agree on the range of `P`, the second commuting with `P`, agree
on the range of `P`. -/
theorem pow_mul_eq_of_agree {x y P : A} (hc : Commute P y) (h : x * P = y * P) (n : ℕ) :
    x ^ n * P = y ^ n * P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, h, ← hc.eq, ← mul_assoc, ih, mul_assoc, hc.eq, ← mul_assoc,
      ← pow_succ]

omit [NormOneClass A] in
/-- Steps of the evolutions of two generators that agree on the range of `P`, the second
commuting with `P`, agree on the range of `P`. -/
theorem stepExp_mul_eq_of_agree {x y P : A} (hc : Commute P y) (h : x * P = y * P) (Δ : ℝ) :
    stepExp x Δ * P = stepExp y Δ * P := by
  set c : ℂ := -(Δ : ℂ) * Complex.I
  have hc' : Commute P (c • y) := hc.smul_right c
  have h' : (c • x) * P = (c • y) * P := by rw [smul_mul_assoc, h, smul_mul_assoc]
  refine HasSum.unique ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • x)).mul_right P) ?_
  have := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • y)).mul_right P
  simp only [smul_mul_assoc, pow_mul_eq_of_agree hc' h'] at this ⊢
  exact this

omit [NormOneClass A] in
/-- The Riemann products of two generators that agree on the range of `P` on `[0, T)`, the
second commuting with `P`, agree on the range of `P`. -/
theorem riemann_mul_eq_of_agree {X Y : ℝ → A} {P : A} {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ s ∈ Set.Ico 0 T, Commute P (Y s)) (h : ∀ s ∈ Set.Ico 0 T, X s * P = Y s * P)
    (N : ℕ) : riemann X T N * P = riemann Y T N * P := by
  rcases hT.eq_or_lt with rfl | hT
  · rw [riemann_zero_time, riemann_zero_time]
  unfold riemann
  have key : ∀ n ≤ N, tprod (fun j => stepExp (X (j * (T / N))) (T / N)) n * P =
      tprod (fun j => stepExp (Y (j * (T / N))) (T / N)) n * P ∧
      Commute P (tprod (fun j => stepExp (Y (j * (T / N))) (T / N)) n) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨rfl, Commute.one_right P⟩
    | succ n ih =>
      intro hn
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hs := sample_mem_Ico hT (show n < N by omega)
      have hcn : Commute P (stepExp (Y (n * (T / N))) (T / N)) :=
        ((hc _ hs).smul_right _).exp_right
      refine ⟨?_, ?_⟩
      · rw [tprod_succ, tprod_succ, mul_assoc, ih1, ← ih2.eq, ← mul_assoc,
          stepExp_mul_eq_of_agree (hc _ hs) (h _ hs), mul_assoc, ih2.eq, mul_assoc]
      · rw [tprod_succ]
        exact hcn.mul_right ih2
  exact (key N le_rfl).1

/-- **Evolutions of generators that agree on the range of `P`.** If `X s * P = Y s * P` and `P`
commutes with `Y s` at all times, the time-ordered exponentials of `X` and `Y` agree after
multiplication by `P`. -/
theorem timeOrderedExp_mul_eq_of_agree {X Y : ℝ → A} {P : A} {T : ℝ} (hT : 0 ≤ T)
    (hX : ContinuousOn X (Set.Icc 0 T)) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hc : ∀ s ∈ Set.Ico 0 T, Commute P (Y s)) (h : ∀ s ∈ Set.Ico 0 T, X s * P = Y s * P) :
    timeOrderedExp X T * P = timeOrderedExp Y T * P := by
  refine tendsto_nhds_unique ((tendsto_riemann hT hX).mul_const P) ?_
  simp only [riemann_mul_eq_of_agree hT hc h]
  exact (tendsto_riemann hT hY).mul_const P

/-- An element commuting with the generator on `[0, T)` commutes with the evolution. -/
theorem commute_timeOrderedExp {X : ℝ → A} {P : A} {T : ℝ} (hT : 0 ≤ T)
    (hX : ContinuousOn X (Set.Icc 0 T)) (hc : ∀ s ∈ Set.Ico 0 T, Commute P (X s)) :
    Commute P (timeOrderedExp X T) := by
  have h := timeOrderedExp_mem (S := Subalgebra.centralizer ℂ {P})
    (Subalgebra.coe_centralizer ℂ {P} ▸ Set.isClosed_centralizer _) hT hX
    fun s hs => (Subalgebra.mem_centralizer_iff ℂ).2 fun g hg => by
      rw [Set.mem_singleton_iff.1 hg]
      exact (hc s hs).eq
  exact (Subalgebra.mem_centralizer_iff ℂ).1 h P (Set.mem_singleton P)

end NonMarkovianModel

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MTower QFF

variable {Out : Type} {A : FCircuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

namespace FFHamModel

variable {lv : ILevel A} {r : ℕ} (M : FFHamModel lv H r)

/-- **The projection onto a past of the record**: the component at a configuration is kept when
the cells of the locations performed before the time step `j` have the values of the register
`c`, and set to zero otherwise. -/
noncomputable def pastProj (j : ℕ) (c : lv.B.L → Bool) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  selOp (fun s : lv.B.L → Bool => decide (∀ l, M.time l < j → s l = c l))
    fun b => if b then 1 else 0

/-- The projection onto a past of the record, at a configuration. -/
theorem pastProj_apply (j : ℕ) (c : lv.B.L → Bool) (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (p : Cfg lv.B.L lv.B.Q) :
    M.pastProj j c Ψ p = if ∀ l, M.time l < j → p.1 l = c l then Ψ p else 0 := by
  rw [pastProj, selOp_apply]
  by_cases h : ∀ l, M.time l < j → p.1 l = c l
  · rw [ite_eq_left h, decide_eq_true h]
    rfl
  · rw [ite_eq_right h, decide_eq_false h]
    rfl

/-- Two registers that agree outside a set of cells of the time step `j` or later have the same
past before `j`. -/
theorem past_iff_of_agree {j : ℕ} (c : lv.B.L → Bool) {C : Finset lv.B.L}
    (hC : ∀ l ∈ C, j ≤ M.time l) {s s' : lv.B.L → Bool} (h : ∀ l ∉ C, s l = s' l) :
    (∀ l, M.time l < j → s l = c l) ↔ ∀ l, M.time l < j → s' l = c l := by
  have h' : ∀ l, M.time l < j → s l = s' l := fun l hl =>
    h l fun hlC => absurd hl (not_lt.2 (hC l hlC))
  exact forall_congr' fun l => imp_congr_right fun hl => by rw [h' l hl]

/-- **The projection onto a past of the record commutes with the operators on later cells**:
those acting only on cells of the time step `j` or later, on qubits and on the bath. -/
theorem commute_pastProj_of_mem_cqloc {j : ℕ} (c : lv.B.L → Bool) {C : Finset lv.B.L}
    {S : Finset lv.B.Q} (hC : ∀ l ∈ C, j ≤ M.time l)
    {O : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H} (hO : O ∈ cqloc lv.B.L H C S) :
    Commute (M.pastProj j c) O := by
  have hO' : IsCellLocal C S O := hO
  ext Ψ p
  rw [mul_apply_eq_comp, mul_apply_eq_comp, pastProj_apply, apply_eq_sum_ent, apply_eq_sum_ent]
  split_ifs with hp
  · refine sum_congr rfl fun p' _ => ?_
    rw [pastProj_apply]
    by_cases hpp : (∀ l ∉ C, p.1 l = p'.1 l) ∧ ∀ q ∉ S, p.2 q = p'.2 q
    · rw [ite_eq_left ((M.past_iff_of_agree c hC hpp.1).1 hp)]
    · rw [hO'.ent_eq_zero hpp, _root_.zero_apply, _root_.zero_apply]
  · refine (sum_eq_zero fun p' _ => ?_).symm
    rw [pastProj_apply]
    by_cases hpp : (∀ l ∉ C, p.1 l = p'.1 l) ∧ ∀ q ∉ S, p.2 q = p'.2 q
    · rw [ite_eq_right fun h => hp ((M.past_iff_of_agree c hC hpp.1).2 h), map_zero]
    · rw [hO'.ent_eq_zero hpp, _root_.zero_apply]

/-- **On a past of the record, the controlled choice at a location of the step `j` is the choice
of the register `c`**: the decision at such a location reads only cells of earlier steps. -/
theorem selOp_mul_pastProj (hg : IGood A lv) {j : ℕ} (c : lv.B.L → Bool) {l : lv.B.L}
    (hl : M.time l = j) (X : (A.C.L → Bool) → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)
    (hX : ∀ κ, Commute (M.pastProj j c) (X κ)) :
    selOp (sel lv l) X * M.pastProj j c = X (sel lv l c) * M.pastProj j c := by
  have e : ∀ κ Ψ, X κ (M.pastProj j c Ψ) = M.pastProj j c (X κ Ψ) := fun κ Ψ => by
    rw [← mul_apply_eq_comp, ← (hX κ).eq, mul_apply_eq_comp]
  ext Ψ p
  rw [mul_apply_eq_comp, mul_apply_eq_comp, selOp_apply, e, e, pastProj_apply, pastProj_apply]
  split_ifs with hp
  · rw [sel_congr hg l fun t ht => hp t (hl ▸ M.time_rank t l ht)]
  · rfl

/-- The projection onto a past before `j` commutes with the operator of a matrix on a cell of
the step `j` or later. -/
theorem commute_pastProj_cellMat {j : ℕ} (c : lv.B.L → Bool) {l : lv.B.L} (hl : j ≤ M.time l)
    (k : Matrix (Bool × (lv.B.Q → F2)) (Bool × (lv.B.Q → F2)) ℂ) :
    Commute (M.pastProj j c) (cellMat l k) :=
  M.commute_pastProj_of_mem_cqloc c (C := {l}) (S := univ)
    (fun l' hl' => mem_singleton.1 hl' ▸ hl)
    (cellMat_mem_cqloc (mem_singleton_self l) fun _ _ =>
      ⟨fun _ _ ⟨q, hq, _⟩ => absurd (mem_univ q) hq, fun x y z hz => by
        rw [show z = 0 from funext fun q => hz q (mem_univ q), add_zero, add_zero]⟩)

/-- The projection onto a past of the record commutes with the operators on qubits and bath. -/
theorem commute_pastProj_of_mem_qloc {j : ℕ} (c : lv.B.L → Bool) {S : Finset lv.B.Q}
    {O : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H} (hO : O ∈ qloc lv.B.L H S) :
    Commute (M.pastProj j c) O :=
  M.commute_pastProj_of_mem_cqloc c (C := ∅) (fun _ h => absurd h (notMem_empty _))
    (qloc_le_cqloc ∅ _ hO)

/-- The projection onto a past of the record commutes with a register-controlled choice of
operators that commute with it. -/
theorem commute_pastProj_selOp {j : ℕ} (c : lv.B.L → Bool) {K : Type*} (g : (lv.B.L → Bool) → K)
    (X : K → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) (hX : ∀ κ, Commute (M.pastProj j c) (X κ)) :
    Commute (M.pastProj j c) (selOp g X) := by
  have e : ∀ κ Ψ, X κ (M.pastProj j c Ψ) = M.pastProj j c (X κ Ψ) := fun κ Ψ => by
    rw [← mul_apply_eq_comp, ← (hX κ).eq, mul_apply_eq_comp]
  ext Ψ p
  rw [mul_apply_eq_comp, mul_apply_eq_comp, selOp_apply, e, pastProj_apply, pastProj_apply,
    selOp_apply]

/-- The projection onto a past before `j` commutes with the controlled system Hamiltonian during
the step `j`. -/
theorem commute_pastProj_HS {j : ℕ} (c : lv.B.L → Bool) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    Commute (M.pastProj j c) (M.HS (j + s)) := by
  rw [HS, M.val.HS_eq_sum_selOp]
  exact Commute.sum_right _ _ _ fun _ hl => M.commute_pastProj_selOp c _ _ fun _ =>
    M.commute_pastProj_cellMat c ((floor_natCast_add hs).symm.trans (mem_filter.1 hl).2.symm).le _

/-- The projection onto a past before `j` commutes with the system Hamiltonian of the circuit of
a record during the step `j`. -/
theorem commute_pastProj_slice_HS {j : ℕ} (κ : A.C.L → Bool) (c : lv.B.L → Bool) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : Commute (M.pastProj j c) ((M.slice κ).HS (j + s)) := by
  rw [HamModel.HS_eq]
  exact Commute.sum_right _ _ _ fun _ hl =>
    M.commute_pastProj_cellMat c ((floor_natCast_add hs).symm.trans (mem_filter.1 hl).2.symm).le _

/-- The projection onto a past before `j` commutes with the generator of the step `j` with the
coupling switched off outside `Ξ`, when it commutes with its system part. -/
theorem commute_pastProj_blockTerms (Ξ : Finset (Option lv.B.L)) {j : ℕ} (hj : j < M.steps)
    (c : lv.B.L → Bool) {HS' : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H} {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) (hS : Commute (M.pastProj j c) (HS' (j + s))) :
    Commute (M.pastProj j c) (∑ i, blockTerms HS' M.HB M.hSB M.cloc Ξ j i s) := by
  simp only [blockTerms, sum_fullTerms]
  refine (hS.add_right (M.commute_pastProj_of_mem_qloc c (M.HB_mem _))).add_right
    (Commute.sum_right _ _ _ fun a _ => ?_)
  split_ifs
  · cases hc : M.cloc j a with
    | none =>
      rw [M.cloc_none j hj a hc s hs]
      exact Commute.zero_right _
    | some l =>
      obtain ⟨x, -, -, -, hmem⟩ := M.cloc_some j hj a l hc
      exact M.commute_pastProj_of_mem_qloc c (hmem s hs)
  · exact Commute.zero_right _

/-- The projection onto a past before `j` commutes with the evolution of the step `j` with the
coupling switched off outside `Ξ`, when it commutes with its system part. -/
theorem commute_pastProj_timeOrderedExp [Nontrivial H] (Ξ : Finset (Option lv.B.L)) {j : ℕ}
    (hj : j < M.steps) (c : lv.B.L → Bool) {HS' : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H}
    (hcS : IsStepwiseContinuous HS' M.steps)
    (hS : ∀ s ∈ Set.Ico (0 : ℝ) 1, Commute (M.pastProj j c) (HS' (j + s))) :
    Commute (M.pastProj j c)
      (timeOrderedExp (fun s => ∑ i, blockTerms HS' M.HB M.hSB M.cloc Ξ j i s) 1) := by
  obtain ⟨G, hGc, hG⟩ := exists_blockTerms_eqOn (cloc := M.cloc) hcS M.HB_stepwise
    M.hSB_stepwise Ξ hj
  have hsum : Set.EqOn (fun s => ∑ i, blockTerms HS' M.HB M.hSB M.cloc Ξ j i s)
      (fun s => ∑ i, G i s) (Set.Ico 0 1) := fun s hs => sum_congr rfl fun i _ => hG i hs
  rw [timeOrderedExp_congr_Ico hsum]
  refine commute_timeOrderedExp zero_le_one (continuousOn_finsetSum _ fun i _ => hGc i)
    fun s hs => ?_
  have e : ∑ i, G i s = _ := (hsum hs).symm
  rw [e]
  exact M.commute_pastProj_blockTerms Ξ hj c hs (hS s hs)

/-- The past before `j + 1` determines the past before `j`. -/
theorem pastProj_succ_mul (j : ℕ) (c : lv.B.L → Bool) :
    M.pastProj (j + 1) c * M.pastProj j c = M.pastProj (j + 1) c := by
  ext Ψ p
  rw [mul_apply_eq_comp, pastProj_apply, pastProj_apply, pastProj_apply]
  split_ifs with h h'
  · rfl
  · exact absurd (fun l hl => h l (hl.trans (Nat.lt_succ_self j))) h'
  · rfl

/-- **One time step is causal**: on the states whose cells of the earlier time steps are those of
the register `c`, the evolution of the step `j` with the coupling switched off outside `Ξ` is
that of the model of the record decoded from `c`. -/
theorem stepEvol_mul_pastProj (hg : IGood A lv) (Ξ : Finset (Option lv.B.L)) {j : ℕ}
    (hj : j < M.steps) (c : lv.B.L → Bool) :
    timeOrderedExp (fun s => ∑ i, blockTerms M.HS M.HB M.hSB M.cloc Ξ j i s) 1 *
        M.pastProj j c =
      (M.slice (lv.dec (regRec lv.B.prog c))).stepEvol Ξ j * M.pastProj j c := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · ext Ψ p
    exact Subsingleton.elim _ _
  set κc := lv.dec (regRec lv.B.prog c)
  set P := M.pastProj j c
  rw [HamModel.stepEvol]
  change _ = timeOrderedExp
    (fun s => ∑ i, blockTerms (M.slice κc).HS M.HB M.hSB M.cloc Ξ j i s) 1 * P
  have hHS : ∀ s ∈ Set.Ico (0 : ℝ) 1, M.HS (j + s) * P = (M.slice κc).HS (j + s) * P := by
    intro s hs
    rw [HS_eq M hg, HamModel.HS_eq, sum_mul, sum_mul]
    refine sum_congr rfl fun l hl => ?_
    have hlj : M.time l = j := (mem_filter.1 hl).2.trans (floor_natCast_add hs)
    rw [M.selOp_mul_pastProj hg c hlj _ fun κ => M.commute_pastProj_cellMat c hlj.ge _,
      M.k_causal (sel lv l c) κc l fun i hi => trunc_apply_of_lt lv l _ hi]
    rfl
  have hagree : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      (∑ i, blockTerms M.HS M.HB M.hSB M.cloc Ξ j i s) * P =
        (∑ i, blockTerms (M.slice κc).HS M.HB M.hSB M.cloc Ξ j i s) * P := by
    intro s hs
    simp only [blockTerms, sum_fullTerms, add_mul, hHS s hs]
  obtain ⟨G, hGc, hG⟩ := exists_blockTerms_eqOn (cloc := M.cloc) M.HS_stepwise M.HB_stepwise
    M.hSB_stepwise Ξ hj
  obtain ⟨G', hG'c, hG'⟩ := exists_blockTerms_eqOn (cloc := M.cloc) (M.slice κc).HS_stepwise
    M.HB_stepwise M.hSB_stepwise Ξ hj
  have hsum : ∀ F F' : Fin (r + 3) → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H,
      (∀ i, Set.EqOn (F i) (F' i) (Set.Ico 0 1)) →
        Set.EqOn (fun s => ∑ i, F i s) (fun s => ∑ i, F' i s) (Set.Ico 0 1) :=
    fun F F' h s hs => sum_congr rfl fun i _ => h i hs
  rw [timeOrderedExp_congr_Ico (hsum _ _ hG), timeOrderedExp_congr_Ico (hsum _ _ hG')]
  refine timeOrderedExp_mul_eq_of_agree zero_le_one (continuousOn_finsetSum _ fun i _ => hGc i)
    (continuousOn_finsetSum _ fun i _ => hG'c i) (fun s hs => ?_) fun s hs => ?_
  · have e : ∑ i, G' i s = _ := (hsum _ _ hG' hs).symm
    rw [e]
    exact M.commute_pastProj_blockTerms Ξ hj c hs (M.commute_pastProj_slice_HS κc c hs)
  · have e : ∑ i, G i s = _ := (hsum _ _ hG hs).symm
    have e' : ∑ i, G' i s = _ := (hsum _ _ hG' hs).symm
    rw [e, e']
    exact hagree s hs

/-- **The evolution with the coupling switched off outside `Ξ` is causal.** -/
theorem switchedEvolution_apply (hg : IGood A lv) (Ξ : Finset (Option lv.B.L))
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (p : Cfg lv.B.L lv.B.Q) :
    switchedEvolution M.HS M.HB M.hSB M.cloc M.steps Ξ Ψ p =
      switchedEvolution (M.slice (lv.dec (regRec lv.B.prog p.1))).HS M.HB M.hSB M.cloc
        M.steps Ξ Ψ p := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact Subsingleton.elim _ _
  obtain ⟨c, hc⟩ : ∃ c, c = p.1 := ⟨_, rfl⟩
  let U : ℕ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
    fun j => timeOrderedExp (fun s => ∑ i, blockTerms M.HS M.HB M.hSB M.cloc Ξ j i s) 1
  let V : ℕ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
    (M.slice (lv.dec (regRec lv.B.prog c))).stepEvol Ξ
  have key : ∀ n ≤ M.steps, M.pastProj n c * tprod U n = M.pastProj n c * tprod V n := by
    intro n
    induction n with
    | zero => exact fun _ => by rw [NonMarkovianModel.tprod_zero, NonMarkovianModel.tprod_zero]
    | succ n ih =>
      intro hn
      have hn' : n < M.steps := by omega
      have hU : Commute (M.pastProj n c) (U n) :=
        M.commute_pastProj_timeOrderedExp Ξ hn' c M.HS_stepwise fun s hs =>
          M.commute_pastProj_HS c hs
      have hV : Commute (M.pastProj n c) (V n) :=
        M.commute_pastProj_timeOrderedExp Ξ hn' c
          (M.slice (lv.dec (regRec lv.B.prog c))).HS_stepwise fun s hs =>
            M.commute_pastProj_slice_HS _ c hs
      have hUV : U n * M.pastProj n c = V n * M.pastProj n c :=
        M.stepEvol_mul_pastProj hg Ξ hn' c
      have hP : ∀ X, M.pastProj (n + 1) c * (M.pastProj n c * X) = M.pastProj (n + 1) c * X :=
        fun X => by rw [← mul_assoc, M.pastProj_succ_mul n c]
      have hU' : U n * (M.pastProj n c * tprod U n) = M.pastProj n c * (U n * tprod U n) := by
        rw [← mul_assoc, ← hU.eq, mul_assoc]
      have hV' : V n * (M.pastProj n c * tprod V n) = M.pastProj n c * (V n * tprod V n) := by
        rw [← mul_assoc, ← hV.eq, mul_assoc]
      rw [tprod_succ, tprod_succ]
      calc M.pastProj (n + 1) c * (U n * tprod U n)
          = M.pastProj (n + 1) c * (U n * (M.pastProj n c * tprod U n)) := by rw [hU', hP]
        _ = M.pastProj (n + 1) c * (V n * (M.pastProj n c * tprod V n)) := by
            rw [ih hn'.le, ← mul_assoc (U n), hUV, mul_assoc (V n)]
        _ = M.pastProj (n + 1) c * (V n * tprod V n) := by rw [hV', hP]
  have hP : ∀ O : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H,
      O Ψ p = (M.pastProj M.steps c * O) Ψ p := fun O => by
    rw [mul_apply_eq_comp, pastProj_apply, ite_eq_left fun _ _ => by rw [hc]]
  have hS := key M.steps le_rfl
  rw [← hc, hP, switchedEvolution, hS, ← hP]
  rfl

/-- **The fault-path operators with feed-forward are causal**: at a configuration `p`, the
fault-path operator of `Ω` is that of the Hamiltonian model of the circuit of the record decoded
from the register of `p`. -/
theorem W_apply (hg : IGood A lv) (Ω : Finset lv.B.L) (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (p : Cfg lv.B.L lv.B.Q) :
    M.W Ω Ψ p = (M.slice (lv.dec (regRec lv.B.prog p.1))).W Ω Ψ p := by
  simp only [W_eq_limitW, HamModel.W_eq_limitW, limitW, FunLike.coe_sum, Finset.sum_apply,
    WithLp.ofLp_sum, FunLike.coe_smul, Pi.smul_apply, WithLp.ofLp_smul]
  exact sum_congr rfl fun Ξ _ => congrArg _ (M.switchedEvolution_apply hg Ξ Ψ p)

/-- **The evolution with feed-forward is causal**: at a configuration `p` it is the evolution of
the Hamiltonian model of the circuit of the record decoded from the register of `p`. -/
theorem evolution_apply (hg : IGood A lv) (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (p : Cfg lv.B.L lv.B.Q) :
    M.evolution Ψ p = (M.slice (lv.dec (regRec lv.B.prog p.1))).evolution Ψ p := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact Subsingleton.elim _ _
  rw [← M.sum_W, ← HamModel.sum_W]
  simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum]
  exact sum_congr rfl fun Ω _ => M.W_apply hg Ω Ψ p

end FFHamModel

end QHam
