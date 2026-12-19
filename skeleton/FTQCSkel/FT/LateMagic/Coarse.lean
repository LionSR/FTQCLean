/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.DistCoarse
import FTQCLean.FT.Hamiltonian.DistTwist
import FTQCSkel.FT.LateMagic.Lift

/-!
# Coarse-graining of the level-`n` Gram form of the composite along a schedule

The decoded Gram form of two runs of the level `n` as a level-`0` effect on the bad leaves
(Gottesman, Lemma 15.7, Section 15.4), for the tower of the composite listed along a schedule:
the statements of `QHam.gram_eq_gBW`, `QHam.sum_chiR_gBW_dead` and `QHam.sum_chiR_gR`.
-/

open Matrix Finset

namespace LateMagic

open Matrix Finset QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel
  NonMarkovianLimit MTower MInj QFF DistillTower QHam

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **The matrix of the decoded Gram form** of two fault runs of the slice `κ'` of the level `n`
at the logical record `κ`, in the basis of the raw register. -/
noncomputable def gBW (κ' : (compW A M F Ts).C.L → Bool) (n : ℕ)
    (N N' : (jlevelW (compMagic A M F Ts) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F Ts) n).B.Q → F2)
        ((jlevelW (compMagic A M F Ts) n).B.Q → F2) ℂ)
    (κ : (compW A M F Ts).C.L → Bool) : Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ :=
  fun y y' => gramQ (readQ ((lvn A M F Ts n).slice κ')) (runW A M F Ts n N (bv y))
    (runW A M F Ts n N' (bv y')) κ

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **A fault run of the level `n` is linear in the raw input.** -/
theorem runW_comb (n : ℕ)
    (N : (jlevelW (compMagic A M F Ts) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F Ts) n).B.Q → F2)
        ((jlevelW (compMagic A M F Ts) n).B.Q → F2) ℂ)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → (Rm × F.Lv → F2) → ℂ) :
    runW A M F Ts n N (fun x => ∑ i ∈ s, c i * f i x) =
      fun p => ∑ i ∈ s, c i * runW A M F Ts n N (f i) p := by
  have h : isoM (jlevelW (compMagic A M F Ts) n).ι *ᵥ (fun x => ∑ i ∈ s, c i * f i x) =
      fun y => ∑ i ∈ s, c i * (isoM (jlevelW (compMagic A M F Ts) n).ι *ᵥ f i) y := by
    funext y
    simp only [mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
  unfold runW
  rw [h, QRead.cfgOf_comb, QRead.runF_comb]

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **The decoded Gram form is sesquilinear in the raw inputs**, with the matrix `gBW`. -/
theorem gram_eq_gBW (κ' : (compW A M F Ts).C.L → Bool) (n : ℕ)
    (N N' : (jlevelW (compMagic A M F Ts) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F Ts) n).B.Q → F2)
        ((jlevelW (compMagic A M F Ts) n).B.Q → F2) ℂ)
    (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F Ts).C.L → Bool) :
    gramQ (readQ ((lvn A M F Ts n).slice κ')) (runW A M F Ts n N ψ) (runW A M F Ts n N' φ) κ =
      star ψ ⬝ᵥ (gBW A M F Ts κ' n N N' κ *ᵥ φ) := by
  have e1 : runW A M F Ts n N ψ = fun p => ∑ y, ψ y * runW A M F Ts n N (bv y) p := by
    conv_lhs => rw [eq_sum_bv ψ]
    exact runW_comb A M F Ts n N univ ψ bv
  have e2 : runW A M F Ts n N' φ = fun p => ∑ y, φ y * runW A M F Ts n N' (bv y) p := by
    conv_lhs => rw [eq_sum_bv φ]
    exact runW_comb A M F Ts n N' univ φ bv
  rw [e1, e2]
  refine (gramQ_comb2 (readQ ((lvn A M F Ts n).slice κ')) ψ φ (fun y => runW A M F Ts n N (bv y))
    (fun y => runW A M F Ts n N' (bv y)) κ).trans ?_
  simp only [dotProduct, mulVec, Pi.star_apply, mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [gBW]
  ring

end

section

/-- **A path through first waits avoids them.** In a program with distinct locations, let every
location of `B` met by the program be a plain wait on a qubit `q` (no Hadamard or phase flag), the
first location on `q`, on which the starting frame is trivial. Then a path avoiding no location
avoids `B`. -/
theorem spath_of_firstOn {L Q : Type} [DecidableEq Q] [DecidableEq L] {β h p : L → Bool}
    {B : Finset L} : ∀ (P : List (L × Op Q)) (w w' : Fr Q) (Fl : L → Bool),
      (P.map Prod.fst).Nodup →
      (∀ l ∈ B, l ∈ P.map Prod.fst → h l = false ∧ p l = false ∧
        ∃ q, FirstOn q l P ∧ w.1 q = 0 ∧ w.2 q = 0) →
      SPath β h p ∅ P w w' Fl → SPath β h p B P w w' Fl
  | [], _, _, _, _, _, hs => hs
  | (l, op) :: P, w, w', Fl, hn, hB, hs => by
    rw [List.map_cons, List.nodup_cons] at hn
    unfold SPath at hs ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false (notMem_empty _))] at hs
    obtain ⟨w₁, hst, hP⟩ := hs
    have ih : ∀ l' ∈ B, l' ∈ P.map Prod.fst → h l' = false ∧ p l' = false ∧
        ∃ q, FirstOn q l' P ∧ w₁.1 q = 0 ∧ w₁.2 q = 0 := by
      intro l' hl hlP
      obtain ⟨hh, hp, q, hq, hw1, hw2⟩ := hB l' hl (List.mem_cons_of_mem _ hlP)
      rcases hq.cases with he | ⟨hqy, hq⟩
      · rw [Prod.mk.injEq] at he
        exact absurd (he.1 ▸ hlP) hn.1
      · have := sstep_frame hst q fun h' => hqy ((mem_opSupp_iff_mem_supp _ _).mp h')
        exact ⟨hh, hp, q, hq, this.1.trans hw1, this.2.trans hw2⟩
    have hP' := spath_of_firstOn P w₁ w' Fl hn.2 ih hP
    split_ifs with hy
    · obtain ⟨hh, hp, q, hq, hw1, hw2⟩ := hB l hy List.mem_cons_self
      rcases hq.cases with he | ⟨-, hq⟩
      · obtain rfl := (Prod.mk.inj he).2
        simp only [SStep, hh, hp, Bool.false_eq_true, ↓reduceIte] at hst
        obtain ⟨hfl, rfl⟩ := hst
        refine ⟨hfl, fun q' hq' => ?_, hP'⟩
        rw [show q' = q from mem_singleton.mp hq']
        exact ⟨hw1, hw2⟩
      · obtain ⟨P1, P2, rfl, -⟩ := hq
        exact absurd (by simp) hn.1
    · exact ⟨w₁, hst, hP'⟩

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **A path of the level `0` from a frame trivial on some leaves avoids them.** The input waits
are the first locations on their qubits in the level `0`, plain waits on the raw magic qubits.
So a path avoiding no location, from a frame trivial on the raw magic qubits of the leaves of `Ψ₀`,
avoids `Ψ₀`. -/
theorem spath_lv0_leaves (κ' : (compW A M F Ts).C.L → Bool) {Ψ₀ : Finset (compW A M F Ts).C.L}
    (hΨ : Ψ₀ ⊆ leafW A M F) {w wf : Fr (compW A M F Ts).C.Q} {Fl : (compW A M F Ts).C.L → Bool}
    (hw : ∀ r, Sum.inl r ∈ Ψ₀ → w.1 (leafQ A M F r) = 0 ∧ w.2 (leafQ A M F r) = 0)
    (hs : SPath ((lv0 A M F Ts).slice κ').basis ((lv0 A M F Ts).slice κ').had
      ((lv0 A M F Ts).slice κ').ph ∅ (lv0 A M F Ts).B.prog w wf Fl) :
    SPath ((lv0 A M F Ts).slice κ').basis ((lv0 A M F Ts).slice κ').had
      ((lv0 A M F Ts).slice κ').ph Ψ₀ (lv0 A M F Ts).B.prog w wf Fl := by
  refine spath_of_firstOn _ w wf Fl (lv0 A M F Ts).B.nodup (fun l hl _ => ?_) hs
  obtain ⟨r, -, rfl⟩ := mem_image.mp (hΨ hl)
  exact ⟨((compMagic A M F Ts).wlf κ' r).1, ((compMagic A M F Ts).wlf κ' r).2, leafQ A M F r,
    (compMagic A M F Ts).first r, hw r hl⟩

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **A frame of the raw register off the bad leaves starts a path of the level `0` avoiding the
bad leaves**, with some record flip. -/
theorem exists_spath_off (κ' : (compW A M F Ts).C.L → Bool) {Ψ₀ : Finset (compW A M F Ts).C.L}
    (hΨ : Ψ₀ ⊆ leafW A M F) (u : Fr (Rm × F.Lv))
    (hu : ∀ r, Sum.inl r ∈ Ψ₀ → u.1 r = 0 ∧ u.2 r = 0) :
    ∃ (wf : Fr (compW A M F Ts).C.Q) (Fl : (compW A M F Ts).C.L → Bool),
      SPath ((lv0 A M F Ts).slice κ').basis ((lv0 A M F Ts).slice κ').had
        ((lv0 A M F Ts).slice κ').ph Ψ₀ (lv0 A M F Ts).B.prog
        (ext (jlevel0 (compMagic A M F Ts)).ι u.1, ext (jlevel0 (compMagic A M F Ts)).ι u.2)
          wf Fl := by
  obtain ⟨wf, Fl, hs⟩ := exists_spath ((lv0 A M F Ts).slice κ')
    (ext (jlevel0 (compMagic A M F Ts)).ι u.1, ext (jlevel0 (compMagic A M F Ts)).ι u.2)
  refine ⟨wf, Fl, spath_lv0_leaves A M F Ts κ' hΨ (fun r hr => ?_) hs⟩
  have hι := (compMagic A M F Ts).inj
  exact ⟨(congrFun (ext_comp hι u.1) r).trans (hu r hr).1,
    (congrFun (ext_comp hι u.2) r).trans (hu r hr).2⟩

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- The leaves of the union of the bad sets are the leaves of the bad leaves. -/
theorem mem_leafBad_union {n : ℕ} {Φ Φ' : Finset (jlevelW (compMagic A M F Ts) n).B.L}
    {r : Rm × F.Lv}
    (hr : Sum.inl r ∈ jbadToW (compMagic A M F Ts) n Φ ∪ jbadToW (compMagic A M F Ts) n Φ') :
    r ∈ leafBad A M F Ts n Φ ∪ leafBad A M F Ts n Φ' := by
  classical
  rcases mem_union.mp hr with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ r, h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ r, h⟩)

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **Dead characters vanish**: if the Heisenberg image of the character `a` of the records of
the slice `κ'` of the level `0` is not a Pauli operator, the `a`-th Fourier coefficient of the
Gram matrices of two leaf-faulty runs vanishes. -/
theorem sum_chiR_gBW_dead (κ' : (compW A M F Ts).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F Ts) n).B.L}
    (hΦ : jbadToW (compMagic A M F Ts) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F Ts) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F Ts) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F Ts) n).B.Q → F2)
        ((jlevelW (compMagic A M F Ts) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F Ts n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F Ts n).slice κ') Φ') (a : (compW A M F Ts).C.L → Bool)
    (hW : ((lv0 A M F Ts).slice κ').heis 0 a = none) :
    ∑ κ, (chiR a κ : ℂ) • gBW A M F Ts κ' n N N' κ = 0 := by
  obtain ⟨wf, Fl, hs, hchi⟩ := exists_spath_flip ((lv0 A M F Ts).slice κ') a hW
  have h0 : (MInj.ext (jlevel0 (compMagic A M F Ts)).ι (0 : Fr (Rm × F.Lv)).1,
      MInj.ext (jlevel0 (compMagic A M F Ts)).ι (0 : Fr (Rm × F.Lv)).2) =
        ((0, 0) : Fr (compW A M F Ts).C.Q) :=
    Prod.ext (funext fun z => by simp [MInj.ext, Function.extend]; rfl)
      (funext fun z => by simp [MInj.ext, Function.extend]; rfl)
  have hp : SPath ((lv0 A M F Ts).slice κ').basis ((lv0 A M F Ts).slice κ').had
      ((lv0 A M F Ts).slice κ').ph
      (jbadToW (compMagic A M F Ts) n Φ ∪ jbadToW (compMagic A M F Ts) n Φ')
      (lv0 A M F Ts).B.prog (ext (jlevel0 (compMagic A M F Ts)).ι (0 : Fr (Rm × F.Lv)).1,
        ext (jlevel0 (compMagic A M F Ts)).ι (0 : Fr (Rm × F.Lv)).2) wf Fl := by
    have hp0 := spath_lv0_leaves A M F Ts κ' (union_subset hΦ hΦ') (fun _ _ => ⟨rfl, rfl⟩) hs
    have key : ∀ w : Fr (compW A M F Ts).C.Q, w = (0, 0) →
        SPath ((lv0 A M F Ts).slice κ').basis ((lv0 A M F Ts).slice κ').had
          ((lv0 A M F Ts).slice κ').ph (jbadToW (compMagic A M F Ts) n Φ ∪
            jbadToW (compMagic A M F Ts) n Φ') (lv0 A M F Ts).B.prog w wf Fl := by
      rintro w rfl
      exact hp0
    exact key _ h0
  set t : (compW A M F Ts).C.L → Bool := regRec (lv0 A M F Ts).B.prog Fl
  have ht : chiR a t = -1 := hchi
  have hsh : ∀ κ, gBW A M F Ts κ' n N N' κ = gBW A M F Ts κ' n N N' (κ + t) := fun κ => by
    ext y y'
    have h := gramW_pmat A M F Ts κ' hp n subset_rfl hN hN' (bv y) (bv y') κ
    simp only [Prod.fst_zero, Prod.snd_zero, pmat_zero_zero, one_mulVec] at h
    exact h
  set X := ∑ κ, (chiR a κ : ℂ) • gBW A M F Ts κ' n N N' κ
  have e : X = -X := by
    calc X = ∑ κ, (chiR a κ : ℂ) • gBW A M F Ts κ' n N N' (κ + t) :=
          sum_congr rfl fun κ _ => by rw [← hsh]
      _ = -X := by rw [sum_chiR_shift, ht]; simp [X]
  have : (2 : ℂ) • X = 0 := by rw [two_smul]; nth_rewrite 1 [e]; exact neg_add_cancel X
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **The ideal Heisenberg operator of the record character `a` on the raw register**: the
Heisenberg evolution of `a` through the slice `κ'` of the level `0`, pulled back along the
placement of the raw register. -/
noncomputable def heisR (κ' a : (compW A M F Ts).C.L → Bool) :
    Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ :=
  (isoM (jlevel0 (compMagic A M F Ts)).ι)ᴴ *
    @id (Matrix ((jlevel0 (compMagic A M F Ts)).B.Q → F2)
        ((jlevel0 (compMagic A M F Ts)).B.Q → F2) ℂ)
      (pmatO (((lv0 A M F Ts).slice κ').heis 0 a)) *
    isoM (jlevel0 (compMagic A M F Ts)).ι

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **The Fourier transform of the ideal effects on the raw register** is the raw Heisenberg
operator. -/
theorem sum_chiR_gR (κ' a : (compW A M F Ts).C.L → Bool) :
    ∑ κ, (chiR a κ : ℂ) • gR A M F Ts κ' κ = heisR A M F Ts κ' a := by
  unfold gR heisR
  rw [sum_smul_conj]
  exact congrArg (fun X : Matrix ((jlevel0 (compMagic A M F Ts)).B.Q → F2)
    ((jlevel0 (compMagic A M F Ts)).B.Q → F2) ℂ =>
      (isoM (jlevel0 (compMagic A M F Ts)).ι)ᴴ * X * isoM (jlevel0 (compMagic A M F Ts)).ι)
    (sum_chiR_gE ((lv0 A M F Ts).slice κ') a)

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F))

/-- **A live raw Heisenberg operator is a Pauli operator on the raw register**: the ideal
Heisenberg operator of a live character commutes with the placement of the raw register, as the
raw Heisenberg operator, which is a Hermitian involution. -/
theorem heisR_live (κ' a : (compW A M F Ts).C.L → Bool)
    (ha : ((lv0 A M F Ts).slice κ').heis 0 a ≠ none) :
    @id (Matrix ((jlevel0 (compMagic A M F Ts)).B.Q → F2)
          ((jlevel0 (compMagic A M F Ts)).B.Q → F2) ℂ)
        (pmatO (((lv0 A M F Ts).slice κ').heis 0 a)) * isoM (jlevel0 (compMagic A M F Ts)).ι =
      isoM (jlevel0 (compMagic A M F Ts)).ι * heisR A M F Ts κ' a ∧
    (heisR A M F Ts κ' a)ᴴ = heisR A M F Ts κ' a ∧
      heisR A M F Ts κ' a * heisR A M F Ts κ' a = 1 := by
  set C := (lv0 A M F Ts).slice κ'
  have hg := jgood_level0 (compMagic A M F Ts)
  exact pmatO_isoM_of_zero hg.inj ha
    (sback_fixP C.basis C.had C.ph C.dg a 0 C.prog _ _
      (jlevel0 (compMagic A M F Ts)).range_subset_regT (hg.pf κ')).2 (heis_conjTranspose C a)

end

end LateMagic
