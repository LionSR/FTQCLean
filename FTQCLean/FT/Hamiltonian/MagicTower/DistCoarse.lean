/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicTower.DistLift

/-!
# The decoded Gram form of leaf-faulty runs: the matrix and its dead characters

This file prepares Lemma 15.7 (p. 312) in Gram form for two fault paths of the scheduled tower
with injection whose level-`0` bad sets consist of leaves (input waits of raw magic states).

The decoded Gram form of their fault runs at the logical record `κ` is sesquilinear in the raw
inputs, with the matrix `gBW` in the basis of the raw register. Its Fourier coefficients at the
dead characters of the records vanish (`QHam.SMagic.sum_chiR_gBW_dead`), by a path from the
trivial frame, which avoids the bad leaves (`QHam.SMagic.gramW_pmat`). The live characters need the
support of the runs (`FTQCLean.FT.Hamiltonian.MagicTower.RwSupport`).

## Main definitions

* `QHam.SMagic.gBW`: the matrix of the decoded Gram form in the basis of the raw register.

## Main statements

* `QHam.SMagic.sum_chiR_gBW_dead`: the dead characters vanish.

The Gram form with operators on the union of the bad leaves, `QHam.gram_coarse_rw`, is in
`FTQCLean.FT.Hamiltonian.MagicTower.RwCoarse`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

/-! ### Paths through first waits, and the commutant of the Pauli operators off a set -/

section Generic

variable {L Q : Type} [DecidableEq Q] [DecidableEq L]

/-- **A path through first waits avoids them.** In a program with distinct locations, let every
location of `B` met by the program be a plain wait on a qubit `q` (no Hadamard or phase flag), the
first location on `q`, on which the starting frame is trivial. Then a path avoiding no location
avoids `B`. -/
theorem spath_of_firstOn {β h p : L → Bool}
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
      · have := sstep_frame hst q fun h' => hqy ((mem_opSupp_iff _ _).mp h')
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

/-- **A matrix commuting with the Pauli operators off `S` acts only on `S`**: its entries are
invariant under the translations `X_q` and the signs `Z_q` of the qubits `q` outside `S`. -/
theorem isLocalMat_of_pauli [Finite Q] {S : Finset Q} (T : Matrix (Q → F2) (Q → F2) ℂ)
    (hx : ∀ q ∉ S, ∀ y y', T (y + Pi.single q 1) (y' + Pi.single q 1) = T y y')
    (hz : ∀ q ∉ S, ∀ y y', F2.sign ℂ (y q) * F2.sign ℂ (y' q) * T y y' = T y y') : IsLocalMat S T :=
      by
  refine ⟨fun y y' ⟨q, hq, hne⟩ => ?_, fun y y' z hz' => ?_⟩
  · have h := hz q hq y y'
    have hs : F2.sign ℂ (y q) * F2.sign ℂ (y' q) = -1 := by
      rcases F2.eq_zero_or_eq_one (y q) with h1 | h1 <;>
        rcases F2.eq_zero_or_eq_one (y' q) with h2 | h2 <;> simp_all
    rw [hs] at h
    have : (2 : ℂ) * T y y' = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  · have := Fintype.ofFinite Q
    have key : ∀ (U : Finset Q) (z : Q → F2), (∀ q ∉ U, z q = 0) → (∀ q ∈ S, z q = 0) →
        T (y + z) (y' + z) = T y y' := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro z hz _
        have : z = 0 := funext fun q => hz q (notMem_empty q)
        rw [this, add_zero, add_zero]
      | insert j U hj ih =>
        intro z hzU hzS
        by_cases hzj : z j = 0
        · exact ih z (fun q hq => by
            by_cases hqj : q = j
            · rw [hqj]; exact hzj
            · exact hzU q (by simp [hqj, hq])) hzS
        · have hjS : j ∉ S := fun h => hzj (hzS j h)
          have hz1 : z j = 1 := (F2.eq_zero_or_eq_one (z j)).resolve_left hzj
          have e : ∀ v : Q → F2, v + z = v + (z + Pi.single j 1) + Pi.single j 1 := fun v => by
            rw [add_assoc, add_assoc, F2.vec_add_self, add_zero]
          rw [e y, e y', hx j hjS]
          refine ih (z + Pi.single j 1) (fun q hq => ?_) fun q hq => ?_
          · by_cases hqj : q = j
            · subst hqj
              simp [hz1]
              rfl
            · rw [Pi.add_apply, Pi.single_eq_of_ne hqj, add_zero]
              exact hzU q (by simp [hqj, hq])
          · have hqj : q ≠ j := fun h => hjS (h ▸ hq)
            rw [Pi.add_apply, Pi.single_eq_of_ne hqj, add_zero]
            exact hzS q hq
    exact key univ z (fun q hq => absurd (mem_univ q) hq) hz'

end Generic

namespace SMagic

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] {𝓜 : Type}
  [SMagic 𝓜 A R] (M : 𝓜)

/-- **The matrix of the decoded Gram form** of two fault runs of the slice `κ'` of the level `n`
at the logical record `κ`, in the basis of the raw register. -/
noncomputable def gBW (κ' : A.C.L → Bool) (n : ℕ)
    (N N' : (jlevelW M n).B.L → Bool →
      Matrix ((jlevelW M n).B.Q → F2)
        ((jlevelW M n).B.Q → F2) ℂ)
    (κ : A.C.L → Bool) : Matrix (R → F2) (R → F2) ℂ :=
  fun y y' => gramQ (readQ ((lvn M n).slice κ')) (runW M n N (bv y))
    (runW M n N' (bv y')) κ

/-- **A fault run of the level `n` is linear in the raw input.** -/
theorem runW_comb (n : ℕ)
    (N : (jlevelW M n).B.L → Bool →
      Matrix ((jlevelW M n).B.Q → F2)
        ((jlevelW M n).B.Q → F2) ℂ)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → (R → F2) → ℂ) :
    runW M n N (fun x => ∑ i ∈ s, c i * f i x) =
      fun p => ∑ i ∈ s, c i * runW M n N (f i) p := by
  have h : isoM (jlevelW M n).ι *ᵥ (fun x => ∑ i ∈ s, c i * f i x) =
      fun y => ∑ i ∈ s, c i * (isoM (jlevelW M n).ι *ᵥ f i) y := by
    funext y
    simp only [mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
  unfold runW
  rw [h, QRead.cfgOf_comb, QRead.runF_comb]

/-- **The decoded Gram form is sesquilinear in the raw inputs**, with the matrix `gBW`. -/
theorem gram_eq_gBW (κ' : A.C.L → Bool) (n : ℕ)
    (N N' : (jlevelW M n).B.L → Bool →
      Matrix ((jlevelW M n).B.Q → F2)
        ((jlevelW M n).B.Q → F2) ℂ)
    (ψ φ : (R → F2) → ℂ) (κ : A.C.L → Bool) :
    gramQ (readQ ((lvn M n).slice κ')) (runW M n N ψ) (runW M n N' φ) κ =
      star ψ ⬝ᵥ (gBW M κ' n N N' κ *ᵥ φ) := by
  have e1 : runW M n N ψ = fun p => ∑ y, ψ y * runW M n N (bv y) p := by
    conv_lhs => rw [eq_sum_bv ψ]
    exact runW_comb M n N univ ψ bv
  have e2 : runW M n N' φ = fun p => ∑ y, φ y * runW M n N' (bv y) p := by
    conv_lhs => rw [eq_sum_bv φ]
    exact runW_comb M n N' univ φ bv
  rw [e1, e2]
  refine (gramQ_comb2 (readQ ((lvn M n).slice κ')) ψ φ (fun y => runW M n N (bv y))
    (fun y => runW M n N' (bv y)) κ).trans ?_
  simp only [dotProduct, mulVec, Pi.star_apply, mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [gBW]
  ring

/-- **A path of the level `0` from a frame trivial on some leaves avoids them.** The input waits
are the first locations on the raw magic qubits, plain waits. So a path
avoiding no location, from a frame trivial on the raw magic qubits of the leaves of `Ψ₀`,
avoids `Ψ₀`. -/
theorem spath_lv0_leaves (κ' : A.C.L → Bool) {Ψ₀ : Finset A.C.L}
    (hΨ : Ψ₀ ⊆ leaves M) {w wf : Fr A.C.Q} {Fl : A.C.L → Bool}
    (hw : ∀ r, (jlev0 M).wl r ∈ Ψ₀ → w.1 ((jlev0 M).ι r) = 0 ∧ w.2 ((jlev0 M).ι r) = 0)
    (hs : SPath ((lv0 M).slice κ').basis ((lv0 M).slice κ').had
      ((lv0 M).slice κ').ph ∅ (lv0 M).B.prog w wf Fl) :
    SPath ((lv0 M).slice κ').basis ((lv0 M).slice κ').had
      ((lv0 M).slice κ').ph Ψ₀ (lv0 M).B.prog w wf Fl := by
  refine spath_of_firstOn _ w wf Fl (lv0 M).B.nodup (fun l hl _ => ?_) hs
  obtain ⟨r, -, rfl⟩ := mem_image.mp (hΨ hl)
  have hg := jgood_lev0 M
  exact ⟨(hg.wlf κ' r).1, (hg.wlf κ' r).2, (jlev0 M).ι r, hg.first r, hw r hl⟩

/-- **A frame of the raw register off the bad leaves starts a path of the level `0` avoiding the
bad leaves**, with some record flip. -/
theorem exists_spath_off (κ' : A.C.L → Bool) {Ψ₀ : Finset A.C.L}
    (hΨ : Ψ₀ ⊆ leaves M) (u : Fr R)
    (hu : ∀ r, (jlev0 M).wl r ∈ Ψ₀ → u.1 r = 0 ∧ u.2 r = 0) :
    ∃ (wf : Fr A.C.Q) (Fl : A.C.L → Bool),
      SPath ((lv0 M).slice κ').basis ((lv0 M).slice κ').had
        ((lv0 M).slice κ').ph Ψ₀ (lv0 M).B.prog
        (ext (jlev0 M).ι u.1, ext (jlev0 M).ι u.2) wf Fl := by
  obtain ⟨wf, Fl, hs⟩ := exists_spath ((lv0 M).slice κ')
    (ext (jlev0 M).ι u.1, ext (jlev0 M).ι u.2)
  refine ⟨wf, Fl, spath_lv0_leaves M κ' hΨ (fun r hr => ?_) hs⟩
  have hι := (jgood_lev0 M).inj
  exact ⟨(congrFun (ext_comp hι u.1) r).trans (hu r hr).1,
    (congrFun (ext_comp hι u.2) r).trans (hu r hr).2⟩

/-- The leaves of the union of the bad sets are the leaves of the bad leaves. -/
theorem mem_leafBad_union {n : ℕ} {Φ Φ' : Finset (jlevelW M n).B.L} {r : R}
    (hr : (jlev0 M).wl r ∈ jbadToW M n Φ ∪ jbadToW M n Φ') :
    r ∈ leafBad M n Φ ∪ leafBad M n Φ' := by
  classical
  rcases mem_union.mp hr with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ r, h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ r, h⟩)

/-- **Dead characters vanish**: if the Heisenberg image of the character `a` of the records of
the slice `κ'` of the level `0` is not a Pauli operator, the `a`-th Fourier coefficient of the
Gram matrices of two leaf-faulty runs vanishes. -/
theorem sum_chiR_gBW_dead (κ' : A.C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW M n).B.L}
    (hΦ : jbadToW M n Φ ⊆ leaves M)
    (hΦ' : jbadToW M n Φ' ⊆ leaves M)
    {N N' : (jlevelW M n).B.L → Bool →
      Matrix ((jlevelW M n).B.Q → F2)
        ((jlevelW M n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn M n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn M n).slice κ') Φ') (a : A.C.L → Bool)
    (hW : ((lv0 M).slice κ').heis 0 a = none) :
    ∑ κ, (chiR a κ : ℂ) • gBW M κ' n N N' κ = 0 := by
  obtain ⟨wf, Fl, hs, hchi⟩ := exists_spath_flip ((lv0 M).slice κ') a hW
  have h0 : (MInj.ext (jlev0 M).ι (0 : Fr R).1,
      MInj.ext (jlev0 M).ι (0 : Fr R).2) =
        ((0, 0) : Fr A.C.Q) :=
    Prod.ext (funext fun z => by simp [MInj.ext, Function.extend]; rfl)
      (funext fun z => by simp [MInj.ext, Function.extend]; rfl)
  have hp : SPath ((lv0 M).slice κ').basis ((lv0 M).slice κ').had
      ((lv0 M).slice κ').ph (jbadToW M n Φ ∪ jbadToW M n Φ')
      (lv0 M).B.prog (ext (jlev0 M).ι (0 : Fr R).1,
        ext (jlev0 M).ι (0 : Fr R).2) wf Fl := by
    have hp0 := spath_lv0_leaves M κ' (union_subset hΦ hΦ') (fun _ _ => ⟨rfl, rfl⟩) hs
    have key : ∀ w : Fr A.C.Q, w = (0, 0) →
        SPath ((lv0 M).slice κ').basis ((lv0 M).slice κ').had
          ((lv0 M).slice κ').ph (jbadToW M n Φ ∪
            jbadToW M n Φ') (lv0 M).B.prog w wf Fl := by
      rintro w rfl
      exact hp0
    exact key _ h0
  set t : A.C.L → Bool := regRec (lv0 M).B.prog Fl
  have ht : chiR a t = -1 := hchi
  have hsh : ∀ κ, gBW M κ' n N N' κ = gBW M κ' n N N' (κ + t) := fun κ => by
    ext y y'
    have h := gramW_pmat M κ' hp n subset_rfl hN hN' (bv y) (bv y') κ
    simp only [Prod.fst_zero, Prod.snd_zero, pmat_zero_zero, one_mulVec] at h
    exact h
  set X := ∑ κ, (chiR a κ : ℂ) • gBW M κ' n N N' κ
  have e : X = -X := by
    calc X = ∑ κ, (chiR a κ : ℂ) • gBW M κ' n N N' (κ + t) :=
          sum_congr rfl fun κ _ => by rw [← hsh]
      _ = -X := by rw [sum_chiR_shift, ht]; simp [X]
  have : (2 : ℂ) • X = 0 := by rw [two_smul]; nth_rewrite 1 [e]; exact neg_add_cancel X
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

end SMagic

end QHam
