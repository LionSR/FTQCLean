/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistLift

/-!
# The decoded Gram form of leaf-faulty runs: local on the union of the bad leaves

This file proves Lemma 15.7 (p. 312) in Gram form for two fault paths of the scheduled tower with
injection whose level-`0` bad sets consist of leaves (input waits of raw magic states).

The decoded Gram form of their fault runs at the logical record `κ` is
`∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`. Here `gR κ' κ` is the ideal level-`0` effect of `κ` on the raw
register. The operators `X_i` and `Y_i` act on the raw qubits of the union of the two bad leaf
sets and do not depend on `κ`, `ψ` or `φ`.

The argument is the Fourier argument of `QIn.gram_runsI`, with three changes:
* the total Gram matrix over the records is local on the bad leaves instead of scalar;
* the dead characters vanish by a path from the trivial frame, which avoids the leaves;
* the live characters are compared with the ideal level-`0` Heisenberg operators through frames
  trivial on the bad leaves (`QHam.gramW_pmat`).

## Main definitions

* `QHam.gBW`: the matrix of the decoded Gram form in the basis of the raw register.

## Main statements

* `QHam.gram_coarse_jlevelW`: the Gram form with operators local on the union of the bad leaves.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

/-! ### Paths through a prefix of waits, and the commutant of the Pauli operators off a set -/

section Generic

variable {L Q : Type} [DecidableEq Q] [DecidableEq L]

/-- A path avoiding no location avoids every set of locations not met by the program. -/
theorem spath_of_spath_empty {β h p : L → Bool} {A : Finset L} :
    ∀ (P : List (L × Op Q)) (w w' : Fr Q) (Fl : L → Bool), (∀ y ∈ P, y.1 ∉ A) →
      SPath β h p ∅ P w w' Fl → SPath β h p A P w w' Fl
  | [], _, _, _, _, hs => hs
  | y :: P, w, w', Fl, hA, hs => by
    unfold SPath at hs ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false (notMem_empty _))] at hs
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hA y List.mem_cons_self))]
    obtain ⟨w₁, hst, hP⟩ := hs
    exact ⟨w₁, hst, spath_of_spath_empty P w₁ w' Fl (fun z hz => hA z (List.mem_cons_of_mem _ hz))
      hP⟩

/-- **A path through plain waits avoids the waits on which its frame is trivial.** If the
program starts with plain waits (no Hadamard or phase flag), a path avoiding no location avoids
every set `A` of locations that contains no later location and whose waits act on qubits where
the starting frame is trivial. -/
theorem spath_of_waits {β h p : L → Bool} {A : Finset L} (P₂ : List (L × Op Q))
    (hP₂ : ∀ y ∈ P₂, y.1 ∉ A) :
    ∀ (P₁ : List (L × Op Q)) (w w' : Fr Q) (Fl : L → Bool),
      (∀ y ∈ P₁, (∃ q, y.2 = .wait q) ∧ h y.1 = false ∧ p y.1 = false) →
      (∀ y ∈ P₁, y.1 ∈ A → ∀ q ∈ opSupp y.2, w.1 q = 0 ∧ w.2 q = 0) →
      SPath β h p ∅ (P₁ ++ P₂) w w' Fl → SPath β h p A (P₁ ++ P₂) w w' Fl
  | [], w, w', Fl, _, _, hs => spath_of_spath_empty P₂ w w' Fl hP₂ hs
  | y :: P₁, w, w', Fl, hw, htr, hs => by
    obtain ⟨⟨q, hq⟩, hh, hp⟩ := hw y List.mem_cons_self
    have ih := spath_of_waits (β := β) (h := h) (p := p) P₂ hP₂ P₁ w w' Fl
      (fun z hz => hw z (List.mem_cons_of_mem _ hz)) (fun z hz => htr z (List.mem_cons_of_mem _ hz))
    rw [List.cons_append] at hs ⊢
    unfold SPath at hs ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false (notMem_empty _))] at hs
    obtain ⟨w₁, hst, hP⟩ := hs
    rw [hq] at hst
    simp only [SStep, hh, hp, Bool.false_eq_true, ↓reduceIte] at hst
    obtain ⟨hfl, rfl⟩ := hst
    split_ifs with hA
    · exact ⟨hfl, htr y List.mem_cons_self hA, ih hP⟩
    · refine ⟨w₁, ?_, ih hP⟩
      rw [hq]
      simp only [SStep, hh, hp, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hfl, trivial⟩

/-- **A matrix commuting with the Pauli operators off `S` acts only on `S`**: its entries are
invariant under the translations `X_q` and the signs `Z_q` of the qubits `q` outside `S`. -/
theorem isLocalMat_of_pauli [Finite Q] {S : Finset Q} (T : Matrix (Q → F2) (Q → F2) ℂ)
    (hx : ∀ q ∉ S, ∀ y y', T (y + Pi.single q 1) (y' + Pi.single q 1) = T y y')
    (hz : ∀ q ∉ S, ∀ y y', sg (y q) * sg (y' q) * T y y' = T y y') : IsLocalMat S T := by
  refine ⟨fun y y' ⟨q, hq, hne⟩ => ?_, fun y y' z hz' => ?_⟩
  · have h := hz q hq y y'
    have hs : sg (y q) * sg (y' q) = -1 := by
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

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The matrix of the decoded Gram form** of two fault runs of the slice `κ'` of the level `n`
at the logical record `κ`, in the basis of the raw register. -/
noncomputable def gBW (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ)
    (κ : (compW A M F).C.L → Bool) : Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ :=
  fun y y' => gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N (bv y))
    (runW A M F n N' (bv y')) κ

/-- **A fault run of the level `n` is linear in the raw input.** -/
theorem runW_comb (n : ℕ)
    (N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → (Rm × F.Lv → F2) → ℂ) :
    runW A M F n N (fun x => ∑ i ∈ s, c i * f i x) =
      fun p => ∑ i ∈ s, c i * runW A M F n N (f i) p := by
  have h : isoM (jlevelW (compMagic A M F) n).ι *ᵥ (fun x => ∑ i ∈ s, c i * f i x) =
      fun y => ∑ i ∈ s, c i * (isoM (jlevelW (compMagic A M F) n).ι *ᵥ f i) y := by
    funext y
    simp only [mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
  unfold runW
  rw [h, QRead.cfgOf_comb, QRead.runF_comb]

/-- **The decoded Gram form is sesquilinear in the raw inputs**, with the matrix `gBW`. -/
theorem gram_eq_gBW (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    (N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ)
    (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool) :
    gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ) κ =
      star ψ ⬝ᵥ (gBW A M F κ' n N N' κ *ᵥ φ) := by
  have e1 : runW A M F n N ψ = fun p => ∑ y, ψ y * runW A M F n N (bv y) p := by
    conv_lhs => rw [eq_sum_bv ψ]
    exact runW_comb A M F n N univ ψ bv
  have e2 : runW A M F n N' φ = fun p => ∑ y, φ y * runW A M F n N' (bv y) p := by
    conv_lhs => rw [eq_sum_bv φ]
    exact runW_comb A M F n N' univ φ bv
  rw [e1, e2]
  refine (gramQ_comb2 (readQ ((lvn A M F n).slice κ')) ψ φ (fun y => runW A M F n N (bv y))
    (fun y => runW A M F n N' (bv y)) κ).trans ?_
  simp only [dotProduct, mulVec, Pi.star_apply, mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [gBW]
  ring

/-- A fault run of the level `n` is homogeneous in the raw input. -/
theorem runW_smul (n : ℕ)
    (N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ)
    (c : ℂ) (f : (Rm × F.Lv → F2) → ℂ) : runW A M F n N (c • f) = c • runW A M F n N f := by
  have h := runW_comb A M F n N (univ : Finset Unit) (fun _ => c) (fun _ => f)
  simp only [univ_unique, sum_singleton] at h
  exact h

/-- **A path of the level `0` from a frame trivial on some leaves avoids them.** The input waits
come first in the program of the level `0`, as plain waits on the raw magic qubits. So a path
avoiding no location, from a frame trivial on the raw magic qubits of the leaves of `Ψ₀`,
avoids `Ψ₀`. -/
theorem spath_lv0_leaves (κ' : (compW A M F).C.L → Bool) {Ψ₀ : Finset (compW A M F).C.L}
    (hΨ : Ψ₀ ⊆ leafW A M F) {w wf : Fr (compW A M F).C.Q} {Fl : (compW A M F).C.L → Bool}
    (hw : ∀ r, Sum.inl r ∈ Ψ₀ → w.1 (leafQ A M F r) = 0 ∧ w.2 (leafQ A M F r) = 0)
    (hs : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph ∅ (lv0 A M F).B.prog w wf Fl) :
    SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog w wf Fl := by
  refine spath_of_waits ((comp A M F).C.prog.map fun x => (Sum.inr x.1, x.2)) (fun y hy hyΨ => ?_)
    (((univ : Finset (Rm × F.Lv)).toList.map fun r => (r, Op.wait (leafQ A M F r))).map
      fun x => (Sum.inl x.1, x.2)) w wf Fl (fun y hy => ?_) (fun y hy hyΨ q hq => ?_) hs
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    obtain ⟨r, -, hr⟩ := mem_image.mp (hΨ hyΨ)
    exact Sum.inl_ne_inr hr
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨⟨_, rfl⟩, rfl, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
    rw [show q = leafQ A M F r from mem_singleton.mp hq]
    exact hw r hyΨ

/-- **A frame of the raw register off the bad leaves starts a path of the level `0` avoiding the
bad leaves**, with some record flip. -/
theorem exists_spath_off (κ' : (compW A M F).C.L → Bool) {Ψ₀ : Finset (compW A M F).C.L}
    (hΨ : Ψ₀ ⊆ leafW A M F) (u : Fr (Rm × F.Lv))
    (hu : ∀ r, Sum.inl r ∈ Ψ₀ → u.1 r = 0 ∧ u.2 r = 0) :
    ∃ (wf : Fr (compW A M F).C.Q) (Fl : (compW A M F).C.L → Bool),
      SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
        ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
        (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl := by
  obtain ⟨wf, Fl, hs⟩ := exists_spath ((lv0 A M F).slice κ')
    (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2)
  refine ⟨wf, Fl, spath_lv0_leaves A M F κ' hΨ (fun r hr => ?_) hs⟩
  have hι := (compMagic A M F).inj
  exact ⟨(congrFun (ext_comp hι u.1) r).trans (hu r hr).1,
    (congrFun (ext_comp hι u.2) r).trans (hu r hr).2⟩

/-- The leaves of the union of the bad sets are the leaves of the bad leaves. -/
theorem mem_leafBad_union {n : ℕ} {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L} {r : Rm × F.Lv}
    (hr : Sum.inl r ∈ jbadToW (compMagic A M F) n Φ ∪ jbadToW (compMagic A M F) n Φ') :
    r ∈ leafBad A M F n Φ ∪ leafBad A M F n Φ' := by
  classical
  rcases mem_union.mp hr with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ r, h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ r, h⟩)

/-- **The total Gram matrix is local on the bad leaves**: summed over the logical records, the
Gram matrix of two leaf-faulty runs acts only on the raw qubits of the union of their bad
leaves. -/
theorem isLocalMat_sum_gBW (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') :
    IsLocalMat (leafBad A M F n Φ ∪ leafBad A M F n Φ') (∑ κ, gBW A M F κ' n N N' κ) := by
  have hΨ := union_subset hΦ hΦ'
  refine isLocalMat_of_pauli _ (fun q hq y y' => ?_) (fun q hq y y' => ?_)
  · obtain ⟨wf, Fl, hp⟩ := exists_spath_off A M F κ' hΨ (Pi.single q 1, 0) fun r hr =>
      ⟨Pi.single_eq_of_ne (by rintro rfl; exact hq (mem_leafBad_union A M F hr)) _, rfl⟩
    have h := fun κ => gramW_pmat A M F κ' hp n subset_rfl hN hN' (bv y) (bv y') κ
    simp only [pmat_x_bv] at h
    simp only [Matrix.sum_apply]
    exact (sum_congr rfl fun κ _ => h κ).trans
      (Fintype.sum_equiv (Equiv.addRight _) _ _ fun _ => rfl)
  · obtain ⟨wf, Fl, hp⟩ := exists_spath_off A M F κ' hΨ (0, Pi.single q 1) fun r hr =>
      ⟨rfl, Pi.single_eq_of_ne (by rintro rfl; exact hq (mem_leafBad_union A M F hr)) _⟩
    have h : ∀ κ, sg (y q) * sg (y' q) * gBW A M F κ' n N N' κ y y' =
        gBW A M F κ' n N N'
          (κ + (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) y y' := fun κ => by
      have h0 := gramW_pmat A M F κ' hp n subset_rfl hN hN' (bv y) (bv y') κ
      simp only [pmat_z_bv, runW_smul] at h0
      refine Eq.trans ?_ (Eq.trans (gramQ_smul (readQ ((lvn A M F n).slice κ')) _ _
        (runW A M F n N (bv y)) (runW A M F n N' (bv y')) κ).symm h0)
      simp only [star_sg, single_dotProduct, one_mul]
      rfl
    simp only [Matrix.sum_apply, mul_sum]
    exact (sum_congr rfl fun κ _ => h κ).trans
      (Fintype.sum_equiv (Equiv.addRight _) _ _ fun _ => rfl)

/-- **Dead characters vanish**: if the Heisenberg image of the character `a` of the records of
the slice `κ'` of the level `0` is not a Pauli operator, the `a`-th Fourier coefficient of the
Gram matrices of two leaf-faulty runs vanishes. -/
theorem sum_chiR_gBW_dead (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') (a : (compW A M F).C.L → Bool)
    (hW : ((lv0 A M F).slice κ').heis 0 a = none) :
    ∑ κ, (chiR a κ : ℂ) • gBW A M F κ' n N N' κ = 0 := by
  obtain ⟨wf, Fl, hs, hchi⟩ := exists_spath_flip ((lv0 A M F).slice κ') a hW
  have h0 : (MInj.ext (jlevel (compMagic A M F) 0).ι (0 : Fr (Rm × F.Lv)).1,
      MInj.ext (jlevel (compMagic A M F) 0).ι (0 : Fr (Rm × F.Lv)).2) =
        ((0, 0) : Fr (compW A M F).C.Q) :=
    Prod.ext (funext fun z => by simp [MInj.ext, Function.extend]; rfl)
      (funext fun z => by simp [MInj.ext, Function.extend]; rfl)
  have hp : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph (jbadToW (compMagic A M F) n Φ ∪ jbadToW (compMagic A M F) n Φ')
      (lv0 A M F).B.prog (ext (jlevel (compMagic A M F) 0).ι (0 : Fr (Rm × F.Lv)).1,
        ext (jlevel (compMagic A M F) 0).ι (0 : Fr (Rm × F.Lv)).2) wf Fl := by
    have hp0 := spath_lv0_leaves A M F κ' (union_subset hΦ hΦ') (fun _ _ => ⟨rfl, rfl⟩) hs
    have key : ∀ w : Fr (compW A M F).C.Q, w = (0, 0) →
        SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
          ((lv0 A M F).slice κ').ph (jbadToW (compMagic A M F) n Φ ∪
            jbadToW (compMagic A M F) n Φ') (lv0 A M F).B.prog w wf Fl := by
      rintro w rfl
      exact hp0
    exact key _ h0
  set t : (compW A M F).C.L → Bool := regRec (lv0 A M F).B.prog Fl
  have ht : chiR a t = -1 := hchi
  have hsh : ∀ κ, gBW A M F κ' n N N' κ = gBW A M F κ' n N N' (κ + t) := fun κ => by
    ext y y'
    have h := gramW_pmat A M F κ' hp n subset_rfl hN hN' (bv y) (bv y') κ
    simp only [Prod.fst_zero, Prod.snd_zero, pmat_zero_zero, one_mulVec] at h
    exact h
  set X := ∑ κ, (chiR a κ : ℂ) • gBW A M F κ' n N N' κ
  have e : X = -X := by
    calc X = ∑ κ, (chiR a κ : ℂ) • gBW A M F κ' n N N' (κ + t) :=
          sum_congr rfl fun κ _ => by rw [← hsh]
      _ = -X := by rw [sum_chiR_shift, ht]; simp [X]
  have : (2 : ℂ) • X = 0 := by rw [two_smul]; nth_rewrite 1 [e]; exact neg_add_cancel X
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

-- SKEL unit=g15.dist_coarse size=L route=eq_of_chiR_smul; dead terms vanish; live = Λ_S of ideal
/-- **Lemma 15.7 in Gram form for leaf-faulty runs** (operators on the union of the bad leaves).
For two fault paths of the level `n` whose level-`0` bad sets are leaves, there are operators
`X_i`, `Y_i` on the raw qubits of the union of their bad leaves such that, for all raw inputs and
logical records, the decoded Gram form of the runs is `∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`. -/
theorem gram_coarse_jlevelW (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') :
    ∃ (m : ℕ) (X Y : Fin m → Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ),
      (∀ i, IsLocalMat (leafBad A M F n Φ ∪ leafBad A M F n Φ') (X i)) ∧
      (∀ i, IsLocalMat (leafBad A M F n Φ ∪ leafBad A M F n Φ') (Y i)) ∧
      ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
        gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ) κ =
          ∑ i, star (X i *ᵥ ψ) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y i *ᵥ φ)) := by
  sorry

end QHam
