/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicReduction
import FTQCLean.FT.Hamiltonian.UnivSupport
import FTQCLean.FT.Hamiltonian.DistLift
import FTQCSkel.FT.LateMagic.Tower

/-!
# Level reduction and lifts of paths in the tower with late magic states

Lemma 14.5 and Theorem 14.6 with an injection prefix (Gottesman, Section 13.2, Section 14.3), for
the tower `LateMagic.jlevelW`: the statements of `QHam.exists_bornLawI_jbad`,
`QHam.exists_bornLawI_jbadToW` and `QHam.spath_jlevelW` for the invariants `LateMagic.JGood`
and the schedule with late encoders.
-/

open Matrix Finset

namespace LateMagic

open Matrix Finset
open scoped ComplexOrder
open CSSTower HTower STower ATower MTower MInj DistillTower
open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit MTower MInj QFF
open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit MTower MInj QFF DistillTower
open QHam MInj


section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **Level reduction of one logical record** (Lemma 14.5 and Theorem 14.6 with an injection
prefix): the circuit of the record `κ` at the next level, with Pauli faults confined to `Φ`, has
the outcome distribution of the circuit of `κ` at the level with Pauli faults confined to the
bad locations of `Φ`. -/
theorem exists_bornLawI_jbad (lv : JLevel A R) (hg : JGood A lv)
    {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ) (κ : A.C.L → Bool)
    {Φ : Finset lv.next.B.L} {F : lv.next.B.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : lv.B.L → Fault, (∀ l, l ∉ jbad lv Φ → G l = 0) ∧
      bornLawI ((lv.toI σ).slice κ) (lv.toI σ).inp G =
        bornLawI ((lv.next.toI σ).slice κ) (lv.next.toI σ).inp F := by
  have hP : PrepFirstS (Set.range lv.ι) lv.fP := by
    rw [← lv.coe_regT]
    exact prepFirstS_fixP lv.range_subset_regT (hg.pf κ).prepFirst
  obtain ⟨G', h1, h2⟩ := bornLawI_inj (C := fixT ((lv.toI σ).slice κ) lv.regT) hg.inj hP
    (wl := lv.wl) (fun r => firstOn_fixP (lv.mem_regT r) (hg.first r))
    (fun r => (hg.wlf κ r).1) (fun r => (hg.wlf κ r).2) hσ hF
  refine ⟨G', h1, ?_⟩
  rw [← bornLawI_fixT ((lv.toI σ).slice κ) lv.range_subset_regT (hg.pf κ)]
  exact h2

end

section

variable {Out : Type}
variable {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **Level reduction of one logical record, down the scheduled tower**: the circuit of the
record `κ` at the level `n` with Pauli faults confined to `Φ` has the outcome distribution of
the circuit of `κ` with Pauli faults confined to `jbadToW M n Φ`. -/
theorem exists_bornLawI_jbadToW (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (κ : A.C.L → Bool) (n : ℕ) {Φ : Finset (jlevelW M n).B.L}
    {F : (jlevelW M n).B.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : (jlevel0 M).B.L → Fault, (∀ l, l ∉ jbadToW M n Φ → G l = 0) ∧
      bornLawI (((jlevel0 M).toI σ).slice κ) ((jlevel0 M).toI σ).inp G =
        bornLawI (((jlevelW M n).toI σ).slice κ) ((jlevelW M n).toI σ).inp F := by
  induction n with
  | zero =>
    obtain ⟨G, hG, e⟩ := exists_bornLawI_fillW (jlevel0 M) M.sched hσ κ F
    refine ⟨G, fun l hl => hG l fun x hx => hF x fun hxΦ => hl ?_, e⟩
    exact mem_image.mpr ⟨x, hxΦ, hx⟩
  | succ n ih =>
    obtain ⟨G₁, hG₁, e₁⟩ :=
      exists_bornLawI_fillW (jlevelW M n).next (isSched_linjTime M n) hσ κ F
    obtain ⟨G₂, hG₂, e₂⟩ := exists_bornLawI_jbad (jlevelW M n) (jgood_levelW M n) hσ κ
      (Φ := Φ.image (wattr (jlevelW M n).next.B.prog ((jlevelW M n).linjTime (jtimeW M n))))
      (F := G₁) fun l hl => hG₁ l fun x hx => hF x fun hxΦ => hl (mem_image.mpr ⟨x, hxΦ, hx⟩)
    obtain ⟨G, hG, e⟩ := ih (Φ := jbadW (jlevelW M n) (jtimeW M n) Φ) hG₂
    exact ⟨G, hG, e.trans (e₂.trans e₁)⟩

end

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The lift of a path through one level of the tower with injection.** Let a path of the slice
`κ'` of a good level avoid `Ψ`, from the frame `X^{u.1} Z^{u.2}` of the register placed on the
register qubits. Then for any two fault paths of the next level whose bad sets lie in `Ψ`, there
is a path of the slice `κ'` of the next level avoiding both, from the frame `X^{u.1} Z^{u.2}` of
the register placed on the input qubits of the encoders, whose record flip the decoder of `FT`
turns into the record flip of the given path. -/
theorem spath_next {lv : JLevel A R} (hg : JGood A lv) (σ : Matrix (R → F2) (R → F2) ℂ)
    (κ' : A.C.L → Bool) {Ψ : Finset lv.B.L} {u : Fr R} {W : Fr lv.B.Q} {Fl : lv.B.L → Bool}
    (hpath : SPath ((lv.toI σ).slice κ').basis ((lv.toI σ).slice κ').had
      ((lv.toI σ).slice κ').ph Ψ lv.B.prog (ext lv.ι u.1, ext lv.ι u.2) W Fl)
    {Φ Φ' : Finset lv.next.B.L} (hΦ : jbad lv Φ ∪ jbad lv Φ' ⊆ Ψ) :
    ∃ (W' : Fr lv.next.B.Q) (F' : lv.next.B.L → Bool),
      SPath ((lv.next.toI σ).slice κ').basis ((lv.next.toI σ).slice κ').had
        ((lv.next.toI σ).slice κ').ph (Φ ∪ Φ') lv.next.B.prog
        (ext lv.next.ι u.1, ext lv.next.ι u.2) W' F' ∧
      ∀ ρ : lv.next.B.L → Bool, decRecS lv.fP (lv.hadK κ') (lv.phK κ') lv.B.basis false
          ((ρ + regRec lv.next.B.prog F') ∘ Sum.inr) =
        decRecS lv.fP (lv.hadK κ') (lv.phK κ') lv.B.basis false (ρ ∘ Sum.inr) +
          regRec lv.B.prog Fl := by
  set D := fixT ((lv.toI σ).slice κ') lv.regT with hD
  have hext : ∀ (t : R → F2) r, ext lv.ι t (lv.ι r) = t r := fun t r =>
    congrFun (ext_comp hg.inj t) r
  have hoffR : ∀ (t : R → F2) q, q ∉ lv.regT → ext lv.ι t q = 0 := fun t q hq =>
    ext_off t fun h => hq (lv.range_subset_regT h)
  have hfix : SPath D.basis D.had D.ph Ψ D.prog (ext lv.ι u.1, ext lv.ι u.2) W Fl :=
    spath_fixP lv.B.prog lv.regT (Set.range lv.ι) _ W (fun _ hq => lv.range_subset_regT hq)
      (hg.pf κ') (fun q hq => ⟨hoffR u.1 q hq, hoffR u.2 q hq⟩) hpath
  obtain ⟨cur, W₁, Fs, hs, hcw⟩ :=
    liftI D Ψ _ W Fl hfix (phiS D lv.wl Φ) (phiS D lv.wl Φ') hΦ
  have hzero : ∀ r k, (Sum.inl (r, k) : lv.next.B.L) ∈ Φ ∪ Φ' → u.1 r = 0 ∧ u.2 r = 0 := by
    intro r k hk
    obtain ⟨i, hi⟩ := exists_lw_eq_one (cur (lv.ι r))
    have hf := firstOn_ft (firstOn_fixP (lv.mem_regT r) (hg.first r)) i
    have hmem : gs D.prog (lv.wl r) (Sum.inr (false, i)) ∈
        phiS D lv.wl Φ ∪ phiS D lv.wl Φ' := by
      rcases Finset.mem_union.mp hk with h | h
      · exact Finset.mem_union_left _ (mem_phiS_of_wait (C := D) h i)
      · exact Finset.mem_union_right _ (mem_phiS_of_wait (C := D) h i)
    obtain ⟨h1, h2⟩ := spath_zero_of_firstOn hs hf hmem
    change ext lv.ι u.1 (lv.ι r) * lw (cur (lv.ι r)) i = 0 at h1
    change ext lv.ι u.2 (lv.ι r) * lw (cur (lv.ι r)) i = 0 at h2
    rw [hext, hi, mul_one] at h1 h2
    exact ⟨h1, h2⟩
  have hnι : ∀ r, lv.next.ι r = (dB D (lv.ι r), 2) := fun _ => rfl
  have hinjN : Function.Injective lv.next.ι := injQ_injective hg.inj
  have hS : ∀ r (i : Fin 7) (t : R → F2), ext lv.next.ι t (dB D (lv.ι r), i) =
      (Pi.single 2 (t r) : Fin 7 → F2) i := fun r i t => by
    by_cases hi : i = 2
    · subst hi
      rw [Pi.single_eq_same]
      change ext lv.next.ι t (lv.next.ι r) = t r
      exact congrFun (ext_comp hinjN t) r
    · rw [Pi.single_eq_of_ne hi]
      refine ext_off t fun ⟨r', hr'⟩ => hi ?_
      rw [hnι] at hr'
      exact (congrArg Prod.snd hr').symm
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Finset (R × Fin 18),
      ∀ l, l ∈ A₀ ↔ (Sum.inl l : lv.next.B.L) ∈ Φ ∪ Φ' := by
    classical
    exact ⟨Finset.univ.filter fun l => (Sum.inl l : lv.next.B.L) ∈ Φ ∪ Φ', fun l => by simp⟩
  have hpre := spath_epre (ι := fun r => dB D (lv.ι r)) (dB_injective hg.inj) A₀ u.1 u.2
    (fun r => cur (lv.ι r)) (ext lv.next.ι u.1, ext lv.next.ι u.2)
    (encF D.prog cur (ext lv.ι u.1, ext lv.ι u.2)) (fun r i => ⟨hS r i u.1, hS r i u.2⟩)
    (fun r i => ⟨by
      change ext lv.ι u.1 (lv.ι r) * _ = _
      rw [hext], by
      change ext lv.ι u.2 (lv.ι r) * _ = _
      rw [hext]⟩)
    (fun q hq => ?_) (fun r k hk => hzero r k ((hA₀ _).mp hk))
  · have hinl := spath_map_inl (sft D).basis (sft D).had (sft D).ph (A := Φ ∪ Φ') Fs _ _ _
      (fun y _ hy => (hA₀ _).mpr hy) hpre
    have hinr := spath_map_inr (fun x : R × Fin 18 => MInj.encBasis x.2) (fun _ => false)
      (fun _ => false) (A := Φ ∪ Φ') (fun _ => false) _ _ _ (fun y _ hy => ?_) hs
    · refine ⟨W₁, Sum.elim (fun _ => false) Fs, spath_append _ _ _ _ _ _ _ _ _ _ hinl hinr,
        fun ρ => ?_⟩
      have h2 := decRecS_add (P := lv.fP) D.nodup hcw (lv.hadK κ') (lv.phK κ') lv.B.basis false
        (fun x hx hm => regRec_apply_of_notMeas _ _ _ fun z hz hzl => by
          rw [List.inj_on_of_nodup_map D.nodup hz hx hzl]
          exact hm)
        (fun l hl => absurd (D.complete l) hl) (ρ ∘ Sum.inr)
      refine (congrArg (decRecS lv.fP (lv.hadK κ') (lv.phK κ') lv.B.basis false) ?_).trans
        (h2.trans (congrArg (_ + ·) (regRec_fixP lv.regT lv.B.prog Fl)))
      funext l
      exact congrArg (ρ (Sum.inr l) + ·) (regRec_append_map_inr (injPre D lv.ι).prog
        (sft D).prog (Sum.elim (fun _ => false) Fs) l)
    · rcases Finset.mem_union.mp hy with h | h
      · exact Finset.mem_union_left _ (mem_phiS_of_inr (C := D) h)
      · exact Finset.mem_union_right _ (mem_phiS_of_inr (C := D) h)
  · obtain ⟨qb, i⟩ := q
    have hq' : (qb, i) ∉ Set.range lv.next.ι := fun ⟨r, hr⟩ => hq ⟨r, (congrArg Prod.fst hr)⟩
    have z1 : ext lv.next.ι u.1 (qb, i) = 0 := ext_off u.1 hq'
    have z2 : ext lv.next.ι u.2 (qb, i) = 0 := ext_off u.2 hq'
    rcases qb with q | b
    · have hqr : q ∉ lv.regT := fun h => by
        obtain ⟨r, hr⟩ : q ∈ Set.range lv.ι := by
          rw [← lv.coe_regT]
          exact h
        exact hq ⟨r, congrArg Sum.inl hr⟩
      exact ⟨(congrArg (· * lw (cur q) i) (hoffR u.1 q hqr)).trans ((zero_mul _).trans z1.symm),
        (congrArg (· * lw (cur q) i) (hoffR u.2 q hqr)).trans ((zero_mul _).trans z2.symm)⟩
    · exact ⟨z1.symm, z2.symm⟩

end

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The lift of a path to the next level with its waits**: a path of the slice `κ'` of a good
level avoiding `Ψ`, from the placed register frame `X^{u.1} Z^{u.2}`, lifts, for any two fault
paths of the next level with its waits whose bad sets lie in `Ψ`, to a path of the slice `κ'` of
that level avoiding both, from the placed register frame `X^{u.1} Z^{u.2}`, whose record flip
the decoder turns into the record flip of the given path. -/
theorem spath_nextW {lv : JLevel A R} (hg : JGood A lv) {τ : lv.B.L → ℕ}
    (hτ : IsSched lv.next.B.prog (lv.linjTime τ)) (σ : Matrix (R → F2) (R → F2) ℂ)
    (κ' : A.C.L → Bool) {Ψ : Finset lv.B.L} {u : Fr R} {W : Fr lv.B.Q} {Fl : lv.B.L → Bool}
    (hpath : SPath ((lv.toI σ).slice κ').basis ((lv.toI σ).slice κ').had
      ((lv.toI σ).slice κ').ph Ψ lv.B.prog (ext lv.ι u.1, ext lv.ι u.2) W Fl)
    {Φ Φ' : Finset (lv.lnextW τ).B.L} (hΦ : jbadW lv τ Φ ∪ jbadW lv τ Φ' ⊆ Ψ) :
    ∃ (W' : Fr (lv.lnextW τ).B.Q) (F' : (lv.lnextW τ).B.L → Bool),
      SPath (((lv.lnextW τ).toI σ).slice κ').basis (((lv.lnextW τ).toI σ).slice κ').had
        (((lv.lnextW τ).toI σ).slice κ').ph (Φ ∪ Φ') (lv.lnextW τ).B.prog
        (ext (lv.lnextW τ).ι u.1, ext (lv.lnextW τ).ι u.2) W' F' ∧
      ∀ ρ, ∃ ρ', (lv.lnextW τ).roK κ' (ρ + regRec (lv.lnextW τ).B.prog F') =
          lv.roK κ' (ρ' + regRec lv.B.prog Fl) ∧ (lv.lnextW τ).roK κ' ρ = lv.roK κ' ρ' := by
  obtain ⟨W₂, F₂, hs, hdec⟩ := spath_next hg σ κ' hpath
    (Φ := Φ.image (wattr lv.next.B.prog (lv.linjTime τ)))
    (Φ' := Φ'.image (wattr lv.next.B.prog (lv.linjTime τ))) hΦ
  obtain ⟨hs', hro⟩ := spath_fillW lv.next hτ σ κ' hs (Φ := Φ) (Φ' := Φ') subset_rfl
  exact ⟨W₂, Sum.elim F₂ fun _ => false, hs', fun ρ =>
    ⟨_, (hro ρ).trans (congrArg (lv.roK κ') (hdec _)), rfl⟩⟩

end

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The lift of a path to every level of the scheduled tower with injection**: a path of the
slice `κ'` of the level `0` avoiding `Ψ₀`, from the placed register frame `X^{u.1} Z^{u.2}`,
lifts, for any two fault paths of the level `n` whose level-`0` bad sets lie in `Ψ₀`, to a path
of the slice `κ'` of the level `n` avoiding both, from the placed register frame
`X^{u.1} Z^{u.2}`, whose record flip the decoder of the level turns into the record flip of the
given path. -/
theorem spath_jlevelW (M : MagicIn A R) (σ : Matrix (R → F2) (R → F2) ℂ) (κ' : A.C.L → Bool)
    {Ψ₀ : Finset (jlevel0 M).B.L} {u : Fr R} {wf : Fr (jlevel0 M).B.Q}
    {Fl : (jlevel0 M).B.L → Bool}
    (hpath : SPath (((jlevel0 M).toI σ).slice κ').basis (((jlevel0 M).toI σ).slice κ').had
      (((jlevel0 M).toI σ).slice κ').ph Ψ₀ (jlevel0 M).B.prog
      (ext (jlevel0 M).ι u.1, ext (jlevel0 M).ι u.2) wf Fl) :
    ∀ (n : ℕ) (Φ Φ' : Finset (jlevelW M n).B.L), jbadToW M n Φ ∪ jbadToW M n Φ' ⊆ Ψ₀ →
      ∃ (W' : Fr (jlevelW M n).B.Q) (F' : (jlevelW M n).B.L → Bool),
        SPath (((jlevelW M n).toI σ).slice κ').basis (((jlevelW M n).toI σ).slice κ').had
          (((jlevelW M n).toI σ).slice κ').ph (Φ ∪ Φ') (jlevelW M n).B.prog
          (ext (jlevelW M n).ι u.1, ext (jlevelW M n).ι u.2) W' F' ∧
        ∀ ρ, (jlevelW M n).roK κ' (ρ + regRec (jlevelW M n).B.prog F') =
          (jlevelW M n).roK κ' ρ + (regRec (jlevel0 M).B.prog Fl : A.C.L → Bool)
  | 0, Φ, Φ', hΦ => by
    obtain ⟨h, hro⟩ := spath_fillW (jlevel0 M) M.sched σ κ' hpath
      (Φ := Φ) (Φ' := Φ') hΦ
    exact ⟨_, _, h, hro⟩
  | n + 1, Φ, Φ', hΦ => by
    obtain ⟨W, F₁, hs, hro⟩ := spath_jlevelW M σ κ' hpath n
      (jbadW (jlevelW M n) (jtimeW M n) Φ) (jbadW (jlevelW M n) (jtimeW M n) Φ') hΦ
    obtain ⟨W', F', hs', hro'⟩ := spath_nextW (jgood_levelW M n) (isSched_linjTime M n) σ κ' hs
      (Φ := Φ) (Φ' := Φ') subset_rfl
    refine ⟨W', F', hs', fun ρ => ?_⟩
    obtain ⟨ρ', h1, h2⟩ := hro' ρ
    exact h1.trans ((hro ρ').trans (congrArg (· + _) h2.symm))

end

end LateMagic
