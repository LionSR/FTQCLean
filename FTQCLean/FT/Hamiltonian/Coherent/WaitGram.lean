/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.Clifford.LiftLines
import FTQCLean.FT.Hamiltonian.Coherent.WaitStab
import FTQCLean.FT.Hamiltonian.Coherent.WaitTower

/-!
# Lemma 15.7 for the tower with its waiting steps

Lemma 15.7 in Gram form: for any two fault runs of the level-`L` circuit of the tower
`QHam.towerW` on fault paths whose level-`0` fault path is empty, the Gram form on an outcome is
proportional to the ideal Born probability of the outcome in `C`. The proof follows that of the
library for the tower without waits:

* a statement for any circuit with a decoder (`QHam.gram_of_stab_of_support`): if every period of
  the ideal record distribution is the decoded record shift of a spacetime stabilizer avoiding
  any two good fault paths, and good fault runs are supported on records whose decoding is
  possible in `C`, then the decoded Gram form of two good fault runs is proportional to the ideal
  record distribution;
* the spacetime stabilizers at every level (`QHam.exists_stab_towerW`), from the lifting step of
  the Steane gadgets and `QHam.stab_wfill`;
* the support (`QHam.recDist_pos_of_runC_towerW`), from Lemma 14.5, Theorem 14.6 and
  `QHam.recDist_wfill`.

## Main definitions

* `QHam.decW`: the decoder of the records of the level `k`.

## Main statements

* `QHam.gram_of_stab_of_support`, `QHam.exists_stab_towerW`,
  `QHam.push_recDist_of_cbadW_eq_empty`, `QHam.recDist_pos_of_runC_towerW`.
* `QHam.gramDecodes_towerW`: Lemma 15.7 in Gram form at every level of the tower.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), with Lemma 14.5 and Theorem 14.6.
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower

variable {Out : Type}

/-- **Lemma 15.7 in Gram form from spacetime stabilizers and supports**, for a circuit `D` with a
decoder `dec` of its records to the records of `C`. If, for any two good fault paths and every
period `t` of the ideal record distribution of `C`, a spacetime stabilizer of `D` avoiding both
paths shifts the decoded records by `t`, and every fault run on a good fault path is supported on
registers whose decoded record is possible in `C`, then the decoded Gram form of two fault runs
on good fault paths is proportional to the ideal record distribution of `C`. -/
theorem gram_of_stab_of_support {Out' : Type} (C : STower.Circuit Out) (D : STower.Circuit Out')
    (good : Finset D.L → Prop) (dec : (D.L → Bool) → C.L → Bool)
    (hstab : ∀ Φ Φ', good Φ → good Φ' → ∀ t, IsPeriod (C.recDist 0) t →
      ∃ V, Stab D (Φ ∪ Φ') V ∧ ∀ r, dec (r + regRec D.prog V.flip) = dec r + t)
    (hsupp : ∀ Φ, good Φ → ∀ M ∈ Frames D Φ, ∀ p : Cfg D.L D.Q, runC D.prog M p ≠ 0 →
      0 < C.recDist 0 (dec (regRec D.prog p.1)))
    {Φ Φ' : Finset D.L} (hΦ : good Φ) (hΦ' : good Φ')
    {M M' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ)
    (hM' : M' ∈ Frames D Φ') :
    ∃ c : ℂ, ∀ r : C.L → Bool,
      gramQ (fun p : Cfg D.L D.Q => dec (regRec D.prog p.1)) (runC D.prog M)
        (runC D.prog M') r = c * C.recDist 0 r := by
  set f : Cfg D.L D.Q → C.L → Bool := fun p => dec (regRec D.prog p.1) with hf
  have hzero : ∀ r, C.recDist 0 r = 0 → gramQ f (runC D.prog M) (runC D.prog M') r = 0 := by
    intro r hr
    refine sum_eq_zero fun p hp => ?_
    by_cases h0 : runC D.prog M p = 0
    · rw [h0, star_zero, zero_mul]
    · have := hsupp Φ hΦ M hM p h0
      have hfp : dec (regRec D.prog p.1) = r := (mem_filter.mp hp).2
      rw [hfp, hr] at this
      exact absurd this (lt_irrefl _)
  refine exists_eq_mul_of_period (C.recDist_nonneg 0) (C.sum_recDist 0) (fhatSign_recDist C 0) _
    hzero fun t ht r => ?_
  obtain ⟨V, hV, hdec⟩ := hstab Φ Φ' hΦ hΦ' t ht
  have e1 := hV.act_runC subset_union_left hM
  have e2 := hV.act_runC subset_union_right hM'
  rw [PFrame.act_eq_mono] at e1 e2
  have hσ : ∀ p, f (V.shiftE p) = f p + t := by
    rintro ⟨s, x⟩
    change dec (regRec D.prog (s + V.flip)) = dec (regRec D.prog s) + t
    rw [regRec_add, hdec]
  have h := gramQ_symm f V.shiftE V.mono (PFrame.star_mul_self_mono hV.cph_unit) t hσ
    (runC D.prog M) (runC D.prog M') r
  rw [e1, e2] at h
  exact h.symm

/-- **The decoder of the records of the level `k`** of the tower with its waiting steps to
records of `C`: at every level the decoder `STower.decRecS` of the simulation, on the cells of
its locations. -/
noncomputable def decW (C : STower.Circuit Out) (τ : C.L → ℕ) :
    (k : ℕ) → ((towerW C τ k).L → Bool) → C.L → Bool
  | 0 => fun r => r
  | k + 1 => fun r => decW C τ k (decRecS (towerW C τ k).fixC.prog (towerW C τ k).fixC.had
      (towerW C τ k).fixC.ph (towerW C τ k).fixC.basis false fun s => r (Sum.inl s))

/-- The readout of the level-`k` circuit is the readout of `C` after the decoder. -/
theorem readout_towerW (C : STower.Circuit Out) (τ : C.L → ℕ) :
    ∀ (k : ℕ) (r : (towerW C τ k).L → Bool),
      (towerW C τ k).readout r = C.readout (decW C τ k r)
  | 0, _ => rfl
  | k + 1, _ => readout_towerW C τ k _

/-- **The spacetime stabilizers of the tower with its waiting steps**: every period of the ideal
record distribution of `C` is the decoded record shift of a spacetime stabilizer of the level-`L`
circuit avoiding any two fault paths with empty level-`0` fault paths. -/
theorem exists_stab_towerW (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) :
    ∀ (L : ℕ) (Φ Φ' : Finset (towerW C τ L).L), cbadW C τ L Φ = ∅ → cbadW C τ L Φ' = ∅ →
      ∀ t, IsPeriod (C.recDist 0) t → ∃ V, Stab (towerW C τ L) (Φ ∪ Φ') V ∧
        ∀ r, decW C τ L (r + regRec (towerW C τ L).prog V.flip) = decW C τ L r + t
  | 0, Φ, Φ', hΦ, hΦ', t, ht => by
    change Φ = ∅ at hΦ
    change Φ' = ∅ at hΦ'
    subst hΦ hΦ'
    obtain ⟨V, hV, hflip⟩ := baseStab C t ht
    refine ⟨V, by rw [union_empty]; exact hV, fun r => ?_⟩
    exact congrArg (fun x => r + x) hflip
  | L + 1, Φ, Φ', hΦ, hΦ', t, ht => by
    set E := (towerW C τ L).fixC
    set τ' := sftTime E (timeW C τ L)
    have hsch : IsSched (sft E).prog τ' :=
      isSched_sftTime _ _ (isSched_fixC (isSched_towerW C τ hτ L))
    obtain ⟨V, hV, hdec⟩ := exists_stab_towerW C τ hC hτ L _ _ hΦ hΦ' t ht
    have hlift : LiftStab (towerW C τ L) := liftStab_of_liftSymp _
      (liftSymp_of_prepFirstH _ (prepFirstH_towerW C τ hτ hC L))
    obtain ⟨V', hV', hdec'⟩ := hlift _ V hV (Φ.image (wattr (sft E).prog τ'))
      (Φ'.image (wattr (sft E).prog τ')) subset_rfl
    obtain ⟨V'', hV'', hfl⟩ := stab_wfill (sft E) τ' hsch hV' (Φ ∪ Φ')
      (image_union Φ Φ').subset
    refine ⟨V'', hV'', fun r => ?_⟩
    have e : (fun s : (sft E).L => (r + regRec (towerW C τ (L + 1)).prog V''.flip) (Sum.inl s)) =
        (fun s : (sft E).L => r (Sum.inl s)) + regRec (sft E).prog V'.flip := by
      funext s
      change r (Sum.inl s) + regRec (wfill (sft E) τ').prog V''.flip (Sum.inl s) = _
      rw [regRec_wfill]
      exact congrArg (fun v => r (Sum.inl s) + regRec (sft E).prog v s) (funext hfl)
    change decW C τ L (decRecS E.prog E.had E.ph E.basis false
      (fun s => (r + regRec (towerW C τ (L + 1)).prog V''.flip) (Sum.inl s))) = _
    exact (congrArg (fun v => decW C τ L (decRecS E.prog E.had E.ph E.basis false v)) e).trans
      ((congrArg (decW C τ L) (hdec' _)).trans (hdec _))

/-- **Lemma 14.5 and Theorem 14.6 at the level of the records, iterated, with the waits**: Pauli
faults confined to a fault path of the level `m` whose level-`0` fault path is empty give, after
the decoder, the ideal record distribution of `C`. -/
theorem push_recDist_of_cbadW_eq_empty (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) :
    ∀ (m : ℕ) (Φ : Finset (towerW C τ m).L) (F : (towerW C τ m).L → Fault),
      (∀ l, l ∉ Φ → F l = 0) → cbadW C τ m Φ = ∅ → ∀ r : C.L → Bool,
        ∑ ρ, (if decW C τ m ρ = r then (towerW C τ m).recDist F ρ else 0) = C.recDist 0 r
  | 0, Φ, F, hF, h, r => by
    have hF0 : F = 0 := funext fun l => hF l (by
      change Φ = ∅ at h
      rw [h]
      exact notMem_empty l)
    subst hF0
    change (∑ r' : C.L → Bool, if r' = r then C.recDist 0 r' else 0) = _
    simp
  | m + 1, Φ, F, hF, h, r => by
    have hD := prepFirstH_towerW C τ hτ hC m
    set E := (towerW C τ m).fixC
    set τ' := sftTime E (timeW C τ m)
    have hsch : IsSched (sft E).prog τ' :=
      isSched_sftTime _ _ (isSched_fixC (isSched_towerW C τ hτ m))
    obtain ⟨G₀, hG₀, hfill⟩ := recDist_wfill (sft E) τ' hsch F
    have hG₀' : ∀ s, s ∉ Φ.image (wattr (sft E).prog τ') → G₀ s = 0 := fun s hs =>
      hG₀ s fun x hx => hF x fun hxΦ => hs (mem_image.mpr ⟨x, hxΦ, hx⟩)
    obtain ⟨G, hG, hlaw⟩ := bornLaw_sft (withRO E id)
      (CSSTower.prepFirstS_fixC (towerW C τ m).toHCircuit.toCircuit hD.prepFirst) hG₀'
    have h1 := push_recDist_of_cbadW_eq_empty C τ hC hτ m _ G hG h r
    have hx : ∀ x : E.L → Bool, ∑ ρ, (if decRecS E.prog E.had E.ph E.basis false ρ = x then
        (sft E).recDist G₀ ρ else 0) = (towerW C τ m).recDist G x := by
      intro x
      have e := congrFun hlaw x
      have e1 : (withRO E id).bornLaw G x = E.recDist G x := bornLaw_withRO_id _ G x
      rw [e1, (towerW C τ m).recDist_fixC hD G] at e
      rw [e]
      rfl
    have s1 := sum_ite_comp (fun ρ : (towerW C τ (m + 1)).L → Bool => fun s => ρ (Sum.inl s))
      (fun x => decW C τ m (decRecS E.prog E.had E.ph E.basis false x))
      (fun ρ => (towerW C τ (m + 1)).recDist F ρ) r
    have s2 := sum_ite_comp (fun x => decRecS E.prog E.had E.ph E.basis false x) (decW C τ m)
      (fun x => (sft E).recDist G₀ x) r
    refine s1.symm.trans ?_
    rw [← h1]
    calc _ = ∑ x : (sft E).L → Bool, (if decW C τ m (decRecS E.prog E.had E.ph E.basis false x) =
          r then (sft E).recDist G₀ x else 0) := sum_congr rfl fun x _ => by
            congr 1
            exact hfill x
      _ = _ := s2.symm.trans (sum_congr rfl fun y _ => by rw [hx y])

/-- **Lemma 14.5 for fault runs with the waits**: a fault run of the level-`L` circuit on a fault
path with empty level-`0` fault path has no component on the registers whose decoded record has
probability zero in the ideal circuit `C`. -/
theorem recDist_pos_of_runC_towerW (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (L : ℕ)
    {Φ : Finset (towerW C τ L).L} (hΦ : cbadW C τ L Φ = ∅)
    {M : (towerW C τ L).L → Bool → Matrix ((towerW C τ L).Q → F2) ((towerW C τ L).Q → F2) ℂ}
    (hM : M ∈ Frames (towerW C τ L) Φ) (p : Cfg (towerW C τ L).L (towerW C τ L).Q)
    (hp : runC (towerW C τ L).prog M p ≠ 0) :
    0 < C.recDist 0 (decW C τ L (regRec (towerW C τ L).prog p.1)) := by
  obtain ⟨F, hF, h⟩ := exists_recDist_pos_of_runC_ne_zero (towerW C τ L) hM hp
  rw [← push_recDist_of_cbadW_eq_empty C τ hC hτ L Φ F hF hΦ]
  refine lt_of_lt_of_le h ?_
  refine le_trans (le_of_eq (ite_eq_left rfl).symm) (single_le_sum (f := fun ρ =>
    if decW C τ L ρ = decW C τ L (regRec (towerW C τ L).prog p.1) then
      (towerW C τ L).recDist F ρ else 0) (fun ρ _ => ?_) (mem_univ _))
  split_ifs
  · exact (towerW C τ L).recDist_nonneg F ρ
  · exact le_rfl

/-- **Lemma 15.7 in Gram form for the tower with its waiting steps**: for any two fault runs of
the level-`L` circuit on fault paths with empty level-`0` fault paths, the Gram form on the
outcome `o` is proportional to the ideal Born probability of `o` in `C`. -/
theorem gramDecodes_towerW [DecidableEq Out] (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (L : ℕ)
    {Φ Φ' : Finset (towerW C τ L).L} (hΦ : cbadW C τ L Φ = ∅) (hΦ' : cbadW C τ L Φ' = ∅)
    {M M' : (towerW C τ L).L → Bool →
      Matrix ((towerW C τ L).Q → F2) ((towerW C τ L).Q → F2) ℂ}
    (hM : M ∈ Frames (towerW C τ L) Φ) (hM' : M' ∈ Frames (towerW C τ L) Φ') :
    ∃ c : ℂ, ∀ o, gramQ (readQ (towerW C τ L)) (runC (towerW C τ L).prog M)
      (runC (towerW C τ L).prog M') o = c * C.bornLaw 0 o := by
  obtain ⟨c, hc⟩ := gram_of_stab_of_support C (towerW C τ L) (fun Φ => cbadW C τ L Φ = ∅)
    (decW C τ L) (fun Φ Φ' h h' => exists_stab_towerW C τ hC hτ L Φ Φ' h h')
    (fun _ h _ hM p hp => recDist_pos_of_runC_towerW C τ hC hτ L h hM p hp) hΦ hΦ' hM hM'
  refine ⟨c, fun o => ?_⟩
  have e : readQ (towerW C τ L) =
      C.readout ∘ fun p : Cfg (towerW C τ L).L (towerW C τ L).Q =>
        decW C τ L (regRec (towerW C τ L).prog p.1) :=
    funext fun p => readout_towerW C τ L _
  rw [e, gramQ_comp, STower.Circuit.bornLaw, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [hc]
  · simp

end QHam
