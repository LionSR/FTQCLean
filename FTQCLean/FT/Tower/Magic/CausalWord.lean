/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.Output.PureBranch
import FTQCLean.FT.Tower.Scheduling.TimeOrder
import FTQCLean.FT.Tower.Magic.WordWaits

/-!
# Factories with faults that depend on earlier outcomes

In `FTQCLean.FT.Tower.Magic.WordWaits` the Pauli faults of a factory are fixed before it runs. Here
only the set of the faulty locations is. The Pauli fault at each of them is any function of the
outcomes of earlier time steps.

## Main statements

* `STower.TInj.Tight.re_sum_physVal_timed`: with such faults the outcomes of a circuit with its
  controller have total probability one.
* `STower.InjCircuit.physVal_of_slice`: if the output is a pure state for every logical record, then
  it is the same state for every record of the measurements.
* `DistillTower.Consumer.EndWaits.timed_slice_out`: the output of the tower on one logical record.
* `CDist.Branch`, `CDist.exists_branch`: the output of a factory for every choice of the faults and
  every record. `CDist.Branch.sum_weight`: the probabilities of the records sum to one.
* `CDist.wordTower_causal` (**a factory with faults that depend on earlier outcomes**): on every
  record the corrected output is a multiple of a vector `P_e U |0…0⟩`, and the factors sum to one.

## Proof

Fix a record `s` and the faults `E s` on it. For faults that are fixed in advance, the corrected
output summed over the records with the logical record of `s` is a multiple of one pure state. The
terms are positive, so the term of `s` is a multiple of this state (`MTower.branch_of_sum`). This
uses only the faults `E s`. The factors sum to one by the Born rule in the order of time
(`MTower.sum_timed_recDistI`).

## Restrictions

* The set of the faulty locations does not depend on the outcomes.
* The faults are Pauli faults. The classical computation has no faults.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 2 and 6. The source allows errors chosen by an adversary at the faulty
locations. The proof here is not from the source.
-/

open Matrix Finset
open scoped ComplexOrder

namespace STower

open CSSTower HTower ATower MTower MInj OutCircuit OutCircuit.Flags DecodingNoise

namespace InjCircuit

variable {R I J : Type} {rJ : J → ℕ} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
  [Finite J] (X : InjCircuit R I rJ)

omit [Fintype I] [DecidableEq I] in
/-- **The outcomes of the circuit with the controller have total probability one**, also if the
faults depend on the outcomes of earlier time steps. -/
theorem _root_.STower.TInj.Tight.re_sum_physVal_timed [Fintype I] {T : TInj R I rJ}
    (ht : T.Tight) {δ : ℕ} (hl : T.Lag δ) {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ)
    {E : (T.X.C.L → Bool) → T.X.C.L → Fault} (hE : CausalE T.tm E) :
    (∑ r, T.X.physVal σ (E r) 0 0 r).re = 1 := by
  have h := sum_timed_recDistI T.X.C ht.gaps.timeSorted (had := fun r => T.X.had (T.X.dec r))
    (ph := fun r => T.X.ph (T.X.dec r)) (fun r r' s h => hl.gates (fun t ht => h t (by omega))
      ((T.X.causal.eq_iff _ _).2 rfl) ((T.X.causal.eq_iff _ _).2 rfl)) hE
      (embed T.X.ι σ) fun _ => ()
  rw [(isDensity_embed T.X.inj hσ).trace_eq, Complex.one_re] at h
  rw [Complex.re_sum, ← h]
  refine sum_congr rfl fun r _ => ?_
  rw [physVal, sgnI_zero_right]
  exact (congrArg Complex.re (one_mul _)).trans (T.X.re_outValI_zero _ _ (E r) r)

/-- **From logical records to records.** For the faults `F`, let the corrected output, summed over
the records with the logical record that is decoded from `r`, be a multiple of a pure state with a
Pauli error. Then the corrected output on the record `r` is a multiple of the same state. -/
theorem physVal_of_slice [Fintype J] {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (F : X.C.L → Fault) (r : X.C.L → Bool) (e₀ : (I → Bool) × (I → Bool))
    {φ : (I → F2) → ℂ} (hφ : star φ ⬝ᵥ φ = 1) {c : ℂ}
    (h : ∀ a a' : I → Bool, ∑ s,
      (if X.ro (X.dec r) s = X.dec r then F2.sign ℂ (F2.ofBool (sgnI (X.cor (X.dec r) s) a a')) else
        0) *
        (X.slice (X.dec r)).outValI (embed X.ι σ) F (opI X.o a a') s =
          c * (F2.sign ℂ (F2.ofBool (sgnI e₀ a a')) * (star φ ⬝ᵥ (pmat (toF a) (toF a') *ᵥ φ)))) :
    ∃ w : ℝ, 0 ≤ w ∧ ∀ a a' : I → Bool, X.physVal σ F a a' r =
      w * (F2.sign ℂ (F2.ofBool (sgnI e₀ a a')) * (star φ ⬝ᵥ (pmat (toF a) (toF a') *ᵥ φ))) := by
  classical
  choose A h1 h2 using exists_output (X.slice (X.dec r)) (o := X.o) X.oinj
    (isDensity_embed X.inj hσ).psd F
  have h3 : r ∈ univ.filter fun s => X.ro (X.dec r) s = X.dec r :=
    mem_filter.2 ⟨mem_univ _, (X.causal.eq_iff _ _).2 rfl⟩
  obtain ⟨w, h4, h5⟩ := branch_of_sum h1 (X.cor (X.dec r)) e₀ hφ (c := c) (fun a a' => by
    rw [← h a a', sum_filter]
    refine sum_congr rfl fun s _ => ?_
    rw [h2, ite_mul, zero_mul]) h3
  exact ⟨w, h4, fun a a' => (congrArg (_ * ·) (h2 r a a')).trans (h5 a a')⟩

/-- **The output of a simulation of a circuit with its waits, on one logical record**, if no added
wait fails (as `Layers.phys_out`). -/
theorem Layers.slice_out {R I J : Type} {rJ : J → ℕ} [Fintype R] [DecidableEq R] [Fintype I]
    [DecidableEq I] [Fintype J] {X : InjCircuit R I rJ} (Y : X.Layers)
    {σ : Matrix (R → F2) (R → F2) ℂ} {Z : InjCircuit R I rJ} (S : Sim Y.fill Z) (hσ : IsDensity σ)
    {Φ : Finset Z.C.L} {F : Z.C.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0)
    (hw : ∀ k, Sum.inr k ∉ S.fail Φ) :
    ∃ (G : (J → Bool) → X.C.L → Fault) (e : (J → Bool) → (I → Bool) × (I → Bool)),
      (∀ κ l, Sum.inl l ∉ S.fail Φ → G κ l = 0) ∧ X.CausalF G ∧
      (∀ κ i, ¬ S.hit i Φ → (e κ).1 i = false ∧ (e κ).2 i = false) ∧
      ∀ (κ : J → Bool) (a a' : I → Bool),
        ∑ r, (if Z.ro κ r = κ then F2.sign ℂ (F2.ofBool (sgnI (Z.cor κ r) a a')) else 0) *
          (Z.slice κ).outValI (embed Z.ι σ) F (opI Z.o a a') r =
        F2.sign ℂ (F2.ofBool (sgnI (e κ) a a')) *
          ∑ s, (if X.ro κ s = κ then F2.sign ℂ (F2.ofBool (sgnI (X.cor κ s) a a')) else 0) *
            (X.slice κ).outValI (embed X.ι σ) (G κ) (opI X.o a a') s := by
  classical
  obtain ⟨G, e, h1, h2, h3, h4⟩ := S.out hσ (F := fun _ => F) (fun _ => hF) fun _ _ _ _ => rfl
  exact ⟨fun κ => G κ ∘ Sum.inl, e, fun κ l => h1 κ _, fun κ κ' l => h2 κ κ' (Sum.inl l), h3,
    fun κ a a' => (h4 κ a a').trans (congrArg (_ * ·)
      (Y.sum_corrected_fill κ _ (fun k => h1 κ _ (hw k)) _
        fun s => if X.ro κ s = κ then F2.sign ℂ (F2.ofBool (sgnI (X.cor κ s) a a')) else 0))⟩

end InjCircuit

end STower

namespace DistillTower

open STower STower.InjCircuit CSSTower MTower MInj DecodingNoise MagicTwirl ATower
  ConstantOverheadTeleport

namespace Consumer

variable {Rm I : Type} [Fintype Rm] [DecidableEq Rm] [Fintype I] [DecidableEq I]
  {D : Consumer Rm I} (F : Fac) (W : D.EndWaits)

omit [Fintype Rm] [DecidableEq Rm] [Fintype I] [DecidableEq I] in
/-- One record of a sum over records with arbitrary weights. -/
theorem pick_record {K M S A : Type} [Fintype K] [DecidableEq K] [Fintype M] [Fintype S]
    {V : A → A → K → ℂ} {U : A → A → S → ℂ} {R : M → S → K} {c : M → ℝ}
    (h : ∀ (f : K → ℂ) (a a' : A), ∑ κ, f κ * V a a' κ =
      ∑ m, (c m : ℂ) * ∑ s, f (R m s) * U a a' s)
    (κ : K) {g : A → A → K → ℂ} {g' : A → A → S → ℂ}
    (hg : ∀ a a', ∀ m s, g a a' (R m s) = g' a a' s) (a a' : A) :
    g a a' κ * V a a' κ =
      ∑ s, ((∑ m, if R m s = κ then c m else 0 : ℝ) : ℂ) * (g' a a' s * U a a' s) := by
  have h1 := h (fun κ' => if κ' = κ then g a a' κ' else 0) a a'
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at h1
  rw [h1]
  simp only [mul_sum, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun m _ => ?_
  split_ifs
  · rw [hg]
  · simp

/-- **The output of the tower on one logical record** `κ`, for faults that are fixed in advance: a
combination, with nonnegative weights, of the outputs of the consumer on perfect magic states, with
one Pauli error (compare `EndWaits.timed_out`). -/
theorem EndWaits.timed_slice_out (k : ℕ) {Φ : Finset ((W.timed F).tower k).X.C.L}
    {E : ((W.timed F).tower k).X.C.L → Fault} (hF : ∀ s, s ∉ Φ → E s = 0)
    (hm : ∀ S ∈ W.malSet F, ¬ S ⊆ ((W.timed F).sim k).fail Φ)
    (κ : (compW D.A D.M F).C.L → Bool) :
    ∃ (c : (D.A.C.L → Bool) → ℝ) (e : (I → Bool) × (I → Bool)), (∀ s, 0 ≤ c s) ∧
      (∀ i, ¬ ((W.timed F).sim k).hit i Φ → e.1 i = false ∧ e.2 i = false) ∧
      ∀ a a' : I → Bool, ∑ r, (if ((W.timed F).tower k).X.ro κ r = κ then
          F2.sign ℂ (F2.ofBool (sgnI (((W.timed F).tower k).X.cor κ r) a a')) else 0) *
        (((W.timed F).tower k).X.slice κ).outValI (embed ((W.timed F).tower k).X.ι sigmaT) E
          (opI ((W.timed F).tower k).X.o a a') r =
        F2.sign ℂ (F2.ofBool (sgnI e a a')) *
          ∑ s, (c s : ℂ) * (F2.sign ℂ (F2.ofBool (sgnI (D.cor s) a a')) * D.ideal a a' s) := by
  classical
  set S := (W.timed F).sim k
  obtain ⟨G, e, h1, h0, h2, h3⟩ := (W.layers F).slice_out S isDensity_sigmaT hF fun k' h =>
    hm {Sum.inr k'} (mem_union_right _ (mem_image_of_mem _ (mem_univ k')))
      (singleton_subset_iff.2 h)
  obtain ⟨E₀, hconst, hE, hB⟩ := faults_good D.A D.M F
    (Φ := (S.fail Φ).preimage Sum.inl Sum.inl_injective.injOn) (G := G)
    (fun κ l hl => h1 κ _ fun h => hl (mem_preimage.2 h))
    (fun κ κ' y => h0 κ κ' (Sum.inl y) fun i hi => absurd hi (Nat.not_lt_zero _))
    fun S' hS' h => hm _ (mem_union_left _ (mem_image_of_mem _ hS'))
      (image_subset_iff.2 fun l hl => mem_preimage.1 (h hl))
  obtain ⟨c, h4, -, h6⟩ := comp_out D.A D.M F D.oinj E₀ hE hB
  have h7 := pick_record h6 κ
    (g := fun a a' κ' => F2.sign ℂ (F2.ofBool (sgnI (D.cor (κ' ∘ Sum.inr ∘ Sum.inr)) a a')))
    (g' := fun a a' s => F2.sign ℂ (F2.ofBool (sgnI (D.cor s) a a'))) fun _ _ _ _ => rfl
  refine ⟨fun s => ∑ mf, if recOf D.A D.M F mf s = κ then c mf else 0, e κ, ?_, h2 κ, ?_⟩
  · intro s
    refine sum_nonneg fun mf _ => ?_
    split_ifs
    · exact h4 mf
    · exact le_rfl
  · intro a a'
    refine (h3 κ a a').trans (congrArg (_ * ·) ?_)
    rw [hconst κ]
    refine (sum_diag κ _ _).trans ?_
    refine Eq.trans ?_ ((h7 a a').trans ?_)
    · rfl
    · refine sum_congr rfl fun s _ => ?_
      unfold Consumer.ideal
      refine congrArg (Complex.ofReal · * _) (sum_congr rfl fun mf _ => ?_)
      congr

end Consumer

end DistillTower

namespace CDist

open CSSTower HTower STower ATower MTower MInj DistillTower MagicRealize
  OutCircuit OutCircuit.Flags DecodingNoise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι)

/-- **The branches of a factory.** The Pauli faults `F` are at locations of `Φ`, and `s` is a record
of the measurements. The corrected output of the factory on this record is `weight F s` times the
state `P_e U |0…0⟩`, with the Pauli error `e = err F s` and the matrix `U` of the word. (The
equation is for the expectation values of all Pauli operators `X^a Z^a'`.) The error is zero at the
output `q` unless there is a fault of `Φ` next to it. -/
structure Branch (r n : ℕ) (Φ : Finset (wordTower g r n).X.C.L) where
  /-- The probability of the record. -/
  weight : ((wordTower g r n).X.C.L → Fault) → ((wordTower g r n).X.C.L → Bool) → ℝ
  /-- The error of the output: its `X` part and its `Z` part. -/
  err : ((wordTower g r n).X.C.L → Fault) → ((wordTower g r n).X.C.L → Bool) →
    (ι → Bool) × (ι → Bool)
  nonneg : ∀ F s, (∀ l, l ∉ Φ → F l = 0) → 0 ≤ weight F s
  err_eq : ∀ F s, (∀ l, l ∉ Φ → F l = 0) →
    ∀ q, ¬ (((wordEnd g).timed (Fac.depth r)).sim n).hit q Φ →
      (err F s).1 q = false ∧ (err F s).2 q = false
  physVal_eq : ∀ F s, (∀ l, l ∉ Φ → F l = 0) → ∀ a a' : ι → Bool,
    (wordTower g r n).X.physVal sigmaT F a a' s = (weight F s : ℂ) * F2.sign ℂ (F2.ofBool (sgnI (err
      F s) a a')) *
      (star (wordState g) ⬝ᵥ (pmat (toF a) (toF a') *ᵥ wordState g))

/-- The factory fails for the faulty locations `Φ`: they contain a set that can spoil the output. -/
def Fails (r n : ℕ) (Φ : Finset (wordTower g r n).X.C.L) : Prop :=
  ∃ S ∈ (wordEnd g).malSet (Fac.depth r), S ⊆ (((wordEnd g).timed (Fac.depth r)).sim n).fail Φ

theorem dotProduct_pmat_zero (v : (ι → F2) → ℂ) :
    star v ⬝ᵥ (pmat (toF (0 : ι → Bool)) (toF 0) *ᵥ v) = star v ⬝ᵥ v := by
  have h : pmat (toF (0 : ι → Bool)) (toF 0) = 1 := by
    ext s t
    simp [pmat_apply, Matrix.one_apply]
  rw [h, one_mulVec]

variable {g} {r n : ℕ} {Φ : Finset (wordTower g r n).X.C.L}

theorem star_wordState_dotProduct (hm : ¬ Fails g r n Φ) :
    star (wordState g) ⬝ᵥ wordState g = 1 := by
  obtain ⟨c, e, -, h2, -, h4⟩ := wordTower_out g r n (E := 0) (Φ := Φ) (fun _ _ => rfl)
    fun S hS h => hm ⟨S, hS, h⟩
  have h5 := h4 0 0
  simp only [sgnI_zero_right, F2.ofBool_false, F2.sign_zero, mul_one] at h5
  rw [← Complex.ofReal_sum, h2, Complex.ofReal_one, one_mul, dotProduct_pmat_zero] at h5
  have h6 := (wordTower g r n).X.re_sum_physVal isDensity_sigmaT 0
  rw [h5] at h6
  exact Complex.ext h6 (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (wordState g))).2.symm

/-- **A factory that does not fail has a pure output on every record.** -/
theorem exists_branch (hm : ¬ Fails g r n Φ) : Nonempty (Branch g r n Φ) := by
  classical
  have key : ∀ (F : (wordTower g r n).X.C.L → Fault) (s : (wordTower g r n).X.C.L → Bool),
      ∃ (w : ℝ) (e : (ι → Bool) × (ι → Bool)), (∀ l, l ∉ Φ → F l = 0) → 0 ≤ w ∧
        (∀ q, ¬ (((wordEnd g).timed (Fac.depth r)).sim n).hit q Φ →
          e.1 q = false ∧ e.2 q = false) ∧
        ∀ a a' : ι → Bool, (wordTower g r n).X.physVal sigmaT F a a' s =
          w * (F2.sign ℂ (F2.ofBool (sgnI e a a')) *
            (star (wordState g) ⬝ᵥ (pmat (toF a) (toF a') *ᵥ wordState g))) := fun F s => by
    by_cases hF : ∀ l, l ∉ Φ → F l = 0
    swap
    · exact ⟨0, 0, fun h => absurd h hF⟩
    obtain ⟨c, e, -, h2, h3⟩ := (wordEnd g).timed_slice_out (Fac.depth r) n hF
      (fun S hS h => hm ⟨S, hS, h⟩) ((wordTower g r n).X.dec s)
    obtain ⟨w, h4, h5⟩ := (wordTower g r n).X.physVal_of_slice isDensity_sigmaT F s e
      (star_wordState_dotProduct hm) (c := ∑ s, (c s : ℂ) * recWeight g s) fun a a' => by
        refine (h3 a a').trans ?_
        rw [mul_left_comm]
        refine congrArg (_ * ·) ?_
        rw [sum_mul]
        refine sum_congr rfl fun s _ => ?_
        have h6 : sgnI ((wordConsumer g).cor s) a a' = false := sgnI_zero_left a a'
        rw [h6, F2.ofBool_false, F2.sign_zero, one_mul, ideal_word, mul_assoc]
    exact ⟨w, e, fun _ => ⟨h4, h2, h5⟩⟩
  choose c e h using key
  exact ⟨⟨c, e, fun F s hF => (h F s hF).1, fun F s hF => (h F s hF).2.1,
    fun F s hF a a' => ((h F s hF).2.2 a a').trans (mul_assoc _ _ _).symm⟩⟩

/-- **The records of a factory have total probability one**, if the fault at a location depends only
on the outcomes of earlier time steps. -/
theorem Branch.sum_weight (B : Branch g r n Φ) (hm : ¬ Fails g r n Φ)
    {E : ((wordTower g r n).X.C.L → Bool) → (wordTower g r n).X.C.L → Fault}
    (hE : CausalE (wordTower g r n).tm E) (hF : ∀ s l, l ∉ Φ → E s l = 0) :
    ∑ s, B.weight (E s) s = 1 := by
  rw [← (tight_wordTower g r n).re_sum_physVal_timed (lag_wordTower g r n) isDensity_sigmaT hE,
    Complex.re_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [B.physVal_eq _ s (hF s), sgnI_zero_right, F2.ofBool_false, F2.sign_zero, mul_one,
    dotProduct_pmat_zero,
    star_wordState_dotProduct hm, mul_one, Complex.ofReal_re]

variable (g)

/-- **A factory with faults that depend on earlier outcomes.** The faulty locations are in a set
`Φ`, which does not depend on the outcomes. The Pauli fault at each of them is any function of the
outcomes of earlier time steps. Then on **every** record `s` the corrected output is a multiple
`c s` of one vector `P_e U |0…0⟩`, `U` the matrix of the word. The factors sum to one. The error
`e` can depend on the record, but it is zero at the output `q` unless there is a fault next to it.
-/
theorem wordTower_causal (r n : ℕ) {Φ : Finset (wordTower g r n).X.C.L}
    {E : ((wordTower g r n).X.C.L → Bool) → (wordTower g r n).X.C.L → Fault}
    (hE : CausalE (wordTower g r n).tm E) (hF : ∀ s l, l ∉ Φ → E s l = 0)
    (hm : ∀ S ∈ (wordEnd g).malSet (Fac.depth r),
      ¬ S ⊆ (((wordEnd g).timed (Fac.depth r)).sim n).fail Φ) :
    ∃ (c : ((wordTower g r n).X.C.L → Bool) → ℝ)
      (e : ((wordTower g r n).X.C.L → Bool) → (ι → Bool) × (ι → Bool)),
      (∀ s, 0 ≤ c s) ∧ ∑ s, c s = 1 ∧
      (∀ s q, ¬ (((wordEnd g).timed (Fac.depth r)).sim n).hit q Φ →
        (e s).1 q = false ∧ (e s).2 q = false) ∧
      ∀ s (a a' : ι → Bool), (wordTower g r n).X.physVal sigmaT (E s) a a' s =
        (c s : ℂ) * F2.sign ℂ (F2.ofBool (sgnI (e s) a a')) *
          (star (wordState g) ⬝ᵥ (pmat (toF a) (toF a') *ᵥ wordState g)) := by
  have hm' : ¬ Fails g r n Φ := fun ⟨S, hS, h⟩ => hm S hS h
  obtain ⟨B⟩ := exists_branch hm'
  exact ⟨fun s => B.weight (E s) s, fun s => B.err (E s) s, fun s => B.nonneg _ s (hF s),
    B.sum_weight hm' hE hF, fun s => B.err_eq _ s (hF s), fun s => B.physVal_eq _ s (hF s)⟩

open scoped Classical in
/-- **One noise on many factories**: under local stochastic noise of rate `p` some factory fails
with at most the sum of the failure weights as probability. -/
theorem sum_exists_fails_le {τ X : Type} [Fintype τ] [DecidableEq τ] [Fintype X] [DecidableEq X]
    {J : τ → Type} [∀ t, Fintype (J t)] [∀ t, DecidableEq (J t)] (G : ∀ t, List (RGate (J t)))
    (r n : ℕ) {μ : Finset (X ⊕ Σ t, (wordTower (G t).get r n).X.C.L) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic μ fun _ => p) (hp0 : 0 ≤ p) (hp : p ≤ TInj.waitThreshold / 2) :
    ∑ Φ, (if ∃ t, Fails (G t).get r n (inPart Φ t) then μ Φ else 0) ≤
      ∑ t, (wordEnd (G t).get).failWeight (Fac.depth r) n p := by
  let emb : ∀ t, (wordTower (G t).get r n).X.C.L →
      X ⊕ Σ t, (wordTower (G t).get r n).X.C.L := fun t s => Sum.inr ⟨t, s⟩
  have hemb : ∀ t, Function.Injective (emb t) := fun t =>
    Sum.inr_injective.comp (sigma_mk_injective (i := t))
  let com : Finset (Finset (X ⊕ Σ t, (wordTower (G t).get r n).X.C.L)) :=
    univ.biUnion fun t => ((wordEnd (G t).get).common (Fac.depth r) n).image
      fun M => M.image (emb t)
  have h1 : ∑ Φ with ∃ M ∈ com, M ⊆ Φ, μ Φ ≤
      ∑ t, (wordEnd (G t).get).failWeight (Fac.depth r) n p := by
    refine (hw.sum_exists_le com).trans ((familyWeight_biUnion_le (fun _ => hp0) _ _).trans
      (sum_le_sum fun t _ => ?_))
    rw [familyWeight_image (hemb t)]
    exact (wordEnd (G t).get).mass_common_le (Fac.depth r) n hp0 hp
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw.nonneg Φ).trans h1
  obtain ⟨t, M, hM, h⟩ := (mem_filter.1 hΦ).2
  obtain ⟨N, hN, h2⟩ := (((wordEnd (G t).get).timed (Fac.depth r)).sim n).exists_graft h
  exact mem_filter.2 ⟨mem_univ _, N.image (emb t), mem_biUnion.2 ⟨t, mem_univ _,
    mem_image_of_mem _ (mem_biUnion.2 ⟨M, hM, hN⟩)⟩, image_subset_iff_inPart.2 h2⟩

end CDist
